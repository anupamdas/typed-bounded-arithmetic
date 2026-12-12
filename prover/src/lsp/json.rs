//! Minimal zero-dependency RFC 8259 JSON parser and serializer for LSP/CLI interchange.

use std::fmt;

#[derive(Debug, Clone, PartialEq)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    pub fn obj(fields: Vec<(&str, JsonVal)>) -> Self {
        JsonVal::Obj(
            fields
                .into_iter()
                .map(|(k, v)| (k.to_string(), v))
                .collect(),
        )
    }

    pub fn get(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(pairs) => pairs
                .iter()
                .rev()
                .find(|(k, _)| k == key)
                .map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            JsonVal::Int(n) => Some(*n),
            JsonVal::Float(f) if f.is_finite() && f.fract() == 0.0 => {
                if *f >= (i64::MIN as f64) && *f <= (i64::MAX as f64) {
                    Some(*f as i64)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub fn as_usize(&self) -> Option<usize> {
        self.as_i64().and_then(|n| usize::try_from(n).ok())
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            JsonVal::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_arr(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(xs) => Some(xs.as_slice()),
            _ => None,
        }
    }

    pub fn to_json_string(&self) -> String {
        let mut out = String::new();
        self.write_json(&mut out);
        out
    }

    fn write_json(&self, out: &mut String) {
        match self {
            JsonVal::Null => out.push_str("null"),
            JsonVal::Bool(true) => out.push_str("true"),
            JsonVal::Bool(false) => out.push_str("false"),
            JsonVal::Int(n) => out.push_str(&n.to_string()),
            JsonVal::Float(f) => {
                if f.is_finite() {
                    out.push_str(&f.to_string());
                } else {
                    out.push_str("null");
                }
            }
            JsonVal::Str(s) => {
                out.push('"');
                out.push_str(&json_escape_str(s));
                out.push('"');
            }
            JsonVal::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_json(out);
                }
                out.push(']');
            }
            JsonVal::Obj(pairs) => {
                out.push('{');
                for (i, (k, v)) in pairs.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    out.push('"');
                    out.push_str(&json_escape_str(k));
                    out.push_str("\":");
                    v.write_json(out);
                }
                out.push('}');
            }
        }
    }
}

impl fmt::Display for JsonVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_json_string())
    }
}

/// Escape string contents for JSON literal emission (without enclosing quotes).
pub fn json_escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    fn expect_bytes(&mut self, lit: &[u8]) -> Result<(), String> {
        for &exp in lit {
            match self.next() {
                Some(got) if got == exp => {}
                _ => {
                    return Err(format!(
                        "JSON parse error at byte {}: expected `{}`",
                        self.pos,
                        String::from_utf8_lossy(lit)
                    ));
                }
            }
        }
        Ok(())
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        let b = self
            .peek()
            .ok_or_else(|| format!("JSON parse error at byte {}: unexpected EOF", self.pos))?;
        match b {
            b'n' => {
                self.expect_bytes(b"null")?;
                Ok(JsonVal::Null)
            }
            b't' => {
                self.expect_bytes(b"true")?;
                Ok(JsonVal::Bool(true))
            }
            b'f' => {
                self.expect_bytes(b"false")?;
                Ok(JsonVal::Bool(false))
            }
            b'"' => Ok(JsonVal::Str(self.parse_str()?)),
            b'[' => self.parse_arr(),
            b'{' => self.parse_obj(),
            b'-' | b'0'..=b'9' => self.parse_num(),
            other => Err(format!(
                "JSON parse error at byte {}: unexpected byte `{}`",
                self.pos, other as char
            )),
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let mut acc: u16 = 0;
        for _ in 0..4 {
            let b = self.next().ok_or_else(|| {
                format!("JSON parse error at byte {}: truncated \\uXXXX escape", self.pos)
            })?;
            let d = match b {
                b'0'..=b'9' => (b - b'0') as u16,
                b'a'..=b'f' => (b - b'a' + 10) as u16,
                b'A'..=b'F' => (b - b'A' + 10) as u16,
                _ => {
                    return Err(format!(
                        "JSON parse error at byte {}: invalid hex digit `{}`",
                        self.pos, b as char
                    ))
                }
            };
            acc = (acc << 4) | d;
        }
        Ok(acc)
    }

    fn parse_str(&mut self) -> Result<String, String> {
        if self.next() != Some(b'"') {
            return Err(format!("JSON parse error at byte {}: expected `\"`", self.pos));
        }
        let mut out = String::new();
        while let Some(b) = self.peek() {
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self.next().ok_or_else(|| {
                    format!("JSON parse error at byte {}: trailing backslash", self.pos)
                })?;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{08}'),
                    b'f' => out.push('\u{0C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code1 = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code1) {
                            if self.peek() == Some(b'\\')
                                && self.bytes.get(self.pos + 1) == Some(&b'u')
                            {
                                self.pos += 2;
                                let code2 = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&code2) {
                                    return Err(format!(
                                        "JSON parse error at byte {}: invalid UTF-16 low surrogate",
                                        self.pos
                                    ));
                                }
                                let cp = 0x10000
                                    + (((code1 as u32 - 0xD800) << 10) | (code2 as u32 - 0xDC00));
                                let ch = char::from_u32(cp).ok_or_else(|| {
                                    format!("JSON parse error: invalid code point U+{:X}", cp)
                                })?;
                                out.push(ch);
                            } else {
                                return Err(format!(
                                    "JSON parse error at byte {}: unpaired UTF-16 high surrogate",
                                    self.pos
                                ));
                            }
                        } else if (0xDC00..=0xDFFF).contains(&code1) {
                            return Err(format!(
                                "JSON parse error at byte {}: unpaired UTF-16 low surrogate",
                                self.pos
                            ));
                        } else {
                            let ch = char::from_u32(code1 as u32).ok_or_else(|| {
                                format!("JSON parse error: invalid code point U+{:X}", code1)
                            })?;
                            out.push(ch);
                        }
                    }
                    other => {
                        return Err(format!(
                            "JSON parse error at byte {}: invalid escape `\\{}`",
                            self.pos, other as char
                        ))
                    }
                }
            } else if b < 0x20 {
                return Err(format!(
                    "JSON parse error at byte {}: unescaped control character 0x{:02x}",
                    self.pos, b
                ));
            } else {
                // Consume a complete UTF-8 scalar directly from the underlying &str slice.
                let tail = std::str::from_utf8(&self.bytes[self.pos..]).map_err(|_| {
                    format!("JSON parse error at byte {}: invalid UTF-8 in string", self.pos)
                })?;
                let ch = tail.chars().next().ok_or_else(|| {
                    format!("JSON parse error at byte {}: unexpected EOF", self.pos)
                })?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err(format!("JSON parse error at byte {}: unterminated string", self.pos))
    }

    fn parse_num(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(format!(
                        "JSON parse error at byte {}: leading zero in number",
                        self.pos
                    ));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => {
                return Err(format!(
                    "JSON parse error at byte {}: expected digit in number",
                    self.pos
                ))
            }
        }
        let mut is_float = false;
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!(
                    "JSON parse error at byte {}: expected digit after `.`",
                    self.pos
                ));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!(
                    "JSON parse error at byte {}: expected exponent digit",
                    self.pos
                ));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let raw = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "JSON parse error: non-UTF8 number".to_string())?;
        if !is_float {
            if let Ok(n) = raw.parse::<i64>() {
                return Ok(JsonVal::Int(n));
            }
        }
        let f = raw
            .parse::<f64>()
            .map_err(|e| format!("JSON parse error in number `{}`: {}", raw, e))?;
        Ok(JsonVal::Float(f))
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.next(); // '['
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            self.skip_ws();
            match self.next() {
                Some(b',') => {}
                Some(b']') => return Ok(JsonVal::Arr(items)),
                _ => {
                    return Err(format!(
                        "JSON parse error at byte {}: expected `,` or `]` in array",
                        self.pos
                    ))
                }
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.next(); // '{'
        self.skip_ws();
        let mut pairs = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(pairs));
        }
        loop {
            self.skip_ws();
            let key = self.parse_str()?;
            self.skip_ws();
            if self.next() != Some(b':') {
                return Err(format!(
                    "JSON parse error at byte {}: expected `:` after object key",
                    self.pos
                ));
            }
            let val = self.parse_val()?;
            pairs.push((key, val));
            self.skip_ws();
            match self.next() {
                Some(b',') => {}
                Some(b'}') => return Ok(JsonVal::Obj(pairs)),
                _ => {
                    return Err(format!(
                        "JSON parse error at byte {}: expected `,` or `}}` in object",
                        self.pos
                    ))
                }
            }
        }
    }
}

/// Parse a complete RFC 8259 JSON document.
pub fn parse_json(src: &str) -> Result<JsonVal, String> {
    let mut parser = JsonParser::new(src);
    let val = parser.parse_val()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(format!(
            "JSON parse error at byte {}: unexpected trailing content",
            parser.pos
        ));
    }
    Ok(val)
}
