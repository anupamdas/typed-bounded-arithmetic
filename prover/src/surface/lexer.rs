//! Lexical analyzer with line/column spans for `.polly` surface syntax.

use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub line: usize,
    pub col: usize,
}

impl Span {
    pub fn zero() -> Self {
        Self { line: 1, col: 1 }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SurfaceError {
    pub span: Span,
    pub message: String,
}

impl SurfaceError {
    pub fn new(span: Span, msg: impl Into<String>) -> Self {
        Self {
            span,
            message: msg.into(),
        }
    }
}

impl fmt::Display for SurfaceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.span.line, self.span.col, self.message)
    }
}

impl std::error::Error for SurfaceError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokKind {
    Ident(String),
    NatLit(usize),
    // Delimiters & punctuation
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Colon,
    Semi,
    Dot,
    Pipe,
    // Operators & arrows
    Plus,
    Star,
    Eq,
    Neq,
    Lt,
    Le,
    LeNorm,
    And,
    Or,
    Tilde,
    Arrow,
    DArrow,
    Iff,
    LArrow,
    Assign,
    Hole(Option<String>),
    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokKind,
    pub span: Span,
}

pub fn tokenize(input: &str) -> Result<Vec<Token>, SurfaceError> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut out = Vec::new();

    let advance_one = |idx: &mut usize, ln: &mut usize, cl: &mut usize| -> u8 {
        let b = bytes[*idx];
        *idx += 1;
        if b == b'\n' {
            *ln += 1;
            *cl = 1;
        } else {
            *cl += 1;
        }
        b
    };

    while i < len {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            advance_one(&mut i, &mut line, &mut col);
            continue;
        }
        // Line comment `//` or `;`-style skipped? Keep `//` and `/* ... */`
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            while i < len && bytes[i] != b'\n' {
                advance_one(&mut i, &mut line, &mut col);
            }
            continue;
        }
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            let start_span = Span { line, col };
            advance_one(&mut i, &mut line, &mut col);
            advance_one(&mut i, &mut line, &mut col);
            let mut depth = 1usize;
            while i < len && depth > 0 {
                if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
                    depth += 1;
                    advance_one(&mut i, &mut line, &mut col);
                    advance_one(&mut i, &mut line, &mut col);
                } else if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                    depth -= 1;
                    advance_one(&mut i, &mut line, &mut col);
                    advance_one(&mut i, &mut line, &mut col);
                } else {
                    advance_one(&mut i, &mut line, &mut col);
                }
            }
            if depth > 0 {
                return Err(SurfaceError::new(start_span, "unterminated block comment"));
            }
            continue;
        }

        let span = Span { line, col };
        let rest = &input[i..];

        let multi: Option<(&str, TokKind)> = if rest.starts_with("<=_norm") {
            Some(("<=_norm", TokKind::LeNorm))
        } else if rest.starts_with("<->") {
            Some(("<->", TokKind::Iff))
        } else if rest.starts_with("->") {
            Some(("->", TokKind::Arrow))
        } else if rest.starts_with("<-") {
            Some(("<-", TokKind::LArrow))
        } else if rest.starts_with("=>") {
            Some(("=>", TokKind::DArrow))
        } else if rest.starts_with(":=") {
            Some((":=", TokKind::Assign))
        } else if rest.starts_with("/\\") {
            Some(("/\\", TokKind::And))
        } else if rest.starts_with("\\/") {
            Some(("\\/", TokKind::Or))
        } else if rest.starts_with("<=") {
            Some(("<=", TokKind::Le))
        } else if rest.starts_with("!=") {
            Some(("!=", TokKind::Neq))
        } else {
            None
        };

        if let Some((pat, kind)) = multi {
            for _ in 0..pat.len() {
                advance_one(&mut i, &mut line, &mut col);
            }
            out.push(Token { kind, span });
            continue;
        }

        let single = match b {
            b'(' => Some(TokKind::LParen),
            b')' => Some(TokKind::RParen),
            b'[' => Some(TokKind::LBracket),
            b']' => Some(TokKind::RBracket),
            b'{' => Some(TokKind::LBrace),
            b'}' => Some(TokKind::RBrace),
            b',' => Some(TokKind::Comma),
            b':' => Some(TokKind::Colon),
            b';' => Some(TokKind::Semi),
            b'.' => Some(TokKind::Dot),
            b'|' => Some(TokKind::Pipe),
            b'+' => Some(TokKind::Plus),
            b'*' => Some(TokKind::Star),
            b'=' => Some(TokKind::Eq),
            b'<' => Some(TokKind::Lt),
            b'~' => Some(TokKind::Tilde),
            _ => None,
        };
        if let Some(kind) = single {
            advance_one(&mut i, &mut line, &mut col);
            out.push(Token { kind, span });
            continue;
        }

        if b.is_ascii_digit() {
            let start = i;
            while i < len && bytes[i].is_ascii_digit() {
                advance_one(&mut i, &mut line, &mut col);
            }
            let num_str = &input[start..i];
            let n = num_str
                .parse::<usize>()
                .map_err(|_| SurfaceError::new(span, format!("invalid integer `{}`", num_str)))?;
            out.push(Token {
                kind: TokKind::NatLit(n),
                span,
            });
            continue;
        }

        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'\'') {
                advance_one(&mut i, &mut line, &mut col);
            }
            out.push(Token {
                kind: TokKind::Ident(input[start..i].to_string()),
                span,
            });
            continue;
        }

        if b == b'?' {
            advance_one(&mut i, &mut line, &mut col);
            let label = if i < len && (bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
                let start = i;
                while i < len
                    && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'\'')
                {
                    advance_one(&mut i, &mut line, &mut col);
                }
                Some(input[start..i].to_string())
            } else {
                None
            };
            out.push(Token {
                kind: TokKind::Hole(label),
                span,
            });
            continue;
        }

        return Err(SurfaceError::new(
            span,
            format!("unexpected character `{}`", b as char),
        ));
    }

    out.push(Token {
        kind: TokKind::Eof,
        span: Span { line, col },
    });
    Ok(out)
}
