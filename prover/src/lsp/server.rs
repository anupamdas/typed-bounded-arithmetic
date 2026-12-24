//! Zero-dependency LSP 3.17 server (`Content-Length` stdio JSON-RPC 2.0) for `.polly`.

use std::collections::HashMap;
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::PathBuf;

use crate::surface::pretty::{pretty_footprint, pretty_kfm, pretty_ty};
use crate::surface::{
    inspect_polly_str, suggest_hole_scaffolds, GoalHole, InspectReport, TacticStateSnapshot,
};

use super::json::{parse_json, JsonVal};

struct DocumentState {
    text: String,
    report: InspectReport,
}

/// Read one `Content-Length` framed JSON-RPC message. Returns `Ok(None)` cleanly at EOF.
pub fn read_lsp_message<R: BufRead>(reader: &mut R) -> Result<Option<String>, String> {
    let mut content_length: Option<usize> = None;
    loop {
        let mut line = String::new();
        let n = reader
            .read_line(&mut line)
            .map_err(|e| format!("failed reading LSP header: {}", e))?;
        if n == 0 {
            if content_length.is_none() {
                return Ok(None);
            }
            return Err("unexpected EOF while reading LSP headers".to_string());
        }
        let trimmed = line.trim_end_matches(&['\r', '\n'][..]);
        if trimmed.is_empty() {
            if content_length.is_some() {
                break;
            }
            // Ignore spurious blank lines prior to headers, just in case.
            continue;
        }
        if let Some((name, val)) = trimmed.split_once(':') {
            if name.trim().eq_ignore_ascii_case("Content-Length") {
                let len = val.trim().parse::<usize>().map_err(|e| {
                    format!("invalid Content-Length `{}`: {}", val.trim(), e)
                })?;
                content_length = Some(len);
            }
        }
    }

    let len = content_length.ok_or_else(|| "missing Content-Length header".to_string())?;
    let mut buf = vec![0u8; len];
    reader
        .read_exact(&mut buf)
        .map_err(|e| format!("failed reading {} LSP payload bytes: {}", len, e))?;
    String::from_utf8(buf).map(Some).map_err(|e| format!("non-UTF8 LSP payload: {}", e))
}

/// Write one `Content-Length` framed JSON-RPC message and flush immediately.
pub fn write_lsp_message<W: Write>(writer: &mut W, payload: &str) -> Result<(), String> {
    let header = format!("Content-Length: {}\r\n\r\n", payload.len());
    writer
        .write_all(header.as_bytes())
        .and_then(|_| writer.write_all(payload.as_bytes()))
        .and_then(|_| writer.flush())
        .map_err(|e| format!("failed writing LSP message: {}", e))
}

/// Convert a `file://` URI to a local filesystem `PathBuf` with `%XX` decoding.
pub fn uri_to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let after_host = if let Some(r) = rest.strip_prefix("localhost/") {
        format!("/{}", r)
    } else if rest.starts_with('/') {
        rest.to_string()
    } else {
        return None;
    };
    let bytes = after_host.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            let h1 = (bytes[i + 1] as char).to_digit(16);
            let h2 = (bytes[i + 2] as char).to_digit(16);
            if let (Some(d1), Some(d2)) = (h1, h2) {
                out.push(((d1 << 4) | d2) as u8);
                i += 3;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(out).ok().map(PathBuf::from)
}

fn lsp_pos(line0: usize, char0: usize) -> JsonVal {
    JsonVal::obj(vec![
        ("line", JsonVal::Int(line0 as i64)),
        ("character", JsonVal::Int(char0 as i64)),
    ])
}

fn lsp_range(l0: usize, c0: usize, l1: usize, c1: usize) -> JsonVal {
    JsonVal::obj(vec![
        ("start", lsp_pos(l0, c0)),
        ("end", lsp_pos(l1, c1)),
    ])
}

fn is_ident_or_hole_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'?')
}

fn word_at_position(text: &str, line0: usize, char0: usize) -> Option<String> {
    let line = text.lines().nth(line0)?;
    let bytes = line.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let mut idx = char0.min(bytes.len());
    if idx == bytes.len() || !is_ident_or_hole_byte(bytes[idx]) {
        if idx > 0 && is_ident_or_hole_byte(bytes[idx - 1]) {
            idx -= 1;
        } else {
            return None;
        }
    }
    let mut start = idx;
    while start > 0 && is_ident_or_hole_byte(bytes[start - 1]) {
        start -= 1;
    }
    let mut end = idx + 1;
    while end < bytes.len() && is_ident_or_hole_byte(bytes[end]) {
        end += 1;
    }
    std::str::from_utf8(&bytes[start..end])
        .ok()
        .map(str::to_string)
}

fn format_params_sig(params: &[(String, crate::kernel::Ty)]) -> String {
    if params.is_empty() {
        String::new()
    } else {
        let parts: Vec<String> = params
            .iter()
            .map(|(n, ty)| format!("({} : {})", n, pretty_ty(ty)))
            .collect();
        format!(" {}", parts.join(" "))
    }
}

pub struct LspSession {
    include_dirs: Vec<PathBuf>,
    docs: HashMap<String, DocumentState>,
    shutdown_requested: bool,
    exit_code: Option<i32>,
}

impl LspSession {
    pub fn new(include_dirs: Vec<PathBuf>) -> Self {
        Self {
            include_dirs,
            docs: HashMap::new(),
            shutdown_requested: false,
            exit_code: None,
        }
    }

    pub fn should_exit(&self) -> Option<i32> {
        self.exit_code
    }

    fn path_key_for_uri(uri: &str) -> String {
        uri_to_path(uri)
            .map(|p| p.to_string_lossy().into_owned())
            .unwrap_or_else(|| uri.to_string())
    }

    fn diagnostics_notification(&self, uri: &str, report: &InspectReport) -> String {
        let mut diags = Vec::with_capacity(report.errors.len() + report.holes.len());
        for err in &report.errors {
            let l0 = err.span.line.saturating_sub(1);
            let c0 = err.span.col.saturating_sub(1);
            diags.push(JsonVal::obj(vec![
                ("range", lsp_range(l0, c0, l0, c0 + 1)),
                ("severity", JsonVal::Int(1)),
                ("source", JsonVal::Str("polly".to_string())),
                ("message", JsonVal::Str(err.message.clone())),
            ]));
        }
        for hole in &report.holes {
            let l0 = hole.span.line.saturating_sub(1);
            let c0 = hole.span.col.saturating_sub(1);
            let tok_len = 1 + hole.label.as_ref().map(|l| l.len()).unwrap_or(0);
            diags.push(JsonVal::obj(vec![
                ("range", lsp_range(l0, c0, l0, c0 + tok_len)),
                ("severity", JsonVal::Int(3)),
                ("source", JsonVal::Str("polly".to_string())),
                ("message", JsonVal::Str(hole.formatted.clone())),
            ]));
        }
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            (
                "method",
                JsonVal::Str("textDocument/publishDiagnostics".to_string()),
            ),
            (
                "params",
                JsonVal::obj(vec![
                    ("uri", JsonVal::Str(uri.to_string())),
                    ("diagnostics", JsonVal::Arr(diags)),
                ]),
            ),
        ])
        .to_json_string()
    }

    fn clear_diagnostics_notification(&self, uri: &str) -> String {
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            (
                "method",
                JsonVal::Str("textDocument/publishDiagnostics".to_string()),
            ),
            (
                "params",
                JsonVal::obj(vec![
                    ("uri", JsonVal::Str(uri.to_string())),
                    ("diagnostics", JsonVal::Arr(Vec::new())),
                ]),
            ),
        ])
        .to_json_string()
    }

    fn update_doc(&mut self, uri: &str, text: String) -> String {
        let key = Self::path_key_for_uri(uri);
        let report = inspect_polly_str(&key, &text, &self.include_dirs);
        let note = self.diagnostics_notification(uri, &report);
        self.docs
            .insert(uri.to_string(), DocumentState { text, report });
        note
    }

    fn find_hole_at<'a>(
        &self,
        report: &'a InspectReport,
        line1: usize,
        col1: usize,
    ) -> Option<&'a GoalHole> {
        report.holes.iter().find(|hole| {
            let tok_len = 1 + hole.label.as_ref().map(|l| l.len()).unwrap_or(0);
            hole.span.line == line1 && col1 >= hole.span.col && col1 <= hole.span.col + tok_len
        })
    }

    fn find_tactic_state_at<'a>(
        &self,
        report: &'a InspectReport,
        line1: usize,
        col1: usize,
    ) -> Option<&'a TacticStateSnapshot> {
        // Prefer exact same-line tactic closest to/before cursor.
        let mut same_line: Option<&TacticStateSnapshot> = None;
        for ts in &report.tactic_states {
            if ts.span.line == line1 {
                if ts.span.col <= col1 {
                    match same_line {
                        Some(prev) if prev.span.col > ts.span.col => {}
                        _ => same_line = Some(ts),
                    }
                } else if same_line.is_none() {
                    same_line = Some(ts);
                }
            }
        }
        if same_line.is_some() {
            return same_line;
        }
        // Fallback: latest tactic state on/before `line1` within the enclosing theorem.
        let mut thm_start_line: Option<usize> = None;
        let mut thm_name: Option<&str> = None;
        for t in &report.theorems {
            if t.span.line <= line1 && thm_start_line.map_or(true, |prev| t.span.line >= prev) {
                thm_start_line = Some(t.span.line);
                thm_name = Some(t.name.as_str());
            }
        }
        let target_thm = thm_name?;
        report
            .tactic_states
            .iter()
            .filter(|ts| ts.theorem_name == target_thm && ts.span.line <= line1)
            .max_by_key(|ts| (ts.span.line, ts.span.col))
    }

    fn make_goals_at_position(&self, uri: &str, line0: usize, char0: usize) -> JsonVal {
        let Some(doc) = self.docs.get(uri) else {
            return JsonVal::obj(vec![
                ("found", JsonVal::Bool(false)),
                ("kind", JsonVal::Str("none".to_string())),
            ]);
        };
        let line1 = line0 + 1;
        let col1 = char0 + 1;
        if let Some(hole) = self
            .find_hole_at(&doc.report, line1, col1)
            .or_else(|| doc.report.holes.iter().find(|h| h.span.line == line1))
        {
            let db_names: Vec<String> = hole.context.iter().rev().map(|(n, _)| n.clone()).collect();
            let scaffolds = suggest_hole_scaffolds(hole)
                .into_iter()
                .map(|s| {
                    JsonVal::obj(vec![
                        ("label", JsonVal::Str(s.label)),
                        ("snippet", JsonVal::Str(s.snippet)),
                    ])
                })
                .collect();
            return JsonVal::obj(vec![
                ("found", JsonVal::Bool(true)),
                ("kind", JsonVal::Str("hole".to_string())),
                ("theorem", JsonVal::Str(hole.theorem_name.clone())),
                (
                    "label",
                    hole.label
                        .as_ref()
                        .map(|l| JsonVal::Str(l.clone()))
                        .unwrap_or(JsonVal::Null),
                ),
                (
                    "budget",
                    hole.budget_theory
                        .map(|b| JsonVal::Str(b.theory_name()))
                        .unwrap_or(JsonVal::Null),
                ),
                ("used", JsonVal::Str(hole.used_theory.theory_name())),
                (
                    "context",
                    JsonVal::Arr(
                        hole.context
                            .iter()
                            .map(|(n, ty)| {
                                JsonVal::obj(vec![
                                    ("name", JsonVal::Str(n.clone())),
                                    ("type", JsonVal::Str(pretty_ty(ty))),
                                ])
                            })
                            .collect(),
                    ),
                ),
                (
                    "hypotheses",
                    JsonVal::Arr(
                        hole.hypotheses
                            .iter()
                            .map(|(h, hfm)| {
                                JsonVal::obj(vec![
                                    ("name", JsonVal::Str(h.clone())),
                                    ("formula", JsonVal::Str(pretty_kfm(&db_names, hfm))),
                                ])
                            })
                            .collect(),
                    ),
                ),
                ("goal", JsonVal::Str(pretty_kfm(&db_names, &hole.goal))),
                ("formatted", JsonVal::Str(hole.formatted.clone())),
                ("scaffolds", JsonVal::Arr(scaffolds)),
            ]);
        }
        if let Some(ts) = self.find_tactic_state_at(&doc.report, line1, col1) {
            let db_names: Vec<String> = ts.context.iter().rev().map(|(n, _)| n.clone()).collect();
            return JsonVal::obj(vec![
                ("found", JsonVal::Bool(true)),
                ("kind", JsonVal::Str("tactic".to_string())),
                ("theorem", JsonVal::Str(ts.theorem_name.clone())),
                ("tactic", JsonVal::Str(ts.tactic_head.clone())),
                (
                    "budget",
                    ts.budget_theory
                        .map(|b| JsonVal::Str(b.theory_name()))
                        .unwrap_or(JsonVal::Null),
                ),
                ("used", JsonVal::Str(ts.used_theory.theory_name())),
                (
                    "context",
                    JsonVal::Arr(
                        ts.context
                            .iter()
                            .map(|(n, ty)| {
                                JsonVal::obj(vec![
                                    ("name", JsonVal::Str(n.clone())),
                                    ("type", JsonVal::Str(pretty_ty(ty))),
                                ])
                            })
                            .collect(),
                    ),
                ),
                (
                    "hypotheses",
                    JsonVal::Arr(
                        ts.hypotheses
                            .iter()
                            .map(|(h, hfm)| {
                                JsonVal::obj(vec![
                                    ("name", JsonVal::Str(h.clone())),
                                    ("formula", JsonVal::Str(pretty_kfm(&db_names, hfm))),
                                ])
                            })
                            .collect(),
                    ),
                ),
                ("goal", JsonVal::Str(ts.goal_pretty.clone())),
                ("formatted", JsonVal::Str(ts.formatted.clone())),
                ("scaffolds", JsonVal::Arr(Vec::new())),
            ]);
        }
        JsonVal::obj(vec![
            ("found", JsonVal::Bool(false)),
            ("kind", JsonVal::Str("none".to_string())),
        ])
    }

    fn make_completions(&self, uri: &str, line0: usize, char0: usize) -> JsonVal {
        let mut items = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut push_item = |label: String, kind: i64, detail: String| {
            if seen.insert(label.clone()) {
                items.push(JsonVal::obj(vec![
                    ("label", JsonVal::Str(label)),
                    ("kind", JsonVal::Int(kind)),
                    ("detail", JsonVal::Str(detail)),
                ]));
            }
        };

        for kw in [
            "intro", "bintro", "have", "rw", "simp", "simp_eq", "n1_ring", "n1_linarith",
            "unfold_iter", "sub_auto", "contradiction", "discriminate", "decide", "delta0_lem",
            "by_cases", "by_lem", "sym", "refl", "cong", "trans", "trans_sub", "split", "left",
            "right", "exfalso", "exists", "bexists", "apply", "exact", "assumption", "trivial",
            "cases", "cases_sum", "cases_and", "cases_or", "cases_exists", "bcases_exists",
            "n1_ind", "list_ind", "tree_ind", "sub_ind", "if", "then", "else", "match",
        ] {
            push_item(kw.to_string(), 14, "tactic / keyword".to_string());
        }
        for sort_kw in ["Zero", "One", "Two", "N1", "W2", "PureTree", "List", "Rose", "mu"] {
            push_item(sort_kw.to_string(), 25, "sort".to_string());
        }
        for ctor in ["ff", "tt", "zero", "succ", "nil", "cons", "leaf", "node", "inl", "inr"] {
            push_item(ctor.to_string(), 4, "constructor".to_string());
        }

        if let Some(doc) = self.docs.get(uri) {
            let line1 = line0 + 1;
            let col1 = char0 + 1;
            if let Some(hole) = self
                .find_hole_at(&doc.report, line1, col1)
                .or_else(|| doc.report.holes.iter().find(|h| h.span.line == line1))
            {
                let db_names: Vec<String> =
                    hole.context.iter().rev().map(|(n, _)| n.clone()).collect();
                for (n, ty) in &hole.context {
                    push_item(n.clone(), 6, format!("local : {}", pretty_ty(ty)));
                }
                for (h, fm) in &hole.hypotheses {
                    push_item(h.clone(), 6, format!("hyp : {}", pretty_kfm(&db_names, fm)));
                }
            } else if let Some(ts) = self.find_tactic_state_at(&doc.report, line1, col1) {
                let db_names: Vec<String> =
                    ts.context.iter().rev().map(|(n, _)| n.clone()).collect();
                for (n, ty) in &ts.context {
                    push_item(n.clone(), 6, format!("local : {}", pretty_ty(ty)));
                }
                for (h, fm) in &ts.hypotheses {
                    push_item(h.clone(), 6, format!("hyp : {}", pretty_kfm(&db_names, fm)));
                }
            }
            for td in &doc.report.type_defs {
                push_item(td.name.clone(), 23, format!("type := {}", td.body_pretty));
            }
            for d in &doc.report.defs {
                let kind_s = if d.is_rec_def { "rec def" } else { "def" };
                push_item(
                    d.name.clone(),
                    12,
                    format!("{} : {} | size: {}", kind_s, pretty_ty(&d.ret_ty), d.size_poly),
                );
                for syn in &d.synthesized_theorems {
                    push_item(
                        syn.clone(),
                        3,
                        format!("synthesized by rec def `{}`", d.name),
                    );
                }
            }
            for t in &doc.report.theorems {
                push_item(
                    t.name.clone(),
                    3,
                    format!("[{}] {}", t.exported_theory.theory_name(), t.goal_pretty),
                );
            }
            for imp_d in &doc.report.imported_defs {
                push_item(
                    imp_d.name.clone(),
                    12,
                    format!("imported : {} | size: {}", pretty_ty(&imp_d.ret_ty), imp_d.size_poly),
                );
                for syn in &imp_d.synthesized_theorems {
                    push_item(
                        syn.clone(),
                        3,
                        format!("synthesized by `{}`", imp_d.name),
                    );
                }
            }
            for imp_t in &doc.report.imported_theorems {
                push_item(
                    imp_t.name.clone(),
                    3,
                    format!("[{}] {}", imp_t.exported_theory.theory_name(), imp_t.goal_pretty),
                );
            }
        }
        JsonVal::Arr(items)
    }

    fn make_definition(&self, uri: &str, line0: usize, char0: usize) -> JsonVal {
        let Some(doc) = self.docs.get(uri) else {
            return JsonVal::Null;
        };
        let Some(word) = word_at_position(&doc.text, line0, char0) else {
            return JsonVal::Null;
        };
        let short = word.rsplit('.').next().unwrap_or(&word);
        let mk_loc = |line1: usize, col1: usize, len: usize| {
            let l0 = line1.saturating_sub(1);
            let c0 = col1.saturating_sub(1);
            JsonVal::obj(vec![
                ("uri", JsonVal::Str(uri.to_string())),
                ("range", lsp_range(l0, c0, l0, c0 + len.max(1))),
            ])
        };
        for td in &doc.report.type_defs {
            if td.name == word || td.name == short {
                return mk_loc(td.span.line, td.span.col, td.name.len());
            }
        }
        for d in &doc.report.defs {
            if d.name == word
                || d.name == short
                || d.synthesized_theorems.iter().any(|s| s == &word || s == short)
            {
                return mk_loc(d.span.line, d.span.col, d.name.len());
            }
        }
        for t in &doc.report.theorems {
            if t.name == word || t.name == short {
                return mk_loc(t.span.line, t.span.col, t.name.len());
            }
        }
        JsonVal::Null
    }

    fn make_code_actions(
        &self,
        uri: &str,
        start_line0: usize,
        end_line0: usize,
    ) -> JsonVal {
        let Some(doc) = self.docs.get(uri) else {
            return JsonVal::Arr(Vec::new());
        };
        let start_l1 = start_line0 + 1;
        let end_l1 = end_line0 + 1;
        let mut actions = Vec::new();
        for hole in &doc.report.holes {
            if hole.span.line >= start_l1 && hole.span.line <= end_l1 {
                let l0 = hole.span.line.saturating_sub(1);
                let c0 = hole.span.col.saturating_sub(1);
                let tok_len = 1 + hole.label.as_ref().map(|l| l.len()).unwrap_or(0);
                let hname = match &hole.label {
                    Some(l) => format!("?{}", l),
                    None => "?".to_string(),
                };
                for sc in suggest_hole_scaffolds(hole) {
                    actions.push(JsonVal::obj(vec![
                        (
                            "title",
                            JsonVal::Str(format!("Fill {}: {}", hname, sc.label)),
                        ),
                        ("kind", JsonVal::Str("quickfix".to_string())),
                        (
                            "edit",
                            JsonVal::obj(vec![(
                                "changes",
                                JsonVal::obj(vec![(
                                    uri,
                                    JsonVal::Arr(vec![JsonVal::obj(vec![
                                        ("range", lsp_range(l0, c0, l0, c0 + tok_len)),
                                        ("newText", JsonVal::Str(sc.snippet)),
                                    ])]),
                                )]),
                            )]),
                        ),
                    ]));
                }
            }
        }
        JsonVal::Arr(actions)
    }

    fn make_hover(&self, uri: &str, line0: usize, char0: usize) -> JsonVal {
        let Some(doc) = self.docs.get(uri) else {
            return JsonVal::Null;
        };
        let target_line = line0 + 1;
        let target_col = char0 + 1;

        if let Some(hole) = self.find_hole_at(&doc.report, target_line, target_col) {
            let tok_len = 1 + hole.label.as_ref().map(|l| l.len()).unwrap_or(0);
            let hname = match &hole.label {
                Some(l) => format!("?{}", l),
                None => "?".to_string(),
            };
            let budget_str = hole
                .budget_theory
                .map(|b| b.theory_name())
                .unwrap_or_else(|| "(inferred)".to_string());
            let md = format!(
                "**Goal Hole** `{}` in `{}`\n\n- Budget: `{}`\n- Used so far: `{}`\n\n```text\n{}\n```",
                hname,
                hole.theorem_name,
                budget_str,
                hole.used_theory.theory_name(),
                hole.formatted
            );
            let c0 = hole.span.col.saturating_sub(1);
            return JsonVal::obj(vec![
                (
                    "contents",
                    JsonVal::obj(vec![
                        ("kind", JsonVal::Str("markdown".to_string())),
                        ("value", JsonVal::Str(md)),
                    ]),
                ),
                ("range", lsp_range(line0, c0, line0, c0 + tok_len)),
            ]);
        }

        let word = word_at_position(&doc.text, line0, char0);
        let word_short = word
            .as_deref()
            .and_then(|w| w.rsplit('.').next())
            .map(str::to_string);
        let mk_md = |md: String| {
            JsonVal::obj(vec![(
                "contents",
                JsonVal::obj(vec![
                    ("kind", JsonVal::Str("markdown".to_string())),
                    ("value", JsonVal::Str(md)),
                ]),
            )])
        };

        for d in &doc.report.defs {
            let matches_word = word.as_deref() == Some(d.name.as_str())
                || word_short.as_deref() == Some(d.name.as_str());
            if matches_word || d.span.line == target_line {
                let kw = if d.is_rec_def { "rec def" } else { "def" };
                let synth_note = if d.synthesized_theorems.is_empty() {
                    String::new()
                } else {
                    format!(
                        "\n- **Synthesized lemmas**: `{}`",
                        d.synthesized_theorems.join("`, `")
                    )
                };
                let md = format!(
                    "```polly\n{} {}{} : {}\n```\n\n- **Theorem 2.11 size bound**: `{}`\n- **Theorem 2.11 work cost**: `{}`{}",
                    kw,
                    d.name,
                    format_params_sig(&d.params),
                    pretty_ty(&d.ret_ty),
                    d.size_poly,
                    d.cost_poly,
                    synth_note
                );
                return mk_md(md);
            }
            if let Some(w) = word.as_deref() {
                if d.synthesized_theorems.iter().any(|s| s == w || word_short.as_deref() == Some(s.as_str())) {
                    let md = format!(
                        "**Synthesized Lemma** `{}`\n\nAuto-generated by `rec def {}` (line {}). Use directly in `rw`, `simp [{}]`, or `exact`.",
                        w, d.name, d.span.line, d.name
                    );
                    return mk_md(md);
                }
            }
        }

        for t in &doc.report.theorems {
            let matches_word = word.as_deref() == Some(t.name.as_str())
                || word_short.as_deref() == Some(t.name.as_str());
            if matches_word || t.span.line == target_line {
                let actual_s = t
                    .actual_footprint
                    .map(pretty_footprint)
                    .unwrap_or_else(|| "(unchecked due to hole/error)".to_string());
                let budget_s = t
                    .declared_theory
                    .map(|fp| fp.theory_name())
                    .unwrap_or_else(|| "(inferred)".to_string());
                let hole_note = if t.has_holes {
                    "\n- **Status**: contains open goal hole(s)"
                } else {
                    ""
                };
                let hint_note = match &t.footprint_hint {
                    Some(h) => format!("\n- **Budget hint**: {}", h),
                    None => String::new(),
                };
                let md = format!(
                    "```polly\ntheorem [{}] {}{} : {}\n```\n\n- **Actual footprint**: `{}` (exported: `{}`, budget: `{}`)\n- **Delta^sub_0 goal**: `{}`\n- **Extractable**: Pi_2 witness = `{}`, KPT protocol = `{}`{}{}",
                    t.exported_theory.theory_name(),
                    t.name,
                    format_params_sig(&t.params),
                    t.goal_pretty,
                    actual_s,
                    t.exported_theory.theory_name(),
                    budget_s,
                    t.is_delta0_goal,
                    t.extractable_pi2,
                    t.extractable_kpt,
                    hole_note,
                    hint_note
                );
                return mk_md(md);
            }
        }

        for td in &doc.report.type_defs {
            let matches_word = word.as_deref() == Some(td.name.as_str())
                || word_short.as_deref() == Some(td.name.as_str());
            if matches_word || td.span.line == target_line {
                let ps = if td.params.is_empty() {
                    String::new()
                } else {
                    format!("({})", td.params.join(", "))
                };
                let md = format!("```polly\ntype {}{} := {}\n```", td.name, ps, td.body_pretty);
                return mk_md(md);
            }
        }

        if let Some(w) = word.as_deref() {
            if let Some(imp_d) = doc
                .report
                .imported_defs
                .iter()
                .find(|d| d.name == w || word_short.as_deref() == Some(d.name.as_str()))
            {
                let synth_note = if imp_d.synthesized_theorems.is_empty() {
                    String::new()
                } else {
                    format!(
                        "\n- **Synthesized lemmas**: `{}`",
                        imp_d.synthesized_theorems.join("`, `")
                    )
                };
                let md = format!(
                    "**Imported def** `{}` : `{}`\n\n- **Size bound**: `{}`\n- **Work cost**: `{}`{}",
                    imp_d.name,
                    pretty_ty(&imp_d.ret_ty),
                    imp_d.size_poly,
                    imp_d.cost_poly,
                    synth_note
                );
                return mk_md(md);
            }
            if let Some(imp_t) = doc
                .report
                .imported_theorems
                .iter()
                .find(|t| t.name == w || word_short.as_deref() == Some(t.name.as_str()))
            {
                let md = format!(
                    "```polly\ntheorem [{}] {} : {}\n```\n\n*(imported theorem)*",
                    imp_t.exported_theory.theory_name(),
                    imp_t.name,
                    imp_t.goal_pretty
                );
                return mk_md(md);
            }
        }

        if let Some(ts) = self.find_tactic_state_at(&doc.report, target_line, target_col) {
            let db_names: Vec<String> = ts.context.iter().rev().map(|(n, _)| n.clone()).collect();
            if let Some(w) = word.as_deref() {
                if let Some((vn, vty)) = ts.context.iter().find(|(n, _)| n == w) {
                    let md = format!(
                        "**Local variable** `{} : {}`\n\n```text\n{}\n```",
                        vn,
                        pretty_ty(vty),
                        ts.formatted
                    );
                    return mk_md(md);
                }
                if let Some((hn, hfm)) = ts.hypotheses.iter().find(|(n, _)| n == w) {
                    let md = format!(
                        "**Hypothesis** `{} : {}`\n\n```text\n{}\n```",
                        hn,
                        pretty_kfm(&db_names, hfm),
                        ts.formatted
                    );
                    return mk_md(md);
                }
            }
            if ts.span.line == target_line {
                let md = format!("**Tactic Goal** (`{}`)\n\n```text\n{}\n```", ts.tactic_head, ts.formatted);
                return mk_md(md);
            }
        }

        JsonVal::Null
    }

    fn make_document_symbols(&self, uri: &str) -> JsonVal {
        let Some(doc) = self.docs.get(uri) else {
            return JsonVal::Arr(Vec::new());
        };
        let mut syms = Vec::new();
        for td in &doc.report.type_defs {
            let l0 = td.span.line.saturating_sub(1);
            let c0 = td.span.col.saturating_sub(1);
            let rng = lsp_range(l0, c0, l0, c0 + td.name.len().max(1));
            syms.push(JsonVal::obj(vec![
                ("name", JsonVal::Str(td.name.clone())),
                ("detail", JsonVal::Str(format!("type := {}", td.body_pretty))),
                ("kind", JsonVal::Int(23)),
                ("range", rng.clone()),
                ("selectionRange", rng),
            ]));
        }
        for d in &doc.report.defs {
            let l0 = d.span.line.saturating_sub(1);
            let c0 = d.span.col.saturating_sub(1);
            let rng = lsp_range(l0, c0, l0, c0 + d.name.len().max(1));
            syms.push(JsonVal::obj(vec![
                ("name", JsonVal::Str(d.name.clone())),
                (
                    "detail",
                    JsonVal::Str(format!("size: {} | cost: {}", d.size_poly, d.cost_poly)),
                ),
                ("kind", JsonVal::Int(12)),
                ("range", rng.clone()),
                ("selectionRange", rng),
            ]));
        }
        for t in &doc.report.theorems {
            let l0 = t.span.line.saturating_sub(1);
            let c0 = t.span.col.saturating_sub(1);
            let rng = lsp_range(l0, c0, l0, c0 + t.name.len().max(1));
            syms.push(JsonVal::obj(vec![
                ("name", JsonVal::Str(t.name.clone())),
                (
                    "detail",
                    JsonVal::Str(format!("[{}]", t.exported_theory.theory_name())),
                ),
                ("kind", JsonVal::Int(6)),
                ("range", rng.clone()),
                ("selectionRange", rng),
            ]));
        }
        JsonVal::Arr(syms)
    }

    fn jsonrpc_ok(id: &JsonVal, result: JsonVal) -> String {
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("id", id.clone()),
            ("result", result),
        ])
        .to_json_string()
    }

    fn jsonrpc_err(id: &JsonVal, code: i64, message: &str) -> String {
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("id", id.clone()),
            (
                "error",
                JsonVal::obj(vec![
                    ("code", JsonVal::Int(code)),
                    ("message", JsonVal::Str(message.to_string())),
                ]),
            ),
        ])
        .to_json_string()
    }

    /// Process one parsed JSON-RPC message and return zero or more outbound JSON payloads.
    pub fn handle_message(&mut self, msg: &JsonVal) -> Vec<String> {
        let method = match msg.get("method").and_then(|v| v.as_str()) {
            Some(m) => m,
            None => return Vec::new(),
        };
        let id = msg.get("id");
        let params = msg.get("params");

        match method {
            "initialize" => {
                let res = JsonVal::obj(vec![
                    (
                        "capabilities",
                        JsonVal::obj(vec![
                            (
                                "textDocumentSync",
                                JsonVal::obj(vec![
                                    ("openClose", JsonVal::Bool(true)),
                                    ("change", JsonVal::Int(1)),
                                    (
                                        "save",
                                        JsonVal::obj(vec![("includeText", JsonVal::Bool(true))]),
                                    ),
                                ]),
                            ),
                            ("hoverProvider", JsonVal::Bool(true)),
                            ("documentSymbolProvider", JsonVal::Bool(true)),
                            (
                                "completionProvider",
                                JsonVal::obj(vec![(
                                    "triggerCharacters",
                                    JsonVal::Arr(vec![
                                        JsonVal::Str(".".to_string()),
                                        JsonVal::Str("?".to_string()),
                                    ]),
                                )]),
                            ),
                            ("definitionProvider", JsonVal::Bool(true)),
                            ("codeActionProvider", JsonVal::Bool(true)),
                        ]),
                    ),
                    (
                        "serverInfo",
                        JsonVal::obj(vec![
                            ("name", JsonVal::Str("polly-lsp".to_string())),
                            (
                                "version",
                                JsonVal::Str(env!("CARGO_PKG_VERSION").to_string()),
                            ),
                        ]),
                    ),
                ]);
                match id {
                    Some(req_id) => vec![Self::jsonrpc_ok(req_id, res)],
                    None => Vec::new(),
                }
            }
            "initialized" => Vec::new(),
            "shutdown" => {
                self.shutdown_requested = true;
                match id {
                    Some(req_id) => vec![Self::jsonrpc_ok(req_id, JsonVal::Null)],
                    None => Vec::new(),
                }
            }
            "exit" => {
                self.exit_code = Some(if self.shutdown_requested { 0 } else { 1 });
                Vec::new()
            }
            "textDocument/didOpen" => {
                let Some(td) = params.and_then(|p| p.get("textDocument")) else {
                    return Vec::new();
                };
                let (Some(uri), Some(text)) = (
                    td.get("uri").and_then(|v| v.as_str()),
                    td.get("text").and_then(|v| v.as_str()),
                ) else {
                    return Vec::new();
                };
                vec![self.update_doc(uri, text.to_string())]
            }
            "textDocument/didChange" => {
                let Some(uri) = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|td| td.get("uri"))
                    .and_then(|v| v.as_str())
                else {
                    return Vec::new();
                };
                let Some(changes) = params
                    .and_then(|p| p.get("contentChanges"))
                    .and_then(|c| c.as_arr())
                else {
                    return Vec::new();
                };
                let Some(new_text) = changes
                    .last()
                    .and_then(|c| c.get("text"))
                    .and_then(|v| v.as_str())
                else {
                    return Vec::new();
                };
                vec![self.update_doc(uri, new_text.to_string())]
            }
            "textDocument/didSave" => {
                let Some(uri) = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|td| td.get("uri"))
                    .and_then(|v| v.as_str())
                else {
                    return Vec::new();
                };
                let text = params
                    .and_then(|p| p.get("text"))
                    .and_then(|v| v.as_str())
                    .map(str::to_string)
                    .or_else(|| {
                        uri_to_path(uri).and_then(|p| std::fs::read_to_string(p).ok())
                    })
                    .or_else(|| self.docs.get(uri).map(|d| d.text.clone()));
                match text {
                    Some(t) => vec![self.update_doc(uri, t)],
                    None => Vec::new(),
                }
            }
            "textDocument/didClose" => {
                let Some(uri) = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|td| td.get("uri"))
                    .and_then(|v| v.as_str())
                else {
                    return Vec::new();
                };
                self.docs.remove(uri);
                vec![self.clear_diagnostics_notification(uri)]
            }
            "textDocument/hover" => {
                let Some(req_id) = id else {
                    return Vec::new();
                };
                let uri = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|td| td.get("uri"))
                    .and_then(|v| v.as_str());
                let pos = params.and_then(|p| p.get("position"));
                let line0 = pos.and_then(|p| p.get("line")).and_then(|v| v.as_usize());
                let char0 = pos
                    .and_then(|p| p.get("character"))
                    .and_then(|v| v.as_usize());
                let res = match (uri, line0, char0) {
                    (Some(u), Some(l), Some(c)) => self.make_hover(u, l, c),
                    _ => JsonVal::Null,
                };
                vec![Self::jsonrpc_ok(req_id, res)]
            }
            "polly/goalsAtPosition" => {
                let Some(req_id) = id else {
                    return Vec::new();
                };
                let uri = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|td| td.get("uri"))
                    .and_then(|v| v.as_str());
                let pos = params.and_then(|p| p.get("position"));
                let line0 = pos.and_then(|p| p.get("line")).and_then(|v| v.as_usize());
                let char0 = pos
                    .and_then(|p| p.get("character"))
                    .and_then(|v| v.as_usize());
                let res = match (uri, line0, char0) {
                    (Some(u), Some(l), Some(c)) => self.make_goals_at_position(u, l, c),
                    _ => JsonVal::obj(vec![
                        ("found", JsonVal::Bool(false)),
                        ("kind", JsonVal::Str("none".to_string())),
                    ]),
                };
                vec![Self::jsonrpc_ok(req_id, res)]
            }
            "textDocument/completion" => {
                let Some(req_id) = id else {
                    return Vec::new();
                };
                let uri = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|td| td.get("uri"))
                    .and_then(|v| v.as_str());
                let pos = params.and_then(|p| p.get("position"));
                let line0 = pos
                    .and_then(|p| p.get("line"))
                    .and_then(|v| v.as_usize())
                    .unwrap_or(0);
                let char0 = pos
                    .and_then(|p| p.get("character"))
                    .and_then(|v| v.as_usize())
                    .unwrap_or(0);
                let res = match uri {
                    Some(u) => self.make_completions(u, line0, char0),
                    None => JsonVal::Arr(Vec::new()),
                };
                vec![Self::jsonrpc_ok(req_id, res)]
            }
            "textDocument/definition" => {
                let Some(req_id) = id else {
                    return Vec::new();
                };
                let uri = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|td| td.get("uri"))
                    .and_then(|v| v.as_str());
                let pos = params.and_then(|p| p.get("position"));
                let line0 = pos.and_then(|p| p.get("line")).and_then(|v| v.as_usize());
                let char0 = pos
                    .and_then(|p| p.get("character"))
                    .and_then(|v| v.as_usize());
                let res = match (uri, line0, char0) {
                    (Some(u), Some(l), Some(c)) => self.make_definition(u, l, c),
                    _ => JsonVal::Null,
                };
                vec![Self::jsonrpc_ok(req_id, res)]
            }
            "textDocument/codeAction" => {
                let Some(req_id) = id else {
                    return Vec::new();
                };
                let uri = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|td| td.get("uri"))
                    .and_then(|v| v.as_str());
                let rng = params.and_then(|p| p.get("range"));
                let start_l0 = rng
                    .and_then(|r| r.get("start"))
                    .and_then(|p| p.get("line"))
                    .and_then(|v| v.as_usize())
                    .unwrap_or(0);
                let end_l0 = rng
                    .and_then(|r| r.get("end"))
                    .and_then(|p| p.get("line"))
                    .and_then(|v| v.as_usize())
                    .unwrap_or(start_l0);
                let res = match uri {
                    Some(u) => self.make_code_actions(u, start_l0, end_l0),
                    None => JsonVal::Arr(Vec::new()),
                };
                vec![Self::jsonrpc_ok(req_id, res)]
            }
            "textDocument/documentSymbol" => {
                let Some(req_id) = id else {
                    return Vec::new();
                };
                let uri = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|td| td.get("uri"))
                    .and_then(|v| v.as_str());
                let res = match uri {
                    Some(u) => self.make_document_symbols(u),
                    None => JsonVal::Arr(Vec::new()),
                };
                vec![Self::jsonrpc_ok(req_id, res)]
            }
            _ => match id {
                Some(req_id) => vec![Self::jsonrpc_err(
                    req_id,
                    -32601,
                    &format!("Method not found: {}", method),
                )],
                None => Vec::new(),
            },
        }
    }
}

/// Run the LSP server over standard input and output streams.
pub fn run_stdio_lsp(include_dirs: Vec<PathBuf>) -> i32 {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = BufWriter::new(stdout.lock());
    let mut session = LspSession::new(include_dirs);

    loop {
        let raw = match read_lsp_message(&mut reader) {
            Ok(Some(msg)) => msg,
            Ok(None) => {
                return if session.shutdown_requested { 0 } else { 0 };
            }
            Err(e) => {
                eprintln!("polly lsp transport error: {}", e);
                return 1;
            }
        };
        let parsed = match parse_json(&raw) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("polly lsp invalid JSON: {}", e);
                continue;
            }
        };
        let replies = session.handle_message(&parsed);
        for out in replies {
            if let Err(e) = write_lsp_message(&mut writer, &out) {
                eprintln!("polly lsp write error: {}", e);
                return 1;
            }
        }
        if let Some(code) = session.should_exit() {
            return code;
        }
    }
}
