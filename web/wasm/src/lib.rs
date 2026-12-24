//! WebAssembly C-ABI JSON bridge for `polly-prover` (zero external crates).

use std::sync::{Mutex, OnceLock};

use polly_prover::extract::{extract_program_code, ExtractionMode, TargetLang};
use polly_prover::format::print_module;
use polly_prover::kernel::{ty_n1, ty_two, ty_w2, Ty};
use polly_prover::lsp::{parse_json, JsonVal, LspSession};
use polly_prover::rocq_bridge::{export_module_to_rocq, slice_module_by_names};
use polly_prover::semantics::{
    cost_poly, eval_cost, eval_ktm, format_mpoly_named, size_poly, tally_to_nat, val_size,
    val_to_bool, Val,
};
use polly_prover::surface::pretty::{pretty_kfm, pretty_ty};
use polly_prover::surface::{
    inspect_polly_str, load_and_elaborate_polly_str, parse_and_elaborate_expr_in_str,
    suggest_hole_scaffolds, InspectReport, LoadedProgram,
};

struct WasmSession {
    lsp: LspSession,
    lsp_uri: Option<String>,
    lsp_text: Option<String>,
    last_inspect: Option<(String, InspectReport)>,
    last_loaded: Option<(String, LoadedProgram)>,
    next_rpc_id: i64,
}

impl WasmSession {
    fn new() -> Self {
        Self {
            lsp: LspSession::new(Vec::new()),
            lsp_uri: None,
            lsp_text: None,
            last_inspect: None,
            last_loaded: None,
            next_rpc_id: 1,
        }
    }

    fn ensure_lsp_doc(&mut self, uri: &str, text: &str) {
        if self.lsp_uri.as_deref() == Some(uri) && self.lsp_text.as_deref() == Some(text) {
            return;
        }
        let is_open_same = self.lsp_uri.as_deref() == Some(uri);
        if is_open_same {
            let msg = JsonVal::obj(vec![
                ("jsonrpc", JsonVal::Str("2.0".to_string())),
                ("method", JsonVal::Str("textDocument/didChange".to_string())),
                (
                    "params",
                    JsonVal::obj(vec![
                        (
                            "textDocument",
                            JsonVal::obj(vec![
                                ("uri", JsonVal::Str(uri.to_string())),
                                ("version", JsonVal::Int(self.next_rpc_id)),
                            ]),
                        ),
                        (
                            "contentChanges",
                            JsonVal::Arr(vec![JsonVal::obj(vec![(
                                "text",
                                JsonVal::Str(text.to_string()),
                            )])]),
                        ),
                    ]),
                ),
            ]);
            self.next_rpc_id += 1;
            let _ = self.lsp.handle_message(&msg);
        } else {
            let msg = JsonVal::obj(vec![
                ("jsonrpc", JsonVal::Str("2.0".to_string())),
                ("method", JsonVal::Str("textDocument/didOpen".to_string())),
                (
                    "params",
                    JsonVal::obj(vec![(
                        "textDocument",
                        JsonVal::obj(vec![
                            ("uri", JsonVal::Str(uri.to_string())),
                            ("languageId", JsonVal::Str("polly".to_string())),
                            ("version", JsonVal::Int(1)),
                            ("text", JsonVal::Str(text.to_string())),
                        ]),
                    )]),
                ),
            ]);
            let _ = self.lsp.handle_message(&msg);
            self.lsp_uri = Some(uri.to_string());
        }
        self.lsp_text = Some(text.to_string());
    }

    fn get_or_load_program(&mut self, source: &str) -> Result<&LoadedProgram, String> {
        let hit = self
            .last_loaded
            .as_ref()
            .is_some_and(|(cached_src, _)| cached_src == source);
        if !hit {
            let prog = load_and_elaborate_polly_str("<studio>", source, &[])?;
            self.last_loaded = Some((source.to_string(), prog));
        }
        Ok(&self.last_loaded.as_ref().expect("cached loaded program").1)
    }

    fn get_or_inspect(&mut self, source: &str) -> &InspectReport {
        let hit = self
            .last_inspect
            .as_ref()
            .is_some_and(|(cached_src, _)| cached_src == source);
        if !hit {
            if self.last_loaded.as_ref().is_some_and(|(s, _)| s != source) {
                self.last_loaded = None;
            }
            let report = inspect_polly_str("<studio>", source, &[]);
            self.last_inspect = Some((source.to_string(), report));
        }
        &self.last_inspect.as_ref().expect("cached inspect report").1
    }
}

static SESSION: OnceLock<Mutex<WasmSession>> = OnceLock::new();
static RESULT_BUF: OnceLock<Mutex<Vec<u8>>> = OnceLock::new();

fn session() -> &'static Mutex<WasmSession> {
    SESSION.get_or_init(|| Mutex::new(WasmSession::new()))
}

fn result_buf() -> &'static Mutex<Vec<u8>> {
    RESULT_BUF.get_or_init(|| Mutex::new(Vec::new()))
}

#[no_mangle]
pub extern "C" fn polly_alloc(len: usize) -> *mut u8 {
    let cap = len.max(1);
    let mut buf = Vec::<u8>::with_capacity(cap);
    let ptr = buf.as_mut_ptr();
    std::mem::forget(buf);
    ptr
}

/// # Safety
/// `ptr` must have been allocated by `polly_alloc(len)` and not yet deallocated.
#[no_mangle]
pub unsafe extern "C" fn polly_dealloc(ptr: *mut u8, len: usize) {
    if !ptr.is_null() {
        let cap = len.max(1);
        drop(Vec::from_raw_parts(ptr, 0, cap));
    }
}

#[no_mangle]
pub extern "C" fn polly_result_ptr() -> *const u8 {
    let guard = result_buf().lock().expect("result lock");
    guard.as_ptr()
}

#[no_mangle]
pub extern "C" fn polly_result_len() -> usize {
    let guard = result_buf().lock().expect("result lock");
    guard.len()
}

fn err_json(msg: &str) -> String {
    JsonVal::obj(vec![
        ("ok", JsonVal::Bool(false)),
        ("error", JsonVal::Str(msg.to_string())),
    ])
    .to_json_string()
}

fn span_json(line: usize, col: usize) -> JsonVal {
    JsonVal::obj(vec![
        ("line", JsonVal::Int(line as i64)),
        ("col", JsonVal::Int(col as i64)),
    ])
}

fn format_inspect_json(report: &InspectReport) -> String {
    let type_defs_json = report
        .type_defs
        .iter()
        .map(|td| {
            JsonVal::obj(vec![
                ("name", JsonVal::Str(td.name.clone())),
                ("span", span_json(td.span.line, td.span.col)),
                (
                    "params",
                    JsonVal::Arr(td.params.iter().cloned().map(JsonVal::Str).collect()),
                ),
                ("body", JsonVal::Str(td.body_pretty.clone())),
            ])
        })
        .collect();

    let defs_json = report
        .defs
        .iter()
        .map(|d| {
            JsonVal::obj(vec![
                ("name", JsonVal::Str(d.name.clone())),
                ("span", span_json(d.span.line, d.span.col)),
                ("is_rec_def", JsonVal::Bool(d.is_rec_def)),
                (
                    "params",
                    JsonVal::Arr(
                        d.params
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
                ("ret_ty", JsonVal::Str(pretty_ty(&d.ret_ty))),
                ("size_poly", JsonVal::Str(d.size_poly.clone())),
                ("cost_poly", JsonVal::Str(d.cost_poly.clone())),
                (
                    "synthesized_theorems",
                    JsonVal::Arr(
                        d.synthesized_theorems
                            .iter()
                            .cloned()
                            .map(JsonVal::Str)
                            .collect(),
                    ),
                ),
            ])
        })
        .collect();

    let thms_json = report
        .theorems
        .iter()
        .map(|t| {
            JsonVal::obj(vec![
                ("name", JsonVal::Str(t.name.clone())),
                ("span", span_json(t.span.line, t.span.col)),
                (
                    "params",
                    JsonVal::Arr(
                        t.params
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
                ("goal", JsonVal::Str(t.goal_pretty.clone())),
                (
                    "declared_budget",
                    t.declared_theory
                        .map(|b| JsonVal::Str(b.theory_name()))
                        .unwrap_or(JsonVal::Null),
                ),
                (
                    "actual_footprint",
                    t.actual_footprint
                        .map(|fp| {
                            JsonVal::Str(polly_prover::surface::pretty::pretty_footprint(fp))
                        })
                        .unwrap_or(JsonVal::Null),
                ),
                (
                    "exported_footprint",
                    JsonVal::Str(t.exported_theory.theory_name()),
                ),
                ("has_holes", JsonVal::Bool(t.has_holes)),
                ("is_delta0_goal", JsonVal::Bool(t.is_delta0_goal)),
                ("extractable_pi2", JsonVal::Bool(t.extractable_pi2)),
                ("extractable_kpt", JsonVal::Bool(t.extractable_kpt)),
                (
                    "footprint_hint",
                    t.footprint_hint
                        .as_ref()
                        .map(|s| JsonVal::Str(s.clone()))
                        .unwrap_or(JsonVal::Null),
                ),
            ])
        })
        .collect();

    let holes_json = report
        .holes
        .iter()
        .map(|hole| {
            let db_names: Vec<String> =
                hole.context.iter().rev().map(|(n, _)| n.clone()).collect();
            let scaffolds = suggest_hole_scaffolds(hole)
                .into_iter()
                .map(|s| {
                    JsonVal::obj(vec![
                        ("label", JsonVal::Str(s.label)),
                        ("snippet", JsonVal::Str(s.snippet)),
                    ])
                })
                .collect();
            JsonVal::obj(vec![
                (
                    "label",
                    hole.label
                        .as_ref()
                        .map(|l| JsonVal::Str(l.clone()))
                        .unwrap_or(JsonVal::Null),
                ),
                ("theorem", JsonVal::Str(hole.theorem_name.clone())),
                ("span", span_json(hole.span.line, hole.span.col)),
                (
                    "budget",
                    hole.budget_theory
                        .map(|b| JsonVal::Str(b.theory_name()))
                        .unwrap_or(JsonVal::Null),
                ),
                (
                    "used_footprint",
                    JsonVal::Str(hole.used_theory.theory_name()),
                ),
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
            ])
        })
        .collect();

    let warnings_json = report
        .warnings
        .iter()
        .map(|w| {
            JsonVal::obj(vec![
                ("span", span_json(w.span.line, w.span.col)),
                ("message", JsonVal::Str(w.message.clone())),
            ])
        })
        .collect();

    let errors_json = report
        .errors
        .iter()
        .map(|e| {
            JsonVal::obj(vec![
                ("span", span_json(e.span.line, e.span.col)),
                ("message", JsonVal::Str(e.message.clone())),
            ])
        })
        .collect();

    let verified = report.errors.is_empty() && report.holes.is_empty();
    JsonVal::obj(vec![
        ("ok", JsonVal::Bool(true)),
        ("version", JsonVal::Str(env!("CARGO_PKG_VERSION").to_string())),
        ("stage", JsonVal::Str("pre-alpha".to_string())),
        ("verified", JsonVal::Bool(verified)),
        (
            "module",
            report
                .module_name
                .as_ref()
                .map(|m| JsonVal::Str(m.clone()))
                .unwrap_or(JsonVal::Null),
        ),
        (
            "imports",
            JsonVal::Arr(report.imports.iter().cloned().map(JsonVal::Str).collect()),
        ),
        ("type_defs", JsonVal::Arr(type_defs_json)),
        ("defs", JsonVal::Arr(defs_json)),
        ("theorems", JsonVal::Arr(thms_json)),
        ("holes", JsonVal::Arr(holes_json)),
        ("warnings", JsonVal::Arr(warnings_json)),
        ("errors", JsonVal::Arr(errors_json)),
    ])
    .to_json_string()
}

fn decode_w2_bits(mut v: &Val) -> Option<Vec<bool>> {
    let mut bits = Vec::new();
    loop {
        match v {
            Val::Fold(inner) => match inner.as_ref() {
                Val::Inl(u) if matches!(u.as_ref(), Val::Unit) => return Some(bits),
                Val::Inr(pair) => match pair.as_ref() {
                    Val::Pair(b, rest) => {
                        bits.push(val_to_bool(b)?);
                        v = rest;
                    }
                    _ => return None,
                },
                _ => return None,
            },
            _ => return None,
        }
    }
}

fn format_friendly_val(ty: &Ty, v: &Val) -> String {
    if *ty == Ty::One {
        return "()".to_string();
    }
    if *ty == ty_two() {
        return match val_to_bool(v) {
            Some(true) => "tt (true)".to_string(),
            Some(false) => "ff (false)".to_string(),
            None => v.to_string(),
        };
    }
    if *ty == ty_n1() {
        if let Some(n) = tally_to_nat(v) {
            return format!("{} (N1 tally)", n);
        }
    }
    if *ty == ty_w2() {
        if let Some(bits) = decode_w2_bits(v) {
            let bin: String = bits.iter().map(|&b| if b { '1' } else { '0' }).collect();
            return if bits.is_empty() {
                "[] (W2 empty, len=0)".to_string()
            } else {
                format!("0b{} (W2 len={})", bin, bits.len())
            };
        }
    }
    match (ty, v) {
        (Ty::Prod(a, b), Val::Pair(va, vb)) => {
            format!("({}, {})", format_friendly_val(a, va), format_friendly_val(b, vb))
        }
        (Ty::Sum(a, _), Val::Inl(va)) => format!("inl({})", format_friendly_val(a, va)),
        (Ty::Sum(_, b), Val::Inr(vb)) => format!("inr({})", format_friendly_val(b, vb)),
        _ => v.to_string(),
    }
}

fn dispatch(req_str: &str) -> String {
    let req = match parse_json(req_str) {
        Ok(v) => v,
        Err(e) => return err_json(&format!("invalid request JSON: {}", e)),
    };
    let op = match req.get("op").and_then(|v| v.as_str()) {
        Some(o) => o,
        None => return err_json("missing `op` field in request"),
    };

    match op {
        "ping" => JsonVal::obj(vec![
            ("ok", JsonVal::Bool(true)),
            ("engine", JsonVal::Str("polly-prover-wasm".to_string())),
            ("version", JsonVal::Str(env!("CARGO_PKG_VERSION").to_string())),
            ("stage", JsonVal::Str("pre-alpha".to_string())),
            ("kernel", JsonVal::Str("frozen-v0".to_string())),
        ])
        .to_json_string(),

        "inspect" => {
            let source = match req.get("source").and_then(|v| v.as_str()) {
                Some(s) => s,
                None => return err_json("missing `source`"),
            };
            let mut guard = session().lock().expect("session lock");
            let report = guard.get_or_inspect(source);
            format_inspect_json(report)
        }

        "goal_at" => {
            let source = match req.get("source").and_then(|v| v.as_str()) {
                Some(s) => s,
                None => return err_json("missing `source`"),
            };
            let uri = req
                .get("uri")
                .and_then(|v| v.as_str())
                .unwrap_or("file:///studio.polly");
            let line1 = match req.get("line").and_then(|v| v.as_usize()) {
                Some(l) => l,
                None => return err_json("missing `line`"),
            };
            let col1 = req.get("col").and_then(|v| v.as_usize()).unwrap_or(1);
            let line0 = line1.saturating_sub(1);
            let char0 = col1.saturating_sub(1);
            let mut guard = session().lock().expect("session lock");
            guard.ensure_lsp_doc(uri, source);
            let rpc_id = guard.next_rpc_id;
            guard.next_rpc_id += 1;
            let goal_req = JsonVal::obj(vec![
                ("jsonrpc", JsonVal::Str("2.0".to_string())),
                ("id", JsonVal::Int(rpc_id)),
                ("method", JsonVal::Str("polly/goalsAtPosition".to_string())),
                (
                    "params",
                    JsonVal::obj(vec![
                        (
                            "textDocument",
                            JsonVal::obj(vec![("uri", JsonVal::Str(uri.to_string()))]),
                        ),
                        (
                            "position",
                            JsonVal::obj(vec![
                                ("line", JsonVal::Int(line0 as i64)),
                                ("character", JsonVal::Int(char0 as i64)),
                            ]),
                        ),
                    ]),
                ),
            ]);
            let replies = guard.lsp.handle_message(&goal_req);
            if let Some(first) = replies.first() {
                if let Ok(parsed) = parse_json(first) {
                    if let Some(res) = parsed.get("result") {
                        return JsonVal::obj(vec![
                            ("ok", JsonVal::Bool(true)),
                            ("state", res.clone()),
                        ])
                        .to_json_string();
                    }
                }
            }
            JsonVal::obj(vec![
                ("ok", JsonVal::Bool(true)),
                (
                    "state",
                    JsonVal::obj(vec![
                        ("found", JsonVal::Bool(false)),
                        ("kind", JsonVal::Str("none".to_string())),
                    ]),
                ),
            ])
            .to_json_string()
        }

        "hover" => {
            let source = match req.get("source").and_then(|v| v.as_str()) {
                Some(s) => s,
                None => return err_json("missing `source`"),
            };
            let uri = req
                .get("uri")
                .and_then(|v| v.as_str())
                .unwrap_or("file:///studio.polly");
            let line = match req.get("line").and_then(|v| v.as_usize()) {
                Some(l) => l,
                None => return err_json("missing `line`"),
            };
            let character = match req.get("character").and_then(|v| v.as_usize()) {
                Some(c) => c,
                None => return err_json("missing `character`"),
            };
            let mut guard = session().lock().expect("session lock");
            guard.ensure_lsp_doc(uri, source);
            let rpc_id = guard.next_rpc_id;
            guard.next_rpc_id += 1;
            let hover_req = JsonVal::obj(vec![
                ("jsonrpc", JsonVal::Str("2.0".to_string())),
                ("id", JsonVal::Int(rpc_id)),
                ("method", JsonVal::Str("textDocument/hover".to_string())),
                (
                    "params",
                    JsonVal::obj(vec![
                        (
                            "textDocument",
                            JsonVal::obj(vec![("uri", JsonVal::Str(uri.to_string()))]),
                        ),
                        (
                            "position",
                            JsonVal::obj(vec![
                                ("line", JsonVal::Int(line as i64)),
                                ("character", JsonVal::Int(character as i64)),
                            ]),
                        ),
                    ]),
                ),
            ]);
            let replies = guard.lsp.handle_message(&hover_req);
            let mut contents = JsonVal::Null;
            if let Some(first) = replies.first() {
                if let Ok(parsed) = parse_json(first) {
                    if let Some(val) = parsed
                        .get("result")
                        .and_then(|r| r.get("contents"))
                        .and_then(|c| c.get("value"))
                        .and_then(|v| v.as_str())
                    {
                        contents = JsonVal::Str(val.to_string());
                    }
                }
            }
            JsonVal::obj(vec![("ok", JsonVal::Bool(true)), ("contents", contents)]).to_json_string()
        }

        "eval_expr" => {
            let source = match req.get("source").and_then(|v| v.as_str()) {
                Some(s) => s,
                None => return err_json("missing `source`"),
            };
            let expr = match req.get("expr").and_then(|v| v.as_str()) {
                Some(e) => e,
                None => return err_json("missing `expr`"),
            };
            match parse_and_elaborate_expr_in_str("<studio>", source, &[], &[], expr) {
                Ok((tm, ty)) => {
                    let val = eval_ktm(&[], &tm);
                    let cost = eval_cost(&[], &tm);
                    let vsize = val_size(&val);
                    let sp = format_mpoly_named(&size_poly(&tm), &[]);
                    let cp = format_mpoly_named(&cost_poly(&tm), &[]);
                    let friendly = format_friendly_val(&ty, &val);
                    JsonVal::obj(vec![
                        ("ok", JsonVal::Bool(true)),
                        ("type", JsonVal::Str(pretty_ty(&ty))),
                        ("value", JsonVal::Str(val.to_string())),
                        ("friendly", JsonVal::Str(friendly)),
                        ("val_size", JsonVal::Int(vsize as i64)),
                        ("cost_steps", JsonVal::Int(cost as i64)),
                        ("size_poly", JsonVal::Str(sp)),
                        ("cost_poly", JsonVal::Str(cp)),
                    ])
                    .to_json_string()
                }
                Err(e) => err_json(&e),
            }
        }

        "extract" => {
            let source = match req.get("source").and_then(|v| v.as_str()) {
                Some(s) => s,
                None => return err_json("missing `source`"),
            };
            let theorem = req
                .get("theorem")
                .and_then(|v| v.as_str())
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(str::to_string);
            let target = match req.get("target").and_then(|v| v.as_str()).unwrap_or("ir") {
                "ir" => TargetLang::Ir,
                "rust" | "rs" => TargetLang::Rust,
                "python" | "python3" | "py" => TargetLang::Python,
                "ocaml" | "ml" => TargetLang::OCaml,
                "lisp" | "common-lisp" | "cl" => TargetLang::Lisp,
                "haskell" | "hs" => TargetLang::Haskell,
                other => return err_json(&format!("unknown extraction target `{}`", other)),
            };
            let mode = match req.get("mode").and_then(|v| v.as_str()).unwrap_or("auto") {
                "auto" => ExtractionMode::Auto,
                "witness" | "pi2" => ExtractionMode::Witness,
                "kpt" => ExtractionMode::Kpt,
                other => return err_json(&format!("unknown extraction mode `{}`", other)),
            };
            let force_neg_trans = req
                .get("force_neg_trans")
                .and_then(|v| v.as_bool())
                .unwrap_or(false);

            let mut guard = session().lock().expect("session lock");
            let prog = match guard.get_or_load_program(source) {
                Ok(p) => p,
                Err(e) => return err_json(&e),
            };
            match extract_program_code(
                &prog.root_module,
                &prog.checked,
                prog.root_start_idx,
                theorem.as_deref(),
                mode,
                target,
                force_neg_trans,
            ) {
                Ok(code) => {
                    JsonVal::obj(vec![("ok", JsonVal::Bool(true)), ("code", JsonVal::Str(code))])
                        .to_json_string()
                }
                Err(e) => err_json(&e),
            }
        }

        "export_cert" => {
            let source = match req.get("source").and_then(|v| v.as_str()) {
                Some(s) => s,
                None => return err_json("missing `source`"),
            };
            let theorem = req
                .get("theorem")
                .and_then(|v| v.as_str())
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(str::to_string);
            let format = req.get("format").and_then(|v| v.as_str()).unwrap_or("rocq");

            let mut guard = session().lock().expect("session lock");
            let prog = match guard.get_or_load_program(source) {
                Ok(p) => p,
                Err(e) => return err_json(&e),
            };
            let total_entries = prog.entries.len();
            let sliced_owned;
            let entries_slice = if let Some(ref thm_name) = theorem {
                match slice_module_by_names(
                    &prog.entries,
                    prog.root_start_idx,
                    std::slice::from_ref(thm_name),
                ) {
                    Ok(v) => {
                        sliced_owned = v;
                        &sliced_owned[..]
                    }
                    Err(e) => return err_json(&e),
                }
            } else {
                &prog.entries[..]
            };
            let sliced_entries = entries_slice.len();
            let content = match format {
                "rocq" | "coq" => match export_module_to_rocq(&prog.root_module, entries_slice) {
                    Ok(s) => s,
                    Err(e) => return err_json(&e.to_string()),
                },
                "sexpr" => print_module(&prog.root_module, entries_slice),
                other => return err_json(&format!("unknown certificate format `{}`", other)),
            };
            JsonVal::obj(vec![
                ("ok", JsonVal::Bool(true)),
                ("format", JsonVal::Str(format.to_string())),
                ("root_module", JsonVal::Str(prog.root_module.clone())),
                ("sliced_entries", JsonVal::Int(sliced_entries as i64)),
                ("total_entries", JsonVal::Int(total_entries as i64)),
                ("content", JsonVal::Str(content)),
            ])
            .to_json_string()
        }

        other => err_json(&format!("unknown op `{}`", other)),
    }
}

/// Process a UTF-8 JSON request in linear memory and store the JSON reply in the result buffer.
///
/// # Safety
/// `req_ptr` must point to `req_len` readable UTF-8 bytes allocated in linear memory.
#[no_mangle]
pub unsafe extern "C" fn polly_call(req_ptr: *const u8, req_len: usize) -> usize {
    let slice = if req_ptr.is_null() || req_len == 0 {
        &[][..]
    } else {
        std::slice::from_raw_parts(req_ptr, req_len)
    };
    let reply = match std::str::from_utf8(slice) {
        Ok(req_str) => dispatch(req_str),
        Err(e) => err_json(&format!("non-UTF8 request payload: {}", e)),
    };
    let bytes = reply.into_bytes();
    let len = bytes.len();
    let mut guard = result_buf().lock().expect("result lock");
    *guard = bytes;
    len
}
