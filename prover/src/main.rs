//! CLI entrypoint `polly` for kernel checking, Rocq export, evaluation, and polynomial bounds.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

use polly_prover::extract::{extract_program_code, ExtractionMode, TargetLang};
use polly_prover::format::{
    format_check_report_json, parse_ktm, parse_module, parse_sexpr, parse_ty_list, print_kfm,
    print_module,
};
use polly_prover::kernel::{check_module, infer_ktype, is_delta0, wf_ctx, KTm, Ty};
use polly_prover::lsp::{run_stdio_lsp, JsonVal};
use polly_prover::rocq_bridge::{
    default_rocq_theories_dir, export_module_to_rocq, slice_module_by_names, verify_with_coqc,
};
use polly_prover::semantics::{
    cost_poly, eval_cost, eval_delta0_fm, eval_ktm, eval_mpoly, format_mpoly_named, size_poly,
    tally_to_nat, val_size,
};
use polly_prover::surface::pretty::{pretty_kfm, pretty_ty};
use polly_prover::surface::{
    inspect_polly_file, load_and_elaborate_polly_file, parse_and_elaborate_expr,
    parse_and_elaborate_expr_in_file, suggest_hole_scaffolds, LoadedProgram,
};

fn usage() -> &'static str {
    "\
polly 0.1.0-alpha (Polly v0.1 — experimental pre-alpha/alpha prerelease; frozen v0 Layer 1 kernel)
Multi-Sorted Bounded Arithmetic Prover (Kernel, Surface, LSP & Rocq Bridge)

USAGE:
  polly check <file.(polly|sexpr)> [-I <dir>]... [--compact] [--raw-sexpr] [--report-json]
  polly inspect <file.polly> [-I <dir>]... [--holes-only] [--errors-only] [--theorem <name>] [--hole <label>] [--raw-sexpr] [--json]
  polly elaborate <file.polly> [-I <dir>]... [-o <out.sexpr>]
  polly export-rocq <file.(polly|sexpr)> [-I <dir>]... [--theorem <name>]... [-o <out.v>] [--verify] [--rocq-theories <dir>]
  polly extract <file.(polly|sexpr)> [-I <dir>]... [--theorem <name>] [--mode (auto|witness|kpt)] [--target (rust|python|ocaml|lisp|haskell|ir)] [--force-neg-trans] [-o <out_file>]
  polly eval (<file.(polly|sexpr)> [--expr <term>] | --expr <term>) [-I <dir>]... [--ctx \"(<ty>...)\"]
  polly bounds (<file.(polly|sexpr)> [--def <name> | --expr <term>] | --expr <term>) [-I <dir>]... [--ctx \"(<ty>...)\"] [--json]
  polly lsp [-I <dir>]...
  polly --version | -V | version
"
}

fn die(msg: &str) -> ! {
    eprintln!("error: {}", msg);
    process::exit(1);
}

fn load_program_from_file(path: &str, search_dirs: &[PathBuf]) -> Result<LoadedProgram, String> {
    let p = Path::new(path);
    let src = fs::read_to_string(p).map_err(|e| format!("read `{}`: {}", path, e))?;
    if path.ends_with(".polly") {
        let p_owned = p.to_path_buf();
        let dirs_owned = search_dirs.to_vec();
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(64 * 1024 * 1024)
                .spawn_scoped(s, || load_and_elaborate_polly_file(&p_owned, &dirs_owned))
                .expect("spawn elaboration thread")
                .join()
                .expect("elaboration thread panicked")
        })
    } else if path.ends_with(".sexpr") || src.trim_start().starts_with('(') {
        let (mod_name, entries) = parse_module(&src)?;
        let checked = std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(64 * 1024 * 1024)
                .spawn_scoped(s, || check_module(&entries))
                .expect("spawn kernel check thread")
                .join()
                .expect("kernel check panicked")
        })
        .map_err(|e| e.to_string())?;
        Ok(LoadedProgram {
            root_module: mod_name,
            entries,
            checked,
            root_start_idx: 0,
        })
    } else {
        let p_owned = p.to_path_buf();
        let dirs_owned = search_dirs.to_vec();
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(64 * 1024 * 1024)
                .spawn_scoped(s, || load_and_elaborate_polly_file(&p_owned, &dirs_owned))
                .expect("spawn elaboration thread")
                .join()
                .expect("elaboration thread panicked")
        })
    }
}

fn parse_expr_auto(ctx: &[Ty], expr_src: &str) -> Result<KTm, String> {
    if let Ok(sx) = parse_sexpr(expr_src) {
        if let Ok(tm) = parse_ktm(&sx) {
            return Ok(tm);
        }
    }
    let (tm, _) = parse_and_elaborate_expr(ctx, expr_src).map_err(|e| e.to_string())?;
    Ok(tm)
}

fn cmd_check(args: &[String]) {
    let mut file: Option<&str> = None;
    let mut report_json = false;
    let mut compact = false;
    let mut raw_sexpr = false;
    let mut include_dirs: Vec<PathBuf> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--report-json" => report_json = true,
            "--compact" => compact = true,
            "--raw-sexpr" => raw_sexpr = true,
            "-I" | "--include" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing directory after `-I`"));
                include_dirs.push(PathBuf::from(val));
            }
            a if a.starts_with('-') => die(&format!("unknown option `{}` for `check`", a)),
            a => {
                if file.is_none() {
                    file = Some(a);
                } else {
                    die("unexpected extra positional argument for `check`");
                }
            }
        }
        i += 1;
    }
    let path = file.unwrap_or_else(|| die("missing <file.(polly|sexpr)> for `check`"));
    let prog = load_program_from_file(path, &include_dirs).unwrap_or_else(|e| die(&e));
    let is_polly = path.ends_with(".polly");

    if report_json {
        println!(
            "{}",
            format_check_report_json(&prog.root_module, &prog.checked)
        );
    } else if compact {
        let mut max_fp = polly_prover::kernel::Footprint::mu_ipv();
        for thm in &prog.checked {
            max_fp = max_fp.join(thm.actual_footprint);
        }
        println!(
            "OK: module `{}` verified ({} theorem(s), max footprint: {})",
            prog.root_module,
            prog.checked.len(),
            polly_prover::surface::pretty::pretty_footprint(max_fp)
        );
    } else {
        println!(
            "module `{}`: {} theorem(s) OK",
            prog.root_module,
            prog.checked.len()
        );
        for (idx, thm) in prog.checked.iter().enumerate() {
            let goal_str = if is_polly && !raw_sexpr {
                let names: Vec<String> = (0..thm.ctx.len()).map(|k| format!("x{}", k)).collect();
                pretty_kfm(&names, &thm.goal)
            } else {
                print_kfm(&thm.goal)
            };
            println!(
                "  [{}] {} : {} (actual={}, exported={})",
                idx,
                thm.name,
                goal_str,
                polly_prover::surface::pretty::pretty_footprint(thm.actual_footprint),
                polly_prover::surface::pretty::pretty_footprint(thm.exported_footprint)
            );
        }
    }
}

fn cmd_elaborate(args: &[String]) {
    let mut file: Option<&str> = None;
    let mut out_file: Option<&str> = None;
    let mut include_dirs: Vec<PathBuf> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" | "--out" => {
                i += 1;
                let val = args.get(i).unwrap_or_else(|| die("missing path after `-o`"));
                out_file = Some(val.as_str());
            }
            "-I" | "--include" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing directory after `-I`"));
                include_dirs.push(PathBuf::from(val));
            }
            a if a.starts_with('-') => die(&format!("unknown option `{}` for `elaborate`", a)),
            a => {
                if file.is_none() {
                    file = Some(a);
                } else {
                    die("unexpected extra positional argument for `elaborate`");
                }
            }
        }
        i += 1;
    }

    let path = file.unwrap_or_else(|| die("missing <file.polly> for `elaborate`"));
    let p_owned = PathBuf::from(path);
    let dirs_owned = include_dirs;
    let prog = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn_scoped(s, || load_and_elaborate_polly_file(&p_owned, &dirs_owned))
            .expect("spawn elaboration thread")
            .join()
            .expect("elaboration thread panicked")
    })
    .unwrap_or_else(|e| die(&e));
    let printed = print_module(&prog.root_module, &prog.entries);

    if let Some(out_path) = out_file {
        fs::write(out_path, format!("{}\n", printed))
            .unwrap_or_else(|e| die(&format!("write `{}`: {}", out_path, e)));
        println!("wrote elaborated module to {}", out_path);
    } else {
        println!("{}", printed);
    }
}

fn cmd_export_rocq(args: &[String]) {
    let mut file: Option<&str> = None;
    let mut out_file: Option<&str> = None;
    let mut verify = false;
    let mut theories_dir: Option<PathBuf> = None;
    let mut include_dirs: Vec<PathBuf> = Vec::new();
    let mut theorems: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" | "--out" => {
                i += 1;
                let val = args.get(i).unwrap_or_else(|| die("missing path after `-o`"));
                out_file = Some(val.as_str());
            }
            "-I" | "--include" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing directory after `-I`"));
                include_dirs.push(PathBuf::from(val));
            }
            "--theorem" | "-t" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing theorem name after `--theorem`"));
                theorems.push(val.clone());
            }
            "--verify" => verify = true,
            "--rocq-theories" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing path after `--rocq-theories`"));
                theories_dir = Some(PathBuf::from(val));
            }
            a if a.starts_with('-') => die(&format!("unknown option `{}` for `export-rocq`", a)),
            a => {
                if file.is_none() {
                    file = Some(a);
                } else {
                    die("unexpected extra positional argument for `export-rocq`");
                }
            }
        }
        i += 1;
    }

    let path = file.unwrap_or_else(|| die("missing <file.(polly|sexpr)> for `export-rocq`"));
    let prog = load_program_from_file(path, &include_dirs).unwrap_or_else(|e| die(&e));
    let sliced_owned;
    let export_entries = if theorems.is_empty() {
        &prog.entries[..]
    } else {
        sliced_owned = slice_module_by_names(&prog.entries, prog.root_start_idx, &theorems)
            .unwrap_or_else(|e| die(&e));
        &sliced_owned[..]
    };
    let rocq_src = export_module_to_rocq(&prog.root_module, export_entries)
        .unwrap_or_else(|e| die(&e.to_string()));

    if let Some(out_path) = out_file {
        fs::write(out_path, &rocq_src)
            .unwrap_or_else(|e| die(&format!("write `{}`: {}", out_path, e)));
        println!("wrote Rocq certificate to {}", out_path);
    } else if !verify {
        print!("{}", rocq_src);
    }

    if verify {
        let dir = theories_dir.unwrap_or_else(default_rocq_theories_dir);
        let coqc_out = verify_with_coqc(&rocq_src, &dir).unwrap_or_else(|e| die(&e));
        println!("coqc verification passed (`{}`):", dir.display());
        print!("{}", coqc_out);
    }
}

fn parse_eval_or_bounds_args(args: &[String]) -> (Option<&str>, Option<&str>, Vec<Ty>, Vec<PathBuf>) {
    let mut file: Option<&str> = None;
    let mut expr: Option<&str> = None;
    let mut ctx_str: Option<&str> = None;
    let mut include_dirs: Vec<PathBuf> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--expr" => {
                i += 1;
                expr = Some(
                    args.get(i)
                        .unwrap_or_else(|| die("missing expression after `--expr`"))
                        .as_str(),
                );
            }
            "--ctx" => {
                i += 1;
                ctx_str = Some(
                    args.get(i)
                        .unwrap_or_else(|| die("missing context list after `--ctx`"))
                        .as_str(),
                );
            }
            "-I" | "--include" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing directory after `-I`"));
                include_dirs.push(PathBuf::from(val));
            }
            a if a.starts_with('-') => die(&format!("unknown option `{}`", a)),
            a => {
                if file.is_none() {
                    file = Some(a);
                } else {
                    die("unexpected extra positional argument");
                }
            }
        }
        i += 1;
    }

    let ctx = if let Some(cs) = ctx_str {
        let sx = parse_sexpr(cs).unwrap_or_else(|e| die(&e));
        let tys = parse_ty_list(&sx).unwrap_or_else(|e| die(&e));
        if !wf_ctx(&tys) {
            die("context contains non-closed types");
        }
        tys
    } else {
        Vec::new()
    };

    (file, expr, ctx, include_dirs)
}

fn cmd_eval(args: &[String]) {
    let (file, expr, ctx, include_dirs) = parse_eval_or_bounds_args(args);
    if let Some(expr_src) = expr {
        if !ctx.is_empty() {
            die("`eval --expr` evaluates closed terms in an empty environment");
        }
        let (tm, ty) = if let Some(path) = file {
            if !path.ends_with(".polly") {
                die("`eval <file> --expr <term>` requires a `.polly` module file");
            }
            parse_and_elaborate_expr_in_file(Path::new(path), &include_dirs, &[], expr_src)
                .unwrap_or_else(|e| die(&e))
        } else {
            let tm = parse_expr_auto(&[], expr_src).unwrap_or_else(|e| die(&e));
            let ty = infer_ktype(&[], &tm)
                .unwrap_or_else(|| die("expression does not typecheck in empty ctx"));
            (tm, ty)
        };
        let val = eval_ktm(&[], &tm);
        let cost = eval_cost(&[], &tm);
        let size = val_size(&val);
        println!("type:  {}", ty);
        if let Some(n) = tally_to_nat(&val) {
            println!("value: {} (tally numeral, |v|={})", n, size);
        } else {
            println!("value: {} (|v|={})", val, size);
        }
        println!("cost:  {} step(s)", cost);
        return;
    }

    let path = file.unwrap_or_else(|| die("provide either <file.(polly|sexpr)> or --expr <term>"));
    let src = fs::read_to_string(path).unwrap_or_else(|e| die(&format!("read `{}`: {}", path, e)));
    if path.ends_with(".polly") {
        let prog = load_program_from_file(path, &include_dirs).unwrap_or_else(|e| die(&e));
        println!("evaluating closed Delta^sub_0 theorems in module `{}`:", prog.root_module);
        for thm in &prog.checked {
            if thm.ctx.is_empty() && is_delta0(&thm.goal) {
                let res = eval_delta0_fm(&thm.ctx, &[], &thm.goal).unwrap_or_else(|e| die(&e));
                println!("  {} -> {}", thm.name, res);
            } else {
                println!(
                    "  {} (ctx len {}, non-closed or non-Delta0: skipped standard-model eval)",
                    thm.name,
                    thm.ctx.len()
                );
            }
        }
        return;
    }

    if let Ok((mod_name, entries)) = parse_module(&src) {
        let checked = check_module(&entries).unwrap_or_else(|e| die(&e.to_string()));
        println!("evaluating closed Delta^sub_0 theorems in module `{}`:", mod_name);
        for thm in &checked {
            if thm.ctx.is_empty() && is_delta0(&thm.goal) {
                let res = eval_delta0_fm(&thm.ctx, &[], &thm.goal).unwrap_or_else(|e| die(&e));
                println!("  {} -> {}", thm.name, res);
            } else {
                println!(
                    "  {} (ctx len {}, non-closed or non-Delta0: skipped standard-model eval)",
                    thm.name,
                    thm.ctx.len()
                );
            }
        }
    } else {
        if !ctx.is_empty() {
            die("`eval` on term files expects closed terms");
        }
        let tm = parse_expr_auto(&[], &src).unwrap_or_else(|e| die(&e));
        let ty = infer_ktype(&[], &tm).unwrap_or_else(|| die("term does not typecheck in empty ctx"));
        let val = eval_ktm(&[], &tm);
        let cost = eval_cost(&[], &tm);
        println!("type:  {}", ty);
        println!("value: {} (|v|={})", val, val_size(&val));
        println!("cost:  {} step(s)", cost);
    }
}

fn span_json(line: usize, col: usize) -> JsonVal {
    JsonVal::obj(vec![
        ("line", JsonVal::Int(line as i64)),
        ("col", JsonVal::Int(col as i64)),
    ])
}

fn cmd_inspect(args: &[String]) {
    let mut file: Option<&str> = None;
    let mut as_json = false;
    let mut holes_only = false;
    let mut errors_only = false;
    let mut raw_sexpr = false;
    let mut theorem_filter: Option<String> = None;
    let mut hole_filter: Option<String> = None;
    let mut include_dirs: Vec<PathBuf> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" | "--report-json" => as_json = true,
            "--holes-only" => holes_only = true,
            "--errors-only" => errors_only = true,
            "--raw-sexpr" => raw_sexpr = true,
            "--theorem" | "-t" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing theorem name after `--theorem`"));
                theorem_filter = Some(val.clone());
            }
            "--hole" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing hole label after `--hole`"));
                hole_filter = Some(val.strip_prefix('?').unwrap_or(val).to_string());
            }
            "-I" | "--include" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing directory after `-I`"));
                include_dirs.push(PathBuf::from(val));
            }
            a if a.starts_with('-') => die(&format!("unknown option `{}` for `inspect`", a)),
            a => {
                if file.is_none() {
                    file = Some(a);
                } else {
                    die("unexpected extra positional argument for `inspect`");
                }
            }
        }
        i += 1;
    }
    let path = file.unwrap_or_else(|| die("missing <file.polly> for `inspect`"));
    let report = inspect_polly_file(Path::new(path), &include_dirs).unwrap_or_else(|e| die(&e));

    let filtered_theorems: Vec<_> = report
        .theorems
        .iter()
        .filter(|t| theorem_filter.as_deref().map_or(true, |tf| t.name == tf))
        .collect();
    let filtered_holes: Vec<_> = report
        .holes
        .iter()
        .filter(|h| theorem_filter.as_deref().map_or(true, |tf| h.theorem_name == tf))
        .filter(|h| {
            hole_filter
                .as_deref()
                .map_or(true, |hf| h.label.as_deref() == Some(hf))
        })
        .collect();
    let filtered_warnings: Vec<_> = report
        .warnings
        .iter()
        .filter(|w| {
            theorem_filter
                .as_deref()
                .map_or(true, |tf| w.message.contains(&format!("theorem `{}`", tf)))
        })
        .collect();
    let lean_holes = holes_only || hole_filter.is_some();

    if as_json {
        let type_defs_json = if errors_only || lean_holes || theorem_filter.is_some() {
            Vec::new()
        } else {
            report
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
                .collect()
        };
        let defs_json = if errors_only || lean_holes || theorem_filter.is_some() {
            Vec::new()
        } else {
            report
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
                .collect()
        };
        let thms_json = if errors_only || lean_holes {
            Vec::new()
        } else {
            filtered_theorems
                .iter()
                .map(|t| {
                    let mut fields = vec![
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
                                    JsonVal::Str(polly_prover::surface::pretty::pretty_footprint(
                                        fp,
                                    ))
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
                    ];
                    if raw_sexpr {
                        fields.push(("raw_goal", JsonVal::Str(print_kfm(&t.goal))));
                    }
                    JsonVal::obj(fields)
                })
                .collect()
        };
        let holes_json = if errors_only {
            Vec::new()
        } else {
            filtered_holes
                .iter()
                .map(|hole| {
                    let db_names: Vec<String> =
                        hole.context.iter().rev().map(|(n, _)| n.clone()).collect();
                    let scaffolds_json = suggest_hole_scaffolds(hole)
                        .into_iter()
                        .map(|sc| {
                            JsonVal::obj(vec![
                                ("label", JsonVal::Str(sc.label)),
                                ("snippet", JsonVal::Str(sc.snippet)),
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
                                            (
                                                "formula",
                                                JsonVal::Str(pretty_kfm(&db_names, hfm)),
                                            ),
                                        ])
                                    })
                                    .collect(),
                            ),
                        ),
                        (
                            "goal",
                            JsonVal::Str(pretty_kfm(&db_names, &hole.goal)),
                        ),
                        ("formatted", JsonVal::Str(hole.formatted.clone())),
                        ("scaffolds", JsonVal::Arr(scaffolds_json)),
                    ])
                })
                .collect()
        };
        let warnings_json = if errors_only || lean_holes {
            Vec::new()
        } else {
            filtered_warnings
                .iter()
                .map(|w| {
                    JsonVal::obj(vec![
                        ("span", span_json(w.span.line, w.span.col)),
                        ("message", JsonVal::Str(w.message.clone())),
                    ])
                })
                .collect()
        };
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
        let obj = JsonVal::obj(vec![
            ("version", JsonVal::Str(env!("CARGO_PKG_VERSION").to_string())),
            ("stage", JsonVal::Str("pre-alpha".to_string())),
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
            (
                "ok",
                JsonVal::Bool(report.errors.is_empty() && report.holes.is_empty()),
            ),
        ]);
        println!("{}", obj.to_json_string());
    } else if errors_only {
        if report.errors.is_empty() {
            println!("0 errors.");
        } else {
            for e in &report.errors {
                eprintln!("error:{}:{}: {}", e.span.line, e.span.col, e.message);
            }
        }
    } else if lean_holes {
        if filtered_holes.is_empty() && report.errors.is_empty() {
            println!("0 open goal holes.");
        }
        for h in &filtered_holes {
            println!("{}", h.formatted);
        }
        for e in &report.errors {
            eprintln!("error:{}:{}: {}", e.span.line, e.span.col, e.message);
        }
    } else {
        println!(
            "module `{}` (types={}, defs={}, theorems={}, holes={}, errors={})",
            report.module_name.as_deref().unwrap_or("<parse-error>"),
            report.type_defs.len(),
            report.defs.len(),
            filtered_theorems.len(),
            filtered_holes.len(),
            report.errors.len()
        );
        if theorem_filter.is_none() {
            for d in &report.defs {
                let kw = if d.is_rec_def { "rec def" } else { "def" };
                let synth = if d.synthesized_theorems.is_empty() {
                    String::new()
                } else {
                    format!(" [synthesized: {}]", d.synthesized_theorems.join(", "))
                };
                println!(
                    "  {} {} : {} | size: {} | cost: {}{}",
                    kw,
                    d.name,
                    pretty_ty(&d.ret_ty),
                    d.size_poly,
                    d.cost_poly,
                    synth
                );
            }
        }
        for t in &filtered_theorems {
            println!(
                "  theorem [{}] {} : {} [exported={}, d0={}, pi2={}, kpt={}, holes={}]",
                t.exported_theory.theory_name(),
                t.name,
                t.goal_pretty,
                t.exported_theory.theory_name(),
                t.is_delta0_goal,
                t.extractable_pi2,
                t.extractable_kpt,
                t.has_holes
            );
            if raw_sexpr {
                println!("    raw_goal: {}", print_kfm(&t.goal));
            }
            if let Some(hint) = &t.footprint_hint {
                println!("    hint: {}", hint);
            }
        }
        for h in &filtered_holes {
            println!("{}", h.formatted);
        }
        for w in &filtered_warnings {
            println!("warning:{}:{}: {}", w.span.line, w.span.col, w.message);
        }
        for e in &report.errors {
            eprintln!("error:{}:{}: {}", e.span.line, e.span.col, e.message);
        }
    }

    if !report.errors.is_empty() {
        process::exit(1);
    }
}

fn cmd_bounds(args: &[String]) {
    let mut file: Option<&str> = None;
    let mut expr: Option<&str> = None;
    let mut def_name: Option<&str> = None;
    let mut ctx_str: Option<&str> = None;
    let mut as_json = false;
    let mut include_dirs: Vec<PathBuf> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--expr" => {
                i += 1;
                expr = Some(
                    args.get(i)
                        .unwrap_or_else(|| die("missing expression after `--expr`"))
                        .as_str(),
                );
            }
            "--def" => {
                i += 1;
                def_name = Some(
                    args.get(i)
                        .unwrap_or_else(|| die("missing definition name after `--def`"))
                        .as_str(),
                );
            }
            "--ctx" => {
                i += 1;
                ctx_str = Some(
                    args.get(i)
                        .unwrap_or_else(|| die("missing context list after `--ctx`"))
                        .as_str(),
                );
            }
            "--json" => as_json = true,
            "-I" | "--include" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing directory after `-I`"));
                include_dirs.push(PathBuf::from(val));
            }
            a if a.starts_with('-') => die(&format!("unknown option `{}` for `bounds`", a)),
            a => {
                if file.is_none() {
                    file = Some(a);
                } else {
                    die("unexpected extra positional argument for `bounds`");
                }
            }
        }
        i += 1;
    }

    let ctx = if let Some(cs) = ctx_str {
        let sx = parse_sexpr(cs).unwrap_or_else(|e| die(&e));
        let tys = parse_ty_list(&sx).unwrap_or_else(|e| die(&e));
        if !wf_ctx(&tys) {
            die("context contains non-closed types");
        }
        tys
    } else {
        Vec::new()
    };

    if let Some(path) = file {
        if path.ends_with(".polly") {
            if let Some(expr_src) = expr {
                let (tm, ty) =
                    parse_and_elaborate_expr_in_file(Path::new(path), &include_dirs, &ctx, expr_src)
                        .unwrap_or_else(|e| die(&e));
                let sp = size_poly(&tm);
                let cp = cost_poly(&tm);
                if as_json {
                    let mut fields = vec![
                        ("type", JsonVal::Str(ty.to_string())),
                        ("size_poly", JsonVal::Str(format_mpoly_named(&sp, &[]))),
                        ("cost_poly", JsonVal::Str(format_mpoly_named(&cp, &[]))),
                    ];
                    if ctx.is_empty() {
                        let val = eval_ktm(&[], &tm);
                        let cost = eval_cost(&[], &tm);
                        let size = val_size(&val);
                        fields.push(("closed_size", JsonVal::Int(size as i64)));
                        fields.push(("size_bound", JsonVal::Int(eval_mpoly(&[], &sp) as i64)));
                        fields.push(("closed_cost", JsonVal::Int(cost as i64)));
                        fields.push(("cost_bound", JsonVal::Int(eval_mpoly(&[], &cp) as i64)));
                    }
                    println!("{}", JsonVal::obj(fields).to_json_string());
                } else {
                    println!("type:      {}", ty);
                    println!("size_poly: {}", sp);
                    println!("cost_poly: {}", cp);
                    if ctx.is_empty() {
                        let val = eval_ktm(&[], &tm);
                        let cost = eval_cost(&[], &tm);
                        let size = val_size(&val);
                        println!(
                            "closed check: |val|={} <= {}, cost={} <= {}",
                            size,
                            eval_mpoly(&[], &sp),
                            cost,
                            eval_mpoly(&[], &cp)
                        );
                    }
                }
                return;
            }

            if !ctx.is_empty() {
                die("`--ctx` cannot be used without `--expr` when inspecting `.polly` definitions");
            }
            let report =
                inspect_polly_file(Path::new(path), &include_dirs).unwrap_or_else(|e| die(&e));
            if !report.errors.is_empty() {
                let msgs: Vec<String> = report
                    .errors
                    .iter()
                    .map(|e| format!("{}:{}: {}", e.span.line, e.span.col, e.message))
                    .collect();
                die(&msgs.join("; "));
            }
            let selected: Vec<_> = if let Some(target) = def_name {
                let found: Vec<_> = report
                    .defs
                    .iter()
                    .filter(|d| d.name == target)
                    .collect();
                if found.is_empty() {
                    die(&format!("definition `{}` not found in `{}`", target, path));
                }
                found
            } else {
                report.defs.iter().collect()
            };

            if as_json {
                let defs_json = selected
                    .iter()
                    .map(|d| {
                        JsonVal::obj(vec![
                            ("name", JsonVal::Str(d.name.clone())),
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
                        ])
                    })
                    .collect();
                let obj = JsonVal::obj(vec![
                    (
                        "module",
                        report
                            .module_name
                            .as_ref()
                            .map(|m| JsonVal::Str(m.clone()))
                            .unwrap_or(JsonVal::Null),
                    ),
                    ("defs", JsonVal::Arr(defs_json)),
                ]);
                println!("{}", obj.to_json_string());
            } else {
                for d in selected {
                    let kw = if d.is_rec_def { "rec def" } else { "def" };
                    println!(
                        "{} {} : {} | size_poly: {} | cost_poly: {}",
                        kw,
                        d.name,
                        pretty_ty(&d.ret_ty),
                        d.size_poly,
                        d.cost_poly
                    );
                }
            }
            return;
        }
    }

    if def_name.is_some() {
        die("`--def` requires a `.polly` file path");
    }

    let tm_src = if let Some(expr_src) = expr {
        expr_src.to_string()
    } else {
        let path = file.unwrap_or_else(|| die("provide <file.(polly|sexpr)> or --expr <term>"));
        fs::read_to_string(path).unwrap_or_else(|e| die(&format!("read `{}`: {}", path, e)))
    };

    let tm = parse_expr_auto(&ctx, &tm_src).unwrap_or_else(|e| die(&e));
    let ty = infer_ktype(&ctx, &tm).unwrap_or_else(|| die("term does not typecheck in given context"));
    let sp = size_poly(&tm);
    let cp = cost_poly(&tm);

    if as_json {
        let mut fields = vec![
            ("type", JsonVal::Str(ty.to_string())),
            ("size_poly", JsonVal::Str(sp.to_string())),
            ("cost_poly", JsonVal::Str(cp.to_string())),
        ];
        if ctx.is_empty() {
            let val = eval_ktm(&[], &tm);
            let cost = eval_cost(&[], &tm);
            let size = val_size(&val);
            fields.push(("closed_size", JsonVal::Int(size as i64)));
            fields.push(("size_bound", JsonVal::Int(eval_mpoly(&[], &sp) as i64)));
            fields.push(("closed_cost", JsonVal::Int(cost as i64)));
            fields.push(("cost_bound", JsonVal::Int(eval_mpoly(&[], &cp) as i64)));
        }
        println!("{}", JsonVal::obj(fields).to_json_string());
    } else {
        println!("type:      {}", ty);
        println!("size_poly: {}", sp);
        println!("cost_poly: {}", cp);
        if ctx.is_empty() {
            let val = eval_ktm(&[], &tm);
            let cost = eval_cost(&[], &tm);
            let size = val_size(&val);
            println!(
                "closed check: |val|={} <= {}, cost={} <= {}",
                size,
                eval_mpoly(&[], &sp),
                cost,
                eval_mpoly(&[], &cp)
            );
        }
    }
}

fn cmd_extract(args: &[String]) {
    let mut file: Option<&str> = None;
    let mut theorem: Option<&str> = None;
    let mut mode = ExtractionMode::Auto;
    let mut target = TargetLang::Rust;
    let mut force_neg_trans = false;
    let mut out_file: Option<&str> = None;
    let mut include_dirs: Vec<PathBuf> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--theorem" | "-t" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing theorem name after `--theorem`"));
                theorem = Some(val.as_str());
            }
            "--mode" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing mode after `--mode`"));
                mode = match val.as_str() {
                    "auto" => ExtractionMode::Auto,
                    "witness" => ExtractionMode::Witness,
                    "kpt" => ExtractionMode::Kpt,
                    other => die(&format!("unknown `--mode {}` (expected auto|witness|kpt)", other)),
                };
            }
            "--target" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing target after `--target`"));
                target = match val.as_str() {
                    "rust" | "rs" => TargetLang::Rust,
                    "python" | "py" => TargetLang::Python,
                    "ocaml" | "ml" => TargetLang::OCaml,
                    "lisp" | "common-lisp" | "cl" => TargetLang::Lisp,
                    "haskell" | "hs" => TargetLang::Haskell,
                    "ir" => TargetLang::Ir,
                    other => die(&format!(
                        "unknown `--target {}` (expected rust|python|ocaml|lisp|haskell|ir)",
                        other
                    )),
                };
            }
            "--force-neg-trans" => {
                force_neg_trans = true;
            }
            "-o" | "--out" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing output path after `-o`"));
                out_file = Some(val.as_str());
            }
            "-I" | "--include" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing directory after `-I`"));
                include_dirs.push(PathBuf::from(val));
            }
            a if a.starts_with('-') => die(&format!("unknown option `{}` for `extract`", a)),
            a => {
                if file.is_none() {
                    file = Some(a);
                } else {
                    die("unexpected extra positional argument for `extract`");
                }
            }
        }
        i += 1;
    }

    let path = file.unwrap_or_else(|| die("missing <file.(polly|sexpr)> for `extract`"));
    let prog = load_program_from_file(path, &include_dirs).unwrap_or_else(|e| die(&e));

    let rendered = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn_scoped(s, || {
                extract_program_code(
                    &prog.root_module,
                    &prog.checked,
                    prog.root_start_idx,
                    theorem,
                    mode,
                    target,
                    force_neg_trans,
                )
            })
            .expect("spawn extraction thread")
            .join()
            .expect("extraction panicked")
    })
    .unwrap_or_else(|e| die(&e));

    if let Some(out_path) = out_file {
        fs::write(out_path, &rendered)
            .unwrap_or_else(|e| die(&format!("write `{}`: {}", out_path, e)));
        println!(
            "extracted module `{}` to `{}` ({} bytes)",
            prog.root_module,
            out_path,
            rendered.len()
        );
    } else {
        print!("{}", rendered);
    }
}

fn cmd_lsp(args: &[String]) {
    let mut include_dirs: Vec<PathBuf> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-I" | "--include" => {
                i += 1;
                let val = args
                    .get(i)
                    .unwrap_or_else(|| die("missing directory after `-I`"));
                include_dirs.push(PathBuf::from(val));
            }
            a => die(&format!("unknown option `{}` for `lsp`", a)),
        }
        i += 1;
    }
    let code = run_stdio_lsp(include_dirs);
    if code != 0 {
        process::exit(code);
    }
}

fn cli_main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprint!("{}", usage());
        process::exit(1);
    }
    match args[1].as_str() {
        "check" => cmd_check(&args[2..]),
        "inspect" => cmd_inspect(&args[2..]),
        "elaborate" => cmd_elaborate(&args[2..]),
        "export-rocq" => cmd_export_rocq(&args[2..]),
        "extract" => cmd_extract(&args[2..]),
        "eval" => cmd_eval(&args[2..]),
        "bounds" => cmd_bounds(&args[2..]),
        "lsp" => cmd_lsp(&args[2..]),
        "-V" | "--version" | "version" => {
            println!(
                "polly {} (Polly v0.1 — experimental pre-alpha/alpha prerelease; frozen v0 Layer 1 kernel)",
                env!("CARGO_PKG_VERSION")
            );
        }
        "-h" | "--help" | "help" => print!("{}", usage()),
        other => {
            eprintln!("error: unknown subcommand `{}`\n\n{}", other, usage());
            process::exit(1);
        }
    }
}

fn main() {
    let handle = std::thread::Builder::new()
        .name("polly-main".to_string())
        .stack_size(64 * 1024 * 1024)
        .spawn(cli_main)
        .expect("failed to spawn polly main thread");
    if let Err(payload) = handle.join() {
        std::panic::resume_unwind(payload);
    }
}
