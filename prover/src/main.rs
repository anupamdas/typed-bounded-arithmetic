//! CLI entrypoint `mupv` for kernel checking, Rocq export, evaluation, and polynomial bounds.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process;

use mupv_prover::extract::{extract_module_code, ExtractionMode, TargetLang};
use mupv_prover::format::{
    format_check_report_json, parse_ktm, parse_module, parse_sexpr, parse_ty_list, print_kfm,
    print_module,
};
use mupv_prover::kernel::{check_module, infer_ktype, is_delta0, wf_ctx, KThmEntry, KTm, Ty};
use mupv_prover::rocq_bridge::{
    default_rocq_theories_dir, export_module_to_rocq, verify_with_coqc,
};
use mupv_prover::semantics::{
    cost_poly, eval_cost, eval_delta0_fm, eval_ktm, eval_mpoly, size_poly, tally_to_nat, val_size,
};
use mupv_prover::surface::{parse_and_elaborate_expr, parse_and_elaborate_mupv};

fn usage() -> &'static str {
    "\
mupv - Multi-Sorted Bounded Arithmetic Prover (Kernel, Surface & Rocq Bridge)

USAGE:
  mupv check <file.(mupv|sexpr)> [--report-json]
  mupv elaborate <file.mupv> [-o <out.sexpr>]
  mupv export-rocq <file.(mupv|sexpr)> [-o <out.v>] [--verify] [--rocq-theories <dir>]
  mupv extract <file.(mupv|sexpr)> [--theorem <name>] [--mode (auto|witness|kpt)] [--target (rust|python|ir)] [--force-neg-trans] [-o <out_file>]
  mupv eval (<file.(mupv|sexpr)> | --expr <term>) [--ctx \"(<ty>...)\"]
  mupv bounds (<file.sexpr> | --expr <term>) [--ctx \"(<ty>...)\"]
"
}

fn die(msg: &str) -> ! {
    eprintln!("error: {}", msg);
    process::exit(1);
}

fn load_module(path: &str, src: &str) -> Result<(String, Vec<KThmEntry>), String> {
    if path.ends_with(".mupv") {
        let (mod_name, entries, _) = parse_and_elaborate_mupv(src).map_err(|e| e.to_string())?;
        Ok((mod_name, entries))
    } else if path.ends_with(".sexpr") {
        parse_module(src)
    } else if src.trim_start().starts_with('(') {
        parse_module(src)
    } else {
        let (mod_name, entries, _) = parse_and_elaborate_mupv(src).map_err(|e| e.to_string())?;
        Ok((mod_name, entries))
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
    for a in args {
        if a == "--report-json" {
            report_json = true;
        } else if a.starts_with('-') {
            die(&format!("unknown option `{}` for `check`", a));
        } else if file.is_none() {
            file = Some(a.as_str());
        } else {
            die("unexpected extra positional argument for `check`");
        }
    }
    let path = file.unwrap_or_else(|| die("missing <file.(mupv|sexpr)> for `check`"));
    let src = fs::read_to_string(path).unwrap_or_else(|e| die(&format!("read `{}`: {}", path, e)));
    let (mod_name, entries) = load_module(path, &src).unwrap_or_else(|e| die(&e));
    let checked = check_module(&entries).unwrap_or_else(|e| die(&e.to_string()));

    if report_json {
        println!("{}", format_check_report_json(&mod_name, &checked));
    } else {
        println!("module `{}`: {} theorem(s) OK", mod_name, checked.len());
        for (idx, thm) in checked.iter().enumerate() {
            println!(
                "  [{}] {} : {} (actual={}, exported={})",
                idx,
                thm.name,
                print_kfm(&thm.goal),
                thm.actual_footprint,
                thm.exported_footprint
            );
        }
    }
}

fn cmd_elaborate(args: &[String]) {
    let mut file: Option<&str> = None;
    let mut out_file: Option<&str> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" | "--out" => {
                i += 1;
                let val = args.get(i).unwrap_or_else(|| die("missing path after `-o`"));
                out_file = Some(val.as_str());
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

    let path = file.unwrap_or_else(|| die("missing <file.mupv> for `elaborate`"));
    let src = fs::read_to_string(path).unwrap_or_else(|e| die(&format!("read `{}`: {}", path, e)));
    let (mod_name, entries, _) =
        parse_and_elaborate_mupv(&src).unwrap_or_else(|e| die(&e.to_string()));
    let printed = print_module(&mod_name, &entries);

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

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" | "--out" => {
                i += 1;
                let val = args.get(i).unwrap_or_else(|| die("missing path after `-o`"));
                out_file = Some(val.as_str());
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

    let path = file.unwrap_or_else(|| die("missing <file.(mupv|sexpr)> for `export-rocq`"));
    let src = fs::read_to_string(path).unwrap_or_else(|e| die(&format!("read `{}`: {}", path, e)));
    let (mod_name, entries) = load_module(path, &src).unwrap_or_else(|e| die(&e));
    let rocq_src = export_module_to_rocq(&mod_name, &entries).unwrap_or_else(|e| die(&e.to_string()));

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

fn parse_eval_or_bounds_args(args: &[String]) -> (Option<&str>, Option<&str>, Vec<Ty>) {
    let mut file: Option<&str> = None;
    let mut expr: Option<&str> = None;
    let mut ctx_str: Option<&str> = None;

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

    (file, expr, ctx)
}

fn cmd_eval(args: &[String]) {
    let (file, expr, ctx) = parse_eval_or_bounds_args(args);
    if let Some(expr_src) = expr {
        if !ctx.is_empty() {
            die("`eval --expr` evaluates closed terms in an empty environment");
        }
        let tm = parse_expr_auto(&[], expr_src).unwrap_or_else(|e| die(&e));
        let ty = infer_ktype(&[], &tm).unwrap_or_else(|| die("expression does not typecheck in empty ctx"));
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

    let path = file.unwrap_or_else(|| die("provide either <file.(mupv|sexpr)> or --expr <term>"));
    let src = fs::read_to_string(path).unwrap_or_else(|e| die(&format!("read `{}`: {}", path, e)));
    if path.ends_with(".mupv") {
        let (mod_name, entries) = load_module(path, &src).unwrap_or_else(|e| die(&e));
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

fn cmd_bounds(args: &[String]) {
    let (file, expr, ctx) = parse_eval_or_bounds_args(args);
    let tm_src = if let Some(expr_src) = expr {
        expr_src.to_string()
    } else {
        let path = file.unwrap_or_else(|| die("provide either <file.sexpr> or --expr <term>"));
        fs::read_to_string(path).unwrap_or_else(|e| die(&format!("read `{}`: {}", path, e)))
    };

    let tm = parse_expr_auto(&ctx, &tm_src).unwrap_or_else(|e| die(&e));
    let ty = infer_ktype(&ctx, &tm).unwrap_or_else(|| die("term does not typecheck in given context"));
    let sp = size_poly(&tm);
    let cp = cost_poly(&tm);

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

fn cmd_extract(args: &[String]) {
    let mut file: Option<&str> = None;
    let mut theorem: Option<&str> = None;
    let mut mode = ExtractionMode::Auto;
    let mut target = TargetLang::Rust;
    let mut force_neg_trans = false;
    let mut out_file: Option<&str> = None;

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
                    "ir" => TargetLang::Ir,
                    other => die(&format!("unknown `--target {}` (expected rust|python|ir)", other)),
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

    let path = file.unwrap_or_else(|| die("missing <file.(mupv|sexpr)> for `extract`"));
    let src = fs::read_to_string(path).unwrap_or_else(|e| die(&format!("read `{}`: {}", path, e)));
    let (mod_name, entries) = load_module(path, &src).unwrap_or_else(|e| die(&e));
    let checked = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn_scoped(s, || check_module(&entries))
            .expect("spawn kernel check thread")
            .join()
            .expect("kernel check panicked")
    })
    .unwrap_or_else(|e| die(&e.to_string()));

    let rendered = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn_scoped(s, || {
                extract_module_code(&mod_name, &checked, theorem, mode, target, force_neg_trans)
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
            mod_name,
            out_path,
            rendered.len()
        );
    } else {
        print!("{}", rendered);
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprint!("{}", usage());
        process::exit(1);
    }
    match args[1].as_str() {
        "check" => cmd_check(&args[2..]),
        "elaborate" => cmd_elaborate(&args[2..]),
        "export-rocq" => cmd_export_rocq(&args[2..]),
        "extract" => cmd_extract(&args[2..]),
        "eval" => cmd_eval(&args[2..]),
        "bounds" => cmd_bounds(&args[2..]),
        "-h" | "--help" | "help" => print!("{}", usage()),
        other => {
            eprintln!("error: unknown subcommand `{}`\n\n{}", other, usage());
            process::exit(1);
        }
    }
}
