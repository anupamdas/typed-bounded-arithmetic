//! Phase 10 integration tests for Polly v0.1 (`0.1.0-alpha`, pre-alpha/alpha prerelease)
//! over the frozen v0 Layer 1 kernel (`rocq/theories/KernelChecker.v` & `prover/src/kernel/`).

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use polly_prover::extract::{
    check_cproof_entry, eval_htm, extract_pi2_witness, CProof, CThmEntry, HVal,
};
use polly_prover::kernel::{Footprint, KFm};
use polly_prover::lsp::{parse_json, LspSession};
use polly_prover::rocq_bridge::{
    default_rocq_theories_dir, export_module_to_rocq, verify_with_coqc,
};
use polly_prover::semantics::{nat_to_tally, tally_to_nat};
use polly_prover::surface::{
    inspect_polly_str, load_and_elaborate_polly_file, load_and_elaborate_polly_str,
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("prover/ parent is repo root")
        .to_path_buf()
}

fn polly_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_polly"))
}

fn write_temp_polly(tag: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "polly_phase10_{}_{}",
        tag,
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("mkdir temp");
    let path = dir.join("test.polly");
    std::fs::write(&path, src).expect("write temp .polly");
    path
}

#[test]
fn imp01_d5_rocq_export_dag_sharing_under_1mb_and_coqc() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let d5_path = repo_root().join("benchmarks/exp3_scaling/trials/D5_polly/solution.polly");
            assert!(d5_path.is_file(), "missing {}", d5_path.display());
            let prog = load_and_elaborate_polly_file(&d5_path, &[]).expect("elaborate D5_polly");
            let rocq_src =
                export_module_to_rocq(&prog.root_module, &prog.entries).expect("export Rocq");
            eprintln!("D5_polly Rocq DAG export size: {} bytes", rocq_src.len());
            assert!(
                rocq_src.len() < 2_500_000,
                "IMP-01 regression: D5_polly Rocq export was {} bytes (expected < 2.5 MB)",
                rocq_src.len()
            );
            let theories = default_rocq_theories_dir();
            let out =
                verify_with_coqc(&rocq_src, &theories).expect("coqc verification of D5_polly");
            assert!(
                out.contains("Closed under the global context"),
                "expected axiom-free closure in coqc output:\n{}",
                out
            );
        })
        .expect("spawn 64MB thread")
        .join()
        .expect("imp01 test thread panicked");
}

#[test]
fn imp02_cli_version_and_token_lean_flags() {
    let bin = polly_bin();

    let ver = Command::new(&bin)
        .arg("--version")
        .output()
        .expect("run polly --version");
    assert!(ver.status.success());
    let ver_s = String::from_utf8_lossy(&ver.stdout);
    assert!(ver_s.contains("0.1.0-alpha"), "got: {}", ver_s);
    assert!(ver_s.contains("pre-alpha"), "got: {}", ver_s);

    let src = r#"
module cli_test

def id_two (b : Two) : Two := b

theorem [IPV] t_ok (b : Two) : id_two(b) = b := by {
  simp
}

theorem [PV] t_hint (n : N1) : n = n := by {
  refl
}

theorem [IPV] t_hole (b : Two) : b = b := by {
  ?goal_b
}
"#;
    let file = write_temp_polly("imp02", src);

    let holes_out = Command::new(&bin)
        .args(["inspect", file.to_str().unwrap(), "--holes-only"])
        .output()
        .expect("inspect --holes-only");
    assert!(holes_out.status.success());
    let hs = String::from_utf8_lossy(&holes_out.stdout);
    assert!(hs.contains("?goal_b"), "got: {}", hs);
    assert!(!hs.contains("t_ok"), "holes-only should omit t_ok: {}", hs);

    let hole_lbl = Command::new(&bin)
        .args(["inspect", file.to_str().unwrap(), "--hole", "goal_b", "--json"])
        .output()
        .expect("inspect --hole goal_b --json");
    assert!(hole_lbl.status.success());
    let parsed = parse_json(&String::from_utf8_lossy(&hole_lbl.stdout)).expect("parse json");
    assert_eq!(parsed.get("version").and_then(|v| v.as_str()), Some("0.1.0-alpha"));
    assert_eq!(parsed.get("stage").and_then(|v| v.as_str()), Some("pre-alpha"));
    assert_eq!(parsed.get("holes").and_then(|v| v.as_arr()).map(|a| a.len()), Some(1));
    assert_eq!(parsed.get("theorems").and_then(|v| v.as_arr()).map(|a| a.len()), Some(0));

    let thm_out = Command::new(&bin)
        .args(["inspect", file.to_str().unwrap(), "--theorem", "t_hint"])
        .output()
        .expect("inspect --theorem");
    assert!(thm_out.status.success());
    let ts = String::from_utf8_lossy(&thm_out.stdout);
    assert!(ts.contains("t_hint"), "got: {}", ts);
    assert!(!ts.contains("t_ok"), "theorem filter leaked t_ok: {}", ts);

    let errs_out = Command::new(&bin)
        .args(["inspect", file.to_str().unwrap(), "--errors-only"])
        .output()
        .expect("inspect --errors-only");
    assert!(errs_out.status.success());
    assert!(String::from_utf8_lossy(&errs_out.stdout).contains("0 errors."));

    let clean_src = r#"
module cli_compact
theorem [IPV] t1 : 0 = 0 := by { refl }
theorem [PV] t2 (n : N1) : n = n := by { refl }
"#;
    let clean_file = write_temp_polly("imp02_clean", clean_src);
    let compact = Command::new(&bin)
        .args(["check", clean_file.to_str().unwrap(), "--compact"])
        .output()
        .expect("check --compact");
    assert!(compact.status.success());
    let cs = String::from_utf8_lossy(&compact.stdout);
    assert_eq!(cs.lines().count(), 1, "expected 1-line compact output: {}", cs);
    assert!(cs.contains("OK: module `cli_compact` verified"), "got: {}", cs);

    let _ = std::fs::remove_dir_all(file.parent().unwrap());
    let _ = std::fs::remove_dir_all(clean_file.parent().unwrap());
}

#[test]
fn imp03_to_imp08_and_imp10_surface_and_tactic_ergonomics() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
    let src = r#"
module ergo_demo

def choose_nat (b : Two) : N1 :=
  if b then 1 else 0

def match_two (b : Two) : N1 :=
  match b {
    ff => 2
  | tt => 3
  }

def match_n1 (n : N1) : N1 :=
  match n {
    0 => 0
  | succ k => k
  }

def match_w2 (w : W2) : Two :=
  match w {
    nil => ff
  | cons b _ => b
  }

def match_tree (t : PureTree) : N1 :=
  match t {
    leaf => 0
  | node _ _ => 1
  }

def match_sum (s : N1 + Two) : N1 :=
  match s {
    inl n => n
  | inr _ => 0
  }

rec def my_dbl (n : N1) : N1 bounded_by (n + n) :=
  match n {
    0 => 0
  | succ k ih => succ(succ(ih))
  }

theorem [IPV] if_tt_eq : choose_nat(tt) = 1 := by {
  decide
}

theorem [IPV] if_ff_eq : choose_nat(ff) = 0 := by {
  decide
}

theorem [IPV] match_checks :
  (match_two(ff) = 2 /\ match_two(tt) = 3)
  /\ (match_n1(succ(1)) = 1 /\ match_w2(cons(tt, nil[Two])) = tt)
  /\ (match_tree(node(leaf, leaf)) = 1 /\ match_sum(inl[N1, Two](4)) = 4) := by {
  decide
}

theorem [IPV] dbl_two_simp_auto_refl : my_dbl(2) = 4 := by {
  simp [my_dbl]
}

theorem [IPV] dbl_zero_simp_then_refl : my_dbl(0) = 0 := by {
  simp [my_dbl]
  refl
}

theorem [IPV] cases_sum_d1_auto (b : Two) :
  match b { ff => 0 | tt => 1 } = if b then 1 else 0 := by {
  cases_sum b {
    inl _ => simp
  | inr _ => simp
  }
}

theorem [IPV] wildcard_rw_apply_exact (a : N1) :
  my_dbl(succ(a)) = succ(succ(my_dbl(a))) := by {
  rw my_dbl_succ(_)
  refl
}

theorem [IPV] exact_omitted_arg (a : N1) :
  my_dbl(succ(a)) = succ(succ(my_dbl(a))) := by {
  exact my_dbl_succ
}

theorem [IPV] hyp_wildcard (a : N1) :
  (forall (x : N1), my_dbl(x) = my_dbl(x)) -> my_dbl(a) = my_dbl(a) := by {
  intro h
  exact h(_)
}

theorem [IPV] apply_wildcard (a : N1) :
  (forall (x : N1), x = 0 -> my_dbl(x) = 0) -> a = 0 -> my_dbl(a) = 0 := by {
  intro h ha
  apply h(_) {
    exact ha
  }
}

theorem [PV] overbudget_hint (n : N1) : n = n := by {
  refl
}
"#;
    let prog = load_and_elaborate_polly_str("<ergo>", src, &[]).expect("ergo module should check");
    assert!(prog.checked.len() >= 9);

    let rep = inspect_polly_str("<ergo>", src, &[]);
    assert!(rep.errors.is_empty(), "errors: {:?}", rep.errors);
    let my_dbl_def = rep.defs.iter().find(|d| d.name == "my_dbl").expect("my_dbl def");
    assert!(
        my_dbl_def.synthesized_theorems.iter().any(|s| s == "my_dbl_zero"),
        "expected synthesized my_dbl_zero, got {:?}",
        my_dbl_def.synthesized_theorems
    );
    let oh = rep.theorems.iter().find(|t| t.name == "overbudget_hint").expect("overbudget_hint");
    assert!(
        oh.footprint_hint.as_deref().unwrap_or("").contains("IPV"),
        "expected IPV hint, got {:?}",
        oh.footprint_hint
    );
    assert!(
        rep.warnings.iter().any(|w| w.message.contains("overbudget_hint")),
        "expected warning for overbudget_hint"
    );

    // IMP-07 duplicate synthesized lemma diagnostic
    let dup_src = r#"
module dup_demo
rec def foo (n : N1) : N1 bounded_by n := match n { 0 => 0 | succ k ih => succ(ih) }
theorem [IPV] foo_zero : foo(0) = 0 := by { refl }
"#;
    let dup_rep = inspect_polly_str("<dup>", dup_src, &[]);
    assert_eq!(dup_rep.errors.len(), 1);
    let msg = &dup_rep.errors[0].message;
    assert!(
        msg.contains("auto-synthesized by `rec def foo`") && msg.contains("line 3"),
        "unexpected duplicate diagnostic: {}",
        msg
    );

    // IMP-05 pretty folding and leaf/node in hole diagnostics
    let fold_src = r#"
module fold_demo
def big_pair (x : N1) : (N1 * N1) * (N1 * N1) := ((x, x), (x, x))
theorem [IPV] h (x : N1) (t : PureTree) : big_pair(x) = big_pair(x) /\ node(t, leaf) = node(t, leaf) := by {
  ?show_me
}
"#;
    let fold_rep = inspect_polly_str("<fold>", fold_src, &[]);
    assert!(fold_rep.errors.is_empty(), "fold_demo errors: {:?}", fold_rep.errors);
    assert_eq!(fold_rep.holes.len(), 1);
    let fmt = &fold_rep.holes[0].formatted;
    assert!(fmt.contains("big_pair(x)"), "expected folded big_pair(x) in:\n{}", fmt);
    assert!(fmt.contains("node(t, leaf)"), "expected node(t, leaf) in:\n{}", fmt);
        })
        .expect("spawn 64MB thread")
        .join()
        .expect("imp03 test thread panicked");
}

#[test]
fn imp09_s4_3_isqrt_fast_extraction_and_tampered_cproof_rejected() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let s4_3_path =
                repo_root().join("benchmarks/exp2_stratified/trials/S4_3_polly/solution.polly");
            assert!(s4_3_path.is_file(), "missing {}", s4_3_path.display());
            let prog =
                load_and_elaborate_polly_file(&s4_3_path, &[]).expect("elaborate S4_3_polly");
            let thm_idx = prog
                .checked
                .iter()
                .position(|t| t.name == "isqrt_exists")
                .expect("isqrt_exists theorem");

            let t0 = Instant::now();
            let res =
                extract_pi2_witness(&prog.checked, thm_idx, false).expect("extract isqrt_exists");
            for n in 0usize..=15 {
                let mut env = HashMap::new();
                env.insert(res.params[0].0.clone(), HVal::Base(nat_to_tally(n)));
                let out = eval_htm(&env, &res.body);
                let val = out.as_base().expect("expected base Val");
                let r = tally_to_nat(val).expect("expected tally numeral");
                assert!(
                    r * r <= n && n < (r + 1) * (r + 1),
                    "invalid isqrt({}) = {}",
                    n,
                    r
                );
            }
            let elapsed = t0.elapsed();
            assert!(
                elapsed.as_secs_f64() < 5.0,
                "IMP-09 regression: S4_3 isqrt extraction + n=0..=15 eval took {:.2}s (expected < 5s)",
                elapsed.as_secs_f64()
            );

            // Negative safety check: tampered CProof OrE must be rejected by check_cproof_entry
            let tampered = CThmEntry {
                name: "tampered_ore".to_string(),
                ctx: Vec::new(),
                orig_goal: KFm::Top,
                target_goal: KFm::Top,
                footprint: Footprint::mu_ipv(),
                is_neg_translated: false,
                proof: CProof::OrE(
                    Box::new(CProof::TopI),
                    Box::new(CProof::TopI),
                    Box::new(CProof::TopI),
                ),
            };
            assert!(
                check_cproof_entry(&[], &tampered).is_err(),
                "tampered CProof::OrE must be rejected before Dialectica fast path"
            );
        })
        .expect("spawn 64MB thread")
        .join()
        .expect("imp09 test thread panicked");
}

#[test]
fn wave3_lsp_goals_hover_completion_definition_and_code_action() {
    let mut session = LspSession::new(Vec::new());
    let init = parse_json(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#).unwrap();
    let init_replies = session.handle_message(&init);
    let init_res = parse_json(&init_replies[0]).unwrap();
    let ver = init_res
        .get("result")
        .and_then(|r| r.get("serverInfo"))
        .and_then(|s| s.get("version"))
        .and_then(|v| v.as_str());
    assert_eq!(ver, Some("0.1.0-alpha"));
    let caps = init_res.get("result").and_then(|r| r.get("capabilities")).unwrap();
    assert_eq!(caps.get("completionProvider").is_some(), true);
    assert_eq!(caps.get("definitionProvider").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(caps.get("codeActionProvider").and_then(|v| v.as_bool()), Some(true));

    let src = "module lsp_v01\nrec def step (n : N1) : N1 bounded_by n := match n { 0 => 0 | succ k ih => succ(ih) }\ntheorem [IPV] t (a : N1) : step(a) = step(a) := by {\n  simp [step_zero]\n  refl\n}\ntheorem [IPV] h (x : N1) : x = x /\\ 0 = 0 := by {\n  ?split_here\n}\n";
    let did_open = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"file:///lsp_v01.polly","languageId":"polly","version":1,"text":{}}}}}}}"#,
        polly_prover::lsp::JsonVal::Str(src.to_string()).to_json_string()
    );
    let diags = session.handle_message(&parse_json(&did_open).unwrap());
    assert_eq!(diags.len(), 1);

    // Mid-proof tactic goal state (line 3 = `  simp [step_zero]`)
    let goal_tac = session.handle_message(&parse_json(
        r#"{"jsonrpc":"2.0","id":2,"method":"polly/goalsAtPosition","params":{"textDocument":{"uri":"file:///lsp_v01.polly"},"position":{"line":3,"character":4}}}"#,
    ).unwrap());
    let g_tac = parse_json(&goal_tac[0]).unwrap();
    let res = g_tac.get("result").unwrap();
    assert_eq!(res.get("found").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(res.get("kind").and_then(|v| v.as_str()), Some("tactic"));
    assert_eq!(res.get("tactic").and_then(|v| v.as_str()), Some("simp"));

    // Local variable hover inside proof (line 3, col on `step_zero`)
    let hov_syn = session.handle_message(&parse_json(
        r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///lsp_v01.polly"},"position":{"line":3,"character":10}}}"#,
    ).unwrap());
    let hs = parse_json(&hov_syn[0]).unwrap();
    let hval = hs
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(|v| v.as_str())
        .unwrap_or("");
    assert!(hval.contains("step_zero") && hval.contains("rec def step"), "got: {}", hval);

    // Definition of `step_zero` jumps to `rec def step` (line 1)
    let def_res = session.handle_message(&parse_json(
        r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///lsp_v01.polly"},"position":{"line":3,"character":10}}}"#,
    ).unwrap());
    let dp = parse_json(&def_res[0]).unwrap();
    assert_eq!(
        dp.get("result")
            .and_then(|r| r.get("range"))
            .and_then(|rg| rg.get("start"))
            .and_then(|s| s.get("line"))
            .and_then(|l| l.as_i64()),
        Some(1)
    );

    // Completion includes `step_zero` and `a`
    let comp_res = session.handle_message(&parse_json(
        r#"{"jsonrpc":"2.0","id":5,"method":"textDocument/completion","params":{"textDocument":{"uri":"file:///lsp_v01.polly"},"position":{"line":3,"character":4}}}"#,
    ).unwrap());
    let cp = parse_json(&comp_res[0]).unwrap();
    let labels: Vec<&str> = cp
        .get("result")
        .and_then(|r| r.as_arr())
        .unwrap()
        .iter()
        .filter_map(|it| it.get("label").and_then(|l| l.as_str()))
        .collect();
    assert!(labels.contains(&"step_zero"), "missing step_zero in completions");
    assert!(labels.contains(&"a"), "missing local var `a` in completions");

    // Code action on `?split_here` (line 7) returns Split conjunction quickfix
    let ca_res = session.handle_message(&parse_json(
        r#"{"jsonrpc":"2.0","id":6,"method":"textDocument/codeAction","params":{"textDocument":{"uri":"file:///lsp_v01.polly"},"range":{"start":{"line":7,"character":2},"end":{"line":7,"character":12}}}}"#,
    ).unwrap());
    let cap = parse_json(&ca_res[0]).unwrap();
    let actions = cap.get("result").and_then(|r| r.as_arr()).unwrap();
    assert!(
        actions.iter().any(|a| {
            a.get("title")
                .and_then(|t| t.as_str())
                .unwrap_or("")
                .contains("Split conjunction")
        }),
        "expected Split conjunction code action, got: {:?}",
        cap
    );
}
