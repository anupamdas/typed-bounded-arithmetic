use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use mupv_prover::extract::{
    eval_htm, extract_pi2_witness, extract_program_code, ExtractionMode, HVal, TargetLang,
};
use mupv_prover::format::{parse_module, print_module};
use mupv_prover::kernel::{check_module, Footprint};
use mupv_prover::rocq_bridge::{
    default_rocq_theories_dir, export_module_to_rocq, verify_with_coqc,
};
use mupv_prover::semantics::{eval_delta0_fm, Val};
use mupv_prover::surface::{
    collect_goal_holes, collect_goal_holes_file, default_stdlib_dir, elaborate_mupv_with_resolver,
    load_and_elaborate_mupv_file, parse_and_elaborate_mupv,
};

static TMP_ID: AtomicU64 = AtomicU64::new(0);

fn unique_tmp_dir(tag: &str) -> PathBuf {
    let n = TMP_ID.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "mupv_phase4_{}_{}_{}",
        tag,
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create phase4 temp dir");
    dir
}

fn with_large_stack<F, T>(f: F) -> T
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(f)
        .expect("spawn test thread with 64MB stack")
        .join()
        .expect("phase4 test thread panicked")
}

fn two_val(b: bool) -> Val {
    if b {
        Val::Inr(Box::new(Val::Unit))
    } else {
        Val::Inl(Box::new(Val::Unit))
    }
}

fn w2_val(bits: &[bool]) -> Val {
    let mut acc = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));
    for &b in bits.iter().rev() {
        acc = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(
            Box::new(two_val(b)),
            Box::new(acc),
        )))));
    }
    acc
}

#[test]
fn stdlib_all_muipv_sexpr_and_live_coqc() {
    with_large_stack(|| {
        let std_dir = default_stdlib_dir();
        assert!(
            std_dir.is_dir(),
            "bundled stdlib dir missing: {}",
            std_dir.display()
        );

        let files = [
            "bool.mupv",
            "tally.mupv",
            "list.mupv",
            "tree.mupv",
            "delta0.mupv",
        ];

        for file in &files {
            let path = std_dir.join(file);
            let prog = load_and_elaborate_mupv_file(&path, &[])
                .unwrap_or_else(|e| panic!("failed to load stdlib `{}`: {}", file, e));
            assert!(
                !prog.checked.is_empty(),
                "stdlib `{}` produced no theorems",
                file
            );
            for thm in &prog.checked {
                assert_eq!(
                    thm.actual_footprint,
                    Footprint::mu_ipv(),
                    "stdlib `{}` theorem `{}` leaked footprint {}",
                    file,
                    thm.name,
                    thm.actual_footprint
                );
                assert_eq!(
                    thm.exported_footprint,
                    Footprint::mu_ipv(),
                    "stdlib `{}` theorem `{}` exported non-muIPV footprint {}",
                    file,
                    thm.name,
                    thm.exported_footprint
                );
            }

            let sexpr = print_module(&prog.root_module, &prog.entries);
            let (rt_name, rt_entries) = parse_module(&sexpr)
                .unwrap_or_else(|e| panic!("roundtrip parse failed on `{}`: {}", file, e));
            assert_eq!(rt_name, prog.root_module);
            let rt_checked = check_module(&rt_entries)
                .unwrap_or_else(|e| panic!("roundtrip check failed on `{}`: {}", file, e));
            assert_eq!(rt_checked.len(), prog.checked.len());
            for (a, b) in prog.checked.iter().zip(rt_checked.iter()) {
                assert_eq!(a.actual_footprint, b.actual_footprint);
                assert_eq!(a.exported_footprint, b.exported_footprint);
            }
        }

        // Live coqc certificate check on both top-of-DAG stdlib roots (`delta0.mupv` and `tree.mupv`).
        let theories = default_rocq_theories_dir();
        for root_file in &["delta0.mupv", "tree.mupv"] {
            let prog = load_and_elaborate_mupv_file(&std_dir.join(root_file), &[])
                .unwrap_or_else(|e| panic!("load `{}` for coqc: {}", root_file, e));
            let rocq_src = export_module_to_rocq(&prog.root_module, &prog.entries)
                .unwrap_or_else(|e| panic!("export `{}` to Rocq: {}", root_file, e));
            let coqc_out = verify_with_coqc(&rocq_src, &theories)
                .unwrap_or_else(|e| panic!("live coqc failed for `{}`: {}", root_file, e));
            assert!(
                coqc_out.contains("Closed under the global context"),
                "expected axiom-free coqc confirmation for `{}`, got:\n{}",
                root_file,
                coqc_out
            );
        }
    });
}

#[test]
fn multi_module_imports_qualification_and_extraction() {
    with_large_stack(|| {
        let tmp_dir = unique_tmp_dir("multi_import");
        let inc_dir = tmp_dir.join("libs");
        fs::create_dir_all(&inc_dir).expect("create -I lib dir");

        let mod_a = r#"
module mod_a

import std.bool

type PairN := N1 * N1

def helper_val : N1 := 1

theorem a_one : helper_val = 1 [muIPV] := by {
  simp_eq
}
"#;
        let mod_b = r#"
module mod_b

import std.bool
import std.tally

def b_flag : Two := tt

theorem b_flag_tt : b_flag = tt [muIPV] := by {
  simp_eq
}
"#;
        let mod_c = r#"
module mod_c

import std.bool
import mod_a

// Shadows `mod_a.helper_val` locally in `mod_c`.
def helper_val : N1 := 2

theorem c_shadow_val : helper_val = 2 [muIPV] := by {
  simp_eq
}
"#;
        let root_src = r#"
module root_app

import std.delta0 as D
import mod_a as MA
import mod_b
import mod_c as C

type DoubleN := MA.PairN

def local_sum : N1 := MA.helper_val + C.helper_val

theorem check_local_sum : local_sum = 3 [muIPV] := by {
  simp_eq
}

theorem check_qualified_lemmas (p : DoubleN) : (fst(p) = fst(p)) /\ (MA.helper_val + C.helper_val = 3) [muIPV] := by {
  split {
    refl
  } {
    rw MA.a_one
    rw C.c_shadow_val
    simp_eq
  }
}

theorem root_find_tt_witness (w : W2) : exists (flag : Two), (flag = tt -> exists (b : Two <= w), b = tt) /\ (flag = ff -> ~(exists (b : Two <= w), b = tt)) [muIPV] := by {
  exact D.w2_find_tt_witness(w)
}
"#;

        fs::write(inc_dir.join("mod_a.mupv"), mod_a).expect("write mod_a");
        fs::write(inc_dir.join("mod_b.mupv"), mod_b).expect("write mod_b");
        fs::write(inc_dir.join("mod_c.mupv"), mod_c).expect("write mod_c");
        let root_path = tmp_dir.join("root_app.mupv");
        fs::write(&root_path, root_src).expect("write root_app");

        let prog = load_and_elaborate_mupv_file(&root_path, std::slice::from_ref(&inc_dir))
            .expect("load multi-module root_app via -I");
        assert_eq!(prog.root_module, "root_app");

        // Diamond-imported `std_bool` must be linked into `entries` only ONCE.
        let bnot_count = prog
            .entries
            .iter()
            .filter(|e| e.name == "std_bool.bnot_involutive")
            .count();
        assert_eq!(
            bnot_count, 1,
            "expected diamond-imported std_bool.bnot_involutive once, got {}",
            bnot_count
        );
        assert!(prog.root_start_idx > 0);
        assert_eq!(
            prog.entries[prog.root_start_idx].name,
            "check_local_sum"
        );

        // Semantic oracle check of extracted witness function over concrete W2 values.
        let wit_idx = prog
            .checked
            .iter()
            .position(|t| t.name == "root_find_tt_witness")
            .expect("missing root_find_tt_witness");
        let wit_res = extract_pi2_witness(&prog.checked, wit_idx, false)
            .expect("extract root_find_tt_witness");
        assert_eq!(wit_res.params.len(), 1);
        let pvar = wit_res.params[0].0.clone();

        for bits in [
            vec![],
            vec![false],
            vec![true],
            vec![false, false],
            vec![false, true],
            vec![true, false],
            vec![false, false, true, false],
        ] {
            let wv = w2_val(&bits);
            let mut env = HashMap::new();
            env.insert(pvar.clone(), HVal::Base(wv.clone()));
            let flag_val = match eval_htm(&env, &wit_res.body) {
                HVal::Base(v) => v,
                other => panic!("expected base Two flag, got {:?}", other),
            };
            let expected_has_tt = bits.iter().any(|&b| b);
            assert_eq!(
                flag_val,
                two_val(expected_has_tt),
                "wrong flag witness for {:?}",
                bits
            );
            assert_eq!(
                eval_delta0_fm(&wit_res.matrix_ctx, &[flag_val, wv], &wit_res.matrix_fm),
                Ok(true),
                "matrix failed for {:?}",
                bits
            );
        }

        // Codegen for IR, Rust (rustc -D warnings + runtime), and Python 3.
        let ir_code = extract_program_code(
            &prog.root_module,
            &prog.checked,
            prog.root_start_idx,
            None,
            ExtractionMode::Auto,
            TargetLang::Ir,
            false,
        )
        .expect("extract IR target");
        assert!(ir_code.contains("root_find_tt_witness"));

        let rust_code = extract_program_code(
            &prog.root_module,
            &prog.checked,
            prog.root_start_idx,
            Some("root_find_tt_witness"),
            ExtractionMode::Witness,
            TargetLang::Rust,
            false,
        )
        .expect("extract Rust target");
        let rust_driver = format!(
            "{}\n\nfn main() {{\n\
             \tlet nil = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));\n\
             \tlet cons = |b: bool, tl: Val| -> Val {{ Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(Box::new(bool_to_two(b)), Box::new(tl)))))) }};\n\
             \tlet w_none = cons(false, cons(false, nil.clone()));\n\
             \tlet w_has = cons(false, cons(true, nil));\n\
             \tassert_eq!(two_to_bool(&extract_root_find_tt_witness(w_none)), Some(false));\n\
             \tassert_eq!(two_to_bool(&extract_root_find_tt_witness(w_has)), Some(true));\n\
             \tprintln!(\"PHASE4_RUST_OK\");\n\
             }}\n",
            rust_code
        );
        let rs_path = tmp_dir.join("phase4_driver.rs");
        let bin_path = tmp_dir.join("phase4_driver");
        fs::write(&rs_path, rust_driver).expect("write Rust driver");
        let rustc_out = Command::new("rustc")
            .args([
                "--edition",
                "2021",
                "-D",
                "warnings",
                rs_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
            ])
            .output()
            .expect("run rustc");
        assert!(
            rustc_out.status.success(),
            "rustc failed:\n{}",
            String::from_utf8_lossy(&rustc_out.stderr)
        );
        let run_rs = Command::new(&bin_path).output().expect("run Rust binary");
        assert!(
            run_rs.status.success(),
            "Rust runtime failed:\n{}",
            String::from_utf8_lossy(&run_rs.stderr)
        );
        assert!(String::from_utf8_lossy(&run_rs.stdout).contains("PHASE4_RUST_OK"));

        let py_code = extract_program_code(
            &prog.root_module,
            &prog.checked,
            prog.root_start_idx,
            Some("root_find_tt_witness"),
            ExtractionMode::Witness,
            TargetLang::Python,
            false,
        )
        .expect("extract Python target");
        let py_driver = format!(
            "{}\n\nif __name__ == \"__main__\":\n\
             \tnil = (\"fold\", (\"inl\", (\"unit\",)))\n\
             \tcons = lambda b, tl: (\"fold\", (\"inr\", (\"pair\", bool_to_two(b), tl)))\n\
             \tw_none = cons(False, cons(False, nil))\n\
             \tw_has = cons(False, cons(True, nil))\n\
             \tassert two_to_bool(extract_root_find_tt_witness(w_none)) is False\n\
             \tassert two_to_bool(extract_root_find_tt_witness(w_has)) is True\n\
             \tprint(\"PHASE4_PYTHON_OK\")\n",
            py_code
        );
        let py_path = tmp_dir.join("phase4_driver.py");
        fs::write(&py_path, py_driver).expect("write Python driver");
        let run_py = Command::new("python3")
            .arg(py_path.to_str().unwrap())
            .output()
            .expect("run python3");
        assert!(
            run_py.status.success(),
            "Python script failed:\n{}",
            String::from_utf8_lossy(&run_py.stderr)
        );
        assert!(String::from_utf8_lossy(&run_py.stdout).contains("PHASE4_PYTHON_OK"));

        let _ = fs::remove_dir_all(&tmp_dir);
    });
}

#[test]
fn goal_holes_multi_branch_inspection_and_hard_rejection() {
    with_large_stack(|| {
        let src = r#"
module hole_demo

import std.bool
import std.tally

theorem multi_holes (n : N1) : n + 0 = n [muPV] := by {
  n1_ind n {
    zero => ?base_hole
  | succ k ih =>
      have hmid : (k + 0) = k := ?h_sub
      by_lem (k = 0) {
        hpos => ?step_body
      | hneg => ?
      }
  }
}
"#;

        let holes = collect_goal_holes(src).expect("collect_goal_holes must inspect all branches");
        assert_eq!(holes.len(), 4, "expected 4 holes, got: {:#?}", holes);

        assert_eq!(holes[0].module_name, "hole_demo");
        assert_eq!(holes[0].theorem_name, "multi_holes");
        assert_eq!(holes[0].label.as_deref(), Some("base_hole"));
        assert_eq!(holes[0].budget, Some(Footprint::mu_pv()));
        assert_eq!(holes[0].used_footprint, Footprint::mu_ipv());
        assert!(holes[0].context.iter().any(|(v, _)| v == "n"));
        assert!(holes[0].formatted.contains("hole `?base_hole`"));
        assert!(
            holes[0].formatted.contains("(0 + 0) = 0"),
            "unexpected hole[0] diagnostic:\n{}",
            holes[0].formatted
        );

        assert_eq!(holes[1].label.as_deref(), Some("h_sub"));
        assert_eq!(holes[1].used_footprint, Footprint::mu_ipv());
        assert!(holes[1].context.iter().any(|(v, _)| v == "k"));
        assert!(holes[1].hypotheses.iter().any(|(h, _)| h == "ih"));
        assert!(holes[1].formatted.contains("ih :"));

        assert_eq!(holes[2].label.as_deref(), Some("step_body"));
        assert_eq!(holes[2].used_footprint, Footprint::mu_pv());
        assert!(holes[2].hypotheses.iter().any(|(h, _)| h == "hpos"));
        assert!(holes[2].hypotheses.iter().any(|(h, _)| h == "hmid"));

        assert_eq!(holes[3].label, None);
        assert_eq!(holes[3].used_footprint, Footprint::mu_pv());
        assert!(holes[3].hypotheses.iter().any(|(h, _)| h == "hneg"));
        assert!(holes[3].formatted.contains("hole `?`"));

        // Elaboration MUST hard-reject modules containing any `?` hole and never emit a certificate.
        let err = parse_and_elaborate_mupv(src)
            .expect_err("module with `?` holes must be hard-rejected by elaborator");
        assert!(err.message.contains("base_hole"));
        assert!(err.message.contains("h_sub"));
        assert!(err.message.contains("step_body"));
        assert!(err.message.contains("multi_holes"));

        // Disk loader inspection & hard rejection parity.
        let tmp_dir = unique_tmp_dir("holes_disk");
        let path = tmp_dir.join("hole_demo.mupv");
        fs::write(&path, src).expect("write hole_demo.mupv");
        let file_holes = collect_goal_holes_file(&path, &[]).expect("collect_goal_holes_file");
        assert_eq!(file_holes.len(), 4);
        assert!(load_and_elaborate_mupv_file(&path, &[]).is_err());

        let _ = fs::remove_dir_all(&tmp_dir);
    });
}

#[test]
fn adversarial_import_cycles_ambiguity_and_footprint_leaks() {
    with_large_stack(|| {
        // 1. Direct self-import cycle (`a -> a`) and mutual 2-module cycle (`a -> b -> a`).
        let mut self_mods = HashMap::new();
        self_mods.insert(
            "self_mod".to_string(),
            "module self_mod\nimport self_mod\n".to_string(),
        );
        let mut self_res = |_imp: &str, segs: &[String]| -> Result<(String, String), String> {
            let key = segs.join(".");
            self_mods
                .get(&key)
                .map(|s| (key.clone(), s.clone()))
                .ok_or_else(|| format!("missing {}", key))
        };
        let err_self = elaborate_mupv_with_resolver("self_mod", &self_mods["self_mod"], &mut self_res)
            .expect_err("self-import must be rejected");
        assert!(
            err_self.contains("cyclic import"),
            "unexpected self-import error: {}",
            err_self
        );

        let mut cyc_mods = HashMap::new();
        cyc_mods.insert("a".to_string(), "module a\nimport b\n".to_string());
        cyc_mods.insert("b".to_string(), "module b\nimport a\n".to_string());
        let mut cyc_res = |_imp: &str, segs: &[String]| -> Result<(String, String), String> {
            let key = segs.join(".");
            cyc_mods
                .get(&key)
                .map(|s| (key.clone(), s.clone()))
                .ok_or_else(|| format!("missing {}", key))
        };
        let err_cyc = elaborate_mupv_with_resolver("a", &cyc_mods["a"], &mut cyc_res)
            .expect_err("mutual cycle a <-> b must be rejected");
        assert!(
            err_cyc.contains("cyclic import"),
            "unexpected cycle error: {}",
            err_cyc
        );

        // 2. Unqualified ambiguous reference across two imports (type, def, theorem), vs qualified access.
        let mut amb_mods = HashMap::new();
        amb_mods.insert(
            "m1".to_string(),
            r#"
module m1
type DupT := N1
def dup_d : N1 := 1
theorem dup_thm : 1 = 1 [muIPV] := by { refl }
"#
            .to_string(),
        );
        amb_mods.insert(
            "m2".to_string(),
            r#"
module m2
type DupT := Two
def dup_d : Two := tt
theorem dup_thm : tt = tt [muIPV] := by { refl }
"#
            .to_string(),
        );
        let amb_type_root = "module r1\nimport m1\nimport m2\ndef x (y : DupT) : DupT := y\n";
        let amb_term_root = "module r2\nimport m1\nimport m2\ndef x : N1 := dup_d\n";
        let amb_thm_root = "module r3\nimport m1\nimport m2\ntheorem t : 1 = 1 [muIPV] := by { exact dup_thm }\n";
        let qual_ok_root = r#"
module r_ok
import m1
import m2
def x1 (y : m1.DupT) : m1.DupT := y
def x2 (y : m2.DupT) : m2.DupT := y
theorem t1 : m1.dup_d = 1 [muIPV] := by { simp_eq }
theorem t2 : m2.dup_d = tt [muIPV] := by { simp_eq }
theorem t3 : (1 = 1) /\ (tt = tt) [muIPV] := by {
  split { exact m1.dup_thm } { exact m2.dup_thm }
}
"#;
        for (label, src) in [
            ("amb_type", amb_type_root),
            ("amb_term", amb_term_root),
            ("amb_thm", amb_thm_root),
        ] {
            let mut amb_res = |_imp: &str, segs: &[String]| -> Result<(String, String), String> {
                let key = segs.join(".");
                amb_mods
                    .get(&key)
                    .map(|s| (key.clone(), s.clone()))
                    .ok_or_else(|| format!("missing {}", key))
            };
            let err = elaborate_mupv_with_resolver(label, src, &mut amb_res)
                .expect_err("ambiguous unqualified reference must be rejected");
            assert!(
                err.contains("ambiguous reference"),
                "expected ambiguity error for {}, got: {}",
                label,
                err
            );
        }
        {
            let mut amb_res = |_imp: &str, segs: &[String]| -> Result<(String, String), String> {
                let key = segs.join(".");
                amb_mods
                    .get(&key)
                    .map(|s| (key.clone(), s.clone()))
                    .ok_or_else(|| format!("missing {}", key))
            };
            elaborate_mupv_with_resolver("r_ok", qual_ok_root, &mut amb_res)
                .expect("qualified references m1.* / m2.* must disambiguate cleanly");
        }

        // 3. Misplaced `import` after a declaration is rejected.
        let misplaced = "module bad_imp\ndef zero_val : N1 := 0\nimport std.bool\n";
        let err_misplaced = parse_and_elaborate_mupv(misplaced)
            .expect_err("import after def must be rejected by parser");
        assert!(
            err_misplaced.message.contains("import"),
            "unexpected misplaced import message: {}",
            err_misplaced
        );

        // 4. Cross-module footprint leaks (`[muPV]` and `[muIS2(1)]` lemmas cannot be used inside `[muIPV]`).
        let mut fp_mods = HashMap::new();
        fp_mods.insert(
            "lib_classical".to_string(),
            r#"
module lib_classical
theorem zero_or_nz (n : N1) : n = 0 \/ n != 0 [muPV] := by {
  by_lem (n = 0) {
    h0 => left; exact h0
  | hnz => right; exact hnz
  }
}
"#
            .to_string(),
        );
        fp_mods.insert(
            "lib_isi2".to_string(),
            r#"
module lib_isi2
theorem pos_self (n : N1) : exists (m : N1 <=_norm n), m = n [muIS2(1)] := by {
  n1_ind n {
    zero => bexists 0 { refl } { refl }
  | succ k ih =>
      bcases_exists ih { (m, hb, heq) =>
        bexists succ(m) { rw heq; refl } { cong (x => succ(x)) heq }
      }
  }
}
"#
            .to_string(),
        );
        let leak_pv = r#"
module leak_pv
import lib_classical
theorem bad (n : N1) : n = 0 \/ n != 0 [muIPV] := by {
  exact lib_classical.zero_or_nz(n)
}
"#;
        let leak_isi2_in_ipv = r#"
module leak_isi2_in_ipv
import lib_isi2
theorem bad (n : N1) : exists (m : N1 <=_norm n), m = n [muIPV] := by {
  exact lib_isi2.pos_self(n)
}
"#;
        let leak_isi2_in_pv = r#"
module leak_isi2_in_pv
import lib_isi2
theorem bad (n : N1) : exists (m : N1 <=_norm n), m = n [muPV] := by {
  exact lib_isi2.pos_self(n)
}
"#;
        for (label, src) in [
            ("leak_pv", leak_pv),
            ("leak_isi2_in_ipv", leak_isi2_in_ipv),
            ("leak_isi2_in_pv", leak_isi2_in_pv),
        ] {
            let mut fp_res = |_imp: &str, segs: &[String]| -> Result<(String, String), String> {
                let key = segs.join(".");
                fp_mods
                    .get(&key)
                    .map(|s| (key.clone(), s.clone()))
                    .ok_or_else(|| format!("missing {}", key))
            };
            let err = elaborate_mupv_with_resolver(label, src, &mut fp_res)
                .expect_err("cross-module footprint leak must be rejected");
            assert!(
                err.contains("footprint") || err.contains("budget") || err.contains("kernel"),
                "unexpected footprint leak error for {}: {}",
                label,
                err
            );
        }
    });
}
