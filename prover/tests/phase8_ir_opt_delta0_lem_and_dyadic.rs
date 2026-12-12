use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

use mupv_prover::extract::{
    emit_target, eval_htm, extract_kpt_protocol, extract_pi2_witness, ExtractedArtifact, HVal,
    TargetLang,
};
use mupv_prover::format::{parse_module, print_module};
use mupv_prover::kernel::{check_module, CheckedThm, Footprint, KProof};
use mupv_prover::rocq_bridge::{
    default_rocq_theories_dir, export_module_to_rocq, slice_module_by_names, verify_with_coqc,
};
use mupv_prover::semantics::{eval_delta0_fm, nat_to_tally, Val};
use mupv_prover::surface::{
    inspect_mupv_file, load_and_elaborate_mupv_file, parse_and_elaborate_mupv, LoadedProgram,
};

static TMP_ID: AtomicU64 = AtomicU64::new(0);

fn unique_tmp_dir(tag: &str) -> PathBuf {
    let n = TMP_ID.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "mupv_phase8_{}_{}_{}",
        tag,
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create phase8 temp dir");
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
        .expect("spawn phase8 thread with 64 MiB stack")
        .join()
        .expect("phase8 thread panicked")
}

fn load_inline_with_stdlib(tag: &str, src: &str) -> Result<LoadedProgram, String> {
    let dir = unique_tmp_dir(tag);
    let file = dir.join("test_mod.mupv");
    fs::write(&file, src).map_err(|e| format!("failed to write temp module: {}", e))?;
    let res = load_and_elaborate_mupv_file(&file, &[]);
    let _ = fs::remove_dir_all(&dir);
    res
}

fn find_thm_idx(checked: &[CheckedThm], name: &str) -> usize {
    checked
        .iter()
        .position(|t| t.name == name)
        .unwrap_or_else(|| panic!("missing theorem `{}`", name))
}

fn two_val(b: bool) -> Val {
    if b {
        Val::Inr(Box::new(Val::Unit))
    } else {
        Val::Inl(Box::new(Val::Unit))
    }
}

fn list_val(elems: &[Val]) -> Val {
    let mut acc = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));
    for el in elems.iter().rev() {
        acc = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(
            Box::new(el.clone()),
            Box::new(acc),
        )))));
    }
    acc
}

fn w2_val(bits: &[bool]) -> Val {
    let elems: Vec<Val> = bits.iter().map(|&b| two_val(b)).collect();
    list_val(&elems)
}

fn wedge_val(u: usize, v: usize, wt: &[bool]) -> Val {
    Val::Pair(
        Box::new(Val::Pair(
            Box::new(nat_to_tally(u)),
            Box::new(nat_to_tally(v)),
        )),
        Box::new(w2_val(wt)),
    )
}

fn cached_dls() -> &'static LoadedProgram {
    static CELL: OnceLock<LoadedProgram> = OnceLock::new();
    CELL.get_or_init(|| {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("examples")
            .join("dyadic_local_search.mupv");
        with_large_stack(move || {
            load_and_elaborate_mupv_file(&path, &[])
                .expect("dyadic_local_search.mupv must load and check")
        })
    })
}

fn proof_contains_lem(p: &KProof) -> bool {
    match p {
        KProof::Lem(_) => true,
        KProof::Ax(_) | KProof::Hyp(_) | KProof::Lemma(_, _) | KProof::TopI | KProof::EqI(_) => {
            false
        }
        KProof::BotE(_, a)
        | KProof::AndE1(a)
        | KProof::AndE2(a)
        | KProof::OrI1(a, _)
        | KProof::OrI2(_, a)
        | KProof::ImpI(_, a)
        | KProof::ForallI(_, a)
        | KProof::ForallE(a, _)
        | KProof::ExistsI(_, _, _, a)
        | KProof::EqSym(a) => proof_contains_lem(a),
        KProof::AndI(a, b)
        | KProof::ImpE(a, b)
        | KProof::ExistsE(_, a, b)
        | KProof::EqE(_, a, b)
        | KProof::EqTrans(a, b) => proof_contains_lem(a) || proof_contains_lem(b),
        KProof::OrE(a, b, c) => {
            proof_contains_lem(a) || proof_contains_lem(b) || proof_contains_lem(c)
        }
        KProof::SumCases {
            left_branch,
            right_branch,
            ..
        } => proof_contains_lem(left_branch) || proof_contains_lem(right_branch),
    }
}

#[test]
fn commutative_ir_optimizer_eliminates_dead_counterexamples() {
    with_large_stack(|| {
        let src = include_str!("../examples/extraction_showcase.mupv");
        let (_mod_name, _entries, checked) =
            parse_and_elaborate_mupv(src).expect("extraction_showcase.mupv must elaborate");

        let bnot_idx = find_thm_idx(&checked, "bnot_inverse");
        let bnot_res =
            extract_pi2_witness(&checked, bnot_idx, false).expect("extract bnot_inverse");
        let bnot_ir = emit_target(
            TargetLang::Ir,
            "opt_bnot",
            &[ExtractedArtifact::Witness(bnot_res.clone())],
            &[],
        );
        let bnot_lines: Vec<&str> = bnot_ir.lines().collect();
        assert!(
            bnot_lines.len() <= 8,
            "expected commutative-converted bnot_inverse IR <= 8 lines, got {}:\n{}",
            bnot_lines.len(),
            bnot_ir
        );
        assert!(
            !bnot_ir.contains("let "),
            "unexpected dead counterexample let-bindings in bnot_inverse IR:\n{}",
            bnot_ir
        );

        let pred_idx = find_thm_idx(&checked, "pred_decomp");
        let pred_res =
            extract_pi2_witness(&checked, pred_idx, false).expect("extract pred_decomp");
        let pred_ir = emit_target(
            TargetLang::Ir,
            "opt_pred",
            &[ExtractedArtifact::Witness(pred_res.clone())],
            &[],
        );
        let pred_lines: Vec<&str> = pred_ir.lines().collect();
        assert!(
            pred_lines.len() <= 25,
            "expected commutative-converted pred_decomp IR <= 25 lines, got {}:\n{}",
            pred_lines.len(),
            pred_ir
        );

        for n in 0..=6usize {
            let arg = nat_to_tally(n);
            let mut env = HashMap::new();
            env.insert(pred_res.params[0].0.clone(), HVal::Base(arg.clone()));
            let wit = match eval_htm(&env, &pred_res.body) {
                HVal::Base(v) => v,
                other => panic!("expected base witness Val, got {:?}", other),
            };
            assert_eq!(
                eval_delta0_fm(&pred_res.matrix_ctx, &[wit, arg], &pred_res.matrix_fm),
                Ok(true),
                "simplified pred_decomp failed oracle for n={}",
                n
            );
        }
    });
}

#[test]
fn theorem_5_2_open_delta0_lem_and_by_cases_across_inductive_sorts() {
    with_large_stack(|| {
        let src = r#"
module open_delta0_lem_suite

import std.bool
import std.tally
import std.list
import std.tree

type RoseTwo := mu R. Two * List(R)

theorem lem_zero (z : Zero) : z = z \/ ~(z = z) [muIPV] := by {
  delta0_lem
}

theorem lem_one (u : One) : u = () \/ ~(u = ()) [muIPV] := by {
  delta0_lem
}

theorem lem_sum_two_n1 (s : Two + N1) :
  s = inl[Two, N1](tt) \/ ~(s = inl[Two, N1](tt)) [muIPV] := by {
  delta0_lem
}

theorem lem_prod_n1_w2 (p : N1 * W2) (w : W2) :
  p = (0, w) \/ ~(p = (0, w)) [muIPV] := by {
  delta0_lem
}

theorem lem_tree_sub_eq (t1 : PureTree) (t2 : PureTree) :
  (t1 <= t2 \/ t2 = leaf) \/ ~(t1 <= t2 \/ t2 = leaf) [muIPV] := by {
  delta0_lem
}

theorem lem_rose_sub (b : Two) (r : RoseTwo) :
  b <= r \/ ~(b <= r) [muIPV] := by {
  delta0_lem
}

theorem lem_cross_bforall (w : W2) (p : N1 * W2) :
  (forall (x : W2 <= p), w <= x) \/ ~(forall (x : W2 <= p), w <= x) [muIPV] := by {
  delta0_lem
}

theorem lem_cross_bexists (n : N1) (s : Two + N1) :
  (exists (k : N1 <= s), k = n) \/ ~(exists (k : N1 <= s), k = n) [muIPV] := by {
  delta0_lem
}

theorem lem_strict_bquants (n : N1) (w : W2) :
  ((forall (x : N1 < n), x = 0) /\ (exists (b : W2 < w), ~(b = nil[Two]))) \/
  ~((forall (x : N1 < n), x = 0) /\ (exists (b : W2 < w), ~(b = nil[Two]))) [muIPV] := by {
  delta0_lem
}

theorem lem_imp_neg (b : Two) (r : RoseTwo) :
  (~(b = tt) -> b <= r) \/ ~(~(b = tt) -> b <= r) [muIPV] := by {
  delta0_lem
}

theorem by_cases_rose_wit (r : RoseTwo) :
  exists (b : Two), (tt <= r -> b = tt) /\ (~(tt <= r) -> b = ff) [muIPV] := by {
  by_cases (tt <= r) {
    hpos =>
      exists tt
      split {
        intro _;
        refl
      } {
        intro hneg;
        exfalso
        apply hneg {
          exact hpos
        }
      }
  | hneg =>
      exists ff
      split {
        intro hpos;
        exfalso
        apply hneg {
          exact hpos
        }
      } {
        intro _;
        refl
      }
  }
}
"#;
        let prog = load_inline_with_stdlib("delta0_lem_sorts", src)
            .expect("Theorem 5.2 open Delta0 LEM suite must elaborate and check");

        for entry in &prog.entries[prog.root_start_idx..] {
            assert!(
                !proof_contains_lem(&entry.proof),
                "constructive theorem `{}` must not contain KProof::Lem",
                entry.name
            );
        }
        for thm in &prog.checked[prog.root_start_idx..] {
            assert_eq!(
                thm.actual_footprint,
                Footprint::mu_ipv(),
                "expected [muIPV] footprint on `{}`",
                thm.name
            );
        }

        let target_names: Vec<String> = prog.entries[prog.root_start_idx..]
            .iter()
            .map(|e| e.name.clone())
            .collect();
        let sliced = slice_module_by_names(&prog.entries, prog.root_start_idx, &target_names)
            .expect("slice open_delta0_lem_suite theorems");

        let sexpr = print_module("open_delta0_lem_suite", &sliced);
        let (rt_name, rt_entries) = parse_module(&sexpr).expect("parse roundtrip sexpr");
        assert_eq!(rt_name, "open_delta0_lem_suite");
        check_module(&rt_entries).expect("recheck roundtrip sexpr module");

        let rocq_src =
            export_module_to_rocq("open_delta0_lem_suite", &sliced).expect("export to Rocq");
        let coqc_out = verify_with_coqc(&rocq_src, &default_rocq_theories_dir())
            .expect("live coqc on open_delta0_lem_suite");
        assert!(
            coqc_out.contains("Closed under the global context"),
            "missing global closure on open_delta0_lem_suite:\n{}",
            coqc_out
        );
    });
}

#[test]
fn stdlib_dyadic_and_dyadic_local_search_oracles_and_coqc() {
    with_large_stack(|| {
        let root_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let dy_path = root_dir.join("stdlib").join("dyadic.mupv");
        let dy_mod = load_and_elaborate_mupv_file(&dy_path, &[])
            .expect("prover/stdlib/dyadic.mupv must load and check");
        for thm in &dy_mod.checked[dy_mod.root_start_idx..] {
            assert_eq!(
                thm.actual_footprint,
                Footprint::mu_ipv(),
                "std.dyadic theorem `{}` must be [muIPV]",
                thm.name
            );
        }

        let z_idx = find_thm_idx(&dy_mod.checked, "dyadic_zero_or_pos_witness");
        let z_res = extract_pi2_witness(&dy_mod.checked, z_idx, false)
            .expect("extract dyadic_zero_or_pos_witness");
        assert!(!z_res.used_neg_trans);
        for bits in [
            vec![],
            vec![false],
            vec![true],
            vec![false, true],
        ] {
            let w = w2_val(&bits);
            let mut env = HashMap::new();
            env.insert(z_res.params[0].0.clone(), HVal::Base(w.clone()));
            let wit = match eval_htm(&env, &z_res.body) {
                HVal::Base(v) => v,
                other => panic!("expected Two witness Val, got {:?}", other),
            };
            assert_eq!(
                eval_delta0_fm(&z_res.matrix_ctx, &[wit, w], &z_res.matrix_fm),
                Ok(true),
                "dyadic_zero_or_pos_witness failed oracle on bits {:?}",
                bits
            );
        }

        let dls_path = root_dir.join("examples").join("dyadic_local_search.mupv");
        let report = inspect_mupv_file(&dls_path, &[]).expect("inspect dyadic_local_search.mupv");
        assert!(
            report.errors.is_empty(),
            "unexpected inspect errors: {:?}",
            report.errors
        );
        assert!(
            report.holes.is_empty(),
            "unexpected open holes: {:?}",
            report.holes
        );

        let find_insp = |name: &str| {
            report
                .theorems
                .iter()
                .find(|t| t.name == name)
                .unwrap_or_else(|| panic!("missing inspected theorem `{}`", name))
        };
        assert_eq!(
            find_insp("wgraph_has_active_edge_dec").actual_footprint,
            Some(Footprint::mu_ipv())
        );
        let imp_insp = find_insp("dyadic_improving_step_witness");
        assert_eq!(imp_insp.actual_footprint, Some(Footprint::mu_ipv()));
        assert!(imp_insp.extractable_pi2);
        assert!(!imp_insp.extractable_kpt);

        let is22_insp = find_insp("dyadic_cut_bitwidth_max_is22");
        assert_eq!(is22_insp.actual_footprint, Some(Footprint::mu_isi2(2)));
        assert!(!is22_insp.extractable_pi2);
        assert!(!is22_insp.extractable_kpt);

        let s22_insp = find_insp("dyadic_local_opt_or_dominating_cut_s22");
        assert_eq!(s22_insp.actual_footprint, Some(Footprint::mu_si2(2)));
        assert!(!s22_insp.extractable_pi2);
        assert!(!s22_insp.extractable_kpt);

        let dls = cached_dls();
        let imp_idx = find_thm_idx(&dls.checked, "dyadic_improving_step_witness");
        let imp_res = extract_pi2_witness(&dls.checked, imp_idx, false)
            .expect("extract dyadic_improving_step_witness");
        assert!(!imp_res.used_neg_trans);

        let wt_bound = w2_val(&[true]);
        let g = list_val(&[wedge_val(0, 1, &[true])]);
        let c_empty_cut = w2_val(&[false, false]); // flip0 -> [true, false] increases active edge weight to "1"
        let c_opt_cut = w2_val(&[false, true]); // already cuts edge (0, 1) -> local opt

        for c_in in [&c_empty_cut, &c_opt_cut] {
            let mut env = HashMap::new();
            env.insert(imp_res.params[0].0.clone(), HVal::Base(g.clone()));
            env.insert(imp_res.params[1].0.clone(), HVal::Base(wt_bound.clone()));
            env.insert(imp_res.params[2].0.clone(), HVal::Base((*c_in).clone()));
            let wit = match eval_htm(&env, &imp_res.body) {
                HVal::Base(v) => v,
                other => panic!("expected W2 witness Val, got {:?}", other),
            };
            assert_eq!(
                eval_delta0_fm(
                    &imp_res.matrix_ctx,
                    &[wit, g.clone(), wt_bound.clone(), (*c_in).clone()],
                    &imp_res.matrix_fm
                ),
                Ok(true),
                "dyadic_improving_step_witness failed oracle on c_in={:?}",
                c_in
            );
        }

        // Live rustc + python3 verification on extracted dyadic_improving_step_witness.
        let tmp_dir = unique_tmp_dir("dyadic_codegen");
        let artifact = [ExtractedArtifact::Witness(imp_res.clone())];

        let rs_code = emit_target(TargetLang::Rust, "dyadic_ls_mod", &artifact, &[]);
        let rs_driver = format!(
            "{}\n\nfn w2_of(bits: &[bool]) -> Val {{\n\
             \tlet mut acc = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));\n\
             \tfor &b in bits.iter().rev() {{\n\
             \t\tacc = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(Box::new(bool_to_two(b)), Box::new(acc))))));\n\
             \t}}\n\
             \tacc\n\
             }}\n\
             fn main() {{\n\
             \tlet edge = Val::Pair(Box::new(Val::Pair(Box::new(nat_to_tally(0)), Box::new(nat_to_tally(1)))), Box::new(w2_of(&[true])));\n\
             \tlet g = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(Box::new(edge), Box::new(Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))))))))));\n\
             \tlet wb = w2_of(&[true]);\n\
             \tlet c0 = w2_of(&[false, false]);\n\
             \tlet c_opt = w2_of(&[false, true]);\n\
             \tlet w_imp = extract_dyadic_improving_step_witness(g.clone(), wb.clone(), c0);\n\
             \tassert_eq!(w_imp, w2_of(&[true, false]));\n\
             \tlet w_same = extract_dyadic_improving_step_witness(g, wb, c_opt.clone());\n\
             \tassert_eq!(w_same, c_opt);\n\
             \tprintln!(\"PHASE8_DYADIC_RUST_OK\");\n\
             }}\n",
            rs_code
        );
        let rs_path = tmp_dir.join("dyadic_driver.rs");
        let bin_path = tmp_dir.join("dyadic_driver");
        fs::write(&rs_path, rs_driver).expect("write Rust driver");
        let rc = Command::new("rustc")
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
            .expect("compile extracted Rust driver");
        assert!(
            rc.status.success(),
            "rustc failed:\n{}",
            String::from_utf8_lossy(&rc.stderr)
        );
        let run_rs = Command::new(&bin_path).output().expect("run Rust binary");
        assert!(
            run_rs.status.success()
                && String::from_utf8_lossy(&run_rs.stdout).contains("PHASE8_DYADIC_RUST_OK"),
            "Rust binary failed:\n{}",
            String::from_utf8_lossy(&run_rs.stderr)
        );

        let py_code = emit_target(TargetLang::Python, "dyadic_ls_mod", &artifact, &[]);
        let py_driver = format!(
            "{}\n\nif __name__ == \"__main__\":\n\
             \tdef w2_of(bits):\n\
             \t\tacc = (\"fold\", (\"inl\", (\"unit\",)))\n\
             \t\tfor b in reversed(bits):\n\
             \t\t\tacc = (\"fold\", (\"inr\", (\"pair\", bool_to_two(b), acc)))\n\
             \t\treturn acc\n\
             \tedge = (\"pair\", (\"pair\", nat_to_tally(0), nat_to_tally(1)), w2_of([True]))\n\
             \tg = (\"fold\", (\"inr\", (\"pair\", edge, (\"fold\", (\"inl\", (\"unit\",))))))\n\
             \twb = w2_of([True])\n\
             \tc0 = w2_of([False, False])\n\
             \tc_opt = w2_of([False, True])\n\
             \tassert extract_dyadic_improving_step_witness(g, wb, c0) == w2_of([True, False])\n\
             \tassert extract_dyadic_improving_step_witness(g, wb, c_opt) == c_opt\n\
             \tprint(\"PHASE8_DYADIC_PYTHON_OK\")\n",
            py_code
        );
        let py_path = tmp_dir.join("dyadic_driver.py");
        fs::write(&py_path, py_driver).expect("write Python driver");
        let run_py = Command::new("python3")
            .arg(py_path.to_str().unwrap())
            .output()
            .expect("run Python driver");
        assert!(
            run_py.status.success()
                && String::from_utf8_lossy(&run_py.stdout).contains("PHASE8_DYADIC_PYTHON_OK"),
            "Python driver failed:\n{}",
            String::from_utf8_lossy(&run_py.stderr)
        );
        let _ = fs::remove_dir_all(&tmp_dir);

        // Live coqc verification on targeted slice of both wgraph_has_active_edge_dec and Tier-2 dichotomy.
        let sliced = slice_module_by_names(
            &dls.entries,
            dls.root_start_idx,
            &[
                "wgraph_has_active_edge_dec".to_string(),
                "dyadic_local_opt_or_dominating_cut_s22".to_string(),
            ],
        )
        .expect("slice dyadic_local_search targets");
        let rocq_src =
            export_module_to_rocq("dyadic_local_search_slice", &sliced).expect("export Rocq slice");
        let coqc_out = verify_with_coqc(&rocq_src, &default_rocq_theories_dir())
            .expect("live coqc on dyadic_local_search slice");
        assert!(
            coqc_out.contains("Closed under the global context"),
            "missing global closure on dyadic_local_search slice:\n{}",
            coqc_out
        );
    });
}

#[test]
fn adversarial_delta0_lem_and_tier2_extraction_rejections() {
    with_large_stack(|| {
        // 1. `delta0_lem` must reject unbounded quantifiers.
        let bad_unbounded = r#"
module bad_unbounded
theorem bad_u (n : N1) : (forall (x : N1), x = x) \/ ~(forall (x : N1), x = x) [muIPV] := by {
  delta0_lem
}
"#;
        let err_u = parse_and_elaborate_mupv(bad_unbounded)
            .expect_err("delta0_lem must reject unbounded quantifiers");
        assert!(
            err_u.message.contains("Delta^sub_0") || err_u.message.contains("by_lem"),
            "unexpected error: {}",
            err_u
        );

        // 2. `by_cases` must reject norm-bounded (non-Delta^sub_0) formulas.
        let bad_norm_bnd = r#"
module bad_norm_bnd
theorem bad_nb (w : W2) : (exists (x : W2 <=_norm w), x = w) \/ ~(exists (x : W2 <=_norm w), x = w) [muIPV] := by {
  by_cases (exists (x : W2 <=_norm w), x = w) {
    hp => left; exact hp
  | hn => right; exact hn
  }
}
"#;
        let err_nb = parse_and_elaborate_mupv(bad_norm_bnd)
            .expect_err("by_cases must reject norm-bounded quantifiers");
        assert!(
            err_nb.message.contains("Delta^sub_0"),
            "unexpected error: {}",
            err_nb
        );

        // 3. `delta0_lem` must reject malformed disjunctions `A \/ B` where B != ~A.
        let bad_shape = r#"
module bad_shape
theorem bad_s (w : W2) : w = w \/ w = w [muIPV] := by {
  delta0_lem
}
"#;
        let err_s = parse_and_elaborate_mupv(bad_shape)
            .expect_err("delta0_lem must reject goals not of form phi \\/ ~phi");
        assert!(
            err_s.message.contains("phi \\/ ~phi") || err_s.message.contains("expects"),
            "unexpected error: {}",
            err_s
        );

        // 4. Reject extraction of [muIS2(2)] and [muS2(2)] showcase theorems, plus a Pi_2-shaped goal
        //    whose proof invokes a [muIS2(2)] lemma.
        let dls = cached_dls();
        let is22_idx = find_thm_idx(&dls.checked, "dyadic_cut_bitwidth_max_is22");
        let s22_idx = find_thm_idx(&dls.checked, "dyadic_local_opt_or_dominating_cut_s22");
        assert!(extract_pi2_witness(&dls.checked, is22_idx, false).is_err());
        assert!(extract_kpt_protocol(&dls.checked, is22_idx).is_err());
        assert!(extract_pi2_witness(&dls.checked, s22_idx, false).is_err());
        assert!(extract_kpt_protocol(&dls.checked, s22_idx).is_err());

        let pi2_via_tier2 = r#"
module pi2_via_tier2_mod

lemma helper_is22 (n : N1) :
  (exists (x : N1 <=_norm n), forall (y : N1 <=_norm n), x = x) [muIS2(2)] := by {
  n1_ind n {
    zero => bexists 0 { refl } { intro y hy; refl }
  | succ k ih => bexists succ(k) { refl } { intro y hy; refl }
  }
}

theorem pi2_leaks_tier2 (n : N1) : (exists (y : N1), y = y) [muIS2(2)] := by {
  have h : exists (x : N1 <=_norm n), forall (y : N1 <=_norm n), x = x := helper_is22(n);
  exists n
  refl
}
"#;
        let (_m, _e, checked_leak) = parse_and_elaborate_mupv(pi2_via_tier2)
            .expect("pi2_via_tier2_mod must pass Layer 1 checking");
        let leak_idx = find_thm_idx(&checked_leak, "pi2_leaks_tier2");
        assert_eq!(checked_leak[leak_idx].actual_footprint, Footprint::mu_isi2(2));
        let e_pi2 = extract_pi2_witness(&checked_leak, leak_idx, false)
            .expect_err("Pi_2 goal invoking [muIS2(2)] lemma must be rejected by Pi_2 extractor");
        assert!(e_pi2.contains("tier > 1"), "unexpected error: {}", e_pi2);
        let e_kpt = extract_kpt_protocol(&checked_leak, leak_idx)
            .expect_err("Pi_2 goal invoking [muIS2(2)] lemma must be rejected by KPT extractor");
        assert!(!e_kpt.is_empty());
    });
}
