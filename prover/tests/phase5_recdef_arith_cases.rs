use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use mupv_prover::extract::{
    eval_htm, extract_pi2_witness, extract_program_code, ExtractionMode, HVal,
    Pi2ExtractionResult, TargetLang, VarId,
};
use mupv_prover::format::{parse_module, print_module};
use mupv_prover::kernel::{check_module, CheckedThm, Footprint};
use mupv_prover::rocq_bridge::{
    default_rocq_theories_dir, export_module_to_rocq, verify_with_coqc,
};
use mupv_prover::semantics::{eval_delta0_fm, nat_to_tally, tally_to_nat, Val};
use mupv_prover::surface::{
    default_stdlib_dir, load_and_elaborate_mupv_file, parse_and_elaborate_mupv, LoadedProgram,
};

static TMP_ID: AtomicU64 = AtomicU64::new(0);

fn unique_tmp_dir(tag: &str) -> PathBuf {
    let n = TMP_ID.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "mupv_phase5_{}_{}_{}",
        tag,
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create phase5 temp dir");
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
        .expect("spawn phase5 test thread with 64 MiB stack")
        .join()
        .expect("phase5 test thread panicked")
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

fn assert_all_muipv_and_roundtrip(label: &str, prog: &LoadedProgram) {
    for thm in &prog.checked {
        assert_eq!(
            thm.actual_footprint,
            Footprint::mu_ipv(),
            "`{}` theorem `{}` leaked actual footprint {}",
            label,
            thm.name,
            thm.actual_footprint
        );
        assert_eq!(
            thm.exported_footprint,
            Footprint::mu_ipv(),
            "`{}` theorem `{}` exported non-muIPV footprint {}",
            label,
            thm.name,
            thm.exported_footprint
        );
    }
    let sexpr = print_module(&prog.root_module, &prog.entries);
    let (rt_name, rt_entries) = parse_module(&sexpr)
        .unwrap_or_else(|e| panic!("roundtrip parse failed on `{}`: {}", label, e));
    assert_eq!(rt_name, prog.root_module);
    let rt_checked = check_module(&rt_entries)
        .unwrap_or_else(|e| panic!("roundtrip check failed on `{}`: {}", label, e));
    assert_eq!(rt_checked.len(), prog.checked.len());
}

fn verify_rocq_live(label: &str, prog: &LoadedProgram) {
    let coq_src = export_module_to_rocq(&prog.root_module, &prog.entries)
        .unwrap_or_else(|e| panic!("Rocq export failed on `{}`: {}", label, e));
    let theories_dir = default_rocq_theories_dir();
    let coqc_out = verify_with_coqc(&coq_src, &theories_dir)
        .unwrap_or_else(|e| panic!("live coqc failed on `{}`: {}", label, e));
    assert!(
        coqc_out.contains("Closed under the global context"),
        "expected axiom-free verification on `{}`, got:\n{}",
        label,
        coqc_out
    );
}

fn two_val(b: bool) -> Val {
    if b {
        Val::Inr(Box::new(Val::Unit))
    } else {
        Val::Inl(Box::new(Val::Unit))
    }
}

fn val_to_bool(v: &Val) -> bool {
    match v {
        Val::Inl(u) if matches!(u.as_ref(), Val::Unit) => false,
        Val::Inr(u) if matches!(u.as_ref(), Val::Unit) => true,
        other => panic!("expected Two value, got {:?}", other),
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

fn lit_val(var: usize, pol: bool) -> Val {
    Val::Pair(Box::new(nat_to_tally(var)), Box::new(two_val(pol)))
}

fn clause3_val(l1: (usize, bool), l2: (usize, bool), l3: (usize, bool)) -> Val {
    Val::Pair(
        Box::new(lit_val(l1.0, l1.1)),
        Box::new(Val::Pair(
            Box::new(lit_val(l2.0, l2.1)),
            Box::new(lit_val(l3.0, l3.1)),
        )),
    )
}

fn cnf3_val(clauses: &[((usize, bool), (usize, bool), (usize, bool))]) -> Val {
    let mut acc = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));
    for &(c1, c2, c3) in clauses.iter().rev() {
        acc = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(
            Box::new(clause3_val(c1, c2, c3)),
            Box::new(acc),
        )))));
    }
    acc
}

fn eval_lit_oracle(env: &[bool], lit: &Val) -> bool {
    let (idx_v, pol_v) = match lit {
        Val::Pair(a, b) => (a.as_ref(), b.as_ref()),
        other => panic!("expected Lit Pair, got {:?}", other),
    };
    let idx = tally_to_nat(idx_v).expect("Lit var index must be N1");
    let pol = val_to_bool(pol_v);
    let bit = env.get(idx).copied().unwrap_or(false);
    bit == pol
}

fn eval_clause3_oracle(env: &[bool], clause: &Val) -> bool {
    match clause {
        Val::Pair(l1, rest) => match rest.as_ref() {
            Val::Pair(l2, l3) => {
                eval_lit_oracle(env, l1)
                    || eval_lit_oracle(env, l2)
                    || eval_lit_oracle(env, l3)
            }
            other => panic!("expected inner Clause3 pair, got {:?}", other),
        },
        other => panic!("expected Clause3 pair, got {:?}", other),
    }
}

fn eval_pi2_base(res: &Pi2ExtractionResult, args: &[Val]) -> Val {
    assert_eq!(res.params.len(), args.len());
    let mut env: HashMap<VarId, HVal> = HashMap::new();
    for ((var, _), arg) in res.params.iter().zip(args.iter()) {
        env.insert(var.clone(), HVal::Base(arg.clone()));
    }
    match eval_htm(&env, &res.body) {
        HVal::Base(v) => v,
        other => panic!(
            "expected base witness Val for `{}`, got {:?}",
            res.theorem_name, other
        ),
    }
}

#[test]
fn closed_map_id_and_remark_4_6_finite_rec_defs() {
    with_large_stack(|| {
        let src = r#"
module phase5_remark_4_6

import std.bool
import std.tally
import std.list
import std.tree

type W2List := List(W2)

rec def is_even (n : N1) : Two :=
  match n {
    zero => tt
  | succ k rec => bnot(rec)
  }

rec def parity_w2 (w : W2) : Two :=
  match w {
    nil => ff
  | cons h t rec => case h { inl u => rec | inr u2 => bnot(rec) }
  }

rec def tree_has_node (t : PureTree) : Two :=
  match t {
    leaf => ff
  | node l r rl rr => tt
  }

rec def alt_step (n : N1) : Two :=
  on n step (z => case z { inl u => tt | inr r => bnot(r) })

rec def w2list_nonempty (xs : W2List) : Two :=
  on xs step (z => case z { inl u => ff | inr p => tt })

theorem even_two_eval : is_even(succ(succ(0))) = tt [muIPV] := by {
  rw is_even_succ(succ(0))
  rw is_even_succ(0)
  rw is_even_zero
  simp_eq
}

theorem parity_w2_cons_eval (h : Two) (t : W2) :
  parity_w2(in[W2](inr[One, Two * W2]((h, t)))) = case h { inl u => parity_w2(t) | inr u2 => bnot(parity_w2(t)) } [muIPV] := by {
  exact parity_w2_cons(h, t)
}

theorem tree_has_node_eval (l : PureTree) (r : PureTree) :
  tree_has_node(node(l, r)) = tt [muIPV] := by {
  exact tree_has_node_node(l, r)
}

theorem alt_step_zero_eval :
  alt_step(0) = tt [muIPV] := by {
  rw alt_step_unfold(inl[One, N1](()))
  simp_eq
}

theorem w2list_nonempty_cons_eval (w : W2) (rest : W2List) :
  w2list_nonempty(in[W2List](inr[One, W2 * W2List]((w, rest)))) = tt [muIPV] := by {
  rw w2list_nonempty_unfold(inr[One, W2 * W2List]((w, rest)))
  simp_eq
}

theorem closed_map_id_prod (p : Two * Two) :
  map[X : Two => Two * Two](p, y => y) = p [muIPV] := by {
  simp_eq
}

theorem closed_map_id_mu (w : W2) :
  map[X : Two => W2](w, y => y) = w [muIPV] := by {
  simp_eq
}

theorem closed_map_id_sum (s : One + (Two * W2)) :
  map[X : Two * W2 => One + (Two * W2)](s, p => p) = s [muIPV] := by {
  simp_eq
}
"#;
        let prog = load_inline_with_stdlib("remark_4_6", src)
            .expect("Remark 4.6 finite rec_def module must elaborate");

        // Verify all auto-synthesized Remark 4.6 helper theorems exist at muIPV.
        for thm_name in [
            "is_even_norm_le",
            "is_even_zero",
            "is_even_succ",
            "parity_w2_norm_le",
            "parity_w2_nil",
            "parity_w2_cons",
            "tree_has_node_norm_le",
            "tree_has_node_leaf",
            "tree_has_node_node",
            "alt_step_norm_le",
            "alt_step_unfold",
            "w2list_nonempty_norm_le",
            "w2list_nonempty_unfold",
        ] {
            let idx = find_thm_idx(&prog.checked, thm_name);
            assert_eq!(prog.checked[idx].actual_footprint, Footprint::mu_ipv());
        }

        assert_all_muipv_and_roundtrip("phase5_remark_4_6", &prog);
        verify_rocq_live("phase5_remark_4_6", &prog);
    });
}

#[test]
fn equation_compiler_bounded_by_and_n1_automation() {
    with_large_stack(|| {
        let src = r#"
module phase5_bounded_rec_arith

import std.bool
import std.tally
import std.list
import std.tree

rec def mul2_sq_bound (n : N1) : N1 bounded_by n * succ(n) :=
  match n {
    zero => 0
  | succ k rec => succ(succ(rec))
  }

rec def scale_n1 (n : N1) (c : N1) : N1 bounded_by n * c :=
  match n {
    zero => 0
  | succ k rec => rec + c
  }

rec def capped_step (n : N1) (b : N1) : N1 bounded_by b :=
  match n {
    zero => 0
  | succ k rec => b
  }

rec def w2_cat (u : W2) (v : W2) : W2 bounded_by (u, v) :=
  match u {
    nil => v
  | cons h t rec => in[W2](inr[One, Two * W2]((h, rec)))
  }

rec def tree_mirror_rec (t : PureTree) : PureTree bounded_by t :=
  match t {
    leaf => leaf
  | node l r rl rr => node(rr, rl)
  }

rec def tree_internal (t : PureTree) : N1 bounded_by t :=
  match t {
    leaf => 0
  | node l r rl rr => succ(rl + rr)
  }

def raw_dbl_at (n : N1) (b : N1) : N1 :=
  iter[N1](n, z => case z { inl u => 0 | inr rec => rec + 2 }, b)

theorem ring_square (a : N1) (b : N1) :
  (a + b) * (a + b) = a * a + 2 * a * b + b * b [muIPV] := by {
  n1_ring
}

theorem ring_dist_foil (x : N1) (y : N1) :
  (x + 1) * (y + 2) = x * y + 2 * x + y + 2 [muIPV] := by {
  n1_ring
}

theorem scale_step_ring (k : N1) (c : N1) :
  scale_n1(succ(k), c) * 2 = 2 * scale_n1(k, c) + 2 * c [muIPV] := by {
  rw scale_n1_succ(k, c)
  n1_ring
}

theorem linarith_trans_mono (a : N1) (b : N1) (c : N1) :
  a <= b -> |b| <= |c| -> |a + 1| <= |succ(c)| [muIPV] := by {
  intro hab hbc;
  n1_linarith
}

theorem linarith_mul2_bound (n : N1) :
  |mul2_sq_bound(n)| <= |n * succ(n) + 1| [muIPV] := by {
  have h : |mul2_sq_bound(n)| <= |n * succ(n)| := by { exact mul2_sq_bound_norm_le(n) }
  n1_linarith
}

theorem raw_dbl_unfold_succ (k : N1) (b : N1) :
  |raw_dbl_at(k, b) + 2| <= |b| -> raw_dbl_at(succ(k), b) = raw_dbl_at(k, b) + 2 [muIPV] := by {
  intro hb;
  unfold_iter {
    n1_linarith
  }
  simp_eq
}

theorem tree_mirror_involution_rec (t : PureTree) :
  tree_mirror_rec(tree_mirror_rec(t)) = t [muIPV] := by {
  sub_ind t { (x, hbx, ihx) =>
    cases x as hx {
      leaf =>
        rw tree_mirror_rec_leaf
        rw tree_mirror_rec_leaf
        refl
    | node l r =>
        have hl : l <= out(node(l, r)) := by { exact node_left_sub_out(l, r) }
        have hr : r <= out(node(l, r)) := by { exact node_right_sub_out(l, r) }
        have ihl : tree_mirror_rec(tree_mirror_rec(l)) = l := by { apply ihx(l) { rw hx; exact hl } }
        have ihr : tree_mirror_rec(tree_mirror_rec(r)) = r := by { apply ihx(r) { rw hx; exact hr } }
        rw tree_mirror_rec_node(l, r)
        rw tree_mirror_rec_node(tree_mirror_rec(r), tree_mirror_rec(l))
        rw ihl
        rw ihr
        refl
    }
  }
}
"#;
        let prog = load_inline_with_stdlib("bounded_arith", src)
            .expect("bounded_by rec_def and n1 automation module must elaborate");

        // Scrutinee-dependent bounds generate `__<name>_bound_irrel`, while constant bound `b` does not.
        let _ = find_thm_idx(&prog.checked, "__mul2_sq_bound_bound_inv");
        let _ = find_thm_idx(&prog.checked, "__mul2_sq_bound_bound_irrel");
        let _ = find_thm_idx(&prog.checked, "mul2_sq_bound_norm_le");
        let _ = find_thm_idx(&prog.checked, "mul2_sq_bound_zero");
        let _ = find_thm_idx(&prog.checked, "mul2_sq_bound_succ");
        let _ = find_thm_idx(&prog.checked, "__scale_n1_bound_inv");
        let _ = find_thm_idx(&prog.checked, "__scale_n1_bound_irrel");
        let _ = find_thm_idx(&prog.checked, "scale_n1_norm_le");
        let _ = find_thm_idx(&prog.checked, "scale_n1_zero");
        let _ = find_thm_idx(&prog.checked, "scale_n1_succ");
        let _ = find_thm_idx(&prog.checked, "capped_step_norm_le");
        let _ = find_thm_idx(&prog.checked, "w2_cat_norm_le");
        let _ = find_thm_idx(&prog.checked, "w2_cat_nil");
        let _ = find_thm_idx(&prog.checked, "w2_cat_cons");
        let _ = find_thm_idx(&prog.checked, "tree_mirror_rec_leaf");
        let _ = find_thm_idx(&prog.checked, "tree_mirror_rec_node");
        let _ = find_thm_idx(&prog.checked, "tree_internal_leaf");
        let _ = find_thm_idx(&prog.checked, "tree_internal_node");

        assert_all_muipv_and_roundtrip("phase5_bounded_rec_arith", &prog);
        verify_rocq_live("phase5_bounded_rec_arith", &prog);
    });
}

#[test]
fn algebraic_cases_and_stdlib_prop_tseitin_extraction() {
    with_large_stack(|| {
        // Part A: `cases scrut as h` across all algebraic constructors + general `in v`.
        let cases_src = r#"
module phase5_cases_all

import std.bool
import std.tally
import std.list
import std.tree

theorem cases_two_and_eq (b : Two) : bnot(bnot(b)) = b [muIPV] := by {
  cases b as hb {
    ff => simp_eq
  | tt => simp_eq
  }
}

theorem cases_n1_test (n : N1) :
  (n = 0) \/ (exists (k : N1 <= n), n = succ(k)) [muIPV] := by {
  cases n {
    0 => left; refl
  | succ k =>
      right
      bexists k {
        exact n1_le_succ(k)
      } {
        refl
      }
  }
}

theorem cases_as_n1_hyp (n : N1) (m : N1) :
  n = m -> (m = 0) \/ (exists (k : N1 <=_norm m), m = succ(k)) [muIPV] := by {
  intro hnm;
  cases n as hn {
    0 => left; rw <- hnm; exact hn
  | succ k =>
      right
      bexists k {
        rw <- hnm
        rw hn
        n1_linarith
      } {
        rw <- hnm
        exact hn
      }
  }
}

theorem cases_list_test (w : W2) : w = w [muIPV] := by {
  cases w as hw {
    nil => refl
  | cons h t => refl
  }
}

theorem cases_tree_test (t : PureTree) :
  (t = leaf) \/ (exists (l : PureTree <= t), exists (r : PureTree <= t), t = node(l, r)) [muIPV] := by {
  cases t {
    leaf => left; refl
  | node l r =>
      right
      bexists l {
        exact node_left_sub(l, r)
      } {
        bexists r {
          exact node_right_sub(l, r)
        } {
          refl
        }
      }
  }
}

theorem cases_prod_sum_mu (p : Two * N1) (s : Two + N1) (x : W2) :
  (p = (fst(p), snd(p))) /\ ((s = s) /\ (x = in[W2](out(x)))) [muIPV] := by {
  cases p as hp {
    (a, b) =>
      split {
        simp_eq
      } {
        split {
          cases s as hs {
            inl l => refl
          | inr r => refl
          }
        } {
          cases x as hx {
            in v => simp_eq
          }
        }
      }
  }
}
"#;
        let cases_prog = load_inline_with_stdlib("cases_all", cases_src)
            .expect("cases across all algebraic sorts must elaborate");
        assert_all_muipv_and_roundtrip("phase5_cases_all", &cases_prog);
        verify_rocq_live("phase5_cases_all", &cases_prog);

        // Part B: Load `prover/stdlib/prop.mupv`, verify pure muIPV, extract `cnf3_unsat_clause_witness`,
        // oracle-test against `eval_delta0_fm`, and execute live `rustc` + `python3` extractions.
        let prop_path = default_stdlib_dir().join("prop.mupv");
        let prop_prog = load_and_elaborate_mupv_file(&prop_path, &[])
            .expect("prover/stdlib/prop.mupv must load and check");
        assert_all_muipv_and_roundtrip("std_prop", &prop_prog);

        let wit_idx = find_thm_idx(&prop_prog.checked, "cnf3_unsat_clause_witness");
        let wit_thm = &prop_prog.checked[wit_idx];
        assert_eq!(wit_thm.actual_footprint, Footprint::mu_ipv());

        let env_01 = &[true, false];
        let env_110 = &[true, true, false];

        let tseitin_not_clauses = &[
            ((0, true), (1, true), (1, true)),
            ((0, false), (1, false), (1, false)),
        ];
        let tseitin_and_clauses = &[
            ((0, false), (1, false), (2, true)),
            ((0, true), (2, false), (2, false)),
            ((1, true), (2, false), (2, false)),
        ];
        let env_101 = &[true, false, true];
        let mixed_clauses = &[
            ((0, true), (1, true), (2, false)),
            ((0, true), (1, false), (2, true)),
            ((0, true), (1, false), (2, false)),
        ];

        let cases_data: Vec<(&str, &[bool], Vec<((usize, bool), (usize, bool), (usize, bool))>, bool)> = vec![
            ("empty_sat", env_01, vec![], true),
            ("tseitin_not_sat", env_01, tseitin_not_clauses.to_vec(), true),
            ("tseitin_not_unsat_both_tt", &[true, true], tseitin_not_clauses.to_vec(), false),
            ("tseitin_and_sat_111", &[true, true, true], tseitin_and_clauses.to_vec(), true),
            ("tseitin_and_unsat_late_clause", &[false, true, true], tseitin_and_clauses.to_vec(), false),
            ("tseitin_and_unsat_first_clause", env_110, tseitin_and_clauses.to_vec(), false),
            ("multi_clause_last_falsified", &[false, true, true], mixed_clauses.to_vec(), false),
            ("multi_clause_sat", env_101, mixed_clauses.to_vec(), true),
        ];

        for force_nn in [false, true] {
            let res = extract_pi2_witness(&prop_prog.checked, wit_idx, force_nn)
                .unwrap_or_else(|e| panic!("extraction failed (force_nn={}): {}", force_nn, e));
            assert_eq!(res.used_neg_trans, force_nn);

            for (case_name, env_bits, clauses, expected_sat) in &cases_data {
                let env_v = w2_val(env_bits);
                let cnf_v = cnf3_val(clauses);
                let wit = eval_pi2_base(&res, &[env_v.clone(), cnf_v.clone()]);
                assert_eq!(
                    eval_delta0_fm(&res.matrix_ctx, &[wit.clone(), env_v, cnf_v], &res.matrix_fm),
                    Ok(true),
                    "matrix_fm failed on `{}` (force_nn={})",
                    case_name,
                    force_nn
                );
                if !expected_sat {
                    assert!(
                        !eval_clause3_oracle(env_bits, &wit),
                        "expected falsified witness clause on `{}` (force_nn={}), got {:?}",
                        case_name,
                        force_nn,
                        wit
                    );
                    assert!(
                        clauses
                            .iter()
                            .any(|&(l1, l2, l3)| clause3_val(l1, l2, l3) == wit),
                        "returned witness {:?} is not an element of `{}`",
                        wit,
                        case_name
                    );
                }
            }
        }

        // Live `rustc --edition 2021 -D warnings` & `python3` execution for `cnf3_unsat_clause_witness`.
        let tmp_dir = unique_tmp_dir("prop_codegen");
        let rust_code = extract_program_code(
            &prop_prog.root_module,
            &prop_prog.checked,
            prop_prog.root_start_idx,
            Some("cnf3_unsat_clause_witness"),
            ExtractionMode::Witness,
            TargetLang::Rust,
            false,
        )
        .expect("Rust extraction of cnf3_unsat_clause_witness must succeed");

        let rust_driver = format!(
            "{}\n\nfn lit(v: usize, pol: bool) -> Val {{\n\
             \tVal::Pair(Box::new(nat_to_tally(v)), Box::new(bool_to_two(pol)))\n\
             }}\n\
             fn clause3(l1: (usize, bool), l2: (usize, bool), l3: (usize, bool)) -> Val {{\n\
             \tVal::Pair(Box::new(lit(l1.0, l1.1)), Box::new(Val::Pair(Box::new(lit(l2.0, l2.1)), Box::new(lit(l3.0, l3.1)))))\n\
             }}\n\
             fn cnf3(cs: &[((usize, bool), (usize, bool), (usize, bool))]) -> Val {{\n\
             \tlet mut acc = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));\n\
             \tfor &(a, b, c) in cs.iter().rev() {{\n\
             \t\tacc = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(Box::new(clause3(a, b, c)), Box::new(acc))))));\n\
             \t}}\n\
             \tacc\n\
             }}\n\
             fn w2_bits(bits: &[bool]) -> Val {{\n\
             \tlet mut acc = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));\n\
             \tfor &b in bits.iter().rev() {{\n\
             \t\tacc = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(Box::new(bool_to_two(b)), Box::new(acc))))));\n\
             \t}}\n\
             \tacc\n\
             }}\n\
             fn eval_lit(bits: &[bool], v: &Val) -> bool {{\n\
             \tmatch v {{\n\
             \t\tVal::Pair(i, b) => bits.get(tally_to_nat(i).unwrap()).copied().unwrap_or(false) == two_to_bool(b).unwrap(),\n\
             \t\t_ => unreachable!(),\n\
             \t}}\n\
             }}\n\
             fn eval_cl(bits: &[bool], v: &Val) -> bool {{\n\
             \tmatch v {{\n\
             \t\tVal::Pair(a, r) => match r.as_ref() {{\n\
             \t\t\tVal::Pair(b, c) => eval_lit(bits, a) || eval_lit(bits, b) || eval_lit(bits, c),\n\
             \t\t\t_ => unreachable!(),\n\
             \t\t}},\n\
             \t\t_ => unreachable!(),\n\
             \t}}\n\
             }}\n\
             fn main() {{\n\
             \tlet ts_and = [\n\
             \t\t((0, false), (1, false), (2, true)),\n\
             \t\t((0, true), (2, false), (2, false)),\n\
             \t\t((1, true), (2, false), (2, false)),\n\
             \t];\n\
             \tlet env1 = [true, true, false];\n\
             \tlet w1 = extract_cnf3_unsat_clause_witness(w2_bits(&env1), cnf3(&ts_and));\n\
             \tassert!(!eval_cl(&env1, &w1));\n\
             \tassert_eq!(w1, clause3(ts_and[0].0, ts_and[0].1, ts_and[0].2));\n\
             \tlet env2 = [false, true, true];\n\
             \tlet w2 = extract_cnf3_unsat_clause_witness(w2_bits(&env2), cnf3(&ts_and));\n\
             \tassert!(!eval_cl(&env2, &w2));\n\
             \tassert_eq!(w2, clause3(ts_and[1].0, ts_and[1].1, ts_and[1].2));\n\
             \tprintln!(\"PROP_RUST_EXTRACT_OK\");\n\
             }}\n",
            rust_code
        );
        let rs_path = tmp_dir.join("prop_driver.rs");
        let bin_path = tmp_dir.join("prop_driver");
        fs::write(&rs_path, rust_driver).expect("write prop rust driver");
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
            .expect("run rustc on prop driver");
        assert!(
            rustc_out.status.success(),
            "rustc failed on prop extraction:\n{}",
            String::from_utf8_lossy(&rustc_out.stderr)
        );
        let run_rs = Command::new(&bin_path)
            .output()
            .expect("run compiled prop binary");
        assert!(
            run_rs.status.success(),
            "prop rust binary failed:\n{}",
            String::from_utf8_lossy(&run_rs.stderr)
        );
        assert!(String::from_utf8_lossy(&run_rs.stdout).contains("PROP_RUST_EXTRACT_OK"));

        let py_code = extract_program_code(
            &prop_prog.root_module,
            &prop_prog.checked,
            prop_prog.root_start_idx,
            Some("cnf3_unsat_clause_witness"),
            ExtractionMode::Witness,
            TargetLang::Python,
            false,
        )
        .expect("Python extraction of cnf3_unsat_clause_witness must succeed");

        let py_driver = format!(
            "{}\n\n\
             def lit(v, pol):\n\
             \treturn (\"pair\", nat_to_tally(v), bool_to_two(pol))\n\
             def clause3(c1, c2, c3):\n\
             \treturn (\"pair\", lit(c1[0], c1[1]), (\"pair\", lit(c2[0], c2[1]), lit(c3[0], c3[1])))\n\
             def cnf3(cs):\n\
             \tacc = (\"fold\", (\"inl\", (\"unit\",)))\n\
             \tfor a, b, c in reversed(cs):\n\
             \t\tacc = (\"fold\", (\"inr\", (\"pair\", clause3(a, b, c), acc)))\n\
             \treturn acc\n\
             def w2_bits(bits):\n\
             \tacc = (\"fold\", (\"inl\", (\"unit\",)))\n\
             \tfor b in reversed(bits):\n\
             \t\tacc = (\"fold\", (\"inr\", (\"pair\", bool_to_two(b), acc)))\n\
             \treturn acc\n\
             def eval_lit(bits, l):\n\
             \tidx = tally_to_nat(l[1])\n\
             \tbit = bits[idx] if idx < len(bits) else False\n\
             \treturn bit == two_to_bool(l[2])\n\
             def eval_cl(bits, c):\n\
             \treturn eval_lit(bits, c[1]) or eval_lit(bits, c[2][1]) or eval_lit(bits, c[2][2])\n\
             if __name__ == \"__main__\":\n\
             \tts_and = [((0, False), (1, False), (2, True)), ((0, True), (2, False), (2, False)), ((1, True), (2, False), (2, False))]\n\
             \tenv1 = [True, True, False]\n\
             \tw1 = extract_cnf3_unsat_clause_witness(w2_bits(env1), cnf3(ts_and))\n\
             \tassert not eval_cl(env1, w1) and w1 == clause3(*ts_and[0])\n\
             \tenv2 = [False, True, True]\n\
             \tw2 = extract_cnf3_unsat_clause_witness(w2_bits(env2), cnf3(ts_and))\n\
             \tassert not eval_cl(env2, w2) and w2 == clause3(*ts_and[1])\n\
             \tprint(\"PROP_PYTHON_EXTRACT_OK\")\n",
            py_code
        );
        let py_path = tmp_dir.join("prop_driver.py");
        fs::write(&py_path, py_driver).expect("write prop python driver");
        let run_py = Command::new("python3")
            .arg(py_path.to_str().unwrap())
            .output()
            .expect("run python3 prop script");
        assert!(
            run_py.status.success(),
            "Python prop script failed:\n{}",
            String::from_utf8_lossy(&run_py.stderr)
        );
        assert!(String::from_utf8_lossy(&run_py.stdout).contains("PROP_PYTHON_EXTRACT_OK"));

        let _ = fs::remove_dir_all(&tmp_dir);
    });
}

#[test]
fn adversarial_recdef_unsound_bounds_and_arith_rejections() {
    with_large_stack(|| {
        // 1. Exponential doubling rec def under linear bound must be rejected.
        let bad_exp = r#"
module bad_exp_mod
rec def bad_exp (n : N1) : N1 bounded_by n :=
  match n {
    0 => 1
  | succ k rec => rec + rec
  }
"#;
        let err_exp = parse_and_elaborate_mupv(bad_exp)
            .expect_err("exponential rec def must fail Cobham norm check");
        assert!(
            err_exp.message.contains("Cobham") || err_exp.message.contains("norm") || err_exp.message.contains("bound"),
            "unexpected error for exponential rec def: {}",
            err_exp.message
        );

        // 2. Non-`mu`-free return sort without `bounded_by` must be rejected.
        let bad_nobound = r#"
module bad_nobound_mod
rec def bad_nobound (n : N1) : N1 :=
  match n {
    0 => 0
  | succ k rec => succ(rec)
  }
"#;
        let err_nb = parse_and_elaborate_mupv(bad_nobound)
            .expect_err("N1 rec def without bounded_by must be rejected");
        assert!(
            err_nb.message.contains("bounded_by") || err_nb.message.contains("mu"),
            "unexpected error for missing bounded_by: {}",
            err_nb.message
        );

        // 3. Non-monotone scrutinee-dependent bound must be rejected.
        let bad_nonmono = r#"
module bad_nonmono_mod
rec def bad_nonmono (n : N1) : N1 bounded_by (case out(n) { inl u => 1 | inr k => 0 }) :=
  match n {
    0 => 0
  | succ k rec => rec
  }
"#;
        let err_nm = parse_and_elaborate_mupv(bad_nonmono)
            .expect_err("non-monotone scrutinee-dependent bound must be rejected");
        assert!(
            err_nm.message.contains("monotone") || err_nm.message.contains("bound") || err_nm.message.contains("succ"),
            "unexpected error for non-monotone bound: {}",
            err_nm.message
        );

        // 4. False `n1_ring` goal must fail.
        let bad_ring = r#"
module bad_ring_mod
theorem bad_ring (x : N1) : x + 1 = x + 2 [muIPV] := by {
  n1_ring
}
"#;
        assert!(parse_and_elaborate_mupv(bad_ring).is_err());

        // 5. False `n1_linarith` goal must fail.
        let bad_linarith = r#"
module bad_lin_mod
theorem bad_lin (x : N1) (y : N1) : |x| <= |y| [muIPV] := by {
  n1_linarith
}
"#;
        assert!(parse_and_elaborate_mupv(bad_linarith).is_err());

        // 6. Non-exhaustive / mismatched `cases` arms must fail.
        let bad_cases_incomplete = r#"
module bad_cases_mod
theorem bad_cases (b : Two) : b = b [muIPV] := by {
  cases b {
    ff => refl
  }
}
"#;
        assert!(parse_and_elaborate_mupv(bad_cases_incomplete).is_err());

        let bad_cases_sort_mismatch = r#"
module bad_cases_sort_mod
theorem bad_cases_sort (b : Two) : b = b [muIPV] := by {
  cases b {
    0 => refl
  | succ k => refl
  }
}
"#;
        assert!(parse_and_elaborate_mupv(bad_cases_sort_mismatch).is_err());
    });
}
