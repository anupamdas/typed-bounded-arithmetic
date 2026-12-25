//! Regression tests for Layer 4 iterator (`eval_iter`) Cobham bound & cutoff semantics,
//! `eval_map` base case, Python safe destructors, and left-recursive `Mu` `default_val`
//! across `eval_htm`, live `coqc`, and all 5 generated code targets:
//! Rust (`rustc -D warnings`), Python 3 (`python3`), OCaml (`ocamlc`),
//! Common Lisp (`sbcl --script`), and Haskell (`ghc -Werror`).

use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use polly_prover::extract::{
    eval_htm, extract_module_code, extract_pi2_witness, ExtractionMode, HVal,
    Pi2ExtractionResult, TargetLang, VarId,
};
use polly_prover::kernel::{CheckedThm, KTm};
use polly_prover::rocq_bridge::{
    default_rocq_theories_dir, export_module_to_rocq, verify_with_coqc,
};
use polly_prover::semantics::{
    default_val, eval_delta0_fm, eval_ktm, nat_to_tally, tally_to_nat, val_to_bool, Val,
};
use polly_prover::surface::parse_and_elaborate_polly;

static TMP_ID: AtomicU64 = AtomicU64::new(0);

fn fresh_tmp_dir(label: &str) -> PathBuf {
    let n = TMP_ID.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "polly_iter_reg_{}_{}_{}",
        label,
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn with_big_stack<F, T>(f: F) -> T
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    std::thread::Builder::new()
        .name("polly_iter_reg".into())
        .stack_size(64 * 1024 * 1024)
        .spawn(f)
        .expect("spawn test thread with 64 MiB stack")
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e))
}

fn find_thm_idx(checked: &[CheckedThm], name: &str) -> usize {
    checked
        .iter()
        .position(|t| t.name == name)
        .unwrap_or_else(|| panic!("missing theorem `{}`", name))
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

fn pure_tree_complete(height: usize) -> Val {
    let mut cur = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));
    for _ in 0..height {
        cur = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(
            Box::new(cur.clone()),
            Box::new(cur),
        )))));
    }
    cur
}

fn rev_zero_val() -> Val {
    Val::Fold(Box::new(Val::Inr(Box::new(Val::Unit))))
}

const REGRESSION_MODULE: &str = r#"
module iter_codegen_regressions

type RevN1 := mu X. X + One

def bnot (b : Two) : Two :=
  case b {
    inl u => tt
  | inr u => ff
  }

def leaf : PureTree := in[PureTree](inl[One, PureTree * PureTree](()))

def node (l : PureTree) (r : PureTree) : PureTree :=
  in[PureTree](inr[One, PureTree * PureTree]((l, r)))

def rev_zero : RevN1 := in[RevN1](inr[RevN1, One](()))

def rev_succ (x : RevN1) : RevN1 := in[RevN1](inl[RevN1, One](x))

// Defect 1 minimal counterexample: Remark 4.6 auto-bounds Two by `1 : N1` (val_size = 5).
// Previously `eval_iter` treated val_size(1) = 5 as recursion-depth fuel and returned `ff` on n = 5.
rec def always_tt (n : N1) : Two :=
  match n {
    zero => tt
  | succ k rec => rec
  }

theorem [IPV] always_tt_eq_tt (n : N1) : always_tt(n) = tt := by {
  n1_ind n {
    zero => exact always_tt_zero
  | succ k ih =>
      rw always_tt_succ(k)
      exact ih
  }
}

theorem [IPV] always_tt_witness (n : N1) : exists (y : Two), y = tt := by {
  exists always_tt(n)
  exact always_tt_eq_tt(n)
}

// Deep linear recursion with minimal bound `tt` (val_size = 2).
def parity_iter (n : N1) : Two :=
  iter[Two](n, z => case z {
    inl u => tt
  | inr r => bnot(r)
  }, tt)

theorem [IPV] parity_iter_witness (n : N1) : exists (y : Two), y = parity_iter(n) := by {
  exists parity_iter(n)
  refl
}

// Non-linear binary tree recursion with minimal bound `tt` (val_size = 2).
// On complete binary trees of height h = 0..4, returns [tt, ff, tt, ff, tt].
def tree_nand (t : PureTree) : Two :=
  iter[Two](t, z => case z {
    inl u => tt
  | inr p => case fst(p) {
      inl u1 => tt
    | inr u2 => bnot(snd(p))
    }
  }, tt)

theorem [IPV] tree_nand_witness (t : PureTree) : exists (y : Two), y = tree_nand(t) := by {
  exists tree_nand(t)
  refl
}

// Defect 2 single-step size cutoff: bound `()` has val_size = 1 < val_size(1) = 5.
def overflow_at_zero (n : N1) : N1 :=
  iter[N1](n, z => case z {
    inl u => 1
  | inr r => succ(r)
  }, ())

theorem [IPV] overflow_at_zero_witness (n : N1) : exists (y : N1), y = overflow_at_zero(n) := by {
  exists overflow_at_zero(n)
  refl
}

// Defect 2 mid-recursion Cobham cutoff, recovery, and exponential blowup guard.
def periodic_cutoff (n : N1) (b : N1) : N1 :=
  iter[N1](n, z => case z {
    inl u => 1
  | inr r => succ(r + r)
  }, b)

theorem [IPV] periodic_cutoff_witness (n : N1) (b : N1) : exists (y : N1), y = periodic_cutoff(n, b) := by {
  exists periodic_cutoff(n, b)
  refl
}

// Classical PV branching on `always_tt(n)`.
theorem [PV] classical_iter_flag (n : N1) :
  exists (b : Two), (always_tt(n) = tt -> b = tt) /\ (always_tt(n) != tt -> b = ff) := by {
  by_lem (always_tt(n) = tt) {
    ht =>
      exists tt
      split {
        intro hu; refl
      } {
        intro hneq; exfalso; apply hneq { exact ht }
      }
  | hf =>
      exists ff
      split {
        intro ht; exfalso; apply hf { exact ht }
      } {
        intro hu; refl
      }
  }
}

// Left-recursive Mu sort `RevN1 := mu X. X + One`: ensures `default_val` terminates without
// infinite unfolding and `iter` cuts off to `Fold(Inr(Unit))` under bound `()`.
def rev_overflow (n : N1) : RevN1 :=
  iter[RevN1](n, z => case z {
    inl u => rev_succ(rev_zero)
  | inr r => rev_succ(r)
  }, ())

theorem [IPV] rev_overflow_witness (n : N1) : exists (y : RevN1), y = rev_overflow(n) := by {
  exists rev_overflow(n)
  refl
}
"#;

#[test]
fn iterator_codegen_all_five_targets_and_coqc() {
    with_big_stack(|| {
        let (mod_name, entries, checked) =
            parse_and_elaborate_polly(REGRESSION_MODULE).expect("regression module must elaborate");

        // 1. Live Rocq `coqc` verification of Layer 1 certificate.
        let rocq_src =
            export_module_to_rocq(&mod_name, &entries).expect("Rocq export of regression module");
        let coqc_out = verify_with_coqc(&rocq_src, &default_rocq_theories_dir())
            .expect("coqc verification of regression module");
        assert!(
            coqc_out.contains("Closed under the global context"),
            "expected axiom-free coqc output, got:\n{}",
            coqc_out
        );

        // 2. Semantic oracle verification (`eval_htm` + `eval_delta0_fm`) under both
        //    direct Dialectica and forced `\neg\neg`-translation.
        let tree_nand_expected = [true, false, true, false, true];
        let periodic_b3_expected = [1usize, 3, 0, 1, 3, 0, 1, 3, 0, 1];
        // For n=30, b=30: b_limit = val_size(30) = 63.
        // Steps 0..4 yield 1, 3, 7, 15, 31 (size 65 > 63 -> 0); period 5 => n=30 gives 1.
        let periodic_30_30_ktm = {
            let n30 = nat_to_tally(30);
            let step = polly_prover::kernel::KTm::Case(
                Box::new(KTm::Var(0)),
                Box::new(polly_prover::kernel::ktm_nat(1)),
                Box::new(polly_prover::kernel::ktm_succ(KTm::Add(
                    Box::new(KTm::Var(0)),
                    Box::new(KTm::Var(0)),
                ))),
            );
            let iter_tm = KTm::Iter {
                f_body: polly_prover::kernel::f_n1(),
                target_ty: polly_prover::kernel::ty_n1(),
                scrut: Box::new(KTm::Var(0)),
                step: Box::new(step),
                bound: Box::new(KTm::Var(1)),
            };
            eval_ktm(&[n30.clone(), n30], &iter_tm)
        };
        assert_eq!(tally_to_nat(&periodic_30_30_ktm), Some(1));

        for thm_name in [
            "always_tt_witness",
            "parity_iter_witness",
            "tree_nand_witness",
            "overflow_at_zero_witness",
            "periodic_cutoff_witness",
            "classical_iter_flag",
            "rev_overflow_witness",
        ] {
            let idx = find_thm_idx(&checked, thm_name);
            let nn_modes: &[bool] = if thm_name == "classical_iter_flag" {
                &[false]
            } else {
                &[false, true]
            };
            for &force_nn in nn_modes {
                let res = extract_pi2_witness(&checked, idx, force_nn)
                    .unwrap_or_else(|e| panic!("extract {} (nn={}): {}", thm_name, force_nn, e));
                match thm_name {
                    "always_tt_witness" => {
                        for n in 0..=12 {
                            let arg = nat_to_tally(n);
                            let wit = eval_pi2_base(&res, std::slice::from_ref(&arg));
                            assert_eq!(val_to_bool(&wit), Some(true), "always_tt n={}", n);
                            assert_eq!(
                                eval_delta0_fm(&res.matrix_ctx, &[wit, arg], &res.matrix_fm),
                                Ok(true)
                            );
                        }
                    }
                    "parity_iter_witness" => {
                        for n in 0..=12 {
                            let arg = nat_to_tally(n);
                            let wit = eval_pi2_base(&res, std::slice::from_ref(&arg));
                            assert_eq!(val_to_bool(&wit), Some(n % 2 == 0), "parity_iter n={}", n);
                            assert_eq!(
                                eval_delta0_fm(&res.matrix_ctx, &[wit, arg], &res.matrix_fm),
                                Ok(true)
                            );
                        }
                    }
                    "tree_nand_witness" => {
                        for (h, &exp) in tree_nand_expected.iter().enumerate() {
                            let arg = pure_tree_complete(h);
                            let wit = eval_pi2_base(&res, std::slice::from_ref(&arg));
                            assert_eq!(val_to_bool(&wit), Some(exp), "tree_nand h={}", h);
                            assert_eq!(
                                eval_delta0_fm(&res.matrix_ctx, &[wit, arg], &res.matrix_fm),
                                Ok(true)
                            );
                        }
                    }
                    "overflow_at_zero_witness" => {
                        for n in 0..=6 {
                            let arg = nat_to_tally(n);
                            let wit = eval_pi2_base(&res, std::slice::from_ref(&arg));
                            assert_eq!(tally_to_nat(&wit), Some(0), "overflow_at_zero n={}", n);
                            assert_eq!(
                                eval_delta0_fm(&res.matrix_ctx, &[wit, arg], &res.matrix_fm),
                                Ok(true)
                            );
                        }
                    }
                    "periodic_cutoff_witness" => {
                        let b3 = nat_to_tally(3);
                        for (n, &exp) in periodic_b3_expected.iter().enumerate() {
                            let arg = nat_to_tally(n);
                            let wit = eval_pi2_base(&res, &[arg.clone(), b3.clone()]);
                            assert_eq!(tally_to_nat(&wit), Some(exp), "periodic b=3 n={}", n);
                            assert_eq!(
                                eval_delta0_fm(
                                    &res.matrix_ctx,
                                    &[wit, arg, b3.clone()],
                                    &res.matrix_fm
                                ),
                                Ok(true)
                            );
                        }
                        let n30 = nat_to_tally(30);
                        let wit30 = eval_pi2_base(&res, &[n30.clone(), n30.clone()]);
                        assert_eq!(wit30, periodic_30_30_ktm);
                        assert_eq!(
                            eval_delta0_fm(&res.matrix_ctx, &[wit30, n30.clone(), n30], &res.matrix_fm),
                            Ok(true)
                        );
                    }
                    "classical_iter_flag" => {
                        for n in [0usize, 1, 5, 10] {
                            let arg = nat_to_tally(n);
                            let wit = eval_pi2_base(&res, std::slice::from_ref(&arg));
                            assert_eq!(val_to_bool(&wit), Some(true), "classical_iter_flag n={}", n);
                            assert_eq!(
                                eval_delta0_fm(&res.matrix_ctx, &[wit, arg], &res.matrix_fm),
                                Ok(true)
                            );
                        }
                    }
                    "rev_overflow_witness" => {
                        let exp = rev_zero_val();
                        // Also sanity-check default_val matches on left-recursive Mu sort.
                        let rev_sort = polly_prover::kernel::Ty::mu(polly_prover::kernel::Ty::sum(
                            polly_prover::kernel::Ty::Var(0),
                            polly_prover::kernel::Ty::One,
                        ));
                        assert_eq!(default_val(&rev_sort), exp);
                        for n in 0..=6 {
                            let arg = nat_to_tally(n);
                            let wit = eval_pi2_base(&res, std::slice::from_ref(&arg));
                            assert_eq!(wit, exp, "rev_overflow n={}", n);
                            assert_eq!(
                                eval_delta0_fm(&res.matrix_ctx, &[wit, arg], &res.matrix_fm),
                                Ok(true)
                            );
                        }
                    }
                    _ => unreachable!(),
                }
            }
        }

        // 3. Compile & execute all 5 targets.
        let tmp = fresh_tmp_dir("all5");

        // --- Rust (`rustc --edition 2021 -D warnings`) ---
        let rust_code = extract_module_code(
            &mod_name,
            &checked,
            None,
            ExtractionMode::Auto,
            TargetLang::Rust,
            false,
        )
        .expect("extract Rust");
        let rust_driver = format!(
            "{rust_code}\n\n\
fn pure_tree_complete(h: usize) -> Val {{
    let mut cur = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));
    for _ in 0..h {{
        cur = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(Box::new(cur.clone()), Box::new(cur))))));
    }}
    cur
}}
fn main() {{
    for n in 0..=12usize {{
        assert_eq!(two_to_bool(&extract_always_tt_witness(nat_to_tally(n))), Some(true));
        assert_eq!(two_to_bool(&extract_parity_iter_witness(nat_to_tally(n))), Some(n % 2 == 0));
    }}
    let exp_tree = [true, false, true, false, true];
    for (h, &e) in exp_tree.iter().enumerate() {{
        assert_eq!(two_to_bool(&extract_tree_nand_witness(pure_tree_complete(h))), Some(e));
    }}
    for n in 0..=6usize {{
        assert_eq!(tally_to_nat(&extract_overflow_at_zero_witness(nat_to_tally(n))), Some(0));
        assert_eq!(
            extract_rev_overflow_witness(nat_to_tally(n)),
            Val::Fold(Box::new(Val::Inr(Box::new(Val::Unit))))
        );
    }}
    let exp_p = [1usize, 3, 0, 1, 3, 0, 1, 3, 0, 1];
    for (n, &e) in exp_p.iter().enumerate() {{
        assert_eq!(tally_to_nat(&extract_periodic_cutoff_witness(nat_to_tally(n), nat_to_tally(3))), Some(e));
    }}
    assert_eq!(tally_to_nat(&extract_periodic_cutoff_witness(nat_to_tally(30), nat_to_tally(30))), Some(1));
    assert_eq!(two_to_bool(&extract_classical_iter_flag(nat_to_tally(5))), Some(true));
    println!(\"RUST_ITER_REG_OK\");
}}
"
        );
        let rs_path = tmp.join("iter_reg.rs");
        let rs_bin = tmp.join("iter_reg");
        fs::write(&rs_path, rust_driver).expect("write Rust driver");
        let rustc_out = Command::new("rustc")
            .args([
                "--edition",
                "2021",
                "-D",
                "warnings",
                rs_path.to_str().unwrap(),
                "-o",
                rs_bin.to_str().unwrap(),
            ])
            .output()
            .expect("invoke rustc");
        assert!(
            rustc_out.status.success(),
            "rustc failed:\n{}",
            String::from_utf8_lossy(&rustc_out.stderr)
        );
        let rs_run = Command::new(&rs_bin).output().expect("run Rust binary");
        assert!(
            rs_run.status.success() && String::from_utf8_lossy(&rs_run.stdout).contains("RUST_ITER_REG_OK"),
            "Rust exec failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&rs_run.stdout),
            String::from_utf8_lossy(&rs_run.stderr)
        );

        // --- Python 3 (`python3`) ---
        let py_code = extract_module_code(
            &mod_name,
            &checked,
            None,
            ExtractionMode::Auto,
            TargetLang::Python,
            false,
        )
        .expect("extract Python");
        let py_driver = format!(
            "{py_code}\n\n\
def pure_tree_complete(h):
    cur = (\"fold\", (\"inl\", (\"unit\",)))
    for _ in range(h):
        cur = (\"fold\", (\"inr\", (\"pair\", cur, cur)))
    return cur

if __name__ == \"__main__\":
    for n in range(13):
        assert two_to_bool(extract_always_tt_witness(nat_to_tally(n))) is True, f\"always_tt {{n}}\"
        assert two_to_bool(extract_parity_iter_witness(nat_to_tally(n))) is (n % 2 == 0), f\"parity {{n}}\"
    for h, e in enumerate([True, False, True, False, True]):
        assert two_to_bool(extract_tree_nand_witness(pure_tree_complete(h))) is e, f\"tree_nand {{h}}\"
    rev_z = (\"fold\", (\"inr\", (\"unit\",)))
    for n in range(7):
        assert tally_to_nat(extract_overflow_at_zero_witness(nat_to_tally(n))) == 0, f\"overflow {{n}}\"
        assert extract_rev_overflow_witness(nat_to_tally(n)) == rev_z, f\"rev {{n}}\"
    for n, e in enumerate([1, 3, 0, 1, 3, 0, 1, 3, 0, 1]):
        assert tally_to_nat(extract_periodic_cutoff_witness(nat_to_tally(n), nat_to_tally(3))) == e
    assert tally_to_nat(extract_periodic_cutoff_witness(nat_to_tally(30), nat_to_tally(30))) == 1
    assert two_to_bool(extract_classical_iter_flag(nat_to_tally(5))) is True
    # Also verify Python safe destructor helpers return unit on non-matching tags.
    assert _f_fst((\"unit\",)) == (\"unit\",)
    assert _f_snd((\"unit\",)) == (\"unit\",)
    assert _f_out((\"unit\",)) == (\"unit\",)
    print(\"PYTHON_ITER_REG_OK\")
"
        );
        let py_path = tmp.join("iter_reg.py");
        fs::write(&py_path, py_driver).expect("write Python driver");
        let py_run = Command::new("python3")
            .arg(&py_path)
            .output()
            .expect("run python3");
        assert!(
            py_run.status.success() && String::from_utf8_lossy(&py_run.stdout).contains("PYTHON_ITER_REG_OK"),
            "python3 failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&py_run.stdout),
            String::from_utf8_lossy(&py_run.stderr)
        );

        // --- OCaml (`ocamlc`, empty stderr) ---
        let ml_code = extract_module_code(
            &mod_name,
            &checked,
            None,
            ExtractionMode::Auto,
            TargetLang::OCaml,
            false,
        )
        .expect("extract OCaml");
        let ml_dir = tmp.join("ml");
        fs::create_dir_all(&ml_dir).unwrap();
        let ml_lib = ml_dir.join("polly_extract.ml");
        let ml_drv = ml_dir.join("driver.ml");
        let ml_exe = ml_dir.join("iter_reg.exe");
        fs::write(&ml_lib, ml_code).expect("write OCaml lib");
        let ml_driver = r#"
open Polly_extract

let pure_tree_complete h =
  let rec go k acc =
    if k <= 0 then acc else go (k - 1) (VFold (VInr (VPair (acc, acc))))
  in
  go h (VFold (VInl VUnit))

let () =
  for n = 0 to 12 do
    assert (two_to_bool (extract_always_tt_witness (nat_to_tally n)) = Some true);
    assert (two_to_bool (extract_parity_iter_witness (nat_to_tally n)) = Some (n mod 2 = 0))
  done;
  let exp_tree = [true; false; true; false; true] in
  List.iteri (fun h e ->
    assert (two_to_bool (extract_tree_nand_witness (pure_tree_complete h)) = Some e)) exp_tree;
  let rev_z = VFold (VInr VUnit) in
  for n = 0 to 6 do
    assert (tally_to_nat (extract_overflow_at_zero_witness (nat_to_tally n)) = Some 0);
    assert (val_eq (extract_rev_overflow_witness (nat_to_tally n)) rev_z)
  done;
  let exp_p = [1; 3; 0; 1; 3; 0; 1; 3; 0; 1] in
  List.iteri (fun n e ->
    assert (tally_to_nat (extract_periodic_cutoff_witness (nat_to_tally n) (nat_to_tally 3)) = Some e)) exp_p;
  assert (tally_to_nat (extract_periodic_cutoff_witness (nat_to_tally 30) (nat_to_tally 30)) = Some 1);
  assert (two_to_bool (extract_classical_iter_flag (nat_to_tally 5)) = Some true);
  print_endline "OCAML_ITER_REG_OK"
"#;
        fs::write(&ml_drv, ml_driver).expect("write OCaml driver");
        let ocamlc_out = Command::new("ocamlc")
            .arg("-I")
            .arg(&ml_dir)
            .arg(&ml_lib)
            .arg(&ml_drv)
            .arg("-o")
            .arg(&ml_exe)
            .output()
            .expect("invoke ocamlc");
        assert!(
            ocamlc_out.status.success() && ocamlc_out.stderr.is_empty(),
            "ocamlc failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&ocamlc_out.stdout),
            String::from_utf8_lossy(&ocamlc_out.stderr)
        );
        let ml_run = Command::new(&ml_exe).output().expect("run OCaml exe");
        assert!(
            ml_run.status.success() && String::from_utf8_lossy(&ml_run.stdout).contains("OCAML_ITER_REG_OK"),
            "OCaml exec failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&ml_run.stdout),
            String::from_utf8_lossy(&ml_run.stderr)
        );

        // --- Common Lisp (`sbcl --script`, empty stderr) ---
        let lisp_code = extract_module_code(
            &mod_name,
            &checked,
            None,
            ExtractionMode::Auto,
            TargetLang::Lisp,
            false,
        )
        .expect("extract Lisp");
        let lisp_path = tmp.join("iter_reg.lisp");
        let lisp_driver = format!(
            "{lisp_code}\n\n\
(defun pure-tree-complete (h)
  (let ((cur (list :fold (list :inl '(:unit)))))
    (dotimes (_ h cur)
      (declare (ignorable _))
      (setf cur (list :fold (list :inr (list :pair cur cur)))))))

(loop for n from 0 to 12 do
  (assert (eq (two-to-bool (extract-always-tt-witness (nat-to-tally n))) t))
  (assert (eq (two-to-bool (extract-parity-iter-witness (nat-to-tally n))) (evenp n))))

(loop for h from 0
      for e in '(t nil t nil t) do
  (assert (eq (two-to-bool (extract-tree-nand-witness (pure-tree-complete h))) e)))

(let ((rev-z (list :fold (list :inr '(:unit)))))
  (loop for n from 0 to 6 do
    (assert (= (tally-to-nat (extract-overflow-at-zero-witness (nat-to-tally n))) 0))
    (assert (equal (extract-rev-overflow-witness (nat-to-tally n)) rev-z))))

(loop for n from 0
      for e in '(1 3 0 1 3 0 1 3 0 1) do
  (assert (= (tally-to-nat (extract-periodic-cutoff-witness (nat-to-tally n) (nat-to-tally 3))) e)))

(assert (= (tally-to-nat (extract-periodic-cutoff-witness (nat-to-tally 30) (nat-to-tally 30))) 1))
(assert (eq (two-to-bool (extract-classical-iter-flag (nat-to-tally 5))) t))
(format t \"LISP_ITER_REG_OK~%\")
"
        );
        fs::write(&lisp_path, lisp_driver).expect("write Lisp driver");
        let sbcl_run = Command::new("sbcl")
            .arg("--script")
            .arg(&lisp_path)
            .output()
            .expect("run sbcl --script");
        assert!(
            sbcl_run.status.success()
                && sbcl_run.stderr.is_empty()
                && String::from_utf8_lossy(&sbcl_run.stdout).contains("LISP_ITER_REG_OK"),
            "sbcl failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&sbcl_run.stdout),
            String::from_utf8_lossy(&sbcl_run.stderr)
        );

        // --- Haskell (`ghc -Werror`) ---
        let hs_code = extract_module_code(
            &mod_name,
            &checked,
            None,
            ExtractionMode::Auto,
            TargetLang::Haskell,
            false,
        )
        .expect("extract Haskell");
        let hs_dir = tmp.join("hs");
        fs::create_dir_all(&hs_dir).unwrap();
        let hs_lib = hs_dir.join("PollyExtract.hs");
        let hs_main = hs_dir.join("Main.hs");
        let hs_exe = hs_dir.join("iter_reg_hs");
        fs::write(&hs_lib, hs_code).expect("write PollyExtract.hs");
        let hs_driver = r#"module Main where

import PollyExtract

pureTreeComplete :: Int -> Val
pureTreeComplete 0 = VFold (VInl VUnit)
pureTreeComplete h =
  let sub = pureTreeComplete (h - 1)
  in VFold (VInr (VPair sub sub))

assertEq :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEq msg got want
  | got == want = pure ()
  | otherwise = error (msg ++ ": got " ++ show got ++ ", want " ++ show want)

main :: IO ()
main = do
  mapM_ (\n -> do
    assertEq ("always_tt " ++ show n) (twoToBool (extract_always_tt_witness (natToTally n))) (Just True)
    assertEq ("parity " ++ show n) (twoToBool (extract_parity_iter_witness (natToTally n))) (Just (even n))
    ) [0 .. 12]
  mapM_ (\(h, e) ->
    assertEq ("tree_nand " ++ show h) (twoToBool (extract_tree_nand_witness (pureTreeComplete h))) (Just e)
    ) (zip [0 ..] [True, False, True, False, True])
  let revZ = VFold (VInr VUnit)
  mapM_ (\n -> do
    assertEq ("overflow " ++ show n) (tallyToNat (extract_overflow_at_zero_witness (natToTally n))) (Just 0)
    assertEq ("rev_overflow " ++ show n) (extract_rev_overflow_witness (natToTally n)) revZ
    ) [0 .. 6]
  mapM_ (\(n, e) ->
    assertEq ("periodic b=3 " ++ show n) (tallyToNat (extract_periodic_cutoff_witness (natToTally n) (natToTally 3))) (Just e)
    ) (zip [0 ..] [1, 3, 0, 1, 3, 0, 1, 3, 0, 1])
  assertEq "periodic 30 30" (tallyToNat (extract_periodic_cutoff_witness (natToTally 30) (natToTally 30))) (Just 1)
  assertEq "classical_iter_flag 5" (twoToBool (extract_classical_iter_flag (natToTally 5))) (Just True)
  putStrLn "HASKELL_ITER_REG_OK"
"#;
        fs::write(&hs_main, hs_driver).expect("write Main.hs");
        let ghc_out = Command::new("ghc")
            .arg("-Werror")
            .arg(format!("-i{}", hs_dir.display()))
            .arg("-outputdir")
            .arg(&hs_dir)
            .arg("-o")
            .arg(&hs_exe)
            .arg(&hs_main)
            .output()
            .expect("invoke ghc");
        assert!(
            ghc_out.status.success(),
            "ghc -Werror failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&ghc_out.stdout),
            String::from_utf8_lossy(&ghc_out.stderr)
        );
        let hs_run = Command::new(&hs_exe).output().expect("run Haskell exe");
        assert!(
            hs_run.status.success() && String::from_utf8_lossy(&hs_run.stdout).contains("HASKELL_ITER_REG_OK"),
            "Haskell exec failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&hs_run.stdout),
            String::from_utf8_lossy(&hs_run.stderr)
        );

        let _ = fs::remove_dir_all(&tmp);
    });
}
