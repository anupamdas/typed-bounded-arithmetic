//! Phase 9 integration tests: live compiler verification of extracted functional
//! targets (OCaml `ocamlc`, Common Lisp `sbcl --script`, Haskell `ghc -Werror`),
//! Section 8 case studies (`cook_levin_tseitin`, `karp_lipton_kpt`, `local_max_cut`),
//! and CLI `--target` parsing.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use polly_prover::extract::{extract_module_code, extract_program_code, ExtractionMode, TargetLang};
use polly_prover::surface::{load_and_elaborate_polly_file, parse_and_elaborate_polly};

fn fresh_temp_dir(label: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock after epoch")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "polly_phase9_{}_{}_{}",
        label,
        std::process::id(),
        nanos
    ));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn examples_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples")
}

fn with_big_stack<F: FnOnce() + Send + 'static>(f: F) {
    std::thread::Builder::new()
        .name("polly_phase9_big_stack".into())
        .stack_size(64 * 1024 * 1024)
        .spawn(f)
        .expect("spawn big-stack test thread")
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e));
}

#[test]
fn live_ocaml_lisp_and_haskell_showcase_roundtrip() {
    with_big_stack(|| {
    let src = include_str!("../examples/extraction_showcase.polly");
    let (_mod, _entries, checked) =
        parse_and_elaborate_polly(src).expect("extraction_showcase.polly must elaborate cleanly");

    let ocaml_code = extract_module_code(
        "extraction_showcase",
        &checked,
        None,
        ExtractionMode::Auto,
        TargetLang::OCaml,
        false,
    )
    .expect("OCaml extraction for showcase");

    let lisp_code = extract_module_code(
        "extraction_showcase",
        &checked,
        None,
        ExtractionMode::Auto,
        TargetLang::Lisp,
        false,
    )
    .expect("Common Lisp extraction for showcase");

    let hs_code = extract_module_code(
        "extraction_showcase",
        &checked,
        None,
        ExtractionMode::Auto,
        TargetLang::Haskell,
        false,
    )
    .expect("Haskell extraction for showcase");

    let tmp = fresh_temp_dir("showcase");

    // ---- 1. OCaml (`ocamlc`) ----
    let ml_lib = tmp.join("polly_extract.ml");
    let ml_driver = tmp.join("driver.ml");
    let ml_exe = tmp.join("showcase_ml.exe");
    fs::write(&ml_lib, &ocaml_code).expect("write polly_extract.ml");

    let ocaml_driver = r#"
open Polly_extract

let w2_head = function
  | VFold (VInr (VPair (h, _))) -> two_to_bool h
  | _ -> Some false

let () =
  assert (two_to_bool (extract_bnot_inverse (bool_to_two false)) = Some true);
  assert (two_to_bool (extract_bnot_inverse (bool_to_two true)) = Some false);

  for n = 0 to 6 do
    let v = nat_to_tally n in
    let p = extract_pred_decomp v in
    (match tally_to_nat p with
     | Some m ->
         if n = 0 then assert (m = 0) else assert (m = n - 1)
     | None -> failwith "pred_decomp returned non-N1");

    let d = extract_double_norm_witness v in
    assert (tally_to_nat d = Some (2 * n));

    let z = extract_classical_zero_flag v in
    assert (two_to_bool z = Some (n = 0));

    let h = extract_classical_s12_half_witness v in
    assert (tally_to_nat h = Some (n / 2))
  done;

  (* KPT Drinker over W2 against an adversarial 1-round Teacher *)
  let rounds = ref 0 in
  let tt_w2 = VFold (VInr (VPair (bool_to_two true, VFold (VInl VUnit)))) in
  let ff_w2 = VFold (VInr (VPair (bool_to_two false, VFold (VInl VUnit)))) in
  let ans_kpt =
    extract_kpt_drinker_w2_kpt ff_w2 (fun guess ->
      incr rounds;
      if w2_head guess = Some true then ff_w2 else tt_w2)
  in
  assert (!rounds <= kpt_drinker_w2_max_rounds);
  assert (w2_head ans_kpt = Some true);
  print_endline "OCAML_SHOWCASE_OK"
"#;
    fs::write(&ml_driver, ocaml_driver).expect("write OCaml driver");
    let ocamlc_build = Command::new("ocamlc")
        .arg("-I")
        .arg(&tmp)
        .arg(&ml_lib)
        .arg(&ml_driver)
        .arg("-o")
        .arg(&ml_exe)
        .output()
        .expect("invoke ocamlc");
    assert!(
        ocamlc_build.status.success(),
        "ocamlc failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ocamlc_build.stdout),
        String::from_utf8_lossy(&ocamlc_build.stderr)
    );
    assert!(
        ocamlc_build.stderr.is_empty(),
        "ocamlc emitted warnings/stderr:\n{}",
        String::from_utf8_lossy(&ocamlc_build.stderr)
    );
    let ocaml_run = Command::new(&ml_exe).output().expect("run OCaml showcase exe");
    assert!(
        ocaml_run.status.success(),
        "OCaml showcase exe failed: {}",
        String::from_utf8_lossy(&ocaml_run.stderr)
    );
    assert!(String::from_utf8_lossy(&ocaml_run.stdout).contains("OCAML_SHOWCASE_OK"));

    // ---- 2. Common Lisp (`sbcl --script`) ----
    let lisp_driver = tmp.join("showcase_driver.lisp");
    let lisp_script = format!(
        r#"{lisp_code}

(defun w2-head-is-tt (w)
  (and (consp w)
       (eq (car w) :fold)
       (consp (cadr w))
       (eq (car (cadr w)) :inr)
       (let ((p (cadr (cadr w))))
         (and (consp p)
              (eq (car p) :pair)
              (eq (two-to-bool (cadr p)) t)))))

(assert (eq (two-to-bool (extract-bnot-inverse (bool-to-two nil))) t))
(assert (null (two-to-bool (extract-bnot-inverse (bool-to-two t)))))

(loop for n from 0 to 6 do
  (let ((v (nat-to-tally n)))
    (let ((p (tally-to-nat (extract-pred-decomp v))))
      (assert (integerp p))
      (if (= n 0) (assert (= p 0)) (assert (= p (- n 1)))))
    (assert (= (tally-to-nat (extract-double-norm-witness v)) (* 2 n)))
    (assert (eq (two-to-bool (extract-classical-zero-flag v)) (if (= n 0) t nil)))
    (assert (= (tally-to-nat (extract-classical-s12-half-witness v)) (floor n 2)))))

(let* ((rounds 0)
       (tt-w2 (list :fold (list :inr (list :pair (bool-to-two t) (list :fold (list :inl '(:unit)))))))
       (ff-w2 (list :fold (list :inr (list :pair (bool-to-two nil) (list :fold (list :inl '(:unit)))))))
       (ans (extract-kpt-drinker-w2-kpt
             ff-w2
             (lambda (guess)
               (incf rounds)
               (if (w2-head-is-tt guess) ff-w2 tt-w2)))))
  (assert (<= rounds *kpt-drinker-w2-max-rounds*))
  (assert (w2-head-is-tt ans)))

(format t "LISP_SHOWCASE_OK~%")
"#,
        lisp_code = lisp_code
    );
    fs::write(&lisp_driver, &lisp_script).expect("write Lisp showcase driver");
    let sbcl_run = Command::new("sbcl")
        .arg("--script")
        .arg(&lisp_driver)
        .output()
        .expect("run sbcl --script");
    assert!(
        sbcl_run.status.success(),
        "sbcl failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&sbcl_run.stdout),
        String::from_utf8_lossy(&sbcl_run.stderr)
    );
    assert!(
        sbcl_run.stderr.is_empty(),
        "sbcl emitted unexpected stderr/warnings:\n{}",
        String::from_utf8_lossy(&sbcl_run.stderr)
    );
    assert!(String::from_utf8_lossy(&sbcl_run.stdout).contains("LISP_SHOWCASE_OK"));

    // ---- 3. Haskell (`ghc -Werror`) ----
    let hs_lib = tmp.join("PollyExtract.hs");
    let hs_main = tmp.join("Main.hs");
    let hs_exe = tmp.join("showcase_hs");
    fs::write(&hs_lib, &hs_code).expect("write PollyExtract.hs");
    let haskell_driver = r#"module Main where

import Data.IORef (modifyIORef', newIORef, readIORef)
import PollyExtract

w2Head :: Val -> Bool
w2Head (VFold (VInr (VPair h _))) = twoToBool h == Just True
w2Head _ = False

assert :: String -> Bool -> IO ()
assert msg True = pure ()
assert msg False = error ("Assertion failed: " ++ msg)

main :: IO ()
main = do
  assert "bnot ff" (twoToBool (extract_bnot_inverse (boolToTwo False)) == Just True)
  assert "bnot tt" (twoToBool (extract_bnot_inverse (boolToTwo True)) == Just False)
  mapM_ (\n -> do
    let v = natToTally n
    case tallyToNat (extract_pred_decomp v) of
      Just m -> assert "pred_decomp" (if n == 0 then m == 0 else m == n - 1)
      Nothing -> error "pred_decomp non-N1"
    assert "double_norm" (tallyToNat (extract_double_norm_witness v) == Just (2 * n))
    assert "zero_flag" (twoToBool (extract_classical_zero_flag v) == Just (n == 0))
    assert "s12_half" (tallyToNat (extract_classical_s12_half_witness v) == Just (n `div` 2))
    ) [0 .. 6]

  let ttW2 = VFold (VInr (VPair (boolToTwo True) (VFold (VInl VUnit))))
  let ffW2 = VFold (VInr (VPair (boolToTwo False) (VFold (VInl VUnit))))

  -- Pure KPT wrapper test
  let ansPure = extract_kpt_drinker_w2_kpt ffW2 (\g -> if w2Head g then ffW2 else ttW2)
  assert "kpt pure" (w2Head ansPure)

  -- Monadic KPT test counting queries via IORef
  roundsRef <- newIORef (0 :: Int)
  ansMonadic <- extract_kpt_drinker_w2_kptM ffW2 (\g -> do
    modifyIORef' roundsRef (+ 1)
    pure (if w2Head g then ffW2 else ttW2))
  rounds <- readIORef roundsRef
  assert "kpt max rounds" (rounds <= kpt_drinker_w2_max_rounds)
  assert "kpt monadic" (w2Head ansMonadic)
  putStrLn "HASKELL_SHOWCASE_OK"
"#;
    fs::write(&hs_main, haskell_driver).expect("write Main.hs");
    let ghc_build = Command::new("ghc")
        .arg("-Werror")
        .arg(format!("-i{}", tmp.display()))
        .arg("-outputdir")
        .arg(&tmp)
        .arg("-o")
        .arg(&hs_exe)
        .arg(&hs_main)
        .output()
        .expect("invoke ghc");
    assert!(
        ghc_build.status.success(),
        "ghc -Werror failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ghc_build.stdout),
        String::from_utf8_lossy(&ghc_build.stderr)
    );
    let hs_run = Command::new(&hs_exe).output().expect("run Haskell showcase exe");
    assert!(
        hs_run.status.success(),
        "Haskell showcase exe failed: {}",
        String::from_utf8_lossy(&hs_run.stderr)
    );
    assert!(String::from_utf8_lossy(&hs_run.stdout).contains("HASKELL_SHOWCASE_OK"));
    });
}

#[test]
fn section8_case_studies_functional_targets_roundtrip() {
    with_big_stack(|| {
    let cook_prog = load_and_elaborate_polly_file(&examples_dir().join("cook_levin_tseitin.polly"), &[])
        .expect("cook_levin_tseitin.polly must load");
    let kpt_prog = load_and_elaborate_polly_file(&examples_dir().join("karp_lipton_kpt.polly"), &[])
        .expect("karp_lipton_kpt.polly must load");
    let lmc_prog = load_and_elaborate_polly_file(&examples_dir().join("local_max_cut.polly"), &[])
        .expect("local_max_cut.polly must load");

    let cases = [
        (
            "cook_levin",
            &cook_prog,
            Some("cook_levin_tseitin_witness"),
            ExtractionMode::Witness,
        ),
        (
            "karp_lipton",
            &kpt_prog,
            Some("karp_lipton_sat_kpt"),
            ExtractionMode::Kpt,
        ),
        (
            "local_max_cut",
            &lmc_prog,
            Some("local_max_cut_search"),
            ExtractionMode::Witness,
        ),
    ];

    let tmp = fresh_temp_dir("sec8");

    for (tag, prog, thm, mode) in cases {
        for target in [TargetLang::OCaml, TargetLang::Lisp, TargetLang::Haskell] {
            let code = extract_program_code(
                &prog.root_module,
                &prog.checked,
                prog.root_start_idx,
                thm,
                mode,
                target,
                false,
            )
            .unwrap_or_else(|e| panic!("extract {} for {:?} failed: {}", tag, target, e));

            match target {
                TargetLang::OCaml => {
                    let sub = tmp.join(format!("{}_ml", tag));
                    fs::create_dir_all(&sub).unwrap();
                    let lib = sub.join("polly_extract.ml");
                    let drv = sub.join("driver.ml");
                    let exe = sub.join("run.exe");
                    fs::write(&lib, &code).unwrap();
                    let drv_src = match tag {
                        "cook_levin" => r#"
open Polly_extract
let nil_v = VFold (VInl VUnit)
let cons_v h t = VFold (VInr (VPair (h, t)))
let w2_of xs = List.fold_right (fun b acc -> cons_v (bool_to_two b) acc) xs nil_v
let () =
  (* env = [ff; ff; ff; ff], w=0, z=1, x=2, y=3 violates Tseitin NAND gate *)
  let env_bad = w2_of [false; false; false; false] in
  let c_bad = extract_cook_levin_tseitin_witness env_bad (nat_to_tally 0) (nat_to_tally 1) (nat_to_tally 2) (nat_to_tally 3) in
  (match c_bad with
   | VPair (VPair (_, _), VPair (VPair (_, _), VPair (_, _))) -> ()
   | _ -> failwith "unexpected Clause3 shape");
  print_endline "SEC8_COOK_LEVIN_ML_OK"
"#,
                        "karp_lipton" => r#"
open Polly_extract
let nil_v = VFold (VInl VUnit)
let cons_v h t = VFold (VInr (VPair (h, t)))
let lit idx b = VPair (nat_to_tally idx, bool_to_two b)
let clause3 l1 l2 l3 = VPair (l1, VPair (l2, l3))
let w2_head = function
  | VFold (VInr (VPair (h, _))) -> two_to_bool h
  | _ -> None
let () =
  let c0 = clause3 (lit 0 true) (lit 0 true) (lit 0 true) in
  let phi = cons_v c0 nil_v in
  let env_default = cons_v (bool_to_two false) nil_v in
  let env_star = cons_v (bool_to_two true) nil_v in
  let rounds = ref 0 in
  let ans = extract_karp_lipton_sat_kpt_kpt env_default phi (fun guess ->
    incr rounds;
    if w2_head guess = Some true then env_default else env_star)
  in
  assert (!rounds <= karp_lipton_sat_kpt_max_rounds);
  assert (w2_head ans = Some true);
  print_endline "SEC8_KPT_ML_OK"
"#,
                        "local_max_cut" => r#"
open Polly_extract
let nil_v = VFold (VInl VUnit)
let cons_v h t = VFold (VInr (VPair (h, t)))
let w2_bit0 = function
  | VFold (VInr (VPair (b0, _))) -> two_to_bool b0
  | _ -> None
let w2_bit1 = function
  | VFold (VInr (VPair (_, VFold (VInr (VPair (b1, _)))))) -> two_to_bool b1
  | _ -> None
let () =
  let g = cons_v (VPair (nat_to_tally 0, nat_to_tally 1)) nil_v in
  let c0 = cons_v (bool_to_two false) (cons_v (bool_to_two false) nil_v) in
  let c_opt = extract_local_max_cut_search g c0 in
  assert (w2_bit0 c_opt <> w2_bit1 c_opt);
  print_endline "SEC8_LMC_ML_OK"
"#,
                        _ => unreachable!(),
                    };
                    fs::write(&drv, drv_src).unwrap();
                    let build = Command::new("ocamlc")
                        .arg("-I")
                        .arg(&sub)
                        .arg(&lib)
                        .arg(&drv)
                        .arg("-o")
                        .arg(&exe)
                        .output()
                        .unwrap();
                    assert!(
                        build.status.success() && build.stderr.is_empty(),
                        "ocamlc {} failed:\nstdout: {}\nstderr: {}",
                        tag,
                        String::from_utf8_lossy(&build.stdout),
                        String::from_utf8_lossy(&build.stderr)
                    );
                    let run = Command::new(&exe).output().unwrap();
                    assert!(
                        run.status.success(),
                        "OCaml {} exec failed: {}",
                        tag,
                        String::from_utf8_lossy(&run.stderr)
                    );
                }
                TargetLang::Lisp => {
                    let drv = tmp.join(format!("{}_driver.lisp", tag));
                    let tail = match tag {
                        "cook_levin" => r#"
(defun cons-v (hd tl) (list :fold (list :inr (list :pair hd tl))))
(defun nil-v () (list :fold (list :inl '(:unit))))
(let* ((env-bad (cons-v (bool-to-two nil) (cons-v (bool-to-two nil) (cons-v (bool-to-two nil) (cons-v (bool-to-two nil) (nil-v))))))
       (c-bad (extract-cook-levin-tseitin-witness env-bad (nat-to-tally 0) (nat-to-tally 1) (nat-to-tally 2) (nat-to-tally 3))))
  (assert (and (consp c-bad) (eq (car c-bad) :pair)))
  (format t "SEC8_COOK_LEVIN_LISP_OK~%"))
"#,
                        "karp_lipton" => r#"
(defun cons-v (hd tl) (list :fold (list :inr (list :pair hd tl))))
(defun nil-v () (list :fold (list :inl '(:unit))))
(defun w2-head-is-tt (w)
  (and (consp w) (eq (car w) :fold) (consp (cadr w)) (eq (car (cadr w)) :inr)
       (eq (two-to-bool (cadr (cadr (cadr w)))) t)))
(let* ((lit0 (list :pair (nat-to-tally 0) (bool-to-two t)))
       (c0 (list :pair lit0 (list :pair lit0 lit0)))
       (phi (cons-v c0 (nil-v)))
       (env-def (cons-v (bool-to-two nil) (nil-v)))
       (env-star (cons-v (bool-to-two t) (nil-v)))
       (rounds 0)
       (ans (extract-karp-lipton-sat-kpt-kpt env-def phi
              (lambda (g)
                (incf rounds)
                (if (w2-head-is-tt g) env-def env-star)))))
  (assert (<= rounds *karp-lipton-sat-kpt-max-rounds*))
  (assert (w2-head-is-tt ans))
  (format t "SEC8_KPT_LISP_OK~%"))
"#,
                        "local_max_cut" => r#"
(defun cons-v (hd tl) (list :fold (list :inr (list :pair hd tl))))
(defun nil-v () (list :fold (list :inl '(:unit))))
(defun w2-bit0 (w) (two-to-bool (cadr (cadr (cadr w)))))
(defun w2-bit1 (w) (two-to-bool (cadr (cadr (cadr (caddr (cadr (cadr w))))))))
(let* ((g (cons-v (list :pair (nat-to-tally 0) (nat-to-tally 1)) (nil-v)))
       (c0 (cons-v (bool-to-two nil) (cons-v (bool-to-two nil) (nil-v))))
       (c-opt (extract-local-max-cut-search g c0)))
  (assert (not (eq (w2-bit0 c-opt) (w2-bit1 c-opt))))
  (format t "SEC8_LMC_LISP_OK~%"))
"#,
                        _ => unreachable!(),
                    };
                    fs::write(&drv, format!("{}\n{}", code, tail)).unwrap();
                    let run = Command::new("sbcl")
                        .arg("--script")
                        .arg(&drv)
                        .output()
                        .unwrap();
                    assert!(
                        run.status.success() && run.stderr.is_empty(),
                        "sbcl {} failed:\nstdout: {}\nstderr: {}",
                        tag,
                        String::from_utf8_lossy(&run.stdout),
                        String::from_utf8_lossy(&run.stderr)
                    );
                }
                TargetLang::Haskell => {
                    let sub = tmp.join(format!("{}_hs", tag));
                    fs::create_dir_all(&sub).unwrap();
                    let lib = sub.join("PollyExtract.hs");
                    let main_hs = sub.join("Main.hs");
                    let exe = sub.join("run_hs");
                    fs::write(&lib, &code).unwrap();
                    let drv_src = match tag {
                        "cook_levin" => r#"module Main where
import PollyExtract
nilV :: Val
nilV = VFold (VInl VUnit)
consV :: Val -> Val -> Val
consV h t = VFold (VInr (VPair h t))
w2Of :: [Bool] -> Val
w2Of = foldr (consV . boolToTwo) nilV
main :: IO ()
main = do
  let envBad = w2Of [False, False, False, False]
  let cBad = extract_cook_levin_tseitin_witness envBad (natToTally 0) (natToTally 1) (natToTally 2) (natToTally 3)
  case cBad of
    VPair (VPair _ _) (VPair (VPair _ _) (VPair _ _)) -> putStrLn "SEC8_COOK_LEVIN_HS_OK"
    _ -> error "unexpected Clause3 shape"
"#,
                        "karp_lipton" => r#"module Main where
import Data.IORef (modifyIORef', newIORef, readIORef)
import PollyExtract
nilV :: Val
nilV = VFold (VInl VUnit)
consV :: Val -> Val -> Val
consV h t = VFold (VInr (VPair h t))
w2Head :: Val -> Maybe Bool
w2Head (VFold (VInr (VPair h _))) = twoToBool h
w2Head _ = Nothing
main :: IO ()
main = do
  let lit0 = VPair (natToTally 0) (boolToTwo True)
  let c0 = VPair lit0 (VPair lit0 lit0)
  let phi = consV c0 nilV
  let envDef = consV (boolToTwo False) nilV
  let envStar = consV (boolToTwo True) nilV
  roundsRef <- newIORef (0 :: Int)
  ans <- extract_karp_lipton_sat_kpt_kptM envDef phi (\g -> do
    modifyIORef' roundsRef (+ 1)
    pure (if w2Head g == Just True then envDef else envStar))
  rounds <- readIORef roundsRef
  if rounds <= karp_lipton_sat_kpt_max_rounds && w2Head ans == Just True
    then putStrLn "SEC8_KPT_HS_OK"
    else error "KPT SAT witness check failed"
"#,
                        "local_max_cut" => r#"module Main where
import PollyExtract
nilV :: Val
nilV = VFold (VInl VUnit)
consV :: Val -> Val -> Val
consV h t = VFold (VInr (VPair h t))
bits01 :: Val -> (Maybe Bool, Maybe Bool)
bits01 (VFold (VInr (VPair b0 (VFold (VInr (VPair b1 _)))))) = (twoToBool b0, twoToBool b1)
bits01 _ = (Nothing, Nothing)
main :: IO ()
main = do
  let g = consV (VPair (natToTally 0) (natToTally 1)) nilV
  let c0 = consV (boolToTwo False) (consV (boolToTwo False) nilV)
  let cOpt = extract_local_max_cut_search g c0
  case bits01 cOpt of
    (Just a, Just b) | a /= b -> putStrLn "SEC8_LMC_HS_OK"
    other -> error ("LMC failed: " ++ show other)
"#,
                        _ => unreachable!(),
                    };
                    fs::write(&main_hs, drv_src).unwrap();
                    let build = Command::new("ghc")
                        .arg("-Werror")
                        .arg(format!("-i{}", sub.display()))
                        .arg("-outputdir")
                        .arg(&sub)
                        .arg("-o")
                        .arg(&exe)
                        .arg(&main_hs)
                        .output()
                        .unwrap();
                    assert!(
                        build.status.success(),
                        "ghc -Werror {} failed:\nstdout: {}\nstderr: {}",
                        tag,
                        String::from_utf8_lossy(&build.stdout),
                        String::from_utf8_lossy(&build.stderr)
                    );
                    let run = Command::new(&exe).output().unwrap();
                    assert!(
                        run.status.success(),
                        "Haskell {} exec failed: {}",
                        tag,
                        String::from_utf8_lossy(&run.stderr)
                    );
                }
                _ => unreachable!(),
            }
        }
    }
    });
}

#[test]
fn cli_extract_functional_targets_and_reject_invalid() {
    let bin = env!("CARGO_BIN_EXE_polly");
    let showcase = examples_dir().join("extraction_showcase.polly");

    for (flag, expected_marker) in [
        ("ocaml", "let extract_bnot_inverse"),
        ("ml", "let extract_bnot_inverse"),
        ("lisp", "(defun extract-bnot-inverse"),
        ("common-lisp", "(defun extract-bnot-inverse"),
        ("cl", "(defun extract-bnot-inverse"),
        ("haskell", "extract_bnot_inverse ::"),
        ("hs", "extract_bnot_inverse ::"),
    ] {
        let out = Command::new(bin)
            .arg("extract")
            .arg(&showcase)
            .arg("--theorem")
            .arg("bnot_inverse")
            .arg("--target")
            .arg(flag)
            .output()
            .unwrap_or_else(|e| panic!("spawn polly --target {} failed: {}", flag, e));
        assert!(
            out.status.success(),
            "polly extract --target {} failed:\nstderr: {}",
            flag,
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains(expected_marker),
            "target {} output missing `{}`:\n{}",
            flag,
            expected_marker,
            stdout
        );
    }

    let bad = Command::new(bin)
        .arg("extract")
        .arg(&showcase)
        .arg("--theorem")
        .arg("bnot_inverse")
        .arg("--target")
        .arg("unknown_lang")
        .output()
        .expect("spawn polly --target unknown_lang");
    assert!(!bad.status.success(), "expected failure for unknown target");
    let err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        err.contains("unknown `--target unknown_lang`"),
        "unexpected error stderr: {}",
        err
    );
}
