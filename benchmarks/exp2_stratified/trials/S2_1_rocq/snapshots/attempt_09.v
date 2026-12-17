From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Goal False.
  let d_sp := eval cbv delta [synth_proof] in synth_proof in
  let d_ckf := eval cbv delta [check_kfm] in check_kfm in
  fail 0
    "SP=" d_sp
    "CKF=" d_ckf.
Qed.
