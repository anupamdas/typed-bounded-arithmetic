From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Goal False.
  let d_cka := eval cbv delta [check_kaxiom] in check_kaxiom in
  let d_ikt := eval cbv delta [infer_ktype] in infer_ktype in
  fail 0
    "CKA=" d_cka
    "IKT=" d_ikt.
Qed.
