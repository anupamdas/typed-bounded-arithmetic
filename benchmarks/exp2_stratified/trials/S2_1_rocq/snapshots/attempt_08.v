From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Goal False.
  let d_ce := eval cbv delta [check_entry] in check_entry in
  let t_kmap := type of KTmMap in
  let t_tmap := type of TmMap in
  fail 0
    "CE=" d_ce
    "KMAP=" t_kmap
    "TMAP=" t_tmap.
Qed.
