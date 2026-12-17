From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Goal False.
  let d_cmg := eval cbv delta [check_module_go] in check_module_go in
  let d_ekt := eval cbv delta [erase_ktm] in erase_ktm in
  let t_kb := type of kthm_budget in
  fail 0
    "CMG=" d_cmg
    "EKT=" d_ekt
    "KB=" t_kb.
Qed.
