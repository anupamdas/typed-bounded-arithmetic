From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 120.
Set Printing Depth 100.

Search (muPV_axiom _ _ (FmEq TyN1 (TmNorm _) _)).
Search (muIPV_prv _ (FmSub TyN1 TyN1 _ _)).
Print has_type_branches.
Print has_type.

Goal False.
  fail 0 "PROBE7".
Qed.
