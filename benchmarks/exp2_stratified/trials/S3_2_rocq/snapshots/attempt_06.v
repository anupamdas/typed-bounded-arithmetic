From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 120.
Set Printing Depth 100.

Print FmGuardEq.
Search (muPV_axiom _ _ (FmEq _ (TmMap _ _ _) _)).
Search (muPV_axiom _ _ (FmEq TyN1 (TmNorm _) _)).
Search "norm_" muIPV_nd.
Search "norm_" muIPV_prv.
Search "le_" muIPV_prv.
Search "le_" muIPV_nd.
Search "sub_" muIPV_nd.
Search "sub_" muIPV_prv.
Search "tree_" muIPV_prv.
Search "tree_" muIPV_nd.

Goal False.
  fail 0 "PROBE6".
Qed.
