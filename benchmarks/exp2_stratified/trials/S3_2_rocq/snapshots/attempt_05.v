From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 120.
Set Printing Depth 100.

Check ND_ExistsE.
Check ND_EqI.
Check ND_EqE.
Check ND_LEM.
Check ND_WeakHyp.
Print tree_ind_step_fm.
Search muPV_axiom wf_fm.
Search (muPV_axiom _ _ (FmEq _ (TmMap _ _ _) _)).
Search (muPV_axiom _ _ (FmEq TyN1 (TmNorm _) _)).
Search (muPV_axiom _ _ (FmImp (FmSub _ _ (TmNorm _) (TmNorm _)) _)).
Search (muPV_axiom _ _ (FmSub _ _ _ _)).
Search (muPV_axiom _ _ (FmIff (FmSub _ _ _ _) _)).

Goal False.
  fail 0 "PROBE5".
Qed.
