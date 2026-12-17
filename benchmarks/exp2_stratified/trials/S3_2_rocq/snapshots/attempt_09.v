From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 120.
Set Printing Depth 100.

Search (muPV_axiom _ _ (FmImp (FmAnd (FmSub _ _ _ _) (FmSub _ _ _ _)) (FmSub _ _ _ _))).
Search (muPV_axiom _ _ (FmImp (FmSub _ _ _ _) (FmSub TyN1 TyN1 (TmNorm _) (TmNorm _)))).
Search (has_type _ _ _ -> wf_ctx _ = true).
Search (wf_fm _ _ -> _).
Search (nd_prv _ _ _ _ _ -> wf_fm _ _).
Check has_type_ZeroN1.
Check has_type_Succ.
Print is_Delta0.
Search "subst" nd_prv.
Search (nd_prv _ _ _ _ (fm_subst _ _)).
Search (muIPV_prv _ _ -> muIPV_prv _ _).

Goal False.
  fail 0 "PROBE9".
Qed.
