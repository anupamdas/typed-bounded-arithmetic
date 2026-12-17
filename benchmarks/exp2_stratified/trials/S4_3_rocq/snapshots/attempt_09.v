From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print has_type.
Print FmGuardEq.
Check @Ax_D4_Beta.
Check @Ax_D4_Eta.
Search (muIPV_prv _ _ -> muPV_prv _ _).
Search (muIPV_prv _ _ -> muSi2_prv _ _ _).
Search (muPV_prv _ _ -> muSi2_prv _ _ _).
Search (muSi2_prv _ _ _).
Search (nd_prv Classical _ _ _ (FmEq TyN1 _ _)).
Search (nd_prv Classical _ _ _ (FmNot _)).

Definition __probe : True := 0.
