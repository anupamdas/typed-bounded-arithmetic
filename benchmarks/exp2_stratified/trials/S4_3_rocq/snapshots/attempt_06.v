From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Check @add_zero_r_prv.
Check @add_succ_r_prv.
Check @add_comm_prv.
Check @add_assoc_prv.
Check @le_add_l_prv.
Check @le_add_r_prv.
Check @add_le_mono_l_prv.
Check @add_le_mono_r_prv.
Check @norm_ZeroN1_eq_Nil_nd.
Check @norm_Succ_eq_nd.
Search (muIPV_prv _ _ -> _).
Search (muPV_prv _ _).
Search (muSi2_prv _ _ _).
Search (muPV_axiom Intuitionistic _ _ -> _).
Search (muIPV_prv _ (FmSub TyN1 TyN1 _ _)).
Search (nd_prv _ _ _ _ (FmSub TyN1 TyN1 _ _)).
Search (nd_prv _ _ _ _ (FmEq TyN1 (TmMul _ _) _)).
Search (muIPV_prv _ (FmEq TyN1 (TmMul _ _) _)).

Definition __probe : True := 0.
