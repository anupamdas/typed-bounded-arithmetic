From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Check T_Var.
Check T_Unit.
Check T_Inl.
Check T_Inr.
Check T_Case.
Check T_In.
Check T_Add.
Check T_Mul.
Check T_Iter.
Check T_Norm.
Search (nd_prv _ _ _ _ (FmEq _ ?x ?x)).
Search (nd_prv _ _ _ _ (fm_subst0 _ _)).
Search (muPV_axiom _ _ (FmEq _ (TmAdd _ _) _)).
Search (has_type _ TmZeroN1 _).
Search (has_type _ (TmSucc _) _).

Definition __probe : False := fp_prv.
