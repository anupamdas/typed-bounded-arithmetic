From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Search "Ax_I1".
Search "Ax_S".
Search "Ax_D4".
Search "Ax_D5_One".
Search "Ax_D5_Var".
Search "Ax_D5_SumR".
Search "ND_Eq".
Search "nd_eq".
Search "ipv_eq".
Search "muPV_axiom_wf".
Search "wf" (muPV_axiom _ _ _).
Search (muIPV_nd _ _ (FmEq _ _ _)) "refl".
Search (muIPV_nd _ _ (FmSub _ _ _ _)) "trans".

Definition __probe : False := fp_prv.
