From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Check prv_to_ipv.
Check ipv_to_prv.
Check nd_eq_sym.
Check ipv_eq_trans.
Check nd_cut.
Check nd_weaken1.
Check nd_from_nil.
Check sub_refl_nd.
Check n1_ind_prv.
Check n1_ind_apply.
Check add_zero_r_prv.
Check add_succ_r_prv.
Check add_comm_prv.
Check add_assoc_prv.
Check le_add_l_prv.
Check le_add_r_prv.
Search (muPV_axiom _ _ (FmEq _ (TmIter _ _ _ _ _) _)).
Search (muPV_axiom _ _ (FmEq _ (TmMap _ _ _) _)).
Search (muPV_axiom _ _ (FmEq _ (TmCase _ _ _) _)).
Search (muPV_axiom _ _ (FmSub _ _ _ _)).
Search (nd_prv _ _ (FmEq _ _ _)).

Definition __probe : False := fp_prv.
