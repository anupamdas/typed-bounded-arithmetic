From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Print iter_step_cand.
Print nd_prv.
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
Search "mul".
Search (muPV_axiom _ _ (FmEq _ (TmMul _ _) _)).
Search (muPV_axiom _ _ (FmEq _ (TmIter _ _ _ _ _) _)).
Search "cong".

Definition __probe : False := fp_prv.
