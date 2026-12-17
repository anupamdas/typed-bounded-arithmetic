From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition triple (q : tm) : tm := TmAdd (TmAdd q q) q.

Print SubInd_fm.
Print n1_ind_fm.
Print muIPV_nd.
Print nd_prv.
About add_zero_r_prv.
About add_succ_r_prv.
About add_comm_prv.
About le_add_l_prv.
About le_add_r_prv.
About sub_refl_nd.
About sub_refl_gen_nd.
About nd_eq_sym.
Print kthm_entry.

Check __inspect_done_error__.
