From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition triple (q : tm) : tm := TmAdd (TmAdd q q) q.

Print ind_hyp_ante.
Print FmBForallSub.
About add_zero_r_prv.
About add_succ_r_prv.
About add_le_mono_l_prv.
About add_le_mono_r_prv.
About norm_Succ_eq_nd.
Print nd_prv.

Check __inspect_done_error__.
