From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition triple (q : tm) : tm := TmAdd (TmAdd q q) q.

Print muISi2_sub_axiom.
Print FmPrec.
Print FmBExistsPrec.
Print entry_valid.
Print module_valid.
About hilbert_lift_ax.
About nd_to_hilbert.
About prop_A_2_hilbert_nd_nil.
About prv_to_ipv.
About ipv_to_prv.
About add_zero_r_prv.
About add_succ_r_prv.
About add_comm_prv.
About le_add_l_prv.
About le_add_r_prv.
About sub_refl_nd.
About sub_refl_gen_nd.
About nd_eq_sym.
About ipv_eq_trans.
About nd_cut.
About nd_weaken1.
About nd_from_nil.
About n1_ind_prv.
About n1_ind_apply.

Check __inspect_done_error__.
