From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).

Definition triple (q : tm) : tm := TmAdd (TmAdd q q) q.

Print fp_prv.
Print hilbert_prv.
Print muPV_axiom.
Print muISi2_sub_axiom.
About muIPV_prv.
About muIPV_nd.
Print muIPV_nd.
About is_SigmaPrecPos.
Print FmPrec.
Print FmBExistsPrec.
About prv_to_ipv.
About ipv_to_prv.
About nd_to_hilbert.
About prop_A_2_hilbert_nd_nil.
About hilbert_lift_ax.
About nd_eq_sym.
About ipv_eq_trans.
About nd_cut.
About nd_weaken1.
About nd_from_nil.
About sub_refl_nd.
About sub_refl_gen_nd.
About add_zero_r_prv.
About add_succ_r_prv.
About add_comm_prv.
About add_assoc_prv.
About le_add_l_prv.
About le_add_r_prv.
About n1_ind_prv.
About n1_ind_apply.
Print kthm_entry.
Print kaxiom.
Print kproof.
About check_module_sound.
About entry_valid.

Check __inspect_done_error__.
