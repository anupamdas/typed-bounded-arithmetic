From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Print FN1.
Print TmZeroN1.
Print TmSucc.
Print TyN1.
Print TyTwo.
Print tm.
Print fm.
Print tm_shift.
About tm_subst.
About scons.
About iter_step_cand.
Print fp_prv.
Print muIPV_prv.
Print muIPV_nd.
Print muPV_axiom.
About prv_to_ipv.
About ipv_to_prv.
About n1_ind_prv.
About n1_ind_apply.
About sub_refl_nd.
About sub_refl_gen_nd.
About nd_eq_sym.
About ipv_eq_trans.
About nd_cut.
About nd_weaken1.
About nd_from_nil.
About add_zero_r_prv.
About add_succ_r_prv.
About add_comm_prv.
About add_assoc_prv.
Search TmMul.
Search TmIter.
Print ktm.
Print kfm.
Print kproof.
Print kaxiom.
About check_module_sound.
About entry_valid.

Definition __probe : False := fp_prv.
