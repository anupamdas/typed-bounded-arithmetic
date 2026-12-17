From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 140.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

About fp_prv.
Print tm.
Print iter_step_cand.
Print muPV_axiom.
Print muIPV_nd.
Print tm_shift.
Print scons.
Print FN1.
Print FList.
About prv_to_ipv.
About ipv_to_prv.
About nd_eq_sym.
About ipv_eq_trans.
About nd_cut.
About nd_weaken1.
About nd_from_nil.
About sub_refl_nd.
About sub_refl_gen_nd.
About n1_ind_prv.
About n1_ind_apply.
About lemma_3_8_b_list_ind.
About gen_list_ind_nd.
About add_zero_r_prv.
About add_succ_r_prv.
About add_comm_prv.
About add_assoc_prv.
About le_add_l_prv.
About le_add_r_prv.
About add_le_mono_l_prv.
About add_le_mono_r_prv.
About norm_ZeroN1_eq_Nil_nd.
About norm_Succ_eq_nd.
About norm_Cons_eq_nd.
About check_module_sound.
Search TmIter muIPV_prv.
Search TmCase muIPV_prv.

Definition __probe_fail : nat := true.
