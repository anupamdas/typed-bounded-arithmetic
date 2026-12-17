From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Print tm.
About FmBot.
Print kfootprint.
Print fp_prv.
Print FN1.
Print FList.
Print TmZeroN1.
Print TmSucc.
Print TmNil.
Print TmCons.
Print iter_step_cand.
Print muIPV_prv.
Print muIPV_nd.
Print muPV_axiom.
Print hilbert_prv.
Print kaxiom.
Print kproof.
Print kthm_entry.
About check_module_sound.
About entry_valid.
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
About norm_ZeroN1_eq_Nil_nd.
About norm_Succ_eq_nd.
About norm_Cons_eq_nd.
Search TmIter.
Search TmNorm.

Definition _probe : False := (
  @TmMap, @TmIter, @iter_step_cand, @fp_prv,
  @prv_to_ipv, @ipv_to_prv, @nd_eq_sym, @ipv_eq_trans, @nd_cut,
  @nd_weaken1, @nd_from_nil, @sub_refl_nd, @sub_refl_gen_nd,
  @n1_ind_prv, @n1_ind_apply, @lemma_3_8_b_list_ind, @gen_list_ind_nd,
  @add_zero_r_prv, @add_succ_r_prv, @norm_ZeroN1_eq_Nil_nd,
  @norm_Succ_eq_nd, @norm_Cons_eq_nd, @check_module_sound, @entry_valid
).
