From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition spine_len (t : tm) : tm :=
  TmIter FPureTree TyN1 t
    (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
    (TmNorm t).

Lemma spine_len_subst : forall s t,
  tm_subst s (spine_len t) = spine_len (tm_subst s t).
Proof. reflexivity. Qed.

Print FPureTree.
Print TmLeaf.
Print TmNode.
Print TmZeroN1.
Print TmSucc.
Print fp_prv.
Print iter_step_cand.
Print muIPV_prv.
Print muIPV_nd.
Print muPV_axiom.
Print muISi2_sub_axiom.
Print hilbert_prv.
Print kproof.
Print kaxiom.
Print ktm.
Print kfm.
Print kthm_entry.

Goal True.
  let t1 := type of fp_prv in
  let t2 := type of iter_step_cand in
  let t3 := type of Ax_ISi2Sub_Ind in
  let t4 := type of is_SigmaPrecPos in
  let t5 := type of hilbert_lift_ax in
  let t6 := type of prv_to_ipv in
  let t7 := type of ipv_to_prv in
  let t8 := type of nd_to_hilbert in
  let t9 := type of prop_A_2_hilbert_nd_nil in
  let t10 := type of lemma_3_8_c_tree_ind in
  let t11 := type of n1_ind_prv in
  let t12 := type of n1_ind_apply in
  let t13 := type of norm_ZeroN1_eq_Nil_nd in
  let t14 := type of norm_Succ_eq_nd in
  let t15 := type of norm_Cons_eq_nd in
  let t16 := type of add_zero_r_prv in
  let t17 := type of add_succ_r_prv in
  let t18 := type of add_comm_prv in
  let t19 := type of add_assoc_prv in
  let t20 := type of le_add_l_prv in
  let t21 := type of le_add_r_prv in
  let t22 := type of add_le_mono_l_prv in
  let t23 := type of add_le_mono_r_prv in
  let t24 := type of sub_refl_nd in
  let t25 := type of sub_refl_gen_nd in
  let t26 := type of nd_eq_sym in
  let t27 := type of ipv_eq_trans in
  let t28 := type of nd_cut in
  let t29 := type of nd_weaken1 in
  let t30 := type of nd_from_nil in
  let t31 := type of check_module_sound in
  let t32 := type of entry_valid in
  fail 0
    "fp_prv:" t1
    "|cand:" t2
    "|Ax_ISi2Sub_Ind:" t3
    "|is_SigmaPrecPos:" t4
    "|hilbert_lift_ax:" t5
    "|prv_to_ipv:" t6
    "|ipv_to_prv:" t7
    "|nd_to_hilbert:" t8
    "|prop_A_2_hilbert_nd_nil:" t9
    "|tree_ind:" t10
    "|n1_ind_prv:" t11
    "|n1_ind_apply:" t12
    "|norm_ZeroN1:" t13
    "|norm_Succ:" t14
    "|norm_Cons:" t15
    "|add_zero_r:" t16
    "|add_succ_r:" t17
    "|add_comm:" t18
    "|add_assoc:" t19
    "|le_add_l:" t20
    "|le_add_r:" t21
    "|add_le_mono_l:" t22
    "|add_le_mono_r:" t23
    "|sub_refl_nd:" t24
    "|sub_refl_gen_nd:" t25
    "|nd_eq_sym:" t26
    "|ipv_eq_trans:" t27
    "|nd_cut:" t28
    "|nd_weaken1:" t29
    "|nd_from_nil:" t30
    "|check_module_sound:" t31
    "|entry_valid:" t32.
Qed.
