From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition neg_bits (w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w
    (TmCase (TmVar 0)
      (TmNil TyTwo)
      (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))
    w.

Lemma neg_bits_subst_ok (c : tm) :
  tm_subst (scons c TmVar) (neg_bits (TmVar 0)) = neg_bits c.
Proof. reflexivity. Qed.

Print muIPV_nd.
Print muPV_axiom.
Print fp_prv.
About wf_tm.
About wf_fm.
About iter_step_cand.
Print FList.
Print TmNil.
Print TmCons.
About prv_to_ipv.
About ipv_to_prv.
About nd_eq_sym.
About ipv_eq_trans.
About nd_cut.
About nd_weaken1.
About nd_from_nil.
About sub_refl_nd.
About sub_refl_gen_nd.
About lemma_3_8_b_list_ind.
About gen_list_ind_nd.
About le_add_l_prv.
About le_add_r_prv.
About add_le_mono_l_prv.
About add_le_mono_r_prv.
About norm_ZeroN1_eq_Nil_nd.
About norm_Succ_eq_nd.
About norm_Cons_eq_nd.
About add_zero_r_prv.
About add_succ_r_prv.
About add_comm_prv.
About add_assoc_prv.
About FmBForallPrec.
About TmNorm.

Lemma neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
  Show.
Qed.
