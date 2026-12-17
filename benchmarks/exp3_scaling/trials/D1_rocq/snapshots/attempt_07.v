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

Check @sub_refl_nd.
Check @sub_refl_gen_nd.
Check @le_add_l_prv.
Check @le_add_r_prv.
Check @add_le_mono_l_prv.
Check @add_le_mono_r_prv.
Check @norm_ZeroN1_eq_Nil_nd.
Check @Ax_S1.
Check @Ax_S2.
Check @Ax_S3_L.
Check @Ax_S3_R.
Check @Ax_S4.
Check @nd_iff_intro.
Check @nd_iff_l.
Check @nd_iff_r.
Search wf_fm muPV_axiom.

Lemma neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
Qed.
