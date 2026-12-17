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

Check @n1_ind_prv.
Check @n1_ind_apply.
Check @nd_iff_intro.
Check @nd_iff_l.
Check @nd_iff_r.
Search wf_fm muPV_axiom.
Search (nd_prv _ _ _ _ _) fm_subst.
Search (nd_prv _ _ _ _ _) (FmSub TyN1 TyN1 (TmSucc _) (TmSucc _)).
Search muIPV_prv fm_subst.
Search (wf_tm _ _ _).

Lemma neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
  set (step := TmCase (TmVar 0) (TmNil TyTwo)
                 (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0)))).
  set (v0 := TmInl TyOne (TyProd TyTwo TyW2) TmUnit).
  set (b0 := TmNil TyTwo).
  set (cand0 := iter_step_cand (FList TyTwo) TyW2 v0 step b0).
  set (iter_br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) step) (tm_shift b0)).
  set (M0 := TmMap (FList TyTwo) v0 [iter_br]).
  assert (Hstep_ty : has_type [ty_subst0 TyW2 (FList TyTwo)] step TyW2).
  { unfold step. eapply T_Case; [apply T_Var; simpl; reflexivity | | ].
    - unfold TmNil. eapply T_In; [reflexivity | eapply T_Inl; [reflexivity | apply T_Unit; reflexivity]].
    - unfold TmCons. eapply T_In; [reflexivity | eapply T_Inr; [reflexivity | ]].
      eapply T_Pair.
      + eapply T_Case; [eapply T_Fst; apply T_Var; simpl; reflexivity | | ].
        * unfold TmTT. eapply T_Inr; [reflexivity | apply T_Unit; reflexivity].
        * unfold TmFF. eapply T_Inl; [reflexivity | apply T_Unit; reflexivity].
      + eapply T_Snd; apply T_Var; simpl; reflexivity. }
  assert (HM0 : muIPV_nd [] [] (FmEq (TySum TyOne (TyProd TyTwo TyW2)) M0 v0)).
  { assert (Hsum : muIPV_nd [] [] (FmEq (TySum TyOne (TyProd TyTwo TyW2))
                     M0 (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne TmUnit [iter_br])))).
    { apply ND_Ax; [constructor | ].
      eapply (Ax_D5_SumL Intuitionistic [] TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [iter_br] TmUnit);
        try reflexivity.
      - constructor; [ | constructor].
        unfold iter_br. eapply T_Iter; [reflexivity | apply T_Var; simpl; reflexivity | | ].
        + Qed.
