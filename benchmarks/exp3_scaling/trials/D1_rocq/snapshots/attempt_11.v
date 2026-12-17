From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition nb_step : tm :=
  TmCase (TmVar 0)
    (TmNil TyTwo)
    (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))).

Definition nb (w b : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w nb_step b.

Definition neg_bits (w : tm) : tm := nb w (TmNorm w).

Lemma neg_bits_subst_ok (c : tm) :
  tm_subst (scons c TmVar) (neg_bits (TmVar 0)) = neg_bits c.
Proof. reflexivity. Qed.

Print TmZeroN1.
Print TmSucc.
Print tm_shift.
Print tm_subst0.
Search tm_subst0 tm_shift.
Search fm_subst0 fm_shift.
Search wf_fm fm_subst0.
Search (has_type _ _ _) tm_shift.

Ltac solve_ht :=
  repeat (
    first [
      reflexivity
    | apply T_Unit; reflexivity
    | apply T_Var; [reflexivity | reflexivity]
    | apply T_Pair
    | apply T_Inl; [reflexivity | ]
    | apply T_Inr; [reflexivity | ]
    | apply T_In; [reflexivity | ]
    | eapply T_In; [reflexivity | ]
    | eapply T_Inl; [reflexivity | ]
    | eapply T_Inr; [reflexivity | ]
    | apply T_Add
    | apply T_Mul
    | eapply T_Norm
    | eapply T_Fst
    | eapply T_Snd
    | eapply T_Case
    | eapply T_Iter; [reflexivity | | | ]
    ]
  ).

Ltac solve_wf :=
  unfold FmBForallSub, FmBExistsSub, FmPrec, FmNot, FmIff in *;
  repeat (
    first [
      apply WF_Bot; reflexivity
    | apply WF_Top; reflexivity
    | apply WF_Eq; solve_ht
    | apply WF_Sub; solve_ht
    | apply WF_And
    | apply WF_Or
    | apply WF_Imp
    | apply WF_Forall; [reflexivity | ]
    | apply WF_Exists; [reflexivity | ]
    ]
  ).

Lemma ipv_sym : forall G Delta sigma s t,
  has_type G s sigma -> has_type G t sigma ->
  muIPV_nd G Delta (FmEq sigma s t) ->
  muIPV_nd G Delta (FmEq sigma t s).
Proof.
  intros. eapply nd_eq_sym; [exact (muPV_axiom_wf Intuitionistic) | eauto | eauto | eauto].
Qed.

Lemma ipv_cut : forall G Delta phi psi,
  muIPV_nd G Delta phi ->
  muIPV_nd G (phi :: Delta) psi ->
  muIPV_nd G Delta psi.
Proof.
  intros. eapply nd_cut; [exact (muPV_axiom_wf Intuitionistic) | eauto | eauto].
Qed.

Lemma ipv_weaken1 : forall G Delta chi phi,
  wf_fm G chi ->
  muIPV_nd G Delta phi ->
  muIPV_nd G (chi :: Delta) phi.
Proof.
  intros. eapply nd_weaken1; [exact (muPV_axiom_wf Intuitionistic) | eauto | eauto].
Qed.

Lemma ipv_from_nil : forall G Delta phi,
  Forall (wf_fm G) Delta ->
  muIPV_nd G [] phi ->
  muIPV_nd G Delta phi.
Proof.
  intros. eapply nd_from_nil; [exact (muPV_axiom_wf Intuitionistic) | eauto | eauto].
Qed.

Lemma sub_n_succ_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmSucc n)).
Proof.
  intros G Delta n HDelta Hn.
  assert (Hrefl : muIPV_nd G Delta (FmSub TyN1 TyN1 n n)).
  { apply sub_refl_nd; [reflexivity | exact HDelta | exact Hn]. }
  assert (Hsum : muIPV_nd G Delta (FmSub TyN1 (TySum TyOne TyN1) n (TmInr TyOne TyN1 n))).
  { eapply nd_iff_r.
    - apply ND_Ax; [exact HDelta | apply Ax_S3_R; [reflexivity | exact Hn | exact Hn]].
    - apply ND_OrI2; [unfold FmGuardEq; simpl; constructor; solve_ht | exact Hrefl]. }
  eapply nd_iff_r.
  - apply ND_Ax; [exact HDelta | apply Ax_S4; [reflexivity | exact Hn | ]].
    unfold unfold_mu; simpl. apply T_Inr; [reflexivity | exact Hn].
  - apply ND_OrI2; [unfold FmGuardEq; simpl; constructor; [exact Hn | apply T_In; [reflexivity | apply T_Inr; [reflexivity | exact Hn]]] | exact Hsum].
Qed.

Lemma sub_trans_nd : forall G Delta sigma rho tau x y z,
  Forall (wf_fm G) Delta ->
  has_type G x sigma -> has_type G y rho -> has_type G z tau ->
  muIPV_nd G Delta (FmSub sigma rho x y) ->
  muIPV_nd G Delta (FmSub rho tau y z) ->
  muIPV_nd G Delta (FmSub sigma tau x z).
Proof.
  intros G Delta sigma rho tau x y z HDelta Hx Hy Hz Hxy Hyz.
  eapply ND_ImpE.
  - apply ND_Ax; [exact HDelta | apply Ax_S5_Trans; eauto].
  - apply ND_AndI; assumption.
Qed.

Lemma n_le_norm_n_prv : muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))).
Proof.
  apply n1_ind_apply.
  - solve_wf.
  - repeat constructor.
  - simpl.
    set (z := TmZeroN1).
    assert (Hz : has_type [] z TyN1) by (unfold z, TmZeroN1; solve_ht).
    assert (H1 : muIPV_nd [] [] (FmSub TyN1 TyN1 z (TmSucc z))) by (apply sub_n_succ_nd; [constructor | exact Hz]).
    assert (H2 : muIPV_nd [] [] (FmSub TyN1 TyN1 (TmSucc z) (TmSucc (TmSucc z)))).
    { apply sub_n_succ_nd; [constructor | unfold z, TmZeroN1, TmSucc; solve_ht]. }
    assert (H3 : muIPV_nd [] [] (FmSub TyN1 TyN1 (TmSucc (TmSucc z)) (TmSucc (TmSucc (TmSucc z))))).
    { apply sub_n_succ_nd; [constructor | unfold z, TmZeroN1, TmSucc; solve_ht]. }
    assert (H03 : muIPV_nd [] [] (FmSub TyN1 TyN1 z (TmSucc (TmSucc (TmSucc z))))).
    { eapply sub_trans_nd; [constructor | exact Hz | | | | exact H3].
      - unfold z, TmZeroN1, TmSucc; solve_ht.
      - unfold z, TmZeroN1, TmSucc; solve_ht.
      - eapply sub_trans_nd; [constructor | exact Hz | | | exact H1 | exact H2];
          unfold z, TmZeroN1, TmSucc; solve_ht. }
    assert (Heq1 : muIPV_nd [] [] (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1))).
    { apply ND_Ax; [constructor | apply Ax_N2_Unit; reflexivity]. }
    assert (Heq2 : muIPV_nd [] [] (FmEq TyN1 (TmNorm (TmInl TyOne TyN1 TmUnit)) (TmSucc (TmNorm TmUnit)))).
    { apply ND_Ax; [constructor | apply Ax_N2_Inl; [reflexivity | apply T_Unit; reflexivity]]. }
    assert (Heq3 : muIPV_nd [] [] (FmEq TyN1 (TmNorm z) (TmSucc (TmNorm (TmInl TyOne TyN1 TmUnit))))).
    { apply ND_Ax; [constructor | unfold z, TmZeroN1; apply Ax_N2_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Unit; reflexivity]]]. }
    assert (Hs12 : muIPV_nd [] [] (FmEq TyN1 (TmSucc (TmNorm TmUnit)) (TmSucc (TmSucc TmZeroN1)))).
    { eapply ND_EqE with (sigma := TyN1) (s := TmNorm TmUnit) (t := TmSucc TmZeroN1)
        (phi := FmEq TyN1 (TmSucc (TmNorm TmUnit)) (TmSucc (TmVar 0))).
      - solve_wf.
      - exact Heq1.
      - simpl. apply ND_EqI; [constructor | unfold TmZeroN1, TmSucc; solve_ht]. }
    assert (Hs23 : muIPV_nd [] [] (FmEq TyN1 (TmSucc (TmNorm (TmInl TyOne TyN1 TmUnit))) (TmSucc (TmSucc (TmSucc TmZeroN1))))).
    { eapply ND_EqE with (sigma := TyN1) (s := TmNorm (TmInl TyOne TyN1 TmUnit)) (t := TmSucc (TmNorm TmUnit))
        (phi := FmEq TyN1 (TmSucc (TmNorm (TmInl TyOne TyN1 TmUnit))) (TmSucc (TmVar 0))).
      - solve_wf.
      - exact Heq2.
      - simpl. apply ND_EqI; [constructor | unfold TmSucc; solve_ht]. }
    assert (Hnorm_eq : muIPV_nd [] [] (FmEq TyN1 (TmSucc (TmSucc (TmSucc z))) (TmNorm z))).
    { apply ipv_sym; [unfold z, TmZeroN1, TmSucc; solve_ht | unfold z, TmZeroN1; solve_ht | ].
      eapply ipv_eq_trans; [exact Heq3 | ].
      eapply ipv_eq_trans; [exact Hs23 | ].
      eapply ND_EqE with (sigma := TyN1) (s := TmSucc (TmNorm TmUnit)) (t := TmSucc (TmSucc TmZeroN1))
        (phi := FmEq TyN1 (TmSucc (TmNorm (TmInl TyOne TyN1 TmUnit))) (TmSucc (TmVar 0))).
      - solve_wf.
      - exact Hs12.
      - simpl. apply ND_EqI; [constructor | unfold TmSucc; solve_ht]. }
    eapply ND_EqE with (sigma := TyN1) (s := TmSucc (TmSucc (TmSucc z))) (t := TmNorm z)
      (phi := FmSub TyN1 TyN1 z (TmVar 0)).
    + solve_wf.
    + exact Hnorm_eq.
    + simpl. exact H03.
  - simpl.
    set (n := TmVar 0).
    assert (Hn : has_type [TyN1] n TyN1) by (apply T_Var; reflexivity).
    assert (HwfD : Forall (wf_fm [TyN1]) [FmSub TyN1 TyN1 n (TmNorm n)]) by (constructor; [solve_wf | constructor]).
    assert (HIH : muIPV_nd [TyN1] [FmSub TyN1 TyN1 n (TmNorm n)] (FmSub TyN1 TyN1 n (TmNorm n))).
    { apply ND_Hyp; [reflexivity | exact HwfD | simpl; left; reflexivity]. }
    assert (Hmono : muIPV_nd [TyN1] [FmSub TyN1 TyN1 n (TmNorm n)] (FmSub TyN1 TyN1 (TmSucc n) (TmSucc (TmNorm n)))).
    { eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HwfD | exact Hn | apply T_Norm with (sigma := TyN1); exact Hn] | exact HIH]. }
    assert (Hstep : muIPV_nd [TyN1] [FmSub TyN1 TyN1 n (TmNorm n)] (FmSub TyN1 TyN1 (TmSucc (TmNorm n)) (TmSucc (TmSucc (TmNorm n))))).
    { apply sub_n_succ_nd; [exact HwfD | unfold TmSucc; solve_ht]. }
    assert (Htr : muIPV_nd [TyN1] [FmSub TyN1 TyN1 n (TmNorm n)] (FmSub TyN1 TyN1 (TmSucc n) (TmSucc (TmSucc (TmNorm n))))).
    { eapply sub_trans_nd; [exact HwfD | unfold TmSucc; solve_ht | unfold TmSucc; solve_ht | unfold TmSucc; solve_ht | exact Hmono | exact Hstep]. }
    assert (Heq : muIPV_nd [TyN1] [FmSub TyN1 TyN1 n (TmNorm n)] (FmEq TyN1 (TmSucc (TmSucc (TmNorm n))) (TmNorm (TmSucc n)))).
    { apply ipv_sym; [unfold TmSucc; solve_ht | unfold TmSucc; solve_ht | apply norm_Succ_eq_nd; [exact HwfD | exact Hn]]. }
    eapply ND_EqE with (sigma := TyN1) (s := TmSucc (TmSucc (TmNorm n))) (t := TmNorm (TmSucc n))
      (phi := FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0)).
    + solve_wf.
    + exact Heq.
    + simpl. exact Htr.
Qed.

Lemma neg_bits_cons : fp_prv __fp [TyTwo; TyW2]
  (FmEq TyW2 (neg_bits (TmCons TyTwo (TmVar 0) (TmVar 1)))
             (TmCons TyTwo (TmCase (TmVar 0) TmTT TmFF) (neg_bits (TmVar 1)))).
Proof.
Qed.
