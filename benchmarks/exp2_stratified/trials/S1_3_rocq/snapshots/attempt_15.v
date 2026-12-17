From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition cond_swap (flag p : tm) : tm :=
  TmCase flag (tm_shift p) (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))).

Lemma tm_subst_scons_shift : forall arg t,
  tm_subst (scons arg TmVar) (tm_shift t) = t.
Proof.
  exact tm_subst0_shift.
Qed.

Ltac solve_ht :=
  repeat (
    cbn;
    match goal with
    | |- _ = _ => reflexivity
    | |- has_type (_ :: _) (tm_shift _) _ => apply has_type_weaken; [cbn; reflexivity | ]
    | |- has_type _ _ _ => econstructor
    end).

Ltac solve_wf :=
  repeat (
    cbn;
    match goal with
    | |- _ = _ => reflexivity
    | |- wf_fm _ _ => constructor
    | |- has_type _ _ _ => solve_ht
    end).

Ltac solve_forall_wf :=
  repeat (apply Forall_nil || (apply Forall_cons; [solve_wf | ])).

Lemma Forall_wf_fm_weaken : forall G a D,
  is_closed a = true ->
  Forall (wf_fm G) D ->
  Forall (wf_fm (a :: G)) (map fm_shift D).
Proof.
  intros G a D Ha HD.
  induction HD; simpl; constructor.
  - apply wf_fm_weaken; assumption.
  - exact IHHD.
Qed.

Lemma ipv_eq_subst_r : forall G Delta sigma s t phi,
  muIPV_nd G Delta (FmEq sigma s t) ->
  wf_fm (sigma :: G) phi ->
  muIPV_nd G Delta (fm_subst0 s phi) ->
  muIPV_nd G Delta (fm_subst0 t phi).
Proof.
  intros G Delta sigma s t phi Heq Hwf Hs.
  exact (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) G Delta sigma s t phi Hwf Heq Hs).
Qed.

Lemma ipv_eq_subst_l : forall G Delta sigma s t phi,
  muIPV_nd G Delta (FmEq sigma s t) ->
  has_type G s sigma ->
  has_type G t sigma ->
  wf_fm (sigma :: G) phi ->
  muIPV_nd G Delta (fm_subst0 t phi) ->
  muIPV_nd G Delta (fm_subst0 s phi).
Proof.
  intros G Delta sigma s t phi Heq Hs Ht Hwf Hpt.
  eapply ND_EqE.
  - exact Hwf.
  - apply nd_eq_sym; [exact (muPV_axiom_wf Intuitionistic) | exact Hs | exact Ht | exact Heq].
  - exact Hpt.
Qed.

Lemma ipv_eq_fst : forall G Delta sigma tau s t,
  Forall (wf_fm G) Delta ->
  is_closed (TyProd sigma tau) = true ->
  has_type G s (TyProd sigma tau) ->
  has_type G t (TyProd sigma tau) ->
  muIPV_nd G Delta (FmEq (TyProd sigma tau) s t) ->
  muIPV_nd G Delta (FmEq sigma (TmFst s) (TmFst t)).
Proof.
  intros G Delta sigma tau s t HDelta Hcl Hs Ht Heq.
  set (phi := FmEq sigma (TmFst (tm_shift s)) (TmFst (TmVar 0))).
  assert (Hsub_t : fm_subst0 t phi = FmEq sigma (TmFst s) (TmFst t)).
  { unfold phi, fm_subst0; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
  assert (Hsub_s : fm_subst0 s phi = FmEq sigma (TmFst s) (TmFst s)).
  { unfold phi, fm_subst0; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
  rewrite <- Hsub_t.
  eapply ipv_eq_subst_r; [exact Heq | | ].
  - unfold phi. apply WF_Eq.
    + apply T_Fst with (tau := tau). apply has_type_weaken; assumption.
    + apply T_Fst with (tau := tau). apply T_Var.
      * assert (HwfG : wf_ctx G = true) by exact (has_type_wf_ctx _ _ _ Hs).
        simpl. rewrite Hcl, HwfG. reflexivity.
      * reflexivity.
  - rewrite Hsub_s. apply ND_EqI; [exact HDelta | exact (T_Fst _ _ _ _ Hs)].
Qed.

Lemma ipv_eq_snd : forall G Delta sigma tau s t,
  Forall (wf_fm G) Delta ->
  is_closed (TyProd sigma tau) = true ->
  has_type G s (TyProd sigma tau) ->
  has_type G t (TyProd sigma tau) ->
  muIPV_nd G Delta (FmEq (TyProd sigma tau) s t) ->
  muIPV_nd G Delta (FmEq tau (TmSnd s) (TmSnd t)).
Proof.
  intros G Delta sigma tau s t HDelta Hcl Hs Ht Heq.
  set (phi := FmEq tau (TmSnd (tm_shift s)) (TmSnd (TmVar 0))).
  assert (Hsub_t : fm_subst0 t phi = FmEq tau (TmSnd s) (TmSnd t)).
  { unfold phi, fm_subst0; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
  assert (Hsub_s : fm_subst0 s phi = FmEq tau (TmSnd s) (TmSnd s)).
  { unfold phi, fm_subst0; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
  rewrite <- Hsub_t.
  eapply ipv_eq_subst_r; [exact Heq | | ].
  - unfold phi. apply WF_Eq.
    + apply T_Snd with (sigma := sigma). apply has_type_weaken; assumption.
    + apply T_Snd with (sigma := sigma). apply T_Var.
      * assert (HwfG : wf_ctx G = true) by exact (has_type_wf_ctx _ _ _ Hs).
        simpl. rewrite Hcl, HwfG. reflexivity.
      * reflexivity.
  - rewrite Hsub_s. apply ND_EqI; [exact HDelta | exact (T_Snd _ _ _ _ Hs)].
Qed.

Lemma ipv_eq_pair : forall G Delta sigma tau s1 t1 s2 t2,
  Forall (wf_fm G) Delta ->
  is_closed sigma = true ->
  is_closed tau = true ->
  has_type G s1 sigma ->
  has_type G t1 sigma ->
  has_type G s2 tau ->
  has_type G t2 tau ->
  muIPV_nd G Delta (FmEq sigma s1 t1) ->
  muIPV_nd G Delta (FmEq tau s2 t2) ->
  muIPV_nd G Delta (FmEq (TyProd sigma tau) (TmPair s1 s2) (TmPair t1 t2)).
Proof.
  intros G Delta sigma tau s1 t1 s2 t2 HDelta Hcs Hct Hs1 Ht1 Hs2 Ht2 Heq1 Heq2.
  assert (HwfG : wf_ctx G = true) by exact (has_type_wf_ctx _ _ _ Hs1).
  assert (H1 : muIPV_nd G Delta (FmEq (TyProd sigma tau) (TmPair s1 s2) (TmPair t1 s2))).
  { set (phi := FmEq (TyProd sigma tau) (TmPair (tm_shift s1) (tm_shift s2)) (TmPair (TmVar 0) (tm_shift s2))).
    assert (Hsub_t : fm_subst0 t1 phi = FmEq (TyProd sigma tau) (TmPair s1 s2) (TmPair t1 s2)).
    { unfold phi, fm_subst0; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
    assert (Hsub_s : fm_subst0 s1 phi = FmEq (TyProd sigma tau) (TmPair s1 s2) (TmPair s1 s2)).
    { unfold phi, fm_subst0; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
    rewrite <- Hsub_t. eapply ipv_eq_subst_r; [exact Heq1 | | ].
    - unfold phi. apply WF_Eq; apply T_Pair.
      + apply has_type_weaken; assumption.
      + apply has_type_weaken; assumption.
      + apply T_Var; [simpl; rewrite Hcs, HwfG; reflexivity | reflexivity].
      + apply has_type_weaken; assumption.
    - rewrite Hsub_s. apply ND_EqI; [exact HDelta | exact (T_Pair _ _ _ _ _ Hs1 Hs2)]. }
  set (phi := FmEq (TyProd sigma tau) (TmPair (tm_shift s1) (tm_shift s2)) (TmPair (tm_shift t1) (TmVar 0))).
  assert (Hsub_t : fm_subst0 t2 phi = FmEq (TyProd sigma tau) (TmPair s1 s2) (TmPair t1 t2)).
  { unfold phi, fm_subst0; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
  assert (Hsub_s : fm_subst0 s2 phi = FmEq (TyProd sigma tau) (TmPair s1 s2) (TmPair t1 s2)).
  { unfold phi, fm_subst0; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
  rewrite <- Hsub_t. eapply ipv_eq_subst_r; [exact Heq2 | | ].
  - unfold phi. apply WF_Eq; apply T_Pair.
    + apply has_type_weaken; assumption.
    + apply has_type_weaken; assumption.
    + apply has_type_weaken; assumption.
    + apply T_Var; [simpl; rewrite Hct, HwfG; reflexivity | reflexivity].
  - rewrite Hsub_s. exact H1.
Qed.

Lemma ipv_eq_norm : forall G Delta sigma s t,
  Forall (wf_fm G) Delta ->
  is_closed sigma = true ->
  has_type G s sigma ->
  has_type G t sigma ->
  muIPV_nd G Delta (FmEq sigma s t) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm s) (TmNorm t)).
Proof.
  intros G Delta sigma s t HDelta Hcl Hs Ht Heq.
  assert (HwfG : wf_ctx G = true) by exact (has_type_wf_ctx _ _ _ Hs).
  set (phi := FmEq TyN1 (TmNorm (tm_shift s)) (TmNorm (TmVar 0))).
  assert (Hsub_t : fm_subst0 t phi = FmEq TyN1 (TmNorm s) (TmNorm t)).
  { unfold phi, fm_subst0; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
  assert (Hsub_s : fm_subst0 s phi = FmEq TyN1 (TmNorm s) (TmNorm s)).
  { unfold phi, fm_subst0; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
  rewrite <- Hsub_t. eapply ipv_eq_subst_r; [exact Heq | | ].
  - unfold phi. apply WF_Eq.
    + apply T_Norm with (sigma := sigma). apply has_type_weaken; assumption.
    + apply T_Norm with (sigma := sigma). apply T_Var; [simpl; rewrite Hcl, HwfG; reflexivity | reflexivity].
  - rewrite Hsub_s. apply ND_EqI; [exact HDelta | apply T_Norm with (sigma := sigma); exact Hs].
Qed.

Lemma two_cases_nd : forall G Delta z psi,
  Forall (wf_fm G) Delta ->
  wf_fm G psi ->
  has_type G z TyTwo ->
  muIPV_nd G (FmEq TyTwo z TmFF :: Delta) psi ->
  muIPV_nd G (FmEq TyTwo z TmTT :: Delta) psi ->
  muIPV_nd G Delta psi.
Proof.
  intros G Delta z psi HDelta Hpsi Hz Hff Htt.
  assert (HwfG : wf_ctx G = true) by exact (has_type_wf_ctx _ _ _ Hz).
  set (bodyL := FmAnd (FmSub TyOne TyTwo (TmVar 0) (tm_shift z))
                  (FmEq TyTwo (tm_shift z) (TmInl TyOne TyOne (TmVar 0)))).
  set (bodyR := FmAnd (FmSub TyOne TyTwo (TmVar 0) (tm_shift z))
                  (FmEq TyTwo (tm_shift z) (TmInr TyOne TyOne (TmVar 0)))).
  set (L := FmExists TyOne bodyL).
  set (R := FmExists TyOne bodyR).
  assert (Hax : muPV_axiom Intuitionistic G (FmOr L R)).
  { exact (Ax_D3_Exhaust Intuitionistic G TyOne TyOne z Hz). }
  assert (Hwf_or := muPV_axiom_wf Intuitionistic G _ Hax).
  inversion Hwf_or as [| | | | | ? ? ? HwfL HwfR | | |]; clear Hwf_or; subst.
  assert (Hexhaust : muIPV_nd G Delta (FmOr L R)).
  { exact (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta (FmOr L R) HDelta Hax). }
  eapply ND_OrE; [exact Hexhaust | | ].
  - (* Left branch: L *)
    inversion HwfL as [| | | | | | | | ? ? ? Hcl1 Hwf_bodyL]; subst.
    set (G' := TyOne :: G).
    assert (HwfG' : wf_ctx G' = true).
    { exact (wf_fm_wf_ctx G' bodyL Hwf_bodyL). }
    set (Delta' := bodyL :: map fm_shift (L :: Delta)).
    assert (HDelta' : Forall (wf_fm G') Delta').
    { apply Forall_cons; [exact Hwf_bodyL | apply Forall_wf_fm_weaken; [reflexivity | apply Forall_cons; assumption]]. }
    eapply ND_ExistsE.
    + exact Hpsi.
    + apply ND_Hyp; [exact HwfG | apply Forall_cons; assumption | left; reflexivity].
    + assert (Heq_inl : muIPV_nd G' Delta' (FmEq TyTwo (tm_shift z) (TmInl TyOne TyOne (TmVar 0)))).
      { eapply ND_AndE2. apply ND_Hyp; [exact HwfG' | exact HDelta' | unfold Delta'; left; reflexivity]. }
      assert (Hv0 : has_type G' (TmVar 0) TyOne).
      { apply T_Var; [exact HwfG' | reflexivity]. }
      assert (Hunit : muIPV_nd G' Delta' (FmEq TyOne (TmVar 0) TmUnit)).
      { apply ND_Ax; [exact HDelta' | exact (Ax_D1_One Intuitionistic G' (TmVar 0) Hv0)]. }
      assert (Heq_ff : muIPV_nd G' Delta' (FmEq TyTwo (tm_shift z) TmFF)).
      { set (phi := FmEq TyTwo (tm_shift (tm_shift z)) (TmInl TyOne TyOne (TmVar 0))).
        assert (Hsub0 : fm_subst0 (TmVar 0) phi = FmEq TyTwo (tm_shift z) (TmInl TyOne TyOne (TmVar 0))).
        { unfold phi, fm_subst0; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
        assert (Hsubu : fm_subst0 TmUnit phi = FmEq TyTwo (tm_shift z) TmFF).
        { unfold phi, fm_subst0, TmFF; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
        rewrite <- Hsubu. eapply ipv_eq_subst_r; [exact Hunit | | ].
        - unfold phi. apply WF_Eq.
          + apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hz]].
          + apply T_Inl; [reflexivity | apply T_Var; [first [simpl; rewrite HwfG'; reflexivity | unfold wf_ctx in *; simpl in *; rewrite HwfG'; reflexivity] | reflexivity]].
        - rewrite Hsub0. exact Heq_inl. }
      assert (Hff_w : muIPV_nd G' (map fm_shift (FmEq TyTwo z TmFF :: Delta)) (fm_shift psi)).
      { apply ND_Weak; [reflexivity | exact Hff]. }
      assert (Hff_w' : muIPV_nd G' (FmEq TyTwo (tm_shift z) TmFF :: Delta') (fm_shift psi)).
      { eapply ND_WeakHyp with (Delta1 := map fm_shift (FmEq TyTwo z TmFF :: Delta)).
        - apply Forall_cons.
          + apply WF_Eq.
            * apply has_type_weaken; [reflexivity | exact Hz].
            * apply T_Inl; [reflexivity | apply T_Unit; exact HwfG'].
          + exact HDelta'.
        - intros chi Hchi. simpl in Hchi. destruct Hchi as [<- | Hchi].
          + left. unfold TmFF; cbn. reflexivity.
          + right. unfold Delta'. right. simpl. right. exact Hchi.
        - exact Hff_w. }
      eapply nd_cut; [exact (muPV_axiom_wf Intuitionistic) | exact Heq_ff | exact Hff_w'].
  - (* Right branch: R *)
    inversion HwfR as [| | | | | | | | ? ? ? Hcl1 Hwf_bodyR]; subst.
    set (G' := TyOne :: G).
    assert (HwfG' : wf_ctx G' = true).
    { exact (wf_fm_wf_ctx G' bodyR Hwf_bodyR). }
    set (Delta' := bodyR :: map fm_shift (R :: Delta)).
    assert (HDelta' : Forall (wf_fm G') Delta').
    { apply Forall_cons; [exact Hwf_bodyR | apply Forall_wf_fm_weaken; [reflexivity | apply Forall_cons; assumption]]. }
    eapply ND_ExistsE.
    + exact Hpsi.
    + apply ND_Hyp; [exact HwfG | apply Forall_cons; assumption | left; reflexivity].
    + assert (Heq_inr : muIPV_nd G' Delta' (FmEq TyTwo (tm_shift z) (TmInr TyOne TyOne (TmVar 0)))).
      { eapply ND_AndE2. apply ND_Hyp; [exact HwfG' | exact HDelta' | unfold Delta'; left; reflexivity]. }
      assert (Hv0 : has_type G' (TmVar 0) TyOne).
      { apply T_Var; [exact HwfG' | reflexivity]. }
      assert (Hunit : muIPV_nd G' Delta' (FmEq TyOne (TmVar 0) TmUnit)).
      { apply ND_Ax; [exact HDelta' | exact (Ax_D1_One Intuitionistic G' (TmVar 0) Hv0)]. }
      assert (Heq_tt : muIPV_nd G' Delta' (FmEq TyTwo (tm_shift z) TmTT)).
      { set (phi := FmEq TyTwo (tm_shift (tm_shift z)) (TmInr TyOne TyOne (TmVar 0))).
        assert (Hsub0 : fm_subst0 (TmVar 0) phi = FmEq TyTwo (tm_shift z) (TmInr TyOne TyOne (TmVar 0))).
        { unfold phi, fm_subst0; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
        assert (Hsubu : fm_subst0 TmUnit phi = FmEq TyTwo (tm_shift z) TmTT).
        { unfold phi, fm_subst0, TmTT; simpl. rewrite !tm_subst_scons_shift. reflexivity. }
        rewrite <- Hsubu. eapply ipv_eq_subst_r; [exact Hunit | | ].
        - unfold phi. apply WF_Eq.
          + apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hz]].
          + apply T_Inr; [reflexivity | apply T_Var; [first [simpl; rewrite HwfG'; reflexivity | unfold wf_ctx in *; simpl in *; rewrite HwfG'; reflexivity] | reflexivity]].
        - rewrite Hsub0. exact Heq_inr. }
      assert (Htt_w : muIPV_nd G' (map fm_shift (FmEq TyTwo z TmTT :: Delta)) (fm_shift psi)).
      { apply ND_Weak; [reflexivity | exact Htt]. }
      assert (Htt_w' : muIPV_nd G' (FmEq TyTwo (tm_shift z) TmTT :: Delta') (fm_shift psi)).
      { eapply ND_WeakHyp with (Delta1 := map fm_shift (FmEq TyTwo z TmTT :: Delta)).
        - apply Forall_cons.
          + apply WF_Eq.
            * apply has_type_weaken; [reflexivity | exact Hz].
            * apply T_Inr; [reflexivity | apply T_Unit; exact HwfG'].
          + exact HDelta'.
        - intros chi Hchi. simpl in Hchi. destruct Hchi as [<- | Hchi].
          + left. unfold TmTT; cbn. reflexivity.
          + right. unfold Delta'. right. simpl. right. exact Hchi.
        - exact Htt_w. }
      eapply nd_cut; [exact (muPV_axiom_wf Intuitionistic) | exact Heq_tt | exact Htt_w'].
Qed.

Definition cond_swap_ff :
  fp_prv __fp_ipv [TyProd TyN1 TyN1]
    (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (TmVar 0)) (TmVar 0)).
Proof.
  unfold fp_prv; simpl.
  apply ipv_to_prv.
  change (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (TmVar 0)) (TmVar 0))
    with (FmEq (TyProd TyN1 TyN1)
            (TmCase (TmInl TyOne TyOne TmUnit) (tm_shift (TmVar 0))
               (TmPair (TmSnd (tm_shift (TmVar 0))) (TmFst (tm_shift (TmVar 0)))))
            (tm_subst0 TmUnit (tm_shift (TmVar 0)))).
  apply ND_Ax; [apply Forall_nil | apply Ax_D3_BetaL; solve_ht].
Qed.

Definition cond_swap_tt :
  fp_prv __fp_ipv [TyN1; TyN1]
    (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT (TmPair (TmVar 0) (TmVar 1))) (TmPair (TmVar 1) (TmVar 0))).
Proof.
  unfold fp_prv; simpl.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1]).
  set (p := TmPair (TmVar 0) (TmVar 1)).
  assert (Hbeta : muIPV_nd G [] (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmSnd p) (TmFst p)))).
  { change (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmSnd p) (TmFst p)))
      with (FmEq (TyProd TyN1 TyN1)
              (TmCase (TmInr TyOne TyOne TmUnit) (tm_shift p)
                 (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))))
              (tm_subst0 TmUnit (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))))).
    apply ND_Ax; [apply Forall_nil | apply Ax_D3_BetaR; solve_ht]. }
  assert (Hsnd : muIPV_nd G [] (FmEq TyN1 (TmSnd p) (TmVar 1))).
  { apply ND_Ax; [apply Forall_nil | eapply Ax_D2_Snd; solve_ht]. }
  assert (Hfst : muIPV_nd G [] (FmEq TyN1 (TmFst p) (TmVar 0))).
  { apply ND_Ax; [apply Forall_nil | eapply Ax_D2_Fst; solve_ht]. }
  assert (Hpair : muIPV_nd G [] (FmEq (TyProd TyN1 TyN1) (TmPair (TmSnd p) (TmFst p)) (TmPair (TmVar 1) (TmVar 0)))).
  { apply ipv_eq_pair; [apply Forall_nil | reflexivity | reflexivity | solve_ht | solve_ht | solve_ht | solve_ht | exact Hsnd | exact Hfst]. }
  eapply ipv_eq_trans; [exact Hbeta | exact Hpair].
Qed.

Definition cond_swap_involutive :
  fp_prv __fp_ipv [TyTwo; TyProd TyN1 TyN1]
    (FmEq (TyProd TyN1 TyN1) (cond_swap (TmVar 0) (cond_swap (TmVar 0) (TmVar 1))) (TmVar 1)).
Proof.
  unfold fp_prv; simpl.
  apply ipv_to_prv.
  set (G := [TyTwo; TyProd TyN1 TyN1]).
  eapply two_cases_nd with (z := TmVar 0); [apply Forall_nil | solve_wf | solve_ht | | ].
  - (* FF branch *)
    set (D := [FmEq TyTwo (TmVar 0) TmFF]).
    assert (HD : Forall (wf_fm G) D) by solve_forall_wf.
    assert (Hz : has_type G (TmVar 0) TyTwo) by solve_ht.
    assert (Hff : has_type G TmFF TyTwo) by solve_ht.
    assert (Heq_flag : muIPV_nd G D (FmEq TyTwo (TmVar 0) TmFF)) by (apply ND_Hyp; [reflexivity | exact HD | unfold D; left; reflexivity]).
    change (FmEq (TyProd TyN1 TyN1) (cond_swap (TmVar 0) (cond_swap (TmVar 0) (TmVar 1))) (TmVar 1))
      with (fm_subst0 (TmVar 0) (FmEq (TyProd TyN1 TyN1) (cond_swap (TmVar 0) (cond_swap (TmVar 0) (TmVar 2))) (TmVar 2))).
    eapply ipv_eq_subst_l; [exact Heq_flag | exact Hz | exact Hff | solve_wf | ].
    change (fm_subst0 TmFF (FmEq (TyProd TyN1 TyN1) (cond_swap (TmVar 0) (cond_swap (TmVar 0) (TmVar 2))) (TmVar 2)))
      with (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (cond_swap TmFF (TmVar 1))) (TmVar 1)).
    assert (H1 : muIPV_nd G D (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (TmVar 1)) (TmVar 1))).
    { change (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (TmVar 1)) (TmVar 1))
        with (FmEq (TyProd TyN1 TyN1)
                (TmCase (TmInl TyOne TyOne TmUnit) (tm_shift (TmVar 1))
                   (TmPair (TmSnd (tm_shift (TmVar 1))) (TmFst (tm_shift (TmVar 1)))))
                (tm_subst0 TmUnit (tm_shift (TmVar 1)))).
      apply ND_Ax; [exact HD | apply Ax_D3_BetaL; solve_ht]. }
    assert (H2 : muIPV_nd G D (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (cond_swap TmFF (TmVar 1))) (cond_swap TmFF (TmVar 1)))).
    { change (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (cond_swap TmFF (TmVar 1))) (cond_swap TmFF (TmVar 1)))
        with (FmEq (TyProd TyN1 TyN1)
                (TmCase (TmInl TyOne TyOne TmUnit) (tm_shift (cond_swap TmFF (TmVar 1)))
                   (TmPair (TmSnd (tm_shift (cond_swap TmFF (TmVar 1)))) (TmFst (tm_shift (cond_swap TmFF (TmVar 1))))))
                (tm_subst0 TmUnit (tm_shift (cond_swap TmFF (TmVar 1))))).
      apply ND_Ax; [exact HD | apply Ax_D3_BetaL; solve_ht]. }
    eapply ipv_eq_trans; [exact H2 | exact H1].
  - (* TT branch *)
    set (D := [FmEq TyTwo (TmVar 0) TmTT]).
    assert (HD : Forall (wf_fm G) D) by solve_forall_wf.
    assert (Hz : has_type G (TmVar 0) TyTwo) by solve_ht.
    assert (Htt : has_type G TmTT TyTwo) by solve_ht.
    assert (Heq_flag : muIPV_nd G D (FmEq TyTwo (TmVar 0) TmTT)) by (apply ND_Hyp; [reflexivity | exact HD | unfold D; left; reflexivity]).
    change (FmEq (TyProd TyN1 TyN1) (cond_swap (TmVar 0) (cond_swap (TmVar 0) (TmVar 1))) (TmVar 1))
      with (fm_subst0 (TmVar 0) (FmEq (TyProd TyN1 TyN1) (cond_swap (TmVar 0) (cond_swap (TmVar 0) (TmVar 2))) (TmVar 2))).
    eapply ipv_eq_subst_l; [exact Heq_flag | exact Hz | exact Htt | solve_wf | ].
    change (fm_subst0 TmTT (FmEq (TyProd TyN1 TyN1) (cond_swap (TmVar 0) (cond_swap (TmVar 0) (TmVar 2))) (TmVar 2)))
      with (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT (cond_swap TmTT (TmVar 1))) (TmVar 1)).
    set (p := TmVar 1).
    set (q := cond_swap TmTT p).
    assert (Hq_beta : muIPV_nd G D (FmEq (TyProd TyN1 TyN1) q (TmPair (TmSnd p) (TmFst p)))).
    { change (FmEq (TyProd TyN1 TyN1) q (TmPair (TmSnd p) (TmFst p)))
        with (FmEq (TyProd TyN1 TyN1)
                (TmCase (TmInr TyOne TyOne TmUnit) (tm_shift p)
                   (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))))
                (tm_subst0 TmUnit (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))))).
      apply ND_Ax; [exact HD | apply Ax_D3_BetaR; solve_ht]. }
    assert (Hqq_beta : muIPV_nd G D (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT q) (TmPair (TmSnd q) (TmFst q)))).
    { change (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT q) (TmPair (TmSnd q) (TmFst q)))
        with (FmEq (TyProd TyN1 TyN1)
                (TmCase (TmInr TyOne TyOne TmUnit) (tm_shift q)
                   (TmPair (TmSnd (tm_shift q)) (TmFst (tm_shift q))))
                (tm_subst0 TmUnit (TmPair (TmSnd (tm_shift q)) (TmFst (tm_shift q))))).
      apply ND_Ax; [exact HD | apply Ax_D3_BetaR; solve_ht]. }
    assert (Hsnd_q : muIPV_nd G D (FmEq TyN1 (TmSnd q) (TmSnd (TmPair (TmSnd p) (TmFst p))))).
    { apply ipv_eq_snd with (sigma := TyN1); [exact HD | reflexivity | solve_ht | solve_ht | exact Hq_beta]. }
    assert (Hsnd_beta : muIPV_nd G D (FmEq TyN1 (TmSnd (TmPair (TmSnd p) (TmFst p))) (TmFst p))).
    { apply ND_Ax; [exact HD | eapply Ax_D2_Snd; solve_ht]. }
    assert (Hsnd_eq : muIPV_nd G D (FmEq TyN1 (TmSnd q) (TmFst p))) by (eapply ipv_eq_trans; [exact Hsnd_q | exact Hsnd_beta]).
    assert (Hfst_q : muIPV_nd G D (FmEq TyN1 (TmFst q) (TmFst (TmPair (TmSnd p) (TmFst p))))).
    { apply ipv_eq_fst with (tau := TyN1); [exact HD | reflexivity | solve_ht | solve_ht | exact Hq_beta]. }
    assert (Hfst_beta : muIPV_nd G D (FmEq TyN1 (TmFst (TmPair (TmSnd p) (TmFst p))) (TmSnd p))).
    { apply ND_Ax; [exact HD | eapply Ax_D2_Fst; solve_ht]. }
    assert (Hfst_eq : muIPV_nd G D (FmEq TyN1 (TmFst q) (TmSnd p))) by (eapply ipv_eq_trans; [exact Hfst_q | exact Hfst_beta]).
    assert (Hpair_eq : muIPV_nd G D (FmEq (TyProd TyN1 TyN1) (TmPair (TmSnd q) (TmFst q)) (TmPair (TmFst p) (TmSnd p)))).
    { apply ipv_eq_pair; [exact HD | reflexivity | reflexivity | solve_ht | solve_ht | solve_ht | solve_ht | exact Hsnd_eq | exact Hfst_eq]. }
    assert (Heta : muIPV_nd G D (FmEq (TyProd TyN1 TyN1) (TmPair (TmFst p) (TmSnd p)) p)).
    { apply nd_eq_sym; [exact (muPV_axiom_wf Intuitionistic) | solve_ht | solve_ht | ].
      apply ND_Ax; [exact HD | apply Ax_D2_Eta; solve_ht]. }
    eapply ipv_eq_trans; [exact Hqq_beta | eapply ipv_eq_trans; [exact Hpair_eq | exact Heta]].
Qed.

Definition cond_swap_fst_sub :
  fp_prv __fp_ipv [TyTwo; TyN1; TyN1]
    (FmSub TyN1 (TyProd TyN1 TyN1) (TmFst (cond_swap (TmVar 0) (TmPair (TmVar 1) (TmVar 2)))) (TmPair (TmVar 1) (TmVar 2))).
Proof.
  unfold fp_prv; simpl.
  apply ipv_to_prv.
  set (G := [TyTwo; TyN1; TyN1]).
  set (p := TmPair (TmVar 1) (TmVar 2)).
  eapply two_cases_nd with (z := TmVar 0); [apply Forall_nil | solve_wf | solve_ht | | ].
  - (* FF branch *)
    set (D := [FmEq TyTwo (TmVar 0) TmFF]).
    assert (HD : Forall (wf_fm G) D) by solve_forall_wf.
    assert (Hz : has_type G (TmVar 0) TyTwo) by solve_ht.
    assert (Hff : has_type G TmFF TyTwo) by solve_ht.
    assert (Heq_flag : muIPV_nd G D (FmEq TyTwo (TmVar 0) TmFF)) by (apply ND_Hyp; [reflexivity | exact HD | unfold D; left; reflexivity]).
    change (FmSub TyN1 (TyProd TyN1 TyN1) (TmFst (cond_swap (TmVar 0) p)) p)
      with (fm_subst0 (TmVar 0) (FmSub TyN1 (TyProd TyN1 TyN1) (TmFst (cond_swap (TmVar 0) (TmPair (TmVar 2) (TmVar 3)))) (TmPair (TmVar 2) (TmVar 3)))).
    eapply ipv_eq_subst_l; [exact Heq_flag | exact Hz | exact Hff | solve_wf | ].
    change (fm_subst0 TmFF (FmSub TyN1 (TyProd TyN1 TyN1) (TmFst (cond_swap (TmVar 0) (TmPair (TmVar 2) (TmVar 3)))) (TmPair (TmVar 2) (TmVar 3))))
      with (FmSub TyN1 (TyProd TyN1 TyN1) (TmFst (cond_swap TmFF p)) p).
    assert (Hbeta : muIPV_nd G D (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF p) p)).
    { change (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF p) p)
        with (FmEq (TyProd TyN1 TyN1)
                (TmCase (TmInl TyOne TyOne TmUnit) (tm_shift p)
                   (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))))
                (tm_subst0 TmUnit (tm_shift p))).
      apply ND_Ax; [exact HD | apply Ax_D3_BetaL; solve_ht]. }
    assert (Hfst1 : muIPV_nd G D (FmEq TyN1 (TmFst (cond_swap TmFF p)) (TmFst p))).
    { apply ipv_eq_fst with (tau := TyN1); [exact HD | reflexivity | solve_ht | solve_ht | exact Hbeta]. }
    assert (Hfst2 : muIPV_nd G D (FmEq TyN1 (TmFst p) (TmVar 1))).
    { apply ND_Ax; [exact HD | eapply Ax_D2_Fst; solve_ht]. }
    assert (Heq_lhs : muIPV_nd G D (FmEq TyN1 (TmFst (cond_swap TmFF p)) (TmVar 1)))
      by (eapply ipv_eq_trans; [exact Hfst1 | exact Hfst2]).
    assert (Hsub_v1 : muIPV_nd G D (FmSub TyN1 (TyProd TyN1 TyN1) (TmVar 1) p)).
    { eapply nd_iff_r.
      - apply ND_Ax; [exact HD | exact (Ax_S2 Intuitionistic G TyN1 TyN1 TyN1 (TmVar 1) (TmVar 1) (TmVar 2) ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht))].
      - apply ND_OrI1; [solve_wf | ].
        apply ND_OrI2; [solve_wf | ].
        apply sub_refl_nd; [reflexivity | exact HD | solve_ht]. }
    change (FmSub TyN1 (TyProd TyN1 TyN1) (TmFst (cond_swap TmFF p)) p)
      with (fm_subst0 (TmFst (cond_swap TmFF p)) (FmSub TyN1 (TyProd TyN1 TyN1) (TmVar 0) (tm_shift p))).
    eapply ipv_eq_subst_l; [exact Heq_lhs | solve_ht | solve_ht | solve_wf | ].
    change (fm_subst0 (TmVar 1) (FmSub TyN1 (TyProd TyN1 TyN1) (TmVar 0) (tm_shift p)))
      with (FmSub TyN1 (TyProd TyN1 TyN1) (TmVar 1) p).
    exact Hsub_v1.
  - (* TT branch *)
    set (D := [FmEq TyTwo (TmVar 0) TmTT]).
    assert (HD : Forall (wf_fm G) D) by solve_forall_wf.
    assert (Hz : has_type G (TmVar 0) TyTwo) by solve_ht.
    assert (Htt : has_type G TmTT TyTwo) by solve_ht.
    assert (Heq_flag : muIPV_nd G D (FmEq TyTwo (TmVar 0) TmTT)) by (apply ND_Hyp; [reflexivity | exact HD | unfold D; left; reflexivity]).
    change (FmSub TyN1 (TyProd TyN1 TyN1) (TmFst (cond_swap (TmVar 0) p)) p)
      with (fm_subst0 (TmVar 0) (FmSub TyN1 (TyProd TyN1 TyN1) (TmFst (cond_swap (TmVar 0) (TmPair (TmVar 2) (TmVar 3)))) (TmPair (TmVar 2) (TmVar 3)))).
    eapply ipv_eq_subst_l; [exact Heq_flag | exact Hz | exact Htt | solve_wf | ].
    change (fm_subst0 TmTT (FmSub TyN1 (TyProd TyN1 TyN1) (TmFst (cond_swap (TmVar 0) (TmPair (TmVar 2) (TmVar 3)))) (TmPair (TmVar 2) (TmVar 3))))
      with (FmSub TyN1 (TyProd TyN1 TyN1) (TmFst (cond_swap TmTT p)) p).
    assert (Hbeta : muIPV_nd G D (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmSnd p) (TmFst p)))).
    { change (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmSnd p) (TmFst p)))
        with (FmEq (TyProd TyN1 TyN1)
                (TmCase (TmInr TyOne TyOne TmUnit) (tm_shift p)
                   (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))))
                (tm_subst0 TmUnit (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))))).
      apply ND_Ax; [exact HD | apply Ax_D3_BetaR; solve_ht]. }
    assert (Hfst1 : muIPV_nd G D (FmEq TyN1 (TmFst (cond_swap TmTT p)) (TmFst (TmPair (TmSnd p) (TmFst p))))).
    { apply ipv_eq_fst with (tau := TyN1); [exact HD | reflexivity | solve_ht | solve_ht | exact Hbeta]. }
    assert (Hfst2 : muIPV_nd G D (FmEq TyN1 (TmFst (TmPair (TmSnd p) (TmFst p))) (TmSnd p))).
    { apply ND_Ax; [exact HD | eapply Ax_D2_Fst; solve_ht]. }
    assert (Hsnd : muIPV_nd G D (FmEq TyN1 (TmSnd p) (TmVar 2))).
    { apply ND_Ax; [exact HD | eapply Ax_D2_Snd; solve_ht]. }
    assert (Heq_lhs : muIPV_nd G D (FmEq TyN1 (TmFst (cond_swap TmTT p)) (TmVar 2)))
      by (eapply ipv_eq_trans; [exact Hfst1 | eapply ipv_eq_trans; [exact Hfst2 | exact Hsnd]]).
    assert (Hsub_v2 : muIPV_nd G D (FmSub TyN1 (TyProd TyN1 TyN1) (TmVar 2) p)).
    { eapply nd_iff_r.
      - apply ND_Ax; [exact HD | exact (Ax_S2 Intuitionistic G TyN1 TyN1 TyN1 (TmVar 2) (TmVar 1) (TmVar 2) ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht))].
      - apply ND_OrI2; [solve_wf | ].
        apply sub_refl_nd; [reflexivity | exact HD | solve_ht]. }
    change (FmSub TyN1 (TyProd TyN1 TyN1) (TmFst (cond_swap TmTT p)) p)
      with (fm_subst0 (TmFst (cond_swap TmTT p)) (FmSub TyN1 (TyProd TyN1 TyN1) (TmVar 0) (tm_shift p))).
    eapply ipv_eq_subst_l; [exact Heq_lhs | solve_ht | solve_ht | solve_wf | ].
    change (fm_subst0 (TmVar 2) (FmSub TyN1 (TyProd TyN1 TyN1) (TmVar 0) (tm_shift p)))
      with (FmSub TyN1 (TyProd TyN1 TyN1) (TmVar 2) p).
    exact Hsub_v2.
Qed.

Definition cond_swap_norm_eq :
  fp_prv __fp_ipv [TyTwo; TyN1; TyN1]
    (FmEq TyN1 (TmNorm (cond_swap (TmVar 0) (TmPair (TmVar 1) (TmVar 2)))) (TmNorm (TmPair (TmVar 1) (TmVar 2)))).
Proof.
  unfold fp_prv; simpl.
  apply ipv_to_prv.
  set (G := [TyTwo; TyN1; TyN1]).
  set (p := TmPair (TmVar 1) (TmVar 2)).
  eapply two_cases_nd with (z := TmVar 0); [apply Forall_nil | solve_wf | solve_ht | | ].
  - (* FF branch *)
    set (D := [FmEq TyTwo (TmVar 0) TmFF]).
    assert (HD : Forall (wf_fm G) D) by solve_forall_wf.
    assert (Hz : has_type G (TmVar 0) TyTwo) by solve_ht.
    assert (Hff : has_type G TmFF TyTwo) by solve_ht.
    assert (Heq_flag : muIPV_nd G D (FmEq TyTwo (TmVar 0) TmFF)) by (apply ND_Hyp; [reflexivity | exact HD | unfold D; left; reflexivity]).
    change (FmEq TyN1 (TmNorm (cond_swap (TmVar 0) p)) (TmNorm p))
      with (fm_subst0 (TmVar 0) (FmEq TyN1 (TmNorm (cond_swap (TmVar 0) (TmPair (TmVar 2) (TmVar 3)))) (TmNorm (TmPair (TmVar 2) (TmVar 3))))).
    eapply ipv_eq_subst_l; [exact Heq_flag | exact Hz | exact Hff | solve_wf | ].
    change (fm_subst0 TmFF (FmEq TyN1 (TmNorm (cond_swap (TmVar 0) (TmPair (TmVar 2) (TmVar 3)))) (TmNorm (TmPair (TmVar 2) (TmVar 3)))))
      with (FmEq TyN1 (TmNorm (cond_swap TmFF p)) (TmNorm p)).
    assert (Hbeta : muIPV_nd G D (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF p) p)).
    { change (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF p) p)
        with (FmEq (TyProd TyN1 TyN1)
                (TmCase (TmInl TyOne TyOne TmUnit) (tm_shift p)
                   (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))))
                (tm_subst0 TmUnit (tm_shift p))).
      apply ND_Ax; [exact HD | apply Ax_D3_BetaL; solve_ht]. }
    apply ipv_eq_norm with (sigma := TyProd TyN1 TyN1); [exact HD | reflexivity | solve_ht | solve_ht | exact Hbeta].
  - (* TT branch *)
    set (D := [FmEq TyTwo (TmVar 0) TmTT]).
    assert (HD : Forall (wf_fm G) D) by solve_forall_wf.
    assert (Hz : has_type G (TmVar 0) TyTwo) by solve_ht.
    assert (Htt : has_type G TmTT TyTwo) by solve_ht.
    assert (Heq_flag : muIPV_nd G D (FmEq TyTwo (TmVar 0) TmTT)) by (apply ND_Hyp; [reflexivity | exact HD | unfold D; left; reflexivity]).
    change (FmEq TyN1 (TmNorm (cond_swap (TmVar 0) p)) (TmNorm p))
      with (fm_subst0 (TmVar 0) (FmEq TyN1 (TmNorm (cond_swap (TmVar 0) (TmPair (TmVar 2) (TmVar 3)))) (TmNorm (TmPair (TmVar 2) (TmVar 3))))).
    eapply ipv_eq_subst_l; [exact Heq_flag | exact Hz | exact Htt | solve_wf | ].
    change (fm_subst0 TmTT (FmEq TyN1 (TmNorm (cond_swap (TmVar 0) (TmPair (TmVar 2) (TmVar 3)))) (TmNorm (TmPair (TmVar 2) (TmVar 3)))))
      with (FmEq TyN1 (TmNorm (cond_swap TmTT p)) (TmNorm p)).
    assert (Hbeta : muIPV_nd G D (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmSnd p) (TmFst p)))).
    { change (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmSnd p) (TmFst p)))
        with (FmEq (TyProd TyN1 TyN1)
                (TmCase (TmInr TyOne TyOne TmUnit) (tm_shift p)
                   (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))))
                (tm_subst0 TmUnit (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))))).
      apply ND_Ax; [exact HD | apply Ax_D3_BetaR; solve_ht]. }
    assert (Hsnd : muIPV_nd G D (FmEq TyN1 (TmSnd p) (TmVar 2)))
      by (apply ND_Ax; [exact HD | eapply Ax_D2_Snd; solve_ht]).
    assert (Hfst : muIPV_nd G D (FmEq TyN1 (TmFst p) (TmVar 1)))
      by (apply ND_Ax; [exact HD | eapply Ax_D2_Fst; solve_ht]).
    assert (Hpair : muIPV_nd G D (FmEq (TyProd TyN1 TyN1) (TmPair (TmSnd p) (TmFst p)) (TmPair (TmVar 2) (TmVar 1)))).
    { apply ipv_eq_pair; [exact HD | reflexivity | reflexivity | solve_ht | solve_ht | solve_ht | solve_ht | exact Hsnd | exact Hfst]. }
    assert (Hswap : muIPV_nd G D (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmVar 2) (TmVar 1))))
      by (eapply ipv_eq_trans; [exact Hbeta | exact Hpair]).
    assert (Hnorm1 : muIPV_nd G D (FmEq TyN1 (TmNorm (cond_swap TmTT p)) (TmNorm (TmPair (TmVar 2) (TmVar 1))))).
    { apply ipv_eq_norm with (sigma := TyProd TyN1 TyN1); [exact HD | reflexivity | solve_ht | solve_ht | exact Hswap]. }
    assert (Hnorm2 : muIPV_nd G D (FmEq TyN1 (TmNorm (TmPair (TmVar 2) (TmVar 1))) (TmSucc (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 1)))))).
    { apply ND_Ax; [exact HD | eapply Ax_N2_Pair; solve_ht]. }
    assert (Hnorm_p : muIPV_nd G D (FmEq TyN1 (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 2)))) (TmNorm p))).
    { apply nd_eq_sym; [exact (muPV_axiom_wf Intuitionistic) | solve_ht | solve_ht | ].
      apply ND_Ax; [exact HD | eapply Ax_N2_Pair; solve_ht]. }
    assert (Hadd_comm : muIPV_nd G D (FmEq TyN1 (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 1))) (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 2))))).
    { assert (H0 : muIPV_nd [TyN1; TyN1] [] (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))).
      { apply prv_to_ipv; [apply Forall_nil | exact add_comm_prv]. }
      assert (H1 : muIPV_nd [] [] (FmForall TyN1 (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))))).
      { apply ND_ForallI; [reflexivity | reflexivity | apply Forall_nil | ].
        apply ND_ForallI; [reflexivity | reflexivity | apply Forall_nil | exact H0]. }
      assert (H2 : muIPV_nd [TyN1] [] (FmForall TyN1 (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))))).
      { change (FmForall TyN1 (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))))
          with (fm_shift (FmForall TyN1 (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))))).
        change (@nil fm) with (map fm_shift (@nil fm)).
        apply ND_Weak; [reflexivity | exact H1]. }
      assert (H3 : muIPV_nd [TyN1; TyN1] [] (FmForall TyN1 (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))))).
      { change (FmForall TyN1 (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))))
          with (fm_shift (FmForall TyN1 (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))))).
        change (@nil fm) with (map fm_shift (@nil fm)).
        apply ND_Weak; [reflexivity | exact H2]. }
      assert (H4 : muIPV_nd G [] (FmForall TyN1 (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))))).
      { change (FmForall TyN1 (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))))
          with (fm_shift (FmForall TyN1 (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))))).
        change (@nil fm) with (map fm_shift (@nil fm)).
        apply ND_Weak; [reflexivity | exact H3]. }
      assert (H5 : muIPV_nd G D (FmForall TyN1 (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))))).
      { apply nd_from_nil; [exact (muPV_axiom_wf Intuitionistic) | exact HD | exact H4]. }
      assert (H6 : muIPV_nd G D (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmNorm (TmVar 2))) (TmAdd (TmNorm (TmVar 2)) (TmVar 0))))).
      { change (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmNorm (TmVar 2))) (TmAdd (TmNorm (TmVar 2)) (TmVar 0))))
          with (fm_subst0 (TmNorm (TmVar 1)) (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0))))).
        eapply ND_ForallE; [solve_ht | exact H5]. }
      change (FmEq TyN1 (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 1))) (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 2))))
        with (fm_subst0 (TmNorm (TmVar 2)) (FmEq TyN1 (TmAdd (TmVar 0) (TmNorm (TmVar 2))) (TmAdd (TmNorm (TmVar 2)) (TmVar 0)))).
      eapply ND_ForallE; [solve_ht | exact H6]. }
    assert (Hsucc_comm : muIPV_nd G D (FmEq TyN1 (TmSucc (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 1)))) (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 2)))))).
    { set (phi := FmEq TyN1 (TmSucc (tm_shift (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 1))))) (TmSucc (TmVar 0))).
      assert (Hsub_r : fm_subst0 (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 2))) phi
                       = FmEq TyN1 (TmSucc (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 1)))) (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 2))))).
      { unfold phi, fm_subst0, TmSucc; cbn. rewrite !tm_subst_scons_shift. reflexivity. }
      assert (Hsub_l : fm_subst0 (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 1))) phi
                       = FmEq TyN1 (TmSucc (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 1)))) (TmSucc (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 1))))).
      { unfold phi, fm_subst0, TmSucc; cbn. rewrite !tm_subst_scons_shift. reflexivity. }
      rewrite <- Hsub_r. eapply ipv_eq_subst_r; [exact Hadd_comm | | ].
      - unfold phi. solve_wf.
      - rewrite Hsub_l. apply ND_EqI; [exact HD | solve_ht]. }
    eapply ipv_eq_trans; [exact Hnorm1 | eapply ipv_eq_trans; [exact Hnorm2 | eapply ipv_eq_trans; [exact Hsucc_comm | exact Hnorm_p]]].
Qed.
