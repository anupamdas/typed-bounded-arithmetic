From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition spine_step : tm :=
  TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))).

Definition spine_len (t : tm) : tm :=
  TmIter FPureTree TyN1 t spine_step (TmNorm t).

Lemma spine_len_subst : forall s t,
  tm_subst s (spine_len t) = spine_len (tm_subst s t).
Proof. reflexivity. Qed.

Definition iter_b (r b : tm) : tm :=
  TmIter FPureTree TyN1 r spine_step b.

Ltac ty_tac :=
  simpl;
  repeat (
    reflexivity
    || match goal with
       | |- has_type _ (TmMap _ _ _) _ =>
         eapply T_Map with (alphas := [TyPureTree]) (betas := [TyN1])
       | |- wf_fm _ (FmBExistsPrec _ _ _) => unfold FmBExistsPrec
       | |- wf_fm _ (FmBForallSub _ _ _ _) => unfold FmBForallSub
       | |- wf_fm _ (FmBExistsSub _ _ _ _) => unfold FmBExistsSub
       | |- wf_fm _ (FmPrec _ _) => unfold FmPrec
       | |- wf_fm _ _ => econstructor
       | |- has_type _ _ _ => econstructor
       | |- has_type_branches _ _ _ _ => econstructor
       | |- Forall _ _ => constructor
       | |- is_Delta0 _ => constructor
       end).

Lemma weaken_closed_list : forall m Ax G phi,
  Forall (fun rho => is_closed rho = true) G ->
  fm_shift phi = phi ->
  nd_prv m Ax [] [] phi ->
  nd_prv m Ax G [] phi.
Proof.
  intros m Ax G phi Hclosed Hshift Hprv.
  revert Hclosed.
  induction G as [| rho G IH]; intro Hclosed.
  - exact Hprv.
  - inversion Hclosed as [| ? ? Hr HG]; subst.
    specialize (IH HG).
    pose proof (ND_Weak m Ax G [] rho phi Hr IH) as Hw.
    simpl in Hw. rewrite Hshift in Hw. exact Hw.
Qed.

Lemma nd_from_nil_d : forall m Ax G Delta phi,
  Forall (wf_fm G) Delta ->
  nd_prv m Ax G [] phi ->
  nd_prv m Ax G Delta phi.
Proof.
  intros m Ax G Delta phi Hwf Hp.
  eapply ND_WeakHyp; [exact Hwf | intros ? Hin; destruct Hin | exact Hp].
Qed.

Lemma spine_step_ren : forall r, tm_ren r spine_step = spine_step.
Proof. reflexivity. Qed.

Lemma spine_step_subst : forall s, tm_subst s spine_step = spine_step.
Proof. reflexivity. Qed.

Lemma iter_b_ren : forall r a b, tm_ren r (iter_b a b) = iter_b (tm_ren r a) (tm_ren r b).
Proof. reflexivity. Qed.

Lemma iter_b_subst : forall s a b, tm_subst s (iter_b a b) = iter_b (tm_subst s a) (tm_subst s b).
Proof. reflexivity. Qed.

Lemma spine_len_ren : forall r t, tm_ren r (spine_len t) = spine_len (tm_ren r t).
Proof. reflexivity. Qed.

Ltac norm_spine :=
  cbn;
  repeat (rewrite ?spine_len_subst, ?spine_len_ren, ?iter_b_subst, ?iter_b_ren,
                  ?spine_step_subst, ?spine_step_ren in |- *).

(* Basic N1 arithmetic and equality helpers *)
Lemma n1_eq_sym_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1)) (FmEq TyN1 (TmVar 1) (TmVar 0))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [ty_tac |].
  eapply ND_EqE with (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyN1 (TmVar 0) (TmVar 1)).
  - ty_tac.
  - apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity].
  - apply ND_EqI; ty_tac.
Qed.

Lemma eq_cong_succ_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1))
           (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [ty_tac |].
  eapply ND_EqE with (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0))).
  - ty_tac.
  - apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity].
  - apply ND_EqI; ty_tac.
Qed.

Lemma eq_cong_norm_prv : forall sig,
  is_closed sig = true ->
  muIPV_prv [sig; sig]
    (FmImp (FmEq sig (TmVar 0) (TmVar 1))
           (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
Proof.
  intros sig Hc.
  apply ipv_to_prv.
  apply ND_ImpI; [ty_tac |].
  eapply ND_EqE with (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 0))).
  - ty_tac.
  - apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity].
  - apply ND_EqI; ty_tac.
Qed.

Lemma close1_nd : forall A phi,
  is_closed A = true ->
  muIPV_prv [A] phi ->
  muIPV_nd [] [] (FmForall A phi).
Proof.
  intros A phi Hc Hp.
  apply ND_ForallI; [exact Hc | reflexivity | constructor |].
  apply prv_to_ipv; [constructor | exact Hp].
Qed.

Lemma close2_nd : forall A B phi,
  is_closed A = true -> is_closed B = true ->
  muIPV_prv [B; A] phi ->
  muIPV_nd [] [] (FmForall A (FmForall B phi)).
Proof.
  intros A B phi Ha Hb Hp.
  apply ND_ForallI; [exact Ha | reflexivity | constructor |].
  apply ND_ForallI; [exact Hb | reflexivity | constructor |].
  apply prv_to_ipv; [constructor | exact Hp].
Qed.

Lemma close3_nd : forall A B C phi,
  is_closed A = true -> is_closed B = true -> is_closed C = true ->
  muIPV_prv [C; B; A] phi ->
  muIPV_nd [] [] (FmForall A (FmForall B (FmForall C phi))).
Proof.
  intros A B C phi Ha Hb Hc Hp.
  apply ND_ForallI; [exact Ha | reflexivity | constructor |].
  apply ND_ForallI; [exact Hb | reflexivity | constructor |].
  apply ND_ForallI; [exact Hc | reflexivity | constructor |].
  apply prv_to_ipv; [constructor | exact Hp].
Qed.

Lemma zero_le_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)).
Proof.
  apply ipv_to_prv.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl le_add_l_prv) as Hle.
  eapply weaken_closed_list in Hle; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmVar 0) in Hle; [| ty_tac].
  eapply ND_ForallE with (t := TmZeroN1) in Hle; [| ty_tac].
  cbn in Hle.
  pose proof (close1_nd TyN1 _ eq_refl add_zero_r_prv) as Hz.
  eapply weaken_closed_list in Hz; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmVar 0) in Hz; [| ty_tac].
  cbn in Hz.
  eapply ND_EqE with (s := TmAdd (TmVar 0) TmZeroN1) (t := TmVar 0)
    (phi := FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)).
  - ty_tac.
  - exact Hz.
  - exact Hle.
Qed.

Lemma succ_le_mono_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [ty_tac |].
  pose proof (close3_nd TyN1 TyN1 TyN1 _ eq_refl eq_refl eq_refl add_le_mono_l_prv) as Hmono.
  eapply weaken_closed_list in Hmono; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmSucc TmZeroN1) in Hmono; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 0) in Hmono; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 1) in Hmono; [| ty_tac].
  cbn in Hmono.
  apply nd_from_nil_d in Hmono; [| ty_tac].
  assert (Hsub : muIPV_nd [TyN1; TyN1] [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]
                   (FmSub TyN1 TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0))
                                    (TmAdd (TmSucc TmZeroN1) (TmVar 1)))).
  { eapply ND_ImpE; [exact Hmono |].
    apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]. }
  assert (Hone : forall x_idx, x_idx = 0 \/ x_idx = 1 ->
    muIPV_nd [TyN1; TyN1] [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]
      (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar x_idx)) (TmSucc (TmVar x_idx)))).
  { intros x_idx _.
    pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_comm_prv) as Hc.
    eapply weaken_closed_list in Hc; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := TmSucc TmZeroN1) in Hc; [| ty_tac].
    eapply ND_ForallE with (t := TmVar x_idx) in Hc; [| ty_tac].
    cbn in Hc. apply nd_from_nil_d in Hc; [| ty_tac].
    pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_succ_r_prv) as Hs.
    eapply weaken_closed_list in Hs; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := TmVar x_idx) in Hs; [| ty_tac].
    eapply ND_ForallE with (t := TmZeroN1) in Hs; [| ty_tac].
    cbn in Hs. apply nd_from_nil_d in Hs; [| ty_tac].
    pose proof (close1_nd TyN1 _ eq_refl add_zero_r_prv) as Hz.
    eapply weaken_closed_list in Hz; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := TmVar x_idx) in Hz; [| ty_tac].
    cbn in Hz. apply nd_from_nil_d in Hz; [| ty_tac].
    pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl eq_cong_succ_prv) as Hcg.
    eapply weaken_closed_list in Hcg; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := TmAdd (TmVar x_idx) TmZeroN1) in Hcg; [| ty_tac].
    eapply ND_ForallE with (t := TmVar x_idx) in Hcg; [| ty_tac].
    cbn in Hcg. apply nd_from_nil_d in Hcg; [| ty_tac].
    eapply ipv_eq_trans; [exact Hc |].
    eapply ipv_eq_trans; [exact Hs |].
    eapply ND_ImpE; [exact Hcg | exact Hz]. }
  pose proof (Hone 0 (or_introl eq_refl)) as He0.
  pose proof (Hone 1 (or_intror eq_refl)) as He1.
  eapply ND_EqE with (s := TmAdd (TmSucc TmZeroN1) (TmVar 1)) (t := TmSucc (TmVar 1))
    (phi := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0)).
  - ty_tac.
  - exact He1.
  - eapply ND_EqE with (s := TmAdd (TmSucc TmZeroN1) (TmVar 0)) (t := TmSucc (TmVar 0))
      (phi := FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmSucc TmZeroN1) (TmVar 2))).
    + ty_tac.
    + exact He0.
    + exact Hsub.
Qed.

Lemma succ6_le_mono_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1
             (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmVar 0)))))))
             (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmVar 1))))))))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [ty_tac |].
  assert (H0 : muIPV_nd [TyN1; TyN1] [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]
    (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))).
  { apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]. }
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl succ_le_mono_prv) as Hm1.
  eapply weaken_closed_list in Hm1; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmVar 0) in Hm1; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 1) in Hm1; [| ty_tac].
  cbn in Hm1. apply nd_from_nil_d in Hm1; [| ty_tac].
  assert (H1 := ND_ImpE _ _ _ _ _ _ Hm1 H0).
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl succ_le_mono_prv) as Hm2.
  eapply weaken_closed_list in Hm2; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmSucc (TmVar 0)) in Hm2; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc (TmVar 1)) in Hm2; [| ty_tac].
  cbn in Hm2. apply nd_from_nil_d in Hm2; [| ty_tac].
  assert (H2 := ND_ImpE _ _ _ _ _ _ Hm2 H1).
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl succ_le_mono_prv) as Hm3.
  eapply weaken_closed_list in Hm3; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmVar 0))) in Hm3; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmVar 1))) in Hm3; [| ty_tac].
  cbn in Hm3. apply nd_from_nil_d in Hm3; [| ty_tac].
  assert (H3 := ND_ImpE _ _ _ _ _ _ Hm3 H2).
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl succ_le_mono_prv) as Hm4.
  eapply weaken_closed_list in Hm4; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc (TmVar 0)))) in Hm4; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc (TmVar 1)))) in Hm4; [| ty_tac].
  cbn in Hm4. apply nd_from_nil_d in Hm4; [| ty_tac].
  assert (H4 := ND_ImpE _ _ _ _ _ _ Hm4 H3).
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl succ_le_mono_prv) as Hm5.
  eapply weaken_closed_list in Hm5; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc (TmSucc (TmVar 0))))) in Hm5; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc (TmSucc (TmVar 1))))) in Hm5; [| ty_tac].
  cbn in Hm5. apply nd_from_nil_d in Hm5; [| ty_tac].
  assert (H5 := ND_ImpE _ _ _ _ _ _ Hm5 H4).
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl succ_le_mono_prv) as Hm6.
  eapply weaken_closed_list in Hm6; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmVar 0)))))) in Hm6; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmVar 1)))))) in Hm6; [| ty_tac].
  cbn in Hm6. apply nd_from_nil_d in Hm6; [| ty_tac].
  exact (ND_ImpE _ _ _ _ _ _ Hm6 H5).
Qed.

Lemma le_succ_self_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0))).
Proof.
  apply ipv_to_prv.
  assert (Hrefl : muIPV_nd [TyN1] [] (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0))).
  { apply sub_refl_nd; ty_tac. }
  assert (Hinr : muIPV_nd [TyN1] [] (FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (TmInr TyOne TyN1 (TmVar 0)))).
  { eapply nd_iff_r.
    - apply ND_Ax; [ty_tac | apply Ax_S3_R; ty_tac].
    - apply ND_OrI2; [ty_tac | exact Hrefl]. }
  eapply nd_iff_r.
  - apply ND_Ax; [ty_tac | apply Ax_S4 with (F := FN1); ty_tac].
  - apply ND_OrI2; [ty_tac | exact Hinr].
Qed.

Lemma n1_le_norm_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0)))).
  - ty_tac.
  - repeat constructor.
  - cbn.
    pose proof (close1_nd TyN1 _ eq_refl zero_le_prv) as Hz.
    eapply ND_ForallE with (t := TmNorm TmZeroN1) in Hz; [| ty_tac].
    cbn in Hz. exact Hz.
  - cbn.
    pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl succ_le_mono_prv) as Hmono.
    eapply weaken_closed_list in Hmono; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := TmVar 0) in Hmono; [| ty_tac].
    eapply ND_ForallE with (t := TmNorm (TmVar 0)) in Hmono; [| ty_tac].
    cbn in Hmono. apply nd_from_nil_d in Hmono; [| ty_tac].
    assert (H1 : muIPV_nd [TyN1] [FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))]
                   (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmNorm (TmVar 0))))).
    { eapply ND_ImpE; [exact Hmono | apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]]. }
    pose proof (close1_nd TyN1 _ eq_refl le_succ_self_prv) as Hs1.
    eapply weaken_closed_list in Hs1; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := TmNorm (TmVar 0)) in Hs1; [| ty_tac].
    cbn in Hs1. apply nd_from_nil_d in Hs1; [| ty_tac].
    pose proof (close1_nd TyN1 _ eq_refl le_succ_self_prv) as Hs2.
    eapply weaken_closed_list in Hs2; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := TmSucc (TmNorm (TmVar 0))) in Hs2; [| ty_tac].
    cbn in Hs2. apply nd_from_nil_d in Hs2; [| ty_tac].
    assert (Ht1 : muIPV_nd [TyN1] [FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))]
                    (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmSucc (TmNorm (TmVar 0)))))).
    { eapply ND_ImpE.
      - apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac].
      - apply ND_AndI; [exact H1 |].
        eapply ND_ImpE.
        + apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac].
        + apply ND_AndI; [exact Hs1 | exact Hs2]. }
    assert (Hns : muIPV_nd [TyN1] [FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))]
                    (FmEq TyN1 (TmSucc (TmSucc (TmNorm (TmVar 0)))) (TmNorm (TmSucc (TmVar 0))))).
    { pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
      eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
      eapply ND_ForallE with (t := TmNorm (TmSucc (TmVar 0))) in Hsym; [| ty_tac].
      eapply ND_ForallE with (t := TmSucc (TmSucc (TmNorm (TmVar 0)))) in Hsym; [| ty_tac].
      cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
      eapply ND_ImpE; [exact Hsym |].
      apply norm_Succ_eq_nd; ty_tac. }
    eapply ND_EqE with (s := TmSucc (TmSucc (TmNorm (TmVar 0)))) (t := TmNorm (TmSucc (TmVar 0)))
      (phi := FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0)).
    + ty_tac.
    + exact Hns.
    + exact Ht1.
Qed.

Lemma norm_zero_prv :
  muIPV_prv [] (FmEq TyN1 (TmNorm TmZeroN1) (TmSucc (TmSucc (TmSucc TmZeroN1)))).
Proof.
  apply ipv_to_prv.
  assert (H1 : muIPV_nd [] [] (FmEq TyN1 (TmNorm TmZeroN1) (TmSucc (TmNorm (TmInl TyOne TyN1 TmUnit))))).
  { apply ND_Ax; [ty_tac | apply Ax_N2_In; ty_tac]. }
  assert (H2 : muIPV_nd [] [] (FmEq TyN1 (TmNorm (TmInl TyOne TyN1 TmUnit)) (TmSucc (TmNorm TmUnit)))).
  { apply ND_Ax; [ty_tac | apply Ax_N2_Inl; ty_tac]. }
  assert (H3 : muIPV_nd [] [] (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1))).
  { apply ND_Ax; [ty_tac | apply Ax_N2_Unit; ty_tac]. }
  eapply ipv_eq_trans; [exact H1 |].
  eapply ND_EqE with (s := TmNorm (TmInl TyOne TyN1 TmUnit)) (t := TmSucc (TmSucc TmZeroN1))
    (phi := FmEq TyN1 (TmSucc (TmNorm (TmInl TyOne TyN1 TmUnit))) (TmSucc (TmVar 0))).
  - ty_tac.
  - eapply ipv_eq_trans; [exact H2 |].
    eapply ND_EqE with (s := TmNorm TmUnit) (t := TmSucc TmZeroN1)
      (phi := FmEq TyN1 (TmSucc (TmNorm TmUnit)) (TmSucc (TmVar 0))).
    + ty_tac.
    + exact H3.
    + apply ND_EqI; ty_tac.
  - apply ND_EqI; ty_tac.
Qed.

Lemma norm_leaf_prv :
  muIPV_prv [] (FmEq TyN1 (TmNorm TmLeaf) (TmSucc (TmSucc (TmSucc TmZeroN1)))).
Proof.
  apply ipv_to_prv.
  assert (H1 : muIPV_nd [] [] (FmEq TyN1 (TmNorm TmLeaf) (TmSucc (TmNorm (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit))))).
  { apply ND_Ax; [ty_tac | apply Ax_N2_In; ty_tac]. }
  assert (H2 : muIPV_nd [] [] (FmEq TyN1 (TmNorm (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit)) (TmSucc (TmNorm TmUnit)))).
  { apply ND_Ax; [ty_tac | apply Ax_N2_Inl; ty_tac]. }
  assert (H3 : muIPV_nd [] [] (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1))).
  { apply ND_Ax; [ty_tac | apply Ax_N2_Unit; ty_tac]. }
  eapply ipv_eq_trans; [exact H1 |].
  eapply ND_EqE with (s := TmNorm (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit)) (t := TmSucc (TmSucc TmZeroN1))
    (phi := FmEq TyN1 (TmSucc (TmNorm (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit))) (TmSucc (TmVar 0))).
  - ty_tac.
  - eapply ipv_eq_trans; [exact H2 |].
    eapply ND_EqE with (s := TmNorm TmUnit) (t := TmSucc TmZeroN1)
      (phi := FmEq TyN1 (TmSucc (TmNorm TmUnit)) (TmSucc (TmVar 0))).
    + ty_tac.
    + exact H3.
    + apply ND_EqI; ty_tac.
  - apply ND_EqI; ty_tac.
Qed.

Lemma norm_leaf_eq_zero_prv :
  muIPV_prv [] (FmEq TyN1 (TmNorm TmLeaf) (TmNorm TmZeroN1)).
Proof.
  apply ipv_to_prv.
  eapply ipv_eq_trans.
  - apply prv_to_ipv; [ty_tac | exact norm_leaf_prv].
  - pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
    eapply ND_ForallE with (t := TmNorm TmZeroN1) in Hsym; [| ty_tac].
    eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc TmZeroN1))) in Hsym; [| ty_tac].
    cbn in Hsym.
    eapply ND_ImpE; [exact Hsym |].
    apply prv_to_ipv; [ty_tac | exact norm_zero_prv].
Qed.

Lemma norm_node_prv :
  muIPV_prv [TyPureTree; TyPureTree]
    (FmEq TyN1 (TmNorm (TmNode (TmVar 0) (TmVar 1)))
               (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))))).
Proof.
  apply ipv_to_prv.
  assert (H1 : muIPV_nd [TyPureTree; TyPureTree] []
    (FmEq TyN1 (TmNorm (TmNode (TmVar 0) (TmVar 1)))
               (TmSucc (TmNorm (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))))))).
  { apply ND_Ax; [ty_tac | apply Ax_N2_In; ty_tac]. }
  assert (H2 : muIPV_nd [TyPureTree; TyPureTree] []
    (FmEq TyN1 (TmNorm (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))))
               (TmSucc (TmNorm (TmPair (TmVar 0) (TmVar 1)))))).
  { apply ND_Ax; [ty_tac | apply Ax_N2_Inr; ty_tac]. }
  assert (H3 : muIPV_nd [TyPureTree; TyPureTree] []
    (FmEq TyN1 (TmNorm (TmPair (TmVar 0) (TmVar 1)))
               (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))).
  { apply ND_Ax; [ty_tac | apply Ax_N2_Pair; ty_tac]. }
  eapply ipv_eq_trans; [exact H1 |].
  eapply ND_EqE with (s := TmNorm (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))))
    (t := TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))
    (phi := FmEq TyN1 (TmSucc (TmNorm (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 1) (TmVar 2))))) (TmSucc (TmVar 0))).
  - ty_tac.
  - eapply ipv_eq_trans; [exact H2 |].
    eapply ND_EqE with (s := TmNorm (TmPair (TmVar 0) (TmVar 1)))
      (t := TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))
      (phi := FmEq TyN1 (TmSucc (TmNorm (TmPair (TmVar 1) (TmVar 2)))) (TmSucc (TmVar 0))).
    + ty_tac.
    + exact H3.
    + apply ND_EqI; ty_tac.
  - apply ND_EqI; ty_tac.
Qed.

Lemma cand_leaf_eq_prv :
  muIPV_prv [TyN1]
    (FmEq TyN1
      (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) spine_step (TmVar 0))
      TmZeroN1).
Proof.
  apply ipv_to_prv.
  unfold iter_step_cand. cbn.
  set (br := TmIter FPureTree TyN1 (TmVar 0) spine_step (TmVar 1)).
  assert (HsumL : muIPV_nd [TyN1] []
    (FmEq (TySum TyOne (TyProd TyN1 TyN1))
      (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [br])
      (TmInl TyOne (TyProd TyN1 TyN1) (TmMap TyOne TmUnit [br])))).
  { apply ND_Ax; [ty_tac |].
    change (TySum TyOne (TyProd TyN1 TyN1)) with (ty_inst [TyN1] FPureTree).
    change (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit)
      with (TmInl (ty_inst [TyPureTree] TyOne) (ty_inst [TyPureTree] (TyProd (TyVar 0) (TyVar 0))) TmUnit).
    eapply Ax_D5_SumL with (alphas := [TyPureTree]) (betas := [TyN1])
      (G1 := TyOne) (G2 := TyProd (TyVar 0) (TyVar 0)); ty_tac. }
  assert (Hone : muIPV_nd [TyN1] [] (FmEq TyOne (TmMap TyOne TmUnit [br]) TmUnit)).
  { apply ND_Ax; [ty_tac |].
    eapply Ax_D5_One with (alphas := [TyPureTree]) (betas := [TyN1]); ty_tac. }
  assert (Hmap : muIPV_nd [TyN1] []
    (FmEq (TySum TyOne (TyProd TyN1 TyN1))
      (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [br])
      (TmInl TyOne (TyProd TyN1 TyN1) TmUnit))).
  { eapply ipv_eq_trans; [exact HsumL |].
    eapply ND_EqE with (s := TmMap TyOne TmUnit [br]) (t := TmUnit)
      (phi := FmEq (TySum TyOne (TyProd TyN1 TyN1))
        (TmInl TyOne (TyProd TyN1 TyN1) (TmMap TyOne TmUnit [br]))
        (TmInl TyOne (TyProd TyN1 TyN1) (TmVar 0))).
    - ty_tac.
    - exact Hone.
    - apply ND_EqI; ty_tac. }
  assert (Hbeta : muIPV_nd [TyN1] []
    (FmEq TyN1 (TmCase (TmInl TyOne (TyProd TyN1 TyN1) TmUnit) TmZeroN1 (TmSucc (TmSnd (TmVar 0)))) TmZeroN1)).
  { apply ND_Ax; [ty_tac |].
    eapply Ax_D3_BetaL with (sigma := TyOne) (tau := TyProd TyN1 TyN1); ty_tac. }
  eapply ipv_eq_trans; [| exact Hbeta].
  eapply ND_EqE with (s := TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [br])
    (t := TmInl TyOne (TyProd TyN1 TyN1) TmUnit)
    (phi := FmEq TyN1
      (TmCase (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [br]) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
      (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))).
  - ty_tac.
  - exact Hmap.
  - apply ND_EqI; ty_tac.
Qed.

Lemma cand_node_eq_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyN1]
    (FmEq TyN1
      (iter_step_cand FPureTree TyN1
        (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1)))
        spine_step (TmVar 2))
      (TmSucc (iter_b (TmVar 1) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  unfold iter_step_cand. cbn.
  set (br := TmIter FPureTree TyN1 (TmVar 0) spine_step (TmVar 3)).
  assert (HsumR : muIPV_nd [TyPureTree; TyPureTree; TyN1] []
    (FmEq (TySum TyOne (TyProd TyN1 TyN1))
      (TmMap FPureTree (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))) [br])
      (TmInr TyOne (TyProd TyN1 TyN1)
        (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [br])))).
  { apply ND_Ax; [ty_tac |].
    change (TySum TyOne (TyProd TyN1 TyN1)) with (ty_inst [TyN1] FPureTree).
    eapply Ax_D5_SumR with (alphas := [TyPureTree]) (betas := [TyN1])
      (G1 := TyOne) (G2 := TyProd (TyVar 0) (TyVar 0)); ty_tac. }
  assert (Hprod : muIPV_nd [TyPureTree; TyPureTree; TyN1] []
    (FmEq (TyProd TyN1 TyN1)
      (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [br])
      (TmPair (TmMap (TyVar 0) (TmVar 0) [br]) (TmMap (TyVar 0) (TmVar 1) [br])))).
  { apply ND_Ax; [ty_tac |].
    eapply Ax_D5_Prod with (alphas := [TyPureTree]) (betas := [TyN1])
      (G1 := TyVar 0) (G2 := TyVar 0); ty_tac. }
  assert (Hv0 : muIPV_nd [TyPureTree; TyPureTree; TyN1] []
    (FmEq TyN1 (TmMap (TyVar 0) (TmVar 0) [br]) (iter_b (TmVar 0) (TmVar 2)))).
  { apply ND_Ax; [ty_tac |].
    eapply Ax_D5_Var with (alphas := [TyPureTree]) (betas := [TyN1]) (i := 0); ty_tac. }
  assert (Hv1 : muIPV_nd [TyPureTree; TyPureTree; TyN1] []
    (FmEq TyN1 (TmMap (TyVar 0) (TmVar 1) [br]) (iter_b (TmVar 1) (TmVar 2)))).
  { apply ND_Ax; [ty_tac |].
    eapply Ax_D5_Var with (alphas := [TyPureTree]) (betas := [TyN1]) (i := 0); ty_tac. }
  assert (Hmap : muIPV_nd [TyPureTree; TyPureTree; TyN1] []
    (FmEq (TySum TyOne (TyProd TyN1 TyN1))
      (TmMap FPureTree (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))) [br])
      (TmInr TyOne (TyProd TyN1 TyN1) (TmPair (iter_b (TmVar 0) (TmVar 2)) (iter_b (TmVar 1) (TmVar 2)))))).
  { eapply ipv_eq_trans; [exact HsumR |].
    eapply ND_EqE with
      (s := TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [br])
      (t := TmPair (iter_b (TmVar 0) (TmVar 2)) (iter_b (TmVar 1) (TmVar 2)))
      (phi := FmEq (TySum TyOne (TyProd TyN1 TyN1))
        (TmInr TyOne (TyProd TyN1 TyN1) (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 1) (TmVar 2)) [br]))
        (TmInr TyOne (TyProd TyN1 TyN1) (TmVar 0))).
    - ty_tac.
    - eapply ipv_eq_trans; [exact Hprod |].
      eapply ND_EqE with (s := TmMap (TyVar 0) (TmVar 1) [br]) (t := iter_b (TmVar 1) (TmVar 2))
        (phi := FmEq (TyProd TyN1 TyN1)
          (TmPair (TmMap (TyVar 0) (TmVar 1) [br]) (TmMap (TyVar 0) (TmVar 2) [br]))
          (TmPair (iter_b (TmVar 1) (TmVar 3)) (TmVar 0))).
      + ty_tac.
      + exact Hv1.
      + eapply ND_EqE with (s := TmMap (TyVar 0) (TmVar 0) [br]) (t := iter_b (TmVar 0) (TmVar 2))
          (phi := FmEq (TyProd TyN1 TyN1)
            (TmPair (TmMap (TyVar 0) (TmVar 1) [br]) (TmMap (TyVar 0) (TmVar 2) [br]))
            (TmPair (TmVar 0) (TmMap (TyVar 0) (TmVar 2) [br]))).
        * ty_tac.
        * exact Hv0.
        * apply ND_EqI; ty_tac.
    - apply ND_EqI; ty_tac. }
  assert (Hbeta : muIPV_nd [TyPureTree; TyPureTree; TyN1] []
    (FmEq TyN1
      (TmCase (TmInr TyOne (TyProd TyN1 TyN1) (TmPair (iter_b (TmVar 0) (TmVar 2)) (iter_b (TmVar 1) (TmVar 2))))
        TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
      (TmSucc (TmSnd (TmPair (iter_b (TmVar 0) (TmVar 2)) (iter_b (TmVar 1) (TmVar 2))))))).
  { apply ND_Ax; [ty_tac |].
    eapply Ax_D3_BetaR with (sigma := TyOne) (tau := TyProd TyN1 TyN1); ty_tac. }
  assert (Hsnd : muIPV_nd [TyPureTree; TyPureTree; TyN1] []
    (FmEq TyN1
      (TmSnd (TmPair (iter_b (TmVar 0) (TmVar 2)) (iter_b (TmVar 1) (TmVar 2))))
      (iter_b (TmVar 1) (TmVar 2)))).
  { apply ND_Ax; [ty_tac | apply Ax_D2_Snd with (sigma := TyN1); ty_tac]. }
  eapply ipv_eq_trans.
  - eapply ND_EqE with
      (s := TmMap FPureTree (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))) [br])
      (t := TmInr TyOne (TyProd TyN1 TyN1) (TmPair (iter_b (TmVar 0) (TmVar 2)) (iter_b (TmVar 1) (TmVar 2))))
      (phi := FmEq TyN1
        (TmCase (TmMap FPureTree (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 1) (TmVar 2))) [br])
          TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
        (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))).
    + ty_tac.
    + exact Hmap.
    + apply ND_EqI; ty_tac.
  - eapply ipv_eq_trans; [exact Hbeta |].
    eapply ND_EqE with
      (s := TmSnd (TmPair (iter_b (TmVar 0) (TmVar 2)) (iter_b (TmVar 1) (TmVar 2))))
      (t := iter_b (TmVar 1) (TmVar 2))
      (phi := FmEq TyN1
        (TmSucc (TmSnd (TmPair (iter_b (TmVar 1) (TmVar 3)) (iter_b (TmVar 2) (TmVar 3)))))
        (TmSucc (TmVar 0))).
    + ty_tac.
    + exact Hsnd.
    + apply ND_EqI; ty_tac.
Qed.

Lemma iter_norm_le_prv :
  muIPV_prv [TyPureTree; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
           (FmSub TyN1 TyN1 (TmNorm (iter_b (TmVar 0) (TmVar 1))) (TmNorm (TmVar 0)))).
Proof.
  set (phi := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                    (FmSub TyN1 TyN1 (TmNorm (iter_b (TmVar 0) (TmVar 1))) (TmNorm (TmVar 0)))).
  assert (Hind : muIPV_prv [TyN1] (FmForall TyPureTree phi)).
  { apply ipv_to_prv.
    eapply ND_ImpE.
    - apply prv_to_ipv; [ty_tac | apply lemma_3_8_c_tree_ind; [ty_tac | repeat constructor]].
    - apply ND_AndI.
      + cbn. apply ND_ImpI; [ty_tac |].
        pose proof (close1_nd TyN1 _ eq_refl cand_leaf_eq_prv) as Hc.
        eapply ND_ForallE with (t := TmVar 0) in Hc; [| ty_tac].
        cbn in Hc. apply nd_from_nil_d in Hc; [| ty_tac].
        assert (Hn_cand : muIPV_nd [TyN1] [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]
          (FmEq TyN1 (TmNorm (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) spine_step (TmVar 0)))
                     (TmNorm TmZeroN1))).
        { pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl (eq_cong_norm_prv TyN1 eq_refl)) as Hcn.
          eapply weaken_closed_list in Hcn; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) spine_step (TmVar 0)) in Hcn; [| ty_tac].
          eapply ND_ForallE with (t := TmZeroN1) in Hcn; [| ty_tac].
          cbn in Hcn. apply nd_from_nil_d in Hcn; [| ty_tac].
          eapply ND_ImpE; [exact Hcn | exact Hc]. }
        assert (Hn_lz : muIPV_nd [TyN1] [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]
          (FmEq TyN1 (TmNorm TmLeaf) (TmNorm TmZeroN1))).
        { apply nd_from_nil_d; [ty_tac | apply prv_to_ipv; [ty_tac | exact norm_leaf_eq_zero_prv]]. }
        assert (Hguard : muIPV_nd [TyN1] [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]
          (FmSub TyN1 TyN1
            (TmNorm (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) spine_step (TmVar 0)))
            (TmNorm (TmVar 0)))).
        { eapply ND_EqE with (s := TmNorm TmZeroN1)
            (t := TmNorm (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) spine_step (TmVar 0)))
            (phi := FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 1))).
          - ty_tac.
          - pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
            eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
            eapply ND_ForallE with (t := TmNorm (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) spine_step (TmVar 0))) in Hsym; [| ty_tac].
            eapply ND_ForallE with (t := TmNorm TmZeroN1) in Hsym; [| ty_tac].
            cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
            eapply ND_ImpE; [exact Hsym | exact Hn_cand].
          - eapply ND_EqE with (s := TmNorm TmLeaf) (t := TmNorm TmZeroN1)
              (phi := FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 1))).
            + ty_tac.
            + exact Hn_lz.
            + apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]. }
        assert (Hiter : muIPV_nd [TyN1] [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]
          (FmEq TyN1 (iter_b TmLeaf (TmVar 0)) TmZeroN1)).
        { eapply ipv_eq_trans; [| exact Hc].
          eapply ND_ImpE.
          - apply ND_Ax; [ty_tac | apply Ax_I1 with (tau := TyN1); ty_tac].
          - exact Hguard. }
        assert (Hn_iter : muIPV_nd [TyN1] [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]
          (FmEq TyN1 (TmNorm (iter_b TmLeaf (TmVar 0))) (TmNorm TmLeaf))).
        { eapply ipv_eq_trans.
          - pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl (eq_cong_norm_prv TyN1 eq_refl)) as Hcn.
            eapply weaken_closed_list in Hcn; [| ty_tac | reflexivity].
            eapply ND_ForallE with (t := iter_b TmLeaf (TmVar 0)) in Hcn; [| ty_tac].
            eapply ND_ForallE with (t := TmZeroN1) in Hcn; [| ty_tac].
            cbn in Hcn. apply nd_from_nil_d in Hcn; [| ty_tac].
            eapply ND_ImpE; [exact Hcn | exact Hiter].
          - pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
            eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
            eapply ND_ForallE with (t := TmNorm TmLeaf) in Hsym; [| ty_tac].
            eapply ND_ForallE with (t := TmNorm TmZeroN1) in Hsym; [| ty_tac].
            cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
            eapply ND_ImpE; [exact Hsym | exact Hn_lz]. }
        eapply ND_EqE with (s := TmNorm TmLeaf) (t := TmNorm (iter_b TmLeaf (TmVar 0)))
          (phi := FmSub TyN1 TyN1 (TmVar 0) (TmNorm TmLeaf)).
        * ty_tac.
        * pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
          eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmNorm (iter_b TmLeaf (TmVar 0))) in Hsym; [| ty_tac].
          eapply ND_ForallE with (t := TmNorm TmLeaf) in Hsym; [| ty_tac].
          cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
          eapply ND_ImpE; [exact Hsym | exact Hn_iter].
        * apply sub_refl_nd; ty_tac.
      + unfold tree_ind_step_fm.
        apply ND_ForallI; [reflexivity | reflexivity | ty_tac |].
        apply ND_ForallI; [reflexivity | reflexivity | ty_tac |].
        cbn. apply ND_ImpI; [ty_tac |]. apply ND_ImpI; [ty_tac |].
        set (G3 := [TyPureTree; TyPureTree; TyN1]).
        set (D3 := [FmSub TyN1 TyN1 (TmNorm (TmNode (TmVar 1) (TmVar 0))) (TmNorm (TmVar 2));
                    FmAnd (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 2)))
                                 (FmSub TyN1 TyN1 (TmNorm (iter_b (TmVar 1) (TmVar 2))) (TmNorm (TmVar 1))))
                          (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))
                                 (FmSub TyN1 TyN1 (TmNorm (iter_b (TmVar 0) (TmVar 2))) (TmNorm (TmVar 0))))]).
        assert (Hr_le_add : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))).
        { pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl le_add_l_prv) as Hla.
          eapply weaken_closed_list in Hla; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmNorm (TmVar 1)) in Hla; [| ty_tac].
          eapply ND_ForallE with (t := TmNorm (TmVar 0)) in Hla; [| ty_tac].
          cbn in Hla. apply nd_from_nil_d in Hla; [| ty_tac]. exact Hla. }
        assert (Hadd_le_node : muIPV_nd G3 D3
          (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))) (TmNorm (TmNode (TmVar 1) (TmVar 0))))).
        { pose proof (close1_nd TyN1 _ eq_refl le_succ_self_prv) as Hs1.
          eapply weaken_closed_list in Hs1; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))) in Hs1; [| ty_tac].
          cbn in Hs1. apply nd_from_nil_d in Hs1; [| ty_tac].
          pose proof (close1_nd TyN1 _ eq_refl le_succ_self_prv) as Hs2.
          eapply weaken_closed_list in Hs2; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0)))) in Hs2; [| ty_tac].
          cbn in Hs2. apply nd_from_nil_d in Hs2; [| ty_tac].
          pose proof (close1_nd TyN1 _ eq_refl le_succ_self_prv) as Hs3.
          eapply weaken_closed_list in Hs3; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))) in Hs3; [| ty_tac].
          cbn in Hs3. apply nd_from_nil_d in Hs3; [| ty_tac].
          assert (H12 : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0)))
                                         (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0)))))))).
          { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
            apply ND_AndI; [exact Hs1 |].
            eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
            apply ND_AndI; [exact Hs2 | exact Hs3]. }
          pose proof (close2_nd TyPureTree TyPureTree _ eq_refl eq_refl norm_node_prv) as Hnn.
          eapply weaken_closed_list in Hnn; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmVar 1) in Hnn; [| ty_tac].
          eapply ND_ForallE with (t := TmVar 0) in Hnn; [| ty_tac].
          cbn in Hnn. apply nd_from_nil_d in Hnn; [| ty_tac].
          pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
          eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmNorm (TmNode (TmVar 1) (TmVar 0))) in Hsym; [| ty_tac].
          eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0)))))) in Hsym; [| ty_tac].
          cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
          eapply ND_EqE with (s := TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))))
            (t := TmNorm (TmNode (TmVar 1) (TmVar 0)))
            (phi := FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 1))) (TmVar 0)).
          - ty_tac.
          - eapply ND_ImpE; [exact Hsym | exact Hnn].
          - exact H12. }
        assert (Hr_le_node : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmNode (TmVar 1) (TmVar 0))))).
        { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
          apply ND_AndI; [exact Hr_le_add | exact Hadd_le_node]. }
        assert (Hr_le_b : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))).
        { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
          apply ND_AndI; [exact Hr_le_node | apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]]. }
        assert (IH_r : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmNorm (iter_b (TmVar 0) (TmVar 2))) (TmNorm (TmVar 0)))).
        { eapply ND_ImpE.
          - eapply ND_AndE2. apply ND_Hyp; [reflexivity | ty_tac | right; left; reflexivity].
          - exact Hr_le_b. }
        assert (Hstep_le_add : muIPV_nd G3 D3
          (FmSub TyN1 TyN1 (TmNorm (iter_b (TmVar 0) (TmVar 2))) (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))).
        { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
          apply ND_AndI; [exact IH_r | exact Hr_le_add]. }
        assert (H2step : muIPV_nd G3 D3
          (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (iter_b (TmVar 0) (TmVar 2)))))
                           (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))))).
        { pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl succ_le_mono_prv) as Hm1.
          eapply weaken_closed_list in Hm1; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmNorm (iter_b (TmVar 0) (TmVar 2))) in Hm1; [| ty_tac].
          eapply ND_ForallE with (t := TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))) in Hm1; [| ty_tac].
          cbn in Hm1. apply nd_from_nil_d in Hm1; [| ty_tac].
          pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl succ_le_mono_prv) as Hm2.
          eapply weaken_closed_list in Hm2; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmSucc (TmNorm (iter_b (TmVar 0) (TmVar 2)))) in Hm2; [| ty_tac].
          eapply ND_ForallE with (t := TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0)))) in Hm2; [| ty_tac].
          cbn in Hm2. apply nd_from_nil_d in Hm2; [| ty_tac].
          eapply ND_ImpE; [exact Hm2 | eapply ND_ImpE; [exact Hm1 | exact Hstep_le_add]]. }
        assert (Hs2_le_node : muIPV_nd G3 D3
          (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (iter_b (TmVar 0) (TmVar 2)))))
                           (TmNorm (TmNode (TmVar 1) (TmVar 0))))).
        { pose proof (close1_nd TyN1 _ eq_refl le_succ_self_prv) as Hs3.
          eapply weaken_closed_list in Hs3; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))) in Hs3; [| ty_tac].
          cbn in Hs3. apply nd_from_nil_d in Hs3; [| ty_tac].
          pose proof (close2_nd TyPureTree TyPureTree _ eq_refl eq_refl norm_node_prv) as Hnn.
          eapply weaken_closed_list in Hnn; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmVar 1) in Hnn; [| ty_tac].
          eapply ND_ForallE with (t := TmVar 0) in Hnn; [| ty_tac].
          cbn in Hnn. apply nd_from_nil_d in Hnn; [| ty_tac].
          pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
          eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmNorm (TmNode (TmVar 1) (TmVar 0))) in Hsym; [| ty_tac].
          eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0)))))) in Hsym; [| ty_tac].
          cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
          eapply ND_EqE with (s := TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))))
            (t := TmNorm (TmNode (TmVar 1) (TmVar 0)))
            (phi := FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (iter_b (TmVar 1) (TmVar 3))))) (TmVar 0)).
          - ty_tac.
          - eapply ND_ImpE; [exact Hsym | exact Hnn].
          - eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
            apply ND_AndI; [exact H2step | exact Hs3]. }
        assert (Hnsucc_le_node : muIPV_nd G3 D3
          (FmSub TyN1 TyN1 (TmNorm (TmSucc (iter_b (TmVar 0) (TmVar 2))))
                           (TmNorm (TmNode (TmVar 1) (TmVar 0))))).
        { assert (Hns : muIPV_nd G3 D3
            (FmEq TyN1 (TmNorm (TmSucc (iter_b (TmVar 0) (TmVar 2))))
                       (TmSucc (TmSucc (TmNorm (iter_b (TmVar 0) (TmVar 2))))))).
          { apply norm_Succ_eq_nd; ty_tac. }
          pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
          eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmNorm (TmSucc (iter_b (TmVar 0) (TmVar 2)))) in Hsym; [| ty_tac].
          eapply ND_ForallE with (t := TmSucc (TmSucc (TmNorm (iter_b (TmVar 0) (TmVar 2))))) in Hsym; [| ty_tac].
          cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
          eapply ND_EqE with (s := TmSucc (TmSucc (TmNorm (iter_b (TmVar 0) (TmVar 2)))))
            (t := TmNorm (TmSucc (iter_b (TmVar 0) (TmVar 2))))
            (phi := FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmNode (TmVar 2) (TmVar 1)))).
          - ty_tac.
          - eapply ND_ImpE; [exact Hsym | exact Hns].
          - exact Hs2_le_node. }
        pose proof (close3_nd TyPureTree TyPureTree TyN1 _ eq_refl eq_refl eq_refl cand_node_eq_prv) as Hcn.
        eapply weaken_closed_list in Hcn; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmVar 1) in Hcn; [| ty_tac].
        eapply ND_ForallE with (t := TmVar 0) in Hcn; [| ty_tac].
        eapply ND_ForallE with (t := TmVar 2) in Hcn; [| ty_tac].
        cbn in Hcn. apply nd_from_nil_d in Hcn; [| ty_tac].
        assert (Hnc_eq : muIPV_nd G3 D3
          (FmEq TyN1
            (TmNorm (iter_step_cand FPureTree TyN1 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 1) (TmVar 0))) spine_step (TmVar 2)))
            (TmNorm (TmSucc (iter_b (TmVar 0) (TmVar 2)))))).
        { pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl (eq_cong_norm_prv TyN1 eq_refl)) as Hgn.
          eapply weaken_closed_list in Hgn; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := iter_step_cand FPureTree TyN1 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 1) (TmVar 0))) spine_step (TmVar 2)) in Hgn; [| ty_tac].
          eapply ND_ForallE with (t := TmSucc (iter_b (TmVar 0) (TmVar 2))) in Hgn; [| ty_tac].
          cbn in Hgn. apply nd_from_nil_d in Hgn; [| ty_tac].
          eapply ND_ImpE; [exact Hgn | exact Hcn]. }
        assert (Hguard : muIPV_nd G3 D3
          (FmSub TyN1 TyN1
            (TmNorm (iter_step_cand FPureTree TyN1 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 1) (TmVar 0))) spine_step (TmVar 2)))
            (TmNorm (TmVar 2)))).
        { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
          apply ND_AndI; [| apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]].
          eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
          apply ND_AndI; [| exact Hnsucc_le_node].
          pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
          eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmNorm (iter_step_cand FPureTree TyN1 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 1) (TmVar 0))) spine_step (TmVar 2))) in Hsym; [| ty_tac].
          eapply ND_ForallE with (t := TmNorm (TmSucc (iter_b (TmVar 0) (TmVar 2)))) in Hsym; [| ty_tac].
          cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
          eapply ND_EqE with (s := TmNorm (TmSucc (iter_b (TmVar 0) (TmVar 2))))
            (t := TmNorm (iter_step_cand FPureTree TyN1 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 1) (TmVar 0))) spine_step (TmVar 2)))
            (phi := FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmSucc (iter_b (TmVar 1) (TmVar 3))))).
          - ty_tac.
          - eapply ND_ImpE; [exact Hsym | exact Hnc_eq].
          - apply sub_refl_nd; ty_tac. }
        assert (Hiter : muIPV_nd G3 D3
          (FmEq TyN1 (iter_b (TmNode (TmVar 1) (TmVar 0)) (TmVar 2)) (TmSucc (iter_b (TmVar 0) (TmVar 2))))).
        { eapply ipv_eq_trans; [| exact Hcn].
          eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_I1 with (tau := TyN1); ty_tac] | exact Hguard]. }
        pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl (eq_cong_norm_prv TyN1 eq_refl)) as Hgn.
        eapply weaken_closed_list in Hgn; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := iter_b (TmNode (TmVar 1) (TmVar 0)) (TmVar 2)) in Hgn; [| ty_tac].
        eapply ND_ForallE with (t := TmSucc (iter_b (TmVar 0) (TmVar 2))) in Hgn; [| ty_tac].
        cbn in Hgn. apply nd_from_nil_d in Hgn; [| ty_tac].
        assert (Hne : muIPV_nd G3 D3
          (FmEq TyN1 (TmNorm (iter_b (TmNode (TmVar 1) (TmVar 0)) (TmVar 2)))
                     (TmNorm (TmSucc (iter_b (TmVar 0) (TmVar 2)))))).
        { eapply ND_ImpE; [exact Hgn | exact Hiter]. }
        pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
        eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmNorm (iter_b (TmNode (TmVar 1) (TmVar 0)) (TmVar 2))) in Hsym; [| ty_tac].
        eapply ND_ForallE with (t := TmNorm (TmSucc (iter_b (TmVar 0) (TmVar 2)))) in Hsym; [| ty_tac].
        cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
        eapply ND_EqE with (s := TmNorm (TmSucc (iter_b (TmVar 0) (TmVar 2))))
          (t := TmNorm (iter_b (TmNode (TmVar 1) (TmVar 0)) (TmVar 2)))
          (phi := FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmNode (TmVar 2) (TmVar 1)))).
        * ty_tac.
        * eapply ND_ImpE; [exact Hsym | exact Hne].
        * exact Hnsucc_le_node. }
  apply ipv_to_prv.
  pose proof (prv_to_ipv [] _ Hind) as Hnd.
  eapply ND_Weak with (rho := TyPureTree) in Hnd; [| reflexivity].
  simpl in Hnd.
  eapply ND_ForallE with (t := TmVar 0) in Hnd; [| ty_tac].
  cbn in Hnd. exact Hnd.
Qed.

Lemma iter_unfold_leaf_prv :
  muIPV_prv [TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0)))
           (FmEq TyN1 (iter_b TmLeaf (TmVar 0)) TmZeroN1)).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [ty_tac |].
  pose proof (close1_nd TyN1 _ eq_refl cand_leaf_eq_prv) as Hc.
  eapply ND_ForallE with (t := TmVar 0) in Hc; [| ty_tac].
  cbn in Hc. apply nd_from_nil_d in Hc; [| ty_tac].
  assert (Hn_cand : muIPV_nd [TyN1] [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]
    (FmEq TyN1 (TmNorm (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) spine_step (TmVar 0)))
               (TmNorm TmZeroN1))).
  { pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl (eq_cong_norm_prv TyN1 eq_refl)) as Hcn.
    eapply weaken_closed_list in Hcn; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) spine_step (TmVar 0)) in Hcn; [| ty_tac].
    eapply ND_ForallE with (t := TmZeroN1) in Hcn; [| ty_tac].
    cbn in Hcn. apply nd_from_nil_d in Hcn; [| ty_tac].
    eapply ND_ImpE; [exact Hcn | exact Hc]. }
  assert (Hn_lz : muIPV_nd [TyN1] [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]
    (FmEq TyN1 (TmNorm TmLeaf) (TmNorm TmZeroN1))).
  { apply nd_from_nil_d; [ty_tac | apply prv_to_ipv; [ty_tac | exact norm_leaf_eq_zero_prv]]. }
  assert (Hguard : muIPV_nd [TyN1] [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]
    (FmSub TyN1 TyN1
      (TmNorm (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) spine_step (TmVar 0)))
      (TmNorm (TmVar 0)))).
  { eapply ND_EqE with (s := TmNorm TmZeroN1)
      (t := TmNorm (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) spine_step (TmVar 0)))
      (phi := FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 1))).
    - ty_tac.
    - pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
      eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
      eapply ND_ForallE with (t := TmNorm (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) spine_step (TmVar 0))) in Hsym; [| ty_tac].
      eapply ND_ForallE with (t := TmNorm TmZeroN1) in Hsym; [| ty_tac].
      cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
      eapply ND_ImpE; [exact Hsym | exact Hn_cand].
    - eapply ND_EqE with (s := TmNorm TmLeaf) (t := TmNorm TmZeroN1)
        (phi := FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 1))).
      + ty_tac.
      + exact Hn_lz.
      + apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]. }
  eapply ipv_eq_trans; [| exact Hc].
  eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_I1 with (tau := TyN1); ty_tac] | exact Hguard].
Qed.

Lemma norm_r_le_node_prv :
  muIPV_prv [TyPureTree; TyPureTree]
    (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmNode (TmVar 0) (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl le_add_l_prv) as Hla.
  eapply weaken_closed_list in Hla; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmNorm (TmVar 0)) in Hla; [| ty_tac].
  eapply ND_ForallE with (t := TmNorm (TmVar 1)) in Hla; [| ty_tac].
  cbn in Hla.
  pose proof (close1_nd TyN1 _ eq_refl le_succ_self_prv) as Hs1.
  eapply weaken_closed_list in Hs1; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))) in Hs1; [| ty_tac].
  cbn in Hs1.
  pose proof (close1_nd TyN1 _ eq_refl le_succ_self_prv) as Hs2.
  eapply weaken_closed_list in Hs2; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))) in Hs2; [| ty_tac].
  cbn in Hs2.
  pose proof (close1_nd TyN1 _ eq_refl le_succ_self_prv) as Hs3.
  eapply weaken_closed_list in Hs3; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))) in Hs3; [| ty_tac].
  cbn in Hs3.
  assert (Ht : muIPV_nd [TyPureTree; TyPureTree] []
    (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))))).
  { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
    apply ND_AndI; [exact Hla |].
    eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
    apply ND_AndI; [exact Hs1 |].
    eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
    apply ND_AndI; [exact Hs2 | exact Hs3]. }
  pose proof (prv_to_ipv [] _ norm_node_prv) as Hnn.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
  eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmNorm (TmNode (TmVar 0) (TmVar 1))) in Hsym; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))) in Hsym; [| ty_tac].
  cbn in Hsym.
  eapply ND_EqE with (s := TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))))
    (t := TmNorm (TmNode (TmVar 0) (TmVar 1)))
    (phi := FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmVar 0)).
  - ty_tac.
  - eapply ND_ImpE; [exact Hsym | exact Hnn].
  - exact Ht.
Qed.

Lemma iter_unfold_node_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmNode (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))
           (FmEq TyN1 (iter_b (TmNode (TmVar 0) (TmVar 1)) (TmVar 2))
                      (TmSucc (iter_b (TmVar 1) (TmVar 2))))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [ty_tac |].
  set (G3 := [TyPureTree; TyPureTree; TyN1]).
  set (D3 := [FmSub TyN1 TyN1 (TmNorm (TmNode (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2))]).
  pose proof (close2_nd TyPureTree TyPureTree _ eq_refl eq_refl norm_r_le_node_prv) as Hrn.
  eapply weaken_closed_list in Hrn; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmVar 0) in Hrn; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 1) in Hrn; [| ty_tac].
  cbn in Hrn. apply nd_from_nil_d in Hrn; [| ty_tac].
  assert (Hr_le_b : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 2)))).
  { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
    apply ND_AndI; [exact Hrn | apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]]. }
  pose proof (close2_nd TyPureTree TyN1 _ eq_refl eq_refl iter_norm_le_prv) as Hle.
  eapply weaken_closed_list in Hle; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmVar 1) in Hle; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 2) in Hle; [| ty_tac].
  cbn in Hle. apply nd_from_nil_d in Hle; [| ty_tac].
  assert (Hih : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmNorm (iter_b (TmVar 1) (TmVar 2))) (TmNorm (TmVar 1)))).
  { eapply ND_ImpE; [exact Hle | exact Hr_le_b]. }
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl le_add_l_prv) as Hla.
  eapply weaken_closed_list in Hla; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmNorm (TmVar 0)) in Hla; [| ty_tac].
  eapply ND_ForallE with (t := TmNorm (TmVar 1)) in Hla; [| ty_tac].
  cbn in Hla. apply nd_from_nil_d in Hla; [| ty_tac].
  assert (H1 : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmNorm (iter_b (TmVar 1) (TmVar 2))) (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))).
  { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
    apply ND_AndI; [exact Hih | exact Hla]. }
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl succ_le_mono_prv) as Hm1.
  eapply weaken_closed_list in Hm1; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmNorm (iter_b (TmVar 1) (TmVar 2))) in Hm1; [| ty_tac].
  eapply ND_ForallE with (t := TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))) in Hm1; [| ty_tac].
  cbn in Hm1. apply nd_from_nil_d in Hm1; [| ty_tac].
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl succ_le_mono_prv) as Hm2.
  eapply weaken_closed_list in Hm2; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmSucc (TmNorm (iter_b (TmVar 1) (TmVar 2)))) in Hm2; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))) in Hm2; [| ty_tac].
  cbn in Hm2. apply nd_from_nil_d in Hm2; [| ty_tac].
  pose proof (close1_nd TyN1 _ eq_refl le_succ_self_prv) as Hs3.
  eapply weaken_closed_list in Hs3; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))) in Hs3; [| ty_tac].
  cbn in Hs3. apply nd_from_nil_d in Hs3; [| ty_tac].
  assert (H2step : muIPV_nd G3 D3
    (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (iter_b (TmVar 1) (TmVar 2)))))
                     (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))))).
  { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
    apply ND_AndI; [eapply ND_ImpE; [exact Hm2 | eapply ND_ImpE; [exact Hm1 | exact H1]] | exact Hs3]. }
  pose proof (close2_nd TyPureTree TyPureTree _ eq_refl eq_refl norm_node_prv) as Hnn.
  eapply weaken_closed_list in Hnn; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmVar 0) in Hnn; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 1) in Hnn; [| ty_tac].
  cbn in Hnn. apply nd_from_nil_d in Hnn; [| ty_tac].
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
  eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmNorm (TmNode (TmVar 0) (TmVar 1))) in Hsym; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))) in Hsym; [| ty_tac].
  cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
  assert (Hs2_le_node : muIPV_nd G3 D3
    (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (iter_b (TmVar 1) (TmVar 2)))))
                     (TmNorm (TmNode (TmVar 0) (TmVar 1))))).
  { eapply ND_EqE with (s := TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))))
      (t := TmNorm (TmNode (TmVar 0) (TmVar 1)))
      (phi := FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (iter_b (TmVar 2) (TmVar 3))))) (TmVar 0)).
    - ty_tac.
    - eapply ND_ImpE; [exact Hsym | exact Hnn].
    - exact H2step. }
  assert (Hnsucc_le_node : muIPV_nd G3 D3
    (FmSub TyN1 TyN1 (TmNorm (TmSucc (iter_b (TmVar 1) (TmVar 2))))
                     (TmNorm (TmNode (TmVar 0) (TmVar 1))))).
  { pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym2.
    eapply weaken_closed_list in Hsym2; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := TmNorm (TmSucc (iter_b (TmVar 1) (TmVar 2)))) in Hsym2; [| ty_tac].
    eapply ND_ForallE with (t := TmSucc (TmSucc (TmNorm (iter_b (TmVar 1) (TmVar 2))))) in Hsym2; [| ty_tac].
    cbn in Hsym2. apply nd_from_nil_d in Hsym2; [| ty_tac].
    eapply ND_EqE with (s := TmSucc (TmSucc (TmNorm (iter_b (TmVar 1) (TmVar 2)))))
      (t := TmNorm (TmSucc (iter_b (TmVar 1) (TmVar 2))))
      (phi := FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmNode (TmVar 1) (TmVar 2)))).
    - ty_tac.
    - eapply ND_ImpE; [exact Hsym2 | apply norm_Succ_eq_nd; ty_tac].
    - exact Hs2_le_node. }
  pose proof (prv_to_ipv D3 ltac:(ty_tac) cand_node_eq_prv) as Hcn.
  assert (Hnc_eq : muIPV_nd G3 D3
    (FmEq TyN1
      (TmNorm (iter_step_cand FPureTree TyN1 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))) spine_step (TmVar 2)))
      (TmNorm (TmSucc (iter_b (TmVar 1) (TmVar 2)))))).
  { pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl (eq_cong_norm_prv TyN1 eq_refl)) as Hgn.
    eapply weaken_closed_list in Hgn; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := iter_step_cand FPureTree TyN1 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))) spine_step (TmVar 2)) in Hgn; [| ty_tac].
    eapply ND_ForallE with (t := TmSucc (iter_b (TmVar 1) (TmVar 2))) in Hgn; [| ty_tac].
    cbn in Hgn. apply nd_from_nil_d in Hgn; [| ty_tac].
    eapply ND_ImpE; [exact Hgn | exact Hcn]. }
  assert (Hguard : muIPV_nd G3 D3
    (FmSub TyN1 TyN1
      (TmNorm (iter_step_cand FPureTree TyN1 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))) spine_step (TmVar 2)))
      (TmNorm (TmVar 2)))).
  { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
    apply ND_AndI; [| apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]].
    eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
    apply ND_AndI; [| exact Hnsucc_le_node].
    pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym2.
    eapply weaken_closed_list in Hsym2; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := TmNorm (iter_step_cand FPureTree TyN1 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))) spine_step (TmVar 2))) in Hsym2; [| ty_tac].
    eapply ND_ForallE with (t := TmNorm (TmSucc (iter_b (TmVar 1) (TmVar 2)))) in Hsym2; [| ty_tac].
    cbn in Hsym2. apply nd_from_nil_d in Hsym2; [| ty_tac].
    eapply ND_EqE with (s := TmNorm (TmSucc (iter_b (TmVar 1) (TmVar 2))))
      (t := TmNorm (iter_step_cand FPureTree TyN1 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))) spine_step (TmVar 2)))
      (phi := FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmSucc (iter_b (TmVar 2) (TmVar 3))))).
    - ty_tac.
    - eapply ND_ImpE; [exact Hsym2 | exact Hnc_eq].
    - apply sub_refl_nd; ty_tac. }
  eapply ipv_eq_trans; [| exact Hcn].
  eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_I1 with (tau := TyN1); ty_tac] | exact Hguard].
Qed.

Lemma iter_bound_irr_prv :
  muIPV_prv [TyPureTree; TyN1; TyN1]
    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                  (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
           (FmEq TyN1 (iter_b (TmVar 0) (TmVar 1)) (iter_b (TmVar 0) (TmVar 2)))).
Proof.
  set (phi := FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                           (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
                    (FmEq TyN1 (iter_b (TmVar 0) (TmVar 1)) (iter_b (TmVar 0) (TmVar 2)))).
  assert (Hind : muIPV_prv [TyN1; TyN1] (FmForall TyPureTree phi)).
  { apply ipv_to_prv.
    eapply ND_ImpE.
    - apply prv_to_ipv; [ty_tac | apply lemma_3_8_c_tree_ind; [ty_tac | repeat constructor]].
    - apply ND_AndI.
      + cbn. apply ND_ImpI; [ty_tac |].
        pose proof (close1_nd TyN1 _ eq_refl iter_unfold_leaf_prv) as Hu1.
        eapply weaken_closed_list in Hu1; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmVar 0) in Hu1; [| ty_tac].
        cbn in Hu1. apply nd_from_nil_d in Hu1; [| ty_tac].
        pose proof (close1_nd TyN1 _ eq_refl iter_unfold_leaf_prv) as Hu2.
        eapply weaken_closed_list in Hu2; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmVar 1) in Hu2; [| ty_tac].
        cbn in Hu2. apply nd_from_nil_d in Hu2; [| ty_tac].
        assert (He1 : muIPV_nd [TyN1; TyN1]
          [FmAnd (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))) (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 1)))]
          (FmEq TyN1 (iter_b TmLeaf (TmVar 0)) TmZeroN1)).
        { eapply ND_ImpE; [exact Hu1 | eapply ND_AndE1; apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]]. }
        assert (He2 : muIPV_nd [TyN1; TyN1]
          [FmAnd (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))) (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 1)))]
          (FmEq TyN1 (iter_b TmLeaf (TmVar 1)) TmZeroN1)).
        { eapply ND_ImpE; [exact Hu2 | eapply ND_AndE2; apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]]. }
        pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
        eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := iter_b TmLeaf (TmVar 1)) in Hsym; [| ty_tac].
        eapply ND_ForallE with (t := TmZeroN1) in Hsym; [| ty_tac].
        cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
        eapply ipv_eq_trans; [exact He1 | eapply ND_ImpE; [exact Hsym | exact He2]].
      + unfold tree_ind_step_fm.
        apply ND_ForallI; [reflexivity | reflexivity | ty_tac |].
        apply ND_ForallI; [reflexivity | reflexivity | ty_tac |].
        cbn. apply ND_ImpI; [ty_tac |]. apply ND_ImpI; [ty_tac |].
        set (G4 := [TyPureTree; TyPureTree; TyN1; TyN1]).
        set (D4 := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNode (TmVar 1) (TmVar 0))) (TmNorm (TmVar 2)))
                          (FmSub TyN1 TyN1 (TmNorm (TmNode (TmVar 1) (TmVar 0))) (TmNorm (TmVar 3)));
                    FmAnd (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 2)))
                                        (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 3))))
                                 (FmEq TyN1 (iter_b (TmVar 1) (TmVar 2)) (iter_b (TmVar 1) (TmVar 3))))
                          (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))
                                        (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 3))))
                                 (FmEq TyN1 (iter_b (TmVar 0) (TmVar 2)) (iter_b (TmVar 0) (TmVar 3))))]).
        pose proof (close2_nd TyPureTree TyPureTree _ eq_refl eq_refl norm_r_le_node_prv) as Hrn.
        eapply weaken_closed_list in Hrn; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmVar 1) in Hrn; [| ty_tac].
        eapply ND_ForallE with (t := TmVar 0) in Hrn; [| ty_tac].
        cbn in Hrn. apply nd_from_nil_d in Hrn; [| ty_tac].
        assert (Hr_b1 : muIPV_nd G4 D4 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))).
        { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
          apply ND_AndI; [exact Hrn | eapply ND_AndE1; apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]]. }
        assert (Hr_b2 : muIPV_nd G4 D4 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 3)))).
        { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
          apply ND_AndI; [exact Hrn | eapply ND_AndE2; apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]]. }
        assert (Hih_r : muIPV_nd G4 D4 (FmEq TyN1 (iter_b (TmVar 0) (TmVar 2)) (iter_b (TmVar 0) (TmVar 3)))).
        { eapply ND_ImpE.
          - eapply ND_AndE2; apply ND_Hyp; [reflexivity | ty_tac | right; left; reflexivity].
          - apply ND_AndI; [exact Hr_b1 | exact Hr_b2]. }
        pose proof (close3_nd TyPureTree TyPureTree TyN1 _ eq_refl eq_refl eq_refl iter_unfold_node_prv) as Hu1.
        eapply weaken_closed_list in Hu1; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmVar 1) in Hu1; [| ty_tac].
        eapply ND_ForallE with (t := TmVar 0) in Hu1; [| ty_tac].
        eapply ND_ForallE with (t := TmVar 2) in Hu1; [| ty_tac].
        cbn in Hu1. apply nd_from_nil_d in Hu1; [| ty_tac].
        pose proof (close3_nd TyPureTree TyPureTree TyN1 _ eq_refl eq_refl eq_refl iter_unfold_node_prv) as Hu2.
        eapply weaken_closed_list in Hu2; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmVar 1) in Hu2; [| ty_tac].
        eapply ND_ForallE with (t := TmVar 0) in Hu2; [| ty_tac].
        eapply ND_ForallE with (t := TmVar 3) in Hu2; [| ty_tac].
        cbn in Hu2. apply nd_from_nil_d in Hu2; [| ty_tac].
        assert (Heq1 : muIPV_nd G4 D4 (FmEq TyN1 (iter_b (TmNode (TmVar 1) (TmVar 0)) (TmVar 2))
                                                (TmSucc (iter_b (TmVar 0) (TmVar 2))))).
        { eapply ND_ImpE; [exact Hu1 | eapply ND_AndE1; apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]]. }
        assert (Heq2 : muIPV_nd G4 D4 (FmEq TyN1 (iter_b (TmNode (TmVar 1) (TmVar 0)) (TmVar 3))
                                                (TmSucc (iter_b (TmVar 0) (TmVar 3))))).
        { eapply ND_ImpE; [exact Hu2 | eapply ND_AndE2; apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]]. }
        pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl eq_cong_succ_prv) as Hcs.
        eapply weaken_closed_list in Hcs; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := iter_b (TmVar 0) (TmVar 2)) in Hcs; [| ty_tac].
        eapply ND_ForallE with (t := iter_b (TmVar 0) (TmVar 3)) in Hcs; [| ty_tac].
        cbn in Hcs. apply nd_from_nil_d in Hcs; [| ty_tac].
        assert (Hs_eq : muIPV_nd G4 D4 (FmEq TyN1 (TmSucc (iter_b (TmVar 0) (TmVar 2)))
                                                 (TmSucc (iter_b (TmVar 0) (TmVar 3))))).
        { eapply ND_ImpE; [exact Hcs | exact Hih_r]. }
        pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
        eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := iter_b (TmNode (TmVar 1) (TmVar 0)) (TmVar 3)) in Hsym; [| ty_tac].
        eapply ND_ForallE with (t := TmSucc (iter_b (TmVar 0) (TmVar 3))) in Hsym; [| ty_tac].
        cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
        eapply ipv_eq_trans; [exact Heq1 |].
        eapply ipv_eq_trans; [exact Hs_eq |].
        eapply ND_ImpE; [exact Hsym | exact Heq2]. }
  apply ipv_to_prv.
  pose proof (prv_to_ipv [] _ Hind) as Hnd.
  eapply ND_Weak with (rho := TyPureTree) in Hnd; [| reflexivity].
  simpl in Hnd.
  eapply ND_ForallE with (t := TmVar 0) in Hnd; [| ty_tac].
  cbn in Hnd. exact Hnd.
Qed.

Theorem spine_len_leaf :
  fp_prv __fp_ipv [] (FmEq TyN1 (spine_len TmLeaf) TmZeroN1).
Proof.
  simpl. apply ipv_to_prv.
  unfold spine_len.
  change (TmIter FPureTree TyN1 TmLeaf spine_step (TmNorm TmLeaf))
    with (iter_b TmLeaf (TmNorm TmLeaf)).
  pose proof (close1_nd TyN1 _ eq_refl iter_unfold_leaf_prv) as Hu.
  eapply ND_ForallE with (t := TmNorm TmLeaf) in Hu; [| ty_tac].
  cbn in Hu.
  eapply ND_ImpE; [exact Hu |].
  pose proof (close1_nd TyN1 _ eq_refl n1_le_norm_prv) as Hln.
  eapply ND_ForallE with (t := TmNorm TmLeaf) in Hln; [| ty_tac].
  cbn in Hln. exact Hln.
Qed.

Theorem spine_len_node :
  fp_prv __fp_ipv [TyPureTree; TyPureTree]
    (FmEq TyN1 (spine_len (TmNode (TmVar 0) (TmVar 1))) (TmSucc (spine_len (TmVar 1)))).
Proof.
  simpl. apply ipv_to_prv.
  unfold spine_len.
  change (TmIter FPureTree TyN1 (TmNode (TmVar 0) (TmVar 1)) spine_step (TmNorm (TmNode (TmVar 0) (TmVar 1))))
    with (iter_b (TmNode (TmVar 0) (TmVar 1)) (TmNorm (TmNode (TmVar 0) (TmVar 1)))).
  change (TmIter FPureTree TyN1 (TmVar 1) spine_step (TmNorm (TmVar 1)))
    with (iter_b (TmVar 1) (TmNorm (TmVar 1))).
  pose proof (close3_nd TyPureTree TyPureTree TyN1 _ eq_refl eq_refl eq_refl iter_unfold_node_prv) as Hu.
  eapply weaken_closed_list in Hu; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmVar 0) in Hu; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 1) in Hu; [| ty_tac].
  eapply ND_ForallE with (t := TmNorm (TmNode (TmVar 0) (TmVar 1))) in Hu; [| ty_tac].
  cbn in Hu.
  pose proof (close1_nd TyN1 _ eq_refl n1_le_norm_prv) as Hln1.
  eapply weaken_closed_list in Hln1; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmNorm (TmNode (TmVar 0) (TmVar 1))) in Hln1; [| ty_tac].
  cbn in Hln1.
  assert (Hstep : muIPV_nd [TyPureTree; TyPureTree] []
    (FmEq TyN1 (iter_b (TmNode (TmVar 0) (TmVar 1)) (TmNorm (TmNode (TmVar 0) (TmVar 1))))
               (TmSucc (iter_b (TmVar 1) (TmNorm (TmNode (TmVar 0) (TmVar 1))))))).
  { eapply ND_ImpE; [exact Hu | exact Hln1]. }
  pose proof (close3_nd TyPureTree TyN1 TyN1 _ eq_refl eq_refl eq_refl iter_bound_irr_prv) as Hirr.
  eapply weaken_closed_list in Hirr; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmVar 1) in Hirr; [| ty_tac].
  eapply ND_ForallE with (t := TmNorm (TmNode (TmVar 0) (TmVar 1))) in Hirr; [| ty_tac].
  eapply ND_ForallE with (t := TmNorm (TmVar 1)) in Hirr; [| ty_tac].
  cbn in Hirr.
  assert (Hrn : muIPV_nd [TyPureTree; TyPureTree] []
    (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmNode (TmVar 0) (TmVar 1))))).
  { apply prv_to_ipv; [ty_tac | exact norm_r_le_node_prv]. }
  assert (Hrn2 : muIPV_nd [TyPureTree; TyPureTree] []
    (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmNorm (TmNode (TmVar 0) (TmVar 1)))))).
  { eapply ND_ImpE; [apply ND_Ax; [ty_tac | apply Ax_S5_Trans with (rho := TyN1); ty_tac] |].
    apply ND_AndI; [exact Hrn | exact Hln1]. }
  pose proof (close1_nd TyN1 _ eq_refl n1_le_norm_prv) as Hln2.
  eapply weaken_closed_list in Hln2; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmNorm (TmVar 1)) in Hln2; [| ty_tac].
  cbn in Hln2.
  assert (Heq_b : muIPV_nd [TyPureTree; TyPureTree] []
    (FmEq TyN1 (iter_b (TmVar 1) (TmNorm (TmNode (TmVar 0) (TmVar 1))))
               (iter_b (TmVar 1) (TmNorm (TmVar 1))))).
  { eapply ND_ImpE; [exact Hirr | apply ND_AndI; [exact Hrn2 | exact Hln2]]. }
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl eq_cong_succ_prv) as Hcs.
  eapply weaken_closed_list in Hcs; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := iter_b (TmVar 1) (TmNorm (TmNode (TmVar 0) (TmVar 1)))) in Hcs; [| ty_tac].
  eapply ND_ForallE with (t := iter_b (TmVar 1) (TmNorm (TmVar 1))) in Hcs; [| ty_tac].
  cbn in Hcs.
  eapply ipv_eq_trans; [exact Hstep | eapply ND_ImpE; [exact Hcs | exact Heq_b]].
Qed.

(* Part 3: tree_with_spine_exists in [IS12] *)
Definition spine_exists_fm : fm :=
  FmBExistsPrec TyPureTree
    (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0))
    (FmEq TyN1 (spine_len (TmVar 0)) (TmVar 1)).

Lemma step_zero_ipv :
  muIPV_prv [TyN1]
    (FmImp (FmEq TyN1 (TmVar 0) TmZeroN1) spine_exists_fm).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [ty_tac |].
  assert (Hbase : muIPV_nd [TyN1] [FmEq TyN1 (TmVar 0) TmZeroN1]
    (FmBExistsPrec TyPureTree (TmAdd (TmAdd TmZeroN1 TmZeroN1) TmZeroN1)
      (FmEq TyN1 (spine_len (TmVar 0)) TmZeroN1))).
  { unfold FmBExistsPrec.
    eapply ND_ExistsI with (t := TmLeaf); [ty_tac | ty_tac |].
    cbn. apply ND_AndI.
    - pose proof (close1_nd TyN1 _ eq_refl add_zero_r_prv) as Hz1.
      eapply weaken_closed_list in Hz1; [| ty_tac | reflexivity].
      eapply ND_ForallE with (t := TmZeroN1) in Hz1; [| ty_tac].
      cbn in Hz1. apply nd_from_nil_d in Hz1; [| ty_tac].
      assert (H30 : muIPV_nd [TyN1] [FmEq TyN1 (TmVar 0) TmZeroN1]
        (FmEq TyN1 (TmAdd (TmAdd TmZeroN1 TmZeroN1) TmZeroN1) TmZeroN1)).
      { eapply ipv_eq_trans; [| exact Hz1].
        eapply ND_EqE with (s := TmAdd TmZeroN1 TmZeroN1) (t := TmZeroN1)
          (phi := FmEq TyN1 (TmAdd (TmAdd TmZeroN1 TmZeroN1) TmZeroN1) (TmAdd (TmVar 0) TmZeroN1)).
        - ty_tac.
        - exact Hz1.
        - apply ND_EqI; ty_tac. }
      assert (Hnl : muIPV_nd [TyN1] [FmEq TyN1 (TmVar 0) TmZeroN1]
        (FmEq TyN1 (TmNorm TmLeaf) (TmNorm TmZeroN1))).
      { apply nd_from_nil_d; [ty_tac | apply prv_to_ipv; [ty_tac | exact norm_leaf_eq_zero_prv]]. }
      pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl (eq_cong_norm_prv TyN1 eq_refl)) as Hcn.
      eapply weaken_closed_list in Hcn; [| ty_tac | reflexivity].
      eapply ND_ForallE with (t := TmAdd (TmAdd TmZeroN1 TmZeroN1) TmZeroN1) in Hcn; [| ty_tac].
      eapply ND_ForallE with (t := TmZeroN1) in Hcn; [| ty_tac].
      cbn in Hcn. apply nd_from_nil_d in Hcn; [| ty_tac].
      assert (Hn30 : muIPV_nd [TyN1] [FmEq TyN1 (TmVar 0) TmZeroN1]
        (FmEq TyN1 (TmNorm (TmAdd (TmAdd TmZeroN1 TmZeroN1) TmZeroN1)) (TmNorm TmZeroN1))).
      { eapply ND_ImpE; [exact Hcn | exact H30]. }
      pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
      eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
      eapply ND_ForallE with (t := TmNorm (TmAdd (TmAdd TmZeroN1 TmZeroN1) TmZeroN1)) in Hsym; [| ty_tac].
      eapply ND_ForallE with (t := TmNorm TmZeroN1) in Hsym; [| ty_tac].
      cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
      eapply ND_EqE with (s := TmNorm TmZeroN1) (t := TmNorm (TmAdd (TmAdd TmZeroN1 TmZeroN1) TmZeroN1))
        (phi := FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmVar 0)).
      + ty_tac.
      + eapply ND_ImpE; [exact Hsym | exact Hn30].
      + eapply ND_EqE with (s := TmNorm TmLeaf) (t := TmNorm TmZeroN1)
          (phi := FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmVar 0)).
        * ty_tac.
        * exact Hnl.
        * apply sub_refl_nd; ty_tac.
    - apply nd_from_nil_d; [ty_tac |].
      eapply ND_Weak with (rho := TyN1); [reflexivity |].
      simpl. apply prv_to_ipv; [ty_tac | exact spine_len_leaf]. }
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
  eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmVar 0) in Hsym; [| ty_tac].
  eapply ND_ForallE with (t := TmZeroN1) in Hsym; [| ty_tac].
  cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
  eapply ND_EqE with (s := TmZeroN1) (t := TmVar 0) (phi := spine_exists_fm).
  - ty_tac.
  - eapply ND_ImpE; [exact Hsym | apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]].
  - exact Hbase.
Qed.

Lemma triple_succ_eq_prv :
  muIPV_prv [TyN1]
    (FmEq TyN1
      (TmAdd (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmSucc (TmVar 0)))
      (TmSucc (TmSucc (TmSucc (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0)))))).
Proof.
  apply ipv_to_prv.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_succ_r_prv) as Hs1.
  eapply ND_ForallE with (t := TmSucc (TmVar 0)) in Hs1; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 0) in Hs1; [| ty_tac].
  cbn in Hs1.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_comm_prv) as Hc1.
  eapply ND_ForallE with (t := TmSucc (TmVar 0)) in Hc1; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 0) in Hc1; [| ty_tac].
  cbn in Hc1.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_succ_r_prv) as Hs2.
  eapply ND_ForallE with (t := TmVar 0) in Hs2; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 0) in Hs2; [| ty_tac].
  cbn in Hs2.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl eq_cong_succ_prv) as Hcs.
  eapply ND_ForallE with (t := TmAdd (TmSucc (TmVar 0)) (TmVar 0)) in Hcs; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc (TmAdd (TmVar 0) (TmVar 0))) in Hcs; [| ty_tac].
  cbn in Hcs.
  assert (Hdouble : muIPV_nd [TyN1] []
    (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0)))
               (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))))).
  { eapply ipv_eq_trans; [exact Hs1 |].
    eapply ND_ImpE; [exact Hcs | eapply ipv_eq_trans; [exact Hc1 | exact Hs2]]. }
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_succ_r_prv) as Hs3.
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) in Hs3; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 0) in Hs3; [| ty_tac].
  cbn in Hs3.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_comm_prv) as Hc2.
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) in Hc2; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 0) in Hc2; [| ty_tac].
  cbn in Hc2.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_succ_r_prv) as Hs4.
  eapply ND_ForallE with (t := TmVar 0) in Hs4; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc (TmAdd (TmVar 0) (TmVar 0))) in Hs4; [| ty_tac].
  cbn in Hs4.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_succ_r_prv) as Hs5.
  eapply ND_ForallE with (t := TmVar 0) in Hs5; [| ty_tac].
  eapply ND_ForallE with (t := TmAdd (TmVar 0) (TmVar 0)) in Hs5; [| ty_tac].
  cbn in Hs5.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_comm_prv) as Hc3.
  eapply ND_ForallE with (t := TmVar 0) in Hc3; [| ty_tac].
  eapply ND_ForallE with (t := TmAdd (TmVar 0) (TmVar 0)) in Hc3; [| ty_tac].
  cbn in Hc3.
  assert (Hs45 : muIPV_nd [TyN1] []
    (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))))
               (TmSucc (TmSucc (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0)))))).
  { eapply ipv_eq_trans; [exact Hs4 |].
    pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl eq_cong_succ_prv) as Hcs1.
    eapply ND_ForallE with (t := TmAdd (TmVar 0) (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) in Hcs1; [| ty_tac].
    eapply ND_ForallE with (t := TmSucc (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0))) in Hcs1; [| ty_tac].
    cbn in Hcs1. eapply ND_ImpE; [exact Hcs1 |].
    eapply ipv_eq_trans; [exact Hs5 |].
    pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl eq_cong_succ_prv) as Hcs2.
    eapply ND_ForallE with (t := TmAdd (TmVar 0) (TmAdd (TmVar 0) (TmVar 0))) in Hcs2; [| ty_tac].
    eapply ND_ForallE with (t := TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0)) in Hcs2; [| ty_tac].
    cbn in Hcs2. eapply ND_ImpE; [exact Hcs2 | exact Hc3]. }
  assert (Htail : muIPV_nd [TyN1] []
    (FmEq TyN1 (TmAdd (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) (TmSucc (TmVar 0)))
               (TmSucc (TmSucc (TmSucc (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0))))))).
  { eapply ipv_eq_trans; [exact Hs3 |].
    pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl eq_cong_succ_prv) as Hcs3.
    eapply ND_ForallE with (t := TmAdd (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) (TmVar 0)) in Hcs3; [| ty_tac].
    eapply ND_ForallE with (t := TmSucc (TmSucc (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0)))) in Hcs3; [| ty_tac].
    cbn in Hcs3. eapply ND_ImpE; [exact Hcs3 |].
    eapply ipv_eq_trans; [exact Hc2 | exact Hs45]. }
  eapply ipv_eq_trans; [| exact Htail].
  eapply ND_EqE with (s := TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0)))
    (t := TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0))))
    (phi := FmEq TyN1 (TmAdd (TmAdd (TmSucc (TmVar 1)) (TmSucc (TmVar 1))) (TmSucc (TmVar 1)))
                      (TmAdd (TmVar 0) (TmSucc (TmVar 1)))).
  - ty_tac.
  - exact Hdouble.
  - apply ND_EqI; ty_tac.
Qed.

Lemma norm_node_leaf_prv :
  muIPV_prv [TyPureTree]
    (FmEq TyN1 (TmNorm (TmNode TmLeaf (TmVar 0)))
               (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm (TmVar 0))))))))).
Proof.
  apply ipv_to_prv.
  pose proof (close2_nd TyPureTree TyPureTree _ eq_refl eq_refl norm_node_prv) as Hnn.
  eapply weaken_closed_list in Hnn; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmLeaf) in Hnn; [| ty_tac].
  eapply ND_ForallE with (t := TmVar 0) in Hnn; [| ty_tac].
  cbn in Hnn.
  assert (Hnl : muIPV_nd [TyPureTree] [] (FmEq TyN1 (TmNorm TmLeaf) (TmSucc (TmSucc (TmSucc TmZeroN1))))).
  { eapply ND_Weak with (rho := TyPureTree); [reflexivity |].
    apply prv_to_ipv; [ty_tac | exact norm_leaf_prv]. }
  (* 3 + x = x + 3 = Succ (Succ (Succ x)) *)
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_comm_prv) as Hc.
  eapply weaken_closed_list in Hc; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc TmZeroN1))) in Hc; [| ty_tac].
  eapply ND_ForallE with (t := TmNorm (TmVar 0)) in Hc; [| ty_tac].
  cbn in Hc.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_succ_r_prv) as Hs1.
  eapply weaken_closed_list in Hs1; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmNorm (TmVar 0)) in Hs1; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc (TmSucc TmZeroN1)) in Hs1; [| ty_tac].
  cbn in Hs1.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_succ_r_prv) as Hs2.
  eapply weaken_closed_list in Hs2; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmNorm (TmVar 0)) in Hs2; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc TmZeroN1) in Hs2; [| ty_tac].
  cbn in Hs2.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl add_succ_r_prv) as Hs3.
  eapply weaken_closed_list in Hs3; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmNorm (TmVar 0)) in Hs3; [| ty_tac].
  eapply ND_ForallE with (t := TmZeroN1) in Hs3; [| ty_tac].
  cbn in Hs3.
  pose proof (close1_nd TyN1 _ eq_refl add_zero_r_prv) as Hz.
  eapply weaken_closed_list in Hz; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmNorm (TmVar 0)) in Hz; [| ty_tac].
  cbn in Hz.
  assert (H3x : muIPV_nd [TyPureTree] []
    (FmEq TyN1 (TmAdd (TmSucc (TmSucc (TmSucc TmZeroN1))) (TmNorm (TmVar 0)))
               (TmSucc (TmSucc (TmSucc (TmNorm (TmVar 0))))))).
  { eapply ipv_eq_trans; [exact Hc |].
    eapply ipv_eq_trans; [exact Hs1 |].
    pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl eq_cong_succ_prv) as Hcs1.
    eapply weaken_closed_list in Hcs1; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := TmAdd (TmNorm (TmVar 0)) (TmSucc (TmSucc TmZeroN1))) in Hcs1; [| ty_tac].
    eapply ND_ForallE with (t := TmSucc (TmSucc (TmNorm (TmVar 0)))) in Hcs1; [| ty_tac].
    cbn in Hcs1. eapply ND_ImpE; [exact Hcs1 |].
    eapply ipv_eq_trans; [exact Hs2 |].
    pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl eq_cong_succ_prv) as Hcs2.
    eapply weaken_closed_list in Hcs2; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := TmAdd (TmNorm (TmVar 0)) (TmSucc TmZeroN1)) in Hcs2; [| ty_tac].
    eapply ND_ForallE with (t := TmSucc (TmNorm (TmVar 0))) in Hcs2; [| ty_tac].
    cbn in Hcs2. eapply ND_ImpE; [exact Hcs2 |].
    eapply ipv_eq_trans; [exact Hs3 |].
    pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl eq_cong_succ_prv) as Hcs3.
    eapply weaken_closed_list in Hcs3; [| ty_tac | reflexivity].
    eapply ND_ForallE with (t := TmAdd (TmNorm (TmVar 0)) TmZeroN1) in Hcs3; [| ty_tac].
    eapply ND_ForallE with (t := TmNorm (TmVar 0)) in Hcs3; [| ty_tac].
    cbn in Hcs3. eapply ND_ImpE; [exact Hcs3 | exact Hz]. }
  eapply ipv_eq_trans; [exact Hnn |].
  eapply ND_EqE with (s := TmAdd (TmSucc (TmSucc (TmSucc TmZeroN1))) (TmNorm (TmVar 0)))
    (t := TmSucc (TmSucc (TmSucc (TmNorm (TmVar 0)))))
    (phi := FmEq TyN1 (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm TmLeaf) (TmNorm (TmVar 1))))))
                      (TmSucc (TmSucc (TmSucc (TmVar 0))))).
  - ty_tac.
  - exact H3x.
  - eapply ND_EqE with (s := TmNorm TmLeaf) (t := TmSucc (TmSucc (TmSucc TmZeroN1)))
      (phi := FmEq TyN1 (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm TmLeaf) (TmNorm (TmVar 1))))))
                        (TmSucc (TmSucc (TmSucc (TmAdd (TmVar 0) (TmNorm (TmVar 1))))))).
    + ty_tac.
    + exact Hnl.
    + apply ND_EqI; ty_tac.
Qed.

Lemma norm_triple_succ_prv :
  muIPV_prv [TyN1]
    (FmEq TyN1
      (TmNorm (TmAdd (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmSucc (TmVar 0))))
      (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0)))))))))).
Proof.
  apply ipv_to_prv.
  set (A := TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0)).
  pose proof (prv_to_ipv [] _ triple_succ_eq_prv) as Hts.
  pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl (eq_cong_norm_prv TyN1 eq_refl)) as Hcn.
  eapply weaken_closed_list in Hcn; [| ty_tac | reflexivity].
  eapply ND_ForallE with (t := TmAdd (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmSucc (TmVar 0))) in Hcn; [| ty_tac].
  eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc A))) in Hcn; [| ty_tac].
  cbn in Hcn.
  assert (Hn0 : muIPV_nd [TyN1] []
    (FmEq TyN1 (TmNorm (TmAdd (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmSucc (TmVar 0))))
               (TmNorm (TmSucc (TmSucc (TmSucc A)))))).
  { eapply ND_ImpE; [exact Hcn | exact Hts]. }
  assert (Hn1 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmNorm (TmSucc (TmSucc (TmSucc A)))) (TmSucc (TmSucc (TmNorm (TmSucc (TmSucc A))))))).
  { apply norm_Succ_eq_nd; ty_tac. }
  assert (Hn2 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmNorm (TmSucc (TmSucc A))) (TmSucc (TmSucc (TmNorm (TmSucc A)))))).
  { apply norm_Succ_eq_nd; ty_tac. }
  assert (Hn3 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmNorm (TmSucc A)) (TmSucc (TmSucc (TmNorm A))))).
  { apply norm_Succ_eq_nd; ty_tac. }
  eapply ipv_eq_trans; [exact Hn0 |].
  eapply ipv_eq_trans; [exact Hn1 |].
  eapply ND_EqE with (s := TmNorm (TmSucc (TmSucc A))) (t := TmSucc (TmSucc (TmNorm (TmSucc A))))
    (phi := FmEq TyN1 (TmSucc (TmSucc (TmNorm (TmSucc (TmSucc A))))) (TmSucc (TmSucc (TmVar 0)))).
  - ty_tac.
  - exact Hn2.
  - eapply ND_EqE with (s := TmNorm (TmSucc A)) (t := TmSucc (TmSucc (TmNorm A)))
      (phi := FmEq TyN1 (TmSucc (TmSucc (TmNorm (TmSucc (TmSucc A))))) (TmSucc (TmSucc (TmSucc (TmSucc (TmVar 0)))))).
    + ty_tac.
    + exact Hn3.
    + apply ND_EqI; ty_tac.
Qed.

Lemma step_succ_ipv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))
           (FmImp (fm_subst0 (TmVar 0) spine_exists_fm)
                  (fm_subst0 (TmVar 1) spine_exists_fm))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [ty_tac |].
  apply ND_ImpI; [ty_tac |].
  cbn.
  eapply ND_ExistsE with (sigma := TyPureTree)
    (phi := FmAnd (FmPrec (TmVar 0) (TmAdd (TmAdd (TmVar 1) (TmVar 1)) (TmVar 1)))
                  (FmEq TyN1 (spine_len (TmVar 0)) (TmVar 1))).
  - ty_tac.
  - apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity].
  - simpl.
    set (G3 := [TyPureTree; TyN1; TyN1]).
    set (D3 := [FmAnd (FmPrec (TmVar 0) (TmAdd (TmAdd (TmVar 1) (TmVar 1)) (TmVar 1)))
                      (FmEq TyN1 (spine_len (TmVar 0)) (TmVar 1));
                FmEq TyN1 (TmVar 2) (TmSucc (TmVar 1));
                FmExists TyPureTree
                  (FmAnd (FmPrec (TmVar 0) (TmAdd (TmAdd (TmVar 2) (TmVar 2)) (TmVar 2)))
                         (FmEq TyN1 (spine_len (TmVar 0)) (TmVar 2)))]).
    assert (Hsucc_ex : muIPV_nd G3 D3
      (FmExists TyPureTree
        (FmAnd (FmPrec (TmVar 0) (TmAdd (TmAdd (TmSucc (TmVar 2)) (TmSucc (TmVar 2))) (TmSucc (TmVar 2))))
               (FmEq TyN1 (spine_len (TmVar 0)) (TmSucc (TmVar 2)))))).
    { eapply ND_ExistsI with (t := TmNode TmLeaf (TmVar 0)); [ty_tac | ty_tac |].
      cbn. apply ND_AndI.
      - unfold FmPrec.
        assert (Hprec_t : muIPV_nd G3 D3
          (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmAdd (TmAdd (TmVar 1) (TmVar 1)) (TmVar 1))))).
        { eapply ND_AndE1. apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]. }
        pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl succ6_le_mono_prv) as Hm6.
        eapply weaken_closed_list in Hm6; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmNorm (TmVar 0)) in Hm6; [| ty_tac].
        eapply ND_ForallE with (t := TmNorm (TmAdd (TmAdd (TmVar 1) (TmVar 1)) (TmVar 1))) in Hm6; [| ty_tac].
        cbn in Hm6. apply nd_from_nil_d in Hm6; [| ty_tac].
        assert (H6 := ND_ImpE _ _ _ _ _ _ Hm6 Hprec_t).
        pose proof (close1_nd TyPureTree _ eq_refl norm_node_leaf_prv) as Hnl.
        eapply weaken_closed_list in Hnl; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmVar 0) in Hnl; [| ty_tac].
        cbn in Hnl. apply nd_from_nil_d in Hnl; [| ty_tac].
        pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym1.
        eapply weaken_closed_list in Hsym1; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmNorm (TmNode TmLeaf (TmVar 0))) in Hsym1; [| ty_tac].
        eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm (TmVar 0)))))))) in Hsym1; [| ty_tac].
        cbn in Hsym1. apply nd_from_nil_d in Hsym1; [| ty_tac].
        pose proof (close1_nd TyN1 _ eq_refl norm_triple_succ_prv) as Hnt.
        eapply weaken_closed_list in Hnt; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmVar 1) in Hnt; [| ty_tac].
        cbn in Hnt. apply nd_from_nil_d in Hnt; [| ty_tac].
        pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym2.
        eapply weaken_closed_list in Hsym2; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmNorm (TmAdd (TmAdd (TmSucc (TmVar 1)) (TmSucc (TmVar 1))) (TmSucc (TmVar 1)))) in Hsym2; [| ty_tac].
        eapply ND_ForallE with (t := TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm (TmAdd (TmAdd (TmVar 1) (TmVar 1)) (TmVar 1))))))))) in Hsym2; [| ty_tac].
        cbn in Hsym2. apply nd_from_nil_d in Hsym2; [| ty_tac].
        eapply ND_EqE with
          (s := TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm (TmAdd (TmAdd (TmVar 1) (TmVar 1)) (TmVar 1)))))))))
          (t := TmNorm (TmAdd (TmAdd (TmSucc (TmVar 1)) (TmSucc (TmVar 1))) (TmSucc (TmVar 1))))
          (phi := FmSub TyN1 TyN1 (TmNorm (TmNode TmLeaf (TmVar 1))) (TmVar 0)).
        + ty_tac.
        + eapply ND_ImpE; [exact Hsym2 | exact Hnt].
        + eapply ND_EqE with
            (s := TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm (TmVar 0))))))))
            (t := TmNorm (TmNode TmLeaf (TmVar 0)))
            (phi := FmSub TyN1 TyN1 (TmVar 0)
              (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm (TmAdd (TmAdd (TmVar 2) (TmVar 2)) (TmVar 2)))))))))).
          * ty_tac.
          * eapply ND_ImpE; [exact Hsym1 | exact Hnl].
          * exact H6.
      - pose proof (close2_nd TyPureTree TyPureTree _ eq_refl eq_refl spine_len_node) as Hsn.
        eapply weaken_closed_list in Hsn; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmLeaf) in Hsn; [| ty_tac].
        eapply ND_ForallE with (t := TmVar 0) in Hsn; [| ty_tac].
        cbn in Hsn. apply nd_from_nil_d in Hsn; [| ty_tac].
        pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl eq_cong_succ_prv) as Hcs.
        eapply weaken_closed_list in Hcs; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := spine_len (TmVar 0)) in Hcs; [| ty_tac].
        eapply ND_ForallE with (t := TmVar 1) in Hcs; [| ty_tac].
        cbn in Hcs. apply nd_from_nil_d in Hcs; [| ty_tac].
        eapply ipv_eq_trans; [exact Hsn |].
        eapply ND_ImpE; [exact Hcs | eapply ND_AndE2; apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]]. }
    eapply ND_EqE with (s := TmSucc (TmVar 1)) (t := TmVar 2)
      (phi := FmExists TyPureTree
        (FmAnd (FmPrec (TmVar 0) (TmAdd (TmAdd (TmVar 1) (TmVar 1)) (TmVar 1)))
               (FmEq TyN1 (spine_len (TmVar 0)) (TmVar 1)))).
    + ty_tac.
    + pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
      eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
      eapply ND_ForallE with (t := TmVar 2) in Hsym; [| ty_tac].
      eapply ND_ForallE with (t := TmSucc (TmVar 1)) in Hsym; [| ty_tac].
      cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
      eapply ND_ImpE; [exact Hsym | apply ND_Hyp; [reflexivity | ty_tac | right; left; reflexivity]].
    + exact Hsucc_ex.
Qed.

Lemma exhaust_n1_ipv :
  muIPV_prv [TyN1]
    (FmOr
      (FmEq TyN1 (TmVar 0) TmZeroN1)
      (FmBExistsSub TyN1 (unfold_mu FN1) (TmOut (TmVar 0))
        (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))))).
Proof.
  apply ipv_to_prv.
  assert (Hex : muIPV_nd [TyN1] []
    (FmOr
      (FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
        (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0))))
      (FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
        (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0)))))).
  { apply ND_Ax; [ty_tac | apply Ax_D3_Exhaust with (sigma := TyOne) (tau := TyN1); ty_tac]. }
  eapply ND_OrE; [exact Hex | |].
  - unfold FmBExistsSub.
    eapply ND_ExistsE with (sigma := TyOne)
      (phi := FmAnd (FmSub TyOne (TySum TyOne TyN1) (TmVar 0) (TmOut (TmVar 1)))
                    (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0)))).
    + ty_tac.
    + apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity].
    + simpl. apply ND_OrI1; [ty_tac |].
      set (G2 := [TyOne; TyN1]).
      set (D2 := [FmAnd (FmSub TyOne (TySum TyOne TyN1) (TmVar 0) (TmOut (TmVar 1)))
                        (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0)));
                  FmOr (FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 1))
                         (FmEq (TySum TyOne TyN1) (TmOut (TmVar 2)) (TmInl TyOne TyN1 (TmVar 0))))
                       (FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 1))
                         (FmEq (TySum TyOne TyN1) (TmOut (TmVar 2)) (TmInr TyOne TyN1 (TmVar 0))))]).
      assert (Hu : muIPV_nd G2 D2 (FmEq TyOne (TmVar 0) TmUnit)).
      { apply ND_Ax; [ty_tac | apply Ax_D1_One; ty_tac]. }
      assert (Hout : muIPV_nd G2 D2 (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 TmUnit))).
      { eapply ND_EqE with (s := TmVar 0) (t := TmUnit)
          (phi := FmEq (TySum TyOne TyN1) (TmOut (TmVar 2)) (TmInl TyOne TyN1 (TmVar 0))).
        - ty_tac.
        - exact Hu.
        - eapply ND_AndE2. apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity]. }
      assert (Heta : muIPV_nd G2 D2 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmVar 1))).
      { apply ND_Ax; [ty_tac | apply Ax_D4_Eta with (F := FN1); ty_tac]. }
      eapply ND_EqE with (s := TmOut (TmVar 1)) (t := TmInl TyOne TyN1 TmUnit)
        (phi := FmEq TyN1 (TmVar 2) (TmIn FN1 (TmVar 0))).
      * ty_tac.
      * exact Hout.
      * pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
        eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmIn FN1 (TmOut (TmVar 1))) in Hsym; [| ty_tac].
        eapply ND_ForallE with (t := TmVar 1) in Hsym; [| ty_tac].
        cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
        eapply ND_ImpE; [exact Hsym | exact Heta].
  - unfold FmBExistsSub.
    eapply ND_ExistsE with (sigma := TyN1)
      (phi := FmAnd (FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (TmOut (TmVar 1)))
                    (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0)))).
    + ty_tac.
    + apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity].
    + simpl. apply ND_OrI2; [ty_tac |].
      eapply ND_ExistsI with (t := TmVar 0); [ty_tac | ty_tac |].
      cbn. apply ND_AndI.
      * eapply ND_AndE1. apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity].
      * set (G2 := [TyN1; TyN1]).
        set (D2 := [FmAnd (FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (TmOut (TmVar 1)))
                          (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0)));
                    FmOr (FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 1))
                           (FmEq (TySum TyOne TyN1) (TmOut (TmVar 2)) (TmInl TyOne TyN1 (TmVar 0))))
                         (FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 1))
                           (FmEq (TySum TyOne TyN1) (TmOut (TmVar 2)) (TmInr TyOne TyN1 (TmVar 0))))]).
        assert (Heta : muIPV_nd G2 D2 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmVar 1))).
        { apply ND_Ax; [ty_tac | apply Ax_D4_Eta with (F := FN1); ty_tac]. }
        eapply ND_EqE with (s := TmOut (TmVar 1)) (t := TmInr TyOne TyN1 (TmVar 0))
          (phi := FmEq TyN1 (TmVar 2) (TmIn FN1 (TmVar 0))).
        -- ty_tac.
        -- eapply ND_AndE2. apply ND_Hyp; [reflexivity | ty_tac | left; reflexivity].
        -- pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl n1_eq_sym_prv) as Hsym.
           eapply weaken_closed_list in Hsym; [| ty_tac | reflexivity].
           eapply ND_ForallE with (t := TmIn FN1 (TmOut (TmVar 1))) in Hsym; [| ty_tac].
           eapply ND_ForallE with (t := TmVar 1) in Hsym; [| ty_tac].
           cbn in Hsym. apply nd_from_nil_d in Hsym; [| ty_tac].
           eapply ND_ImpE; [exact Hsym | exact Heta].
Qed.

(* Hilbert combinators for [IS12] *)
Lemma h_imp_trans : forall m Ax G A B C,
  wf_fm G A -> wf_fm G B -> wf_fm G C ->
  hilbert_prv m Ax G (FmImp A B) ->
  hilbert_prv m Ax G (FmImp B C) ->
  hilbert_prv m Ax G (FmImp A C).
Proof.
  intros m Ax G A B C Ha Hb Hc Hab Hbc.
  assert (Habc : hilbert_prv m Ax G (FmImp A (FmImp B C))).
  { eapply H_MP; [apply H_K; [constructor; [exact Hb | exact Hc] | exact Ha] | exact Hbc]. }
  assert (Hs : hilbert_prv m Ax G (FmImp (FmImp A (FmImp B C)) (FmImp (FmImp A B) (FmImp A C)))).
  { apply H_S; assumption. }
  eapply H_MP; [eapply H_MP; [exact Hs | exact Habc] | exact Hab].
Qed.

Lemma h_imp_swap : forall m Ax G A B C,
  wf_fm G A -> wf_fm G B -> wf_fm G C ->
  hilbert_prv m Ax G (FmImp A (FmImp B C)) ->
  hilbert_prv m Ax G (FmImp B (FmImp A C)).
Proof.
  intros m Ax G A B C Ha Hb Hc Hp.
  assert (H1 : hilbert_prv m Ax G (FmImp (FmImp A B) (FmImp A C))).
  { eapply H_MP; [apply H_S; assumption | exact Hp]. }
  eapply h_imp_trans; [exact Hb | constructor; [exact Ha | exact Hb] | constructor; [exact Ha | exact Hc] | | exact H1].
  apply H_K; assumption.
Qed.

Lemma lift_ipv_is12 : forall G phi,
  muIPV_prv G phi ->
  hilbert_prv Intuitionistic (muISi2_sub_axiom 1) G phi.
Proof.
  intros G phi Hp.
  eapply hilbert_lift_ax; [| exact Hp].
  intros G0 psi Hax. apply Ax_ISi2Sub_Base. exact Hax.
Qed.

Theorem tree_with_spine_exists :
  fp_prv __fp_is12 [TyN1]
    (FmBExistsPrec TyPureTree (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0))
      (FmEq TyN1 (spine_len (TmVar 0)) (TmVar 1))).
Proof.
  simpl.
  change (FmBExistsPrec TyPureTree (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0))
           (FmEq TyN1 (spine_len (TmVar 0)) (TmVar 1))) with spine_exists_fm.
  set (IH := ind_hyp_ante Intuitionistic TyN1 spine_exists_fm).
  set (Ax := muISi2_sub_axiom 1).
  assert (Hstep_raw : hilbert_prv Intuitionistic Ax [TyN1; TyN1]
    (FmImp IH spine_exists_fm)).
  { set (E0 := FmEq TyN1 (TmVar 0) TmZeroN1).
    set (E1 := FmBExistsSub TyN1 (unfold_mu FN1) (TmOut (TmVar 0))
                 (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))).
    assert (Hex : hilbert_prv Intuitionistic Ax [TyN1; TyN1] (FmOr E0 E1)).
    { apply lift_ipv_is12. apply ipv_to_prv.
      pose proof (close1_nd TyN1 _ eq_refl exhaust_n1_ipv) as Hx.
      eapply weaken_closed_list in Hx; [| ty_tac | reflexivity].
      eapply ND_ForallE with (t := TmVar 0) in Hx; [| ty_tac].
      cbn in Hx. exact Hx. }
    assert (HC0 : hilbert_prv Intuitionistic Ax [TyN1; TyN1]
      (FmImp E0 (FmImp IH spine_exists_fm))).
    { assert (Hz : hilbert_prv Intuitionistic Ax [TyN1; TyN1] (FmImp E0 spine_exists_fm)).
      { apply lift_ipv_is12. apply ipv_to_prv.
        pose proof (close1_nd TyN1 _ eq_refl step_zero_ipv) as Hsz.
        eapply weaken_closed_list in Hsz; [| ty_tac | reflexivity].
        eapply ND_ForallE with (t := TmVar 0) in Hsz; [| ty_tac].
        cbn in Hsz. exact Hsz. }
      eapply h_imp_trans; [ty_tac | ty_tac | constructor; ty_tac | exact Hz |].
      apply H_K; ty_tac. }
    assert (HC1 : hilbert_prv Intuitionistic Ax [TyN1; TyN1]
      (FmImp E1 (FmImp IH spine_exists_fm))).
    { unfold E1, FmBExistsSub.
      apply H_ExistsElim.
      (* Context: [TyN1; TyN1; TyN1], k = Var 0, x = Var 1, n = Var 2 *)
      set (G3 := [TyN1; TyN1; TyN1]).
      set (Hsub := FmSub TyN1 (unfold_mu FN1) (TmVar 0) (TmOut (TmVar 1))).
      set (Heq := FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))).
      set (A := FmAnd Hsub Heq).
      set (B := fm_shift IH).
      set (C := fm_subst0 (TmVar 0) spine_exists_fm).
      set (D := fm_shift spine_exists_fm).
      change (fm_shift (FmImp IH spine_exists_fm)) with (FmImp B D).
      assert (P1 : hilbert_prv Intuitionistic Ax G3 (FmImp A (FmImp B C))).
      { assert (Hfe : hilbert_prv Intuitionistic Ax G3 (FmImp B (FmImp Hsub C))).
        { unfold B, IH. simpl.
          change (FmImp Hsub C)
            with (fm_subst0 (TmVar 0)
                   (FmImp (FmSub TyN1 (unfold_mu FN1) (TmVar 0) (TmOut (TmVar 2)))
                          (fm_ren (up_ren S) spine_exists_fm))).
          eapply H_ForallElim; [ty_tac | ty_tac]. }
        eapply h_imp_trans; [ty_tac | ty_tac | constructor; ty_tac | |].
        - apply H_AndE1; ty_tac.
        - eapply h_imp_swap; [ty_tac | ty_tac | ty_tac | exact Hfe]. }
      assert (P2 : hilbert_prv Intuitionistic Ax G3 (FmImp A (FmImp C D))).
      { assert (Hss : hilbert_prv Intuitionistic Ax G3 (FmImp Heq (FmImp C D))).
        { apply lift_ipv_is12. apply ipv_to_prv.
          pose proof (close2_nd TyN1 TyN1 _ eq_refl eq_refl step_succ_ipv) as Hss.
          eapply weaken_closed_list in Hss; [| ty_tac | reflexivity].
          eapply ND_ForallE with (t := TmVar 1) in Hss; [| ty_tac].
          eapply ND_ForallE with (t := TmVar 0) in Hss; [| ty_tac].
          cbn in Hss. exact Hss. }
        eapply h_imp_trans; [ty_tac | ty_tac | constructor; ty_tac | | exact Hss].
        apply H_AndE2; ty_tac. }
      assert (H_BAC : hilbert_prv Intuitionistic Ax G3 (FmImp B (FmImp A C))).
      { eapply h_imp_swap; [ty_tac | ty_tac | ty_tac | exact P1]. }
      assert (H_AC_AD : hilbert_prv Intuitionistic Ax G3 (FmImp (FmImp A C) (FmImp A D))).
      { eapply H_MP; [apply H_S; ty_tac | exact P2]. }
      assert (H_BAD : hilbert_prv Intuitionistic Ax G3 (FmImp B (FmImp A D))).
      { eapply h_imp_trans; [ty_tac | constructor; ty_tac | constructor; ty_tac | exact H_BAC | exact H_AC_AD]. }
      eapply h_imp_swap; [ty_tac | ty_tac | ty_tac | exact H_BAD]. }
    eapply H_MP; [eapply H_MP; [eapply H_MP; [apply H_OrE; ty_tac | exact HC0] | exact HC1] | exact Hex]. }
  assert (Hstep : hilbert_prv Intuitionistic Ax [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)) (FmImp IH spine_exists_fm))).
  { eapply H_MP; [apply H_K; [constructor; ty_tac | ty_tac] | exact Hstep_raw]. }
  assert (Hall : hilbert_prv Intuitionistic Ax [TyN1]
    (FmBForallSub TyN1 TyN1 (TmVar 0) (FmImp IH spine_exists_fm))).
  { unfold FmBForallSub.
    eapply H_MP; [| apply H_Top; reflexivity].
    eapply H_ForallGen; [reflexivity | constructor |].
    simpl.
    eapply H_MP; [apply H_K; [constructor; [ty_tac | constructor; ty_tac] | constructor] | exact Hstep]. }
  assert (Hind_res : hilbert_prv Intuitionistic Ax [TyN1]
    (FmBForallSub TyN1 TyN1 (TmVar 0) spine_exists_fm)).
  { eapply H_MP; [| exact Hall].
    apply H_Ax.
    change (SubInd_fm Intuitionistic TyN1 TyN1 (TmVar 0) spine_exists_fm)
      with (SubInd_fm Intuitionistic TyN1 TyN1 (TmVar 0) spine_exists_fm).
    apply Ax_ISi2Sub_Ind;
      [reflexivity
      | ty_tac
      | unfold spine_exists_fm; ty_tac
      | apply SPP_BExistsPrec; apply SPP_FromPrevSigma; apply SPP_Zero; ty_tac]. }
  assert (Hrefl : hilbert_prv Intuitionistic Ax [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0))).
  { apply lift_ipv_is12. apply ipv_to_prv. apply sub_refl_nd; ty_tac. }
  assert (Hinst : hilbert_prv Intuitionistic Ax [TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0)) spine_exists_fm)).
  { eapply H_MP; [| exact Hind_res].
    change (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0)) spine_exists_fm)
      with (fm_subst0 (TmVar 0) (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)) spine_exists_fm)).
    eapply H_ForallElim; [ty_tac | ty_tac]. }
  eapply H_MP; [exact Hinst | exact Hrefl].
Qed.


