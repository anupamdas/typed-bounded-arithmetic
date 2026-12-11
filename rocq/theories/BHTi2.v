(** * BHTi2 (Section 7.3):
      The Theories [\mu T^i_2]: Exponential-Step Induction, Lexicographic Minimality,
      and Buss's Interleaving Hierarchy (Definition 7.7, Theorem 7.8(a)-(c), Remark 7.9).

    100% Constructive, Axiom-Free Rocq Mechanisation. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Export BHSi2.

(* ========================================================================= *)
(** ** Part 3A: [\mu\mathsf{IPV}] Recursion & Discrete Total-Order Theory of
       [\mathsf{TmDyadicSucc}], [\mathsf{TmDyadicLe}], Predecessor, and Definition 7.7 *)
(* ========================================================================= *)

Lemma tm_ren_True_local : forall xi, tm_ren xi TmTrue = TmTrue.
Proof. reflexivity. Qed.

Lemma tm_ren_False_local : forall xi, tm_ren xi TmFalse = TmFalse.
Proof. reflexivity. Qed.

(** *** Generic [\mathsf{TmCase}(\mathsf{TmOut}\;\ell, \dots)] Reductions on Lists *)

Lemma case_out_list_nil_nd : forall G Delta tau sigma t_nil t_cons,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type (TyOne :: G) t_nil sigma ->
  has_type (TyProd tau (TyList tau) :: G) t_cons sigma ->
  muIPV_nd G Delta
    (FmEq sigma (TmCase (TmOut (TmNil tau)) t_nil t_cons)
                (tm_subst0 TmUnit t_nil)).
Proof.
  intros G Delta tau sigma t_nil t_cons Htau HDel Hnil Hcons.
  pose proof (has_type_wf_ctx _ _ _ Hnil) as Hc1; unfold wf_ctx in Hc1; simpl in Hc1.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (HcP : is_closed (TyProd tau (TyList tau)) = true) by (apply is_closed_Prod; auto).
  assert (Hinl : has_type G (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inl; [exact HcP | apply T_Unit; exact Hc1]).
  assert (Hout : muIPV_nd G Delta
                   (FmEq (unfold_mu (FList tau))
                         (TmOut (TmNil tau))
                         (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G (FList tau) _ HcL Hinl)]).
  rewrite unfold_mu_FList in Hout.
  assert (Hf_case : has_type (TySum TyOne (TyProd tau (TyList tau)) :: G)
                      (TmCase (TmVar 0) (tm_ren (up_ren S) t_nil) (tm_ren (up_ren S) t_cons)) sigma).
  { eapply T_Case.
    - apply T_Var; [apply wf_ctx_cons; [apply is_closed_Sum; auto | exact Hc1] | reflexivity].
    - apply (has_type_ren (TyOne :: G) _ (up_ren S) t_nil sigma Hnil);
        [apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [apply is_closed_Sum; auto | exact Hc1]]
        | intros [|k] ty Hk; exact Hk].
    - apply (has_type_ren (TyProd tau (TyList tau) :: G) _ (up_ren S) t_cons sigma Hcons);
        [apply wf_ctx_cons; [exact HcP | apply wf_ctx_cons; [apply is_closed_Sum; auto | exact Hc1]]
        | intros [|k] ty Hk; exact Hk]. }
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd tau (TyList tau))) sigma _ _ _ Hf_case Hout) as Hc.
  unfold tm_subst0 in Hc at 1 2; cbn [tm_subst scons] in Hc.
  assert (Hr1 : tm_subst (up_tm (scons (TmOut (TmNil tau)) TmVar)) (tm_ren (up_ren S) t_nil) = t_nil)
    by (rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  assert (Hr2 : tm_subst (up_tm (scons (TmOut (TmNil tau)) TmVar)) (tm_ren (up_ren S) t_cons) = t_cons)
    by (rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  assert (Hr3 : tm_subst (up_tm (scons (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) TmVar)) (tm_ren (up_ren S) t_nil) = t_nil)
    by (rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  assert (Hr4 : tm_subst (up_tm (scons (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) TmVar)) (tm_ren (up_ren S) t_cons) = t_cons)
    by (rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  rewrite Hr1, Hr2, Hr3, Hr4 in Hc.
  eapply ipv_eq_trans; [exact Hc |].
  apply ND_Ax; [exact HDel | apply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd tau (TyList tau)) sigma TmUnit t_nil t_cons HcP (T_Unit G Hc1) Hnil Hcons)].
Qed.

Lemma case_out_list_cons_nd : forall G Delta tau sigma a w t_nil t_cons,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  has_type (TyOne :: G) t_nil sigma ->
  has_type (TyProd tau (TyList tau) :: G) t_cons sigma ->
  muIPV_nd G Delta
    (FmEq sigma (TmCase (TmOut (TmCons tau a w)) t_nil t_cons)
                (tm_subst0 (TmPair a w) t_cons)).
Proof.
  intros G Delta tau sigma a w t_nil t_cons Htau HDel Ha Hw Hnil Hcons.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (HcP : is_closed (TyProd tau (TyList tau)) = true) by (apply is_closed_Prod; auto).
  assert (Hinr : has_type G (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | apply T_Pair; auto]).
  assert (Hout : muIPV_nd G Delta
                   (FmEq (unfold_mu (FList tau))
                         (TmOut (TmCons tau a w))
                         (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G (FList tau) _ HcL Hinr)]).
  rewrite unfold_mu_FList in Hout.
  assert (Hf_case : has_type (TySum TyOne (TyProd tau (TyList tau)) :: G)
                      (TmCase (TmVar 0) (tm_ren (up_ren S) t_nil) (tm_ren (up_ren S) t_cons)) sigma).
  { eapply T_Case.
    - apply T_Var; [apply wf_ctx_cons; [apply is_closed_Sum; auto | exact Hctx] | reflexivity].
    - apply (has_type_ren (TyOne :: G) _ (up_ren S) t_nil sigma Hnil);
        [apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [apply is_closed_Sum; auto | exact Hctx]]
        | intros [|k] ty Hk; exact Hk].
    - apply (has_type_ren (TyProd tau (TyList tau) :: G) _ (up_ren S) t_cons sigma Hcons);
        [apply wf_ctx_cons; [exact HcP | apply wf_ctx_cons; [apply is_closed_Sum; auto | exact Hctx]]
        | intros [|k] ty Hk; exact Hk]. }
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd tau (TyList tau))) sigma _ _ _ Hf_case Hout) as Hc.
  unfold tm_subst0 in Hc at 1 2; cbn [tm_subst scons] in Hc.
  assert (Hr1 : tm_subst (up_tm (scons (TmOut (TmCons tau a w)) TmVar)) (tm_ren (up_ren S) t_nil) = t_nil)
    by (rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  assert (Hr2 : tm_subst (up_tm (scons (TmOut (TmCons tau a w)) TmVar)) (tm_ren (up_ren S) t_cons) = t_cons)
    by (rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  assert (Hr3 : tm_subst (up_tm (scons (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) TmVar)) (tm_ren (up_ren S) t_nil) = t_nil)
    by (rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  assert (Hr4 : tm_subst (up_tm (scons (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) TmVar)) (tm_ren (up_ren S) t_cons) = t_cons)
    by (rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  rewrite Hr1, Hr2, Hr3, Hr4 in Hc.
  eapply ipv_eq_trans; [exact Hc |].
  apply ND_Ax; [exact HDel | apply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd tau (TyList tau)) sigma (TmPair a w) t_nil t_cons eq_refl (T_Pair _ _ _ _ _ Ha Hw) Hnil Hcons)].
Qed.

(** *** ND Wrappers & Norm Bound for [\mathsf{TmDyadicSucc}] *)

Lemma dyadic_succ_nil_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmDyadicSucc (TmNil TyTwo))
               (TmCons TyTwo TmFalse (TmNil TyTwo))).
Proof.
  intros G Delta Hctx HDel.
  pose proof (hilbert_weaken_nil Intuitionistic _ G _ Hctx dyadic_succ_nil_prv) as Hw.
  cbn [fm_ren] in Hw; rewrite tm_ren_DyadicSucc in Hw.
  change (tm_ren (fun x => length G + x) (TmNil TyTwo)) with (TmNil TyTwo) in Hw.
  change (tm_ren (fun x => length G + x) (TmCons TyTwo TmFalse (TmNil TyTwo)))
    with (TmCons TyTwo TmFalse (TmNil TyTwo)) in Hw.
  apply prv_to_ipv; [exact HDel | exact Hw].
Qed.

Lemma dyadic_succ_bit0_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmDyadicSucc (TmCons TyTwo TmFalse w))
               (TmCons TyTwo TmTrue w)).
Proof.
  intros G Delta w HDel Hw.
  pose proof (ipv_inst1 G Delta TyW2 w _ HDel Hw dyadic_succ_bit0_prv) as H.
  cbn [fm_subst] in H; rewrite tm_subst_DyadicSucc in H.
  change (tm_subst (scons w TmVar) (TmCons TyTwo TmFalse (TmVar 0))) with (TmCons TyTwo TmFalse w) in H.
  change (tm_subst (scons w TmVar) (TmCons TyTwo TmTrue (TmVar 0))) with (TmCons TyTwo TmTrue w) in H.
  exact H.
Qed.

Lemma dyadic_succ_bit1_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmDyadicSucc (TmCons TyTwo TmTrue w))
               (TmCons TyTwo TmFalse (TmDyadicSucc w))).
Proof.
  intros G Delta w HDel Hw.
  pose proof (ipv_inst1 G Delta TyW2 w _ HDel Hw dyadic_succ_bit1_prv) as H.
  cbn [fm_subst] in H; rewrite !tm_subst_DyadicSucc in H.
  change (tm_subst (scons w TmVar) (TmCons TyTwo TmTrue (TmVar 0))) with (TmCons TyTwo TmTrue w) in H.
  change (tm_subst (scons w TmVar) (TmCons TyTwo TmFalse (TmDyadicSucc (TmVar 0))))
    with (TmCons TyTwo TmFalse (TmDyadicSucc (tm_subst (scons w TmVar) (TmVar 0)))) in H.
  cbn [tm_subst scons] in H; exact H.
Qed.

Local Opaque TmDyadicSucc.

Lemma dyadic_succ_norm_le_nd : forall G Delta u,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (TmDyadicSucc u)) (TmAdd (nat_tally 5) (TmNorm u))).
Proof.
  intros G Delta u HDel Hu.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (phi := FmSub TyN1 TyN1 (TmNorm (TmDyadicSucc (TmVar 0))) (TmAdd (nat_tally 5) (TmNorm (TmVar 0)))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi; apply WF_Sub;
      [ eapply T_Norm; apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply T_Add; [apply has_type_nat_tally; apply wf_ctx_cons; auto | eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] ]. }
  assert (Hsub0 : forall t, fm_subst0 t phi = FmSub TyN1 TyN1 (TmNorm (TmDyadicSucc t)) (TmAdd (nat_tally 5) (TmNorm t))).
  { intro t; unfold phi, fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_DyadicSucc;
      cbn [tm_subst scons]; replace (tm_subst (scons t TmVar) (nat_tally 5)) with (nat_tally 5) by reflexivity; reflexivity. }
  rewrite <- (Hsub0 u).
  apply (ipv_list_ind_nd G Delta TyTwo u phi eq_refl HDel Hu Hwphi (D0_Sub _ _ _ _)).
  - rewrite (Hsub0 (TmNil TyTwo)).
    pose proof (dyadic_succ_nil_nd G Delta Hctx HDel) as Hsnil.
    assert (Hf_n : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G Delta TyW2 TyN1 _ _ _ Hf_n Hsnil) as Hn1; unfold tm_subst0 in Hn1; cbn [tm_subst scons] in Hn1.
    pose proof (norm_ConsW2_eq_nd G Delta TmFalse (TmNil TyTwo) HDel (has_type_False G Hctx) (has_type_Nil G TyTwo eq_refl Hctx)) as Hn2.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn1 | exact Hn2] |].
    apply sub_refl_nd; [reflexivity | exact HDel | apply T_Add; [apply has_type_nat_tally; auto | eapply T_Norm; apply has_type_Nil; auto]].
  - set (G2 := TyW2 :: TyTwo :: G).
    assert (Hctx2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
    set (D2 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor;
        [ apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hctx2); intros [|k] ty Hk; exact Hk
        | repeat (apply Forall_map_fm_shift; auto) ]. }
    assert (Hb : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hw : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (HIH : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmDyadicSucc (TmVar 0))) (TmAdd (nat_tally 5) (TmNorm (TmVar 0))))).
    { assert (H0 : muIPV_nd G2 D2 (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      unfold phi in H0; cbn [fm_ren tm_ren] in H0; rewrite tm_ren_DyadicSucc in H0; cbn [tm_ren up_ren] in H0; exact H0. }
    assert (Hstep_eq : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
      FmSub TyN1 TyN1 (TmNorm (TmDyadicSucc (TmCons TyTwo (TmVar 1) (TmVar 0))))
                      (TmAdd (nat_tally 5) (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))))).
    { unfold phi; cbn [fm_subst tm_subst scons]; rewrite tm_subst_DyadicSucc; cbn [tm_subst scons]; reflexivity. }
    rewrite Hstep_eq.
    assert (Hf_n : has_type (TyW2 :: G2) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    eapply ND_OrE; [apply two_exhaust_nd; [exact HD2 | exact Hb] | |].
    + (* TmVar 1 = TmFalse: succ(ff :: w) = tt :: w, norm = 5 + ||w|| <= 5 + (5 + ||w||) *)
      set (D3 := FmEq TyTwo (TmVar 1) TmFalse :: D2).
      assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_False; auto] | exact HD2]).
      assert (Hf_sc : has_type (TyTwo :: G2) (TmNorm (TmDyadicSucc (TmCons TyTwo (TmVar 0) (TmVar 1)))) TyN1)
        by (eapply T_Norm; apply has_type_DyadicSucc, has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (ipv_eq_cong G2 D3 TyTwo TyN1 _ (TmVar 1) TmFalse Hf_sc
                    (ND_Hyp _ _ G2 D3 _ Hctx2 HD3 (or_introl eq_refl))) as Hc1.
      unfold tm_subst0 in Hc1; cbn [tm_subst scons] in Hc1; rewrite !tm_subst_DyadicSucc in Hc1;
        change (tm_subst (scons (TmVar 1) TmVar) (TmCons TyTwo (TmVar 0) (TmVar 1))) with (TmCons TyTwo (TmVar 1) (TmVar 0)) in Hc1;
        change (tm_subst (scons TmFalse TmVar) (TmCons TyTwo (TmVar 0) (TmVar 1))) with (TmCons TyTwo TmFalse (TmVar 0)) in Hc1.
      pose proof (ipv_eq_cong G2 D3 TyW2 TyN1 _ _ _ Hf_n (dyadic_succ_bit0_nd G2 D3 (TmVar 0) HD3 Hw)) as Hc2.
      unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2.
      pose proof (norm_ConsW2_eq_nd G2 D3 TmTrue (TmVar 0) HD3 (has_type_True G2 Hctx2) Hw) as Hn_tt.
      pose proof (norm_ConsW2_eq_nd G2 D3 (TmVar 1) (TmVar 0) HD3 Hb Hw) as Hn_bw.
      eapply ipv_sub_eq_l;
        [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hc2 | eapply ipv_eq_trans; [exact Hn_tt | apply ipv_eq_sym; exact Hn_bw]]]
        | apply ipv_le_add_l_nd; [exact HD3 | apply has_type_nat_tally; exact Hctx2 | eapply T_Norm; apply has_type_Cons; auto] ].
    + (* TmVar 1 = TmTrue: succ(tt :: w) = ff :: succ(w), norm = 5 + ||succ w|| <= 5 + (5 + ||w||) = 5 + ||tt :: w|| *)
      set (D3 := FmEq TyTwo (TmVar 1) TmTrue :: D2).
      assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_True; auto] | exact HD2]).
      assert (Hf_sc : has_type (TyTwo :: G2) (TmNorm (TmDyadicSucc (TmCons TyTwo (TmVar 0) (TmVar 1)))) TyN1)
        by (eapply T_Norm; apply has_type_DyadicSucc, has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (ipv_eq_cong G2 D3 TyTwo TyN1 _ (TmVar 1) TmTrue Hf_sc
                    (ND_Hyp _ _ G2 D3 _ Hctx2 HD3 (or_introl eq_refl))) as Hc1.
      unfold tm_subst0 in Hc1; cbn [tm_subst scons] in Hc1; rewrite !tm_subst_DyadicSucc in Hc1;
        change (tm_subst (scons (TmVar 1) TmVar) (TmCons TyTwo (TmVar 0) (TmVar 1))) with (TmCons TyTwo (TmVar 1) (TmVar 0)) in Hc1;
        change (tm_subst (scons TmTrue TmVar) (TmCons TyTwo (TmVar 0) (TmVar 1))) with (TmCons TyTwo TmTrue (TmVar 0)) in Hc1.
      pose proof (ipv_eq_cong G2 D3 TyW2 TyN1 _ _ _ Hf_n (dyadic_succ_bit1_nd G2 D3 (TmVar 0) HD3 Hw)) as Hc2.
      unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2.
      pose proof (norm_ConsW2_eq_nd G2 D3 TmFalse (TmDyadicSucc (TmVar 0)) HD3
                    (has_type_False G2 Hctx2) (has_type_DyadicSucc _ _ Hw)) as Hn_ff.
      pose proof (norm_ConsW2_eq_nd G2 D3 (TmVar 1) (TmVar 0) HD3 Hb Hw) as Hn_bw.
      assert (Hf_add : has_type (TyN1 :: G2) (TmAdd (nat_tally 5) (TmVar 0)) TyN1)
        by (apply T_Add; [apply has_type_nat_tally; apply wf_ctx_cons; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (ipv_eq_cong G2 D3 TyN1 TyN1 _ _ _ Hf_add Hn_bw) as Hn_rhs; unfold tm_subst0 in Hn_rhs; cbn [tm_subst scons] in Hn_rhs;
        change (tm_subst (scons (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) TmVar) (nat_tally 5)) with (nat_tally 5) in Hn_rhs;
        change (tm_subst (scons (TmAdd (nat_tally 5) (TmNorm (TmVar 0))) TmVar) (nat_tally 5)) with (nat_tally 5) in Hn_rhs.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hc2 | exact Hn_ff]] |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hn_rhs |].
      apply ipv_add_le_mono_nd;
        [ apply sub_refl_nd; [reflexivity | exact HD3 | apply has_type_nat_tally; exact Hctx2]
        | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hb | apply has_type_True; auto] | exact HIH] ].
Qed.

(** *** [\mu\mathsf{IPV}] Recursion Equations for [\mathsf{TmDyadicLe}] *)

Lemma norm_DyadicLeSt_pair_nd : forall G Delta u w b,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  has_type G b TyTwo ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmPair u (TmPair w b)))
               (TmSucc (TmAdd (TmNorm u) (TmSucc (TmAdd (TmNorm w) (nat_tally 2)))))).
Proof.
  intros G Delta u w b HDel Hu Hw Hb.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hp1 : muIPV_nd G Delta
                  (FmEq TyN1 (TmNorm (TmPair u (TmPair w b)))
                             (TmSucc (TmAdd (TmNorm u) (TmNorm (TmPair w b))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyW2 (TyProd TyW2 TyTwo) u (TmPair w b) Hu (T_Pair _ _ _ _ _ Hw Hb))]).
  assert (Hp2 : muIPV_nd G Delta
                  (FmEq TyN1 (TmNorm (TmPair w b))
                             (TmSucc (TmAdd (TmNorm w) (TmNorm b)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyW2 TyTwo w b Hw Hb)]).
  pose proof (norm_Bool_eq_2_nd G Delta b HDel Hb) as Hb2.
  assert (Hf_wb : has_type (TyN1 :: G) (TmSucc (TmAdd (TmNorm (tm_shift w)) (TmVar 0))) TyN1)
    by (apply has_type_Succ, T_Add; [eapply T_Norm, has_type_weaken; eauto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hf_wb Hb2) as Hwb.
  unfold tm_subst0 in Hwb; rewrite !tm_subst_Succ_local in Hwb; cbn [tm_subst scons] in Hwb; rewrite !tm_subst_scons_shift in Hwb.
  assert (Hp2' : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair w b)) (TmSucc (TmAdd (TmNorm w) (nat_tally 2)))))
    by (eapply ipv_eq_trans; [exact Hp2 | exact Hwb]).
  assert (Hf_u : has_type (TyN1 :: G) (TmSucc (TmAdd (TmNorm (tm_shift u)) (TmVar 0))) TyN1)
    by (apply has_type_Succ, T_Add; [eapply T_Norm, has_type_weaken; eauto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hf_u Hp2') as Huwb.
  unfold tm_subst0 in Huwb; rewrite !tm_subst_Succ_local in Huwb; cbn [tm_subst scons] in Huwb; rewrite !tm_subst_scons_shift in Huwb.
  eapply ipv_eq_trans; [exact Hp1 | exact Huwb].
Qed.

Lemma dyadic_le_st_eta_nd : forall G Delta st,
  Forall (wf_fm G) Delta ->
  has_type G st TyDyadicLeSt ->
  muIPV_nd G Delta
    (FmEq TyDyadicLeSt st (TmPair (TmFst st) (TmPair (TmFst (TmSnd st)) (TmSnd (TmSnd st))))).
Proof.
  intros G Delta st HDel Hst.
  pose proof (has_type_wf_ctx _ _ _ Hst) as Hctx.
  assert (Hu : has_type G (TmFst st) TyW2) by (eapply T_Fst; exact Hst).
  assert (Hs : has_type G (TmSnd st) (TyProd TyW2 TyTwo)) by (eapply T_Snd; exact Hst).
  assert (He1 : muIPV_nd G Delta (FmEq TyDyadicLeSt st (TmPair (TmFst st) (TmSnd st))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyW2 (TyProd TyW2 TyTwo) st Hst)]).
  assert (He2 : muIPV_nd G Delta (FmEq (TyProd TyW2 TyTwo) (TmSnd st) (TmPair (TmFst (TmSnd st)) (TmSnd (TmSnd st)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyW2 TyTwo (TmSnd st) Hs)]).
  assert (Hf_p : has_type (TyProd TyW2 TyTwo :: G) (TmPair (tm_shift (TmFst st)) (TmVar 0)) TyDyadicLeSt)
    by (apply T_Pair; [apply has_type_weaken; [reflexivity | exact Hu] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta (TyProd TyW2 TyTwo) TyDyadicLeSt _ _ _ Hf_p He2) as Hc.
  unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc; rewrite !tm_subst_scons_shift in Hc.
  eapply ipv_eq_trans; [exact He1 | exact Hc].
Qed.

Lemma norm_DyadicLeSt_mono_nd : forall G Delta u1 w1 b1 u2 w2 b2,
  Forall (wf_fm G) Delta ->
  has_type G u1 TyW2 -> has_type G w1 TyW2 -> has_type G b1 TyTwo ->
  has_type G u2 TyW2 -> has_type G w2 TyW2 -> has_type G b2 TyTwo ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm u1) (TmNorm u2)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w1) (TmNorm w2)) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (TmPair u1 (TmPair w1 b1)))
                     (TmNorm (TmPair u2 (TmPair w2 b2)))).
Proof.
  intros G Delta u1 w1 b1 u2 w2 b2 HDel Hu1 Hw1 Hb1 Hu2 Hw2 Hb2 Hle_u Hle_w.
  pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
  pose proof (norm_DyadicLeSt_pair_nd G Delta u1 w1 b1 HDel Hu1 Hw1 Hb1) as Hn1.
  pose proof (norm_DyadicLeSt_pair_nd G Delta u2 w2 b2 HDel Hu2 Hw2 Hb2) as Hn2.
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn1 |].
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hn2 |].
  apply ipv_succ_mono, ipv_add_le_mono_nd; [exact Hle_u |].
  apply ipv_succ_mono, ipv_add_le_mono_nd;
    [exact Hle_w | apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_nat_tally; exact Hctx]].
Qed.

Lemma dyadic_le_step_st_pair_eqs : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta
    (FmEq TyDyadicLeSt
      (dyadic_le_step_st (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) b)))
      (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) b))) /\
  (forall bw w',
     has_type G bw TyTwo -> has_type G w' TyW2 ->
     muIPV_nd G Delta
       (FmEq TyDyadicLeSt
         (dyadic_le_step_st (TmPair (TmNil TyTwo) (TmPair (TmCons TyTwo bw w') b)))
         (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmTrue)))) /\
  (forall bu u',
     has_type G bu TyTwo -> has_type G u' TyW2 ->
     muIPV_nd G Delta
       (FmEq TyDyadicLeSt
         (dyadic_le_step_st (TmPair (TmCons TyTwo bu u') (TmPair (TmNil TyTwo) b)))
         (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmFalse)))) /\
  (forall bu u' bw w',
     has_type G bu TyTwo -> has_type G u' TyW2 ->
     has_type G bw TyTwo -> has_type G w' TyW2 ->
     muIPV_nd G Delta
       (FmEq TyDyadicLeSt
         (dyadic_le_step_st (TmPair (TmCons TyTwo bu u') (TmPair (TmCons TyTwo bw w') b)))
         (TmPair u' (TmPair w' (TmIfB (eq_tm TyTwo bu bw) b (TmNotB bu)))))).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; auto).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  set (P := TyProd TyTwo TyW2).
  assert (HcP : is_closed P = true) by reflexivity.
  (* Helper: substitute fst(u, (w, b)) = u, fst(snd(u, (w, b))) = w, snd(snd(u, (w, b))) = b inside dyadic_le_step_st *)
  assert (Hproj_sub : forall u w,
    has_type G u TyW2 -> has_type G w TyW2 ->
    muIPV_nd G Delta
      (FmEq TyDyadicLeSt
        (dyadic_le_step_st (TmPair u (TmPair w b)))
        (TmCase (TmOut u)
          (TmCase (TmOut (tm_shift w))
            (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) (tm_shift (tm_shift b))))
            (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmTrue)))
          (TmCase (TmOut (tm_shift w))
            (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmFalse))
            (TmPair (TmSnd (TmVar 1))
              (TmPair (TmSnd (TmVar 0))
                (TmIfB (eq_tm TyTwo (TmFst (TmVar 1)) (TmFst (TmVar 0)))
                       (tm_shift (tm_shift b))
                       (TmNotB (TmFst (TmVar 1)))))))))).
  { intros u w Hu Hw.
    set (st := TmPair u (TmPair w b)).
    assert (Hst : has_type G st TyDyadicLeSt) by (apply T_Pair; [exact Hu | apply T_Pair; auto]).
    assert (He_u : muIPV_nd G Delta (FmEq TyW2 (TmFst st) u))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyW2 (TyProd TyW2 TyTwo) u (TmPair w b) Hu (T_Pair _ _ _ _ _ Hw Hb))]).
    assert (He_s : muIPV_nd G Delta (FmEq (TyProd TyW2 TyTwo) (TmSnd st) (TmPair w b)))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyW2 (TyProd TyW2 TyTwo) u (TmPair w b) Hu (T_Pair _ _ _ _ _ Hw Hb))]).
    assert (Hf_fs : has_type (TyProd TyW2 TyTwo :: G) (TmFst (TmVar 0)) TyW2)
      by (eapply T_Fst, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    assert (Hf_ss : has_type (TyProd TyW2 TyTwo :: G) (TmSnd (TmVar 0)) TyTwo)
      by (eapply T_Snd, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_fs He_s) as Hc_fs; unfold tm_subst0 in Hc_fs; cbn [tm_subst scons] in Hc_fs.
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_ss He_s) as Hc_ss; unfold tm_subst0 in Hc_ss; cbn [tm_subst scons] in Hc_ss.
    assert (He_w : muIPV_nd G Delta (FmEq TyW2 (TmFst (TmSnd st)) w))
      by (eapply ipv_eq_trans; [exact Hc_fs | apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyW2 TyTwo w b Hw Hb)]]).
    assert (He_b : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmSnd st)) b))
      by (eapply ipv_eq_trans; [exact Hc_ss | apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyW2 TyTwo w b Hw Hb)]]).
    (* Abstract the 3 slots (u0 : TyW2, w0 : TyW2, b0 : TyTwo) via a single TyDyadicLeSt context variable? No: 3 sequential ipv_eq_cong steps! *)
    set (Body := fun u0 w0 b0 : tm =>
      TmCase (TmOut u0)
        (TmCase (TmOut (tm_shift w0))
          (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) (tm_shift (tm_shift b0))))
          (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmTrue)))
        (TmCase (TmOut (tm_shift w0))
          (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmFalse))
          (TmPair (TmSnd (TmVar 1))
            (TmPair (TmSnd (TmVar 0))
              (TmIfB (eq_tm TyTwo (TmFst (TmVar 1)) (TmFst (TmVar 0)))
                     (tm_shift (tm_shift b0))
                     (TmNotB (TmFst (TmVar 1)))))))).
    assert (HBody_ty : forall G0 u0 w0 b0,
      has_type G0 u0 TyW2 -> has_type G0 w0 TyW2 -> has_type G0 b0 TyTwo ->
      has_type G0 (Body u0 w0 b0) TyDyadicLeSt).
    { intros G0 u0 w0 b0 Hu0 Hw0 Hb0; pose proof (has_type_wf_ctx _ _ _ Hu0) as Hc0.
      unfold Body.
      pose proof (T_Out G0 (FList TyTwo) u0 Hu0) as Hou0; rewrite unfold_mu_FList in Hou0.
      eapply T_Case; [exact Hou0 | |].
      - assert (Hw01 : has_type (TyOne :: G0) (tm_shift w0) TyW2) by (apply has_type_weaken; auto).
        pose proof (T_Out _ (FList TyTwo) _ Hw01) as How01; rewrite unfold_mu_FList in How01.
        eapply T_Case; [exact How01 | |].
        + apply T_Pair; [apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)] |].
          apply T_Pair; [apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)] | repeat (apply has_type_weaken; [reflexivity |]); exact Hb0].
        + apply T_Pair; [apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)] |].
          apply T_Pair; [apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)] | apply has_type_True; repeat (apply wf_ctx_cons; auto)].
      - assert (Hw01 : has_type (P :: G0) (tm_shift w0) TyW2) by (apply has_type_weaken; auto).
        pose proof (T_Out _ (FList TyTwo) _ Hw01) as How01; rewrite unfold_mu_FList in How01.
        eapply T_Case; [exact How01 | |].
        + apply T_Pair; [apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)] |].
          apply T_Pair; [apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)] | apply has_type_False; repeat (apply wf_ctx_cons; auto)].
        + set (G02 := P :: P :: G0); assert (Hc02 : wf_ctx G02 = true) by (repeat (apply wf_ctx_cons; auto)).
          assert (Hp0 : has_type G02 (TmVar 0) P) by (apply T_Var; [exact Hc02 | reflexivity]).
          assert (Hp1 : has_type G02 (TmVar 1) P) by (apply T_Var; [exact Hc02 | reflexivity]).
          apply T_Pair; [eapply T_Snd; exact Hp1 |].
          apply T_Pair; [eapply T_Snd; exact Hp0 |].
          apply has_type_IfB;
            [ apply has_type_eq_tm; [reflexivity | eapply T_Fst; exact Hp1 | eapply T_Fst; exact Hp0]
            | repeat (apply has_type_weaken; [reflexivity |]); exact Hb0
            | apply has_type_NotB; eapply T_Fst; exact Hp1 ]. }
    assert (HBody_sub : forall sub u0 w0 b0,
      tm_subst sub (Body u0 w0 b0) = Body (tm_subst sub u0) (tm_subst sub w0) (tm_subst sub b0)).
    { intros sub u0 w0 b0; unfold Body; cbn [tm_subst]; f_equal.
      - f_equal; [rewrite up_tm_tm_shift; reflexivity | do 2 f_equal; rewrite !up_tm_tm_shift; reflexivity].
      - f_equal; [rewrite up_tm_tm_shift; reflexivity | do 2 f_equal; rewrite tm_subst_IfB, (tm_subst_eq_tm TyTwo _ _ _ eq_refl), tm_subst_NotB; cbn [tm_subst]; f_equal; rewrite !up_tm_tm_shift; reflexivity]. }
    change (dyadic_le_step_st st) with (Body (TmFst st) (TmFst (TmSnd st)) (TmSnd (TmSnd st))).
    pose proof (ipv_eq_cong G Delta TyW2 TyDyadicLeSt
                  (Body (TmVar 0) (tm_shift (TmFst (TmSnd st))) (tm_shift (TmSnd (TmSnd st))))
                  (TmFst st) u
                  (HBody_ty (TyW2 :: G) _ _ _ (T_Var _ 0 _ (wf_ctx_cons TyW2 G eq_refl Hctx) eq_refl)
                            (has_type_weaken G TyW2 _ _ eq_refl (T_Fst _ _ _ _ (T_Snd _ _ _ _ Hst)))
                            (has_type_weaken G TyW2 _ _ eq_refl (T_Snd _ _ _ _ (T_Snd _ _ _ _ Hst))))
                  He_u) as H1.
    unfold tm_subst0 in H1; rewrite !HBody_sub, !tm_subst_scons_shift in H1; cbn [tm_subst scons] in H1.
    pose proof (ipv_eq_cong G Delta TyW2 TyDyadicLeSt
                  (Body (tm_shift u) (TmVar 0) (tm_shift (TmSnd (TmSnd st))))
                  (TmFst (TmSnd st)) w
                  (HBody_ty (TyW2 :: G) _ _ _ (has_type_weaken G TyW2 _ _ eq_refl Hu)
                            (T_Var _ 0 _ (wf_ctx_cons TyW2 G eq_refl Hctx) eq_refl)
                            (has_type_weaken G TyW2 _ _ eq_refl (T_Snd _ _ _ _ (T_Snd _ _ _ _ Hst))))
                  He_w) as H2.
    unfold tm_subst0 in H2; rewrite !HBody_sub, !tm_subst_scons_shift in H2; cbn [tm_subst scons] in H2.
    pose proof (ipv_eq_cong G Delta TyTwo TyDyadicLeSt
                  (Body (tm_shift u) (tm_shift w) (TmVar 0))
                  (TmSnd (TmSnd st)) b
                  (HBody_ty (TyTwo :: G) _ _ _ (has_type_weaken G TyTwo _ _ eq_refl Hu)
                            (has_type_weaken G TyTwo _ _ eq_refl Hw)
                            (T_Var _ 0 _ (wf_ctx_cons TyTwo G eq_refl Hctx) eq_refl))
                  He_b) as H3.
    unfold tm_subst0 in H3; rewrite !HBody_sub, !tm_subst_scons_shift in H3; cbn [tm_subst scons] in H3.
    eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | exact H3]]. }
  (* Reusable typing helpers for the two outer branches of Body u w b *)
  assert (Hbr_nil_ty : forall w, has_type G w TyW2 ->
    has_type (TyOne :: G)
      (TmCase (TmOut (tm_shift w))
        (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) (tm_shift (tm_shift b))))
        (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmTrue)))
      TyDyadicLeSt).
  { intros w Hw.
    assert (Hw1 : has_type (TyOne :: G) (tm_shift w) TyW2) by (apply has_type_weaken; auto).
    pose proof (T_Out _ (FList TyTwo) _ Hw1) as How1; rewrite unfold_mu_FList in How1.
    eapply T_Case; [exact How1 | |].
    - apply T_Pair; [apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)] |].
      apply T_Pair; [apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)] | repeat (apply has_type_weaken; [reflexivity |]); exact Hb].
    - apply T_Pair; [apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)] |].
      apply T_Pair; [apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)] | apply has_type_True; repeat (apply wf_ctx_cons; auto)]. }
  assert (Hbr_cons_ty : forall w, has_type G w TyW2 ->
    has_type (P :: G)
      (TmCase (TmOut (tm_shift w))
        (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmFalse))
        (TmPair (TmSnd (TmVar 1))
          (TmPair (TmSnd (TmVar 0))
            (TmIfB (eq_tm TyTwo (TmFst (TmVar 1)) (TmFst (TmVar 0)))
                   (tm_shift (tm_shift b))
                   (TmNotB (TmFst (TmVar 1)))))))
      TyDyadicLeSt).
  { intros w Hw.
    assert (Hw1 : has_type (P :: G) (tm_shift w) TyW2) by (apply has_type_weaken; auto).
    pose proof (T_Out _ (FList TyTwo) _ Hw1) as How1; rewrite unfold_mu_FList in How1.
    eapply T_Case; [exact How1 | |].
    - apply T_Pair; [apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)] |].
      apply T_Pair; [apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)] | apply has_type_False; repeat (apply wf_ctx_cons; auto)].
    - set (G2 := P :: P :: G); assert (Hc2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
      assert (Hp0 : has_type G2 (TmVar 0) P) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hp1 : has_type G2 (TmVar 1) P) by (apply T_Var; [exact Hc2 | reflexivity]).
      apply T_Pair; [eapply T_Snd; exact Hp1 |].
      apply T_Pair; [eapply T_Snd; exact Hp0 |].
      apply has_type_IfB;
        [ apply has_type_eq_tm; [reflexivity | eapply T_Fst; exact Hp1 | eapply T_Fst; exact Hp0]
        | repeat (apply has_type_weaken; [reflexivity |]); exact Hb
        | apply has_type_NotB; eapply T_Fst; exact Hp1 ]. }
  repeat split.
  - (* 1. ([], ([], b)) *)
    eapply ipv_eq_trans; [apply Hproj_sub; [exact Hnil | exact Hnil] |].
    eapply ipv_eq_trans.
    + apply (case_out_list_nil_nd G Delta TyTwo TyDyadicLeSt _ _ eq_refl HDel
               (Hbr_nil_ty _ Hnil) (Hbr_cons_ty _ Hnil)).
    + unfold tm_subst0; cbn [tm_subst]; rewrite tm_subst_scons_shift.
      assert (Heq_b : tm_subst (up_tm (scons TmUnit TmVar)) (tm_shift (tm_shift b)) = tm_shift b)
        by (rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity).
      change (tm_subst (up_tm (scons TmUnit TmVar))
                (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) (tm_shift (tm_shift b)))))
        with (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) (tm_subst (up_tm (scons TmUnit TmVar)) (tm_shift (tm_shift b))))).
      rewrite Heq_b.
      change (tm_subst (up_tm (scons TmUnit TmVar)) (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmTrue)))
        with (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmTrue)).
      eapply ipv_eq_trans.
      * apply (case_out_list_nil_nd G Delta TyTwo TyDyadicLeSt _ _ eq_refl HDel).
        -- apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply has_type_weaken; auto]].
        -- apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply has_type_True; apply wf_ctx_cons; auto]].
      * unfold tm_subst0; cbn [tm_subst]; rewrite tm_subst_scons_shift.
        apply ND_EqI; [exact HDel | apply T_Pair; [exact Hnil | apply T_Pair; auto]].
  - (* 2. ([], (bw :: w', b)) *)
    intros bw w' Hbw Hw'.
    assert (Hcw : has_type G (TmCons TyTwo bw w') TyW2) by (apply has_type_Cons; auto).
    eapply ipv_eq_trans; [apply Hproj_sub; [exact Hnil | exact Hcw] |].
    eapply ipv_eq_trans.
    + apply (case_out_list_nil_nd G Delta TyTwo TyDyadicLeSt _ _ eq_refl HDel
               (Hbr_nil_ty _ Hcw) (Hbr_cons_ty _ Hcw)).
    + unfold tm_subst0; cbn [tm_subst]; rewrite tm_subst_scons_shift.
      assert (Heq_b : tm_subst (up_tm (scons TmUnit TmVar)) (tm_shift (tm_shift b)) = tm_shift b)
        by (rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity).
      change (tm_subst (up_tm (scons TmUnit TmVar))
                (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) (tm_shift (tm_shift b)))))
        with (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) (tm_subst (up_tm (scons TmUnit TmVar)) (tm_shift (tm_shift b))))).
      rewrite Heq_b.
      change (tm_subst (up_tm (scons TmUnit TmVar)) (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmTrue)))
        with (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmTrue)).
      eapply ipv_eq_trans.
      * apply (case_out_list_cons_nd G Delta TyTwo TyDyadicLeSt bw w' _ _ eq_refl HDel Hbw Hw').
        -- apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply has_type_weaken; auto]].
        -- apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply has_type_True; apply wf_ctx_cons; auto]].
      * apply ND_EqI; [exact HDel | apply T_Pair; [exact Hnil | apply T_Pair; auto]].
  - (* 3. (bu :: u', ([], b)) *)
    intros bu u' Hbu Hu'.
    assert (Hcu : has_type G (TmCons TyTwo bu u') TyW2) by (apply has_type_Cons; auto).
    eapply ipv_eq_trans; [apply Hproj_sub; [exact Hcu | exact Hnil] |].
    eapply ipv_eq_trans.
    + apply (case_out_list_cons_nd G Delta TyTwo TyDyadicLeSt bu u' _ _ eq_refl HDel Hbu Hu'
               (Hbr_nil_ty _ Hnil) (Hbr_cons_ty _ Hnil)).
    + unfold tm_subst0; cbn [tm_subst]; rewrite tm_subst_scons_shift.
      match goal with |- muIPV_nd _ _ (FmEq _ (TmCase _ ?tn ?tc) _) =>
        set (tn0 := tn); set (tc0 := tc) end.
      assert (Htn0 : has_type (TyOne :: G) tn0 TyDyadicLeSt)
        by (unfold tn0; apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply has_type_False; apply wf_ctx_cons; auto]]).
      assert (Htc0_eq : tc0 =
        TmPair (TmSnd (tm_shift (TmPair bu u')))
          (TmPair (TmSnd (TmVar 0))
            (TmIfB (eq_tm TyTwo (TmFst (tm_shift (TmPair bu u'))) (TmFst (TmVar 0)))
                   (tm_shift b)
                   (TmNotB (TmFst (tm_shift (TmPair bu u'))))))).
      { unfold tc0; rewrite tm_subst_IfB, (tm_subst_eq_tm TyTwo _ _ _ eq_refl), tm_subst_NotB;
          cbn [tm_subst scons]; do 3 f_equal; f_equal;
          rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
      assert (Htc0 : has_type (P :: G) tc0 TyDyadicLeSt).
      { rewrite Htc0_eq.
        assert (Hp0 : has_type (P :: G) (TmVar 0) P) by (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        assert (Hpu : has_type (P :: G) (tm_shift (TmPair bu u')) P) by (apply has_type_weaken; [reflexivity | apply T_Pair; auto]).
        apply T_Pair; [eapply T_Snd; exact Hpu |].
        apply T_Pair; [eapply T_Snd; exact Hp0 |].
        apply has_type_IfB;
          [ apply has_type_eq_tm; [reflexivity | eapply T_Fst; exact Hpu | eapply T_Fst; exact Hp0]
          | apply has_type_weaken; [reflexivity | exact Hb]
          | apply has_type_NotB; eapply T_Fst; exact Hpu ]. }
      eapply ipv_eq_trans;
        [ apply (case_out_list_nil_nd G Delta TyTwo TyDyadicLeSt tn0 tc0 eq_refl HDel Htn0 Htc0)
        | apply ND_EqI; [exact HDel | apply T_Pair; [exact Hnil | apply T_Pair; auto]] ].
  - (* 4. (bu :: u', (bw :: w', b)) *)
    intros bu u' bw w' Hbu Hu' Hbw Hw'.
    assert (Hcu : has_type G (TmCons TyTwo bu u') TyW2) by (apply has_type_Cons; auto).
    assert (Hcw : has_type G (TmCons TyTwo bw w') TyW2) by (apply has_type_Cons; auto).
    eapply ipv_eq_trans; [apply Hproj_sub; [exact Hcu | exact Hcw] |].
    eapply ipv_eq_trans.
    + apply (case_out_list_cons_nd G Delta TyTwo TyDyadicLeSt bu u' _ _ eq_refl HDel Hbu Hu'
               (Hbr_nil_ty _ Hcw) (Hbr_cons_ty _ Hcw)).
    + unfold tm_subst0; cbn [tm_subst]; rewrite tm_subst_scons_shift.
      match goal with |- muIPV_nd _ _ (FmEq _ (TmCase _ ?tn ?tc) _) =>
        set (tn0 := tn); set (tc0 := tc) end.
      assert (Htn0 : has_type (TyOne :: G) tn0 TyDyadicLeSt)
        by (unfold tn0; apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply has_type_False; apply wf_ctx_cons; auto]]).
      assert (Htc0_eq : tc0 =
        TmPair (TmSnd (tm_shift (TmPair bu u')))
          (TmPair (TmSnd (TmVar 0))
            (TmIfB (eq_tm TyTwo (TmFst (tm_shift (TmPair bu u'))) (TmFst (TmVar 0)))
                   (tm_shift b)
                   (TmNotB (TmFst (tm_shift (TmPair bu u'))))))).
      { unfold tc0; rewrite tm_subst_IfB, (tm_subst_eq_tm TyTwo _ _ _ eq_refl), tm_subst_NotB.
        cbn [tm_subst scons].
        do 3 f_equal; f_equal.
        rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
      assert (Htc0 : has_type (P :: G) tc0 TyDyadicLeSt).
      { rewrite Htc0_eq.
        assert (Hp0 : has_type (P :: G) (TmVar 0) P) by (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        assert (Hpu : has_type (P :: G) (tm_shift (TmPair bu u')) P) by (apply has_type_weaken; [reflexivity | apply T_Pair; auto]).
        apply T_Pair; [eapply T_Snd; exact Hpu |].
        apply T_Pair; [eapply T_Snd; exact Hp0 |].
        apply has_type_IfB;
          [ apply has_type_eq_tm; [reflexivity | eapply T_Fst; exact Hpu | eapply T_Fst; exact Hp0]
          | apply has_type_weaken; [reflexivity | exact Hb]
          | apply has_type_NotB; eapply T_Fst; exact Hpu ]. }
      eapply ipv_eq_trans;
        [ apply (case_out_list_cons_nd G Delta TyTwo TyDyadicLeSt bw w' tn0 tc0 eq_refl HDel Hbw Hw' Htn0 Htc0) |].
      rewrite Htc0_eq; unfold tm_subst0; cbn [tm_subst]; rewrite tm_subst_IfB, (tm_subst_eq_tm TyTwo _ _ _ eq_refl), tm_subst_NotB;
        cbn [tm_subst scons]; rewrite !tm_subst_scons_shift.
      (* Now reduce fst(bu, u') = bu, snd(bu, u') = u', fst(bw, w') = bw, snd(bw, w') = w'! *)
      assert (Hf_u : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair bu u')) bu))
        by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyTwo TyW2 bu u' Hbu Hu')]).
      assert (Hs_u : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair bu u')) u'))
        by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2 bu u' Hbu Hu')]).
      assert (Hf_w : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair bw w')) bw))
        by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyTwo TyW2 bw w' Hbw Hw')]).
      assert (Hs_w : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair bw w')) w'))
        by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2 bw w' Hbw Hw')]).
      assert (Hpair_cong : forall s1 s2 x1 x2 y1 y2,
        has_type G x1 s1 -> has_type G x2 s1 -> has_type G y1 s2 -> has_type G y2 s2 ->
        muIPV_nd G Delta (FmEq s1 x1 x2) -> muIPV_nd G Delta (FmEq s2 y1 y2) ->
        muIPV_nd G Delta (FmEq (TyProd s1 s2) (TmPair x1 y1) (TmPair x2 y2))).
      { intros s1 s2 x1 x2 y1 y2 Hx1 Hx2 Hy1 Hy2 Ex Ey.
        pose proof (has_type_closed _ _ _ Hx1) as Hcs1; pose proof (has_type_closed _ _ _ Hy1) as Hcs2.
        assert (Hf1 : has_type (s1 :: G) (TmPair (TmVar 0) (tm_shift y1)) (TyProd s1 s2))
          by (apply T_Pair; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
        assert (Hf2 : has_type (s2 :: G) (TmPair (tm_shift x2) (TmVar 0)) (TyProd s1 s2))
          by (apply T_Pair; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
        pose proof (ipv_eq_cong G Delta s1 _ _ _ _ Hf1 Ex) as E1; unfold tm_subst0 in E1; cbn [tm_subst scons] in E1; rewrite !tm_subst_scons_shift in E1.
        pose proof (ipv_eq_cong G Delta s2 _ _ _ _ Hf2 Ey) as E2; unfold tm_subst0 in E2; cbn [tm_subst scons] in E2; rewrite !tm_subst_scons_shift in E2.
        eapply ipv_eq_trans; [exact E1 | exact E2]. }
      apply Hpair_cong; [eapply T_Snd, T_Pair; eauto | exact Hu' | eapply T_Pair; [eapply T_Snd, T_Pair; eauto | apply has_type_IfB; [apply has_type_eq_tm; [reflexivity | eapply T_Fst, T_Pair; eauto | eapply T_Fst, T_Pair; eauto] | exact Hb | apply has_type_NotB; eapply T_Fst, T_Pair; eauto]] | apply T_Pair; [exact Hw' | apply has_type_IfB; [apply has_type_eq_tm; auto | exact Hb | apply has_type_NotB; auto]] | exact Hs_u |].
      apply Hpair_cong; [eapply T_Snd, T_Pair; eauto | exact Hw' | apply has_type_IfB; [apply has_type_eq_tm; [reflexivity | eapply T_Fst, T_Pair; eauto | eapply T_Fst, T_Pair; eauto] | exact Hb | apply has_type_NotB; eapply T_Fst, T_Pair; eauto] | apply has_type_IfB; [apply has_type_eq_tm; auto | exact Hb | apply has_type_NotB; auto] | exact Hs_w |].
      apply ipv_ifB_cong_nd.
      * apply has_type_eq_tm; [reflexivity | eapply T_Fst, T_Pair; eauto | eapply T_Fst, T_Pair; eauto].
      * apply has_type_eq_tm; auto.
      * exact Hb.
      * exact Hb.
      * apply has_type_NotB; eapply T_Fst, T_Pair; eauto.
      * apply has_type_NotB; exact Hbu.
      * assert (Hf_eq1 : has_type (TyTwo :: G) (eq_tm TyTwo (TmVar 0) (tm_shift (TmFst (TmPair bw w')))) TyTwo)
          by (apply has_type_eq_tm; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Fst, T_Pair; eauto]]).
        assert (Hf_eq2 : has_type (TyTwo :: G) (eq_tm TyTwo (tm_shift bu) (TmVar 0)) TyTwo)
          by (apply has_type_eq_tm; [reflexivity | apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
        pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf_eq1 Hf_u) as E1; unfold tm_subst0 in E1; rewrite !(tm_subst_eq_tm TyTwo _ _ _ eq_refl), !tm_subst_scons_shift in E1; cbn [tm_subst scons] in E1.
        pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf_eq2 Hf_w) as E2; unfold tm_subst0 in E2; rewrite !(tm_subst_eq_tm TyTwo _ _ _ eq_refl), !tm_subst_scons_shift in E2; cbn [tm_subst scons] in E2.
        eapply ipv_eq_trans; [exact E1 | exact E2].
      * apply ND_EqI; auto.
      * assert (Hf_nb : has_type (TyTwo :: G) (TmNotB (TmVar 0)) TyTwo)
          by (apply has_type_NotB, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf_nb Hf_u) as E; unfold tm_subst0 in E; rewrite !tm_subst_NotB in E; cbn [tm_subst scons] in E; exact E.
Qed.

(** Crucial unconditional norm shrinking: [\|\mathsf{dyadic\_le\_step\_st}(st)\| \sqsubseteq \|st\|] for ALL [st : \mathsf{TyDyadicLeSt}]! *)
Lemma dyadic_le_step_st_norm_le_nd : forall G Delta st,
  Forall (wf_fm G) Delta ->
  has_type G st TyDyadicLeSt ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (dyadic_le_step_st st)) (TmNorm st)).
Proof.
  intros G Delta st HDel Hst.
  pose proof (has_type_wf_ctx _ _ _ Hst) as Hctx.
  assert (Hu : has_type G (TmFst st) TyW2) by (eapply T_Fst; exact Hst).
  assert (Hw : has_type G (TmFst (TmSnd st)) TyW2) by (eapply T_Fst, T_Snd; exact Hst).
  assert (Hb : has_type G (TmSnd (TmSnd st)) TyTwo) by (eapply T_Snd, T_Snd; exact Hst).
  pose proof (dyadic_le_st_eta_nd G Delta st HDel Hst) as Heta.
  assert (Hf_st : has_type (TyDyadicLeSt :: G) (TmNorm (dyadic_le_step_st (TmVar 0))) TyN1)
    by (eapply T_Norm, has_type_dyadic_le_step_st, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  assert (Hf_n : has_type (TyDyadicLeSt :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_st Heta) as Hc_l; unfold tm_subst0 in Hc_l; rewrite !tm_subst_Norm, !tm_subst_dyadic_le_step_st in Hc_l; cbn [tm_subst scons] in Hc_l.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_n Heta) as Hc_r; unfold tm_subst0 in Hc_r; cbn [tm_subst scons] in Hc_r.
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hc_l |].
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hc_r |].
  (* Now prove for explicit triple (u0, (w0, b0)) where u0 := TmFst st, w0 := TmFst (TmSnd st), b0 := TmSnd (TmSnd st) *)
  set (u0 := TmFst st); set (w0 := TmFst (TmSnd st)); set (b0 := TmSnd (TmSnd st)).
  assert (Hgoal_wf : forall G0 x y z,
    has_type G0 x TyW2 -> has_type G0 y TyW2 -> has_type G0 z TyTwo ->
    wf_fm G0 (FmSub TyN1 TyN1 (TmNorm (dyadic_le_step_st (TmPair x (TmPair y z))))
                              (TmNorm (TmPair x (TmPair y z)))))
    by (intros; apply WF_Sub;
          [ eapply T_Norm, has_type_dyadic_le_step_st, T_Pair; [eassumption | apply T_Pair; eassumption]
          | eapply T_Norm, T_Pair; [eassumption | apply T_Pair; eassumption] ]).
  assert (Hnil_le_any : forall G0 D0 x,
    Forall (wf_fm G0) D0 -> has_type G0 x TyW2 ->
    muIPV_nd G0 D0 (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm x))).
  { intros G0 D0 x HD0 Hx; pose proof (has_type_wf_ctx _ _ _ Hx) as Hc0.
    eapply ipv_sub_eq_l;
      [ apply ipv_eq_sym, (norm_Nil_3_nd TyTwo G0 D0 eq_refl Hc0 HD0)
      | apply norm_W2_ge_3_nd; auto ]. }
  apply (ipv_list_exhaust_nd G Delta TyTwo u0 _ eq_refl HDel Hu (Hgoal_wf G u0 w0 b0 Hu Hw Hb)).
  - (* u0 = [] *)
    set (D1 := FmEq TyW2 u0 (TmNil TyTwo) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hu | apply has_type_Nil; auto] | exact HDel]).
    assert (Hf_u : has_type (TyW2 :: G) (TmPair (TmVar 0) (TmPair (tm_shift w0) (tm_shift b0))) TyDyadicLeSt)
      by (apply T_Pair; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Pair; apply has_type_weaken; auto]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf_u (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Ep;
      unfold tm_subst0 in Ep; cbn [tm_subst scons] in Ep; rewrite ?tm_subst_Nil, !tm_subst_scons_shift in Ep.
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf_st Ep) as El; unfold tm_subst0 in El; rewrite !tm_subst_Norm, !tm_subst_dyadic_le_step_st in El; cbn [tm_subst scons] in El; rewrite ?tm_subst_Nil in El.
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf_n Ep) as Er; unfold tm_subst0 in Er; cbn [tm_subst scons] in Er; rewrite ?tm_subst_Nil in Er.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact El |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Er |].
    apply (ipv_list_exhaust_nd G D1 TyTwo w0 _ eq_refl HD1 Hw (Hgoal_wf G _ w0 b0 (has_type_Nil G TyTwo eq_refl Hctx) Hw Hb)).
    + set (D2 := FmEq TyW2 w0 (TmNil TyTwo) :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hw | apply has_type_Nil; auto] | exact HD1]).
      assert (Hf_w : has_type (TyW2 :: G) (TmPair (TmNil TyTwo) (TmPair (TmVar 0) (tm_shift b0))) TyDyadicLeSt)
        by (apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply T_Pair; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf_w (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Epw;
        unfold tm_subst0 in Epw; cbn [tm_subst scons] in Epw; rewrite ?tm_subst_Nil, !tm_subst_scons_shift in Epw.
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf_st Epw) as Elw; unfold tm_subst0 in Elw; rewrite !tm_subst_Norm, !tm_subst_dyadic_le_step_st in Elw; cbn [tm_subst scons] in Elw; rewrite ?tm_subst_Nil in Elw.
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf_n Epw) as Erw; unfold tm_subst0 in Erw; cbn [tm_subst scons] in Erw; rewrite ?tm_subst_Nil in Erw.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Elw |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Erw |].
      pose proof (proj1 (dyadic_le_step_st_pair_eqs G D2 b0 HD2 Hb)) as Hred.
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf_n Hred) as Hnred; unfold tm_subst0 in Hnred; cbn [tm_subst scons] in Hnred.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnred |].
      apply sub_refl_nd; [reflexivity | exact HD2 | eapply T_Norm, T_Pair; [apply has_type_Nil; auto | apply T_Pair; [apply has_type_Nil; auto | exact Hb]]].
    + set (Gw := TyW2 :: TyTwo :: G); assert (Hcw : wf_ctx Gw = true) by (repeat (apply wf_ctx_cons; auto)).
      set (Dw := FmEq TyW2 (tm_shift (tm_shift w0)) (TmCons TyTwo (TmVar 1) (TmVar 0))
                 :: FmSub TyTwo TyW2 (TmVar 1) (tm_shift (tm_shift w0))
                 :: FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift w0))
                 :: map fm_shift (map fm_shift D1)).
      assert (HDw : Forall (wf_fm Gw) Dw).
      { constructor; [apply WF_Eq; [repeat (apply has_type_weaken; auto) | apply has_type_Cons; apply T_Var; [exact Hcw | reflexivity | exact Hcw | reflexivity]] |].
        constructor; [apply WF_Sub; [apply T_Var; [exact Hcw | reflexivity] | repeat (apply has_type_weaken; auto)] |].
        constructor; [apply WF_Sub; [apply T_Var; [exact Hcw | reflexivity] | repeat (apply has_type_weaken; auto)] | repeat (apply Forall_map_fm_shift; auto)]. }
      unfold fm_shift; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_dyadic_le_step_st, ?tm_ren_Nil).
      set (b2 := tm_shift (tm_shift b0)); set (w2 := tm_shift (tm_shift w0)).
      assert (Hb2 : has_type Gw b2 TyTwo) by (repeat (apply has_type_weaken; auto)).
      assert (Hw2 : has_type Gw w2 TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (Hbw : has_type Gw (TmVar 1) TyTwo) by (apply T_Var; [exact Hcw | reflexivity]).
      assert (Hw' : has_type Gw (TmVar 0) TyW2) by (apply T_Var; [exact Hcw | reflexivity]).
      assert (Hf_w : has_type (TyW2 :: Gw) (TmPair (TmNil TyTwo) (TmPair (TmVar 0) (tm_shift b2))) TyDyadicLeSt)
        by (apply T_Pair; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply T_Pair; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
      assert (Hf_st_w : has_type (TyDyadicLeSt :: Gw) (TmNorm (dyadic_le_step_st (TmVar 0))) TyN1)
        by (eapply T_Norm, has_type_dyadic_le_step_st, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      assert (Hf_n_w : has_type (TyDyadicLeSt :: Gw) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (ipv_eq_cong Gw Dw _ _ _ w2 (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_w (ND_Hyp _ _ Gw Dw _ Hcw HDw (or_introl eq_refl))) as Epw;
        unfold tm_subst0 in Epw; cbn [tm_subst scons] in Epw; rewrite ?tm_subst_Nil, !tm_subst_scons_shift in Epw.
      pose proof (ipv_eq_cong Gw Dw _ _ _ _ _ Hf_st_w Epw) as Elw; unfold tm_subst0 in Elw; rewrite !tm_subst_Norm, !tm_subst_dyadic_le_step_st in Elw; cbn [tm_subst scons] in Elw.
      pose proof (ipv_eq_cong Gw Dw _ _ _ _ _ Hf_n_w Epw) as Erw; unfold tm_subst0 in Erw; cbn [tm_subst scons] in Erw.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Elw |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Erw |].
      pose proof (proj1 (proj2 (dyadic_le_step_st_pair_eqs Gw Dw b2 HDw Hb2)) (TmVar 1) (TmVar 0) Hbw Hw') as Hred.
      pose proof (ipv_eq_cong Gw Dw _ _ _ _ _ Hf_n_w Hred) as Hnred; unfold tm_subst0 in Hnred; cbn [tm_subst scons] in Hnred.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnred |].
      apply norm_DyadicLeSt_mono_nd;
        [ exact HDw | apply has_type_Nil; auto | apply has_type_Nil; auto | apply has_type_True; auto
        | apply has_type_Nil; auto | apply has_type_Cons; auto | exact Hb2
        | apply sub_refl_nd; [reflexivity | exact HDw | eapply T_Norm, has_type_Nil; auto]
        | apply Hnil_le_any; [exact HDw | apply has_type_Cons; auto] ].
  - (* u0 = bu :: u' *)
    set (Gu := TyW2 :: TyTwo :: G); assert (Hcu : wf_ctx Gu = true) by (repeat (apply wf_ctx_cons; auto)).
    set (Du := FmEq TyW2 (tm_shift (tm_shift u0)) (TmCons TyTwo (TmVar 1) (TmVar 0))
               :: FmSub TyTwo TyW2 (TmVar 1) (tm_shift (tm_shift u0))
               :: FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift u0))
               :: map fm_shift (map fm_shift Delta)).
    assert (HDu : Forall (wf_fm Gu) Du).
    { constructor; [apply WF_Eq; [repeat (apply has_type_weaken; auto) | apply has_type_Cons; apply T_Var; [exact Hcu | reflexivity | exact Hcu | reflexivity]] |].
      constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | repeat (apply has_type_weaken; auto)] |].
      constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | repeat (apply has_type_weaken; auto)] | repeat (apply Forall_map_fm_shift; auto)]. }
    unfold fm_shift; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_dyadic_le_step_st).
    set (u2 := tm_shift (tm_shift u0)); set (w2 := tm_shift (tm_shift w0)); set (b2 := tm_shift (tm_shift b0)).
    assert (Hu2 : has_type Gu u2 TyW2) by (repeat (apply has_type_weaken; auto)).
    assert (Hw2 : has_type Gu w2 TyW2) by (repeat (apply has_type_weaken; auto)).
    assert (Hb2 : has_type Gu b2 TyTwo) by (repeat (apply has_type_weaken; auto)).
    assert (Hbu : has_type Gu (TmVar 1) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
    assert (Hu' : has_type Gu (TmVar 0) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
    assert (Hf_u : has_type (TyW2 :: Gu) (TmPair (TmVar 0) (TmPair (tm_shift w2) (tm_shift b2))) TyDyadicLeSt)
      by (apply T_Pair; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Pair; apply has_type_weaken; auto]).
    assert (Hf_st_u : has_type (TyDyadicLeSt :: Gu) (TmNorm (dyadic_le_step_st (TmVar 0))) TyN1)
      by (eapply T_Norm, has_type_dyadic_le_step_st, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    assert (Hf_n_u : has_type (TyDyadicLeSt :: Gu) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong Gu Du _ _ _ u2 (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_u (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as Epu;
      unfold tm_subst0 in Epu; cbn [tm_subst scons] in Epu; rewrite !tm_subst_scons_shift in Epu.
    pose proof (ipv_eq_cong Gu Du _ _ _ _ _ Hf_st_u Epu) as Elu; unfold tm_subst0 in Elu; rewrite !tm_subst_Norm, !tm_subst_dyadic_le_step_st in Elu; cbn [tm_subst scons] in Elu.
    pose proof (ipv_eq_cong Gu Du _ _ _ _ _ Hf_n_u Epu) as Eru; unfold tm_subst0 in Eru; cbn [tm_subst scons] in Eru.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Elu |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Eru |].
    apply (ipv_list_exhaust_nd Gu Du TyTwo w2 _ eq_refl HDu Hw2 (Hgoal_wf Gu _ w2 b2 (has_type_Cons _ _ _ _ Hbu Hu') Hw2 Hb2)).
    + (* w2 = [] *)
      set (D3 := FmEq TyW2 w2 (TmNil TyTwo) :: Du).
      assert (HD3 : Forall (wf_fm Gu) D3) by (constructor; [apply WF_Eq; [exact Hw2 | apply has_type_Nil; auto] | exact HDu]).
      assert (Hf_w : has_type (TyW2 :: Gu) (TmPair (tm_shift (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmPair (TmVar 0) (tm_shift b2))) TyDyadicLeSt)
        by (apply T_Pair; [apply has_type_weaken; [reflexivity | apply has_type_Cons; auto] | apply T_Pair; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
      pose proof (ipv_eq_cong Gu D3 _ _ _ _ _ Hf_w (ND_Hyp _ _ Gu D3 _ Hcu HD3 (or_introl eq_refl))) as Epw;
        unfold tm_subst0 in Epw; cbn [tm_subst scons] in Epw; rewrite !tm_subst_scons_shift in Epw.
      pose proof (ipv_eq_cong Gu D3 _ _ _ _ _ Hf_st_u Epw) as Elw; unfold tm_subst0 in Elw; rewrite !tm_subst_Norm, !tm_subst_dyadic_le_step_st in Elw; cbn [tm_subst scons] in Elw.
      pose proof (ipv_eq_cong Gu D3 _ _ _ _ _ Hf_n_u Epw) as Erw; unfold tm_subst0 in Erw; cbn [tm_subst scons] in Erw.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Elw |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Erw |].
      pose proof (proj1 (proj2 (proj2 (dyadic_le_step_st_pair_eqs Gu D3 b2 HD3 Hb2))) (TmVar 1) (TmVar 0) Hbu Hu') as Hred.
      pose proof (ipv_eq_cong Gu D3 _ _ _ _ _ Hf_n_u Hred) as Hnred; unfold tm_subst0 in Hnred; cbn [tm_subst scons] in Hnred.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnred |].
      apply norm_DyadicLeSt_mono_nd;
        [ exact HD3 | apply has_type_Nil; auto | apply has_type_Nil; auto | apply has_type_False; auto
        | apply has_type_Cons; auto | apply has_type_Nil; auto | exact Hb2
        | apply Hnil_le_any; [exact HD3 | apply has_type_Cons; auto]
        | apply sub_refl_nd; [reflexivity | exact HD3 | eapply T_Norm, has_type_Nil; auto] ].
    + (* w2 = bw :: w' *)
      set (Gw := TyW2 :: TyTwo :: Gu); assert (Hcw : wf_ctx Gw = true) by (repeat (apply wf_ctx_cons; auto)).
      set (Dw := FmEq TyW2 (tm_shift (tm_shift w2)) (TmCons TyTwo (TmVar 1) (TmVar 0))
                 :: FmSub TyTwo TyW2 (TmVar 1) (tm_shift (tm_shift w2))
                 :: FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift w2))
                 :: map fm_shift (map fm_shift Du)).
      assert (HDw : Forall (wf_fm Gw) Dw).
      { constructor; [apply WF_Eq; [repeat (apply has_type_weaken; auto) | apply has_type_Cons; apply T_Var; [exact Hcw | reflexivity | exact Hcw | reflexivity]] |].
        constructor; [apply WF_Sub; [apply T_Var; [exact Hcw | reflexivity] | repeat (apply has_type_weaken; auto)] |].
        constructor; [apply WF_Sub; [apply T_Var; [exact Hcw | reflexivity] | repeat (apply has_type_weaken; auto)] | repeat (apply Forall_map_fm_shift; auto)]. }
      unfold fm_shift; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_dyadic_le_step_st, ?tm_ren_Cons).
      set (w4 := tm_shift (tm_shift w2)); set (b4 := tm_shift (tm_shift b2)).
      assert (Hw4 : has_type Gw w4 TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (Hb4 : has_type Gw b4 TyTwo) by (repeat (apply has_type_weaken; auto)).
      assert (Hbu4 : has_type Gw (TmVar 3) TyTwo) by (apply T_Var; [exact Hcw | reflexivity]).
      assert (Hu'4 : has_type Gw (TmVar 2) TyW2) by (apply T_Var; [exact Hcw | reflexivity]).
      assert (Hbw4 : has_type Gw (TmVar 1) TyTwo) by (apply T_Var; [exact Hcw | reflexivity]).
      assert (Hw'4 : has_type Gw (TmVar 0) TyW2) by (apply T_Var; [exact Hcw | reflexivity]).
      assert (Hf_w : has_type (TyW2 :: Gw) (TmPair (tm_shift (TmCons TyTwo (TmVar 3) (TmVar 2))) (TmPair (TmVar 0) (tm_shift b4))) TyDyadicLeSt)
        by (apply T_Pair; [apply has_type_weaken; [reflexivity | apply has_type_Cons; auto] | apply T_Pair; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
      assert (Hf_st_w : has_type (TyDyadicLeSt :: Gw) (TmNorm (dyadic_le_step_st (TmVar 0))) TyN1)
        by (eapply T_Norm, has_type_dyadic_le_step_st, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      assert (Hf_n_w : has_type (TyDyadicLeSt :: Gw) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (ipv_eq_cong Gw Dw _ _ _ w4 (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_w (ND_Hyp _ _ Gw Dw _ Hcw HDw (or_introl eq_refl))) as Epw;
        unfold tm_subst0 in Epw; cbn [tm_subst scons] in Epw; rewrite !tm_subst_scons_shift in Epw.
      pose proof (ipv_eq_cong Gw Dw _ _ _ _ _ Hf_st_w Epw) as Elw; unfold tm_subst0 in Elw; rewrite !tm_subst_Norm, !tm_subst_dyadic_le_step_st in Elw; cbn [tm_subst scons] in Elw.
      pose proof (ipv_eq_cong Gw Dw _ _ _ _ _ Hf_n_w Epw) as Erw; unfold tm_subst0 in Erw; cbn [tm_subst scons] in Erw.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Elw |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Erw |].
      pose proof (proj2 (proj2 (proj2 (dyadic_le_step_st_pair_eqs Gw Dw b4 HDw Hb4)))
                    (TmVar 3) (TmVar 2) (TmVar 1) (TmVar 0) Hbu4 Hu'4 Hbw4 Hw'4) as Hred.
      pose proof (ipv_eq_cong Gw Dw _ _ _ _ _ Hf_n_w Hred) as Hnred; unfold tm_subst0 in Hnred; cbn [tm_subst scons] in Hnred.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnred |].
      apply norm_DyadicLeSt_mono_nd;
        [ exact HDw | exact Hu'4 | exact Hw'4
        | apply has_type_IfB; [apply has_type_eq_tm; auto | exact Hb4 | apply has_type_NotB; auto]
        | apply has_type_Cons; auto | apply has_type_Cons; auto | exact Hb4
        | eapply ND_ImpE;
            [ apply ND_Ax; [exact HDw | apply (Ax_S5_NormMono Intuitionistic Gw TyW2 TyW2 _ _ Hu'4 (has_type_Cons _ _ _ _ Hbu4 Hu'4))]
            | apply cons_tail_sub_nd; [reflexivity | exact HDw | exact Hbu4 | exact Hu'4] ]
        | eapply ND_ImpE;
            [ apply ND_Ax; [exact HDw | apply (Ax_S5_NormMono Intuitionistic Gw TyW2 TyW2 _ _ Hw'4 (has_type_Cons _ _ _ _ Hbw4 Hw'4))]
            | apply cons_tail_sub_nd; [reflexivity | exact HDw | exact Hbw4 | exact Hw'4] ] ].
Qed.

(** Generic iterator over a single monotone state transition [g : \sigma \to \sigma]
    ignoring the list head: whenever [\|st\| \sqsubseteq \|B\|] and [\|g(s)\| \sqsubseteq \|s\|]
    for all [s], [F_B([], st) = st], [F_B(a :: v, st) = g(F_B(v, st))], [F_B] is bound-independent,
    and [g(F_B(v, st)) = F_B(v, g(st))]! *)
Definition dyadic_le_iter (v st B : tm) : tm :=
  TmListCata TyTwo TyDyadicLeSt v st (dyadic_le_step_st (TmSnd (TmVar 0))) B.

Lemma has_type_dyadic_le_iter : forall G rho_b v st B,
  has_type G v TyW2 ->
  has_type G st TyDyadicLeSt ->
  has_type G B rho_b ->
  has_type G (dyadic_le_iter v st B) TyDyadicLeSt.
Proof.
  intros G rho_b v st B Hv Hst HB; pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  unfold dyadic_le_iter; eapply has_type_ListCata;
    [ reflexivity | reflexivity | exact Hv | exact Hst
    | apply has_type_dyadic_le_step_st; eapply T_Snd, T_Var; [apply wf_ctx_cons; auto | reflexivity]
    | exact HB ].
Qed.

Lemma tm_ren_dyadic_le_iter : forall xi v st B,
  tm_ren xi (dyadic_le_iter v st B) = dyadic_le_iter (tm_ren xi v) (tm_ren xi st) (tm_ren xi B).
Proof.
  intros xi v st B; unfold dyadic_le_iter; rewrite tm_ren_ListCata, tm_ren_dyadic_le_step_st; reflexivity.
Qed.

Lemma tm_subst_dyadic_le_iter : forall sub v st B,
  tm_subst sub (dyadic_le_iter v st B) = dyadic_le_iter (tm_subst sub v) (tm_subst sub st) (tm_subst sub B).
Proof.
  intros sub v st B; unfold dyadic_le_iter; rewrite tm_subst_ListCata, tm_subst_dyadic_le_step_st; reflexivity.
Qed.

Lemma dyadic_le_iter_norm_le_nd : forall G Delta rho_b v st B,
  Forall (wf_fm G) Delta ->
  has_type G v TyW2 ->
  has_type G st TyDyadicLeSt ->
  has_type G B rho_b ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm st) (TmNorm B)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (dyadic_le_iter v st B)) (TmNorm B)).
Proof.
  intros G Delta rho_b v st B HDel Hv Hst HB Hle0.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  pose proof (has_type_closed _ _ _ HB) as Hrb.
  set (phi := FmSub TyN1 TyN1 (TmNorm (dyadic_le_iter (TmVar 0) (tm_shift st) (tm_shift B)))
                              (TmNorm (tm_shift B))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi; apply WF_Sub; eapply T_Norm;
      [ eapply has_type_dyadic_le_iter; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto | eapply has_type_weaken; eauto]
      | eapply has_type_weaken; eauto ]. }
  assert (Hsub0 : forall t, fm_subst0 t phi = FmSub TyN1 TyN1 (TmNorm (dyadic_le_iter t st B)) (TmNorm B)).
  { intro t; unfold phi, fm_subst0; cbn [fm_subst tm_subst]; rewrite tm_subst_dyadic_le_iter, !tm_subst_scons_shift; reflexivity. }
  rewrite <- (Hsub0 v).
  apply (ipv_list_ind_nd G Delta TyTwo v phi eq_refl HDel Hv Hwphi (D0_Sub _ _ _ _)).
  - rewrite (Hsub0 (TmNil TyTwo)).
    pose proof (list_cata_beta_nil_nd G Delta TyTwo TyDyadicLeSt rho_b
                  st (dyadic_le_step_st (TmSnd (TmVar 0))) B eq_refl eq_refl HDel Hst
                  (has_type_dyadic_le_step_st _ _ (T_Snd _ _ _ _ (T_Var _ 0 _ (wf_ctx_cons (TyProd TyTwo TyDyadicLeSt) G eq_refl Hctx) eq_refl)))
                  HB Hle0) as Hnil_eq.
    assert (Hf_n : has_type (TyDyadicLeSt :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_n Hnil_eq) as Hn; unfold tm_subst0 in Hn; cbn [tm_subst scons] in Hn.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn | exact Hle0].
  - set (G2 := TyW2 :: TyTwo :: G); assert (Hctx2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
    set (D2 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor;
        [ apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hctx2); intros [|k] ty Hk; exact Hk
        | repeat (apply Forall_map_fm_shift; auto) ]. }
    set (st2 := tm_shift (tm_shift st)); set (B2 := tm_shift (tm_shift B)).
    assert (Hst2 : has_type G2 st2 TyDyadicLeSt) by (repeat (apply has_type_weaken; auto)).
    assert (HB2 : has_type G2 B2 rho_b) by (repeat (eapply has_type_weaken; eauto)).
    assert (Ha : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hw : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (HIH : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (dyadic_le_iter (TmVar 0) st2 B2)) (TmNorm B2))).
    { assert (H0 : muIPV_nd G2 D2 (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      unfold phi in H0; cbn [fm_ren tm_ren] in H0; rewrite tm_ren_dyadic_le_iter in H0;
        unfold st2, B2, tm_shift in H0 |- *; rewrite !tm_ren_comp in H0 |- *;
        replace (fun x => up_ren S (S x)) with (fun x => S (S x)) in H0 by reflexivity; exact H0. }
    assert (Hgoal_eq : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
      FmSub TyN1 TyN1 (TmNorm (dyadic_le_iter (TmCons TyTwo (TmVar 1) (TmVar 0)) st2 B2)) (TmNorm B2)).
    { unfold phi, st2, B2; cbn [fm_subst tm_subst]; rewrite tm_subst_dyadic_le_iter; cbn [tm_subst scons].
      unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp, !tm_ren_as_subst; reflexivity. }
    rewrite Hgoal_eq.
    set (rec := dyadic_le_iter (TmVar 0) st2 B2).
    assert (Hrec : has_type G2 rec TyDyadicLeSt) by (eapply has_type_dyadic_le_iter; eauto).
    assert (Hsnd_pair : muIPV_nd G2 D2 (FmEq TyDyadicLeSt (TmSnd (TmPair (TmVar 1) rec)) rec))
      by (apply ND_Ax; [exact HD2 | apply (Ax_D2_Snd Intuitionistic G2 TyTwo TyDyadicLeSt (TmVar 1) rec Ha Hrec)]).
    assert (Hf_step : has_type (TyDyadicLeSt :: G2) (dyadic_le_step_st (TmVar 0)) TyDyadicLeSt)
      by (apply has_type_dyadic_le_step_st, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_step Hsnd_pair) as Hstep_red;
      unfold tm_subst0 in Hstep_red; rewrite !tm_subst_dyadic_le_step_st in Hstep_red; cbn [tm_subst scons] in Hstep_red.
    assert (Hf_n : has_type (TyDyadicLeSt :: G2) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_n Hstep_red) as Hn_step; unfold tm_subst0 in Hn_step; cbn [tm_subst scons] in Hn_step.
    assert (Hstep_le_B : muIPV_nd G2 D2
              (FmSub TyN1 TyN1
                (TmNorm (tm_subst0 (TmPair (TmVar 1) rec) (dyadic_le_step_st (TmSnd (TmVar 0)))))
                (TmNorm B2))).
    { unfold tm_subst0; rewrite tm_subst_dyadic_le_step_st; cbn [tm_subst scons].
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_step |].
      eapply ipv_sub_trans; [apply dyadic_le_step_st_norm_le_nd; [exact HD2 | exact Hrec] | exact HIH]. }
    pose proof (list_cata_beta_cons_nd G2 D2 TyTwo TyDyadicLeSt rho_b
                  st2 (dyadic_le_step_st (TmSnd (TmVar 0))) B2 (TmVar 1) (TmVar 0)
                  eq_refl eq_refl HD2 Hst2
                  (has_type_dyadic_le_step_st _ _ (T_Snd _ _ _ _ (T_Var _ 0 _ (wf_ctx_cons (TyProd TyTwo TyDyadicLeSt) G2 eq_refl Hctx2) eq_refl)))
                  HB2 Ha Hw Hstep_le_B) as Hbeta.
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_n Hbeta) as Hnbeta; unfold tm_subst0 in Hnbeta; cbn [tm_subst scons] in Hnbeta.
    change (TmListCata TyTwo TyDyadicLeSt (TmCons TyTwo (TmVar 1) (TmVar 0)) st2 (dyadic_le_step_st (TmSnd (TmVar 0))) B2)
      with (dyadic_le_iter (TmCons TyTwo (TmVar 1) (TmVar 0)) st2 B2) in Hnbeta.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnbeta | exact Hstep_le_B].
Qed.

Lemma dyadic_le_iter_nil_nd : forall G Delta rho_b st B,
  Forall (wf_fm G) Delta ->
  has_type G st TyDyadicLeSt ->
  has_type G B rho_b ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm st) (TmNorm B)) ->
  muIPV_nd G Delta (FmEq TyDyadicLeSt (dyadic_le_iter (TmNil TyTwo) st B) st).
Proof.
  intros G Delta rho_b st B HDel Hst HB Hle.
  pose proof (has_type_wf_ctx _ _ _ Hst) as Hctx.
  unfold dyadic_le_iter; apply (list_cata_beta_nil_nd G Delta TyTwo TyDyadicLeSt rho_b); auto.
  apply has_type_dyadic_le_step_st; eapply T_Snd, T_Var; [apply wf_ctx_cons; auto | reflexivity].
Qed.

Lemma dyadic_le_iter_cons_nd : forall G Delta rho_b a v st B,
  Forall (wf_fm G) Delta ->
  has_type G a TyTwo ->
  has_type G v TyW2 ->
  has_type G st TyDyadicLeSt ->
  has_type G B rho_b ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm st) (TmNorm B)) ->
  muIPV_nd G Delta
    (FmEq TyDyadicLeSt (dyadic_le_iter (TmCons TyTwo a v) st B)
                       (dyadic_le_step_st (dyadic_le_iter v st B))).
Proof.
  intros G Delta rho_b a v st B HDel Ha Hv Hst HB Hle.
  pose proof (has_type_wf_ctx _ _ _ Hst) as Hctx.
  set (rec := dyadic_le_iter v st B).
  assert (Hrec : has_type G rec TyDyadicLeSt) by (eapply has_type_dyadic_le_iter; eauto).
  pose proof (dyadic_le_iter_norm_le_nd G Delta rho_b v st B HDel Hv Hst HB Hle) as Hrec_le.
  assert (Hsnd : muIPV_nd G Delta (FmEq TyDyadicLeSt (TmSnd (TmPair a rec)) rec))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyDyadicLeSt a rec Ha Hrec)]).
  assert (Hf_s : has_type (TyDyadicLeSt :: G) (dyadic_le_step_st (TmVar 0)) TyDyadicLeSt)
    by (apply has_type_dyadic_le_step_st, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s Hsnd) as Hred;
    unfold tm_subst0 in Hred; rewrite !tm_subst_dyadic_le_step_st in Hred; cbn [tm_subst scons] in Hred.
  assert (Hf_n : has_type (TyDyadicLeSt :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_n Hred) as Hnred; unfold tm_subst0 in Hnred; cbn [tm_subst scons] in Hnred.
  assert (Hguard : muIPV_nd G Delta
                     (FmSub TyN1 TyN1
                       (TmNorm (tm_subst0 (TmPair a rec) (dyadic_le_step_st (TmSnd (TmVar 0)))))
                       (TmNorm B))).
  { unfold tm_subst0; rewrite tm_subst_dyadic_le_step_st; cbn [tm_subst scons].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnred |].
    eapply ipv_sub_trans; [apply dyadic_le_step_st_norm_le_nd; [exact HDel | exact Hrec] | exact Hrec_le]. }
  pose proof (list_cata_beta_cons_nd G Delta TyTwo TyDyadicLeSt rho_b
                st (dyadic_le_step_st (TmSnd (TmVar 0))) B a v eq_refl eq_refl HDel Hst
                (has_type_dyadic_le_step_st _ _ (T_Snd _ _ _ _ (T_Var _ 0 _ (wf_ctx_cons (TyProd TyTwo TyDyadicLeSt) G eq_refl Hctx) eq_refl)))
                HB Ha Hv Hguard) as Hbeta.
  unfold dyadic_le_iter at 1; eapply ipv_eq_trans; [exact Hbeta |].
  unfold tm_subst0; rewrite tm_subst_dyadic_le_step_st; cbn [tm_subst scons]; exact Hred.
Qed.

(** Bound-independence + 1-step commutation of [dyadic_le_iter]:
    1. [dyadic_le_iter v st B1 = dyadic_le_iter v st B2] whenever [\|st\| \sqsubseteq \|B_1\|, \|B_2\|];
    2. [dyadic_le_step_st (dyadic_le_iter v st B) = dyadic_le_iter v (dyadic_le_step_st st) B]. *)
Lemma dyadic_le_iter_bound_indep_nd : forall G Delta rho1 rho2 v st B1 B2,
  Forall (wf_fm G) Delta ->
  has_type G v TyW2 ->
  has_type G st TyDyadicLeSt ->
  has_type G B1 rho1 ->
  has_type G B2 rho2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm st) (TmNorm B1)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm st) (TmNorm B2)) ->
  muIPV_nd G Delta (FmEq TyDyadicLeSt (dyadic_le_iter v st B1) (dyadic_le_iter v st B2)).
Proof.
  intros G Delta rho1 rho2 v st B1 B2 HDel Hv Hst HB1 HB2 Hle1 Hle2.
  set (phi := FmEq TyDyadicLeSt
                (dyadic_le_iter (TmVar 0) (tm_shift st) (tm_shift B1))
                (dyadic_le_iter (TmVar 0) (tm_shift st) (tm_shift B2))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi; apply WF_Eq; eapply has_type_dyadic_le_iter;
      [ apply T_Var; [apply wf_ctx_cons; [reflexivity | exact (has_type_wf_ctx _ _ _ Hv)] | reflexivity]
      | apply has_type_weaken; auto | eapply has_type_weaken; eauto
      | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact (has_type_wf_ctx _ _ _ Hv)] | reflexivity]
      | apply has_type_weaken; auto | eapply has_type_weaken; eauto ]. }
  assert (Hsub0 : forall t, fm_subst0 t phi = FmEq TyDyadicLeSt (dyadic_le_iter t st B1) (dyadic_le_iter t st B2)).
  { intro t; unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_dyadic_le_iter, !tm_subst_scons_shift; reflexivity. }
  rewrite <- (Hsub0 v).
  apply (ipv_list_ind_nd G Delta TyTwo v phi eq_refl HDel Hv Hwphi (D0_Eq _ _ _)).
  - rewrite (Hsub0 (TmNil TyTwo)).
    eapply ipv_eq_trans;
      [ eapply dyadic_le_iter_nil_nd; eauto
      | apply ipv_eq_sym; eapply dyadic_le_iter_nil_nd; eauto ].
  - set (G2 := TyW2 :: TyTwo :: G); assert (Hctx2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; [reflexivity |]); exact (has_type_wf_ctx _ _ _ Hv)).
    set (D2 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor;
        [ apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hctx2); intros [|k] ty Hk; exact Hk
        | repeat (apply Forall_map_fm_shift; auto) ]. }
    set (st2 := tm_shift (tm_shift st)); set (B1_2 := tm_shift (tm_shift B1)); set (B2_2 := tm_shift (tm_shift B2)).
    assert (Hst2 : has_type G2 st2 TyDyadicLeSt) by (repeat (apply has_type_weaken; auto)).
    assert (HB1_2 : has_type G2 B1_2 rho1) by (repeat (eapply has_type_weaken; eauto)).
    assert (HB2_2 : has_type G2 B2_2 rho2) by (repeat (eapply has_type_weaken; eauto)).
    assert (Hle1_2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm st2) (TmNorm B1_2))).
    { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl Hle1)) as Hw1.
      exact (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw1 D2 HD2 (fun f Hf => or_intror Hf)). }
    assert (Hle2_2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm st2) (TmNorm B2_2))).
    { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl Hle2)) as Hw2.
      exact (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw2 D2 HD2 (fun f Hf => or_intror Hf)). }
    assert (HIH : muIPV_nd G2 D2 (FmEq TyDyadicLeSt (dyadic_le_iter (TmVar 0) st2 B1_2) (dyadic_le_iter (TmVar 0) st2 B2_2))).
    { assert (H0 : muIPV_nd G2 D2 (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      unfold phi in H0; cbn [fm_ren] in H0; rewrite !tm_ren_dyadic_le_iter in H0;
        unfold st2, B1_2, B2_2, tm_shift in H0 |- *; rewrite !tm_ren_comp in H0 |- *;
        replace (fun x => up_ren S (S x)) with (fun x => S (S x)) in H0 by reflexivity; exact H0. }
    assert (Hgoal_eq : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
      FmEq TyDyadicLeSt (dyadic_le_iter (TmCons TyTwo (TmVar 1) (TmVar 0)) st2 B1_2)
                        (dyadic_le_iter (TmCons TyTwo (TmVar 1) (TmVar 0)) st2 B2_2)).
    { unfold phi, st2, B1_2, B2_2; cbn [fm_subst]; rewrite !tm_subst_dyadic_le_iter; cbn [tm_subst scons];
        unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp, !tm_ren_as_subst; reflexivity. }
    rewrite Hgoal_eq.
    assert (Hf_s : has_type (TyDyadicLeSt :: G2) (dyadic_le_step_st (TmVar 0)) TyDyadicLeSt)
      by (apply has_type_dyadic_le_step_st, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_s HIH) as Hstep_cong;
      unfold tm_subst0 in Hstep_cong; rewrite !tm_subst_dyadic_le_step_st in Hstep_cong; cbn [tm_subst scons] in Hstep_cong.
    eapply ipv_eq_trans;
      [ eapply dyadic_le_iter_cons_nd; [exact HD2 | apply T_Var; [exact Hctx2 | reflexivity] | apply T_Var; [exact Hctx2 | reflexivity] | exact Hst2 | exact HB1_2 | exact Hle1_2]
      | eapply ipv_eq_trans;
          [ exact Hstep_cong
          | apply ipv_eq_sym; eapply dyadic_le_iter_cons_nd; [exact HD2 | apply T_Var; [exact Hctx2 | reflexivity] | apply T_Var; [exact Hctx2 | reflexivity] | exact Hst2 | exact HB2_2 | exact Hle2_2] ] ].
Qed.

Lemma dyadic_le_iter_comm_step_nd : forall G Delta rho_b v st B,
  Forall (wf_fm G) Delta ->
  has_type G v TyW2 ->
  has_type G st TyDyadicLeSt ->
  has_type G B rho_b ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm st) (TmNorm B)) ->
  muIPV_nd G Delta
    (FmEq TyDyadicLeSt
      (dyadic_le_step_st (dyadic_le_iter v st B))
      (dyadic_le_iter v (dyadic_le_step_st st) B)).
Proof.
  intros G Delta rho_b v st B HDel Hv Hst HB Hle.
  assert (Hle_s : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (dyadic_le_step_st st)) (TmNorm B)))
    by (eapply ipv_sub_trans; [apply dyadic_le_step_st_norm_le_nd; auto | exact Hle]).
  set (phi := FmEq TyDyadicLeSt
                (dyadic_le_step_st (dyadic_le_iter (TmVar 0) (tm_shift st) (tm_shift B)))
                (dyadic_le_iter (TmVar 0) (dyadic_le_step_st (tm_shift st)) (tm_shift B))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi; apply WF_Eq;
      [ apply has_type_dyadic_le_step_st; eapply has_type_dyadic_le_iter;
          [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact (has_type_wf_ctx _ _ _ Hv)] | reflexivity] | apply has_type_weaken; auto | eapply has_type_weaken; eauto]
      | eapply has_type_dyadic_le_iter;
          [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact (has_type_wf_ctx _ _ _ Hv)] | reflexivity] | apply has_type_dyadic_le_step_st, has_type_weaken; auto | eapply has_type_weaken; eauto] ]. }
  assert (Hsub0 : forall t, fm_subst0 t phi =
    FmEq TyDyadicLeSt (dyadic_le_step_st (dyadic_le_iter t st B)) (dyadic_le_iter t (dyadic_le_step_st st) B)).
  { intro t; unfold phi, fm_subst0; cbn [fm_subst]; repeat (rewrite ?tm_subst_dyadic_le_step_st, ?tm_subst_dyadic_le_iter); rewrite !tm_subst_scons_shift; cbn [tm_subst scons]; reflexivity. }
  rewrite <- (Hsub0 v).
  apply (ipv_list_ind_nd G Delta TyTwo v phi eq_refl HDel Hv Hwphi (D0_Eq _ _ _)).
  - rewrite (Hsub0 (TmNil TyTwo)).
    assert (Hf_s : has_type (TyDyadicLeSt :: G) (dyadic_le_step_st (TmVar 0)) TyDyadicLeSt)
      by (apply has_type_dyadic_le_step_st, T_Var; [apply wf_ctx_cons; [reflexivity | exact (has_type_wf_ctx _ _ _ Hv)] | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s (dyadic_le_iter_nil_nd G Delta rho_b st B HDel Hst HB Hle)) as H1;
      unfold tm_subst0 in H1; rewrite !tm_subst_dyadic_le_step_st in H1; cbn [tm_subst scons] in H1.
    eapply ipv_eq_trans;
      [ exact H1
      | apply ipv_eq_sym, (dyadic_le_iter_nil_nd G Delta rho_b (dyadic_le_step_st st) B HDel (has_type_dyadic_le_step_st _ _ Hst) HB Hle_s) ].
  - set (G2 := TyW2 :: TyTwo :: G); assert (Hctx2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; [reflexivity |]); exact (has_type_wf_ctx _ _ _ Hv)).
    set (D2 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor;
        [ apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hctx2); intros [|k] ty Hk; exact Hk
        | repeat (apply Forall_map_fm_shift; auto) ]. }
    set (st2 := tm_shift (tm_shift st)); set (B2 := tm_shift (tm_shift B)).
    assert (Hst2 : has_type G2 st2 TyDyadicLeSt) by (repeat (apply has_type_weaken; auto)).
    assert (HB2 : has_type G2 B2 rho_b) by (repeat (eapply has_type_weaken; eauto)).
    assert (Hle2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm st2) (TmNorm B2))).
    { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl Hle)) as Hw1.
      exact (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw1 D2 HD2 (fun f Hf => or_intror Hf)). }
    assert (Hles2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (dyadic_le_step_st st2)) (TmNorm B2))).
    { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl Hle_s)) as Hw1.
      unfold fm_shift in Hw1; cbn [fm_ren tm_ren] in Hw1; rewrite !tm_ren_dyadic_le_step_st in Hw1.
      exact (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw1 D2 HD2 (fun f Hf => or_intror Hf)). }
    assert (HIH : muIPV_nd G2 D2
                    (FmEq TyDyadicLeSt
                      (dyadic_le_step_st (dyadic_le_iter (TmVar 0) st2 B2))
                      (dyadic_le_iter (TmVar 0) (dyadic_le_step_st st2) B2))).
    { assert (H0 : muIPV_nd G2 D2 (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      unfold phi in H0; cbn [fm_ren] in H0; repeat (rewrite ?tm_ren_dyadic_le_step_st, ?tm_ren_dyadic_le_iter in H0);
        unfold st2, B2, tm_shift in H0 |- *; rewrite !tm_ren_comp in H0 |- *;
        replace (fun x => up_ren S (S x)) with (fun x => S (S x)) in H0 by reflexivity; exact H0. }
    assert (Hgoal_eq : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
      FmEq TyDyadicLeSt
        (dyadic_le_step_st (dyadic_le_iter (TmCons TyTwo (TmVar 1) (TmVar 0)) st2 B2))
        (dyadic_le_iter (TmCons TyTwo (TmVar 1) (TmVar 0)) (dyadic_le_step_st st2) B2)).
    { unfold phi, st2, B2; cbn [fm_subst]; repeat (rewrite ?tm_subst_dyadic_le_step_st, ?tm_subst_dyadic_le_iter); cbn [tm_subst scons];
        unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp, !tm_ren_as_subst; reflexivity. }
    rewrite Hgoal_eq.
    assert (Hf_s : has_type (TyDyadicLeSt :: G2) (dyadic_le_step_st (TmVar 0)) TyDyadicLeSt)
      by (apply has_type_dyadic_le_step_st, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_s
                  (dyadic_le_iter_cons_nd G2 D2 rho_b (TmVar 1) (TmVar 0) st2 B2 HD2
                     (T_Var G2 1 _ Hctx2 eq_refl) (T_Var G2 0 _ Hctx2 eq_refl) Hst2 HB2 Hle2)) as H1;
      unfold tm_subst0 in H1; rewrite !tm_subst_dyadic_le_step_st in H1; cbn [tm_subst scons] in H1.
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_s HIH) as H2;
      unfold tm_subst0 in H2; rewrite !tm_subst_dyadic_le_step_st in H2; cbn [tm_subst scons] in H2.
    eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 |]].
    apply ipv_eq_sym, (dyadic_le_iter_cons_nd G2 D2 rho_b (TmVar 1) (TmVar 0) (dyadic_le_step_st st2) B2 HD2
                         (T_Var G2 1 _ Hctx2 eq_refl) (T_Var G2 0 _ Hctx2 eq_refl)
                         (has_type_dyadic_le_step_st _ _ Hst2) HB2 Hles2).
Qed.

Lemma dyadic_le_iter_fix_nil_nd : forall G Delta rho_b v b B,
  Forall (wf_fm G) Delta ->
  has_type G v TyW2 ->
  has_type G b TyTwo ->
  has_type G B rho_b ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) b))) (TmNorm B)) ->
  muIPV_nd G Delta
    (FmEq TyDyadicLeSt
      (dyadic_le_iter v (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) b)) B)
      (TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) b))).
Proof.
  intros G Delta rho_b v b B HDel Hv Hb HB Hle.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  set (st0 := TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) b)).
  assert (Hst0 : has_type G st0 TyDyadicLeSt)
    by (apply T_Pair; [apply has_type_Nil; auto | apply T_Pair; [apply has_type_Nil; auto | exact Hb]]).
  set (phi := FmEq TyDyadicLeSt (dyadic_le_iter (TmVar 0) (tm_shift st0) (tm_shift B)) (tm_shift st0)).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi; apply WF_Eq;
      [ eapply has_type_dyadic_le_iter; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto | eapply has_type_weaken; eauto]
      | apply has_type_weaken; auto ]. }
  assert (Hsub0 : forall t, fm_subst0 t phi = FmEq TyDyadicLeSt (dyadic_le_iter t st0 B) st0).
  { intro t; unfold phi, fm_subst0; cbn [fm_subst]; rewrite tm_subst_dyadic_le_iter, !tm_subst_scons_shift; reflexivity. }
  rewrite <- (Hsub0 v).
  apply (ipv_list_ind_nd G Delta TyTwo v phi eq_refl HDel Hv Hwphi (D0_Eq _ _ _)).
  - rewrite (Hsub0 (TmNil TyTwo)); eapply dyadic_le_iter_nil_nd; eauto.
  - set (G2 := TyW2 :: TyTwo :: G); assert (Hctx2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
    set (D2 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor;
        [ apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hctx2); intros [|k] ty Hk; exact Hk
        | repeat (apply Forall_map_fm_shift; auto) ]. }
    set (st2 := tm_shift (tm_shift st0)); set (B2 := tm_shift (tm_shift B)).
    assert (Hst2 : has_type G2 st2 TyDyadicLeSt) by (repeat (apply has_type_weaken; auto)).
    assert (HB2 : has_type G2 B2 rho_b) by (repeat (eapply has_type_weaken; eauto)).
    assert (Hle2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm st2) (TmNorm B2))).
    { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl Hle)) as Hw1.
      exact (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw1 D2 HD2 (fun f Hf => or_intror Hf)). }
    assert (HIH : muIPV_nd G2 D2 (FmEq TyDyadicLeSt (dyadic_le_iter (TmVar 0) st2 B2) st2)).
    { assert (H0 : muIPV_nd G2 D2 (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      unfold phi in H0; cbn [fm_ren] in H0; rewrite tm_ren_dyadic_le_iter in H0;
        unfold st2, B2, tm_shift in H0 |- *; rewrite !tm_ren_comp in H0 |- *;
        replace (fun x => up_ren S (S x)) with (fun x => S (S x)) in H0 by reflexivity; exact H0. }
    assert (Hgoal_eq : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
      FmEq TyDyadicLeSt (dyadic_le_iter (TmCons TyTwo (TmVar 1) (TmVar 0)) st2 B2) st2).
    { unfold phi, st2, B2; cbn [fm_subst]; rewrite tm_subst_dyadic_le_iter; cbn [tm_subst scons];
        unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp, !tm_ren_as_subst; reflexivity. }
    rewrite Hgoal_eq.
    eapply ipv_eq_trans;
      [ eapply dyadic_le_iter_cons_nd; [exact HD2 | apply T_Var; [exact Hctx2 | reflexivity] | apply T_Var; [exact Hctx2 | reflexivity] | exact Hst2 | exact HB2 | exact Hle2] |].
    assert (Hf_s : has_type (TyDyadicLeSt :: G2) (dyadic_le_step_st (TmVar 0)) TyDyadicLeSt)
      by (apply has_type_dyadic_le_step_st, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_s HIH) as H1;
      unfold tm_subst0 in H1; rewrite !tm_subst_dyadic_le_step_st in H1; cbn [tm_subst scons] in H1.
    eapply ipv_eq_trans; [exact H1 |].
    unfold st2, st0; cbn [tm_ren].
    exact (proj1 (dyadic_le_step_st_pair_eqs G2 D2 (tm_shift (tm_shift b)) HD2 (has_type_weaken _ TyW2 _ _ eq_refl (has_type_weaken G TyTwo _ _ eq_refl Hb)))).
Qed.

(** General accumulator helper [\mathsf{TmDyadicLeAcc}(u, w, acc)] (with [\mathsf{TmDyadicLe}(u, w) \equiv \mathsf{TmDyadicLeAcc}(u, w, \mathsf{tt})]). *)
Definition TmDyadicLeAcc (u w acc : tm) : tm :=
  let init_st := TmPair u (TmPair w acc) in
  TmSnd (TmSnd (dyadic_le_iter (TmCons TyTwo TmFalse w) init_st init_st)).

Lemma has_type_DyadicLeAcc : forall G u w acc,
  has_type G u TyW2 -> has_type G w TyW2 -> has_type G acc TyTwo ->
  has_type G (TmDyadicLeAcc u w acc) TyTwo.
Proof.
  intros G u w acc Hu Hw Ha; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold TmDyadicLeAcc; cbv zeta.
  eapply T_Snd, T_Snd, (has_type_dyadic_le_iter G TyDyadicLeSt);
    [ apply has_type_Cons; [apply has_type_False; exact Hctx | exact Hw]
    | apply T_Pair; [exact Hu | apply T_Pair; [exact Hw | exact Ha]]
    | apply T_Pair; [exact Hu | apply T_Pair; [exact Hw | exact Ha]] ].
Qed.

Lemma tm_ren_DyadicLeAcc : forall xi u w acc,
  tm_ren xi (TmDyadicLeAcc u w acc) = TmDyadicLeAcc (tm_ren xi u) (tm_ren xi w) (tm_ren xi acc).
Proof.
  intros xi u w acc; unfold TmDyadicLeAcc; cbv zeta; cbn [tm_ren]; do 2 f_equal;
    rewrite tm_ren_dyadic_le_iter; cbn [tm_ren]; rewrite ?tm_ren_Cons, ?tm_ren_False_local; reflexivity.
Qed.

Lemma tm_subst_DyadicLeAcc : forall sub u w acc,
  tm_subst sub (TmDyadicLeAcc u w acc) = TmDyadicLeAcc (tm_subst sub u) (tm_subst sub w) (tm_subst sub acc).
Proof.
  intros sub u w acc; unfold TmDyadicLeAcc; cbv zeta; cbn [tm_subst]; do 2 f_equal;
    rewrite tm_subst_dyadic_le_iter; cbn [tm_subst]; rewrite ?tm_subst_Cons, ?tm_subst_False; reflexivity.
Qed.

Lemma dyadic_le_acc_eqs : forall G Delta acc,
  Forall (wf_fm G) Delta ->
  has_type G acc TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLeAcc (TmNil TyTwo) (TmNil TyTwo) acc) acc) /\
  (forall bw w',
     has_type G bw TyTwo -> has_type G w' TyW2 ->
     muIPV_nd G Delta (FmEq TyTwo (TmDyadicLeAcc (TmNil TyTwo) (TmCons TyTwo bw w') acc) TmTrue)) /\
  (forall bu u',
     has_type G bu TyTwo -> has_type G u' TyW2 ->
     muIPV_nd G Delta (FmEq TyTwo (TmDyadicLeAcc (TmCons TyTwo bu u') (TmNil TyTwo) acc) TmFalse)) /\
  (forall bu u' bw w',
     has_type G bu TyTwo -> has_type G u' TyW2 ->
     has_type G bw TyTwo -> has_type G w' TyW2 ->
     muIPV_nd G Delta
       (FmEq TyTwo
         (TmDyadicLeAcc (TmCons TyTwo bu u') (TmCons TyTwo bw w') acc)
         (TmDyadicLeAcc u' w' (TmIfB (eq_tm TyTwo bu bw) acc (TmNotB bu))))).
Proof.
  intros G Delta acc HDel Hacc.
  pose proof (has_type_wf_ctx _ _ _ Hacc) as Hctx.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; auto).
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hsnd_snd_triple : forall u w b,
    has_type G u TyW2 -> has_type G w TyW2 -> has_type G b TyTwo ->
    muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmSnd (TmPair u (TmPair w b)))) b)).
  { intros u w b Hu Hw Hb.
    assert (Hs1 : muIPV_nd G Delta (FmEq (TyProd TyW2 TyTwo) (TmSnd (TmPair u (TmPair w b))) (TmPair w b)))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyW2 (TyProd TyW2 TyTwo) u (TmPair w b) Hu (T_Pair _ _ _ _ _ Hw Hb))]).
    assert (Hf : has_type (TyProd TyW2 TyTwo :: G) (TmSnd (TmVar 0)) TyTwo)
      by (eapply T_Snd, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf Hs1) as Hc; unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc.
    eapply ipv_eq_trans; [exact Hc | apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyW2 TyTwo w b Hw Hb)]]. }
  assert (Hf_ss : has_type (TyDyadicLeSt :: G) (TmSnd (TmSnd (TmVar 0))) TyTwo)
    by (eapply T_Snd, T_Snd, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  repeat split.
  - (* ([], []) *)
    set (init := TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) acc)).
    assert (Hinit : has_type G init TyDyadicLeSt) by (apply T_Pair; [exact Hnil | apply T_Pair; auto]).
    assert (Hrefl : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm init) (TmNorm init)))
      by (apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; exact Hinit]).
    assert (H1 : muIPV_nd G Delta (FmEq TyDyadicLeSt (dyadic_le_iter (TmCons TyTwo TmFalse (TmNil TyTwo)) init init) init)).
    { eapply ipv_eq_trans;
        [ apply (dyadic_le_iter_cons_nd G Delta TyDyadicLeSt TmFalse (TmNil TyTwo) init init HDel Hff Hnil Hinit Hinit Hrefl) |].
      eapply ipv_eq_trans;
        [ apply (dyadic_le_iter_comm_step_nd G Delta TyDyadicLeSt (TmNil TyTwo) init init HDel Hnil Hinit Hinit Hrefl) |].
      eapply ipv_eq_trans;
        [ apply (dyadic_le_iter_nil_nd G Delta TyDyadicLeSt (dyadic_le_step_st init) init HDel
                   (has_type_dyadic_le_step_st _ _ Hinit) Hinit
                   (dyadic_le_step_st_norm_le_nd G Delta init HDel Hinit)) |].
      exact (proj1 (dyadic_le_step_st_pair_eqs G Delta acc HDel Hacc)). }
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_ss H1) as Hc; unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc.
    unfold TmDyadicLeAcc; cbv zeta; eapply ipv_eq_trans; [exact Hc | apply Hsnd_snd_triple; auto].
  - (* ([], bw :: w') *)
    intros bw w' Hbw Hw'.
    set (w := TmCons TyTwo bw w').
    assert (Hw : has_type G w TyW2) by (apply has_type_Cons; auto).
    set (init := TmPair (TmNil TyTwo) (TmPair w acc)).
    assert (Hinit : has_type G init TyDyadicLeSt) by (apply T_Pair; [exact Hnil | apply T_Pair; auto]).
    assert (Hrefl : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm init) (TmNorm init)))
      by (apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; exact Hinit]).
    set (fix_t := TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmTrue)).
    assert (Hfix_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm fix_t) (TmNorm init))).
    { apply norm_DyadicLeSt_mono_nd;
        [ exact HDel | exact Hnil | exact Hnil | exact Htt | exact Hnil | exact Hw | exact Hacc
        | apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; exact Hnil]
        | eapply ipv_sub_eq_l; [apply ipv_eq_sym, (norm_Nil_3_nd TyTwo G Delta eq_refl Hctx HDel) | apply norm_W2_ge_3_nd; auto] ]. }
    assert (Hf_it : has_type (TyDyadicLeSt :: G) (dyadic_le_iter (tm_shift w) (TmVar 0) (tm_shift init)) TyDyadicLeSt)
      by (apply (has_type_dyadic_le_iter _ TyDyadicLeSt); [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
    pose proof (proj1 (proj2 (dyadic_le_step_st_pair_eqs G Delta acc HDel Hacc)) bw w' Hbw Hw') as Hstep0.
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_it Hstep0) as Hc_it;
      unfold tm_subst0 in Hc_it; rewrite !tm_subst_dyadic_le_iter, !tm_subst_scons_shift in Hc_it; cbn [tm_subst scons] in Hc_it.
    assert (H1 : muIPV_nd G Delta (FmEq TyDyadicLeSt (dyadic_le_iter (TmCons TyTwo TmFalse w) init init) fix_t)).
    { eapply ipv_eq_trans; [eapply dyadic_le_iter_cons_nd; eauto |].
      eapply ipv_eq_trans; [eapply dyadic_le_iter_comm_step_nd; eauto |].
      eapply ipv_eq_trans; [exact Hc_it |].
      eapply dyadic_le_iter_fix_nil_nd; eauto. }
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_ss H1) as Hc; unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc.
    unfold TmDyadicLeAcc; cbv zeta; eapply ipv_eq_trans; [exact Hc | apply Hsnd_snd_triple; auto].
  - (* (bu :: u', []) *)
    intros bu u' Hbu Hu'.
    set (u := TmCons TyTwo bu u').
    assert (Hu : has_type G u TyW2) by (apply has_type_Cons; auto).
    set (init := TmPair u (TmPair (TmNil TyTwo) acc)).
    assert (Hinit : has_type G init TyDyadicLeSt) by (apply T_Pair; [exact Hu | apply T_Pair; auto]).
    assert (Hrefl : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm init) (TmNorm init)))
      by (apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; exact Hinit]).
    set (fix_f := TmPair (TmNil TyTwo) (TmPair (TmNil TyTwo) TmFalse)).
    assert (H1 : muIPV_nd G Delta (FmEq TyDyadicLeSt (dyadic_le_iter (TmCons TyTwo TmFalse (TmNil TyTwo)) init init) fix_f)).
    { eapply ipv_eq_trans; [eapply dyadic_le_iter_cons_nd; eauto |].
      eapply ipv_eq_trans; [eapply dyadic_le_iter_comm_step_nd; eauto |].
      eapply ipv_eq_trans;
        [ apply (dyadic_le_iter_nil_nd G Delta TyDyadicLeSt (dyadic_le_step_st init) init HDel
                   (has_type_dyadic_le_step_st _ _ Hinit) Hinit
                   (dyadic_le_step_st_norm_le_nd G Delta init HDel Hinit)) |].
      exact (proj1 (proj2 (proj2 (dyadic_le_step_st_pair_eqs G Delta acc HDel Hacc))) bu u' Hbu Hu'). }
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_ss H1) as Hc; unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc.
    unfold TmDyadicLeAcc; cbv zeta; eapply ipv_eq_trans; [exact Hc | apply Hsnd_snd_triple; auto].
  - (* (bu :: u', bw :: w') *)
    intros bu u' bw w' Hbu Hu' Hbw Hw'.
    set (u := TmCons TyTwo bu u'); set (w := TmCons TyTwo bw w').
    assert (Hu : has_type G u TyW2) by (apply has_type_Cons; auto).
    assert (Hw : has_type G w TyW2) by (apply has_type_Cons; auto).
    set (acc' := TmIfB (eq_tm TyTwo bu bw) acc (TmNotB bu)).
    assert (Hacc' : has_type G acc' TyTwo)
      by (apply has_type_IfB; [apply has_type_eq_tm; auto | exact Hacc | apply has_type_NotB; exact Hbu]).
    set (init := TmPair u (TmPair w acc)).
    set (init' := TmPair u' (TmPair w' acc')).
    assert (Hinit : has_type G init TyDyadicLeSt) by (apply T_Pair; [exact Hu | apply T_Pair; auto]).
    assert (Hinit' : has_type G init' TyDyadicLeSt) by (apply T_Pair; [exact Hu' | apply T_Pair; auto]).
    assert (Hrefl : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm init) (TmNorm init)))
      by (apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; exact Hinit]).
    assert (Hrefl' : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm init') (TmNorm init')))
      by (apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; exact Hinit']).
    pose proof (proj2 (proj2 (proj2 (dyadic_le_step_st_pair_eqs G Delta acc HDel Hacc))) bu u' bw w' Hbu Hu' Hbw Hw') as Hstep0.
    assert (Hinit'_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm init') (TmNorm init))).
    { assert (Hf_n : has_type (TyDyadicLeSt :: G) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_n Hstep0) as Hn; unfold tm_subst0 in Hn; cbn [tm_subst scons] in Hn.
      eapply ipv_sub_eq_l; [exact Hn | apply dyadic_le_step_st_norm_le_nd; auto]. }
    assert (Hf_it : has_type (TyDyadicLeSt :: G) (dyadic_le_iter (tm_shift w) (TmVar 0) (tm_shift init)) TyDyadicLeSt)
      by (apply (has_type_dyadic_le_iter _ TyDyadicLeSt); [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_it Hstep0) as Hc_it;
      unfold tm_subst0 in Hc_it; rewrite !tm_subst_dyadic_le_iter, !tm_subst_scons_shift in Hc_it; cbn [tm_subst scons] in Hc_it.
    (* Notice: dyadic_le_iter (bw :: w') init' init = dyadic_le_step_st (dyadic_le_iter w' init' init) = dyadic_le_iter (ff :: w') init' init = dyadic_le_iter (ff :: w') init' init'! *)
    assert (H1 : muIPV_nd G Delta
                   (FmEq TyDyadicLeSt
                     (dyadic_le_iter (TmCons TyTwo TmFalse w) init init)
                     (dyadic_le_iter (TmCons TyTwo TmFalse w') init' init'))).
    { eapply ipv_eq_trans; [eapply dyadic_le_iter_cons_nd; eauto |].
      eapply ipv_eq_trans; [eapply dyadic_le_iter_comm_step_nd; eauto |].
      eapply ipv_eq_trans; [exact Hc_it |].
      eapply ipv_eq_trans; [apply (dyadic_le_iter_cons_nd G Delta TyDyadicLeSt bw w' init' init HDel Hbw Hw' Hinit' Hinit Hinit'_le) |].
      eapply ipv_eq_trans; [apply ipv_eq_sym, (dyadic_le_iter_cons_nd G Delta TyDyadicLeSt TmFalse w' init' init HDel Hff Hw' Hinit' Hinit Hinit'_le) |].
      apply (dyadic_le_iter_bound_indep_nd G Delta TyDyadicLeSt TyDyadicLeSt (TmCons TyTwo TmFalse w') init' init init'
               HDel (has_type_Cons _ _ _ _ Hff Hw') Hinit' Hinit Hinit' Hinit'_le Hrefl'). }
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_ss H1) as Hc; unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc.
    exact Hc.
Qed.

Local Opaque dyadic_le_iter.

(** Boolean helper identities in [\mu\mathsf{IPV}] for deriving the closed recursion equations
    and discrete total-order laws of [\mathsf{TmDyadicLe}]. *)

Lemma bool_eq_true_or_false_nd : forall G Delta b chi,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  wf_fm G chi ->
  muIPV_nd G (FmEq TyTwo b TmFalse :: Delta) chi ->
  muIPV_nd G (FmEq TyTwo b TmTrue :: Delta) chi ->
  muIPV_nd G Delta chi.
Proof.
  intros G Delta b chi HDel Hb _ Hff Htt.
  eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact Hb] | exact Hff | exact Htt].
Qed.

Lemma eq_tm_TyTwo_cases_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (eq_tm TyTwo TmFalse TmFalse) TmTrue) /\
  muIPV_nd G Delta (FmEq TyTwo (eq_tm TyTwo TmTrue TmTrue) TmTrue) /\
  muIPV_nd G Delta (FmEq TyTwo (eq_tm TyTwo TmFalse TmTrue) TmFalse) /\
  muIPV_nd G Delta (FmEq TyTwo (eq_tm TyTwo TmTrue TmFalse) TmFalse).
Proof.
  intros G Delta Hctx HDel.
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  repeat split.
  - eapply (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyTwo G Delta TmFalse TmFalse eq_refl HDel Hff Hff)).
    apply ND_EqI; auto.
  - eapply (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyTwo G Delta TmTrue TmTrue eq_refl HDel Htt Htt)).
    apply ND_EqI; auto.
  - eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G Delta _ HDel (has_type_eq_tm TyTwo G _ _ eq_refl Hff Htt))).
    apply ND_ImpI; [apply WF_Eq; [apply has_type_eq_tm; auto | exact Htt] |].
    set (D1 := FmEq TyTwo (eq_tm TyTwo TmFalse TmTrue) TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | exact Htt] | exact HDel]).
    pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyTwo G D1 TmFalse TmTrue eq_refl HD1 Hff Htt)
                  (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Heq.
    eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD1] | exact Heq].
  - eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G Delta _ HDel (has_type_eq_tm TyTwo G _ _ eq_refl Htt Hff))).
    apply ND_ImpI; [apply WF_Eq; [apply has_type_eq_tm; auto | exact Htt] |].
    set (D1 := FmEq TyTwo (eq_tm TyTwo TmTrue TmFalse) TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | exact Htt] | exact HDel]).
    pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyTwo G D1 TmTrue TmFalse eq_refl HD1 Htt Hff)
                  (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Heq.
    eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD1] | apply ipv_eq_sym; exact Heq].
Qed.

Lemma andB_simps_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (TmAndB b TmTrue) b) /\
  muIPV_nd G Delta (FmEq TyTwo (TmAndB b TmFalse) TmFalse) /\
  muIPV_nd G Delta (FmEq TyTwo (TmAndB TmTrue b) b) /\
  muIPV_nd G Delta (FmEq TyTwo (TmAndB TmFalse b) TmFalse) /\
  muIPV_nd G Delta (FmEq TyTwo (TmNotB TmFalse) TmTrue) /\
  muIPV_nd G Delta (FmEq TyTwo (TmNotB TmTrue) TmFalse).
Proof.
  intros G Delta b HDel Hb; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hnb_f : muIPV_nd G Delta (FmEq TyTwo (TmNotB TmFalse) TmTrue))
    by (eapply (nd_iff_r _ _ _ _ _ _ (notB_true_iff_nd G Delta TmFalse HDel Hff)); apply ND_EqI; auto).
  assert (Hnb_t : muIPV_nd G Delta (FmEq TyTwo (TmNotB TmTrue) TmFalse))
    by (eapply (nd_iff_r _ _ _ _ _ _ (notB_false_iff_nd G Delta TmTrue HDel Htt)); apply ND_EqI; auto).
  repeat split; try assumption.
  - apply (bool_eq_true_or_false_nd G Delta b _ HDel Hb (WF_Eq _ _ _ _ (has_type_AndB _ _ _ Hb Htt) Hb)).
    + set (D1 := FmEq TyTwo b TmFalse :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
      eapply ipv_eq_trans; [| apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
      eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G D1 _ HD1 (has_type_AndB _ _ _ Hb Htt))).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_AndB; auto | exact Htt] |].
      set (D2 := FmEq TyTwo (TmAndB b TmTrue) TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [apply has_type_AndB; auto | exact Htt] | exact HD1]).
      pose proof (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G D2 b TmTrue HD2 Hb Htt) (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Hbt.
      eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
      eapply ipv_eq_trans; [apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] | exact (ND_AndE1 _ _ _ _ _ _ Hbt)].
    + set (D1 := FmEq TyTwo b TmTrue :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
      eapply ipv_eq_trans; [| apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
      eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G D1 b TmTrue HD1 Hb Htt)).
      apply ND_AndI; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | apply ND_EqI; auto].
  - eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G Delta _ HDel (has_type_AndB _ _ _ Hb Hff))).
    apply ND_ImpI; [apply WF_Eq; [apply has_type_AndB; auto | exact Htt] |].
    set (D1 := FmEq TyTwo (TmAndB b TmFalse) TmTrue :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_AndB; auto | exact Htt] | exact HDel]).
    pose proof (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G D1 b TmFalse HD1 Hb Hff) (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hbt.
    eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD1] | exact (ND_AndE2 _ _ _ _ _ _ Hbt)].
  - apply (bool_eq_true_or_false_nd G Delta b _ HDel Hb (WF_Eq _ _ _ _ (has_type_AndB _ _ _ Htt Hb) Hb)).
    + set (D1 := FmEq TyTwo b TmFalse :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
      eapply ipv_eq_trans; [| apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
      eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G D1 _ HD1 (has_type_AndB _ _ _ Htt Hb))).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_AndB; auto | exact Htt] |].
      set (D2 := FmEq TyTwo (TmAndB TmTrue b) TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [apply has_type_AndB; auto | exact Htt] | exact HD1]).
      pose proof (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G D2 TmTrue b HD2 Htt Hb) (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Hbt.
      eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
      eapply ipv_eq_trans; [apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] | exact (ND_AndE2 _ _ _ _ _ _ Hbt)].
    + set (D1 := FmEq TyTwo b TmTrue :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
      eapply ipv_eq_trans; [| apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
      eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G D1 TmTrue b HD1 Htt Hb)).
      apply ND_AndI; [apply ND_EqI; auto | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
  - eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G Delta _ HDel (has_type_AndB _ _ _ Hff Hb))).
    apply ND_ImpI; [apply WF_Eq; [apply has_type_AndB; auto | exact Htt] |].
    set (D1 := FmEq TyTwo (TmAndB TmFalse b) TmTrue :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_AndB; auto | exact Htt] | exact HDel]).
    pose proof (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G D1 TmFalse b HD1 Hff Hb) (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hbt.
    eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD1] | exact (ND_AndE1 _ _ _ _ _ _ Hbt)].
Qed.

Lemma ipv_andB_cong_nd : forall G Delta a1 a2 b1 b2,
  has_type G a1 TyTwo -> has_type G a2 TyTwo ->
  has_type G b1 TyTwo -> has_type G b2 TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo a1 a2) ->
  muIPV_nd G Delta (FmEq TyTwo b1 b2) ->
  muIPV_nd G Delta (FmEq TyTwo (TmAndB a1 b1) (TmAndB a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha1 Ha2 Hb1 Hb2 Ea Eb.
  pose proof (has_type_wf_ctx _ _ _ Ha1) as Hctx.
  assert (Hf1 : has_type (TyTwo :: G) (TmAndB (TmVar 0) (tm_shift b1)) TyTwo)
    by (apply has_type_AndB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
  assert (Hf2 : has_type (TyTwo :: G) (TmAndB (tm_shift a2) (TmVar 0)) TyTwo)
    by (apply has_type_AndB; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 Ea) as E1; unfold tm_subst0 in E1; rewrite !tm_subst_AndB, !tm_subst_scons_shift in E1; cbn [tm_subst scons] in E1.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Eb) as E2; unfold tm_subst0 in E2; rewrite !tm_subst_AndB, !tm_subst_scons_shift in E2; cbn [tm_subst scons] in E2.
  eapply ipv_eq_trans; [exact E1 | exact E2].
Qed.

(** Key accumulator relation:
    [\mathsf{TmDyadicLeAcc}(u, w, \mathsf{ff}) =_{\mathsf{2}} \mathsf{AndB}(\mathsf{TmDyadicLeAcc}(u, w, \mathsf{tt}), \neg_{\mathsf{2}}\mathsf{eq}_{\mathsf{W}_2}(u, w))]. *)
Lemma dyadic_le_acc_false_eq_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmDyadicLeAcc u w TmFalse)
                (TmAndB (TmDyadicLeAcc u w TmTrue) (TmNotB (eq_tm TyW2 u w)))).
Proof.
  intros G Delta u0 w0 HDel Hu0 Hw0.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  set (phi := FmBForallSub TyW2 TyW2 (tm_shift u0)
                (FmEq TyTwo (TmDyadicLeAcc (TmVar 0) (TmVar 1) TmFalse)
                            (TmAndB (TmDyadicLeAcc (TmVar 0) (TmVar 1) TmTrue)
                                    (TmNotB (eq_tm TyW2 (TmVar 0) (TmVar 1)))))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi; eapply wf_fm_BForallSub; [reflexivity | apply has_type_weaken; auto |].
    set (G2 := TyW2 :: TyW2 :: G); assert (Hc2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
    apply WF_Eq;
      [ apply has_type_DyadicLeAcc; [apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity] | apply has_type_False; exact Hc2]
      | apply has_type_AndB;
          [ apply has_type_DyadicLeAcc; [apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity] | apply has_type_True; exact Hc2]
          | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]] ] ]. }
  assert (HD0 : is_Delta0 phi) by (unfold phi; apply D0_BForallSub, D0_Eq).
  assert (Hsub0 : forall w, fm_subst0 w phi =
    FmBForallSub TyW2 TyW2 u0
      (FmEq TyTwo (TmDyadicLeAcc (TmVar 0) (tm_shift w) TmFalse)
                  (TmAndB (TmDyadicLeAcc (TmVar 0) (tm_shift w) TmTrue)
                          (TmNotB (eq_tm TyW2 (TmVar 0) (tm_shift w)))))).
  { intro w; unfold phi, fm_subst0; rewrite fm_subst_BForallSub; cbn [fm_subst];
      rewrite !tm_subst_AndB, !tm_subst_DyadicLeAcc, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), !tm_subst_scons_shift, ?tm_subst_True, ?tm_subst_False;
      cbn [tm_subst scons]; reflexivity. }
  assert (Hall : muIPV_nd G Delta (fm_subst0 w0 phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo w0 phi eq_refl HDel Hw0 Hwphi HD0).
    - (* Base w = [] *)
      rewrite (Hsub0 (TmNil TyTwo)).
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hu0 | exact HDel |].
      set (G1 := TyW2 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
      assert (Hu : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      change (tm_shift (TmNil TyTwo)) with (TmNil TyTwo).
      assert (Hgoal1 : wf_fm G1 (FmEq TyTwo (TmDyadicLeAcc (TmVar 0) (TmNil TyTwo) TmFalse)
                                 (TmAndB (TmDyadicLeAcc (TmVar 0) (TmNil TyTwo) TmTrue)
                                         (TmNotB (eq_tm TyW2 (TmVar 0) (TmNil TyTwo)))))).
      { apply WF_Eq;
          [ apply has_type_DyadicLeAcc; [exact Hu | apply has_type_Nil; auto | apply has_type_False; auto]
          | apply has_type_AndB; [apply has_type_DyadicLeAcc; [exact Hu | apply has_type_Nil; auto | apply has_type_True; auto] | apply has_type_NotB, has_type_eq_tm; [reflexivity | exact Hu | apply has_type_Nil; auto]] ]. }
      apply (ipv_list_exhaust_nd G1 D1 TyTwo (TmVar 0) _ eq_refl HD1 Hu Hgoal1).
      + (* u = [] *)
        set (D2 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D1).
        assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [exact Hu | apply has_type_Nil; auto] | exact HD1]).
        assert (Hf_l : has_type (TyW2 :: G1) (TmDyadicLeAcc (TmVar 0) (TmNil TyTwo) TmFalse) TyTwo)
          by (apply has_type_DyadicLeAcc; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply has_type_False; apply wf_ctx_cons; auto]).
        assert (Hf_r : has_type (TyW2 :: G1) (TmAndB (TmDyadicLeAcc (TmVar 0) (TmNil TyTwo) TmTrue) (TmNotB (eq_tm TyW2 (TmVar 0) (TmNil TyTwo)))) TyTwo)
          by (apply has_type_AndB; [apply has_type_DyadicLeAcc; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply has_type_True; apply wf_ctx_cons; auto] | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_l (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as El;
          unfold tm_subst0 in El; rewrite !tm_subst_DyadicLeAcc, ?tm_subst_Nil, ?tm_subst_False in El; cbn [tm_subst scons] in El.
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_r (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as Er;
          unfold tm_subst0 in Er; rewrite !tm_subst_AndB, !tm_subst_DyadicLeAcc, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), ?tm_subst_Nil, ?tm_subst_True in Er; cbn [tm_subst scons] in Er.
        eapply ipv_eq_trans; [exact El | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Er |]].
        pose proof (proj1 (dyadic_le_acc_eqs G1 D2 TmFalse HD2 (has_type_False G1 Hc1))) as Hlf.
        pose proof (proj1 (dyadic_le_acc_eqs G1 D2 TmTrue HD2 (has_type_True G1 Hc1))) as Hlt.
        assert (Heq_nn : muIPV_nd G1 D2 (FmEq TyTwo (eq_tm TyW2 (TmNil TyTwo) (TmNil TyTwo)) TmTrue))
          by (eapply (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G1 D2 _ _ eq_refl HD2 (has_type_Nil G1 TyTwo eq_refl Hc1) (has_type_Nil G1 TyTwo eq_refl Hc1))); apply ND_EqI; [exact HD2 | apply has_type_Nil; auto]).
        assert (Hf_nb : has_type (TyTwo :: G1) (TmNotB (TmVar 0)) TyTwo) by (apply has_type_NotB, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_nb Heq_nn) as Hnb; unfold tm_subst0 in Hnb; rewrite !tm_subst_NotB in Hnb; cbn [tm_subst scons] in Hnb.
        pose proof (andB_simps_nd G1 D2 TmTrue HD2 (has_type_True G1 Hc1)) as Hbs.
        eapply ipv_eq_trans;
          [ apply ipv_andB_cong_nd;
              [ apply has_type_DyadicLeAcc; [apply has_type_Nil; auto | apply has_type_Nil; auto | apply has_type_True; auto]
              | apply has_type_True; auto
              | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Nil; auto | apply has_type_Nil; auto]
              | apply has_type_False; auto
              | exact Hlt
              | eapply ipv_eq_trans; [exact Hnb | exact (proj2 (proj2 (proj2 (proj2 (proj2 Hbs)))))] ]
          | eapply ipv_eq_trans; [exact (proj1 (proj2 Hbs)) | apply ipv_eq_sym; exact Hlf] ].
      + (* u = bu :: u' *)
        set (Gu := TyW2 :: TyTwo :: G1); assert (Hcu : wf_ctx Gu = true) by (repeat (apply wf_ctx_cons; auto)).
        set (Du := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D1)).
        assert (HDu : Forall (wf_fm Gu) Du).
        { constructor; [apply WF_Eq; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hcu | reflexivity | exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] | repeat (apply Forall_map_fm_shift; auto)]. }
        unfold fm_shift; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_DyadicLeAcc, ?tm_ren_AndB, ?tm_ren_NotB, ?(tm_ren_eq_tm TyW2 _ _ _ eq_refl), ?tm_ren_Nil, ?tm_ren_True_local, ?tm_ren_False_local).
        assert (Hf_l : has_type (TyW2 :: Gu) (TmDyadicLeAcc (TmVar 0) (TmNil TyTwo) TmFalse) TyTwo)
          by (apply has_type_DyadicLeAcc; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply has_type_False; apply wf_ctx_cons; auto]).
        assert (Hf_r : has_type (TyW2 :: Gu) (TmAndB (TmDyadicLeAcc (TmVar 0) (TmNil TyTwo) TmTrue) (TmNotB (eq_tm TyW2 (TmVar 0) (TmNil TyTwo)))) TyTwo)
          by (apply has_type_AndB; [apply has_type_DyadicLeAcc; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply has_type_True; apply wf_ctx_cons; auto] | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]]).
        pose proof (ipv_eq_cong Gu Du _ _ _ (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_l (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as El;
          unfold tm_subst0 in El; rewrite !tm_subst_DyadicLeAcc, ?tm_subst_Nil, ?tm_subst_False in El; cbn [tm_subst scons] in El.
        pose proof (ipv_eq_cong Gu Du _ _ _ (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_r (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as Er;
          unfold tm_subst0 in Er; rewrite !tm_subst_AndB, !tm_subst_DyadicLeAcc, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), ?tm_subst_Nil, ?tm_subst_True in Er; cbn [tm_subst scons] in Er.
        eapply ipv_eq_trans; [exact El | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Er |]].
        assert (Hbu : has_type Gu (TmVar 1) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hu' : has_type Gu (TmVar 0) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        pose proof (proj1 (proj2 (proj2 (dyadic_le_acc_eqs Gu Du TmFalse HDu (has_type_False Gu Hcu)))) (TmVar 1) (TmVar 0) Hbu Hu') as Hlf.
        pose proof (proj1 (proj2 (proj2 (dyadic_le_acc_eqs Gu Du TmTrue HDu (has_type_True Gu Hcu)))) (TmVar 1) (TmVar 0) Hbu Hu') as Hlt.
        set (nb := TmNotB (eq_tm TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmNil TyTwo))).
        assert (Hnb_ty : has_type Gu nb TyTwo) by (apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | apply has_type_Nil; auto]).
        eapply ipv_eq_trans;
          [ apply ipv_andB_cong_nd;
              [ apply has_type_DyadicLeAcc; [apply has_type_Cons; auto | apply has_type_Nil; auto | apply has_type_True; auto]
              | apply has_type_False; auto | exact Hnb_ty | exact Hnb_ty | exact Hlt | apply ND_EqI; auto ]
          | eapply ipv_eq_trans; [exact (proj1 (proj2 (proj2 (proj2 (andB_simps_nd Gu Du nb HDu Hnb_ty))))) | apply ipv_eq_sym; exact Hlf] ].
    - (* Step w = bw :: w' *)
      set (Gw := TyW2 :: TyTwo :: G); assert (Hcw : wf_ctx Gw = true) by (repeat (apply wf_ctx_cons; auto)).
      set (Dw := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HDw : Forall (wf_fm Gw) Dw).
      { constructor;
          [ apply (wf_fm_ren (TyW2 :: G) Gw (up_ren S) phi Hwphi Hcw); intros [|k] ty Hk; exact Hk
          | repeat (apply Forall_map_fm_shift; auto) ]. }
      set (u0_w := tm_shift (tm_shift u0)).
      assert (Hu0_w : has_type Gw u0_w TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (Hbw : has_type Gw (TmVar 1) TyTwo) by (apply T_Var; [exact Hcw | reflexivity]).
      assert (Hw' : has_type Gw (TmVar 0) TyW2) by (apply T_Var; [exact Hcw | reflexivity]).
      assert (HIH : muIPV_nd Gw Dw
                      (FmBForallSub TyW2 TyW2 u0_w
                        (FmEq TyTwo (TmDyadicLeAcc (TmVar 0) (TmVar 1) TmFalse)
                                    (TmAndB (TmDyadicLeAcc (TmVar 0) (TmVar 1) TmTrue)
                                            (TmNotB (eq_tm TyW2 (TmVar 0) (TmVar 1))))))).
      { assert (H0 : muIPV_nd Gw Dw (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hcw | exact HDw | left; reflexivity]).
        unfold phi in H0; rewrite fm_ren_BForallSub in H0; cbn [fm_ren] in H0;
          rewrite !tm_ren_AndB, !tm_ren_DyadicLeAcc, !tm_ren_NotB, !(tm_ren_eq_tm TyW2 _ _ _ eq_refl), ?tm_ren_True_local, ?tm_ren_False_local in H0;
          cbn [tm_ren up_ren] in H0;
          unfold u0_w, tm_shift in H0 |- *; rewrite !tm_ren_comp in H0 |- *;
          replace (fun x => up_ren S (S x)) with (fun x => S (S x)) in H0 by reflexivity; exact H0. }
      assert (Hgoal_eq : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
        FmBForallSub TyW2 TyW2 u0_w
          (FmEq TyTwo (TmDyadicLeAcc (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1)) TmFalse)
                      (TmAndB (TmDyadicLeAcc (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1)) TmTrue)
                              (TmNotB (eq_tm TyW2 (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1))))))).
      { unfold phi, u0_w; rewrite fm_subst_BForallSub; cbn [fm_subst];
          rewrite !tm_subst_AndB, !tm_subst_DyadicLeAcc, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), ?tm_subst_True, ?tm_subst_False;
          cbn [tm_subst scons]; rewrite ?tm_subst_Cons, ?tm_ren_Cons; cbn [tm_subst tm_ren]; f_equal.
        unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp, !tm_ren_as_subst; reflexivity. }
      rewrite Hgoal_eq.
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hu0_w | exact HDw |].
      set (G1 := TyW2 :: Gw); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0_w) :: map fm_shift Dw).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
      assert (Hu : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      assert (Hbw1 : has_type G1 (TmVar 2) TyTwo) by (apply T_Var; [exact Hc1 | reflexivity]).
      assert (Hw'1 : has_type G1 (TmVar 1) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      set (w_c := TmCons TyTwo (TmVar 2) (TmVar 1)).
      assert (Hw_c : has_type G1 w_c TyW2) by (apply has_type_Cons; auto).
      assert (Hgoal1 : wf_fm G1 (FmEq TyTwo (TmDyadicLeAcc (TmVar 0) w_c TmFalse)
                                 (TmAndB (TmDyadicLeAcc (TmVar 0) w_c TmTrue)
                                         (TmNotB (eq_tm TyW2 (TmVar 0) w_c))))).
      { apply WF_Eq;
          [ apply has_type_DyadicLeAcc; [exact Hu | exact Hw_c | apply has_type_False; auto]
          | apply has_type_AndB; [apply has_type_DyadicLeAcc; [exact Hu | exact Hw_c | apply has_type_True; auto] | apply has_type_NotB, has_type_eq_tm; [reflexivity | exact Hu | exact Hw_c]] ]. }
      apply (ipv_list_exhaust_nd G1 D1 TyTwo (TmVar 0) _ eq_refl HD1 Hu Hgoal1).
      + (* u = [] *)
        set (D2 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D1).
        assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [exact Hu | apply has_type_Nil; auto] | exact HD1]).
        assert (Hf_l : has_type (TyW2 :: G1) (TmDyadicLeAcc (TmVar 0) (tm_shift w_c) TmFalse) TyTwo)
          by (apply has_type_DyadicLeAcc; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto | apply has_type_False; apply wf_ctx_cons; auto]).
        assert (Hf_r : has_type (TyW2 :: G1) (TmAndB (TmDyadicLeAcc (TmVar 0) (tm_shift w_c) TmTrue) (TmNotB (eq_tm TyW2 (TmVar 0) (tm_shift w_c)))) TyTwo)
          by (apply has_type_AndB; [apply has_type_DyadicLeAcc; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto | apply has_type_True; apply wf_ctx_cons; auto] | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_l (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as El;
          unfold tm_subst0 in El; rewrite !tm_subst_DyadicLeAcc, !tm_subst_scons_shift, ?tm_subst_False in El; cbn [tm_subst scons] in El.
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_r (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as Er;
          unfold tm_subst0 in Er; rewrite !tm_subst_AndB, !tm_subst_DyadicLeAcc, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), !tm_subst_scons_shift, ?tm_subst_True in Er; cbn [tm_subst scons] in Er.
        eapply ipv_eq_trans; [exact El | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Er |]].
        pose proof (proj1 (proj2 (dyadic_le_acc_eqs G1 D2 TmFalse HD2 (has_type_False G1 Hc1))) (TmVar 2) (TmVar 1) Hbw1 Hw'1) as Hlf.
        pose proof (proj1 (proj2 (dyadic_le_acc_eqs G1 D2 TmTrue HD2 (has_type_True G1 Hc1))) (TmVar 2) (TmVar 1) Hbw1 Hw'1) as Hlt.
        (* eq_tm TyW2 [] (bw :: w') = ff (since [] <> bw :: w' by nil_neq_cons_nd!) *)
        assert (Hneq_nc : muIPV_nd G1 D2 (FmEq TyTwo (eq_tm TyW2 (TmNil TyTwo) w_c) TmFalse)).
        { eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G1 D2 _ HD2 (has_type_eq_tm TyW2 G1 _ _ eq_refl (has_type_Nil G1 TyTwo eq_refl Hc1) Hw_c))).
          apply ND_ImpI; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Nil; auto | exact Hw_c] | apply has_type_True; auto] |].
          set (D3 := FmEq TyTwo (eq_tm TyW2 (TmNil TyTwo) w_c) TmTrue :: D2).
          assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Nil; auto | exact Hw_c] | apply has_type_True; auto] | exact HD2]).
          pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G1 D3 _ _ eq_refl HD3 (has_type_Nil G1 TyTwo eq_refl Hc1) Hw_c)
                        (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl))) as Hnil_cons.
          exact (nil_neq_cons_nd G1 D3 TyTwo (TmVar 2) (TmVar 1) eq_refl Hnil_cons). }
        assert (Hf_nb : has_type (TyTwo :: G1) (TmNotB (TmVar 0)) TyTwo) by (apply has_type_NotB, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_nb Hneq_nc) as Hnb; unfold tm_subst0 in Hnb; rewrite !tm_subst_NotB in Hnb; cbn [tm_subst scons] in Hnb.
        pose proof (andB_simps_nd G1 D2 TmTrue HD2 (has_type_True G1 Hc1)) as Hbs.
        eapply ipv_eq_trans;
          [ apply ipv_andB_cong_nd;
              [ apply has_type_DyadicLeAcc; [apply has_type_Nil; auto | exact Hw_c | apply has_type_True; auto]
              | apply has_type_True; auto
              | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Nil; auto | exact Hw_c]
              | apply has_type_True; auto
              | exact Hlt
              | eapply ipv_eq_trans; [exact Hnb | exact (proj1 (proj2 (proj2 (proj2 (proj2 Hbs)))))] ]
          | eapply ipv_eq_trans; [exact (proj1 Hbs) | apply ipv_eq_sym; exact Hlf] ].
      + (* u = bu :: u' *)
        set (Gu := TyW2 :: TyTwo :: G1); assert (Hcu : wf_ctx Gu = true) by (repeat (apply wf_ctx_cons; auto)).
        set (Du := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D1)).
        assert (HDu : Forall (wf_fm Gu) Du).
        { constructor; [apply WF_Eq; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hcu | reflexivity | exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] | repeat (apply Forall_map_fm_shift; auto)]. }
        unfold fm_shift, w_c; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_DyadicLeAcc, ?tm_ren_AndB, ?tm_ren_NotB, ?(tm_ren_eq_tm TyW2 _ _ _ eq_refl), ?tm_ren_Cons, ?tm_ren_True_local, ?tm_ren_False_local).
        set (w_c3 := TmCons TyTwo (TmVar 4) (TmVar 3)).
        assert (Hbw3 : has_type Gu (TmVar 4) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hw'3 : has_type Gu (TmVar 3) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hbu3 : has_type Gu (TmVar 1) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hu'3 : has_type Gu (TmVar 0) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hw_c3 : has_type Gu w_c3 TyW2) by (apply has_type_Cons; auto).
        assert (Hf_l : has_type (TyW2 :: Gu) (TmDyadicLeAcc (TmVar 0) (tm_shift w_c3) TmFalse) TyTwo)
          by (apply has_type_DyadicLeAcc; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto | apply has_type_False; apply wf_ctx_cons; auto]).
        assert (Hf_r : has_type (TyW2 :: Gu) (TmAndB (TmDyadicLeAcc (TmVar 0) (tm_shift w_c3) TmTrue) (TmNotB (eq_tm TyW2 (TmVar 0) (tm_shift w_c3)))) TyTwo)
          by (apply has_type_AndB; [apply has_type_DyadicLeAcc; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto | apply has_type_True; apply wf_ctx_cons; auto] | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
        pose proof (ipv_eq_cong Gu Du _ _ _ (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_l (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as El;
          unfold tm_subst0 in El; rewrite !tm_subst_DyadicLeAcc, !tm_subst_scons_shift, ?tm_subst_False in El; cbn [tm_subst scons] in El.
        pose proof (ipv_eq_cong Gu Du _ _ _ (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_r (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as Er;
          unfold tm_subst0 in Er; rewrite !tm_subst_AndB, !tm_subst_DyadicLeAcc, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), !tm_subst_scons_shift, ?tm_subst_True in Er; cbn [tm_subst scons] in Er.
        eapply ipv_eq_trans; [exact El | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Er |]].
        (* Instantiate IH at u' (TmVar 0) \sqsubseteq u0! *)
        assert (Hu'_sub_u0 : muIPV_nd Gu Du (FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift (tm_shift u0_w))))).
        { assert (Hu_sub_u0 : muIPV_nd Gu Du (FmSub TyW2 TyW2 (TmVar 2) (tm_shift (tm_shift (tm_shift u0_w)))))
            by (apply ND_Hyp; [exact Hcu | exact HDu | right; right; right; left; reflexivity]).
          eapply ipv_sub_trans; [apply ND_Hyp; [exact Hcu | exact HDu | right; right; left; reflexivity] | exact Hu_sub_u0]. }
        assert (HIH_u : muIPV_nd Gu Du
                          (FmBForallSub TyW2 TyW2 (tm_shift (tm_shift (tm_shift u0_w)))
                            (FmEq TyTwo (TmDyadicLeAcc (TmVar 0) (TmVar 4) TmFalse)
                                        (TmAndB (TmDyadicLeAcc (TmVar 0) (TmVar 4) TmTrue)
                                                (TmNotB (eq_tm TyW2 (TmVar 0) (TmVar 4))))))).
        { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl (ND_Weak _ _ _ _ TyW2 _ eq_refl HIH))) as Hw3.
          unfold fm_shift in Hw3; rewrite !fm_ren_BForallSub in Hw3;
            repeat (cbn [fm_ren tm_ren up_ren] in Hw3; rewrite ?tm_ren_DyadicLeAcc, ?tm_ren_AndB, ?tm_ren_NotB, ?(tm_ren_eq_tm TyW2 _ _ _ eq_refl), ?tm_ren_True_local, ?tm_ren_False_local in Hw3).
          apply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw3 Du HDu).
          intros f Hf; right; right; right; right; exact Hf. }
        pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) Gu Du TyW2 TyW2
                      (TmVar 0) (tm_shift (tm_shift (tm_shift u0_w))) _ Hu'3
                      (has_type_weaken _ TyW2 _ _ eq_refl (has_type_weaken _ TyTwo _ _ eq_refl (has_type_weaken Gw TyW2 _ _ eq_refl Hu0_w)))
                      HIH_u Hu'_sub_u0) as HIH_inst.
        unfold fm_subst0 in HIH_inst; cbn [fm_subst] in HIH_inst;
          rewrite !tm_subst_AndB, !tm_subst_DyadicLeAcc, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), ?tm_subst_True, ?tm_subst_False in HIH_inst;
          cbn [tm_subst scons] in HIH_inst.
        pose proof (proj2 (proj2 (proj2 (dyadic_le_acc_eqs Gu Du TmFalse HDu (has_type_False Gu Hcu))))
                      (TmVar 1) (TmVar 0) (TmVar 4) (TmVar 3) Hbu3 Hu'3 Hbw3 Hw'3) as Hlf.
        pose proof (proj2 (proj2 (proj2 (dyadic_le_acc_eqs Gu Du TmTrue HDu (has_type_True Gu Hcu))))
                      (TmVar 1) (TmVar 0) (TmVar 4) (TmVar 3) Hbu3 Hu'3 Hbw3 Hw'3) as Hlt.
        (* Split on eq_tm TyTwo bu bw = TmFalse vs TmTrue! *)
        set (eq_b := eq_tm TyTwo (TmVar 1) (TmVar 4)).
        assert (Heq_b_ty : has_type Gu eq_b TyTwo) by (apply has_type_eq_tm; auto).
        apply (bool_eq_true_or_false_nd Gu Du eq_b _ HDu Heq_b_ty
                 (WF_Eq _ _ _ _
                    (has_type_AndB _ _ _ (has_type_DyadicLeAcc _ _ _ _ (has_type_Cons _ _ _ _ Hbu3 Hu'3) Hw_c3 (has_type_True Gu Hcu))
                                   (has_type_NotB _ _ (has_type_eq_tm TyW2 Gu _ _ eq_refl (has_type_Cons _ _ _ _ Hbu3 Hu'3) Hw_c3)))
                    (has_type_DyadicLeAcc _ _ _ _ (has_type_Cons _ _ _ _ Hbu3 Hu'3) Hw_c3 (has_type_False Gu Hcu)))).
        * (* eq_b = TmFalse: bu <> bw, so both acc' = NotB bu AND eq_tm TyW2 (bu :: u') (bw :: w') = TmFalse! *)
          set (Db := FmEq TyTwo eq_b TmFalse :: Du).
          assert (HDb : Forall (wf_fm Gu) Db) by (constructor; [apply WF_Eq; [exact Heq_b_ty | apply has_type_False; auto] | exact HDu]).
          assert (Hif_f : forall a0, has_type Gu a0 TyTwo ->
            muIPV_nd Gu Db (FmEq TyTwo (TmIfB eq_b a0 (TmNotB (TmVar 1))) (TmNotB (TmVar 1)))).
          { intros a0 Ha0; eapply ipv_eq_trans;
              [ apply ipv_ifB_cong_nd; [exact Heq_b_ty | apply has_type_False; auto | exact Ha0 | exact Ha0 | apply has_type_NotB; exact Hbu3 | apply has_type_NotB; exact Hbu3 | apply ND_Hyp; [exact Hcu | exact HDb | left; reflexivity] | apply ND_EqI; auto | apply ND_EqI; [exact HDb | apply has_type_NotB; auto]]
              | apply ifB_false_nd; [exact HDb | exact Ha0 | apply has_type_NotB; auto] ]. }
          assert (Hf_acc : has_type (TyTwo :: Gu) (TmDyadicLeAcc (TmVar 1) (TmVar 4) (TmVar 0)) TyTwo)
            by (apply has_type_DyadicLeAcc; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
          pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_acc (Hif_f TmFalse (has_type_False Gu Hcu))) as Hcf;
            unfold tm_subst0 in Hcf; rewrite !tm_subst_DyadicLeAcc in Hcf; cbn [tm_subst scons] in Hcf.
          pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_acc (Hif_f TmTrue (has_type_True Gu Hcu))) as Hct;
            unfold tm_subst0 in Hct; rewrite !tm_subst_DyadicLeAcc in Hct; cbn [tm_subst scons] in Hct.
          assert (Heq_w_f : muIPV_nd Gu Db (FmEq TyTwo (eq_tm TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) w_c3) TmFalse)).
          { eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd Gu Db _ HDb (has_type_eq_tm TyW2 Gu _ _ eq_refl (has_type_Cons _ _ _ _ Hbu3 Hu'3) Hw_c3))).
            apply ND_ImpI; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | exact Hw_c3] | apply has_type_True; auto] |].
            set (Dc := FmEq TyTwo (eq_tm TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) w_c3) TmTrue :: Db).
            assert (HDc : Forall (wf_fm Gu) Dc) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | exact Hw_c3] | apply has_type_True; auto] | exact HDb]).
            pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 Gu Dc _ _ eq_refl HDc (has_type_Cons _ _ _ _ Hbu3 Hu'3) Hw_c3)
                          (ND_Hyp _ _ Gu Dc _ Hcu HDc (or_introl eq_refl))) as Hcons_eq.
            pose proof (proj1 (cons_inj_nd Gu Dc TyTwo (TmVar 1) (TmVar 0) (TmVar 4) (TmVar 3) eq_refl Hcons_eq)) as Hb_eq.
            pose proof (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyTwo Gu Dc _ _ eq_refl HDc Hbu3 Hbw3) Hb_eq) as Heqb_t.
            eapply ND_ImpE; [apply false_neq_true_nd; [exact Hcu | exact HDc] |].
            eapply ipv_eq_trans; [apply ipv_eq_sym, ND_Hyp; [exact Hcu | exact HDc | right; left; reflexivity] | exact Heqb_t]. }
          assert (Hf_nb : has_type (TyTwo :: Gu) (TmNotB (TmVar 0)) TyTwo) by (apply has_type_NotB, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
          pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_nb Heq_w_f) as Hnb; unfold tm_subst0 in Hnb; rewrite !tm_subst_NotB in Hnb; cbn [tm_subst scons] in Hnb.
          set (res := TmDyadicLeAcc (TmVar 0) (TmVar 3) (TmNotB (TmVar 1))).
          assert (Hres : has_type Gu res TyTwo) by (apply has_type_DyadicLeAcc; [exact Hu'3 | exact Hw'3 | apply has_type_NotB; exact Hbu3]).
          pose proof (andB_simps_nd Gu Db res HDb Hres) as Hbs.
          eapply ipv_eq_trans.
          -- apply ipv_andB_cong_nd.
             ++ apply has_type_DyadicLeAcc; [apply has_type_Cons; auto | exact Hw_c3 | apply has_type_True; auto].
             ++ exact Hres.
             ++ apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | exact Hw_c3].
             ++ apply has_type_True; auto.
             ++ eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Heq_b_ty | apply has_type_False; auto] | exact Hlt] | exact Hct].
             ++ eapply ipv_eq_trans; [exact Hnb | exact (proj1 (proj2 (proj2 (proj2 (proj2 Hbs)))))].
          -- eapply ipv_eq_trans; [exact (proj1 Hbs) |].
             apply ipv_eq_sym; eapply ipv_eq_trans;
               [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Heq_b_ty | apply has_type_False; auto] | exact Hlf] | exact Hcf ].
        * (* eq_b = TmTrue: bu = bw, so acc'_f = ff, acc'_t = tt, and eq_tm TyW2 (bu :: u') (bw :: w') = eq_tm TyW2 u' w'! *)
          set (Db := FmEq TyTwo eq_b TmTrue :: Du).
          assert (HDb : Forall (wf_fm Gu) Db) by (constructor; [apply WF_Eq; [exact Heq_b_ty | apply has_type_True; auto] | exact HDu]).
          assert (Hif_t : forall a0, has_type Gu a0 TyTwo ->
            muIPV_nd Gu Db (FmEq TyTwo (TmIfB eq_b a0 (TmNotB (TmVar 1))) a0)).
          { intros a0 Ha0; eapply ipv_eq_trans;
              [ apply ipv_ifB_cong_nd; [exact Heq_b_ty | apply has_type_True; auto | exact Ha0 | exact Ha0 | apply has_type_NotB; exact Hbu3 | apply has_type_NotB; exact Hbu3 | apply ND_Hyp; [exact Hcu | exact HDb | left; reflexivity] | apply ND_EqI; auto | apply ND_EqI; [exact HDb | apply has_type_NotB; auto]]
              | apply ifB_true_nd; [exact HDb | exact Ha0 | apply has_type_NotB; auto] ]. }
          assert (Hf_acc : has_type (TyTwo :: Gu) (TmDyadicLeAcc (TmVar 1) (TmVar 4) (TmVar 0)) TyTwo)
            by (apply has_type_DyadicLeAcc; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
          pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_acc (Hif_t TmFalse (has_type_False Gu Hcu))) as Hcf;
            unfold tm_subst0 in Hcf; rewrite !tm_subst_DyadicLeAcc in Hcf; cbn [tm_subst scons] in Hcf.
          pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_acc (Hif_t TmTrue (has_type_True Gu Hcu))) as Hct;
            unfold tm_subst0 in Hct; rewrite !tm_subst_DyadicLeAcc in Hct; cbn [tm_subst scons] in Hct.
          pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyTwo Gu Db _ _ eq_refl HDb Hbu3 Hbw3)
                        (ND_Hyp _ _ Gu Db _ Hcu HDb (or_introl eq_refl))) as Hbu_eq_bw.
          assert (Heq_w_same : muIPV_nd Gu Db (FmEq TyTwo (eq_tm TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) w_c3) (eq_tm TyW2 (TmVar 0) (TmVar 3)))).
          { apply (bool_eq_true_or_false_nd Gu Db (eq_tm TyW2 (TmVar 0) (TmVar 3)) _ HDb
                     (has_type_eq_tm TyW2 Gu _ _ eq_refl Hu'3 Hw'3)
                     (WF_Eq _ _ _ _ (has_type_eq_tm TyW2 Gu _ _ eq_refl (has_type_Cons _ _ _ _ Hbu3 Hu'3) Hw_c3)
                                    (has_type_eq_tm TyW2 Gu _ _ eq_refl Hu'3 Hw'3))).
            - set (Dc := FmEq TyTwo (eq_tm TyW2 (TmVar 0) (TmVar 3)) TmFalse :: Db).
              assert (HDc : Forall (wf_fm Gu) Dc) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_False; auto] | exact HDb]).
              eapply ipv_eq_trans; [| apply ipv_eq_sym, ND_Hyp; [exact Hcu | exact HDc | left; reflexivity]].
              eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd Gu Dc _ HDc (has_type_eq_tm TyW2 Gu _ _ eq_refl (has_type_Cons _ _ _ _ Hbu3 Hu'3) Hw_c3))).
              apply ND_ImpI; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | exact Hw_c3] | apply has_type_True; auto] |].
              set (Dd := FmEq TyTwo (eq_tm TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) w_c3) TmTrue :: Dc).
              assert (HDd : Forall (wf_fm Gu) Dd) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | exact Hw_c3] | apply has_type_True; auto] | exact HDc]).
              pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 Gu Dd _ _ eq_refl HDd (has_type_Cons _ _ _ _ Hbu3 Hu'3) Hw_c3)
                            (ND_Hyp _ _ Gu Dd _ Hcu HDd (or_introl eq_refl))) as Hce.
              pose proof (proj2 (cons_inj_nd Gu Dd TyTwo (TmVar 1) (TmVar 0) (TmVar 4) (TmVar 3) eq_refl Hce)) as Hue.
              pose proof (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 Gu Dd _ _ eq_refl HDd Hu'3 Hw'3) Hue) as Hequ_t.
              eapply ND_ImpE; [apply false_neq_true_nd; [exact Hcu | exact HDd] |].
              eapply ipv_eq_trans; [apply ipv_eq_sym, ND_Hyp; [exact Hcu | exact HDd | right; left; reflexivity] | exact Hequ_t].
            - set (Dc := FmEq TyTwo (eq_tm TyW2 (TmVar 0) (TmVar 3)) TmTrue :: Db).
              assert (HDc : Forall (wf_fm Gu) Dc) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; auto] | exact HDb]).
              eapply ipv_eq_trans; [| apply ipv_eq_sym, ND_Hyp; [exact Hcu | exact HDc | left; reflexivity]].
              pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 Gu Dc _ _ eq_refl HDc Hu'3 Hw'3)
                            (ND_Hyp _ _ Gu Dc _ Hcu HDc (or_introl eq_refl))) as Hue.
              eapply (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 Gu Dc _ _ eq_refl HDc (has_type_Cons _ _ _ _ Hbu3 Hu'3) Hw_c3)).
              apply ipv_cons_cong_nd;
                [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; auto] | exact Hbu_eq_bw]
                | exact Hue ]. }
          assert (Hf_nb : has_type (TyTwo :: Gu) (TmNotB (TmVar 0)) TyTwo) by (apply has_type_NotB, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
          pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_nb Heq_w_same) as Hnb; unfold tm_subst0 in Hnb; rewrite !tm_subst_NotB in Hnb; cbn [tm_subst scons] in Hnb.
          eapply ipv_eq_trans.
          -- apply ipv_andB_cong_nd.
             ++ apply has_type_DyadicLeAcc; [apply has_type_Cons; auto | exact Hw_c3 | apply has_type_True; auto].
             ++ apply has_type_DyadicLeAcc; [exact Hu'3 | exact Hw'3 | apply has_type_True; auto].
             ++ apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | exact Hw_c3].
             ++ apply has_type_NotB, (has_type_eq_tm TyW2); [reflexivity | exact Hu'3 | exact Hw'3].
             ++ eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Heq_b_ty | apply has_type_True; auto] | exact Hlt] | exact Hct].
             ++ exact Hnb.
          -- apply ipv_eq_sym; eapply ipv_eq_trans.
             ++ eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Heq_b_ty | apply has_type_True; auto] | exact Hlf] | exact Hcf].
             ++ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Heq_b_ty | apply has_type_True; auto] | exact HIH_inst]. }
  rewrite (Hsub0 w0) in Hall.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2
                u0 u0 _ Hu0 Hu0 Hall (sub_refl_nd TyW2 G Delta u0 eq_refl HDel Hu0)) as Hres.
  unfold fm_subst0 in Hres; cbn [fm_subst] in Hres;
    rewrite !tm_subst_AndB, !tm_subst_DyadicLeAcc, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), !tm_subst_scons_shift, ?tm_subst_True, ?tm_subst_False in Hres;
    cbn [tm_subst scons] in Hres; exact Hres.
Qed.

(** *** Closed Recursion Equations of [\mathsf{TmDyadicLe}] in [\mu\mathsf{IPV}] *)

Lemma dyadic_le_nil_l_eq_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe (TmNil TyTwo) w) TmTrue).
Proof.
  intros G Delta w HDel Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  change (TmDyadicLe (TmNil TyTwo) w) with (TmDyadicLeAcc (TmNil TyTwo) w TmTrue).
  apply (ipv_list_exhaust_nd G Delta TyTwo w _ eq_refl HDel Hw
           (WF_Eq _ _ _ _ (has_type_DyadicLeAcc _ _ _ _ (has_type_Nil G TyTwo eq_refl Hctx) Hw (has_type_True G Hctx)) (has_type_True G Hctx))).
  - set (D1 := FmEq TyW2 w (TmNil TyTwo) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hw | apply has_type_Nil; auto] | exact HDel]).
    assert (Hf : has_type (TyW2 :: G) (TmDyadicLeAcc (TmNil TyTwo) (TmVar 0) TmTrue) TyTwo)
      by (apply has_type_DyadicLeAcc; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_True; apply wf_ctx_cons; auto]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc;
      unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLeAcc, ?tm_subst_Nil, ?tm_subst_True in Hc; cbn [tm_subst scons] in Hc.
    eapply ipv_eq_trans; [exact Hc | exact (proj1 (dyadic_le_acc_eqs G D1 TmTrue HD1 (has_type_True G Hctx)))].
  - set (G2 := TyW2 :: TyTwo :: G); assert (Hc2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
    set (D2 := FmEq TyW2 (tm_shift (tm_shift w)) (TmCons TyTwo (TmVar 1) (TmVar 0))
               :: FmSub TyTwo TyW2 (TmVar 1) (tm_shift (tm_shift w))
               :: FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift w))
               :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [apply WF_Eq; [repeat (apply has_type_weaken; auto) | apply has_type_Cons; apply T_Var; [exact Hc2 | reflexivity | exact Hc2 | reflexivity]] |].
      constructor; [apply WF_Sub; [apply T_Var; [exact Hc2 | reflexivity] | repeat (apply has_type_weaken; auto)] |].
      constructor; [apply WF_Sub; [apply T_Var; [exact Hc2 | reflexivity] | repeat (apply has_type_weaken; auto)] | repeat (apply Forall_map_fm_shift; auto)]. }
    unfold fm_shift; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_DyadicLeAcc, ?tm_ren_Nil, ?tm_ren_True_local).
    assert (Hf : has_type (TyW2 :: G2) (TmDyadicLeAcc (TmNil TyTwo) (TmVar 0) TmTrue) TyTwo)
      by (apply has_type_DyadicLeAcc; [apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_True; apply wf_ctx_cons; auto]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf (ND_Hyp _ _ G2 D2 _ Hc2 HD2 (or_introl eq_refl))) as Hc;
      unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLeAcc, ?tm_subst_Nil, ?tm_subst_True in Hc; cbn [tm_subst scons] in Hc.
    eapply ipv_eq_trans; [exact Hc |].
    exact (proj1 (proj2 (dyadic_le_acc_eqs G2 D2 TmTrue HD2 (has_type_True G2 Hc2)))
             (TmVar 1) (TmVar 0) (T_Var G2 1 _ Hc2 eq_refl) (T_Var G2 0 _ Hc2 eq_refl)).
Qed.

Lemma dyadic_le_cons_nil_eq_nd : forall G Delta bu u',
  Forall (wf_fm G) Delta ->
  has_type G bu TyTwo ->
  has_type G u' TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe (TmCons TyTwo bu u') (TmNil TyTwo)) TmFalse).
Proof.
  intros G Delta bu u' HDel Hbu Hu'; pose proof (has_type_wf_ctx _ _ _ Hbu) as Hctx.
  change (TmDyadicLe (TmCons TyTwo bu u') (TmNil TyTwo)) with (TmDyadicLeAcc (TmCons TyTwo bu u') (TmNil TyTwo) TmTrue).
  exact (proj1 (proj2 (proj2 (dyadic_le_acc_eqs G Delta TmTrue HDel (has_type_True G Hctx)))) bu u' Hbu Hu').
Qed.

Lemma dyadic_le_cons_eqs_nd : forall G Delta u' w',
  Forall (wf_fm G) Delta ->
  has_type G u' TyW2 ->
  has_type G w' TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe (TmCons TyTwo TmFalse u') (TmCons TyTwo TmFalse w')) (TmDyadicLe u' w')) /\
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe (TmCons TyTwo TmTrue u') (TmCons TyTwo TmTrue w')) (TmDyadicLe u' w')) /\
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe (TmCons TyTwo TmFalse u') (TmCons TyTwo TmTrue w')) (TmDyadicLe u' w')) /\
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe (TmCons TyTwo TmTrue u') (TmCons TyTwo TmFalse w'))
                               (TmAndB (TmDyadicLe u' w') (TmNotB (eq_tm TyW2 u' w')))).
Proof.
  intros G Delta u' w' HDel Hu' Hw'; pose proof (has_type_wf_ctx _ _ _ Hu') as Hctx.
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  pose proof (eq_tm_TyTwo_cases_nd G Delta Hctx HDel) as [Eff [Ett [Eft Etf]]].
  pose proof (andB_simps_nd G Delta TmTrue HDel Htt) as Hbs.
  assert (Hf_acc : has_type (TyTwo :: G) (TmDyadicLeAcc (tm_shift u') (tm_shift w') (TmVar 0)) TyTwo)
    by (apply has_type_DyadicLeAcc; [apply has_type_weaken; auto | apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  repeat split.
  - (* (ff, ff) *)
    change (TmDyadicLe (TmCons TyTwo TmFalse u') (TmCons TyTwo TmFalse w'))
      with (TmDyadicLeAcc (TmCons TyTwo TmFalse u') (TmCons TyTwo TmFalse w') TmTrue).
    eapply ipv_eq_trans; [exact (proj2 (proj2 (proj2 (dyadic_le_acc_eqs G Delta TmTrue HDel Htt))) TmFalse u' TmFalse w' Hff Hu' Hff Hw') |].
    assert (Hif : muIPV_nd G Delta (FmEq TyTwo (TmIfB (eq_tm TyTwo TmFalse TmFalse) TmTrue (TmNotB TmFalse)) TmTrue)).
    { eapply ipv_eq_trans;
        [ apply ipv_ifB_cong_nd; [apply has_type_eq_tm; auto | exact Htt | exact Htt | exact Htt | apply has_type_NotB; exact Hff | apply has_type_NotB; exact Hff | exact Eff | apply ND_EqI; auto | apply ND_EqI; [exact HDel | apply has_type_NotB; auto]]
        | apply ifB_true_nd; [exact HDel | exact Htt | apply has_type_NotB; auto] ]. }
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_acc Hif) as Hc;
      unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLeAcc, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc; exact Hc.
  - (* (tt, tt) *)
    change (TmDyadicLe (TmCons TyTwo TmTrue u') (TmCons TyTwo TmTrue w'))
      with (TmDyadicLeAcc (TmCons TyTwo TmTrue u') (TmCons TyTwo TmTrue w') TmTrue).
    eapply ipv_eq_trans; [exact (proj2 (proj2 (proj2 (dyadic_le_acc_eqs G Delta TmTrue HDel Htt))) TmTrue u' TmTrue w' Htt Hu' Htt Hw') |].
    assert (Hif : muIPV_nd G Delta (FmEq TyTwo (TmIfB (eq_tm TyTwo TmTrue TmTrue) TmTrue (TmNotB TmTrue)) TmTrue)).
    { eapply ipv_eq_trans;
        [ apply ipv_ifB_cong_nd; [apply has_type_eq_tm; auto | exact Htt | exact Htt | exact Htt | apply has_type_NotB; exact Htt | apply has_type_NotB; exact Htt | exact Ett | apply ND_EqI; auto | apply ND_EqI; [exact HDel | apply has_type_NotB; auto]]
        | apply ifB_true_nd; [exact HDel | exact Htt | apply has_type_NotB; auto] ]. }
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_acc Hif) as Hc;
      unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLeAcc, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc; exact Hc.
  - (* (ff, tt) *)
    change (TmDyadicLe (TmCons TyTwo TmFalse u') (TmCons TyTwo TmTrue w'))
      with (TmDyadicLeAcc (TmCons TyTwo TmFalse u') (TmCons TyTwo TmTrue w') TmTrue).
    eapply ipv_eq_trans; [exact (proj2 (proj2 (proj2 (dyadic_le_acc_eqs G Delta TmTrue HDel Htt))) TmFalse u' TmTrue w' Hff Hu' Htt Hw') |].
    assert (Hif : muIPV_nd G Delta (FmEq TyTwo (TmIfB (eq_tm TyTwo TmFalse TmTrue) TmTrue (TmNotB TmFalse)) TmTrue)).
    { eapply ipv_eq_trans;
        [ apply ipv_ifB_cong_nd; [apply has_type_eq_tm; auto | exact Hff | exact Htt | exact Htt | apply has_type_NotB; exact Hff | exact Htt | exact Eft | apply ND_EqI; auto | exact (proj1 (proj2 (proj2 (proj2 (proj2 Hbs)))))]
        | apply ifB_false_nd; [exact HDel | exact Htt | exact Htt] ]. }
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_acc Hif) as Hc;
      unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLeAcc, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc; exact Hc.
  - (* (tt, ff) *)
    change (TmDyadicLe (TmCons TyTwo TmTrue u') (TmCons TyTwo TmFalse w'))
      with (TmDyadicLeAcc (TmCons TyTwo TmTrue u') (TmCons TyTwo TmFalse w') TmTrue).
    eapply ipv_eq_trans; [exact (proj2 (proj2 (proj2 (dyadic_le_acc_eqs G Delta TmTrue HDel Htt))) TmTrue u' TmFalse w' Htt Hu' Hff Hw') |].
    assert (Hif : muIPV_nd G Delta (FmEq TyTwo (TmIfB (eq_tm TyTwo TmTrue TmFalse) TmTrue (TmNotB TmTrue)) TmFalse)).
    { eapply ipv_eq_trans;
        [ apply ipv_ifB_cong_nd; [apply has_type_eq_tm; auto | exact Hff | exact Htt | exact Htt | apply has_type_NotB; exact Htt | exact Hff | exact Etf | apply ND_EqI; auto | exact (proj2 (proj2 (proj2 (proj2 (proj2 Hbs)))))]
        | apply ifB_false_nd; [exact HDel | exact Htt | exact Hff] ]. }
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_acc Hif) as Hc;
      unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLeAcc, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
    eapply ipv_eq_trans; [exact Hc | apply dyadic_le_acc_false_eq_nd; auto].
Qed.

Local Opaque TmDyadicLe TmDyadicLeAcc.

(** *** Discrete Total-Order Theory of [\mathsf{TmDyadicLe}] and [\mathsf{TmDyadicSucc}] in [\mu\mathsf{IPV}] *)

Lemma dyadic_le_refl_eq_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe w w) TmTrue).
Proof.
  intros G Delta w HDel Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  set (phi := FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 0)) TmTrue).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (unfold phi; apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]) | apply has_type_True; apply wf_ctx_cons; auto]).
  assert (Hsub0 : forall t, fm_subst0 t phi = FmEq TyTwo (TmDyadicLe t t) TmTrue)
    by (intro t; unfold phi, fm_subst0; cbn [fm_subst]; rewrite tm_subst_DyadicLe, ?tm_subst_True; reflexivity).
  rewrite <- (Hsub0 w).
  apply (ipv_list_ind_nd G Delta TyTwo w phi eq_refl HDel Hw Hwphi (D0_Eq _ _ _)).
  - rewrite (Hsub0 (TmNil TyTwo)); apply dyadic_le_nil_l_eq_nd; [exact HDel | apply has_type_Nil; auto].
  - set (G2 := TyW2 :: TyTwo :: G); assert (Hc2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
    set (D2 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|k] ty Hk; exact Hk | repeat (apply Forall_map_fm_shift; auto)]. }
    assert (HIH : muIPV_nd G2 D2 (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 0)) TmTrue)).
    { assert (H0 : muIPV_nd G2 D2 (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity]).
      unfold phi in H0; cbn [fm_ren] in H0; rewrite tm_ren_DyadicLe, ?tm_ren_True_local in H0; cbn [tm_ren up_ren] in H0; exact H0. }
    assert (Hg : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
      FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmCons TyTwo (TmVar 1) (TmVar 0))) TmTrue)
      by (unfold phi; cbn [fm_subst]; rewrite tm_subst_DyadicLe, ?tm_subst_True; reflexivity).
    rewrite Hg.
    assert (Hb : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hw' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hf : has_type (TyTwo :: G2) (TmDyadicLe (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 1))) TyTwo)
      by (apply has_type_DyadicLe; (apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]])).
    apply (bool_eq_true_or_false_nd G2 D2 (TmVar 1) _ HD2 Hb
             (WF_Eq _ _ _ _ (has_type_DyadicLe _ _ _ (has_type_Cons _ _ _ _ Hb Hw') (has_type_Cons _ _ _ _ Hb Hw')) (has_type_True G2 Hc2))).
    + set (D3 := FmEq TyTwo (TmVar 1) TmFalse :: D2); assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_False; auto] | exact HD2]).
      pose proof (ipv_eq_cong G2 D3 _ _ _ _ _ Hf (ND_Hyp _ _ G2 D3 _ Hc2 HD3 (or_introl eq_refl))) as Hc;
        unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_Cons in Hc; cbn [tm_subst scons] in Hc.
      eapply ipv_eq_trans; [exact Hc | eapply ipv_eq_trans; [exact (proj1 (dyadic_le_cons_eqs_nd G2 D3 (TmVar 0) (TmVar 0) HD3 Hw' Hw')) | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hb | apply has_type_False; auto] | exact HIH]]].
    + set (D3 := FmEq TyTwo (TmVar 1) TmTrue :: D2); assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_True; auto] | exact HD2]).
      pose proof (ipv_eq_cong G2 D3 _ _ _ _ _ Hf (ND_Hyp _ _ G2 D3 _ Hc2 HD3 (or_introl eq_refl))) as Hc;
        unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_Cons in Hc; cbn [tm_subst scons] in Hc.
      eapply ipv_eq_trans; [exact Hc | eapply ipv_eq_trans; [exact (proj1 (proj2 (dyadic_le_cons_eqs_nd G2 D3 (TmVar 0) (TmVar 0) HD3 Hw' Hw'))) | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hb | apply has_type_True; auto] | exact HIH]]].
Qed.

(** Every pair of bits [(b_u, b_w)] with [\mathsf{TmDyadicLe}(b_u :: u', b_w :: w') = \mathsf{tt}]
    satisfies [\mathsf{TmDyadicLe}(u', w') = \mathsf{tt}]! *)
Lemma dyadic_le_cons_imp_tails_nd : forall G Delta bu u' bw w',
  Forall (wf_fm G) Delta ->
  has_type G bu TyTwo -> has_type G u' TyW2 ->
  has_type G bw TyTwo -> has_type G w' TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe (TmCons TyTwo bu u') (TmCons TyTwo bw w')) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe u' w') TmTrue).
Proof.
  intros G Delta bu u' bw w' HDel Hbu Hu' Hbw Hw' Hle.
  pose proof (has_type_wf_ctx _ _ _ Hbu) as Hctx.
  assert (Hgoal : wf_fm G (FmEq TyTwo (TmDyadicLe u' w') TmTrue))
    by (apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; exact Hctx]).
  assert (Hf1 : has_type (TyTwo :: G) (TmDyadicLe (TmCons TyTwo (TmVar 0) (tm_shift u')) (TmCons TyTwo (tm_shift bw) (tm_shift w'))) TyTwo)
    by (apply has_type_DyadicLe; [apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | apply has_type_Cons; apply has_type_weaken; auto]).
  apply (bool_eq_true_or_false_nd G Delta bu _ HDel Hbu Hgoal).
  - set (D1 := FmEq TyTwo bu TmFalse :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hbu | apply has_type_False; auto] | exact HDel]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf1 (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as C1;
      unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, !tm_subst_scons_shift in C1; cbn [tm_subst scons] in C1.
    assert (Hle1 : muIPV_nd G D1 (FmEq TyTwo (TmDyadicLe (TmCons TyTwo TmFalse u') (TmCons TyTwo bw w')) TmTrue))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact C1 | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu | apply has_type_False; auto] | exact Hle]]).
    assert (Hf2 : has_type (TyTwo :: G) (TmDyadicLe (TmCons TyTwo TmFalse (tm_shift u')) (TmCons TyTwo (TmVar 0) (tm_shift w'))) TyTwo)
      by (apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply has_type_weaken; auto] | apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
    apply (bool_eq_true_or_false_nd G D1 bw _ HD1 Hbw Hgoal).
    + set (D2 := FmEq TyTwo bw TmFalse :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hbw | apply has_type_False; auto] | exact HD1]).
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf2 (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as C2;
        unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, !tm_subst_False, !tm_subst_scons_shift in C2; cbn [tm_subst scons] in C2.
      eapply ipv_eq_trans; [apply ipv_eq_sym, (proj1 (dyadic_le_cons_eqs_nd G D2 u' w' HD2 Hu' Hw')) |].
      eapply ipv_eq_trans; [apply ipv_eq_sym; exact C2 | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw | apply has_type_False; auto] | exact Hle1]].
    + set (D2 := FmEq TyTwo bw TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hbw | apply has_type_True; auto] | exact HD1]).
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf2 (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as C2;
        unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, !tm_subst_False, !tm_subst_scons_shift in C2; cbn [tm_subst scons] in C2.
      eapply ipv_eq_trans; [apply ipv_eq_sym, (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd G D2 u' w' HD2 Hu' Hw')))) |].
      eapply ipv_eq_trans; [apply ipv_eq_sym; exact C2 | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw | apply has_type_True; auto] | exact Hle1]].
  - set (D1 := FmEq TyTwo bu TmTrue :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hbu | apply has_type_True; auto] | exact HDel]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf1 (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as C1;
      unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, !tm_subst_scons_shift in C1; cbn [tm_subst scons] in C1.
    assert (Hle1 : muIPV_nd G D1 (FmEq TyTwo (TmDyadicLe (TmCons TyTwo TmTrue u') (TmCons TyTwo bw w')) TmTrue))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact C1 | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu | apply has_type_True; auto] | exact Hle]]).
    assert (Hf2 : has_type (TyTwo :: G) (TmDyadicLe (TmCons TyTwo TmTrue (tm_shift u')) (TmCons TyTwo (TmVar 0) (tm_shift w'))) TyTwo)
      by (apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | apply has_type_weaken; auto] | apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
    apply (bool_eq_true_or_false_nd G D1 bw _ HD1 Hbw Hgoal).
    + set (D2 := FmEq TyTwo bw TmFalse :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hbw | apply has_type_False; auto] | exact HD1]).
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf2 (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as C2;
        unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, !tm_subst_True, !tm_subst_scons_shift in C2; cbn [tm_subst scons] in C2.
      assert (Hand_t : muIPV_nd G D2 (FmEq TyTwo (TmAndB (TmDyadicLe u' w') (TmNotB (eq_tm TyW2 u' w'))) TmTrue)).
      { eapply ipv_eq_trans; [apply ipv_eq_sym, (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd G D2 u' w' HD2 Hu' Hw')))) |].
        eapply ipv_eq_trans; [apply ipv_eq_sym; exact C2 | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw | apply has_type_False; auto] | exact Hle1]]. }
      exact (ND_AndE1 _ _ _ _ _ _ (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G D2 _ _ HD2 (has_type_DyadicLe _ _ _ Hu' Hw') (has_type_NotB _ _ (has_type_eq_tm TyW2 G _ _ eq_refl Hu' Hw'))) Hand_t)).
    + set (D2 := FmEq TyTwo bw TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hbw | apply has_type_True; auto] | exact HD1]).
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf2 (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as C2;
        unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, !tm_subst_True, !tm_subst_scons_shift in C2; cbn [tm_subst scons] in C2.
      eapply ipv_eq_trans; [apply ipv_eq_sym, (proj1 (proj2 (dyadic_le_cons_eqs_nd G D2 u' w' HD2 Hu' Hw'))) |].
      eapply ipv_eq_trans; [apply ipv_eq_sym; exact C2 | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw | apply has_type_True; auto] | exact Hle1]].
Qed.

(** Norm monotonicity: [u \le_{\mathsf{W}_2} w \to \|u\| \sqsubseteq \|w\|] (i.e. [u \preceq_{\mathsf{W}_2,\mathsf{W}_2} w], Section 7.3 line 1077). *)
Lemma dyadic_le_norm_mono_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe u w) TmTrue) ->
  muIPV_nd G Delta (FmPrec u w).
Proof.
  intros G Delta u0 w0 HDel Hu0 Hw0 Hle0.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  set (phi := FmBForallSub TyW2 TyW2 (tm_shift u0)
                (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 1)) TmTrue)
                       (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi; eapply wf_fm_BForallSub; [reflexivity | apply has_type_weaken; auto |].
    set (G2 := TyW2 :: TyW2 :: G); assert (Hc2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
    apply WF_Imp;
      [ apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; [exact Hc2 | reflexivity]) | apply has_type_True; exact Hc2]
      | apply WF_Sub; (eapply T_Norm, T_Var; [exact Hc2 | reflexivity]) ]. }
  assert (HD0 : is_Delta0 phi) by (unfold phi; apply D0_BForallSub, D0_Imp; [apply D0_Eq | apply D0_Sub]).
  assert (Hsub0 : forall w, fm_subst0 w phi =
    FmBForallSub TyW2 TyW2 u0
      (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (tm_shift w)) TmTrue)
             (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (tm_shift w))))).
  { intro w; unfold phi, fm_subst0; rewrite fm_subst_BForallSub; cbn [fm_subst];
      rewrite !tm_subst_scons_shift, !tm_subst_DyadicLe, ?tm_subst_True; cbn [tm_subst scons]; reflexivity. }
  assert (Hall : muIPV_nd G Delta (fm_subst0 w0 phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo w0 phi eq_refl HDel Hw0 Hwphi HD0).
    - rewrite (Hsub0 (TmNil TyTwo)).
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hu0 | exact HDel |].
      set (G1 := TyW2 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
      assert (Hu : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      change (tm_shift (TmNil TyTwo)) with (TmNil TyTwo).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; [exact Hu | apply has_type_Nil; auto] | apply has_type_True; auto] |].
      set (D2 := FmEq TyTwo (TmDyadicLe (TmVar 0) (TmNil TyTwo)) TmTrue :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; [exact Hu | apply has_type_Nil; auto] | apply has_type_True; auto] | exact HD1]).
      apply (ipv_list_exhaust_nd G1 D2 TyTwo (TmVar 0) _ eq_refl HD2 Hu (WF_Sub _ _ _ _ _ (T_Norm _ _ _ Hu) (T_Norm _ _ _ (has_type_Nil G1 TyTwo eq_refl Hc1)))).
      + set (D3 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D2); assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply WF_Eq; [exact Hu | apply has_type_Nil; auto] | exact HD2]).
        assert (Hf_n : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1) by (eapply T_Norm, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (ipv_eq_cong G1 D3 _ _ _ _ _ Hf_n (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl))) as Hn; unfold tm_subst0 in Hn; cbn [tm_subst scons] in Hn.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn | apply sub_refl_nd; [reflexivity | exact HD3 | eapply T_Norm, has_type_Nil; auto]].
      + set (Gu := TyW2 :: TyTwo :: G1); assert (Hcu : wf_ctx Gu = true) by (repeat (apply wf_ctx_cons; auto)).
        set (Du := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D2)).
        assert (HDu : Forall (wf_fm Gu) Du).
        { constructor; [apply WF_Eq; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hcu | reflexivity | exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] | repeat (apply Forall_map_fm_shift; auto)]. }
        apply ND_BotE; [unfold fm_shift; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_Nil); apply WF_Sub; [eapply T_Norm, T_Var; [exact Hcu | reflexivity] | eapply T_Norm, has_type_Nil; auto] |].
        assert (Hle_u : muIPV_nd Gu Du (FmEq TyTwo (TmDyadicLe (TmVar 2) (TmNil TyTwo)) TmTrue)).
        { assert (H0 : muIPV_nd Gu Du (fm_shift (fm_shift (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmNil TyTwo)) TmTrue))))
            by (apply ND_Hyp; [exact Hcu | exact HDu | right; right; right; left; reflexivity]).
          unfold fm_shift in H0; repeat (cbn [fm_ren tm_ren] in H0; rewrite ?tm_ren_DyadicLe, ?tm_ren_Nil, ?tm_ren_True_local in H0); exact H0. }
        assert (Hf_l : has_type (TyW2 :: Gu) (TmDyadicLe (TmVar 0) (TmNil TyTwo)) TyTwo)
          by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]).
        pose proof (ipv_eq_cong Gu Du _ _ _ (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_l (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as Hc;
          unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, ?tm_subst_Nil in Hc; cbn [tm_subst scons] in Hc.
        eapply ND_ImpE; [apply false_neq_true_nd; [exact Hcu | exact HDu] |].
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, (dyadic_le_cons_nil_eq_nd Gu Du (TmVar 1) (TmVar 0) HDu (T_Var Gu 1 _ Hcu eq_refl) (T_Var Gu 0 _ Hcu eq_refl))
          | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | exact Hle_u] ].
    - (* Step w = bw :: w' *)
      set (Gw := TyW2 :: TyTwo :: G); assert (Hcw : wf_ctx Gw = true) by (repeat (apply wf_ctx_cons; auto)).
      set (Dw := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HDw : Forall (wf_fm Gw) Dw).
      { constructor; [apply (wf_fm_ren (TyW2 :: G) Gw (up_ren S) phi Hwphi Hcw); intros [|k] ty Hk; exact Hk | repeat (apply Forall_map_fm_shift; auto)]. }
      set (u0_w := tm_shift (tm_shift u0)).
      assert (Hu0_w : has_type Gw u0_w TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (HIH : muIPV_nd Gw Dw
                      (FmBForallSub TyW2 TyW2 u0_w
                        (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 1)) TmTrue)
                               (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))).
      { assert (H0 : muIPV_nd Gw Dw (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hcw | exact HDw | left; reflexivity]).
        unfold phi in H0; rewrite fm_ren_BForallSub in H0; cbn [fm_ren] in H0; rewrite !tm_ren_DyadicLe, ?tm_ren_True_local in H0; cbn [tm_ren up_ren] in H0;
          unfold u0_w, tm_shift in H0 |- *; rewrite !tm_ren_comp in H0 |- *;
          replace (fun x => up_ren S (S x)) with (fun x => S (S x)) in H0 by reflexivity; exact H0. }
      assert (Hg : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
        FmBForallSub TyW2 TyW2 u0_w
          (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1))) TmTrue)
                 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyTwo (TmVar 2) (TmVar 1)))))).
      { unfold phi, u0_w; rewrite fm_subst_BForallSub; cbn [fm_subst]; rewrite !tm_subst_DyadicLe, ?tm_subst_True; cbn [tm_subst scons]; rewrite ?tm_ren_Cons; cbn [tm_ren]; f_equal.
        unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp, !tm_ren_as_subst; reflexivity. }
      rewrite Hg.
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hu0_w | exact HDw |].
      set (G1 := TyW2 :: Gw); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0_w) :: map fm_shift Dw).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
      assert (Hu : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      set (w_c := TmCons TyTwo (TmVar 2) (TmVar 1)).
      assert (Hw_c : has_type G1 w_c TyW2) by (apply has_type_Cons; apply T_Var; [exact Hc1 | reflexivity | exact Hc1 | reflexivity]).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] |].
      set (D2 := FmEq TyTwo (TmDyadicLe (TmVar 0) w_c) TmTrue :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact HD1]).
      apply (ipv_list_exhaust_nd G1 D2 TyTwo (TmVar 0) _ eq_refl HD2 Hu (WF_Sub _ _ _ _ _ (T_Norm _ _ _ Hu) (T_Norm _ _ _ Hw_c))).
      + set (D3 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D2); assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply WF_Eq; [exact Hu | apply has_type_Nil; auto] | exact HD2]).
        assert (Hf_n : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1) by (eapply T_Norm, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (ipv_eq_cong G1 D3 _ _ _ _ _ Hf_n (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl))) as Hn; unfold tm_subst0 in Hn; cbn [tm_subst scons] in Hn.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn |].
        eapply ipv_sub_eq_l; [apply ipv_eq_sym, (norm_Nil_3_nd TyTwo G1 D3 eq_refl Hc1 HD3) | apply norm_W2_ge_3_nd; auto].
      + set (Gu := TyW2 :: TyTwo :: G1); assert (Hcu : wf_ctx Gu = true) by (repeat (apply wf_ctx_cons; auto)).
        set (Du := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D2)).
        assert (HDu : Forall (wf_fm Gu) Du).
        { constructor; [apply WF_Eq; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hcu | reflexivity | exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] | repeat (apply Forall_map_fm_shift; auto)]. }
        unfold fm_shift, w_c; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_Cons).
        assert (Hbw3 : has_type Gu (TmVar 4) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hw'3 : has_type Gu (TmVar 3) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hbu3 : has_type Gu (TmVar 1) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hu'3 : has_type Gu (TmVar 0) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hle_u : muIPV_nd Gu Du (FmEq TyTwo (TmDyadicLe (TmVar 2) (TmCons TyTwo (TmVar 4) (TmVar 3))) TmTrue)).
        { assert (H0 : muIPV_nd Gu Du (fm_shift (fm_shift (FmEq TyTwo (TmDyadicLe (TmVar 0) w_c) TmTrue))))
            by (apply ND_Hyp; [exact Hcu | exact HDu | right; right; right; left; reflexivity]).
          unfold fm_shift, w_c in H0; repeat (cbn [fm_ren tm_ren] in H0; rewrite ?tm_ren_DyadicLe, ?tm_ren_Cons, ?tm_ren_True_local in H0); exact H0. }
        assert (Hf_l : has_type (TyW2 :: Gu) (TmDyadicLe (TmVar 0) (TmCons TyTwo (TmVar 5) (TmVar 4))) TyTwo)
          by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
        pose proof (ipv_eq_cong Gu Du _ _ _ (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_l (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as Hc;
          unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_Cons in Hc; cbn [tm_subst scons] in Hc.
        assert (Hle_cons : muIPV_nd Gu Du (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmCons TyTwo (TmVar 4) (TmVar 3))) TmTrue))
          by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | exact Hle_u]).
        pose proof (dyadic_le_cons_imp_tails_nd Gu Du (TmVar 1) (TmVar 0) (TmVar 4) (TmVar 3) HDu Hbu3 Hu'3 Hbw3 Hw'3 Hle_cons) as Hle_tl.
        (* Instantiate IH at u' \sqsubseteq u0 *)
        assert (Hu'_sub : muIPV_nd Gu Du (FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift (tm_shift u0_w))))).
        { eapply ipv_sub_trans;
            [ apply ND_Hyp; [exact Hcu | exact HDu | right; right; left; reflexivity]
            | apply ND_Hyp; [exact Hcu | exact HDu | right; right; right; right; left; reflexivity] ]. }
        assert (HIH_u : muIPV_nd Gu Du
                          (FmBForallSub TyW2 TyW2 (tm_shift (tm_shift (tm_shift u0_w)))
                            (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 4)) TmTrue)
                                   (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 4)))))).
        { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl (ND_Weak _ _ _ _ TyW2 _ eq_refl HIH))) as Hw3.
          unfold fm_shift in Hw3; rewrite !fm_ren_BForallSub in Hw3;
            repeat (cbn [fm_ren tm_ren up_ren] in Hw3; rewrite ?tm_ren_DyadicLe, ?tm_ren_True_local in Hw3).
          apply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw3 Du HDu).
          intros f Hf; right; right; right; right; right; exact Hf. }
        pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) Gu Du TyW2 TyW2
                      (TmVar 0) (tm_shift (tm_shift (tm_shift u0_w))) _ Hu'3
                      (has_type_weaken _ TyW2 _ _ eq_refl (has_type_weaken _ TyTwo _ _ eq_refl (has_type_weaken Gw TyW2 _ _ eq_refl Hu0_w)))
                      HIH_u Hu'_sub) as Hinst.
        unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst; rewrite !tm_subst_DyadicLe, ?tm_subst_True in Hinst; cbn [tm_subst scons] in Hinst.
        pose proof (ND_ImpE _ _ _ _ _ _ Hinst Hle_tl) as Hnorm_tl.
        assert (Hf_n : has_type (TyW2 :: Gu) (TmNorm (TmVar 0)) TyN1) by (eapply T_Norm, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (ipv_eq_cong Gu Du _ _ _ (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_n (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as Hn2;
          unfold tm_subst0 in Hn2; cbn [tm_subst scons] in Hn2.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn2 | apply norm_ConsW2_eq_nd; auto] |].
        eapply ipv_sub_eq_r; [apply ipv_eq_sym, norm_ConsW2_eq_nd; auto |].
        apply ipv_add_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HDu | apply has_type_nat_tally; exact Hcu] | exact Hnorm_tl]. }
  rewrite (Hsub0 w0) in Hall.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2
                u0 u0 _ Hu0 Hu0 Hall (sub_refl_nd TyW2 G Delta u0 eq_refl HDel Hu0)) as Hres.
  unfold fm_subst0 in Hres; cbn [fm_subst tm_subst] in Hres; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift, ?tm_subst_True in Hres; cbn [tm_subst scons] in Hres.
  exact (ND_ImpE _ _ _ _ _ _ Hres Hle0).
Qed.
(* ========================================================================= *)
(** *** Part 3A.2: Discrete Total-Order Laws, Successor Algebra, Semantic
        Evaluation, and Definition 7.7 (\mu T^i_2 & \mu\hat{T}^i_2) *)
(* ========================================================================= *)

Lemma muIPV_nd_sound : forall G phi eta,
  muIPV_nd G [] phi ->
  wf_env G eta ->
  sat_fm eta phi.
Proof.
  intros G phi eta Hnd Heta.
  exact (muIPV_sound G (FmImp (conj_list []) phi) eta
           (nd_to_hilbert Intuitionistic (muPV_axiom Intuitionistic)
              (muPV_axiom_wf Intuitionistic) G [] phi Hnd) Heta I).
Qed.

(** Antisymmetry of [\mathsf{TmDyadicLe}] in [\mu\mathsf{IPV}]:
    [u \le_{\mathsf{W}_2} w \to w \le_{\mathsf{W}_2} u \to u =_{\mathsf{W}_2} w]. *)
Lemma dyadic_le_antisym_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe u w) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe w u) TmTrue) ->
  muIPV_nd G Delta (FmEq TyW2 u w).
Proof.
  intros G Delta u0 w0 HDel Hu0 Hw0 Hle_uw Hle_wu.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  set (phi := FmBForallSub TyW2 TyW2 (tm_shift u0)
                (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 1)) TmTrue)
                  (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue)
                         (FmEq TyW2 (TmVar 0) (TmVar 1))))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi; eapply wf_fm_BForallSub; [reflexivity | apply has_type_weaken; auto |].
    set (G2 := TyW2 :: TyW2 :: G); assert (Hc2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
    apply WF_Imp; [apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; [exact Hc2 | reflexivity]) | apply has_type_True; exact Hc2] |].
    apply WF_Imp; [apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; [exact Hc2 | reflexivity]) | apply has_type_True; exact Hc2] |].
    apply WF_Eq; (apply T_Var; [exact Hc2 | reflexivity]). }
  assert (HD0 : is_Delta0 phi) by (unfold phi; apply D0_BForallSub; repeat apply D0_Imp; apply D0_Eq).
  assert (Hsub0 : forall w, fm_subst0 w phi =
    FmBForallSub TyW2 TyW2 u0
      (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (tm_shift w)) TmTrue)
        (FmImp (FmEq TyTwo (TmDyadicLe (tm_shift w) (TmVar 0)) TmTrue)
               (FmEq TyW2 (TmVar 0) (tm_shift w))))).
  { intro w; unfold phi, fm_subst0; rewrite fm_subst_BForallSub; cbn [fm_subst];
      rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift, ?tm_subst_True; cbn [tm_subst scons]; reflexivity. }
  assert (Hall : muIPV_nd G Delta (fm_subst0 w0 phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo w0 phi eq_refl HDel Hw0 Hwphi HD0).
    - (* Base w = [] *)
      rewrite (Hsub0 (TmNil TyTwo)).
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hu0 | exact HDel |].
      set (G1 := TyW2 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
      assert (Hu : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      change (tm_shift (TmNil TyTwo)) with (TmNil TyTwo).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; [exact Hu | apply has_type_Nil; auto] | apply has_type_True; auto] |].
      set (D2 := FmEq TyTwo (TmDyadicLe (TmVar 0) (TmNil TyTwo)) TmTrue :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; [exact Hu | apply has_type_Nil; auto] | apply has_type_True; auto] | exact HD1]).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; [apply has_type_Nil; auto | exact Hu] | apply has_type_True; auto] |].
      set (D3 := FmEq TyTwo (TmDyadicLe (TmNil TyTwo) (TmVar 0)) TmTrue :: D2).
      assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; [apply has_type_Nil; auto | exact Hu] | apply has_type_True; auto] | exact HD2]).
      apply (ipv_list_exhaust_nd G1 D3 TyTwo (TmVar 0) _ eq_refl HD3 Hu (WF_Eq _ _ _ _ Hu (has_type_Nil G1 TyTwo eq_refl Hc1))).
      + set (D4 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D3).
        assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [apply WF_Eq; [exact Hu | apply has_type_Nil; auto] | exact HD3]).
        apply ND_Hyp; [exact Hc1 | exact HD4 | left; reflexivity].
      + set (Gu := TyW2 :: TyTwo :: G1); assert (Hcu : wf_ctx Gu = true) by (repeat (apply wf_ctx_cons; auto)).
        set (Du := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D3)).
        assert (HDu : Forall (wf_fm Gu) Du).
        { constructor; [apply WF_Eq; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hcu | reflexivity | exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] | repeat (apply Forall_map_fm_shift; auto)]. }
        apply ND_BotE; [unfold fm_shift; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_Nil); apply WF_Eq; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Nil; auto] |].
        assert (Hle_u : muIPV_nd Gu Du (FmEq TyTwo (TmDyadicLe (TmVar 2) (TmNil TyTwo)) TmTrue)).
        { assert (H0 : muIPV_nd Gu Du (fm_shift (fm_shift (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmNil TyTwo)) TmTrue))))
            by (apply ND_Hyp; [exact Hcu | exact HDu | right; right; right; right; left; reflexivity]).
          unfold fm_shift in H0; repeat (cbn [fm_ren tm_ren] in H0; rewrite ?tm_ren_DyadicLe, ?tm_ren_Nil, ?tm_ren_True_local in H0); exact H0. }
        assert (Hf_l : has_type (TyW2 :: Gu) (TmDyadicLe (TmVar 0) (TmNil TyTwo)) TyTwo)
          by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]).
        pose proof (ipv_eq_cong Gu Du _ _ _ (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_l (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as Hc;
          unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, ?tm_subst_Nil in Hc; cbn [tm_subst scons] in Hc.
        eapply ND_ImpE; [apply false_neq_true_nd; [exact Hcu | exact HDu] |].
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, (dyadic_le_cons_nil_eq_nd Gu Du (TmVar 1) (TmVar 0) HDu (T_Var Gu 1 _ Hcu eq_refl) (T_Var Gu 0 _ Hcu eq_refl))
          | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | exact Hle_u] ].
    - (* Step w = bw :: w' *)
      set (Gw := TyW2 :: TyTwo :: G); assert (Hcw : wf_ctx Gw = true) by (repeat (apply wf_ctx_cons; auto)).
      set (Dw := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HDw : Forall (wf_fm Gw) Dw).
      { constructor; [apply (wf_fm_ren (TyW2 :: G) Gw (up_ren S) phi Hwphi Hcw); intros [|k] ty Hk; exact Hk | repeat (apply Forall_map_fm_shift; auto)]. }
      set (u0_w := tm_shift (tm_shift u0)).
      assert (Hu0_w : has_type Gw u0_w TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (HIH : muIPV_nd Gw Dw
                      (FmBForallSub TyW2 TyW2 u0_w
                        (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 1)) TmTrue)
                          (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue)
                                 (FmEq TyW2 (TmVar 0) (TmVar 1)))))).
      { assert (H0 : muIPV_nd Gw Dw (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hcw | exact HDw | left; reflexivity]).
        unfold phi in H0; rewrite fm_ren_BForallSub in H0; cbn [fm_ren] in H0; rewrite !tm_ren_DyadicLe, ?tm_ren_True_local in H0; cbn [tm_ren up_ren] in H0;
          unfold u0_w, tm_shift in H0 |- *; rewrite !tm_ren_comp in H0 |- *;
          replace (fun x => up_ren S (S x)) with (fun x => S (S x)) in H0 by reflexivity; exact H0. }
      assert (Hg : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
        FmBForallSub TyW2 TyW2 u0_w
          (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1))) TmTrue)
            (FmImp (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmVar 0)) TmTrue)
                   (FmEq TyW2 (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1)))))).
      { unfold phi, u0_w; rewrite fm_subst_BForallSub; cbn [fm_subst]; rewrite !tm_subst_DyadicLe, ?tm_subst_True; cbn [tm_subst scons]; rewrite ?tm_subst_Cons, ?tm_ren_Cons; cbn [tm_subst tm_ren]; f_equal.
        unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp, !tm_ren_as_subst; reflexivity. }
      rewrite Hg.
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hu0_w | exact HDw |].
      set (G1 := TyW2 :: Gw); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0_w) :: map fm_shift Dw).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
      assert (Hu : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      set (w_c := TmCons TyTwo (TmVar 2) (TmVar 1)).
      assert (Hw_c : has_type G1 w_c TyW2) by (apply has_type_Cons; apply T_Var; [exact Hc1 | reflexivity | exact Hc1 | reflexivity]).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] |].
      set (D2 := FmEq TyTwo (TmDyadicLe (TmVar 0) w_c) TmTrue :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact HD1]).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] |].
      set (D3 := FmEq TyTwo (TmDyadicLe w_c (TmVar 0)) TmTrue :: D2).
      assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact HD2]).
      apply (ipv_list_exhaust_nd G1 D3 TyTwo (TmVar 0) _ eq_refl HD3 Hu (WF_Eq _ _ _ _ Hu Hw_c)).
      + (* u = [] -> TmDyadicLe w_c [] = TmFalse, contradiction *)
        set (D4 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D3).
        assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [apply WF_Eq; [exact Hu | apply has_type_Nil; auto] | exact HD3]).
        apply ND_BotE; [apply WF_Eq; auto |].
        assert (Hf_r : has_type (TyW2 :: G1) (TmDyadicLe (tm_shift w_c) (TmVar 0)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
        pose proof (ipv_eq_cong G1 D4 _ _ _ _ _ Hf_r (ND_Hyp _ _ G1 D4 _ Hc1 HD4 (or_introl eq_refl))) as Hc;
          unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
        eapply ND_ImpE; [apply false_neq_true_nd; [exact Hc1 | exact HD4] |].
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, (dyadic_le_cons_nil_eq_nd G1 D4 (TmVar 2) (TmVar 1) HD4 (T_Var G1 2 _ Hc1 eq_refl) (T_Var G1 1 _ Hc1 eq_refl))
          | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | apply ND_Hyp; [exact Hc1 | exact HD4 | right; left; reflexivity]] ].
      + (* u = bu :: u' *)
        set (Gu := TyW2 :: TyTwo :: G1); assert (Hcu : wf_ctx Gu = true) by (repeat (apply wf_ctx_cons; auto)).
        set (Du := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D3)).
        assert (HDu : Forall (wf_fm Gu) Du).
        { constructor; [apply WF_Eq; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hcu | reflexivity | exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] | repeat (apply Forall_map_fm_shift; auto)]. }
        unfold fm_shift, w_c; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_Cons).
        assert (Hbw3 : has_type Gu (TmVar 4) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hw'3 : has_type Gu (TmVar 3) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hbu3 : has_type Gu (TmVar 1) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hu'3 : has_type Gu (TmVar 0) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hu2_eq : muIPV_nd Gu Du (FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))))
          by (apply ND_Hyp; [exact Hcu | exact HDu | left; reflexivity]).
        assert (Hle_uw3 : muIPV_nd Gu Du (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmCons TyTwo (TmVar 4) (TmVar 3))) TmTrue)).
        { assert (H0 : muIPV_nd Gu Du (fm_shift (fm_shift (FmEq TyTwo (TmDyadicLe (TmVar 0) w_c) TmTrue))))
            by (apply ND_Hyp; [exact Hcu | exact HDu | right; right; right; right; left; reflexivity]).
          unfold fm_shift, w_c in H0; repeat (cbn [fm_ren tm_ren] in H0; rewrite ?tm_ren_DyadicLe, ?tm_ren_Cons, ?tm_ren_True_local in H0).
          assert (Hf_l : has_type (TyW2 :: Gu) (TmDyadicLe (TmVar 0) (TmCons TyTwo (TmVar 5) (TmVar 4))) TyTwo)
            by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]).
          pose proof (ipv_eq_cong Gu Du _ _ _ _ _ Hf_l Hu2_eq) as Hc;
            unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_Cons in Hc; cbn [tm_subst scons] in Hc.
          eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | exact H0]. }
        assert (Hle_wu3 : muIPV_nd Gu Du (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 4) (TmVar 3)) (TmCons TyTwo (TmVar 1) (TmVar 0))) TmTrue)).
        { assert (H0 : muIPV_nd Gu Du (fm_shift (fm_shift (FmEq TyTwo (TmDyadicLe w_c (TmVar 0)) TmTrue))))
            by (apply ND_Hyp; [exact Hcu | exact HDu | right; right; right; left; reflexivity]).
          unfold fm_shift, w_c in H0; repeat (cbn [fm_ren tm_ren] in H0; rewrite ?tm_ren_DyadicLe, ?tm_ren_Cons, ?tm_ren_True_local in H0).
          assert (Hf_r : has_type (TyW2 :: Gu) (TmDyadicLe (TmCons TyTwo (TmVar 5) (TmVar 4)) (TmVar 0)) TyTwo)
            by (apply has_type_DyadicLe; [apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]) | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
          pose proof (ipv_eq_cong Gu Du _ _ _ _ _ Hf_r Hu2_eq) as Hc;
            unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_Cons in Hc; cbn [tm_subst scons] in Hc.
          eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | exact H0]. }
        pose proof (dyadic_le_cons_imp_tails_nd Gu Du (TmVar 1) (TmVar 0) (TmVar 4) (TmVar 3) HDu Hbu3 Hu'3 Hbw3 Hw'3 Hle_uw3) as Htl_uw.
        pose proof (dyadic_le_cons_imp_tails_nd Gu Du (TmVar 4) (TmVar 3) (TmVar 1) (TmVar 0) HDu Hbw3 Hw'3 Hbu3 Hu'3 Hle_wu3) as Htl_wu.
        assert (Hu'_sub : muIPV_nd Gu Du (FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift (tm_shift u0_w))))).
        { eapply ipv_sub_trans;
            [ apply ND_Hyp; [exact Hcu | exact HDu | right; right; left; reflexivity]
            | apply ND_Hyp; [exact Hcu | exact HDu | right; right; right; right; right; left; reflexivity] ]. }
        assert (HIH_u : muIPV_nd Gu Du
                          (FmBForallSub TyW2 TyW2 (tm_shift (tm_shift (tm_shift u0_w)))
                            (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 4)) TmTrue)
                              (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 4) (TmVar 0)) TmTrue)
                                     (FmEq TyW2 (TmVar 0) (TmVar 4)))))).
        { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl (ND_Weak _ _ _ _ TyW2 _ eq_refl HIH))) as Hw3.
          unfold fm_shift in Hw3; rewrite !fm_ren_BForallSub in Hw3;
            repeat (cbn [fm_ren tm_ren up_ren] in Hw3; rewrite ?tm_ren_DyadicLe, ?tm_ren_True_local in Hw3).
          apply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw3 Du HDu).
          intros f Hf; right; right; right; right; right; right; exact Hf. }
        pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) Gu Du TyW2 TyW2
                      (TmVar 0) (tm_shift (tm_shift (tm_shift u0_w))) _ Hu'3
                      (has_type_weaken _ TyW2 _ _ eq_refl (has_type_weaken _ TyTwo _ _ eq_refl (has_type_weaken Gw TyW2 _ _ eq_refl Hu0_w)))
                      HIH_u Hu'_sub) as Hinst.
        unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst; rewrite !tm_subst_DyadicLe, ?tm_subst_True in Hinst; cbn [tm_subst scons] in Hinst.
        pose proof (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hinst Htl_uw) Htl_wu) as Hu'_eq_w'.
        eapply ipv_eq_trans; [exact Hu2_eq |].
        (* Now show bu = bw! If eq_tm TyTwo bu bw = TmTrue we are done; if = TmFalse, one of bu,bw is tt and the other ff, contradicting u' = w'! *)
        assert (Hgoal_c : wf_fm Gu (FmEq TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmCons TyTwo (TmVar 4) (TmVar 3))))
          by (apply WF_Eq; apply has_type_Cons; auto).
        apply (bool_eq_true_or_false_nd Gu Du (TmVar 1) _ HDu Hbu3 Hgoal_c).
        * (* bu = ff *)
          set (Da := FmEq TyTwo (TmVar 1) TmFalse :: Du); assert (HDa : Forall (wf_fm Gu) Da) by (constructor; [apply WF_Eq; [exact Hbu3 | apply has_type_False; auto] | exact HDu]).
          apply (bool_eq_true_or_false_nd Gu Da (TmVar 4) _ HDa Hbw3 Hgoal_c).
          -- (* bw = ff *)
             set (Db := FmEq TyTwo (TmVar 4) TmFalse :: Da); assert (HDb : Forall (wf_fm Gu) Db) by (constructor; [apply WF_Eq; [exact Hbw3 | apply has_type_False; auto] | exact HDa]).
             apply ipv_cons_cong_nd.
             ++ eapply ipv_eq_trans; [apply ND_Hyp; [exact Hcu | exact HDb | right; left; reflexivity] | apply ipv_eq_sym, ND_Hyp; [exact Hcu | exact HDb | left; reflexivity]].
             ++ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_False; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu3 | apply has_type_False; auto] | exact Hu'_eq_w']].
          -- (* bu = ff, bw = tt -> TmDyadicLe (tt :: w') (ff :: u') = TmFalse since w' = u'! *)
             set (Db := FmEq TyTwo (TmVar 4) TmTrue :: Da); assert (HDb : Forall (wf_fm Gu) Db) by (constructor; [apply WF_Eq; [exact Hbw3 | apply has_type_True; auto] | exact HDa]).
             apply ND_BotE; [exact Hgoal_c |].
             assert (Hf1 : has_type (TyTwo :: Gu) (TmDyadicLe (TmCons TyTwo (TmVar 0) (TmVar 4)) (TmCons TyTwo (TmVar 2) (TmVar 1))) TyTwo)
               by (apply has_type_DyadicLe; apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])).
             assert (Hwu_b : muIPV_nd Gu Db (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 4) (TmVar 3)) (TmCons TyTwo (TmVar 1) (TmVar 0))) TmTrue))
               by (apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_True; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu3 | apply has_type_False; auto] | exact Hle_wu3]]).
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf1 (ND_Hyp _ _ Gu Db _ Hcu HDb (or_introl eq_refl))) as C1;
               unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, !tm_subst_Cons in C1; cbn [tm_subst scons] in C1.
             assert (Hf2 : has_type (TyTwo :: Gu) (TmDyadicLe (TmCons TyTwo TmTrue (TmVar 4)) (TmCons TyTwo (TmVar 0) (TmVar 1))) TyTwo)
               by (apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]).
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf2 (ND_Hyp _ _ Gu Db _ Hcu HDb (or_intror (or_introl eq_refl)))) as C2;
               unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, ?tm_subst_True in C2; cbn [tm_subst scons] in C2.
             assert (Hand_t : muIPV_nd Gu Db (FmEq TyTwo (TmAndB (TmDyadicLe (TmVar 3) (TmVar 0)) (TmNotB (eq_tm TyW2 (TmVar 3) (TmVar 0)))) TmTrue)).
             { eapply ipv_eq_trans; [apply ipv_eq_sym, (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd Gu Db (TmVar 3) (TmVar 0) HDb Hw'3 Hu'3)))) |].
               eapply ipv_eq_trans; [apply ipv_eq_sym; exact C2 | eapply ipv_eq_trans; [apply ipv_eq_sym; exact C1 | exact Hwu_b]]. }
             pose proof (ND_AndE2 _ _ _ _ _ _ (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd Gu Db _ _ HDb (has_type_DyadicLe _ _ _ Hw'3 Hu'3) (has_type_NotB _ _ (has_type_eq_tm TyW2 Gu _ _ eq_refl Hw'3 Hu'3))) Hand_t)) as Hnb_t.
             pose proof (nd_iff_l _ _ _ _ _ _ (notB_true_iff_nd Gu Db _ HDb (has_type_eq_tm TyW2 Gu _ _ eq_refl Hw'3 Hu'3)) Hnb_t) as Heq_f.
             assert (Hw'_eq_u' : muIPV_nd Gu Db (FmEq TyW2 (TmVar 3) (TmVar 0)))
               by (apply ipv_eq_sym; apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_True; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu3 | apply has_type_False; auto] | exact Hu'_eq_w']]).
             pose proof (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 Gu Db _ _ eq_refl HDb Hw'3 Hu'3) Hw'_eq_u') as Heq_t.
             eapply ND_ImpE; [apply false_neq_true_nd; [exact Hcu | exact HDb] | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Heq_f | exact Heq_t]].
        * (* bu = tt *)
          set (Da := FmEq TyTwo (TmVar 1) TmTrue :: Du); assert (HDa : Forall (wf_fm Gu) Da) by (constructor; [apply WF_Eq; [exact Hbu3 | apply has_type_True; auto] | exact HDu]).
          apply (bool_eq_true_or_false_nd Gu Da (TmVar 4) _ HDa Hbw3 Hgoal_c).
          -- (* bu = tt, bw = ff -> TmDyadicLe (tt :: u') (ff :: w') = TmFalse since u' = w'! *)
             set (Db := FmEq TyTwo (TmVar 4) TmFalse :: Da); assert (HDb : Forall (wf_fm Gu) Db) by (constructor; [apply WF_Eq; [exact Hbw3 | apply has_type_False; auto] | exact HDa]).
             apply ND_BotE; [exact Hgoal_c |].
             assert (Hf1 : has_type (TyTwo :: Gu) (TmDyadicLe (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 4))) TyTwo)
               by (apply has_type_DyadicLe; apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])).
             assert (Huw_b : muIPV_nd Gu Db (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmCons TyTwo (TmVar 4) (TmVar 3))) TmTrue))
               by (apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_False; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu3 | apply has_type_True; auto] | exact Hle_uw3]]).
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf1 (ND_Hyp _ _ Gu Db _ Hcu HDb (or_introl eq_refl))) as C1;
               unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, !tm_subst_Cons in C1; cbn [tm_subst scons] in C1.
             assert (Hf2 : has_type (TyTwo :: Gu) (TmDyadicLe (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo TmFalse (TmVar 4))) TyTwo)
               by (apply has_type_DyadicLe; [apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]) | apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf2 (ND_Hyp _ _ Gu Db _ Hcu HDb (or_intror (or_introl eq_refl)))) as C2;
               unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, ?tm_subst_False in C2; cbn [tm_subst scons] in C2.
             assert (Hand_t : muIPV_nd Gu Db (FmEq TyTwo (TmAndB (TmDyadicLe (TmVar 0) (TmVar 3)) (TmNotB (eq_tm TyW2 (TmVar 0) (TmVar 3)))) TmTrue)).
             { eapply ipv_eq_trans; [apply ipv_eq_sym, (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd Gu Db (TmVar 0) (TmVar 3) HDb Hu'3 Hw'3)))) |].
               eapply ipv_eq_trans; [apply ipv_eq_sym; exact C2 | eapply ipv_eq_trans; [apply ipv_eq_sym; exact C1 | exact Huw_b]]. }
             pose proof (ND_AndE2 _ _ _ _ _ _ (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd Gu Db _ _ HDb (has_type_DyadicLe _ _ _ Hu'3 Hw'3) (has_type_NotB _ _ (has_type_eq_tm TyW2 Gu _ _ eq_refl Hu'3 Hw'3))) Hand_t)) as Hnb_t.
             pose proof (nd_iff_l _ _ _ _ _ _ (notB_true_iff_nd Gu Db _ HDb (has_type_eq_tm TyW2 Gu _ _ eq_refl Hu'3 Hw'3)) Hnb_t) as Heq_f.
             assert (Hu'_eq_w'_b : muIPV_nd Gu Db (FmEq TyW2 (TmVar 0) (TmVar 3)))
               by (apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_False; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu3 | apply has_type_True; auto] | exact Hu'_eq_w']]).
             pose proof (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 Gu Db _ _ eq_refl HDb Hu'3 Hw'3) Hu'_eq_w'_b) as Heq_t.
             eapply ND_ImpE; [apply false_neq_true_nd; [exact Hcu | exact HDb] | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Heq_f | exact Heq_t]].
          -- (* bu = tt, bw = tt *)
             set (Db := FmEq TyTwo (TmVar 4) TmTrue :: Da); assert (HDb : Forall (wf_fm Gu) Db) by (constructor; [apply WF_Eq; [exact Hbw3 | apply has_type_True; auto] | exact HDa]).
             apply ipv_cons_cong_nd.
             ++ eapply ipv_eq_trans; [apply ND_Hyp; [exact Hcu | exact HDb | right; left; reflexivity] | apply ipv_eq_sym, ND_Hyp; [exact Hcu | exact HDb | left; reflexivity]].
             ++ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_True; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu3 | apply has_type_True; auto] | exact Hu'_eq_w']]. }
  rewrite (Hsub0 w0) in Hall.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2
                u0 u0 _ Hu0 Hu0 Hall (sub_refl_nd TyW2 G Delta u0 eq_refl HDel Hu0)) as Hres.
  unfold fm_subst0 in Hres; cbn [fm_subst] in Hres; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift, ?tm_subst_True in Hres; cbn [tm_subst scons] in Hres.
  exact (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hres Hle_uw) Hle_wu).
Qed.

(** Helper for totality step: given [u' \le_{\mathsf{W}_2} w' = \mathsf{tt}], for ANY bits [b_u, b_w : \mathsf{2}],
    [(b_u :: u') \le_{\mathsf{W}_2} (b_w :: w') = \mathsf{tt} \;\lor\; (b_w :: w') \le_{\mathsf{W}_2} (b_u :: u') = \mathsf{tt}]. *)
Lemma dyadic_le_cons_total_step_nd : forall G Delta bu u' bw w',
  Forall (wf_fm G) Delta ->
  has_type G bu TyTwo -> has_type G u' TyW2 ->
  has_type G bw TyTwo -> has_type G w' TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe u' w') TmTrue) ->
  muIPV_nd G Delta
    (FmOr (FmEq TyTwo (TmDyadicLe (TmCons TyTwo bu u') (TmCons TyTwo bw w')) TmTrue)
          (FmEq TyTwo (TmDyadicLe (TmCons TyTwo bw w') (TmCons TyTwo bu u')) TmTrue)).
Proof.
  intros G Delta bu u' bw w' HDel Hbu Hu' Hbw Hw' Hle.
  pose proof (has_type_wf_ctx _ _ _ Hbu) as Hctx.
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  set (chi := FmOr (FmEq TyTwo (TmDyadicLe (TmCons TyTwo bu u') (TmCons TyTwo bw w')) TmTrue)
                   (FmEq TyTwo (TmDyadicLe (TmCons TyTwo bw w') (TmCons TyTwo bu u')) TmTrue)).
  assert (Hwchi : wf_fm G chi)
    by (unfold chi; apply WF_Or; apply WF_Eq; try exact Htt; apply has_type_DyadicLe; apply has_type_Cons; auto).
  assert (Hw1 : wf_fm G (FmEq TyTwo (TmDyadicLe (TmCons TyTwo bu u') (TmCons TyTwo bw w')) TmTrue))
    by (apply WF_Eq; [apply has_type_DyadicLe; apply has_type_Cons; auto | exact Htt]).
  assert (Hw2 : wf_fm G (FmEq TyTwo (TmDyadicLe (TmCons TyTwo bw w') (TmCons TyTwo bu u')) TmTrue))
    by (apply WF_Eq; [apply has_type_DyadicLe; apply has_type_Cons; auto | exact Htt]).
  assert (Hf_u1 : has_type (TyTwo :: G) (TmDyadicLe (TmCons TyTwo (TmVar 0) (tm_shift u')) (TmCons TyTwo (tm_shift bw) (tm_shift w'))) TyTwo)
    by (apply has_type_DyadicLe; [apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | apply has_type_Cons; apply has_type_weaken; auto]).
  assert (Hf_u2 : has_type (TyTwo :: G) (TmDyadicLe (TmCons TyTwo (tm_shift bw) (tm_shift w')) (TmCons TyTwo (TmVar 0) (tm_shift u'))) TyTwo)
    by (apply has_type_DyadicLe; [apply has_type_Cons; apply has_type_weaken; auto | apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
  apply (bool_eq_true_or_false_nd G Delta bu chi HDel Hbu Hwchi).
  - (* bu = ff: (ff :: u') <= (bw :: w') = (u' <= w') = tt! *)
    set (D1 := FmEq TyTwo bu TmFalse :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf_u1 (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as C1;
      unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, !tm_subst_scons_shift in C1; cbn [tm_subst scons] in C1.
    assert (Hf_w1 : has_type (TyTwo :: G) (TmDyadicLe (TmCons TyTwo TmFalse (tm_shift u')) (TmCons TyTwo (TmVar 0) (tm_shift w'))) TyTwo)
      by (apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply has_type_weaken; auto] | apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
    apply (bool_eq_true_or_false_nd G D1 bw chi HD1 Hbw Hwchi).
    + set (D2 := FmEq TyTwo bw TmFalse :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; auto | exact HD1]).
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf_w1 (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as C2;
        unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, ?tm_subst_False, !tm_subst_scons_shift in C2; cbn [tm_subst scons] in C2.
      apply ND_OrI1; [exact Hw2 |].
      eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | exact C1] |].
      eapply ipv_eq_trans; [exact C2 | eapply ipv_eq_trans; [exact (proj1 (dyadic_le_cons_eqs_nd G D2 u' w' HD2 Hu' Hw')) |]].
      apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | exact Hle]].
    + set (D2 := FmEq TyTwo bw TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; auto | exact HD1]).
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf_w1 (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as C2;
        unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, ?tm_subst_False, !tm_subst_scons_shift in C2; cbn [tm_subst scons] in C2.
      apply ND_OrI1; [exact Hw2 |].
      eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | exact C1] |].
      eapply ipv_eq_trans; [exact C2 | eapply ipv_eq_trans; [exact (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd G D2 u' w' HD2 Hu' Hw')))) |]].
      apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | exact Hle]].
  - (* bu = tt *)
    set (D1 := FmEq TyTwo bu TmTrue :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf_u1 (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as C1;
      unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, !tm_subst_scons_shift in C1; cbn [tm_subst scons] in C1.
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf_u2 (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as C1_rev;
      unfold tm_subst0 in C1_rev; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, !tm_subst_scons_shift in C1_rev; cbn [tm_subst scons] in C1_rev.
    assert (Hf_w1 : has_type (TyTwo :: G) (TmDyadicLe (TmCons TyTwo TmTrue (tm_shift u')) (TmCons TyTwo (TmVar 0) (tm_shift w'))) TyTwo)
      by (apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | apply has_type_weaken; auto] | apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
    assert (Hf_w2 : has_type (TyTwo :: G) (TmDyadicLe (TmCons TyTwo (TmVar 0) (tm_shift w')) (TmCons TyTwo TmTrue (tm_shift u'))) TyTwo)
      by (apply has_type_DyadicLe; [apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | apply has_type_weaken; auto]]).
    apply (bool_eq_true_or_false_nd G D1 bw chi HD1 Hbw Hwchi).
    + (* bu = tt, bw = ff: split on eq_tm TyW2 u' w'! *)
      set (D2 := FmEq TyTwo bw TmFalse :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; auto | exact HD1]).
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf_w1 (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as C2;
        unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, ?tm_subst_True, !tm_subst_scons_shift in C2; cbn [tm_subst scons] in C2.
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf_w2 (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as C2_rev;
        unfold tm_subst0 in C2_rev; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, ?tm_subst_True, !tm_subst_scons_shift in C2_rev; cbn [tm_subst scons] in C2_rev.
      apply (bool_eq_true_or_false_nd G D2 (eq_tm TyW2 u' w') chi HD2 (has_type_eq_tm TyW2 G _ _ eq_refl Hu' Hw') Hwchi).
      * (* eq_tm u' w' = ff -> (tt :: u') <= (ff :: w') = AndB tt tt = tt! *)
        set (D3 := FmEq TyTwo (eq_tm TyW2 u' w') TmFalse :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | exact Hff] | exact HD2]).
        apply ND_OrI1; [exact Hw2 |].
        assert (Hweq : wf_fm G (FmEq TyTwo (eq_tm TyW2 u' w') TmFalse)) by (apply WF_Eq; [apply has_type_eq_tm; auto | exact Hff]).
        eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hweq | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | exact C1]] |].
        eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hweq | exact C2] |].
        eapply ipv_eq_trans; [exact (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd G D3 u' w' HD3 Hu' Hw')))) |].
        eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G D3 _ _ HD3 (has_type_DyadicLe _ _ _ Hu' Hw') (has_type_NotB _ _ (has_type_eq_tm TyW2 G _ _ eq_refl Hu' Hw')))).
        apply ND_AndI.
        -- apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hweq | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | exact Hle]]].
        -- eapply (nd_iff_r _ _ _ _ _ _ (notB_true_iff_nd G D3 _ HD3 (has_type_eq_tm TyW2 G _ _ eq_refl Hu' Hw'))).
           apply ND_Hyp; [exact Hctx | exact HD3 | left; reflexivity].
      * (* eq_tm u' w' = tt -> u' = w', so (ff :: w') <= (tt :: u') = (w' <= u') = (w' <= w') = tt! *)
        set (D3 := FmEq TyTwo (eq_tm TyW2 u' w') TmTrue :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | exact Htt] | exact HD2]).
        apply ND_OrI2; [exact Hw1 |].
        assert (Hweq : wf_fm G (FmEq TyTwo (eq_tm TyW2 u' w') TmTrue)) by (apply WF_Eq; [apply has_type_eq_tm; auto | exact Htt]).
        eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hweq | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | exact C1_rev]] |].
        eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hweq | exact C2_rev] |].
        eapply ipv_eq_trans; [exact (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd G D3 w' u' HD3 Hw' Hu')))) |].
        pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D3 u' w' eq_refl HD3 Hu' Hw') (ND_Hyp _ _ G D3 _ Hctx HD3 (or_introl eq_refl))) as Hu'_eq_w'.
        assert (Hf_d : has_type (TyW2 :: G) (TmDyadicLe (tm_shift w') (TmVar 0)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
        pose proof (ipv_eq_cong G D3 _ _ _ _ _ Hf_d Hu'_eq_w') as Hcd;
          unfold tm_subst0 in Hcd; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hcd; cbn [tm_subst scons] in Hcd.
        eapply ipv_eq_trans; [exact Hcd | apply dyadic_le_refl_eq_nd; auto].
    + (* bu = tt, bw = tt *)
      set (D2 := FmEq TyTwo bw TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; auto | exact HD1]).
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf_w1 (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as C2;
        unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, !tm_subst_Cons, ?tm_subst_True, !tm_subst_scons_shift in C2; cbn [tm_subst scons] in C2.
      apply ND_OrI1; [exact Hw2 |].
      eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | exact C1] |].
      eapply ipv_eq_trans; [exact C2 | eapply ipv_eq_trans; [exact (proj1 (proj2 (dyadic_le_cons_eqs_nd G D2 u' w' HD2 Hu' Hw'))) |]].
      apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | exact Hle]].
Qed.

(** Constructive Totality of [\mathsf{TmDyadicLe}] in [\mu\mathsf{IPV}]:
    [u \le_{\mathsf{W}_2} w = \mathsf{tt} \;\lor\; w \le_{\mathsf{W}_2} u = \mathsf{tt}]. *)
Lemma dyadic_le_total_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmOr (FmEq TyTwo (TmDyadicLe u w) TmTrue)
          (FmEq TyTwo (TmDyadicLe w u) TmTrue)).
Proof.
  intros G Delta u0 w0 HDel Hu0 Hw0.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  set (phi := FmBForallSub TyW2 TyW2 (tm_shift u0)
                (FmOr (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 1)) TmTrue)
                      (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi; eapply wf_fm_BForallSub; [reflexivity | apply has_type_weaken; auto |].
    set (G2 := TyW2 :: TyW2 :: G); assert (Hc2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
    apply WF_Or; apply WF_Eq; try (apply has_type_True; exact Hc2); apply has_type_DyadicLe; (apply T_Var; [exact Hc2 | reflexivity]). }
  assert (HD0 : is_Delta0 phi) by (unfold phi; apply D0_BForallSub, D0_Or; apply D0_Eq).
  assert (Hsub0 : forall w, fm_subst0 w phi =
    FmBForallSub TyW2 TyW2 u0
      (FmOr (FmEq TyTwo (TmDyadicLe (TmVar 0) (tm_shift w)) TmTrue)
            (FmEq TyTwo (TmDyadicLe (tm_shift w) (TmVar 0)) TmTrue))).
  { intro w; unfold phi, fm_subst0; rewrite fm_subst_BForallSub; cbn [fm_subst];
      rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift, ?tm_subst_True; cbn [tm_subst scons]; reflexivity. }
  assert (Hall : muIPV_nd G Delta (fm_subst0 w0 phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo w0 phi eq_refl HDel Hw0 Hwphi HD0).
    - (* Base w = [] *)
      rewrite (Hsub0 (TmNil TyTwo)).
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hu0 | exact HDel |].
      set (G1 := TyW2 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
      change (tm_shift (TmNil TyTwo)) with (TmNil TyTwo).
      apply ND_OrI2;
        [ apply WF_Eq; [apply has_type_DyadicLe; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_Nil; auto] | apply has_type_True; auto]
        | apply dyadic_le_nil_l_eq_nd; [exact HD1 | apply T_Var; [exact Hc1 | reflexivity]] ].
    - (* Step w = bw :: w' *)
      set (Gw := TyW2 :: TyTwo :: G); assert (Hcw : wf_ctx Gw = true) by (repeat (apply wf_ctx_cons; auto)).
      set (Dw := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HDw : Forall (wf_fm Gw) Dw).
      { constructor; [apply (wf_fm_ren (TyW2 :: G) Gw (up_ren S) phi Hwphi Hcw); intros [|k] ty Hk; exact Hk | repeat (apply Forall_map_fm_shift; auto)]. }
      set (u0_w := tm_shift (tm_shift u0)).
      assert (Hu0_w : has_type Gw u0_w TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (HIH : muIPV_nd Gw Dw
                      (FmBForallSub TyW2 TyW2 u0_w
                        (FmOr (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 1)) TmTrue)
                              (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue)))).
      { assert (H0 : muIPV_nd Gw Dw (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hcw | exact HDw | left; reflexivity]).
        unfold phi in H0; rewrite fm_ren_BForallSub in H0; cbn [fm_ren] in H0; rewrite !tm_ren_DyadicLe, ?tm_ren_True_local in H0; cbn [tm_ren up_ren] in H0;
          unfold u0_w, tm_shift in H0 |- *; rewrite !tm_ren_comp in H0 |- *;
          replace (fun x => up_ren S (S x)) with (fun x => S (S x)) in H0 by reflexivity; exact H0. }
      assert (Hg : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
        FmBForallSub TyW2 TyW2 u0_w
          (FmOr (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1))) TmTrue)
                (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmVar 0)) TmTrue))).
      { unfold phi, u0_w; rewrite fm_subst_BForallSub; cbn [fm_subst]; rewrite !tm_subst_DyadicLe, ?tm_subst_True; cbn [tm_subst scons]; rewrite ?tm_subst_Cons, ?tm_ren_Cons; cbn [tm_subst tm_ren]; f_equal.
        unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp, !tm_ren_as_subst; reflexivity. }
      rewrite Hg.
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hu0_w | exact HDw |].
      set (G1 := TyW2 :: Gw); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0_w) :: map fm_shift Dw).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
      assert (Hu : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      set (w_c := TmCons TyTwo (TmVar 2) (TmVar 1)).
      assert (Hw_c : has_type G1 w_c TyW2) by (apply has_type_Cons; apply T_Var; [exact Hc1 | reflexivity | exact Hc1 | reflexivity]).
      apply (ipv_list_exhaust_nd G1 D1 TyTwo (TmVar 0) _ eq_refl HD1 Hu
               (WF_Or _ _ _ (WF_Eq _ _ _ _ (has_type_DyadicLe _ _ _ Hu Hw_c) (has_type_True G1 Hc1))
                            (WF_Eq _ _ _ _ (has_type_DyadicLe _ _ _ Hw_c Hu) (has_type_True G1 Hc1)))).
      + (* u = [] *)
        set (D2 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D1); assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [exact Hu | apply has_type_Nil; auto] | exact HD1]).
        apply ND_OrI1; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] |].
        assert (Hf_l : has_type (TyW2 :: G1) (TmDyadicLe (TmVar 0) (tm_shift w_c)) TyTwo)
          by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_l (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as Hc;
          unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
        eapply ipv_eq_trans; [exact Hc | apply dyadic_le_nil_l_eq_nd; auto].
      + (* u = bu :: u' *)
        set (Gu := TyW2 :: TyTwo :: G1); assert (Hcu : wf_ctx Gu = true) by (repeat (apply wf_ctx_cons; auto)).
        set (Du := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D1)).
        assert (HDu : Forall (wf_fm Gu) Du).
        { constructor; [apply WF_Eq; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hcu | reflexivity | exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] | repeat (apply Forall_map_fm_shift; auto)]. }
        unfold fm_shift, w_c; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_DyadicLe, ?tm_ren_Cons, ?tm_ren_True_local).
        assert (Hbw3 : has_type Gu (TmVar 4) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hw'3 : has_type Gu (TmVar 3) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hbu3 : has_type Gu (TmVar 1) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hu'3 : has_type Gu (TmVar 0) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hu'_sub : muIPV_nd Gu Du (FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift (tm_shift u0_w))))).
        { eapply ipv_sub_trans;
            [ apply ND_Hyp; [exact Hcu | exact HDu | right; right; left; reflexivity]
            | apply ND_Hyp; [exact Hcu | exact HDu | right; right; right; left; reflexivity] ]. }
        assert (HIH_u : muIPV_nd Gu Du
                          (FmBForallSub TyW2 TyW2 (tm_shift (tm_shift (tm_shift u0_w)))
                            (FmOr (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 4)) TmTrue)
                                  (FmEq TyTwo (TmDyadicLe (TmVar 4) (TmVar 0)) TmTrue)))).
        { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl (ND_Weak _ _ _ _ TyW2 _ eq_refl HIH))) as Hw3.
          unfold fm_shift in Hw3; rewrite !fm_ren_BForallSub in Hw3;
            repeat (cbn [fm_ren tm_ren up_ren] in Hw3; rewrite ?tm_ren_DyadicLe, ?tm_ren_True_local in Hw3).
          apply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw3 Du HDu).
          intros f Hf; right; right; right; right; exact Hf. }
        pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) Gu Du TyW2 TyW2
                      (TmVar 0) (tm_shift (tm_shift (tm_shift u0_w))) _ Hu'3
                      (has_type_weaken _ TyW2 _ _ eq_refl (has_type_weaken _ TyTwo _ _ eq_refl (has_type_weaken Gw TyW2 _ _ eq_refl Hu0_w)))
                      HIH_u Hu'_sub) as Hinst.
        unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst; rewrite !tm_subst_DyadicLe, ?tm_subst_True in Hinst; cbn [tm_subst scons] in Hinst.
        assert (Hu2_eq : muIPV_nd Gu Du (FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))))
          by (apply ND_Hyp; [exact Hcu | exact HDu | left; reflexivity]).
        assert (Hf_l : has_type (TyW2 :: Gu) (TmDyadicLe (TmVar 0) (TmCons TyTwo (TmVar 5) (TmVar 4))) TyTwo)
          by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]).
        assert (Hf_r : has_type (TyW2 :: Gu) (TmDyadicLe (TmCons TyTwo (TmVar 5) (TmVar 4)) (TmVar 0)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]) | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
        pose proof (ipv_eq_cong Gu Du _ _ _ _ _ Hf_l Hu2_eq) as Cl;
          unfold tm_subst0 in Cl; rewrite !tm_subst_DyadicLe, !tm_subst_Cons in Cl; cbn [tm_subst scons] in Cl.
        pose proof (ipv_eq_cong Gu Du _ _ _ _ _ Hf_r Hu2_eq) as Cr;
          unfold tm_subst0 in Cr; rewrite !tm_subst_DyadicLe, !tm_subst_Cons in Cr; cbn [tm_subst scons] in Cr.
        assert (Hw1 : wf_fm Gu (FmEq TyTwo (TmDyadicLe (TmVar 2) (TmCons TyTwo (TmVar 4) (TmVar 3))) TmTrue))
          by (apply WF_Eq; [apply has_type_DyadicLe; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Cons; auto] | apply has_type_True; auto]).
        assert (Hw2 : wf_fm Gu (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 4) (TmVar 3)) (TmVar 2)) TmTrue))
          by (apply WF_Eq; [apply has_type_DyadicLe; [apply has_type_Cons; auto | apply T_Var; [exact Hcu | reflexivity]] | apply has_type_True; auto]).
        assert (Hconv : forall D0,
          Forall (wf_fm Gu) D0 ->
          muIPV_nd Gu D0 (FmEq TyTwo (TmDyadicLe (TmVar 2) (TmCons TyTwo (TmVar 4) (TmVar 3))) (TmDyadicLe (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmCons TyTwo (TmVar 4) (TmVar 3)))) ->
          muIPV_nd Gu D0 (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 4) (TmVar 3)) (TmVar 2)) (TmDyadicLe (TmCons TyTwo (TmVar 4) (TmVar 3)) (TmCons TyTwo (TmVar 1) (TmVar 0)))) ->
          muIPV_nd Gu D0 (FmOr (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmCons TyTwo (TmVar 4) (TmVar 3))) TmTrue)
                               (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 4) (TmVar 3)) (TmCons TyTwo (TmVar 1) (TmVar 0))) TmTrue)) ->
          muIPV_nd Gu D0 (FmOr (FmEq TyTwo (TmDyadicLe (TmVar 2) (TmCons TyTwo (TmVar 4) (TmVar 3))) TmTrue)
                               (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 4) (TmVar 3)) (TmVar 2)) TmTrue))).
        { intros D0 HD0' E1 E2 Hor; eapply ND_OrE; [exact Hor | |].
          - apply ND_OrI1; [exact Hw2 |]; eapply ipv_eq_trans;
              [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [apply has_type_DyadicLe; apply has_type_Cons; auto | apply has_type_True; auto] | exact E1]
              | apply ND_Hyp; [exact Hcu | constructor; [apply WF_Eq; [apply has_type_DyadicLe; apply has_type_Cons; auto | apply has_type_True; auto] | exact HD0'] | left; reflexivity] ].
          - apply ND_OrI2; [exact Hw1 |]; eapply ipv_eq_trans;
              [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [apply has_type_DyadicLe; apply has_type_Cons; auto | apply has_type_True; auto] | exact E2]
              | apply ND_Hyp; [exact Hcu | constructor; [apply WF_Eq; [apply has_type_DyadicLe; apply has_type_Cons; auto | apply has_type_True; auto] | exact HD0'] | left; reflexivity] ]. }
        eapply ND_OrE; [exact Hinst | |].
        * set (Da := FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 3)) TmTrue :: Du).
          assert (HDa : Forall (wf_fm Gu) Da) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact HDu]).
          apply Hconv;
            [ exact HDa
            | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact Cl]
            | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact Cr]
            | apply dyadic_le_cons_total_step_nd; [exact HDa | exact Hbu3 | exact Hu'3 | exact Hbw3 | exact Hw'3 | apply ND_Hyp; [exact Hcu | exact HDa | left; reflexivity]] ].
        * set (Da := FmEq TyTwo (TmDyadicLe (TmVar 3) (TmVar 0)) TmTrue :: Du).
          assert (HDa : Forall (wf_fm Gu) Da) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact HDu]).
          apply Hconv;
            [ exact HDa
            | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact Cl]
            | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact Cr] |].
          pose proof (dyadic_le_cons_total_step_nd Gu Da (TmVar 4) (TmVar 3) (TmVar 1) (TmVar 0) HDa Hbw3 Hw'3 Hbu3 Hu'3 (ND_Hyp _ _ Gu Da _ Hcu HDa (or_introl eq_refl))) as Hrev.
          eapply ND_OrE; [exact Hrev | |].
          -- apply ND_OrI2; [apply WF_Eq; [apply has_type_DyadicLe; apply has_type_Cons; auto | apply has_type_True; auto] |].
             apply ND_Hyp; [exact Hcu | constructor; [apply WF_Eq; [apply has_type_DyadicLe; apply has_type_Cons; auto | apply has_type_True; auto] | exact HDa] | left; reflexivity].
          -- apply ND_OrI1; [apply WF_Eq; [apply has_type_DyadicLe; apply has_type_Cons; auto | apply has_type_True; auto] |].
             apply ND_Hyp; [exact Hcu | constructor; [apply WF_Eq; [apply has_type_DyadicLe; apply has_type_Cons; auto | apply has_type_True; auto] | exact HDa] | left; reflexivity]. }
  rewrite (Hsub0 w0) in Hall.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2
                u0 u0 _ Hu0 Hu0 Hall (sub_refl_nd TyW2 G Delta u0 eq_refl HDel Hu0)) as Hres.
  unfold fm_subst0 in Hres; cbn [fm_subst] in Hres; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift, ?tm_subst_True in Hres; cbn [tm_subst scons] in Hres; exact Hres.
Qed.

Lemma dyadic_le_false_imp_rev_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe u w) TmFalse) ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe w u) TmTrue).
Proof.
  intros G Delta u w HDel Hu Hw Hff.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  eapply ND_OrE; [apply dyadic_le_total_nd; [exact HDel | exact Hu | exact Hw] | |].
  - set (D1 := FmEq TyTwo (TmDyadicLe u w) TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact HDel]).
    apply ND_BotE; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] |].
    eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD1] |].
    eapply ipv_eq_trans;
      [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact Hff]
      | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] ].
  - set (D1 := FmEq TyTwo (TmDyadicLe w u) TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact HDel]).
    apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity].
Qed.

(** Transitivity of [\mathsf{TmDyadicLe}] in [\mu\mathsf{IPV}]:
    [u \le_{\mathsf{W}_2} v \to v \le_{\mathsf{W}_2} w \to u \le_{\mathsf{W}_2} w]. *)
Lemma dyadic_le_trans_nd : forall G Delta u v w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe u v) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe v w) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe u w) TmTrue).
Proof.
  intros G Delta u0 v0 w0 HDel Hu0 Hv0 Hw0 Huv0 Hvw0.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  (* Induce on w0 with \forall u \sqsubseteq u0. \forall v \sqsubseteq v0. (u <= v -> v <= w -> u <= w). *)
  set (phi := FmBForallSub TyW2 TyW2 (tm_shift u0)
                (FmBForallSub TyW2 TyW2 (tm_shift (tm_shift v0))
                  (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue)
                    (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 2)) TmTrue)
                           (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 2)) TmTrue))))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi; eapply wf_fm_BForallSub; [reflexivity | apply has_type_weaken; auto |].
    eapply wf_fm_BForallSub; [reflexivity | repeat (apply has_type_weaken; auto) |].
    set (G3 := TyW2 :: TyW2 :: TyW2 :: G); assert (Hc3 : wf_ctx G3 = true) by (repeat (apply wf_ctx_cons; auto)).
    repeat (apply WF_Imp; [apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; [exact Hc3 | reflexivity]) | apply has_type_True; exact Hc3] |]);
      apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; [exact Hc3 | reflexivity]) | apply has_type_True; exact Hc3]. }
  assert (HD0 : is_Delta0 phi) by (unfold phi; do 2 apply D0_BForallSub; repeat apply D0_Imp; apply D0_Eq).
  assert (Hsub0 : forall w, fm_subst0 w phi =
    FmBForallSub TyW2 TyW2 u0
      (FmBForallSub TyW2 TyW2 (tm_shift v0)
        (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue)
          (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (tm_shift (tm_shift w))) TmTrue)
                 (FmEq TyTwo (TmDyadicLe (TmVar 1) (tm_shift (tm_shift w))) TmTrue))))).
  { intro w; unfold phi, fm_subst0; rewrite !fm_subst_BForallSub; cbn [fm_subst];
      rewrite !tm_subst_DyadicLe, ?tm_subst_True; cbn [tm_subst up_tm scons];
      unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp; simpl; rewrite ?tm_subst_id, !tm_ren_as_subst; reflexivity. }
  assert (Hall : muIPV_nd G Delta (fm_subst0 w0 phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo w0 phi eq_refl HDel Hw0 Hwphi HD0).
    - (* Base w = [] *)
      rewrite (Hsub0 (TmNil TyTwo)).
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hu0 | exact HDel |].
      set (G1 := TyW2 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | apply has_type_weaken; auto | exact HD1 |].
      set (G2 := TyW2 :: G1); assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      set (D2 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift v0)) :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G2) D2) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc2 | reflexivity] | repeat (apply has_type_weaken; auto)] | apply Forall_map_fm_shift; auto]).
      change (tm_shift (tm_shift (TmNil TyTwo))) with (TmNil TyTwo).
      assert (Hu : has_type G2 (TmVar 1) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hv : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] |].
      set (D3 := FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue :: D2); assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact HD2]).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; [exact Hv | apply has_type_Nil; auto] | apply has_type_True; auto] |].
      set (D4 := FmEq TyTwo (TmDyadicLe (TmVar 0) (TmNil TyTwo)) TmTrue :: D3); assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; [exact Hv | apply has_type_Nil; auto] | apply has_type_True; auto] | exact HD3]).
      (* Since v <= [] and [] <= v, antisym gives v = [], so u <= v becomes u <= []! *)
      pose proof (dyadic_le_antisym_nd G2 D4 (TmVar 0) (TmNil TyTwo) HD4 Hv (has_type_Nil G2 TyTwo eq_refl Hc2)
                    (ND_Hyp _ _ G2 D4 _ Hc2 HD4 (or_introl eq_refl))
                    (dyadic_le_nil_l_eq_nd G2 D4 (TmVar 0) HD4 Hv)) as Hv_nil.
      assert (Hf : has_type (TyW2 :: G2) (TmDyadicLe (TmVar 2) (TmVar 0)) TyTwo)
        by (apply has_type_DyadicLe; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])).
      pose proof (ipv_eq_cong G2 D4 _ _ _ _ _ Hf Hv_nil) as Hc;
        unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe in Hc; cbn [tm_subst scons] in Hc.
      eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | apply ND_Hyp; [exact Hc2 | exact HD4 | right; left; reflexivity]].
    - (* Step w = bw :: w' *)
      set (Gw := TyW2 :: TyTwo :: G); assert (Hcw : wf_ctx Gw = true) by (repeat (apply wf_ctx_cons; auto)).
      set (Dw := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HDw : Forall (wf_fm Gw) Dw).
      { constructor; [apply (wf_fm_ren (TyW2 :: G) Gw (up_ren S) phi Hwphi Hcw); intros [|k] ty Hk; exact Hk | repeat (apply Forall_map_fm_shift; auto)]. }
      set (u0_w := tm_shift (tm_shift u0)); set (v0_w := tm_shift (tm_shift v0)).
      assert (Hu0_w : has_type Gw u0_w TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (Hv0_w : has_type Gw v0_w TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (HIH : muIPV_nd Gw Dw
                      (FmBForallSub TyW2 TyW2 u0_w
                        (FmBForallSub TyW2 TyW2 (tm_shift v0_w)
                          (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue)
                            (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 2)) TmTrue)
                                   (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 2)) TmTrue)))))).
      { assert (H0 : muIPV_nd Gw Dw (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hcw | exact HDw | left; reflexivity]).
        unfold phi in H0; rewrite !fm_ren_BForallSub in H0; cbn [fm_ren] in H0; rewrite !tm_ren_DyadicLe, ?tm_ren_True_local in H0; cbn [tm_ren up_ren] in H0;
          unfold u0_w, v0_w, tm_shift in H0 |- *; rewrite !tm_ren_comp in H0 |- *;
          replace (fun x => up_ren S (S x)) with (fun x => S (S x)) in H0 by reflexivity;
          replace (fun x => up_ren (up_ren S) (S (S x))) with (fun x => S (S (S x))) in H0 by reflexivity;
          exact H0. }
      assert (Hg : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
        FmBForallSub TyW2 TyW2 u0_w
          (FmBForallSub TyW2 TyW2 (tm_shift v0_w)
            (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue)
              (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmCons TyTwo (TmVar 3) (TmVar 2))) TmTrue)
                     (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmCons TyTwo (TmVar 3) (TmVar 2))) TmTrue))))).
      { unfold phi, u0_w, v0_w; rewrite !fm_subst_BForallSub; cbn [fm_subst]; rewrite !tm_subst_DyadicLe, ?tm_subst_True;
          cbn [tm_subst up_tm scons]; repeat (rewrite ?tm_subst_Cons, ?tm_ren_Cons; cbn [tm_subst tm_ren]);
          unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp; simpl; rewrite !tm_ren_as_subst; reflexivity. }
      rewrite Hg.
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hu0_w | exact HDw |].
      set (G1 := TyW2 :: Gw); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0_w) :: map fm_shift Dw).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | apply has_type_weaken; auto | exact HD1 |].
      set (G2 := TyW2 :: G1); assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      set (D2 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift v0_w)) :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G2) D2) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc2 | reflexivity] | repeat (apply has_type_weaken; auto)] | apply Forall_map_fm_shift; auto]).
      assert (Hu : has_type G2 (TmVar 1) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hv : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      set (w_c := TmCons TyTwo (TmVar 3) (TmVar 2)).
      assert (Hw_c : has_type G2 w_c TyW2) by (apply has_type_Cons; (apply T_Var; [exact Hc2 | reflexivity])).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] |].
      set (D3 := FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue :: D2); assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact HD2]).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] |].
      set (D4 := FmEq TyTwo (TmDyadicLe (TmVar 0) w_c) TmTrue :: D3); assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; auto] | exact HD3]).
      (* Case split on u (TmVar 1) *)
      apply (ipv_list_exhaust_nd G2 D4 TyTwo (TmVar 1) _ eq_refl HD4 Hu (WF_Eq _ _ _ _ (has_type_DyadicLe _ _ _ Hu Hw_c) (has_type_True G2 Hc2))).
      + (* u = []: [] <= w_c = TmTrue *)
        set (D5 := FmEq TyW2 (TmVar 1) (TmNil TyTwo) :: D4); assert (HD5 : Forall (wf_fm G2) D5) by (constructor; [apply WF_Eq; [exact Hu | apply has_type_Nil; auto] | exact HD4]).
        assert (Hf_l : has_type (TyW2 :: G2) (TmDyadicLe (TmVar 0) (tm_shift w_c)) TyTwo)
          by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
        pose proof (ipv_eq_cong G2 D5 _ _ _ _ _ Hf_l (ND_Hyp _ _ G2 D5 _ Hc2 HD5 (or_introl eq_refl))) as Hc;
          unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
        eapply ipv_eq_trans; [exact Hc | apply dyadic_le_nil_l_eq_nd; auto].
      + (* u = bu :: u' *)
        set (Gu := TyW2 :: TyTwo :: G2); assert (Hcu : wf_ctx Gu = true) by (repeat (apply wf_ctx_cons; auto)).
        set (Du := FmEq TyW2 (TmVar 3) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 3)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)
                   :: map fm_shift (map fm_shift D4)).
        assert (HDu : Forall (wf_fm Gu) Du).
        { constructor; [apply WF_Eq; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hcu | reflexivity | exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] | repeat (apply Forall_map_fm_shift; auto)]. }
        unfold fm_shift, w_c; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_DyadicLe, ?tm_ren_Cons, ?tm_ren_True_local).
        (* Now case split on v (TmVar 2 in Gu) *)
        assert (Hv_u : has_type Gu (TmVar 2) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        apply (ipv_list_exhaust_nd Gu Du TyTwo (TmVar 2) _ eq_refl HDu Hv_u
                 (WF_Eq _ _ _ _ (has_type_DyadicLe _ _ _ (T_Var Gu 3 _ Hcu eq_refl) (has_type_Cons _ _ _ _ (T_Var Gu 5 _ Hcu eq_refl) (T_Var Gu 4 _ Hcu eq_refl))) (has_type_True Gu Hcu))).
        * (* v = [] -> (bu :: u') <= [] = TmFalse, contradiction *)
          set (Dv := FmEq TyW2 (TmVar 2) (TmNil TyTwo) :: Du); assert (HDv : Forall (wf_fm Gu) Dv) by (constructor; [apply WF_Eq; [exact Hv_u | apply has_type_Nil; auto] | exact HDu]).
          apply ND_BotE; [apply WF_Eq; [apply has_type_DyadicLe; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Cons; (apply T_Var; [exact Hcu | reflexivity])] | apply has_type_True; auto] |].
          assert (Huv : muIPV_nd Gu Dv (FmEq TyTwo (TmDyadicLe (TmVar 3) (TmVar 2)) TmTrue)).
          { assert (H0 : muIPV_nd Gu Dv (fm_shift (fm_shift (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue))))
              by (apply ND_Hyp; [exact Hcu | exact HDv | right; right; right; right; right; left; reflexivity]).
            unfold fm_shift in H0; repeat (cbn [fm_ren tm_ren] in H0; rewrite ?tm_ren_DyadicLe, ?tm_ren_True_local in H0); exact H0. }
          assert (Hf1 : has_type (TyW2 :: Gu) (TmDyadicLe (TmVar 0) (TmVar 3)) TyTwo)
            by (apply has_type_DyadicLe; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])).
          pose proof (ipv_eq_cong Gu Dv _ _ _ _ _ Hf1 (ND_Hyp _ _ Gu Dv _ Hcu HDv (or_intror (or_introl eq_refl)))) as C1;
            unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons in C1; cbn [tm_subst scons] in C1.
          assert (Hf2 : has_type (TyW2 :: Gu) (TmDyadicLe (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmVar 0)) TyTwo)
            by (apply has_type_DyadicLe; [apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]) | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
          pose proof (ipv_eq_cong Gu Dv _ _ _ _ _ Hf2 (ND_Hyp _ _ Gu Dv _ Hcu HDv (or_introl eq_refl))) as C2;
            unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons in C2; cbn [tm_subst scons] in C2.
          eapply ND_ImpE; [apply false_neq_true_nd; [exact Hcu | exact HDv] |].
          eapply ipv_eq_trans; [apply ipv_eq_sym, (dyadic_le_cons_nil_eq_nd Gu Dv (TmVar 1) (TmVar 0) HDv (T_Var Gu 1 _ Hcu eq_refl) (T_Var Gu 0 _ Hcu eq_refl)) |].
          eapply ipv_eq_trans; [apply ipv_eq_sym; exact C2 | eapply ipv_eq_trans; [apply ipv_eq_sym; exact C1 | exact Huv]].
        * (* v = bv :: v' *)
          set (Gv := TyW2 :: TyTwo :: Gu); assert (Hcv : wf_ctx Gv = true) by (repeat (apply wf_ctx_cons; auto)).
          set (Dv := FmEq TyW2 (TmVar 4) (TmCons TyTwo (TmVar 1) (TmVar 0))
                     :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 4)
                     :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 4)
                     :: map fm_shift (map fm_shift Du)).
          assert (HDv : Forall (wf_fm Gv) Dv).
          { constructor; [apply WF_Eq; [apply T_Var; [exact Hcv | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hcv | reflexivity | exact Hcv | reflexivity]] |].
            constructor; [apply WF_Sub; [apply T_Var; [exact Hcv | reflexivity] | apply T_Var; [exact Hcv | reflexivity]] |].
            constructor; [apply WF_Sub; [apply T_Var; [exact Hcv | reflexivity] | apply T_Var; [exact Hcv | reflexivity]] | repeat (apply Forall_map_fm_shift; auto)]. }
          unfold fm_shift; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_DyadicLe, ?tm_ren_Cons, ?tm_ren_True_local).
          (* In Gv = [v'(0); bv(1); u'(2); bu(3); v(4); u(5); w'(6); bw(7) :: G]: *)
          assert (Hv' : has_type Gv (TmVar 0) TyW2) by (apply T_Var; [exact Hcv | reflexivity]).
          assert (Hbv : has_type Gv (TmVar 1) TyTwo) by (apply T_Var; [exact Hcv | reflexivity]).
          assert (Hu' : has_type Gv (TmVar 2) TyW2) by (apply T_Var; [exact Hcv | reflexivity]).
          assert (Hbu : has_type Gv (TmVar 3) TyTwo) by (apply T_Var; [exact Hcv | reflexivity]).
          assert (Hw' : has_type Gv (TmVar 6) TyW2) by (apply T_Var; [exact Hcv | reflexivity]).
          assert (Hbw : has_type Gv (TmVar 7) TyTwo) by (apply T_Var; [exact Hcv | reflexivity]).
          assert (Hv_eq : muIPV_nd Gv Dv (FmEq TyW2 (TmVar 4) (TmCons TyTwo (TmVar 1) (TmVar 0))))
            by (apply ND_Hyp; [exact Hcv | exact HDv | left; reflexivity]).
          assert (Hu_eq : muIPV_nd Gv Dv (FmEq TyW2 (TmVar 5) (TmCons TyTwo (TmVar 3) (TmVar 2)))).
          { assert (H0 : muIPV_nd Gv Dv (fm_shift (fm_shift (FmEq TyW2 (TmVar 3) (TmCons TyTwo (TmVar 1) (TmVar 0))))))
              by (apply ND_Hyp; [exact Hcv | exact HDv | right; right; right; left; reflexivity]).
            unfold fm_shift in H0; repeat (cbn [fm_ren tm_ren] in H0; rewrite ?tm_ren_Cons in H0); exact H0. }
          assert (Hle_uv_c : muIPV_nd Gv Dv (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 3) (TmVar 2)) (TmCons TyTwo (TmVar 1) (TmVar 0))) TmTrue)).
          { assert (H0 : muIPV_nd Gv Dv (fm_shift (fm_shift (fm_shift (fm_shift (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue))))))
              by (apply ND_Hyp; [exact Hcv | exact HDv | right; right; right; right; right; right; right; left; reflexivity]).
            unfold fm_shift in H0; repeat (cbn [fm_ren tm_ren] in H0; rewrite ?tm_ren_DyadicLe, ?tm_ren_True_local in H0).
            assert (Hf1 : has_type (TyW2 :: Gv) (TmDyadicLe (TmVar 0) (TmVar 5)) TyTwo) by (apply has_type_DyadicLe; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])).
            pose proof (ipv_eq_cong Gv Dv _ _ _ _ _ Hf1 Hu_eq) as C1; unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons in C1; cbn [tm_subst scons] in C1.
            assert (Hf2 : has_type (TyW2 :: Gv) (TmDyadicLe (TmCons TyTwo (TmVar 4) (TmVar 3)) (TmVar 0)) TyTwo) by (apply has_type_DyadicLe; [apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]) | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
            pose proof (ipv_eq_cong Gv Dv _ _ _ _ _ Hf2 Hv_eq) as C2; unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons in C2; cbn [tm_subst scons] in C2.
            eapply ipv_eq_trans; [apply ipv_eq_sym; exact C2 | eapply ipv_eq_trans; [apply ipv_eq_sym; exact C1 | exact H0]]. }
          assert (Hle_vw_c : muIPV_nd Gv Dv (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmCons TyTwo (TmVar 7) (TmVar 6))) TmTrue)).
          { assert (H0 : muIPV_nd Gv Dv (fm_shift (fm_shift (fm_shift (fm_shift (FmEq TyTwo (TmDyadicLe (TmVar 0) w_c) TmTrue))))))
              by (apply ND_Hyp; [exact Hcv | exact HDv | right; right; right; right; right; right; left; reflexivity]).
            unfold fm_shift, w_c in H0; repeat (cbn [fm_ren tm_ren] in H0; rewrite ?tm_ren_DyadicLe, ?tm_ren_Cons, ?tm_ren_True_local in H0).
            assert (Hf1 : has_type (TyW2 :: Gv) (TmDyadicLe (TmVar 0) (TmCons TyTwo (TmVar 8) (TmVar 7))) TyTwo) by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]).
            pose proof (ipv_eq_cong Gv Dv _ _ _ _ _ Hf1 Hv_eq) as C1; unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons in C1; cbn [tm_subst scons] in C1.
            eapply ipv_eq_trans; [apply ipv_eq_sym; exact C1 | exact H0]. }
          pose proof (dyadic_le_cons_imp_tails_nd Gv Dv (TmVar 3) (TmVar 2) (TmVar 1) (TmVar 0) HDv Hbu Hu' Hbv Hv' Hle_uv_c) as Htl_uv.
          pose proof (dyadic_le_cons_imp_tails_nd Gv Dv (TmVar 1) (TmVar 0) (TmVar 7) (TmVar 6) HDv Hbv Hv' Hbw Hw' Hle_vw_c) as Htl_vw.
          (* Instantiate IH at u' (TmVar 2) \sqsubseteq u0 and v' (TmVar 0) \sqsubseteq v0 *)
          set (sh6 := fun t => tm_shift (tm_shift (tm_shift (tm_shift (tm_shift (tm_shift t)))))).
          assert (Hu'_sub : muIPV_nd Gv Dv (FmSub TyW2 TyW2 (TmVar 2) (sh6 u0_w))).
          { assert (H1 : muIPV_nd Gv Dv (FmSub TyW2 TyW2 (TmVar 2) (TmVar 5)))
              by (apply ND_Hyp; [exact Hcv | exact HDv | right; right; right; right; right; left; reflexivity]).
            assert (H2 : muIPV_nd Gv Dv (FmSub TyW2 TyW2 (TmVar 5) (sh6 u0_w)))
              by (apply ND_Hyp; [exact Hcv | exact HDv | do 9 right; left; reflexivity]).
            eapply ipv_sub_trans; [exact H1 | exact H2]. }
          assert (Hv'_sub : muIPV_nd Gv Dv (FmSub TyW2 TyW2 (TmVar 0) (sh6 v0_w))).
          { assert (H1 : muIPV_nd Gv Dv (FmSub TyW2 TyW2 (TmVar 0) (TmVar 4)))
              by (apply ND_Hyp; [exact Hcv | exact HDv | right; right; left; reflexivity]).
            assert (H2 : muIPV_nd Gv Dv (FmSub TyW2 TyW2 (TmVar 4) (sh6 v0_w)))
              by (apply ND_Hyp; [exact Hcv | exact HDv | do 8 right; left; reflexivity]).
            eapply ipv_sub_trans; [exact H1 | exact H2]. }
          assert (HIH6 : muIPV_nd Gv Dv
                           (FmBForallSub TyW2 TyW2 (sh6 u0_w)
                             (FmBForallSub TyW2 TyW2 (tm_shift (sh6 v0_w))
                               (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue)
                                 (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 8)) TmTrue)
                                        (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 8)) TmTrue)))))).
          { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl
                         (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl
                           (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyW2 _ eq_refl HIH)))))) as Hw6.
            unfold fm_shift in Hw6; repeat (rewrite ?fm_ren_BForallSub in Hw6; cbn [fm_ren tm_ren up_ren] in Hw6; rewrite ?tm_ren_DyadicLe, ?tm_ren_True_local in Hw6).
            unfold sh6, tm_shift in Hw6 |- *; rewrite !tm_ren_comp in Hw6 |- *; simpl in Hw6 |- *.
            apply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw6 Dv HDv).
            intros f Hf; do 10 right; exact Hf. }
          assert (Hsh6_u : has_type Gv (sh6 u0_w) TyW2) by (unfold sh6; repeat (apply has_type_weaken; auto)).
          assert (Hsh6_v : has_type Gv (sh6 v0_w) TyW2) by (unfold sh6; repeat (apply has_type_weaken; auto)).
          pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) Gv Dv TyW2 TyW2
                        (TmVar 2) (sh6 u0_w) _ Hu' Hsh6_u HIH6 Hu'_sub) as Hinst1.
          unfold fm_subst0 in Hinst1; rewrite fm_subst_BForallSub in Hinst1; cbn [fm_subst] in Hinst1;
            rewrite !tm_subst_scons_shift, !tm_subst_DyadicLe, ?tm_subst_True in Hinst1; cbn [tm_subst up_tm scons] in Hinst1.
          pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) Gv Dv TyW2 TyW2
                        (TmVar 0) (sh6 v0_w) _ Hv' Hsh6_v Hinst1 Hv'_sub) as Hinst2.
          unfold fm_subst0 in Hinst2; cbn [fm_subst] in Hinst2; rewrite !tm_subst_DyadicLe, ?tm_subst_True in Hinst2; cbn [tm_subst scons] in Hinst2.
          pose proof (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hinst2 Htl_uv) Htl_vw) as Htl_uw.
          (* Rewrite TmVar 5 -> bu :: u' *)
          assert (Hf_g : has_type (TyW2 :: Gv) (TmDyadicLe (TmVar 0) (TmCons TyTwo (TmVar 8) (TmVar 7))) TyTwo)
            by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]).
          pose proof (ipv_eq_cong Gv Dv _ _ _ _ _ Hf_g Hu_eq) as Cg;
            unfold tm_subst0 in Cg; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons in Cg; cbn [tm_subst scons] in Cg.
          eapply ipv_eq_trans; [exact Cg |].
          (* Split on bu (TmVar 3) and bw (TmVar 7) *)
          assert (Hgoal_c : wf_fm Gv (FmEq TyTwo (TmDyadicLe (TmCons TyTwo (TmVar 3) (TmVar 2)) (TmCons TyTwo (TmVar 7) (TmVar 6))) TmTrue))
            by (apply WF_Eq; [apply has_type_DyadicLe; apply has_type_Cons; auto | apply has_type_True; auto]).
          assert (Hf_bu : has_type (TyTwo :: Gv) (TmDyadicLe (TmCons TyTwo (TmVar 0) (TmVar 3)) (TmCons TyTwo (TmVar 8) (TmVar 7))) TyTwo)
            by (apply has_type_DyadicLe; apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])).
          apply (bool_eq_true_or_false_nd Gv Dv (TmVar 3) _ HDv Hbu Hgoal_c).
          -- (* bu = ff *)
             set (Da := FmEq TyTwo (TmVar 3) TmFalse :: Dv); assert (HDa : Forall (wf_fm Gv) Da) by (constructor; [apply WF_Eq; [exact Hbu | apply has_type_False; auto] | exact HDv]).
             pose proof (ipv_eq_cong Gv Da _ _ _ _ _ Hf_bu (ND_Hyp _ _ Gv Da _ Hcv HDa (or_introl eq_refl))) as C1;
               unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons in C1; cbn [tm_subst scons] in C1.
             assert (Hf_bw : has_type (TyTwo :: Gv) (TmDyadicLe (TmCons TyTwo TmFalse (TmVar 3)) (TmCons TyTwo (TmVar 0) (TmVar 7))) TyTwo)
               by (apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]).
             apply (bool_eq_true_or_false_nd Gv Da (TmVar 7) _ HDa Hbw Hgoal_c).
             ++ set (Db := FmEq TyTwo (TmVar 7) TmFalse :: Da); assert (HDb : Forall (wf_fm Gv) Db) by (constructor; [apply WF_Eq; [exact Hbw | apply has_type_False; auto] | exact HDa]).
                pose proof (ipv_eq_cong Gv Db _ _ _ _ _ Hf_bw (ND_Hyp _ _ Gv Db _ Hcv HDb (or_introl eq_refl))) as C2;
                  unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, ?tm_subst_False in C2; cbn [tm_subst scons] in C2.
                eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw | apply has_type_False; auto] | exact C1] |].
                eapply ipv_eq_trans; [exact C2 | eapply ipv_eq_trans; [exact (proj1 (dyadic_le_cons_eqs_nd Gv Db (TmVar 2) (TmVar 6) HDb Hu' Hw')) |]].
                apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw | apply has_type_False; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu | apply has_type_False; auto] | exact Htl_uw]].
             ++ set (Db := FmEq TyTwo (TmVar 7) TmTrue :: Da); assert (HDb : Forall (wf_fm Gv) Db) by (constructor; [apply WF_Eq; [exact Hbw | apply has_type_True; auto] | exact HDa]).
                pose proof (ipv_eq_cong Gv Db _ _ _ _ _ Hf_bw (ND_Hyp _ _ Gv Db _ Hcv HDb (or_introl eq_refl))) as C2;
                  unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, ?tm_subst_False in C2; cbn [tm_subst scons] in C2.
                eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw | apply has_type_True; auto] | exact C1] |].
                eapply ipv_eq_trans; [exact C2 | eapply ipv_eq_trans; [exact (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd Gv Db (TmVar 2) (TmVar 6) HDb Hu' Hw')))) |]].
                apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw | apply has_type_True; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu | apply has_type_False; auto] | exact Htl_uw]].
          -- (* bu = tt *)
             set (Da := FmEq TyTwo (TmVar 3) TmTrue :: Dv); assert (HDa : Forall (wf_fm Gv) Da) by (constructor; [apply WF_Eq; [exact Hbu | apply has_type_True; auto] | exact HDv]).
             pose proof (ipv_eq_cong Gv Da _ _ _ _ _ Hf_bu (ND_Hyp _ _ Gv Da _ Hcv HDa (or_introl eq_refl))) as C1;
               unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons in C1; cbn [tm_subst scons] in C1.
             assert (Hf_bw : has_type (TyTwo :: Gv) (TmDyadicLe (TmCons TyTwo TmTrue (TmVar 3)) (TmCons TyTwo (TmVar 0) (TmVar 7))) TyTwo)
               by (apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]).
             apply (bool_eq_true_or_false_nd Gv Da (TmVar 7) _ HDa Hbw Hgoal_c).
             ++ (* bu = tt, bw = ff: show eq_tm TyW2 u' w' = TmFalse using antisym! *)
                set (Db := FmEq TyTwo (TmVar 7) TmFalse :: Da); assert (HDb : Forall (wf_fm Gv) Db) by (constructor; [apply WF_Eq; [exact Hbw | apply has_type_False; auto] | exact HDa]).
                pose proof (ipv_eq_cong Gv Db _ _ _ _ _ Hf_bw (ND_Hyp _ _ Gv Db _ Hcv HDb (or_introl eq_refl))) as C2;
                  unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, ?tm_subst_True in C2; cbn [tm_subst scons] in C2.
                eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw | apply has_type_False; auto] | exact C1] |].
                eapply ipv_eq_trans; [exact C2 | eapply ipv_eq_trans; [exact (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd Gv Db (TmVar 2) (TmVar 6) HDb Hu' Hw')))) |]].
                eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd Gv Db _ _ HDb (has_type_DyadicLe _ _ _ Hu' Hw') (has_type_NotB _ _ (has_type_eq_tm TyW2 Gv _ _ eq_refl Hu' Hw')))).
                apply ND_AndI.
                ** apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw | apply has_type_False; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu | apply has_type_True; auto] | exact Htl_uw]].
                ** eapply (nd_iff_r _ _ _ _ _ _ (notB_true_iff_nd Gv Db _ HDb (has_type_eq_tm TyW2 Gv _ _ eq_refl Hu' Hw'))).
                   eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd Gv Db _ HDb (has_type_eq_tm TyW2 Gv _ _ eq_refl Hu' Hw'))).
                   apply ND_ImpI; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; auto] |].
                   set (Dc := FmEq TyTwo (eq_tm TyW2 (TmVar 2) (TmVar 6)) TmTrue :: Db).
                   assert (HDc : Forall (wf_fm Gv) Dc) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; auto] | exact HDb]).
                   pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 Gv Dc _ _ eq_refl HDc Hu' Hw') (ND_Hyp _ _ Gv Dc _ Hcv HDc (or_introl eq_refl))) as Hu'_eq_w'.
                   assert (Hwk : forall chi0, muIPV_nd Gv Dv chi0 -> muIPV_nd Gv Dc chi0).
                   { intros chi0 H0; apply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H0 Dc HDc); intros f Hf; right; right; right; exact Hf. }
                   (* Since u' <= v', v' <= w', and u' = w', v' <= u' holds, so antisym gives u' = v' and v' = w'! *)
                   assert (Hf_vu : has_type (TyW2 :: Gv) (TmDyadicLe (TmVar 1) (TmVar 0)) TyTwo)
                     by (apply has_type_DyadicLe; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])).
                   pose proof (ipv_eq_cong Gv Dc _ _ _ _ _ Hf_vu Hu'_eq_w') as Cvu;
                     unfold tm_subst0 in Cvu; rewrite !tm_subst_DyadicLe in Cvu; cbn [tm_subst scons] in Cvu.
                   assert (Hv'_le_u' : muIPV_nd Gv Dc (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 2)) TmTrue))
                     by (eapply ipv_eq_trans; [exact Cvu | apply Hwk; exact Htl_vw]).
                   pose proof (dyadic_le_antisym_nd Gv Dc (TmVar 2) (TmVar 0) HDc Hu' Hv' (Hwk _ Htl_uv) Hv'_le_u') as Hu'_eq_v'.
                   assert (Hv'_eq_w' : muIPV_nd Gv Dc (FmEq TyW2 (TmVar 0) (TmVar 6)))
                     by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hu'_eq_v' | exact Hu'_eq_w']).
                   apply (bool_eq_true_or_false_nd Gv Dc (TmVar 1) FmBot HDc Hbv (WF_Bot Gv Hcv)).
                   --- (* bv = ff -> (tt :: u') <= (ff :: v') = TmFalse vs Hle_uv_c! *)
                       set (Dd := FmEq TyTwo (TmVar 1) TmFalse :: Dc); assert (HDd : Forall (wf_fm Gv) Dd) by (constructor; [apply WF_Eq; [exact Hbv | apply has_type_False; auto] | exact HDc]).
                       assert (Hf1 : has_type (TyTwo :: Gv) (TmDyadicLe (TmCons TyTwo (TmVar 0) (TmVar 3)) (TmCons TyTwo (TmVar 2) (TmVar 1))) TyTwo)
                         by (apply has_type_DyadicLe; apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])).
                       pose proof (ipv_eq_cong Gv Dd _ _ _ _ _ Hf1 (ND_Hyp _ _ Gv Dd _ Hcv HDd (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as K1;
                         unfold tm_subst0 in K1; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons in K1; cbn [tm_subst scons] in K1.
                       assert (Hf2 : has_type (TyTwo :: Gv) (TmDyadicLe (TmCons TyTwo TmTrue (TmVar 3)) (TmCons TyTwo (TmVar 0) (TmVar 1))) TyTwo)
                         by (apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]).
                       pose proof (ipv_eq_cong Gv Dd _ _ _ _ _ Hf2 (ND_Hyp _ _ Gv Dd _ Hcv HDd (or_introl eq_refl))) as K2;
                         unfold tm_subst0 in K2; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, ?tm_subst_True in K2; cbn [tm_subst scons] in K2.
                       assert (Hand_t : muIPV_nd Gv Dd (FmEq TyTwo (TmAndB (TmDyadicLe (TmVar 2) (TmVar 0)) (TmNotB (eq_tm TyW2 (TmVar 2) (TmVar 0)))) TmTrue)).
                       { eapply ipv_eq_trans; [apply ipv_eq_sym, (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd Gv Dd (TmVar 2) (TmVar 0) HDd Hu' Hv')))) |].
                         eapply ipv_eq_trans; [apply ipv_eq_sym; exact K2 | eapply ipv_eq_trans; [apply ipv_eq_sym; exact K1 |]].
                         apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbv | apply has_type_False; auto] | apply Hwk; exact Hle_uv_c]. }
                       pose proof (nd_iff_l _ _ _ _ _ _ (notB_true_iff_nd Gv Dd _ HDd (has_type_eq_tm TyW2 Gv _ _ eq_refl Hu' Hv'))
                                     (ND_AndE2 _ _ _ _ _ _ (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd Gv Dd _ _ HDd (has_type_DyadicLe _ _ _ Hu' Hv') (has_type_NotB _ _ (has_type_eq_tm TyW2 Gv _ _ eq_refl Hu' Hv'))) Hand_t))) as Heq_f.
                       pose proof (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 Gv Dd _ _ eq_refl HDd Hu' Hv')
                                     (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq _ _ _ _ Hbv (has_type_False Gv Hcv)) Hu'_eq_v')) as Heq_t.
                       eapply ND_ImpE; [apply false_neq_true_nd; [exact Hcv | exact HDd] | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Heq_f | exact Heq_t]].
                   --- (* bv = tt -> (tt :: v') <= (ff :: w') = TmFalse vs Hle_vw_c! *)
                       set (Dd := FmEq TyTwo (TmVar 1) TmTrue :: Dc); assert (HDd : Forall (wf_fm Gv) Dd) by (constructor; [apply WF_Eq; [exact Hbv | apply has_type_True; auto] | exact HDc]).
                       assert (Hf1 : has_type (TyTwo :: Gv) (TmDyadicLe (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo (TmVar 8) (TmVar 7))) TyTwo)
                         by (apply has_type_DyadicLe; apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])).
                       pose proof (ipv_eq_cong Gv Dd _ _ _ _ _ Hf1 (ND_Hyp _ _ Gv Dd _ Hcv HDd (or_introl eq_refl))) as K1;
                         unfold tm_subst0 in K1; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons in K1; cbn [tm_subst scons] in K1.
                       assert (Hf2 : has_type (TyTwo :: Gv) (TmDyadicLe (TmCons TyTwo TmTrue (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 7))) TyTwo)
                         by (apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]).
                       pose proof (ipv_eq_cong Gv Dd _ _ _ _ _ Hf2 (ND_Hyp _ _ Gv Dd _ Hcv HDd (or_intror (or_intror (or_introl eq_refl))))) as K2;
                         unfold tm_subst0 in K2; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, ?tm_subst_True in K2; cbn [tm_subst scons] in K2.
                       assert (Hand_t : muIPV_nd Gv Dd (FmEq TyTwo (TmAndB (TmDyadicLe (TmVar 0) (TmVar 6)) (TmNotB (eq_tm TyW2 (TmVar 0) (TmVar 6)))) TmTrue)).
                       { eapply ipv_eq_trans; [apply ipv_eq_sym, (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd Gv Dd (TmVar 0) (TmVar 6) HDd Hv' Hw')))) |].
                         eapply ipv_eq_trans; [apply ipv_eq_sym; exact K2 | eapply ipv_eq_trans; [apply ipv_eq_sym; exact K1 |]].
                         apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbv | apply has_type_True; auto] | apply Hwk; exact Hle_vw_c]. }
                       pose proof (nd_iff_l _ _ _ _ _ _ (notB_true_iff_nd Gv Dd _ HDd (has_type_eq_tm TyW2 Gv _ _ eq_refl Hv' Hw'))
                                     (ND_AndE2 _ _ _ _ _ _ (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd Gv Dd _ _ HDd (has_type_DyadicLe _ _ _ Hv' Hw') (has_type_NotB _ _ (has_type_eq_tm TyW2 Gv _ _ eq_refl Hv' Hw'))) Hand_t))) as Heq_f.
                       pose proof (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 Gv Dd _ _ eq_refl HDd Hv' Hw')
                                     (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq _ _ _ _ Hbv (has_type_True Gv Hcv)) Hv'_eq_w')) as Heq_t.
                       eapply ND_ImpE; [apply false_neq_true_nd; [exact Hcv | exact HDd] | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Heq_f | exact Heq_t]].
             ++ (* bu = tt, bw = tt *)
                set (Db := FmEq TyTwo (TmVar 7) TmTrue :: Da); assert (HDb : Forall (wf_fm Gv) Db) by (constructor; [apply WF_Eq; [exact Hbw | apply has_type_True; auto] | exact HDa]).
                pose proof (ipv_eq_cong Gv Db _ _ _ _ _ Hf_bw (ND_Hyp _ _ Gv Db _ Hcv HDb (or_introl eq_refl))) as C2;
                  unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, ?tm_subst_True in C2; cbn [tm_subst scons] in C2.
                eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw | apply has_type_True; auto] | exact C1] |].
                eapply ipv_eq_trans; [exact C2 | eapply ipv_eq_trans; [exact (proj1 (proj2 (dyadic_le_cons_eqs_nd Gv Db (TmVar 2) (TmVar 6) HDb Hu' Hw'))) |]].
                apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw | apply has_type_True; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu | apply has_type_True; auto] | exact Htl_uw]]. }
  rewrite (Hsub0 w0) in Hall.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2
                u0 u0 _ Hu0 Hu0 Hall (sub_refl_nd TyW2 G Delta u0 eq_refl HDel Hu0)) as Hr1.
  unfold fm_subst0 in Hr1; rewrite fm_subst_BForallSub in Hr1; cbn [fm_subst] in Hr1;
    rewrite !tm_subst_scons_shift, !tm_subst_DyadicLe, ?tm_subst_True in Hr1; cbn [tm_subst up_tm scons] in Hr1;
    unfold tm_shift in Hr1; rewrite ?tm_subst_ren, ?tm_ren_comp in Hr1; simpl in Hr1; rewrite ?tm_subst_id, ?tm_ren_as_subst in Hr1; fold (tm_shift w0) in Hr1.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2
                v0 v0 _ Hv0 Hv0 Hr1 (sub_refl_nd TyW2 G Delta v0 eq_refl HDel Hv0)) as Hr2.
  unfold fm_subst0 in Hr2; cbn [fm_subst] in Hr2; rewrite !tm_subst_DyadicLe, ?tm_subst_scons_shift, ?tm_subst_ren, ?tm_subst_comp, ?tm_subst_True in Hr2; simpl in Hr2; rewrite ?tm_subst_id in Hr2.
  exact (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hr2 Huv0) Hvw0).
Qed.

(** Helper: [\mathsf{eq\_tm}\;\mathsf{W}_2\;(b :: u') (b :: w') = \mathsf{eq\_tm}\;\mathsf{W}_2\;u'\;w']
    and [\mathsf{eq\_tm}\;\mathsf{W}_2\;(\mathsf{ff} :: u') (\mathsf{tt} :: w') = \mathsf{ff}]
    and [\mathsf{eq\_tm}\;\mathsf{W}_2\;(\mathsf{tt} :: u') (\mathsf{ff} :: w') = \mathsf{ff}]. *)
Lemma eq_tm_W2_cons_cases_nd : forall G Delta b u' w',
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G u' TyW2 ->
  has_type G w' TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (eq_tm TyW2 (TmCons TyTwo b u') (TmCons TyTwo b w')) (eq_tm TyW2 u' w')) /\
  muIPV_nd G Delta (FmEq TyTwo (eq_tm TyW2 (TmCons TyTwo TmFalse u') (TmCons TyTwo TmTrue w')) TmFalse) /\
  muIPV_nd G Delta (FmEq TyTwo (eq_tm TyW2 (TmCons TyTwo TmTrue u') (TmCons TyTwo TmFalse w')) TmFalse).
Proof.
  intros G Delta b u' w' HDel Hb Hu' Hw'; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  repeat split.
  - apply (bool_eq_true_or_false_nd G Delta (eq_tm TyW2 u' w') _ HDel
             (has_type_eq_tm TyW2 G _ _ eq_refl Hu' Hw')
             (WF_Eq _ _ _ _ (has_type_eq_tm TyW2 G _ _ eq_refl (has_type_Cons _ _ _ _ Hb Hu') (has_type_Cons _ _ _ _ Hb Hw'))
                            (has_type_eq_tm TyW2 G _ _ eq_refl Hu' Hw'))).
    + set (D1 := FmEq TyTwo (eq_tm TyW2 u' w') TmFalse :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | exact Hff] | exact HDel]).
      eapply ipv_eq_trans; [| apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
      eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G D1 _ HD1 (has_type_eq_tm TyW2 G _ _ eq_refl (has_type_Cons _ _ _ _ Hb Hu') (has_type_Cons _ _ _ _ Hb Hw')))).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | apply has_type_Cons; auto] | exact Htt] |].
      set (D2 := FmEq TyTwo (eq_tm TyW2 (TmCons TyTwo b u') (TmCons TyTwo b w')) TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | apply has_type_Cons; auto] | exact Htt] | exact HD1]).
      pose proof (proj2 (cons_inj_nd G D2 TyTwo b u' b w' eq_refl
                    (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D2 _ _ eq_refl HD2 (has_type_Cons _ _ _ _ Hb Hu') (has_type_Cons _ _ _ _ Hb Hw'))
                      (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))))) as Hue.
      pose proof (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D2 _ _ eq_refl HD2 Hu' Hw') Hue) as Heqt.
      eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD2] | eapply ipv_eq_trans; [apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] | exact Heqt]].
    + set (D1 := FmEq TyTwo (eq_tm TyW2 u' w') TmTrue :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | exact Htt] | exact HDel]).
      eapply ipv_eq_trans; [| apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
      eapply (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D1 _ _ eq_refl HD1 (has_type_Cons _ _ _ _ Hb Hu') (has_type_Cons _ _ _ _ Hb Hw'))).
      apply ipv_cons_cong_nd;
        [ apply ND_EqI; auto
        | exact (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D1 _ _ eq_refl HD1 Hu' Hw') (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) ].
  - eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G Delta _ HDel (has_type_eq_tm TyW2 G _ _ eq_refl (has_type_Cons _ _ _ _ Hff Hu') (has_type_Cons _ _ _ _ Htt Hw')))).
    apply ND_ImpI; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | apply has_type_Cons; auto] | exact Htt] |].
    set (D1 := FmEq TyTwo (eq_tm TyW2 (TmCons TyTwo TmFalse u') (TmCons TyTwo TmTrue w')) TmTrue :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | apply has_type_Cons; auto] | exact Htt] | exact HDel]).
    pose proof (proj1 (cons_inj_nd G D1 TyTwo TmFalse u' TmTrue w' eq_refl
                  (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D1 _ _ eq_refl HD1 (has_type_Cons _ _ _ _ Hff Hu') (has_type_Cons _ _ _ _ Htt Hw'))
                    (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))))) as Hft.
    eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD1] | exact Hft].
  - eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G Delta _ HDel (has_type_eq_tm TyW2 G _ _ eq_refl (has_type_Cons _ _ _ _ Htt Hu') (has_type_Cons _ _ _ _ Hff Hw')))).
    apply ND_ImpI; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | apply has_type_Cons; auto] | exact Htt] |].
    set (D1 := FmEq TyTwo (eq_tm TyW2 (TmCons TyTwo TmTrue u') (TmCons TyTwo TmFalse w')) TmTrue :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | apply has_type_Cons; auto] | exact Htt] | exact HDel]).
    pose proof (proj1 (cons_inj_nd G D1 TyTwo TmTrue u' TmFalse w' eq_refl
                  (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D1 _ _ eq_refl HD1 (has_type_Cons _ _ _ _ Htt Hu') (has_type_Cons _ _ _ _ Hff Hw'))
                    (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))))) as Htf.
    eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD1] | apply ipv_eq_sym; exact Htf].
Qed.

(** Exact Discrete Successor Identity for [\mathsf{TmDyadicLe}] in [\mu\mathsf{IPV}]:
    [\mathsf{TmDyadicLe}(\mathsf{succ}(u), w) =_{\mathsf{2}} \mathsf{AndB}(\mathsf{TmDyadicLe}(u, w), \neg_{\mathsf{2}}\mathsf{eq}_{\mathsf{W}_2}(u, w))]. *)
Lemma dyadic_succ_le_eq_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmDyadicLe (TmDyadicSucc u) w)
                (TmAndB (TmDyadicLe u w) (TmNotB (eq_tm TyW2 u w)))).
Proof.
  intros G Delta u0 w0 HDel Hu0 Hw0.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  set (phi := FmBForallSub TyW2 TyW2 (tm_shift u0)
                (FmEq TyTwo (TmDyadicLe (TmDyadicSucc (TmVar 0)) (TmVar 1))
                            (TmAndB (TmDyadicLe (TmVar 0) (TmVar 1))
                                    (TmNotB (eq_tm TyW2 (TmVar 0) (TmVar 1)))))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi; eapply wf_fm_BForallSub; [reflexivity | apply has_type_weaken; auto |].
    set (G2 := TyW2 :: TyW2 :: G); assert (Hc2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
    apply WF_Eq;
      [ apply has_type_DyadicLe; [apply has_type_DyadicSucc, T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]]
      | apply has_type_AndB;
          [ apply has_type_DyadicLe; (apply T_Var; [exact Hc2 | reflexivity])
          | apply has_type_NotB, (has_type_eq_tm TyW2); [reflexivity | apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]] ] ]. }
  assert (HD0 : is_Delta0 phi) by (unfold phi; apply D0_BForallSub, D0_Eq).
  assert (Hsub0 : forall w, fm_subst0 w phi =
    FmBForallSub TyW2 TyW2 u0
      (FmEq TyTwo (TmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift w))
                  (TmAndB (TmDyadicLe (TmVar 0) (tm_shift w))
                          (TmNotB (eq_tm TyW2 (TmVar 0) (tm_shift w)))))).
  { intro w; unfold phi, fm_subst0; rewrite fm_subst_BForallSub; cbn [fm_subst];
      rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_DyadicSucc, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), !tm_subst_scons_shift;
      cbn [tm_subst scons]; reflexivity. }
  assert (Hall : muIPV_nd G Delta (fm_subst0 w0 phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo w0 phi eq_refl HDel Hw0 Hwphi HD0).
    - (* Base w = [] *)
      rewrite (Hsub0 (TmNil TyTwo)).
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hu0 | exact HDel |].
      set (G1 := TyW2 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
      assert (Hu : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      change (tm_shift (TmNil TyTwo)) with (TmNil TyTwo).
      assert (Hgoal1 : wf_fm G1 (FmEq TyTwo (TmDyadicLe (TmDyadicSucc (TmVar 0)) (TmNil TyTwo))
                                 (TmAndB (TmDyadicLe (TmVar 0) (TmNil TyTwo))
                                         (TmNotB (eq_tm TyW2 (TmVar 0) (TmNil TyTwo)))))).
      { apply WF_Eq;
          [ apply has_type_DyadicLe; [apply has_type_DyadicSucc; exact Hu | apply has_type_Nil; auto]
          | apply has_type_AndB; [apply has_type_DyadicLe; [exact Hu | apply has_type_Nil; auto] | apply has_type_NotB, has_type_eq_tm; [reflexivity | exact Hu | apply has_type_Nil; auto]] ]. }
      apply (ipv_list_exhaust_nd G1 D1 TyTwo (TmVar 0) _ eq_refl HD1 Hu Hgoal1).
      + (* u = [] *)
        set (D2 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D1); assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [exact Hu | apply has_type_Nil; auto] | exact HD1]).
        assert (Hf_l : has_type (TyW2 :: G1) (TmDyadicLe (TmDyadicSucc (TmVar 0)) (TmNil TyTwo)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]).
        assert (Hf_r : has_type (TyW2 :: G1) (TmAndB (TmDyadicLe (TmVar 0) (TmNil TyTwo)) (TmNotB (eq_tm TyW2 (TmVar 0) (TmNil TyTwo)))) TyTwo)
          by (apply has_type_AndB; [apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]] | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_l (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as El;
          unfold tm_subst0 in El; rewrite !tm_subst_DyadicLe, !tm_subst_DyadicSucc, ?tm_subst_Nil in El; cbn [tm_subst scons] in El.
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_r (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as Er;
          unfold tm_subst0 in Er; rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), ?tm_subst_Nil in Er; cbn [tm_subst scons] in Er.
        eapply ipv_eq_trans; [exact El | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Er |]].
        (* LHS = TmDyadicLe [ff] [] = TmFalse; RHS = AndB (TmDyadicLe [] []) (NotB (eq_tm [] [])) = AndB _ ff = ff *)
        assert (Hf_d : has_type (TyW2 :: G1) (TmDyadicLe (TmVar 0) (TmNil TyTwo)) TyTwo)
          by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_d (dyadic_succ_nil_nd G1 D2 Hc1 HD2)) as Hsn;
          unfold tm_subst0 in Hsn; rewrite !tm_subst_DyadicLe, ?tm_subst_Nil in Hsn; cbn [tm_subst scons] in Hsn.
        assert (Hlhs : muIPV_nd G1 D2 (FmEq TyTwo (TmDyadicLe (TmDyadicSucc (TmNil TyTwo)) (TmNil TyTwo)) TmFalse))
          by (eapply ipv_eq_trans; [exact Hsn | apply dyadic_le_cons_nil_eq_nd; [exact HD2 | apply has_type_False; auto | apply has_type_Nil; auto]]).
        assert (Heq_nn : muIPV_nd G1 D2 (FmEq TyTwo (eq_tm TyW2 (TmNil TyTwo) (TmNil TyTwo)) TmTrue))
          by (eapply (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G1 D2 _ _ eq_refl HD2 (has_type_Nil G1 TyTwo eq_refl Hc1) (has_type_Nil G1 TyTwo eq_refl Hc1))); apply ND_EqI; [exact HD2 | apply has_type_Nil; auto]).
        assert (Hf_nb : has_type (TyTwo :: G1) (TmNotB (TmVar 0)) TyTwo) by (apply has_type_NotB, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_nb Heq_nn) as Hnb; unfold tm_subst0 in Hnb; rewrite !tm_subst_NotB in Hnb; cbn [tm_subst scons] in Hnb.
        set (d0 := TmDyadicLe (TmNil TyTwo) (TmNil TyTwo)).
        assert (Hd0 : has_type G1 d0 TyTwo) by (apply has_type_DyadicLe; apply has_type_Nil; auto).
        pose proof (andB_simps_nd G1 D2 d0 HD2 Hd0) as Hbs.
        eapply ipv_eq_trans;
          [ apply ipv_andB_cong_nd;
              [ exact Hd0 | exact Hd0
              | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Nil; auto | apply has_type_Nil; auto]
              | apply has_type_False; auto
              | apply ND_EqI; auto
              | eapply ipv_eq_trans; [exact Hnb | exact (proj2 (proj2 (proj2 (proj2 (proj2 Hbs)))))] ]
          | eapply ipv_eq_trans; [exact (proj1 (proj2 Hbs)) | apply ipv_eq_sym; exact Hlhs] ].
      + (* u = bu :: u' -> both sides equal TmFalse! *)
        set (Gu := TyW2 :: TyTwo :: G1); assert (Hcu : wf_ctx Gu = true) by (repeat (apply wf_ctx_cons; auto)).
        set (Du := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D1)).
        assert (HDu : Forall (wf_fm Gu) Du).
        { constructor; [apply WF_Eq; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hcu | reflexivity | exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] | repeat (apply Forall_map_fm_shift; auto)]. }
        unfold fm_shift; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_AndB, ?tm_ren_DyadicLe, ?tm_ren_DyadicSucc, ?tm_ren_NotB, ?(tm_ren_eq_tm TyW2 _ _ _ eq_refl), ?tm_ren_Nil).
        assert (Hbu : has_type Gu (TmVar 1) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hu' : has_type Gu (TmVar 0) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hf_l : has_type (TyW2 :: Gu) (TmDyadicLe (TmDyadicSucc (TmVar 0)) (TmNil TyTwo)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]).
        assert (Hf_r : has_type (TyW2 :: Gu) (TmAndB (TmDyadicLe (TmVar 0) (TmNil TyTwo)) (TmNotB (eq_tm TyW2 (TmVar 0) (TmNil TyTwo)))) TyTwo)
          by (apply has_type_AndB; [apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]] | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]]).
        pose proof (ipv_eq_cong Gu Du _ _ _ (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_l (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as El;
          unfold tm_subst0 in El; rewrite !tm_subst_DyadicLe, !tm_subst_DyadicSucc, ?tm_subst_Nil in El; cbn [tm_subst scons] in El.
        pose proof (ipv_eq_cong Gu Du _ _ _ (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_r (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as Er;
          unfold tm_subst0 in Er; rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), ?tm_subst_Nil in Er; cbn [tm_subst scons] in Er.
        eapply ipv_eq_trans; [exact El | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Er |]].
        (* RHS = TmFalse *)
        set (nb := TmNotB (eq_tm TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmNil TyTwo))).
        assert (Hnb : has_type Gu nb TyTwo) by (apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | apply has_type_Nil; auto]).
        assert (Hrhs : muIPV_nd Gu Du (FmEq TyTwo (TmAndB (TmDyadicLe (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmNil TyTwo)) nb) TmFalse)).
        { eapply ipv_eq_trans;
            [ apply ipv_andB_cong_nd;
                [ apply has_type_DyadicLe; [apply has_type_Cons; auto | apply has_type_Nil; auto]
                | apply has_type_False; auto | exact Hnb | exact Hnb
                | apply dyadic_le_cons_nil_eq_nd; auto | apply ND_EqI; auto ]
            | exact (proj1 (proj2 (proj2 (proj2 (andB_simps_nd Gu Du nb HDu Hnb))))) ]. }
        eapply ipv_eq_trans; [exact Hrhs | apply ipv_eq_sym].
        (* LHS = TmFalse by splitting bu = ff vs bu = tt *)
        assert (Hf_s : has_type (TyTwo :: Gu) (TmDyadicLe (TmDyadicSucc (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmNil TyTwo)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_DyadicSucc, has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]) | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]).
        assert (Hf_d : has_type (TyW2 :: Gu) (TmDyadicLe (TmVar 0) (TmNil TyTwo)) TyTwo)
          by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]).
        apply (bool_eq_true_or_false_nd Gu Du (TmVar 1) _ HDu Hbu
                 (WF_Eq _ _ _ _ (has_type_DyadicLe _ _ _ (has_type_DyadicSucc _ _ (has_type_Cons _ _ _ _ Hbu Hu')) (has_type_Nil Gu TyTwo eq_refl Hcu)) (has_type_False Gu Hcu))).
        * set (Da := FmEq TyTwo (TmVar 1) TmFalse :: Du); assert (HDa : Forall (wf_fm Gu) Da) by (constructor; [apply WF_Eq; [exact Hbu | apply has_type_False; auto] | exact HDu]).
          pose proof (ipv_eq_cong Gu Da _ _ _ _ _ Hf_s (ND_Hyp _ _ Gu Da _ Hcu HDa (or_introl eq_refl))) as C1;
            unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, !tm_subst_DyadicSucc, ?tm_subst_Cons, ?tm_subst_Nil in C1; cbn [tm_subst scons] in C1.
          pose proof (ipv_eq_cong Gu Da _ _ _ _ _ Hf_d (dyadic_succ_bit0_nd Gu Da (TmVar 0) HDa Hu')) as C2;
            unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, ?tm_subst_Nil in C2; cbn [tm_subst scons] in C2.
          eapply ipv_eq_trans; [exact C1 | eapply ipv_eq_trans; [exact C2 | apply dyadic_le_cons_nil_eq_nd; [exact HDa | apply has_type_True; auto | exact Hu']]].
        * set (Da := FmEq TyTwo (TmVar 1) TmTrue :: Du); assert (HDa : Forall (wf_fm Gu) Da) by (constructor; [apply WF_Eq; [exact Hbu | apply has_type_True; auto] | exact HDu]).
          pose proof (ipv_eq_cong Gu Da _ _ _ _ _ Hf_s (ND_Hyp _ _ Gu Da _ Hcu HDa (or_introl eq_refl))) as C1;
            unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, !tm_subst_DyadicSucc, ?tm_subst_Cons, ?tm_subst_Nil in C1; cbn [tm_subst scons] in C1.
          pose proof (ipv_eq_cong Gu Da _ _ _ _ _ Hf_d (dyadic_succ_bit1_nd Gu Da (TmVar 0) HDa Hu')) as C2;
            unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, ?tm_subst_Nil in C2; cbn [tm_subst scons] in C2.
          eapply ipv_eq_trans; [exact C1 | eapply ipv_eq_trans; [exact C2 | apply dyadic_le_cons_nil_eq_nd; [exact HDa | apply has_type_False; auto | apply has_type_DyadicSucc; exact Hu']]].
    - (* Step w = bw :: w' *)
      set (Gw := TyW2 :: TyTwo :: G); assert (Hcw : wf_ctx Gw = true) by (repeat (apply wf_ctx_cons; auto)).
      set (Dw := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HDw : Forall (wf_fm Gw) Dw).
      { constructor; [apply (wf_fm_ren (TyW2 :: G) Gw (up_ren S) phi Hwphi Hcw); intros [|k] ty Hk; exact Hk | repeat (apply Forall_map_fm_shift; auto)]. }
      set (u0_w := tm_shift (tm_shift u0)).
      assert (Hu0_w : has_type Gw u0_w TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (HIH : muIPV_nd Gw Dw
                      (FmBForallSub TyW2 TyW2 u0_w
                        (FmEq TyTwo (TmDyadicLe (TmDyadicSucc (TmVar 0)) (TmVar 1))
                                    (TmAndB (TmDyadicLe (TmVar 0) (TmVar 1))
                                            (TmNotB (eq_tm TyW2 (TmVar 0) (TmVar 1))))))).
      { assert (H0 : muIPV_nd Gw Dw (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hcw | exact HDw | left; reflexivity]).
        unfold phi in H0; rewrite fm_ren_BForallSub in H0; cbn [fm_ren] in H0;
          rewrite !tm_ren_AndB, !tm_ren_DyadicLe, !tm_ren_DyadicSucc, !tm_ren_NotB, !(tm_ren_eq_tm TyW2 _ _ _ eq_refl) in H0;
          cbn [tm_ren up_ren] in H0; unfold u0_w, tm_shift in H0 |- *; rewrite !tm_ren_comp in H0 |- *;
          replace (fun x => up_ren S (S x)) with (fun x => S (S x)) in H0 by reflexivity; exact H0. }
      assert (Hg : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
        FmBForallSub TyW2 TyW2 u0_w
          (FmEq TyTwo (TmDyadicLe (TmDyadicSucc (TmVar 0)) (TmCons TyTwo (TmVar 2) (TmVar 1)))
                      (TmAndB (TmDyadicLe (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1)))
                              (TmNotB (eq_tm TyW2 (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1))))))).
      { unfold phi, u0_w; rewrite fm_subst_BForallSub; cbn [fm_subst];
          rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_DyadicSucc, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl);
          cbn [tm_subst scons]; rewrite ?tm_subst_Cons, ?tm_ren_Cons; cbn [tm_subst tm_ren]; f_equal.
        unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp, !tm_ren_as_subst; reflexivity. }
      rewrite Hg.
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hu0_w | exact HDw |].
      set (G1 := TyW2 :: Gw); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0_w) :: map fm_shift Dw).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
      assert (Hu : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      assert (Hbw1 : has_type G1 (TmVar 2) TyTwo) by (apply T_Var; [exact Hc1 | reflexivity]).
      assert (Hw'1 : has_type G1 (TmVar 1) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      set (w_c := TmCons TyTwo (TmVar 2) (TmVar 1)).
      assert (Hw_c : has_type G1 w_c TyW2) by (apply has_type_Cons; auto).
      assert (Hgoal1 : wf_fm G1 (FmEq TyTwo (TmDyadicLe (TmDyadicSucc (TmVar 0)) w_c)
                                 (TmAndB (TmDyadicLe (TmVar 0) w_c)
                                         (TmNotB (eq_tm TyW2 (TmVar 0) w_c))))).
      { apply WF_Eq;
          [ apply has_type_DyadicLe; [apply has_type_DyadicSucc; exact Hu | exact Hw_c]
          | apply has_type_AndB; [apply has_type_DyadicLe; auto | apply has_type_NotB, has_type_eq_tm; [reflexivity | exact Hu | exact Hw_c]] ]. }
      apply (ipv_list_exhaust_nd G1 D1 TyTwo (TmVar 0) _ eq_refl HD1 Hu Hgoal1).
      + (* u = []: both sides equal TmTrue! *)
        set (D2 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D1); assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [exact Hu | apply has_type_Nil; auto] | exact HD1]).
        assert (Hf_l : has_type (TyW2 :: G1) (TmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift w_c)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
        assert (Hf_r : has_type (TyW2 :: G1) (TmAndB (TmDyadicLe (TmVar 0) (tm_shift w_c)) (TmNotB (eq_tm TyW2 (TmVar 0) (tm_shift w_c)))) TyTwo)
          by (apply has_type_AndB; [apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_l (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as El;
          unfold tm_subst0 in El; rewrite !tm_subst_DyadicLe, !tm_subst_DyadicSucc, !tm_subst_scons_shift in El; cbn [tm_subst scons] in El.
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_r (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as Er;
          unfold tm_subst0 in Er; rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), !tm_subst_scons_shift in Er; cbn [tm_subst scons] in Er.
        eapply ipv_eq_trans; [exact El | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Er |]].
        (* RHS = TmTrue *)
        assert (Hneq_nc : muIPV_nd G1 D2 (FmEq TyTwo (eq_tm TyW2 (TmNil TyTwo) w_c) TmFalse)).
        { eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G1 D2 _ HD2 (has_type_eq_tm TyW2 G1 _ _ eq_refl (has_type_Nil G1 TyTwo eq_refl Hc1) Hw_c))).
          apply ND_ImpI; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Nil; auto | exact Hw_c] | apply has_type_True; auto] |].
          set (D3 := FmEq TyTwo (eq_tm TyW2 (TmNil TyTwo) w_c) TmTrue :: D2); assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; [reflexivity | apply has_type_Nil; auto | exact Hw_c] | apply has_type_True; auto] | exact HD2]).
          exact (nil_neq_cons_nd G1 D3 TyTwo (TmVar 2) (TmVar 1) eq_refl
                   (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G1 D3 _ _ eq_refl HD3 (has_type_Nil G1 TyTwo eq_refl Hc1) Hw_c)
                     (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl)))). }
        assert (Hf_nb : has_type (TyTwo :: G1) (TmNotB (TmVar 0)) TyTwo) by (apply has_type_NotB, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_nb Hneq_nc) as Hnb; unfold tm_subst0 in Hnb; rewrite !tm_subst_NotB in Hnb; cbn [tm_subst scons] in Hnb.
        pose proof (andB_simps_nd G1 D2 TmTrue HD2 (has_type_True G1 Hc1)) as Hbs.
        assert (Hrhs : muIPV_nd G1 D2 (FmEq TyTwo (TmAndB (TmDyadicLe (TmNil TyTwo) w_c) (TmNotB (eq_tm TyW2 (TmNil TyTwo) w_c))) TmTrue)).
        { eapply ipv_eq_trans;
            [ apply ipv_andB_cong_nd;
                [ apply has_type_DyadicLe; [apply has_type_Nil; auto | exact Hw_c] | apply has_type_True; auto
                | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Nil; auto | exact Hw_c] | apply has_type_True; auto
                | apply dyadic_le_nil_l_eq_nd; auto
                | eapply ipv_eq_trans; [exact Hnb | exact (proj1 (proj2 (proj2 (proj2 (proj2 Hbs)))))] ]
            | exact (proj1 Hbs) ]. }
        eapply ipv_eq_trans; [exact Hrhs | apply ipv_eq_sym].
        (* LHS: succ [] = [ff], and [ff] <= (bw :: w') = ([] <= w') = TmTrue! *)
        assert (Hf_d : has_type (TyW2 :: G1) (TmDyadicLe (TmVar 0) (tm_shift w_c)) TyTwo)
          by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_d (dyadic_succ_nil_nd G1 D2 Hc1 HD2)) as Hsn;
          unfold tm_subst0 in Hsn; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hsn; cbn [tm_subst scons] in Hsn.
        eapply ipv_eq_trans; [exact Hsn |].
        assert (Hf_bw : has_type (TyTwo :: G1) (TmDyadicLe (TmCons TyTwo TmFalse (TmNil TyTwo)) (TmCons TyTwo (TmVar 0) (TmVar 2))) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]).
        apply (bool_eq_true_or_false_nd G1 D2 (TmVar 2) _ HD2 Hbw1
                 (WF_Eq _ _ _ _ (has_type_DyadicLe _ _ _ (has_type_Cons _ _ _ _ (has_type_False G1 Hc1) (has_type_Nil G1 TyTwo eq_refl Hc1)) Hw_c) (has_type_True G1 Hc1))).
        * set (D3 := FmEq TyTwo (TmVar 2) TmFalse :: D2); assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply WF_Eq; [exact Hbw1 | apply has_type_False; auto] | exact HD2]).
          pose proof (ipv_eq_cong G1 D3 _ _ _ _ _ Hf_bw (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl))) as C1;
            unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, ?tm_subst_False, ?tm_subst_Nil in C1; cbn [tm_subst scons] in C1.
          eapply ipv_eq_trans; [exact C1 | eapply ipv_eq_trans; [exact (proj1 (dyadic_le_cons_eqs_nd G1 D3 (TmNil TyTwo) (TmVar 1) HD3 (has_type_Nil G1 TyTwo eq_refl Hc1) Hw'1)) | apply dyadic_le_nil_l_eq_nd; auto]].
        * set (D3 := FmEq TyTwo (TmVar 2) TmTrue :: D2); assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply WF_Eq; [exact Hbw1 | apply has_type_True; auto] | exact HD2]).
          pose proof (ipv_eq_cong G1 D3 _ _ _ _ _ Hf_bw (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl))) as C1;
            unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, ?tm_subst_False, ?tm_subst_Nil in C1; cbn [tm_subst scons] in C1.
          eapply ipv_eq_trans; [exact C1 | eapply ipv_eq_trans; [exact (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd G1 D3 (TmNil TyTwo) (TmVar 1) HD3 (has_type_Nil G1 TyTwo eq_refl Hc1) Hw'1)))) | apply dyadic_le_nil_l_eq_nd; auto]].
      + (* u = bu :: u' *)
        set (Gu := TyW2 :: TyTwo :: G1); assert (Hcu : wf_ctx Gu = true) by (repeat (apply wf_ctx_cons; auto)).
        set (Du := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D1)).
        assert (HDu : Forall (wf_fm Gu) Du).
        { constructor; [apply WF_Eq; [apply T_Var; [exact Hcu | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hcu | reflexivity | exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] |].
          constructor; [apply WF_Sub; [apply T_Var; [exact Hcu | reflexivity] | apply T_Var; [exact Hcu | reflexivity]] | repeat (apply Forall_map_fm_shift; auto)]. }
        unfold fm_shift, w_c; repeat (cbn [fm_ren tm_ren]; rewrite ?tm_ren_AndB, ?tm_ren_DyadicLe, ?tm_ren_DyadicSucc, ?tm_ren_NotB, ?(tm_ren_eq_tm TyW2 _ _ _ eq_refl), ?tm_ren_Cons).
        set (w_c3 := TmCons TyTwo (TmVar 4) (TmVar 3)).
        assert (Hbw3 : has_type Gu (TmVar 4) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hw'3 : has_type Gu (TmVar 3) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hbu3 : has_type Gu (TmVar 1) TyTwo) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hu'3 : has_type Gu (TmVar 0) TyW2) by (apply T_Var; [exact Hcu | reflexivity]).
        assert (Hw_c3 : has_type Gu w_c3 TyW2) by (apply has_type_Cons; auto).
        assert (Hf_l : has_type (TyW2 :: Gu) (TmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift w_c3)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
        assert (Hf_r : has_type (TyW2 :: Gu) (TmAndB (TmDyadicLe (TmVar 0) (tm_shift w_c3)) (TmNotB (eq_tm TyW2 (TmVar 0) (tm_shift w_c3)))) TyTwo)
          by (apply has_type_AndB; [apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]]).
        pose proof (ipv_eq_cong Gu Du _ _ _ (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_l (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as El;
          unfold tm_subst0 in El; rewrite !tm_subst_DyadicLe, !tm_subst_DyadicSucc, !tm_subst_scons_shift in El; cbn [tm_subst scons] in El.
        pose proof (ipv_eq_cong Gu Du _ _ _ (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)) Hf_r (ND_Hyp _ _ Gu Du _ Hcu HDu (or_introl eq_refl))) as Er;
          unfold tm_subst0 in Er; rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), !tm_subst_scons_shift in Er; cbn [tm_subst scons] in Er.
        eapply ipv_eq_trans; [exact El | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Er |]].
        (* Instantiate IH at u' \sqsubseteq u0: TmDyadicLe (succ u') w' = AndB (TmDyadicLe u' w') (NotB (eq_tm u' w')) *)
        assert (Hu'_sub : muIPV_nd Gu Du (FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift (tm_shift u0_w))))).
        { eapply ipv_sub_trans;
            [ apply ND_Hyp; [exact Hcu | exact HDu | right; right; left; reflexivity]
            | apply ND_Hyp; [exact Hcu | exact HDu | right; right; right; left; reflexivity] ]. }
        assert (HIH_u : muIPV_nd Gu Du
                          (FmBForallSub TyW2 TyW2 (tm_shift (tm_shift (tm_shift u0_w)))
                            (FmEq TyTwo (TmDyadicLe (TmDyadicSucc (TmVar 0)) (TmVar 4))
                                        (TmAndB (TmDyadicLe (TmVar 0) (TmVar 4))
                                                (TmNotB (eq_tm TyW2 (TmVar 0) (TmVar 4))))))).
        { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl (ND_Weak _ _ _ _ TyW2 _ eq_refl HIH))) as Hw3.
          unfold fm_shift in Hw3; rewrite !fm_ren_BForallSub in Hw3;
            repeat (cbn [fm_ren tm_ren up_ren] in Hw3; rewrite ?tm_ren_AndB, ?tm_ren_DyadicLe, ?tm_ren_DyadicSucc, ?tm_ren_NotB, ?(tm_ren_eq_tm TyW2 _ _ _ eq_refl) in Hw3).
          apply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw3 Du HDu).
          intros f Hf; right; right; right; right; exact Hf. }
        pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) Gu Du TyW2 TyW2
                      (TmVar 0) (tm_shift (tm_shift (tm_shift u0_w))) _ Hu'3
                      (has_type_weaken _ TyW2 _ _ eq_refl (has_type_weaken _ TyTwo _ _ eq_refl (has_type_weaken Gw TyW2 _ _ eq_refl Hu0_w)))
                      HIH_u Hu'_sub) as HIH_inst.
        unfold fm_subst0 in HIH_inst; cbn [fm_subst] in HIH_inst;
          rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_DyadicSucc, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl) in HIH_inst;
          cbn [tm_subst scons] in HIH_inst.
        assert (Hff_u : has_type Gu TmFalse TyTwo) by (apply has_type_False; exact Hcu).
        assert (Htt_u : has_type Gu TmTrue TyTwo) by (apply has_type_True; exact Hcu).
        (* Now split on bu (TmVar 1) and bw (TmVar 4): 4 clean algebraic cases! *)
        set (goal_c := FmEq TyTwo
                         (TmAndB (TmDyadicLe (TmCons TyTwo (TmVar 1) (TmVar 0)) w_c3)
                                 (TmNotB (eq_tm TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) w_c3)))
                         (TmDyadicLe (TmDyadicSucc (TmCons TyTwo (TmVar 1) (TmVar 0))) w_c3)).
        assert (Hgoal_c : wf_fm Gu goal_c).
        { unfold goal_c; apply WF_Eq;
            [ apply has_type_AndB; [apply has_type_DyadicLe; [apply has_type_Cons; auto | exact Hw_c3] | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | exact Hw_c3]]
            | apply has_type_DyadicLe; [apply has_type_DyadicSucc, has_type_Cons; auto | exact Hw_c3] ]. }
        assert (Hf_bu_l : has_type (TyTwo :: Gu)
                            (TmAndB (TmDyadicLe (TmCons TyTwo (TmVar 0) (TmVar 1)) (tm_shift w_c3))
                                    (TmNotB (eq_tm TyW2 (TmCons TyTwo (TmVar 0) (TmVar 1)) (tm_shift w_c3)))) TyTwo)
          by (apply has_type_AndB; [apply has_type_DyadicLe; [apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]) | apply has_type_weaken; auto] | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]) | apply has_type_weaken; auto]]).
        assert (Hf_bu_r : has_type (TyTwo :: Gu)
                            (TmDyadicLe (TmDyadicSucc (TmCons TyTwo (TmVar 0) (TmVar 1))) (tm_shift w_c3)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_DyadicSucc, has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]) | apply has_type_weaken; auto]).
        assert (Hf_nb : has_type (TyTwo :: Gu) (TmNotB (TmVar 0)) TyTwo) by (apply has_type_NotB, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        apply (bool_eq_true_or_false_nd Gu Du (TmVar 1) goal_c HDu Hbu3 Hgoal_c).
        * (* bu = ff: succ (ff :: u') = tt :: u' *)
          set (Da := FmEq TyTwo (TmVar 1) TmFalse :: Du); assert (HDa : Forall (wf_fm Gu) Da) by (constructor; [apply WF_Eq; [exact Hbu3 | apply has_type_False; auto] | exact HDu]).
          pose proof (ipv_eq_cong Gu Da _ _ _ _ _ Hf_bu_l (ND_Hyp _ _ Gu Da _ Hcu HDa (or_introl eq_refl))) as CL1;
            unfold tm_subst0 in CL1; rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), ?tm_subst_Cons, !tm_subst_scons_shift in CL1; cbn [tm_subst scons] in CL1.
          pose proof (ipv_eq_cong Gu Da _ _ _ _ _ Hf_bu_r (ND_Hyp _ _ Gu Da _ Hcu HDa (or_introl eq_refl))) as CR1;
            unfold tm_subst0 in CR1; rewrite !tm_subst_DyadicLe, !tm_subst_DyadicSucc, ?tm_subst_Cons, !tm_subst_scons_shift in CR1; cbn [tm_subst scons] in CR1.
          assert (Hf_d : has_type (TyW2 :: Gu) (TmDyadicLe (TmVar 0) (tm_shift w_c3)) TyTwo)
            by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
          pose proof (ipv_eq_cong Gu Da _ _ _ _ _ Hf_d (dyadic_succ_bit0_nd Gu Da (TmVar 0) HDa Hu'3)) as CS0;
            unfold tm_subst0 in CS0; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in CS0; cbn [tm_subst scons] in CS0.
          assert (Hf_bw_l : has_type (TyTwo :: Gu)
                              (TmAndB (TmDyadicLe (TmCons TyTwo TmFalse (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 4)))
                                      (TmNotB (eq_tm TyW2 (TmCons TyTwo TmFalse (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 4))))) TyTwo)
            by (apply has_type_AndB; [apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])] | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]]).
          assert (Hf_bw_r : has_type (TyTwo :: Gu)
                              (TmDyadicLe (TmCons TyTwo TmTrue (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 4))) TyTwo)
            by (apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]).
          apply (bool_eq_true_or_false_nd Gu Da (TmVar 4) goal_c HDa Hbw3 Hgoal_c).
          -- (* bu = ff, bw = ff *)
             set (Db := FmEq TyTwo (TmVar 4) TmFalse :: Da); assert (HDb : Forall (wf_fm Gu) Db) by (constructor; [apply WF_Eq; [exact Hbw3 | apply has_type_False; auto] | exact HDa]).
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_bw_l (ND_Hyp _ _ Gu Db _ Hcu HDb (or_introl eq_refl))) as CL2;
               unfold tm_subst0 in CL2; rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), ?tm_subst_Cons, ?tm_subst_False in CL2; cbn [tm_subst scons] in CL2.
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_bw_r (ND_Hyp _ _ Gu Db _ Hcu HDb (or_introl eq_refl))) as CR2;
               unfold tm_subst0 in CR2; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, ?tm_subst_True in CR2; cbn [tm_subst scons] in CR2.
             pose proof (proj1 (eq_tm_W2_cons_cases_nd Gu Db TmFalse (TmVar 0) (TmVar 3) HDb (has_type_False Gu Hcu) Hu'3 Hw'3)) as Heq_ff.
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_nb Heq_ff) as Hnb_ff; unfold tm_subst0 in Hnb_ff; rewrite !tm_subst_NotB in Hnb_ff; cbn [tm_subst scons] in Hnb_ff.
             eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_False; auto] | exact CL1] |].
             eapply ipv_eq_trans; [exact CL2 |].
             eapply ipv_eq_trans.
             ++ apply ipv_andB_cong_nd;
                  [ apply has_type_DyadicLe; apply has_type_Cons; auto | apply has_type_DyadicLe; [exact Hu'3 | exact Hw'3]
                  | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | apply has_type_Cons; auto]
                  | apply has_type_NotB, (has_type_eq_tm TyW2); [reflexivity | exact Hu'3 | exact Hw'3]
                  | exact (proj1 (dyadic_le_cons_eqs_nd Gu Db (TmVar 0) (TmVar 3) HDb Hu'3 Hw'3))
                  | exact Hnb_ff ].
             ++ apply ipv_eq_sym; eapply ipv_eq_trans;
                  [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_False; auto] | eapply ipv_eq_trans; [exact CR1 | exact CS0]]
                  | eapply ipv_eq_trans; [exact CR2 | exact (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd Gu Db (TmVar 0) (TmVar 3) HDb Hu'3 Hw'3))))] ].
          -- (* bu = ff, bw = tt *)
             set (Db := FmEq TyTwo (TmVar 4) TmTrue :: Da); assert (HDb : Forall (wf_fm Gu) Db) by (constructor; [apply WF_Eq; [exact Hbw3 | apply has_type_True; auto] | exact HDa]).
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_bw_l (ND_Hyp _ _ Gu Db _ Hcu HDb (or_introl eq_refl))) as CL2;
               unfold tm_subst0 in CL2; rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), ?tm_subst_Cons, ?tm_subst_False in CL2; cbn [tm_subst scons] in CL2.
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_bw_r (ND_Hyp _ _ Gu Db _ Hcu HDb (or_introl eq_refl))) as CR2;
               unfold tm_subst0 in CR2; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, ?tm_subst_True in CR2; cbn [tm_subst scons] in CR2.
             pose proof (proj1 (proj2 (eq_tm_W2_cons_cases_nd Gu Db TmFalse (TmVar 0) (TmVar 3) HDb (has_type_False Gu Hcu) Hu'3 Hw'3))) as Heq_ft.
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_nb Heq_ft) as Hnb_ft; unfold tm_subst0 in Hnb_ft; rewrite !tm_subst_NotB in Hnb_ft; cbn [tm_subst scons] in Hnb_ft.
             pose proof (andB_simps_nd Gu Db (TmDyadicLe (TmVar 0) (TmVar 3)) HDb (has_type_DyadicLe _ _ _ Hu'3 Hw'3)) as Hbs.
             eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_True; auto] | exact CL1] |].
             eapply ipv_eq_trans; [exact CL2 |].
             eapply ipv_eq_trans.
             ++ apply ipv_andB_cong_nd;
                  [ apply has_type_DyadicLe; apply has_type_Cons; auto | apply has_type_DyadicLe; [exact Hu'3 | exact Hw'3]
                  | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | apply has_type_Cons; auto]
                  | apply has_type_True; auto
                  | exact (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd Gu Db (TmVar 0) (TmVar 3) HDb Hu'3 Hw'3))))
                  | eapply ipv_eq_trans; [exact Hnb_ft | exact (proj1 (proj2 (proj2 (proj2 (proj2 Hbs)))))] ].
             ++ eapply ipv_eq_trans; [exact (proj1 Hbs) |].
                apply ipv_eq_sym; eapply ipv_eq_trans;
                  [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_True; auto] | eapply ipv_eq_trans; [exact CR1 | exact CS0]]
                  | eapply ipv_eq_trans; [exact CR2 | exact (proj1 (proj2 (dyadic_le_cons_eqs_nd Gu Db (TmVar 0) (TmVar 3) HDb Hu'3 Hw'3)))] ].
        * (* bu = tt: succ (tt :: u') = ff :: succ u' *)
          set (Da := FmEq TyTwo (TmVar 1) TmTrue :: Du); assert (HDa : Forall (wf_fm Gu) Da) by (constructor; [apply WF_Eq; [exact Hbu3 | apply has_type_True; auto] | exact HDu]).
          pose proof (ipv_eq_cong Gu Da _ _ _ _ _ Hf_bu_l (ND_Hyp _ _ Gu Da _ Hcu HDa (or_introl eq_refl))) as CL1;
            unfold tm_subst0 in CL1; rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), ?tm_subst_Cons, !tm_subst_scons_shift in CL1; cbn [tm_subst scons] in CL1.
          pose proof (ipv_eq_cong Gu Da _ _ _ _ _ Hf_bu_r (ND_Hyp _ _ Gu Da _ Hcu HDa (or_introl eq_refl))) as CR1;
            unfold tm_subst0 in CR1; rewrite !tm_subst_DyadicLe, !tm_subst_DyadicSucc, ?tm_subst_Cons, !tm_subst_scons_shift in CR1; cbn [tm_subst scons] in CR1.
          assert (Hf_d : has_type (TyW2 :: Gu) (TmDyadicLe (TmVar 0) (tm_shift w_c3)) TyTwo)
            by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
          pose proof (ipv_eq_cong Gu Da _ _ _ _ _ Hf_d (dyadic_succ_bit1_nd Gu Da (TmVar 0) HDa Hu'3)) as CS1;
            unfold tm_subst0 in CS1; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in CS1; cbn [tm_subst scons] in CS1.
          assert (Hf_bw_l : has_type (TyTwo :: Gu)
                              (TmAndB (TmDyadicLe (TmCons TyTwo TmTrue (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 4)))
                                      (TmNotB (eq_tm TyW2 (TmCons TyTwo TmTrue (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 4))))) TyTwo)
            by (apply has_type_AndB; [apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])] | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]]).
          assert (Hf_bw_r : has_type (TyTwo :: Gu)
                              (TmDyadicLe (TmCons TyTwo TmFalse (TmDyadicSucc (TmVar 1))) (TmCons TyTwo (TmVar 0) (TmVar 4))) TyTwo)
            by (apply has_type_DyadicLe; [apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; auto | reflexivity]] | apply has_type_Cons; (apply T_Var; [apply wf_ctx_cons; auto | reflexivity])]).
          apply (bool_eq_true_or_false_nd Gu Da (TmVar 4) goal_c HDa Hbw3 Hgoal_c).
          -- (* bu = tt, bw = ff *)
             set (Db := FmEq TyTwo (TmVar 4) TmFalse :: Da); assert (HDb : Forall (wf_fm Gu) Db) by (constructor; [apply WF_Eq; [exact Hbw3 | apply has_type_False; auto] | exact HDa]).
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_bw_l (ND_Hyp _ _ Gu Db _ Hcu HDb (or_introl eq_refl))) as CL2;
               unfold tm_subst0 in CL2; rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), ?tm_subst_Cons, ?tm_subst_True in CL2; cbn [tm_subst scons] in CL2.
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_bw_r (ND_Hyp _ _ Gu Db _ Hcu HDb (or_introl eq_refl))) as CR2;
               unfold tm_subst0 in CR2; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, !tm_subst_DyadicSucc, ?tm_subst_False in CR2; cbn [tm_subst scons] in CR2.
             pose proof (proj2 (proj2 (eq_tm_W2_cons_cases_nd Gu Db TmTrue (TmVar 0) (TmVar 3) HDb (has_type_True Gu Hcu) Hu'3 Hw'3))) as Heq_tf.
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_nb Heq_tf) as Hnb_tf; unfold tm_subst0 in Hnb_tf; rewrite !tm_subst_NotB in Hnb_tf; cbn [tm_subst scons] in Hnb_tf.
             set (rhs0 := TmAndB (TmDyadicLe (TmVar 0) (TmVar 3)) (TmNotB (eq_tm TyW2 (TmVar 0) (TmVar 3)))).
             assert (Hrhs0 : has_type Gu rhs0 TyTwo)
               by (apply has_type_AndB; [apply has_type_DyadicLe; auto | apply has_type_NotB, (has_type_eq_tm TyW2); [reflexivity | exact Hu'3 | exact Hw'3]]).
             pose proof (andB_simps_nd Gu Db rhs0 HDb Hrhs0) as Hbs.
             eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_False; auto] | exact CL1] |].
             eapply ipv_eq_trans; [exact CL2 |].
             eapply ipv_eq_trans.
             ++ apply ipv_andB_cong_nd;
                  [ apply has_type_DyadicLe; apply has_type_Cons; auto | exact Hrhs0
                  | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | apply has_type_Cons; auto]
                  | apply has_type_True; auto
                  | exact (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd Gu Db (TmVar 0) (TmVar 3) HDb Hu'3 Hw'3))))
                  | eapply ipv_eq_trans; [exact Hnb_tf | exact (proj1 (proj2 (proj2 (proj2 (proj2 Hbs)))))] ].
             ++ eapply ipv_eq_trans; [exact (proj1 Hbs) |].
                apply ipv_eq_sym; eapply ipv_eq_trans;
                  [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_False; auto] | eapply ipv_eq_trans; [exact CR1 | exact CS1]] |].
                eapply ipv_eq_trans; [exact CR2 | eapply ipv_eq_trans; [exact (proj1 (dyadic_le_cons_eqs_nd Gu Db (TmDyadicSucc (TmVar 0)) (TmVar 3) HDb (has_type_DyadicSucc _ _ Hu'3) Hw'3)) |]].
                apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_False; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu3 | apply has_type_True; auto] | exact HIH_inst]].
          -- (* bu = tt, bw = tt *)
             set (Db := FmEq TyTwo (TmVar 4) TmTrue :: Da); assert (HDb : Forall (wf_fm Gu) Db) by (constructor; [apply WF_Eq; [exact Hbw3 | apply has_type_True; auto] | exact HDa]).
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_bw_l (ND_Hyp _ _ Gu Db _ Hcu HDb (or_introl eq_refl))) as CL2;
               unfold tm_subst0 in CL2; rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), ?tm_subst_Cons, ?tm_subst_True in CL2; cbn [tm_subst scons] in CL2.
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_bw_r (ND_Hyp _ _ Gu Db _ Hcu HDb (or_introl eq_refl))) as CR2;
               unfold tm_subst0 in CR2; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, !tm_subst_DyadicSucc, ?tm_subst_False in CR2; cbn [tm_subst scons] in CR2.
             pose proof (proj1 (eq_tm_W2_cons_cases_nd Gu Db TmTrue (TmVar 0) (TmVar 3) HDb (has_type_True Gu Hcu) Hu'3 Hw'3)) as Heq_tt.
             pose proof (ipv_eq_cong Gu Db _ _ _ _ _ Hf_nb Heq_tt) as Hnb_tt; unfold tm_subst0 in Hnb_tt; rewrite !tm_subst_NotB in Hnb_tt; cbn [tm_subst scons] in Hnb_tt.
             eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_True; auto] | exact CL1] |].
             eapply ipv_eq_trans; [exact CL2 |].
             eapply ipv_eq_trans.
             ++ apply ipv_andB_cong_nd;
                  [ apply has_type_DyadicLe; apply has_type_Cons; auto | apply has_type_DyadicLe; [exact Hu'3 | exact Hw'3]
                  | apply has_type_NotB, has_type_eq_tm; [reflexivity | apply has_type_Cons; auto | apply has_type_Cons; auto]
                  | apply has_type_NotB, (has_type_eq_tm TyW2); [reflexivity | exact Hu'3 | exact Hw'3]
                  | exact (proj1 (proj2 (dyadic_le_cons_eqs_nd Gu Db (TmVar 0) (TmVar 3) HDb Hu'3 Hw'3)))
                  | exact Hnb_tt ].
             ++ apply ipv_eq_sym; eapply ipv_eq_trans;
                  [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_True; auto] | eapply ipv_eq_trans; [exact CR1 | exact CS1]] |].
                eapply ipv_eq_trans; [exact CR2 | eapply ipv_eq_trans; [exact (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd Gu Db (TmDyadicSucc (TmVar 0)) (TmVar 3) HDb (has_type_DyadicSucc _ _ Hu'3) Hw'3)))) |]].
                apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbw3 | apply has_type_True; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hbu3 | apply has_type_True; auto] | exact HIH_inst]]. }
  rewrite (Hsub0 w0) in Hall.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2
                u0 u0 _ Hu0 Hu0 Hall (sub_refl_nd TyW2 G Delta u0 eq_refl HDel Hu0)) as Hres.
  unfold fm_subst0 in Hres; cbn [fm_subst] in Hres;
    rewrite !tm_subst_AndB, !tm_subst_DyadicLe, !tm_subst_DyadicSucc, !tm_subst_NotB, !(tm_subst_eq_tm TyW2 _ _ _ eq_refl), !tm_subst_scons_shift in Hres;
    cbn [tm_subst scons] in Hres; exact Hres.
Qed.

(** *** Discrete Successor Laws in [\mu\mathsf{IPV}] *)

Lemma dyadic_succ_le_iff_lt_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmDyadicLe (TmDyadicSucc u) w) TmTrue)
           (FmAnd (FmEq TyTwo (TmDyadicLe u w) TmTrue) (FmNot (FmEq TyW2 u w)))).
Proof.
  intros G Delta u w HDel Hu Hw; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  pose proof (dyadic_succ_le_eq_nd G Delta u w HDel Hu Hw) as Heq.
  apply ND_AndI.
  - apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; [apply has_type_DyadicSucc; exact Hu | exact Hw] | exact Htt] |].
    set (D1 := FmEq TyTwo (TmDyadicLe (TmDyadicSucc u) w) TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; [apply has_type_DyadicSucc; exact Hu | exact Hw] | exact Htt] | exact HDel]).
    assert (Hand_t : muIPV_nd G D1 (FmEq TyTwo (TmAndB (TmDyadicLe u w) (TmNotB (eq_tm TyW2 u w))) TmTrue)).
    { eapply ipv_eq_trans;
        [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [apply has_type_DyadicLe; [apply has_type_DyadicSucc; exact Hu | exact Hw] | exact Htt] | exact Heq]
        | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] ]. }
    pose proof (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G D1 _ _ HD1 (has_type_DyadicLe _ _ _ Hu Hw) (has_type_NotB _ _ (has_type_eq_tm TyW2 G _ _ eq_refl Hu Hw))) Hand_t) as Hpr.
    apply ND_AndI; [exact (ND_AndE1 _ _ _ _ _ _ Hpr) |].
    pose proof (nd_iff_l _ _ _ _ _ _ (notB_true_iff_nd G D1 _ HD1 (has_type_eq_tm TyW2 G _ _ eq_refl Hu Hw)) (ND_AndE2 _ _ _ _ _ _ Hpr)) as Heq_f.
    apply ND_ImpI; [apply WF_Eq; auto |].
    set (D2 := FmEq TyW2 u w :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; auto | exact HD1]).
    pose proof (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D2 u w eq_refl HD2 Hu Hw) (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Heq_t.
    eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
    eapply ipv_eq_trans; [apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | exact Heq_f] | exact Heq_t].
  - apply ND_ImpI; [apply WF_And; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] | apply WF_Imp; [apply WF_Eq; auto | apply WF_Bot; exact Hctx]] |].
    set (D1 := FmAnd (FmEq TyTwo (TmDyadicLe u w) TmTrue) (FmNot (FmEq TyW2 u w)) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_And; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] | apply WF_Imp; [apply WF_Eq; auto | apply WF_Bot; exact Hctx]] | exact HDel]).
    eapply ipv_eq_trans;
      [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_And; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] | apply WF_Imp; [apply WF_Eq; auto | apply WF_Bot; exact Hctx]] | exact Heq] |].
    eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G D1 _ _ HD1 (has_type_DyadicLe _ _ _ Hu Hw) (has_type_NotB _ _ (has_type_eq_tm TyW2 G _ _ eq_refl Hu Hw)))).
    apply ND_AndI; [exact (ND_AndE1 _ _ _ _ _ _ (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) |].
    eapply (nd_iff_r _ _ _ _ _ _ (notB_true_iff_nd G D1 _ HD1 (has_type_eq_tm TyW2 G _ _ eq_refl Hu Hw))).
    eapply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G D1 _ HD1 (has_type_eq_tm TyW2 G _ _ eq_refl Hu Hw))).
    apply ND_ImpI; [apply WF_Eq; [apply has_type_eq_tm; auto | exact Htt] |].
    set (D2 := FmEq TyTwo (eq_tm TyW2 u w) TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | exact Htt] | exact HD1]).
    pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D2 u w eq_refl HD2 Hu Hw) (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Huw.
    eapply ND_ImpE;
      [ exact (ND_AndE2 _ _ _ _ _ _ (ND_Hyp _ _ G D2 _ Hctx HD2 (or_intror (or_introl eq_refl))))
      | exact Huw ].
Qed.

Lemma dyadic_le_self_succ_nd : forall G Delta u,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe u (TmDyadicSucc u)) TmTrue).
Proof.
  intros G Delta u HDel Hu.
  exact (ND_AndE1 _ _ _ _ _ _
           (nd_iff_l _ _ _ _ _ _ (dyadic_succ_le_iff_lt_nd G Delta u (TmDyadicSucc u) HDel Hu (has_type_DyadicSucc _ _ Hu))
             (dyadic_le_refl_eq_nd G Delta (TmDyadicSucc u) HDel (has_type_DyadicSucc _ _ Hu)))).
Qed.

Lemma dyadic_neq_self_succ_nd : forall G Delta u,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmNot (FmEq TyW2 u (TmDyadicSucc u))).
Proof.
  intros G Delta u HDel Hu.
  exact (ND_AndE2 _ _ _ _ _ _
           (nd_iff_l _ _ _ _ _ _ (dyadic_succ_le_iff_lt_nd G Delta u (TmDyadicSucc u) HDel Hu (has_type_DyadicSucc _ _ Hu))
             (dyadic_le_refl_eq_nd G Delta (TmDyadicSucc u) HDel (has_type_DyadicSucc _ _ Hu)))).
Qed.

Lemma dyadic_le_succ_r_iff_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmDyadicLe u (TmDyadicSucc w)) TmTrue)
           (FmOr (FmEq TyTwo (TmDyadicLe u w) TmTrue) (FmEq TyW2 u (TmDyadicSucc w)))).
Proof.
  intros G Delta u w HDel Hu Hw; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hsw : has_type G (TmDyadicSucc w) TyW2) by (apply has_type_DyadicSucc; exact Hw).
  set (lhs := FmEq TyTwo (TmDyadicLe u (TmDyadicSucc w)) TmTrue).
  set (rhs := FmOr (FmEq TyTwo (TmDyadicLe u w) TmTrue) (FmEq TyW2 u (TmDyadicSucc w))).
  assert (Hwl : wf_fm G lhs) by (apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt]).
  assert (Hwr : wf_fm G rhs) by (apply WF_Or; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] | apply WF_Eq; auto]).
  apply ND_AndI.
  - apply ND_ImpI; [exact Hwl |].
    set (D1 := lhs :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    apply (bool_eq_true_or_false_nd G D1 (TmDyadicLe u w) rhs HD1 (has_type_DyadicLe _ _ _ Hu Hw) Hwr).
    + (* TmDyadicLe u w = TmFalse -> w <= u and w <> u -> succ w <= u -> u = succ w! *)
      set (D2 := FmEq TyTwo (TmDyadicLe u w) TmFalse :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_False; auto] | exact HD1]).
      apply ND_OrI2; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] |].
      pose proof (dyadic_le_false_imp_rev_nd G D2 u w HD2 Hu Hw (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Hwu.
      assert (Hw_neq_u : muIPV_nd G D2 (FmNot (FmEq TyW2 w u))).
      { apply ND_ImpI; [apply WF_Eq; auto |].
        set (D3 := FmEq TyW2 w u :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; [apply WF_Eq; auto | exact HD2]).
        assert (Hf : has_type (TyW2 :: G) (TmDyadicLe (tm_shift u) (TmVar 0)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
        pose proof (ipv_eq_cong G D3 _ _ _ _ _ Hf (ND_Hyp _ _ G D3 _ Hctx HD3 (or_introl eq_refl))) as Hc;
          unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
        eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD3] |].
        eapply ipv_eq_trans; [apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD3 | right; left; reflexivity] |].
        eapply ipv_eq_trans; [exact Hc | apply dyadic_le_refl_eq_nd; auto]. }
      pose proof (nd_iff_r _ _ _ _ _ _ (dyadic_succ_le_iff_lt_nd G D2 w u HD2 Hw Hu) (ND_AndI _ _ _ _ _ _ Hwu Hw_neq_u)) as Hsw_u.
      exact (dyadic_le_antisym_nd G D2 u (TmDyadicSucc w) HD2 Hu Hsw
               (ND_Hyp _ _ G D2 _ Hctx HD2 (or_intror (or_introl eq_refl))) Hsw_u).
    + set (D2 := FmEq TyTwo (TmDyadicLe u w) TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] | exact HD1]).
      apply ND_OrI1; [apply WF_Eq; auto | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]].
  - apply ND_ImpI; [exact Hwr |].
    set (D1 := rhs :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
    + set (D2 := FmEq TyTwo (TmDyadicLe u w) TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] | exact HD1]).
      exact (dyadic_le_trans_nd G D2 u w (TmDyadicSucc w) HD2 Hu Hw Hsw
               (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))
               (dyadic_le_self_succ_nd G D2 w HD2 Hw)).
    + set (D2 := FmEq TyW2 u (TmDyadicSucc w) :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; auto | exact HD1]).
      assert (Hf : has_type (TyW2 :: G) (TmDyadicLe (TmVar 0) (tm_shift (TmDyadicSucc w))) TyTwo)
        by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Hc;
        unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
      eapply ipv_eq_trans; [exact Hc | apply dyadic_le_refl_eq_nd; auto].
Qed.

Lemma dyadic_succ_mono_iff_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmDyadicLe (TmDyadicSucc u) (TmDyadicSucc w)) TmTrue)
           (FmEq TyTwo (TmDyadicLe u w) TmTrue)).
Proof.
  intros G Delta u w HDel Hu Hw; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hsu : has_type G (TmDyadicSucc u) TyW2) by (apply has_type_DyadicSucc; exact Hu).
  assert (Hsw : has_type G (TmDyadicSucc w) TyW2) by (apply has_type_DyadicSucc; exact Hw).
  apply ND_AndI.
  - apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] |].
    set (D1 := FmEq TyTwo (TmDyadicLe (TmDyadicSucc u) (TmDyadicSucc w)) TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] | exact HDel]).
    apply (bool_eq_true_or_false_nd G D1 (TmDyadicLe u w) (FmEq TyTwo (TmDyadicLe u w) TmTrue) HD1 (has_type_DyadicLe _ _ _ Hu Hw)
             (WF_Eq _ _ _ _ (has_type_DyadicLe _ _ _ Hu Hw) Htt)).
    + set (D2 := FmEq TyTwo (TmDyadicLe u w) TmFalse :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_False; auto] | exact HD1]).
      apply ND_BotE; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] |].
      pose proof (dyadic_le_false_imp_rev_nd G D2 u w HD2 Hu Hw (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Hwu.
      assert (Hw_neq_u : muIPV_nd G D2 (FmNot (FmEq TyW2 w u))).
      { apply ND_ImpI; [apply WF_Eq; auto |].
        set (D3 := FmEq TyW2 w u :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; [apply WF_Eq; auto | exact HD2]).
        assert (Hf : has_type (TyW2 :: G) (TmDyadicLe (tm_shift u) (TmVar 0)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
        pose proof (ipv_eq_cong G D3 _ _ _ _ _ Hf (ND_Hyp _ _ G D3 _ Hctx HD3 (or_introl eq_refl))) as Hc;
          unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
        eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD3] |].
        eapply ipv_eq_trans; [apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD3 | right; left; reflexivity] | eapply ipv_eq_trans; [exact Hc | apply dyadic_le_refl_eq_nd; auto]]. }
      pose proof (nd_iff_r _ _ _ _ _ _ (dyadic_succ_le_iff_lt_nd G D2 w u HD2 Hw Hu) (ND_AndI _ _ _ _ _ _ Hwu Hw_neq_u)) as Hsw_u.
      pose proof (dyadic_le_trans_nd G D2 (TmDyadicSucc u) (TmDyadicSucc w) u HD2 Hsu Hsw Hu
                    (ND_Hyp _ _ G D2 _ Hctx HD2 (or_intror (or_introl eq_refl))) Hsw_u) as Hsu_u.
      pose proof (dyadic_le_antisym_nd G D2 u (TmDyadicSucc u) HD2 Hu Hsu (dyadic_le_self_succ_nd G D2 u HD2 Hu) Hsu_u) as Hu_su.
      eapply ND_ImpE; [apply dyadic_neq_self_succ_nd; [exact HD2 | exact Hu] | exact Hu_su].
    + set (D2 := FmEq TyTwo (TmDyadicLe u w) TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] | exact HD1]).
      apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity].
  - apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] |].
    set (D1 := FmEq TyTwo (TmDyadicLe u w) TmTrue :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | exact Htt] | exact HDel]).
    apply (bool_eq_true_or_false_nd G D1 (eq_tm TyW2 u w) (FmEq TyTwo (TmDyadicLe (TmDyadicSucc u) (TmDyadicSucc w)) TmTrue) HD1
             (has_type_eq_tm TyW2 G _ _ eq_refl Hu Hw) (WF_Eq _ _ _ _ (has_type_DyadicLe _ _ _ Hsu Hsw) Htt)).
    + set (D2 := FmEq TyTwo (eq_tm TyW2 u w) TmFalse :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_False; auto] | exact HD1]).
      assert (Hu_neq_w : muIPV_nd G D2 (FmNot (FmEq TyW2 u w))).
      { apply ND_ImpI; [apply WF_Eq; auto |].
        set (D3 := FmEq TyW2 u w :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; [apply WF_Eq; auto | exact HD2]).
        pose proof (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D3 u w eq_refl HD3 Hu Hw) (ND_Hyp _ _ G D3 _ Hctx HD3 (or_introl eq_refl))) as Heqt.
        eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD3] | eapply ipv_eq_trans; [apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD3 | right; left; reflexivity] | exact Heqt]]. }
      pose proof (nd_iff_r _ _ _ _ _ _ (dyadic_succ_le_iff_lt_nd G D2 u w HD2 Hu Hw)
                    (ND_AndI _ _ _ _ _ _ (ND_Hyp _ _ G D2 _ Hctx HD2 (or_intror (or_introl eq_refl))) Hu_neq_w)) as Hsu_w.
      exact (dyadic_le_trans_nd G D2 (TmDyadicSucc u) w (TmDyadicSucc w) HD2 Hsu Hw Hsw Hsu_w (dyadic_le_self_succ_nd G D2 w HD2 Hw)).
    + set (D2 := FmEq TyTwo (eq_tm TyW2 u w) TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | exact Htt] | exact HD1]).
      pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D2 u w eq_refl HD2 Hu Hw) (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Huw.
      assert (Hf : has_type (TyW2 :: G) (TmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift (TmDyadicSucc w))) TyTwo)
        by (apply has_type_DyadicLe; [apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf Huw) as Hc;
        unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_DyadicSucc, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
      eapply ipv_eq_trans; [exact Hc | apply dyadic_le_refl_eq_nd; auto].
Qed.

Lemma dyadic_succ_inj_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicSucc u) (TmDyadicSucc w)) ->
  muIPV_nd G Delta (FmEq TyW2 u w).
Proof.
  intros G Delta u w HDel Hu Hw Heq.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hsu : has_type G (TmDyadicSucc u) TyW2) by (apply has_type_DyadicSucc; exact Hu).
  assert (Hsw : has_type G (TmDyadicSucc w) TyW2) by (apply has_type_DyadicSucc; exact Hw).
  assert (Hf1 : has_type (TyW2 :: G) (TmDyadicLe (TmVar 0) (tm_shift (TmDyadicSucc w))) TyTwo)
    by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
  assert (Hf2 : has_type (TyW2 :: G) (TmDyadicLe (tm_shift (TmDyadicSucc w)) (TmVar 0)) TyTwo)
    by (apply has_type_DyadicLe; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 Heq) as C1; unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in C1; cbn [tm_subst scons] in C1.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Heq) as C2; unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in C2; cbn [tm_subst scons] in C2.
  assert (Hle1 : muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe (TmDyadicSucc u) (TmDyadicSucc w)) TmTrue))
    by (eapply ipv_eq_trans; [exact C1 | apply dyadic_le_refl_eq_nd; auto]).
  assert (Hle2 : muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe (TmDyadicSucc w) (TmDyadicSucc u)) TmTrue))
    by (eapply ipv_eq_trans; [exact C2 | apply dyadic_le_refl_eq_nd; auto]).
  exact (dyadic_le_antisym_nd G Delta u w HDel Hu Hw
           (nd_iff_l _ _ _ _ _ _ (dyadic_succ_mono_iff_nd G Delta u w HDel Hu Hw) Hle1)
           (nd_iff_l _ _ _ _ _ _ (dyadic_succ_mono_iff_nd G Delta w u HDel Hw Hu) Hle2)).
Qed.

Lemma dyadic_succ_neq_nil_nd : forall G Delta u,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmNot (FmEq TyW2 (TmDyadicSucc u) (TmNil TyTwo))).
Proof.
  intros G Delta u HDel Hu; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hsu : has_type G (TmDyadicSucc u) TyW2) by (apply has_type_DyadicSucc; exact Hu).
  apply ND_ImpI; [apply WF_Eq; [exact Hsu | apply has_type_Nil; auto] |].
  set (D1 := FmEq TyW2 (TmDyadicSucc u) (TmNil TyTwo) :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hsu | apply has_type_Nil; auto] | exact HDel]).
  assert (Hf : has_type (TyW2 :: G) (TmDyadicLe (TmVar 0) (tm_shift u)) TyTwo)
    by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
  pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc;
    unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
  assert (Hsu_u : muIPV_nd G D1 (FmEq TyTwo (TmDyadicLe (TmDyadicSucc u) u) TmTrue))
    by (eapply ipv_eq_trans; [exact Hc | apply dyadic_le_nil_l_eq_nd; auto]).
  pose proof (dyadic_le_antisym_nd G D1 u (TmDyadicSucc u) HD1 Hu Hsu (dyadic_le_self_succ_nd G D1 u HD1 Hu) Hsu_u) as Hu_su.
  eapply ND_ImpE; [apply dyadic_neq_self_succ_nd; [exact HD1 | exact Hu] | exact Hu_su].
Qed.

(** *** Standard-Model Evaluation of [\mathsf{TmDyadicLe}] in [\mathfrak{M}] *)

Lemma eval_DyadicSucc_val_eq : forall n eta,
  eval_tm (scons (dyadic_to_val n) eta) (TmDyadicSucc (TmVar 0)) = dyadic_to_val (S n).
Proof.
  intros n eta.
  assert (Hwf_s : wf_val (eval_tm (scons (dyadic_to_val n) eta) (TmDyadicSucc (TmVar 0))) TyW2 = true).
  { apply (proj1 eval_tm_wf_mut [TyW2] _ _
             (has_type_DyadicSucc [TyW2] (TmVar 0) (T_Var [TyW2] 0 TyW2 eq_refl eq_refl))
             (scons (dyadic_to_val n) eta)).
    intros [|[|k]] s Hs; simpl in Hs; try discriminate; inversion Hs; subst; apply wf_val_dyadic_to_val. }
  rewrite <- (dyadic_to_val_of_wf _ Hwf_s).
  rewrite (eval_DyadicSucc_spec (dyadic_to_val n) eta (wf_val_dyadic_to_val n)), val_to_dyadic_of_nat; reflexivity.
Qed.

Theorem eval_DyadicLe_true_iff : forall u w eta,
  wf_val u TyW2 = true ->
  wf_val w TyW2 = true ->
  (eval_tm (scons u (scons w eta)) (TmDyadicLe (TmVar 0) (TmVar 1)) = VTrue <->
   val_to_dyadic u <= val_to_dyadic w).
Proof.
  intros u w eta Hu Hw.
  assert (Hen_pair : forall a b,
    wf_val a TyW2 = true -> wf_val b TyW2 = true ->
    wf_env [TyW2; TyW2] (scons a (scons b eta))).
  { intros a b Ha Hb [|[|[|k]]] s Hs; simpl in Hs; try discriminate; inversion Hs; subst; assumption. }
  assert (Hen_one : forall a,
    wf_val a TyW2 = true ->
    wf_env [TyW2] (scons a eta)).
  { intros a Ha [|[|k]] s Hs; simpl in Hs; try discriminate; inversion Hs; subst; assumption. }
  assert (Heval_succ1 : forall a n,
    eval_tm (scons a (scons (dyadic_to_val n) eta)) (TmDyadicSucc (TmVar 1)) = dyadic_to_val (S n)).
  { intros a n.
    replace (TmDyadicSucc (TmVar 1)) with (tm_ren S (TmDyadicSucc (TmVar 0)))
      by (rewrite tm_ren_DyadicSucc; reflexivity).
    rewrite eval_tm_ren; exact (eval_DyadicSucc_val_eq n eta). }
  assert (Heval_le_succ1 : forall a n,
    eval_tm (scons a (scons (dyadic_to_val n) eta)) (TmDyadicLe (TmVar 0) (TmDyadicSucc (TmVar 1))) =
    eval_tm (scons a (scons (dyadic_to_val (S n)) eta)) (TmDyadicLe (TmVar 0) (TmVar 1))).
  { intros a n.
    set (sub := scons (TmVar 0) (scons (TmDyadicSucc (TmVar 1)) (fun k => TmVar (S (S k))))).
    replace (TmDyadicLe (TmVar 0) (TmDyadicSucc (TmVar 1))) with (tm_subst sub (TmDyadicLe (TmVar 0) (TmVar 1)))
      by (rewrite tm_subst_DyadicLe; reflexivity).
    rewrite eval_tm_subst.
    apply eval_tm_ext; intros [|[|k]]; [reflexivity | simpl; apply Heval_succ1 | reflexivity]. }
  assert (Hnat : forall n m,
    eval_tm (scons (dyadic_to_val m) (scons (dyadic_to_val n) eta)) (TmDyadicLe (TmVar 0) (TmVar 1)) = VTrue <->
    m <= n).
  { induction n as [|n IH]; intro m.
    - destruct m as [|m].
      + split; [intro; lia | intros _].
        pose proof (muIPV_nd_sound [TyW2] (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 0)) TmTrue)
                      (scons (dyadic_to_val 0) eta)
                      (dyadic_le_refl_eq_nd [TyW2] [] (TmVar 0) (Forall_nil _) (T_Var [TyW2] 0 TyW2 eq_refl eq_refl))
                      (Hen_one _ (wf_val_dyadic_to_val 0))) as Hrefl.
        simpl in Hrefl.
        set (sub := fun _ : nat => TmVar 0).
        assert (He : eval_tm (scons (dyadic_to_val 0) eta) (TmDyadicLe (TmVar 0) (TmVar 0)) =
                     eval_tm (scons (dyadic_to_val 0) (scons (dyadic_to_val 0) eta)) (TmDyadicLe (TmVar 0) (TmVar 1))).
        { replace (TmDyadicLe (TmVar 0) (TmVar 0)) with (tm_subst (scons (TmVar 0) (scons (TmVar 0) (fun k => TmVar (S k)))) (TmDyadicLe (TmVar 0) (TmVar 1)))
            by (rewrite tm_subst_DyadicLe; reflexivity).
          rewrite eval_tm_subst; apply eval_tm_ext; intros [|[|k]]; reflexivity. }
        rewrite <- He; exact Hrefl.
      + split; [intro Heq_t | lia].
        exfalso.
        assert (Hanti_nd : muIPV_nd [TyW2; TyW2] []
                             (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 1)) TmTrue)
                               (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 1) (TmVar 0)) TmTrue)
                                      (FmEq TyW2 (TmVar 0) (TmVar 1))))).
        { repeat (apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; reflexivity) | apply has_type_True; reflexivity] |]).
          apply dyadic_le_antisym_nd;
            [ repeat (constructor; [apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; reflexivity) | apply has_type_True; reflexivity] |]); constructor
            | apply T_Var; reflexivity | apply T_Var; reflexivity
            | apply ND_Hyp; [reflexivity | repeat (constructor; [apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; reflexivity) | apply has_type_True; reflexivity] |]); constructor | right; left; reflexivity]
            | apply ND_Hyp; [reflexivity | repeat (constructor; [apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; reflexivity) | apply has_type_True; reflexivity] |]); constructor | left; reflexivity] ]. }
        pose proof (muIPV_nd_sound [TyW2; TyW2] _
                      (scons (dyadic_to_val (S m)) (scons (dyadic_to_val 0) eta))
                      Hanti_nd
                      (Hen_pair _ _ (wf_val_dyadic_to_val (S m)) (wf_val_dyadic_to_val 0))) as Hanti.
        pose proof (muIPV_nd_sound [TyW2] (FmEq TyTwo (TmDyadicLe (TmNil TyTwo) (TmVar 0)) TmTrue)
                      (scons (dyadic_to_val (S m)) eta)
                      (dyadic_le_nil_l_eq_nd [TyW2] [] (TmVar 0) (Forall_nil _) (T_Var [TyW2] 0 TyW2 eq_refl eq_refl))
                      (Hen_one _ (wf_val_dyadic_to_val (S m)))) as Hnil_le.
        assert (H0_le : eval_tm (scons (dyadic_to_val (S m)) (scons (dyadic_to_val 0) eta)) (TmDyadicLe (TmVar 1) (TmVar 0)) = VTrue).
        { replace (TmDyadicLe (TmNil TyTwo) (TmVar 0))
            with (tm_subst (scons (TmVar 0) (scons (TmNil TyTwo) (fun k => TmVar (S k)))) (TmDyadicLe (TmVar 1) (TmVar 0)))
            in Hnil_le by (rewrite tm_subst_DyadicLe; reflexivity).
          simpl in Hnil_le; rewrite eval_tm_subst in Hnil_le.
          etransitivity; [| exact Hnil_le]; apply eval_tm_ext; intros [|[|k]]; reflexivity. }
        simpl in Hanti; pose proof (Hanti Heq_t H0_le) as Heq_val.
        apply (f_equal val_to_dyadic) in Heq_val; rewrite !val_to_dyadic_of_nat in Heq_val; discriminate.
    - (* Step S n *)
      pose proof (muIPV_nd_sound [TyW2; TyW2]
                    (FmIff (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmDyadicSucc (TmVar 1))) TmTrue)
                           (FmOr (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 1)) TmTrue)
                                 (FmEq TyW2 (TmVar 0) (TmDyadicSucc (TmVar 1)))))
                    (scons (dyadic_to_val m) (scons (dyadic_to_val n) eta))
                    (dyadic_le_succ_r_iff_nd [TyW2; TyW2] [] (TmVar 0) (TmVar 1) (Forall_nil _)
                       (T_Var [TyW2; TyW2] 0 TyW2 eq_refl eq_refl)
                       (T_Var [TyW2; TyW2] 1 TyW2 eq_refl eq_refl))
                    (Hen_pair _ _ (wf_val_dyadic_to_val m) (wf_val_dyadic_to_val n))) as Hiff.
      simpl in Hiff; rewrite Heval_le_succ1, Heval_succ1 in Hiff.
      destruct Hiff as [Hlr Hrl]; split.
      + intro Ht; destruct (Hlr Ht) as [Hle_n | Heq_sn].
        * apply IH in Hle_n; lia.
        * apply (f_equal val_to_dyadic) in Heq_sn; rewrite !val_to_dyadic_of_nat in Heq_sn; lia.
      + intro Hle_sn.
        assert (m <= n \/ m = S n) as [Hmn | ->] by lia.
        * apply Hrl; left; apply IH; exact Hmn.
        * apply Hrl; right; reflexivity. }
  rewrite <- (dyadic_to_val_of_wf u Hu) at 1.
  rewrite <- (dyadic_to_val_of_wf w Hw) at 1.
  exact (Hnat (val_to_dyadic w) (val_to_dyadic u)).
Qed.

(** *** Multi-Sorted Lexicographic Order, Dyadic Bounded Quantifiers, and Definition 7.7 *)

Definition FmDyadicLe (u w : tm) : fm :=
  FmEq TyTwo (TmDyadicLe u w) TmTrue.

Definition FmDyadicLt (u w : tm) : fm :=
  FmAnd (FmDyadicLe u w) (FmNot (FmEq TyW2 u w)).

Definition FmBForallDyadicLe (w : tm) (phi : fm) : fm :=
  FmBForallPrec TyW2 w (FmImp (FmDyadicLe (TmVar 0) (tm_shift w)) phi).

(** Manuscript Eq. (1079)-(1080): Canonical polynomial-time discrete well-ordering
    [x \le^{\mathrm{lex}}_\sigma y := \mathsf{enc}_\sigma(x) \le_{\mathsf{W}_2} \mathsf{enc}_\sigma(y)]. *)
Definition FmLexLe (sigma : ty) (x y : tm) : fm :=
  FmDyadicLe (enc_ap sigma x) (enc_ap sigma y).

Definition FmLexLt (sigma : ty) (x y : tm) : fm :=
  FmAnd (FmLexLe sigma x y) (FmNot (FmEq sigma x y)).

Lemma wf_fm_DyadicLe : forall G u w,
  has_type G u TyW2 -> has_type G w TyW2 -> wf_fm G (FmDyadicLe u w).
Proof.
  intros G u w Hu Hw; unfold FmDyadicLe; apply WF_Eq;
    [apply has_type_DyadicLe; auto | apply has_type_True; exact (has_type_wf_ctx _ _ _ Hu)].
Qed.

Lemma wf_fm_DyadicLt : forall G u w,
  has_type G u TyW2 -> has_type G w TyW2 -> wf_fm G (FmDyadicLt u w).
Proof.
  intros G u w Hu Hw; unfold FmDyadicLt; apply WF_And;
    [ apply wf_fm_DyadicLe; auto
    | apply WF_Imp; [apply WF_Eq; auto | apply WF_Bot; exact (has_type_wf_ctx _ _ _ Hu)] ].
Qed.

Lemma wf_fm_BForallDyadicLe : forall G w phi,
  has_type G w TyW2 ->
  wf_fm (TyW2 :: G) phi ->
  wf_fm G (FmBForallDyadicLe w phi).
Proof.
  intros G w phi Hw Hwphi; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  unfold FmBForallDyadicLe; eapply wf_fm_BForallPrec; [reflexivity | exact Hw |].
  apply WF_Imp; [apply wf_fm_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | exact Hwphi].
Qed.

Lemma wf_fm_LexLe : forall G sigma x y,
  is_closed sigma = true ->
  has_type G x sigma -> has_type G y sigma ->
  wf_fm G (FmLexLe sigma x y).
Proof.
  intros G sigma x y Hs Hx Hy; unfold FmLexLe; apply wf_fm_DyadicLe; apply has_type_enc_ap; auto.
Qed.

Lemma wf_fm_LexLt : forall G sigma x y,
  is_closed sigma = true ->
  has_type G x sigma -> has_type G y sigma ->
  wf_fm G (FmLexLt sigma x y).
Proof.
  intros G sigma x y Hs Hx Hy; unfold FmLexLt; apply WF_And;
    [ apply wf_fm_LexLe; auto
    | apply WF_Imp; [apply WF_Eq; auto | apply WF_Bot; exact (has_type_wf_ctx _ _ _ Hx)] ].
Qed.

Lemma fm_ren_DyadicLe : forall xi u w,
  fm_ren xi (FmDyadicLe u w) = FmDyadicLe (tm_ren xi u) (tm_ren xi w).
Proof.
  intros xi u w; unfold FmDyadicLe; cbn [fm_ren]; rewrite tm_ren_DyadicLe, ?tm_ren_True_local; reflexivity.
Qed.

Lemma fm_subst_DyadicLe : forall sub u w,
  fm_subst sub (FmDyadicLe u w) = FmDyadicLe (tm_subst sub u) (tm_subst sub w).
Proof.
  intros sub u w; unfold FmDyadicLe; cbn [fm_subst]; rewrite tm_subst_DyadicLe, ?tm_subst_True; reflexivity.
Qed.

Lemma fm_ren_DyadicLt : forall xi u w,
  fm_ren xi (FmDyadicLt u w) = FmDyadicLt (tm_ren xi u) (tm_ren xi w).
Proof.
  intros xi u w; unfold FmDyadicLt, FmNot; cbn [fm_ren]; rewrite fm_ren_DyadicLe; reflexivity.
Qed.

Lemma fm_subst_DyadicLt : forall sub u w,
  fm_subst sub (FmDyadicLt u w) = FmDyadicLt (tm_subst sub u) (tm_subst sub w).
Proof.
  intros sub u w; unfold FmDyadicLt, FmNot; cbn [fm_subst]; rewrite fm_subst_DyadicLe; reflexivity.
Qed.

Lemma fm_ren_BForallDyadicLe : forall xi w phi,
  fm_ren xi (FmBForallDyadicLe w phi) =
  FmBForallDyadicLe (tm_ren xi w) (fm_ren (up_ren xi) phi).
Proof.
  intros xi w phi; unfold FmBForallDyadicLe; rewrite fm_ren_BForallPrec; cbn [fm_ren];
    rewrite fm_ren_DyadicLe; cbn [tm_ren up_ren];
    unfold tm_shift; rewrite !tm_ren_comp; reflexivity.
Qed.

Lemma fm_subst_BForallDyadicLe : forall sub w phi,
  fm_subst sub (FmBForallDyadicLe w phi) =
  FmBForallDyadicLe (tm_subst sub w) (fm_subst (up_tm sub) phi).
Proof.
  intros sub w phi; unfold FmBForallDyadicLe; rewrite fm_subst_BForallPrec; cbn [fm_subst];
    rewrite fm_subst_DyadicLe; cbn [tm_subst up_tm scons];
    unfold tm_shift; rewrite !tm_subst_ren; simpl; rewrite !tm_ren_subst; reflexivity.
Qed.

Lemma fm_ren_LexLe : forall sigma xi x y,
  is_closed sigma = true ->
  fm_ren xi (FmLexLe sigma x y) = FmLexLe sigma (tm_ren xi x) (tm_ren xi y).
Proof.
  intros sigma xi x y Hs; unfold FmLexLe; rewrite fm_ren_DyadicLe, !(enc_ap_ren sigma xi _ Hs); reflexivity.
Qed.

Lemma fm_subst_LexLe : forall sigma sub x y,
  is_closed sigma = true ->
  fm_subst sub (FmLexLe sigma x y) = FmLexLe sigma (tm_subst sub x) (tm_subst sub y).
Proof.
  intros sigma sub x y Hs; unfold FmLexLe; rewrite fm_subst_DyadicLe, !(enc_ap_subst sigma sub _ Hs); reflexivity.
Qed.

Lemma fm_ren_LexLt : forall sigma xi x y,
  is_closed sigma = true ->
  fm_ren xi (FmLexLt sigma x y) = FmLexLt sigma (tm_ren xi x) (tm_ren xi y).
Proof.
  intros sigma xi x y Hs; unfold FmLexLt, FmNot; cbn [fm_ren]; rewrite (fm_ren_LexLe sigma xi x y Hs); reflexivity.
Qed.

Lemma fm_subst_LexLt : forall sigma sub x y,
  is_closed sigma = true ->
  fm_subst sub (FmLexLt sigma x y) = FmLexLt sigma (tm_subst sub x) (tm_subst sub y).
Proof.
  intros sigma sub x y Hs; unfold FmLexLt, FmNot; cbn [fm_subst]; rewrite (fm_subst_LexLe sigma sub x y Hs); reflexivity.
Qed.

Lemma is_Delta0_DyadicLe : forall u w, is_Delta0 (FmDyadicLe u w).
Proof. intros; apply D0_Eq. Qed.

Lemma is_Delta0_DyadicLt : forall u w, is_Delta0 (FmDyadicLt u w).
Proof. intros; apply D0_And; [apply D0_Eq | apply is_Delta0_Not, D0_Eq]. Qed.

Lemma is_Delta0_LexLe : forall sigma x y, is_Delta0 (FmLexLe sigma x y).
Proof. intros; apply D0_Eq. Qed.

Lemma is_Delta0_LexLt : forall sigma x y, is_Delta0 (FmLexLt sigma x y).
Proof. intros; apply D0_And; [apply D0_Eq | apply is_Delta0_Not, D0_Eq]. Qed.

Lemma is_SigmaPrec_Imp_Delta0 : forall i delta phi,
  is_Delta0 delta -> is_SigmaPrec i phi -> is_SigmaPrec i (FmImp delta phi).
Proof.
  intros [|i] delta phi Hd Hphi.
  - apply SP_Zero, D0_Imp; [exact Hd | exact (proj1 (is_SigmaPrec_zero_iff phi) Hphi)].
  - apply SP_Imp; [exact (proj2 (is_Delta0_in_PH (S i) delta Hd)) | exact Hphi].
Qed.

Lemma is_PiPrec_Imp_Delta0 : forall i delta phi,
  is_Delta0 delta -> is_PiPrec i phi -> is_PiPrec i (FmImp delta phi).
Proof.
  intros [|i] delta phi Hd Hphi.
  - apply PP_Zero, D0_Imp; [exact Hd | exact (proj1 (is_PiPrec_zero_iff phi) Hphi)].
  - apply PP_Imp; [exact (proj1 (is_Delta0_in_PH (S i) delta Hd)) | exact Hphi].
Qed.

Lemma is_SigmaPrec_And_Delta0 : forall i delta phi,
  is_Delta0 delta -> is_SigmaPrec i phi -> is_SigmaPrec i (FmAnd delta phi).
Proof.
  intros [|i] delta phi Hd Hphi.
  - apply SP_Zero, D0_And; [exact Hd | exact (proj1 (is_SigmaPrec_zero_iff phi) Hphi)].
  - apply SP_And; [exact (proj1 (is_Delta0_in_PH (S i) delta Hd)) | exact Hphi].
Qed.

Lemma is_PiPrec_BForallDyadicLe : forall i w phi,
  is_PiPrec (S i) phi ->
  is_PiPrec (S i) (FmBForallDyadicLe w phi).
Proof.
  intros i w phi Hphi; unfold FmBForallDyadicLe.
  apply PP_BForallPrec, is_PiPrec_Imp_Delta0; [apply is_Delta0_DyadicLe | exact Hphi].
Qed.

(** [\mu\mathsf{IPV}] injectivity of [\mathsf{enc}_\sigma] in arbitrary context [G, \Delta] (Lemma 4.4(b))
    and discrete total-order properties of [\le^{\mathrm{lex}}_\sigma] across all closed sorts [\sigma]. *)
Lemma enc_injective_nd : forall sigma G Delta x y,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G y sigma ->
  muIPV_nd G Delta (FmEq TyW2 (enc_ap sigma x) (enc_ap sigma y)) ->
  muIPV_nd G Delta (FmEq sigma x y).
Proof.
  intros sigma G Delta x y Hs HDel Hx Hy Heq.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; auto).
  pose proof (ipv_app_cong_nd G Delta TyTwo _ _ (TmNil TyTwo) (TmNil TyTwo) eq_refl
                Heq (ND_EqI _ _ _ _ _ _ HDel Hnil)) as Happ.
  exact (ND_AndE1 _ _ _ _ _ _ (enc_prefix_readability_nd sigma G Delta x y (TmNil TyTwo) (TmNil TyTwo)
                  Hs HDel Hx Hy Hnil Hnil Happ)).
Qed.

Lemma lex_le_refl_nd : forall sigma G Delta x,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  muIPV_nd G Delta (FmLexLe sigma x x).
Proof.
  intros sigma G Delta x Hs HDel Hx; unfold FmLexLe, FmDyadicLe.
  apply dyadic_le_refl_eq_nd; [exact HDel | apply has_type_enc_ap; auto].
Qed.

Lemma lex_le_antisym_nd : forall sigma G Delta x y,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G y sigma ->
  muIPV_nd G Delta (FmLexLe sigma x y) ->
  muIPV_nd G Delta (FmLexLe sigma y x) ->
  muIPV_nd G Delta (FmEq sigma x y).
Proof.
  intros sigma G Delta x y Hs HDel Hx Hy Hxy Hyx.
  apply (enc_injective_nd sigma G Delta x y Hs HDel Hx Hy).
  apply dyadic_le_antisym_nd;
    [exact HDel | apply has_type_enc_ap; auto | apply has_type_enc_ap; auto | exact Hxy | exact Hyx].
Qed.

Lemma lex_le_trans_nd : forall sigma G Delta x y z,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G y sigma ->
  has_type G z sigma ->
  muIPV_nd G Delta (FmLexLe sigma x y) ->
  muIPV_nd G Delta (FmLexLe sigma y z) ->
  muIPV_nd G Delta (FmLexLe sigma x z).
Proof.
  intros sigma G Delta x y z Hs HDel Hx Hy Hz Hxy Hyz.
  apply (dyadic_le_trans_nd G Delta (enc_ap sigma x) (enc_ap sigma y) (enc_ap sigma z));
    [ exact HDel
    | apply has_type_enc_ap; auto | apply has_type_enc_ap; auto | apply has_type_enc_ap; auto
    | exact Hxy | exact Hyz ].
Qed.

Lemma lex_le_total_nd : forall sigma G Delta x y,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G y sigma ->
  muIPV_nd G Delta (FmOr (FmLexLe sigma x y) (FmLexLe sigma y x)).
Proof.
  intros sigma G Delta x y Hs HDel Hx Hy.
  apply dyadic_le_total_nd; [exact HDel | apply has_type_enc_ap; auto | apply has_type_enc_ap; auto].
Qed.

(** Generic lifting of [\mu\mathsf{IPV}] ND derivations into any intuitionistic or classical extension [Ax]. *)
Lemma ipv_to_any_nd : forall m (Ax : ctx -> fm -> Prop),
  (forall G0 psi, Ax G0 psi -> wf_fm G0 psi) ->
  (forall G0 psi, muPV_axiom m G0 psi -> Ax G0 psi) ->
  forall G0 D0 chi0, muIPV_nd G0 D0 chi0 -> nd_prv m Ax G0 D0 chi0.
Proof.
  intros m Ax HAx_wf HAx_base G0 D0 chi0 H0.
  destruct (nd_wf Intuitionistic _ G0 D0 chi0 (muPV_axiom_wf Intuitionistic) H0) as [Hctx [HD0 _]].
  destruct m.
  - apply (hilbert_to_nd Intuitionistic Ax HAx_wf G0 D0 chi0 Hctx HD0).
    apply (hilbert_ax_mono Intuitionistic (muPV_axiom Intuitionistic) Ax G0 _ HAx_base).
    exact (nd_to_hilbert Intuitionistic _ (muPV_axiom_wf Intuitionistic) G0 D0 chi0 H0).
  - exact (cl_from_muIPV_nd Ax HAx_wf HAx_base G0 D0 chi0 HD0 H0).
Qed.

(** Generic ND Intro & Elim for [\forall u \le_{\mathsf{W}_2} w.\,\varphi(u)] in any theory extending [\mu\mathsf{IPV} / \mu\mathsf{PV}]. *)
Section DyadicBForallND.
  Variable m : mode.
  Variable Ax : ctx -> fm -> Prop.
  Hypothesis HAx_wf : forall G0 psi, Ax G0 psi -> wf_fm G0 psi.
  Hypothesis HAx_base : forall G0 psi, muPV_axiom m G0 psi -> Ax G0 psi.

  Local Lemma ipv_to_Ax_nd : forall G0 D0 chi0,
    muIPV_nd G0 D0 chi0 -> nd_prv m Ax G0 D0 chi0.
  Proof.
    exact (ipv_to_any_nd m Ax HAx_wf HAx_base).
  Qed.

  Lemma nd_bforall_dyadic_le_intro : forall G Delta w phi,
    Forall (wf_fm G) Delta ->
    has_type G w TyW2 ->
    nd_prv m Ax (TyW2 :: G)
      (FmDyadicLe (TmVar 0) (tm_shift w) :: FmPrec (TmVar 0) (tm_shift w) :: map fm_shift Delta)
      phi ->
    nd_prv m Ax G Delta (FmBForallDyadicLe w phi).
  Proof.
    intros G Delta w phi HDel Hw Hbody.
    pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    unfold FmBForallDyadicLe, FmBForallPrec.
    apply (ND_ForallI m Ax G Delta TyW2 _ eq_refl Hctx HDel).
    set (G1 := TyW2 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    apply ND_ImpI; [apply WF_Sub; apply (T_Norm _ _ TyW2); [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] |].
    apply ND_ImpI; [apply wf_fm_DyadicLe; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] |].
    exact Hbody.
  Qed.

  Lemma nd_bforall_dyadic_le_elim : forall G Delta u w phi,
    Forall (wf_fm G) Delta ->
    has_type G u TyW2 ->
    has_type G w TyW2 ->
    nd_prv m Ax G Delta (FmBForallDyadicLe w phi) ->
    nd_prv m Ax G Delta (FmDyadicLe u w) ->
    nd_prv m Ax G Delta (fm_subst0 u phi).
  Proof.
    intros G Delta u w phi HDel Hu Hw Hall Hle.
    assert (Hprec : nd_prv m Ax G Delta (FmPrec u w)).
    { pose proof (ipv_to_Ax_nd G (FmDyadicLe u w :: Delta) (FmPrec u w)
                    (dyadic_le_norm_mono_nd G (FmDyadicLe u w :: Delta) u w
                       (Forall_cons _ (wf_fm_DyadicLe G u w Hu Hw) HDel) Hu Hw
                       (ND_Hyp _ _ G (FmDyadicLe u w :: Delta) _ (has_type_wf_ctx _ _ _ Hu)
                          (Forall_cons _ (wf_fm_DyadicLe G u w Hu Hw) HDel) (or_introl eq_refl)))) as Hp.
      exact (ND_ImpE _ _ _ _ _ _ (ND_ImpI _ _ _ _ _ _ (wf_fm_DyadicLe _ _ _ Hu Hw) Hp) Hle). }
    pose proof (ND_ForallE m Ax G Delta TyW2 _ u Hu Hall) as H1.
    unfold fm_subst0, FmPrec in H1; cbn [fm_subst tm_subst scons] in H1;
      rewrite fm_subst_DyadicLe, !tm_subst_scons_shift in H1; cbn [tm_subst scons] in H1.
    exact (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ H1 Hprec) Hle).
  Qed.
End DyadicBForallND.

(** *** Definition 7.7: Dyadic Step Induction, Lexicographic Minimality, and [\mu T^i_2] *)

Definition DyadicInd_fm (phi : fm) (w : tm) : fm :=
  FmImp
    (FmAnd (fm_subst0 (TmNil TyTwo) phi)
      (FmBForallDyadicLe w
        (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi))))
    (FmBForallDyadicLe w phi).

Definition DyadicLtInd_fm (phi : fm) (w : tm) : fm :=
  FmImp
    (FmAnd (fm_subst0 (TmNil TyTwo) phi)
      (FmBForallPrec TyW2 w
        (FmImp (FmDyadicLt (TmVar 0) (tm_shift w))
          (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))))
    (fm_subst0 w phi).

Definition LexMIN_fm (sigma : ty) (t : tm) (phi : fm) : fm :=
  FmImp
    (FmBExistsPrec sigma t phi)
    (FmBExistsPrec sigma t
      (FmAnd phi
        (FmBForallPrec sigma (tm_shift t)
          (FmImp
            (FmLexLt sigma (TmVar 0) (TmVar 1))
            (FmNot (fm_ren (up_ren S) phi)))))).

Lemma wf_fm_DyadicInd_fm : forall G phi w,
  has_type G w TyW2 ->
  wf_fm (TyW2 :: G) phi ->
  wf_fm G (DyadicInd_fm phi w).
Proof.
  intros G phi w Hw Hwphi; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  unfold DyadicInd_fm; apply WF_Imp; [apply WF_And |].
  - eapply wf_fm_subst0; [exact Hwphi | apply has_type_Nil; auto].
  - apply wf_fm_BForallDyadicLe; [exact Hw |].
    apply WF_Imp; [exact Hwphi |].
    apply (wf_fm_subst (TyW2 :: G) (TyW2 :: G) _ phi Hwphi);
      [ apply wf_ctx_cons; auto
      | intros [|k] s Hs; simpl in Hs;
          [ inversion Hs; subst; apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; auto | reflexivity]
          | apply T_Var; [apply wf_ctx_cons; auto | exact Hs] ] ].
  - apply wf_fm_BForallDyadicLe; auto.
Qed.

Lemma wf_fm_DyadicLtInd_fm : forall G phi w,
  has_type G w TyW2 ->
  wf_fm (TyW2 :: G) phi ->
  wf_fm G (DyadicLtInd_fm phi w).
Proof.
  intros G phi w Hw Hwphi; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  unfold DyadicLtInd_fm; apply WF_Imp; [apply WF_And |].
  - eapply wf_fm_subst0; [exact Hwphi | apply has_type_Nil; auto].
  - eapply wf_fm_BForallPrec; [reflexivity | exact Hw |].
    apply WF_Imp; [apply wf_fm_DyadicLt; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] |].
    apply WF_Imp; [exact Hwphi |].
    apply (wf_fm_subst (TyW2 :: G) (TyW2 :: G) _ phi Hwphi);
      [ apply wf_ctx_cons; auto
      | intros [|k] s Hs; simpl in Hs;
          [ inversion Hs; subst; apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; auto | reflexivity]
          | apply T_Var; [apply wf_ctx_cons; auto | exact Hs] ] ].
  - eapply wf_fm_subst0; [exact Hwphi | exact Hw].
Qed.

Lemma wf_fm_LexMIN_fm : forall G sigma tau t phi,
  is_closed sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) phi ->
  wf_fm G (LexMIN_fm sigma t phi).
Proof.
  intros G sigma tau t phi Hs Ht Hwphi; pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  unfold LexMIN_fm; apply WF_Imp.
  - eapply wf_fm_BExistsPrec; eauto.
  - eapply wf_fm_BExistsPrec; [exact Hs | exact Ht |].
    apply WF_And; [exact Hwphi |].
    eapply wf_fm_BForallPrec; [exact Hs | apply has_type_weaken; [exact Hs | exact Ht] |].
    set (G2 := sigma :: sigma :: G); assert (Hc2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
    apply WF_Imp;
      [ apply wf_fm_LexLt; [exact Hs | apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]]
      | apply WF_Imp; [| apply WF_Bot; exact Hc2];
          apply (wf_fm_ren (sigma :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|k] s Hk; exact Hk ].
Qed.

(** Definition 7.7: The Theories [\mu T^i_2] and strict prenex variants [\mu\hat{T}^i_2]. *)
Inductive muTi2_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_Ti2_Base : forall G phi,
    muPV_axiom Classical G phi ->
    muTi2_axiom i G phi
| Ax_Ti2_Ind : forall G w phi,
    has_type G w TyW2 ->
    wf_fm (TyW2 :: G) phi ->
    is_SigmaPrec i phi ->
    muTi2_axiom i G (DyadicInd_fm phi w).

Definition muTi2_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Classical (muTi2_axiom i).

Definition muTi2_nd (i : nat) : ctx -> list fm -> fm -> Prop :=
  nd_prv Classical (muTi2_axiom i).

Lemma muTi2_axiom_wf : forall i G phi,
  muTi2_axiom i G phi -> wf_fm G phi.
Proof.
  intros i G phi [G0 phi0 Hb | G0 w phi0 Hw Hwf _].
  - exact (muPV_axiom_wf Classical G0 phi0 Hb).
  - exact (wf_fm_DyadicInd_fm G0 phi0 w Hw Hwf).
Qed.

Lemma muTi2_nd_iff_prv : forall i G phi,
  muTi2_nd i G [] phi <-> muTi2_prv i G phi.
Proof.
  intros i G phi; exact (prop_A_2_hilbert_nd_nil Classical (muTi2_axiom i) (muTi2_axiom_wf i) G phi).
Qed.

Lemma muTi2_mono : forall i G phi,
  muTi2_prv i G phi -> muTi2_prv (S i) G phi.
Proof.
  intros i G phi; apply hilbert_ax_mono; intros G0 psi [G1 psi1 Hb | G1 w psi1 Hw Hwf Hs].
  - apply Ax_Ti2_Base; exact Hb.
  - apply Ax_Ti2_Ind; [exact Hw | exact Hwf | apply SP_FromPrevSigma; exact Hs].
Qed.

Inductive muHatTi2_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_HatTi2_Base : forall G phi,
    muPV_axiom Classical G phi ->
    muHatTi2_axiom i G phi
| Ax_HatTi2_Ind : forall G w phi,
    has_type G w TyW2 ->
    wf_fm (TyW2 :: G) phi ->
    is_HatSigmaPrec i phi ->
    muHatTi2_axiom i G (DyadicInd_fm phi w).

Definition muHatTi2_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Classical (muHatTi2_axiom i).

Definition muHatTi2_nd (i : nat) : ctx -> list fm -> fm -> Prop :=
  nd_prv Classical (muHatTi2_axiom i).

Lemma muHatTi2_axiom_wf : forall i G phi,
  muHatTi2_axiom i G phi -> wf_fm G phi.
Proof.
  intros i G phi [G0 phi0 Hb | G0 w phi0 Hw Hwf _].
  - exact (muPV_axiom_wf Classical G0 phi0 Hb).
  - exact (wf_fm_DyadicInd_fm G0 phi0 w Hw Hwf).
Qed.

Lemma muHatTi2_nd_iff_prv : forall i G phi,
  muHatTi2_nd i G [] phi <-> muHatTi2_prv i G phi.
Proof.
  intros i G phi; exact (prop_A_2_hilbert_nd_nil Classical (muHatTi2_axiom i) (muHatTi2_axiom_wf i) G phi).
Qed.

Lemma muHatTi2_to_muTi2 : forall i G phi,
  muHatTi2_prv i G phi -> muTi2_prv i G phi.
Proof.
  intros i G phi; apply hilbert_ax_mono; intros G0 psi [G1 psi1 Hb | G1 w psi1 Hw Hwf Hhs].
  - apply Ax_Ti2_Base; exact Hb.
  - apply Ax_Ti2_Ind; [exact Hw | exact Hwf | exact (proj1 is_HatPH_in_PH i psi1 Hhs)].
Qed.

(** Standard-Model Soundness and Consistency of [\mu T^i_2] in [\mathfrak{M}]. *)
Lemma muTi2_axiom_sound_cl : forall i G phi eta,
  muTi2_axiom i G phi ->
  wf_env G eta ->
  sat_cl eta phi.
Proof.
  intros i G phi eta [G0 phi0 Hb | G0 w phi0 Hw Hwf _] Heta.
  - exact (muPV_axiom_sound_cl Classical G0 phi0 eta Hb Heta).
  - unfold DyadicInd_fm, FmBForallDyadicLe, FmBForallPrec, FmDyadicLe.
    simpl; intros [Hbase Hstep] u Hu Hprec Hle.
    set (vw := eval_tm eta w).
    assert (Hvw : wf_val vw TyW2 = true) by (exact (proj1 eval_tm_wf_mut G0 w TyW2 Hw eta Heta)).
    rewrite sat_cl_subst0 in Hbase; simpl in Hbase.
    assert (Heval_le_u : forall v,
      wf_val v TyW2 = true ->
      (eval_tm (scons v eta) (TmDyadicLe (TmVar 0) (tm_shift w)) = VTrue <->
       val_to_dyadic v <= val_to_dyadic vw)).
    { intros v Hv.
      replace (TmDyadicLe (TmVar 0) (tm_shift w))
        with (tm_subst (scons (TmVar 0) (scons (tm_shift w) (fun k => TmVar (S k)))) (TmDyadicLe (TmVar 0) (TmVar 1)))
        by (rewrite tm_subst_DyadicLe; reflexivity).
      rewrite eval_tm_subst.
      replace (eval_tm (fun x => eval_tm (scons v eta) (scons (TmVar 0) (scons (tm_shift w) (fun k => TmVar (S k))) x)) (TmDyadicLe (TmVar 0) (TmVar 1)))
        with (eval_tm (scons v (scons vw eta)) (TmDyadicLe (TmVar 0) (TmVar 1))).
      - exact (eval_DyadicLe_true_iff v vw eta Hv Hvw).
      - apply eval_tm_ext; intros [|[|k]]; [reflexivity | simpl; unfold tm_shift, vw; rewrite eval_tm_ren; reflexivity | reflexivity]. }
    assert (Hprec_of_le : forall v,
      wf_val v TyW2 = true ->
      val_to_dyadic v <= val_to_dyadic vw ->
      sat_cl (scons v eta) (FmPrec (TmVar 0) (tm_shift w))).
    { intros v Hv Hvw_le.
      assert (Hen2 : wf_env [TyW2; TyW2] (scons v (scons vw eta)))
        by (intros [|[|[|k]]] s Hs; simpl in Hs; try discriminate; inversion Hs; subst; assumption).
      assert (Hnm_nd : muIPV_nd [TyW2; TyW2] []
                         (FmImp (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmVar 1)) TmTrue)
                                (FmPrec (TmVar 0) (TmVar 1)))).
      { apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; reflexivity) | apply has_type_True; reflexivity] |].
        apply dyadic_le_norm_mono_nd;
          [ constructor; [apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; reflexivity) | apply has_type_True; reflexivity] | constructor]
          | apply T_Var; reflexivity | apply T_Var; reflexivity
          | apply ND_Hyp; [reflexivity | constructor; [apply WF_Eq; [apply has_type_DyadicLe; (apply T_Var; reflexivity) | apply has_type_True; reflexivity] | constructor] | left; reflexivity] ]. }
      pose proof (muIPV_sound [TyW2; TyW2] _ (scons v (scons vw eta)) (ipv_to_prv _ _ Hnm_nd) Hen2) as Hnm.
      simpl in Hnm |- *.
      unfold tm_shift; rewrite eval_tm_ren; fold vw.
      apply Hnm, (eval_DyadicLe_true_iff v vw eta Hv Hvw); exact Hvw_le. }
    assert (Hnat : forall m,
      m <= val_to_dyadic vw ->
      sat_cl (scons (dyadic_to_val m) eta) phi0).
    { induction m as [|m IH]; intro Hm.
      - exact Hbase.
      - assert (Hm0 : m <= val_to_dyadic vw) by lia.
        assert (Hm0' : val_to_dyadic (dyadic_to_val m) <= val_to_dyadic vw)
          by (rewrite val_to_dyadic_of_nat; exact Hm0).
        pose proof (IH Hm0) as Hphi_m.
        pose proof (wf_val_dyadic_to_val m) as Hwm.
        pose proof (Hstep (dyadic_to_val m) Hwm (Hprec_of_le _ Hwm Hm0')
                      (proj2 (Heval_le_u _ Hwm) Hm0') Hphi_m) as Hnext.
        rewrite sat_cl_subst in Hnext.
        eapply sat_cl_ext; [| exact Hnext].
        intros [|k]; [simpl; symmetry; exact (eval_DyadicSucc_val_eq m eta) | reflexivity]. }
    apply (Heval_le_u u Hu) in Hle.
    rewrite <- (dyadic_to_val_of_wf u Hu); exact (Hnat (val_to_dyadic u) Hle).
Qed.

Theorem muTi2_sound_cl : forall i G phi eta,
  muTi2_prv i G phi ->
  wf_env G eta ->
  sat_cl eta phi.
Proof.
  intros i G phi eta Hprv Heta.
  eapply hilbert_classical_sound; [| exact Hprv | exact Heta].
  intros G0 psi eta0 Hax Heta0; exact (muTi2_axiom_sound_cl i G0 psi eta0 Hax Heta0).
Qed.

Theorem muTi2_sound_Delta0 : forall i G phi eta,
  is_Delta0 phi ->
  muTi2_prv i G phi ->
  wf_env G eta ->
  sat_fm eta phi.
Proof.
  intros i G phi eta H0 Hprv Heta.
  pose proof (hilbert_wf Classical (muTi2_axiom i) G phi (muTi2_axiom_wf i) Hprv) as Hwf.
  apply (sat_cl_iff_sat_Delta0 phi G eta H0 Hwf Heta).
  exact (muTi2_sound_cl i G phi eta Hprv Heta).
Qed.

Theorem muTi2_consistent : forall i : nat, ~ muTi2_prv i [] FmBot.
Proof.
  intros i Hprv.
  exact (muTi2_sound_cl i [] FmBot (fun _ => VUnit) Hprv (wf_env_nil _)).
Qed.

(** *** Generic Equivalence of [\le_{\mathsf{W}_2}]-Step Induction and [<_{\mathsf{W}_2}]-Step Induction
    (without any predecessor term, valid in ANY theory extending [\mu\mathsf{IPV} / \mu\mathsf{PV}]!) *)

Section DyadicIndEquivLtInd.
  Variable m : mode.
  Variable Ax : ctx -> fm -> Prop.
  Hypothesis HAx_wf : forall G0 psi, Ax G0 psi -> wf_fm G0 psi.
  Hypothesis HAx_base : forall G0 psi, muPV_axiom m G0 psi -> Ax G0 psi.

  Local Lemma ipv_to_Ax_nd2 : forall G0 D0 chi0,
    muIPV_nd G0 D0 chi0 -> nd_prv m Ax G0 D0 chi0.
  Proof.
    exact (ipv_to_any_nd m Ax HAx_wf HAx_base).
  Qed.

  (** 1. [\mathsf{DyadicInd\_fm}(\varphi', w)] for [\varphi'(u) := (u \le_{\mathsf{W}_2} w \to \varphi(u))]
         immediately proves [\mathsf{DyadicLtInd\_fm}(\varphi, w)]! *)
  Lemma dyadic_ind_imp_lt_ind_nd : forall G Delta phi w,
    Forall (wf_fm G) Delta ->
    has_type G w TyW2 ->
    wf_fm (TyW2 :: G) phi ->
    nd_prv m Ax G Delta (DyadicInd_fm (FmImp (FmDyadicLe (TmVar 0) (tm_shift w)) phi) w) ->
    nd_prv m Ax G Delta (DyadicLtInd_fm phi w).
  Proof.
    intros G Delta phi w HDel Hw Hwphi HInd.
    pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    set (phi' := FmImp (FmDyadicLe (TmVar 0) (tm_shift w)) phi).
    assert (Hwphi' : wf_fm (TyW2 :: G) phi')
      by (apply WF_Imp; [apply wf_fm_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | exact Hwphi]).
    unfold DyadicLtInd_fm.
    set (prem := FmAnd (fm_subst0 (TmNil TyTwo) phi)
                   (FmBForallPrec TyW2 w
                     (FmImp (FmDyadicLt (TmVar 0) (tm_shift w))
                       (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi))))).
    assert (Hwprem : wf_fm G prem).
    { pose proof (wf_fm_DyadicLtInd_fm G phi w Hw Hwphi) as Hwlt; inversion Hwlt; assumption. }
    apply ND_ImpI; [exact Hwprem |].
    set (D1 := prem :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    assert (Hbase0 : nd_prv m Ax G D1 (fm_subst0 (TmNil TyTwo) phi))
      by (exact (ND_AndE1 _ _ _ _ _ _ (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl)))).
    assert (Hlt_step : nd_prv m Ax G D1
              (FmBForallPrec TyW2 w
                (FmImp (FmDyadicLt (TmVar 0) (tm_shift w))
                  (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))))
      by (exact (ND_AndE2 _ _ _ _ _ _ (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl)))).
    assert (Hbase' : nd_prv m Ax G D1 (fm_subst0 (TmNil TyTwo) phi')).
    { unfold phi', fm_subst0; cbn [fm_subst]; rewrite fm_subst_DyadicLe, tm_subst_scons_shift; cbn [tm_subst scons].
      apply ND_ImpI; [apply wf_fm_DyadicLe; [apply has_type_Nil; auto | exact Hw] |].
      apply (nd_weaken1 m Ax HAx_wf); [apply wf_fm_DyadicLe; [apply has_type_Nil; auto | exact Hw] | exact Hbase0]. }
    assert (Hstep' : nd_prv m Ax G D1
              (FmBForallDyadicLe w
                (FmImp phi' (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi')))).
    { apply (nd_bforall_dyadic_le_intro m Ax G D1 w _ HD1 Hw).
      set (G1 := TyW2 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D2 := FmDyadicLe (TmVar 0) (tm_shift w) :: FmPrec (TmVar 0) (tm_shift w) :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G1) D2).
      { constructor; [apply wf_fm_DyadicLe; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] |].
        constructor; [apply WF_Sub; apply (T_Norm _ _ TyW2); [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]. }
      assert (Hu : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      assert (Hws : has_type G1 (tm_shift w) TyW2) by (apply has_type_weaken; auto).
      apply ND_ImpI; [exact Hwphi' |].
      set (D3 := phi' :: D2); assert (HD3 : Forall (wf_fm G1) D3) by (constructor; auto).
      assert (Hsucc_eq : fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi' =
        FmImp (FmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift w))
              (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)).
      { unfold phi'; cbn [fm_subst]; rewrite fm_subst_DyadicLe; cbn [tm_subst scons];
          unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; reflexivity. }
      rewrite Hsucc_eq.
      apply ND_ImpI; [apply wf_fm_DyadicLe; [apply has_type_DyadicSucc; exact Hu | exact Hws] |].
      set (D4 := FmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift w) :: D3); assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [apply wf_fm_DyadicLe; [apply has_type_DyadicSucc; exact Hu | exact Hws] | exact HD3]).
      assert (Hu_lt_w : nd_prv m Ax G1 D4 (FmDyadicLt (TmVar 0) (tm_shift w))).
      { pose proof (ipv_to_Ax_nd2 G1 D4 _ (dyadic_succ_le_iff_lt_nd G1 D4 (TmVar 0) (tm_shift w) HD4 Hu Hws)) as Hiff.
        exact (nd_iff_l m Ax G1 D4 _ _ Hiff (ND_Hyp _ _ G1 D4 _ Hc1 HD4 (or_introl eq_refl))). }
      assert (Hphi_u : nd_prv m Ax G1 D4 phi).
      { eapply ND_ImpE;
          [ apply ND_Hyp; [exact Hc1 | exact HD4 | right; left; reflexivity]
          | apply ND_Hyp; [exact Hc1 | exact HD4 | right; right; left; reflexivity] ]. }
      assert (Hlt_sh : nd_prv m Ax G1 D4
                (fm_shift (FmBForallPrec TyW2 w
                  (FmImp (FmDyadicLt (TmVar 0) (tm_shift w))
                    (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))))).
      { pose proof (ND_Weak m Ax G D1 TyW2 _ eq_refl Hlt_step) as Hsh.
        apply (nd_weaken_hyps m Ax _ _ _ HAx_wf Hsh D4 HD4); intros f Hf; right; right; right; right; exact Hf. }
      unfold fm_shift in Hlt_sh; rewrite fm_ren_BForallPrec in Hlt_sh.
      pose proof (ND_ForallE m Ax G1 D4 TyW2 _ (TmVar 0) Hu Hlt_sh) as Hfor.
      unfold fm_subst0, FmPrec in Hfor; cbn [fm_subst fm_ren tm_subst tm_ren up_ren scons] in Hfor;
        rewrite !fm_ren_DyadicLt, !fm_subst_DyadicLt in Hfor;
        cbn [tm_subst tm_ren up_ren scons] in Hfor.
      assert (Heq_for :
        nd_prv m Ax G1 D4
          (FmImp (FmPrec (TmVar 0) (tm_shift w))
            (FmImp (FmDyadicLt (TmVar 0) (tm_shift w))
              (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi))))).
      { unfold FmPrec; rewrite ?tm_subst_scons_shift in Hfor;
        replace (tm_subst (scons (TmVar 0) TmVar) (tm_ren (up_ren S) (tm_shift w))) with (tm_shift w) in Hfor
          by (unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren; simpl; rewrite tm_ren_as_subst; reflexivity).
        replace (fm_subst (scons (TmVar 0) TmVar) (fm_ren (up_ren S) phi)) with phi in Hfor
          by (symmetry; exact (fm_subst0_Var0_up_ren_S phi)).
        replace (fm_subst (scons (TmVar 0) TmVar)
                   (fm_ren (up_ren S) (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))
          with (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi) in Hfor
          by (symmetry; exact (fm_subst0_Var0_up_ren_S _)).
        exact Hfor. }
      exact (ND_ImpE _ _ _ _ _ _
               (ND_ImpE _ _ _ _ _ _
                  (ND_ImpE _ _ _ _ _ _ Heq_for (ND_Hyp _ _ G1 D4 _ Hc1 HD4 (or_intror (or_intror (or_intror (or_introl eq_refl))))))
                  Hu_lt_w)
               Hphi_u). }
    assert (Hall' : nd_prv m Ax G D1 (FmBForallDyadicLe w phi')).
    { eapply ND_ImpE;
        [ apply (nd_weaken1 m Ax HAx_wf); [exact Hwprem | exact HInd]
        | apply ND_AndI; [exact Hbase' | exact Hstep'] ]. }
    assert (Hw_le_w : nd_prv m Ax G D1 (FmDyadicLe w w))
      by (exact (ipv_to_Ax_nd2 G D1 _ (dyadic_le_refl_eq_nd G D1 w HD1 Hw))).
    pose proof (nd_bforall_dyadic_le_elim m Ax HAx_wf HAx_base G D1 w w phi' HD1 Hw Hw Hall' Hw_le_w) as Hinst.
    unfold phi', fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
      rewrite fm_subst_DyadicLe, tm_subst_scons_shift in Hinst; cbn [tm_subst scons] in Hinst.
    exact (ND_ImpE _ _ _ _ _ _ Hinst Hw_le_w).
  Qed.

  (** 2. Conversely, [\mathsf{DyadicLtInd\_fm}] applied in context [\mathsf{W}_2 :: G] at bound [u_0 := \mathsf{TmVar}\;0]
         immediately proves [\mathsf{DyadicInd\_fm}(\varphi, w)]! *)
  Lemma dyadic_lt_ind_imp_ind_nd : forall G Delta phi w,
    Forall (wf_fm G) Delta ->
    has_type G w TyW2 ->
    wf_fm (TyW2 :: G) phi ->
    nd_prv m Ax (TyW2 :: G) (map fm_shift Delta)
      (DyadicLtInd_fm (fm_ren (up_ren S) phi) (TmVar 0)) ->
    nd_prv m Ax G Delta (DyadicInd_fm phi w).
  Proof.
    intros G Delta phi w HDel Hw Hwphi HLt.
    pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    unfold DyadicInd_fm.
    set (prem := FmAnd (fm_subst0 (TmNil TyTwo) phi)
                   (FmBForallDyadicLe w
                     (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))).
    assert (Hwprem : wf_fm G prem) by (pose proof (wf_fm_DyadicInd_fm G phi w Hw Hwphi) as Hwi; inversion Hwi; assumption).
    apply ND_ImpI; [exact Hwprem |].
    set (D1 := prem :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    apply (nd_bforall_dyadic_le_intro m Ax G D1 w phi HD1 Hw).
    set (G1 := TyW2 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    set (D2 := FmDyadicLe (TmVar 0) (tm_shift w) :: FmPrec (TmVar 0) (tm_shift w) :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm G1) D2).
    { constructor; [apply wf_fm_DyadicLe; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] |].
      constructor; [apply WF_Sub; apply (T_Norm _ _ TyW2); [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]. }
    assert (Hu0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
    assert (Hws : has_type G1 (tm_shift w) TyW2) by (apply has_type_weaken; auto).
    set (phi1 := fm_ren (up_ren S) phi).
    assert (HLt2 : nd_prv m Ax G1 D2 (DyadicLtInd_fm phi1 (TmVar 0))).
    { apply (nd_weaken_hyps m Ax _ _ _ HAx_wf HLt D2 HD2).
      intros f Hf; right; right; right; exact Hf. }
    assert (Hgoal_eq : fm_subst0 (TmVar 0) phi1 = phi) by (unfold phi1, fm_subst0; exact (fm_subst0_Var0_up_ren_S phi)).
    rewrite <- Hgoal_eq.
    eapply ND_ImpE; [exact HLt2 |].
    apply ND_AndI.
    - assert (Hbase_eq : fm_subst0 (TmNil TyTwo) phi1 = fm_shift (fm_subst0 (TmNil TyTwo) phi)).
      { unfold phi1, fm_subst0, fm_shift; rewrite fm_subst_ren, fm_ren_subst.
        apply fm_subst_ext; intros [|k]; [simpl; rewrite ?tm_ren_Nil; reflexivity | reflexivity]. }
      rewrite Hbase_eq.
      assert (Hp_sh : nd_prv m Ax G1 D2 (fm_shift prem))
        by (apply ND_Hyp; [exact Hc1 | exact HD2 | right; right; left; reflexivity]).
      exact (ND_AndE1 _ _ _ _ _ _ Hp_sh).
    - unfold FmBForallPrec.
      apply (ND_ForallI m Ax G1 D2 TyW2 _ eq_refl Hc1 HD2).
      set (G2 := TyW2 :: G1); assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      assert (Hu : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hu0_2 : has_type G2 (TmVar 1) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hw_2 : has_type G2 (tm_shift (tm_shift w)) TyW2) by (apply has_type_weaken; auto).
      apply ND_ImpI; [apply WF_Sub; apply (T_Norm _ _ TyW2); auto |].
      apply ND_ImpI; [apply wf_fm_DyadicLt; auto |].
      set (D3 := FmDyadicLt (TmVar 0) (TmVar 1) :: FmPrec (TmVar 0) (TmVar 1) :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G2) D3).
      { constructor; [apply wf_fm_DyadicLt; auto |].
        constructor; [apply WF_Sub; apply (T_Norm _ _ TyW2); auto | apply Forall_map_fm_shift; auto]. }
      assert (Hu_le_u0 : nd_prv m Ax G2 D3 (FmDyadicLe (TmVar 0) (TmVar 1)))
        by (exact (ND_AndE1 _ _ _ _ _ _ (ND_Hyp _ _ G2 D3 _ Hc2 HD3 (or_introl eq_refl)))).
      assert (Hu0_le_w : nd_prv m Ax G2 D3 (FmDyadicLe (TmVar 1) (tm_shift (tm_shift w)))).
      { assert (H0 : nd_prv m Ax G2 D3 (fm_shift (FmDyadicLe (TmVar 0) (tm_shift w))))
          by (apply ND_Hyp; [exact Hc2 | exact HD3 | right; right; left; reflexivity]).
        unfold fm_shift in H0; rewrite fm_ren_DyadicLe in H0; exact H0. }
      assert (Hu_le_w : nd_prv m Ax G2 D3 (FmDyadicLe (TmVar 0) (tm_shift (tm_shift w)))).
      { pose proof (ipv_to_Ax_nd2 G2 (FmDyadicLe (TmVar 1) (tm_shift (tm_shift w)) :: FmDyadicLe (TmVar 0) (TmVar 1) :: D3)
                      (FmDyadicLe (TmVar 0) (tm_shift (tm_shift w)))
                      (dyadic_le_trans_nd G2 (FmDyadicLe (TmVar 1) (tm_shift (tm_shift w)) :: FmDyadicLe (TmVar 0) (TmVar 1) :: D3)
                         (TmVar 0) (TmVar 1) (tm_shift (tm_shift w))
                         (Forall_cons _ (wf_fm_DyadicLe _ _ _ Hu0_2 Hw_2) (Forall_cons _ (wf_fm_DyadicLe _ _ _ Hu Hu0_2) HD3))
                         Hu Hu0_2 Hw_2
                         (ND_Hyp _ _ _ _ _ Hc2 (Forall_cons _ (wf_fm_DyadicLe _ _ _ Hu0_2 Hw_2) (Forall_cons _ (wf_fm_DyadicLe _ _ _ Hu Hu0_2) HD3)) (or_intror (or_introl eq_refl)))
                         (ND_Hyp _ _ _ _ _ Hc2 (Forall_cons _ (wf_fm_DyadicLe _ _ _ Hu0_2 Hw_2) (Forall_cons _ (wf_fm_DyadicLe _ _ _ Hu Hu0_2) HD3)) (or_introl eq_refl)))) as Htr.
        exact (ND_ImpE _ _ _ _ _ _
                 (ND_ImpE _ _ _ _ _ _
                    (ND_ImpI _ _ _ _ _ _ (wf_fm_DyadicLe _ _ _ Hu Hu0_2)
                       (ND_ImpI _ _ _ _ _ _ (wf_fm_DyadicLe _ _ _ Hu0_2 Hw_2) Htr))
                    Hu_le_u0)
                 Hu0_le_w). }
      assert (Hstep_sh : nd_prv m Ax G2 D3
                (fm_shift (fm_shift (FmBForallDyadicLe w
                  (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))))).
      { assert (Hp2 : nd_prv m Ax G2 D3 (fm_shift (fm_shift prem)))
          by (apply ND_Hyp; [exact Hc2 | exact HD3 | right; right; right; right; left; reflexivity]).
        exact (ND_AndE2 _ _ _ _ _ _ Hp2). }
      unfold fm_shift at 1 2 in Hstep_sh; rewrite !fm_ren_BForallDyadicLe in Hstep_sh.
      pose proof (nd_bforall_dyadic_le_elim m Ax HAx_wf HAx_base G2 D3
                    (TmVar 0) (tm_shift (tm_shift w)) _ HD3 Hu Hw_2 Hstep_sh Hu_le_w) as Hinst.
      unfold fm_subst0 in Hinst; cbn [fm_subst fm_ren] in Hinst.
      replace (fm_subst (scons (TmVar 0) TmVar) (fm_ren (up_ren S) (fm_ren (up_ren S) phi)))
        with phi1 in Hinst
        by (unfold phi1; rewrite !fm_ren_comp, fm_subst_ren; simpl; rewrite fm_ren_as_subst; apply fm_subst_ext; intros [|k]; reflexivity).
      replace (fm_subst (scons (TmVar 0) TmVar)
                 (fm_ren (up_ren S) (fm_ren (up_ren S)
                    (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi))))
        with (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi1) in Hinst.
      + exact Hinst.
      + unfold phi1; rewrite ?fm_ren_comp, ?fm_subst_ren, ?fm_ren_subst, ?fm_subst_comp.
        apply fm_subst_ext; intros [|k];
          [ simpl; rewrite ?tm_ren_DyadicSucc, ?tm_subst_DyadicSucc; reflexivity
          | reflexivity ].
  Qed.
End DyadicIndEquivLtInd.

