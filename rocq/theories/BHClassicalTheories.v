(** * BHClassicalTheories: Section 7.4: single-sorted [S^i_2(\mathsf{PV})], [T^i_2(\mathsf{PV})], bridge lemmas, and [(-)^\circ] on [\Sigma^b_i] (Theorem 7.10(b), direction 1). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Export ConservativityPV.
From MuPV Require Export BHBussInterleaving.

Local Opaque TmDyadicAdd TmDyadicSub TmDyadicSucc TmDropList TmCountLt TmTal2Bin.

(* ========================================================================= *)
(** ** Section 7.4: Conservativity, Mutual Interpretability, and Hierarchy
                    Translations over Classical [S^i_2] and [T^i_2]          *)
(* ========================================================================= *)

(** *** Bridge Lemmas Between [pv1_nd] and Multi-Sorted [muPV_nd] on [repeat TyW2 m] *)

Fixpoint pv1_imp_chain (Hyps : list pv1_fm) (Goal : pv1_fm) : pv1_fm :=
  match Hyps with
  | [] => Goal
  | H :: rest => PVImp H (pv1_imp_chain rest Goal)
  end.

Lemma wf_pv1_imp_chain : forall m Hyps Goal,
  Forall (wf_pv1_fm m) Hyps ->
  wf_pv1_fm m Goal ->
  wf_pv1_fm m (pv1_imp_chain Hyps Goal).
Proof.
  intros m Hyps Goal Hfa HGoal; induction Hfa; simpl; [exact HGoal | constructor; auto].
Qed.

Lemma pv1_fm_to_fm_imp_chain : forall Hyps Goal,
  pv1_fm_to_fm (pv1_imp_chain Hyps Goal) =
  fold_right FmImp (pv1_fm_to_fm Goal) (map pv1_fm_to_fm Hyps).
Proof.
  intros Hyps Goal; induction Hyps as [|H rest IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma muPV_nd_fold_imp_intro : forall G Hyps Prems Goal,
  Forall (wf_fm G) Prems ->
  Forall (wf_fm G) Hyps ->
  muPV_nd G (rev Hyps ++ Prems) Goal ->
  muPV_nd G Prems (fold_right FmImp Goal Hyps).
Proof.
  intros G Hyps; induction Hyps as [|H rest IH]; intros Prems Goal HPrems HHyps Hnd; simpl in *.
  - exact Hnd.
  - inversion HHyps as [|? ? HwH HwRest]; subst.
    apply ND_ImpI; [exact HwH |].
    apply IH; [constructor; [exact HwH | exact HPrems] | exact HwRest |].
    rewrite <- app_assoc in Hnd; simpl in Hnd; exact Hnd.
Qed.

Lemma pv1_imp_chain_elim : forall m Delta Hyps Goal,
  Forall (wf_pv1_fm m) Delta ->
  (forall A, In A Hyps -> In A Delta) ->
  pv1_nd m Delta (pv1_imp_chain Hyps Goal) ->
  pv1_nd m Delta Goal.
Proof.
  intros m Delta Hyps; induction Hyps as [|H rest IH]; intros Goal HDel Hincl Hnd; simpl in *.
  - exact Hnd.
  - apply IH; [exact HDel | intros A HA; apply Hincl; right; exact HA |].
    eapply PV1_ImpE; [exact Hnd | apply PV1_Hyp; [exact HDel | apply Hincl; left; reflexivity]].
Qed.

Lemma muPV_on_W2_hyps_to_pv1_nd : forall m Hyps Goal,
  Forall (wf_pv1_fm m) Hyps ->
  wf_pv1_fm m Goal ->
  muPV_nd (repeat TyW2 m) (map pv1_fm_to_fm Hyps) (pv1_fm_to_fm Goal) ->
  pv1_nd m Hyps Goal.
Proof.
  intros m Hyps Goal HHyps HGoal Hmu.
  assert (HwHyps_fm : Forall (wf_fm (repeat TyW2 m)) (map pv1_fm_to_fm Hyps)).
  { rewrite Forall_forall in HHyps |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]];
      apply wf_fm_pv1_fm_to_fm, HHyps; exact Hy. }
  assert (Hmu_rev : muPV_nd (repeat TyW2 m) (rev (map pv1_fm_to_fm Hyps) ++ []) (pv1_fm_to_fm Goal)).
  { rewrite app_nil_r.
    apply ND_WeakHyp with (Delta1 := map pv1_fm_to_fm Hyps).
    - rewrite Forall_forall in HwHyps_fm |- *; intros x Hx; rewrite <- in_rev in Hx; apply HwHyps_fm; exact Hx.
    - intros x Hx; rewrite <- in_rev; exact Hx.
    - exact Hmu. }
  pose proof (muPV_nd_fold_imp_intro (repeat TyW2 m) (map pv1_fm_to_fm Hyps) [] (pv1_fm_to_fm Goal)
                (Forall_nil _) HwHyps_fm Hmu_rev) as Hchain_mu.
  rewrite <- pv1_fm_to_fm_imp_chain in Hchain_mu.
  pose proof (proj2 (thm_6_1_a_pv1_conservativity m (pv1_imp_chain Hyps Goal)
                       (wf_pv1_imp_chain m Hyps Goal HHyps HGoal))
                (pv_nd_to_prv _ _ Hchain_mu)) as Hpv0.
  apply (pv1_imp_chain_elim m Hyps Hyps Goal HHyps (fun A HA => HA)).
  apply PV1_WeakHyp with (Delta1 := []); [exact HHyps | intros _ [] | exact Hpv0].
Qed.

Lemma ipv_fm_subst_eq_cong_W2 : forall m1 m2 Delta sub1 sub2 Chi,
  Forall (wf_fm (repeat TyW2 m2)) Delta ->
  wf_fm (repeat TyW2 m1) Chi ->
  (forall i, i < m1 ->
     has_type (repeat TyW2 m2) (sub1 i) TyW2 /\
     has_type (repeat TyW2 m2) (sub2 i) TyW2 /\
     muIPV_nd (repeat TyW2 m2) Delta (FmEq TyW2 (sub1 i) (sub2 i))) ->
  muIPV_nd (repeat TyW2 m2) Delta (FmIff (fm_subst sub1 Chi) (fm_subst sub2 Chi)).
Proof.
  intros m1 m2 Delta sub1 sub2 Chi HDel HwChi Hsubs.
  assert (Hstep : forall k,
    k <= m1 ->
    let mix := fun j => if lt_dec j k then sub2 j else sub1 j in
    muIPV_nd (repeat TyW2 m2) Delta (FmIff (fm_subst sub1 Chi) (fm_subst mix Chi))).
  { induction k as [|k IH]; intros Hle mix.
    - assert (Heq : fm_subst mix Chi = fm_subst sub1 Chi).
      { apply (fm_subst_ext_wf (repeat TyW2 m1) Chi _ _ HwChi).
        intros i a _; unfold mix; destruct (lt_dec i 0); [lia | reflexivity]. }
      rewrite Heq; apply ipv_iff_refl_nd;
        [ apply wf_ctx_repeat_W2 | exact HDel
        | eapply wf_fm_subst; [exact HwChi | apply wf_ctx_repeat_W2 |] ].
      intros i a Ha.
      assert (Hi : i < m1) by (rewrite <- (repeat_length TyW2 m1); apply nth_error_Some; congruence).
      assert (Ea : a = TyW2) by (apply repeat_spec with (n := m1), nth_error_In with (n := i); exact Ha).
      subst a; exact (proj1 (Hsubs i Hi)).
    - set (mix0 := fun j => if lt_dec j k then sub2 j else sub1 j).
      pose proof (IH ltac:(lia)) as H0; fold mix0 in H0.
      destruct (Hsubs k ltac:(lia)) as [Hs1k [Hs2k Heqk]].
      set (CtxF := fm_subst (scons (TmVar 0) (fun j => tm_shift (if Nat.eq_dec j k then TmNil TyTwo else mix0 j)))
                            (fm_ren (fun j => if Nat.eq_dec j k then 0 else S j) Chi)).
      assert (HwCtxF : wf_fm (TyW2 :: repeat TyW2 m2) CtxF).
      { unfold CtxF.
        assert (HwRen : wf_fm (TyW2 :: repeat TyW2 m1)
                          (fm_ren (fun j => if Nat.eq_dec j k then 0 else S j) Chi)).
        { eapply wf_fm_ren; [exact HwChi | apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] |].
          intros j a Ha.
          assert (Ea : a = TyW2) by (apply repeat_spec with (n := m1), nth_error_In with (n := j); exact Ha).
          subst a; destruct (Nat.eq_dec j k); simpl; [reflexivity | exact Ha]. }
        eapply wf_fm_subst; [exact HwRen | apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] |].
        intros [|j] a Ha; simpl in *.
        - inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity].
        - assert (Ea : a = TyW2) by (apply repeat_spec with (n := m1), nth_error_In with (n := j); exact Ha).
          subst a; apply has_type_weaken; [reflexivity |].
          destruct (Nat.eq_dec j k); [apply has_type_Nil; [reflexivity | apply wf_ctx_repeat_W2] |].
          assert (Hj : j < m1) by (rewrite <- (repeat_length TyW2 m1); apply nth_error_Some; congruence).
          unfold mix0; destruct (lt_dec j k); [exact (proj1 (proj2 (Hsubs j Hj))) | exact (proj1 (Hsubs j Hj))]. }
      assert (HCtx_at : forall u,
        fm_subst0 u CtxF = fm_subst (fun j => if Nat.eq_dec j k then u else mix0 j) Chi).
      { intro u; unfold CtxF, fm_subst0; rewrite fm_subst_comp, fm_subst_ren.
        apply (fm_subst_ext_wf (repeat TyW2 m1) Chi _ _ HwChi).
        intros j a _; destruct (Nat.eq_dec j k) as [-> | Hne]; simpl; [reflexivity |].
        destruct (Nat.eq_dec j k); [congruence | apply tm_subst_scons_shift]. }
      assert (Hmix0_eq : fm_subst (fun j => if Nat.eq_dec j k then sub1 k else mix0 j) Chi = fm_subst mix0 Chi).
      { apply (fm_subst_ext_wf (repeat TyW2 m1) Chi _ _ HwChi).
        intros j a _; destruct (Nat.eq_dec j k) as [-> | _]; [unfold mix0; destruct (lt_dec k k); [lia | reflexivity] | reflexivity]. }
      assert (Hmix1_eq : fm_subst (fun j => if Nat.eq_dec j k then sub2 k else mix0 j) Chi = fm_subst mix Chi).
      { apply (fm_subst_ext_wf (repeat TyW2 m1) Chi _ _ HwChi).
        intros j a _; unfold mix, mix0; destruct (Nat.eq_dec j k) as [-> | Hne].
        - destruct (lt_dec k (S k)); [reflexivity | lia].
        - destruct (lt_dec j (S k)), (lt_dec j k); try reflexivity; lia. }
      assert (HwM0 : wf_fm (repeat TyW2 m2) (fm_subst mix0 Chi)).
      { eapply wf_fm_subst; [exact HwChi | apply wf_ctx_repeat_W2 |].
        intros j a Ha.
        assert (Hj : j < m1) by (rewrite <- (repeat_length TyW2 m1); apply nth_error_Some; congruence).
        assert (Ea : a = TyW2) by (apply repeat_spec with (n := m1), nth_error_In with (n := j); exact Ha).
        subst a; unfold mix0; destruct (lt_dec j k); [exact (proj1 (proj2 (Hsubs j Hj))) | exact (proj1 (Hsubs j Hj))]. }
      assert (HwM1 : wf_fm (repeat TyW2 m2) (fm_subst mix Chi)).
      { eapply wf_fm_subst; [exact HwChi | apply wf_ctx_repeat_W2 |].
        intros j a Ha.
        assert (Hj : j < m1) by (rewrite <- (repeat_length TyW2 m1); apply nth_error_Some; congruence).
        assert (Ea : a = TyW2) by (apply repeat_spec with (n := m1), nth_error_In with (n := j); exact Ha).
        subst a; unfold mix; destruct (lt_dec j (S k)); [exact (proj1 (proj2 (Hsubs j Hj))) | exact (proj1 (Hsubs j Hj))]. }
      eapply ipv_iff_trans_nd; [exact H0 |].
      apply ipv_iff_intro; [exact HwM0 | exact HwM1 | |].
      + rewrite <- Hmix1_eq, <- (HCtx_at (sub2 k)).
        eapply ND_EqE with (s := sub1 k);
          [ exact HwCtxF
          | apply ND_WeakHyp with (Delta1 := Delta); [constructor; auto | intros x Hx; right; exact Hx | exact Heqk]
          | rewrite (HCtx_at (sub1 k)), Hmix0_eq;
              apply ND_Hyp; [apply wf_ctx_repeat_W2 | constructor; auto | left; reflexivity] ].
      + rewrite <- Hmix0_eq, <- (HCtx_at (sub1 k)).
        eapply ND_EqE with (s := sub2 k);
          [ exact HwCtxF
          | apply ipv_eq_sym; apply ND_WeakHyp with (Delta1 := Delta); [constructor; auto | intros x Hx; right; exact Hx | exact Heqk]
          | rewrite (HCtx_at (sub2 k)), Hmix1_eq;
              apply ND_Hyp; [apply wf_ctx_repeat_W2 | constructor; auto | left; reflexivity] ]. }
  pose proof (Hstep m1 (Nat.le_refl m1)) as Hfin; cbv zeta in Hfin.
  replace (fm_subst (fun j => if lt_dec j m1 then sub2 j else sub1 j) Chi)
    with (fm_subst sub2 Chi) in Hfin; [exact Hfin |].
  apply (fm_subst_ext_wf (repeat TyW2 m1) Chi _ _ HwChi).
  intros j a Ha.
  assert (Hj : j < m1) by (rewrite <- (repeat_length TyW2 m1); apply nth_error_Some; congruence).
  destruct (lt_dec j m1); [reflexivity | lia].
Qed.

Lemma muIPV_circ_tr_iff_dec_subst_nd : forall G psi,
  wf_fm G psi ->
  forallb is_inhabited G = true ->
  muIPV_nd (repeat TyW2 (length G)) (map pv1_fm_to_fm (pv_dom_ctx G))
    (FmIff (pv1_fm_to_fm (tr_fm_pv G psi))
           (fm_subst (dec_ctx_subst G) psi)).
Proof.
  intros G psi Hwf Einh.
  pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
  set (m := length G).
  set (D_dom := map pv1_fm_to_fm (pv_dom_ctx G)).
  assert (HD_dom : Forall (wf_fm (repeat TyW2 m)) D_dom).
  { pose proof (wf_pv_dom_ctx G Hctx) as Hw0.
    unfold D_dom; rewrite Forall_forall in Hw0 |- *; intros x Hx;
      apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, Hw0; exact Hy. }
  pose proof (muIPV_star_circ_iff G [] psi (Forall_nil _) Hwf) as Hsc.
  pose proof (nd_subst Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf _)
                G (repeat TyW2 m) (dec_ctx_subst G) [] _ Hsc (wf_ctx_repeat_W2 m)
                (fun i a Hnth => dec_ctx_subst_typed G i a Hctx Einh Hnth)) as Hsub;
    cbn [map] in Hsub.
  change (fm_subst (dec_ctx_subst G)
            (FmIff (fm_subst (enc_ctx_subst G) (pv1_fm_to_fm (tr_fm_pv G psi))) psi))
    with (FmIff (fm_subst (dec_ctx_subst G) (fm_subst (enc_ctx_subst G) (pv1_fm_to_fm (tr_fm_pv G psi))))
                (fm_subst (dec_ctx_subst G) psi)) in Hsub.
  rewrite fm_subst_comp in Hsub.
  set (Chi := pv1_fm_to_fm (tr_fm_pv G psi)).
  assert (HwChi : wf_fm (repeat TyW2 m) Chi)
    by (apply wf_fm_pv1_fm_to_fm, wf_tr_fm_pv; exact Hwf).
  assert (Hcong : muIPV_nd (repeat TyW2 m) D_dom
                    (FmIff Chi (fm_subst (fun x => tm_subst (dec_ctx_subst G) (enc_ctx_subst G x)) Chi))).
  { rewrite <- (fm_subst_id Chi) at 1.
    apply (ipv_fm_subst_eq_cong_W2 m m D_dom); [exact HD_dom | exact HwChi |].
    intros i Hi.
    destruct (nth_error G i) as [sigma|] eqn:Ei; [| exfalso; apply nth_error_None in Ei; lia].
    pose proof (forallb_nth_true is_closed G i sigma Hctx Ei) as Hs_c.
    pose proof (forallb_nth_true is_inhabited G i sigma Einh Ei) as Hs_i.
    assert (Hvi : has_type (repeat TyW2 m) (TmVar i) TyW2)
      by (apply T_Var; [apply wf_ctx_repeat_W2 | apply nth_error_repeat_W2; exact Hi]).
    unfold enc_ctx_subst; rewrite Ei.
    rewrite (tm_subst_tilde_enc_ap sigma (dec_ctx_subst G) (TmVar i) Hs_c); cbn [tm_subst].
    unfold dec_ctx_subst; rewrite Ei.
    split; [exact Hvi | split].
    - apply has_type_tilde_enc_ap; [exact Hs_c | apply has_type_tilde_dec_ap; [exact Hs_c | exact Hs_i | exact Hvi]].
    - apply ipv_eq_sym.
      apply dom_tilde_enc_dec_id_nd; [exact Hs_c | exact Hs_i | exact HD_dom | exact Hvi |].
      replace (dom_circ_fm sigma (TmVar i)) with (pv1_fm_to_fm (pv_dom sigma (PVVar i)))
        by (exact (pv1_fm_to_fm_pv_dom sigma (PVVar i) Hs_c)).
      apply ND_Hyp; [apply wf_ctx_repeat_W2 | exact HD_dom | apply in_map, pv_dom_ctx_in; exact Ei]. }
  eapply ipv_iff_trans_nd;
    [ exact Hcong
    | apply ND_WeakHyp with (Delta1 := []); [exact HD_dom | intros _ [] | exact Hsub] ].
Qed.

Lemma muIPV_circ_tr_tm_eq_dec_subst_nd : forall G tau t,
  wf_ctx G = true ->
  forallb is_inhabited G = true ->
  has_type G t tau ->
  muIPV_nd (repeat TyW2 (length G)) (map pv1_fm_to_fm (pv_dom_ctx G))
    (FmEq TyW2 (pv_tm_to_tm (tr_tm_pv G tau t))
               (tilde_enc_ap tau (tm_subst (dec_ctx_subst G) t))).
Proof.
  intros G tau t Hctx Einh Ht.
  pose proof (has_type_closed _ _ _ Ht) as Htau.
  set (m := length G).
  set (D_dom := map pv1_fm_to_fm (pv_dom_ctx G)).
  assert (HD_dom : Forall (wf_fm (repeat TyW2 m)) D_dom).
  { pose proof (wf_pv_dom_ctx G Hctx) as Hw0.
    unfold D_dom; rewrite Forall_forall in Hw0 |- *; intros x Hx;
      apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, Hw0; exact Hy. }
  unfold tr_tm_pv; rewrite Einh; cbn [pv_tm_to_tm]; fold m.
  assert (Hbody : has_type (repeat TyW2 m) (tilde_enc_ap tau (tm_subst (dec_ctx_subst G) t)) TyW2).
  { apply has_type_tilde_enc_ap; [exact Htau |].
    eapply has_type_subst; [exact Ht | apply wf_ctx_repeat_W2 |].
    intros i a Hnth; exact (dec_ctx_subst_typed G i a Hctx Einh Hnth). }
  replace (tm_subst (list_tm_subst (map pv_tm_to_tm (pv_id_vars m)))
            (tilde_enc_ap tau (tm_subst (dec_ctx_subst G) t)))
    with (tilde_enc_ap tau (tm_subst (dec_ctx_subst G) t)).
  - apply ND_EqI; [exact HD_dom | exact Hbody].
  - transitivity (tm_subst TmVar (tilde_enc_ap tau (tm_subst (dec_ctx_subst G) t))).
    + symmetry; apply tm_subst_id.
    + apply (proj1 tm_subst_ext_wf_mut (repeat TyW2 m) _ _ Hbody).
      intros i a Ha.
      assert (Hi : i < m) by (rewrite <- (repeat_length TyW2 m); apply nth_error_Some; congruence).
      unfold list_tm_subst; symmetry;
        rewrite (nth_map_lt_pv pv_tm_to_tm (pv_id_vars m) PVNil (TmNil TyTwo) i) by (rewrite length_pv_id_vars; exact Hi).
      rewrite nth_pv_id_vars by exact Hi; reflexivity.
Qed.

(* ========================================================================= *)
(** *** Properties of [TmW2LenDyadic] and Indexed Substructure Lookup        *)
(* ========================================================================= *)

Lemma w2_len_dyadic_eq_tal2bin_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmW2LenDyadic w) (TmTal2Bin (TmListLen TyTwo w))).
Proof.
  intros G Delta w HDel Hw.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (w1 := tm_shift w).
  assert (Hw1 : has_type (TyW2 :: G) w1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hw]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (g_cons := TmDyadicSucc (TmSnd (TmVar 0))).
  assert (Hg_cons : forall G0, wf_ctx G0 = true -> has_type (TyProd TyTwo TyW2 :: G0) g_cons TyW2)
    by (intros G0 HG0; unfold g_cons; apply has_type_DyadicSucc; eapply T_Snd;
          apply T_Var; [apply wf_ctx_cons; [reflexivity | exact HG0] | reflexivity]).
  set (cata_v := TmListCata TyTwo TyW2 (TmVar 0) (TmNil TyTwo) g_cons w1).
  set (tal_v := TmTal2Bin (TmListLen TyTwo (TmVar 0))).
  set (phi := FmImp (FmSub TyW2 TyW2 (TmVar 0) w1)
                    (FmAnd (FmEq TyW2 cata_v tal_v)
                           (FmSub TyN1 TyN1 (TmNorm tal_v) (TmNorm (TmVar 0))))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi, cata_v, tal_v; apply WF_Imp; [apply WF_Sub; auto |].
    apply WF_And.
    - apply WF_Eq;
        [ eapply has_type_ListCata; [reflexivity | reflexivity | exact Hv0 | apply has_type_Nil; auto | apply Hg_cons; exact Hc1 | exact Hw1]
        | apply has_type_Tal2Bin, has_type_ListLen; exact Hv0 ].
    - apply WF_Sub; [eapply T_Norm; apply has_type_Tal2Bin, has_type_ListLen; exact Hv0 | eapply T_Norm; exact Hv0]. }
  assert (HD0 : is_Delta0 phi)
    by (apply D0_Imp; [apply D0_Sub | apply D0_And; [apply D0_Eq | apply D0_Sub]]).
  assert (Hind : muIPV_nd G Delta (fm_subst0 w phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo w phi eq_refl HDel Hw Hwphi HD0).
    - (* Base v = [] *)
      unfold phi, cata_v, tal_v, g_cons, w1, fm_subst0;
        cbn [fm_subst tm_subst scons];
        rewrite !tm_subst_ListCata, !tm_subst_Tal2Bin, !tm_subst_ListLen, ?tm_subst_Norm,
                !tm_subst_DyadicSucc, !tm_subst_Nil, !tm_subst_scons_shift;
        cbn [tm_subst up_tm scons].
      assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
      apply ND_ImpI; [apply WF_Sub; [exact Hnil | exact Hw] |].
      set (D1 := FmSub TyW2 TyW2 (TmNil TyTwo) w :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; auto | exact HDel]).
      pose proof (ipv_norm_mono _ _ _ _ _ _ (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hn_le.
      pose proof (list_cata_beta_nil_nd G D1 TyTwo TyW2 TyW2 (TmNil TyTwo) g_cons w
                    eq_refl eq_refl HD1 Hnil (Hg_cons G Hctx) Hw Hn_le) as Hc_nil.
      assert (Hft : has_type (TyN1 :: G) (TmTal2Bin (TmVar 0)) TyW2)
        by (apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (ipv_eq_cong G D1 TyN1 TyW2 _ _ _ Hft (list_len_nil_nd G D1 TyTwo eq_refl Hctx HD1)) as Htl0;
        unfold tm_subst0 in Htl0; rewrite !tm_subst_Tal2Bin in Htl0; cbn [tm_subst scons] in Htl0.
      pose proof (ipv_eq_trans _ _ _ _ _ _ Htl0 (tal2bin_zero_nd G D1 Hctx HD1)) as Htal_nil.
      apply ND_AndI.
      + exact (ipv_eq_trans _ _ _ _ _ _ Hc_nil (ipv_eq_sym _ _ _ _ _ Htal_nil)).
      + assert (Hfn : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
          by (eapply T_Norm; apply T_Var; [exact Hc1 | reflexivity]).
        pose proof (ipv_eq_cong G D1 TyW2 TyN1 _ _ _ Hfn Htal_nil) as Hnt;
          unfold tm_subst0 in Hnt; cbn [tm_subst scons] in Hnt.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnt | apply sub_refl_nd; [reflexivity | exact HD1 | eapply T_Norm; exact Hnil]].
    - (* Step v = b :: v' *)
      set (G2 := TyW2 :: TyTwo :: G).
      assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
      assert (Hv' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hb : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
      set (w2 := tm_shift (tm_shift w)).
      assert (Hw2 : has_type G2 w2 TyW2) by (do 2 (apply has_type_weaken; [reflexivity |]); exact Hw).
      set (bv' := TmCons TyTwo (TmVar 1) (TmVar 0)).
      assert (Hbv' : has_type G2 bv' TyW2) by (apply has_type_Cons; auto).
      set (D_ih := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD_ih : Forall (wf_fm G2) D_ih).
      { constructor.
        - apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|j] a Hj; exact Hj.
        - do 2 (apply Forall_map_fm_shift; [reflexivity |]); exact HDel. }
      assert (Hgoal_eq :
        fm_subst (scons bv' (fun i => TmVar (S (S i)))) phi =
        FmImp (FmSub TyW2 TyW2 bv' w2)
          (FmAnd (FmEq TyW2 (TmListCata TyTwo TyW2 bv' (TmNil TyTwo) g_cons w2)
                            (TmTal2Bin (TmListLen TyTwo bv')))
                 (FmSub TyN1 TyN1 (TmNorm (TmTal2Bin (TmListLen TyTwo bv'))) (TmNorm bv')))).
      { unfold phi, cata_v, tal_v, g_cons, w1, w2;
          cbn [fm_subst tm_subst scons];
          rewrite !tm_subst_ListCata, !tm_subst_Tal2Bin, !tm_subst_ListLen, ?tm_subst_Norm,
                  !tm_subst_DyadicSucc, !tm_subst_Nil;
          cbn [tm_subst up_tm scons].
        replace (tm_subst (scons bv' (fun i => TmVar (S (S i)))) (tm_shift w))
          with (tm_shift (tm_shift w))
          by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, (tm_ren_as_subst_local (fun i => S (S i)) w); reflexivity).
        reflexivity. }
      rewrite Hgoal_eq.
      apply ND_ImpI; [apply WF_Sub; [exact Hbv' | exact Hw2] |].
      set (D2 := FmSub TyW2 TyW2 bv' w2 :: D_ih).
      assert (HD2 : Forall (wf_fm G2) D2) by (constructor; [apply WF_Sub; auto | exact HD_ih]).
      assert (HIH_imp : muIPV_nd G2 D2
        (FmImp (FmSub TyW2 TyW2 (TmVar 0) w2)
          (FmAnd (FmEq TyW2 (TmListCata TyTwo TyW2 (TmVar 0) (TmNil TyTwo) g_cons w2)
                            (TmTal2Bin (TmListLen TyTwo (TmVar 0))))
                 (FmSub TyN1 TyN1 (TmNorm (TmTal2Bin (TmListLen TyTwo (TmVar 0)))) (TmNorm (TmVar 0)))))).
      { assert (H0 : muIPV_nd G2 D2 (fm_ren (up_ren S) phi))
          by (apply ND_Hyp; [exact Hc2 | exact HD2 | right; left; reflexivity]).
        replace (FmImp (FmSub TyW2 TyW2 (TmVar 0) w2)
                  (FmAnd (FmEq TyW2 (TmListCata TyTwo TyW2 (TmVar 0) (TmNil TyTwo) g_cons w2)
                                    (TmTal2Bin (TmListLen TyTwo (TmVar 0))))
                         (FmSub TyN1 TyN1 (TmNorm (TmTal2Bin (TmListLen TyTwo (TmVar 0)))) (TmNorm (TmVar 0)))))
          with (fm_ren (up_ren S) phi); [exact H0 |].
        unfold phi, cata_v, tal_v, g_cons, w1, w2; cbn [fm_ren tm_ren up_ren];
          rewrite !tm_ren_ListCata, !tm_ren_Tal2Bin, !tm_ren_ListLen, !tm_ren_DyadicSucc, !tm_ren_Nil;
          cbn [tm_ren up_ren].
        replace (tm_ren (up_ren S) (tm_shift w)) with (tm_shift (tm_shift w))
          by (unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
        reflexivity. }
      assert (Hv'_sub_w2 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) w2))
        by (eapply ipv_sub_trans;
              [ apply tl_sub_cons_nd; [exact HD2 | exact Hb | exact Hv']
              | apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity] ]).
      pose proof (ND_ImpE _ _ _ _ _ _ HIH_imp Hv'_sub_w2) as HIH.
      set (r := TmListCata TyTwo TyW2 (TmVar 0) (TmNil TyTwo) g_cons w2).
      set (tv' := TmTal2Bin (TmListLen TyTwo (TmVar 0))).
      assert (Hr_t : has_type G2 r TyW2)
        by (eapply has_type_ListCata; [reflexivity | reflexivity | exact Hv' | apply has_type_Nil; auto | apply Hg_cons; exact Hc2 | exact Hw2]).
      assert (Htv'_t : has_type G2 tv' TyW2) by (apply has_type_Tal2Bin, has_type_ListLen; exact Hv').
      (* Evaluate tm_subst0 (TmPair b r) g_cons = TmDyadicSucc (TmSnd (TmPair b r)) = TmDyadicSucc r *)
      assert (Hg_pair : muIPV_nd G2 D2 (FmEq TyW2 (tm_subst0 (TmPair (TmVar 1) r) g_cons) (TmDyadicSucc r))).
      { unfold g_cons, tm_subst0; rewrite tm_subst_DyadicSucc; cbn [tm_subst scons].
        assert (Hfd : has_type (TyW2 :: G2) (TmDyadicSucc (TmVar 0)) TyW2)
          by (apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (ipv_eq_cong G2 D2 TyW2 TyW2 _ _ _ Hfd
                      (ND_Ax _ _ G2 D2 _ HD2 (Ax_D2_Snd Intuitionistic G2 TyTwo TyW2 (TmVar 1) r Hb Hr_t))) as Hc;
          unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicSucc in Hc; cbn [tm_subst scons] in Hc; exact Hc. }
      assert (Hfd : has_type (TyW2 :: G2) (TmDyadicSucc (TmVar 0)) TyW2)
        by (apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (ipv_eq_cong G2 D2 TyW2 TyW2 _ _ _ Hfd (ND_AndE1 _ _ _ _ _ _ HIH)) as Hds_eq;
        unfold tm_subst0 in Hds_eq; rewrite !tm_subst_DyadicSucc in Hds_eq; cbn [tm_subst scons] in Hds_eq.
      pose proof (ipv_eq_trans _ _ _ _ _ _ Hg_pair Hds_eq) as Hgp_tv.
      (* Bound ||TmDyadicSucc tv'|| <= 5 + ||tv'|| <= 5 + ||v'|| = ||b :: v'|| *)
      assert (Hnorm_ds_bv : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmDyadicSucc tv')) (TmNorm bv'))).
      { eapply ipv_sub_trans; [apply dyadic_succ_norm_le_nd; [exact HD2 | exact Htv'_t] |].
        eapply ipv_sub_eq_r; [apply ipv_eq_sym, norm_ConsW2_eq_nd; [exact HD2 | exact Hb | exact Hv'] |].
        pose proof (ipv_inst3 G2 D2 TyN1 TyN1 TyN1 (nat_tally 5) (TmNorm tv') (TmNorm (TmVar 0)) _ HD2
                      (has_type_nat_tally 5 G2 Hc2) (T_Norm _ _ _ Htv'_t) (T_Norm _ _ _ Hv') add_le_mono_l_prv) as Hmono;
          cbn [fm_subst tm_subst scons] in Hmono.
        exact (ND_ImpE _ _ _ _ _ _ Hmono (ND_AndE2 _ _ _ _ _ _ HIH)). }
      assert (Hfn : has_type (TyW2 :: G2) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (ipv_eq_cong G2 D2 TyW2 TyN1 _ _ _ Hfn Hgp_tv) as Hn_gp;
        unfold tm_subst0 in Hn_gp; cbn [tm_subst scons] in Hn_gp.
      assert (Hguard : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair (TmVar 1) r) g_cons)) (TmNorm w2))).
      { eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_gp |].
        eapply ipv_sub_trans; [exact Hnorm_ds_bv |].
        exact (ipv_norm_mono _ _ _ _ _ _ (ND_Hyp _ _ G2 D2 _ Hc2 HD2 (or_introl eq_refl))). }
      pose proof (list_cata_beta_cons_nd G2 D2 TyTwo TyW2 TyW2 (TmNil TyTwo) g_cons w2 (TmVar 1) (TmVar 0)
                    eq_refl eq_refl HD2 (has_type_Nil G2 TyTwo eq_refl Hc2) (Hg_cons G2 Hc2) Hw2 Hb Hv' Hguard) as Hc_cons;
        fold bv' r in Hc_cons.
      assert (Hft : has_type (TyN1 :: G2) (TmTal2Bin (TmVar 0)) TyW2)
        by (apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (ipv_eq_cong G2 D2 TyN1 TyW2 _ _ _ Hft (list_len_cons_nd G2 D2 TyTwo (TmVar 1) (TmVar 0) HD2 Hb Hv')) as Htl_c;
        unfold tm_subst0 in Htl_c; rewrite !tm_subst_Tal2Bin in Htl_c; cbn [tm_subst scons] in Htl_c.
      pose proof (ipv_eq_trans _ _ _ _ _ _ Htl_c (tal2bin_succ_nd G2 D2 _ HD2 (has_type_ListLen _ _ _ Hv'))) as Htal_bv';
        fold bv' tv' in Htal_bv'.
      apply ND_AndI.
      + exact (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_trans _ _ _ _ _ _ Hc_cons Hgp_tv) (ipv_eq_sym _ _ _ _ _ Htal_bv')).
      + pose proof (ipv_eq_cong G2 D2 TyW2 TyN1 _ _ _ Hfn Htal_bv') as Hn_tb;
          unfold tm_subst0 in Hn_tb; cbn [tm_subst scons] in Hn_tb.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_tb | exact Hnorm_ds_bv]. }
  unfold phi, cata_v, tal_v, g_cons, w1, fm_subst0 in Hind;
    cbn [fm_subst tm_subst scons] in Hind;
    rewrite !tm_subst_ListCata, !tm_subst_Tal2Bin, !tm_subst_ListLen, ?tm_subst_Norm,
            !tm_subst_DyadicSucc, !tm_subst_Nil, !tm_subst_scons_shift in Hind;
    cbn [tm_subst up_tm scons] in Hind.
  exact (ND_AndE1 _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hind (sub_refl_nd TyW2 G Delta w eq_refl HDel Hw))).
Qed.

(** Default-padded list head [TmHeadDef rho d ell : rho] and [TmDropList] lookup completeness *)

Definition TmHeadDef (rho : ty) (d ell : tm) : tm :=
  TmCase (TmOut ell) (tm_shift d) (TmFst (TmVar 0)).

Lemma has_type_HeadDef : forall G rho d ell,
  is_closed rho = true ->
  has_type G d rho ->
  has_type G ell (TyList rho) ->
  has_type G (TmHeadDef rho d ell) rho.
Proof.
  intros G rho d ell Hrho Hd Hell.
  pose proof (has_type_wf_ctx _ _ _ Hd) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (HcPL : is_closed (TyProd rho (TyList rho)) = true) by (apply is_closed_Prod; auto).
  unfold TmHeadDef; eapply T_Case with (sigma := TyOne) (tau := TyProd rho (TyList rho)).
  - rewrite <- (unfold_mu_FList rho); apply T_Out; exact Hell.
  - apply has_type_weaken; [reflexivity | exact Hd].
  - eapply T_Fst; apply T_Var; [apply wf_ctx_cons; [exact HcPL | exact Hctx] | reflexivity].
Qed.

Lemma tm_ren_HeadDef : forall xi rho d ell,
  tm_ren xi (TmHeadDef rho d ell) = TmHeadDef rho (tm_ren xi d) (tm_ren xi ell).
Proof.
  intros xi rho d ell; unfold TmHeadDef, tm_shift; cbn [tm_ren];
    rewrite !tm_ren_comp; f_equal; apply tm_ren_ext; intro i; reflexivity.
Qed.

Lemma tm_subst_HeadDef : forall sub rho d ell,
  tm_subst sub (TmHeadDef rho d ell) = TmHeadDef rho (tm_subst sub d) (tm_subst sub ell).
Proof.
  intros sub rho d ell; unfold TmHeadDef, tm_shift; cbn [tm_subst]; f_equal.
  rewrite tm_subst_ren, tm_ren_subst; apply tm_subst_ext; intro i; reflexivity.
Qed.

Lemma head_def_cons_nd : forall G Delta rho d a w,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G d rho ->
  has_type G a rho ->
  has_type G w (TyList rho) ->
  muIPV_nd G Delta (FmEq rho (TmHeadDef rho d (TmCons rho a w)) a).
Proof.
  intros G Delta rho d a w Hrho HDel Hd Ha Hw.
  pose proof (has_type_wf_ctx _ _ _ Hd) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (HcPL : is_closed (TyProd rho (TyList rho)) = true) by (apply is_closed_Prod; auto).
  set (pw := TmPair a w).
  assert (Hpw : has_type G pw (TyProd rho (TyList rho))) by (apply T_Pair; auto).
  assert (Hout : muIPV_nd G Delta
    (FmEq (unfold_mu (FList rho)) (TmOut (TmCons rho a w)) (TmInr TyOne (TyProd rho (TyList rho)) pw))).
  { apply ND_Ax; [exact HDel | apply Ax_D4_Beta; [exact HcL |]].
    rewrite (unfold_mu_FList rho); apply T_Inr; [reflexivity | exact Hpw]. }
  assert (Hfc : has_type (unfold_mu (FList rho) :: G)
                  (TmCase (TmVar 0) (tm_shift (tm_shift d)) (TmFst (TmVar 0))) rho).
  { assert (Hcu : is_closed (unfold_mu (FList rho)) = true) by (rewrite (unfold_mu_FList rho); apply is_closed_Sum; [reflexivity | exact HcPL]).
    eapply T_Case with (sigma := TyOne) (tau := TyProd rho (TyList rho)).
    - rewrite <- (unfold_mu_FList rho); apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
    - do 2 (apply has_type_weaken; [assumption || reflexivity |]); exact Hd.
    - eapply T_Fst; apply T_Var; [apply wf_ctx_cons; [exact HcPL | apply wf_ctx_cons; auto] | reflexivity]. }
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfc Hout) as Hc1;
    unfold tm_subst0 in Hc1; cbn [tm_subst up_tm scons] in Hc1.
  replace (tm_subst (up_tm (scons (TmOut (TmCons rho a w)) TmVar)) (tm_shift (tm_shift d))) with (tm_shift d) in Hc1
    by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
  replace (tm_subst (up_tm (scons (TmInr TyOne (TyProd rho (TyList rho)) pw) TmVar)) (tm_shift (tm_shift d))) with (tm_shift d) in Hc1
    by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
  fold (TmHeadDef rho d (TmCons rho a w)) in Hc1.
  pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
                (Ax_D3_BetaR Intuitionistic G TyOne (TyProd rho (TyList rho)) rho pw (tm_shift d) (TmFst (TmVar 0))
                   eq_refl Hpw (has_type_weaken G TyOne d rho eq_refl Hd)
                   (T_Fst _ (TmVar 0) rho (TyList rho) (T_Var _ 0 _ (wf_ctx_cons _ _ HcPL Hctx) eq_refl)))) as Hc2;
    unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2.
  pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
                (Ax_D2_Fst Intuitionistic G rho (TyList rho) a w Ha Hw)) as Hc3.
  exact (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_trans _ _ _ _ _ _ Hc1 Hc2) Hc3).
Qed.

Lemma drop_list_cons_succ_nd : forall G Delta rho a w k,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G a rho ->
  has_type G w (TyList rho) ->
  has_type G k TyN1 ->
  muIPV_nd G Delta
    (FmEq (TyList rho) (TmDropList rho (TmCons rho a w) (TmSucc k)) (TmDropList rho w k)).
Proof.
  intros G Delta rho a w k Hrho HDel Ha Hw Hk.
  pose proof (has_type_wf_ctx _ _ _ Hk) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (a1 := tm_shift a); set (w1 := tm_shift w).
  assert (Ha1 : has_type (TyN1 :: G) a1 rho) by (apply has_type_weaken; [reflexivity | exact Ha]).
  assert (Hw1 : has_type (TyN1 :: G) w1 (TyList rho)) by (apply has_type_weaken; [reflexivity | exact Hw]).
  assert (Hv0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmEq (TyList rho) (TmDropList rho (TmCons rho a1 w1) (TmSucc (TmVar 0))) (TmDropList rho w1 (TmVar 0))).
  assert (Hwphi : wf_fm (TyN1 :: G) phi)
    by (unfold phi; apply WF_Eq; apply has_type_DropList; auto using has_type_Cons, has_type_Succ).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 k phi)).
  { apply (ipv_n1_ind_nd G Delta k phi HDel Hk Hwphi (D0_Eq _ _ _)).
    - unfold phi, a1, w1, fm_subst0; cbn [fm_subst tm_subst scons];
        rewrite !tm_subst_DropList, !tm_subst_Cons, !tm_subst_scons_shift; cbn [tm_subst scons].
      pose proof (drop_list_succ_nd G Delta rho (TmCons rho a w) TmZeroN1 Hrho HDel
                    (has_type_Cons _ _ _ _ Ha Hw) (has_type_ZeroN1 G Hctx)) as Hs0.
      assert (Hft : has_type (TyList rho :: G) (TmTailList rho (TmVar 0)) (TyList rho))
        by (apply has_type_TailList; [exact Hrho | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hft
                    (drop_list_zero_nd G Delta rho (TmCons rho a w) Hrho HDel (has_type_Cons _ _ _ _ Ha Hw))) as Htl0;
        unfold tm_subst0 in Htl0; rewrite !tm_subst_TailList in Htl0; cbn [tm_subst scons] in Htl0.
      pose proof (tail_list_cons_nd G Delta rho a w Hrho HDel Ha Hw) as Htl_c.
      pose proof (drop_list_zero_nd G Delta rho w Hrho HDel Hw) as Hd0.
      exact (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_trans _ _ _ _ _ _ Hs0 (ipv_eq_trans _ _ _ _ _ _ Htl0 Htl_c))
               (ipv_eq_sym _ _ _ _ _ Hd0)).
    - set (G1 := TyN1 :: G); set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [exact Hwphi | apply Forall_map_fm_shift; auto]).
      replace (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi)
        with (FmEq (TyList rho)
                (TmDropList rho (TmCons rho a1 w1) (TmSucc (TmSucc (TmVar 0))))
                (TmDropList rho w1 (TmSucc (TmVar 0)))).
      2: { unfold phi; cbn [fm_subst tm_subst scons]; rewrite !tm_subst_DropList, !tm_subst_Cons; cbn [tm_subst scons].
           replace (tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) a1) with a1
             by (symmetry; unfold a1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           replace (tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) w1) with w1
             by (symmetry; unfold w1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           reflexivity. }
      pose proof (drop_list_succ_nd G1 D1 rho (TmCons rho a1 w1) (TmSucc (TmVar 0)) Hrho HD1
                    (has_type_Cons _ _ _ _ Ha1 Hw1) (has_type_Succ _ _ Hv0)) as Hl.
      assert (Hft : has_type (TyList rho :: G1) (TmTailList rho (TmVar 0)) (TyList rho))
        by (apply has_type_TailList; [exact Hrho | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hft (ND_Hyp _ _ G1 D1 phi Hc1 HD1 (or_introl eq_refl))) as Hmid;
        unfold tm_subst0 in Hmid; rewrite !tm_subst_TailList in Hmid; cbn [tm_subst scons] in Hmid.
      pose proof (drop_list_succ_nd G1 D1 rho w1 (TmVar 0) Hrho HD1 Hw1 Hv0) as Hr.
      exact (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_trans _ _ _ _ _ _ Hl Hmid) (ipv_eq_sym _ _ _ _ _ Hr)). }
  unfold phi, a1, w1, fm_subst0 in Hprv; cbn [fm_subst tm_subst scons] in Hprv;
    rewrite !tm_subst_DropList, !tm_subst_Cons, !tm_subst_scons_shift in Hprv; cbn [tm_subst scons] in Hprv;
    exact Hprv.
Qed.

Lemma memList_to_drop_head_nd : forall rho G Delta d x ell,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G d rho ->
  has_type G x rho ->
  has_type G ell (TyList rho) ->
  muIPV_nd G Delta
    (FmImp (FmEq TyTwo (TmMemList rho x ell) TmTrue)
           (FmBExistsSub TyN1 TyN1 (TmListLen rho ell)
             (FmEq rho (TmHeadDef rho (tm_shift d) (TmDropList rho (tm_shift ell) (TmVar 0))) (tm_shift x)))).
Proof.
  intros rho G Delta d x ell Hrho HDel Hd Hx Hell.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (Hc1 : wf_ctx (TyList rho :: G) = true) by (apply wf_ctx_cons; [exact HcL | exact Hctx]).
  set (d1 := tm_shift d); set (x1 := tm_shift x).
  assert (Hd1 : has_type (TyList rho :: G) d1 rho) by (apply has_type_weaken; [exact HcL | exact Hd]).
  assert (Hx1 : has_type (TyList rho :: G) x1 rho) by (apply has_type_weaken; [exact HcL | exact Hx]).
  assert (Hv0 : has_type (TyList rho :: G) (TmVar 0) (TyList rho)) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi :=
    FmImp (FmEq TyTwo (TmMemList rho x1 (TmVar 0)) TmTrue)
          (FmBExistsSub TyN1 TyN1 (TmListLen rho (TmVar 0))
            (FmEq rho (TmHeadDef rho (tm_shift d1) (TmDropList rho (TmVar 1) (TmVar 0))) (tm_shift x1)))).
  assert (Hwphi : wf_fm (TyList rho :: G) phi).
  { unfold phi; apply WF_Imp.
    - apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hc1].
    - eapply wf_fm_BExistsSub; [reflexivity | apply has_type_ListLen; exact Hv0 |].
      assert (Hc2 : wf_ctx (TyN1 :: TyList rho :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc1]).
      apply WF_Eq;
        [ apply has_type_HeadDef;
            [ exact Hrho
            | apply has_type_weaken; [reflexivity | exact Hd1]
            | apply has_type_DropList; [exact Hrho | apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]] ]
        | apply has_type_weaken; [reflexivity | exact Hx1] ]. }
  assert (HD0 : is_Delta0 phi)
    by (apply D0_Imp; [apply D0_Eq | apply D0_BExistsSub; apply D0_Eq]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 ell phi)).
  { apply (ipv_list_ind_nd G Delta rho ell phi Hrho HDel Hell Hwphi HD0).
    - (* Base ell = [] *)
      unfold phi, d1, x1, fm_subst0; cbn [fm_subst]; rewrite fm_subst_BExistsSub;
        cbn [fm_subst tm_subst scons];
        rewrite (tm_subst_MemList rho _ _ _ Hrho), !tm_subst_ListLen, !tm_subst_HeadDef,
                !tm_subst_DropList, ?tm_subst_Nil, ?tm_subst_scons_shift;
        cbn [tm_subst up_tm scons]; rewrite ?tm_subst_Nil.
      replace (tm_subst (up_tm (scons (TmNil rho) TmVar)) (tm_shift (tm_shift d))) with (tm_shift d)
        by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
      replace (tm_subst (up_tm (scons (TmNil rho) TmVar)) (tm_shift (tm_shift x))) with (tm_shift x)
        by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
      assert (Hnil : has_type G (TmNil rho) (TyList rho)) by (apply has_type_Nil; auto).
      assert (HwConcl : wf_fm G
        (FmBExistsSub TyN1 TyN1 (TmListLen rho (TmNil rho))
          (FmEq rho (TmHeadDef rho (tm_shift d) (TmDropList rho (TmNil rho) (TmVar 0))) (tm_shift x)))).
      { eapply wf_fm_BExistsSub; [reflexivity | apply has_type_ListLen; exact Hnil |].
        apply WF_Eq;
          [ apply has_type_HeadDef; [exact Hrho | apply has_type_weaken; [reflexivity | exact Hd] | apply has_type_DropList; [exact Hrho | rewrite <- (tm_subst_Nil (fun i => TmVar (S i))); change (tm_subst (fun i => TmVar (S i)) (TmNil rho)) with (tm_ren S (TmNil rho)); apply has_type_weaken; [reflexivity | exact Hnil] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]
          | apply has_type_weaken; [reflexivity | exact Hx] ]. }
      apply ND_ImpI; [apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hctx] |].
      set (D1 := FmEq TyTwo (TmMemList rho x (TmNil rho)) TmTrue :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hctx] | exact HDel]).
      apply ND_BotE; [exact HwConcl |].
      eapply nd_not_elim;
        [ apply false_neq_true_nd; [exact Hctx | exact HD1]
        | exact (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_sym _ _ _ _ _ (memList_nil_nd rho G D1 x Hrho HD1 Hx))
                   (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) ].
    - (* Step ell = a :: w *)
      set (G2 := TyList rho :: rho :: G).
      assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [exact HcL | apply wf_ctx_cons; [exact Hrho | exact Hctx]]).
      assert (Hw : has_type G2 (TmVar 0) (TyList rho)) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Ha : has_type G2 (TmVar 1) rho) by (apply T_Var; [exact Hc2 | reflexivity]).
      set (d2 := tm_shift (tm_shift d)); set (x2 := tm_shift (tm_shift x)).
      assert (Hd2 : has_type G2 d2 rho) by (apply has_type_weaken; [exact HcL | apply has_type_weaken; [exact Hrho | exact Hd]]).
      assert (Hx2 : has_type G2 x2 rho) by (apply has_type_weaken; [exact HcL | apply has_type_weaken; [exact Hrho | exact Hx]]).
      set (aw := TmCons rho (TmVar 1) (TmVar 0)).
      assert (Haw : has_type G2 aw (TyList rho)) by (apply has_type_Cons; auto).
      set (D_ih := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD_ih : Forall (wf_fm G2) D_ih).
      { constructor.
        - apply (wf_fm_ren (TyList rho :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|j] ty Hj; exact Hj.
        - apply Forall_map_fm_shift; [exact HcL | apply Forall_map_fm_shift; [exact Hrho | exact HDel]]. }
      assert (Hgoal_eq :
        fm_subst (scons aw (fun i => TmVar (S (S i)))) phi =
        FmImp (FmEq TyTwo (TmMemList rho x2 aw) TmTrue)
          (FmBExistsSub TyN1 TyN1 (TmListLen rho aw)
            (FmEq rho (TmHeadDef rho (tm_shift d2) (TmDropList rho (tm_shift aw) (TmVar 0))) (tm_shift x2)))).
      { unfold phi, d1, x1, d2, x2; cbn [fm_subst]; rewrite fm_subst_BExistsSub;
          cbn [fm_subst tm_subst scons];
          rewrite (tm_subst_MemList rho _ _ _ Hrho), !tm_subst_ListLen, !tm_subst_HeadDef,
                  !tm_subst_DropList, ?tm_subst_True;
          cbn [tm_subst up_tm scons].
        replace (tm_subst (scons aw (fun i => TmVar (S (S i)))) (tm_shift x)) with (tm_shift (tm_shift x))
          by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, (tm_ren_as_subst_local (fun i => S (S i)) x); reflexivity).
        replace (tm_subst (up_tm (scons aw (fun i => TmVar (S (S i))))) (tm_shift (tm_shift d))) with (tm_shift (tm_shift (tm_shift d)))
          by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, (tm_ren_as_subst_local (fun i => S (S (S i))) d); apply tm_subst_ext; intro i; reflexivity).
        replace (tm_subst (up_tm (scons aw (fun i => TmVar (S (S i))))) (tm_shift (tm_shift x))) with (tm_shift (tm_shift (tm_shift x)))
          by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, (tm_ren_as_subst_local (fun i => S (S (S i))) x); apply tm_subst_ext; intro i; reflexivity).
        reflexivity. }
      rewrite Hgoal_eq.
      set (Body := FmEq rho (TmHeadDef rho (tm_shift d2) (TmDropList rho (tm_shift aw) (TmVar 0))) (tm_shift x2)).
      assert (HwBody : wf_fm (TyN1 :: G2) Body).
      { unfold Body; apply WF_Eq;
          [ apply has_type_HeadDef; [exact Hrho | apply has_type_weaken; [reflexivity | exact Hd2] | apply has_type_DropList; [exact Hrho | apply has_type_weaken; [reflexivity | exact Haw] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]
          | apply has_type_weaken; [reflexivity | exact Hx2] ]. }
      set (GoalEx := FmBExistsSub TyN1 TyN1 (TmListLen rho aw) Body).
      assert (HwGoalEx : wf_fm G2 GoalEx)
        by (eapply wf_fm_BExistsSub; [reflexivity | apply has_type_ListLen; exact Haw | exact HwBody]).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hc2] |].
      set (D2 := FmEq TyTwo (TmMemList rho x2 aw) TmTrue :: D_ih).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hc2] | exact HD_ih]).
      pose proof (ipv_eq_trans _ _ _ _ _ _
                    (ipv_eq_sym _ _ _ _ _ (memList_cons_nd rho G2 D2 x2 (TmVar 1) (TmVar 0) Hrho HD2 Hx2 Ha Hw))
                    (ND_Hyp _ _ G2 D2 _ Hc2 HD2 (or_introl eq_refl))) as Hor_tt.
      pose proof (nd_iff_l _ _ _ _ _ _
                    (orB_true_iff_nd G2 D2 (eq_tm rho x2 (TmVar 1)) (TmMemList rho x2 (TmVar 0)) HD2
                       (has_type_eq_tm rho G2 x2 (TmVar 1) Hrho Hx2 Ha)
                       (has_type_MemList rho G2 x2 (TmVar 0) Hrho Hx2 Hw))
                    Hor_tt) as Hor_split.
      eapply ND_OrE; [exact Hor_split | |].
      + (* Head match: x2 = a, witness k := 0 *)
        set (D3 := FmEq TyTwo (eq_tm rho x2 (TmVar 1)) TmTrue :: D2).
        assert (HD3 : Forall (wf_fm G2) D3)
          by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; exact Hc2] | exact HD2]).
        pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd rho G2 D3 x2 (TmVar 1) Hrho HD3 Hx2 Ha)
                      (ND_Hyp _ _ G2 D3 _ Hc2 HD3 (or_introl eq_refl))) as Hx_eq_a.
        apply (ipv_bexists_sub_intro G2 D3 TyN1 TyN1 TmZeroN1 (TmListLen rho aw) Body
                 HwBody (has_type_ZeroN1 G2 Hc2) (has_type_ListLen _ _ _ Haw)).
        * eapply ipv_sub_eq_r; [apply ipv_eq_sym, list_len_cons_nd; [exact HD3 | exact Ha | exact Hw] |].
          pose proof (ipv_inst1 G2 D3 TyN1 (TmListLen rho (TmVar 0)) _ HD3 (has_type_ListLen _ _ _ Hw) zero_le_prv) as Hz;
            cbn [fm_subst tm_subst scons] in Hz;
            exact ( ipv_sub_trans _ _ _ _ _ _ _ _ Hz (n_sub_succ_n_nd G2 D3 _ HD3 (has_type_ListLen _ _ _ Hw))).
        * unfold Body, fm_subst0; cbn [fm_subst tm_subst scons];
            rewrite !tm_subst_HeadDef, !tm_subst_DropList, !tm_subst_scons_shift; cbn [tm_subst scons].
          assert (Hfh : has_type (TyList rho :: G2) (TmHeadDef rho (tm_shift d2) (TmVar 0)) rho)
            by (apply has_type_HeadDef; [exact Hrho | apply has_type_weaken; [exact HcL | exact Hd2] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
          pose proof (ipv_eq_cong G2 D3 _ _ _ _ _ Hfh (drop_list_zero_nd G2 D3 rho aw Hrho HD3 Haw)) as Hh0;
            unfold tm_subst0 in Hh0; rewrite !tm_subst_HeadDef, !tm_subst_scons_shift in Hh0; cbn [tm_subst scons] in Hh0.
          exact (ipv_eq_trans _ _ _ _ _ _
                   (ipv_eq_trans _ _ _ _ _ _ Hh0 (head_def_cons_nd G2 D3 rho d2 (TmVar 1) (TmVar 0) Hrho HD3 Hd2 Ha Hw))
                   (ipv_eq_sym _ _ _ _ _ Hx_eq_a)).
      + (* Tail match: TmMemList rho x2 w = TmTrue, witness k := S k' *)
        set (D3 := FmEq TyTwo (TmMemList rho x2 (TmVar 0)) TmTrue :: D2).
        assert (HD3 : Forall (wf_fm G2) D3)
          by (constructor; [apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hc2] | exact HD2]).
        assert (HIH_imp : muIPV_nd G2 D3
          (FmImp (FmEq TyTwo (TmMemList rho x2 (TmVar 0)) TmTrue)
            (FmBExistsSub TyN1 TyN1 (TmListLen rho (TmVar 0))
              (FmEq rho (TmHeadDef rho (tm_shift d2) (TmDropList rho (TmVar 1) (TmVar 0))) (tm_shift x2))))).
        { assert (H0 : muIPV_nd G2 D3 (fm_ren (up_ren S) phi))
            by (apply ND_Hyp; [exact Hc2 | exact HD3 | right; right; left; reflexivity]).
          replace (FmImp (FmEq TyTwo (TmMemList rho x2 (TmVar 0)) TmTrue)
                    (FmBExistsSub TyN1 TyN1 (TmListLen rho (TmVar 0))
                      (FmEq rho (TmHeadDef rho (tm_shift d2) (TmDropList rho (TmVar 1) (TmVar 0))) (tm_shift x2))))
            with (fm_ren (up_ren S) phi); [exact H0 |].
          unfold phi, d1, x1, d2, x2; cbn [fm_ren]; rewrite fm_ren_BExistsSub; cbn [fm_ren tm_ren up_ren];
            rewrite (tm_ren_MemList rho _ _ _ Hrho), !tm_ren_ListLen, !tm_ren_HeadDef, !tm_ren_DropList;
            cbn [tm_ren up_ren].
          replace (tm_ren (up_ren S) (tm_shift x)) with (tm_shift (tm_shift x))
            by (unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
          replace (tm_ren (up_ren (up_ren S)) (tm_shift (tm_shift d))) with (tm_shift (tm_shift (tm_shift d)))
            by (unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
          replace (tm_ren (up_ren (up_ren S)) (tm_shift (tm_shift x))) with (tm_shift (tm_shift (tm_shift x)))
            by (unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
          reflexivity. }
        pose proof (ND_ImpE _ _ _ _ _ _ HIH_imp (ND_Hyp _ _ G2 D3 _ Hc2 HD3 (or_introl eq_refl))) as Hex_w.
        eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G2 D3 TyN1 TyN1 (TmListLen rho (TmVar 0)) _ GoalEx
                  HwGoalEx (has_type_ListLen _ _ _ Hw) Hex_w).
        set (G3 := TyN1 :: G2).
        assert (Hc3 : wf_ctx G3 = true) by (apply wf_ctx_cons; [reflexivity | exact Hc2]).
        assert (Hk' : has_type G3 (TmVar 0) TyN1) by (apply T_Var; [exact Hc3 | reflexivity]).
        assert (Hw3 : has_type G3 (TmVar 1) (TyList rho)) by (apply T_Var; [exact Hc3 | reflexivity]).
        assert (Ha3 : has_type G3 (TmVar 2) rho) by (apply T_Var; [exact Hc3 | reflexivity]).
        set (D4 := FmSub TyN1 TyN1 (TmVar 0) (tm_shift (TmListLen rho (TmVar 0))) ::
                   FmEq rho (TmHeadDef rho (tm_shift d2) (TmDropList rho (TmVar 1) (TmVar 0))) (tm_shift x2) ::
                   map fm_shift D3).
        assert (HD4 : Forall (wf_fm G3) D4).
        { constructor; [apply WF_Sub; [exact Hk' | apply has_type_weaken; [reflexivity | apply has_type_ListLen; exact Hw]] |].
          constructor;
            [ apply WF_Eq; [apply has_type_HeadDef; [exact Hrho | apply has_type_weaken; [reflexivity | exact Hd2] | apply has_type_DropList; auto] | apply has_type_weaken; [reflexivity | exact Hx2]]
            | apply Forall_map_fm_shift; auto ]. }
        assert (Hgoal_sh :
          fm_shift GoalEx =
          FmBExistsSub TyN1 TyN1 (tm_shift (TmListLen rho aw))
            (fm_ren (up_ren S) Body))
          by (unfold GoalEx, FmBExistsSub, fm_shift; cbn [fm_ren tm_ren up_ren];
                unfold tm_shift; rewrite !tm_ren_comp; reflexivity).
        rewrite Hgoal_sh.
        assert (HwBody_sh : wf_fm (TyN1 :: G3) (fm_ren (up_ren S) Body))
          by (apply (wf_fm_ren (TyN1 :: G2) (TyN1 :: G3) (up_ren S) Body HwBody (wf_ctx_cons TyN1 G3 eq_refl Hc3));
                intros [|j] ty Hj; exact Hj).
        apply (ipv_bexists_sub_intro G3 D4 TyN1 TyN1 (TmSucc (TmVar 0))
                 (tm_shift (TmListLen rho aw)) (fm_ren (up_ren S) Body)
                 HwBody_sh (has_type_Succ _ _ Hk') (has_type_weaken G2 TyN1 _ _ eq_refl (has_type_ListLen _ _ _ Haw))).
        * unfold aw, tm_shift; rewrite !tm_ren_ListLen, !tm_ren_Cons; cbn [tm_ren].
          eapply ipv_sub_eq_r; [apply ipv_eq_sym, list_len_cons_nd; [exact HD4 | exact Ha3 | exact Hw3] |].
          exact (ND_ImpE _ _ _ _ _ _
                   (succ_sub_mono_nd G3 D4 (TmVar 0) (TmListLen rho (TmVar 1)) HD4 Hk' (has_type_ListLen _ _ _ Hw3))
                   (ND_Hyp _ _ G3 D4 _ Hc3 HD4 (or_introl eq_refl))).
        * unfold Body, fm_subst0; rewrite fm_subst_ren;
            replace (fm_subst (fun x0 => scons (TmSucc (TmVar 0)) TmVar (up_ren S x0))
                      (FmEq rho (TmHeadDef rho (tm_shift d2) (TmDropList rho (tm_shift aw) (TmVar 0))) (tm_shift x2)))
              with (FmEq rho (TmHeadDef rho (tm_shift d2) (TmDropList rho (tm_shift aw) (TmSucc (TmVar 0)))) (tm_shift x2)).
          2: { cbn [fm_subst tm_subst up_ren scons]; rewrite !tm_subst_HeadDef, !tm_subst_DropList; cbn [tm_subst scons].
               replace (tm_subst (fun x0 => scons (TmSucc (TmVar 0)) TmVar (up_ren S x0)) (tm_shift d2)) with (tm_shift d2)
                 by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, (tm_ren_as_subst_local S d2); reflexivity).
               replace (tm_subst (fun x0 => scons (TmSucc (TmVar 0)) TmVar (up_ren S x0)) (tm_shift aw)) with (tm_shift aw)
                 by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, (tm_ren_as_subst_local S aw); reflexivity).
               replace (tm_subst (fun x0 => scons (TmSucc (TmVar 0)) TmVar (up_ren S x0)) (tm_shift x2)) with (tm_shift x2)
                 by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, (tm_ren_as_subst_local S x2); reflexivity).
               reflexivity. }
          unfold aw; change (tm_shift (TmCons rho (TmVar 1) (TmVar 0))) with (TmCons rho (TmVar 2) (TmVar 1)).
          assert (Hfh : has_type (TyList rho :: G3) (TmHeadDef rho (tm_shift (tm_shift d2)) (TmVar 0)) rho)
            by (apply has_type_HeadDef; [exact Hrho | apply has_type_weaken; [exact HcL | apply has_type_weaken; [reflexivity | exact Hd2]] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
          pose proof (ipv_eq_cong G3 D4 _ _ _ _ _ Hfh
                        (drop_list_cons_succ_nd G3 D4 rho (TmVar 2) (TmVar 1) (TmVar 0) Hrho HD4 Ha3 Hw3 Hk')) as Hcs;
            unfold tm_subst0 in Hcs; rewrite !tm_subst_HeadDef, !tm_subst_scons_shift in Hcs; cbn [tm_subst scons] in Hcs.
          exact (ipv_eq_trans _ _ _ _ _ _ Hcs (ND_Hyp _ _ G3 D4 _ Hc3 HD4 (or_intror (or_introl eq_refl)))). }
  unfold phi, d1, x1, fm_subst0 in Hprv; cbn [fm_subst] in Hprv; rewrite fm_subst_BExistsSub in Hprv;
    cbn [fm_subst tm_subst scons] in Hprv;
    rewrite (tm_subst_MemList rho _ _ _ Hrho), !tm_subst_ListLen, !tm_subst_HeadDef,
            !tm_subst_DropList, ?tm_subst_scons_shift in Hprv;
    cbn [tm_subst up_tm scons] in Hprv.
  replace (tm_subst (up_tm (scons ell TmVar)) (tm_shift (tm_shift d))) with (tm_shift d) in Hprv
    by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
  replace (tm_subst (up_tm (scons ell TmVar)) (tm_shift (tm_shift x))) with (tm_shift x) in Hprv
    by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
  exact Hprv.
Qed.

(* ========================================================================= *)
(** *** Substitution Closure of [is_pv_Delta0_b], [is_pv_Sigma_b], [is_pv_Pi_b] *)
(* ========================================================================= *)

Lemma pv1_fm_subst_PVLe : forall sub x y,
  pv1_fm_subst sub (PVLe x y) = PVLe (pv_tm_subst sub x) (pv_tm_subst sub y).
Proof. reflexivity. Qed.

Lemma pv1_fm_subst_PVLenLe : forall sub x y,
  pv1_fm_subst sub (PVLenLe x y) = PVLenLe (pv_tm_subst sub x) (pv_tm_subst sub y).
Proof. reflexivity. Qed.

Lemma pv1_fm_subst_PVSubW2 : forall sub x y,
  pv1_fm_subst sub (PVSubW2 x y) = PVSubW2 (pv_tm_subst sub x) (pv_tm_subst sub y).
Proof. reflexivity. Qed.

Lemma up_pv_tm_shift_comm : forall sub t,
  pv_tm_subst (up_pv_tm sub) (pv_tm_shift t) = pv_tm_shift (pv_tm_subst sub t).
Proof.
  intros sub t; unfold pv_tm_shift; rewrite pv_tm_subst_ren, pv_tm_ren_subst;
    apply pv_tm_subst_ext; intro i; reflexivity.
Qed.

Lemma is_pv_Delta0_b_subst : forall Phi sub,
  is_pv_Delta0_b Phi ->
  is_pv_Delta0_b (pv1_fm_subst sub Phi).
Proof.
  intros Phi sub H; revert sub; induction H; intro sub; simpl;
    try solve [constructor; auto].
  - rewrite up_pv_tm_shift_comm; exact (PVD0_SharpForall (pv_tm_subst sub s) _ (IHis_pv_Delta0_b (up_pv_tm sub))).
  - rewrite up_pv_tm_shift_comm; exact (PVD0_SharpExists (pv_tm_subst sub s) _ (IHis_pv_Delta0_b (up_pv_tm sub))).
  - rewrite up_pv_tm_shift_comm; exact (PVD0_SharpForallSub (pv_tm_subst sub s) _ (IHis_pv_Delta0_b (up_pv_tm sub))).
  - rewrite up_pv_tm_shift_comm; exact (PVD0_SharpExistsSub (pv_tm_subst sub s) _ (IHis_pv_Delta0_b (up_pv_tm sub))).
Qed.

Scheme is_pv_Sigma_b_mut := Induction for is_pv_Sigma_b Sort Prop
  with is_pv_Pi_b_mut    := Induction for is_pv_Pi_b    Sort Prop.

Combined Scheme is_pv_PH_b_mutind from is_pv_Sigma_b_mut, is_pv_Pi_b_mut.

Lemma is_pv_PH_b_subst :
  (forall i Phi, is_pv_Sigma_b i Phi -> forall sub, is_pv_Sigma_b i (pv1_fm_subst sub Phi)) /\
  (forall i Phi, is_pv_Pi_b i Phi    -> forall sub, is_pv_Pi_b i    (pv1_fm_subst sub Phi)).
Proof.
  apply is_pv_PH_b_mutind; intros; simpl;
    try solve [constructor; auto using is_pv_Delta0_b_subst];
    rewrite up_pv_tm_shift_comm;
    solve [ exact (PVSB_SharpForall i (pv_tm_subst sub s) _ (H (up_pv_tm sub)))
          | exact (PVSB_SharpExists i (pv_tm_subst sub s) _ (H (up_pv_tm sub)))
          | exact (PVSB_SharpForallSub i (pv_tm_subst sub s) _ (H (up_pv_tm sub)))
          | exact (PVSB_SharpExistsSub i (pv_tm_subst sub s) _ (H (up_pv_tm sub)))
          | exact (PVSB_BExistsLe i (pv_tm_subst sub t) _ (H (up_pv_tm sub)))
          | exact (PVSB_BExistsLen i (pv_tm_subst sub t) _ (H (up_pv_tm sub)))
          | exact (PVPB_SharpForall i (pv_tm_subst sub s) _ (H (up_pv_tm sub)))
          | exact (PVPB_SharpExists i (pv_tm_subst sub s) _ (H (up_pv_tm sub)))
          | exact (PVPB_SharpForallSub i (pv_tm_subst sub s) _ (H (up_pv_tm sub)))
          | exact (PVPB_SharpExistsSub i (pv_tm_subst sub s) _ (H (up_pv_tm sub)))
          | exact (PVPB_BForallLe i (pv_tm_subst sub t) _ (H (up_pv_tm sub)))
          | exact (PVPB_BForallLen i (pv_tm_subst sub t) _ (H (up_pv_tm sub))) ].
Qed.

Lemma is_pv_Delta0_b_pv_dom : forall tau w,
  is_pv_Delta0_b (pv_dom tau w).
Proof.
  intros tau w; unfold pv_dom.
  destruct (is_inhabited tau); simpl; [| apply PVD0_Bot].
  destruct (ty_eqb tau TyW2); apply PVD0_Eq.
Qed.

(* ========================================================================= *)
(** *** Theorem 7.10(b), Direction 1: [(-)^\circ] Maps [\Delta^b_0, \Sigma^b_i, \Pi^b_i]
        to [\Delta^\sqsubseteq_0, \Sigma^\prec_i, \Pi^\prec_i] in [\mu\mathsf{IPV}] *)
(* ========================================================================= *)

Lemma pv1_fm_to_fm_PVLe_iff_nd : forall m Delta x y,
  Forall (wf_fm (repeat TyW2 m)) Delta ->
  wf_pv_tm m x ->
  wf_pv_tm m y ->
  muIPV_nd (repeat TyW2 m) Delta
    (FmIff (pv1_fm_to_fm (PVLe x y))
           (FmDyadicLe (pv_tm_to_tm x) (pv_tm_to_tm y))).
Proof.
  intros m Delta x y HDel Hx Hy.
  pose proof (has_type_pv_tm_to_tm m x Hx) as Htx.
  pose proof (has_type_pv_tm_to_tm m y Hy) as Hty.
  assert (Hb : has_type (repeat TyW2 m) (TmDyadicLe (pv_tm_to_tm x) (pv_tm_to_tm y)) TyTwo)
    by (apply has_type_DyadicLe; auto).
  assert (Htt : has_type (repeat TyW2 m) TmTrue TyTwo) by (apply has_type_True, wf_ctx_repeat_W2).
  unfold PVLe, pv_dyadic_le, pv_w_tt; cbn [pv1_fm_to_fm pv_tm_to_tm map].
  rewrite !(tm_subst_tilde_enc_ap TyTwo _ _ eq_refl), !tm_subst_DyadicLe;
    cbn [tm_subst list_tm_subst nth].
  apply ipv_iff_intro.
  - apply WF_Eq; apply has_type_tilde_enc_ap; auto.
  - apply WF_Eq; auto.
  - apply (tilde_enc_injective_nd TyTwo _ _ _ _ eq_refl
             (Forall_cons _ (WF_Eq _ _ _ _ (has_type_tilde_enc_ap _ TyTwo _ eq_refl Hb) (has_type_tilde_enc_ap _ TyTwo _ eq_refl Htt)) HDel)
             Hb Htt
             (ND_Hyp _ _ _ _ _ (wf_ctx_repeat_W2 m)
                (Forall_cons _ (WF_Eq _ _ _ _ (has_type_tilde_enc_ap _ TyTwo _ eq_refl Hb) (has_type_tilde_enc_ap _ TyTwo _ eq_refl Htt)) HDel)
                (or_introl eq_refl))).
  - assert (Hf : has_type (TyTwo :: repeat TyW2 m) (tilde_enc_ap TyTwo (TmVar 0)) TyW2)
      by (apply has_type_tilde_enc_ap; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity]]).
    pose proof (ipv_eq_cong (repeat TyW2 m) (FmEq TyTwo (TmDyadicLe (pv_tm_to_tm x) (pv_tm_to_tm y)) TmTrue :: Delta)
                  TyTwo TyW2 _ _ _ Hf
                  (ND_Hyp _ _ _ _ _ (wf_ctx_repeat_W2 m)
                     (Forall_cons _ (WF_Eq _ _ _ _ Hb Htt) HDel) (or_introl eq_refl))) as Hc;
      unfold tm_subst0 in Hc; rewrite !(tm_subst_tilde_enc_ap TyTwo _ _ eq_refl) in Hc; cbn [tm_subst scons] in Hc; exact Hc.
Qed.

Lemma pv1_fm_to_fm_PVLenLe_iff_nd : forall m Delta x y,
  Forall (wf_fm (repeat TyW2 m)) Delta ->
  wf_pv_tm m x ->
  wf_pv_tm m y ->
  muIPV_nd (repeat TyW2 m) Delta
    (FmIff (pv1_fm_to_fm (PVLenLe x y))
           (FmPrec (pv_tm_to_tm x) (pv_tm_to_tm y))).
Proof.
  intros m Delta x y HDel Hx Hy.
  pose proof (has_type_pv_tm_to_tm m x Hx) as Htx.
  pose proof (has_type_pv_tm_to_tm m y Hy) as Hty.
  set (b := le_N1_tm (TmNorm (pv_tm_to_tm x)) (TmNorm (pv_tm_to_tm y))).
  assert (Hb : has_type (repeat TyW2 m) b TyTwo)
    by (apply has_type_le_N1_tm; eapply T_Norm; eauto).
  assert (Htt : has_type (repeat TyW2 m) TmTrue TyTwo) by (apply has_type_True, wf_ctx_repeat_W2).
  unfold PVLenLe, pv_len_le, pv_w_tt; cbn [pv1_fm_to_fm pv_tm_to_tm map].
  rewrite !(tm_subst_tilde_enc_ap TyTwo _ _ eq_refl), !tm_subst_le_N1_tm, ?tm_subst_Norm;
    cbn [tm_subst list_tm_subst nth]; fold b.
  assert (Hmid : muIPV_nd (repeat TyW2 m) Delta
                   (FmIff (FmEq TyW2 (tilde_enc_ap TyTwo b) (tilde_enc_ap TyTwo TmTrue))
                          (FmEq TyTwo b TmTrue))).
  { apply ipv_iff_intro;
      [ apply WF_Eq; apply has_type_tilde_enc_ap; auto
      | apply WF_Eq; auto
      | apply (tilde_enc_injective_nd TyTwo _ _ _ _ eq_refl
                 (Forall_cons _ (WF_Eq _ _ _ _ (has_type_tilde_enc_ap _ TyTwo _ eq_refl Hb) (has_type_tilde_enc_ap _ TyTwo _ eq_refl Htt)) HDel)
                 Hb Htt
                 (ND_Hyp _ _ _ _ _ (wf_ctx_repeat_W2 m)
                    (Forall_cons _ (WF_Eq _ _ _ _ (has_type_tilde_enc_ap _ TyTwo _ eq_refl Hb) (has_type_tilde_enc_ap _ TyTwo _ eq_refl Htt)) HDel)
                    (or_introl eq_refl)))
      | assert (Hf : has_type (TyTwo :: repeat TyW2 m) (tilde_enc_ap TyTwo (TmVar 0)) TyW2)
          by (apply has_type_tilde_enc_ap; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity]]);
        pose proof (ipv_eq_cong (repeat TyW2 m) (FmEq TyTwo b TmTrue :: Delta) TyTwo TyW2 _ _ _ Hf
                      (ND_Hyp _ _ _ _ _ (wf_ctx_repeat_W2 m) (Forall_cons _ (WF_Eq _ _ _ _ Hb Htt) HDel) (or_introl eq_refl))) as Hc;
        unfold tm_subst0 in Hc; rewrite !(tm_subst_tilde_enc_ap TyTwo _ _ eq_refl) in Hc; cbn [tm_subst scons] in Hc; exact Hc ]. }
  eapply ipv_iff_trans_nd; [exact Hmid |].
  exact (le_N1_tm_iff_nd (repeat TyW2 m) Delta (TmNorm (pv_tm_to_tm x)) (TmNorm (pv_tm_to_tm y))
           HDel (T_Norm _ _ _ Htx) (T_Norm _ _ _ Hty)).
Qed.

Lemma pv1_fm_to_fm_PVSubW2_iff_nd : forall m Delta x y,
  Forall (wf_fm (repeat TyW2 m)) Delta ->
  wf_pv_tm m x ->
  wf_pv_tm m y ->
  muIPV_nd (repeat TyW2 m) Delta
    (FmIff (pv1_fm_to_fm (PVSubW2 x y))
           (FmSub TyW2 TyW2 (pv_tm_to_tm x) (pv_tm_to_tm y))).
Proof.
  intros m Delta x y HDel Hx Hy.
  pose proof (has_type_pv_tm_to_tm m x Hx) as Htx.
  pose proof (has_type_pv_tm_to_tm m y Hy) as Hty.
  set (b := sub_tm TyW2 TyW2 (pv_tm_to_tm x) (pv_tm_to_tm y)).
  assert (Hb : has_type (repeat TyW2 m) b TyTwo)
    by (apply has_type_sub_tm; auto).
  assert (Htt : has_type (repeat TyW2 m) TmTrue TyTwo) by (apply has_type_True, wf_ctx_repeat_W2).
  unfold PVSubW2, pv_sub_w2, pv_w_tt; cbn [pv1_fm_to_fm pv_tm_to_tm map].
  rewrite !(tm_subst_tilde_enc_ap TyTwo _ _ eq_refl), !(tm_subst_sub_tm TyW2 TyW2 _ _ _ eq_refl eq_refl);
    cbn [tm_subst list_tm_subst nth]; fold b.
  assert (Hmid : muIPV_nd (repeat TyW2 m) Delta
                   (FmIff (FmEq TyW2 (tilde_enc_ap TyTwo b) (tilde_enc_ap TyTwo TmTrue))
                          (FmEq TyTwo b TmTrue))).
  { apply ipv_iff_intro;
      [ apply WF_Eq; apply has_type_tilde_enc_ap; auto
      | apply WF_Eq; auto
      | apply (tilde_enc_injective_nd TyTwo _ _ _ _ eq_refl
                 (Forall_cons _ (WF_Eq _ _ _ _ (has_type_tilde_enc_ap _ TyTwo _ eq_refl Hb) (has_type_tilde_enc_ap _ TyTwo _ eq_refl Htt)) HDel)
                 Hb Htt
                 (ND_Hyp _ _ _ _ _ (wf_ctx_repeat_W2 m)
                    (Forall_cons _ (WF_Eq _ _ _ _ (has_type_tilde_enc_ap _ TyTwo _ eq_refl Hb) (has_type_tilde_enc_ap _ TyTwo _ eq_refl Htt)) HDel)
                    (or_introl eq_refl)))
      | assert (Hf : has_type (TyTwo :: repeat TyW2 m) (tilde_enc_ap TyTwo (TmVar 0)) TyW2)
          by (apply has_type_tilde_enc_ap; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity]]);
        pose proof (ipv_eq_cong (repeat TyW2 m) (FmEq TyTwo b TmTrue :: Delta) TyTwo TyW2 _ _ _ Hf
                      (ND_Hyp _ _ _ _ _ (wf_ctx_repeat_W2 m) (Forall_cons _ (WF_Eq _ _ _ _ Hb Htt) HDel) (or_introl eq_refl))) as Hc;
        unfold tm_subst0 in Hc; rewrite !(tm_subst_tilde_enc_ap TyTwo _ _ eq_refl) in Hc; cbn [tm_subst scons] in Hc; exact Hc ]. }
  eapply ipv_iff_trans_nd; [exact Hmid |].
  exact (lemma_5_1_b_sub_iff_nd TyW2 TyW2 (repeat TyW2 m) Delta (pv_tm_to_tm x) (pv_tm_to_tm y)
           eq_refl eq_refl HDel Htx Hty).
Qed.

Lemma pv_tm_to_tm_shift_W2 : forall m s,
  wf_pv_tm m s ->
  pv_tm_to_tm (pv_tm_shift s) = tm_shift (pv_tm_to_tm s).
Proof.
  intros m s Hs.
  unfold pv_tm_shift, tm_shift.
  pose proof (fm_ren_pv1_fm_to_fm m (S m) (PVEq s s) S (WF_PVEq m s s Hs Hs) (fun i Hi => ltac:(lia))) as H;
    cbn [pv1_fm_ren pv1_fm_to_fm fm_ren] in H.
  inversion H; reflexivity.
Qed.

Lemma ipv_FmDyadicLe_cong_nd : forall G Delta u1 u2 w1 w2,
  muIPV_nd G Delta (FmEq TyW2 u1 u2) ->
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmDyadicLe u1 w1) ->
  muIPV_nd G Delta (FmDyadicLe u2 w2).
Proof.
  intros G Delta u1 u2 w1 w2 Heu Hew Hle.
  exact (ipv_eq_trans _ _ _ _ _ _
           (ipv_eq_sym _ _ _ _ _ (ipv_dyadic_le_eq_cong_nd G Delta u1 u2 w1 w2 Heu Hew))
           Hle).
Qed.

Lemma ipv_sharp_forall_circ_nd : forall m s A phi_a,
  wf_pv_tm m s ->
  wf_pv1_fm (S m) A ->
  wf_fm (repeat TyW2 (S m)) phi_a ->
  muIPV_nd (repeat TyW2 (S m)) [] (FmIff (pv1_fm_to_fm A) phi_a) ->
  muIPV_nd (repeat TyW2 m) []
    (FmIff (pv1_fm_to_fm (PVSharpForall s A))
           (FmBForallSub TyN1 TyN1 (TmListLen TyTwo (pv_tm_to_tm s))
             (fm_subst (scons (TmTal2Bin (TmVar 0)) (fun j => TmVar (S j))) phi_a))).
Proof.
  intros m s A phi_a Hs HA Hwphi HiffA.
  set (G := repeat TyW2 m).
  assert (Hctx : wf_ctx G = true) by apply wf_ctx_repeat_W2.
  assert (Hctx1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (HctxN : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (s' := pv_tm_to_tm s).
  assert (Hs' : has_type G s' TyW2) by (apply has_type_pv_tm_to_tm; exact Hs).
  set (N := TmListLen TyTwo s').
  assert (HN : has_type G N TyN1) by (apply has_type_ListLen; exact Hs').
  set (phi_k := fm_subst (scons (TmTal2Bin (TmVar 0)) (fun j => TmVar (S j))) phi_a).
  assert (Hwphi_k : wf_fm (TyN1 :: G) phi_k).
  { unfold phi_k; eapply wf_fm_subst; [exact Hwphi | exact HctxN |].
    intros [|j] ty Hj; simpl in *;
      [ inversion Hj; subst; apply has_type_Tal2Bin, T_Var; [exact HctxN | reflexivity]
      | apply T_Var; [exact HctxN | exact Hj] ]. }
  assert (HwLHS : wf_fm G (pv1_fm_to_fm (PVSharpForall s A))).
  { apply wf_fm_pv1_fm_to_fm; unfold PVSharpForall; apply WF_PVForall, WF_PVImp;
      [ apply WF_PVEq; [apply wf_pv_dyadic_le; [apply WF_PVVar; lia | apply wf_pv_w2_len_dyadic; eapply wf_pv_tm_ren; [exact Hs | intros i Hi; lia]] | apply wf_pv_w_tt]
      | exact HA ]. }
  assert (HwRHS : wf_fm G (FmBForallSub TyN1 TyN1 N phi_k))
    by (eapply wf_fm_BForallSub; [reflexivity | exact HN | exact Hwphi_k]).
  apply ipv_iff_intro; [exact HwLHS | exact HwRHS | |].
  - (* LHS -> RHS: given k \sqsubseteq |s'|, instantiate v := TmTal2Bin k *)
    set (D1 := [pv1_fm_to_fm (PVSharpForall s A)]).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwLHS | constructor]).
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf _) G D1 TyN1 TyN1 N phi_k eq_refl HN HD1).
    set (D2 := [FmSub TyN1 TyN1 (TmVar 0) (tm_shift N); fm_shift (pv1_fm_to_fm (PVSharpForall s A))]).
    assert (HD2 : Forall (wf_fm (TyN1 :: G)) D2)
      by (constructor; [apply WF_Sub; [apply T_Var; auto | apply has_type_weaken; auto] | constructor; [apply wf_fm_weaken; auto | constructor]]).
    assert (Hk : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact HctxN | reflexivity]).
    set (v := TmTal2Bin (TmVar 0)).
    assert (Hv : has_type (TyN1 :: G) v TyW2) by (apply has_type_Tal2Bin; exact Hk).
    assert (Hfa : muIPV_nd (TyN1 :: G) D2 (fm_shift (pv1_fm_to_fm (PVSharpForall s A))))
      by (apply ND_Hyp; [exact HctxN | exact HD2 | right; left; reflexivity]).
    unfold PVSharpForall, fm_shift in Hfa; cbn [pv1_fm_to_fm fm_ren] in Hfa.
    pose proof (ND_ForallE _ _ (TyN1 :: G) D2 TyW2 _ v Hv Hfa) as Himp_v;
      unfold fm_subst0 in Himp_v; cbn [fm_subst] in Himp_v.
    (* Prove the guard (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s)))^\circ [v] *)
    pose proof (pv1_fm_to_fm_PVLe_iff_nd (S m) [] (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s))
                  (Forall_nil _) (WF_PVVar (S m) 0 ltac:(lia))
                  (wf_pv_w2_len_dyadic (S m) _ (wf_pv_tm_ren m (S m) S s Hs (fun i Hi => ltac:(lia))))) as Hle_iff.
    pose proof (nd_subst Intuitionistic _ (muPV_axiom_wf _) (TyW2 :: G) (TyN1 :: G)
                  (scons v (fun j => TmVar (S j))) [] _ Hle_iff HctxN
                  (fun x a Hnth =>
                     match x as x0 return (nth_error (TyW2 :: G) x0 = Some a -> has_type (TyN1 :: G) (scons v (fun j => TmVar (S j)) x0) a) with
                     | 0 => fun H0 => ltac:(simpl in H0; inversion H0; subst; exact Hv)
                     | S j => fun Hj => T_Var (TyN1 :: G) (S j) a HctxN Hj
                     end Hnth)) as Hle_sub; cbn [map] in Hle_sub.
    assert (Hguard_eq1 :
      fm_subst (scons v TmVar)
        (fm_ren (up_ren S) (pv1_fm_to_fm (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s))))) =
      fm_subst (scons v (fun j => TmVar (S j)))
        (pv1_fm_to_fm (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s))))).
    { rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity. }
    assert (Hguard_rhs :
      fm_subst (scons v (fun j => TmVar (S j)))
        (FmDyadicLe (pv_tm_to_tm (PVVar 0)) (pv_tm_to_tm (pv_w2_len_dyadic (pv_tm_shift s)))) =
      FmDyadicLe v (TmW2LenDyadic (tm_shift s'))).
    { unfold pv_w2_len_dyadic, FmDyadicLe; cbn [pv_tm_to_tm map fm_subst];
        rewrite !tm_subst_W2LenDyadic, !tm_subst_DyadicLe, !tm_subst_W2LenDyadic, ?tm_subst_True;
        cbn [tm_subst list_tm_subst nth scons].
      rewrite (pv_tm_to_tm_shift_W2 m s Hs); fold s'.
      replace (tm_subst (scons v (fun j => TmVar (S j))) (tm_shift s')) with (tm_shift s')
        by (symmetry; unfold tm_shift; rewrite tm_subst_ren, (tm_ren_as_subst_local S s'); reflexivity).
      reflexivity. }
    assert (Hv_le : muIPV_nd (TyN1 :: G) D2 (FmDyadicLe v (TmW2LenDyadic (tm_shift s')))).
    { pose proof (tal2bin_mono_nd (TyN1 :: G) D2 (TmVar 0) (tm_shift N) HD2 Hk (has_type_weaken G TyN1 _ _ eq_refl HN)
                    (ND_Hyp _ _ (TyN1 :: G) D2 _ HctxN HD2 (or_introl eq_refl))) as Hm1.
      unfold N, tm_shift in Hm1; rewrite tm_ren_ListLen in Hm1; fold (tm_shift s') v in Hm1.
      pose proof (w2_len_dyadic_eq_tal2bin_nd (TyN1 :: G) D2 (tm_shift s') HD2 (has_type_weaken G TyN1 _ _ eq_refl Hs')) as Hwlen.
      exact (ipv_FmDyadicLe_cong_nd (TyN1 :: G) D2 v v _ _
               (ND_EqI _ _ (TyN1 :: G) D2 TyW2 v HD2 Hv) (ipv_eq_sym _ _ _ _ _ Hwlen) Hm1). }
    assert (Hg_pv : muIPV_nd (TyN1 :: G) D2
                      (fm_subst (scons v TmVar)
                        (fm_ren (up_ren S) (pv1_fm_to_fm (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s))))))).
    { rewrite Hguard_eq1.
      change (fm_subst (scons v (fun j => TmVar (S j)))
                (FmIff (pv1_fm_to_fm (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s))))
                       (FmDyadicLe (pv_tm_to_tm (PVVar 0)) (pv_tm_to_tm (pv_w2_len_dyadic (pv_tm_shift s))))))
        with (FmIff (fm_subst (scons v (fun j => TmVar (S j)))
                       (pv1_fm_to_fm (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s)))))
                    (fm_subst (scons v (fun j => TmVar (S j)))
                       (FmDyadicLe (pv_tm_to_tm (PVVar 0)) (pv_tm_to_tm (pv_w2_len_dyadic (pv_tm_shift s)))))) in Hle_sub.
      rewrite Hguard_rhs in Hle_sub.
      exact (nd_iff_r _ _ _ _ _ _
               (ND_WeakHyp _ _ (TyN1 :: G) [] D2 _ HD2 (fun _ H => match H with end) Hle_sub) Hv_le). }
    pose proof (ND_ImpE _ _ _ _ _ _ Himp_v Hg_pv) as HA_v.
    assert (HA_eq : fm_subst (scons v TmVar) (fm_ren (up_ren S) (pv1_fm_to_fm A)) =
                    fm_subst (scons v (fun j => TmVar (S j))) (pv1_fm_to_fm A))
      by (rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity).
    rewrite HA_eq in HA_v.
    pose proof (nd_subst Intuitionistic _ (muPV_axiom_wf _) (TyW2 :: G) (TyN1 :: G)
                  (scons v (fun j => TmVar (S j))) [] _ HiffA HctxN
                  (fun x a Hnth =>
                     match x as x0 return (nth_error (TyW2 :: G) x0 = Some a -> has_type (TyN1 :: G) (scons v (fun j => TmVar (S j)) x0) a) with
                     | 0 => fun H0 => ltac:(simpl in H0; inversion H0; subst; exact Hv)
                     | S j => fun Hj => T_Var (TyN1 :: G) (S j) a HctxN Hj
                     end Hnth)) as Hiff_v; cbn [map] in Hiff_v.
    exact (nd_iff_l _ _ _ _ _ _
             (ND_WeakHyp _ _ (TyN1 :: G) [] D2 _ HD2 (fun _ H => match H with end) Hiff_v) HA_v).
  - (* RHS -> LHS: given v <=_{W2} TmW2LenDyadic s' = TmTal2Bin |s'|, instantiate k := TmCountLt |s'| v *)
    set (D1 := [FmBForallSub TyN1 TyN1 N phi_k]).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwRHS | constructor]).
    unfold PVSharpForall; cbn [pv1_fm_to_fm].
    apply ND_ForallI; [reflexivity | exact Hctx | exact HD1 |].
    set (Lw := pv1_fm_to_fm (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s)))).
    assert (HwLw : wf_fm (TyW2 :: G) Lw)
      by (apply (wf_fm_pv1_fm_to_fm (S m)); unfold PVLe; apply WF_PVEq;
            [apply wf_pv_dyadic_le; [apply WF_PVVar; lia | apply wf_pv_w2_len_dyadic; eapply wf_pv_tm_ren; [exact Hs | intros i Hi; lia]] | apply wf_pv_w_tt]).
    apply ND_ImpI; [exact HwLw |].
    set (D2 := [Lw; fm_shift (FmBForallSub TyN1 TyN1 N phi_k)]).
    assert (HD2 : Forall (wf_fm (TyW2 :: G)) D2)
      by (constructor; [exact HwLw | constructor; [apply wf_fm_weaken; auto | constructor]]).
    assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (HN1 : has_type (TyW2 :: G) (tm_shift N) TyN1) by (apply has_type_weaken; [reflexivity | exact HN]).
    pose proof (nd_iff_l _ _ _ _ _ _
                  (pv1_fm_to_fm_PVLe_iff_nd (S m) D2 (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s))
                     HD2 (WF_PVVar (S m) 0 ltac:(lia))
                     (wf_pv_w2_len_dyadic (S m) _ (wf_pv_tm_ren m (S m) S s Hs (fun i Hi => ltac:(lia)))))
                  (ND_Hyp _ _ (TyW2 :: G) D2 Lw Hctx1 HD2 (or_introl eq_refl))) as Hv_le0.
    unfold pv_w2_len_dyadic in Hv_le0; cbn [pv_tm_to_tm map] in Hv_le0;
      rewrite !tm_subst_W2LenDyadic in Hv_le0; cbn [tm_subst list_tm_subst nth] in Hv_le0;
      rewrite (pv_tm_to_tm_shift_W2 m s Hs) in Hv_le0; fold s' in Hv_le0.
    pose proof (w2_len_dyadic_eq_tal2bin_nd (TyW2 :: G) D2 (tm_shift s') HD2 (has_type_weaken G TyW2 _ _ eq_refl Hs')) as Hwlen.
    assert (HN1_eq : tm_shift N = TmListLen TyTwo (tm_shift s'))
      by (unfold N, tm_shift; rewrite tm_ren_ListLen; reflexivity).
    rewrite <- HN1_eq in Hwlen.
    pose proof (ipv_FmDyadicLe_cong_nd (TyW2 :: G) D2 (TmVar 0) (TmVar 0) _ _
                  (ND_EqI _ _ (TyW2 :: G) D2 TyW2 _ HD2 Hv0) Hwlen Hv_le0) as Hv_le_tal.
    set (k_tm := TmCountLt (tm_shift N) (TmVar 0)).
    assert (Hk_tm : has_type (TyW2 :: G) k_tm TyN1) by (apply has_type_CountLt; auto).
    pose proof (count_lt_le_n_nd (TyW2 :: G) D2 (tm_shift N) (TmVar 0) HD2 HN1 Hv0) as Hk_le; fold k_tm in Hk_le.
    pose proof (count_lt_roundtrip_nd (TyW2 :: G) D2 (tm_shift N) (TmVar 0) HD2 HN1 Hv0 Hv_le_tal) as Hrt; fold k_tm in Hrt.
    assert (Hbf : muIPV_nd (TyW2 :: G) D2
                    (FmBForallSub TyN1 TyN1 (tm_shift N) (fm_ren (up_ren S) phi_k))).
    { assert (H0 : muIPV_nd (TyW2 :: G) D2 (fm_shift (FmBForallSub TyN1 TyN1 N phi_k)))
        by (apply ND_Hyp; [exact Hctx1 | exact HD2 | right; left; reflexivity]).
      replace (FmBForallSub TyN1 TyN1 (tm_shift N) (fm_ren (up_ren S) phi_k))
        with (fm_shift (FmBForallSub TyN1 TyN1 N phi_k)); [exact H0 |].
      unfold FmBForallSub, fm_shift; cbn [fm_ren tm_ren up_ren];
        unfold tm_shift; rewrite !tm_ren_comp; reflexivity. }
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf _) (TyW2 :: G) D2 TyN1 TyN1
                  k_tm (tm_shift N) (fm_ren (up_ren S) phi_k) Hk_tm HN1 Hbf Hk_le) as Hinst.
    assert (Hinst_eq : fm_subst0 k_tm (fm_ren (up_ren S) phi_k) =
                       fm_subst0 (TmTal2Bin k_tm) (fm_ren (up_ren S) phi_a)).
    { unfold phi_k, fm_subst0; rewrite !fm_subst_ren, !fm_subst_comp.
      apply fm_subst_ext; intros [|j]; [simpl; rewrite tm_subst_Tal2Bin; reflexivity | reflexivity]. }
    rewrite Hinst_eq in Hinst.
    assert (Hwphi_up : wf_fm (TyW2 :: TyW2 :: G) (fm_ren (up_ren S) phi_a))
      by (apply (wf_fm_ren (TyW2 :: G) (TyW2 :: TyW2 :: G) (up_ren S) phi_a Hwphi (wf_ctx_cons TyW2 _ eq_refl Hctx1));
            intros [|j] ty Hj; exact Hj).
    pose proof (ND_EqE Intuitionistic _ (TyW2 :: G) D2 TyW2 (TmTal2Bin k_tm) (TmVar 0)
                  (fm_ren (up_ren S) phi_a) Hwphi_up Hrt Hinst) as Hphi_v0.
    rewrite fm_subst0_Var0_up_ren_S in Hphi_v0.
    exact (nd_iff_r _ _ _ _ _ _
             (ND_WeakHyp _ _ (TyW2 :: G) [] D2 _ HD2 (fun _ H => match H with end) HiffA) Hphi_v0).
Qed.

Lemma ipv_sharp_exists_circ_nd : forall m s A phi_a,
  wf_pv_tm m s ->
  wf_pv1_fm (S m) A ->
  wf_fm (repeat TyW2 (S m)) phi_a ->
  muIPV_nd (repeat TyW2 (S m)) [] (FmIff (pv1_fm_to_fm A) phi_a) ->
  muIPV_nd (repeat TyW2 m) []
    (FmIff (pv1_fm_to_fm (PVSharpExists s A))
           (FmBExistsSub TyN1 TyN1 (TmListLen TyTwo (pv_tm_to_tm s))
             (fm_subst (scons (TmTal2Bin (TmVar 0)) (fun j => TmVar (S j))) phi_a))).
Proof.
  intros m s A phi_a Hs HA Hwphi HiffA.
  set (G := repeat TyW2 m).
  assert (Hctx : wf_ctx G = true) by apply wf_ctx_repeat_W2.
  assert (Hctx1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (HctxN : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (s' := pv_tm_to_tm s).
  assert (Hs' : has_type G s' TyW2) by (apply has_type_pv_tm_to_tm; exact Hs).
  set (N := TmListLen TyTwo s').
  assert (HN : has_type G N TyN1) by (apply has_type_ListLen; exact Hs').
  set (phi_k := fm_subst (scons (TmTal2Bin (TmVar 0)) (fun j => TmVar (S j))) phi_a).
  assert (Hwphi_k : wf_fm (TyN1 :: G) phi_k).
  { unfold phi_k; eapply wf_fm_subst; [exact Hwphi | exact HctxN |].
    intros [|j] ty Hj; simpl in *;
      [ inversion Hj; subst; apply has_type_Tal2Bin, T_Var; [exact HctxN | reflexivity]
      | apply T_Var; [exact HctxN | exact Hj] ]. }
  assert (HwLHS : wf_fm G (pv1_fm_to_fm (PVSharpExists s A))).
  { apply (wf_fm_pv1_fm_to_fm m); unfold PVSharpExists; apply WF_PVExists, WF_PVAnd;
      [ apply WF_PVEq; [apply wf_pv_dyadic_le; [apply WF_PVVar; lia | apply wf_pv_w2_len_dyadic; eapply wf_pv_tm_ren; [exact Hs | intros i Hi; lia]] | apply wf_pv_w_tt]
      | exact HA ]. }
  assert (HwRHS : wf_fm G (FmBExistsSub TyN1 TyN1 N phi_k))
    by (eapply wf_fm_BExistsSub; [reflexivity | exact HN | exact Hwphi_k]).
  apply ipv_iff_intro; [exact HwLHS | exact HwRHS | |].
  - (* LHS -> RHS *)
    set (D1 := [pv1_fm_to_fm (PVSharpExists s A)]).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwLHS | constructor]).
    unfold PVSharpExists; eapply ND_ExistsE;
      [ exact HwRHS | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] |].
    set (Lw := pv1_fm_to_fm (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s)))).
    assert (HwLw : wf_fm (TyW2 :: G) Lw)
      by (apply (wf_fm_pv1_fm_to_fm (S m)); unfold PVLe; apply WF_PVEq;
            [apply wf_pv_dyadic_le; [apply WF_PVVar; lia | apply wf_pv_w2_len_dyadic; eapply wf_pv_tm_ren; [exact Hs | intros i Hi; lia]] | apply wf_pv_w_tt]).
    set (D2 := FmAnd Lw (pv1_fm_to_fm A) :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm (TyW2 :: G)) D2)
      by (constructor; [apply WF_And; [exact HwLw | apply (wf_fm_pv1_fm_to_fm (S m)); exact HA] | apply Forall_map_fm_shift; auto]).
    assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (HN1 : has_type (TyW2 :: G) (tm_shift N) TyN1) by (apply has_type_weaken; [reflexivity | exact HN]).
    pose proof (nd_iff_l _ _ _ _ _ _
                  (pv1_fm_to_fm_PVLe_iff_nd (S m) D2 (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s))
                     HD2 (WF_PVVar (S m) 0 ltac:(lia))
                     (wf_pv_w2_len_dyadic (S m) _ (wf_pv_tm_ren m (S m) S s Hs (fun i Hi => ltac:(lia)))))
                  (ND_AndE1 _ _ _ _ _ _ (ND_Hyp _ _ (TyW2 :: G) D2 _ Hctx1 HD2 (or_introl eq_refl)))) as Hv_le0.
    unfold pv_w2_len_dyadic in Hv_le0; cbn [pv_tm_to_tm map] in Hv_le0;
      rewrite !tm_subst_W2LenDyadic in Hv_le0; cbn [tm_subst list_tm_subst nth] in Hv_le0;
      rewrite (pv_tm_to_tm_shift_W2 m s Hs) in Hv_le0; fold s' in Hv_le0.
    pose proof (w2_len_dyadic_eq_tal2bin_nd (TyW2 :: G) D2 (tm_shift s') HD2 (has_type_weaken G TyW2 _ _ eq_refl Hs')) as Hwlen.
    assert (HN1_eq : tm_shift N = TmListLen TyTwo (tm_shift s'))
      by (unfold N, tm_shift; rewrite tm_ren_ListLen; reflexivity).
    rewrite <- HN1_eq in Hwlen.
    pose proof (ipv_FmDyadicLe_cong_nd (TyW2 :: G) D2 (TmVar 0) (TmVar 0) _ _
                  (ND_EqI _ _ (TyW2 :: G) D2 TyW2 _ HD2 Hv0) Hwlen Hv_le0) as Hv_le_tal.
    set (k_tm := TmCountLt (tm_shift N) (TmVar 0)).
    assert (Hk_tm : has_type (TyW2 :: G) k_tm TyN1) by (apply has_type_CountLt; auto).
    pose proof (count_lt_le_n_nd (TyW2 :: G) D2 (tm_shift N) (TmVar 0) HD2 HN1 Hv0) as Hk_le; fold k_tm in Hk_le.
    pose proof (count_lt_roundtrip_nd (TyW2 :: G) D2 (tm_shift N) (TmVar 0) HD2 HN1 Hv0 Hv_le_tal) as Hrt; fold k_tm in Hrt.
    pose proof (nd_iff_l _ _ _ _ _ _
                  (ND_WeakHyp _ _ (TyW2 :: G) [] D2 _ HD2 (fun _ H => match H with end) HiffA)
                  (ND_AndE2 _ _ _ _ _ _ (ND_Hyp _ _ (TyW2 :: G) D2 _ Hctx1 HD2 (or_introl eq_refl)))) as Hphi_0.
    assert (Hwphi_up : wf_fm (TyW2 :: TyW2 :: G) (fm_ren (up_ren S) phi_a))
      by (apply (wf_fm_ren (TyW2 :: G) (TyW2 :: TyW2 :: G) (up_ren S) phi_a Hwphi (wf_ctx_cons TyW2 _ eq_refl Hctx1));
            intros [|j] ty Hj; exact Hj).
    rewrite <- (fm_subst0_Var0_up_ren_S phi_a) in Hphi_0.
    pose proof (ND_EqE Intuitionistic _ (TyW2 :: G) D2 TyW2 (TmVar 0) (TmTal2Bin k_tm)
                  (fm_ren (up_ren S) phi_a) Hwphi_up (ipv_eq_sym _ _ _ _ _ Hrt) Hphi_0) as Hphi_tk.
    assert (Hrhs_sh :
      fm_shift (FmBExistsSub TyN1 TyN1 N phi_k) =
      FmBExistsSub TyN1 TyN1 (tm_shift N) (fm_ren (up_ren S) phi_k))
      by (unfold FmBExistsSub, fm_shift; cbn [fm_ren tm_ren up_ren]; unfold tm_shift; rewrite !tm_ren_comp; reflexivity).
    rewrite Hrhs_sh.
    assert (Hwphi_k_sh : wf_fm (TyN1 :: TyW2 :: G) (fm_ren (up_ren S) phi_k))
      by (apply (wf_fm_ren (TyN1 :: G) (TyN1 :: TyW2 :: G) (up_ren S) phi_k Hwphi_k (wf_ctx_cons TyN1 _ eq_refl Hctx1));
            intros [|j] ty Hj; exact Hj).
    apply (ipv_bexists_sub_intro (TyW2 :: G) D2 TyN1 TyN1 k_tm (tm_shift N)
             (fm_ren (up_ren S) phi_k) Hwphi_k_sh Hk_tm HN1 Hk_le).
    assert (Heq_sub : fm_subst0 k_tm (fm_ren (up_ren S) phi_k) = fm_subst0 (TmTal2Bin k_tm) (fm_ren (up_ren S) phi_a)).
    { unfold phi_k, fm_subst0; rewrite !fm_subst_ren, !fm_subst_comp;
        apply fm_subst_ext; intros [|j]; [simpl; rewrite tm_subst_Tal2Bin; reflexivity | reflexivity]. }
    rewrite Heq_sub; exact Hphi_tk.
  - (* RHS -> LHS *)
    set (D1 := [FmBExistsSub TyN1 TyN1 N phi_k]).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwRHS | constructor]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf _) G D1 TyN1 TyN1 N phi_k
              (pv1_fm_to_fm (PVSharpExists s A)) HwLHS HN
              (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))).
    set (D2 := FmSub TyN1 TyN1 (TmVar 0) (tm_shift N) :: phi_k :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm (TyN1 :: G)) D2)
      by (constructor; [apply WF_Sub; [apply T_Var; auto | apply has_type_weaken; auto] | constructor; [exact Hwphi_k | apply Forall_map_fm_shift; auto]]).
    assert (Hk : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact HctxN | reflexivity]).
    set (v := TmTal2Bin (TmVar 0)).
    assert (Hv : has_type (TyN1 :: G) v TyW2) by (apply has_type_Tal2Bin; exact Hk).
    unfold PVSharpExists, fm_shift; cbn [pv1_fm_to_fm fm_ren].
    apply ND_ExistsI with (t := v).
    + apply WF_And;
        [ apply (wf_fm_ren (TyW2 :: G) (TyW2 :: TyN1 :: G) (up_ren S) _
                   (wf_fm_pv1_fm_to_fm (S m) (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s)))
                      (WF_PVEq _ _ _ (wf_pv_dyadic_le _ _ _ (WF_PVVar (S m) 0 ltac:(lia)) (wf_pv_w2_len_dyadic _ _ (wf_pv_tm_ren m (S m) S s Hs (fun i Hi => ltac:(lia))))) (wf_pv_w_tt _)))
                   (wf_ctx_cons TyW2 _ eq_refl HctxN)); intros [|j] ty Hj; exact Hj
        | apply (wf_fm_ren (TyW2 :: G) (TyW2 :: TyN1 :: G) (up_ren S) _ (wf_fm_pv1_fm_to_fm (S m) A HA) (wf_ctx_cons TyW2 _ eq_refl HctxN));
            intros [|j] ty Hj; exact Hj ].
    + exact Hv.
    + unfold fm_subst0; cbn [fm_subst]; apply ND_AndI.
      * pose proof (pv1_fm_to_fm_PVLe_iff_nd (S m) [] (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s))
                      (Forall_nil _) (WF_PVVar (S m) 0 ltac:(lia))
                      (wf_pv_w2_len_dyadic (S m) _ (wf_pv_tm_ren m (S m) S s Hs (fun i Hi => ltac:(lia))))) as Hle_iff.
        pose proof (nd_subst Intuitionistic _ (muPV_axiom_wf _) (TyW2 :: G) (TyN1 :: G)
                      (scons v (fun j => TmVar (S j))) [] _ Hle_iff HctxN
                      (fun x a Hnth =>
                         match x as x0 return (nth_error (TyW2 :: G) x0 = Some a -> has_type (TyN1 :: G) (scons v (fun j => TmVar (S j)) x0) a) with
                         | 0 => fun H0 => ltac:(simpl in H0; inversion H0; subst; exact Hv)
                         | S j => fun Hj => T_Var (TyN1 :: G) (S j) a HctxN Hj
                         end Hnth)) as Hle_sub; cbn [map] in Hle_sub.
        replace (fm_subst (scons v TmVar)
                  (fm_ren (up_ren S) (pv1_fm_to_fm (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s))))))
          with (fm_subst (scons v (fun j => TmVar (S j)))
                  (pv1_fm_to_fm (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s)))))
          by (rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity).
        assert (Hguard_rhs :
          fm_subst (scons v (fun j => TmVar (S j)))
            (FmDyadicLe (pv_tm_to_tm (PVVar 0)) (pv_tm_to_tm (pv_w2_len_dyadic (pv_tm_shift s)))) =
          FmDyadicLe v (TmW2LenDyadic (tm_shift s'))).
        { unfold pv_w2_len_dyadic, FmDyadicLe; cbn [pv_tm_to_tm map fm_subst];
            rewrite !tm_subst_W2LenDyadic, !tm_subst_DyadicLe, !tm_subst_W2LenDyadic, ?tm_subst_True;
            cbn [tm_subst list_tm_subst nth scons];
            rewrite (pv_tm_to_tm_shift_W2 m s Hs); fold s'.
          replace (tm_subst (scons v (fun j => TmVar (S j))) (tm_shift s')) with (tm_shift s')
            by (symmetry; unfold tm_shift; rewrite tm_subst_ren, (tm_ren_as_subst_local S s'); reflexivity).
          reflexivity. }
        change (fm_subst (scons v (fun j => TmVar (S j)))
                  (FmIff (pv1_fm_to_fm (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s))))
                         (FmDyadicLe (pv_tm_to_tm (PVVar 0)) (pv_tm_to_tm (pv_w2_len_dyadic (pv_tm_shift s))))))
          with (FmIff (fm_subst (scons v (fun j => TmVar (S j)))
                         (pv1_fm_to_fm (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift s)))))
                      (fm_subst (scons v (fun j => TmVar (S j)))
                         (FmDyadicLe (pv_tm_to_tm (PVVar 0)) (pv_tm_to_tm (pv_w2_len_dyadic (pv_tm_shift s)))))) in Hle_sub.
        rewrite Hguard_rhs in Hle_sub.
        pose proof (tal2bin_mono_nd (TyN1 :: G) D2 (TmVar 0) (tm_shift N) HD2 Hk (has_type_weaken G TyN1 _ _ eq_refl HN)
                      (ND_Hyp _ _ (TyN1 :: G) D2 _ HctxN HD2 (or_introl eq_refl))) as Hm1.
        unfold N, tm_shift in Hm1; rewrite tm_ren_ListLen in Hm1; fold (tm_shift s') v in Hm1.
        pose proof (w2_len_dyadic_eq_tal2bin_nd (TyN1 :: G) D2 (tm_shift s') HD2 (has_type_weaken G TyN1 _ _ eq_refl Hs')) as Hwlen.
        pose proof (ipv_FmDyadicLe_cong_nd (TyN1 :: G) D2 v v _ _
                      (ND_EqI _ _ (TyN1 :: G) D2 TyW2 v HD2 Hv) (ipv_eq_sym _ _ _ _ _ Hwlen) Hm1) as Hv_le.
        exact (nd_iff_r _ _ _ _ _ _
                 (ND_WeakHyp _ _ (TyN1 :: G) [] D2 _ HD2 (fun _ H => match H with end) Hle_sub) Hv_le).
      * replace (fm_subst (scons v TmVar) (fm_ren (up_ren S) (pv1_fm_to_fm A)))
          with (fm_subst (scons v (fun j => TmVar (S j))) (pv1_fm_to_fm A))
          by (rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity).
        pose proof (nd_subst Intuitionistic _ (muPV_axiom_wf _) (TyW2 :: G) (TyN1 :: G)
                      (scons v (fun j => TmVar (S j))) [] _ HiffA HctxN
                      (fun x a Hnth =>
                         match x as x0 return (nth_error (TyW2 :: G) x0 = Some a -> has_type (TyN1 :: G) (scons v (fun j => TmVar (S j)) x0) a) with
                         | 0 => fun H0 => ltac:(simpl in H0; inversion H0; subst; exact Hv)
                         | S j => fun Hj => T_Var (TyN1 :: G) (S j) a HctxN Hj
                         end Hnth)) as Hiff_v; cbn [map] in Hiff_v.
        exact (nd_iff_r _ _ _ _ _ _
                 (ND_WeakHyp _ _ (TyN1 :: G) [] D2 _ HD2 (fun _ H => match H with end) Hiff_v)
                 (ND_Hyp _ _ (TyN1 :: G) D2 phi_k HctxN HD2 (or_intror (or_introl eq_refl)))).
Qed.

Lemma ipv_and_cong_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmIff a1 a2) ->
  muIPV_nd G Delta (FmIff b1 b2) ->
  muIPV_nd G Delta (FmIff (FmAnd a1 b1) (FmAnd a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf _) Ha) as [Hc [HD Hwa]],
           (nd_wf _ _ _ _ _ (muPV_axiom_wf _) Hb) as [_ [_ Hwb]].
  destruct (wf_fm_and_inv _ _ _ Hwa) as [Ha12 _]; destruct (wf_fm_imp_inv _ _ _ Ha12) as [Ha1 Ha2].
  destruct (wf_fm_and_inv _ _ _ Hwb) as [Hb12 _]; destruct (wf_fm_imp_inv _ _ _ Hb12) as [Hb1 Hb2].
  apply ipv_iff_intro; [apply WF_And; auto | apply WF_And; auto | |].
  - set (D1 := FmAnd a1 b1 :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_And; auto | exact HD]).
    pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hc HD1 (or_introl eq_refl)) as Hh.
    apply ND_AndI;
      [ exact (nd_iff_l _ _ _ _ _ _ (ND_WeakHyp _ _ G Delta D1 _ HD1 (fun x Hx => or_intror Hx) Ha) (ND_AndE1 _ _ _ _ _ _ Hh))
      | exact (nd_iff_l _ _ _ _ _ _ (ND_WeakHyp _ _ G Delta D1 _ HD1 (fun x Hx => or_intror Hx) Hb) (ND_AndE2 _ _ _ _ _ _ Hh)) ].
  - set (D1 := FmAnd a2 b2 :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_And; auto | exact HD]).
    pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hc HD1 (or_introl eq_refl)) as Hh.
    apply ND_AndI;
      [ exact (nd_iff_r _ _ _ _ _ _ (ND_WeakHyp _ _ G Delta D1 _ HD1 (fun x Hx => or_intror Hx) Ha) (ND_AndE1 _ _ _ _ _ _ Hh))
      | exact (nd_iff_r _ _ _ _ _ _ (ND_WeakHyp _ _ G Delta D1 _ HD1 (fun x Hx => or_intror Hx) Hb) (ND_AndE2 _ _ _ _ _ _ Hh)) ].
Qed.

Lemma ipv_or_cong_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmIff a1 a2) ->
  muIPV_nd G Delta (FmIff b1 b2) ->
  muIPV_nd G Delta (FmIff (FmOr a1 b1) (FmOr a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf _) Ha) as [Hc [HD Hwa]],
           (nd_wf _ _ _ _ _ (muPV_axiom_wf _) Hb) as [_ [_ Hwb]].
  destruct (wf_fm_and_inv _ _ _ Hwa) as [Ha12 _]; destruct (wf_fm_imp_inv _ _ _ Ha12) as [Ha1 Ha2].
  destruct (wf_fm_and_inv _ _ _ Hwb) as [Hb12 _]; destruct (wf_fm_imp_inv _ _ _ Hb12) as [Hb1 Hb2].
  apply ipv_iff_intro; [apply WF_Or; auto | apply WF_Or; auto | |].
  - set (D1 := FmOr a1 b1 :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Or; auto | exact HD]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity] | |].
    + set (D2 := a1 :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
      apply ND_OrI1; [exact Hb2 | exact (nd_iff_l _ _ _ _ _ _ (ND_WeakHyp _ _ G Delta D2 _ HD2 (fun x Hx => or_intror (or_intror Hx)) Ha) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D2 a1 Hc HD2 (or_introl eq_refl)))].
    + set (D2 := b1 :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
      apply ND_OrI2; [exact Ha2 | exact (nd_iff_l _ _ _ _ _ _ (ND_WeakHyp _ _ G Delta D2 _ HD2 (fun x Hx => or_intror (or_intror Hx)) Hb) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D2 b1 Hc HD2 (or_introl eq_refl)))].
  - set (D1 := FmOr a2 b2 :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Or; auto | exact HD]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity] | |].
    + set (D2 := a2 :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
      apply ND_OrI1; [exact Hb1 | exact (nd_iff_r _ _ _ _ _ _ (ND_WeakHyp _ _ G Delta D2 _ HD2 (fun x Hx => or_intror (or_intror Hx)) Ha) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D2 a2 Hc HD2 (or_introl eq_refl)))].
    + set (D2 := b2 :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
      apply ND_OrI2; [exact Ha1 | exact (nd_iff_r _ _ _ _ _ _ (ND_WeakHyp _ _ G Delta D2 _ HD2 (fun x Hx => or_intror (or_intror Hx)) Hb) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D2 b2 Hc HD2 (or_introl eq_refl)))].
Qed.

Lemma ipv_imp_cong_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmIff a1 a2) ->
  muIPV_nd G Delta (FmIff b1 b2) ->
  muIPV_nd G Delta (FmIff (FmImp a1 b1) (FmImp a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf _) Ha) as [Hc [HD Hwa]],
           (nd_wf _ _ _ _ _ (muPV_axiom_wf _) Hb) as [_ [_ Hwb]].
  destruct (wf_fm_and_inv _ _ _ Hwa) as [Ha12 _]; destruct (wf_fm_imp_inv _ _ _ Ha12) as [Ha1 Ha2].
  destruct (wf_fm_and_inv _ _ _ Hwb) as [Hb12 _]; destruct (wf_fm_imp_inv _ _ _ Hb12) as [Hb1 Hb2].
  apply ipv_iff_intro; [apply WF_Imp; auto | apply WF_Imp; auto | |].
  - apply ND_ImpI; [exact Ha2 |].
    set (D2 := a2 :: FmImp a1 b1 :: Delta); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Ha2 | constructor; [apply WF_Imp; auto | exact HD]]).
    exact (nd_iff_l _ _ _ _ _ _ (ND_WeakHyp _ _ G Delta D2 _ HD2 (fun x Hx => or_intror (or_intror Hx)) Hb)
             (ND_ImpE _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D2 _ Hc HD2 (or_intror (or_introl eq_refl)))
                (nd_iff_r _ _ _ _ _ _ (ND_WeakHyp _ _ G Delta D2 _ HD2 (fun x Hx => or_intror (or_intror Hx)) Ha)
                   (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D2 a2 Hc HD2 (or_introl eq_refl))))).
  - apply ND_ImpI; [exact Ha1 |].
    set (D2 := a1 :: FmImp a2 b2 :: Delta); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Ha1 | constructor; [apply WF_Imp; auto | exact HD]]).
    exact (nd_iff_r _ _ _ _ _ _ (ND_WeakHyp _ _ G Delta D2 _ HD2 (fun x Hx => or_intror (or_intror Hx)) Hb)
             (ND_ImpE _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D2 _ Hc HD2 (or_intror (or_introl eq_refl)))
                (nd_iff_l _ _ _ _ _ _ (ND_WeakHyp _ _ G Delta D2 _ HD2 (fun x Hx => or_intror (or_intror Hx)) Ha)
                   (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D2 a1 Hc HD2 (or_introl eq_refl))))).
Qed.

Lemma ipv_forall_cong_nd : forall G Delta sigma a1 a2,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd (sigma :: G) (map fm_shift Delta) (FmIff a1 a2) ->
  muIPV_nd G Delta (FmIff (FmForall sigma a1) (FmForall sigma a2)).
Proof.
  intros G Delta sigma a1 a2 Hs HD Ha.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf _) Ha) as [Hc1 [_ Hwa]].
  unfold wf_ctx in Hc1; simpl in Hc1; apply andb_true_iff in Hc1 as [_ Hc].
  assert (Hc1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
  destruct (wf_fm_and_inv _ _ _ Hwa) as [Ha12 _]; destruct (wf_fm_imp_inv _ _ _ Ha12) as [Ha1 Ha2].
  apply ipv_iff_intro; [apply WF_Forall; auto | apply WF_Forall; auto | |].
  - set (D1 := FmForall sigma a1 :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Forall; auto | exact HD]).
    apply ND_ForallI; [exact Hs | exact Hc | exact HD1 |].
    set (DS := map fm_shift D1); assert (HDS : Forall (wf_fm (sigma :: G)) DS) by (apply Forall_map_fm_shift; auto).
    assert (Hfa : muIPV_nd (sigma :: G) DS (fm_shift (FmForall sigma a1)))
      by (apply ND_Hyp; [exact Hc1 | exact HDS | left; reflexivity]).
    unfold fm_shift in Hfa; cbn [fm_ren] in Hfa.
    pose proof (ND_ForallE _ _ (sigma :: G) DS sigma _ (TmVar 0) (T_Var _ 0 _ Hc1 eq_refl) Hfa) as Hinst;
      rewrite fm_subst0_Var0_up_ren_S in Hinst.
    exact (nd_iff_l _ _ _ _ _ _ (ND_WeakHyp _ _ _ (map fm_shift Delta) DS _ HDS (fun x Hx => or_intror Hx) Ha) Hinst).
  - set (D1 := FmForall sigma a2 :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Forall; auto | exact HD]).
    apply ND_ForallI; [exact Hs | exact Hc | exact HD1 |].
    set (DS := map fm_shift D1); assert (HDS : Forall (wf_fm (sigma :: G)) DS) by (apply Forall_map_fm_shift; auto).
    assert (Hfa : muIPV_nd (sigma :: G) DS (fm_shift (FmForall sigma a2)))
      by (apply ND_Hyp; [exact Hc1 | exact HDS | left; reflexivity]).
    unfold fm_shift in Hfa; cbn [fm_ren] in Hfa.
    pose proof (ND_ForallE _ _ (sigma :: G) DS sigma _ (TmVar 0) (T_Var _ 0 _ Hc1 eq_refl) Hfa) as Hinst;
      rewrite fm_subst0_Var0_up_ren_S in Hinst.
    exact (nd_iff_r _ _ _ _ _ _ (ND_WeakHyp _ _ _ (map fm_shift Delta) DS _ HDS (fun x Hx => or_intror Hx) Ha) Hinst).
Qed.

Lemma ipv_exists_cong_nd : forall G Delta sigma a1 a2,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd (sigma :: G) (map fm_shift Delta) (FmIff a1 a2) ->
  muIPV_nd G Delta (FmIff (FmExists sigma a1) (FmExists sigma a2)).
Proof.
  intros G Delta sigma a1 a2 Hs HD Ha.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf _) Ha) as [Hc1 [_ Hwa]].
  unfold wf_ctx in Hc1; simpl in Hc1; apply andb_true_iff in Hc1 as [_ Hc].
  assert (Hc1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
  destruct (wf_fm_and_inv _ _ _ Hwa) as [Ha12 _]; destruct (wf_fm_imp_inv _ _ _ Ha12) as [Ha1 Ha2].
  apply ipv_iff_intro; [apply WF_Exists; auto | apply WF_Exists; auto | |].
  - set (D1 := FmExists sigma a1 :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Exists; auto | exact HD]).
    eapply ND_ExistsE; [apply WF_Exists; auto | apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity] |].
    set (D2 := a1 :: map fm_shift D1); assert (HD2 : Forall (wf_fm (sigma :: G)) D2) by (constructor; [exact Ha1 | apply Forall_map_fm_shift; auto]).
    unfold fm_shift; cbn [fm_ren]; apply ND_ExistsI with (t := TmVar 0);
      [ apply (wf_fm_ren (sigma :: G) (sigma :: sigma :: G) (up_ren S) a2 Ha2 (wf_ctx_cons sigma _ Hs Hc1)); intros [|j] ty Hj; exact Hj
      | apply T_Var; [exact Hc1 | reflexivity]
      | rewrite fm_subst0_Var0_up_ren_S;
          exact (nd_iff_l _ _ _ _ _ _ (ND_WeakHyp _ _ _ (map fm_shift Delta) D2 _ HD2 (fun x Hx => or_intror (or_intror Hx)) Ha)
                   (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ D2 a1 Hc1 HD2 (or_introl eq_refl))) ].
  - set (D1 := FmExists sigma a2 :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Exists; auto | exact HD]).
    eapply ND_ExistsE; [apply WF_Exists; auto | apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity] |].
    set (D2 := a2 :: map fm_shift D1); assert (HD2 : Forall (wf_fm (sigma :: G)) D2) by (constructor; [exact Ha2 | apply Forall_map_fm_shift; auto]).
    unfold fm_shift; cbn [fm_ren]; apply ND_ExistsI with (t := TmVar 0);
      [ apply (wf_fm_ren (sigma :: G) (sigma :: sigma :: G) (up_ren S) a1 Ha1 (wf_ctx_cons sigma _ Hs Hc1)); intros [|j] ty Hj; exact Hj
      | apply T_Var; [exact Hc1 | reflexivity]
      | rewrite fm_subst0_Var0_up_ren_S;
          exact (nd_iff_r _ _ _ _ _ _ (ND_WeakHyp _ _ _ (map fm_shift Delta) D2 _ HD2 (fun x Hx => or_intror (or_intror Hx)) Ha)
                   (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ D2 a2 Hc1 HD2 (or_introl eq_refl))) ].
Qed.

Lemma wf_pv_tm_unshift : forall m t,
  wf_pv_tm (S m) (pv_tm_shift t) ->
  wf_pv_tm m t.
Proof.
  intros m t; revert m; pattern t; apply pv_tm_ind_full.
  - intros i m Hw; inversion Hw; apply WF_PVVar; lia.
  - intros m _; apply WF_PVNil.
  - intros b s0 IH m Hw; inversion Hw; subst; apply WF_PVCons; apply IH; assumption.
  - intros s1 s2 IH1 IH2 m Hw; inversion Hw; subst; apply WF_PVSmash; [apply IH1 | apply IH2]; assumption.
  - intros k c args IH m Hw; inversion Hw; subst; rewrite map_length in *;
      apply WF_PVCobham; auto;
      rewrite Forall_forall in *; intros a Ha; apply (IH a Ha); auto using in_map.
  - intros k f args IH m Hw; inversion Hw; subst; rewrite map_length in *;
      apply WF_PVWordOp; auto;
      rewrite Forall_forall in *; intros a Ha; apply (IH a Ha); auto using in_map.
Qed.

Lemma pv_Delta0_b_to_Delta0 : forall Phi,
  is_pv_Delta0_b Phi ->
  forall m,
    wf_pv1_fm m Phi ->
    exists phi,
      is_Delta0 phi /\
      wf_fm (repeat TyW2 m) phi /\
      muIPV_nd (repeat TyW2 m) [] (FmIff (pv1_fm_to_fm Phi) phi).
Proof.
  intros Phi H; induction H; intros m Hwf.
  - exists FmBot; split; [apply D0_Bot | split; [apply WF_Bot, wf_ctx_repeat_W2 | apply ipv_iff_refl_nd; [apply wf_ctx_repeat_W2 | constructor | apply WF_Bot, wf_ctx_repeat_W2]]].
  - inversion Hwf as [| ? ? ? Hs Ht | | | | |]; subst.
    exists (FmEq TyW2 (pv_tm_to_tm s) (pv_tm_to_tm t)); split; [apply D0_Eq | split].
    + apply WF_Eq; apply has_type_pv_tm_to_tm; assumption.
    + apply ipv_iff_refl_nd; [apply wf_ctx_repeat_W2 | constructor | apply WF_Eq; apply has_type_pv_tm_to_tm; assumption].
  - inversion Hwf as [| | | ? ? ? HwA HwB | | |]; subst.
    destruct (IHis_pv_Delta0_b1 m HwA) as [a [Ha [Hwa HiffA]]],
             (IHis_pv_Delta0_b2 m HwB) as [b [Hb [Hwb HiffB]]].
    exists (FmAnd a b); split; [apply D0_And; auto | split; [apply WF_And; auto |]].
    apply ipv_and_cong_nd; auto.
  - inversion Hwf as [| | | | ? ? ? HwA HwB | |]; subst.
    destruct (IHis_pv_Delta0_b1 m HwA) as [a [Ha [Hwa HiffA]]],
             (IHis_pv_Delta0_b2 m HwB) as [b [Hb [Hwb HiffB]]].
    exists (FmOr a b); split; [apply D0_Or; auto | split; [apply WF_Or; auto |]].
    apply ipv_or_cong_nd; auto.
  - inversion Hwf as [| | ? ? ? HwA HwB | | | |]; subst.
    destruct (IHis_pv_Delta0_b1 m HwA) as [a [Ha [Hwa HiffA]]],
             (IHis_pv_Delta0_b2 m HwB) as [b [Hb [Hwb HiffB]]].
    exists (FmImp a b); split; [apply D0_Imp; auto | split; [apply WF_Imp; auto |]].
    apply ipv_imp_cong_nd; auto.
  - (* PVSharpForall *)
    unfold PVSharpForall in Hwf; inversion Hwf as [| | | | | ? ? HwImp |]; subst.
    inversion HwImp as [| | ? ? ? HwLe HwA | | | |]; subst.
    inversion HwLe as [| ? ? ? HwDLe _ | | | | |]; subst.
    unfold pv_dyadic_le in HwDLe; inversion HwDLe as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? HwLen _]; subst.
    unfold pv_w2_len_dyadic in HwLen; inversion HwLen as [| | | | | ? ? ? _ _ Hargs3]; subst.
    inversion Hargs3 as [| ? ? Hs_sh _]; subst; pose proof (wf_pv_tm_unshift m s Hs_sh) as Hs.
    destruct (IHis_pv_Delta0_b (S m) HwA) as [phi_a [HDa [Hwphi HiffA]]].
    exists (FmBForallSub TyN1 TyN1 (TmListLen TyTwo (pv_tm_to_tm s))
              (fm_subst (scons (TmTal2Bin (TmVar 0)) (fun j => TmVar (S j))) phi_a)).
    split; [apply D0_BForallSub, is_Delta0_subst; exact HDa | split].
    + eapply wf_fm_BForallSub; [reflexivity | apply has_type_ListLen, has_type_pv_tm_to_tm; exact Hs |].
      eapply wf_fm_subst; [exact Hwphi | apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] |].
      intros [|j] ty Hj; simpl in *;
        [ inversion Hj; subst; apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity]
        | apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | exact Hj] ].
    + exact (ipv_sharp_forall_circ_nd m s A phi_a Hs HwA Hwphi HiffA).
  - (* PVSharpExists *)
    unfold PVSharpExists in Hwf; inversion Hwf as [| | | | | | ? ? HwAnd]; subst.
    inversion HwAnd as [| | | ? ? ? HwLe HwA | | |]; subst.
    inversion HwLe as [| ? ? ? HwDLe _ | | | | |]; subst.
    unfold pv_dyadic_le in HwDLe; inversion HwDLe as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? HwLen _]; subst.
    unfold pv_w2_len_dyadic in HwLen; inversion HwLen as [| | | | | ? ? ? _ _ Hargs3]; subst.
    inversion Hargs3 as [| ? ? Hs_sh _]; subst; pose proof (wf_pv_tm_unshift m s Hs_sh) as Hs.
    destruct (IHis_pv_Delta0_b (S m) HwA) as [phi_a [HDa [Hwphi HiffA]]].
    exists (FmBExistsSub TyN1 TyN1 (TmListLen TyTwo (pv_tm_to_tm s))
              (fm_subst (scons (TmTal2Bin (TmVar 0)) (fun j => TmVar (S j))) phi_a)).
    split; [apply D0_BExistsSub, is_Delta0_subst; exact HDa | split].
    + eapply wf_fm_BExistsSub; [reflexivity | apply has_type_ListLen, has_type_pv_tm_to_tm; exact Hs |].
      eapply wf_fm_subst; [exact Hwphi | apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] |].
      intros [|j] ty Hj; simpl in *;
        [ inversion Hj; subst; apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity]
        | apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | exact Hj] ].
    + exact (ipv_sharp_exists_circ_nd m s A phi_a Hs HwA Hwphi HiffA).
  - (* PVSharpForallSub *)
    unfold PVSharpForallSub in Hwf; inversion Hwf as [| | | | | ? ? HwImp |]; subst.
    inversion HwImp as [| | ? ? ? HwSub HwA | | | |]; subst.
    inversion HwSub as [| ? ? ? HwSW _ | | | | |]; subst.
    unfold pv_sub_w2 in HwSW; inversion HwSW as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? Hs_sh _]; subst;
      pose proof (wf_pv_tm_unshift m s Hs_sh) as Hs.
    destruct (IHis_pv_Delta0_b (S m) HwA) as [phi_a [HDa [Hwphi HiffA]]].
    exists (FmBForallSub TyW2 TyW2 (pv_tm_to_tm s) phi_a).
    split; [apply D0_BForallSub; exact HDa | split].
    + eapply wf_fm_BForallSub; [reflexivity | apply has_type_pv_tm_to_tm; exact Hs | exact Hwphi].
    + unfold PVSharpForallSub, FmBForallSub; cbn [pv1_fm_to_fm].
      apply ipv_forall_cong_nd; [reflexivity | constructor |].
      pose proof (pv1_fm_to_fm_PVSubW2_iff_nd (S m) [] (PVVar 0) (pv_tm_shift s)
                    (Forall_nil _) (WF_PVVar (S m) 0 ltac:(lia))
                    (wf_pv_tm_ren m (S m) S s Hs (fun i Hi => ltac:(lia)))) as Hsub_iff.
      cbn [pv_tm_to_tm] in Hsub_iff; rewrite (pv_tm_to_tm_shift_W2 m s Hs) in Hsub_iff.
      exact (ipv_imp_cong_nd _ _ _ _ _ _ Hsub_iff HiffA).
  - (* PVSharpExistsSub *)
    unfold PVSharpExistsSub in Hwf; inversion Hwf as [| | | | | | ? ? HwAnd]; subst.
    inversion HwAnd as [| | | ? ? ? HwSub HwA | | |]; subst.
    inversion HwSub as [| ? ? ? HwSW _ | | | | |]; subst.
    unfold pv_sub_w2 in HwSW; inversion HwSW as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? Hs_sh _]; subst;
      pose proof (wf_pv_tm_unshift m s Hs_sh) as Hs.
    destruct (IHis_pv_Delta0_b (S m) HwA) as [phi_a [HDa [Hwphi HiffA]]].
    exists (FmBExistsSub TyW2 TyW2 (pv_tm_to_tm s) phi_a).
    split; [apply D0_BExistsSub; exact HDa | split].
    + eapply wf_fm_BExistsSub; [reflexivity | apply has_type_pv_tm_to_tm; exact Hs | exact Hwphi].
    + unfold PVSharpExistsSub, FmBExistsSub; cbn [pv1_fm_to_fm].
      apply ipv_exists_cong_nd; [reflexivity | constructor |].
      pose proof (pv1_fm_to_fm_PVSubW2_iff_nd (S m) [] (PVVar 0) (pv_tm_shift s)
                    (Forall_nil _) (WF_PVVar (S m) 0 ltac:(lia))
                    (wf_pv_tm_ren m (S m) S s Hs (fun i Hi => ltac:(lia)))) as Hsub_iff.
      cbn [pv_tm_to_tm] in Hsub_iff; rewrite (pv_tm_to_tm_shift_W2 m s Hs) in Hsub_iff.
      exact (ipv_and_cong_nd _ _ _ _ _ _ Hsub_iff HiffA).
Qed.

Theorem pv_PH_b_to_PH_Prec :
  (forall i Phi,
     is_pv_Sigma_b i Phi ->
     forall m,
       wf_pv1_fm m Phi ->
       exists phi,
         is_SigmaPrec i phi /\
         wf_fm (repeat TyW2 m) phi /\
         muIPV_nd (repeat TyW2 m) [] (FmIff (pv1_fm_to_fm Phi) phi)) /\
  (forall i Phi,
     is_pv_Pi_b i Phi ->
     forall m,
       wf_pv1_fm m Phi ->
       exists phi,
         is_PiPrec i phi /\
         wf_fm (repeat TyW2 m) phi /\
         muIPV_nd (repeat TyW2 m) [] (FmIff (pv1_fm_to_fm Phi) phi)).
Proof.
  apply is_pv_PH_b_mutind.
  - (* PVSB_Zero *)
    intros A H0 m Hwf; destruct (pv_Delta0_b_to_Delta0 A H0 m Hwf) as [phi [HD [Hw Hiff]]].
    exists phi; split; [apply SP_Zero; exact HD | split; assumption].
  - (* PVSB_FromPrevSigma *)
    intros i A _ IH m Hwf; destruct (IH m Hwf) as [phi [Hs [Hw Hiff]]].
    exists phi; split; [apply SP_FromPrevSigma; exact Hs | split; assumption].
  - (* PVSB_FromPrevPi *)
    intros i A _ IH m Hwf; destruct (IH m Hwf) as [phi [Hp [Hw Hiff]]].
    exists phi; split; [apply SP_FromPrevPi; exact Hp | split; assumption].
  - (* PVSB_And *)
    intros i A B _ IHA _ IHB m Hwf; inversion Hwf as [| | | ? ? ? HwA HwB | | |]; subst.
    destruct (IHA m HwA) as [a [Ha [Hwa HiffA]]], (IHB m HwB) as [b [Hb [Hwb HiffB]]].
    exists (FmAnd a b); split; [apply SP_And; auto | split; [apply WF_And; auto | apply ipv_and_cong_nd; auto]].
  - (* PVSB_Or *)
    intros i A B _ IHA _ IHB m Hwf; inversion Hwf as [| | | | ? ? ? HwA HwB | |]; subst.
    destruct (IHA m HwA) as [a [Ha [Hwa HiffA]]], (IHB m HwB) as [b [Hb [Hwb HiffB]]].
    exists (FmOr a b); split; [apply SP_Or; auto | split; [apply WF_Or; auto | apply ipv_or_cong_nd; auto]].
  - (* PVSB_Imp *)
    intros i A B _ IHA _ IHB m Hwf; inversion Hwf as [| | ? ? ? HwA HwB | | | |]; subst.
    destruct (IHA m HwA) as [a [Ha [Hwa HiffA]]], (IHB m HwB) as [b [Hb [Hwb HiffB]]].
    exists (FmImp a b); split; [apply SP_Imp; auto | split; [apply WF_Imp; auto | apply ipv_imp_cong_nd; auto]].
  - (* PVSB_SharpForall *)
    intros i s A _ IHA m Hwf.
    unfold PVSharpForall in Hwf; inversion Hwf as [| | | | | ? ? HwImp |]; subst.
    inversion HwImp as [| | ? ? ? HwLe HwA | | | |]; subst.
    inversion HwLe as [| ? ? ? HwDLe _ | | | | |]; subst.
    unfold pv_dyadic_le in HwDLe; inversion HwDLe as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? HwLen _]; subst.
    unfold pv_w2_len_dyadic in HwLen; inversion HwLen as [| | | | | ? ? ? _ _ Hargs3]; subst.
    inversion Hargs3 as [| ? ? Hs_sh _]; subst; apply wf_pv_tm_unshift in Hs_sh.
    destruct (IHA (S m) HwA) as [phi_a [Ha [Hwphi HiffA]]].
    exists (FmBForallSub TyN1 TyN1 (TmListLen TyTwo (pv_tm_to_tm s))
              (fm_subst (scons (TmTal2Bin (TmVar 0)) (fun j => TmVar (S j))) phi_a)).
    split; [apply SP_BForallSub, (proj1 is_PH_subst (S i)); exact Ha | split].
    + eapply wf_fm_BForallSub; [reflexivity | apply has_type_ListLen, has_type_pv_tm_to_tm; exact Hs_sh |].
      eapply wf_fm_subst; [exact Hwphi | apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] |].
      intros [|j] ty Hj; simpl in *;
        [ inversion Hj; subst; apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity]
        | apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | exact Hj] ].
    + exact (ipv_sharp_forall_circ_nd m s A phi_a Hs_sh HwA Hwphi HiffA).
  - (* PVSB_SharpExists *)
    intros i s A _ IHA m Hwf.
    unfold PVSharpExists in Hwf; inversion Hwf as [| | | | | | ? ? HwAnd]; subst.
    inversion HwAnd as [| | | ? ? ? HwLe HwA | | |]; subst.
    inversion HwLe as [| ? ? ? HwDLe _ | | | | |]; subst.
    unfold pv_dyadic_le in HwDLe; inversion HwDLe as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? HwLen _]; subst.
    unfold pv_w2_len_dyadic in HwLen; inversion HwLen as [| | | | | ? ? ? _ _ Hargs3]; subst.
    inversion Hargs3 as [| ? ? Hs_sh _]; subst; apply wf_pv_tm_unshift in Hs_sh.
    destruct (IHA (S m) HwA) as [phi_a [Ha [Hwphi HiffA]]].
    exists (FmBExistsSub TyN1 TyN1 (TmListLen TyTwo (pv_tm_to_tm s))
              (fm_subst (scons (TmTal2Bin (TmVar 0)) (fun j => TmVar (S j))) phi_a)).
    split; [apply SP_BExistsSub, (proj1 is_PH_subst (S i)); exact Ha | split].
    + eapply wf_fm_BExistsSub; [reflexivity | apply has_type_ListLen, has_type_pv_tm_to_tm; exact Hs_sh |].
      eapply wf_fm_subst; [exact Hwphi | apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] |].
      intros [|j] ty Hj; simpl in *;
        [ inversion Hj; subst; apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity]
        | apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | exact Hj] ].
    + exact (ipv_sharp_exists_circ_nd m s A phi_a Hs_sh HwA Hwphi HiffA).
  - (* PVSB_SharpForallSub *)
    intros i s A _ IHA m Hwf.
    unfold PVSharpForallSub in Hwf; inversion Hwf as [| | | | | ? ? HwImp |]; subst.
    inversion HwImp as [| | ? ? ? HwSub HwA | | | |]; subst.
    inversion HwSub as [| ? ? ? HwSW _ | | | | |]; subst.
    unfold pv_sub_w2 in HwSW; inversion HwSW as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? Hs_sh _]; subst; apply wf_pv_tm_unshift in Hs_sh.
    destruct (IHA (S m) HwA) as [phi_a [Ha [Hwphi HiffA]]].
    exists (FmBForallSub TyW2 TyW2 (pv_tm_to_tm s) phi_a).
    split; [apply SP_BForallSub; exact Ha | split].
    + eapply wf_fm_BForallSub; [reflexivity | apply has_type_pv_tm_to_tm; exact Hs_sh | exact Hwphi].
    + unfold PVSharpForallSub, FmBForallSub; cbn [pv1_fm_to_fm]; apply ipv_forall_cong_nd; [reflexivity | constructor |].
      pose proof (pv1_fm_to_fm_PVSubW2_iff_nd (S m) [] (PVVar 0) (pv_tm_shift s) (Forall_nil _)
                    (WF_PVVar (S m) 0 ltac:(lia)) (wf_pv_tm_ren m (S m) S s Hs_sh (fun j Hj => ltac:(lia)))) as Hsub_iff.
      cbn [pv_tm_to_tm] in Hsub_iff; rewrite (pv_tm_to_tm_shift_W2 m s Hs_sh) in Hsub_iff.
      exact (ipv_imp_cong_nd _ _ _ _ _ _ Hsub_iff HiffA).
  - (* PVSB_SharpExistsSub *)
    intros i s A _ IHA m Hwf.
    unfold PVSharpExistsSub in Hwf; inversion Hwf as [| | | | | | ? ? HwAnd]; subst.
    inversion HwAnd as [| | | ? ? ? HwSub HwA | | |]; subst.
    inversion HwSub as [| ? ? ? HwSW _ | | | | |]; subst.
    unfold pv_sub_w2 in HwSW; inversion HwSW as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? Hs_sh _]; subst; apply wf_pv_tm_unshift in Hs_sh.
    destruct (IHA (S m) HwA) as [phi_a [Ha [Hwphi HiffA]]].
    exists (FmBExistsSub TyW2 TyW2 (pv_tm_to_tm s) phi_a).
    split; [apply SP_BExistsSub; exact Ha | split].
    + eapply wf_fm_BExistsSub; [reflexivity | apply has_type_pv_tm_to_tm; exact Hs_sh | exact Hwphi].
    + unfold PVSharpExistsSub, FmBExistsSub; cbn [pv1_fm_to_fm]; apply ipv_exists_cong_nd; [reflexivity | constructor |].
      pose proof (pv1_fm_to_fm_PVSubW2_iff_nd (S m) [] (PVVar 0) (pv_tm_shift s) (Forall_nil _)
                    (WF_PVVar (S m) 0 ltac:(lia)) (wf_pv_tm_ren m (S m) S s Hs_sh (fun j Hj => ltac:(lia)))) as Hsub_iff.
      cbn [pv_tm_to_tm] in Hsub_iff; rewrite (pv_tm_to_tm_shift_W2 m s Hs_sh) in Hsub_iff.
      exact (ipv_and_cong_nd _ _ _ _ _ _ Hsub_iff HiffA).
  - (* PVSB_BExistsLe *)
    intros i t A _ IHA m Hwf.
    unfold PVBExistsLe in Hwf; inversion Hwf as [| | | | | | ? ? HwAnd]; subst.
    inversion HwAnd as [| | | ? ? ? HwLe HwA | | |]; subst.
    inversion HwLe as [| ? ? ? HwDLe _ | | | | |]; subst.
    unfold pv_dyadic_le in HwDLe; inversion HwDLe as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? Ht_sh _]; subst; apply wf_pv_tm_unshift in Ht_sh.
    destruct (IHA (S m) HwA) as [phi_a [Ha [Hwphi HiffA]]].
    set (t' := pv_tm_to_tm t).
    assert (Ht' : has_type (repeat TyW2 m) t' TyW2) by (apply has_type_pv_tm_to_tm; exact Ht_sh).
    exists (FmBExistsPrec TyW2 t' (FmAnd (FmDyadicLe (TmVar 0) (tm_shift t')) phi_a)).
    split.
    + apply SP_BExistsPrec, SP_And; [exact (proj1 (is_Delta0_in_PH (S i) _ (D0_Eq _ _ _))) | exact Ha].
    + split.
      * eapply wf_fm_BExistsPrec; [reflexivity | exact Ht' |].
        apply WF_And; [apply wf_fm_DyadicLe; [apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity] | apply has_type_weaken; [reflexivity | exact Ht']] | exact Hwphi].
      * unfold PVBExistsLe, FmBExistsPrec; cbn [pv1_fm_to_fm].
        apply ipv_exists_cong_nd; [reflexivity | constructor |].
        pose proof (pv1_fm_to_fm_PVLe_iff_nd (S m) [] (PVVar 0) (pv_tm_shift t) (Forall_nil _)
                      (WF_PVVar (S m) 0 ltac:(lia)) (wf_pv_tm_ren m (S m) S t Ht_sh (fun j Hj => ltac:(lia)))) as Hle_iff.
        cbn [pv_tm_to_tm] in Hle_iff; rewrite (pv_tm_to_tm_shift_W2 m t Ht_sh) in Hle_iff; fold t' in Hle_iff.
        set (G1 := TyW2 :: repeat TyW2 m).
        assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2]).
        assert (Hv0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
        assert (Ht'1 : has_type G1 (tm_shift t') TyW2) by (apply has_type_weaken; [reflexivity | exact Ht']).
        eapply ipv_iff_trans_nd; [exact (ipv_and_cong_nd _ _ _ _ _ _ Hle_iff HiffA) |].
        apply ipv_iff_intro.
        -- apply WF_And; [apply wf_fm_DyadicLe; auto | exact Hwphi].
        -- apply WF_And; [apply wf_fm_Prec with (sigma := TyW2) (tau := TyW2); auto | apply WF_And; [apply wf_fm_DyadicLe; auto | exact Hwphi]].
        -- set (D1 := [FmAnd (FmDyadicLe (TmVar 0) (tm_shift t')) phi_a]).
           assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_And; [apply wf_fm_DyadicLe; auto | exact Hwphi] | constructor]).
           pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G1 D1 _ Hc1 HD1 (or_introl eq_refl)) as Hh.
           apply ND_AndI; [exact (dyadic_le_norm_mono_nd G1 D1 (TmVar 0) (tm_shift t') HD1 Hv0 Ht'1 (ND_AndE1 _ _ _ _ _ _ Hh)) | exact Hh].
        -- apply ND_AndE2 with (phi := FmPrec (TmVar 0) (tm_shift t')).
           apply ND_Hyp; [exact Hc1 | constructor; [apply WF_And; [apply (wf_fm_Prec _ TyW2 TyW2); auto | apply WF_And; [apply wf_fm_DyadicLe; auto | exact Hwphi]] | constructor] | left; reflexivity].
  - (* PVSB_BExistsLen *)
    intros i t A _ IHA m Hwf.
    unfold PVBExistsLen in Hwf; inversion Hwf as [| | | | | | ? ? HwAnd]; subst.
    inversion HwAnd as [| | | ? ? ? HwLen HwA | | |]; subst.
    inversion HwLen as [| ? ? ? HwLL _ | | | | |]; subst.
    unfold pv_len_le in HwLL; inversion HwLL as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? Ht_sh _]; subst; apply wf_pv_tm_unshift in Ht_sh.
    destruct (IHA (S m) HwA) as [phi_a [Ha [Hwphi HiffA]]].
    exists (FmBExistsPrec TyW2 (pv_tm_to_tm t) phi_a).
    split; [apply SP_BExistsPrec; exact Ha | split].
    + eapply wf_fm_BExistsPrec; [reflexivity | apply has_type_pv_tm_to_tm; exact Ht_sh | exact Hwphi].
    + unfold PVBExistsLen, FmBExistsPrec; cbn [pv1_fm_to_fm]; apply ipv_exists_cong_nd; [reflexivity | constructor |].
      pose proof (pv1_fm_to_fm_PVLenLe_iff_nd (S m) [] (PVVar 0) (pv_tm_shift t) (Forall_nil _)
                    (WF_PVVar (S m) 0 ltac:(lia)) (wf_pv_tm_ren m (S m) S t Ht_sh (fun j Hj => ltac:(lia)))) as Hll_iff.
      cbn [pv_tm_to_tm] in Hll_iff; rewrite (pv_tm_to_tm_shift_W2 m t Ht_sh) in Hll_iff.
      exact (ipv_and_cong_nd _ _ _ _ _ _ Hll_iff HiffA).
  - (* PVPB_Zero *)
    intros A H0 m Hwf; destruct (pv_Delta0_b_to_Delta0 A H0 m Hwf) as [phi [HD [Hw Hiff]]].
    exists phi; split; [apply PP_Zero; exact HD | split; assumption].
  - (* PVPB_FromPrevSigma *)
    intros i A _ IH m Hwf; destruct (IH m Hwf) as [phi [Hs [Hw Hiff]]].
    exists phi; split; [apply PP_FromPrevSigma; exact Hs | split; assumption].
  - (* PVPB_FromPrevPi *)
    intros i A _ IH m Hwf; destruct (IH m Hwf) as [phi [Hp [Hw Hiff]]].
    exists phi; split; [apply PP_FromPrevPi; exact Hp | split; assumption].
  - (* PVPB_And *)
    intros i A B _ IHA _ IHB m Hwf; inversion Hwf as [| | | ? ? ? HwA HwB | | |]; subst.
    destruct (IHA m HwA) as [a [Ha [Hwa HiffA]]], (IHB m HwB) as [b [Hb [Hwb HiffB]]].
    exists (FmAnd a b); split; [apply PP_And; auto | split; [apply WF_And; auto | apply ipv_and_cong_nd; auto]].
  - (* PVPB_Or *)
    intros i A B _ IHA _ IHB m Hwf; inversion Hwf as [| | | | ? ? ? HwA HwB | |]; subst.
    destruct (IHA m HwA) as [a [Ha [Hwa HiffA]]], (IHB m HwB) as [b [Hb [Hwb HiffB]]].
    exists (FmOr a b); split; [apply PP_Or; auto | split; [apply WF_Or; auto | apply ipv_or_cong_nd; auto]].
  - (* PVPB_Imp *)
    intros i A B _ IHA _ IHB m Hwf; inversion Hwf as [| | ? ? ? HwA HwB | | | |]; subst.
    destruct (IHA m HwA) as [a [Ha [Hwa HiffA]]], (IHB m HwB) as [b [Hb [Hwb HiffB]]].
    exists (FmImp a b); split; [apply PP_Imp; auto | split; [apply WF_Imp; auto | apply ipv_imp_cong_nd; auto]].
  - (* PVPB_SharpForall *)
    intros i s A _ IHA m Hwf.
    unfold PVSharpForall in Hwf; inversion Hwf as [| | | | | ? ? HwImp |]; subst.
    inversion HwImp as [| | ? ? ? HwLe HwA | | | |]; subst.
    inversion HwLe as [| ? ? ? HwDLe _ | | | | |]; subst.
    unfold pv_dyadic_le in HwDLe; inversion HwDLe as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? HwLen _]; subst.
    unfold pv_w2_len_dyadic in HwLen; inversion HwLen as [| | | | | ? ? ? _ _ Hargs3]; subst.
    inversion Hargs3 as [| ? ? Hs_sh _]; subst; apply wf_pv_tm_unshift in Hs_sh.
    destruct (IHA (S m) HwA) as [phi_a [Ha [Hwphi HiffA]]].
    exists (FmBForallSub TyN1 TyN1 (TmListLen TyTwo (pv_tm_to_tm s))
              (fm_subst (scons (TmTal2Bin (TmVar 0)) (fun j => TmVar (S j))) phi_a)).
    split; [apply PP_BForallSub, (proj2 is_PH_subst (S i)); exact Ha | split].
    + eapply wf_fm_BForallSub; [reflexivity | apply has_type_ListLen, has_type_pv_tm_to_tm; exact Hs_sh |].
      eapply wf_fm_subst; [exact Hwphi | apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] |].
      intros [|j] ty Hj; simpl in *;
        [ inversion Hj; subst; apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity]
        | apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | exact Hj] ].
    + exact (ipv_sharp_forall_circ_nd m s A phi_a Hs_sh HwA Hwphi HiffA).
  - (* PVPB_SharpExists *)
    intros i s A _ IHA m Hwf.
    unfold PVSharpExists in Hwf; inversion Hwf as [| | | | | | ? ? HwAnd]; subst.
    inversion HwAnd as [| | | ? ? ? HwLe HwA | | |]; subst.
    inversion HwLe as [| ? ? ? HwDLe _ | | | | |]; subst.
    unfold pv_dyadic_le in HwDLe; inversion HwDLe as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? HwLen _]; subst.
    unfold pv_w2_len_dyadic in HwLen; inversion HwLen as [| | | | | ? ? ? _ _ Hargs3]; subst.
    inversion Hargs3 as [| ? ? Hs_sh _]; subst; apply wf_pv_tm_unshift in Hs_sh.
    destruct (IHA (S m) HwA) as [phi_a [Ha [Hwphi HiffA]]].
    exists (FmBExistsSub TyN1 TyN1 (TmListLen TyTwo (pv_tm_to_tm s))
              (fm_subst (scons (TmTal2Bin (TmVar 0)) (fun j => TmVar (S j))) phi_a)).
    split; [apply PP_BExistsSub, (proj2 is_PH_subst (S i)); exact Ha | split].
    + eapply wf_fm_BExistsSub; [reflexivity | apply has_type_ListLen, has_type_pv_tm_to_tm; exact Hs_sh |].
      eapply wf_fm_subst; [exact Hwphi | apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] |].
      intros [|j] ty Hj; simpl in *;
        [ inversion Hj; subst; apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity]
        | apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | exact Hj] ].
    + exact (ipv_sharp_exists_circ_nd m s A phi_a Hs_sh HwA Hwphi HiffA).
  - (* PVPB_SharpForallSub *)
    intros i s A _ IHA m Hwf.
    unfold PVSharpForallSub in Hwf; inversion Hwf as [| | | | | ? ? HwImp |]; subst.
    inversion HwImp as [| | ? ? ? HwSub HwA | | | |]; subst.
    inversion HwSub as [| ? ? ? HwSW _ | | | | |]; subst.
    unfold pv_sub_w2 in HwSW; inversion HwSW as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? Hs_sh _]; subst; apply wf_pv_tm_unshift in Hs_sh.
    destruct (IHA (S m) HwA) as [phi_a [Ha [Hwphi HiffA]]].
    exists (FmBForallSub TyW2 TyW2 (pv_tm_to_tm s) phi_a).
    split; [apply PP_BForallSub; exact Ha | split].
    + eapply wf_fm_BForallSub; [reflexivity | apply has_type_pv_tm_to_tm; exact Hs_sh | exact Hwphi].
    + unfold PVSharpForallSub, FmBForallSub; cbn [pv1_fm_to_fm]; apply ipv_forall_cong_nd; [reflexivity | constructor |].
      pose proof (pv1_fm_to_fm_PVSubW2_iff_nd (S m) [] (PVVar 0) (pv_tm_shift s) (Forall_nil _)
                    (WF_PVVar (S m) 0 ltac:(lia)) (wf_pv_tm_ren m (S m) S s Hs_sh (fun j Hj => ltac:(lia)))) as Hsub_iff.
      cbn [pv_tm_to_tm] in Hsub_iff; rewrite (pv_tm_to_tm_shift_W2 m s Hs_sh) in Hsub_iff.
      exact (ipv_imp_cong_nd _ _ _ _ _ _ Hsub_iff HiffA).
  - (* PVPB_SharpExistsSub *)
    intros i s A _ IHA m Hwf.
    unfold PVSharpExistsSub in Hwf; inversion Hwf as [| | | | | | ? ? HwAnd]; subst.
    inversion HwAnd as [| | | ? ? ? HwSub HwA | | |]; subst.
    inversion HwSub as [| ? ? ? HwSW _ | | | | |]; subst.
    unfold pv_sub_w2 in HwSW; inversion HwSW as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? Hs_sh _]; subst; apply wf_pv_tm_unshift in Hs_sh.
    destruct (IHA (S m) HwA) as [phi_a [Ha [Hwphi HiffA]]].
    exists (FmBExistsSub TyW2 TyW2 (pv_tm_to_tm s) phi_a).
    split; [apply PP_BExistsSub; exact Ha | split].
    + eapply wf_fm_BExistsSub; [reflexivity | apply has_type_pv_tm_to_tm; exact Hs_sh | exact Hwphi].
    + unfold PVSharpExistsSub, FmBExistsSub; cbn [pv1_fm_to_fm]; apply ipv_exists_cong_nd; [reflexivity | constructor |].
      pose proof (pv1_fm_to_fm_PVSubW2_iff_nd (S m) [] (PVVar 0) (pv_tm_shift s) (Forall_nil _)
                    (WF_PVVar (S m) 0 ltac:(lia)) (wf_pv_tm_ren m (S m) S s Hs_sh (fun j Hj => ltac:(lia)))) as Hsub_iff.
      cbn [pv_tm_to_tm] in Hsub_iff; rewrite (pv_tm_to_tm_shift_W2 m s Hs_sh) in Hsub_iff.
      exact (ipv_and_cong_nd _ _ _ _ _ _ Hsub_iff HiffA).
  - (* PVPB_BForallLe *)
    intros i t A _ IHA m Hwf.
    unfold PVBForallLe in Hwf; inversion Hwf as [| | | | | ? ? HwImp |]; subst.
    inversion HwImp as [| | ? ? ? HwLe HwA | | | |]; subst.
    inversion HwLe as [| ? ? ? HwDLe _ | | | | |]; subst.
    unfold pv_dyadic_le in HwDLe; inversion HwDLe as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? Ht_sh _]; subst; apply wf_pv_tm_unshift in Ht_sh.
    destruct (IHA (S m) HwA) as [phi_a [Ha [Hwphi HiffA]]].
    set (t' := pv_tm_to_tm t).
    assert (Ht' : has_type (repeat TyW2 m) t' TyW2) by (apply has_type_pv_tm_to_tm; exact Ht_sh).
    exists (FmBForallPrec TyW2 t' (FmImp (FmDyadicLe (TmVar 0) (tm_shift t')) phi_a)).
    split.
    + apply PP_BForallPrec, PP_Imp; [exact (proj1 (is_Delta0_in_PH (S i) _ (D0_Eq _ _ _))) | exact Ha].
    + split.
      * eapply wf_fm_BForallPrec; [reflexivity | exact Ht' |].
        apply WF_Imp; [apply wf_fm_DyadicLe; [apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity] | apply has_type_weaken; [reflexivity | exact Ht']] | exact Hwphi].
      * unfold PVBForallLe, FmBForallPrec; cbn [pv1_fm_to_fm].
        apply ipv_forall_cong_nd; [reflexivity | constructor |].
        pose proof (pv1_fm_to_fm_PVLe_iff_nd (S m) [] (PVVar 0) (pv_tm_shift t) (Forall_nil _)
                      (WF_PVVar (S m) 0 ltac:(lia)) (wf_pv_tm_ren m (S m) S t Ht_sh (fun j Hj => ltac:(lia)))) as Hle_iff.
        cbn [pv_tm_to_tm] in Hle_iff; rewrite (pv_tm_to_tm_shift_W2 m t Ht_sh) in Hle_iff; fold t' in Hle_iff.
        set (G1 := TyW2 :: repeat TyW2 m).
        assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2]).
        assert (Hv0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
        assert (Ht'1 : has_type G1 (tm_shift t') TyW2) by (apply has_type_weaken; [reflexivity | exact Ht']).
        eapply ipv_iff_trans_nd; [exact (ipv_imp_cong_nd _ _ _ _ _ _ Hle_iff HiffA) |].
        apply ipv_iff_intro.
        -- apply WF_Imp; [apply wf_fm_DyadicLe; auto | exact Hwphi].
        -- apply WF_Imp; [apply (wf_fm_Prec _ TyW2 TyW2); auto | apply WF_Imp; [apply wf_fm_DyadicLe; auto | exact Hwphi]].
        -- apply ND_ImpI; [apply (wf_fm_Prec _ TyW2 TyW2); auto |].
           apply ND_Hyp; [exact Hc1 | constructor; [apply (wf_fm_Prec _ TyW2 TyW2); auto | constructor; [apply WF_Imp; [apply wf_fm_DyadicLe; auto | exact Hwphi] | constructor]] | right; left; reflexivity].
        -- apply ND_ImpI; [apply wf_fm_DyadicLe; auto |].
           set (D1 := [FmDyadicLe (TmVar 0) (tm_shift t');
                       FmImp (FmPrec (TmVar 0) (tm_shift t')) (FmImp (FmDyadicLe (TmVar 0) (tm_shift t')) phi_a)]).
           assert (HD1 : Forall (wf_fm G1) D1)
             by (constructor; [apply wf_fm_DyadicLe; auto | constructor; [apply WF_Imp; [apply (wf_fm_Prec _ TyW2 TyW2); auto | apply WF_Imp; [apply wf_fm_DyadicLe; auto | exact Hwphi]] | constructor]]).
           pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G1 D1 _ Hc1 HD1 (or_introl eq_refl)) as Hdl.
           exact (ND_ImpE _ _ _ _ _ _
                    (ND_ImpE _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G1 D1 _ Hc1 HD1 (or_intror (or_introl eq_refl)))
                       (dyadic_le_norm_mono_nd G1 D1 (TmVar 0) (tm_shift t') HD1 Hv0 Ht'1 Hdl))
                    Hdl).
  - (* PVPB_BForallLen *)
    intros i t A _ IHA m Hwf.
    unfold PVBForallLen in Hwf; inversion Hwf as [| | | | | ? ? HwImp |]; subst.
    inversion HwImp as [| | ? ? ? HwLen HwA | | | |]; subst.
    inversion HwLen as [| ? ? ? HwLL _ | | | | |]; subst.
    unfold pv_len_le in HwLL; inversion HwLL as [| | | | | ? ? ? _ _ Hargs]; subst.
    inversion Hargs as [| ? ? _ Hargs2]; subst; inversion Hargs2 as [| ? ? Ht_sh _]; subst; apply wf_pv_tm_unshift in Ht_sh.
    destruct (IHA (S m) HwA) as [phi_a [Ha [Hwphi HiffA]]].
    exists (FmBForallPrec TyW2 (pv_tm_to_tm t) phi_a).
    split; [apply PP_BForallPrec; exact Ha | split].
    + eapply wf_fm_BForallPrec; [reflexivity | apply has_type_pv_tm_to_tm; exact Ht_sh | exact Hwphi].
    + unfold PVBForallLen, FmBForallPrec; cbn [pv1_fm_to_fm]; apply ipv_forall_cong_nd; [reflexivity | constructor |].
      pose proof (pv1_fm_to_fm_PVLenLe_iff_nd (S m) [] (PVVar 0) (pv_tm_shift t) (Forall_nil _)
                    (WF_PVVar (S m) 0 ltac:(lia)) (wf_pv_tm_ren m (S m) S t Ht_sh (fun j Hj => ltac:(lia)))) as Hll_iff.
      cbn [pv_tm_to_tm] in Hll_iff; rewrite (pv_tm_to_tm_shift_W2 m t Ht_sh) in Hll_iff.
      exact (ipv_imp_cong_nd _ _ _ _ _ _ Hll_iff HiffA).
Qed.
