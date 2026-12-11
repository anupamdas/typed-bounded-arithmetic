(** * BHTi2Equivalences: Section 7.3: equivalent axiomatisations of [\mu T^i_2] and lexicographic minimality (Theorem 7.8(b)). *)

From Coq Require Import Bool Arith Lia List.
From MuPV Require Export BHDyadicAddSub.
Import ListNotations.

Local Opaque TmDyadicAdd TmDyadicSub TmDyadicSucc.

(* ========================================================================= *)
(** ** Section 7.3 (Part 3B.2-3a): Order-Preservation of [\mathsf{enc}_{\mathsf{W}_2}]
       and Theorem 7.8(b) ([\mathsf{thm:mu-ti2-props}(b)]) *)
(* ========================================================================= *)

(** *** 1. Exact Unfolding of [\mathsf{enc}_{\mathsf{2}}] and [\mathsf{enc}_{\mathsf{W}_2}] in [\mu\mathsf{IPV}] *)

Lemma enc_Two_eq_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta
    (FmEq TyW2 (enc_ap TyTwo b)
               (TmCons TyTwo b (TmCons TyTwo TmFalse (TmNil TyTwo)))).
Proof.
  intros G Delta b HDel Hb; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  assert (Hc0 : has_type G (TmCons TyTwo TmFalse (TmNil TyTwo)) TyW2)
    by (apply has_type_Cons; [exact Hff | exact Hnil]).
  assert (Hbr_f : has_type (TyOne :: G) (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo))) TyW2)
    by (apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]]).
  assert (Hbr_t : has_type (TyOne :: G) (TmCons TyTwo TmTrue (TmCons TyTwo TmFalse (TmNil TyTwo))) TyW2)
    by (apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]]).
  assert (Hef : muIPV_nd G Delta
    (FmEq TyW2 (enc_ap TyTwo TmFalse)
               (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo))))).
  { unfold enc_ap, enc_tm; simpl penc_k; unfold tm_subst0; cbn [tm_subst scons];
      rewrite ?tm_subst_Cons, ?tm_subst_False, ?tm_subst_True, ?tm_subst_Nil.
    pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyOne TyW2 TmUnit
                  (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo)))
                  (TmCons TyTwo TmTrue (TmCons TyTwo TmFalse (TmNil TyTwo)))
                  eq_refl (T_Unit G Hctx) Hbr_f Hbr_t) as Hax.
    unfold tm_subst0 in Hax; rewrite ?tm_subst_Cons, ?tm_subst_False, ?tm_subst_Nil in Hax.
    apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Het : muIPV_nd G Delta
    (FmEq TyW2 (enc_ap TyTwo TmTrue)
               (TmCons TyTwo TmTrue (TmCons TyTwo TmFalse (TmNil TyTwo))))).
  { unfold enc_ap, enc_tm; simpl penc_k; unfold tm_subst0; cbn [tm_subst scons];
      rewrite ?tm_subst_Cons, ?tm_subst_False, ?tm_subst_True, ?tm_subst_Nil.
    pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyOne TyW2 TmUnit
                  (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo)))
                  (TmCons TyTwo TmTrue (TmCons TyTwo TmFalse (TmNil TyTwo)))
                  eq_refl (T_Unit G Hctx) Hbr_f Hbr_t) as Hax.
    unfold tm_subst0 in Hax; rewrite ?tm_subst_Cons, ?tm_subst_False, ?tm_subst_True, ?tm_subst_Nil in Hax.
    apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hf_enc : has_type (TyTwo :: G) (enc_ap TyTwo (TmVar 0)) TyW2)
    by (apply has_type_enc_ap; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  assert (Hsub_enc : forall v, tm_subst0 v (enc_ap TyTwo (TmVar 0)) = enc_ap TyTwo v)
    by (intro v; unfold enc_ap, tm_subst0 at 1; exact (closed1_subst0_subst TyTwo TyW2 (enc_tm TyTwo) (TmVar 0) (scons v TmVar) (has_type_enc_tm TyTwo eq_refl))).
  eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact Hb] | |].
  - set (D1 := FmEq TyTwo b TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
    pose proof (ipv_eq_cong G D1 TyTwo TyW2 (enc_ap TyTwo (TmVar 0)) b TmFalse Hf_enc
                  (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc1;
      rewrite !Hsub_enc in Hc1.
    eapply ipv_eq_trans; [exact Hc1 |].
    eapply ipv_eq_trans;
      [ exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq _ _ _ _ Hb Hff) Hef)
      | apply ipv_cons_cong_W2_nd;
          [ exact HD1 | exact Hff | exact Hb | exact Hc0 | exact Hc0
          | apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]
          | apply ND_EqI; [exact HD1 | exact Hc0] ] ].
  - set (D1 := FmEq TyTwo b TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
    pose proof (ipv_eq_cong G D1 TyTwo TyW2 (enc_ap TyTwo (TmVar 0)) b TmTrue Hf_enc
                  (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc1;
      rewrite !Hsub_enc in Hc1.
    eapply ipv_eq_trans; [exact Hc1 |].
    eapply ipv_eq_trans;
      [ exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq _ _ _ _ Hb Htt) Het)
      | apply ipv_cons_cong_W2_nd;
          [ exact HD1 | exact Htt | exact Hb | exact Hc0 | exact Hc0
          | apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]
          | apply ND_EqI; [exact HD1 | exact Hc0] ] ].
Qed.

Lemma enc_W2_nil_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta
    (FmEq TyW2 (enc_ap TyW2 (TmNil TyTwo))
               (TmCons TyTwo TmTrue (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo))))).
Proof.
  intros G Delta Hctx HDel.
  set (w0 := TmInl TyOne (TyProd TyTwo TyW2) TmUnit).
  assert (Hw0 : has_type G w0 (unfold_mu (ty_subst (up_ty (list_ty_subst (repeat TyW2 0))) (FList TyTwo))))
    by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  pose proof (penc_k_mu_beta_nd (FList TyTwo) 0 G Delta w0 eq_refl HDel Hw0) as Hbeta.
  change (tm_subst0 (TmIn (ty_subst (up_ty (list_ty_subst (repeat TyW2 0))) (FList TyTwo)) w0)
                    (penc_k 0 (TyMu (FList TyTwo))))
    with (enc_ap TyW2 (TmNil TyTwo)) in Hbeta.
  change (ty_subst (up_ty (list_ty_subst (repeat TyW2 0))) (FList TyTwo))
    with (FList TyTwo) in Hbeta.
  change (penc_k 0 (TyMu (FList TyTwo))) with (enc_tm TyW2) in Hbeta.
  set (br := enc_tm TyW2).
  assert (Hbs : has_type_branches G [TyW2] [TyW2] [br])
    by (apply TB_Cons; [apply closed1_weaken_ctx; [reflexivity | exact Hctx | exact (has_type_enc_tm TyW2 eq_refl)] | apply TB_Nil]).
  assert (Hd5 : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
      (TmMap (FList TyTwo) w0 [br])
      (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne TmUnit [br]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumL Intuitionistic G TyOne (TyProd TyTwo (TyVar 0)) [TyW2] [TyW2] [br] TmUnit
                                            Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbs (T_Unit G Hctx))]).
  assert (Hm1_ty : has_type G (TmMap TyOne TmUnit [br]) TyOne)
    by (exact (T_Map G TyOne [TyW2] [TyW2] TmUnit [br] Hctx eq_refl eq_refl eq_refl eq_refl (T_Unit G Hctx) Hbs)).
  assert (Hm1_eq : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [br]) TmUnit))
    by (apply ND_Ax; [exact HDel | apply (Ax_D1_One Intuitionistic G _ Hm1_ty)]).
  assert (Hf_inl : has_type (TyOne :: G) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)) (TySum TyOne (TyProd TyTwo TyW2)))
    by (apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyOne _ _ _ _ Hf_inl Hm1_eq) as Hinl_eq;
    unfold tm_subst0 in Hinl_eq; cbn [tm_subst scons] in Hinl_eq.
  assert (Hmap_eq : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2)) (TmMap (FList TyTwo) w0 [br]) w0))
    by (eapply ipv_eq_trans; [exact Hd5 | exact Hinl_eq]).
  set (P1 := penc_k 1 (FList TyTwo)).
  assert (HP1 : has_type [TySum TyOne (TyProd TyTwo TyW2)] P1 TyW2)
    by (exact (has_type_penc_k (FList TyTwo) 1 eq_refl)).
  pose proof (ipv_eq_cong G Delta _ TyW2 P1 _ _
                (closed1_weaken_ctx (TySum TyOne (TyProd TyTwo TyW2)) TyW2 P1 G eq_refl Hctx HP1) Hmap_eq) as Hp1_cong.
  assert (Hp1_beta : muIPV_nd G Delta
    (FmEq TyW2 (tm_subst0 w0 P1)
               (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo))))).
  { set (HP2 := has_type_penc_k (TyProd TyTwo (TyVar 0)) 1 eq_refl).
    unfold w0;
      change P1 with
        (TmCase (TmVar 0)
          (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo)))
          (TmCons TyTwo TmTrue (penc_k 1 (TyProd TyTwo (TyVar 0))))).
    unfold tm_subst0 at 1; cbn [tm_subst scons].
    assert (Hcl1 : tm_subst (up_tm (scons (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) TmVar))
                     (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo))) =
                   TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo)))
      by (rewrite !tm_subst_Cons, !tm_subst_False, !tm_subst_Nil; reflexivity).
    assert (Hcl2 : tm_subst (up_tm (scons (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) TmVar))
                     (TmCons TyTwo TmTrue (penc_k 1 (TyProd TyTwo (TyVar 0)))) =
                   TmCons TyTwo TmTrue (penc_k 1 (TyProd TyTwo (TyVar 0))))
      by (unfold TmCons; cbn [tm_subst]; do 3 f_equal; exact (closed1_subst_up (TyProd TyTwo TyW2) TyW2 _ _ HP2)).
    rewrite Hcl1, Hcl2.
    pose proof (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyTwo TyW2) TyW2 TmUnit
                  (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo)))
                  (TmCons TyTwo TmTrue (penc_k 1 (TyProd TyTwo (TyVar 0))))
                  eq_refl (T_Unit G Hctx)
                  (has_type_Cons (TyOne :: G) TyTwo _ _
                    (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx))
                    (has_type_Cons _ TyTwo _ _
                      (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx))
                      (has_type_Nil _ TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx))))
                  (has_type_Cons (TyProd TyTwo TyW2 :: G) TyTwo _ _
                    (has_type_True _ (wf_ctx_cons (TyProd TyTwo TyW2) G eq_refl Hctx))
                    (closed1_weaken_ctx (TyProd TyTwo TyW2) TyW2 _ G eq_refl Hctx HP2))) as Hax.
    unfold tm_subst0 in Hax; rewrite ?tm_subst_Cons, ?tm_subst_False, ?tm_subst_Nil in Hax.
    apply ND_Ax; [exact HDel | exact Hax]. }
  eapply ipv_eq_trans; [exact Hbeta |].
  apply ipv_cons_cong_W2_nd.
  - exact HDel.
  - apply has_type_True; exact Hctx.
  - apply has_type_True; exact Hctx.
  - eapply has_type_subst0;
      [ exact (closed1_weaken_ctx (TySum TyOne (TyProd TyTwo TyW2)) TyW2 P1 G eq_refl Hctx HP1)
      | exact (T_Map G (FList TyTwo) [TyW2] [TyW2] w0 [br] Hctx eq_refl eq_refl eq_refl eq_refl Hw0 Hbs) ].
  - apply has_type_Cons; [apply has_type_False; exact Hctx | apply has_type_Cons; [apply has_type_False; exact Hctx | apply has_type_Nil; [reflexivity | exact Hctx]]].
  - apply ND_EqI; [exact HDel | apply has_type_True; exact Hctx].
  - exact (ipv_eq_trans _ _ _ _ _ _ Hp1_cong Hp1_beta).
Qed.

Lemma enc_W2_cons_nd : forall G Delta b u',
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G u' TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (enc_ap TyW2 (TmCons TyTwo b u'))
               (TmCons TyTwo TmTrue
                 (TmCons TyTwo TmTrue
                   (TmCons TyTwo TmFalse
                     (TmCons TyTwo b
                       (TmCons TyTwo TmFalse (enc_ap TyW2 u'))))))).
Proof.
  intros G Delta b u' HDel Hb Hu'; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  assert (Heu : has_type G (enc_ap TyW2 u') TyW2) by (apply has_type_enc_ap; [reflexivity | exact Hu']).
  set (w0 := TmInr TyOne (TyProd TyTwo TyW2) (TmPair b u')).
  assert (Hw0 : has_type G w0 (unfold_mu (ty_subst (up_ty (list_ty_subst (repeat TyW2 0))) (FList TyTwo))))
    by (apply T_Inr; [reflexivity | apply T_Pair; [exact Hb | exact Hu']]).
  pose proof (penc_k_mu_beta_nd (FList TyTwo) 0 G Delta w0 eq_refl HDel Hw0) as Hbeta.
  change (tm_subst0 (TmIn (ty_subst (up_ty (list_ty_subst (repeat TyW2 0))) (FList TyTwo)) w0)
                    (penc_k 0 (TyMu (FList TyTwo))))
    with (enc_ap TyW2 (TmCons TyTwo b u')) in Hbeta.
  change (ty_subst (up_ty (list_ty_subst (repeat TyW2 0))) (FList TyTwo))
    with (FList TyTwo) in Hbeta.
  change (penc_k 0 (TyMu (FList TyTwo))) with (enc_tm TyW2) in Hbeta.
  set (br := enc_tm TyW2).
  assert (Hbr_t : has_type (TyW2 :: G) br TyW2)
    by (apply closed1_weaken_ctx; [reflexivity | exact Hctx | exact (has_type_enc_tm TyW2 eq_refl)]).
  assert (Hbs : has_type_branches G [TyW2] [TyW2] [br])
    by (apply TB_Cons; [exact Hbr_t | apply TB_Nil]).
  assert (Hd5_sum : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
      (TmMap (FList TyTwo) w0 [br])
      (TmInr TyOne (TyProd TyTwo TyW2) (TmMap (TyProd TyTwo (TyVar 0)) (TmPair b u') [br]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumR Intuitionistic G TyOne (TyProd TyTwo (TyVar 0)) [TyW2] [TyW2] [br] (TmPair b u')
                                            Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbs (T_Pair G b u' TyTwo TyW2 Hb Hu'))]).
  assert (Hd5_prod : muIPV_nd G Delta
    (FmEq (TyProd TyTwo TyW2)
      (TmMap (TyProd TyTwo (TyVar 0)) (TmPair b u') [br])
      (TmPair (TmMap TyTwo b [br]) (TmMap (TyVar 0) u' [br]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_Prod Intuitionistic G TyTwo (TyVar 0) [TyW2] [TyW2] [br] b u'
                                            Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbs Hb Hu')]).
  assert (Hmb_eq : muIPV_nd G Delta (FmEq TyTwo (TmMap TyTwo b [br]) b))
    by (exact (map_closed_id_nd TyTwo G Delta [TyW2] [TyW2] [br] b eq_refl eq_refl eq_refl eq_refl HDel Hbs Hb)).
  assert (Hmu_eq : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) u' [br]) (enc_ap TyW2 u')))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G [TyW2] [TyW2] [br] 0 TyW2 TyW2 br u'
                                            Hctx eq_refl eq_refl eq_refl Hbs eq_refl eq_refl eq_refl Hu')]).
  assert (Hmb_ty : has_type G (TmMap TyTwo b [br]) TyTwo)
    by (exact (T_Map G TyTwo [TyW2] [TyW2] b [br] Hctx eq_refl eq_refl eq_refl eq_refl Hb Hbs)).
  assert (Hmu_ty : has_type G (TmMap (TyVar 0) u' [br]) TyW2)
    by (exact (T_Map G (TyVar 0) [TyW2] [TyW2] u' [br] Hctx eq_refl eq_refl eq_refl eq_refl Hu' Hbs)).
  assert (Hpair_eq : muIPV_nd G Delta
    (FmEq (TyProd TyTwo TyW2)
      (TmPair (TmMap TyTwo b [br]) (TmMap (TyVar 0) u' [br]))
      (TmPair b (enc_ap TyW2 u')))).
  { assert (Hf1 : has_type (TyTwo :: G) (TmPair (TmVar 0) (tm_shift (TmMap (TyVar 0) u' [br]))) (TyProd TyTwo TyW2))
      by (apply T_Pair; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
    assert (Hf2 : has_type (TyW2 :: G) (TmPair (tm_shift b) (TmVar 0)) (TyProd TyTwo TyW2))
      by (apply T_Pair; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 Hmb_eq) as E1;
      unfold tm_subst0 in E1; cbn [tm_subst scons] in E1; rewrite !tm_subst_scons_shift in E1.
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Hmu_eq) as E2;
      unfold tm_subst0 in E2; cbn [tm_subst scons] in E2; rewrite !tm_subst_scons_shift in E2.
    exact (ipv_eq_trans _ _ _ _ _ _ E1 E2). }
  assert (Hf_inr : has_type (TyProd TyTwo TyW2 :: G)
                     (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)) (TySum TyOne (TyProd TyTwo TyW2)))
    by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_inr (ipv_eq_trans _ _ _ _ _ _ Hd5_prod Hpair_eq)) as Hinr_eq;
    unfold tm_subst0 in Hinr_eq; cbn [tm_subst scons] in Hinr_eq.
  assert (Hmap_eq : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
      (TmMap (FList TyTwo) w0 [br])
      (TmInr TyOne (TyProd TyTwo TyW2) (TmPair b (enc_ap TyW2 u')))))
    by (exact (ipv_eq_trans _ _ _ _ _ _ Hd5_sum Hinr_eq)).
  set (P1 := penc_k 1 (FList TyTwo)).
  assert (HP1 : has_type [TySum TyOne (TyProd TyTwo TyW2)] P1 TyW2)
    by (exact (has_type_penc_k (FList TyTwo) 1 eq_refl)).
  pose proof (ipv_eq_cong G Delta _ TyW2 P1 _ _
                (closed1_weaken_ctx (TySum TyOne (TyProd TyTwo TyW2)) TyW2 P1 G eq_refl Hctx HP1) Hmap_eq) as Hp1_cong.
  set (P2 := penc_k 1 (TyProd TyTwo (TyVar 0))).
  assert (HP2 : has_type [TyProd TyTwo TyW2] P2 TyW2)
    by (exact (has_type_penc_k (TyProd TyTwo (TyVar 0)) 1 eq_refl)).
  assert (Hp1_beta : muIPV_nd G Delta
    (FmEq TyW2
      (tm_subst0 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair b (enc_ap TyW2 u'))) P1)
      (TmCons TyTwo TmTrue (tm_subst0 (TmPair b (enc_ap TyW2 u')) P2)))).
  { change P1 with
      (TmCase (TmVar 0)
        (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo)))
        (TmCons TyTwo TmTrue P2)).
    unfold tm_subst0 at 1; cbn [tm_subst scons].
    assert (Hcl1 : tm_subst (up_tm (scons (TmInr TyOne (TyProd TyTwo TyW2) (TmPair b (enc_ap TyW2 u'))) TmVar))
                     (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo))) =
                   TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo)))
      by (rewrite !tm_subst_Cons, !tm_subst_False, !tm_subst_Nil; reflexivity).
    assert (Hcl2 : tm_subst (up_tm (scons (TmInr TyOne (TyProd TyTwo TyW2) (TmPair b (enc_ap TyW2 u'))) TmVar))
                     (TmCons TyTwo TmTrue P2) =
                   TmCons TyTwo TmTrue P2)
      by (unfold TmCons; cbn [tm_subst]; do 3 f_equal; exact (closed1_subst_up (TyProd TyTwo TyW2) TyW2 _ _ HP2)).
    rewrite Hcl1, Hcl2.
    pose proof (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyTwo TyW2) TyW2
                  (TmPair b (enc_ap TyW2 u'))
                  (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo)))
                  (TmCons TyTwo TmTrue P2)
                  eq_refl (T_Pair G b (enc_ap TyW2 u') TyTwo TyW2 Hb Heu)
                  (has_type_Cons (TyOne :: G) TyTwo _ _
                    (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx))
                    (has_type_Cons _ TyTwo _ _
                      (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx))
                      (has_type_Nil _ TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx))))
                  (has_type_Cons (TyProd TyTwo TyW2 :: G) TyTwo _ _
                    (has_type_True _ (wf_ctx_cons (TyProd TyTwo TyW2) G eq_refl Hctx))
                    (closed1_weaken_ctx (TyProd TyTwo TyW2) TyW2 _ G eq_refl Hctx HP2))) as Hax.
    assert (Hrhs : tm_subst0 (TmPair b (enc_ap TyW2 u')) (TmCons TyTwo TmTrue P2) =
                   TmCons TyTwo TmTrue (tm_subst0 (TmPair b (enc_ap TyW2 u')) P2))
      by (unfold tm_subst0, TmCons; cbn [tm_subst]; reflexivity).
    rewrite Hrhs in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hp2_red : muIPV_nd G Delta
    (FmEq TyW2
      (tm_subst0 (TmPair b (enc_ap TyW2 u')) P2)
      (TmCons TyTwo TmFalse
        (TmCons TyTwo b (TmCons TyTwo TmFalse (enc_ap TyW2 u')))))).
  { assert (Heq_lhs : tm_subst0 (TmPair b (enc_ap TyW2 u')) P2 =
      TmCons TyTwo TmFalse
        (TmApp TyTwo (enc_ap TyTwo (TmFst (TmPair b (enc_ap TyW2 u'))))
                     (TmSnd (TmPair b (enc_ap TyW2 u'))))).
    { unfold P2; simpl penc_k; change (penc_k 1 TyTwo) with (enc_tm TyTwo).
      unfold tm_subst0 at 1; unfold TmCons; cbn [tm_subst]; do 3 f_equal. }
    rewrite Heq_lhs.
    assert (Hfst_eq : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair b (enc_ap TyW2 u'))) b))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyTwo TyW2 b (enc_ap TyW2 u') Hb Heu)]).
    assert (Hsnd_eq : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair b (enc_ap TyW2 u'))) (enc_ap TyW2 u')))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2 b (enc_ap TyW2 u') Hb Heu)]).
    assert (Hf_enc2 : has_type (TyTwo :: G) (enc_ap TyTwo (TmVar 0)) TyW2)
      by (apply has_type_enc_ap; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    pose proof (ipv_eq_cong G Delta TyTwo TyW2 (enc_ap TyTwo (TmVar 0)) _ _ Hf_enc2 Hfst_eq) as Hc_enc2.
    assert (Hsub_e2 : forall v, tm_subst0 v (enc_ap TyTwo (TmVar 0)) = enc_ap TyTwo v)
      by (intro v; unfold enc_ap, tm_subst0 at 1;
          exact (closed1_subst0_subst TyTwo TyW2 (enc_tm TyTwo) (TmVar 0) (scons v TmVar) (has_type_enc_tm TyTwo eq_refl))).
    rewrite !Hsub_e2 in Hc_enc2.
    pose proof (ipv_eq_trans _ _ _ _ _ _ Hc_enc2 (enc_Two_eq_nd G Delta b HDel Hb)) as He2_full.
    pose proof (ipv_app_cong_nd G Delta TyTwo _ _ _ _ eq_refl HDel
                  (has_type_enc_ap G TyTwo _ eq_refl (T_Fst G _ TyTwo TyW2 (T_Pair G b (enc_ap TyW2 u') TyTwo TyW2 Hb Heu)))
                  (has_type_Cons G TyTwo b _ Hb (has_type_Cons G TyTwo TmFalse _ Hff Hnil))
                  (T_Snd G _ TyTwo TyW2 (T_Pair G b (enc_ap TyW2 u') TyTwo TyW2 Hb Heu))
                  Heu He2_full Hsnd_eq) as Happ1.
    assert (Happ2 : muIPV_nd G Delta
      (FmEq TyW2
        (TmApp TyTwo (TmCons TyTwo b (TmCons TyTwo TmFalse (TmNil TyTwo))) (enc_ap TyW2 u'))
        (TmCons TyTwo b (TmCons TyTwo TmFalse (enc_ap TyW2 u'))))).
    { eapply ipv_eq_trans;
        [ apply app_cons_nd; [reflexivity | exact HDel | exact Hb | apply has_type_Cons; [exact Hff | exact Hnil] | exact Heu] |].
      apply ipv_cons_cong_W2_nd;
        [ exact HDel | exact Hb | exact Hb
        | apply has_type_App; [reflexivity | apply has_type_Cons; [exact Hff | exact Hnil] | exact Heu]
        | apply has_type_Cons; [exact Hff | exact Heu]
        | apply ND_EqI; [exact HDel | exact Hb]
        | eapply ipv_eq_trans;
            [ apply app_cons_nd; [reflexivity | exact HDel | exact Hff | exact Hnil | exact Heu]
            | apply ipv_cons_cong_W2_nd;
                [ exact HDel | exact Hff | exact Hff
                | apply has_type_App; [reflexivity | exact Hnil | exact Heu] | exact Heu
                | apply ND_EqI; [exact HDel | exact Hff]
                | apply app_nil_nd; [reflexivity | exact HDel | exact Heu] ] ] ]. }
    apply ipv_cons_cong_W2_nd.
    - exact HDel.
    - exact Hff.
    - exact Hff.
    - apply has_type_App;
        [ reflexivity
        | apply has_type_enc_ap; [reflexivity | eapply T_Fst, T_Pair; [exact Hb | exact Heu]]
        | eapply T_Snd, T_Pair; [exact Hb | exact Heu] ].
    - apply has_type_Cons; [exact Hb | apply has_type_Cons; [exact Hff | exact Heu]].
    - apply ND_EqI; [exact HDel | exact Hff].
    - exact (ipv_eq_trans _ _ _ _ _ _ Happ1 Happ2). }
  eapply ipv_eq_trans; [exact Hbeta |].
  apply ipv_cons_cong_W2_nd.
  - exact HDel.
  - exact Htt.
  - exact Htt.
  - eapply has_type_subst0;
      [ exact (closed1_weaken_ctx (TySum TyOne (TyProd TyTwo TyW2)) TyW2 P1 G eq_refl Hctx HP1)
      | exact (T_Map G (FList TyTwo) [TyW2] [TyW2] w0 [br] Hctx eq_refl eq_refl eq_refl eq_refl Hw0 Hbs) ].
  - apply has_type_Cons; [exact Htt | apply has_type_Cons; [exact Hff | apply has_type_Cons; [exact Hb | apply has_type_Cons; [exact Hff | exact Heu]]]].
  - apply ND_EqI; [exact HDel | exact Htt].
  - eapply ipv_eq_trans; [exact Hp1_cong |].
    eapply ipv_eq_trans; [exact Hp1_beta |].
    apply ipv_cons_cong_W2_nd;
      [ exact HDel | exact Htt | exact Htt
      | eapply has_type_subst0;
          [ exact (closed1_weaken_ctx (TyProd TyTwo TyW2) TyW2 P2 G eq_refl Hctx HP2)
          | apply T_Pair; [exact Hb | exact Heu] ]
      | apply has_type_Cons; [exact Hff | apply has_type_Cons; [exact Hb | apply has_type_Cons; [exact Hff | exact Heu]]]
      | apply ND_EqI; [exact HDel | exact Htt]
      | exact Hp2_red ].
Qed.

(** *** 2. Exact Agreement of [\le^{\mathrm{lex}}_{\mathsf{W}_2}] and [\le_{\mathsf{W}_2}] in [\mu\mathsf{IPV}] *)

Lemma ipv_dyadic_le_eq_cong_nd : forall G Delta u1 u2 w1 w2,
  muIPV_nd G Delta (FmEq TyW2 u1 u2) ->
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe u1 w1) (TmDyadicLe u2 w2)).
Proof.
  intros G Delta u1 u2 w1 w2 Eu Ew.
  destruct (nd_wf Intuitionistic _ _ _ _ (muPV_axiom_wf Intuitionistic) Eu) as [Hctx [_ Hwu]].
  destruct (nd_wf Intuitionistic _ _ _ _ (muPV_axiom_wf Intuitionistic) Ew) as [_ [_ Hww]].
  inversion Hwu; subst; inversion Hww; subst.
  assert (Hf1 : has_type (TyW2 :: G) (TmDyadicLe (TmVar 0) (tm_shift w1)) TyTwo)
    by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
  assert (Hf2 : has_type (TyW2 :: G) (TmDyadicLe (tm_shift u2) (TmVar 0)) TyTwo)
    by (apply has_type_DyadicLe; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 Eu) as E1;
    unfold tm_subst0 in E1; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in E1; cbn [tm_subst scons] in E1.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Ew) as E2;
    unfold tm_subst0 in E2; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in E2; cbn [tm_subst scons] in E2.
  exact (ipv_eq_trans _ _ _ _ _ _ E1 E2).
Qed.

Lemma tm_subst_enc_ap_local : forall sigma sig t,
  is_closed sigma = true ->
  tm_subst sig (enc_ap sigma t) = enc_ap sigma (tm_subst sig t).
Proof.
  intros sigma sig t Hs; unfold enc_ap, tm_subst0.
  exact (closed1_subst0_subst sigma TyW2 (enc_tm sigma) t sig (has_type_enc_tm sigma Hs)).
Qed.

Lemma tm_ren_enc_ap_local : forall sigma xi t,
  is_closed sigma = true ->
  tm_ren xi (enc_ap sigma t) = enc_ap sigma (tm_ren xi t).
Proof.
  intros sigma xi t Hs.
  rewrite (tm_ren_as_subst_local xi (enc_ap sigma t)),
          (tm_subst_enc_ap_local sigma _ t Hs),
          <- (tm_ren_as_subst_local xi t); reflexivity.
Qed.

Lemma eq_tm_cons_ff_enc_W2_nd : forall G Delta u' w',
  Forall (wf_fm G) Delta ->
  has_type G u' TyW2 ->
  has_type G w' TyW2 ->
  muIPV_nd G Delta
    (FmEq TyTwo
      (eq_tm TyW2 (TmCons TyTwo TmFalse (enc_ap TyW2 u'))
                  (TmCons TyTwo TmFalse (enc_ap TyW2 w')))
      (eq_tm TyW2 u' w')).
Proof.
  intros G Delta u' w' HDel Hu' Hw'; pose proof (has_type_wf_ctx _ _ _ Hu') as Hctx.
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Heu : has_type G (enc_ap TyW2 u') TyW2) by (apply has_type_enc_ap; [reflexivity | exact Hu']).
  assert (Hew : has_type G (enc_ap TyW2 w') TyW2) by (apply has_type_enc_ap; [reflexivity | exact Hw']).
  assert (Hcu : has_type G (TmCons TyTwo TmFalse (enc_ap TyW2 u')) TyW2) by (apply has_type_Cons; auto).
  assert (Hcw : has_type G (TmCons TyTwo TmFalse (enc_ap TyW2 w')) TyW2) by (apply has_type_Cons; auto).
  apply (bool_eq_true_or_false_nd G Delta (eq_tm TyW2 u' w') _ HDel
           (has_type_eq_tm TyW2 G u' w' eq_refl Hu' Hw')
           (WF_Eq _ _ _ _ (has_type_eq_tm TyW2 G _ _ eq_refl Hcu Hcw) (has_type_eq_tm TyW2 G _ _ eq_refl Hu' Hw'))).
  - set (D1 := FmEq TyTwo (eq_tm TyW2 u' w') TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | exact Hff] | exact HDel]).
    eapply ipv_eq_trans; [| apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
    apply (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G D1 _ HD1 (has_type_eq_tm TyW2 G _ _ eq_refl Hcu Hcw))).
    apply ND_ImpI; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; exact Hctx] |].
    set (D2 := FmEq TyTwo (eq_tm TyW2 (TmCons TyTwo TmFalse (enc_ap TyW2 u')) (TmCons TyTwo TmFalse (enc_ap TyW2 w'))) TmTrue :: D1).
    assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; exact Hctx] | exact HD1]).
    pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D2 _ _ eq_refl HD2 Hcu Hcw)
                  (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Hce.
    pose proof (proj2 (cons_inj_nd G D2 TyTwo TmFalse (enc_ap TyW2 u') TmFalse (enc_ap TyW2 w') eq_refl Hce)) as Hee.
    pose proof (enc_injective_nd TyW2 G D2 u' w' eq_refl HD2 Hu' Hw' Hee) as Huw.
    pose proof (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D2 u' w' eq_refl HD2 Hu' Hw') Huw) as Heq_t.
    eapply ND_ImpE; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
    exact (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_sym _ _ _ _ _ (ND_Hyp _ _ G D2 _ Hctx HD2 (or_intror (or_introl eq_refl)))) Heq_t).
  - set (D1 := FmEq TyTwo (eq_tm TyW2 u' w') TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; exact Hctx] | exact HDel]).
    eapply ipv_eq_trans; [| apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
    pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D1 u' w' eq_refl HD1 Hu' Hw')
                  (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Huw.
    assert (Hf_c : has_type (TyW2 :: G) (TmCons TyTwo TmFalse (enc_ap TyW2 (TmVar 0))) TyW2)
      by (apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply has_type_enc_ap; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
    pose proof (ipv_eq_cong G D1 TyW2 TyW2 _ u' w' Hf_c Huw) as Hce;
      unfold tm_subst0 in Hce; rewrite ?tm_subst_Cons, ?tm_subst_False, !(tm_subst_enc_ap_local TyW2 _ _ eq_refl) in Hce;
      cbn [tm_subst scons] in Hce.
    exact (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G D1 _ _ eq_refl HD1 Hcu Hcw) Hce).
Qed.

Lemma dyadic_le_enc_W2_eq_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmDyadicLe (enc_ap TyW2 u) (enc_ap TyW2 w)) (TmDyadicLe u w)).
Proof.
  intros G Delta u W HDel Hu HW; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hc2 : wf_ctx (TyW2 :: TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc1]).
  set (W1 := tm_shift W); assert (HW1 : has_type (TyW2 :: G) W1 TyW2) by (apply has_type_weaken; [reflexivity | exact HW]).
  set (phi := FmBForallSub TyW2 TyW2 W1
                (FmEq TyTwo (TmDyadicLe (enc_ap TyW2 (TmVar 1)) (enc_ap TyW2 (TmVar 0)))
                            (TmDyadicLe (TmVar 1) (TmVar 0)))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (apply wf_fm_BForallSub; [reflexivity | exact HW1 |];
        apply WF_Eq;
          [ apply has_type_DyadicLe; apply has_type_enc_ap; [reflexivity | apply T_Var; [exact Hc2 | reflexivity] | reflexivity | apply T_Var; [exact Hc2 | reflexivity]]
          | apply has_type_DyadicLe; apply T_Var; [exact Hc2 | reflexivity | exact Hc2 | reflexivity] ]).
  assert (HD0phi : is_Delta0 phi) by (apply D0_BForallSub, D0_Eq).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 u phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo u phi eq_refl HDel Hu Hwphi HD0phi).
    - (* Base u0 = [] *)
      unfold phi, W1, fm_subst0; rewrite fm_subst_BForallSub, !tm_subst_scons_shift;
        cbn [fm_subst]; rewrite !tm_subst_DyadicLe, !(tm_subst_enc_ap_local TyW2 _ _ eq_refl);
        cbn [tm_subst up_tm scons]; rewrite ?tm_subst_Nil.
      apply (nd_bforall_sub_intro _ _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2 W _ eq_refl HW HDel).
      set (G1 := TyW2 :: G).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift W) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | exact HW1] | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      assert (Hw0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      assert (Hnil1 : has_type G1 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hc1]).
      set (GoalNil := FmEq TyTwo (TmDyadicLe (enc_ap TyW2 (TmNil TyTwo)) (enc_ap TyW2 (TmVar 0)))
                                 (TmDyadicLe (TmNil TyTwo) (TmVar 0))).
      assert (HwGN : wf_fm G1 GoalNil)
        by (apply WF_Eq; [apply has_type_DyadicLe; apply has_type_enc_ap; [reflexivity | exact Hnil1 | reflexivity | exact Hw0] | apply has_type_DyadicLe; [exact Hnil1 | exact Hw0]]).
      apply (ipv_list_exhaust_nd G1 D1 TyTwo (TmVar 0) GoalNil eq_refl HD1 Hw0 HwGN).
      + (* w0 = [] *)
        set (D2 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D1).
        assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [exact Hw0 | exact Hnil1] | exact HD1]).
        assert (Hf_e : has_type (TyW2 :: G1) (enc_ap TyW2 (TmVar 0)) TyW2)
          by (apply has_type_enc_ap; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
        pose proof (ipv_eq_cong G1 D2 TyW2 TyW2 _ _ _ Hf_e (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as He_w0;
          unfold tm_subst0 in He_w0; rewrite !(tm_subst_enc_ap_local TyW2 _ _ eq_refl) in He_w0; cbn [tm_subst scons] in He_w0; rewrite ?tm_subst_Nil in He_w0.
        eapply ipv_eq_trans;
          [ apply ipv_dyadic_le_eq_cong_nd;
              [ apply ND_EqI; [exact HD2 | apply (has_type_enc_ap _ TyW2); [reflexivity | exact Hnil1]]
              | exact He_w0 ] |].
        eapply ipv_eq_trans;
          [ apply dyadic_le_refl_eq_nd; [exact HD2 | apply (has_type_enc_ap _ TyW2); [reflexivity | exact Hnil1]]
          | apply ipv_eq_sym, dyadic_le_nil_l_eq_nd; [exact HD2 | exact Hw0] ].
      + (* w0 = b2 :: w' *)
        set (G3 := TyW2 :: TyTwo :: G1).
        assert (Hc3 : wf_ctx G3 = true) by (repeat (apply wf_ctx_cons; auto)).
        assert (Hw' : has_type G3 (TmVar 0) TyW2) by (apply T_Var; [exact Hc3 | reflexivity]).
        assert (Hb2 : has_type G3 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc3 | reflexivity]).
        assert (Hw0_3 : has_type G3 (TmVar 2) TyW2) by (apply T_Var; [exact Hc3 | reflexivity]).
        assert (Hff : has_type G3 TmFalse TyTwo) by (apply has_type_False; exact Hc3).
        assert (Htt : has_type G3 TmTrue TyTwo) by (apply has_type_True; exact Hc3).
        assert (Hnil3 : has_type G3 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hc3]).
        set (D2 := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D1)).
        assert (HD2 : Forall (wf_fm G3) D2)
          by (constructor; [apply WF_Eq; [exact Hw0_3 | apply has_type_Cons; [exact Hb2 | exact Hw']] |
              constructor; [apply WF_Sub; [exact Hb2 | exact Hw0_3] |
              constructor; [apply WF_Sub; [exact Hw' | exact Hw0_3] |
              repeat (apply Forall_map_fm_shift; auto)]]]).
        unfold GoalNil, fm_shift; cbn [fm_ren tm_ren];
          rewrite !tm_ren_DyadicLe, !(tm_ren_enc_ap_local TyW2 _ _ eq_refl), ?tm_ren_Nil; cbn [tm_ren].
        assert (Hf_e : has_type (TyW2 :: G3) (enc_ap TyW2 (TmVar 0)) TyW2)
          by (apply has_type_enc_ap; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
        pose proof (ipv_eq_cong G3 D2 TyW2 TyW2 _ _ _ Hf_e (ND_Hyp _ _ G3 D2 _ Hc3 HD2 (or_introl eq_refl))) as He_w0;
          unfold tm_subst0 in He_w0; rewrite !(tm_subst_enc_ap_local TyW2 _ _ eq_refl), ?tm_subst_Cons in He_w0; cbn [tm_subst scons] in He_w0.
        set (ew' := enc_ap TyW2 (TmVar 0)).
        assert (Hew' : has_type G3 ew' TyW2) by (apply has_type_enc_ap; [reflexivity | exact Hw']).
        eapply ipv_eq_trans;
          [ apply ipv_dyadic_le_eq_cong_nd;
              [ apply enc_W2_nil_nd; [exact Hc3 | exact HD2]
              | exact (ipv_eq_trans _ _ _ _ _ _ He_w0 (enc_W2_cons_nd G3 D2 (TmVar 1) (TmVar 0) HD2 Hb2 Hw')) ] |].
        eapply ipv_eq_trans;
          [ exact (proj1 (proj2 (dyadic_le_cons_eqs_nd G3 D2
                     (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo)))
                     (TmCons TyTwo TmTrue (TmCons TyTwo TmFalse (TmCons TyTwo (TmVar 1) (TmCons TyTwo TmFalse ew'))))
                     HD2 (ltac:(repeat (apply has_type_Cons; auto))) (ltac:(repeat (apply has_type_Cons; auto)))))) |].
        eapply ipv_eq_trans;
          [ exact (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd G3 D2
                     (TmCons TyTwo TmFalse (TmNil TyTwo))
                     (TmCons TyTwo TmFalse (TmCons TyTwo (TmVar 1) (TmCons TyTwo TmFalse ew')))
                     HD2 (ltac:(repeat (apply has_type_Cons; auto))) (ltac:(repeat (apply has_type_Cons; auto))))))) |].
        eapply ipv_eq_trans;
          [ exact (proj1 (dyadic_le_cons_eqs_nd G3 D2 (TmNil TyTwo)
                     (TmCons TyTwo (TmVar 1) (TmCons TyTwo TmFalse ew'))
                     HD2 Hnil3 (ltac:(repeat (apply has_type_Cons; auto))))) |].
        eapply ipv_eq_trans;
          [ apply dyadic_le_nil_l_eq_nd; [exact HD2 | repeat (apply has_type_Cons; auto)]
          | apply ipv_eq_sym, dyadic_le_nil_l_eq_nd; [exact HD2 | exact Hw0_3] ].
    - (* Step u0 = b1 :: u' in G2 := TyW2 :: TyTwo :: G *)
      set (G2 := TyW2 :: TyTwo :: G).
      assert (Hc2' : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
      set (W2 := tm_shift (tm_shift W)).
      assert (HW2 : has_type G2 W2 TyW2) by (do 2 (apply has_type_weaken; [reflexivity |]); exact HW).
      set (D1 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD1 : Forall (wf_fm G2) D1)
        by (constructor; [apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2'); intros [|i] a Ha; exact Ha | repeat (apply Forall_map_fm_shift; auto)]).
      replace (fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi)
        with (FmBForallSub TyW2 TyW2 W2
                (FmEq TyTwo (TmDyadicLe (enc_ap TyW2 (TmCons TyTwo (TmVar 2) (TmVar 1))) (enc_ap TyW2 (TmVar 0)))
                            (TmDyadicLe (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmVar 0)))).
      2: { unfold phi, W1; rewrite fm_subst_BForallSub; cbn [fm_subst];
           rewrite !tm_subst_DyadicLe, !(tm_subst_enc_ap_local TyW2 _ _ eq_refl);
           cbn [tm_subst up_tm scons]; rewrite ?tm_subst_Cons; cbn [tm_subst tm_ren scons].
           replace (tm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift W)) with W2
             by (symmetry; unfold W2, tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; reflexivity).
           reflexivity. }
      assert (HIH_all : muIPV_nd G2 D1
        (FmBForallSub TyW2 TyW2 W2
          (FmEq TyTwo (TmDyadicLe (enc_ap TyW2 (TmVar 1)) (enc_ap TyW2 (TmVar 0)))
                      (TmDyadicLe (TmVar 1) (TmVar 0))))).
      { assert (Hraw : muIPV_nd G2 D1 (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hc2' | exact HD1 | left; reflexivity]).
        unfold phi, W1 in Hraw; rewrite fm_ren_BForallSub in Hraw; cbn [fm_ren] in Hraw;
          rewrite !tm_ren_DyadicLe, !(tm_ren_enc_ap_local TyW2 _ _ eq_refl) in Hraw; cbn [tm_ren up_ren] in Hraw.
        replace (tm_ren (up_ren S) (tm_shift W)) with W2 in Hraw
          by (symmetry; unfold W2, tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
        exact Hraw. }
      apply (nd_bforall_sub_intro _ _ (muPV_axiom_wf Intuitionistic) G2 D1 TyW2 TyW2 W2 _ eq_refl HW2 HD1).
      set (G3 := TyW2 :: G2).
      assert (Hc3 : wf_ctx G3 = true) by (apply wf_ctx_cons; [reflexivity | exact Hc2']).
      assert (Hw0 : has_type G3 (TmVar 0) TyW2) by (apply T_Var; [exact Hc3 | reflexivity]).
      assert (Hu'_3 : has_type G3 (TmVar 1) TyW2) by (apply T_Var; [exact Hc3 | reflexivity]).
      assert (Hb1_3 : has_type G3 (TmVar 2) TyTwo) by (apply T_Var; [exact Hc3 | reflexivity]).
      assert (Hcu_3 : has_type G3 (TmCons TyTwo (TmVar 2) (TmVar 1)) TyW2) by (apply has_type_Cons; [exact Hb1_3 | exact Hu'_3]).
      set (D2 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift W2) :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G3) D2)
        by (constructor; [apply WF_Sub; [exact Hw0 | apply has_type_weaken; [reflexivity | exact HW2]] | apply Forall_map_fm_shift; [reflexivity | exact HD1]]).
      set (GoalC := FmEq TyTwo (TmDyadicLe (enc_ap TyW2 (TmCons TyTwo (TmVar 2) (TmVar 1))) (enc_ap TyW2 (TmVar 0)))
                               (TmDyadicLe (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmVar 0))).
      assert (HwGC : wf_fm G3 GoalC)
        by (apply WF_Eq; [apply has_type_DyadicLe; apply has_type_enc_ap; [reflexivity | exact Hcu_3 | reflexivity | exact Hw0] | apply has_type_DyadicLe; [exact Hcu_3 | exact Hw0]]).
      apply (ipv_list_exhaust_nd G3 D2 TyTwo (TmVar 0) GoalC eq_refl HD2 Hw0 HwGC).
      + (* w0 = [] *)
        set (D3 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D2).
        assert (Hnil3 : has_type G3 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hc3]).
        assert (Hff3 : has_type G3 TmFalse TyTwo) by (apply has_type_False; exact Hc3).
        assert (Htt3 : has_type G3 TmTrue TyTwo) by (apply has_type_True; exact Hc3).
        assert (HD3 : Forall (wf_fm G3) D3) by (constructor; [apply WF_Eq; [exact Hw0 | exact Hnil3] | exact HD2]).
        assert (Hf_e : has_type (TyW2 :: G3) (enc_ap TyW2 (TmVar 0)) TyW2)
          by (apply has_type_enc_ap; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
        pose proof (ipv_eq_cong G3 D3 TyW2 TyW2 _ _ _ Hf_e (ND_Hyp _ _ G3 D3 _ Hc3 HD3 (or_introl eq_refl))) as He_w0;
          unfold tm_subst0 in He_w0; rewrite !(tm_subst_enc_ap_local TyW2 _ _ eq_refl), ?tm_subst_Nil in He_w0; cbn [tm_subst scons] in He_w0.
        set (eu' := enc_ap TyW2 (TmVar 1)).
        assert (Heu' : has_type G3 eu' TyW2) by (apply has_type_enc_ap; [reflexivity | exact Hu'_3]).
        eapply ipv_eq_trans;
          [ apply ipv_dyadic_le_eq_cong_nd;
              [ exact (enc_W2_cons_nd G3 D3 (TmVar 2) (TmVar 1) HD3 Hb1_3 Hu'_3)
              | exact (ipv_eq_trans _ _ _ _ _ _ He_w0 (enc_W2_nil_nd G3 D3 Hc3 HD3)) ] |].
        eapply ipv_eq_trans;
          [ exact (proj1 (proj2 (dyadic_le_cons_eqs_nd G3 D3
                     (TmCons TyTwo TmTrue (TmCons TyTwo TmFalse (TmCons TyTwo (TmVar 2) (TmCons TyTwo TmFalse eu'))))
                     (TmCons TyTwo TmFalse (TmCons TyTwo TmFalse (TmNil TyTwo)))
                     HD3 (ltac:(repeat (apply has_type_Cons; auto))) (ltac:(repeat (apply has_type_Cons; auto)))))) |].
        eapply ipv_eq_trans;
          [ exact (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd G3 D3
                     (TmCons TyTwo TmFalse (TmCons TyTwo (TmVar 2) (TmCons TyTwo TmFalse eu')))
                     (TmCons TyTwo TmFalse (TmNil TyTwo))
                     HD3 (ltac:(repeat (apply has_type_Cons; auto))) (ltac:(repeat (apply has_type_Cons; auto))))))) |].
        set (sub_a := TmCons TyTwo TmFalse (TmCons TyTwo (TmVar 2) (TmCons TyTwo TmFalse eu'))).
        set (sub_b := TmCons TyTwo TmFalse (TmNil TyTwo)).
        assert (Hsub_a : has_type G3 sub_a TyW2) by (repeat (apply has_type_Cons; auto)).
        assert (Hsub_b : has_type G3 sub_b TyW2) by (repeat (apply has_type_Cons; auto)).
        assert (Hdl_f : muIPV_nd G3 D3 (FmEq TyTwo (TmDyadicLe sub_a sub_b) TmFalse)).
        { eapply ipv_eq_trans;
            [ exact (proj1 (dyadic_le_cons_eqs_nd G3 D3
                       (TmCons TyTwo (TmVar 2) (TmCons TyTwo TmFalse eu')) (TmNil TyTwo)
                       HD3 (ltac:(repeat (apply has_type_Cons; auto))) Hnil3))
            | apply dyadic_le_cons_nil_eq_nd; [exact HD3 | exact Hb1_3 | repeat (apply has_type_Cons; auto)] ]. }
        set (neq_ab := TmNotB (eq_tm TyW2 sub_a sub_b)).
        assert (Hneq_ab : has_type G3 neq_ab TyTwo) by (apply has_type_NotB, has_type_eq_tm; auto).
        eapply ipv_eq_trans;
          [ exact (ipv_andB_cong_nd G3 D3 (TmDyadicLe sub_a sub_b) TmFalse neq_ab neq_ab
                     (has_type_DyadicLe _ _ _ Hsub_a Hsub_b) Hff3 Hneq_ab Hneq_ab
                     Hdl_f (ND_EqI _ _ G3 D3 TyTwo neq_ab HD3 Hneq_ab)) |].
        eapply ipv_eq_trans; [exact (proj1 (proj2 (proj2 (proj2 (andB_simps_nd G3 D3 neq_ab HD3 Hneq_ab))))) |].
        apply ipv_eq_sym; eapply ipv_eq_trans;
          [ apply ipv_dyadic_le_eq_cong_nd;
              [ apply ND_EqI; [exact HD3 | exact Hcu_3]
              | apply ND_Hyp; [exact Hc3 | exact HD3 | left; reflexivity] ]
          | apply dyadic_le_cons_nil_eq_nd; [exact HD3 | exact Hb1_3 | exact Hu'_3] ].
      + (* w0 = b2 :: w' in G5 := TyW2 :: TyTwo :: G3 *)
        set (G5 := TyW2 :: TyTwo :: G3).
        assert (Hc5 : wf_ctx G5 = true) by (repeat (apply wf_ctx_cons; auto)).
        assert (Hw' : has_type G5 (TmVar 0) TyW2) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hb2 : has_type G5 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hw0_5 : has_type G5 (TmVar 2) TyW2) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hu' : has_type G5 (TmVar 3) TyW2) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hb1 : has_type G5 (TmVar 4) TyTwo) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hff : has_type G5 TmFalse TyTwo) by (apply has_type_False; exact Hc5).
        assert (Htt : has_type G5 TmTrue TyTwo) by (apply has_type_True; exact Hc5).
        set (W5 := tm_shift (tm_shift (tm_shift W2))).
        assert (HW5 : has_type G5 W5 TyW2) by (do 3 (apply has_type_weaken; [reflexivity |]); exact HW2).
        set (D3 := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D2)).
        assert (HD3 : Forall (wf_fm G5) D3)
          by (constructor; [apply WF_Eq; [exact Hw0_5 | apply has_type_Cons; [exact Hb2 | exact Hw']] |
              constructor; [apply WF_Sub; [exact Hb2 | exact Hw0_5] |
              constructor; [apply WF_Sub; [exact Hw' | exact Hw0_5] |
              repeat (apply Forall_map_fm_shift; auto)]]]).
        unfold GoalC, fm_shift; cbn [fm_ren tm_ren];
          rewrite !tm_ren_DyadicLe, !(tm_ren_enc_ap_local TyW2 _ _ eq_refl), ?tm_ren_Cons; cbn [tm_ren].
        assert (Hw'_W5 : muIPV_nd G5 D3 (FmSub TyW2 TyW2 (TmVar 0) W5)).
        { assert (Hw0_W5 : muIPV_nd G5 D3 (FmSub TyW2 TyW2 (TmVar 2) W5))
            by (apply ND_Hyp; [exact Hc5 | exact HD3 | right; right; right; left; reflexivity]).
          exact (ipv_sub_trans _ _ _ _ _ _ _ _ (ND_Hyp _ _ G5 D3 _ Hc5 HD3 (or_intror (or_intror (or_introl eq_refl)))) Hw0_W5). }
        assert (HIH_w' : muIPV_nd G5 D3
          (FmEq TyTwo (TmDyadicLe (enc_ap TyW2 (TmVar 3)) (enc_ap TyW2 (TmVar 0)))
                      (TmDyadicLe (TmVar 3) (TmVar 0)))).
        { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl (ND_Weak _ _ _ _ TyW2 _ eq_refl HIH_all))) as Hw.
          assert (Hall5 : muIPV_nd G5 D3
            (FmBForallSub TyW2 TyW2 W5
              (FmEq TyTwo (TmDyadicLe (enc_ap TyW2 (TmVar 4)) (enc_ap TyW2 (TmVar 0)))
                          (TmDyadicLe (TmVar 4) (TmVar 0))))).
          { unfold fm_shift in Hw; rewrite !fm_ren_BForallSub in Hw; cbn [fm_ren] in Hw;
              rewrite !tm_ren_DyadicLe, !(tm_ren_enc_ap_local TyW2 _ _ eq_refl) in Hw; cbn [tm_ren up_ren] in Hw; fold W5 in Hw.
            apply ND_WeakHyp with (Delta1 := map fm_shift (map fm_shift (map fm_shift D1)));
              [exact HD3 | intros f Hf; right; right; right; right; exact Hf | exact Hw]. }
          pose proof (nd_bforall_sub_elim _ _ (muPV_axiom_wf Intuitionistic) G5 D3 TyW2 TyW2 (TmVar 0) W5 _
                        Hw' HW5 Hall5 Hw'_W5) as Hinst;
            unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
            rewrite !tm_subst_DyadicLe, !(tm_subst_enc_ap_local TyW2 _ _ eq_refl) in Hinst; cbn [tm_subst scons] in Hinst.
          exact Hinst. }
        assert (Hew0 : muIPV_nd G5 D3 (FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))))
          by (apply ND_Hyp; [exact Hc5 | exact HD3 | left; reflexivity]).
        assert (Hf_e : has_type (TyW2 :: G5) (enc_ap TyW2 (TmVar 0)) TyW2)
          by (apply has_type_enc_ap; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
        pose proof (ipv_eq_cong G5 D3 TyW2 TyW2 _ _ _ Hf_e Hew0) as He_w0;
          unfold tm_subst0 in He_w0; rewrite !(tm_subst_enc_ap_local TyW2 _ _ eq_refl), ?tm_subst_Cons in He_w0; cbn [tm_subst scons] in He_w0.
        set (eu' := enc_ap TyW2 (TmVar 3)).
        set (ew' := enc_ap TyW2 (TmVar 0)).
        assert (Heu' : has_type G5 eu' TyW2) by (apply has_type_enc_ap; [reflexivity | exact Hu']).
        assert (Hew' : has_type G5 ew' TyW2) by (apply has_type_enc_ap; [reflexivity | exact Hw']).
        eapply ipv_eq_trans;
          [ apply ipv_dyadic_le_eq_cong_nd;
              [ exact (enc_W2_cons_nd G5 D3 (TmVar 4) (TmVar 3) HD3 Hb1 Hu')
              | exact (ipv_eq_trans _ _ _ _ _ _ He_w0 (enc_W2_cons_nd G5 D3 (TmVar 1) (TmVar 0) HD3 Hb2 Hw')) ] |].
        (* Strip tt :: tt :: ff *)
        eapply ipv_eq_trans;
          [ exact (proj1 (proj2 (dyadic_le_cons_eqs_nd G5 D3
                     (TmCons TyTwo TmTrue (TmCons TyTwo TmFalse (TmCons TyTwo (TmVar 4) (TmCons TyTwo TmFalse eu'))))
                     (TmCons TyTwo TmTrue (TmCons TyTwo TmFalse (TmCons TyTwo (TmVar 1) (TmCons TyTwo TmFalse ew'))))
                     HD3 (ltac:(repeat (apply has_type_Cons; auto))) (ltac:(repeat (apply has_type_Cons; auto)))))) |].
        eapply ipv_eq_trans;
          [ exact (proj1 (proj2 (dyadic_le_cons_eqs_nd G5 D3
                     (TmCons TyTwo TmFalse (TmCons TyTwo (TmVar 4) (TmCons TyTwo TmFalse eu')))
                     (TmCons TyTwo TmFalse (TmCons TyTwo (TmVar 1) (TmCons TyTwo TmFalse ew')))
                     HD3 (ltac:(repeat (apply has_type_Cons; auto))) (ltac:(repeat (apply has_type_Cons; auto)))))) |].
        eapply ipv_eq_trans;
          [ exact (proj1 (dyadic_le_cons_eqs_nd G5 D3
                     (TmCons TyTwo (TmVar 4) (TmCons TyTwo TmFalse eu'))
                     (TmCons TyTwo (TmVar 1) (TmCons TyTwo TmFalse ew'))
                     HD3 (ltac:(repeat (apply has_type_Cons; auto))) (ltac:(repeat (apply has_type_Cons; auto))))) |].
        apply ipv_eq_sym; eapply ipv_eq_trans;
          [ apply ipv_dyadic_le_eq_cong_nd;
              [ apply ND_EqI; [exact HD3 | apply has_type_Cons; [exact Hb1 | exact Hu']]
              | exact Hew0 ]
          | apply ipv_eq_sym ].
        (* Split on b1 (TmVar 4) and b2 (TmVar 1) *)
        eapply ND_OrE; [apply two_exhaust_nd; [exact HD3 | exact Hb1] | |].
        * (* b1 = ff *)
          set (D4 := FmEq TyTwo (TmVar 4) TmFalse :: D3).
          assert (HD4 : Forall (wf_fm G5) D4) by (constructor; [apply WF_Eq; auto | exact HD3]).
          assert (Hwbf1 : wf_fm G5 (FmEq TyTwo (TmVar 4) TmFalse)) by (apply WF_Eq; auto).
          eapply ND_OrE; [apply two_exhaust_nd; [exact HD4 | exact Hb2] | |].
          -- (* b1 = ff, b2 = ff *)
             set (D5 := FmEq TyTwo (TmVar 1) TmFalse :: D4).
             assert (HD5 : Forall (wf_fm G5) D5) by (constructor; [apply WF_Eq; auto | exact HD4]).
             assert (Hwbf2 : wf_fm G5 (FmEq TyTwo (TmVar 1) TmFalse)) by (apply WF_Eq; auto).
             eapply ipv_eq_trans;
               [ apply ipv_dyadic_le_eq_cong_nd;
                   [ apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb1 | exact Hff | exact (has_type_Cons _ _ _ _ Hff Heu') | exact (has_type_Cons _ _ _ _ Hff Heu') | apply ND_Hyp; [exact Hc5 | exact HD5 | right; left; reflexivity] | apply ND_EqI; [exact HD5 | exact (has_type_Cons _ _ _ _ Hff Heu')]]
                   | apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb2 | exact Hff | exact (has_type_Cons _ _ _ _ Hff Hew') | exact (has_type_Cons _ _ _ _ Hff Hew') | apply ND_Hyp; [exact Hc5 | exact HD5 | left; reflexivity] | apply ND_EqI; [exact HD5 | exact (has_type_Cons _ _ _ _ Hff Hew')]] ] |].
             eapply ipv_eq_trans; [exact (proj1 (dyadic_le_cons_eqs_nd G5 D5 _ _ HD5 (has_type_Cons _ _ _ _ Hff Heu') (has_type_Cons _ _ _ _ Hff Hew'))) |].
             eapply ipv_eq_trans; [exact (proj1 (dyadic_le_cons_eqs_nd G5 D5 _ _ HD5 Heu' Hew')) |].
             eapply ipv_eq_trans; [exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf2 (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf1 HIH_w')) |].
             apply ipv_eq_sym; eapply ipv_eq_trans;
               [ apply ipv_dyadic_le_eq_cong_nd;
                   [ apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb1 | exact Hff | exact Hu' | exact Hu' | apply ND_Hyp; [exact Hc5 | exact HD5 | right; left; reflexivity] | apply ND_EqI; auto]
                   | apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb2 | exact Hff | exact Hw' | exact Hw' | apply ND_Hyp; [exact Hc5 | exact HD5 | left; reflexivity] | apply ND_EqI; auto] ]
               | exact (proj1 (dyadic_le_cons_eqs_nd G5 D5 _ _ HD5 Hu' Hw')) ].
          -- (* b1 = ff, b2 = tt *)
             set (D5 := FmEq TyTwo (TmVar 1) TmTrue :: D4).
             assert (HD5 : Forall (wf_fm G5) D5) by (constructor; [apply WF_Eq; auto | exact HD4]).
             assert (Hwbt2 : wf_fm G5 (FmEq TyTwo (TmVar 1) TmTrue)) by (apply WF_Eq; auto).
             eapply ipv_eq_trans;
               [ apply ipv_dyadic_le_eq_cong_nd;
                   [ apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb1 | exact Hff | exact (has_type_Cons _ _ _ _ Hff Heu') | exact (has_type_Cons _ _ _ _ Hff Heu') | apply ND_Hyp; [exact Hc5 | exact HD5 | right; left; reflexivity] | apply ND_EqI; [exact HD5 | exact (has_type_Cons _ _ _ _ Hff Heu')]]
                   | apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb2 | exact Htt | exact (has_type_Cons _ _ _ _ Hff Hew') | exact (has_type_Cons _ _ _ _ Hff Hew') | apply ND_Hyp; [exact Hc5 | exact HD5 | left; reflexivity] | apply ND_EqI; [exact HD5 | exact (has_type_Cons _ _ _ _ Hff Hew')]] ] |].
             eapply ipv_eq_trans; [exact (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd G5 D5 _ _ HD5 (has_type_Cons _ _ _ _ Hff Heu') (has_type_Cons _ _ _ _ Hff Hew'))))) |].
             eapply ipv_eq_trans; [exact (proj1 (dyadic_le_cons_eqs_nd G5 D5 _ _ HD5 Heu' Hew')) |].
             eapply ipv_eq_trans; [exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt2 (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf1 HIH_w')) |].
             apply ipv_eq_sym; eapply ipv_eq_trans;
               [ apply ipv_dyadic_le_eq_cong_nd;
                   [ apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb1 | exact Hff | exact Hu' | exact Hu' | apply ND_Hyp; [exact Hc5 | exact HD5 | right; left; reflexivity] | apply ND_EqI; auto]
                   | apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb2 | exact Htt | exact Hw' | exact Hw' | apply ND_Hyp; [exact Hc5 | exact HD5 | left; reflexivity] | apply ND_EqI; auto] ]
               | exact (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd G5 D5 _ _ HD5 Hu' Hw')))) ].
        * (* b1 = tt *)
          set (D4 := FmEq TyTwo (TmVar 4) TmTrue :: D3).
          assert (HD4 : Forall (wf_fm G5) D4) by (constructor; [apply WF_Eq; auto | exact HD3]).
          assert (Hwbt1 : wf_fm G5 (FmEq TyTwo (TmVar 4) TmTrue)) by (apply WF_Eq; auto).
          eapply ND_OrE; [apply two_exhaust_nd; [exact HD4 | exact Hb2] | |].
          -- (* b1 = tt, b2 = ff *)
             set (D5 := FmEq TyTwo (TmVar 1) TmFalse :: D4).
             assert (HD5 : Forall (wf_fm G5) D5) by (constructor; [apply WF_Eq; auto | exact HD4]).
             assert (Hwbf2 : wf_fm G5 (FmEq TyTwo (TmVar 1) TmFalse)) by (apply WF_Eq; auto).
             eapply ipv_eq_trans;
               [ apply ipv_dyadic_le_eq_cong_nd;
                   [ apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb1 | exact Htt | exact (has_type_Cons _ _ _ _ Hff Heu') | exact (has_type_Cons _ _ _ _ Hff Heu') | apply ND_Hyp; [exact Hc5 | exact HD5 | right; left; reflexivity] | apply ND_EqI; [exact HD5 | exact (has_type_Cons _ _ _ _ Hff Heu')]]
                   | apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb2 | exact Hff | exact (has_type_Cons _ _ _ _ Hff Hew') | exact (has_type_Cons _ _ _ _ Hff Hew') | apply ND_Hyp; [exact Hc5 | exact HD5 | left; reflexivity] | apply ND_EqI; [exact HD5 | exact (has_type_Cons _ _ _ _ Hff Hew')]] ] |].
             eapply ipv_eq_trans; [exact (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd G5 D5 _ _ HD5 (has_type_Cons _ _ _ _ Hff Heu') (has_type_Cons _ _ _ _ Hff Hew'))))) |].
             assert (Hf_nb : has_type (TyTwo :: G5) (TmNotB (TmVar 0)) TyTwo)
               by (apply has_type_NotB, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
             pose proof (ipv_eq_cong G5 D5 TyTwo TyTwo _ _ _ Hf_nb (eq_tm_cons_ff_enc_W2_nd G5 D5 (TmVar 3) (TmVar 0) HD5 Hu' Hw')) as Hnb_eq;
               unfold tm_subst0 in Hnb_eq; rewrite !tm_subst_NotB in Hnb_eq; cbn [tm_subst scons] in Hnb_eq.
             eapply ipv_eq_trans;
               [ exact (ipv_andB_cong_nd G5 D5
                          (TmDyadicLe (TmCons TyTwo TmFalse eu') (TmCons TyTwo TmFalse ew'))
                          (TmDyadicLe (TmVar 3) (TmVar 0))
                          (TmNotB (eq_tm TyW2 (TmCons TyTwo TmFalse eu') (TmCons TyTwo TmFalse ew')))
                          (TmNotB (eq_tm TyW2 (TmVar 3) (TmVar 0)))
                          (has_type_DyadicLe _ _ _ (has_type_Cons _ _ _ _ Hff Heu') (has_type_Cons _ _ _ _ Hff Hew'))
                          (has_type_DyadicLe _ _ _ Hu' Hw')
                          (has_type_NotB _ _ (has_type_eq_tm TyW2 _ _ _ eq_refl (has_type_Cons _ _ _ _ Hff Heu') (has_type_Cons _ _ _ _ Hff Hew')))
                          (has_type_NotB _ _ (has_type_eq_tm TyW2 _ _ _ eq_refl Hu' Hw'))
                          (ipv_eq_trans _ _ _ _ _ _
                             (proj1 (dyadic_le_cons_eqs_nd G5 D5 _ _ HD5 Heu' Hew'))
                             (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf2
                               (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt1 HIH_w')))
                          Hnb_eq) |].
             apply ipv_eq_sym; eapply ipv_eq_trans;
               [ apply ipv_dyadic_le_eq_cong_nd;
                   [ apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb1 | exact Htt | exact Hu' | exact Hu' | apply ND_Hyp; [exact Hc5 | exact HD5 | right; left; reflexivity] | apply ND_EqI; auto]
                   | apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb2 | exact Hff | exact Hw' | exact Hw' | apply ND_Hyp; [exact Hc5 | exact HD5 | left; reflexivity] | apply ND_EqI; auto] ]
               | exact (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd G5 D5 _ _ HD5 Hu' Hw')))) ].
          -- (* b1 = tt, b2 = tt *)
             set (D5 := FmEq TyTwo (TmVar 1) TmTrue :: D4).
             assert (HD5 : Forall (wf_fm G5) D5) by (constructor; [apply WF_Eq; auto | exact HD4]).
             assert (Hwbt2 : wf_fm G5 (FmEq TyTwo (TmVar 1) TmTrue)) by (apply WF_Eq; auto).
             eapply ipv_eq_trans;
               [ apply ipv_dyadic_le_eq_cong_nd;
                   [ apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb1 | exact Htt | exact (has_type_Cons _ _ _ _ Hff Heu') | exact (has_type_Cons _ _ _ _ Hff Heu') | apply ND_Hyp; [exact Hc5 | exact HD5 | right; left; reflexivity] | apply ND_EqI; [exact HD5 | exact (has_type_Cons _ _ _ _ Hff Heu')]]
                   | apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb2 | exact Htt | exact (has_type_Cons _ _ _ _ Hff Hew') | exact (has_type_Cons _ _ _ _ Hff Hew') | apply ND_Hyp; [exact Hc5 | exact HD5 | left; reflexivity] | apply ND_EqI; [exact HD5 | exact (has_type_Cons _ _ _ _ Hff Hew')]] ] |].
             eapply ipv_eq_trans; [exact (proj1 (proj2 (dyadic_le_cons_eqs_nd G5 D5 _ _ HD5 (has_type_Cons _ _ _ _ Hff Heu') (has_type_Cons _ _ _ _ Hff Hew')))) |].
             eapply ipv_eq_trans; [exact (proj1 (dyadic_le_cons_eqs_nd G5 D5 _ _ HD5 Heu' Hew')) |].
             eapply ipv_eq_trans; [exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt2 (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt1 HIH_w')) |].
             apply ipv_eq_sym; eapply ipv_eq_trans;
               [ apply ipv_dyadic_le_eq_cong_nd;
                   [ apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb1 | exact Htt | exact Hu' | exact Hu' | apply ND_Hyp; [exact Hc5 | exact HD5 | right; left; reflexivity] | apply ND_EqI; auto]
                   | apply ipv_cons_cong_W2_nd; [exact HD5 | exact Hb2 | exact Htt | exact Hw' | exact Hw' | apply ND_Hyp; [exact Hc5 | exact HD5 | left; reflexivity] | apply ND_EqI; auto] ]
               | exact (proj1 (proj2 (dyadic_le_cons_eqs_nd G5 D5 _ _ HD5 Hu' Hw'))) ]. }
  unfold phi, W1, fm_subst0 in Hprv; rewrite fm_subst_BForallSub, !tm_subst_scons_shift in Hprv;
    cbn [fm_subst] in Hprv; rewrite !tm_subst_DyadicLe, !(tm_subst_enc_ap_local TyW2 _ _ eq_refl) in Hprv;
    cbn [tm_subst up_tm scons] in Hprv.
  pose proof (nd_bforall_sub_elim _ _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2 W W _
                HW HW Hprv (sub_refl_nd TyW2 G Delta W eq_refl HDel HW)) as Hinst.
  unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
    rewrite !tm_subst_DyadicLe, !(tm_subst_enc_ap_local TyW2 _ _ eq_refl), !tm_subst_scons_shift in Hinst;
    cbn [tm_subst scons] in Hinst.
  exact Hinst.
Qed.

Lemma lex_le_W2_iff_dyadic_le_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmIff (FmLexLe TyW2 u w) (FmDyadicLe u w)).
Proof.
  intros G Delta u w HDel Hu Hw; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (dyadic_le_enc_W2_eq_nd G Delta u w HDel Hu Hw) as Heq.
  unfold FmLexLe, FmDyadicLe; apply ND_AndI.
  - apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; apply has_type_enc_ap; auto | apply has_type_True; exact Hctx] |].
    eapply ipv_eq_trans;
      [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
          [apply WF_Eq; [apply has_type_DyadicLe; apply has_type_enc_ap; auto | apply has_type_True; exact Hctx] | exact Heq]
      | apply ND_Hyp; [exact Hctx | constructor; [apply WF_Eq; [apply has_type_DyadicLe; apply has_type_enc_ap; auto | apply has_type_True; exact Hctx] | exact HDel] | left; reflexivity] ].
  - apply ND_ImpI; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; exact Hctx] |].
    eapply ipv_eq_trans;
      [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
          [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; exact Hctx] | exact Heq]
      | apply ND_Hyp; [exact Hctx | constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_True; exact Hctx] | exact HDel] | left; reflexivity] ].
Qed.

Lemma lex_lt_W2_iff_dyadic_lt_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmIff (FmLexLt TyW2 u w) (FmDyadicLt u w)).
Proof.
  intros G Delta u w HDel Hu Hw; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (lex_le_W2_iff_dyadic_le_nd G Delta u w HDel Hu Hw) as Hiff.
  unfold FmLexLt, FmDyadicLt; apply ND_AndI.
  - apply ND_ImpI; [apply wf_fm_LexLt; [reflexivity | exact Hu | exact Hw] |].
    set (D1 := FmLexLt TyW2 u w :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_LexLt; [reflexivity | exact Hu | exact Hw] | exact HDel]).
    apply ND_AndI.
    + eapply ND_ImpE;
        [ exact (ND_AndE1 _ _ _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (wf_fm_LexLt G TyW2 u w eq_refl Hu Hw) Hiff))
        | exact (ND_AndE1 _ _ _ _ _ _ (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) ].
    + exact (ND_AndE2 _ _ _ _ _ _ (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))).
  - apply ND_ImpI; [apply wf_fm_DyadicLt; [exact Hu | exact Hw] |].
    set (D1 := FmDyadicLt u w :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_DyadicLt; [exact Hu | exact Hw] | exact HDel]).
    apply ND_AndI.
    + eapply ND_ImpE;
        [ exact (ND_AndE2 _ _ _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (wf_fm_DyadicLt G u w Hu Hw) Hiff))
        | exact (ND_AndE1 _ _ _ _ _ _ (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) ].
    + exact (ND_AndE2 _ _ _ _ _ _ (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))).
Qed.

(** *** 3. [\mu\mathsf{IPV}] Bounds for All-Ones Code Majorant and Strict-to-Weak Dyadic Steps *)

Lemma list_len_le_norm_W2_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmListLen TyTwo w) (TmNorm w)).
Proof.
  intros G Delta w HDel Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  set (phi := FmSub TyN1 TyN1 (TmListLen TyTwo (TmVar 0)) (TmNorm (TmVar 0))).
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (apply WF_Sub; [apply has_type_ListLen, T_Var; [exact Hc1 | reflexivity] | eapply T_Norm, T_Var; [exact Hc1 | reflexivity]]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 w phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo w phi eq_refl HDel Hw Hwphi (D0_Sub _ _ _ _)).
    - unfold phi, fm_subst0; cbn [fm_subst tm_subst scons]; rewrite !tm_subst_ListLen, ?tm_subst_Nil; cbn [tm_subst scons].
      eapply ipv_sub_eq_l;
        [ apply ipv_eq_sym, list_len_nil_nd; [reflexivity | exact Hctx | exact HDel]
        | apply ipv_zero_le_nd; [exact HDel | eapply T_Norm, has_type_Nil; [reflexivity | exact Hctx]] ].
    - set (G2 := TyW2 :: TyTwo :: G); assert (Hc2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
      set (D1 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD1 : Forall (wf_fm G2) D1)
        by (constructor; [apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|i] a Ha; exact Ha | repeat (apply Forall_map_fm_shift; auto)]).
      assert (Hb : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hw' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      unfold phi; cbn [fm_subst tm_subst scons]; rewrite !tm_subst_ListLen, ?tm_subst_Cons; cbn [tm_subst scons].
      assert (HIH : muIPV_nd G2 D1 (FmSub TyN1 TyN1 (TmListLen TyTwo (TmVar 0)) (TmNorm (TmVar 0)))).
      { assert (H0 : muIPV_nd G2 D1 (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hc2 | exact HD1 | left; reflexivity]).
        unfold phi in H0; cbn [fm_ren tm_ren] in H0; rewrite !tm_ren_ListLen in H0; cbn [tm_ren up_ren] in H0; exact H0. }
      eapply ipv_sub_eq_l; [apply ipv_eq_sym, list_len_cons_nd; [exact HD1 | exact Hb | exact Hw'] |].
      eapply ipv_sub_eq_r;
        [ apply ipv_eq_sym;
          eapply ipv_eq_trans;
            [ apply norm_ConsW2_eq_nd; [exact HD1 | exact Hb | exact Hw']
            | eapply ipv_eq_trans;
                [ exact (add_nat_tally_l_nd 5 G2 D1 (TmNorm (TmVar 0)) HD1 (T_Norm _ _ _ Hw'))
                | apply ND_EqI; [exact HD1 | apply has_type_iter_Succ; eapply T_Norm; exact Hw'] ] ] |].
      eapply ipv_sub_trans;
        [ apply ipv_succ_mono; exact HIH
        | exact (iter_succ_le_more_nd 4 G2 D1 (TmSucc (TmNorm (TmVar 0))) HD1 (has_type_Succ _ _ (T_Norm _ _ _ Hw'))) ]. }
  unfold phi, fm_subst0 in Hprv; cbn [fm_subst tm_subst scons] in Hprv;
    rewrite !tm_subst_ListLen in Hprv; cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

Lemma n_le_norm_unary_w2_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmNorm (TmUnaryW2 n))).
Proof.
  intros G Delta n HDel Hn.
  eapply ipv_sub_eq_l;
    [ exact (unary_w2_len_eq_nd G Delta n HDel Hn)
    | exact (list_len_le_norm_W2_nd G Delta (TmUnaryW2 n) HDel (has_type_TmUnaryW2 G n Hn)) ].
Qed.

Definition W_code_bound (t : tm) : tm :=
  TmOnesW2 (TmUnaryW2 (TmMul (nat_tally 8) (TmNorm t))).

Lemma has_type_W_code_bound : forall G tau t,
  has_type G t tau ->
  has_type G (W_code_bound t) TyW2.
Proof.
  intros G tau t Ht; unfold W_code_bound.
  apply has_type_OnesW2, has_type_TmUnaryW2, T_Mul;
    [apply has_type_nat_tally; exact (has_type_wf_ctx _ _ _ Ht) | eapply T_Norm; exact Ht].
Qed.

Lemma tm_ren_W_code_bound : forall xi t,
  tm_ren xi (W_code_bound t) = W_code_bound (tm_ren xi t).
Proof.
  intros xi t; unfold W_code_bound.
  rewrite tm_ren_OnesW2, tm_ren_TmUnaryW2; cbn [tm_ren]; rewrite tm_ren_nat_tally; reflexivity.
Qed.

Lemma tm_subst_W_code_bound : forall sig t,
  tm_subst sig (W_code_bound t) = W_code_bound (tm_subst sig t).
Proof.
  intros sig t; unfold W_code_bound.
  rewrite tm_subst_OnesW2, tm_subst_TmUnaryW2; cbn [tm_subst]; rewrite tm_subst_nat_tally; reflexivity.
Qed.

Lemma enc_le_W_code_bound_nd : forall sigma tau G Delta x t,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G t tau ->
  muIPV_nd G Delta (FmPrec x t) ->
  muIPV_nd G Delta (FmDyadicLe (enc_ap sigma x) (W_code_bound t)).
Proof.
  intros sigma tau G Delta x t Hsig HDel Hx Ht Hprec.
  unfold W_code_bound, FmDyadicLe.
  apply dyadic_le_ones_of_norm_le_nd;
    [ exact HDel
    | apply has_type_enc_ap; [exact Hsig | exact Hx]
    | apply has_type_TmUnaryW2, T_Mul; [apply has_type_nat_tally; exact (has_type_wf_ctx _ _ _ Ht) | eapply T_Norm; exact Ht] |].
  pose proof (ipv_inst1 G Delta sigma x _ HDel Hx (lemma_4_4_enc_norm_bound_prv sigma Hsig)) as Henc_le;
    cbn [fm_subst tm_subst] in Henc_le;
    rewrite !(tm_subst_enc_ap_local sigma _ _ Hsig), tm_subst_nat_tally in Henc_le;
    cbn [tm_subst scons] in Henc_le.
  eapply ipv_sub_trans; [exact Henc_le |].
  eapply ipv_sub_trans;
    [ apply mul8_mono_nd; [exact HDel | eapply T_Norm; exact Hx | eapply T_Norm; exact Ht | exact Hprec]
    | apply n_le_norm_unary_w2_nd;
        [ exact HDel
        | apply T_Mul; [apply has_type_nat_tally; exact (has_type_wf_ctx _ _ _ Ht) | eapply T_Norm; exact Ht] ] ].
Qed.

Lemma lex_lt_imp_enc_lt_nd : forall sigma G Delta x y,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G y sigma ->
  muIPV_nd G Delta (FmLexLt sigma x y) ->
  muIPV_nd G Delta (FmDyadicLt (enc_ap sigma x) (enc_ap sigma y)).
Proof.
  intros sigma G Delta x y Hs HDel Hx Hy Hlt; pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  apply ND_AndI; [exact (ND_AndE1 _ _ _ _ _ _ Hlt) |].
  apply ND_ImpI; [apply WF_Eq; apply has_type_enc_ap; auto |].
  set (D1 := FmEq TyW2 (enc_ap sigma x) (enc_ap sigma y) :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; apply has_type_enc_ap; auto | exact HDel]).
  pose proof (enc_injective_nd sigma G D1 x y Hs HD1 Hx Hy
                (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hxy.
  eapply ND_ImpE;
    [ exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _
               (WF_Eq G TyW2 (enc_ap sigma x) (enc_ap sigma y) (has_type_enc_ap _ _ _ Hs Hx) (has_type_enc_ap _ _ _ Hs Hy))
               (ND_AndE2 _ _ _ _ _ _ Hlt))
    | exact Hxy ].
Qed.

Lemma dyadic_lt_nil_bot_nd : forall G Delta a b,
  Forall (wf_fm G) Delta ->
  has_type G a TyW2 ->
  has_type G b TyW2 ->
  muIPV_nd G Delta (FmDyadicLt a b) ->
  muIPV_nd G Delta (FmDyadicLe b (TmNil TyTwo)) ->
  muIPV_nd G Delta FmBot.
Proof.
  intros G Delta a b HDel Ha Hb Hlt Hb0; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  pose proof (ND_AndE1 _ _ _ _ _ _ Hlt) as Hab.
  pose proof (dyadic_le_trans_nd G Delta a b (TmNil TyTwo) HDel Ha Hb Hnil Hab Hb0) as Ha0.
  pose proof (dyadic_le_antisym_nd G Delta a (TmNil TyTwo) HDel Ha Hnil Ha0
                (dyadic_le_nil_l_eq_nd G Delta a HDel Ha)) as Hae.
  pose proof (dyadic_le_antisym_nd G Delta b (TmNil TyTwo) HDel Hb Hnil Hb0
                (dyadic_le_nil_l_eq_nd G Delta b HDel Hb)) as Hbe.
  exact (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hlt)
           (ipv_eq_trans _ _ _ _ _ _ Hae (ipv_eq_sym _ _ _ _ _ Hbe))).
Qed.

Lemma dyadic_lt_le_succ_imp_le_nd : forall G Delta a b c,
  Forall (wf_fm G) Delta ->
  has_type G a TyW2 ->
  has_type G b TyW2 ->
  has_type G c TyW2 ->
  muIPV_nd G Delta (FmDyadicLt a b) ->
  muIPV_nd G Delta (FmDyadicLe b (TmDyadicSucc c)) ->
  muIPV_nd G Delta (FmDyadicLe a c).
Proof.
  intros G Delta a b c HDel Ha Hb Hc Hlt Hbs; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  assert (Hsc : has_type G (TmDyadicSucc c) TyW2) by (apply has_type_DyadicSucc; exact Hc).
  pose proof (ND_AndE1 _ _ _ _ _ _ Hlt) as Hab.
  pose proof (dyadic_le_trans_nd G Delta a b (TmDyadicSucc c) HDel Ha Hb Hsc Hab Hbs) as Has.
  pose proof (nd_iff_l _ _ _ _ _ _ (dyadic_le_succ_r_iff_nd G Delta a c HDel Ha Hc) Has) as Hor.
  eapply ND_OrE; [exact Hor | |].
  - apply ND_Hyp; [exact Hctx | constructor; [apply wf_fm_DyadicLe; auto | exact HDel] | left; reflexivity].
  - set (D1 := FmEq TyW2 a (TmDyadicSucc c) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
    apply ND_BotE; [apply wf_fm_DyadicLe; auto |].
    pose proof (nd_iff_l _ _ _ _ _ _
                  (ipv_dyadic_le_cong_iff_nd G D1 b b (TmDyadicSucc c) a HD1 Hb Hb Hsc Ha
                     (ND_EqI _ _ G D1 TyW2 b HD1 Hb)
                     (ipv_eq_sym _ _ _ _ _ (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))))
                  (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq G TyW2 a (TmDyadicSucc c) Ha Hsc) Hbs)) as Hba.
    pose proof (dyadic_le_antisym_nd G D1 a b HD1 Ha Hb
                  (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq G TyW2 a (TmDyadicSucc c) Ha Hsc) Hab)
                  Hba) as Habeq.
    exact (ND_ImpE _ _ _ _ _ _
             (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq G TyW2 a (TmDyadicSucc c) Ha Hsc)
                (ND_AndE2 _ _ _ _ _ _ Hlt))
             Habeq).
Qed.

(** *** 4. Alternative Axiomatizations of [\mu T^i_2] and Theorem 7.8(b) *)

Inductive muPi2_DyadicInd_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_Pi2_DyadicInd_Base : forall G phi,
    muPV_axiom Classical G phi ->
    muPi2_DyadicInd_axiom i G phi
| Ax_Pi2_DyadicInd_Ind : forall G w psi,
    has_type G w TyW2 ->
    wf_fm (TyW2 :: G) psi ->
    is_PiPrec i psi ->
    muPi2_DyadicInd_axiom i G (DyadicInd_fm psi w).

Definition muPi2_DyadicInd_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Classical (muPi2_DyadicInd_axiom i).

Definition muPi2_DyadicInd_nd (i : nat) : ctx -> list fm -> fm -> Prop :=
  nd_prv Classical (muPi2_DyadicInd_axiom i).

Lemma muPi2_DyadicInd_axiom_wf : forall i G phi,
  muPi2_DyadicInd_axiom i G phi -> wf_fm G phi.
Proof.
  intros i G phi [G0 phi0 Hb | G0 w psi0 Hw Hwf _].
  - exact (muPV_axiom_wf Classical G0 phi0 Hb).
  - exact (wf_fm_DyadicInd_fm G0 psi0 w Hw Hwf).
Qed.

Inductive muTi2_LexMIN_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_LexMIN_Base : forall G phi,
    muPV_axiom Classical G phi ->
    muTi2_LexMIN_axiom i G phi
| Ax_LexMIN_Min : forall G sigma tau t phi,
    is_closed sigma = true ->
    has_type G t tau ->
    wf_fm (sigma :: G) phi ->
    is_SigmaPrec i phi ->
    muTi2_LexMIN_axiom i G (LexMIN_fm sigma t phi).

Definition muTi2_LexMIN_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Classical (muTi2_LexMIN_axiom i).

Definition muTi2_LexMIN_nd (i : nat) : ctx -> list fm -> fm -> Prop :=
  nd_prv Classical (muTi2_LexMIN_axiom i).

Lemma muTi2_LexMIN_axiom_wf : forall i G phi,
  muTi2_LexMIN_axiom i G phi -> wf_fm G phi.
Proof.
  intros i G phi [G0 phi0 Hb | G0 sigma tau t phi0 Hs Ht Hwf _].
  - exact (muPV_axiom_wf Classical G0 phi0 Hb).
  - exact (wf_fm_LexMIN_fm G0 sigma tau t phi0 Hs Ht Hwf).
Qed.

(** Generic classical order-reversal on [\mathsf{W}_2] via [\mathsf{TmDyadicSub}]
    (simultaneously proves [\Sigma^\prec_{S i}\text{-}\mathsf{IND}_{\mathsf{W}_2} \leftrightarrow \Pi^\prec_{S i}\text{-}\mathsf{IND}_{\mathsf{W}_2}]!) *)
Lemma cl_dyadic_ind_order_reversal_nd : forall (Ax : ctx -> fm -> Prop),
  (forall G0 p0, Ax G0 p0 -> wf_fm G0 p0) ->
  (forall G0 p0, muPV_axiom Classical G0 p0 -> Ax G0 p0) ->
  forall G w psi,
    has_type G w TyW2 ->
    wf_fm (TyW2 :: G) psi ->
    nd_prv Classical Ax (TyW2 :: G) []
      (DyadicInd_fm
        (FmImp (FmDyadicLe (TmVar 0) (TmVar 1))
          (FmNot (fm_subst (scons (TmDyadicSub (TmVar 1) (TmVar 0))
                                  (fun k => TmVar (S (S k)))) psi)))
        (TmVar 0)) ->
    nd_prv Classical Ax G [] (DyadicInd_fm psi w).
Proof.
  intros Ax HAx_wf HAx_base G w psi Hw Hwpsi Hrev_ind.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  apply (dyadic_lt_ind_imp_ind_nd Classical Ax HAx_wf HAx_base G [] psi w (Forall_nil _) Hw Hwpsi).
  set (G1 := TyW2 :: G).
  assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hu0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (psi1 := fm_ren (up_ren S) psi).
  assert (Hwpsi1 : wf_fm (TyW2 :: G1) psi1)
    by (apply (wf_fm_ren (TyW2 :: G) (TyW2 :: G1) (up_ren S) psi Hwpsi);
        [apply wf_ctx_cons; [reflexivity | exact Hc1] | intros [|k] ty Hk; exact Hk]).
  set (phi_rev := FmNot (fm_subst (scons (TmDyadicSub (TmVar 1) (TmVar 0))
                                         (fun k => TmVar (S (S k)))) psi)).
  assert (Hwphi_rev : wf_fm (TyW2 :: G1) phi_rev).
  { apply wf_fm_Not; eapply wf_fm_subst; [exact Hwpsi | apply wf_ctx_cons; [reflexivity | exact Hc1] |].
    intros [|k] ty Hk; simpl in *;
      [ inversion Hk; subst; apply has_type_DyadicSub; apply T_Var; [apply wf_ctx_cons; auto | reflexivity | apply wf_ctx_cons; auto | reflexivity]
      | apply T_Var; [apply wf_ctx_cons; auto | exact Hk] ]. }
  pose proof (dyadic_ind_imp_lt_ind_nd Classical Ax HAx_wf HAx_base G1 [] phi_rev (TmVar 0)
                (Forall_nil _) Hu0 Hwphi_rev Hrev_ind) as HLt_rev.
  unfold DyadicLtInd_fm.
  set (Prem := FmAnd (fm_subst0 (TmNil TyTwo) psi1)
                 (FmBForallPrec TyW2 (TmVar 0)
                   (FmImp (FmDyadicLt (TmVar 0) (TmVar 1))
                     (FmImp psi1 (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi1))))).
  assert (HwPrem : wf_fm G1 Prem).
  { pose proof (wf_fm_DyadicLtInd_fm G1 psi1 (TmVar 0) Hu0 Hwpsi1) as HwL;
      destruct (wf_fm_imp_inv _ _ _ HwL) as [Hp _]; exact Hp. }
  assert (Hpsi1_u0 : fm_subst0 (TmVar 0) psi1 = psi)
    by (unfold psi1, fm_subst0; exact (fm_subst0_Var0_up_ren_S psi)).
  apply ND_ImpI; [exact HwPrem |].
  rewrite Hpsi1_u0.
  set (D1 := [Prem]); assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [exact HwPrem | constructor]).
  apply (cl_by_contra_nd Ax HAx_wf G1 D1 psi HD1 Hwpsi).
  set (D2 := FmNot psi :: D1); assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply wf_fm_Not; exact Hwpsi | exact HD1]).
  assert (Hsub_rev : forall t,
    fm_subst0 t phi_rev = FmNot (fm_subst0 (TmDyadicSub (TmVar 0) t) psi1)).
  { intro t; unfold phi_rev, psi1, fm_subst0; rewrite ?fm_subst_Not_local, fm_subst_comp, fm_subst_ren.
    f_equal; apply fm_subst_ext; intros [|k];
      [ simpl; rewrite !tm_subst_DyadicSub; reflexivity | reflexivity ]. }
  (* 1. Base: phi_rev[[]] = ~psi1[u0 - []] <- ~psi1[u0] = ~psi *)
  assert (Hrev_base : nd_prv Classical Ax G1 D2 (fm_subst0 (TmNil TyTwo) phi_rev)).
  { rewrite (Hsub_rev (TmNil TyTwo)).
    pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 D2 _ HD2
                  (dsub_nil_r_nd G1 D2 (TmVar 0) HD2 Hu0)) as Hsub0.
    pose proof (nd_eq_sym Classical Ax HAx_wf G1 D2 TyW2 _ _
                  (has_type_DyadicSub _ _ _ Hu0 (has_type_Nil _ TyTwo eq_refl Hc1)) Hu0 Hsub0) as H0sub.
    eapply (ND_EqE Classical Ax G1 D2 TyW2 (TmVar 0) (TmDyadicSub (TmVar 0) (TmNil TyTwo))
              (FmNot psi1) (wf_fm_Not _ _ Hwpsi1) H0sub).
    unfold fm_subst0; rewrite ?fm_subst_Not_local; fold (fm_subst0 (TmVar 0) psi1); rewrite Hpsi1_u0.
    apply ND_Hyp; [exact Hc1 | exact HD2 | left; reflexivity]. }
  (* 2. Step: forall v \preceq u0, v <_W2 u0 -> phi_rev[v] -> phi_rev[succ v] *)
  assert (Hrev_step : nd_prv Classical Ax G1 D2
    (FmBForallPrec TyW2 (TmVar 0)
      (FmImp (FmDyadicLt (TmVar 0) (TmVar 1))
        (FmImp phi_rev (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi_rev))))).
  { apply (cl_bforall_prec_intro_local Ax HAx_wf G1 D2 TyW2 TyW2 (TmVar 0) _ eq_refl Hu0 HD2).
    set (G2 := TyW2 :: G1); assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | exact Hc1]).
    assert (Hv : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hu0_2 : has_type G2 (TmVar 1) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
    apply ND_ImpI; [apply wf_fm_DyadicLt; [exact Hv | exact Hu0_2] |].
    apply ND_ImpI; [exact Hwphi_rev |].
    assert (Hrev_succ_eq :
      fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi_rev =
      FmNot (fm_subst (scons (TmDyadicSub (TmVar 1) (TmDyadicSucc (TmVar 0)))
                             (fun k => TmVar (S (S k)))) psi)).
    { unfold phi_rev; rewrite ?fm_subst_Not_local, fm_subst_comp; f_equal.
      apply fm_subst_ext; intros [|k]; [simpl; rewrite !tm_subst_DyadicSub; reflexivity | reflexivity]. }
    rewrite Hrev_succ_eq.
    set (psi2 := fm_ren (up_ren S) psi1).
    assert (Hwpsi2 : wf_fm (TyW2 :: G2) psi2)
      by (apply (wf_fm_ren (TyW2 :: G1) (TyW2 :: G2) (up_ren S) psi1 Hwpsi1);
          [apply wf_ctx_cons; [reflexivity | exact Hc2] | intros [|k] ty Hk; exact Hk]).
    assert (Hpsi2_sub : forall t,
      fm_subst0 t psi2 = fm_subst (scons t (fun k => TmVar (S (S k)))) psi).
    { intro t; unfold psi2, psi1, fm_subst0; rewrite !fm_subst_ren.
      apply fm_subst_ext; intros [|k]; reflexivity. }
    set (u_sv := TmDyadicSub (TmVar 1) (TmDyadicSucc (TmVar 0))).
    set (u_v  := TmDyadicSub (TmVar 1) (TmVar 0)).
    assert (Hu_sv : has_type G2 u_sv TyW2) by (apply has_type_DyadicSub; [exact Hu0_2 | apply has_type_DyadicSucc; exact Hv]).
    assert (Hu_v  : has_type G2 u_v TyW2) by (apply has_type_DyadicSub; [exact Hu0_2 | exact Hv]).
    rewrite <- (Hpsi2_sub u_sv).
    set (D3 := phi_rev :: FmDyadicLt (TmVar 0) (TmVar 1) :: FmPrec (TmVar 0) (TmVar 1) :: map fm_shift D2).
    assert (HD3 : Forall (wf_fm G2) D3)
      by (constructor; [exact Hwphi_rev | constructor; [apply wf_fm_DyadicLt; auto | constructor; [eapply wf_fm_Prec; eauto | apply Forall_map_fm_shift; auto]]]).
    apply ND_ImpI; [eapply wf_fm_subst0; [exact Hwpsi2 | exact Hu_sv] |].
    set (D4 := fm_subst0 u_sv psi2 :: D3).
    assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [eapply wf_fm_subst0; [exact Hwpsi2 | exact Hu_sv] | exact HD3]).
    assert (Hv_lt : nd_prv Classical Ax G2 D4 (FmDyadicLt (TmVar 0) (TmVar 1)))
      by (apply ND_Hyp; [exact Hc2 | exact HD4 | right; right; left; reflexivity]).
    (* Lift dsub_succ_step_nd & bounds from muIPV under hypothesis FmDyadicLt v u0 *)
    assert (HD_lt : Forall (wf_fm G2) [FmDyadicLt (TmVar 0) (TmVar 1)])
      by (constructor; [apply wf_fm_DyadicLt; auto | constructor]).
    assert (Hh_lt : muIPV_nd G2 [FmDyadicLt (TmVar 0) (TmVar 1)] (FmDyadicLt (TmVar 0) (TmVar 1)))
      by (apply ND_Hyp; [exact Hc2 | exact HD_lt | left; reflexivity]).
    assert (Hsucc_eq : nd_prv Classical Ax G2 D4 (FmEq TyW2 (TmDyadicSucc u_sv) u_v)).
    { pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G2 [FmDyadicLt (TmVar 0) (TmVar 1)] _ HD_lt
                    (dsub_succ_step_nd G2 _ (TmVar 0) (TmVar 1) HD_lt Hv Hu0_2 Hh_lt)) as Hcl.
      exact (ND_ImpE _ _ _ _ _ _
               (ND_WeakHyp _ _ G2 [] D4 _ HD4 (fun _ H => match H with end)
                  (ND_ImpI _ _ G2 [] _ _ (wf_fm_DyadicLt _ _ _ Hv Hu0_2) Hcl))
               Hv_lt). }
    assert (Husv_lt_u0 : nd_prv Classical Ax G2 D4 (FmDyadicLt u_sv (TmVar 1))).
    { assert (Hlt_ipv : muIPV_nd G2 [FmDyadicLt (TmVar 0) (TmVar 1)] (FmDyadicLt u_sv (TmVar 1))).
      { pose proof (dsub_succ_step_nd G2 _ (TmVar 0) (TmVar 1) HD_lt Hv Hu0_2 Hh_lt) as Hs_eq.
        pose proof (dsub_le_self_nd G2 _ (TmVar 0) (TmVar 1) HD_lt Hv Hu0_2 (ND_AndE1 _ _ _ _ _ _ Hh_lt)) as Huv_le.
        pose proof (nd_iff_r _ _ _ _ _ _
                      (ipv_dyadic_le_cong_iff_nd G2 _ _ _ (TmVar 1) (TmVar 1) HD_lt
                         (has_type_DyadicSucc _ _ Hu_sv) Hu_v Hu0_2 Hu0_2
                         Hs_eq (ND_EqI _ _ G2 _ TyW2 (TmVar 1) HD_lt Hu0_2))
                      Huv_le) as Hsusv_le.
        exact (nd_iff_l _ _ _ _ _ _ (dyadic_succ_le_iff_lt_nd G2 _ u_sv (TmVar 1) HD_lt Hu_sv Hu0_2) Hsusv_le). }
      pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G2 _ _ HD_lt Hlt_ipv) as Hcl.
      exact (ND_ImpE _ _ _ _ _ _
               (ND_WeakHyp _ _ G2 [] D4 _ HD4 (fun _ H => match H with end)
                  (ND_ImpI _ _ G2 [] _ _ (wf_fm_DyadicLt _ _ _ Hv Hu0_2) Hcl))
               Hv_lt). }
    assert (Husv_prec_u0 : nd_prv Classical Ax G2 D4 (FmPrec u_sv (TmVar 1))).
    { assert (HD_le : Forall (wf_fm G2) [FmDyadicLe u_sv (TmVar 1)])
        by (constructor; [apply wf_fm_DyadicLe; auto | constructor]).
      pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G2 _ _ HD_le
                    (dyadic_le_norm_mono_nd G2 _ u_sv (TmVar 1) HD_le Hu_sv Hu0_2
                       (ND_Hyp _ _ G2 _ _ Hc2 HD_le (or_introl eq_refl)))) as Hcl.
      exact (ND_ImpE _ _ _ _ _ _
               (ND_WeakHyp _ _ G2 [] D4 _ HD4 (fun _ H => match H with end)
                  (ND_ImpI _ _ G2 [] _ _ (wf_fm_DyadicLe _ _ _ Hu_sv Hu0_2) Hcl))
               (ND_AndE1 _ _ _ _ _ _ Husv_lt_u0)). }
    (* Instantiate Prem's <-step at u_sv *)
    assert (HPrem2 : nd_prv Classical Ax G2 D4 (fm_shift Prem))
      by (apply ND_Hyp; [exact Hc2 | exact HD4 | right; right; right; right; right; left; reflexivity]).
    assert (Hstep2 : nd_prv Classical Ax G2 D4
      (FmBForallPrec TyW2 (TmVar 1)
        (FmImp (FmDyadicLt (TmVar 0) (TmVar 2))
          (FmImp psi2 (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi2))))).
    { replace (FmBForallPrec TyW2 (TmVar 1)
        (FmImp (FmDyadicLt (TmVar 0) (TmVar 2))
          (FmImp psi2 (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi2))))
        with (fm_ren S (FmBForallPrec TyW2 (TmVar 0)
          (FmImp (FmDyadicLt (TmVar 0) (TmVar 1))
            (FmImp psi1 (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi1))))).
      - exact (ND_AndE2 _ _ _ _ _ _ HPrem2).
      - unfold psi2; rewrite fm_ren_BForallPrec; cbn [fm_ren tm_ren];
          rewrite fm_ren_DyadicLt; cbn [tm_ren up_ren]; do 3 f_equal.
        rewrite fm_ren_subst, fm_subst_ren; apply fm_subst_ext; intros [|k];
          [ simpl; rewrite ?tm_ren_DyadicSucc; reflexivity | reflexivity ]. }
    pose proof (cl_bforall_prec_elim_local Ax HAx_wf G2 D4 TyW2 TyW2 u_sv (TmVar 1) _
                  Hu_sv Hu0_2 Hstep2 Husv_prec_u0) as Hinst.
    assert (Hinst_eq :
      fm_subst0 u_sv
        (FmImp (FmDyadicLt (TmVar 0) (TmVar 2))
          (FmImp psi2 (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi2))) =
      FmImp (FmDyadicLt u_sv (TmVar 1))
        (FmImp (fm_subst0 u_sv psi2) (fm_subst0 (TmDyadicSucc u_sv) psi2))).
    { unfold fm_subst0; cbn [fm_subst]; rewrite fm_subst_DyadicLt; cbn [tm_subst scons]; do 2 f_equal.
      rewrite !fm_subst_comp; apply fm_subst_ext; intros [|k];
        [ simpl; rewrite !tm_subst_DyadicSucc; reflexivity | reflexivity ]. }
    rewrite Hinst_eq in Hinst.
    pose proof (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hinst Husv_lt_u0)
                  (ND_Hyp _ _ G2 D4 _ Hc2 HD4 (or_introl eq_refl))) as Hpsi_susv.
    pose proof (ND_EqE Classical Ax G2 D4 TyW2 (TmDyadicSucc u_sv) u_v psi2 Hwpsi2 Hsucc_eq Hpsi_susv) as Hpsi_uv.
    rewrite (Hpsi2_sub u_v) in Hpsi_uv.
    assert (Hnot_uv : nd_prv Classical Ax G2 D4 phi_rev)
      by (apply ND_Hyp; [exact Hc2 | exact HD4 | right; left; reflexivity]).
    exact (ND_ImpE _ _ _ _ _ _ Hnot_uv Hpsi_uv). }
  (* 3. Conclude phi_rev[u0] = ~psi1[u0 - u0] = ~psi1[[]], contradicting psi1[[]] in Prem! *)
  pose proof (ND_ImpE _ _ _ _ _ _
                (ND_WeakHyp _ _ G1 [] D2 _ HD2 (fun _ H => match H with end) HLt_rev)
                (ND_AndI _ _ _ _ _ _ Hrev_base Hrev_step)) as Hrev_u0.
  rewrite (Hsub_rev (TmVar 0)) in Hrev_u0.
  pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 D2 _ HD2
                (dsub_diag_nd G1 D2 (TmVar 0) HD2 Hu0)) as Hdiag.
  pose proof (ND_EqE Classical Ax G1 D2 TyW2 (TmDyadicSub (TmVar 0) (TmVar 0)) (TmNil TyTwo)
                (FmNot psi1) (wf_fm_Not _ _ Hwpsi1) Hdiag Hrev_u0) as Hnot_nil.
  unfold fm_subst0 in Hnot_nil; rewrite ?fm_subst_Not_local in Hnot_nil; fold (fm_subst0 (TmNil TyTwo) psi1) in Hnot_nil.
  exact (ND_ImpE _ _ _ _ _ _ Hnot_nil
           (ND_AndE1 _ _ _ _ _ _ (ND_Hyp _ _ G1 D2 Prem Hc1 HD2 (or_intror (or_introl eq_refl))))).
Qed.

(** Edge 1: [\mu T^{S i}_2] proves [\Pi^\prec_{S i}\text{-}\mathsf{IND}_{\mathsf{W}_2}] *)
Lemma muPi2_DyadicInd_to_muTi2 : forall i G chi,
  muPi2_DyadicInd_prv (S i) G chi ->
  muTi2_prv (S i) G chi.
Proof.
  intros i; apply cl_hilbert_transfer.
  intros G psi0 [G0 phi Hb | G0 w psi Hw Hwpsi Hpi].
  - apply H_Ax, Ax_Ti2_Base; exact Hb.
  - apply (proj1 (muTi2_nd_iff_prv (S i) G0 (DyadicInd_fm psi w))).
    pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    assert (Hc1 : wf_ctx (TyW2 :: G0) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    apply (cl_dyadic_ind_order_reversal_nd (muTi2_axiom (S i)) (muTi2_axiom_wf (S i)) (@Ax_Ti2_Base (S i))
             G0 w psi Hw Hwpsi).
    apply ND_Ax; [constructor | apply Ax_Ti2_Ind].
    + apply T_Var; [exact Hc1 | reflexivity].
    + apply WF_Imp;
        [ apply wf_fm_DyadicLe; apply T_Var; [apply wf_ctx_cons; auto | reflexivity | apply wf_ctx_cons; auto | reflexivity]
        | apply wf_fm_Not; eapply wf_fm_subst; [exact Hwpsi | apply wf_ctx_cons; [reflexivity | exact Hc1] |];
          intros [|k] ty Hk; simpl in *;
            [ inversion Hk; subst; apply has_type_DyadicSub; apply T_Var; [apply wf_ctx_cons; auto | reflexivity | apply wf_ctx_cons; auto | reflexivity]
            | apply T_Var; [apply wf_ctx_cons; auto | exact Hk] ] ].
    + apply is_SigmaPrec_Imp_Delta0; [apply is_Delta0_DyadicLe |].
      apply is_SigmaPrec_Not, (proj2 is_PH_subst); exact Hpi.
Qed.

(** Edge 2: [\Pi^\prec_{S i}\text{-}\mathsf{IND}_{\mathsf{W}_2}] proves [\mu T^{S i}_2] *)
Lemma muTi2_to_Pi2_DyadicInd : forall i G chi,
  muTi2_prv (S i) G chi ->
  muPi2_DyadicInd_prv (S i) G chi.
Proof.
  intros i; apply cl_hilbert_transfer.
  intros G psi0 [G0 phi Hb | G0 w phi Hw Hwphi Hsig].
  - apply H_Ax, Ax_Pi2_DyadicInd_Base; exact Hb.
  - apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPi2_DyadicInd_axiom (S i)) (muPi2_DyadicInd_axiom_wf (S i)) G0 _)).
    pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    assert (Hc1 : wf_ctx (TyW2 :: G0) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    apply (cl_dyadic_ind_order_reversal_nd (muPi2_DyadicInd_axiom (S i)) (muPi2_DyadicInd_axiom_wf (S i)) (@Ax_Pi2_DyadicInd_Base (S i))
             G0 w phi Hw Hwphi).
    apply ND_Ax; [constructor | apply Ax_Pi2_DyadicInd_Ind].
    + apply T_Var; [exact Hc1 | reflexivity].
    + apply WF_Imp;
        [ apply wf_fm_DyadicLe; apply T_Var; [apply wf_ctx_cons; auto | reflexivity | apply wf_ctx_cons; auto | reflexivity]
        | apply wf_fm_Not; eapply wf_fm_subst; [exact Hwphi | apply wf_ctx_cons; [reflexivity | exact Hc1] |];
          intros [|k] ty Hk; simpl in *;
            [ inversion Hk; subst; apply has_type_DyadicSub; apply T_Var; [apply wf_ctx_cons; auto | reflexivity | apply wf_ctx_cons; auto | reflexivity]
            | apply T_Var; [apply wf_ctx_cons; auto | exact Hk] ] ].
    + apply is_PiPrec_Imp_Delta0; [apply is_Delta0_DyadicLe |].
      unfold FmNot; apply PP_Imp;
        [ apply (proj1 is_PH_subst); exact Hsig
        | apply (proj2 (is_PH_mono 0 (S i) _ (Nat.le_0_l (S i)))), PP_Zero, D0_Bot ].
Qed.

(** Edge 3: [\Pi^\prec_{S i}\text{-}\mathsf{IND}_{\mathsf{W}_2}] proves [\Sigma^\prec_{S i}\text{-}\mathrm{lex}\text{-}\mathsf{MIN}] across all sorts [\sigma, \tau] *)
Lemma muTi2_LexMIN_to_Pi2_DyadicInd : forall i G chi,
  muTi2_LexMIN_prv (S i) G chi ->
  muPi2_DyadicInd_prv (S i) G chi.
Proof.
  intros i; apply cl_hilbert_transfer.
  intros G psi0 [G0 phi Hb | G0 sigma tau t phi Hsig_cl Ht Hwphi Hsig].
  - apply H_Ax, Ax_Pi2_DyadicInd_Base; exact Hb.
  - apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPi2_DyadicInd_axiom (S i)) (muPi2_DyadicInd_axiom_wf (S i)) G0 _)).
    pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
    assert (HW : has_type G0 (W_code_bound t) TyW2) by (eapply has_type_W_code_bound; exact Ht).
    assert (HwLM : wf_fm G0 (LexMIN_fm sigma t phi)) by (eapply wf_fm_LexMIN_fm; eauto).
    destruct (wf_fm_imp_inv _ _ _ HwLM) as [HwEx HwMin].
    apply ND_ImpI; [exact HwEx |].
    set (D1 := [FmBExistsPrec sigma t phi]).
    assert (HD1 : Forall (wf_fm G0) D1) by (constructor; [exact HwEx | constructor]).
    apply (cl_by_contra_nd _ (muPi2_DyadicInd_axiom_wf (S i)) G0 D1 _ HD1 HwMin).
    set (MinConc := FmBExistsPrec sigma t
                      (FmAnd phi
                        (FmBForallPrec sigma (tm_shift t)
                          (FmImp (FmLexLt sigma (TmVar 0) (TmVar 1))
                                 (FmNot (fm_ren (up_ren S) phi)))))).
    set (D2 := FmNot MinConc :: D1).
    assert (HD2 : Forall (wf_fm G0) D2) by (constructor; [apply wf_fm_Not; exact HwMin | exact HD1]).
    (* Theta(c) := forall x \preceq t, enc_sigma(x) <=_W2 c -> ~phi(x) *)
    set (Theta := FmBForallPrec sigma (tm_shift t)
                    (FmImp (FmDyadicLe (enc_ap sigma (TmVar 0)) (TmVar 1))
                           (FmNot (fm_ren (up_ren S) phi)))).
    assert (HwTheta : wf_fm (TyW2 :: G0) Theta).
    { eapply wf_fm_BForallPrec; [exact Hsig_cl | apply has_type_weaken; [reflexivity | exact Ht] |].
      apply WF_Imp;
        [ apply wf_fm_DyadicLe;
            [ apply has_type_enc_ap; [exact Hsig_cl | apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity]]
            | apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity] ]
        | apply wf_fm_Not, (wf_fm_ren (sigma :: G0) (sigma :: TyW2 :: G0) (up_ren S) phi Hwphi);
            [repeat (apply wf_ctx_cons; auto); exact Hctx | intros [|j] ty Hj; exact Hj] ]. }
    assert (Hpi_Theta : is_PiPrec (S i) Theta).
    { apply PP_BForallPrec, is_PiPrec_Imp_Delta0; [apply is_Delta0_DyadicLe |].
      unfold FmNot; apply PP_Imp;
        [ apply (proj1 is_PH_ren); exact Hsig
        | apply (proj2 (is_PH_mono 0 (S i) _ (Nat.le_0_l (S i)))), PP_Zero, D0_Bot ]. }
    assert (HTheta_sub0 : forall tc,
      fm_subst0 tc Theta =
      FmBForallPrec sigma t
        (FmImp (FmDyadicLe (enc_ap sigma (TmVar 0)) (tm_shift tc)) (FmNot phi))).
    { intro tc; unfold Theta, fm_subst0; rewrite fm_subst_BForallPrec; cbn [fm_subst];
        rewrite fm_subst_DyadicLe, ?fm_subst_Not_local, !(tm_subst_enc_ap_local sigma _ _ Hsig_cl), tm_subst_scons_shift;
        cbn [tm_subst up_tm scons]; do 3 f_equal; apply fm_subst_up_scons_up_ren_S. }
    assert (HTheta_step :
      fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) Theta =
      FmBForallPrec sigma (tm_shift t)
        (FmImp (FmDyadicLe (enc_ap sigma (TmVar 0)) (TmDyadicSucc (TmVar 1)))
               (FmNot (fm_ren (up_ren S) phi)))).
    { unfold Theta; rewrite fm_subst_BForallPrec; cbn [fm_subst];
        rewrite fm_subst_DyadicLe, ?fm_subst_Not_local, !(tm_subst_enc_ap_local sigma _ _ Hsig_cl), tm_subst_step_shift;
        cbn [tm_subst up_tm scons]; rewrite ?tm_ren_DyadicSucc; cbn [tm_ren];
        do 3 f_equal; apply fm_subst_up_step_up_ren_S. }
    (* 1. Base Theta([]) *)
    assert (HTheta_nil : muPi2_DyadicInd_nd (S i) G0 D2 (fm_subst0 (TmNil TyTwo) Theta)).
    { rewrite (HTheta_sub0 (TmNil TyTwo));
        replace (tm_shift (TmNil TyTwo)) with (TmNil TyTwo)
          by (symmetry; unfold tm_shift; rewrite ?tm_ren_Nil; reflexivity).
      eapply (cl_bforall_prec_intro_local _ (muPi2_DyadicInd_axiom_wf (S i))); [exact Hsig_cl | exact Ht | exact HD2 |].
      set (G1 := sigma :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      assert (Hx : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hts : has_type G1 (tm_shift t) tau) by (apply has_type_weaken; [exact Hsig_cl | exact Ht]).
      apply ND_ImpI; [apply wf_fm_DyadicLe; [apply has_type_enc_ap; auto | apply has_type_Nil; auto] |].
      apply ND_ImpI; [exact Hwphi |].
      set (D3 := phi :: FmDyadicLe (enc_ap sigma (TmVar 0)) (TmNil TyTwo) :: FmPrec (TmVar 0) (tm_shift t) :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G1) D3)
        by (constructor; [exact Hwphi | constructor; [apply wf_fm_DyadicLe; [apply has_type_enc_ap; auto | apply has_type_Nil; auto] | constructor; [eapply wf_fm_Prec; eauto | apply Forall_map_fm_shift; auto]]]).
      (* x witnesses fm_shift MinConc because enc(x) <= [] makes x' <^lex x impossible! *)
      assert (HMin_sh : muPi2_DyadicInd_nd (S i) G1 D3 (fm_shift MinConc)).
      { assert (HMin_sh_eq :
          fm_shift MinConc =
          FmBExistsPrec sigma (tm_shift t)
            (FmAnd (fm_ren (up_ren S) phi)
              (FmBForallPrec sigma (tm_shift (tm_shift t))
                (FmImp (FmLexLt sigma (TmVar 0) (TmVar 1))
                       (FmNot (fm_ren (up_ren S) (fm_ren (up_ren S) phi))))))).
        { unfold MinConc, fm_shift; rewrite fm_ren_BExistsPrec; cbn [fm_ren]; f_equal; f_equal.
          rewrite fm_ren_BForallPrec; cbn [fm_ren]; rewrite ?fm_ren_Not_local, up_ren_tm_shift, (fm_ren_LexLt sigma _ _ _ Hsig_cl);
            cbn [tm_ren up_ren]; do 3 f_equal;
            rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity. }
        rewrite HMin_sh_eq.
        eapply (cl_bexists_prec_intro_local _ (muPi2_DyadicInd_axiom_wf (S i)) G1 D3 sigma tau (TmVar 0) (tm_shift t)).
        - exact Hx.
        - exact Hts.
        - apply WF_And;
            [ apply (wf_fm_ren (sigma :: G0) (sigma :: G1) (up_ren S) phi Hwphi (wf_ctx_cons sigma G1 Hsig_cl Hctx1)); intros [|j] ty Hj; exact Hj
            | eapply wf_fm_BForallPrec; [exact Hsig_cl | eapply has_type_weaken; eauto |];
              apply WF_Imp;
                [ apply wf_fm_LexLt; [exact Hsig_cl | apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity] | apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity]]
                | apply wf_fm_Not, (wf_fm_ren (sigma :: G1) (sigma :: sigma :: G1) (up_ren S));
                    [ apply (wf_fm_ren (sigma :: G0) (sigma :: G1) (up_ren S) phi Hwphi (wf_ctx_cons sigma G1 Hsig_cl Hctx1)); intros [|j] ty Hj; exact Hj
                    | repeat (apply wf_ctx_cons; auto); exact Hctx
                    | intros [|j] ty Hj; exact Hj ] ] ].
        - apply ND_Hyp; [exact Hctx1 | exact HD3 | right; right; left; reflexivity].
        - unfold fm_subst0; cbn [fm_subst]; rewrite fm_subst_BForallPrec; cbn [fm_subst];
            rewrite ?fm_subst_Not_local, (fm_subst_LexLt sigma _ _ _ Hsig_cl), tm_subst_scons_shift; cbn [tm_subst up_tm scons].
          apply ND_AndI.
          + rewrite fm_subst_0_up_ren_S; apply ND_Hyp; [exact Hctx1 | exact HD3 | left; reflexivity].
          + eapply (cl_bforall_prec_intro_local _ (muPi2_DyadicInd_axiom_wf (S i))); [exact Hsig_cl | exact Hts | exact HD3 |].
            set (G2 := sigma :: G1); assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
            assert (Hx' : has_type G2 (TmVar 0) sigma) by (apply T_Var; [exact Hctx2 | reflexivity]).
            assert (Hx2 : has_type G2 (TmVar 1) sigma) by (apply T_Var; [exact Hctx2 | reflexivity]).
            assert (Ht2 : has_type G2 (tm_shift (tm_shift t)) tau) by (apply has_type_weaken; [exact Hsig_cl | exact Hts]).
            apply ND_ImpI; [apply wf_fm_LexLt; auto |].
            set (D4 := FmLexLt sigma (TmVar 0) (TmVar 1) :: FmPrec (TmVar 0) (tm_shift (tm_shift t)) :: map fm_shift D3).
            assert (HD4 : Forall (wf_fm G2) D4)
              by (constructor; [apply wf_fm_LexLt; auto | constructor; [eapply wf_fm_Prec; eauto | apply Forall_map_fm_shift; auto]]).
            apply ND_BotE.
            * replace (fm_subst (up_tm (scons (TmVar 0) TmVar)) (fm_ren (up_ren S) (fm_ren (up_ren S) phi)))
                with (fm_ren (up_ren S) phi)
                by (symmetry; rewrite !fm_ren_comp, fm_subst_ren, (fm_ren_as_subst_local (up_ren S) phi);
                    apply fm_subst_ext; intros [|j]; reflexivity).
              apply wf_fm_Not, (wf_fm_ren (sigma :: G0) G2 (up_ren S) phi Hwphi Hctx2);
                intros [|j] ty Hj; exact Hj.
            * assert (HD_ipv : Forall (wf_fm G2) [FmDyadicLe (enc_ap sigma (TmVar 1)) (TmNil TyTwo); FmLexLt sigma (TmVar 0) (TmVar 1)])
                by (constructor; [apply wf_fm_DyadicLe; [apply has_type_enc_ap; auto | apply has_type_Nil; auto] | constructor; [apply wf_fm_LexLt; auto | constructor]]).
              pose proof (cl_from_muIPV_nd _ (muPi2_DyadicInd_axiom_wf (S i)) (@Ax_Pi2_DyadicInd_Base (S i)) G2 _ FmBot HD_ipv
                            (dyadic_lt_nil_bot_nd G2 _ (enc_ap sigma (TmVar 0)) (enc_ap sigma (TmVar 1)) HD_ipv
                               (has_type_enc_ap _ _ _ Hsig_cl Hx') (has_type_enc_ap _ _ _ Hsig_cl Hx2)
                               (lex_lt_imp_enc_lt_nd sigma G2 _ (TmVar 0) (TmVar 1) Hsig_cl HD_ipv Hx' Hx2
                                  (ND_Hyp _ _ G2 _ _ Hctx2 HD_ipv (or_intror (or_introl eq_refl))))
                               (ND_Hyp _ _ G2 _ _ Hctx2 HD_ipv (or_introl eq_refl)))) as Hbot_cl.
              assert (Hle_nil2 : muPi2_DyadicInd_nd (S i) G2 D4 (FmDyadicLe (enc_ap sigma (TmVar 1)) (TmNil TyTwo))).
              { assert (H0 : muPi2_DyadicInd_nd (S i) G2 D4 (fm_shift (FmDyadicLe (enc_ap sigma (TmVar 0)) (TmNil TyTwo))))
                  by (apply ND_Hyp; [exact Hctx2 | exact HD4 | right; right; right; left; reflexivity]).
                unfold fm_shift in H0; rewrite fm_ren_DyadicLe, (tm_ren_enc_ap_local sigma _ _ Hsig_cl), ?tm_ren_Nil in H0; exact H0. }
              exact (ND_ImpE _ _ _ _ _ _
                       (ND_ImpE _ _ _ _ _ _
                          (ND_WeakHyp _ _ G2 [] D4 _ HD4 (fun _ H => match H with end)
                             (ND_ImpI _ _ G2 [] _ _ (wf_fm_LexLt _ _ _ _ Hsig_cl Hx' Hx2)
                                (ND_ImpI _ _ G2 _ _ _ (wf_fm_DyadicLe _ _ _ (has_type_enc_ap _ _ _ Hsig_cl Hx2) (has_type_Nil _ TyTwo eq_refl Hctx2)) Hbot_cl)))
                          (ND_Hyp _ _ G2 D4 _ Hctx2 HD4 (or_introl eq_refl)))
                       Hle_nil2). }
      assert (Hnot_Min : muPi2_DyadicInd_nd (S i) G1 D3 (FmNot (fm_shift MinConc)))
        by (apply ND_Hyp; [exact Hctx1 | exact HD3 | right; right; right; left; reflexivity]).
      exact (ND_ImpE _ _ _ _ _ _ Hnot_Min HMin_sh). }
    (* 2. Step forall c <=_W2 W(t), Theta(c) -> Theta(succ c) *)
    assert (HTheta_ind : muPi2_DyadicInd_nd (S i) G0 D2
      (FmBForallDyadicLe (W_code_bound t)
        (FmImp Theta (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) Theta)))).
    { apply (nd_bforall_dyadic_le_intro Classical _ G0 D2 (W_code_bound t) _ HD2 HW).
      set (G1 := TyW2 :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      assert (Hc : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hts : has_type G1 (tm_shift t) tau) by (apply has_type_weaken; [reflexivity | exact Ht]).
      set (D3 := FmDyadicLe (TmVar 0) (tm_shift (W_code_bound t))
                 :: FmPrec (TmVar 0) (tm_shift (W_code_bound t))
                 :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G1) D3)
        by (constructor; [apply wf_fm_DyadicLe; [exact Hc | apply has_type_weaken; auto] |
            constructor; [apply (wf_fm_Prec _ TyW2 TyW2); [exact Hc | apply has_type_weaken; auto] |
            apply Forall_map_fm_shift; auto]]).
      apply ND_ImpI; [exact HwTheta |].
      rewrite HTheta_step.
      set (D4 := Theta :: D3); assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [exact HwTheta | exact HD3]).
      eapply (cl_bforall_prec_intro_local _ (muPi2_DyadicInd_axiom_wf (S i))); [exact Hsig_cl | exact Hts | exact HD4 |].
      set (G2 := sigma :: G1); assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      assert (Hx : has_type G2 (TmVar 0) sigma) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hc2 : has_type G2 (TmVar 1) TyW2) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Ht2 : has_type G2 (tm_shift (tm_shift t)) tau) by (apply has_type_weaken; [exact Hsig_cl | exact Hts]).
      assert (Hwphi_up : wf_fm G2 (fm_ren (up_ren S) phi))
        by (apply (wf_fm_ren (sigma :: G0) G2 (up_ren S) phi Hwphi Hctx2); intros [|j] ty Hj; exact Hj).
      apply ND_ImpI; [apply wf_fm_DyadicLe; [apply has_type_enc_ap; auto | apply has_type_DyadicSucc; exact Hc2] |].
      apply ND_ImpI; [exact Hwphi_up |].
      set (D5 := fm_ren (up_ren S) phi
                 :: FmDyadicLe (enc_ap sigma (TmVar 0)) (TmDyadicSucc (TmVar 1))
                 :: FmPrec (TmVar 0) (tm_shift (tm_shift t))
                 :: map fm_shift D4).
      assert (HD5 : Forall (wf_fm G2) D5)
        by (constructor; [exact Hwphi_up |
            constructor; [apply wf_fm_DyadicLe; [apply has_type_enc_ap; auto | apply has_type_DyadicSucc; exact Hc2] |
            constructor; [eapply wf_fm_Prec; eauto | apply Forall_map_fm_shift; auto]]]).
      (* x witnesses fm_shift (fm_shift MinConc), contradicting ~MinConc! *)
      assert (HMin_sh : muPi2_DyadicInd_nd (S i) G2 D5 (fm_shift (fm_shift MinConc))).
      { assert (HMin_sh_eq :
          fm_shift (fm_shift MinConc) =
          FmBExistsPrec sigma (tm_shift (tm_shift t))
            (FmAnd (fm_ren (up_ren (fun j => S (S j))) phi)
              (FmBForallPrec sigma (tm_shift (tm_shift (tm_shift t)))
                (FmImp (FmLexLt sigma (TmVar 0) (TmVar 1))
                       (FmNot (fm_ren (up_ren S) (fm_ren (up_ren (fun j => S (S j))) phi))))))).
        { unfold MinConc, fm_shift; rewrite !fm_ren_BExistsPrec; cbn [fm_ren]; f_equal; f_equal.
          - rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity.
          - rewrite !fm_ren_BForallPrec; cbn [fm_ren]; rewrite ?fm_ren_Not_local, !up_ren_tm_shift, !(fm_ren_LexLt sigma _ _ _ Hsig_cl);
              cbn [tm_ren up_ren]; do 3 f_equal;
              rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity. }
        rewrite HMin_sh_eq.
        eapply (cl_bexists_prec_intro_local _ (muPi2_DyadicInd_axiom_wf (S i)) G2 D5 sigma tau (TmVar 0) (tm_shift (tm_shift t))).
        - exact Hx.
        - exact Ht2.
        - apply WF_And;
            [ apply (wf_fm_ren (sigma :: G0) (sigma :: G2) (up_ren (fun j => S (S j))) phi Hwphi (wf_ctx_cons sigma G2 Hsig_cl Hctx2)); intros [|j] ty Hj; exact Hj
            | eapply wf_fm_BForallPrec; [exact Hsig_cl | eapply has_type_weaken; eauto |];
              apply WF_Imp;
                [ apply wf_fm_LexLt; [exact Hsig_cl | apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity] | apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity]]
                | apply wf_fm_Not, (wf_fm_ren (sigma :: G2) (sigma :: sigma :: G2) (up_ren S));
                    [ apply (wf_fm_ren (sigma :: G0) (sigma :: G2) (up_ren (fun j => S (S j))) phi Hwphi (wf_ctx_cons sigma G2 Hsig_cl Hctx2)); intros [|j] ty Hj; exact Hj
                    | repeat (apply wf_ctx_cons; auto); exact Hctx
                    | intros [|j] ty Hj; exact Hj ] ] ].
        - apply ND_Hyp; [exact Hctx2 | exact HD5 | right; right; left; reflexivity].
        - unfold fm_subst0; cbn [fm_subst]; rewrite fm_subst_BForallPrec; cbn [fm_subst];
            rewrite ?fm_subst_Not_local, (fm_subst_LexLt sigma _ _ _ Hsig_cl), tm_subst_scons_shift; cbn [tm_subst up_tm scons].
          apply ND_AndI.
          + replace (fm_subst (scons (TmVar 0) TmVar) (fm_ren (up_ren (fun j => S (S j))) phi))
              with (fm_ren (up_ren S) phi);
              [ apply ND_Hyp; [exact Hctx2 | exact HD5 | left; reflexivity]
              | rewrite fm_subst_ren, (fm_ren_as_subst_local (up_ren S) phi); apply fm_subst_ext; intros [|j]; reflexivity ].
          + eapply (cl_bforall_prec_intro_local _ (muPi2_DyadicInd_axiom_wf (S i))); [exact Hsig_cl | exact Ht2 | exact HD5 |].
            set (G3 := sigma :: G2); assert (Hctx3 : wf_ctx G3 = true) by (apply wf_ctx_cons; auto).
            assert (Hx' : has_type G3 (TmVar 0) sigma) by (apply T_Var; [exact Hctx3 | reflexivity]).
            assert (Hx3 : has_type G3 (TmVar 1) sigma) by (apply T_Var; [exact Hctx3 | reflexivity]).
            assert (Hc3 : has_type G3 (TmVar 2) TyW2) by (apply T_Var; [exact Hctx3 | reflexivity]).
            assert (Ht3 : has_type G3 (tm_shift (tm_shift (tm_shift t))) tau) by (apply has_type_weaken; [exact Hsig_cl | exact Ht2]).
            apply ND_ImpI; [apply wf_fm_LexLt; auto |].
            set (D6 := FmLexLt sigma (TmVar 0) (TmVar 1)
                       :: FmPrec (TmVar 0) (tm_shift (tm_shift (tm_shift t)))
                       :: map fm_shift D5).
            assert (HD6 : Forall (wf_fm G3) D6)
              by (constructor; [apply wf_fm_LexLt; auto | constructor; [eapply wf_fm_Prec; eauto | apply Forall_map_fm_shift; auto]]).
            assert (Henc_x'_le_c : muPi2_DyadicInd_nd (S i) G3 D6 (FmDyadicLe (enc_ap sigma (TmVar 0)) (TmVar 2))).
            { assert (HD_ipv : Forall (wf_fm G3)
                        [FmDyadicLe (enc_ap sigma (TmVar 1)) (TmDyadicSucc (TmVar 2));
                         FmLexLt sigma (TmVar 0) (TmVar 1)])
                by (constructor; [apply wf_fm_DyadicLe; [apply has_type_enc_ap; auto | apply has_type_DyadicSucc; exact Hc3] | constructor; [apply wf_fm_LexLt; auto | constructor]]).
              pose proof (cl_from_muIPV_nd _ (muPi2_DyadicInd_axiom_wf (S i)) (@Ax_Pi2_DyadicInd_Base (S i)) G3 _ _ HD_ipv
                            (dyadic_lt_le_succ_imp_le_nd G3 _ (enc_ap sigma (TmVar 0)) (enc_ap sigma (TmVar 1)) (TmVar 2) HD_ipv
                               (has_type_enc_ap _ _ _ Hsig_cl Hx') (has_type_enc_ap _ _ _ Hsig_cl Hx3) Hc3
                               (lex_lt_imp_enc_lt_nd sigma G3 _ (TmVar 0) (TmVar 1) Hsig_cl HD_ipv Hx' Hx3
                                  (ND_Hyp _ _ G3 _ _ Hctx3 HD_ipv (or_intror (or_introl eq_refl))))
                               (ND_Hyp _ _ G3 _ _ Hctx3 HD_ipv (or_introl eq_refl)))) as Hcl.
              assert (Hle_sc : muPi2_DyadicInd_nd (S i) G3 D6 (FmDyadicLe (enc_ap sigma (TmVar 1)) (TmDyadicSucc (TmVar 2)))).
              { assert (H0 : muPi2_DyadicInd_nd (S i) G3 D6 (fm_shift (FmDyadicLe (enc_ap sigma (TmVar 0)) (TmDyadicSucc (TmVar 1)))))
                  by (apply ND_Hyp; [exact Hctx3 | exact HD6 | right; right; right; left; reflexivity]).
                unfold fm_shift in H0; rewrite fm_ren_DyadicLe, (tm_ren_enc_ap_local sigma _ _ Hsig_cl), ?tm_ren_DyadicSucc in H0; exact H0. }
              exact (ND_ImpE _ _ _ _ _ _
                       (ND_ImpE _ _ _ _ _ _
                          (ND_WeakHyp _ _ G3 [] D6 _ HD6 (fun _ H => match H with end)
                             (ND_ImpI _ _ G3 [] _ _ (wf_fm_LexLt _ _ _ _ Hsig_cl Hx' Hx3)
                                (ND_ImpI _ _ G3 _ _ _ (wf_fm_DyadicLe _ _ _ (has_type_enc_ap _ _ _ Hsig_cl Hx3) (has_type_DyadicSucc _ _ Hc3)) Hcl)))
                          (ND_Hyp _ _ G3 D6 _ Hctx3 HD6 (or_introl eq_refl)))
                       Hle_sc). }
            assert (HTheta_sh : muPi2_DyadicInd_nd (S i) G3 D6 (fm_shift (fm_shift Theta)))
              by (apply ND_Hyp; [exact Hctx3 | exact HD6 | right; right; right; right; right; left; reflexivity]).
            assert (HTheta_sh_eq :
              fm_shift (fm_shift Theta) =
              FmBForallPrec sigma (tm_shift (tm_shift (tm_shift t)))
                (FmImp (FmDyadicLe (enc_ap sigma (TmVar 0)) (TmVar 3))
                       (FmNot (fm_ren (up_ren (fun j => S (S (S j)))) phi)))).
            { unfold Theta, fm_shift; rewrite !fm_ren_BForallPrec; cbn [fm_ren];
                rewrite !fm_ren_DyadicLe, !fm_ren_Not_local, !(tm_ren_enc_ap_local sigma _ _ Hsig_cl); cbn [tm_ren up_ren];
                do 3 f_equal; rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity. }
            rewrite HTheta_sh_eq in HTheta_sh.
            pose proof (cl_bforall_prec_elim_local _ (muPi2_DyadicInd_axiom_wf (S i)) G3 D6 sigma tau
                          (TmVar 0) (tm_shift (tm_shift (tm_shift t))) _
                          Hx' Ht3 HTheta_sh
                          (ND_Hyp Classical _ G3 D6 _ Hctx3 HD6 (or_intror (or_introl eq_refl)))) as Himp_x'.
            assert (Himp_x'_eq :
              fm_subst0 (TmVar 0)
                (FmImp (FmDyadicLe (enc_ap sigma (TmVar 0)) (TmVar 3))
                       (FmNot (fm_ren (up_ren (fun j => S (S (S j)))) phi))) =
              FmImp (FmDyadicLe (enc_ap sigma (TmVar 0)) (TmVar 2))
                    (FmNot (fm_subst (up_tm (scons (TmVar 0) TmVar))
                             (fm_ren (up_ren S) (fm_ren (up_ren (fun j => S (S j))) phi))))).
            { unfold fm_subst0; cbn [fm_subst];
                rewrite fm_subst_DyadicLe, ?fm_subst_Not_local, !(tm_subst_enc_ap_local sigma _ _ Hsig_cl);
                cbn [tm_subst scons]; do 2 f_equal;
                rewrite !fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity. }
            rewrite Himp_x'_eq in Himp_x'.
            exact (ND_ImpE _ _ _ _ _ _ Himp_x' Henc_x'_le_c). }
      assert (Hnot_Min_sh : muPi2_DyadicInd_nd (S i) G2 D5 (FmNot (fm_shift (fm_shift MinConc))))
        by (apply ND_Hyp; [exact Hctx2 | exact HD5 | right; right; right; right; right; right; left; reflexivity]).
      exact (ND_ImpE _ _ _ _ _ _ Hnot_Min_sh HMin_sh). }
    (* 3. Apply Ax_Pi2_DyadicInd_Ind to Theta up to W_code_bound t *)
    assert (Hall_Theta : muPi2_DyadicInd_nd (S i) G0 D2 (FmBForallDyadicLe (W_code_bound t) Theta)).
    { eapply ND_ImpE;
        [ apply ND_Ax; [exact HD2 | apply Ax_Pi2_DyadicInd_Ind; [exact HW | exact HwTheta | exact Hpi_Theta]]
        | apply ND_AndI; [exact HTheta_nil | exact HTheta_ind] ]. }
    pose proof (nd_bforall_dyadic_le_elim Classical _ (muPi2_DyadicInd_axiom_wf (S i)) (@Ax_Pi2_DyadicInd_Base (S i))
                  G0 D2 (W_code_bound t) (W_code_bound t) Theta HD2 HW HW Hall_Theta
                  (cl_from_muIPV_nd _ (muPi2_DyadicInd_axiom_wf (S i)) (@Ax_Pi2_DyadicInd_Base (S i)) G0 D2 _ HD2
                     (dyadic_le_refl_eq_nd G0 D2 (W_code_bound t) HD2 HW))) as HTheta_W.
    rewrite (HTheta_sub0 (W_code_bound t)) in HTheta_W.
    eapply (cl_bexists_prec_elim_local _ (muPi2_DyadicInd_axiom_wf (S i)) G0 D2 sigma tau t phi FmBot);
      [ exact Hsig_cl | exact Ht | apply WF_Bot; exact Hctx
      | apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
    set (G1 := sigma :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    assert (Hx : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hts : has_type G1 (tm_shift t) tau) by (apply has_type_weaken; [exact Hsig_cl | exact Ht]).
    set (D3 := FmPrec (TmVar 0) (tm_shift t) :: phi :: map fm_shift D2).
    assert (HD3 : Forall (wf_fm G1) D3)
      by (constructor; [eapply wf_fm_Prec; eauto | constructor; [exact Hwphi | apply Forall_map_fm_shift; auto]]).
    pose proof (nd_weaken_hyps Classical _ G1 (map fm_shift D2) _ (muPi2_DyadicInd_axiom_wf (S i))
                  (ND_Weak Classical _ G0 D2 sigma _ Hsig_cl HTheta_W) D3 HD3
                  (fun f Hf => or_intror (or_intror Hf))) as HTheta_W1.
    assert (HTheta_W1_eq :
      fm_shift (FmBForallPrec sigma t (FmImp (FmDyadicLe (enc_ap sigma (TmVar 0)) (tm_shift (W_code_bound t))) (FmNot phi))) =
      FmBForallPrec sigma (tm_shift t)
        (FmImp (FmDyadicLe (enc_ap sigma (TmVar 0)) (tm_shift (tm_shift (W_code_bound t)))) (FmNot (fm_ren (up_ren S) phi)))).
    { unfold fm_shift; rewrite fm_ren_BForallPrec; cbn [fm_ren];
        rewrite fm_ren_DyadicLe, ?fm_ren_Not_local, (tm_ren_enc_ap_local sigma _ _ Hsig_cl), up_ren_tm_shift; reflexivity. }
    rewrite HTheta_W1_eq in HTheta_W1.
    pose proof (cl_bforall_prec_elim_local _ (muPi2_DyadicInd_axiom_wf (S i)) G1 D3 sigma tau (TmVar 0) (tm_shift t) _
                  Hx Hts HTheta_W1 (ND_Hyp Classical _ G1 D3 _ Hctx1 HD3 (or_introl eq_refl))) as Himp_x.
    unfold fm_subst0 in Himp_x; cbn [fm_subst] in Himp_x;
      rewrite fm_subst_DyadicLe, ?fm_subst_Not_local, (tm_subst_enc_ap_local sigma _ _ Hsig_cl), tm_subst_scons_shift, fm_subst_0_up_ren_S in Himp_x;
      cbn [tm_subst scons] in Himp_x.
    assert (Henc_le_W : muPi2_DyadicInd_nd (S i) G1 D3 (FmDyadicLe (enc_ap sigma (TmVar 0)) (tm_shift (W_code_bound t)))).
    { unfold tm_shift at 1; rewrite tm_ren_W_code_bound; fold (tm_shift t).
      assert (HD_pr : Forall (wf_fm G1) [FmPrec (TmVar 0) (tm_shift t)])
        by (constructor; [eapply wf_fm_Prec; eauto | constructor]).
      pose proof (cl_from_muIPV_nd _ (muPi2_DyadicInd_axiom_wf (S i)) (@Ax_Pi2_DyadicInd_Base (S i)) G1 _ _ HD_pr
                    (enc_le_W_code_bound_nd sigma tau G1 _ (TmVar 0) (tm_shift t) Hsig_cl HD_pr Hx Hts
                       (ND_Hyp _ _ G1 _ _ Hctx1 HD_pr (or_introl eq_refl)))) as Hcl.
      exact (ND_ImpE _ _ _ _ _ _
               (ND_WeakHyp _ _ G1 [] D3 _ HD3 (fun _ H => match H with end)
                  (ND_ImpI _ _ G1 [] _ _ (wf_fm_Prec _ _ _ _ _ Hx Hts) Hcl))
               (ND_Hyp _ _ G1 D3 _ Hctx1 HD3 (or_introl eq_refl))). }
    exact (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Himp_x Henc_le_W)
             (ND_Hyp _ _ G1 D3 _ Hctx1 HD3 (or_intror (or_introl eq_refl)))).
Qed.

(** Edge 4: [\Sigma^\prec_{S i}\text{-}\mathrm{lex}\text{-}\mathsf{MIN}] (at sort [\sigma = \mathsf{W}_2]) proves [\Pi^\prec_{S i}\text{-}\mathsf{IND}_{\mathsf{W}_2}] *)
Lemma muPi2_DyadicInd_to_LexMIN : forall i G chi,
  muPi2_DyadicInd_prv (S i) G chi ->
  muTi2_LexMIN_prv (S i) G chi.
Proof.
  intros i; apply cl_hilbert_transfer.
  intros G psi0 [G0 phi Hb | G0 w psi Hw Hwpsi Hpi].
  - apply H_Ax, Ax_LexMIN_Base; exact Hb.
  - apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muTi2_LexMIN_axiom (S i)) (muTi2_LexMIN_axiom_wf (S i)) G0 _)).
    pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    set (Prem := FmAnd (fm_subst0 (TmNil TyTwo) psi)
                   (FmBForallDyadicLe w
                     (FmImp psi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi)))).
    assert (HwDI : wf_fm G0 (DyadicInd_fm psi w)) by (apply wf_fm_DyadicInd_fm; auto).
    destruct (wf_fm_imp_inv _ _ _ HwDI) as [HwPrem HwConc].
    apply ND_ImpI; [exact HwPrem |].
    set (D1 := [Prem]); assert (HD1 : Forall (wf_fm G0) D1) by (constructor; [exact HwPrem | constructor]).
    apply (nd_bforall_dyadic_le_intro Classical _ G0 D1 w psi HD1 Hw).
    set (G1 := TyW2 :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hu0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hws : has_type G1 (tm_shift w) TyW2) by (apply has_type_weaken; [reflexivity | exact Hw]).
    set (D2 := FmDyadicLe (TmVar 0) (tm_shift w) :: FmPrec (TmVar 0) (tm_shift w) :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm G1) D2)
      by (constructor; [apply wf_fm_DyadicLe; auto | constructor; [eapply wf_fm_Prec; eauto | apply Forall_map_fm_shift; auto]]).
    apply (cl_by_contra_nd _ (muTi2_LexMIN_axiom_wf (S i)) G1 D2 psi HD2 Hwpsi).
    set (D3 := FmNot psi :: D2).
    assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply wf_fm_Not; exact Hwpsi | exact HD2]).
    (* Counterexample formula cexf(y) := y <=_W2 u0 /\ ~psi(y) in context TyW2 :: G1 *)
    set (psi1 := fm_ren (up_ren S) psi).
    assert (Hwpsi1 : wf_fm (TyW2 :: G1) psi1)
      by (apply (wf_fm_ren G1 (TyW2 :: G1) (up_ren S) psi Hwpsi (wf_ctx_cons TyW2 G1 eq_refl Hctx1));
          intros [|j] ty Hj; exact Hj).
    set (cexf := FmAnd (FmDyadicLe (TmVar 0) (TmVar 1)) (FmNot psi1)).
    assert (Hwcexf : wf_fm (TyW2 :: G1) cexf)
      by (apply WF_And; [apply wf_fm_DyadicLe; apply T_Var; [apply wf_ctx_cons; auto | reflexivity | apply wf_ctx_cons; auto | reflexivity] | apply wf_fm_Not; exact Hwpsi1]).
    assert (Hsig_cexf : is_SigmaPrec (S i) cexf)
      by (apply is_SigmaPrec_And_Delta0; [apply is_Delta0_DyadicLe | apply is_SigmaPrec_Not, (proj2 is_PH_ren); exact Hpi]).
    assert (Hlm_ax : muTi2_LexMIN_nd (S i) G1 D3 (LexMIN_fm TyW2 (TmVar 0) cexf))
      by (apply ND_Ax; [exact HD3 | eapply Ax_LexMIN_Min; [reflexivity | exact Hu0 | exact Hwcexf | exact Hsig_cexf]]).
    assert (Hex_cex : muTi2_LexMIN_nd (S i) G1 D3 (FmBExistsPrec TyW2 (TmVar 0) cexf)).
    { eapply (cl_bexists_prec_intro_local _ (muTi2_LexMIN_axiom_wf (S i)) G1 D3 TyW2 TyW2 (TmVar 0) (TmVar 0) cexf);
        [ exact Hu0 | exact Hu0 | exact Hwcexf
        | exact (cl_from_muIPV_nd _ (muTi2_LexMIN_axiom_wf (S i)) (@Ax_LexMIN_Base (S i)) G1 D3 _ HD3
                   (sub_refl_nd TyN1 G1 D3 (TmNorm (TmVar 0)) eq_refl HD3 (T_Norm _ _ _ Hu0)))
        | unfold cexf, psi1, fm_subst0; cbn [fm_subst]; rewrite fm_subst_DyadicLe, ?fm_subst_Not_local, fm_subst_0_up_ren_S;
          cbn [tm_subst scons];
          apply ND_AndI;
            [ exact (cl_from_muIPV_nd _ (muTi2_LexMIN_axiom_wf (S i)) (@Ax_LexMIN_Base (S i)) G1 D3 _ HD3
                       (dyadic_le_refl_eq_nd G1 D3 (TmVar 0) HD3 Hu0))
            | apply ND_Hyp; [exact Hctx1 | exact HD3 | left; reflexivity] ] ]. }
    pose proof (ND_ImpE _ _ _ _ _ _ Hlm_ax Hex_cex) as Hmin_cex.
    eapply (cl_bexists_prec_elim_local _ (muTi2_LexMIN_axiom_wf (S i)) G1 D3 TyW2 TyW2 (TmVar 0) _ FmBot);
      [ reflexivity | exact Hu0 | apply WF_Bot; exact Hctx1 | exact Hmin_cex |].
    set (G2 := TyW2 :: G1); assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx1]).
    assert (Hy0 : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hu0_2 : has_type G2 (TmVar 1) TyW2) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hw2 : has_type G2 (tm_shift (tm_shift w)) TyW2) by (apply has_type_weaken; [reflexivity | exact Hws]).
    assert (Hnil2 : has_type G2 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx2]).
    set (MinBody := FmAnd cexf
                      (FmBForallPrec TyW2 (TmVar 1)
                        (FmImp (FmLexLt TyW2 (TmVar 0) (TmVar 1))
                               (FmNot (fm_ren (up_ren S) cexf))))).
    assert (HwMinBody : wf_fm G2 MinBody).
    { apply WF_And; [exact Hwcexf |].
      eapply wf_fm_BForallPrec; [reflexivity | exact Hu0_2 |].
      apply WF_Imp;
        [ apply wf_fm_LexLt; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]
        | apply wf_fm_Not, (wf_fm_ren G2 (TyW2 :: G2) (up_ren S) cexf Hwcexf (wf_ctx_cons TyW2 G2 eq_refl Hctx2));
            intros [|j] ty Hj; exact Hj ]. }
    set (D4 := FmPrec (TmVar 0) (TmVar 1) :: MinBody :: map fm_shift D3).
    assert (HD4 : Forall (wf_fm G2) D4)
      by (constructor; [eapply wf_fm_Prec; eauto | constructor; [exact HwMinBody | apply Forall_map_fm_shift; auto]]).
    (* Case split classically on y0 = [] \/ y0 <> [] *)
    pose proof (ND_WeakHyp Classical _ G2 [] D4 _ HD4 (fun _ H => match H with end)
                  (cl_from_muIPV_nd _ (muTi2_LexMIN_axiom_wf (S i)) (@Ax_LexMIN_Base (S i)) G2 [] _ (Forall_nil _)
                     (thm_5_2_lem_Delta0_nd (FmEq TyW2 (TmVar 0) (TmNil TyTwo)) G2 []
                        (D0_Eq _ _ _) (WF_Eq _ _ _ _ Hy0 Hnil2) (Forall_nil _)))) as Hor_y0.
    eapply ND_OrE; [exact Hor_y0 | |].
    + (* Case y0 = []: ~psi1(y0) contradicts psi([]) in Prem! *)
      set (D5 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D4).
      assert (HD5 : Forall (wf_fm G2) D5) by (constructor; [apply WF_Eq; auto | exact HD4]).
      assert (Hnot_y0 : muTi2_LexMIN_nd (S i) G2 D5 (FmNot psi1))
        by (exact (ND_AndE2 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _
                     (ND_Hyp _ _ G2 D5 MinBody Hctx2 HD5 (or_intror (or_intror (or_introl eq_refl))))))).
      set (psi2 := fm_ren (up_ren S) psi1).
      assert (Hwpsi2 : wf_fm (TyW2 :: G2) psi2)
        by (apply (wf_fm_ren G2 (TyW2 :: G2) (up_ren S) psi1 Hwpsi1 (wf_ctx_cons TyW2 G2 eq_refl Hctx2));
            intros [|j] ty Hj; exact Hj).
      assert (Hsub_v0 : fm_subst0 (TmVar 0) (FmNot psi2) = FmNot psi1)
        by (unfold psi2, fm_subst0; rewrite ?fm_subst_Not_local, fm_subst_0_up_ren_S; reflexivity).
      assert (Hsub_nil : fm_subst0 (TmNil TyTwo) (FmNot psi2) = FmNot (fm_shift (fm_shift (fm_subst0 (TmNil TyTwo) psi)))).
      { unfold psi2, psi1, fm_subst0, fm_shift; rewrite ?fm_subst_Not_local, ?fm_ren_Not_local; f_equal;
          rewrite !fm_subst_ren, !fm_ren_subst; apply fm_subst_ext; intros [|j];
          [ simpl; rewrite ?tm_ren_Nil; reflexivity | reflexivity ]. }
      assert (Hnot_nil : muTi2_LexMIN_nd (S i) G2 D5 (FmNot (fm_shift (fm_shift (fm_subst0 (TmNil TyTwo) psi))))).
      { rewrite <- Hsub_nil.
        eapply ND_EqE;
          [ apply wf_fm_Not; exact Hwpsi2
          | apply ND_Hyp; [exact Hctx2 | exact HD5 | left; reflexivity]
          | rewrite Hsub_v0; exact Hnot_y0 ]. }
      assert (HPrem2 : muTi2_LexMIN_nd (S i) G2 D5 (fm_shift (fm_shift Prem)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD5 | right; right; right; right; right; right; left; reflexivity]).
      exact (ND_ImpE _ _ _ _ _ _ Hnot_nil (ND_AndE1 _ _ _ _ _ _ HPrem2)).
    + (* Case y0 <> []: y' := TmPredW2 y0 satisfies succ(y') = y0, y' <^lex y0! *)
      set (D5 := FmNot (FmEq TyW2 (TmVar 0) (TmNil TyTwo)) :: D4).
      assert (HD5 : Forall (wf_fm G2) D5) by (constructor; [apply wf_fm_Not, WF_Eq; auto | exact HD4]).
      set (y' := TmPredW2 (TmVar 0)).
      assert (Hy' : has_type G2 y' TyW2) by (apply has_type_PredW2; exact Hy0).
      assert (Hy0_neq : muTi2_LexMIN_nd (S i) G2 D5 (FmNot (FmEq TyW2 (TmVar 0) (TmNil TyTwo))))
        by (apply ND_Hyp; [exact Hctx2 | exact HD5 | left; reflexivity]).
      assert (Hy0_le_u0 : muTi2_LexMIN_nd (S i) G2 D5 (FmDyadicLe (TmVar 0) (TmVar 1)))
        by (exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _
                     (ND_Hyp _ _ G2 D5 MinBody Hctx2 HD5 (or_intror (or_intror (or_introl eq_refl))))))).
      assert (Hnot_y0 : muTi2_LexMIN_nd (S i) G2 D5 (FmNot psi1))
        by (exact (ND_AndE2 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _
                     (ND_Hyp _ _ G2 D5 MinBody Hctx2 HD5 (or_intror (or_intror (or_introl eq_refl))))))).
      assert (Hu0_le_w : muTi2_LexMIN_nd (S i) G2 D5 (FmDyadicLe (TmVar 1) (tm_shift (tm_shift w)))).
      { assert (H0 : muTi2_LexMIN_nd (S i) G2 D5 (fm_shift (FmDyadicLe (TmVar 0) (tm_shift w))))
          by (apply ND_Hyp; [exact Hctx2 | exact HD5 | right; right; right; right; left; reflexivity]).
        unfold fm_shift in H0; rewrite fm_ren_DyadicLe in H0; exact H0. }
      (* Lift muIPV facts from [y0 <> []; y0 <= u0; u0 <= w]:
         (1) succ(y') = y0
         (2) y' <=_W2 u0 /\ y' <=_W2 w /\ y' \preceq u0 /\ y' <^lex_W2 y0 *)
      set (D_ipv := [FmDyadicLe (TmVar 1) (tm_shift (tm_shift w));
                     FmDyadicLe (TmVar 0) (TmVar 1);
                     FmNot (FmEq TyW2 (TmVar 0) (TmNil TyTwo))]).
      assert (HD_ipv : Forall (wf_fm G2) D_ipv)
        by (constructor; [apply wf_fm_DyadicLe; auto | constructor; [apply wf_fm_DyadicLe; auto | constructor; [apply wf_fm_Not, WF_Eq; auto | constructor]]]).
      assert (Hbundle_ipv : muIPV_nd G2 D_ipv
        (FmAnd (FmEq TyW2 (TmDyadicSucc y') (TmVar 0))
          (FmAnd (FmDyadicLe y' (TmVar 1))
            (FmAnd (FmDyadicLe y' (tm_shift (tm_shift w)))
              (FmAnd (FmPrec y' (TmVar 1))
                     (FmLexLt TyW2 y' (TmVar 0))))))).
      { pose proof (succ_pred_W2_nd G2 D_ipv (TmVar 0) HD_ipv Hy0
                      (ND_Hyp _ _ G2 D_ipv _ Hctx2 HD_ipv (or_intror (or_intror (or_introl eq_refl))))) as Hsp.
        pose proof (nd_iff_l _ _ _ _ _ _
                      (ipv_dyadic_le_cong_iff_nd G2 D_ipv y' y' (TmDyadicSucc y') (TmVar 0) HD_ipv
                         Hy' Hy' (has_type_DyadicSucc _ _ Hy') Hy0
                         (ND_EqI _ _ G2 D_ipv TyW2 y' HD_ipv Hy') Hsp)
                      (dyadic_le_self_succ_nd G2 D_ipv y' HD_ipv Hy')) as Hy'_le_y0.
        assert (Hy'_neq_y0 : muIPV_nd G2 D_ipv (FmNot (FmEq TyW2 y' (TmVar 0)))).
        { apply ND_ImpI; [apply WF_Eq; auto |].
          set (De := FmEq TyW2 y' (TmVar 0) :: D_ipv).
          assert (HDe : Forall (wf_fm G2) De) by (constructor; [apply WF_Eq; auto | exact HD_ipv]).
          exact (ND_ImpE _ _ _ _ _ _ (dyadic_neq_self_succ_nd G2 De y' HDe Hy')
                   (ipv_eq_trans _ _ _ _ _ _
                      (ND_Hyp _ _ G2 De _ Hctx2 HDe (or_introl eq_refl))
                      (ipv_eq_sym _ _ _ _ _
                         (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq G2 TyW2 y' (TmVar 0) Hy' Hy0) Hsp)))). }
        pose proof (nd_iff_r _ _ _ _ _ _ (lex_lt_W2_iff_dyadic_lt_nd G2 D_ipv y' (TmVar 0) HD_ipv Hy' Hy0)
                      (ND_AndI _ _ _ _ _ _ Hy'_le_y0 Hy'_neq_y0)) as Hy'_lex_lt.
        pose proof (dyadic_le_trans_nd G2 D_ipv y' (TmVar 0) (TmVar 1) HD_ipv Hy' Hy0 Hu0_2
                      Hy'_le_y0 (ND_Hyp _ _ G2 D_ipv _ Hctx2 HD_ipv (or_intror (or_introl eq_refl)))) as Hy'_le_u0.
        pose proof (dyadic_le_trans_nd G2 D_ipv y' (TmVar 1) (tm_shift (tm_shift w)) HD_ipv Hy' Hu0_2 Hw2
                      Hy'_le_u0 (ND_Hyp _ _ G2 D_ipv _ Hctx2 HD_ipv (or_introl eq_refl))) as Hy'_le_w.
        pose proof (dyadic_le_norm_mono_nd G2 D_ipv y' (TmVar 1) HD_ipv Hy' Hu0_2 Hy'_le_u0) as Hy'_prec_u0.
        exact (ND_AndI _ _ _ _ _ _ Hsp
                 (ND_AndI _ _ _ _ _ _ Hy'_le_u0
                    (ND_AndI _ _ _ _ _ _ Hy'_le_w
                       (ND_AndI _ _ _ _ _ _ Hy'_prec_u0 Hy'_lex_lt)))). }
      assert (Hbundle : muTi2_LexMIN_nd (S i) G2 D5
        (FmAnd (FmEq TyW2 (TmDyadicSucc y') (TmVar 0))
          (FmAnd (FmDyadicLe y' (TmVar 1))
            (FmAnd (FmDyadicLe y' (tm_shift (tm_shift w)))
              (FmAnd (FmPrec y' (TmVar 1))
                     (FmLexLt TyW2 y' (TmVar 0))))))).
      { pose proof (cl_from_muIPV_nd _ (muTi2_LexMIN_axiom_wf (S i)) (@Ax_LexMIN_Base (S i)) G2 D_ipv _ HD_ipv Hbundle_ipv) as Hcl.
        exact (ND_ImpE _ _ _ _ _ _
                 (ND_ImpE _ _ _ _ _ _
                    (ND_ImpE _ _ _ _ _ _
                       (ND_WeakHyp _ _ G2 [] D5 _ HD5 (fun _ H => match H with end)
                          (ND_ImpI _ _ G2 [] _ _ (wf_fm_Not _ _ (WF_Eq _ _ _ _ Hy0 Hnil2))
                             (ND_ImpI _ _ G2 _ _ _ (wf_fm_DyadicLe _ _ _ Hy0 Hu0_2)
                                (ND_ImpI _ _ G2 _ _ _ (wf_fm_DyadicLe _ _ _ Hu0_2 Hw2) Hcl))))
                       Hy0_neq)
                    Hy0_le_u0)
                 Hu0_le_w). }
      pose proof (ND_AndE1 _ _ _ _ _ _ Hbundle) as Hsp.
      pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hbundle)) as Hy'_le_u0.
      pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hbundle))) as Hy'_le_w.
      pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hbundle)))) as Hy'_prec_u0.
      pose proof (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hbundle)))) as Hy'_lex_lt.
      (* Instantiate minimality of y0 at y' \preceq u0 *)
      assert (Hmin_all : muTi2_LexMIN_nd (S i) G2 D5
        (FmBForallPrec TyW2 (TmVar 1)
          (FmImp (FmLexLt TyW2 (TmVar 0) (TmVar 1))
                 (FmNot (fm_ren (up_ren S) cexf)))))
        by (exact (ND_AndE2 _ _ _ _ _ _
                     (ND_Hyp _ _ G2 D5 MinBody Hctx2 HD5 (or_intror (or_intror (or_introl eq_refl)))))).
      pose proof (cl_bforall_prec_elim_local _ (muTi2_LexMIN_axiom_wf (S i)) G2 D5 TyW2 TyW2
                    y' (TmVar 1) _ Hy' Hu0_2 Hmin_all Hy'_prec_u0) as Himp_y'.
      set (psi2 := fm_ren (up_ren S) psi1).
      assert (Hwpsi2 : wf_fm (TyW2 :: G2) psi2)
        by (apply (wf_fm_ren G2 (TyW2 :: G2) (up_ren S) psi1 Hwpsi1 (wf_ctx_cons TyW2 G2 eq_refl Hctx2));
            intros [|j] ty Hj; exact Hj).
      assert (Himp_y'_eq :
        fm_subst0 y'
          (FmImp (FmLexLt TyW2 (TmVar 0) (TmVar 1))
                 (FmNot (fm_ren (up_ren S) cexf))) =
        FmImp (FmLexLt TyW2 y' (TmVar 0))
              (FmNot (FmAnd (FmDyadicLe y' (TmVar 1)) (FmNot (fm_subst0 y' psi2))))).
      { unfold cexf, psi2, fm_subst0; cbn [fm_ren]; rewrite fm_ren_DyadicLe, ?fm_ren_Not_local;
          cbn [fm_subst]; rewrite ?fm_subst_Not_local; cbn [fm_subst];
          rewrite (fm_subst_LexLt TyW2 _ _ _ eq_refl), fm_subst_DyadicLe, ?fm_subst_Not_local;
          cbn [tm_ren tm_subst up_ren scons]; reflexivity. }
      rewrite Himp_y'_eq in Himp_y'.
      pose proof (ND_ImpE _ _ _ _ _ _ Himp_y' Hy'_lex_lt) as Hnot_cex_y'.
      assert (Hwpsi_y' : wf_fm G2 (fm_subst0 y' psi2)) by (eapply wf_fm_subst0; [exact Hwpsi2 | exact Hy']).
      assert (Hpsi_y' : muTi2_LexMIN_nd (S i) G2 D5 (fm_subst0 y' psi2)).
      { apply (cl_by_contra_nd _ (muTi2_LexMIN_axiom_wf (S i)) G2 D5 _ HD5 Hwpsi_y').
        set (D6 := FmNot (fm_subst0 y' psi2) :: D5).
        assert (HD6 : Forall (wf_fm G2) D6) by (constructor; [apply wf_fm_Not; exact Hwpsi_y' | exact HD5]).
        eapply ND_ImpE;
          [ apply (nd_weaken1 _ _ (muTi2_LexMIN_axiom_wf (S i))); [apply wf_fm_Not; exact Hwpsi_y' | exact Hnot_cex_y']
          | apply ND_AndI;
              [ apply (nd_weaken1 _ _ (muTi2_LexMIN_axiom_wf (S i))); [apply wf_fm_Not; exact Hwpsi_y' | exact Hy'_le_u0]
              | apply ND_Hyp; [exact Hctx2 | exact HD6 | left; reflexivity] ] ]. }
      (* Step from psi(y') to psi(succ y') = psi(y0), contradicting ~psi(y0)! *)
      assert (HPrem2 : muTi2_LexMIN_nd (S i) G2 D5 (fm_shift (fm_shift Prem)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD5 | right; right; right; right; right; right; left; reflexivity]).
      assert (Hstep2 : muTi2_LexMIN_nd (S i) G2 D5
        (FmBForallDyadicLe (tm_shift (tm_shift w))
          (fm_ren (up_ren S) (fm_ren (up_ren S)
            (FmImp psi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi)))))).
      { replace (FmBForallDyadicLe (tm_shift (tm_shift w))
          (fm_ren (up_ren S) (fm_ren (up_ren S)
            (FmImp psi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi)))))
          with (fm_ren S (fm_ren S
            (FmBForallDyadicLe w
              (FmImp psi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi)))))
          by (rewrite !fm_ren_BForallDyadicLe; reflexivity).
        exact (ND_AndE2 _ _ _ _ _ _ HPrem2). }
      pose proof (nd_bforall_dyadic_le_elim Classical _ (muTi2_LexMIN_axiom_wf (S i)) (@Ax_LexMIN_Base (S i))
                    G2 D5 y' (tm_shift (tm_shift w)) _ HD5 Hy' Hw2 Hstep2 Hy'_le_w) as Hstep_y'.
      assert (Hstep_y'_eq :
        fm_subst0 y'
          (fm_ren (up_ren S) (fm_ren (up_ren S)
            (FmImp psi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi)))) =
        FmImp (fm_subst0 y' psi2) (fm_subst0 (TmDyadicSucc y') psi2)).
      { unfold psi2, psi1, fm_subst0; cbn [fm_ren fm_subst]; f_equal.
        rewrite !fm_ren_subst, !fm_subst_comp, !fm_subst_ren;
          apply fm_subst_ext; intros [|j];
          [ simpl; rewrite ?tm_ren_DyadicSucc, ?tm_subst_DyadicSucc; reflexivity | reflexivity ]. }
      rewrite Hstep_y'_eq in Hstep_y'.
      pose proof (ND_ImpE _ _ _ _ _ _ Hstep_y' Hpsi_y') as Hpsi_sy'.
      pose proof (ND_EqE Classical _ G2 D5 TyW2 (TmDyadicSucc y') (TmVar 0) psi2 Hwpsi2 Hsp Hpsi_sy') as Hpsi_y0.
      assert (Hy0_eq_psi1 : fm_subst0 (TmVar 0) psi2 = psi1)
        by (unfold psi2, fm_subst0; exact (fm_subst0_Var0_up_ren_S psi1)).
      rewrite Hy0_eq_psi1 in Hpsi_y0.
      exact (ND_ImpE _ _ _ _ _ _ Hnot_y0 Hpsi_y0).
Qed.

(** ** Master Statement of Theorem 7.8(b) ([\mathsf{thm:mu-ti2-props}(b)]):
       For every [i >= 1] ([i = S i']), [\Sigma^\prec_i\text{-}\mathsf{IND}_{\mathsf{W}_2}],
       [\hat{\Sigma}^\prec_i\text{-}\mathsf{IND}_{\mathsf{W}_2}],
       [\Pi^\prec_i\text{-}\mathsf{IND}_{\mathsf{W}_2}], and
       multi-sorted [\Sigma^\prec_i\text{-}\mathrm{lex}\text{-}\mathsf{MIN}] all axiomatize [\mu T^i_2]! *)
Theorem thm_7_8_b_muTi2_equivalences : forall i G chi,
  (muTi2_prv (S i) G chi <-> muHatTi2_prv (S i) G chi) /\
  (muTi2_prv (S i) G chi <-> muPi2_DyadicInd_prv (S i) G chi) /\
  (muTi2_prv (S i) G chi <-> muTi2_LexMIN_prv (S i) G chi).
Proof.
  intros i G chi.
  split; [symmetry; apply muHatTi2_iff_muTi2 |].
  split.
  - split; [apply muTi2_to_Pi2_DyadicInd | apply muPi2_DyadicInd_to_muTi2].
  - split.
    + intro H; exact (muPi2_DyadicInd_to_LexMIN i G chi (muTi2_to_Pi2_DyadicInd i G chi H)).
    + intro H; exact (muPi2_DyadicInd_to_muTi2 i G chi (muTi2_LexMIN_to_Pi2_DyadicInd i G chi H)).
Qed.
