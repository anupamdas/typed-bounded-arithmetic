(** * BHTi2Bisection (Section 7.3):
      Constant-Norm Dyadic Bisection (Theorem 7.8(a)), Tally-to-Dyadic Bridge,
      Strict Prenex Equivalence [\mu\hat{T}^i_2 = \mu T^i_2], and [\mu S^i_2 \subseteq \mu T^i_2]. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Export BHTi2.

Local Hint Constructors Forall : core.

(* ========================================================================= *)
(** ** Part 3B.1: [\mathsf{TmBitPad}] ([\mathsf{TmZerosW2}], [\mathsf{TmOnesW2}])
       and Constant-Norm Binary Search Bisection (Theorem 7.8(a)) *)
(* ========================================================================= *)

Lemma app_nil_r_nd : forall G Delta tau u,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u (TyList tau) ->
  muIPV_nd G Delta (FmEq (TyList tau) (TmApp tau u (TmNil tau)) u).
Proof.
  intros G Delta tau u Htau HDel Hu.
  pose proof (ipv_inst1 G Delta (TyList tau) u _ HDel Hu (app_nil_r_prv tau Htau)) as H.
  cbn [fm_subst] in H; rewrite tm_subst_App, ?tm_subst_Nil in H; cbn [tm_subst scons] in H; exact H.
Qed.

Lemma ipv_app_cong_nd : forall G Delta tau u1 u2 v1 v2,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u1 (TyList tau) ->
  has_type G u2 (TyList tau) ->
  has_type G v1 (TyList tau) ->
  has_type G v2 (TyList tau) ->
  muIPV_nd G Delta (FmEq (TyList tau) u1 u2) ->
  muIPV_nd G Delta (FmEq (TyList tau) v1 v2) ->
  muIPV_nd G Delta (FmEq (TyList tau) (TmApp tau u1 v1) (TmApp tau u2 v2)).
Proof.
  intros G Delta tau u1 u2 v1 v2 Htau HDel Hu1 Hu2 Hv1 Hv2 Eu Ev.
  pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hf1 : has_type (TyList tau :: G) (TmApp tau (TmVar 0) (tm_shift v1)) (TyList tau))
    by (apply has_type_App; [exact Htau | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
  assert (Hf2 : has_type (TyList tau :: G) (TmApp tau (tm_shift u2) (TmVar 0)) (TyList tau))
    by (apply has_type_App; [exact Htau | apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 Eu) as C1;
    unfold tm_subst0 in C1; rewrite !tm_subst_App, !tm_subst_scons_shift in C1; cbn [tm_subst scons] in C1.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Ev) as C2;
    unfold tm_subst0 in C2; rewrite !tm_subst_App, !tm_subst_scons_shift in C2; cbn [tm_subst scons] in C2.
  eapply ipv_eq_trans; [exact C1 | exact C2].
Qed.

Definition bit_tm (bit : bool) : tm := if bit then TmTrue else TmFalse.

Lemma has_type_bit_tm : forall bit G,
  wf_ctx G = true -> has_type G (bit_tm bit) TyTwo.
Proof.
  intros [|] G Hctx; simpl; [apply has_type_True | apply has_type_False]; exact Hctx.
Qed.

Lemma tm_ren_bit_tm : forall bit xi, tm_ren xi (bit_tm bit) = bit_tm bit.
Proof. intros [|] xi; reflexivity. Qed.

Lemma tm_subst_bit_tm : forall bit sub, tm_subst sub (bit_tm bit) = bit_tm bit.
Proof. intros [|] sub; reflexivity. Qed.

Lemma bit_tm_or : forall bit, bit_tm bit = TmFalse \/ bit_tm bit = TmTrue.
Proof. intros [|]; simpl; [right | left]; reflexivity. Qed.

Definition bit_pad_step (bit : bool) : tm :=
  TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo (bit_tm bit) (TmSnd (TmVar 0))).

Definition TmBitPad (bit : bool) (v : tm) : tm :=
  TmIter (FList TyTwo) TyW2 v (bit_pad_step bit) (TmNorm v).

Definition TmZerosW2 (v : tm) : tm := TmBitPad false v.
Definition TmOnesW2  (v : tm) : tm := TmBitPad true v.

Lemma has_type_bit_pad_step : forall bit G,
  wf_ctx G = true ->
  has_type (ty_subst0 TyW2 (FList TyTwo) :: G) (bit_pad_step bit) TyW2.
Proof.
  intros bit G Hctx; rewrite ty_subst0_FList; unfold bit_pad_step.
  assert (Hc0 : wf_ctx (TySum TyOne (TyProd TyTwo TyW2) :: G) = true) by (apply wf_ctx_cons; auto).
  eapply T_Case; [apply T_Var; [exact Hc0 | reflexivity] | |].
  - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto].
  - apply has_type_Cons;
      [ apply has_type_bit_tm; apply wf_ctx_cons; auto
      | eapply T_Snd; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] ].
Qed.

Lemma has_type_BitPad : forall bit G v,
  has_type G v TyW2 ->
  has_type G (TmBitPad bit v) TyW2.
Proof.
  intros bit G v Hv; pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  unfold TmBitPad; eapply T_Iter with (tau := TyN1);
    [ reflexivity | exact Hv | apply has_type_bit_pad_step; exact Hctx | apply (T_Norm _ _ TyW2); exact Hv ].
Qed.

Lemma has_type_ZerosW2 : forall G v, has_type G v TyW2 -> has_type G (TmZerosW2 v) TyW2.
Proof. exact (has_type_BitPad false). Qed.

Lemma has_type_OnesW2 : forall G v, has_type G v TyW2 -> has_type G (TmOnesW2 v) TyW2.
Proof. exact (has_type_BitPad true). Qed.

Lemma tm_ren_bit_pad_step : forall bit xi,
  tm_ren (up_ren xi) (bit_pad_step bit) = bit_pad_step bit.
Proof.
  intros bit xi; unfold bit_pad_step; cbn [tm_ren];
    rewrite ?tm_ren_Nil, ?tm_ren_Cons, ?tm_ren_bit_tm; reflexivity.
Qed.

Lemma tm_subst_bit_pad_step : forall bit sub,
  tm_subst (up_tm sub) (bit_pad_step bit) = bit_pad_step bit.
Proof.
  intros bit sub; unfold bit_pad_step; cbn [tm_subst];
    rewrite ?tm_subst_Nil, ?tm_subst_Cons, ?tm_subst_bit_tm; reflexivity.
Qed.

Lemma tm_ren_BitPad : forall bit xi v,
  tm_ren xi (TmBitPad bit v) = TmBitPad bit (tm_ren xi v).
Proof.
  intros bit xi v; unfold TmBitPad; cbn [tm_ren]; rewrite tm_ren_bit_pad_step; reflexivity.
Qed.

Lemma tm_subst_BitPad : forall bit sub v,
  tm_subst sub (TmBitPad bit v) = TmBitPad bit (tm_subst sub v).
Proof.
  intros bit sub v; unfold TmBitPad; cbn [tm_subst]; rewrite tm_subst_bit_pad_step; reflexivity.
Qed.

Lemma tm_ren_ZerosW2 : forall xi v, tm_ren xi (TmZerosW2 v) = TmZerosW2 (tm_ren xi v).
Proof. exact (tm_ren_BitPad false). Qed.

Lemma tm_subst_ZerosW2 : forall sub v, tm_subst sub (TmZerosW2 v) = TmZerosW2 (tm_subst sub v).
Proof. exact (tm_subst_BitPad false). Qed.

Lemma tm_ren_OnesW2 : forall xi v, tm_ren xi (TmOnesW2 v) = TmOnesW2 (tm_ren xi v).
Proof. exact (tm_ren_BitPad true). Qed.

Lemma tm_subst_OnesW2 : forall sub v, tm_subst sub (TmOnesW2 v) = TmOnesW2 (tm_subst sub v).
Proof. exact (tm_subst_BitPad true). Qed.

(** Unconditional [\beta]-equations for [\mathsf{TmBitPad}] via [IterMonotoneBound] with [B := \mathsf{TmNorm}(\mathsf{TmVar}\;0)]. *)
Lemma bit_pad_step_bound_nd : forall bit G Delta v g,
  Forall (wf_fm G) Delta ->
  has_type G v (unfold_mu (FList TyTwo)) ->
  has_type (TyW2 :: G) g TyW2 ->
  muIPV_nd (TyW2 :: G)
    (FmSub TyW2 (unfold_mu (FList TyTwo)) (TmVar 0) (tm_shift v) :: map fm_shift Delta)
    (FmSub TyN1 TyN1 (TmNorm g) (tm_subst0 (TmVar 0) (TmNorm (TmVar 0)))) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (tm_subst0 (TmMap (FList TyTwo) v [g]) (bit_pad_step bit)))
      (tm_subst0 (TmIn (FList TyTwo) v) (TmNorm (TmVar 0)))).
Proof.
  intros bit G Delta v g HDel Hv Hg Hbr.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  unfold tm_subst0 in Hbr |- * at 2; cbn [tm_subst scons] in Hbr |- *.
  rewrite unfold_mu_FList in Hv.
  set (sU := TySum TyOne (TyProd TyTwo TyW2)).
  assert (Hbrs : has_type_branches G [TyW2] [TyW2] [g]) by (apply TB_Cons; [exact Hg | apply TB_Nil]).
  assert (Hm : has_type G (TmMap (FList TyTwo) v [g]) sU).
  { change sU with (ty_inst [TyW2] (FList TyTwo)).
    apply (T_Map G (FList TyTwo) [TyW2] [TyW2] v [g] Hctx eq_refl eq_refl eq_refl eq_refl);
      [change (ty_inst [TyW2] (FList TyTwo)) with sU; exact Hv | exact Hbrs]. }
  assert (Hcand_t : has_type G (tm_subst0 (TmMap (FList TyTwo) v [g]) (bit_pad_step bit)) TyW2)
    by (eapply has_type_subst0_tm; [pose proof (has_type_bit_pad_step bit G Hctx) as Hbs0; rewrite ty_subst0_FList in Hbs0; exact Hbs0 | exact Hm]).
  set (Goal := FmSub TyN1 TyN1
                 (TmNorm (tm_subst0 (TmMap (FList TyTwo) v [g]) (bit_pad_step bit)))
                 (TmNorm (TmIn (FList TyTwo) v))).
  assert (HwGoal : wf_fm G Goal)
    by (apply WF_Sub; [apply (T_Norm _ _ TyW2); exact Hcand_t | apply (T_Norm _ _ TyW2); apply T_In; [reflexivity | rewrite unfold_mu_FList; exact Hv]]).
  assert (Hexh : muIPV_nd G Delta
    (FmOr (FmBExistsSub TyOne sU v (FmEq sU (tm_shift v) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))))
          (FmBExistsSub (TyProd TyTwo TyW2) sU v (FmEq sU (tm_shift v) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G TyOne (TyProd TyTwo TyW2) v Hv)]).
  eapply ND_OrE; [exact Hexh | |].
  - (* v = inl u0 => Nil *)
    set (ExL := FmBExistsSub TyOne sU v (FmEq sU (tm_shift v) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)))).
    assert (HwExL : wf_fm G ExL)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hv | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExL :: Delta) TyOne sU v _ Goal HwGoal Hv
              (ND_Hyp _ _ G (ExL :: Delta) _ Hctx (Forall_cons _ HwExL HDel) (or_introl eq_refl))).
    set (G1 := TyOne :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    set (D1 := FmSub TyOne sU (TmVar 0) (tm_shift v)
               :: FmEq sU (tm_shift v) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))
               :: map fm_shift (ExL :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [exact Hc1 | reflexivity]).
    assert (Hv1 : has_type G1 (tm_shift v) sU) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hv1 | apply T_Inl; auto] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    assert (Hu_unit : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D1_One Intuitionistic G1 (TmVar 0) Hu0)]).
    assert (Hf_inl : has_type (TyOne :: G1) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)) sU)
      by (apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_inl Hu_unit) as Hinl_u; unfold tm_subst0 in Hinl_u; simpl in Hinl_u.
    assert (Hv_eq : muIPV_nd G1 D1 (FmEq sU (tm_shift v) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)))
      by (eapply ipv_eq_trans; [apply ND_Hyp; [exact Hc1 | exact HD1 | right; left; reflexivity] | exact Hinl_u]).
    set (g1 := tm_ren (up_ren S) g).
    assert (Hg1 : has_type (TyW2 :: G1) g1 TyW2)
      by (apply (has_type_ren (TyW2 :: G) (TyW2 :: G1) (up_ren S) g TyW2 Hg); [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]).
    assert (Hbrs1 : has_type_branches G1 [TyW2] [TyW2] [g1]) by (apply TB_Cons; [exact Hg1 | apply TB_Nil]).
    unfold Goal, fm_shift; cbn [fm_ren tm_ren];
      rewrite (closed1_subst0_ren _ _ (bit_pad_step bit) _ S (has_type_bit_pad_step bit [] eq_refl));
      cbn [tm_ren map]; fold g1.
    assert (Hf_m : has_type (sU :: G1) (TmMap (FList TyTwo) (TmVar 0) [tm_ren (up_ren S) g1]) sU).
    { change sU with (ty_inst [TyW2] (FList TyTwo)) at 2.
      apply (T_Map (sU :: G1) (FList TyTwo) [TyW2] [TyW2] (TmVar 0) _ (wf_ctx_cons sU G1 eq_refl Hc1)
               eq_refl eq_refl eq_refl eq_refl (T_Var (sU :: G1) 0 sU (wf_ctx_cons sU G1 eq_refl Hc1) eq_refl)
               (has_type_branches_weaken G1 sU [TyW2] [TyW2] [g1] Hc1 eq_refl eq_refl Hbrs1)). }
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_m Hv_eq) as Hm1.
    unfold tm_subst0 in Hm1; cbn [tm_subst scons map] in Hm1.
    replace (tm_subst (up_tm (scons (tm_shift v) TmVar)) (tm_ren (up_ren S) g1)) with g1 in Hm1
      by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
    replace (tm_subst (up_tm (scons (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) TmVar)) (tm_ren (up_ren S) g1)) with g1 in Hm1
      by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
    assert (Hd5L : muIPV_nd G1 D1
      (FmEq sU (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [g1])
               (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne TmUnit [g1]))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumL Intuitionistic G1 TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [g1] TmUnit Hc1 eq_refl eq_refl eq_refl eq_refl eq_refl Hbrs1 (T_Unit G1 Hc1))]).
    assert (Hd5O : muIPV_nd G1 D1 (FmEq TyOne (TmMap TyOne TmUnit [g1]) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D5_One Intuitionistic G1 [TyW2] [TyW2] [g1] Hc1 eq_refl eq_refl eq_refl Hbrs1)]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_inl Hd5O) as Hd5O_c; unfold tm_subst0 in Hd5O_c; simpl in Hd5O_c.
    assert (Hmap_eq : muIPV_nd G1 D1 (FmEq sU (TmMap (FList TyTwo) (tm_shift v) [g1]) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)))
      by (eapply ipv_eq_trans; [exact Hm1 | eapply ipv_eq_trans; [exact Hd5L | exact Hd5O_c]]).
    assert (Hst1 : has_type (sU :: G1) (bit_pad_step bit) TyW2)
      by (unfold sU; rewrite <- ty_subst0_FList; apply has_type_bit_pad_step; exact Hc1).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hst1 Hmap_eq) as Hst_c.
    assert (HbL : muIPV_nd G1 D1
      (FmEq TyW2 (tm_subst0 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) (bit_pad_step bit)) (TmNil TyTwo))).
    { unfold bit_pad_step, tm_subst0 at 1; cbn [tm_subst scons]; rewrite ?tm_subst_Nil, ?tm_subst_Cons, ?tm_subst_bit_tm.
      pose proof (Ax_D3_BetaL Intuitionistic G1 TyOne (TyProd TyTwo TyW2) TyW2 TmUnit
                    (TmNil TyTwo) (TmCons TyTwo (bit_tm bit) (TmSnd (TmVar 0)))
                    eq_refl (T_Unit G1 Hc1)
                    (has_type_Nil (TyOne :: G1) TyTwo eq_refl (wf_ctx_cons TyOne G1 eq_refl Hc1))
                    (has_type_Cons (TyProd TyTwo TyW2 :: G1) TyTwo (bit_tm bit) (TmSnd (TmVar 0))
                       (has_type_bit_tm bit _ (wf_ctx_cons (TyProd TyTwo TyW2) G1 eq_refl Hc1))
                       (T_Snd _ _ _ _ (T_Var (TyProd TyTwo TyW2 :: G1) 0 _ (wf_ctx_cons (TyProd TyTwo TyW2) G1 eq_refl Hc1) eq_refl)))) as Hax.
      unfold tm_subst0 in Hax; rewrite ?tm_subst_Nil in Hax; apply ND_Ax; [exact HD1 | exact Hax]. }
    assert (Hlhs_eq : muIPV_nd G1 D1
      (FmEq TyW2 (tm_subst0 (TmMap (FList TyTwo) (tm_shift v) [g1]) (bit_pad_step bit)) (TmNil TyTwo)))
      by (eapply ipv_eq_trans; [exact Hst_c | exact HbL]).
    assert (Hf_in_f : has_type (sU :: G1) (TmIn (FList TyTwo) (TmVar 0)) TyW2)
      by (apply T_In; [reflexivity | rewrite unfold_mu_FList; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_in_f Hv_eq) as Hrhs_eq;
      unfold tm_subst0 in Hrhs_eq; cbn [tm_subst scons] in Hrhs_eq.
    change (TmIn (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)) with (TmNil TyTwo) in Hrhs_eq.
    assert (Hf_n : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1)
      by (apply (T_Norm _ _ TyW2); apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_n Hlhs_eq) as HnL; unfold tm_subst0 in HnL; simpl in HnL.
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_n Hrhs_eq) as HnR; unfold tm_subst0 in HnR; simpl in HnR.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact HnL |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact HnR |].
    apply sub_refl_nd; [reflexivity | exact HD1 | apply (T_Norm _ _ TyW2); apply has_type_Nil; auto].
  - (* v = inr p => p = (fst p, snd p) *)
    set (P := TyProd TyTwo TyW2).
    set (ExR := FmBExistsSub P sU v (FmEq sU (tm_shift v) (TmInr TyOne P (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hv | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExR :: Delta) P sU v _ Goal HwGoal Hv
              (ND_Hyp _ _ G (ExR :: Delta) _ Hctx (Forall_cons _ HwExR HDel) (or_introl eq_refl))).
    set (G1 := P :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    set (D1 := FmSub P sU (TmVar 0) (tm_shift v)
               :: FmEq sU (tm_shift v) (TmInr TyOne P (TmVar 0))
               :: map fm_shift (ExR :: Delta)).
    assert (Hp : has_type G1 (TmVar 0) P) by (apply T_Var; [exact Hc1 | reflexivity]).
    assert (Hd : has_type G1 (TmFst (TmVar 0)) TyTwo) by (eapply T_Fst; exact Hp).
    assert (Htl : has_type G1 (TmSnd (TmVar 0)) TyW2) by (eapply T_Snd; exact Hp).
    assert (Hv1 : has_type G1 (tm_shift v) sU) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hv1 | apply T_Inr; auto] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    assert (Hp_eta : muIPV_nd G1 D1 (FmEq P (TmVar 0) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D2_Eta Intuitionistic G1 TyTwo TyW2 (TmVar 0) Hp)]).
    assert (Hf_inr : has_type (P :: G1) (TmInr TyOne P (TmVar 0)) sU)
      by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_inr Hp_eta) as Hinr_p; unfold tm_subst0 in Hinr_p; simpl in Hinr_p.
    assert (Hv_eq : muIPV_nd G1 D1 (FmEq sU (tm_shift v) (TmInr TyOne P (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))))
      by (eapply ipv_eq_trans; [apply ND_Hyp; [exact Hc1 | exact HD1 | right; left; reflexivity] | exact Hinr_p]).
    set (g1 := tm_ren (up_ren S) g).
    assert (Hg1 : has_type (TyW2 :: G1) g1 TyW2)
      by (apply (has_type_ren (TyW2 :: G) (TyW2 :: G1) (up_ren S) g TyW2 Hg); [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]).
    assert (Hbrs1 : has_type_branches G1 [TyW2] [TyW2] [g1]) by (apply TB_Cons; [exact Hg1 | apply TB_Nil]).
    unfold Goal, fm_shift; cbn [fm_ren tm_ren];
      rewrite (closed1_subst0_ren _ _ (bit_pad_step bit) _ S (has_type_bit_pad_step bit [] eq_refl));
      cbn [tm_ren map]; fold g1.
    assert (Hf_m : has_type (sU :: G1) (TmMap (FList TyTwo) (TmVar 0) [tm_ren (up_ren S) g1]) sU).
    { change sU with (ty_inst [TyW2] (FList TyTwo)) at 2.
      apply (T_Map (sU :: G1) (FList TyTwo) [TyW2] [TyW2] (TmVar 0) _ (wf_ctx_cons sU G1 eq_refl Hc1)
               eq_refl eq_refl eq_refl eq_refl (T_Var (sU :: G1) 0 sU (wf_ctx_cons sU G1 eq_refl Hc1) eq_refl)
               (has_type_branches_weaken G1 sU [TyW2] [TyW2] [g1] Hc1 eq_refl eq_refl Hbrs1)). }
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_m Hv_eq) as Hm1.
    unfold tm_subst0 in Hm1; cbn [tm_subst scons map] in Hm1.
    replace (tm_subst (up_tm (scons (tm_shift v) TmVar)) (tm_ren (up_ren S) g1)) with g1 in Hm1
      by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
    replace (tm_subst (up_tm (scons (TmInr TyOne P (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))) TmVar)) (tm_ren (up_ren S) g1)) with g1 in Hm1
      by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
    assert (Hd5R : muIPV_nd G1 D1
      (FmEq sU (TmMap (FList TyTwo) (TmInr TyOne P (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))) [g1])
               (TmInr TyOne P (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))) [g1]))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumR Intuitionistic G1 TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [g1]
                                              (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))) Hc1 eq_refl eq_refl eq_refl eq_refl eq_refl Hbrs1
                                              (T_Pair _ _ _ _ _ Hd Htl))]).
    assert (Hd5P : muIPV_nd G1 D1
      (FmEq P (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))) [g1])
              (TmPair (TmMap (ty_shift TyTwo) (TmFst (TmVar 0)) [g1]) (TmMap (TyVar 0) (TmSnd (TmVar 0)) [g1]))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D5_Prod Intuitionistic G1 (ty_shift TyTwo) (TyVar 0) [TyW2] [TyW2] [g1]
                                              (TmFst (TmVar 0)) (TmSnd (TmVar 0)) Hc1 eq_refl eq_refl eq_refl eq_refl eq_refl Hbrs1 Hd Htl)]).
    assert (Hmap_d : muIPV_nd G1 D1 (FmEq TyTwo (TmMap (ty_shift TyTwo) (TmFst (TmVar 0)) [g1]) (TmFst (TmVar 0))))
      by (apply (map_closed_id_nd TyTwo G1 D1 [TyW2] [TyW2] [g1] (TmFst (TmVar 0)) eq_refl eq_refl eq_refl eq_refl HD1 Hbrs1 Hd)).
    assert (Hmap_tl : muIPV_nd G1 D1 (FmEq TyW2 (TmMap (TyVar 0) (TmSnd (TmVar 0)) [g1]) (tm_subst0 (TmSnd (TmVar 0)) g1)))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D5_Var Intuitionistic G1 [TyW2] [TyW2] [g1] 0 TyW2 TyW2 g1 (TmSnd (TmVar 0))
                                              Hc1 eq_refl eq_refl eq_refl Hbrs1 eq_refl eq_refl eq_refl Htl)]).
    pose proof (ipv_pair_cong_nd G1 D1 TyTwo TyW2 _ _ _ _ Hmap_d Hmap_tl) as Hpair_c.
    assert (Hprod_c : muIPV_nd G1 D1
      (FmEq P (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))) [g1])
              (TmPair (TmFst (TmVar 0)) (tm_subst0 (TmSnd (TmVar 0)) g1))))
      by (eapply ipv_eq_trans; [exact Hd5P | exact Hpair_c]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_inr Hprod_c) as Hinr_c; unfold tm_subst0 in Hinr_c at 1 2; simpl in Hinr_c.
    assert (Hmap_eq : muIPV_nd G1 D1
      (FmEq sU (TmMap (FList TyTwo) (tm_shift v) [g1])
               (TmInr TyOne P (TmPair (TmFst (TmVar 0)) (tm_subst0 (TmSnd (TmVar 0)) g1)))))
      by (eapply ipv_eq_trans; [exact Hm1 | eapply ipv_eq_trans; [exact Hd5R | exact Hinr_c]]).
    assert (Hst1 : has_type (sU :: G1) (bit_pad_step bit) TyW2)
      by (unfold sU; rewrite <- ty_subst0_FList; apply has_type_bit_pad_step; exact Hc1).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hst1 Hmap_eq) as Hst_c.
    set (gtl := tm_subst0 (TmSnd (TmVar 0)) g1).
    assert (Hgtl : has_type G1 gtl TyW2) by (eapply has_type_subst0_tm; [exact Hg1 | exact Htl]).
    assert (HbR : muIPV_nd G1 D1
      (FmEq TyW2 (tm_subst0 (TmInr TyOne P (TmPair (TmFst (TmVar 0)) gtl)) (bit_pad_step bit))
                 (TmCons TyTwo (bit_tm bit) gtl))).
    { unfold bit_pad_step, tm_subst0 at 1; cbn [tm_subst scons]; rewrite ?tm_subst_Nil, ?tm_subst_Cons, ?tm_subst_bit_tm.
      pose proof (Ax_D3_BetaR Intuitionistic G1 TyOne P TyW2 (TmPair (TmFst (TmVar 0)) gtl)
                    (TmNil TyTwo) (TmCons TyTwo (bit_tm bit) (TmSnd (TmVar 0)))
                    eq_refl (T_Pair _ _ _ _ _ Hd Hgtl)
                    (has_type_Nil (TyOne :: G1) TyTwo eq_refl (wf_ctx_cons TyOne G1 eq_refl Hc1))
                    (has_type_Cons (P :: G1) TyTwo (bit_tm bit) (TmSnd (TmVar 0))
                       (has_type_bit_tm bit _ (wf_ctx_cons P G1 eq_refl Hc1))
                       (T_Snd _ _ _ _ (T_Var (P :: G1) 0 P (wf_ctx_cons P G1 eq_refl Hc1) eq_refl)))) as Hax.
      unfold tm_subst0 in Hax; rewrite ?tm_subst_Cons, ?tm_subst_bit_tm in Hax; cbn [tm_subst scons] in Hax.
      assert (Hsnd_b : muIPV_nd G1 D1 (FmEq TyW2 (TmSnd (TmPair (TmFst (TmVar 0)) gtl)) gtl))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D2_Snd Intuitionistic G1 TyTwo TyW2 (TmFst (TmVar 0)) gtl Hd Hgtl)]).
      eapply ipv_eq_trans;
        [ apply ND_Ax; [exact HD1 | exact Hax]
        | apply ipv_cons_cong_nd; [apply ND_EqI; [exact HD1 | apply has_type_bit_tm; exact Hc1] | exact Hsnd_b] ]. }
    assert (Hlhs_eq : muIPV_nd G1 D1
      (FmEq TyW2 (tm_subst0 (TmMap (FList TyTwo) (tm_shift v) [g1]) (bit_pad_step bit))
                 (TmCons TyTwo (bit_tm bit) gtl)))
      by (eapply ipv_eq_trans; [exact Hst_c | exact HbR]).
    (* From Hbr, ||gtl|| <= ||snd p||! *)
    assert (Htl_sub_v : muIPV_nd G1 D1 (FmSub TyW2 sU (TmSnd (TmVar 0)) (tm_shift v))).
    { eapply ipv_sub_trans;
        [ apply snd_sub_nd; [exact HD1 | exact Hp]
        | apply ND_Hyp; [exact Hc1 | exact HD1 | left; reflexivity] ]. }
    assert (Hsub_br : forall k ty, nth_error (TyW2 :: G) k = Some ty ->
                      has_type G1 (scons (TmSnd (TmVar 0)) (fun j => TmVar (S j)) k) ty).
    { intros [|k] ty Hk; simpl in *; [inversion Hk; subst; exact Htl | apply T_Var; [exact Hc1 | exact Hk]]. }
    pose proof (nd_subst Intuitionistic _ (muPV_axiom_wf Intuitionistic) (TyW2 :: G) G1
                  (scons (TmSnd (TmVar 0)) (fun j => TmVar (S j))) _ _ Hbr Hc1 Hsub_br) as Hbr_sub.
    cbn [map fm_subst tm_subst scons] in Hbr_sub.
    rewrite unfold_mu_FList in Hbr_sub; fold sU in Hbr_sub.
    replace (tm_subst (scons (TmSnd (TmVar 0)) (fun j => TmVar (S j))) (tm_shift v)) with (tm_shift v) in Hbr_sub
      by (unfold tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
    replace (tm_subst (scons (TmSnd (TmVar 0)) (fun j => TmVar (S j))) g) with gtl in Hbr_sub
      by (unfold gtl, g1, tm_subst0; rewrite tm_subst_ren; apply tm_subst_ext; intros [|k]; reflexivity).
    assert (Hgtl_le : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm gtl) (TmNorm (TmSnd (TmVar 0))))).
    { apply (ND_ImpE _ _ _ _ (FmSub TyW2 sU (TmSnd (TmVar 0)) (tm_shift v)));
        [ apply ND_ImpI; [apply WF_Sub; [exact Htl | exact Hv1] |];
          eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbr_sub);
            [ constructor; [apply WF_Sub; [exact Htl | exact Hv1] | exact HD1]
            | intros f [<- | Hf]; [left; reflexivity |];
              right; right; right; right;
              apply in_map_iff in Hf as [q [<- Hq]];
              apply in_map_iff in Hq as [q0 [<- Hq0]];
              replace (fm_subst (scons (TmSnd (TmVar 0)) (fun j => TmVar (S j))) (fm_shift q0)) with (fm_shift q0)
                by (unfold fm_shift; rewrite fm_subst_ren, fm_ren_as_subst; reflexivity);
              apply in_map; exact Hq0 ]
        | exact Htl_sub_v ]. }
    (* Now ||bit :: gtl|| = S^5 ||gtl|| <= S^5 ||snd p|| = ||fst p :: snd p|| = ||in (tm_shift v)|| *)
    pose proof (norm_cons_bit_eq_nd G1 D1 (bit_tm bit) gtl HD1 (bit_tm_or bit) Hgtl) as Hnc_l.
    assert (Hnc_r : muIPV_nd G1 D1
      (FmEq TyN1 (TmNorm (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
                 (Nat.iter 5 TmSucc (TmNorm (TmSnd (TmVar 0)))))).
    { eapply ND_OrE; [apply two_exhaust_nd; [exact HD1 | exact Hd] | |].
      - set (D2 := FmEq TyTwo (TmFst (TmVar 0)) TmFalse :: D1); assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [exact Hd | apply has_type_False; auto] | exact HD1]).
        assert (Hfc : has_type (TyTwo :: G1) (TmNorm (TmCons TyTwo (TmVar 0) (tm_shift (TmSnd (TmVar 0))))) TyN1)
          by (apply (T_Norm _ _ TyW2), has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hfc (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as Hc;
          unfold tm_subst0 in Hc; cbn [tm_subst] in Hc; rewrite ?tm_subst_Cons, ?tm_subst_False, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
        eapply ipv_eq_trans; [exact Hc | apply norm_cons_bit_eq_nd; [exact HD2 | left; reflexivity | exact Htl]].
      - set (D2 := FmEq TyTwo (TmFst (TmVar 0)) TmTrue :: D1); assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [exact Hd | apply has_type_True; auto] | exact HD1]).
        assert (Hfc : has_type (TyTwo :: G1) (TmNorm (TmCons TyTwo (TmVar 0) (tm_shift (TmSnd (TmVar 0))))) TyN1)
          by (apply (T_Norm _ _ TyW2), has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hfc (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as Hc;
          unfold tm_subst0 in Hc; cbn [tm_subst] in Hc; rewrite ?tm_subst_Cons, ?tm_subst_True, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
        eapply ipv_eq_trans; [exact Hc | apply norm_cons_bit_eq_nd; [exact HD2 | right; reflexivity | exact Htl]]. }
    assert (Hf_in_f : has_type (sU :: G1) (TmIn (FList TyTwo) (TmVar 0)) TyW2)
      by (apply T_In; [reflexivity | rewrite unfold_mu_FList; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_in_f Hv_eq) as Hrhs_eq;
      unfold tm_subst0 in Hrhs_eq; cbn [tm_subst scons] in Hrhs_eq.
    change (TmIn (FList TyTwo) (TmInr TyOne P (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
      with (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))) in Hrhs_eq.
    assert (Hf_n : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1)
      by (apply (T_Norm _ _ TyW2); apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_n Hlhs_eq) as HnL; unfold tm_subst0 in HnL; simpl in HnL.
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_n Hrhs_eq) as HnR; unfold tm_subst0 in HnR; simpl in HnR.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact HnL | exact Hnc_l] |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact HnR | exact Hnc_r] |].
    do 5 apply ipv_succ_mono; exact Hgtl_le.
Qed.

Lemma bit_pad_nil_nd : forall bit G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyW2 (TmBitPad bit (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  intros bit G Delta Hctx HDel.
  set (v0 := TmInl TyOne (TyProd TyTwo TyW2) TmUnit).
  assert (Hv0 : has_type G v0 (unfold_mu (FList TyTwo)))
    by (rewrite unfold_mu_FList; apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  pose proof (iter_monotone_beta_nd (FList TyTwo) TyW2 (bit_pad_step bit) (TmNorm (TmVar 0))
                eq_refl eq_refl (has_type_bit_pad_step bit [] eq_refl)
                (T_Norm [TyW2] (TmVar 0) TyW2 (T_Var [TyW2] 0 TyW2 eq_refl eq_refl))
                (fun G0 D0 w1 w2 _ _ _ H12 => ipv_norm_mono _ _ _ _ _ _ H12)
                (bit_pad_step_bound_nd bit)
                G Delta v0 HDel Hv0) as Hit.
  unfold tm_subst0 in Hit at 1 2; cbn [tm_subst scons] in Hit.
  change (TmIn (FList TyTwo) v0) with (TmNil TyTwo) in Hit.
  change (TmIter (FList TyTwo) TyW2 (TmNil TyTwo) (bit_pad_step bit) (TmNorm (TmNil TyTwo)))
    with (TmBitPad bit (TmNil TyTwo)) in Hit.
  set (g := TmBitPad bit (TmVar 0)).
  assert (Hg : has_type (TyW2 :: G) g TyW2)
    by (apply has_type_BitPad, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  assert (Hbr : has_type_branches G [TyW2] [TyW2] [g]) by (apply TB_Cons; [exact Hg | apply TB_Nil]).
  assert (Hd5L : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
      (TmMap (FList TyTwo) v0 [g])
      (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne TmUnit [g]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [g] TmUnit Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr (T_Unit G Hctx))]).
  assert (Hd5O : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [g]) TmUnit))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_One Intuitionistic G [TyW2] [TyW2] [g] Hctx eq_refl eq_refl eq_refl Hbr)]).
  assert (Hf_inl : has_type (TyOne :: G) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)) (TySum TyOne (TyProd TyTwo TyW2)))
    by (apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_inl Hd5O) as Hci; unfold tm_subst0 in Hci; simpl in Hci.
  assert (Hst : has_type (TySum TyOne (TyProd TyTwo TyW2) :: G) (bit_pad_step bit) TyW2)
    by (rewrite <- ty_subst0_FList; apply has_type_bit_pad_step; exact Hctx).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hst (ipv_eq_trans _ _ _ _ _ _ Hd5L Hci)) as Hcs.
  eapply ipv_eq_trans; [exact Hit | eapply ipv_eq_trans; [exact Hcs |]].
  unfold bit_pad_step, tm_subst0; cbn [tm_subst scons]; rewrite ?tm_subst_Nil, ?tm_subst_Cons, ?tm_subst_bit_tm.
  pose proof (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyTwo TyW2) TyW2 TmUnit
                (TmNil TyTwo) (TmCons TyTwo (bit_tm bit) (TmSnd (TmVar 0)))
                eq_refl (T_Unit G Hctx)
                (has_type_Nil (TyOne :: G) TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx))
                (has_type_Cons (TyProd TyTwo TyW2 :: G) TyTwo (bit_tm bit) (TmSnd (TmVar 0))
                   (has_type_bit_tm bit _ (wf_ctx_cons (TyProd TyTwo TyW2) G eq_refl Hctx))
                   (T_Snd _ _ _ _ (T_Var (TyProd TyTwo TyW2 :: G) 0 _ (wf_ctx_cons (TyProd TyTwo TyW2) G eq_refl Hctx) eq_refl)))) as Hax.
  unfold tm_subst0 in Hax; rewrite ?tm_subst_Nil in Hax; apply ND_Ax; [exact HDel | exact Hax].
Qed.

Lemma bit_pad_cons_nd : forall bit G Delta d v,
  Forall (wf_fm G) Delta ->
  has_type G d TyTwo ->
  has_type G v TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmBitPad bit (TmCons TyTwo d v))
               (TmCons TyTwo (bit_tm bit) (TmBitPad bit v))).
Proof.
  intros bit G Delta d v HDel Hd Hv; pose proof (has_type_wf_ctx _ _ _ Hd) as Hctx.
  set (v0 := TmInr TyOne (TyProd TyTwo TyW2) (TmPair d v)).
  assert (Hv0 : has_type G v0 (unfold_mu (FList TyTwo)))
    by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | apply T_Pair; auto]).
  pose proof (iter_monotone_beta_nd (FList TyTwo) TyW2 (bit_pad_step bit) (TmNorm (TmVar 0))
                eq_refl eq_refl (has_type_bit_pad_step bit [] eq_refl)
                (T_Norm [TyW2] (TmVar 0) TyW2 (T_Var [TyW2] 0 TyW2 eq_refl eq_refl))
                (fun G0 D0 w1 w2 _ _ _ H12 => ipv_norm_mono _ _ _ _ _ _ H12)
                (bit_pad_step_bound_nd bit)
                G Delta v0 HDel Hv0) as Hit.
  unfold tm_subst0 in Hit at 1 2; cbn [tm_subst scons] in Hit.
  change (TmIn (FList TyTwo) v0) with (TmCons TyTwo d v) in Hit.
  change (TmIter (FList TyTwo) TyW2 (TmCons TyTwo d v) (bit_pad_step bit) (TmNorm (TmCons TyTwo d v)))
    with (TmBitPad bit (TmCons TyTwo d v)) in Hit.
  set (g := TmBitPad bit (TmVar 0)).
  assert (Hg : has_type (TyW2 :: G) g TyW2)
    by (apply has_type_BitPad, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  assert (Hbr : has_type_branches G [TyW2] [TyW2] [g]) by (apply TB_Cons; [exact Hg | apply TB_Nil]).
  assert (Hd5R : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
      (TmMap (FList TyTwo) v0 [g])
      (TmInr TyOne (TyProd TyTwo TyW2) (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair d v) [g]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [g] (TmPair d v) Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr (T_Pair _ _ _ _ _ Hd Hv))]).
  assert (Hd5P : muIPV_nd G Delta
    (FmEq (TyProd TyTwo TyW2)
      (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair d v) [g])
      (TmPair (TmMap (ty_shift TyTwo) d [g]) (TmMap (TyVar 0) v [g]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_Prod Intuitionistic G (ty_shift TyTwo) (TyVar 0) [TyW2] [TyW2] [g] d v Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr Hd Hv)]).
  assert (Hmd : muIPV_nd G Delta (FmEq TyTwo (TmMap (ty_shift TyTwo) d [g]) d))
    by (apply (map_closed_id_nd TyTwo G Delta [TyW2] [TyW2] [g] d eq_refl eq_refl eq_refl eq_refl HDel Hbr Hd)).
  assert (Hmv : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) v [g]) (TmBitPad bit v))).
  { pose proof (Ax_D5_Var Intuitionistic G [TyW2] [TyW2] [g] 0 TyW2 TyW2 g v Hctx eq_refl eq_refl eq_refl Hbr eq_refl eq_refl eq_refl Hv) as Hax.
    unfold g, tm_subst0 in Hax; rewrite tm_subst_BitPad in Hax; cbn [tm_subst scons] in Hax.
    apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hf_inr : has_type (TyProd TyTwo TyW2 :: G) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)) (TySum TyOne (TyProd TyTwo TyW2)))
    by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_inr (ipv_eq_trans _ _ _ _ _ _ Hd5P (ipv_pair_cong_nd _ _ _ _ _ _ _ _ Hmd Hmv))) as Hinr_c;
    unfold tm_subst0 in Hinr_c; simpl in Hinr_c.
  assert (Hst : has_type (TySum TyOne (TyProd TyTwo TyW2) :: G) (bit_pad_step bit) TyW2)
    by (rewrite <- ty_subst0_FList; apply has_type_bit_pad_step; exact Hctx).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hst (ipv_eq_trans _ _ _ _ _ _ Hd5R Hinr_c)) as Hcs.
  eapply ipv_eq_trans; [exact Hit | eapply ipv_eq_trans; [exact Hcs |]].
  unfold bit_pad_step, tm_subst0; cbn [tm_subst scons]; rewrite ?tm_subst_Nil, ?tm_subst_Cons, ?tm_subst_bit_tm.
  assert (Hbpv : has_type G (TmBitPad bit v) TyW2) by (apply has_type_BitPad; exact Hv).
  pose proof (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyTwo TyW2) TyW2 (TmPair d (TmBitPad bit v))
                (TmNil TyTwo) (TmCons TyTwo (bit_tm bit) (TmSnd (TmVar 0)))
                eq_refl (T_Pair _ _ _ _ _ Hd Hbpv)
                (has_type_Nil (TyOne :: G) TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx))
                (has_type_Cons (TyProd TyTwo TyW2 :: G) TyTwo (bit_tm bit) (TmSnd (TmVar 0))
                   (has_type_bit_tm bit _ (wf_ctx_cons (TyProd TyTwo TyW2) G eq_refl Hctx))
                   (T_Snd _ _ _ _ (T_Var (TyProd TyTwo TyW2 :: G) 0 _ (wf_ctx_cons (TyProd TyTwo TyW2) G eq_refl Hctx) eq_refl)))) as Hax.
  unfold tm_subst0 in Hax; rewrite ?tm_subst_Cons, ?tm_subst_bit_tm in Hax; cbn [tm_subst scons] in Hax.
  eapply ipv_eq_trans;
    [ apply ND_Ax; [exact HDel | exact Hax]
    | apply ipv_cons_cong_nd;
        [ apply ND_EqI; [exact HDel | apply has_type_bit_tm; exact Hctx]
        | apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2 d (TmBitPad bit v) Hd Hbpv)] ] ].
Qed.

Local Opaque TmBitPad.

(** Norm preservation [\|\mathsf{TmBitPad}\;b\;v\| = \|v\|] and append/dyadic-succ laws in [\mu\mathsf{IPV}]. *)
Lemma bit_pad_norm_eq_nd : forall bit G Delta v,
  Forall (wf_fm G) Delta ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmBitPad bit v)) (TmNorm v)).
Proof.
  intros bit G Delta v HDel Hv.
  assert (Hprv : muIPV_prv [TyW2] (FmEq TyN1 (TmNorm (TmBitPad bit (TmVar 0))) (TmNorm (TmVar 0)))).
  { apply (list_ind_apply [] TyTwo (FmEq TyN1 (TmNorm (TmBitPad bit (TmVar 0))) (TmNorm (TmVar 0))) eq_refl).
    - apply WF_Eq; apply (T_Norm _ _ TyW2); [apply has_type_BitPad |]; apply T_Var; reflexivity.
    - solve_d0.
    - unfold fm_subst0; cbn [fm_subst]; rewrite !tm_subst_Norm, tm_subst_BitPad; cbn [tm_subst scons].
      assert (Hfn : has_type [TyW2] (TmNorm (TmVar 0)) TyN1) by (apply (T_Norm _ _ TyW2), T_Var; reflexivity).
      pose proof (ipv_eq_cong [] [] _ _ _ _ _ Hfn (bit_pad_nil_nd bit [] [] eq_refl (Forall_nil _))) as Hc;
        unfold tm_subst0 in Hc; simpl in Hc; exact Hc.
    - cbn [fm_ren fm_subst]; rewrite !tm_ren_Norm, !tm_subst_Norm, tm_ren_BitPad, tm_subst_BitPad; cbn [tm_ren tm_subst up_ren scons].
      set (G1 := [TyW2; TyTwo]); set (D1 := [FmEq TyN1 (TmNorm (TmBitPad bit (TmVar 0))) (TmNorm (TmVar 0))]).
      assert (Hw : has_type G1 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
      assert (Hd : has_type G1 (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Eq; apply (T_Norm _ _ TyW2); [apply has_type_BitPad |]; exact Hw | constructor]).
      assert (Hfn : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1) by (apply (T_Norm _ _ TyW2), T_Var; reflexivity).
      pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hfn (bit_pad_cons_nd bit G1 D1 (TmVar 1) (TmVar 0) HD1 Hd Hw)) as Hc1;
        unfold tm_subst0 in Hc1; simpl in Hc1.
      pose proof (norm_cons_bit_eq_nd G1 D1 (bit_tm bit) (TmBitPad bit (TmVar 0)) HD1 (bit_tm_or bit) (has_type_BitPad bit _ _ Hw)) as Hc2.
      assert (Hc3 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (Nat.iter 5 TmSucc (TmNorm (TmVar 0))))).
      { eapply ND_OrE; [apply two_exhaust_nd; [exact HD1 | exact Hd] | |].
        - set (D2 := FmEq TyTwo (TmVar 1) TmFalse :: D1); assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [exact Hd | apply has_type_False; reflexivity] | exact HD1]).
          assert (Hfc : has_type (TyTwo :: G1) (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))) TyN1)
            by (apply (T_Norm _ _ TyW2), has_type_Cons; [apply T_Var; reflexivity | apply T_Var; reflexivity]).
          pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hfc (ND_Hyp _ _ G1 D2 _ eq_refl HD2 (or_introl eq_refl))) as Hk;
            unfold tm_subst0 in Hk; cbn [tm_subst] in Hk; rewrite ?tm_subst_Cons, ?tm_subst_False in Hk; cbn [tm_subst scons] in Hk.
          eapply ipv_eq_trans; [exact Hk | apply norm_cons_bit_eq_nd; [exact HD2 | left; reflexivity | exact Hw]].
        - set (D2 := FmEq TyTwo (TmVar 1) TmTrue :: D1); assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [exact Hd | apply has_type_True; reflexivity] | exact HD1]).
          assert (Hfc : has_type (TyTwo :: G1) (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))) TyN1)
            by (apply (T_Norm _ _ TyW2), has_type_Cons; [apply T_Var; reflexivity | apply T_Var; reflexivity]).
          pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hfc (ND_Hyp _ _ G1 D2 _ eq_refl HD2 (or_introl eq_refl))) as Hk;
            unfold tm_subst0 in Hk; cbn [tm_subst] in Hk; rewrite ?tm_subst_Cons, ?tm_subst_True in Hk; cbn [tm_subst scons] in Hk.
          eapply ipv_eq_trans; [exact Hk | apply norm_cons_bit_eq_nd; [exact HD2 | right; reflexivity | exact Hw]]. }
      eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hc2 |]].
      eapply ipv_eq_trans; [do 5 apply ipv_succ_cong_nd; apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity] | apply ipv_eq_sym; exact Hc3]. }
  pose proof (ipv_inst1 G Delta TyW2 v _ HDel Hv Hprv) as H;
    cbn [fm_subst] in H; rewrite !tm_subst_Norm, tm_subst_BitPad in H; cbn [tm_subst scons] in H; exact H.
Qed.

Lemma bit_pad_app_cons_nd : forall bit G Delta d rem' p,
  Forall (wf_fm G) Delta ->
  has_type G d TyTwo ->
  has_type G rem' TyW2 ->
  has_type G p TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmApp TyTwo (TmBitPad bit (TmCons TyTwo d rem')) p)
               (TmApp TyTwo (TmBitPad bit rem') (TmCons TyTwo (bit_tm bit) p))).
Proof.
  intros bit G Delta d rem' p HDel Hd Hrem Hp.
  assert (Hprv : muIPV_prv [TyW2; TyTwo; TyW2]
    (FmEq TyW2 (TmApp TyTwo (TmBitPad bit (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmVar 2))
               (TmApp TyTwo (TmBitPad bit (TmVar 0)) (TmCons TyTwo (bit_tm bit) (TmVar 2))))).
  { apply (list_ind_apply [TyTwo; TyW2] TyTwo _ eq_refl).
    - apply WF_Eq;
        [ apply has_type_App; [reflexivity | apply has_type_BitPad, has_type_Cons; [apply T_Var; reflexivity | apply T_Var; reflexivity] | apply T_Var; reflexivity]
        | apply has_type_App; [reflexivity | apply has_type_BitPad, T_Var; reflexivity | apply has_type_Cons; [apply has_type_bit_tm; reflexivity | apply T_Var; reflexivity]] ].
    - solve_d0.
    - unfold fm_subst0; cbn [fm_subst]; rewrite !tm_subst_App, !tm_subst_BitPad, !tm_subst_Cons, ?tm_subst_bit_tm; cbn [tm_subst scons].
      set (G0 := [TyTwo; TyW2]); assert (Hd0 : has_type G0 (TmVar 0) TyTwo) by (apply T_Var; reflexivity);
        assert (Hp0 : has_type G0 (TmVar 1) TyW2) by (apply T_Var; reflexivity);
        assert (Hn0 : has_type G0 (TmNil TyTwo) TyW2) by (apply has_type_Nil; reflexivity);
        assert (Hb0 : has_type G0 (bit_tm bit) TyTwo) by (apply has_type_bit_tm; reflexivity).
      eapply ipv_eq_trans;
        [ apply ipv_app_cong_nd; [reflexivity | constructor | apply has_type_BitPad, has_type_Cons; auto | apply has_type_Cons; [exact Hb0 | apply has_type_BitPad; exact Hn0] | exact Hp0 | exact Hp0 | apply bit_pad_cons_nd; auto | apply ND_EqI; auto] |].
      eapply ipv_eq_trans;
        [ apply ipv_app_cong_nd; [reflexivity | constructor | apply has_type_Cons; [exact Hb0 | apply has_type_BitPad; exact Hn0] | apply has_type_Cons; [exact Hb0 | exact Hn0] | exact Hp0 | exact Hp0 | apply ipv_cons_cong_nd; [apply ND_EqI; auto | apply bit_pad_nil_nd; auto] | apply ND_EqI; auto] |].
      eapply ipv_eq_trans; [apply app_cons_nd; [reflexivity | constructor | exact Hb0 | exact Hn0 | exact Hp0] |].
      eapply ipv_eq_trans; [apply ipv_cons_cong_nd; [apply ND_EqI; [constructor | exact Hb0] | apply app_nil_nd; [reflexivity | constructor | exact Hp0]] |].
      apply ipv_eq_sym; eapply ipv_eq_trans;
        [ apply ipv_app_cong_nd; [reflexivity | constructor | apply has_type_BitPad; exact Hn0 | exact Hn0 | apply has_type_Cons; [exact Hb0 | exact Hp0] | apply has_type_Cons; [exact Hb0 | exact Hp0] | apply bit_pad_nil_nd; [reflexivity | constructor] | apply ND_EqI; [constructor | apply has_type_Cons; [exact Hb0 | exact Hp0]]]
        | apply app_nil_nd; [reflexivity | constructor | apply has_type_Cons; [exact Hb0 | exact Hp0]] ].
    - cbn [fm_ren fm_subst]; rewrite !tm_ren_App, !tm_subst_App, !tm_ren_BitPad, !tm_subst_BitPad, !tm_ren_Cons, !tm_subst_Cons, ?tm_ren_bit_tm, ?tm_subst_bit_tm;
        cbn [tm_ren tm_subst up_ren scons].
      set (G1 := [TyW2; TyTwo; TyTwo; TyW2]). (* [r; d2; d; p] *)
      assert (Hr : has_type G1 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
      assert (Hd2 : has_type G1 (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
      assert (Hd1 : has_type G1 (TmVar 2) TyTwo) by (apply T_Var; reflexivity).
      assert (Hp1 : has_type G1 (TmVar 3) TyW2) by (apply T_Var; reflexivity).
      assert (Hb1 : has_type G1 (bit_tm bit) TyTwo) by (apply has_type_bit_tm; reflexivity).
      set (IHf := FmEq TyW2 (TmApp TyTwo (TmBitPad bit (TmCons TyTwo (TmVar 2) (TmVar 0))) (TmVar 3))
                            (TmApp TyTwo (TmBitPad bit (TmVar 0)) (TmCons TyTwo (bit_tm bit) (TmVar 3)))).
      set (D1 := [IHf]).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [apply WF_Eq; [apply has_type_App; [reflexivity | apply has_type_BitPad, has_type_Cons; [exact Hd1 | exact Hr] | exact Hp1] | apply has_type_App; [reflexivity | apply has_type_BitPad; exact Hr | apply has_type_Cons; [exact Hb1 | exact Hp1]]] | constructor]).
      (* Notice TmBitPad bit (d :: d2 :: r) = b :: b :: TmBitPad bit r = TmBitPad bit (d2 :: d :: r)! *)
      assert (Hswap : muIPV_nd G1 D1
        (FmEq TyW2 (TmBitPad bit (TmCons TyTwo (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))))
                   (TmCons TyTwo (bit_tm bit) (TmBitPad bit (TmCons TyTwo (TmVar 2) (TmVar 0)))))).
      { eapply ipv_eq_trans; [apply bit_pad_cons_nd; [exact HD1 | exact Hd1 | apply has_type_Cons; [exact Hd2 | exact Hr]] |].
        apply ipv_cons_cong_nd; [apply ND_EqI; [exact HD1 | exact Hb1] |].
        eapply ipv_eq_trans; [apply bit_pad_cons_nd; [exact HD1 | exact Hd2 | exact Hr] | apply ipv_eq_sym, bit_pad_cons_nd; [exact HD1 | exact Hd1 | exact Hr]]. }
      eapply ipv_eq_trans;
        [ apply ipv_app_cong_nd; [reflexivity | exact HD1 | apply has_type_BitPad, has_type_Cons; [exact Hd1 | apply has_type_Cons; [exact Hd2 | exact Hr]] | apply has_type_Cons; [exact Hb1 | apply has_type_BitPad, has_type_Cons; [exact Hd1 | exact Hr]] | exact Hp1 | exact Hp1 | exact Hswap | apply ND_EqI; [exact HD1 | exact Hp1]] |].
      eapply ipv_eq_trans; [apply app_cons_nd; [reflexivity | exact HD1 | exact Hb1 | apply has_type_BitPad, has_type_Cons; [exact Hd1 | exact Hr] | exact Hp1] |].
      eapply ipv_eq_trans;
        [ apply ipv_cons_cong_nd; [apply ND_EqI; [exact HD1 | exact Hb1] | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]] |].
      apply ipv_eq_sym; eapply ipv_eq_trans;
        [ apply ipv_app_cong_nd; [reflexivity | exact HD1 | apply has_type_BitPad, has_type_Cons; [exact Hd2 | exact Hr] | apply has_type_Cons; [exact Hb1 | apply has_type_BitPad; exact Hr] | apply has_type_Cons; [exact Hb1 | exact Hp1] | apply has_type_Cons; [exact Hb1 | exact Hp1] | apply bit_pad_cons_nd; [exact HD1 | exact Hd2 | exact Hr] | apply ND_EqI; [exact HD1 | apply has_type_Cons; [exact Hb1 | exact Hp1]]]
        | apply app_cons_nd; [reflexivity | exact HD1 | exact Hb1 | apply has_type_BitPad; exact Hr | apply has_type_Cons; [exact Hb1 | exact Hp1]] ]. }
  pose proof (ipv_inst3 G Delta TyW2 TyTwo TyW2 rem' d p _ HDel Hrem Hd Hp Hprv) as H;
    cbn [fm_subst] in H; rewrite !tm_subst_App, !tm_subst_BitPad, !tm_subst_Cons, ?tm_subst_bit_tm in H;
    cbn [tm_subst scons] in H; exact H.
Qed.

Lemma dyadic_succ_ones_app_ff_nd : forall G Delta rem' p,
  Forall (wf_fm G) Delta ->
  has_type G rem' TyW2 ->
  has_type G p TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2
      (TmDyadicSucc (TmApp TyTwo (TmOnesW2 rem') (TmCons TyTwo TmFalse p)))
      (TmApp TyTwo (TmZerosW2 rem') (TmCons TyTwo TmTrue p))).
Proof.
  intros G Delta rem' p HDel Hrem Hp.
  assert (Hprv : muIPV_prv [TyW2; TyW2]
    (FmEq TyW2
      (TmDyadicSucc (TmApp TyTwo (TmOnesW2 (TmVar 0)) (TmCons TyTwo TmFalse (TmVar 1))))
      (TmApp TyTwo (TmZerosW2 (TmVar 0)) (TmCons TyTwo TmTrue (TmVar 1))))).
  { unfold TmOnesW2, TmZerosW2; apply (list_ind_apply [TyW2] TyTwo _ eq_refl).
    - apply WF_Eq;
        [ apply has_type_DyadicSucc, has_type_App; [reflexivity | apply has_type_BitPad, T_Var; reflexivity | apply has_type_Cons; [apply has_type_False; reflexivity | apply T_Var; reflexivity]]
        | apply has_type_App; [reflexivity | apply has_type_BitPad, T_Var; reflexivity | apply has_type_Cons; [apply has_type_True; reflexivity | apply T_Var; reflexivity]] ].
    - solve_d0.
    - unfold fm_subst0; cbn [fm_subst]; rewrite tm_subst_DyadicSucc, !tm_subst_App, !tm_subst_BitPad, !tm_subst_Cons, ?tm_subst_False, ?tm_subst_True; cbn [tm_subst scons].
      set (G0 := [TyW2]); assert (Hp0 : has_type G0 (TmVar 0) TyW2) by (apply T_Var; reflexivity);
        assert (Hn0 : has_type G0 (TmNil TyTwo) TyW2) by (apply has_type_Nil; reflexivity);
        assert (Hcp_f : has_type G0 (TmCons TyTwo TmFalse (TmVar 0)) TyW2) by (apply has_type_Cons; [apply has_type_False; reflexivity | exact Hp0]);
        assert (Hcp_t : has_type G0 (TmCons TyTwo TmTrue (TmVar 0)) TyW2) by (apply has_type_Cons; [apply has_type_True; reflexivity | exact Hp0]).
      assert (Ha1 : muIPV_nd G0 [] (FmEq TyW2 (TmApp TyTwo (TmBitPad true (TmNil TyTwo)) (TmCons TyTwo TmFalse (TmVar 0))) (TmCons TyTwo TmFalse (TmVar 0)))).
      { eapply ipv_eq_trans;
          [ apply ipv_app_cong_nd; [reflexivity | constructor | apply has_type_BitPad; exact Hn0 | exact Hn0 | exact Hcp_f | exact Hcp_f | apply bit_pad_nil_nd; [reflexivity | constructor] | apply ND_EqI; [constructor | exact Hcp_f]]
          | apply app_nil_nd; [reflexivity | constructor | exact Hcp_f] ]. }
      assert (Hfs : has_type (TyW2 :: G0) (TmDyadicSucc (TmVar 0)) TyW2) by (apply has_type_DyadicSucc, T_Var; reflexivity).
      pose proof (ipv_eq_cong G0 [] _ _ _ _ _ Hfs Ha1) as Hc1; unfold tm_subst0 in Hc1; rewrite !tm_subst_DyadicSucc in Hc1; cbn [tm_subst scons] in Hc1.
      eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [apply dyadic_succ_bit0_nd; [constructor | exact Hp0] |]].
      apply ipv_eq_sym; eapply ipv_eq_trans;
        [ apply ipv_app_cong_nd; [reflexivity | constructor | apply has_type_BitPad; exact Hn0 | exact Hn0 | exact Hcp_t | exact Hcp_t | apply bit_pad_nil_nd; [reflexivity | constructor] | apply ND_EqI; [constructor | exact Hcp_t]]
        | apply app_nil_nd; [reflexivity | constructor | exact Hcp_t] ].
    - cbn [fm_ren fm_subst]; rewrite tm_ren_DyadicSucc, tm_subst_DyadicSucc, !tm_ren_App, !tm_subst_App, !tm_ren_BitPad, !tm_subst_BitPad, !tm_ren_Cons, !tm_subst_Cons, ?tm_ren_False_local, ?tm_ren_True_local, ?tm_subst_False, ?tm_subst_True;
        cbn [tm_ren tm_subst up_ren scons].
      set (G1 := [TyW2; TyTwo; TyW2]). (* [r; d; p] *)
      assert (Hr : has_type G1 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
      assert (Hd : has_type G1 (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
      assert (Hp1 : has_type G1 (TmVar 2) TyW2) by (apply T_Var; reflexivity).
      assert (Hcf : has_type G1 (TmCons TyTwo TmFalse (TmVar 2)) TyW2) by (apply has_type_Cons; [apply has_type_False; reflexivity | exact Hp1]).
      assert (Hct : has_type G1 (TmCons TyTwo TmTrue (TmVar 2)) TyW2) by (apply has_type_Cons; [apply has_type_True; reflexivity | exact Hp1]).
      set (IHf := FmEq TyW2
                    (TmDyadicSucc (TmApp TyTwo (TmBitPad true (TmVar 0)) (TmCons TyTwo TmFalse (TmVar 2))))
                    (TmApp TyTwo (TmBitPad false (TmVar 0)) (TmCons TyTwo TmTrue (TmVar 2)))).
      set (D1 := [IHf]); assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [apply WF_Eq; [apply has_type_DyadicSucc, has_type_App; [reflexivity | apply has_type_BitPad; auto | exact Hcf] | apply has_type_App; [reflexivity | apply has_type_BitPad; auto | exact Hct]] | constructor]).
      assert (Ha1 : muIPV_nd G1 D1
        (FmEq TyW2 (TmApp TyTwo (TmBitPad true (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmCons TyTwo TmFalse (TmVar 2)))
                   (TmCons TyTwo TmTrue (TmApp TyTwo (TmBitPad true (TmVar 0)) (TmCons TyTwo TmFalse (TmVar 2)))))).
      { eapply ipv_eq_trans;
          [ apply ipv_app_cong_nd; [reflexivity | exact HD1 | apply has_type_BitPad, has_type_Cons; [exact Hd | exact Hr] | apply has_type_Cons; [apply has_type_True; reflexivity | apply has_type_BitPad; exact Hr] | exact Hcf | exact Hcf | apply (bit_pad_cons_nd true); [exact HD1 | exact Hd | exact Hr] | apply ND_EqI; [exact HD1 | exact Hcf]]
          | apply app_cons_nd; [reflexivity | exact HD1 | apply has_type_True; reflexivity | apply has_type_BitPad; exact Hr | exact Hcf] ]. }
      assert (Hfs : has_type (TyW2 :: G1) (TmDyadicSucc (TmVar 0)) TyW2) by (apply has_type_DyadicSucc, T_Var; reflexivity).
      pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hfs Ha1) as Hc1; unfold tm_subst0 in Hc1; rewrite !tm_subst_DyadicSucc in Hc1; cbn [tm_subst scons] in Hc1.
      eapply ipv_eq_trans; [exact Hc1 |].
      eapply ipv_eq_trans; [apply dyadic_succ_bit1_nd; [exact HD1 | apply has_type_App; [reflexivity | apply has_type_BitPad; exact Hr | exact Hcf]] |].
      eapply ipv_eq_trans; [apply ipv_cons_cong_nd; [apply ND_EqI; [exact HD1 | apply has_type_False; reflexivity] | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]] |].
      apply ipv_eq_sym; eapply ipv_eq_trans;
        [ apply ipv_app_cong_nd; [reflexivity | exact HD1 | apply has_type_BitPad, has_type_Cons; [exact Hd | exact Hr] | apply has_type_Cons; [apply has_type_False; reflexivity | apply has_type_BitPad; exact Hr] | exact Hct | exact Hct | apply (bit_pad_cons_nd false); [exact HD1 | exact Hd | exact Hr] | apply ND_EqI; [exact HD1 | exact Hct]]
        | apply app_cons_nd; [reflexivity | exact HD1 | apply has_type_False; reflexivity | apply has_type_BitPad; exact Hr | exact Hct] ]. }
  pose proof (ipv_inst2 G Delta TyW2 TyW2 rem' p _ HDel Hrem Hp Hprv) as H;
    cbn [fm_subst] in H; rewrite tm_subst_DyadicSucc, !tm_subst_App, !tm_subst_OnesW2, !tm_subst_ZerosW2, !tm_subst_Cons, ?tm_subst_False, ?tm_subst_True in H;
    cbn [tm_subst scons] in H; exact H.
Qed.

Lemma dyadic_succ_ones_nd : forall G Delta d v',
  Forall (wf_fm G) Delta ->
  has_type G d TyTwo ->
  has_type G v' TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmDyadicSucc (TmOnesW2 v')) (TmZerosW2 (TmCons TyTwo d v'))).
Proof.
  intros G Delta d v' HDel Hd Hv'.
  assert (Hprv : muIPV_prv [TyW2; TyTwo]
    (FmEq TyW2 (TmDyadicSucc (TmOnesW2 (TmVar 0))) (TmZerosW2 (TmCons TyTwo (TmVar 1) (TmVar 0))))).
  { unfold TmOnesW2, TmZerosW2; apply (list_ind_apply [TyTwo] TyTwo _ eq_refl).
    - apply WF_Eq;
        [ apply has_type_DyadicSucc, has_type_BitPad, T_Var; reflexivity
        | apply has_type_BitPad, has_type_Cons; [apply T_Var; reflexivity | apply T_Var; reflexivity] ].
    - solve_d0.
    - unfold fm_subst0; cbn [fm_subst]; rewrite tm_subst_DyadicSucc, !tm_subst_BitPad, tm_subst_Cons; cbn [tm_subst scons].
      set (G0 := [TyTwo]); assert (Hd0 : has_type G0 (TmVar 0) TyTwo) by (apply T_Var; reflexivity);
        assert (Hn0 : has_type G0 (TmNil TyTwo) TyW2) by (apply has_type_Nil; reflexivity).
      assert (Hfs : has_type (TyW2 :: G0) (TmDyadicSucc (TmVar 0)) TyW2) by (apply has_type_DyadicSucc, T_Var; reflexivity).
      pose proof (ipv_eq_cong G0 [] _ _ _ _ _ Hfs (bit_pad_nil_nd true G0 [] eq_refl (Forall_nil _))) as Hc1;
        unfold tm_subst0 in Hc1; rewrite !tm_subst_DyadicSucc in Hc1; cbn [tm_subst scons] in Hc1.
      eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [apply dyadic_succ_nil_nd; auto |]].
      apply ipv_eq_sym; eapply ipv_eq_trans;
        [ apply (bit_pad_cons_nd false); auto
        | apply ipv_cons_cong_nd; [apply ND_EqI; [constructor | apply has_type_False; reflexivity] | apply (bit_pad_nil_nd false); auto] ].
    - cbn [fm_ren fm_subst]; rewrite tm_ren_DyadicSucc, tm_subst_DyadicSucc, !tm_ren_BitPad, !tm_subst_BitPad, !tm_ren_Cons, !tm_subst_Cons;
        cbn [tm_ren tm_subst up_ren scons].
      set (G1 := [TyW2; TyTwo; TyTwo]). (* [r; d2; d] *)
      assert (Hr : has_type G1 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
      assert (Hd2 : has_type G1 (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
      assert (Hd1 : has_type G1 (TmVar 2) TyTwo) by (apply T_Var; reflexivity).
      set (IHf := FmEq TyW2 (TmDyadicSucc (TmBitPad true (TmVar 0))) (TmBitPad false (TmCons TyTwo (TmVar 2) (TmVar 0)))).
      set (D1 := [IHf]); assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [apply WF_Eq; [apply has_type_DyadicSucc, has_type_BitPad; auto | apply has_type_BitPad, has_type_Cons; auto] | constructor]).
      assert (Hfs : has_type (TyW2 :: G1) (TmDyadicSucc (TmVar 0)) TyW2) by (apply has_type_DyadicSucc, T_Var; reflexivity).
      pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hfs (bit_pad_cons_nd true G1 D1 (TmVar 1) (TmVar 0) HD1 Hd2 Hr)) as Hc1;
        unfold tm_subst0 in Hc1; rewrite !tm_subst_DyadicSucc in Hc1; cbn [tm_subst scons] in Hc1.
      eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [apply dyadic_succ_bit1_nd; [exact HD1 | apply has_type_BitPad; auto] |]].
      eapply ipv_eq_trans; [apply ipv_cons_cong_nd; [apply ND_EqI; [exact HD1 | apply has_type_False; reflexivity] | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]] |].
      eapply ipv_eq_trans;
        [ apply ipv_cons_cong_nd;
            [ apply ND_EqI; [exact HD1 | apply has_type_False; reflexivity]
            | eapply ipv_eq_trans;
                [ exact (bit_pad_cons_nd false G1 D1 (TmVar 2) (TmVar 0) HD1 Hd1 Hr)
                | exact (ipv_eq_sym _ _ _ _ _ (bit_pad_cons_nd false G1 D1 (TmVar 1) (TmVar 0) HD1 Hd2 Hr)) ] ]
        | apply ipv_eq_sym, (bit_pad_cons_nd false); [exact HD1 | exact Hd1 | apply has_type_Cons; [exact Hd2 | exact Hr]] ]. }
  pose proof (ipv_inst2 G Delta TyW2 TyTwo v' d _ HDel Hv' Hd Hprv) as H;
    cbn [fm_subst] in H; rewrite tm_subst_DyadicSucc, !tm_subst_OnesW2, !tm_subst_ZerosW2, tm_subst_Cons in H;
    cbn [tm_subst scons] in H; exact H.
Qed.

(** Every word [x : \mathsf{W}_2] with [\|x\| \sqsubseteq \|v\|] satisfies [x \le_{\mathsf{W}_2} \mathsf{TmOnesW2}(v)]. *)
Lemma dyadic_le_ones_of_norm_le_nd : forall G Delta x v,
  Forall (wf_fm G) Delta ->
  has_type G x TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm x) (TmNorm v)) ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe x (TmOnesW2 v)) TmTrue).
Proof.
  intros G Delta x v HDel Hx Hv Hnle.
  assert (Hprv : muIPV_prv [TyW2; TyW2]
    (FmBForallSub TyW2 TyW2 (TmVar 1)
      (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
             (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmOnesW2 (TmVar 1))) TmTrue)))).
  { set (phi := FmBForallSub TyW2 TyW2 (TmVar 1)
                  (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                         (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmOnesW2 (TmVar 1))) TmTrue))).
    apply (list_ind_apply [TyW2] TyTwo phi eq_refl).
    - unfold phi; eapply wf_fm_BForallSub; [reflexivity | apply T_Var; reflexivity |].
      apply WF_Imp;
        [ apply WF_Sub; apply (T_Norm _ _ TyW2); apply T_Var; reflexivity
        | apply WF_Eq; [apply has_type_DyadicLe; [apply T_Var; reflexivity | apply has_type_OnesW2, T_Var; reflexivity] | apply has_type_True; reflexivity] ].
    - unfold phi; solve_d0.
    - (* Base v = [] *)
      unfold phi, fm_subst0; rewrite fm_subst_BForallSub; cbn [fm_subst];
        rewrite !tm_subst_Norm, tm_subst_DyadicLe, tm_subst_OnesW2, ?tm_subst_True; cbn [tm_subst up_tm scons].
      set (G0 := [TyW2]); assert (Hx0 : has_type G0 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hx0 | constructor |].
      set (G1 := [TyW2; TyW2]); assert (Hx' : has_type G1 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
      apply ND_ImpI; [apply WF_Sub; apply (T_Norm _ _ TyW2); [exact Hx' | apply has_type_Nil; reflexivity] |].
      set (D1 := [FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmNil TyTwo)); FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [apply WF_Sub; apply (T_Norm _ _ TyW2); [exact Hx' | apply has_type_Nil; reflexivity] | constructor; [apply WF_Sub; [exact Hx' | apply T_Var; reflexivity] | constructor]]).
      set (Goal1 := FmEq TyTwo (TmDyadicLe (TmVar 0) (TmOnesW2 (TmNil TyTwo))) TmTrue).
      assert (HwG1 : wf_fm G1 Goal1)
        by (apply WF_Eq; [apply has_type_DyadicLe; [exact Hx' | apply has_type_OnesW2, has_type_Nil; reflexivity] | apply has_type_True; reflexivity]).
      apply (ipv_list_exhaust_nd G1 D1 TyTwo (TmVar 0) Goal1 eq_refl HD1 Hx' HwG1).
      + set (D2 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D1); assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [exact Hx' | apply has_type_Nil; reflexivity] | exact HD1]).
        assert (Hf : has_type (TyW2 :: G1) (TmDyadicLe (TmVar 0) (TmOnesW2 (TmNil TyTwo))) TyTwo)
          by (apply has_type_DyadicLe; [apply T_Var; reflexivity | apply has_type_OnesW2, has_type_Nil; reflexivity]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf (ND_Hyp _ _ G1 D2 _ eq_refl HD2 (or_introl eq_refl))) as Hc;
          unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_OnesW2, ?tm_subst_Nil in Hc; cbn [tm_subst scons] in Hc.
        eapply ipv_eq_trans; [exact Hc | apply dyadic_le_nil_l_eq_nd; [exact HD2 | apply has_type_OnesW2, has_type_Nil; reflexivity]].
      + set (G3 := [TyW2; TyTwo; TyW2; TyW2]). (* [x''; b; x'; x] *)
        set (D3 := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D1)).
        assert (Hx'' : has_type G3 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
        assert (Hb3 : has_type G3 (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
        assert (Hx'3 : has_type G3 (TmVar 2) TyW2) by (apply T_Var; reflexivity).
        assert (HD3 : Forall (wf_fm G3) D3)
          by (constructor; [apply WF_Eq; [exact Hx'3 | apply has_type_Cons; [exact Hb3 | exact Hx'']] | constructor; [apply WF_Sub; [exact Hb3 | exact Hx'3] | constructor; [apply WF_Sub; [exact Hx'' | exact Hx'3] | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HD1]]]]]).
        apply ND_BotE; [apply wf_fm_weaken; [reflexivity | apply wf_fm_weaken; [reflexivity | exact HwG1]] |].
        assert (Hn_sub : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmNil TyTwo)))).
        { assert (H0 : muIPV_nd G3 D3 (fm_shift (fm_shift (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmNil TyTwo))))))
            by (apply ND_Hyp; [reflexivity | exact HD3 | right; right; right; left; reflexivity]).
          unfold fm_shift in H0; cbn [fm_ren] in H0; rewrite !tm_ren_Norm, ?tm_ren_Nil in H0; exact H0. }
        assert (Hfn : has_type (TyW2 :: G3) (TmNorm (TmVar 0)) TyN1) by (apply (T_Norm _ _ TyW2), T_Var; reflexivity).
        pose proof (ipv_eq_cong G3 D3 _ _ _ _ _ Hfn (ND_Hyp _ _ G3 D3 _ eq_refl HD3 (or_introl eq_refl))) as Hnx';
          unfold tm_subst0 in Hnx'; simpl in Hnx'.
        assert (Hnc : muIPV_nd G3 D3 (FmEq TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (Nat.iter 5 TmSucc (TmNorm (TmVar 0))))).
        { eapply ND_OrE; [apply two_exhaust_nd; [exact HD3 | exact Hb3] | |].
          - set (D4 := FmEq TyTwo (TmVar 1) TmFalse :: D3); assert (HD4 : Forall (wf_fm G3) D4) by (constructor; [apply WF_Eq; [exact Hb3 | apply has_type_False; reflexivity] | exact HD3]).
            assert (Hfc : has_type (TyTwo :: G3) (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))) TyN1)
              by (apply (T_Norm _ _ TyW2), has_type_Cons; apply T_Var; reflexivity).
            pose proof (ipv_eq_cong G3 D4 _ _ _ _ _ Hfc (ND_Hyp _ _ G3 D4 _ eq_refl HD4 (or_introl eq_refl))) as Hk;
              unfold tm_subst0 in Hk; cbn [tm_subst] in Hk; rewrite ?tm_subst_Cons, ?tm_subst_False in Hk; cbn [tm_subst scons] in Hk.
            eapply ipv_eq_trans; [exact Hk | apply norm_cons_bit_eq_nd; [exact HD4 | left; reflexivity | exact Hx'']].
          - set (D4 := FmEq TyTwo (TmVar 1) TmTrue :: D3); assert (HD4 : Forall (wf_fm G3) D4) by (constructor; [apply WF_Eq; [exact Hb3 | apply has_type_True; reflexivity] | exact HD3]).
            assert (Hfc : has_type (TyTwo :: G3) (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))) TyN1)
              by (apply (T_Norm _ _ TyW2), has_type_Cons; apply T_Var; reflexivity).
            pose proof (ipv_eq_cong G3 D4 _ _ _ _ _ Hfc (ND_Hyp _ _ G3 D4 _ eq_refl HD4 (or_introl eq_refl))) as Hk;
              unfold tm_subst0 in Hk; cbn [tm_subst] in Hk; rewrite ?tm_subst_Cons, ?tm_subst_True in Hk; cbn [tm_subst scons] in Hk.
            eapply ipv_eq_trans; [exact Hk | apply norm_cons_bit_eq_nd; [exact HD4 | right; reflexivity | exact Hx'']]. }
        pose proof (norm_Nil_eq_3_nd G3 D3 TyTwo eq_refl eq_refl HD3) as Hnn.
        assert (Hs5_3 : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (Nat.iter 5 TmSucc (TmNorm (TmVar 0))) (nat_tally 3))).
        { eapply ipv_sub_eq_l; [eapply ipv_eq_trans; [exact Hnx' | exact Hnc] |].
          eapply ipv_sub_eq_r; [exact Hnn | exact Hn_sub]. }
        assert (H4_3 : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (nat_tally 4) (nat_tally 3))).
        { eapply ipv_sub_trans; [| exact Hs5_3].
          change (nat_tally 4) with (Nat.iter 4 TmSucc TmZeroN1).
          do 4 apply ipv_succ_mono.
          apply ipv_zero_le_nd; [exact HD3 | apply has_type_Succ, (T_Norm _ _ TyW2); exact Hx'']. }
        eapply ND_ImpE; [apply (succ_not_sub_self_nd G3 D3 (nat_tally 3)); [exact HD3 | apply has_type_nat_tally; reflexivity] | exact H4_3].
    - (* Step v = dv :: v' *)
      unfold phi; rewrite fm_ren_BForallSub, fm_subst_BForallSub; cbn [fm_ren fm_subst];
        rewrite !tm_ren_Norm, !tm_subst_Norm, tm_ren_DyadicLe, tm_subst_DyadicLe, tm_ren_OnesW2, tm_subst_OnesW2, ?tm_ren_True_local, ?tm_subst_True;
        cbn [tm_ren tm_subst up_ren up_tm scons].
      set (G1 := [TyW2; TyTwo; TyW2]). (* [v'; dv; x] *)
      assert (Hv' : has_type G1 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
      assert (Hdv : has_type G1 (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
      assert (Hx1 : has_type G1 (TmVar 2) TyW2) by (apply T_Var; reflexivity).
      set (IHf := FmBForallSub TyW2 TyW2 (TmVar 2)
                    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                           (FmEq TyTwo (TmDyadicLe (TmVar 0) (TmOnesW2 (TmVar 1))) TmTrue))).
      set (D1 := [IHf]); assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [eapply wf_fm_BForallSub; [reflexivity | exact Hx1 | apply WF_Imp; [apply WF_Sub; apply (T_Norm _ _ TyW2); apply T_Var; reflexivity | apply WF_Eq; [apply has_type_DyadicLe; [apply T_Var; reflexivity | apply has_type_OnesW2, T_Var; reflexivity] | apply has_type_True; reflexivity]]] | constructor]).
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [reflexivity | exact Hx1 | exact HD1 |].
      set (G2 := TyW2 :: G1). (* [x'; v'; dv; x] *)
      assert (Hx' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
      assert (Hv'2 : has_type G2 (TmVar 1) TyW2) by (apply T_Var; reflexivity).
      assert (Hdv2 : has_type G2 (TmVar 2) TyTwo) by (apply T_Var; reflexivity).
      apply ND_ImpI; [apply WF_Sub; apply (T_Norm _ _ TyW2); [exact Hx' | apply has_type_Cons; [exact Hdv2 | exact Hv'2]] |].
      set (D2 := FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyTwo (TmVar 2) (TmVar 1)))
                 :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)
                 :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; apply (T_Norm _ _ TyW2); [exact Hx' | apply has_type_Cons; [exact Hdv2 | exact Hv'2]] | constructor; [apply WF_Sub; [exact Hx' | apply T_Var; reflexivity] | apply Forall_map_fm_shift; [reflexivity | exact HD1]]]).
      set (Goal2 := FmEq TyTwo (TmDyadicLe (TmVar 0) (TmOnesW2 (TmCons TyTwo (TmVar 2) (TmVar 1)))) TmTrue).
      assert (HwG2 : wf_fm G2 Goal2)
        by (apply WF_Eq; [apply has_type_DyadicLe; [exact Hx' | apply has_type_OnesW2, has_type_Cons; [exact Hdv2 | exact Hv'2]] | apply has_type_True; reflexivity]).
      apply (ipv_list_exhaust_nd G2 D2 TyTwo (TmVar 0) Goal2 eq_refl HD2 Hx' HwG2).
      + set (D3 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D2); assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [exact Hx' | apply has_type_Nil; reflexivity] | exact HD2]).
        assert (Hf : has_type (TyW2 :: G2) (TmDyadicLe (TmVar 0) (TmOnesW2 (TmCons TyTwo (TmVar 3) (TmVar 2)))) TyTwo)
          by (apply has_type_DyadicLe; [apply T_Var; reflexivity | apply has_type_OnesW2, has_type_Cons; apply T_Var; reflexivity]).
        pose proof (ipv_eq_cong G2 D3 _ _ _ _ _ Hf (ND_Hyp _ _ G2 D3 _ eq_refl HD3 (or_introl eq_refl))) as Hc;
          unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_OnesW2, ?tm_subst_Cons in Hc; cbn [tm_subst scons] in Hc.
        eapply ipv_eq_trans; [exact Hc | apply dyadic_le_nil_l_eq_nd; [exact HD3 | apply has_type_OnesW2, has_type_Cons; [exact Hdv2 | exact Hv'2]]].
      + set (G4 := [TyW2; TyTwo; TyW2; TyW2; TyTwo; TyW2]). (* [x''; b; x'; v'; dv; x] *)
        set (D4 := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D2)).
        assert (Hx'' : has_type G4 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
        assert (Hb4 : has_type G4 (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
        assert (Hx'4 : has_type G4 (TmVar 2) TyW2) by (apply T_Var; reflexivity).
        assert (Hv'4 : has_type G4 (TmVar 3) TyW2) by (apply T_Var; reflexivity).
        assert (Hdv4 : has_type G4 (TmVar 4) TyTwo) by (apply T_Var; reflexivity).
        assert (Hx4 : has_type G4 (TmVar 5) TyW2) by (apply T_Var; reflexivity).
        assert (HD4 : Forall (wf_fm G4) D4)
          by (constructor; [apply WF_Eq; [exact Hx'4 | apply has_type_Cons; [exact Hb4 | exact Hx'']] | constructor; [apply WF_Sub; [exact Hb4 | exact Hx'4] | constructor; [apply WF_Sub; [exact Hx'' | exact Hx'4] | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HD2]]]]]).
        unfold Goal2, fm_shift; cbn [fm_ren]; rewrite !tm_ren_DyadicLe, !tm_ren_OnesW2, !tm_ren_Cons, ?tm_ren_True_local; cbn [tm_ren].
        assert (Hx''_sub_x : muIPV_nd G4 D4 (FmSub TyW2 TyW2 (TmVar 0) (TmVar 5))).
        { eapply ipv_sub_trans; [apply ND_Hyp; [reflexivity | exact HD4 | right; right; left; reflexivity] |].
          assert (H0 : muIPV_nd G4 D4 (fm_shift (fm_shift (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))))
            by (apply ND_Hyp; [reflexivity | exact HD4 | right; right; right; right; left; reflexivity]).
          exact H0. }
        assert (Hn_sub4 : muIPV_nd G4 D4 (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmCons TyTwo (TmVar 4) (TmVar 3))))).
        { assert (H0 : muIPV_nd G4 D4 (fm_shift (fm_shift (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyTwo (TmVar 2) (TmVar 1)))))))
            by (apply ND_Hyp; [reflexivity | exact HD4 | right; right; right; left; reflexivity]).
          unfold fm_shift in H0; cbn [fm_ren] in H0; rewrite !tm_ren_Norm, !tm_ren_Cons in H0; exact H0. }
        assert (Hnc_l : muIPV_nd G4 D4 (FmEq TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (Nat.iter 5 TmSucc (TmNorm (TmVar 0))))).
        { eapply ND_OrE; [apply two_exhaust_nd; [exact HD4 | exact Hb4] | |].
          - set (D5 := FmEq TyTwo (TmVar 1) TmFalse :: D4); assert (HD5 : Forall (wf_fm G4) D5) by (constructor; [apply WF_Eq; [exact Hb4 | apply has_type_False; reflexivity] | exact HD4]).
            assert (Hfc : has_type (TyTwo :: G4) (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))) TyN1) by (apply (T_Norm _ _ TyW2), has_type_Cons; apply T_Var; reflexivity).
            pose proof (ipv_eq_cong G4 D5 _ _ _ _ _ Hfc (ND_Hyp _ _ G4 D5 _ eq_refl HD5 (or_introl eq_refl))) as Hk;
              unfold tm_subst0 in Hk; cbn [tm_subst] in Hk; rewrite ?tm_subst_Cons, ?tm_subst_False in Hk; cbn [tm_subst scons] in Hk.
            eapply ipv_eq_trans; [exact Hk | apply norm_cons_bit_eq_nd; [exact HD5 | left; reflexivity | exact Hx'']].
          - set (D5 := FmEq TyTwo (TmVar 1) TmTrue :: D4); assert (HD5 : Forall (wf_fm G4) D5) by (constructor; [apply WF_Eq; [exact Hb4 | apply has_type_True; reflexivity] | exact HD4]).
            assert (Hfc : has_type (TyTwo :: G4) (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))) TyN1) by (apply (T_Norm _ _ TyW2), has_type_Cons; apply T_Var; reflexivity).
            pose proof (ipv_eq_cong G4 D5 _ _ _ _ _ Hfc (ND_Hyp _ _ G4 D5 _ eq_refl HD5 (or_introl eq_refl))) as Hk;
              unfold tm_subst0 in Hk; cbn [tm_subst] in Hk; rewrite ?tm_subst_Cons, ?tm_subst_True in Hk; cbn [tm_subst scons] in Hk.
            eapply ipv_eq_trans; [exact Hk | apply norm_cons_bit_eq_nd; [exact HD5 | right; reflexivity | exact Hx'']]. }
        assert (Hnc_r : muIPV_nd G4 D4 (FmEq TyN1 (TmNorm (TmCons TyTwo (TmVar 4) (TmVar 3))) (Nat.iter 5 TmSucc (TmNorm (TmVar 3))))).
        { eapply ND_OrE; [apply two_exhaust_nd; [exact HD4 | exact Hdv4] | |].
          - set (D5 := FmEq TyTwo (TmVar 4) TmFalse :: D4); assert (HD5 : Forall (wf_fm G4) D5) by (constructor; [apply WF_Eq; [exact Hdv4 | apply has_type_False; reflexivity] | exact HD4]).
            assert (Hfc : has_type (TyTwo :: G4) (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 4))) TyN1) by (apply (T_Norm _ _ TyW2), has_type_Cons; apply T_Var; reflexivity).
            pose proof (ipv_eq_cong G4 D5 _ _ _ _ _ Hfc (ND_Hyp _ _ G4 D5 _ eq_refl HD5 (or_introl eq_refl))) as Hk;
              unfold tm_subst0 in Hk; cbn [tm_subst] in Hk; rewrite ?tm_subst_Cons, ?tm_subst_False in Hk; cbn [tm_subst scons] in Hk.
            eapply ipv_eq_trans; [exact Hk | apply norm_cons_bit_eq_nd; [exact HD5 | left; reflexivity | exact Hv'4]].
          - set (D5 := FmEq TyTwo (TmVar 4) TmTrue :: D4); assert (HD5 : Forall (wf_fm G4) D5) by (constructor; [apply WF_Eq; [exact Hdv4 | apply has_type_True; reflexivity] | exact HD4]).
            assert (Hfc : has_type (TyTwo :: G4) (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 4))) TyN1) by (apply (T_Norm _ _ TyW2), has_type_Cons; apply T_Var; reflexivity).
            pose proof (ipv_eq_cong G4 D5 _ _ _ _ _ Hfc (ND_Hyp _ _ G4 D5 _ eq_refl HD5 (or_introl eq_refl))) as Hk;
              unfold tm_subst0 in Hk; cbn [tm_subst] in Hk; rewrite ?tm_subst_Cons, ?tm_subst_True in Hk; cbn [tm_subst scons] in Hk.
            eapply ipv_eq_trans; [exact Hk | apply norm_cons_bit_eq_nd; [exact HD5 | right; reflexivity | exact Hv'4]]. }
        assert (Hfn : has_type (TyW2 :: G4) (TmNorm (TmVar 0)) TyN1) by (apply (T_Norm _ _ TyW2), T_Var; reflexivity).
        pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hfn (ND_Hyp _ _ G4 D4 _ eq_refl HD4 (or_introl eq_refl))) as Hnx';
          unfold tm_subst0 in Hnx'; simpl in Hnx'.
        assert (Hs5_sub : muIPV_nd G4 D4 (FmSub TyN1 TyN1 (Nat.iter 5 TmSucc (TmNorm (TmVar 0))) (Nat.iter 5 TmSucc (TmNorm (TmVar 3))))).
        { eapply ipv_sub_eq_l; [eapply ipv_eq_trans; [exact Hnx' | exact Hnc_l] |].
          eapply ipv_sub_eq_r; [exact Hnc_r | exact Hn_sub4]. }
        assert (Hx''_nle : muIPV_nd G4 D4 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 3)))).
        { apply (nd_iff_l _ _ _ _ _ _ (succ_cancel_nd G4 D4 _ _ HD4 (T_Norm _ _ _ Hx'') (T_Norm _ _ _ Hv'4))).
          apply (nd_iff_l _ _ _ _ _ _ (succ_cancel_nd G4 D4 _ _ HD4 (has_type_Succ _ _ (T_Norm _ _ _ Hx'')) (has_type_Succ _ _ (T_Norm _ _ _ Hv'4)))).
          apply (nd_iff_l _ _ _ _ _ _ (succ_cancel_nd G4 D4 _ _ HD4 (has_type_iter_Succ 2 _ _ (T_Norm _ _ _ Hx'')) (has_type_iter_Succ 2 _ _ (T_Norm _ _ _ Hv'4)))).
          apply (nd_iff_l _ _ _ _ _ _ (succ_cancel_nd G4 D4 _ _ HD4 (has_type_iter_Succ 3 _ _ (T_Norm _ _ _ Hx'')) (has_type_iter_Succ 3 _ _ (T_Norm _ _ _ Hv'4)))).
          exact (nd_iff_l _ _ _ _ _ _ (succ_cancel_nd G4 D4 _ _ HD4 (has_type_iter_Succ 4 _ _ (T_Norm _ _ _ Hx'')) (has_type_iter_Succ 4 _ _ (T_Norm _ _ _ Hv'4))) Hs5_sub). }
        assert (HIH4 : muIPV_nd G4 D4 (fm_shift (fm_shift (fm_shift IHf))))
          by (apply ND_Hyp; [reflexivity | exact HD4 | right; right; right; right; right; left; reflexivity]).
        unfold IHf, fm_shift in HIH4; rewrite !fm_ren_BForallSub in HIH4; cbn [fm_ren tm_ren up_ren] in HIH4;
          rewrite ?tm_ren_Norm, !tm_ren_DyadicLe, !tm_ren_OnesW2, ?tm_ren_True_local in HIH4; cbn [tm_ren up_ren] in HIH4.
        pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                      G4 D4 TyW2 TyW2 (TmVar 0) (TmVar 5) _ Hx'' Hx4 HIH4 Hx''_sub_x) as Hinst.
        unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
          rewrite ?tm_subst_Norm, tm_subst_DyadicLe, tm_subst_OnesW2, ?tm_subst_True in Hinst; cbn [tm_subst scons] in Hinst.
        pose proof (ND_ImpE _ _ _ _ _ _ Hinst Hx''_nle) as Hle_tail.
        assert (Hones_c : muIPV_nd G4 D4
          (FmEq TyW2 (TmOnesW2 (TmCons TyTwo (TmVar 4) (TmVar 3)))
                     (TmCons TyTwo TmTrue (TmOnesW2 (TmVar 3)))))
          by (exact (bit_pad_cons_nd true G4 D4 (TmVar 4) (TmVar 3) HD4 Hdv4 Hv'4)).
        assert (Hf_dl1 : has_type (TyW2 :: G4) (TmDyadicLe (TmVar 0) (TmOnesW2 (TmCons TyTwo (TmVar 5) (TmVar 4)))) TyTwo)
          by (apply has_type_DyadicLe; [apply T_Var; reflexivity | apply has_type_OnesW2, has_type_Cons; apply T_Var; reflexivity]).
        assert (Hf_dl2 : has_type (TyW2 :: G4) (TmDyadicLe (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmVar 0)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_Cons; apply T_Var; reflexivity | apply T_Var; reflexivity]).
        pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hf_dl1 (ND_Hyp _ _ G4 D4 _ eq_refl HD4 (or_introl eq_refl))) as C1;
          unfold tm_subst0 in C1; rewrite !tm_subst_DyadicLe, ?tm_subst_OnesW2, ?tm_subst_Cons in C1; cbn [tm_subst scons] in C1.
        pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hf_dl2 Hones_c) as C2;
          unfold tm_subst0 in C2; rewrite !tm_subst_DyadicLe, ?tm_subst_OnesW2, ?tm_subst_Cons in C2; cbn [tm_subst scons] in C2.
        eapply ipv_eq_trans; [exact C1 | eapply ipv_eq_trans; [exact C2 |]].
        eapply ND_OrE; [apply two_exhaust_nd; [exact HD4 | exact Hb4] | |].
        * set (D5 := FmEq TyTwo (TmVar 1) TmFalse :: D4); assert (HD5 : Forall (wf_fm G4) D5) by (constructor; [apply WF_Eq; [exact Hb4 | apply has_type_False; reflexivity] | exact HD4]).
          assert (Hf_b : has_type (TyTwo :: G4) (TmDyadicLe (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo TmTrue (TmOnesW2 (TmVar 4)))) TyTwo)
            by (apply has_type_DyadicLe; [apply has_type_Cons; apply T_Var; reflexivity | apply has_type_Cons; [apply has_type_True; reflexivity | apply has_type_OnesW2, T_Var; reflexivity]]).
          pose proof (ipv_eq_cong G4 D5 _ _ _ _ _ Hf_b (ND_Hyp _ _ G4 D5 _ eq_refl HD5 (or_introl eq_refl))) as Cb;
            unfold tm_subst0 in Cb; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, ?tm_subst_False, ?tm_subst_True, ?tm_subst_OnesW2 in Cb; cbn [tm_subst scons] in Cb.
          eapply ipv_eq_trans; [exact Cb |].
          eapply ipv_eq_trans;
            [ exact (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd G4 D5 (TmVar 0) (TmOnesW2 (TmVar 3)) HD5 Hx'' (has_type_OnesW2 _ _ Hv'4)))))
            | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hb4 | apply has_type_False; reflexivity] | exact Hle_tail] ].
        * set (D5 := FmEq TyTwo (TmVar 1) TmTrue :: D4); assert (HD5 : Forall (wf_fm G4) D5) by (constructor; [apply WF_Eq; [exact Hb4 | apply has_type_True; reflexivity] | exact HD4]).
          assert (Hf_b : has_type (TyTwo :: G4) (TmDyadicLe (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo TmTrue (TmOnesW2 (TmVar 4)))) TyTwo)
            by (apply has_type_DyadicLe; [apply has_type_Cons; apply T_Var; reflexivity | apply has_type_Cons; [apply has_type_True; reflexivity | apply has_type_OnesW2, T_Var; reflexivity]]).
          pose proof (ipv_eq_cong G4 D5 _ _ _ _ _ Hf_b (ND_Hyp _ _ G4 D5 _ eq_refl HD5 (or_introl eq_refl))) as Cb;
            unfold tm_subst0 in Cb; rewrite !tm_subst_DyadicLe, ?tm_subst_Cons, ?tm_subst_False, ?tm_subst_True, ?tm_subst_OnesW2 in Cb; cbn [tm_subst scons] in Cb.
          eapply ipv_eq_trans; [exact Cb |].
          eapply ipv_eq_trans;
            [ exact (proj1 (proj2 (dyadic_le_cons_eqs_nd G4 D5 (TmVar 0) (TmOnesW2 (TmVar 3)) HD5 Hx'' (has_type_OnesW2 _ _ Hv'4))))
            | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hb4 | apply has_type_True; reflexivity] | exact Hle_tail] ]. }
  pose proof (ipv_inst2 G Delta TyW2 TyW2 v x _ HDel Hv Hx Hprv) as Hall;
    rewrite fm_subst_BForallSub in Hall; cbn [fm_subst] in Hall;
    rewrite !tm_subst_Norm, tm_subst_DyadicLe, tm_subst_OnesW2, ?tm_subst_True in Hall; cbn [tm_subst up_tm scons] in Hall.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyW2 TyW2 x x _ Hx Hx Hall (sub_refl_nd TyW2 G Delta x eq_refl HDel Hx)) as Himp.
  unfold fm_subst0 in Himp; cbn [fm_subst] in Himp;
    rewrite !tm_subst_Norm, tm_subst_DyadicLe, tm_subst_OnesW2, ?tm_subst_True, !tm_subst_scons_shift in Himp; cbn [tm_subst scons] in Himp.
  exact (ND_ImpE _ _ _ _ _ _ Himp Hnle).
Qed.

(* ========================================================================= *)
(** ** Constant-Norm Binary Search Bisection and Theorem 7.8(a) *)
(* ========================================================================= *)

Local Opaque TmApp TmBitPad TmDyadicSucc TmDyadicLe.

Lemma iter_succ_le_more_nd : forall k G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (Nat.iter k TmSucc n)).
Proof.
  induction k as [|k IH]; intros G Delta n HDel Hn.
  - exact (sub_refl_nd TyN1 G Delta n eq_refl HDel Hn).
  - simpl; eapply ipv_sub_trans;
      [ exact (IH G Delta n HDel Hn)
      | apply n_sub_succ_n_nd; [exact HDel | apply has_type_iter_Succ; exact Hn] ].
Qed.

Lemma add_iter_succ_shift_nd : forall k G Delta a b,
  Forall (wf_fm G) Delta ->
  has_type G a TyN1 ->
  has_type G b TyN1 ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmAdd a (Nat.iter k TmSucc b))
               (TmAdd (Nat.iter k TmSucc a) b)).
Proof.
  induction k as [|k IH]; intros G Delta a b HDel Ha Hb.
  - simpl; apply ND_EqI; [exact HDel | apply T_Add; [exact Ha | exact Hb]].
  - pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
    assert (Hkb : has_type G (Nat.iter k TmSucc b) TyN1) by (apply has_type_iter_Succ; exact Hb).
    assert (Hka : has_type G (Nat.iter k TmSucc a) TyN1) by (apply has_type_iter_Succ; exact Ha).
    change (Nat.iter (S k) TmSucc b) with (TmSucc (Nat.iter k TmSucc b)).
    change (Nat.iter (S k) TmSucc a) with (TmSucc (Nat.iter k TmSucc a)).
    eapply ipv_eq_trans; [exact (ipv_add_succ_r_nd G Delta a _ HDel Ha Hkb) |].
    assert (Hfs : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1)
      by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfs (IH G Delta a b HDel Ha Hb)) as Hc;
      unfold tm_subst0 in Hc; simpl in Hc.
    eapply ipv_eq_trans; [exact Hc |].
    apply ipv_eq_sym, ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ b Hka Hb)].
Qed.

Lemma norm_cons_any_bit_eq_nd : forall G Delta b w,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo b w)) (Nat.iter 5 TmSucc (TmNorm w))).
Proof.
  intros G Delta b w HDel Hb Hw; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact Hb] | |].
  - set (D1 := FmEq TyTwo b TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hb | apply has_type_False; exact Hctx] | exact HDel]).
    assert (Hfc : has_type (TyTwo :: G) (TmNorm (TmCons TyTwo (TmVar 0) (tm_shift w))) TyN1)
      by (apply (T_Norm _ _ TyW2), has_type_Cons; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | apply has_type_weaken; [reflexivity | exact Hw]]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfc (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc;
      unfold tm_subst0 in Hc; cbn [tm_subst] in Hc; rewrite ?tm_subst_Cons, ?tm_subst_False, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
    eapply ipv_eq_trans; [exact Hc | apply norm_cons_bit_eq_nd; [exact HD1 | left; reflexivity | exact Hw]].
  - set (D1 := FmEq TyTwo b TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hb | apply has_type_True; exact Hctx] | exact HDel]).
    assert (Hfc : has_type (TyTwo :: G) (TmNorm (TmCons TyTwo (TmVar 0) (tm_shift w))) TyN1)
      by (apply (T_Norm _ _ TyW2), has_type_Cons; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | apply has_type_weaken; [reflexivity | exact Hw]]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfc (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc;
      unfold tm_subst0 in Hc; cbn [tm_subst] in Hc; rewrite ?tm_subst_Cons, ?tm_subst_True, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
    eapply ipv_eq_trans; [exact Hc | apply norm_cons_bit_eq_nd; [exact HD1 | right; reflexivity | exact Hw]].
Qed.

Definition bisect_mid_tm (rem' p : tm) : tm :=
  TmApp TyTwo (TmOnesW2 rem') (TmCons TyTwo TmFalse p).
Arguments bisect_mid_tm : simpl never.

Lemma has_type_bisect_mid_tm : forall G rem' p,
  has_type G rem' TyW2 ->
  has_type G p TyW2 ->
  has_type G (bisect_mid_tm rem' p) TyW2.
Proof.
  intros G rem' p Hr Hp; pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
  unfold bisect_mid_tm; apply has_type_App;
    [ reflexivity
    | apply has_type_OnesW2; exact Hr
    | apply has_type_Cons; [apply has_type_False; exact Hctx | exact Hp] ].
Qed.

Lemma tm_ren_bisect_mid_tm : forall xi rem' p,
  tm_ren xi (bisect_mid_tm rem' p) = bisect_mid_tm (tm_ren xi rem') (tm_ren xi p).
Proof.
  intros; unfold bisect_mid_tm;
    rewrite tm_ren_App, tm_ren_OnesW2, tm_ren_Cons, tm_ren_False_local; reflexivity.
Qed.

Lemma tm_subst_bisect_mid_tm : forall sig rem' p,
  tm_subst sig (bisect_mid_tm rem' p) = bisect_mid_tm (tm_subst sig rem') (tm_subst sig p).
Proof.
  intros; unfold bisect_mid_tm;
    rewrite tm_subst_App, tm_subst_OnesW2, tm_subst_Cons, tm_subst_False; reflexivity.
Qed.

Definition bisect_step_body (chi0 st : tm) : tm :=
  TmCase (TmOut (TmFst st))
    (tm_shift st)
    (TmPair (TmSnd (TmVar 0))
      (TmCons TyTwo
        (tm_subst (scons (bisect_mid_tm (TmSnd (TmVar 0)) (TmSnd (tm_shift st)))
                         (fun i => TmVar (S i))) chi0)
        (TmSnd (tm_shift st)))).
Arguments bisect_step_body : simpl never.

Lemma has_type_bisect_step_body : forall G chi0 st,
  has_type (TyW2 :: G) chi0 TyTwo ->
  has_type G st (TyProd TyW2 TyW2) ->
  has_type G (bisect_step_body chi0 st) (TyProd TyW2 TyW2).
Proof.
  intros G chi0 st Hchi Hst; pose proof (has_type_wf_ctx _ _ _ Hst) as Hctx.
  set (PW := TyProd TyTwo TyW2).
  assert (HcPW : wf_ctx (PW :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hout : has_type G (TmOut (TmFst st)) (TySum TyOne PW)).
  { change (TySum TyOne PW) with (unfold_mu (FList TyTwo)).
    apply T_Out; eapply T_Fst; exact Hst. }
  unfold bisect_step_body; eapply T_Case; [exact Hout | apply has_type_weaken; [reflexivity | exact Hst] |].
  assert (Hrem : has_type (PW :: G) (TmSnd (TmVar 0)) TyW2)
    by (eapply T_Snd, T_Var; [exact HcPW | reflexivity]).
  assert (Hp : has_type (PW :: G) (TmSnd (tm_shift st)) TyW2)
    by (eapply T_Snd, has_type_weaken; [reflexivity | exact Hst]).
  assert (Hmid : has_type (PW :: G) (bisect_mid_tm (TmSnd (TmVar 0)) (TmSnd (tm_shift st))) TyW2)
    by (apply has_type_bisect_mid_tm; [exact Hrem | exact Hp]).
  apply T_Pair; [exact Hrem |].
  apply has_type_Cons; [| exact Hp].
  apply (has_type_subst (TyW2 :: G) (PW :: G) _ chi0 TyTwo Hchi HcPW).
  intros [|i] ty Hi; simpl in *; [inversion Hi; subst; exact Hmid | apply T_Var; [exact HcPW | exact Hi]].
Qed.

Lemma tm_ren_bisect_step_body : forall xi chi0 st,
  tm_ren xi (bisect_step_body chi0 st) =
  bisect_step_body (tm_ren (up_ren xi) chi0) (tm_ren xi st).
Proof.
  intros xi chi0 st; unfold bisect_step_body; cbn [tm_ren]; rewrite ?tm_ren_Cons.
  f_equal.
  - unfold tm_shift; rewrite !tm_ren_comp; reflexivity.
  - f_equal; f_equal.
    + rewrite tm_ren_subst, tm_subst_ren; apply tm_subst_ext; intros [|i]; cbn [scons up_ren].
      * rewrite tm_ren_bisect_mid_tm; cbn [tm_ren]; f_equal;
          f_equal; unfold tm_shift; rewrite !tm_ren_comp; reflexivity.
      * reflexivity.
    + cbn [tm_ren]; f_equal; unfold tm_shift; rewrite !tm_ren_comp; reflexivity.
Qed.

Lemma tm_subst_bisect_step_body : forall sig chi0 st,
  tm_subst sig (bisect_step_body chi0 st) =
  bisect_step_body (tm_subst (up_tm sig) chi0) (tm_subst sig st).
Proof.
  intros sig chi0 st; unfold bisect_step_body; cbn [tm_subst]; rewrite ?tm_subst_Cons.
  f_equal.
  - unfold tm_shift; rewrite tm_subst_ren, tm_ren_subst; reflexivity.
  - f_equal; f_equal.
    + rewrite !tm_subst_comp; apply tm_subst_ext; intros [|i]; cbn [scons up_tm].
      * rewrite tm_subst_bisect_mid_tm; cbn [tm_subst]; f_equal;
          f_equal; unfold tm_shift; rewrite tm_subst_ren, tm_ren_subst; reflexivity.
      * cbn [tm_subst scons up_tm]; unfold tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity.
    + cbn [tm_subst]; f_equal; unfold tm_shift; rewrite tm_subst_ren, tm_ren_subst; reflexivity.
Qed.

Lemma bisect_step_fst_nil_nd : forall G Delta chi0 st,
  Forall (wf_fm G) Delta ->
  has_type (TyW2 :: G) chi0 TyTwo ->
  has_type G st (TyProd TyW2 TyW2) ->
  muIPV_nd G Delta (FmEq TyW2 (TmFst st) (TmNil TyTwo)) ->
  muIPV_nd G Delta (FmEq (TyProd TyW2 TyW2) (bisect_step_body chi0 st) st).
Proof.
  intros G Delta chi0 st HDel Hchi Hst Hfst.
  pose proof (has_type_wf_ctx _ _ _ Hst) as Hctx.
  set (PW := TyProd TyTwo TyW2).
  set (t_nil := tm_shift st).
  set (t_cons := TmPair (TmSnd (TmVar 0))
                   (TmCons TyTwo
                     (tm_subst (scons (bisect_mid_tm (TmSnd (TmVar 0)) (TmSnd (tm_shift st)))
                                      (fun i => TmVar (S i))) chi0)
                     (TmSnd (tm_shift st)))).
  assert (Htnil : has_type (TyOne :: G) t_nil (TyProd TyW2 TyW2))
    by (apply has_type_weaken; [reflexivity | exact Hst]).
  assert (Htcons : has_type (PW :: G) t_cons (TyProd TyW2 TyW2)).
  { assert (HcPW : wf_ctx (PW :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hr : has_type (PW :: G) (TmSnd (TmVar 0)) TyW2) by (eapply T_Snd, T_Var; [exact HcPW | reflexivity]).
    assert (Hp : has_type (PW :: G) (TmSnd (tm_shift st)) TyW2) by (eapply T_Snd, has_type_weaken; [reflexivity | exact Hst]).
    unfold t_cons; apply T_Pair; [exact Hr | apply has_type_Cons; [| exact Hp]].
    apply (has_type_subst (TyW2 :: G) (PW :: G) _ chi0 TyTwo Hchi HcPW).
    intros [|i] ty Hi; simpl in *; [inversion Hi; subst; apply has_type_bisect_mid_tm; [exact Hr | exact Hp] | apply T_Var; [exact HcPW | exact Hi]]. }
  assert (Hfc : has_type (TyW2 :: G) (TmCase (TmOut (TmVar 0)) (tm_ren (up_ren S) t_nil) (tm_ren (up_ren S) t_cons)) (TyProd TyW2 TyW2)).
  { assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    apply T_Case with (sigma := TyOne) (tau := PW).
    - change (TySum TyOne PW) with (unfold_mu (FList TyTwo)).
      apply T_Out, T_Var; [exact Hc1 | reflexivity].
    - apply (has_type_ren (TyOne :: G) (TyOne :: TyW2 :: G) (up_ren S) t_nil _ Htnil);
        [apply wf_ctx_cons; [reflexivity | exact Hc1] | intros [|k] ty Hk; exact Hk].
    - apply (has_type_ren (PW :: G) (PW :: TyW2 :: G) (up_ren S) t_cons _ Htcons);
        [apply wf_ctx_cons; [reflexivity | exact Hc1] | intros [|k] ty Hk; exact Hk]. }
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfc Hfst) as Hc;
    unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc.
  replace (tm_subst (up_tm (scons (TmFst st) TmVar)) (tm_ren (up_ren S) t_nil)) with t_nil in Hc
    by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  replace (tm_subst (up_tm (scons (TmNil TyTwo) TmVar)) (tm_ren (up_ren S) t_nil)) with t_nil in Hc
    by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  replace (tm_subst (up_tm (scons (TmFst st) TmVar)) (tm_ren (up_ren S) t_cons)) with t_cons in Hc
    by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  replace (tm_subst (up_tm (scons (TmNil TyTwo) TmVar)) (tm_ren (up_ren S) t_cons)) with t_cons in Hc
    by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  eapply ipv_eq_trans; [exact Hc |].
  pose proof (case_out_list_nil_nd G Delta TyTwo (TyProd TyW2 TyW2) t_nil t_cons eq_refl HDel Htnil Htcons) as Hnil.
  unfold t_nil in Hnil at 2; rewrite tm_subst0_shift in Hnil; exact Hnil.
Qed.

Lemma bisect_step_fst_cons_nd : forall G Delta chi0 st d rem',
  Forall (wf_fm G) Delta ->
  has_type (TyW2 :: G) chi0 TyTwo ->
  has_type G st (TyProd TyW2 TyW2) ->
  has_type G d TyTwo ->
  has_type G rem' TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmFst st) (TmCons TyTwo d rem')) ->
  muIPV_nd G Delta
    (FmEq (TyProd TyW2 TyW2)
      (bisect_step_body chi0 st)
      (TmPair rem'
        (TmCons TyTwo
          (tm_subst0 (bisect_mid_tm rem' (TmSnd st)) chi0)
          (TmSnd st)))).
Proof.
  intros G Delta chi0 st d rem' HDel Hchi Hst Hd Hrem Hfst.
  pose proof (has_type_wf_ctx _ _ _ Hst) as Hctx.
  set (PW := TyProd TyTwo TyW2).
  set (t_nil := tm_shift st).
  set (t_cons := TmPair (TmSnd (TmVar 0))
                   (TmCons TyTwo
                     (tm_subst (scons (bisect_mid_tm (TmSnd (TmVar 0)) (TmSnd (tm_shift st)))
                                      (fun i => TmVar (S i))) chi0)
                     (TmSnd (tm_shift st)))).
  assert (Htnil : has_type (TyOne :: G) t_nil (TyProd TyW2 TyW2))
    by (apply has_type_weaken; [reflexivity | exact Hst]).
  assert (Htcons : has_type (PW :: G) t_cons (TyProd TyW2 TyW2)).
  { assert (HcPW : wf_ctx (PW :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hr : has_type (PW :: G) (TmSnd (TmVar 0)) TyW2) by (eapply T_Snd, T_Var; [exact HcPW | reflexivity]).
    assert (Hp : has_type (PW :: G) (TmSnd (tm_shift st)) TyW2) by (eapply T_Snd, has_type_weaken; [reflexivity | exact Hst]).
    unfold t_cons; apply T_Pair; [exact Hr | apply has_type_Cons; [| exact Hp]].
    apply (has_type_subst (TyW2 :: G) (PW :: G) _ chi0 TyTwo Hchi HcPW).
    intros [|i] ty Hi; simpl in *; [inversion Hi; subst; apply has_type_bisect_mid_tm; [exact Hr | exact Hp] | apply T_Var; [exact HcPW | exact Hi]]. }
  assert (Hfc : has_type (TyW2 :: G) (TmCase (TmOut (TmVar 0)) (tm_ren (up_ren S) t_nil) (tm_ren (up_ren S) t_cons)) (TyProd TyW2 TyW2)).
  { assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    apply T_Case with (sigma := TyOne) (tau := PW).
    - change (TySum TyOne PW) with (unfold_mu (FList TyTwo)).
      apply T_Out, T_Var; [exact Hc1 | reflexivity].
    - apply (has_type_ren (TyOne :: G) (TyOne :: TyW2 :: G) (up_ren S) t_nil _ Htnil);
        [apply wf_ctx_cons; [reflexivity | exact Hc1] | intros [|k] ty Hk; exact Hk].
    - apply (has_type_ren (PW :: G) (PW :: TyW2 :: G) (up_ren S) t_cons _ Htcons);
        [apply wf_ctx_cons; [reflexivity | exact Hc1] | intros [|k] ty Hk; exact Hk]. }
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfc Hfst) as Hc;
    unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc.
  replace (tm_subst (up_tm (scons (TmFst st) TmVar)) (tm_ren (up_ren S) t_nil)) with t_nil in Hc
    by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  replace (tm_subst (up_tm (scons (TmCons TyTwo d rem') TmVar)) (tm_ren (up_ren S) t_nil)) with t_nil in Hc
    by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  replace (tm_subst (up_tm (scons (TmFst st) TmVar)) (tm_ren (up_ren S) t_cons)) with t_cons in Hc
    by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  replace (tm_subst (up_tm (scons (TmCons TyTwo d rem') TmVar)) (tm_ren (up_ren S) t_cons)) with t_cons in Hc
    by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  eapply ipv_eq_trans; [exact Hc |].
  pose proof (case_out_list_cons_nd G Delta TyTwo (TyProd TyW2 TyW2) d rem' t_nil t_cons eq_refl HDel Hd Hrem Htnil Htcons) as Hcons.
  eapply ipv_eq_trans; [exact Hcons |].
  unfold t_cons, tm_subst0; cbn [tm_subst]; rewrite ?tm_subst_Cons, !tm_subst_comp;
    cbn [tm_subst scons]; rewrite !tm_subst_scons_shift.
  assert (Hsnd_eq : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair d rem')) rem'))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2 d rem' Hd Hrem)]).
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hp : has_type G (TmSnd st) TyW2) by (eapply T_Snd; exact Hst).
  assert (Hfr : has_type (TyW2 :: G)
    (TmPair (TmVar 0)
      (TmCons TyTwo
        (tm_subst (scons (bisect_mid_tm (TmVar 0) (tm_shift (TmSnd st))) (fun i => TmVar (S i))) chi0)
        (tm_shift (TmSnd st)))) (TyProd TyW2 TyW2)).
  { apply T_Pair; [apply T_Var; [exact Hc1 | reflexivity] |].
    apply has_type_Cons; [| apply has_type_weaken; [reflexivity | exact Hp]].
    apply (has_type_subst (TyW2 :: G) (TyW2 :: G) _ chi0 TyTwo Hchi Hc1).
    intros [|i] ty Hi; simpl in *;
      [ inversion Hi; subst; apply has_type_bisect_mid_tm;
          [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; [reflexivity | exact Hp]]
      | apply T_Var; [exact Hc1 | exact Hi] ]. }
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfr Hsnd_eq) as Hr_eq.
  unfold tm_subst0 in Hr_eq; cbn [tm_subst] in Hr_eq;
    rewrite ?tm_subst_Cons, !tm_subst_comp, !tm_subst_scons_shift in Hr_eq;
    cbn [tm_subst scons] in Hr_eq.
  replace (tm_subst (fun x => tm_subst (scons (TmSnd (TmPair d rem')) TmVar)
                      (scons (bisect_mid_tm (TmVar 0) (tm_shift (TmSnd st))) (fun i => TmVar (S i)) x)) chi0)
    with (tm_subst (fun x => tm_subst (scons (TmPair d rem') TmVar)
                      (scons (bisect_mid_tm (TmSnd (TmVar 0)) (TmSnd (tm_shift st))) (fun i => TmVar (S i)) x)) chi0) in Hr_eq
    by (apply tm_subst_ext; intros [|i]; cbn [scons];
          [rewrite !tm_subst_bisect_mid_tm; cbn [tm_subst scons]; rewrite !tm_subst_scons_shift; reflexivity | reflexivity]).
  replace (tm_subst (fun x => tm_subst (scons rem' TmVar)
                      (scons (bisect_mid_tm (TmVar 0) (tm_shift (TmSnd st))) (fun i => TmVar (S i)) x)) chi0)
    with (tm_subst (scons (bisect_mid_tm rem' (TmSnd st)) TmVar) chi0) in Hr_eq
    by (apply tm_subst_ext; intros [|i]; cbn [scons];
          [rewrite !tm_subst_bisect_mid_tm; cbn [tm_subst scons]; rewrite !tm_subst_scons_shift; reflexivity | reflexivity]).
  exact Hr_eq.
Qed.

Lemma bisect_step_norm_eq_nd : forall G Delta chi0 st,
  Forall (wf_fm G) Delta ->
  has_type (TyW2 :: G) chi0 TyTwo ->
  has_type G st (TyProd TyW2 TyW2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (bisect_step_body chi0 st)) (TmNorm st)).
Proof.
  intros G Delta chi0 st HDel Hchi Hst.
  pose proof (has_type_wf_ctx _ _ _ Hst) as Hctx.
  assert (Hfst_t : has_type G (TmFst st) TyW2) by (eapply T_Fst; exact Hst).
  set (Goal := FmEq TyN1 (TmNorm (bisect_step_body chi0 st)) (TmNorm st)).
  assert (HwG : wf_fm G Goal)
    by (apply WF_Eq; [apply (T_Norm _ _ (TyProd TyW2 TyW2)), has_type_bisect_step_body; [exact Hchi | exact Hst] | apply (T_Norm _ _ (TyProd TyW2 TyW2)); exact Hst]).
  apply (ipv_list_exhaust_nd G Delta TyTwo (TmFst st) Goal eq_refl HDel Hfst_t HwG).
  - set (D1 := FmEq TyW2 (TmFst st) (TmNil TyTwo) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hfst_t | apply has_type_Nil; [reflexivity | exact Hctx]] | exact HDel]).
    pose proof (bisect_step_fst_nil_nd G D1 chi0 st HD1 Hchi Hst
                  (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Heq.
    assert (Hfn : has_type (TyProd TyW2 TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
      by (apply (T_Norm _ _ (TyProd TyW2 TyW2)), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfn Heq) as Hn; unfold tm_subst0 in Hn; simpl in Hn; exact Hn.
  - set (G2 := TyW2 :: TyTwo :: G). (* [rem'; d; ...G] *)
    assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
    set (st2 := tm_shift (tm_shift st)).
    set (chi2 := tm_ren (up_ren (fun i => S (S i))) chi0).
    assert (Hst2 : has_type G2 st2 (TyProd TyW2 TyW2))
      by (unfold st2; apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hst]]).
    assert (Hchi2 : has_type (TyW2 :: G2) chi2 TyTwo)
      by (unfold chi2; apply (has_type_ren (TyW2 :: G) (TyW2 :: G2) (up_ren (fun i => S (S i))) chi0 TyTwo Hchi);
            [apply wf_ctx_cons; [reflexivity | exact Hc2] | intros [|k] ty Hk; exact Hk]).
    set (D2 := FmEq TyW2 (TmFst st2) (TmCons TyTwo (TmVar 1) (TmVar 0))
               :: FmSub TyTwo TyW2 (TmVar 1) (TmFst st2)
               :: FmSub TyW2 TyW2 (TmVar 0) (TmFst st2)
               :: map fm_shift (map fm_shift Delta)).
    assert (Hrem : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hd : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hp2 : has_type G2 (TmSnd st2) TyW2) by (eapply T_Snd; exact Hst2).
    assert (Hfst2 : has_type G2 (TmFst st2) TyW2) by (eapply T_Fst; exact Hst2).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Eq; [exact Hfst2 | apply has_type_Cons; [exact Hd | exact Hrem]] | constructor; [apply WF_Sub; [exact Hd | exact Hfst2] | constructor; [apply WF_Sub; [exact Hrem | exact Hfst2] | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]]]]).
    unfold Goal, fm_shift; cbn [fm_ren tm_ren]; rewrite !tm_ren_bisect_step_body.
    replace (tm_ren (up_ren S) (tm_ren (up_ren S) chi0)) with chi2
      by (unfold chi2; rewrite tm_ren_comp; apply tm_ren_ext; intros [|k]; reflexivity).
    fold st2.
    pose proof (bisect_step_fst_cons_nd G2 D2 chi2 st2 (TmVar 1) (TmVar 0) HD2 Hchi2 Hst2 Hd Hrem
                  (ND_Hyp _ _ G2 D2 _ Hc2 HD2 (or_introl eq_refl))) as Hstep_eq.
    set (c_tm := tm_subst0 (bisect_mid_tm (TmVar 0) (TmSnd st2)) chi2).
    assert (Hc_t : has_type G2 c_tm TyTwo)
      by (unfold c_tm; eapply has_type_subst0_tm; [exact Hchi2 | apply has_type_bisect_mid_tm; [exact Hrem | exact Hp2]]).
    assert (Hfn : has_type (TyProd TyW2 TyW2 :: G2) (TmNorm (TmVar 0)) TyN1)
      by (apply (T_Norm _ _ (TyProd TyW2 TyW2)), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfn Hstep_eq) as Hn_lhs; unfold tm_subst0 in Hn_lhs at 1 2; simpl in Hn_lhs.
    assert (Heta : muIPV_nd G2 D2 (FmEq (TyProd TyW2 TyW2) st2 (TmPair (TmFst st2) (TmSnd st2))))
      by (apply ND_Ax; [exact HD2 | apply (Ax_D2_Eta Intuitionistic G2 TyW2 TyW2 st2 Hst2)]).
    assert (Hfp : has_type (TyW2 :: G2) (TmPair (TmVar 0) (tm_shift (TmSnd st2))) (TyProd TyW2 TyW2))
      by (apply T_Pair; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity] | apply has_type_weaken; [reflexivity | exact Hp2]]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfp (ND_Hyp _ _ G2 D2 _ Hc2 HD2 (or_introl eq_refl))) as Hpair_eq;
      unfold tm_subst0 in Hpair_eq; cbn [tm_subst scons] in Hpair_eq; rewrite !tm_subst_scons_shift in Hpair_eq.
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfn (ipv_eq_trans _ _ _ _ _ _ Heta Hpair_eq)) as Hn_rhs;
      unfold tm_subst0 in Hn_rhs; simpl in Hn_rhs.
    assert (Hn2_l : muIPV_nd G2 D2
      (FmEq TyN1 (TmNorm (TmPair (TmVar 0) (TmCons TyTwo c_tm (TmSnd st2))))
                 (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmCons TyTwo c_tm (TmSnd st2)))))))
      by (apply ND_Ax; [exact HD2 | apply (Ax_N2_Pair Intuitionistic G2 TyW2 TyW2 _ _ Hrem (has_type_Cons _ _ _ _ Hc_t Hp2))]).
    assert (Hn2_r : muIPV_nd G2 D2
      (FmEq TyN1 (TmNorm (TmPair (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmSnd st2)))
                 (TmSucc (TmAdd (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmSnd st2))))))
      by (apply ND_Ax; [exact HD2 | apply (Ax_N2_Pair Intuitionistic G2 TyW2 TyW2 _ _ (has_type_Cons _ _ _ _ Hd Hrem) Hp2)]).
    pose proof (norm_cons_any_bit_eq_nd G2 D2 c_tm (TmSnd st2) HD2 Hc_t Hp2) as Hnc_l.
    pose proof (norm_cons_any_bit_eq_nd G2 D2 (TmVar 1) (TmVar 0) HD2 Hd Hrem) as Hnc_r.
    assert (Hfs : has_type (TyN1 :: G2) (TmSucc (TmVar 0)) TyN1)
      by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
    assert (Hadd_eq : muIPV_nd G2 D2
      (FmEq TyN1 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmCons TyTwo c_tm (TmSnd st2))))
                 (TmAdd (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmSnd st2))))).
    { eapply ipv_eq_trans;
        [ apply ipv_add_cong_nd; [apply ND_EqI; [exact HD2 | apply (T_Norm _ _ TyW2); exact Hrem] | exact Hnc_l] |].
      eapply ipv_eq_trans;
        [ exact (add_iter_succ_shift_nd 5 G2 D2 _ _ HD2 (T_Norm _ _ TyW2 Hrem) (T_Norm _ _ TyW2 Hp2)) |].
      apply ipv_add_cong_nd; [apply ipv_eq_sym; exact Hnc_r | apply ND_EqI; [exact HD2 | apply (T_Norm _ _ TyW2); exact Hp2]]. }
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfs Hadd_eq) as Hs_eq; unfold tm_subst0 in Hs_eq; simpl in Hs_eq.
    eapply ipv_eq_trans; [exact Hn_lhs |].
    eapply ipv_eq_trans; [exact Hn2_l |].
    eapply ipv_eq_trans; [exact Hs_eq |].
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hn2_r | apply ipv_eq_sym; exact Hn_rhs].
Qed.

Definition TmBisectSt (chi0 v' k : tm) : tm :=
  TmListCata TyTwo (TyProd TyW2 TyW2) k
    (TmPair v' (TmNil TyTwo))
    (bisect_step_body (tm_ren (up_ren S) chi0) (TmSnd (TmVar 0)))
    (TmPair v' (TmNil TyTwo)).
Arguments TmBisectSt : simpl never.

Lemma has_type_BisectSt : forall G chi0 v' k,
  has_type (TyW2 :: G) chi0 TyTwo ->
  has_type G v' TyW2 ->
  has_type G k TyW2 ->
  has_type G (TmBisectSt chi0 v' k) (TyProd TyW2 TyW2).
Proof.
  intros G chi0 v' k Hchi Hv' Hk; pose proof (has_type_wf_ctx _ _ _ Hv') as Hctx.
  set (P2 := TyProd TyW2 TyW2).
  set (Gc := TyProd TyTwo P2 :: G).
  assert (Hinit : has_type G (TmPair v' (TmNil TyTwo)) P2)
    by (apply T_Pair; [exact Hv' | apply has_type_Nil; [reflexivity | exact Hctx]]).
  assert (HcGc : wf_ctx Gc = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  unfold TmBisectSt; eapply has_type_ListCata with (rho_b := P2);
    [ reflexivity | reflexivity | exact Hk | exact Hinit | | exact Hinit ].
  apply has_type_bisect_step_body;
    [ apply (has_type_ren (TyW2 :: G) (TyW2 :: Gc) (up_ren S) chi0 TyTwo Hchi);
        [apply wf_ctx_cons; [reflexivity | exact HcGc] | intros [|i] ty Hi; exact Hi]
    | eapply T_Snd, T_Var; [exact HcGc | reflexivity] ].
Qed.

Lemma tm_ren_BisectSt : forall xi chi0 v' k,
  tm_ren xi (TmBisectSt chi0 v' k) =
  TmBisectSt (tm_ren (up_ren xi) chi0) (tm_ren xi v') (tm_ren xi k).
Proof.
  intros xi chi0 v' k; unfold TmBisectSt;
    rewrite tm_ren_ListCata; cbn [tm_ren]; rewrite ?tm_ren_Nil, tm_ren_bisect_step_body; cbn [tm_ren].
  f_equal; rewrite !tm_ren_comp; f_equal; apply tm_ren_ext; intros [|i]; reflexivity.
Qed.

Lemma tm_subst_BisectSt : forall sig chi0 v' k,
  tm_subst sig (TmBisectSt chi0 v' k) =
  TmBisectSt (tm_subst (up_tm sig) chi0) (tm_subst sig v') (tm_subst sig k).
Proof.
  intros sig chi0 v' k; unfold TmBisectSt;
    rewrite tm_subst_ListCata; cbn [tm_subst]; rewrite ?tm_subst_Nil, tm_subst_bisect_step_body; cbn [tm_subst].
  f_equal; rewrite tm_subst_ren, tm_ren_subst; f_equal; apply tm_subst_ext; intros [|i]; simpl;
    [reflexivity | unfold tm_shift; rewrite !tm_ren_comp; reflexivity].
Qed.

Lemma bisect_st_nil_nd : forall G Delta chi0 v',
  Forall (wf_fm G) Delta ->
  has_type (TyW2 :: G) chi0 TyTwo ->
  has_type G v' TyW2 ->
  muIPV_nd G Delta
    (FmEq (TyProd TyW2 TyW2)
      (TmBisectSt chi0 v' (TmNil TyTwo))
      (TmPair v' (TmNil TyTwo))).
Proof.
  intros G Delta chi0 v' HDel Hchi Hv'; pose proof (has_type_wf_ctx _ _ _ Hv') as Hctx.
  set (P2 := TyProd TyW2 TyW2).
  set (Gc := TyProd TyTwo P2 :: G).
  assert (Hinit : has_type G (TmPair v' (TmNil TyTwo)) P2)
    by (apply T_Pair; [exact Hv' | apply has_type_Nil; [reflexivity | exact Hctx]]).
  assert (HcGc : wf_ctx Gc = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hgcons : has_type Gc (bisect_step_body (tm_ren (up_ren S) chi0) (TmSnd (TmVar 0))) P2).
  { apply has_type_bisect_step_body;
      [ apply (has_type_ren (TyW2 :: G) (TyW2 :: Gc) (up_ren S) chi0 TyTwo Hchi);
          [apply wf_ctx_cons; [reflexivity | exact HcGc] | intros [|i] ty Hi; exact Hi]
      | eapply T_Snd, T_Var; [exact HcGc | reflexivity] ]. }
  unfold TmBisectSt; apply list_cata_beta_nil_nd with (rho_b := P2);
    [ reflexivity | reflexivity | exact HDel | exact Hinit | exact Hgcons | exact Hinit
    | apply sub_refl_nd; [reflexivity | exact HDel | apply (T_Norm _ _ P2); exact Hinit] ].
Qed.

Lemma bisect_st_cons_nd : forall G Delta chi0 v' a k',
  Forall (wf_fm G) Delta ->
  has_type (TyW2 :: G) chi0 TyTwo ->
  has_type G v' TyW2 ->
  has_type G a TyTwo ->
  has_type G k' TyW2 ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmBisectSt chi0 v' k')) (TmNorm (TmPair v' (TmNil TyTwo)))) ->
  muIPV_nd G Delta
    (FmEq (TyProd TyW2 TyW2)
      (TmBisectSt chi0 v' (TmCons TyTwo a k'))
      (bisect_step_body chi0 (TmBisectSt chi0 v' k'))).
Proof.
  intros G Delta chi0 v' a k' HDel Hchi Hv' Ha Hk' Hnorm_eq.
  pose proof (has_type_wf_ctx _ _ _ Hv') as Hctx.
  set (P2 := TyProd TyW2 TyW2).
  set (Gc := TyProd TyTwo P2 :: G).
  set (init := TmPair v' (TmNil TyTwo)).
  set (st' := TmBisectSt chi0 v' k').
  assert (Hinit : has_type G init P2)
    by (apply T_Pair; [exact Hv' | apply has_type_Nil; [reflexivity | exact Hctx]]).
  assert (Hst' : has_type G st' P2)
    by (apply has_type_BisectSt; [exact Hchi | exact Hv' | exact Hk']).
  assert (HcGc : wf_ctx Gc = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (g_cons := bisect_step_body (tm_ren (up_ren S) chi0) (TmSnd (TmVar 0))).
  assert (Hgcons : has_type Gc g_cons P2).
  { apply has_type_bisect_step_body;
      [ apply (has_type_ren (TyW2 :: G) (TyW2 :: Gc) (up_ren S) chi0 TyTwo Hchi);
          [apply wf_ctx_cons; [reflexivity | exact HcGc] | intros [|i] ty Hi; exact Hi]
      | eapply T_Snd, T_Var; [exact HcGc | reflexivity] ]. }
  assert (Hcand_eq : muIPV_nd G Delta
    (FmEq P2 (tm_subst0 (TmPair a st') g_cons) (bisect_step_body chi0 st'))).
  { unfold g_cons, tm_subst0; rewrite tm_subst_bisect_step_body; cbn [tm_subst scons].
    replace (tm_subst (up_tm (scons (TmPair a st') TmVar)) (tm_ren (up_ren S) chi0)) with chi0
      by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|i]; reflexivity).
    assert (Hsnd_b : muIPV_nd G Delta (FmEq P2 (TmSnd (TmPair a st')) st'))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo P2 a st' Ha Hst')]).
    assert (Hfb : has_type (P2 :: G) (bisect_step_body (tm_ren (up_ren S) chi0) (TmVar 0)) P2).
    { assert (HcP : wf_ctx (P2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      apply has_type_bisect_step_body;
        [ apply (has_type_ren (TyW2 :: G) (TyW2 :: P2 :: G) (up_ren S) chi0 TyTwo Hchi);
            [apply wf_ctx_cons; [reflexivity | exact HcP] | intros [|i] ty Hi; exact Hi]
        | apply T_Var; [exact HcP | reflexivity] ]. }
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfb Hsnd_b) as Hcb;
      unfold tm_subst0 in Hcb; rewrite !tm_subst_bisect_step_body in Hcb; cbn [tm_subst scons] in Hcb.
    replace (tm_subst (up_tm (scons (TmSnd (TmPair a st')) TmVar)) (tm_ren (up_ren S) chi0)) with chi0 in Hcb
      by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|i]; reflexivity).
    replace (tm_subst (up_tm (scons st' TmVar)) (tm_ren (up_ren S) chi0)) with chi0 in Hcb
      by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|i]; reflexivity).
    exact Hcb. }
  assert (Hfn : has_type (P2 :: G) (TmNorm (TmVar 0)) TyN1)
    by (apply (T_Norm _ _ P2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfn Hcand_eq) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
  pose proof (bisect_step_norm_eq_nd G Delta chi0 st' HDel Hchi Hst') as Hns.
  assert (Hcand_norm_eq : muIPV_nd G Delta (FmEq TyN1 (TmNorm (tm_subst0 (TmPair a st') g_cons)) (TmNorm init)))
    by (eapply ipv_eq_trans; [exact Hnc | eapply ipv_eq_trans; [exact Hns | exact Hnorm_eq]]).
  assert (Hcand_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair a st') g_cons)) (TmNorm init)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hcand_norm_eq | apply sub_refl_nd; [reflexivity | exact HDel | apply (T_Norm _ _ P2); exact Hinit]]).
  eapply ipv_eq_trans;
    [ apply (list_cata_beta_cons_nd G Delta TyTwo P2 P2 init g_cons init a k' eq_refl eq_refl HDel Hinit Hgcons Hinit Ha Hk' Hcand_le)
    | exact Hcand_eq ].
Qed.

Local Opaque bisect_step_body TmBisectSt.

(** Fixed-length constant-norm binary search bisection in [\mu\mathsf{IPV}]:
    if [chi0] is preserved by [\mathsf{TmDyadicSucc}] everywhere on [\mathsf{W}_2],
    then [chi0(\mathsf{Zeros}(v')) = \mathsf{tt} \to chi0(\mathsf{Ones}(v')) = \mathsf{tt}]. *)
Lemma ipv_bool_bisect_zeros_to_ones_nd : forall G Delta chi0 v',
  Forall (wf_fm G) Delta ->
  has_type (TyW2 :: G) chi0 TyTwo ->
  has_type G v' TyW2 ->
  muIPV_nd G Delta
    (FmForall TyW2
      (FmImp (FmEq TyTwo chi0 TmTrue)
             (FmEq TyTwo (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun i => TmVar (S i))) chi0) TmTrue))) ->
  muIPV_nd G Delta (FmEq TyTwo (tm_subst0 (TmZerosW2 v') chi0) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (tm_subst0 (TmOnesW2 v') chi0) TmTrue).
Proof.
  intros G Delta chi0 v' HDel Hchi Hv' Hstep Hz.
  pose proof (has_type_wf_ctx _ _ _ Hv') as Hctx.
  assert (Hones_c : has_type G (tm_subst0 (TmOnesW2 v') chi0) TyTwo)
    by (eapply has_type_subst0_tm; [exact Hchi | apply has_type_OnesW2; exact Hv']).
  eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact Hones_c] | |].
  2: { apply ND_Hyp;
         [ exact Hctx
         | constructor; [apply WF_Eq; [exact Hones_c | apply has_type_True; exact Hctx] | exact HDel]
         | left; reflexivity ]. }
  (* Assume chi0(Ones(v')) = TmFalse and derive FmBot via bisection up to k = ff :: ff :: v'! *)
  set (D0 := FmEq TyTwo (tm_subst0 (TmOnesW2 v') chi0) TmFalse :: Delta).
  assert (HD0 : Forall (wf_fm G) D0)
    by (constructor; [apply WF_Eq; [exact Hones_c | apply has_type_False; exact Hctx] | exact HDel]).
  apply ND_BotE; [apply WF_Eq; [exact Hones_c | apply has_type_True; exact Hctx] |].
  set (P2 := TyProd TyW2 TyW2).
  set (init := TmPair v' (TmNil TyTwo)).
  assert (Hinit : has_type G init P2)
    by (apply T_Pair; [exact Hv' | apply has_type_Nil; [reflexivity | exact Hctx]]).
  set (k_top := TmCons TyTwo TmFalse (TmCons TyTwo TmFalse v')).
  assert (Hktop : has_type G k_top TyW2)
    by (unfold k_top; repeat (apply has_type_Cons; [apply has_type_False; exact Hctx |]); exact Hv').
  (* Induction formula Inv(k) in context TyW2 :: G (k = TmVar 0) *)
  set (chi1 := tm_ren (up_ren S) chi0).
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hchi1 : has_type (TyW2 :: TyW2 :: G) chi1 TyTwo)
    by (apply (has_type_ren (TyW2 :: G) (TyW2 :: TyW2 :: G) (up_ren S) chi0 TyTwo Hchi);
          [apply wf_ctx_cons; [reflexivity | exact Hc1] | intros [|i] ty Hi; exact Hi]).
  set (stk := TmBisectSt chi1 (tm_shift v') (TmVar 0)).
  set (Inv :=
    FmAnd
      (FmAnd
        (FmEq TyN1 (TmNorm stk) (TmNorm (tm_shift init)))
        (FmEq TyN1 (TmNorm (TmSnd stk)) (TmNorm (TmVar 0))))
      (FmAnd
        (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmZerosW2 (TmFst stk)) (TmSnd stk)) chi1) TmTrue)
        (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmOnesW2 (TmFst stk)) (TmSnd stk)) chi1) TmFalse))).
  assert (Hstk : has_type (TyW2 :: G) stk P2)
    by (apply has_type_BisectSt; [exact Hchi1 | apply has_type_weaken; [reflexivity | exact Hv'] | apply T_Var; [exact Hc1 | reflexivity]]).
  assert (HwInv : wf_fm (TyW2 :: G) Inv).
  { unfold Inv; repeat apply WF_And.
    - apply WF_Eq; [apply (T_Norm _ _ P2); exact Hstk | apply (T_Norm _ _ P2), has_type_weaken; [reflexivity | exact Hinit]].
    - apply WF_Eq; [apply (T_Norm _ _ TyW2); eapply T_Snd; exact Hstk | apply (T_Norm _ _ TyW2), T_Var; [exact Hc1 | reflexivity]].
    - apply WF_Eq;
        [ eapply has_type_subst0_tm; [exact Hchi1 | apply has_type_App; [reflexivity | apply has_type_ZerosW2; eapply T_Fst; exact Hstk | eapply T_Snd; exact Hstk]]
        | apply has_type_True; exact Hc1 ].
    - apply WF_Eq;
        [ eapply has_type_subst0_tm; [exact Hchi1 | apply has_type_App; [reflexivity | apply has_type_OnesW2; eapply T_Fst; exact Hstk | eapply T_Snd; exact Hstk]]
        | apply has_type_False; exact Hc1 ]. }
  assert (HD0Inv : is_Delta0 Inv) by (unfold Inv; repeat apply D0_And; apply D0_Eq).
  assert (Hinv_top : muIPV_nd G D0 (fm_subst0 k_top Inv)).
  { apply (ipv_list_ind_nd G D0 TyTwo k_top Inv eq_refl HD0 Hktop HwInv HD0Inv).
    - (* Base k = [] *)
      set (st0 := TmBisectSt chi0 v' (TmNil TyTwo)).
      assert (Hchi1_0 : tm_subst (up_tm (scons (TmNil TyTwo) TmVar)) chi1 = chi0)
        by (unfold chi1; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|i]; reflexivity).
      assert (Hstk_0 : tm_subst (scons (TmNil TyTwo) TmVar) stk = st0)
        by (unfold stk, st0; rewrite tm_subst_BisectSt, Hchi1_0, tm_subst_scons_shift; reflexivity).
      replace (fm_subst0 (TmNil TyTwo) Inv) with
        (FmAnd
          (FmAnd
            (FmEq TyN1 (TmNorm st0) (TmNorm init))
            (FmEq TyN1 (TmNorm (TmSnd st0)) (TmNorm (TmNil TyTwo))))
          (FmAnd
            (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmZerosW2 (TmFst st0)) (TmSnd st0)) chi0) TmTrue)
            (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmOnesW2 (TmFst st0)) (TmSnd st0)) chi0) TmFalse))).
      2: { unfold Inv, fm_subst0, tm_subst0; cbn [fm_subst];
             rewrite !tm_subst_comp;
             replace (tm_subst (scons (TmNil TyTwo) TmVar) (TmNorm stk)) with (TmNorm st0) by (cbn [tm_subst]; rewrite Hstk_0; reflexivity);
             replace (tm_subst (scons (TmNil TyTwo) TmVar) (TmNorm (tm_shift init))) with (TmNorm init) by (cbn [tm_subst]; rewrite tm_subst_scons_shift; reflexivity);
             replace (tm_subst (scons (TmNil TyTwo) TmVar) (TmNorm (TmSnd stk))) with (TmNorm (TmSnd st0)) by (cbn [tm_subst]; rewrite Hstk_0; reflexivity);
             cbn [tm_subst scons]; rewrite ?tm_subst_True, ?tm_subst_False.
           apply f_equal2; [reflexivity | apply f_equal2; apply f_equal3; try reflexivity];
             (rewrite <- Hchi1_0, !tm_subst_comp; apply tm_subst_ext; intros [|i]; cbn [scons up_tm];
               [ rewrite tm_subst_App, ?tm_subst_ZerosW2, ?tm_subst_OnesW2; cbn [tm_subst]; rewrite Hstk_0; reflexivity
               | cbn [tm_subst]; rewrite tm_subst_scons_shift; reflexivity ]). }
      pose proof (bisect_st_nil_nd G D0 chi0 v' HD0 Hchi Hv') as Hst0.
      assert (Hst0_t : has_type G st0 P2)
        by (apply has_type_BisectSt; [exact Hchi | exact Hv' | apply has_type_Nil; [reflexivity | exact Hctx]]).
      assert (Hfn : has_type (P2 :: G) (TmNorm (TmVar 0)) TyN1)
        by (apply (T_Norm _ _ P2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
      pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hfn Hst0) as Hn1; unfold tm_subst0 in Hn1; simpl in Hn1.
      assert (Hfst_eq : muIPV_nd G D0 (FmEq TyW2 (TmFst st0) v')).
      { assert (Hff : has_type (P2 :: G) (TmFst (TmVar 0)) TyW2)
          by (eapply T_Fst, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
        pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hff Hst0) as H1; unfold tm_subst0 in H1; simpl in H1.
        eapply ipv_eq_trans; [exact H1 | apply ND_Ax; [exact HD0 | apply (Ax_D2_Fst Intuitionistic G TyW2 TyW2 v' (TmNil TyTwo) Hv' (has_type_Nil G TyTwo eq_refl Hctx))]]. }
      assert (Hsnd_eq : muIPV_nd G D0 (FmEq TyW2 (TmSnd st0) (TmNil TyTwo))).
      { assert (Hfs : has_type (P2 :: G) (TmSnd (TmVar 0)) TyW2)
          by (eapply T_Snd, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
        pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hfs Hst0) as H1; unfold tm_subst0 in H1; simpl in H1.
        eapply ipv_eq_trans; [exact H1 | apply ND_Ax; [exact HD0 | apply (Ax_D2_Snd Intuitionistic G TyW2 TyW2 v' (TmNil TyTwo) Hv' (has_type_Nil G TyTwo eq_refl Hctx))]]. }
      assert (Hfnw : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
        by (apply (T_Norm _ _ TyW2), T_Var; [exact Hc1 | reflexivity]).
      pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hfnw Hsnd_eq) as Hn2; unfold tm_subst0 in Hn2; simpl in Hn2.
      assert (Hz_app : muIPV_nd G D0 (FmEq TyW2 (TmApp TyTwo (TmZerosW2 (TmFst st0)) (TmSnd st0)) (TmZerosW2 v'))).
      { assert (Hfz : has_type (TyW2 :: G) (TmZerosW2 (TmVar 0)) TyW2)
          by (apply has_type_ZerosW2, T_Var; [exact Hc1 | reflexivity]).
        pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hfz Hfst_eq) as Hc_z; unfold tm_subst0 in Hc_z; rewrite !tm_subst_ZerosW2 in Hc_z; cbn [tm_subst scons] in Hc_z.
        eapply ipv_eq_trans;
          [ apply ipv_app_cong_nd; [reflexivity | exact HD0 | apply has_type_ZerosW2; eapply T_Fst; exact Hst0_t | apply has_type_ZerosW2; exact Hv' | eapply T_Snd; exact Hst0_t | apply has_type_Nil; [reflexivity | exact Hctx] | exact Hc_z | exact Hsnd_eq]
          | apply app_nil_r_nd; [reflexivity | exact HD0 | apply has_type_ZerosW2; exact Hv'] ]. }
      assert (Ho_app : muIPV_nd G D0 (FmEq TyW2 (TmApp TyTwo (TmOnesW2 (TmFst st0)) (TmSnd st0)) (TmOnesW2 v'))).
      { assert (Hfo : has_type (TyW2 :: G) (TmOnesW2 (TmVar 0)) TyW2)
          by (apply has_type_OnesW2, T_Var; [exact Hc1 | reflexivity]).
        pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hfo Hfst_eq) as Hc_o; unfold tm_subst0 in Hc_o; rewrite !tm_subst_OnesW2 in Hc_o; cbn [tm_subst scons] in Hc_o.
        eapply ipv_eq_trans;
          [ apply ipv_app_cong_nd; [reflexivity | exact HD0 | apply has_type_OnesW2; eapply T_Fst; exact Hst0_t | apply has_type_OnesW2; exact Hv' | eapply T_Snd; exact Hst0_t | apply has_type_Nil; [reflexivity | exact Hctx] | exact Hc_o | exact Hsnd_eq]
          | apply app_nil_r_nd; [reflexivity | exact HD0 | apply has_type_OnesW2; exact Hv'] ]. }
      pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hchi Hz_app) as Hcz.
      pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hchi Ho_app) as Hco.
      apply ND_AndI; [apply ND_AndI; [exact Hn1 | exact Hn2] | apply ND_AndI].
      + eapply ipv_eq_trans;
          [ exact Hcz
          | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hones_c | apply has_type_False; exact Hctx] | exact Hz] ].
      + eapply ipv_eq_trans;
          [ exact Hco
          | apply ND_Hyp; [exact Hctx | exact HD0 | left; reflexivity] ].
    - (* Step k = a :: k' in G2 := TyW2 :: TyTwo :: G ([k'; a; ...G]) *)
      set (G2 := TyW2 :: TyTwo :: G).
      assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
      set (chi2 := tm_ren (up_ren (fun i => S (S i))) chi0).
      set (v2 := tm_shift (tm_shift v')).
      set (init2 := TmPair v2 (TmNil TyTwo)).
      assert (Hv2 : has_type G2 v2 TyW2)
        by (unfold v2; apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hv']]).
      assert (Hinit2 : has_type G2 init2 P2)
        by (apply T_Pair; [exact Hv2 | apply has_type_Nil; [reflexivity | exact Hc2]]).
      assert (Hchi2 : has_type (TyW2 :: G2) chi2 TyTwo)
        by (unfold chi2; apply (has_type_ren (TyW2 :: G) (TyW2 :: G2) (up_ren (fun i => S (S i))) chi0 TyTwo Hchi);
              [apply wf_ctx_cons; [reflexivity | exact Hc2] | intros [|i] ty Hi; exact Hi]).
      assert (Hk' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Ha : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
      (* Normalize IH and Goal in G2 *)
      set (st' := TmBisectSt chi2 v2 (TmVar 0)).
      set (st_next := TmBisectSt chi2 v2 (TmCons TyTwo (TmVar 1) (TmVar 0))).
      assert (Hst'_t : has_type G2 st' P2) by (apply has_type_BisectSt; [exact Hchi2 | exact Hv2 | exact Hk']).
      assert (Hstn_t : has_type G2 st_next P2) by (apply has_type_BisectSt; [exact Hchi2 | exact Hv2 | apply has_type_Cons; [exact Ha | exact Hk']]).
      set (D2 := fm_ren (up_ren S) Inv :: map fm_shift (map fm_shift D0)).
      assert (HD2 : Forall (wf_fm G2) D2).
      { constructor.
        - apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) Inv HwInv Hc2); intros [|i] ty Hi; exact Hi.
        - apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HD0]]. }
      assert (HIH_raw : muIPV_nd G2 D2 (fm_ren (up_ren S) Inv))
        by (apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity]).
      assert (Hren_chi1 : tm_ren (up_ren (up_ren S)) chi1 = chi2)
        by (unfold chi1, chi2; rewrite tm_ren_comp; apply tm_ren_ext; intros [|i]; reflexivity).
      assert (Hren_v : tm_ren (up_ren S) (tm_shift v') = v2)
        by (unfold v2, tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
      assert (Hren_stk : tm_ren (up_ren S) stk = st')
        by (unfold stk, st'; rewrite tm_ren_BisectSt, Hren_chi1, Hren_v; reflexivity).
      assert (Hren_init : tm_ren (up_ren S) (tm_shift init) = init2)
        by (unfold init, init2, v2, tm_shift; cbn [tm_ren]; rewrite ?tm_ren_Nil, !tm_ren_comp; f_equal; apply tm_ren_ext; intro i; reflexivity).
      assert (HIH1 : muIPV_nd G2 D2 (FmEq TyN1 (TmNorm st') (TmNorm init2))).
      { pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ HIH_raw)) as H0.
        cbn [fm_ren tm_ren] in H0; rewrite Hren_stk, Hren_init in H0; exact H0. }
      assert (HIH2 : muIPV_nd G2 D2 (FmEq TyN1 (TmNorm (TmSnd st')) (TmNorm (TmVar 0)))).
      { pose proof (ND_AndE2 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ HIH_raw)) as H0.
        cbn [fm_ren tm_ren] in H0; rewrite Hren_stk in H0; exact H0. }
      assert (HIH3 : muIPV_nd G2 D2 (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmZerosW2 (TmFst st')) (TmSnd st')) chi2) TmTrue)).
      { pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ HIH_raw)) as H0.
        unfold fm_ren in H0; fold fm_ren in H0.
        unfold tm_subst0 in H0; rewrite tm_ren_subst in H0; cbn [tm_ren] in H0; rewrite ?tm_ren_True_local in H0.
        replace (tm_subst (fun x => tm_ren (up_ren S) (scons (TmApp TyTwo (TmZerosW2 (TmFst stk)) (TmSnd stk)) TmVar x)) chi1)
          with (tm_subst0 (TmApp TyTwo (TmZerosW2 (TmFst st')) (TmSnd st')) chi2) in H0.
        - exact H0.
        - unfold tm_subst0; rewrite <- Hren_chi1, tm_subst_ren; apply tm_subst_ext; intros [|i]; simpl;
            [rewrite tm_ren_App, tm_ren_ZerosW2; cbn [tm_ren]; rewrite Hren_stk; reflexivity | reflexivity]. }
      assert (HIH4 : muIPV_nd G2 D2 (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmOnesW2 (TmFst st')) (TmSnd st')) chi2) TmFalse)).
      { pose proof (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ HIH_raw)) as H0.
        unfold fm_ren in H0; fold fm_ren in H0.
        unfold tm_subst0 in H0; rewrite tm_ren_subst in H0; cbn [tm_ren] in H0; rewrite ?tm_ren_False_local in H0.
        replace (tm_subst (fun x => tm_ren (up_ren S) (scons (TmApp TyTwo (TmOnesW2 (TmFst stk)) (TmSnd stk)) TmVar x)) chi1)
          with (tm_subst0 (TmApp TyTwo (TmOnesW2 (TmFst st')) (TmSnd st')) chi2) in H0.
        - exact H0.
        - unfold tm_subst0; rewrite <- Hren_chi1, tm_subst_ren; apply tm_subst_ext; intros [|i]; simpl;
            [rewrite tm_ren_App, tm_ren_OnesW2; cbn [tm_ren]; rewrite Hren_stk; reflexivity | reflexivity]. }
      (* Also normalize the goal Inv[a :: k'] *)
      set (sig_c := scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))).
      assert (Hsub_chi1 : tm_subst (up_tm sig_c) chi1 = chi2)
        by (unfold chi1, chi2, sig_c; rewrite tm_subst_ren, tm_ren_as_subst; apply tm_subst_ext; intros [|i]; reflexivity).
      assert (Hsub_v : tm_subst sig_c (tm_shift v') = v2)
        by (unfold sig_c, v2, tm_shift; rewrite tm_subst_ren, !tm_ren_comp, tm_ren_as_subst; reflexivity).
      assert (Hsub_stk : tm_subst sig_c stk = st_next)
        by (unfold stk, st_next; rewrite tm_subst_BisectSt, Hsub_chi1, Hsub_v; reflexivity).
      assert (Hsub_init : tm_subst sig_c (tm_shift init) = init2)
        by (unfold init, init2; unfold tm_shift at 1; cbn [tm_ren tm_subst]; rewrite ?tm_ren_Nil, ?tm_subst_Nil; change (tm_ren S v') with (tm_shift v'); rewrite Hsub_v; reflexivity).
      replace (fm_subst sig_c Inv) with
        (FmAnd
          (FmAnd
            (FmEq TyN1 (TmNorm st_next) (TmNorm init2))
            (FmEq TyN1 (TmNorm (TmSnd st_next)) (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0)))))
          (FmAnd
            (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmZerosW2 (TmFst st_next)) (TmSnd st_next)) chi2) TmTrue)
            (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmOnesW2 (TmFst st_next)) (TmSnd st_next)) chi2) TmFalse))).
      2: { unfold Inv, tm_subst0; cbn [fm_subst];
             rewrite !tm_subst_comp;
             replace (tm_subst sig_c (TmNorm stk)) with (TmNorm st_next) by (cbn [tm_subst]; rewrite Hsub_stk; reflexivity);
             replace (tm_subst sig_c (TmNorm (tm_shift init))) with (TmNorm init2) by (rewrite <- Hsub_init; reflexivity);
             replace (tm_subst sig_c (TmNorm (TmSnd stk))) with (TmNorm (TmSnd st_next)) by (cbn [tm_subst]; rewrite Hsub_stk; reflexivity);
             cbn [tm_subst scons]; rewrite ?tm_subst_True, ?tm_subst_False.
           apply f_equal2; [reflexivity | apply f_equal2; apply f_equal3; try reflexivity];
             (rewrite <- Hsub_chi1, !tm_subst_comp; apply tm_subst_ext; intros [|i]; cbn [scons up_tm];
               [ rewrite tm_subst_App, ?tm_subst_ZerosW2, ?tm_subst_OnesW2; cbn [tm_subst]; rewrite Hsub_stk; reflexivity
               | cbn [tm_subst]; rewrite tm_subst_scons_shift; reflexivity ]). }
      (* Beta-reduce st_next = bisect_step_body chi2 st' and prove ||st_next|| = ||init2|| *)
      pose proof (bisect_st_cons_nd G2 D2 chi2 v2 (TmVar 1) (TmVar 0) HD2 Hchi2 Hv2 Ha Hk' HIH1) as Hbeta.
      assert (Hfn2 : has_type (P2 :: G2) (TmNorm (TmVar 0)) TyN1)
        by (apply (T_Norm _ _ P2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
      pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfn2 Hbeta) as Hn_beta; unfold tm_subst0 in Hn_beta; simpl in Hn_beta.
      assert (Hgoal1 : muIPV_nd G2 D2 (FmEq TyN1 (TmNorm st_next) (TmNorm init2)))
        by (eapply ipv_eq_trans; [exact Hn_beta | eapply ipv_eq_trans; [exact (bisect_step_norm_eq_nd G2 D2 chi2 st' HD2 Hchi2 Hst'_t) | exact HIH1]]).
      set (GoalRest :=
        FmAnd
          (FmEq TyN1 (TmNorm (TmSnd st_next)) (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))))
          (FmAnd
            (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmZerosW2 (TmFst st_next)) (TmSnd st_next)) chi2) TmTrue)
            (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmOnesW2 (TmFst st_next)) (TmSnd st_next)) chi2) TmFalse))).
      assert (HwGR : wf_fm G2 GoalRest).
      { unfold GoalRest; repeat apply WF_And.
        - apply WF_Eq; [apply (T_Norm _ _ TyW2); eapply T_Snd; exact Hstn_t | apply (T_Norm _ _ TyW2), has_type_Cons; [exact Ha | exact Hk']].
        - apply WF_Eq; [eapply has_type_subst0_tm; [exact Hchi2 | apply has_type_App; [reflexivity | apply has_type_ZerosW2; eapply T_Fst; exact Hstn_t | eapply T_Snd; exact Hstn_t]] | apply has_type_True; exact Hc2].
        - apply WF_Eq; [eapply has_type_subst0_tm; [exact Hchi2 | apply has_type_App; [reflexivity | apply has_type_OnesW2; eapply T_Fst; exact Hstn_t | eapply T_Snd; exact Hstn_t]] | apply has_type_False; exact Hc2]. }
      assert (Hrest : muIPV_nd G2 D2 GoalRest).
      { (* Exhaust TmFst st' : [] gives contradiction TmTrue = TmFalse; d :: rem' steps bisection! *)
        assert (Hfst'_t : has_type G2 (TmFst st') TyW2) by (eapply T_Fst; exact Hst'_t).
        assert (Hsnd'_t : has_type G2 (TmSnd st') TyW2) by (eapply T_Snd; exact Hst'_t).
        apply (ipv_list_exhaust_nd G2 D2 TyTwo (TmFst st') GoalRest eq_refl HD2 Hfst'_t HwGR).
        - (* TmFst st' = [] => Zeros(fst st') ++ snd st' = snd st' = Ones(fst st') ++ snd st' => True = False *)
          set (D3 := FmEq TyW2 (TmFst st') (TmNil TyTwo) :: D2).
          assert (HD3 : Forall (wf_fm G2) D3)
            by (constructor; [apply WF_Eq; [exact Hfst'_t | apply has_type_Nil; [reflexivity | exact Hc2]] | exact HD2]).
          apply ND_BotE; [exact HwGR |].
          assert (Hn2 : has_type G2 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hc2]).
          assert (Hz_eq : muIPV_nd G2 D3 (FmEq TyW2 (TmApp TyTwo (TmZerosW2 (TmFst st')) (TmSnd st')) (TmSnd st'))).
          { assert (Hfz : has_type (TyW2 :: G2) (TmZerosW2 (TmVar 0)) TyW2)
              by (apply has_type_ZerosW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
            pose proof (ipv_eq_cong G2 D3 _ _ _ _ _ Hfz (ND_Hyp _ _ G2 D3 _ Hc2 HD3 (or_introl eq_refl))) as Hcz;
              unfold tm_subst0 in Hcz; rewrite !tm_subst_ZerosW2 in Hcz; cbn [tm_subst scons] in Hcz.
            assert (Hzn : muIPV_nd G2 D3 (FmEq TyW2 (TmZerosW2 (TmFst st')) (TmNil TyTwo)))
              by (eapply ipv_eq_trans; [exact Hcz | apply (bit_pad_nil_nd false G2 D3 Hc2 HD3)]).
            eapply ipv_eq_trans;
              [ apply ipv_app_cong_nd; [reflexivity | exact HD3 | apply has_type_ZerosW2; exact Hfst'_t | exact Hn2 | exact Hsnd'_t | exact Hsnd'_t | exact Hzn | apply ND_EqI; [exact HD3 | exact Hsnd'_t]]
              | apply app_nil_nd; [reflexivity | exact HD3 | exact Hsnd'_t] ]. }
          assert (Ho_eq : muIPV_nd G2 D3 (FmEq TyW2 (TmApp TyTwo (TmOnesW2 (TmFst st')) (TmSnd st')) (TmSnd st'))).
          { assert (Hfo : has_type (TyW2 :: G2) (TmOnesW2 (TmVar 0)) TyW2)
              by (apply has_type_OnesW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
            pose proof (ipv_eq_cong G2 D3 _ _ _ _ _ Hfo (ND_Hyp _ _ G2 D3 _ Hc2 HD3 (or_introl eq_refl))) as Hco;
              unfold tm_subst0 in Hco; rewrite !tm_subst_OnesW2 in Hco; cbn [tm_subst scons] in Hco.
            assert (Hon : muIPV_nd G2 D3 (FmEq TyW2 (TmOnesW2 (TmFst st')) (TmNil TyTwo)))
              by (eapply ipv_eq_trans; [exact Hco | apply (bit_pad_nil_nd true G2 D3 Hc2 HD3)]).
            eapply ipv_eq_trans;
              [ apply ipv_app_cong_nd; [reflexivity | exact HD3 | apply has_type_OnesW2; exact Hfst'_t | exact Hn2 | exact Hsnd'_t | exact Hsnd'_t | exact Hon | apply ND_EqI; [exact HD3 | exact Hsnd'_t]]
              | apply app_nil_nd; [reflexivity | exact HD3 | exact Hsnd'_t] ]. }
          pose proof (ipv_eq_cong G2 D3 _ _ _ _ _ Hchi2 Hz_eq) as Hc_z.
          pose proof (ipv_eq_cong G2 D3 _ _ _ _ _ Hchi2 Ho_eq) as Hc_o.
          assert (Hwf_h : wf_fm G2 (FmEq TyW2 (TmFst st') (TmNil TyTwo)))
            by (apply WF_Eq; [exact Hfst'_t | exact Hn2]).
          assert (Ht_true : muIPV_nd G2 D3 (FmEq TyTwo (tm_subst0 (TmSnd st') chi2) TmTrue))
            by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc_z | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwf_h | exact HIH3]]).
          assert (Ht_false : muIPV_nd G2 D3 (FmEq TyTwo (tm_subst0 (TmSnd st') chi2) TmFalse))
            by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc_o | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwf_h | exact HIH4]]).
          eapply ND_ImpE;
            [ apply (false_neq_true_nd G2 D3 Hc2 HD3)
            | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Ht_false | exact Ht_true] ].
        - (* TmFst st' = d :: rem' in G4 := TyW2 :: TyTwo :: G2 ([rem'; d; k'; a; ...G]) *)
          set (G4 := TyW2 :: TyTwo :: G2).
          assert (Hc4 : wf_ctx G4 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc2]]).
          set (chi4 := tm_ren (up_ren (fun i => S (S i))) chi2).
          set (st'4 := tm_shift (tm_shift st')).
          set (stn4 := tm_shift (tm_shift st_next)).
          assert (Hchi4 : has_type (TyW2 :: G4) chi4 TyTwo)
            by (unfold chi4; apply (has_type_ren (TyW2 :: G2) (TyW2 :: G4) (up_ren (fun i => S (S i))) chi2 TyTwo Hchi2);
                  [apply wf_ctx_cons; [reflexivity | exact Hc4] | intros [|i] ty Hi; exact Hi]).
          assert (Hst'4 : has_type G4 st'4 P2)
            by (unfold st'4; apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hst'_t]]).
          assert (Hstn4 : has_type G4 stn4 P2)
            by (unfold stn4; apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hstn_t]]).
          assert (Hrem : has_type G4 (TmVar 0) TyW2) by (apply T_Var; [exact Hc4 | reflexivity]).
          assert (Hd : has_type G4 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc4 | reflexivity]).
          assert (Hk'4 : has_type G4 (TmVar 2) TyW2) by (apply T_Var; [exact Hc4 | reflexivity]).
          assert (Ha4 : has_type G4 (TmVar 3) TyTwo) by (apply T_Var; [exact Hc4 | reflexivity]).
          assert (Hp4 : has_type G4 (TmSnd st'4) TyW2) by (eapply T_Snd; exact Hst'4).
          assert (Hfst'4 : has_type G4 (TmFst st'4) TyW2) by (eapply T_Fst; exact Hst'4).
          set (D4 := FmEq TyW2 (TmFst st'4) (TmCons TyTwo (TmVar 1) (TmVar 0))
                     :: FmSub TyTwo TyW2 (TmVar 1) (TmFst st'4)
                     :: FmSub TyW2 TyW2 (TmVar 0) (TmFst st'4)
                     :: map fm_shift (map fm_shift D2)).
          assert (HD4 : Forall (wf_fm G4) D4)
            by (constructor; [apply WF_Eq; [exact Hfst'4 | apply has_type_Cons; [exact Hd | exact Hrem]] | constructor; [apply WF_Sub; [exact Hd | exact Hfst'4] | constructor; [apply WF_Sub; [exact Hrem | exact Hfst'4] | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HD2]]]]]).
          (* Weaken Hbeta, HIH2, HIH3, HIH4, Hstep into G4, D4 *)
          assert (Hw_sh4 : forall phi0, muIPV_nd G2 D2 phi0 -> muIPV_nd G4 D4 (fm_shift (fm_shift phi0))).
          { intros phi0 H0.
            pose proof (nd_ren _ _ (muPV_axiom_wf Intuitionistic) G2 (TyTwo :: G2) S _ _
                          H0 (wf_ctx_cons TyTwo G2 eq_refl Hc2)
                          (fun i ty Hi => Hi)) as H1.
            pose proof (nd_ren _ _ (muPV_axiom_wf Intuitionistic) (TyTwo :: G2) G4 S _ _
                          H1 Hc4 (fun i ty Hi => Hi)) as H2.
            eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H2);
              [exact HD4 | intros f Hf; right; right; right; exact Hf]. }
          assert (Hchi2_4 : tm_ren (up_ren S) (tm_ren (up_ren S) chi2) = chi4)
            by (unfold chi4; rewrite tm_ren_comp; apply tm_ren_ext; intros [|i]; reflexivity).
          assert (Hbeta4 : muIPV_nd G4 D4 (FmEq P2 stn4 (bisect_step_body chi4 st'4))).
          { pose proof (Hw_sh4 _ Hbeta) as H0.
            unfold fm_shift in H0; cbn [fm_ren tm_ren] in H0;
              rewrite !tm_ren_bisect_step_body, Hchi2_4 in H0; exact H0. }
          assert (HIH2_4 : muIPV_nd G4 D4 (FmEq TyN1 (TmNorm (TmSnd st'4)) (TmNorm (TmVar 2)))).
          { pose proof (Hw_sh4 _ HIH2) as H0; unfold fm_shift in H0; cbn [fm_ren tm_ren] in H0; exact H0. }
          assert (HIH3_4 : muIPV_nd G4 D4 (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmZerosW2 (TmFst st'4)) (TmSnd st'4)) chi4) TmTrue)).
          { pose proof (Hw_sh4 _ HIH3) as H0; unfold fm_shift, tm_subst0 in H0; cbn [fm_ren] in H0;
              rewrite !tm_ren_subst in H0; cbn [tm_ren] in H0; rewrite ?tm_ren_True_local in H0.
            replace (tm_subst (fun x => tm_ren S (tm_ren S (scons (TmApp TyTwo (TmZerosW2 (TmFst st')) (TmSnd st')) TmVar x))) chi2)
              with (tm_subst0 (TmApp TyTwo (TmZerosW2 (TmFst st'4)) (TmSnd st'4)) chi4) in H0; [exact H0 |].
            unfold tm_subst0; rewrite <- Hchi2_4, !tm_subst_ren; apply tm_subst_ext; intros [|i]; simpl;
              [rewrite !tm_ren_App, !tm_ren_ZerosW2; reflexivity | reflexivity]. }
          assert (HIH4_4 : muIPV_nd G4 D4 (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmOnesW2 (TmFst st'4)) (TmSnd st'4)) chi4) TmFalse)).
          { pose proof (Hw_sh4 _ HIH4) as H0; unfold fm_shift, tm_subst0 in H0; cbn [fm_ren] in H0;
              rewrite !tm_ren_subst in H0; cbn [tm_ren] in H0; rewrite ?tm_ren_False_local in H0.
            replace (tm_subst (fun x => tm_ren S (tm_ren S (scons (TmApp TyTwo (TmOnesW2 (TmFst st')) (TmSnd st')) TmVar x))) chi2)
              with (tm_subst0 (TmApp TyTwo (TmOnesW2 (TmFst st'4)) (TmSnd st'4)) chi4) in H0; [exact H0 |].
            unfold tm_subst0; rewrite <- Hchi2_4, !tm_subst_ren; apply tm_subst_ext; intros [|i]; simpl;
              [rewrite !tm_ren_App, !tm_ren_OnesW2; reflexivity | reflexivity]. }
          (* Unfold bisect_step_body chi4 st'4 using TmFst st'4 = d :: rem' *)
          set (mid4 := bisect_mid_tm (TmVar 0) (TmSnd st'4)).
          set (c4 := tm_subst0 mid4 chi4).
          assert (Hmid4 : has_type G4 mid4 TyW2) by (apply has_type_bisect_mid_tm; [exact Hrem | exact Hp4]).
          assert (Hc4_t : has_type G4 c4 TyTwo) by (eapply has_type_subst0_tm; [exact Hchi4 | exact Hmid4]).
          pose proof (bisect_step_fst_cons_nd G4 D4 chi4 st'4 (TmVar 1) (TmVar 0) HD4 Hchi4 Hst'4 Hd Hrem
                        (ND_Hyp _ _ G4 D4 _ Hc4 HD4 (or_introl eq_refl))) as Hbs4.
          assert (Hstn4_eq : muIPV_nd G4 D4 (FmEq P2 stn4 (TmPair (TmVar 0) (TmCons TyTwo c4 (TmSnd st'4)))))
            by (eapply ipv_eq_trans; [exact Hbeta4 | exact Hbs4]).
          assert (Hfst_n4 : muIPV_nd G4 D4 (FmEq TyW2 (TmFst stn4) (TmVar 0))).
          { assert (Hff : has_type (P2 :: G4) (TmFst (TmVar 0)) TyW2)
              by (eapply T_Fst, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc4] | reflexivity]).
            pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hff Hstn4_eq) as H1; unfold tm_subst0 in H1; simpl in H1.
            eapply ipv_eq_trans; [exact H1 | apply ND_Ax; [exact HD4 | apply (Ax_D2_Fst Intuitionistic G4 TyW2 TyW2 _ _ Hrem (has_type_Cons _ _ _ _ Hc4_t Hp4))]]. }
          assert (Hsnd_n4 : muIPV_nd G4 D4 (FmEq TyW2 (TmSnd stn4) (TmCons TyTwo c4 (TmSnd st'4)))).
          { assert (Hfs : has_type (P2 :: G4) (TmSnd (TmVar 0)) TyW2)
              by (eapply T_Snd, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc4] | reflexivity]).
            pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hfs Hstn4_eq) as H1; unfold tm_subst0 in H1; simpl in H1.
            eapply ipv_eq_trans; [exact H1 | apply ND_Ax; [exact HD4 | apply (Ax_D2_Snd Intuitionistic G4 TyW2 TyW2 _ _ Hrem (has_type_Cons _ _ _ _ Hc4_t Hp4))]]. }
          (* Normalize fm_shift (fm_shift GoalRest) in G4 *)
          replace (fm_shift (fm_shift GoalRest)) with
            (FmAnd
              (FmEq TyN1 (TmNorm (TmSnd stn4)) (TmNorm (TmCons TyTwo (TmVar 3) (TmVar 2))))
              (FmAnd
                (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmZerosW2 (TmFst stn4)) (TmSnd stn4)) chi4) TmTrue)
                (FmEq TyTwo (tm_subst0 (TmApp TyTwo (TmOnesW2 (TmFst stn4)) (TmSnd stn4)) chi4) TmFalse))).
          2: { unfold GoalRest, fm_shift, tm_subst0; cbn [fm_ren tm_ren];
                 rewrite !tm_ren_Cons, ?tm_ren_True_local, ?tm_ren_False_local, !tm_ren_subst; cbn [tm_ren].
               apply f_equal2; [reflexivity | apply f_equal2; apply f_equal3; try reflexivity];
                 (rewrite <- Hchi2_4, !tm_subst_ren; apply tm_subst_ext; intros [|i]; cbn [tm_ren scons up_ren];
                   [rewrite !tm_ren_App, ?tm_ren_ZerosW2, ?tm_ren_OnesW2; cbn [tm_ren]; reflexivity | reflexivity]). }
          (* Conjunct 2: ||TmSnd stn4|| = ||c4 :: p|| = S^5 ||p|| = S^5 ||k'|| = ||a :: k'|| *)
          assert (Hgoal2 : muIPV_nd G4 D4 (FmEq TyN1 (TmNorm (TmSnd stn4)) (TmNorm (TmCons TyTwo (TmVar 3) (TmVar 2))))).
          { assert (Hfnw : has_type (TyW2 :: G4) (TmNorm (TmVar 0)) TyN1)
              by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc4] | reflexivity]).
            pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hfnw Hsnd_n4) as Hn1; unfold tm_subst0 in Hn1; simpl in Hn1.
            eapply ipv_eq_trans; [exact Hn1 |].
            eapply ipv_eq_trans; [exact (norm_cons_any_bit_eq_nd G4 D4 c4 (TmSnd st'4) HD4 Hc4_t Hp4) |].
            assert (Hfs5 : has_type (TyN1 :: G4) (Nat.iter 5 TmSucc (TmVar 0)) TyN1)
              by (apply has_type_iter_Succ, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc4] | reflexivity]).
            pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hfs5 HIH2_4) as Hn2; unfold tm_subst0 in Hn2; simpl in Hn2.
            eapply ipv_eq_trans; [exact Hn2 |].
            apply ipv_eq_sym; exact (norm_cons_any_bit_eq_nd G4 D4 (TmVar 3) (TmVar 2) HD4 Ha4 Hk'4). }
          apply ND_AndI; [exact Hgoal2 |].
          (* Rewrite Zeros(fst stn4) ++ snd stn4 = Zeros(rem') ++ (c4 :: p) and same for Ones *)
          assert (Hz_n4 : muIPV_nd G4 D4
            (FmEq TyW2 (TmApp TyTwo (TmZerosW2 (TmFst stn4)) (TmSnd stn4))
                       (TmApp TyTwo (TmZerosW2 (TmVar 0)) (TmCons TyTwo c4 (TmSnd st'4))))).
          { assert (Hfz : has_type (TyW2 :: G4) (TmZerosW2 (TmVar 0)) TyW2)
              by (apply has_type_ZerosW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc4] | reflexivity]).
            pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hfz Hfst_n4) as Hcz; unfold tm_subst0 in Hcz; rewrite !tm_subst_ZerosW2 in Hcz; cbn [tm_subst scons] in Hcz.
            apply ipv_app_cong_nd;
              [ reflexivity | exact HD4
              | apply has_type_ZerosW2; eapply T_Fst; exact Hstn4
              | apply has_type_ZerosW2; exact Hrem
              | eapply T_Snd; exact Hstn4
              | apply has_type_Cons; [exact Hc4_t | exact Hp4]
              | exact Hcz | exact Hsnd_n4 ]. }
          assert (Ho_n4 : muIPV_nd G4 D4
            (FmEq TyW2 (TmApp TyTwo (TmOnesW2 (TmFst stn4)) (TmSnd stn4))
                       (TmApp TyTwo (TmOnesW2 (TmVar 0)) (TmCons TyTwo c4 (TmSnd st'4))))).
          { assert (Hfo : has_type (TyW2 :: G4) (TmOnesW2 (TmVar 0)) TyW2)
              by (apply has_type_OnesW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc4] | reflexivity]).
            pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hfo Hfst_n4) as Hco; unfold tm_subst0 in Hco; rewrite !tm_subst_OnesW2 in Hco; cbn [tm_subst scons] in Hco.
            apply ipv_app_cong_nd;
              [ reflexivity | exact HD4
              | apply has_type_OnesW2; eapply T_Fst; exact Hstn4
              | apply has_type_OnesW2; exact Hrem
              | eapply T_Snd; exact Hstn4
              | apply has_type_Cons; [exact Hc4_t | exact Hp4]
              | exact Hco | exact Hsnd_n4 ]. }
          (* Also Zeros(fst st'4) ++ p = Zeros(rem') ++ (ff :: p) and Ones(fst st'4) ++ p = Ones(rem') ++ (tt :: p) *)
          assert (Hz_old : muIPV_nd G4 D4
            (FmEq TyW2 (TmApp TyTwo (TmZerosW2 (TmFst st'4)) (TmSnd st'4))
                       (TmApp TyTwo (TmZerosW2 (TmVar 0)) (TmCons TyTwo TmFalse (TmSnd st'4))))).
          { assert (Hfz : has_type (TyW2 :: G4) (TmZerosW2 (TmVar 0)) TyW2)
              by (apply has_type_ZerosW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc4] | reflexivity]).
            pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hfz (ND_Hyp _ _ G4 D4 _ Hc4 HD4 (or_introl eq_refl))) as Hcz;
              unfold tm_subst0 in Hcz; rewrite !tm_subst_ZerosW2, ?tm_subst_Cons in Hcz; cbn [tm_subst scons] in Hcz.
            eapply ipv_eq_trans;
              [ apply ipv_app_cong_nd; [reflexivity | exact HD4 | apply has_type_ZerosW2; exact Hfst'4 | apply has_type_ZerosW2, has_type_Cons; [exact Hd | exact Hrem] | exact Hp4 | exact Hp4 | exact Hcz | apply ND_EqI; [exact HD4 | exact Hp4]]
              | exact (bit_pad_app_cons_nd false G4 D4 (TmVar 1) (TmVar 0) (TmSnd st'4) HD4 Hd Hrem Hp4) ]. }
          assert (Ho_old : muIPV_nd G4 D4
            (FmEq TyW2 (TmApp TyTwo (TmOnesW2 (TmFst st'4)) (TmSnd st'4))
                       (TmApp TyTwo (TmOnesW2 (TmVar 0)) (TmCons TyTwo TmTrue (TmSnd st'4))))).
          { assert (Hfo : has_type (TyW2 :: G4) (TmOnesW2 (TmVar 0)) TyW2)
              by (apply has_type_OnesW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc4] | reflexivity]).
            pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hfo (ND_Hyp _ _ G4 D4 _ Hc4 HD4 (or_introl eq_refl))) as Hco;
              unfold tm_subst0 in Hco; rewrite !tm_subst_OnesW2, ?tm_subst_Cons in Hco; cbn [tm_subst scons] in Hco.
            eapply ipv_eq_trans;
              [ apply ipv_app_cong_nd; [reflexivity | exact HD4 | apply has_type_OnesW2; exact Hfst'4 | apply has_type_OnesW2, has_type_Cons; [exact Hd | exact Hrem] | exact Hp4 | exact Hp4 | exact Hco | apply ND_EqI; [exact HD4 | exact Hp4]]
              | exact (bit_pad_app_cons_nd true G4 D4 (TmVar 1) (TmVar 0) (TmSnd st'4) HD4 Hd Hrem Hp4) ]. }
          (* Exhaust c4 = chi4[mid4] : TmFalse vs TmTrue *)
          eapply ND_OrE; [apply two_exhaust_nd; [exact HD4 | exact Hc4_t] | |].
          * (* c4 = TmFalse *)
            set (D5 := FmEq TyTwo c4 TmFalse :: D4).
            assert (HD5 : Forall (wf_fm G4) D5)
              by (constructor; [apply WF_Eq; [exact Hc4_t | apply has_type_False; exact Hc4] | exact HD4]).
            assert (Hwc4f : wf_fm G4 (FmEq TyTwo c4 TmFalse))
              by (apply WF_Eq; [exact Hc4_t | apply has_type_False; exact Hc4]).
            assert (Hcp_eq : muIPV_nd G4 D5 (FmEq TyW2 (TmCons TyTwo c4 (TmSnd st'4)) (TmCons TyTwo TmFalse (TmSnd st'4))))
              by (apply ipv_cons_cong_nd; [apply ND_Hyp; [exact Hc4 | exact HD5 | left; reflexivity] | apply ND_EqI; [exact HD5 | exact Hp4]]).
            assert (Hz5 : muIPV_nd G4 D5
              (FmEq TyW2 (TmApp TyTwo (TmZerosW2 (TmFst stn4)) (TmSnd stn4))
                         (TmApp TyTwo (TmZerosW2 (TmFst st'4)) (TmSnd st'4)))).
            { eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwc4f | exact Hz_n4] |].
              eapply ipv_eq_trans;
                [ apply ipv_app_cong_nd; [reflexivity | exact HD5 | apply has_type_ZerosW2; exact Hrem | apply has_type_ZerosW2; exact Hrem | apply has_type_Cons; [exact Hc4_t | exact Hp4] | apply has_type_Cons; [apply has_type_False; exact Hc4 | exact Hp4] | apply ND_EqI; [exact HD5 | apply has_type_ZerosW2; exact Hrem] | exact Hcp_eq]
                | apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwc4f | exact Hz_old] ]. }
            assert (Ho5 : muIPV_nd G4 D5
              (FmEq TyW2 (TmApp TyTwo (TmOnesW2 (TmFst stn4)) (TmSnd stn4)) mid4)).
            { eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwc4f | exact Ho_n4] |].
              apply ipv_app_cong_nd;
                [ reflexivity | exact HD5 | apply has_type_OnesW2; exact Hrem | apply has_type_OnesW2; exact Hrem
                | apply has_type_Cons; [exact Hc4_t | exact Hp4] | apply has_type_Cons; [apply has_type_False; exact Hc4 | exact Hp4]
                | apply ND_EqI; [exact HD5 | apply has_type_OnesW2; exact Hrem] | exact Hcp_eq ]. }
            pose proof (ipv_eq_cong G4 D5 _ _ _ _ _ Hchi4 Hz5) as Hcz5.
            pose proof (ipv_eq_cong G4 D5 _ _ _ _ _ Hchi4 Ho5) as Hco5.
            apply ND_AndI.
            -- eapply ipv_eq_trans; [exact Hcz5 | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwc4f | exact HIH3_4]].
            -- eapply ipv_eq_trans; [exact Hco5 | apply ND_Hyp; [exact Hc4 | exact HD5 | left; reflexivity]].
          * (* c4 = TmTrue => apply Hstep at mid4, and TmDyadicSucc mid4 = Zeros(rem') ++ (tt :: p)! *)
            set (D5 := FmEq TyTwo c4 TmTrue :: D4).
            assert (HD5 : Forall (wf_fm G4) D5)
              by (constructor; [apply WF_Eq; [exact Hc4_t | apply has_type_True; exact Hc4] | exact HD4]).
            assert (Hwc4t : wf_fm G4 (FmEq TyTwo c4 TmTrue))
              by (apply WF_Eq; [exact Hc4_t | apply has_type_True; exact Hc4]).
            assert (Hcp_eq : muIPV_nd G4 D5 (FmEq TyW2 (TmCons TyTwo c4 (TmSnd st'4)) (TmCons TyTwo TmTrue (TmSnd st'4))))
              by (apply ipv_cons_cong_nd; [apply ND_Hyp; [exact Hc4 | exact HD5 | left; reflexivity] | apply ND_EqI; [exact HD5 | exact Hp4]]).
            (* Weaken Hstep from G, Delta into G4, D5 and instantiate at mid4 *)
            assert (Hstep4 : muIPV_nd G4 D5 (fm_ren (fun i => S (S (S (S i))))
              (FmForall TyW2
                (FmImp (FmEq TyTwo chi0 TmTrue)
                       (FmEq TyTwo (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun i => TmVar (S i))) chi0) TmTrue))))).
            { pose proof (nd_ren _ _ (muPV_axiom_wf Intuitionistic) G G4 (fun i => S (S (S (S i)))) _ _
                            Hstep Hc4 (fun i ty Hi => Hi)) as Hr0.
              eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hr0); [exact HD5 |].
              intros f Hf; apply in_map_iff in Hf as [q [<- Hq]].
              unfold D5, D4, D2, D0; rewrite !map_cons, !map_map; simpl;
                right; right; right; right; right; right.
              rewrite in_map_iff; exists q; split;
                [unfold fm_shift; rewrite !fm_ren_comp; reflexivity | exact Hq]. }
            cbn [fm_ren] in Hstep4; rewrite ?tm_ren_True_local in Hstep4.
            pose proof (ND_ForallE _ _ G4 D5 TyW2 _ mid4 Hmid4 Hstep4) as Hinst_m.
            unfold fm_subst0 in Hinst_m; cbn [fm_subst] in Hinst_m; rewrite ?tm_subst_True in Hinst_m.
            replace (tm_subst (scons mid4 TmVar) (tm_ren (up_ren (fun i => S (S (S (S i))))) chi0)) with c4 in Hinst_m.
            2: { unfold c4, tm_subst0, chi4, chi2; rewrite !tm_ren_comp, !tm_subst_ren;
                   apply tm_subst_ext; intros [|i]; reflexivity. }
            replace (tm_subst (scons mid4 TmVar)
                       (tm_ren (up_ren (fun i => S (S (S (S i)))))
                          (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun i => TmVar (S i))) chi0)))
              with (tm_subst0 (TmDyadicSucc mid4) chi4) in Hinst_m.
            2: { unfold tm_subst0, chi4, chi2; rewrite !tm_ren_comp, !tm_ren_subst, !tm_subst_comp, !tm_subst_ren;
                   apply tm_subst_ext; intros [|i]; simpl; [rewrite ?tm_ren_DyadicSucc, ?tm_subst_DyadicSucc; reflexivity | reflexivity]. }
            pose proof (ND_ImpE _ _ _ _ _ _ Hinst_m (ND_Hyp _ _ G4 D5 _ Hc4 HD5 (or_introl eq_refl))) as Hsucc_mid_true.
            pose proof (dyadic_succ_ones_app_ff_nd G4 D5 (TmVar 0) (TmSnd st'4) HD5 Hrem Hp4) as Hsucc_eq.
            assert (Hz5 : muIPV_nd G4 D5
              (FmEq TyW2 (TmApp TyTwo (TmZerosW2 (TmFst stn4)) (TmSnd stn4)) (TmDyadicSucc mid4))).
            { eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwc4t | exact Hz_n4] |].
              eapply ipv_eq_trans;
                [ apply ipv_app_cong_nd; [reflexivity | exact HD5 | apply has_type_ZerosW2; exact Hrem | apply has_type_ZerosW2; exact Hrem | apply has_type_Cons; [exact Hc4_t | exact Hp4] | apply has_type_Cons; [apply has_type_True; exact Hc4 | exact Hp4] | apply ND_EqI; [exact HD5 | apply has_type_ZerosW2; exact Hrem] | exact Hcp_eq]
                | apply ipv_eq_sym; exact Hsucc_eq ]. }
            assert (Ho5 : muIPV_nd G4 D5
              (FmEq TyW2 (TmApp TyTwo (TmOnesW2 (TmFst stn4)) (TmSnd stn4))
                         (TmApp TyTwo (TmOnesW2 (TmFst st'4)) (TmSnd st'4)))).
            { eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwc4t | exact Ho_n4] |].
              eapply ipv_eq_trans;
                [ apply ipv_app_cong_nd; [reflexivity | exact HD5 | apply has_type_OnesW2; exact Hrem | apply has_type_OnesW2; exact Hrem | apply has_type_Cons; [exact Hc4_t | exact Hp4] | apply has_type_Cons; [apply has_type_True; exact Hc4 | exact Hp4] | apply ND_EqI; [exact HD5 | apply has_type_OnesW2; exact Hrem] | exact Hcp_eq]
                | apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwc4t | exact Ho_old] ]. }
            pose proof (ipv_eq_cong G4 D5 _ _ _ _ _ Hchi4 Hz5) as Hcz5.
            pose proof (ipv_eq_cong G4 D5 _ _ _ _ _ Hchi4 Ho5) as Hco5.
            apply ND_AndI.
            -- eapply ipv_eq_trans; [exact Hcz5 | exact Hsucc_mid_true].
            -- eapply ipv_eq_trans; [exact Hco5 | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwc4t | exact HIH4_4]]. }
      exact (ND_AndI _ _ _ _ _ _
               (ND_AndI _ _ _ _ _ _ Hgoal1 (ND_AndE1 _ _ _ _ _ _ Hrest))
               (ND_AndE2 _ _ _ _ _ _ Hrest)). }
  (* Extract contradiction at k_top = ff :: ff :: v':
     ||k_top|| = S^10 ||v'||, ||init|| = S^4 ||v'||, ||snd(st(k_top))|| <= ||st(k_top)||! *)
  set (st_top := TmBisectSt chi0 v' k_top).
  assert (Hst_top : has_type G st_top P2) by (apply has_type_BisectSt; [exact Hchi | exact Hv' | exact Hktop]).
  assert (Htop12 := ND_AndE1 _ _ _ _ _ _ Hinv_top).
  unfold Inv, stk, fm_subst0 in Htop12; cbn [fm_subst] in Htop12;
    replace (tm_subst (scons k_top TmVar) (TmNorm (tm_shift init))) with (TmNorm init) in Htop12
      by (cbn [tm_subst]; rewrite tm_subst_scons_shift; reflexivity);
    cbn [tm_subst] in Htop12;
    rewrite !tm_subst_BisectSt, !tm_subst_scons_shift in Htop12; cbn [tm_subst scons] in Htop12.
  replace (tm_subst (up_tm (scons k_top TmVar)) chi1) with chi0 in Htop12
    by (symmetry; unfold chi1; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|i]; reflexivity).
  fold st_top in Htop12.
  pose proof (ND_AndE1 _ _ _ _ _ _ Htop12) as Hn_st_init.
  pose proof (ND_AndE2 _ _ _ _ _ _ Htop12) as Hn_snd_ktop.
  (* ||TmSnd st_top|| <= ||st_top|| *)
  assert (Heta_t : muIPV_nd G D0 (FmEq P2 st_top (TmPair (TmFst st_top) (TmSnd st_top))))
    by (apply ND_Ax; [exact HD0 | apply (Ax_D2_Eta Intuitionistic G TyW2 TyW2 st_top Hst_top)]).
  assert (Hfn : has_type (P2 :: G) (TmNorm (TmVar 0)) TyN1)
    by (apply (T_Norm _ _ P2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hfn Heta_t) as Hn_eta; unfold tm_subst0 in Hn_eta; simpl in Hn_eta.
  assert (Hsnd_le_st : muIPV_nd G D0 (FmSub TyN1 TyN1 (TmNorm (TmSnd st_top)) (TmNorm st_top))).
  { eapply ipv_sub_eq_r;
      [ apply ipv_eq_sym; exact Hn_eta
      | apply (norm_v_le_pair_nd G D0 TyW2 TyW2); [exact HD0 | eapply T_Fst; exact Hst_top | eapply T_Snd; exact Hst_top] ]. }
  assert (Hktop_le_init : muIPV_nd G D0 (FmSub TyN1 TyN1 (TmNorm k_top) (TmNorm init))).
  { eapply ipv_sub_eq_l; [exact Hn_snd_ktop |].
    eapply ipv_sub_eq_r; [exact Hn_st_init | exact Hsnd_le_st]. }
  (* Compute ||k_top|| = S^10 ||v'|| and ||init|| = S^4 ||v'|| *)
  assert (Hnk1 : muIPV_nd G D0 (FmEq TyN1 (TmNorm (TmCons TyTwo TmFalse v')) (Nat.iter 5 TmSucc (TmNorm v'))))
    by (apply norm_cons_bit_eq_nd; [exact HD0 | left; reflexivity | exact Hv']).
  assert (Hnk2 : muIPV_nd G D0 (FmEq TyN1 (TmNorm k_top) (Nat.iter 10 TmSucc (TmNorm v')))).
  { eapply ipv_eq_trans; [apply norm_cons_bit_eq_nd; [exact HD0 | left; reflexivity | apply has_type_Cons; [apply has_type_False; exact Hctx | exact Hv']] |].
    assert (Hfs5 : has_type (TyN1 :: G) (Nat.iter 5 TmSucc (TmVar 0)) TyN1)
      by (apply has_type_iter_Succ, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hfs5 Hnk1) as Hc; unfold tm_subst0 in Hc; simpl in Hc; exact Hc. }
  assert (Hn_init : muIPV_nd G D0 (FmEq TyN1 (TmNorm init) (Nat.iter 4 TmSucc (TmNorm v')))).
  { assert (Hn2 : muIPV_nd G D0 (FmEq TyN1 (TmNorm init) (TmSucc (TmAdd (TmNorm v') (TmNorm (TmNil TyTwo))))))
      by (apply ND_Ax; [exact HD0 | apply (Ax_N2_Pair Intuitionistic G TyW2 TyW2 v' (TmNil TyTwo) Hv' (has_type_Nil G TyTwo eq_refl Hctx))]).
    pose proof (norm_Nil_eq_3_nd G D0 TyTwo eq_refl Hctx HD0) as Hn3.
    assert (Hnv : has_type G (TmNorm v') TyN1) by (apply (T_Norm _ _ TyW2); exact Hv').
    assert (Ha3 : muIPV_nd G D0 (FmEq TyN1 (TmAdd (TmNorm v') (nat_tally 3)) (Nat.iter 3 TmSucc (TmNorm v')))).
    { change (nat_tally 3) with (TmSucc (TmSucc (TmSucc TmZeroN1))).
      eapply ipv_eq_trans; [apply ipv_add_succ_r_nd; [exact HD0 | exact Hnv | repeat apply has_type_Succ; apply has_type_ZeroN1; exact Hctx] |].
      assert (Hfs : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1)
        by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
      assert (Ha2 : muIPV_nd G D0 (FmEq TyN1 (TmAdd (TmNorm v') (TmSucc (TmSucc TmZeroN1))) (TmSucc (TmSucc (TmNorm v'))))).
      { eapply ipv_eq_trans; [apply ipv_add_succ_r_nd; [exact HD0 | exact Hnv | apply has_type_Succ, has_type_ZeroN1; exact Hctx] |].
        assert (Ha1 : muIPV_nd G D0 (FmEq TyN1 (TmAdd (TmNorm v') (TmSucc TmZeroN1)) (TmSucc (TmNorm v')))).
        { eapply ipv_eq_trans; [apply ipv_add_succ_r_nd; [exact HD0 | exact Hnv | apply has_type_ZeroN1; exact Hctx] |].
          pose proof (ipv_inst1 G D0 TyN1 (TmNorm v') _ HD0 Hnv add_zero_r_prv) as Ha0; cbn [fm_subst tm_subst scons] in Ha0.
          pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hfs Ha0) as Hc0;
            unfold tm_subst0 in Hc0; simpl in Hc0; exact Hc0. }
        pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hfs Ha1) as Hc1'; unfold tm_subst0 in Hc1'; simpl in Hc1'; exact Hc1'. }
      pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hfs Ha2) as Hc2'; unfold tm_subst0 in Hc2'; simpl in Hc2'; exact Hc2'. }
    assert (Hfs : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1)
      by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    assert (Hadd_eq : muIPV_nd G D0 (FmEq TyN1 (TmAdd (TmNorm v') (TmNorm (TmNil TyTwo))) (Nat.iter 3 TmSucc (TmNorm v'))))
      by (eapply ipv_eq_trans; [apply ipv_add_cong_nd; [apply ND_EqI; [exact HD0 | exact Hnv] | exact Hn3] | exact Ha3]).
    pose proof (ipv_eq_cong G D0 _ _ _ _ _ Hfs Hadd_eq) as Hsc; unfold tm_subst0 in Hsc; simpl in Hsc.
    eapply ipv_eq_trans; [exact Hn2 | exact Hsc]. }
  assert (Hs10_4 : muIPV_nd G D0 (FmSub TyN1 TyN1 (Nat.iter 10 TmSucc (TmNorm v')) (Nat.iter 4 TmSucc (TmNorm v')))).
  { eapply ipv_sub_eq_l; [exact Hnk2 | eapply ipv_sub_eq_r; [exact Hn_init | exact Hktop_le_init]]. }
  assert (Hs5_4 : muIPV_nd G D0 (FmSub TyN1 TyN1 (TmSucc (Nat.iter 4 TmSucc (TmNorm v'))) (Nat.iter 4 TmSucc (TmNorm v')))).
  { eapply ipv_sub_trans; [| exact Hs10_4].
    exact (iter_succ_le_more_nd 5 G D0 (Nat.iter 5 TmSucc (TmNorm v')) HD0 (has_type_iter_Succ 5 _ _ (T_Norm _ _ TyW2 Hv'))). }
  eapply ND_ImpE;
    [ apply (succ_not_sub_self_nd G D0 (Nat.iter 4 TmSucc (TmNorm v')) HD0 (has_type_iter_Succ 4 _ _ (T_Norm _ _ TyW2 Hv')))
    | exact Hs5_4 ].
Qed.

(** Length-by-length [\Delta^\sqsubseteq_0]-induction using [ipv_bool_bisect_zeros_to_ones_nd]:
    if [chi0([]) = \mathsf{tt}] and [chi0] is unconditionally closed under [\mathsf{TmDyadicSucc}],
    then [chi0(\mathsf{Zeros}(v)) = \mathsf{tt}] for every [v : \mathsf{W}_2]. *)
Lemma ipv_bool_unbounded_dyadic_zeros_nd : forall G Delta chi0 v,
  Forall (wf_fm G) Delta ->
  has_type (TyW2 :: G) chi0 TyTwo ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (tm_subst0 (TmNil TyTwo) chi0) TmTrue) ->
  muIPV_nd G Delta
    (FmForall TyW2
      (FmImp (FmEq TyTwo chi0 TmTrue)
             (FmEq TyTwo (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun i => TmVar (S i))) chi0) TmTrue))) ->
  muIPV_nd G Delta (FmEq TyTwo (tm_subst0 (TmZerosW2 v) chi0) TmTrue).
Proof.
  intros G Delta chi0 v HDel Hchi Hv H0 Hstep.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (chi1 := tm_ren (up_ren S) chi0).
  assert (Hchi1 : has_type (TyW2 :: TyW2 :: G) chi1 TyTwo)
    by (apply (has_type_ren (TyW2 :: G) (TyW2 :: TyW2 :: G) (up_ren S) chi0 TyTwo Hchi);
          [apply wf_ctx_cons; [reflexivity | exact Hc1] | intros [|i] ty Hi; exact Hi]).
  set (phi := FmEq TyTwo (tm_subst0 (TmZerosW2 (TmVar 0)) chi1) TmTrue).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (apply WF_Eq; [eapply has_type_subst0_tm; [exact Hchi1 | apply has_type_ZerosW2, T_Var; [exact Hc1 | reflexivity]] | apply has_type_True; exact Hc1]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 v phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo v phi eq_refl HDel Hv Hwphi (D0_Eq _ _ _)).
    - (* Base v = [] *)
      unfold phi, fm_subst0, tm_subst0; cbn [fm_subst]; rewrite ?tm_subst_True, !tm_subst_comp; cbn [tm_subst scons].
      replace (tm_subst (fun x => tm_subst (scons (TmNil TyTwo) TmVar) (scons (TmZerosW2 (TmVar 0)) TmVar x)) chi1)
        with (tm_subst0 (TmZerosW2 (TmNil TyTwo)) chi0)
        by (unfold tm_subst0, chi1; rewrite tm_subst_ren; apply tm_subst_ext; intros [|i]; simpl; [rewrite ?tm_subst_ZerosW2; reflexivity | reflexivity]).
      pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hchi (bit_pad_nil_nd false G Delta Hctx HDel)) as Hcz.
      eapply ipv_eq_trans; [exact Hcz | exact H0].
    - (* Step v = d :: v' in G2 := TyW2 :: TyTwo :: G ([v'; d; ...G]) *)
      set (G2 := TyW2 :: TyTwo :: G).
      assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
      set (chi2 := tm_ren (up_ren (fun i => S (S i))) chi0).
      assert (Hchi2 : has_type (TyW2 :: G2) chi2 TyTwo)
        by (unfold chi2; apply (has_type_ren (TyW2 :: G) (TyW2 :: G2) (up_ren (fun i => S (S i))) chi0 TyTwo Hchi);
              [apply wf_ctx_cons; [reflexivity | exact Hc2] | intros [|i] ty Hi; exact Hi]).
      assert (Hv' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hd : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
      set (D2 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD2 : Forall (wf_fm G2) D2).
      { constructor.
        - apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|i] ty Hi; exact Hi.
        - apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]. }
      assert (HIH : muIPV_nd G2 D2 (FmEq TyTwo (tm_subst0 (TmZerosW2 (TmVar 0)) chi2) TmTrue)).
      { assert (Hraw : muIPV_nd G2 D2 (fm_ren (up_ren S) phi))
          by (apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity]).
        unfold phi, tm_subst0 in Hraw; cbn [fm_ren] in Hraw; rewrite tm_ren_subst, ?tm_ren_True_local in Hraw.
        replace (tm_subst (fun x => tm_ren (up_ren S) (scons (TmZerosW2 (TmVar 0)) TmVar x)) chi1)
          with (tm_subst0 (TmZerosW2 (TmVar 0)) chi2) in Hraw; [exact Hraw |].
        unfold tm_subst0, chi1, chi2; rewrite ?tm_ren_comp, !tm_subst_ren; apply tm_subst_ext; intros [|i]; simpl;
          [rewrite ?tm_ren_ZerosW2; reflexivity | reflexivity]. }
      (* Weaken Hstep into G2, D2 *)
      assert (Hstep2 : muIPV_nd G2 D2
        (FmForall TyW2
          (FmImp (FmEq TyTwo chi2 TmTrue)
                 (FmEq TyTwo (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun i => TmVar (S i))) chi2) TmTrue)))).
      { pose proof (nd_ren _ _ (muPV_axiom_wf Intuitionistic) G G2 (fun i => S (S i)) _ _
                      Hstep Hc2 (fun i ty Hi => Hi)) as Hr0.
        assert (Hr1 : muIPV_nd G2 D2 (fm_ren (fun i => S (S i))
          (FmForall TyW2
            (FmImp (FmEq TyTwo chi0 TmTrue)
                   (FmEq TyTwo (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun i => TmVar (S i))) chi0) TmTrue))))).
        { eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hr0); [exact HD2 |].
          intros f Hf; apply in_map_iff in Hf as [q [<- Hq]].
          right; rewrite map_map, in_map_iff; exists q; split;
            [unfold fm_shift; rewrite !fm_ren_comp; reflexivity | exact Hq]. }
        cbn [fm_ren] in Hr1; rewrite ?tm_ren_True_local in Hr1.
        replace (tm_ren (up_ren (fun i => S (S i)))
                   (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun i => TmVar (S i))) chi0))
          with (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun i => TmVar (S i))) chi2) in Hr1; [exact Hr1 |].
        unfold chi2; rewrite tm_ren_subst, tm_subst_ren; apply tm_subst_ext; intros [|i]; simpl;
          [rewrite ?tm_ren_DyadicSucc; reflexivity | reflexivity]. }
      pose proof (ipv_bool_bisect_zeros_to_ones_nd G2 D2 chi2 (TmVar 0) HD2 Hchi2 Hv' Hstep2 HIH) as Hones.
      pose proof (ND_ForallE _ _ G2 D2 TyW2 _ (TmOnesW2 (TmVar 0)) (has_type_OnesW2 _ _ Hv') Hstep2) as Hinst.
      unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst; rewrite ?tm_subst_True, !tm_subst_comp in Hinst; cbn [tm_subst scons] in Hinst.
      replace (tm_subst (fun x => tm_subst (scons (TmOnesW2 (TmVar 0)) TmVar) (scons (TmDyadicSucc (TmVar 0)) (fun i => TmVar (S i)) x)) chi2)
        with (tm_subst0 (TmDyadicSucc (TmOnesW2 (TmVar 0))) chi2) in Hinst
        by (unfold tm_subst0; apply tm_subst_ext; intros [|i]; simpl; [rewrite ?tm_subst_DyadicSucc; reflexivity | reflexivity]).
      pose proof (ND_ImpE _ _ _ _ _ _ Hinst Hones) as Hsucc_ones.
      pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hchi2 (dyadic_succ_ones_nd G2 D2 (TmVar 1) (TmVar 0) HD2 Hd Hv')) as Hc_so.
      unfold phi, tm_subst0; cbn [fm_subst]; rewrite ?tm_subst_True, !tm_subst_comp.
      replace (tm_subst (fun x => tm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (scons (TmZerosW2 (TmVar 0)) TmVar x)) chi1)
        with (tm_subst0 (TmZerosW2 (TmCons TyTwo (TmVar 1) (TmVar 0))) chi2).
      + eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc_so | exact Hsucc_ones].
      + unfold tm_subst0, chi1, chi2; rewrite !tm_subst_ren; apply tm_subst_ext; intros [|i]; simpl;
          [rewrite ?tm_subst_ZerosW2; reflexivity | reflexivity]. }
  unfold phi, fm_subst0, tm_subst0 in Hprv; cbn [fm_subst] in Hprv; rewrite ?tm_subst_True, !tm_subst_comp in Hprv.
  replace (tm_subst (fun x => tm_subst (scons v TmVar) (scons (TmZerosW2 (TmVar 0)) TmVar x)) chi1)
    with (tm_subst0 (TmZerosW2 v) chi0) in Hprv; [exact Hprv |].
  unfold tm_subst0, chi1; rewrite tm_subst_ren; apply tm_subst_ext; intros [|i]; simpl;
    [rewrite ?tm_subst_ZerosW2; reflexivity | reflexivity].
Qed.

(** Bounded dyadic induction for [\Delta^\sqsubseteq_0]-formulas holds directly in intuitionistic [\mu\mathsf{IPV}]! *)
Theorem ipv_dyadic_ind_Delta0_nd : forall G Delta phi w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  wf_fm (TyW2 :: G) phi ->
  is_Delta0 phi ->
  muIPV_nd G Delta (DyadicInd_fm phi w).
Proof.
  intros G Delta phi w HDel Hw Hwphi HD0.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  set (Hyp := FmAnd (fm_subst0 (TmNil TyTwo) phi)
                (FmBForallDyadicLe w
                  (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))).
  assert (HwHyp : wf_fm G Hyp).
  { pose proof (wf_fm_DyadicInd_fm G phi w Hw Hwphi) as HwDI.
    inversion HwDI; subst; assumption. }
  unfold DyadicInd_fm; apply ND_ImpI; [exact HwHyp |].
  set (D1 := Hyp :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwHyp | exact HDel]).
  apply (nd_bforall_dyadic_le_intro Intuitionistic (muPV_axiom Intuitionistic) G D1 w phi HD1 Hw).
  (* In G1 := TyW2 :: G (u0 = TmVar 0) with u0 <=_W2 tm_shift w *)
  set (G1 := TyW2 :: G).
  assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (w1 := tm_shift w).
  assert (Hw1 : has_type G1 w1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hw]).
  assert (Hu0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (D2 := FmDyadicLe (TmVar 0) w1 :: FmPrec (TmVar 0) w1 :: map fm_shift D1).
  assert (HD2 : Forall (wf_fm G1) D2)
    by (constructor; [apply wf_fm_DyadicLe; [exact Hu0 | exact Hw1] | constructor; [apply WF_Sub; apply (T_Norm _ _ TyW2); [exact Hu0 | exact Hw1] | apply Forall_map_fm_shift; [reflexivity | exact HD1]]]).
  set (cphi := chi_Delta0 phi).
  assert (Hcphi : has_type G1 cphi TyTwo) by (apply has_type_chi_Delta0; [exact HD0 | exact Hwphi]).
  pose proof (thm_5_2_char_iff_nd phi G1 D2 HD0 Hwphi HD2) as Hchar_u0.
  (* Exhaust cphi(u0) = TmFalse \/ cphi(u0) = TmTrue *)
  eapply ND_OrE; [apply two_exhaust_nd; [exact HD2 | exact Hcphi] | |].
  2: { set (D3 := FmEq TyTwo cphi TmTrue :: D2).
       assert (HD3 : Forall (wf_fm G1) D3)
         by (constructor; [apply WF_Eq; [exact Hcphi | apply has_type_True; exact Hc1] | exact HD2]).
       apply (nd_iff_r _ _ _ _ _ _ (thm_5_2_char_iff_nd phi G1 D3 HD0 Hwphi HD3)).
       apply ND_Hyp; [exact Hc1 | exact HD3 | left; reflexivity]. }
  (* Assume cphi(u0) = TmFalse and derive FmBot via chi_b(u) := TmAndB (TmDyadicLe u u0) cphi(u)! *)
  set (D3 := FmEq TyTwo cphi TmFalse :: D2).
  assert (HD3 : Forall (wf_fm G1) D3)
    by (constructor; [apply WF_Eq; [exact Hcphi | apply has_type_False; exact Hc1] | exact HD2]).
  apply ND_BotE; [exact Hwphi |].
  set (cphi_sh := tm_ren (up_ren S) cphi).
  set (chi_b := TmAndB (TmDyadicLe (TmVar 0) (TmVar 1)) cphi_sh).
  assert (Hc2 : wf_ctx (TyW2 :: G1) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc1]).
  assert (Hcphi_sh : has_type (TyW2 :: G1) cphi_sh TyTwo)
    by (apply (has_type_ren G1 (TyW2 :: G1) (up_ren S) cphi TyTwo Hcphi Hc2); intros [|i] ty Hi; exact Hi).
  assert (Hchib : has_type (TyW2 :: G1) chi_b TyTwo)
    by (apply has_type_AndB; [apply has_type_DyadicLe; apply T_Var; [exact Hc2 | reflexivity | exact Hc2 | reflexivity] | exact Hcphi_sh]).
  (* Extract Hyp_sh in G1, D3 *)
  assert (HHyp1 : muIPV_nd G1 D3 (fm_shift Hyp))
    by (apply ND_Hyp; [exact Hc1 | exact HD3 | right; right; right; left; reflexivity]).
  assert (Hphi_nil1 : muIPV_nd G1 D3 (fm_shift (fm_subst0 (TmNil TyTwo) phi)))
    by (exact (ND_AndE1 _ _ _ _ _ _ HHyp1)).
  assert (Hbstep1 : muIPV_nd G1 D3
    (fm_shift (FmBForallDyadicLe w (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))))
    by (exact (ND_AndE2 _ _ _ _ _ _ HHyp1)).
  (* 1. Base: chi_b([]) = TmTrue *)
  assert (Hb_nil : muIPV_nd G1 D3 (FmEq TyTwo (tm_subst0 (TmNil TyTwo) chi_b) TmTrue)).
  { unfold chi_b, tm_subst0; rewrite tm_subst_AndB, tm_subst_DyadicLe; cbn [tm_subst scons].
    replace (tm_subst (scons (TmNil TyTwo) TmVar) cphi_sh) with (tm_subst (scons (TmNil TyTwo) (fun i => TmVar (S i))) cphi)
      by (unfold cphi_sh; rewrite tm_subst_ren; apply tm_subst_ext; intros [|i]; reflexivity).
    assert (Hc_nil_t : has_type G1 (tm_subst (scons (TmNil TyTwo) (fun i => TmVar (S i))) cphi) TyTwo).
    { apply (has_type_subst G1 G1 _ cphi TyTwo Hcphi Hc1);
        intros [|i] ty Hi; simpl in *; [inversion Hi; subst; apply has_type_Nil; [reflexivity | exact Hc1] | apply T_Var; [exact Hc1 | exact Hi]]. }
    apply (nd_iff_r _ _ _ _ _ _
             (andB_true_iff_nd G1 D3 _ _ HD3
                (has_type_DyadicLe _ _ _ (has_type_Nil G1 TyTwo eq_refl Hc1) Hu0) Hc_nil_t)).
    apply ND_AndI; [exact (dyadic_le_nil_l_eq_nd G1 D3 (TmVar 0) HD3 Hu0) |].
    pose proof (nd_subst Intuitionistic _ (muPV_axiom_wf Intuitionistic) G1 G1
                  (scons (TmNil TyTwo) (fun i => TmVar (S i))) [] _
                  (thm_5_2_char_iff_nd phi G1 [] HD0 Hwphi (Forall_nil _)) Hc1
                  (fun k ty Hk => match k return nth_error G1 k = Some ty -> has_type G1 (scons (TmNil TyTwo) (fun i => TmVar (S i)) k) ty with
                                  | 0 => fun H0 => match H0 in (_ = y) return (match y with Some t => has_type G1 (TmNil TyTwo) t | None => True end) with eq_refl => has_type_Nil G1 TyTwo eq_refl Hc1 end
                                  | S i => fun Hi => T_Var G1 (S i) ty Hc1 Hi
                                  end Hk)) as Hch0.
    cbn [map fm_subst] in Hch0; rewrite ?tm_subst_True in Hch0.
    assert (Hch0_w : muIPV_nd G1 D3
      (FmIff (fm_subst (scons (TmNil TyTwo) (fun i => TmVar (S i))) phi)
             (FmEq TyTwo (tm_subst (scons (TmNil TyTwo) (fun i => TmVar (S i))) cphi) TmTrue)))
      by (eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hch0); [exact HD3 | intros _ []]).
    apply (nd_iff_l _ _ _ _ _ _ Hch0_w).
    replace (fm_subst (scons (TmNil TyTwo) (fun i => TmVar (S i))) phi)
      with (fm_shift (fm_subst0 (TmNil TyTwo) phi)); [exact Hphi_nil1 |].
    unfold fm_shift, fm_subst0; rewrite fm_ren_subst; apply fm_subst_ext; intros [|i]; simpl;
      [rewrite ?tm_ren_Nil; reflexivity | reflexivity]. }
  (* 2. Unconditional step: forall u : TyW2, chi_b(u) = TmTrue -> chi_b(succ u) = TmTrue *)
  assert (Hb_step : muIPV_nd G1 D3
    (FmForall TyW2
      (FmImp (FmEq TyTwo chi_b TmTrue)
             (FmEq TyTwo (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun i => TmVar (S i))) chi_b) TmTrue)))).
  { apply (ND_ForallI _ _ G1 D3 TyW2 _ eq_refl Hc1 HD3).
    set (G2 := TyW2 :: G1). (* [u; u0; ...G] *)
    assert (Hu : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hu0_2 : has_type G2 (TmVar 1) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hw2 : has_type G2 (tm_shift w1) TyW2) by (apply has_type_weaken; [reflexivity | exact Hw1]).
    apply ND_ImpI; [apply WF_Eq; [exact Hchib | apply has_type_True; exact Hc2] |].
    set (D4 := FmEq TyTwo chi_b TmTrue :: map fm_shift D3).
    assert (HD4 : Forall (wf_fm G2) D4)
      by (constructor; [apply WF_Eq; [exact Hchib | apply has_type_True; exact Hc2] | apply Forall_map_fm_shift; [reflexivity | exact HD3]]).
    pose proof (nd_iff_l _ _ _ _ _ _
                  (andB_true_iff_nd G2 D4 _ _ HD4 (has_type_DyadicLe _ _ _ Hu Hu0_2) Hcphi_sh)
                  (ND_Hyp _ _ G2 D4 _ Hc2 HD4 (or_introl eq_refl))) as Hboth.
    pose proof (ND_AndE1 _ _ _ _ _ _ Hboth) as Hu_le_u0.
    pose proof (ND_AndE2 _ _ _ _ _ _ Hboth) as Hcphi_u_true.
    (* Check u <> u0 since cphi(u0) = TmFalse while cphi(u) = TmTrue *)
    assert (Hcphi_u0_false : muIPV_nd G2 D4 (FmEq TyTwo (tm_shift cphi) TmFalse)).
    { assert (H0 : muIPV_nd G2 D4 (fm_shift (FmEq TyTwo cphi TmFalse)))
        by (apply ND_Hyp; [exact Hc2 | exact HD4 | right; left; reflexivity]).
      unfold fm_shift in H0; cbn [fm_ren] in H0; rewrite ?tm_ren_False_local in H0; exact H0. }
    assert (Hu_neq_u0 : muIPV_nd G2 D4 (FmNot (FmEq TyW2 (TmVar 0) (TmVar 1)))).
    { apply ND_ImpI; [apply WF_Eq; [exact Hu | exact Hu0_2] |].
      set (D5 := FmEq TyW2 (TmVar 0) (TmVar 1) :: D4).
      assert (HD5 : Forall (wf_fm G2) D5)
        by (constructor; [apply WF_Eq; [exact Hu | exact Hu0_2] | exact HD4]).
      assert (Hf_cp : has_type (TyW2 :: G2) (tm_ren (up_ren (fun i => S (S i))) cphi) TyTwo)
        by (apply (has_type_ren G1 (TyW2 :: G2) (up_ren (fun i => S (S i))) cphi TyTwo Hcphi);
              [apply wf_ctx_cons; [reflexivity | exact Hc2] | intros [|i] ty Hi; exact Hi]).
      pose proof (ipv_eq_cong G2 D5 _ _ _ _ _ Hf_cp (ND_Hyp _ _ G2 D5 _ Hc2 HD5 (or_introl eq_refl))) as Hce;
        unfold tm_subst0 in Hce; rewrite !tm_subst_ren in Hce.
      replace (tm_subst (fun x => scons (TmVar 0) TmVar (up_ren (fun i => S (S i)) x)) cphi) with cphi_sh in Hce
        by (unfold cphi_sh; rewrite tm_ren_as_subst; apply tm_subst_ext; intros [|i]; reflexivity).
      replace (tm_subst (fun x => scons (TmVar 1) TmVar (up_ren (fun i => S (S i)) x)) cphi) with (tm_shift cphi) in Hce
        by (unfold tm_shift; rewrite tm_ren_as_subst; apply tm_subst_ext; intros [|i]; reflexivity).
      assert (Hwf_eq : wf_fm G2 (FmEq TyW2 (TmVar 0) (TmVar 1))) by (apply WF_Eq; [exact Hu | exact Hu0_2]).
      assert (Hft : muIPV_nd G2 D5 (FmEq TyTwo TmFalse TmTrue)).
      { eapply ipv_eq_trans;
          [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwf_eq | exact Hcphi_u0_false]
          | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hce | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwf_eq | exact Hcphi_u_true]] ]. }
      exact (ND_ImpE _ _ _ _ _ _ (false_neq_true_nd G2 D5 Hc2 HD5) Hft). }
    (* Hence FmDyadicLt u u0, so succ(u) <=_W2 u0 by dyadic_succ_le_iff_lt_nd! *)
    assert (Hsucc_le_u0 : muIPV_nd G2 D4 (FmEq TyTwo (TmDyadicLe (TmDyadicSucc (TmVar 0)) (TmVar 1)) TmTrue)).
    { apply (nd_iff_r _ _ _ _ _ _ (dyadic_succ_le_iff_lt_nd G2 D4 (TmVar 0) (TmVar 1) HD4 Hu Hu0_2)).
      exact (ND_AndI _ _ _ _ _ _ Hu_le_u0 Hu_neq_u0). }
    (* Also u <=_W2 u0 and u0 <=_W2 w => u <=_W2 w, so Hbstep1 applies at u! *)
    assert (Hu0_le_w2 : muIPV_nd G2 D4 (FmDyadicLe (TmVar 1) (tm_shift w1))).
    { assert (H0 : muIPV_nd G2 D4 (fm_shift (FmDyadicLe (TmVar 0) w1)))
        by (apply ND_Hyp; [exact Hc2 | exact HD4 | right; right; left; reflexivity]).
      unfold fm_shift, FmDyadicLe in H0; cbn [fm_ren] in H0; rewrite tm_ren_DyadicLe, ?tm_ren_True_local in H0; exact H0. }
    pose proof (dyadic_le_trans_nd G2 D4 (TmVar 0) (TmVar 1) (tm_shift w1) HD4 Hu Hu0_2 Hw2 Hu_le_u0 Hu0_le_w2) as Hu_le_w2.
    (* Weaken Hbstep1 into G2, D4 and eliminate at TmVar 0 *)
    assert (Hbstep2 : muIPV_nd G2 D4
      (FmBForallDyadicLe (tm_shift w1)
        (FmImp (fm_ren (up_ren (fun i => S (S i))) phi)
               (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S (S (S k))))) phi)))).
    { pose proof (nd_ren _ _ (muPV_axiom_wf Intuitionistic) G1 G2 S _ _
                    Hbstep1 Hc2 (fun i ty Hi => Hi)) as Hr0.
      assert (Hr1 : muIPV_nd G2 D4 (fm_shift (fm_shift
        (FmBForallDyadicLe w (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))))).
      { eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hr0);
          [exact HD4 | intros f Hf; right; exact Hf]. }
      unfold FmBForallDyadicLe, FmBForallPrec, FmPrec, FmDyadicLe, fm_shift in Hr1 |- *;
        rewrite !fm_ren_comp in Hr1;
        cbn [fm_ren tm_ren scons up_ren] in Hr1 |- *; rewrite !tm_ren_DyadicLe, ?tm_ren_True_local in Hr1; cbn [tm_ren scons up_ren] in Hr1.
      replace (tm_ren (up_ren (fun i => S (S i))) (tm_shift w)) with (tm_shift (tm_shift w1)) in Hr1
        by (unfold w1, tm_shift; rewrite !tm_ren_comp; reflexivity).
      replace (fm_ren (up_ren (fun x => S (S x))) (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi))
        with (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S (S (S k))))) phi) in Hr1.
      - exact Hr1.
      - rewrite fm_ren_subst; apply fm_subst_ext; intros [|k]; simpl;
          [rewrite ?tm_ren_DyadicSucc; reflexivity | reflexivity]. }
    pose proof (nd_bforall_dyadic_le_elim Intuitionistic (muPV_axiom Intuitionistic)
                  (muPV_axiom_wf Intuitionistic) (fun G0 p0 Hp0 => Hp0)
                  G2 D4 (TmVar 0) (tm_shift w1) _ HD4 Hu Hw2 Hbstep2 Hu_le_w2) as Himp_u.
    unfold fm_subst0 in Himp_u; cbn [fm_subst] in Himp_u; rewrite !fm_subst_ren, !fm_subst_comp in Himp_u.
    replace (fm_subst (fun x => scons (TmVar 0) TmVar (up_ren (fun i => S (S i)) x)) phi)
      with (fm_ren (up_ren S) phi) in Himp_u
      by (rewrite fm_ren_as_subst; apply fm_subst_ext; intros [|i]; reflexivity).
    replace (fm_subst (fun x => tm_subst (scons (TmVar 0) TmVar) (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S (S (S k)))) x)) phi)
      with (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S (S k)))) phi) in Himp_u
      by (apply fm_subst_ext; intros [|i]; simpl; [rewrite ?tm_subst_DyadicSucc; reflexivity | reflexivity]).
    (* Convert cphi_sh = TmTrue -> fm_ren (up_ren S) phi, apply Himp_u, convert back to cphi(succ u) = TmTrue! *)
    pose proof (nd_ren _ _ (muPV_axiom_wf Intuitionistic) G1 G2 (up_ren S) [] _
                  (thm_5_2_char_iff_nd phi G1 [] HD0 Hwphi (Forall_nil _)) Hc2
                  (fun k ty Hk => match k return nth_error G1 k = Some ty -> nth_error G2 (up_ren S k) = Some ty with
                                  | 0 => fun H0 => H0 | S i => fun Hi => Hi end Hk)) as Hch_u0.
    cbn [map fm_ren] in Hch_u0; rewrite ?tm_ren_True_local in Hch_u0; fold cphi cphi_sh in Hch_u0.
    assert (Hch_u : muIPV_nd G2 D4 (FmIff (fm_ren (up_ren S) phi) (FmEq TyTwo cphi_sh TmTrue)))
      by (eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hch_u0); [exact HD4 | intros _ []]).
    pose proof (ND_ImpE _ _ _ _ _ _ Himp_u (nd_iff_r _ _ _ _ _ _ Hch_u Hcphi_u_true)) as Hphi_succ_u.
    pose proof (nd_subst Intuitionistic _ (muPV_axiom_wf Intuitionistic) G1 G2
                  (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S (S k)))) [] _
                  (thm_5_2_char_iff_nd phi G1 [] HD0 Hwphi (Forall_nil _)) Hc2
                  (fun k ty Hk => match k return nth_error G1 k = Some ty -> has_type G2 (scons (TmDyadicSucc (TmVar 0)) (fun j => TmVar (S (S j))) k) ty with
                                  | 0 => fun H0 => match H0 in (_ = y) return (match y with Some t => has_type G2 (TmDyadicSucc (TmVar 0)) t | None => True end) with eq_refl => has_type_DyadicSucc G2 (TmVar 0) Hu end
                                  | S j => fun Hj => T_Var G2 (S (S j)) ty Hc2 Hj
                                  end Hk)) as Hch_s0.
    cbn [map fm_subst] in Hch_s0; rewrite ?tm_subst_True in Hch_s0; fold cphi in Hch_s0.
    assert (Hch_s : muIPV_nd G2 D4
      (FmIff (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S (S k)))) phi)
             (FmEq TyTwo (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S (S k)))) cphi) TmTrue)))
      by (eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hch_s0); [exact HD4 | intros _ []]).
    pose proof (nd_iff_l _ _ _ _ _ _ Hch_s Hphi_succ_u) as Hcphi_succ_true.
    unfold chi_b; rewrite tm_subst_AndB, tm_subst_DyadicLe; cbn [tm_subst scons].
    replace (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun i => TmVar (S i))) cphi_sh)
      with (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S (S k)))) cphi)
      by (unfold cphi_sh; rewrite tm_subst_ren; apply tm_subst_ext; intros [|i]; reflexivity).
    assert (Hcs_t : has_type G2 (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S (S k)))) cphi) TyTwo).
    { apply (has_type_subst G1 G2 _ cphi TyTwo Hcphi Hc2);
        intros [|k] ty Hk; simpl in *; [inversion Hk; subst; apply has_type_DyadicSucc; exact Hu | apply T_Var; [exact Hc2 | exact Hk]]. }
    apply (nd_iff_r _ _ _ _ _ _
             (andB_true_iff_nd G2 D4 _ _ HD4 (has_type_DyadicLe _ _ _ (has_type_DyadicSucc _ _ Hu) Hu0_2) Hcs_t)).
    exact (ND_AndI _ _ _ _ _ _ Hsucc_le_u0 Hcphi_succ_true). }
  (* 3. Instantiate ipv_bool_unbounded_dyadic_zeros_nd at v := ff :: u0! *)
  set (v_big := TmCons TyTwo TmFalse (TmVar 0)).
  assert (Hv_big : has_type G1 v_big TyW2)
    by (apply has_type_Cons; [apply has_type_False; exact Hc1 | exact Hu0]).
  pose proof (ipv_bool_unbounded_dyadic_zeros_nd G1 D3 chi_b v_big HD3 Hchib Hv_big Hb_nil Hb_step) as Hz_big.
  unfold chi_b, tm_subst0 in Hz_big; rewrite tm_subst_AndB, tm_subst_DyadicLe in Hz_big; cbn [tm_subst scons] in Hz_big.
  assert (Hc_zbig : has_type G1 (tm_subst (scons (TmZerosW2 v_big) TmVar) cphi_sh) TyTwo).
  { apply (has_type_subst (TyW2 :: G1) G1 _ cphi_sh TyTwo Hcphi_sh Hc1);
      intros [|i] ty Hi; simpl in *; [inversion Hi; subst; apply has_type_ZerosW2; exact Hv_big | apply T_Var; [exact Hc1 | exact Hi]]. }
  pose proof (ND_AndE1 _ _ _ _ _ _
    (nd_iff_l _ _ _ _ _ _
       (andB_true_iff_nd G1 D3 _ _ HD3 (has_type_DyadicLe _ _ _ (has_type_ZerosW2 _ _ Hv_big) Hu0) Hc_zbig)
       Hz_big)) as Hle_big.
  pose proof (dyadic_le_norm_mono_nd G1 D3 (TmZerosW2 v_big) (TmVar 0) HD3 (has_type_ZerosW2 _ _ Hv_big) Hu0 Hle_big) as Hn_le.
  pose proof (bit_pad_norm_eq_nd false G1 D3 v_big HD3 Hv_big) as Hn_z.
  pose proof (norm_cons_bit_eq_nd G1 D3 TmFalse (TmVar 0) HD3 (or_introl eq_refl) Hu0) as Hn_c.
  assert (Hs5_u0 : muIPV_nd G1 D3 (FmSub TyN1 TyN1 (Nat.iter 5 TmSucc (TmNorm (TmVar 0))) (TmNorm (TmVar 0))))
    by (eapply ipv_sub_eq_l; [eapply ipv_eq_trans; [exact Hn_z | exact Hn_c] | exact Hn_le]).
  assert (Hs1_u0 : muIPV_nd G1 D3 (FmSub TyN1 TyN1 (TmSucc (TmNorm (TmVar 0))) (TmNorm (TmVar 0)))).
  { eapply ipv_sub_trans; [| exact Hs5_u0].
    exact (iter_succ_le_more_nd 4 G1 D3 (TmSucc (TmNorm (TmVar 0))) HD3 (has_type_Succ _ _ (T_Norm _ _ TyW2 Hu0))). }
  exact (ND_ImpE _ _ _ _ _ _ (succ_not_sub_self_nd G1 D3 (TmNorm (TmVar 0)) HD3 (T_Norm _ _ TyW2 Hu0)) Hs1_u0).
Qed.

(** ** Theorem 7.8(a): [\mu T^0_2 = \mu S^0_2 = \mu\mathsf{PV}] *)
Theorem muTi2_zero_to_muPV : forall G phi,
  muTi2_prv 0 G phi -> muPV_prv G phi.
Proof.
  apply cl_hilbert_transfer.
  intros G0 psi [G' phi0 Hb | G' w phi0 Hw Hwf Hsp].
  - exact (H_Ax Classical _ G' phi0 Hb).
  - inversion Hsp; subst.
    exact (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G' (DyadicInd_fm phi0 w))
             (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun G'' p Hp => Hp)
                G' [] (DyadicInd_fm phi0 w) (Forall_nil _)
                (ipv_dyadic_ind_Delta0_nd G' [] phi0 w (Forall_nil _) Hw Hwf H))).
Qed.

Theorem thm_7_8_a_muTi2_zero_iff_muPV : forall G phi,
  (muTi2_prv 0 G phi <-> muPV_prv G phi) /\
  (muTi2_prv 0 G phi <-> muSi2_prv 0 G phi).
Proof.
  intros G phi.
  assert (H1 : muTi2_prv 0 G phi <-> muPV_prv G phi).
  { split; [exact (muTi2_zero_to_muPV G phi) |].
    apply hilbert_ax_mono; intros G0 phi0 Hb; exact (Ax_Ti2_Base 0 G0 phi0 Hb). }
  split; [exact H1 |].
  exact (iff_trans H1 (iff_sym (muSi2_zero_iff_muPV G phi))).
Qed.
