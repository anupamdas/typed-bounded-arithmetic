(** * BHTi2Bridge (Section 7.3):
      Saturating Tally-to-Dyadic Bridge ([\mathsf{TmTal2Bin}], [\mathsf{TmCountLt}]),
      [\mu S^i_2 \subseteq \mu T^i_2], and Strict Prenex Equivalence [\mu\hat{T}^i_2 = \mu T^i_2]. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Export BHTi2Bisection.

Local Hint Constructors Forall : core.
Local Opaque TmApp TmBitPad TmDyadicSucc TmDyadicLe TmListLen sub_N1_tm.

(* ========================================================================= *)
(** ** Open-Context Tally Induction, Antisymmetry, Trichotomy, and [\hat{\Sigma}^\prec_i] Substitution *)
(* ========================================================================= *)

Lemma ipv_n1_ind_nd : forall G Delta n phi,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  wf_fm (TyN1 :: G) phi ->
  is_Delta0 phi ->
  muIPV_nd G Delta (fm_subst0 TmZeroN1 phi) ->
  muIPV_nd (TyN1 :: G) (phi :: map fm_shift Delta)
    (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi) ->
  muIPV_nd G Delta (fm_subst0 n phi).
Proof.
  intros G Delta n phi HDel Hn Hphi HD0 Hbase Hstep.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (Hind : muIPV_nd G Delta (n1_ind_fm phi))
    by (apply prv_to_ipv; [exact HDel | apply n1_ind_prv; [exact Hphi | exact HD0]]).
  assert (Hall : muIPV_nd G Delta (FmForall TyN1 phi)).
  { eapply ND_ImpE; [exact Hind |].
    apply ND_AndI; [exact Hbase |].
    apply (ND_ForallI _ _ G Delta TyN1 _ eq_refl Hctx HDel).
    apply ND_ImpI; [exact Hphi | exact Hstep]. }
  exact (ND_ForallE _ _ G Delta TyN1 phi n Hn Hall).
Qed.

Lemma n1_sub_antisym_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 m n) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n m) ->
  muIPV_nd G Delta (FmEq TyN1 m n).
Proof.
  intros G Delta m n HDel Hm Hn Hmn Hnm.
  eapply ND_ImpE;
    [ exact (thm_5_2_dne_Delta0_nd (FmEq TyN1 m n) G Delta (D0_Eq TyN1 m n) (WF_Eq G TyN1 m n Hm Hn) HDel) |].
  apply ND_ImpI; [apply wf_fm_Not, WF_Eq; [exact Hm | exact Hn] |].
  set (D1 := FmNot (FmEq TyN1 m n) :: Delta).
  assert (HD1 : Forall (wf_fm G) D1)
    by (constructor; [apply wf_fm_Not, WF_Eq; [exact Hm | exact Hn] | exact HDel]).
  assert (Hneq : muIPV_nd G D1 (FmNot (FmEq TyN1 m n)))
    by (apply ND_Hyp; [exact (has_type_wf_ctx _ _ _ Hm) | exact HD1 | left; reflexivity]).
  assert (Hwneq : wf_fm G (FmNot (FmEq TyN1 m n)))
    by (apply wf_fm_Not, WF_Eq; [exact Hm | exact Hn]).
  pose proof (n1_strict_le_succ_nd G D1 m n HD1 Hm Hn
                (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwneq Hmn) Hneq) as Hsm_n.
  pose proof (ipv_sub_trans G D1 TyN1 TyN1 TyN1 (TmSucc m) n m Hsm_n
                (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwneq Hnm)) as Hsm_m.
  exact (ND_ImpE _ _ _ _ _ _ (succ_not_sub_self_nd G D1 m HD1 Hm) Hsm_m).
Qed.

Lemma n1_trichotomy_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmOr (FmSub TyN1 TyN1 m n) (FmSub TyN1 TyN1 (TmSucc n) m)).
Proof.
  intros G Delta m n HDel Hm Hn.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 m n _ HDel Hm Hn tally_trichotomy_prv) as H.
  cbn [fm_subst tm_subst scons] in H; exact H.
Qed.

Lemma is_HatPH_subst :
  (forall i phi, is_HatSigmaPrec i phi -> forall sub, is_HatSigmaPrec i (fm_subst sub phi)) /\
  (forall i phi, is_HatPiPrec i phi -> forall sub, is_HatPiPrec i (fm_subst sub phi)).
Proof.
  apply is_HatPH_comb.
  - intros phi H0 sub; apply HSP_Zero, is_Delta0_subst; exact H0.
  - intros i phi _ IH sub; apply HSP_FromPrevSigma, IH.
  - intros i phi _ IH sub; apply HSP_FromPrevPi, IH.
  - intros i sigma t phi _ IH sub; rewrite fm_subst_BExistsPrec; apply HSP_Step, IH.
  - intros phi H0 sub; apply HPP_Zero, is_Delta0_subst; exact H0.
  - intros i phi _ IH sub; apply HPP_FromPrevSigma, IH.
  - intros i phi _ IH sub; apply HPP_FromPrevPi, IH.
  - intros i sigma t phi _ IH sub; rewrite fm_subst_BForallPrec; apply HPP_Step, IH.
Qed.

(* ========================================================================= *)
(** ** [\mathsf{TmTal2Bin} : \mathsf{N}_1 \to \mathsf{W}_2] (Tally-to-Bijective-Dyadic) *)
(* ========================================================================= *)

Definition tal2bin_step : tm :=
  TmCase (TmVar 0) (TmNil TyTwo) (TmDyadicSucc (TmVar 0)).

Definition tal2bin_bound_body : tm :=
  TmAdd (TmMul (TmVar 0) (nat_tally 5)) (nat_tally 3).

Definition TmTal2Bin (n : tm) : tm :=
  TmIter FN1 TyW2 n tal2bin_step (tm_subst0 n tal2bin_bound_body).

Lemma has_type_tal2bin_step : forall G,
  wf_ctx G = true ->
  has_type (TySum TyOne TyW2 :: G) tal2bin_step TyW2.
Proof.
  intros G Hctx; unfold tal2bin_step.
  assert (Hc1 : wf_ctx (TySum TyOne TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  apply T_Case with (sigma := TyOne) (tau := TyW2).
  - apply T_Var; [exact Hc1 | reflexivity].
  - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc1]].
  - apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity].
Qed.

Lemma has_type_tal2bin_bound_body :
  has_type [TyN1] tal2bin_bound_body TyN1.
Proof.
  unfold tal2bin_bound_body; apply T_Add;
    [ apply T_Mul; [apply T_Var; reflexivity | apply has_type_nat_tally; reflexivity]
    | apply has_type_nat_tally; reflexivity ].
Qed.

Lemma has_type_Tal2Bin : forall G n,
  has_type G n TyN1 ->
  has_type G (TmTal2Bin n) TyW2.
Proof.
  intros G n Hn; pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  unfold TmTal2Bin; apply T_Iter with (tau := TyN1).
  - reflexivity.
  - exact Hn.
  - change (ty_subst0 TyW2 FN1) with (TySum TyOne TyW2); apply has_type_tal2bin_step; exact Hctx.
  - unfold tal2bin_bound_body, tm_subst0; cbn [tm_subst scons]; repeat rewrite tm_subst_nat_tally.
    apply T_Add;
      [ apply T_Mul; [exact Hn | apply has_type_nat_tally; exact Hctx]
      | apply has_type_nat_tally; exact Hctx ].
Qed.

Lemma tm_ren_tal2bin_step : forall xi,
  tm_ren (up_ren xi) tal2bin_step = tal2bin_step.
Proof.
  intro xi; unfold tal2bin_step; cbn [tm_ren]; rewrite ?tm_ren_Nil, tm_ren_DyadicSucc; reflexivity.
Qed.

Lemma tm_subst_tal2bin_step : forall sig,
  tm_subst (up_tm sig) tal2bin_step = tal2bin_step.
Proof.
  intro sig; unfold tal2bin_step; cbn [tm_subst]; rewrite ?tm_subst_Nil, tm_subst_DyadicSucc; reflexivity.
Qed.

Lemma tm_ren_Tal2Bin : forall xi n,
  tm_ren xi (TmTal2Bin n) = TmTal2Bin (tm_ren xi n).
Proof.
  intros xi n; unfold TmTal2Bin, tal2bin_bound_body, tm_subst0;
    cbn [tm_ren tm_subst scons];
    repeat rewrite tm_subst_nat_tally, !tm_ren_nat_tally, tm_ren_tal2bin_step; reflexivity.
Qed.

Lemma tm_subst_Tal2Bin : forall sig n,
  tm_subst sig (TmTal2Bin n) = TmTal2Bin (tm_subst sig n).
Proof.
  intros sig n; unfold TmTal2Bin, tal2bin_bound_body, tm_subst0;
    cbn [tm_subst scons];
    repeat rewrite tm_subst_nat_tally, tm_subst_tal2bin_step; reflexivity.
Qed.

Lemma tal2bin_bound_mono_nd : forall G Delta w1 w2,
  Forall (wf_fm G) Delta ->
  has_type G w1 TyN1 ->
  has_type G w2 TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 w1 w2) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (tm_subst0 w1 tal2bin_bound_body) (tm_subst0 w2 tal2bin_bound_body)).
Proof.
  intros G Delta w1 w2 HDel Hw1 Hw2 H12.
  pose proof (has_type_wf_ctx _ _ _ Hw1) as Hctx.
  unfold tal2bin_bound_body, tm_subst0; cbn [tm_subst scons]; repeat rewrite tm_subst_nat_tally.
  apply ipv_add_le_mono_nd;
    [ apply ipv_mul_le_mono_nd;
        [ exact H12 | apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_nat_tally; exact Hctx] ]
    | apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_nat_tally; exact Hctx] ].
Qed.

Lemma tal2bin_step_bound_nd : forall G Delta v g,
  Forall (wf_fm G) Delta ->
  has_type G v (unfold_mu FN1) ->
  has_type (TyN1 :: G) g TyW2 ->
  muIPV_nd (TyN1 :: G)
    (FmSub TyN1 (unfold_mu FN1) (TmVar 0) (tm_shift v) :: map fm_shift Delta)
    (FmSub TyN1 TyN1 (TmNorm g) (tm_subst0 (TmVar 0) tal2bin_bound_body)) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (tm_subst0 (TmMap FN1 v [g]) tal2bin_step))
      (tm_subst0 (TmIn FN1 v) tal2bin_bound_body)).
Proof.
  intros G Delta v g HDel Hv Hg Hbr.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  set (sU := TySum TyOne TyN1).
  change (unfold_mu FN1) with sU in Hv, Hbr.
  assert (Hbrs : has_type_branches G [TyN1] [TyW2] [g]) by (apply TB_Cons; [exact Hg | apply TB_Nil]).
  assert (Hm : has_type G (TmMap FN1 v [g]) (TySum TyOne TyW2)).
  { change (TySum TyOne TyW2) with (ty_inst [TyW2] FN1).
    apply (T_Map G FN1 [TyN1] [TyW2] v [g] Hctx eq_refl eq_refl eq_refl eq_refl Hv Hbrs). }
  assert (Hcand_t : has_type G (tm_subst0 (TmMap FN1 v [g]) tal2bin_step) TyW2)
    by (eapply has_type_subst0_tm; [apply has_type_tal2bin_step; exact Hctx | exact Hm]).
  assert (Hinv : has_type G (TmIn FN1 v) TyN1) by (apply T_In; [reflexivity | exact Hv]).
  assert (HBinv : has_type G (tm_subst0 (TmIn FN1 v) tal2bin_bound_body) TyN1).
  { unfold tal2bin_bound_body, tm_subst0; cbn [tm_subst scons]; repeat rewrite tm_subst_nat_tally.
    apply T_Add; [apply T_Mul; [exact Hinv | apply has_type_nat_tally; exact Hctx] | apply has_type_nat_tally; exact Hctx]. }
  set (Goal := FmSub TyN1 TyN1
                 (TmNorm (tm_subst0 (TmMap FN1 v [g]) tal2bin_step))
                 (tm_subst0 (TmIn FN1 v) tal2bin_bound_body)).
  assert (HwGoal : wf_fm G Goal)
    by (apply WF_Sub; [apply (T_Norm _ _ TyW2); exact Hcand_t | exact HBinv]).
  assert (Hexh : muIPV_nd G Delta
    (FmOr (FmBExistsSub TyOne sU v (FmEq sU (tm_shift v) (TmInl TyOne TyN1 (TmVar 0))))
          (FmBExistsSub TyN1 sU v (FmEq sU (tm_shift v) (TmInr TyOne TyN1 (TmVar 0))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G TyOne TyN1 v Hv)]).
  eapply ND_OrE; [exact Hexh | |].
  - (* v = inl u0 => 0 *)
    set (ExL := FmBExistsSub TyOne sU v (FmEq sU (tm_shift v) (TmInl TyOne TyN1 (TmVar 0)))).
    assert (HwExL : wf_fm G ExL)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hv | apply WF_Eq; [apply has_type_weaken; [reflexivity | exact Hv] | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExL :: Delta) TyOne sU v _ Goal HwGoal Hv
              (ND_Hyp _ _ G (ExL :: Delta) _ Hctx (Forall_cons _ HwExL HDel) (or_introl eq_refl))).
    set (G1 := TyOne :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    set (D1 := FmSub TyOne sU (TmVar 0) (tm_shift v)
               :: FmEq sU (tm_shift v) (TmInl TyOne TyN1 (TmVar 0))
               :: map fm_shift (ExL :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [exact Hc1 | reflexivity]).
    assert (Hv1 : has_type G1 (tm_shift v) sU) by (apply has_type_weaken; [reflexivity | exact Hv]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [exact Hu0 | exact Hv1] | constructor; [apply WF_Eq; [exact Hv1 | apply T_Inl; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; [exact HwExL | exact HDel]]]]).
    assert (Hu_unit : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D1_One Intuitionistic G1 (TmVar 0) Hu0)]).
    assert (Hf_inl : has_type (TyOne :: G1) (TmInl TyOne TyN1 (TmVar 0)) sU)
      by (apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_inl Hu_unit) as Hinl_u; unfold tm_subst0 in Hinl_u; simpl in Hinl_u.
    assert (Hv_eq : muIPV_nd G1 D1 (FmEq sU (tm_shift v) (TmInl TyOne TyN1 TmUnit)))
      by (eapply ipv_eq_trans; [apply ND_Hyp; [exact Hc1 | exact HD1 | right; left; reflexivity] | exact Hinl_u]).
    set (g1 := tm_ren (up_ren S) g).
    assert (Hg1 : has_type (TyN1 :: G1) g1 TyW2)
      by (apply (has_type_ren (TyN1 :: G) (TyN1 :: G1) (up_ren S) g TyW2 Hg); [apply wf_ctx_cons; [reflexivity | exact Hc1] | intros [|k] ty Hk; exact Hk]).
    assert (Hbrs1 : has_type_branches G1 [TyN1] [TyW2] [g1]) by (apply TB_Cons; [exact Hg1 | apply TB_Nil]).
    unfold Goal, fm_shift; cbn [fm_ren tm_ren];
      rewrite (closed1_subst0_ren _ _ tal2bin_step _ S (has_type_tal2bin_step [] eq_refl));
      rewrite (closed1_subst0_ren _ _ tal2bin_bound_body _ S has_type_tal2bin_bound_body);
      cbn [tm_ren map]; fold g1.
    assert (Hf_m : has_type (sU :: G1) (TmMap FN1 (TmVar 0) [tm_ren (up_ren S) g1]) (TySum TyOne TyW2)).
    { change (TySum TyOne TyW2) with (ty_inst [TyW2] FN1).
      apply (T_Map (sU :: G1) FN1 [TyN1] [TyW2] (TmVar 0) _ (wf_ctx_cons sU G1 eq_refl Hc1)
               eq_refl eq_refl eq_refl eq_refl (T_Var (sU :: G1) 0 sU (wf_ctx_cons sU G1 eq_refl Hc1) eq_refl)
               (has_type_branches_weaken G1 sU [TyN1] [TyW2] [g1] Hc1 eq_refl eq_refl Hbrs1)). }
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_m Hv_eq) as Hm1; unfold tm_subst0 in Hm1; cbn [tm_subst scons map] in Hm1.
    replace (tm_subst (up_tm (scons (tm_shift v) TmVar)) (tm_ren (up_ren S) g1)) with g1 in Hm1
      by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
    replace (tm_subst (up_tm (scons (TmInl TyOne TyN1 TmUnit) TmVar)) (tm_ren (up_ren S) g1)) with g1 in Hm1
      by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
    assert (Hd5L : muIPV_nd G1 D1
      (FmEq (TySum TyOne TyW2) (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [g1])
                               (TmInl TyOne TyW2 (TmMap TyOne TmUnit [g1]))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumL Intuitionistic G1 TyOne (TyVar 0) [TyN1] [TyW2] [g1] TmUnit Hc1 eq_refl eq_refl eq_refl eq_refl eq_refl Hbrs1 (T_Unit G1 Hc1))]).
    assert (Hd5O : muIPV_nd G1 D1 (FmEq TyOne (TmMap TyOne TmUnit [g1]) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D5_One Intuitionistic G1 [TyN1] [TyW2] [g1] Hc1 eq_refl eq_refl eq_refl Hbrs1)]).
    assert (Hf_inlw : has_type (TyOne :: G1) (TmInl TyOne TyW2 (TmVar 0)) (TySum TyOne TyW2))
      by (apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_inlw Hd5O) as Hd5O_c; unfold tm_subst0 in Hd5O_c; simpl in Hd5O_c.
    assert (Hmap_eq : muIPV_nd G1 D1 (FmEq (TySum TyOne TyW2) (TmMap FN1 (tm_shift v) [g1]) (TmInl TyOne TyW2 TmUnit)))
      by (eapply ipv_eq_trans; [exact Hm1 | eapply ipv_eq_trans; [exact Hd5L | exact Hd5O_c]]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ (has_type_tal2bin_step G1 Hc1) Hmap_eq) as Hst_c.
    assert (HbL : muIPV_nd G1 D1 (FmEq TyW2 (tm_subst0 (TmInl TyOne TyW2 TmUnit) tal2bin_step) (TmNil TyTwo))).
    { unfold tal2bin_step, tm_subst0; cbn [tm_subst scons]; rewrite ?tm_subst_Nil, tm_subst_DyadicSucc; cbn [tm_subst scons].
      pose proof (Ax_D3_BetaL Intuitionistic G1 TyOne TyW2 TyW2 TmUnit (TmNil TyTwo) (TmDyadicSucc (TmVar 0))
                    eq_refl (T_Unit G1 Hc1)
                    (has_type_Nil (TyOne :: G1) TyTwo eq_refl (wf_ctx_cons TyOne G1 eq_refl Hc1))
                    (has_type_DyadicSucc (TyW2 :: G1) (TmVar 0) (T_Var (TyW2 :: G1) 0 TyW2 (wf_ctx_cons TyW2 G1 eq_refl Hc1) eq_refl))) as Hax.
      unfold tm_subst0 in Hax; rewrite ?tm_subst_Nil in Hax; apply ND_Ax; [exact HD1 | exact Hax]. }
    assert (Hlhs_eq : muIPV_nd G1 D1 (FmEq TyW2 (tm_subst0 (TmMap FN1 (tm_shift v) [g1]) tal2bin_step) (TmNil TyTwo)))
      by (eapply ipv_eq_trans; [exact Hst_c | exact HbL]).
    assert (Hf_nw : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1)
      by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_nw Hlhs_eq) as HnL; unfold tm_subst0 in HnL; simpl in HnL.
    pose proof (norm_Nil_eq_3_nd G1 D1 TyTwo eq_refl Hc1 HD1) as Hn3.
    (* RHS: tm_subst0 (TmIn FN1 (tm_shift v)) tal2bin_bound_body = tm_subst0 TmZeroN1 tal2bin_bound_body = nat_tally 3 *)
    assert (Hf_in : has_type (sU :: G1) (tm_subst0 (TmIn FN1 (TmVar 0)) tal2bin_bound_body) TyN1).
    { unfold tal2bin_bound_body, tm_subst0; cbn [tm_subst scons]; repeat rewrite tm_subst_nat_tally.
      assert (Hcs : wf_ctx (sU :: G1) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc1]).
      apply T_Add; [apply T_Mul; [apply T_In; [reflexivity | apply T_Var; [exact Hcs | reflexivity]] | apply has_type_nat_tally; exact Hcs] | apply has_type_nat_tally; exact Hcs]. }
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_in Hv_eq) as Hrhs1.
    unfold tal2bin_bound_body, tm_subst0 in Hrhs1 |- *; cbn [tm_subst scons] in Hrhs1 |- *;
      repeat rewrite tm_subst_nat_tally in Hrhs1; cbn [tm_subst scons] in Hrhs1; repeat rewrite tm_subst_nat_tally in Hrhs1;
      repeat rewrite tm_subst_nat_tally.
    change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1 in Hrhs1.
    assert (Hm0 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul TmZeroN1 (nat_tally 5)) TmZeroN1))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulZero Intuitionistic G1 (nat_tally 5) (has_type_nat_tally 5 G1 Hc1))]).
    assert (Ha0 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd TmZeroN1 (nat_tally 3)) (nat_tally 3)))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddZero Intuitionistic G1 (nat_tally 3) (has_type_nat_tally 3 G1 Hc1))]).
    assert (Hrhs_eq : muIPV_nd G1 D1
      (FmEq TyN1 (TmAdd (TmMul (TmIn FN1 (tm_shift v)) (nat_tally 5)) (nat_tally 3)) (nat_tally 3))).
    { eapply ipv_eq_trans; [exact Hrhs1 |].
      eapply ipv_eq_trans;
        [ apply ipv_add_cong_nd; [exact Hm0 | apply ND_EqI; [exact HD1 | apply has_type_nat_tally; exact Hc1]]
        | exact Ha0 ]. }
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact HnL | exact Hn3] |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hrhs_eq |].
    apply sub_refl_nd; [reflexivity | exact HD1 | apply has_type_nat_tally; exact Hc1].
  - (* v = inr m => S m *)
    set (ExR := FmBExistsSub TyN1 sU v (FmEq sU (tm_shift v) (TmInr TyOne TyN1 (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hv | apply WF_Eq; [apply has_type_weaken; [reflexivity | exact Hv] | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExR :: Delta) TyN1 sU v _ Goal HwGoal Hv
              (ND_Hyp _ _ G (ExR :: Delta) _ Hctx (Forall_cons _ HwExR HDel) (or_introl eq_refl))).
    set (G1 := TyN1 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    set (D1 := FmSub TyN1 sU (TmVar 0) (tm_shift v)
               :: FmEq sU (tm_shift v) (TmInr TyOne TyN1 (TmVar 0))
               :: map fm_shift (ExR :: Delta)).
    assert (Hm0 : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
    assert (Hv1 : has_type G1 (tm_shift v) sU) by (apply has_type_weaken; [reflexivity | exact Hv]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [exact Hm0 | exact Hv1] | constructor; [apply WF_Eq; [exact Hv1 | apply T_Inr; [reflexivity | exact Hm0]] | apply Forall_map_fm_shift; [reflexivity | constructor; [exact HwExR | exact HDel]]]]).
    assert (Hv_eq : muIPV_nd G1 D1 (FmEq sU (tm_shift v) (TmInr TyOne TyN1 (TmVar 0))))
      by (apply ND_Hyp; [exact Hc1 | exact HD1 | right; left; reflexivity]).
    set (g1 := tm_ren (up_ren S) g).
    assert (Hg1 : has_type (TyN1 :: G1) g1 TyW2)
      by (apply (has_type_ren (TyN1 :: G) (TyN1 :: G1) (up_ren S) g TyW2 Hg); [apply wf_ctx_cons; [reflexivity | exact Hc1] | intros [|k] ty Hk; exact Hk]).
    assert (Hbrs1 : has_type_branches G1 [TyN1] [TyW2] [g1]) by (apply TB_Cons; [exact Hg1 | apply TB_Nil]).
    unfold Goal, fm_shift; cbn [fm_ren tm_ren];
      rewrite (closed1_subst0_ren _ _ tal2bin_step _ S (has_type_tal2bin_step [] eq_refl));
      rewrite (closed1_subst0_ren _ _ tal2bin_bound_body _ S has_type_tal2bin_bound_body);
      cbn [tm_ren map]; fold g1.
    assert (Hf_m : has_type (sU :: G1) (TmMap FN1 (TmVar 0) [tm_ren (up_ren S) g1]) (TySum TyOne TyW2)).
    { change (TySum TyOne TyW2) with (ty_inst [TyW2] FN1).
      apply (T_Map (sU :: G1) FN1 [TyN1] [TyW2] (TmVar 0) _ (wf_ctx_cons sU G1 eq_refl Hc1)
               eq_refl eq_refl eq_refl eq_refl (T_Var (sU :: G1) 0 sU (wf_ctx_cons sU G1 eq_refl Hc1) eq_refl)
               (has_type_branches_weaken G1 sU [TyN1] [TyW2] [g1] Hc1 eq_refl eq_refl Hbrs1)). }
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_m Hv_eq) as Hm1; unfold tm_subst0 in Hm1; cbn [tm_subst scons map] in Hm1.
    replace (tm_subst (up_tm (scons (tm_shift v) TmVar)) (tm_ren (up_ren S) g1)) with g1 in Hm1
      by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
    replace (tm_subst (up_tm (scons (TmInr TyOne TyN1 (TmVar 0)) TmVar)) (tm_ren (up_ren S) g1)) with g1 in Hm1
      by (symmetry; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
    assert (Hd5R : muIPV_nd G1 D1
      (FmEq (TySum TyOne TyW2) (TmMap FN1 (TmInr TyOne TyN1 (TmVar 0)) [g1])
                               (TmInr TyOne TyW2 (TmMap (TyVar 0) (TmVar 0) [g1]))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumR Intuitionistic G1 TyOne (TyVar 0) [TyN1] [TyW2] [g1] (TmVar 0) Hc1 eq_refl eq_refl eq_refl eq_refl eq_refl Hbrs1 Hm0)]).
    assert (Hd5V : muIPV_nd G1 D1 (FmEq TyW2 (TmMap (TyVar 0) (TmVar 0) [g1]) g)).
    { pose proof (Ax_D5_Var Intuitionistic G1 [TyN1] [TyW2] [g1] 0 TyN1 TyW2 g1 (TmVar 0)
                    Hc1 eq_refl eq_refl eq_refl Hbrs1 eq_refl eq_refl eq_refl Hm0) as Hax.
      replace (tm_subst0 (TmVar 0) g1) with g in Hax
        by (symmetry; unfold g1, tm_subst0; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
      apply ND_Ax; [exact HD1 | exact Hax]. }
    assert (Hf_inrw : has_type (TyW2 :: G1) (TmInr TyOne TyW2 (TmVar 0)) (TySum TyOne TyW2))
      by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_inrw Hd5V) as Hd5V_c; unfold tm_subst0 in Hd5V_c; simpl in Hd5V_c.
    assert (Hmap_eq : muIPV_nd G1 D1 (FmEq (TySum TyOne TyW2) (TmMap FN1 (tm_shift v) [g1]) (TmInr TyOne TyW2 g)))
      by (eapply ipv_eq_trans; [exact Hm1 | eapply ipv_eq_trans; [exact Hd5R | exact Hd5V_c]]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ (has_type_tal2bin_step G1 Hc1) Hmap_eq) as Hst_c.
    assert (HbR : muIPV_nd G1 D1 (FmEq TyW2 (tm_subst0 (TmInr TyOne TyW2 g) tal2bin_step) (TmDyadicSucc g))).
    { unfold tal2bin_step, tm_subst0; cbn [tm_subst scons]; rewrite ?tm_subst_Nil, tm_subst_DyadicSucc; cbn [tm_subst scons].
      pose proof (Ax_D3_BetaR Intuitionistic G1 TyOne TyW2 TyW2 g (TmNil TyTwo) (TmDyadicSucc (TmVar 0))
                    eq_refl Hg
                    (has_type_Nil (TyOne :: G1) TyTwo eq_refl (wf_ctx_cons TyOne G1 eq_refl Hc1))
                    (has_type_DyadicSucc (TyW2 :: G1) (TmVar 0) (T_Var (TyW2 :: G1) 0 TyW2 (wf_ctx_cons TyW2 G1 eq_refl Hc1) eq_refl))) as Hax.
      unfold tm_subst0 in Hax; rewrite tm_subst_DyadicSucc in Hax; cbn [tm_subst scons] in Hax;
        apply ND_Ax; [exact HD1 | exact Hax]. }
    assert (Hlhs_eq : muIPV_nd G1 D1 (FmEq TyW2 (tm_subst0 (TmMap FN1 (tm_shift v) [g1]) tal2bin_step) (TmDyadicSucc g)))
      by (eapply ipv_eq_trans; [exact Hst_c | exact HbR]).
    assert (Hf_nw : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1)
      by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_nw Hlhs_eq) as HnL; unfold tm_subst0 in HnL; simpl in HnL.
    (* Weaken Hbr into G1, D1 *)
    assert (Hg_le_Bm : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm g) (tm_subst0 (TmVar 0) tal2bin_bound_body))).
    { eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbr); [exact HD1 |].
      intros f [<- | Hf]; [left; reflexivity | right; right; right; exact Hf]. }
    pose proof (dyadic_succ_norm_le_nd G1 D1 g HD1 Hg) as Hds_le.
    assert (H5_Bm : muIPV_nd G1 D1
      (FmSub TyN1 TyN1 (TmNorm (TmDyadicSucc g)) (TmAdd (nat_tally 5) (tm_subst0 (TmVar 0) tal2bin_bound_body)))).
    { eapply ipv_sub_trans; [exact Hds_le |].
      apply ipv_add_le_mono_nd;
        [ apply sub_refl_nd; [reflexivity | exact HD1 | apply has_type_nat_tally; exact Hc1]
        | exact Hg_le_Bm ]. }
    (* RHS: B[TmIn FN1 (tm_shift v)] = B[TmSucc (TmVar 0)] = (S m) * 5 + 3 = (5 + m * 5) + 3 = 5 + (m * 5 + 3) *)
    assert (Hf_in : has_type (sU :: G1) (tm_subst0 (TmIn FN1 (TmVar 0)) tal2bin_bound_body) TyN1).
    { unfold tal2bin_bound_body, tm_subst0; cbn [tm_subst scons]; repeat rewrite tm_subst_nat_tally.
      assert (Hcs : wf_ctx (sU :: G1) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc1]).
      apply T_Add; [apply T_Mul; [apply T_In; [reflexivity | apply T_Var; [exact Hcs | reflexivity]] | apply has_type_nat_tally; exact Hcs] | apply has_type_nat_tally; exact Hcs]. }
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_in Hv_eq) as Hrhs1.
    unfold tal2bin_bound_body, tm_subst0 in Hrhs1, H5_Bm |- *;
      cbn [tm_subst scons] in Hrhs1, H5_Bm |- *;
      repeat rewrite tm_subst_nat_tally in Hrhs1; cbn [tm_subst scons] in Hrhs1; repeat rewrite tm_subst_nat_tally in Hrhs1;
      repeat rewrite tm_subst_nat_tally in H5_Bm;
      repeat rewrite tm_subst_nat_tally.
    change (TmIn FN1 (TmInr TyOne TyN1 (TmVar 0))) with (TmSucc (TmVar 0)) in Hrhs1.
    assert (Hms : muIPV_nd G1 D1
      (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (nat_tally 5))
                 (TmAdd (nat_tally 5) (TmMul (TmVar 0) (nat_tally 5)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 (TmVar 0) (nat_tally 5) Hm0 (has_type_nat_tally 5 G1 Hc1))]).
    assert (Hm5_t : has_type G1 (TmMul (TmVar 0) (nat_tally 5)) TyN1)
      by (apply T_Mul; [exact Hm0 | apply has_type_nat_tally; exact Hc1]).
    assert (H3_t : has_type G1 (nat_tally 3) TyN1) by (apply has_type_nat_tally; exact Hc1).
    (* (5 + m*5) + 3 = S^5 (m*5) + 3 = S^5 (m*5 + 3) = 5 + (m*5 + 3) *)
    assert (Hassoc5 : muIPV_nd G1 D1
      (FmEq TyN1 (TmAdd (TmAdd (nat_tally 5) (TmMul (TmVar 0) (nat_tally 5))) (nat_tally 3))
                 (TmAdd (nat_tally 5) (TmAdd (TmMul (TmVar 0) (nat_tally 5)) (nat_tally 3))))).
    { pose proof (add_nat_tally_l_nd 5 G1 D1 (TmMul (TmVar 0) (nat_tally 5)) HD1 Hm5_t) as Ha_l.
      pose proof (add_nat_tally_l_nd 5 G1 D1 (TmAdd (TmMul (TmVar 0) (nat_tally 5)) (nat_tally 3)) HD1 (T_Add _ _ _ Hm5_t H3_t)) as Ha_r.
      eapply ipv_eq_trans;
        [ apply ipv_add_cong_nd; [exact Ha_l | apply ND_EqI; [exact HD1 | exact H3_t]] |].
      assert (Hs5_out : forall k, muIPV_nd G1 D1
        (FmEq TyN1 (TmAdd (Nat.iter k TmSucc (TmMul (TmVar 0) (nat_tally 5))) (nat_tally 3))
                   (Nat.iter k TmSucc (TmAdd (TmMul (TmVar 0) (nat_tally 5)) (nat_tally 3))))).
      { induction k as [|k IHk]; [simpl; apply ND_EqI; [exact HD1 | apply T_Add; [exact Hm5_t | exact H3_t]] |].
        change (Nat.iter (S k) TmSucc (TmMul (TmVar 0) (nat_tally 5))) with (TmSucc (Nat.iter k TmSucc (TmMul (TmVar 0) (nat_tally 5)))).
        change (Nat.iter (S k) TmSucc (TmAdd (TmMul (TmVar 0) (nat_tally 5)) (nat_tally 3)))
          with (TmSucc (Nat.iter k TmSucc (TmAdd (TmMul (TmVar 0) (nat_tally 5)) (nat_tally 3)))).
        eapply ipv_eq_trans;
          [ apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ (has_type_iter_Succ k _ _ Hm5_t) H3_t)] |].
        assert (Hfs : has_type (TyN1 :: G1) (TmSucc (TmVar 0)) TyN1)
          by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
        pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hfs IHk) as Hc; unfold tm_subst0 in Hc; simpl in Hc; exact Hc. }
      eapply ipv_eq_trans; [exact (Hs5_out 5) | apply ipv_eq_sym; exact Ha_r]. }
    assert (Hrhs_eq : muIPV_nd G1 D1
      (FmEq TyN1 (TmAdd (TmMul (TmIn FN1 (tm_shift v)) (nat_tally 5)) (nat_tally 3))
                 (TmAdd (nat_tally 5) (TmAdd (TmMul (TmVar 0) (nat_tally 5)) (nat_tally 3))))).
    { eapply ipv_eq_trans; [exact Hrhs1 |].
      eapply ipv_eq_trans;
        [ apply ipv_add_cong_nd; [exact Hms | apply ND_EqI; [exact HD1 | exact H3_t]]
        | exact Hassoc5 ]. }
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact HnL |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hrhs_eq | exact H5_Bm].
Qed.

Lemma tal2bin_zero_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyW2 (TmTal2Bin TmZeroN1) (TmNil TyTwo)).
Proof.
  intros G Delta Hctx HDel.
  set (v0 := TmInl TyOne TyN1 TmUnit).
  assert (Hv0 : has_type G v0 (unfold_mu FN1))
    by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  pose proof (iter_monotone_beta_nd FN1 TyW2 tal2bin_step tal2bin_bound_body
                eq_refl eq_refl (has_type_tal2bin_step [] eq_refl) has_type_tal2bin_bound_body
                tal2bin_bound_mono_nd tal2bin_step_bound_nd
                G Delta v0 HDel Hv0) as Hit.
  change (TmIn FN1 v0) with TmZeroN1 in Hit.
  fold (TmTal2Bin TmZeroN1) in Hit.
  set (g := TmTal2Bin (TmVar 0)).
  assert (Hg : has_type (TyN1 :: G) g TyW2)
    by (apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  assert (Hbr : has_type_branches G [TyN1] [TyW2] [g]) by (apply TB_Cons; [exact Hg | apply TB_Nil]).
  assert (Hd5L : muIPV_nd G Delta
    (FmEq (TySum TyOne TyW2) (TmMap FN1 v0 [g]) (TmInl TyOne TyW2 (TmMap TyOne TmUnit [g]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1] [TyW2] [g] TmUnit Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr (T_Unit G Hctx))]).
  assert (Hd5O : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [g]) TmUnit))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_One Intuitionistic G [TyN1] [TyW2] [g] Hctx eq_refl eq_refl eq_refl Hbr)]).
  assert (Hf_inl : has_type (TyOne :: G) (TmInl TyOne TyW2 (TmVar 0)) (TySum TyOne TyW2))
    by (apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_inl Hd5O) as Hci; unfold tm_subst0 in Hci; simpl in Hci.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ (has_type_tal2bin_step G Hctx) (ipv_eq_trans _ _ _ _ _ _ Hd5L Hci)) as Hcs.
  eapply ipv_eq_trans; [exact Hit | eapply ipv_eq_trans; [exact Hcs |]].
  unfold tal2bin_step, tm_subst0; cbn [tm_subst scons]; rewrite ?tm_subst_Nil, tm_subst_DyadicSucc; cbn [tm_subst scons].
  pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyW2 TyW2 TmUnit (TmNil TyTwo) (TmDyadicSucc (TmVar 0))
                eq_refl (T_Unit G Hctx)
                (has_type_Nil (TyOne :: G) TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx))
                (has_type_DyadicSucc (TyW2 :: G) (TmVar 0) (T_Var (TyW2 :: G) 0 TyW2 (wf_ctx_cons TyW2 G eq_refl Hctx) eq_refl))) as Hax.
  unfold tm_subst0 in Hax; rewrite ?tm_subst_Nil in Hax; apply ND_Ax; [exact HDel | exact Hax].
Qed.

Lemma tal2bin_succ_nd : forall G Delta m,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmEq TyW2 (TmTal2Bin (TmSucc m)) (TmDyadicSucc (TmTal2Bin m))).
Proof.
  intros G Delta m HDel Hm; pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  set (v0 := TmInr TyOne TyN1 m).
  assert (Hv0 : has_type G v0 (unfold_mu FN1)) by (apply T_Inr; [reflexivity | exact Hm]).
  pose proof (iter_monotone_beta_nd FN1 TyW2 tal2bin_step tal2bin_bound_body
                eq_refl eq_refl (has_type_tal2bin_step [] eq_refl) has_type_tal2bin_bound_body
                tal2bin_bound_mono_nd tal2bin_step_bound_nd
                G Delta v0 HDel Hv0) as Hit.
  change (TmIn FN1 v0) with (TmSucc m) in Hit.
  fold (TmTal2Bin (TmSucc m)) in Hit.
  set (g := TmTal2Bin (TmVar 0)).
  assert (Hg : has_type (TyN1 :: G) g TyW2)
    by (apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  assert (Hbr : has_type_branches G [TyN1] [TyW2] [g]) by (apply TB_Cons; [exact Hg | apply TB_Nil]).
  assert (Hd5R : muIPV_nd G Delta
    (FmEq (TySum TyOne TyW2) (TmMap FN1 v0 [g]) (TmInr TyOne TyW2 (TmMap (TyVar 0) m [g]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumR Intuitionistic G TyOne (TyVar 0) [TyN1] [TyW2] [g] m Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr Hm)]).
  assert (Hd5V : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) m [g]) (TmTal2Bin m))).
  { pose proof (Ax_D5_Var Intuitionistic G [TyN1] [TyW2] [g] 0 TyN1 TyW2 g m
                  Hctx eq_refl eq_refl eq_refl Hbr eq_refl eq_refl eq_refl Hm) as Hax.
    unfold g in Hax; unfold tm_subst0 in Hax; rewrite tm_subst_Tal2Bin in Hax; cbn [tm_subst scons] in Hax;
      apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hf_inr : has_type (TyW2 :: G) (TmInr TyOne TyW2 (TmVar 0)) (TySum TyOne TyW2))
    by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_inr Hd5V) as Hci; unfold tm_subst0 in Hci; simpl in Hci.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ (has_type_tal2bin_step G Hctx) (ipv_eq_trans _ _ _ _ _ _ Hd5R Hci)) as Hcs.
  eapply ipv_eq_trans; [exact Hit | eapply ipv_eq_trans; [exact Hcs |]].
  unfold tal2bin_step, tm_subst0; cbn [tm_subst scons]; rewrite ?tm_subst_Nil, tm_subst_DyadicSucc; cbn [tm_subst scons].
  pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyW2 TyW2 (TmTal2Bin m) (TmNil TyTwo) (TmDyadicSucc (TmVar 0))
                eq_refl (has_type_Tal2Bin G m Hm)
                (has_type_Nil (TyOne :: G) TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx))
                (has_type_DyadicSucc (TyW2 :: G) (TmVar 0) (T_Var (TyW2 :: G) 0 TyW2 (wf_ctx_cons TyW2 G eq_refl Hctx) eq_refl))) as Hax.
  unfold tm_subst0 in Hax; rewrite tm_subst_DyadicSucc in Hax; cbn [tm_subst scons] in Hax;
    apply ND_Ax; [exact HDel | exact Hax].
Qed.

Local Opaque TmTal2Bin.

Lemma dyadic_le_of_eq_nd : forall G Delta u v,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 u v) ->
  muIPV_nd G Delta (FmDyadicLe u v).
Proof.
  intros G Delta u v HDel Hu Hv Heq.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hfd : has_type (TyW2 :: G) (TmDyadicLe (TmVar 0) (tm_shift v)) TyTwo)
    by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | apply has_type_weaken; [reflexivity | exact Hv]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfd Heq) as Hc;
    unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
  exact (ipv_eq_trans _ _ _ _ _ _ Hc (dyadic_le_refl_eq_nd G Delta v HDel Hv)).
Qed.

Lemma tal2bin_mono_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 m n) ->
  muIPV_nd G Delta (FmDyadicLe (TmTal2Bin m) (TmTal2Bin n)).
Proof.
  intros G Delta m n HDel Hm Hn Hsub.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (phi := FmImp (FmSub TyN1 TyN1 (tm_shift m) (TmVar 0))
                    (FmDyadicLe (TmTal2Bin (tm_shift m)) (TmTal2Bin (TmVar 0)))).
  assert (Hwphi : wf_fm (TyN1 :: G) phi).
  { unfold phi; apply WF_Imp;
      [ apply WF_Sub; [apply has_type_weaken; [reflexivity | exact Hm] | apply T_Var; [exact Hc1 | reflexivity]]
      | apply wf_fm_DyadicLe; [apply has_type_Tal2Bin, has_type_weaken; [reflexivity | exact Hm] | apply has_type_Tal2Bin, T_Var; [exact Hc1 | reflexivity]] ]. }
  assert (HD0phi : is_Delta0 phi) by (unfold phi, FmDyadicLe; apply D0_Imp; [apply D0_Sub | apply D0_Eq]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 n phi)).
  { apply (ipv_n1_ind_nd G Delta n phi HDel Hn Hwphi HD0phi).
    - (* Base n = 0 *)
      unfold phi, FmDyadicLe, fm_subst0; cbn [fm_subst tm_subst scons];
        rewrite !tm_subst_DyadicLe, !tm_subst_Tal2Bin, !tm_subst_scons_shift, ?tm_subst_True; cbn [tm_subst scons].
      apply ND_ImpI; [apply WF_Sub; [exact Hm | apply has_type_ZeroN1; exact Hctx] |].
      set (D1 := FmSub TyN1 TyN1 m TmZeroN1 :: Delta).
      assert (HD1 : Forall (wf_fm G) D1)
        by (constructor; [apply WF_Sub; [exact Hm | apply has_type_ZeroN1; exact Hctx] | exact HDel]).
      pose proof (nd_iff_l _ _ _ _ _ _ (sub_zero_n1_nd G D1 m HD1 Hm)
                    (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hm0.
      assert (Hft : has_type (TyN1 :: G) (TmTal2Bin (TmVar 0)) TyW2)
        by (apply has_type_Tal2Bin, T_Var; [exact Hc1 | reflexivity]).
      pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hft Hm0) as Hteq;
        unfold tm_subst0 in Hteq; rewrite !tm_subst_Tal2Bin in Hteq; cbn [tm_subst scons] in Hteq.
      exact (dyadic_le_of_eq_nd G D1 _ _ HD1 (has_type_Tal2Bin _ _ Hm) (has_type_Tal2Bin _ _ (has_type_ZeroN1 G Hctx)) Hteq).
    - (* Step n = S n' *)
      set (G1 := TyN1 :: G).
      set (m1 := tm_shift m).
      assert (Hm1 : has_type G1 m1 TyN1) by (apply has_type_weaken; [reflexivity | exact Hm]).
      assert (Hn' : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
      set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      unfold phi, FmDyadicLe; cbn [fm_subst tm_subst scons];
        rewrite !tm_subst_DyadicLe, !tm_subst_Tal2Bin, ?tm_subst_True; cbn [tm_subst scons].
      replace (tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) (tm_shift m)) with m1
        by (symmetry; unfold m1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
      apply ND_ImpI; [apply WF_Sub; [exact Hm1 | apply has_type_Succ; exact Hn'] |].
      set (D2 := FmSub TyN1 TyN1 m1 (TmSucc (TmVar 0)) :: D1).
      assert (HD2 : Forall (wf_fm G1) D2)
        by (constructor; [apply WF_Sub; [exact Hm1 | apply has_type_Succ; exact Hn'] | exact HD1]).
      pose proof (nd_iff_l _ _ _ _ _ _ (sub_succ_n1_nd G1 D2 m1 (TmVar 0) HD2 Hm1 Hn')
                    (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as Hor.
      eapply ND_OrE; [exact Hor | |].
      + set (D3 := FmEq TyN1 m1 (TmSucc (TmVar 0)) :: D2).
        assert (HD3 : Forall (wf_fm G1) D3)
          by (constructor; [apply WF_Eq; [exact Hm1 | apply has_type_Succ; exact Hn'] | exact HD2]).
        assert (Hft : has_type (TyN1 :: G1) (TmTal2Bin (TmVar 0)) TyW2)
          by (apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
        pose proof (ipv_eq_cong G1 D3 _ _ _ _ _ Hft (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl))) as Hteq;
          unfold tm_subst0 in Hteq; rewrite !tm_subst_Tal2Bin in Hteq; cbn [tm_subst scons] in Hteq.
        exact (dyadic_le_of_eq_nd G1 D3 _ _ HD3 (has_type_Tal2Bin _ _ Hm1) (has_type_Tal2Bin _ _ (has_type_Succ _ _ Hn')) Hteq).
      + set (D3 := FmSub TyN1 TyN1 m1 (TmVar 0) :: D2).
        assert (HD3 : Forall (wf_fm G1) D3)
          by (constructor; [apply WF_Sub; [exact Hm1 | exact Hn'] | exact HD2]).
        assert (HIH : muIPV_nd G1 D3 phi)
          by (apply ND_Hyp; [exact Hc1 | exact HD3 | right; right; left; reflexivity]).
        pose proof (ND_ImpE _ _ _ _ _ _ HIH (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl))) as Hle_n'.
        pose proof (tal2bin_succ_nd G1 D3 (TmVar 0) HD3 Hn') as Hsucc_eq.
        pose proof (dyadic_le_self_succ_nd G1 D3 (TmTal2Bin (TmVar 0)) HD3 (has_type_Tal2Bin _ _ Hn')) as Hn'_sn'.
        assert (Hfd : has_type (TyW2 :: G1) (TmDyadicLe (TmTal2Bin (tm_shift m1)) (TmVar 0)) TyTwo)
          by (apply has_type_DyadicLe; [apply has_type_Tal2Bin, has_type_weaken; [reflexivity | exact Hm1] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]]).
        pose proof (ipv_eq_cong G1 D3 _ _ _ _ _ Hfd (ipv_eq_sym _ _ _ _ _ Hsucc_eq)) as Hc_s;
          unfold tm_subst0 in Hc_s; rewrite !tm_subst_DyadicLe, !tm_subst_Tal2Bin, !tm_subst_scons_shift in Hc_s; cbn [tm_subst scons] in Hc_s.
        eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc_s |].
        exact (dyadic_le_trans_nd G1 D3 (TmTal2Bin m1) (TmTal2Bin (TmVar 0)) (TmDyadicSucc (TmTal2Bin (TmVar 0)))
                 HD3 (has_type_Tal2Bin _ _ Hm1) (has_type_Tal2Bin _ _ Hn') (has_type_DyadicSucc _ _ (has_type_Tal2Bin _ _ Hn'))
                 Hle_n' Hn'_sn'). }
  unfold phi, FmDyadicLe, fm_subst0 in Hprv; cbn [fm_subst tm_subst scons] in Hprv;
    rewrite !tm_subst_DyadicLe, !tm_subst_Tal2Bin, !tm_subst_scons_shift, ?tm_subst_True in Hprv; cbn [tm_subst scons] in Hprv.
  exact (ND_ImpE _ _ _ _ _ _ Hprv Hsub).
Qed.

Lemma tal2bin_strict_mono_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc m) n) ->
  muIPV_nd G Delta (FmDyadicLt (TmTal2Bin m) (TmTal2Bin n)).
Proof.
  intros G Delta m n HDel Hm Hn Hsm.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  pose proof (tal2bin_mono_nd G Delta (TmSucc m) n HDel (has_type_Succ _ _ Hm) Hn Hsm) as Hle.
  pose proof (tal2bin_succ_nd G Delta m HDel Hm) as Hseq.
  assert (Hfd : has_type (TyW2 :: G) (TmDyadicLe (TmVar 0) (TmTal2Bin (tm_shift n))) TyTwo)
    by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | apply has_type_Tal2Bin, has_type_weaken; [reflexivity | exact Hn]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfd Hseq) as Hc;
    unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicLe, !tm_subst_Tal2Bin, !tm_subst_scons_shift in Hc; cbn [tm_subst scons] in Hc.
  assert (Hsucc_le : muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe (TmDyadicSucc (TmTal2Bin m)) (TmTal2Bin n)) TmTrue))
    by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | exact Hle]).
  exact (nd_iff_l _ _ _ _ _ _ (dyadic_succ_le_iff_lt_nd G Delta (TmTal2Bin m) (TmTal2Bin n) HDel (has_type_Tal2Bin _ _ Hm) (has_type_Tal2Bin _ _ Hn)) Hsucc_le).
Qed.

Lemma tal2bin_mono_iff_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta
    (FmIff (FmSub TyN1 TyN1 m n) (FmDyadicLe (TmTal2Bin m) (TmTal2Bin n))).
Proof.
  intros G Delta m n HDel Hm Hn.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  apply ND_AndI.
  - apply ND_ImpI; [apply WF_Sub; [exact Hm | exact Hn] |].
    apply tal2bin_mono_nd;
      [ constructor; [apply WF_Sub; [exact Hm | exact Hn] | exact HDel]
      | exact Hm | exact Hn
      | apply ND_Hyp; [exact Hctx | constructor; [apply WF_Sub; [exact Hm | exact Hn] | exact HDel] | left; reflexivity] ].
  - set (Hw := wf_fm_DyadicLe G (TmTal2Bin m) (TmTal2Bin n) (has_type_Tal2Bin _ _ Hm) (has_type_Tal2Bin _ _ Hn)).
    apply ND_ImpI; [exact Hw |].
    set (D1 := FmDyadicLe (TmTal2Bin m) (TmTal2Bin n) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact Hw | exact HDel]).
    eapply ND_OrE; [exact (n1_trichotomy_nd G D1 m n HD1 Hm Hn) | |].
    + apply ND_Hyp; [exact Hctx | constructor; [apply WF_Sub; [exact Hm | exact Hn] | exact HD1] | left; reflexivity].
    + set (D2 := FmSub TyN1 TyN1 (TmSucc n) m :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Sub; [apply has_type_Succ; exact Hn | exact Hm] | exact HD1]).
      apply ND_BotE; [apply WF_Sub; [exact Hm | exact Hn] |].
      pose proof (tal2bin_strict_mono_nd G D2 n m HD2 Hn Hm (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Hlt.
      assert (Hmn : muIPV_nd G D2 (FmDyadicLe (TmTal2Bin m) (TmTal2Bin n)))
        by (apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity]).
      pose proof (dyadic_le_antisym_nd G D2 (TmTal2Bin n) (TmTal2Bin m) HD2
                    (has_type_Tal2Bin _ _ Hn) (has_type_Tal2Bin _ _ Hm)
                    (ND_AndE1 _ _ _ _ _ _ Hlt) Hmn) as Heq.
      exact (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hlt) Heq).
Qed.

Lemma tal2bin_inj_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyW2 (TmTal2Bin m) (TmTal2Bin n)) ->
  muIPV_nd G Delta (FmEq TyN1 m n).
Proof.
  intros G Delta m n HDel Hm Hn Heq.
  pose proof (dyadic_le_of_eq_nd G Delta _ _ HDel (has_type_Tal2Bin _ _ Hm) (has_type_Tal2Bin _ _ Hn) Heq) as H1.
  pose proof (dyadic_le_of_eq_nd G Delta _ _ HDel (has_type_Tal2Bin _ _ Hn) (has_type_Tal2Bin _ _ Hm) (ipv_eq_sym _ _ _ _ _ Heq)) as H2.
  pose proof (nd_iff_r _ _ _ _ _ _ (tal2bin_mono_iff_nd G Delta m n HDel Hm Hn) H1) as Hmn.
  pose proof (nd_iff_r _ _ _ _ _ _ (tal2bin_mono_iff_nd G Delta n m HDel Hn Hm) H2) as Hnm.
  exact (n1_sub_antisym_nd G Delta m n HDel Hm Hn Hmn Hnm).
Qed.

(* ========================================================================= *)
(** ** [\mathsf{TmCountLt}] (Saturating Dyadic-to-Tally Inverse on [[0, n]]) *)
(* ========================================================================= *)

Definition count_lt_step (u : tm) : tm :=
  TmCase (TmVar 0)
    TmZeroN1
    (TmIfB (TmDyadicLe (TmDyadicSucc (TmTal2Bin (TmVar 0))) (tm_shift (tm_shift u)))
           (TmSucc (TmVar 0))
           (TmVar 0)).

Definition TmCountLtB (b u k : tm) : tm :=
  TmIter FN1 TyN1 k (count_lt_step u) b.

Definition TmCountLt (n u : tm) : tm :=
  TmCountLtB n u n.

Lemma has_type_count_lt_step : forall G u,
  has_type G u TyW2 ->
  has_type (TySum TyOne TyN1 :: G) (count_lt_step u) TyN1.
Proof.
  intros G u Hu; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hc1 : wf_ctx (TySum TyOne TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hc2 : wf_ctx (TyN1 :: TySum TyOne TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc1]).
  assert (Hr : has_type (TyN1 :: TySum TyOne TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc2 | reflexivity]).
  unfold count_lt_step; apply T_Case with (sigma := TyOne) (tau := TyN1).
  - apply T_Var; [exact Hc1 | reflexivity].
  - apply has_type_ZeroN1; apply wf_ctx_cons; [reflexivity | exact Hc1].
  - apply has_type_IfB;
      [ apply has_type_DyadicLe;
          [ apply has_type_DyadicSucc, has_type_Tal2Bin; exact Hr
          | apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hu]] ]
      | apply has_type_Succ; exact Hr
      | exact Hr ].
Qed.

Lemma has_type_CountLtB : forall G b u k,
  has_type G b TyN1 ->
  has_type G u TyW2 ->
  has_type G k TyN1 ->
  has_type G (TmCountLtB b u k) TyN1.
Proof.
  intros G b u k Hb Hu Hk.
  unfold TmCountLtB; apply T_Iter with (tau := TyN1);
    [ reflexivity | exact Hk
    | change (ty_subst0 TyN1 FN1) with (TySum TyOne TyN1); apply has_type_count_lt_step; exact Hu
    | exact Hb ].
Qed.

Lemma has_type_CountLt : forall G n u,
  has_type G n TyN1 ->
  has_type G u TyW2 ->
  has_type G (TmCountLt n u) TyN1.
Proof.
  intros G n u Hn Hu; apply has_type_CountLtB; [exact Hn | exact Hu | exact Hn].
Qed.

Lemma tm_ren_count_lt_step : forall xi u,
  tm_ren (up_ren xi) (count_lt_step u) = count_lt_step (tm_ren xi u).
Proof.
  intros xi u; unfold count_lt_step; cbn [tm_ren];
    rewrite ?tm_ren_ZeroN1, tm_ren_IfB, tm_ren_DyadicLe, tm_ren_DyadicSucc, tm_ren_Tal2Bin; cbn [tm_ren].
  repeat f_equal; unfold tm_shift; rewrite !tm_ren_comp; reflexivity.
Qed.

Lemma tm_subst_count_lt_step : forall sig u,
  tm_subst (up_tm sig) (count_lt_step u) = count_lt_step (tm_subst sig u).
Proof.
  intros sig u; unfold count_lt_step; cbn [tm_subst];
    rewrite ?tm_subst_ZeroN1, tm_subst_IfB, tm_subst_DyadicLe, tm_subst_DyadicSucc, tm_subst_Tal2Bin; cbn [tm_subst].
  repeat f_equal; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_subst, ?tm_ren_comp;
    apply tm_subst_ext; intro i; unfold up_tm, tm_shift; cbn [scons]; rewrite ?tm_ren_comp; reflexivity.
Qed.

Lemma tm_ren_CountLtB : forall xi b u k,
  tm_ren xi (TmCountLtB b u k) = TmCountLtB (tm_ren xi b) (tm_ren xi u) (tm_ren xi k).
Proof.
  intros xi b u k; unfold TmCountLtB; cbn [tm_ren]; rewrite tm_ren_count_lt_step; reflexivity.
Qed.

Lemma tm_subst_CountLtB : forall sig b u k,
  tm_subst sig (TmCountLtB b u k) = TmCountLtB (tm_subst sig b) (tm_subst sig u) (tm_subst sig k).
Proof.
  intros sig b u k; unfold TmCountLtB; cbn [tm_subst]; rewrite tm_subst_count_lt_step; reflexivity.
Qed.

Lemma tm_ren_CountLt : forall xi n u,
  tm_ren xi (TmCountLt n u) = TmCountLt (tm_ren xi n) (tm_ren xi u).
Proof. intros; unfold TmCountLt; rewrite tm_ren_CountLtB; reflexivity. Qed.

Lemma tm_subst_CountLt : forall sig n u,
  tm_subst sig (TmCountLt n u) = TmCountLt (tm_subst sig n) (tm_subst sig u).
Proof. intros; unfold TmCountLt; rewrite tm_subst_CountLtB; reflexivity. Qed.

Lemma count_lt_zero_nd : forall G Delta b u,
  Forall (wf_fm G) Delta ->
  has_type G b TyN1 ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (TmCountLtB b u TmZeroN1) TmZeroN1).
Proof.
  intros G Delta b u HDel Hb Hu; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  set (v0 := TmInl TyOne TyN1 TmUnit).
  assert (Hv0 : has_type G v0 (unfold_mu FN1)) by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  set (g := TmCountLtB (tm_shift b) (tm_shift u) (TmVar 0)).
  assert (Hg : has_type (TyN1 :: G) g TyN1)
    by (apply has_type_CountLtB;
          [ apply has_type_weaken; [reflexivity | exact Hb]
          | apply has_type_weaken; [reflexivity | exact Hu]
          | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ]).
  assert (Hbr : has_type_branches G [TyN1] [TyN1] [g]) by (apply TB_Cons; [exact Hg | apply TB_Nil]).
  assert (Hd5L : muIPV_nd G Delta
    (FmEq (TySum TyOne TyN1) (TmMap FN1 v0 [g]) (TmInl TyOne TyN1 (TmMap TyOne TmUnit [g]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1] [TyN1] [g] TmUnit Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr (T_Unit G Hctx))]).
  assert (Hd5O : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [g]) TmUnit))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_One Intuitionistic G [TyN1] [TyN1] [g] Hctx eq_refl eq_refl eq_refl Hbr)]).
  assert (Hf_inl : has_type (TyOne :: G) (TmInl TyOne TyN1 (TmVar 0)) (TySum TyOne TyN1))
    by (apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_inl Hd5O) as Hci; unfold tm_subst0 in Hci; simpl in Hci.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ (has_type_count_lt_step G u Hu) (ipv_eq_trans _ _ _ _ _ _ Hd5L Hci)) as Hcs.
  assert (HbL : muIPV_nd G Delta (FmEq TyN1 (tm_subst0 (TmInl TyOne TyN1 TmUnit) (count_lt_step u)) TmZeroN1)).
  { unfold count_lt_step, tm_subst0; cbn [tm_subst scons];
      rewrite ?tm_subst_ZeroN1, tm_subst_IfB, tm_subst_DyadicLe, tm_subst_DyadicSucc, tm_subst_Tal2Bin;
      cbn [tm_subst scons].
    assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hr : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
    replace (tm_subst (up_tm (scons (TmInl TyOne TyN1 TmUnit) TmVar)) (tm_shift (tm_shift u)))
      with (tm_shift u)
      by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyN1 TyN1 TmUnit TmZeroN1
                  (TmIfB (TmDyadicLe (TmDyadicSucc (TmTal2Bin (TmVar 0))) (tm_shift u)) (TmSucc (TmVar 0)) (TmVar 0))
                  eq_refl (T_Unit G Hctx)
                  (has_type_ZeroN1 (TyOne :: G) (wf_ctx_cons TyOne G eq_refl Hctx))
                  (has_type_IfB (TyN1 :: G) TyN1 _ _ _
                     (has_type_DyadicLe _ _ _ (has_type_DyadicSucc _ _ (has_type_Tal2Bin _ _ Hr)) (has_type_weaken G TyN1 u TyW2 eq_refl Hu))
                     (has_type_Succ _ _ Hr) Hr)) as Hax.
    unfold tm_subst0 in Hax; rewrite ?tm_subst_ZeroN1 in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyN1 (iter_step_cand FN1 TyN1 v0 (count_lt_step u) b) TmZeroN1)).
  { unfold iter_step_cand; fold (TmCountLtB (tm_shift b) (tm_shift u) (TmVar 0));
      replace (TmCountLtB (tm_shift b) (tm_shift u) (TmVar 0)) with g by reflexivity.
    replace (tm_ren (up_ren S) (count_lt_step u)) with (count_lt_step (tm_shift u))
      by (symmetry; apply tm_ren_count_lt_step).
    unfold iter_step_cand; eapply ipv_eq_trans; [exact Hcs | exact HbL]. }
  assert (HI1 : muIPV_nd G Delta
    (FmImp (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyN1 v0 (count_lt_step u) b)) (TmNorm b))
           (FmEq TyN1 (TmCountLtB b u TmZeroN1) (iter_step_cand FN1 TyN1 v0 (count_lt_step u) b))))
    by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G FN1 TyN1 TyN1 v0 (count_lt_step u) b eq_refl eq_refl Hv0 (has_type_count_lt_step G u Hu) Hb)]).
  assert (Hfn : has_type (TyN1 :: G) (TmNorm (TmVar 0)) TyN1)
    by (apply (T_Norm _ _ TyN1), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfn Hcand_eq) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
  assert (Hcand_le : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyN1 v0 (count_lt_step u) b)) (TmNorm b))).
  { eapply ipv_sub_eq_l;
      [ apply ipv_eq_sym; exact Hnc
      | eapply ipv_norm_mono; exact (ipv_zero_le_nd G Delta b HDel Hb) ]. }
  exact (ipv_eq_trans _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ HI1 Hcand_le) Hcand_eq).
Qed.

Lemma count_lt_succ_nd : forall G Delta b u m,
  Forall (wf_fm G) Delta ->
  has_type G b TyN1 ->
  has_type G u TyW2 ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmCountLtB b u m) m) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc m) b) ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmCountLtB b u (TmSucc m))
      (TmIfB (TmDyadicLe (TmDyadicSucc (TmTal2Bin (TmCountLtB b u m))) u)
             (TmSucc (TmCountLtB b u m))
             (TmCountLtB b u m))).
Proof.
  intros G Delta b u m HDel Hb Hu Hm Hr_le Hsm_b.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  set (v0 := TmInr TyOne TyN1 m).
  assert (Hv0 : has_type G v0 (unfold_mu FN1)) by (apply T_Inr; [reflexivity | exact Hm]).
  set (r := TmCountLtB b u m).
  assert (Hr_t : has_type G r TyN1) by (apply has_type_CountLtB; [exact Hb | exact Hu | exact Hm]).
  set (g := TmCountLtB (tm_shift b) (tm_shift u) (TmVar 0)).
  assert (Hg : has_type (TyN1 :: G) g TyN1)
    by (apply has_type_CountLtB;
          [ apply has_type_weaken; [reflexivity | exact Hb]
          | apply has_type_weaken; [reflexivity | exact Hu]
          | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ]).
  assert (Hbr : has_type_branches G [TyN1] [TyN1] [g]) by (apply TB_Cons; [exact Hg | apply TB_Nil]).
  assert (Hd5R : muIPV_nd G Delta
    (FmEq (TySum TyOne TyN1) (TmMap FN1 v0 [g]) (TmInr TyOne TyN1 (TmMap (TyVar 0) m [g]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumR Intuitionistic G TyOne (TyVar 0) [TyN1] [TyN1] [g] m Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr Hm)]).
  assert (Hd5V : muIPV_nd G Delta (FmEq TyN1 (TmMap (TyVar 0) m [g]) r)).
  { pose proof (Ax_D5_Var Intuitionistic G [TyN1] [TyN1] [g] 0 TyN1 TyN1 g m
                  Hctx eq_refl eq_refl eq_refl Hbr eq_refl eq_refl eq_refl Hm) as Hax.
    unfold g in Hax; unfold tm_subst0 in Hax; rewrite tm_subst_CountLtB, !tm_subst_scons_shift in Hax;
      cbn [tm_subst scons] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hf_inr : has_type (TyN1 :: G) (TmInr TyOne TyN1 (TmVar 0)) (TySum TyOne TyN1))
    by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_inr Hd5V) as Hci; unfold tm_subst0 in Hci; simpl in Hci.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ (has_type_count_lt_step G u Hu) (ipv_eq_trans _ _ _ _ _ _ Hd5R Hci)) as Hcs.
  set (rhs := TmIfB (TmDyadicLe (TmDyadicSucc (TmTal2Bin r)) u) (TmSucc r) r).
  assert (HbR : muIPV_nd G Delta (FmEq TyN1 (tm_subst0 (TmInr TyOne TyN1 r) (count_lt_step u)) rhs)).
  { unfold count_lt_step, tm_subst0; cbn [tm_subst scons];
      rewrite ?tm_subst_ZeroN1, tm_subst_IfB, tm_subst_DyadicLe, tm_subst_DyadicSucc, tm_subst_Tal2Bin;
      cbn [tm_subst scons].
    assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hv : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
    replace (tm_subst (up_tm (scons (TmInr TyOne TyN1 r) TmVar)) (tm_shift (tm_shift u)))
      with (tm_shift u)
      by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyN1 TyN1 r TmZeroN1
                  (TmIfB (TmDyadicLe (TmDyadicSucc (TmTal2Bin (TmVar 0))) (tm_shift u)) (TmSucc (TmVar 0)) (TmVar 0))
                  eq_refl Hr_t
                  (has_type_ZeroN1 (TyOne :: G) (wf_ctx_cons TyOne G eq_refl Hctx))
                  (has_type_IfB (TyN1 :: G) TyN1 _ _ _
                     (has_type_DyadicLe _ _ _ (has_type_DyadicSucc _ _ (has_type_Tal2Bin _ _ Hv)) (has_type_weaken G TyN1 u TyW2 eq_refl Hu))
                     (has_type_Succ _ _ Hv) Hv)) as Hax.
    unfold tm_subst0 in Hax;
      rewrite tm_subst_IfB, tm_subst_DyadicLe, tm_subst_DyadicSucc, tm_subst_Tal2Bin, !tm_subst_scons_shift in Hax;
      cbn [tm_subst scons] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyN1 (iter_step_cand FN1 TyN1 v0 (count_lt_step u) b) rhs))
    by (unfold iter_step_cand; rewrite tm_ren_count_lt_step; eapply ipv_eq_trans; [exact Hcs | exact HbR]).
  (* Show rhs \sqsubseteq b by exhausting the boolean condition c := TmDyadicLe (TmDyadicSucc (TmTal2Bin r)) u *)
  set (cond := TmDyadicLe (TmDyadicSucc (TmTal2Bin r)) u).
  assert (Hcond_t : has_type G cond TyTwo)
    by (apply has_type_DyadicLe; [apply has_type_DyadicSucc, has_type_Tal2Bin; exact Hr_t | exact Hu]).
  assert (Hrhs_sub_b : muIPV_nd G Delta (FmSub TyN1 TyN1 rhs b)).
  { eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact Hcond_t] | |].
    - set (D1 := FmEq TyTwo cond TmFalse :: Delta).
      assert (HD1 : Forall (wf_fm G) D1)
        by (constructor; [apply WF_Eq; [exact Hcond_t | apply has_type_False; exact Hctx] | exact HDel]).
      assert (Hwcf : wf_fm G (FmEq TyTwo cond TmFalse))
        by (apply WF_Eq; [exact Hcond_t | apply has_type_False; exact Hctx]).
      pose proof (ipv_ifB_cong_nd G D1 TyN1 cond TmFalse (TmSucc r) (TmSucc r) r r
                    Hcond_t (has_type_False G Hctx) (has_type_Succ _ _ Hr_t) (has_type_Succ _ _ Hr_t) Hr_t Hr_t
                    (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))
                    (ND_EqI _ _ _ _ _ _ HD1 (has_type_Succ _ _ Hr_t))
                    (ND_EqI _ _ _ _ _ _ HD1 Hr_t)) as Hif_c.
      assert (Hrhs_r : muIPV_nd G D1 (FmEq TyN1 rhs r))
        by (eapply ipv_eq_trans; [exact Hif_c | apply ifB_false_nd; [exact HD1 | apply has_type_Succ; exact Hr_t | exact Hr_t]]).
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hrhs_r |].
      eapply ipv_sub_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwcf | exact Hr_le] |].
      eapply ipv_sub_trans; [apply n_sub_succ_n_nd; [exact HD1 | exact Hm] |].
      apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwcf | exact Hsm_b].
    - set (D1 := FmEq TyTwo cond TmTrue :: Delta).
      assert (HD1 : Forall (wf_fm G) D1)
        by (constructor; [apply WF_Eq; [exact Hcond_t | apply has_type_True; exact Hctx] | exact HDel]).
      assert (Hwct : wf_fm G (FmEq TyTwo cond TmTrue))
        by (apply WF_Eq; [exact Hcond_t | apply has_type_True; exact Hctx]).
      pose proof (ipv_ifB_cong_nd G D1 TyN1 cond TmTrue (TmSucc r) (TmSucc r) r r
                    Hcond_t (has_type_True G Hctx) (has_type_Succ _ _ Hr_t) (has_type_Succ _ _ Hr_t) Hr_t Hr_t
                    (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))
                    (ND_EqI _ _ _ _ _ _ HD1 (has_type_Succ _ _ Hr_t))
                    (ND_EqI _ _ _ _ _ _ HD1 Hr_t)) as Hif_c.
      assert (Hrhs_sr : muIPV_nd G D1 (FmEq TyN1 rhs (TmSucc r)))
        by (eapply ipv_eq_trans; [exact Hif_c | apply ifB_true_nd; [exact HD1 | apply has_type_Succ; exact Hr_t | exact Hr_t]]).
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hrhs_sr |].
      eapply ipv_sub_trans;
        [ apply ipv_succ_mono, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwct | exact Hr_le]
        | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwct | exact Hsm_b] ]. }
  assert (HI1 : muIPV_nd G Delta
    (FmImp (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyN1 v0 (count_lt_step u) b)) (TmNorm b))
           (FmEq TyN1 (TmCountLtB b u (TmSucc m)) (iter_step_cand FN1 TyN1 v0 (count_lt_step u) b))))
    by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G FN1 TyN1 TyN1 v0 (count_lt_step u) b eq_refl eq_refl Hv0 (has_type_count_lt_step G u Hu) Hb)]).
  assert (Hfn : has_type (TyN1 :: G) (TmNorm (TmVar 0)) TyN1)
    by (apply (T_Norm _ _ TyN1), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfn Hcand_eq) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
  assert (Hcand_le : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyN1 v0 (count_lt_step u) b)) (TmNorm b)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc | eapply ipv_norm_mono; exact Hrhs_sub_b]).
  exact (ipv_eq_trans _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ HI1 Hcand_le) Hcand_eq).
Qed.

Local Opaque TmCountLtB.

(** Joint [\Delta^\sqsubseteq_0] specification of [\mathsf{TmCountLtB}\;n\;u\;k] for [k \sqsubseteq n]:
    1. [\mathsf{TmCountLtB}\;n\;u\;k \sqsubseteq k]
    2. [\mathsf{TmTal2Bin}(k) \le_{\mathsf{W}_2} u \to \mathsf{TmCountLtB}\;n\;u\;k = k]
    3. [u \le_{\mathsf{W}_2} \mathsf{TmTal2Bin}(k) \to \mathsf{TmTal2Bin}(\mathsf{TmCountLtB}\;n\;u\;k) = u]. *)
Lemma count_lt_B_spec_nd : forall G Delta n u k,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  has_type G u TyW2 ->
  has_type G k TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 k n) ->
  muIPV_nd G Delta
    (FmAnd (FmSub TyN1 TyN1 (TmCountLtB n u k) k)
      (FmAnd (FmImp (FmDyadicLe (TmTal2Bin k) u) (FmEq TyN1 (TmCountLtB n u k) k))
             (FmImp (FmDyadicLe u (TmTal2Bin k)) (FmEq TyW2 (TmTal2Bin (TmCountLtB n u k)) u)))).
Proof.
  intros G Delta n u k HDel Hn Hu Hk Hk_n.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (n1 := tm_shift n); set (u1 := tm_shift u).
  assert (Hn1 : has_type (TyN1 :: G) n1 TyN1) by (apply has_type_weaken; [reflexivity | exact Hn]).
  assert (Hu1 : has_type (TyN1 :: G) u1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hu]).
  assert (Hv0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (rk := TmCountLtB n1 u1 (TmVar 0)).
  assert (Hrk : has_type (TyN1 :: G) rk TyN1) by (apply has_type_CountLtB; [exact Hn1 | exact Hu1 | exact Hv0]).
  set (phi :=
    FmImp (FmSub TyN1 TyN1 (TmVar 0) n1)
      (FmAnd (FmSub TyN1 TyN1 rk (TmVar 0))
        (FmAnd (FmImp (FmDyadicLe (TmTal2Bin (TmVar 0)) u1) (FmEq TyN1 rk (TmVar 0)))
               (FmImp (FmDyadicLe u1 (TmTal2Bin (TmVar 0))) (FmEq TyW2 (TmTal2Bin rk) u1))))).
  assert (Hwphi : wf_fm (TyN1 :: G) phi).
  { unfold phi; apply WF_Imp; [apply WF_Sub; [exact Hv0 | exact Hn1] |].
    apply WF_And; [apply WF_Sub; [exact Hrk | exact Hv0] |].
    apply WF_And;
      [ apply WF_Imp; [apply wf_fm_DyadicLe; [apply has_type_Tal2Bin; exact Hv0 | exact Hu1] | apply WF_Eq; [exact Hrk | exact Hv0]]
      | apply WF_Imp; [apply wf_fm_DyadicLe; [exact Hu1 | apply has_type_Tal2Bin; exact Hv0] | apply WF_Eq; [apply has_type_Tal2Bin; exact Hrk | exact Hu1]] ]. }
  assert (HD0phi : is_Delta0 phi)
    by (unfold phi, FmDyadicLe; repeat (apply D0_Imp || apply D0_And || apply D0_Sub || apply D0_Eq)).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 k phi)).
  { apply (ipv_n1_ind_nd G Delta k phi HDel Hk Hwphi HD0phi).
    - (* Base k = 0 *)
      unfold phi, rk, n1, u1, FmDyadicLe, fm_subst0; cbn [fm_subst tm_subst scons];
        rewrite !tm_subst_DyadicLe, !tm_subst_Tal2Bin, !tm_subst_CountLtB, !tm_subst_scons_shift, ?tm_subst_True;
        cbn [tm_subst scons].
      assert (H0 : has_type G TmZeroN1 TyN1) by (apply has_type_ZeroN1; exact Hctx).
      apply ND_ImpI; [apply WF_Sub; [exact H0 | exact Hn] |].
      set (D1 := FmSub TyN1 TyN1 TmZeroN1 n :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; [exact H0 | exact Hn] | exact HDel]).
      pose proof (count_lt_zero_nd G D1 n u HD1 Hn Hu) as Hc0.
      apply ND_AndI.
      + eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hc0 | apply sub_refl_nd; [reflexivity | exact HD1 | exact H0]].
      + apply ND_AndI.
        * apply ND_ImpI; [apply wf_fm_DyadicLe; [apply has_type_Tal2Bin; exact H0 | exact Hu] |].
          apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
            [apply wf_fm_DyadicLe; [apply has_type_Tal2Bin; exact H0 | exact Hu] | exact Hc0].
        * set (Hwle := wf_fm_DyadicLe G u (TmTal2Bin TmZeroN1) Hu (has_type_Tal2Bin _ _ H0)).
          apply ND_ImpI; [exact Hwle |].
          set (D2 := FmDyadicLe u (TmTal2Bin TmZeroN1) :: D1).
          assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Hwle | exact HD1]).
          pose proof (tal2bin_zero_nd G D2 Hctx HD2) as Ht0.
          assert (Hf_dl : has_type (TyW2 :: G) (TmDyadicLe (tm_shift u) (TmVar 0)) TyTwo)
            by (apply has_type_DyadicLe; [apply has_type_weaken; [reflexivity | exact Hu] | apply T_Var; [exact Hc1 | reflexivity]]).
          pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hf_dl Ht0) as Hdl_nil;
            unfold tm_subst0 in Hdl_nil; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hdl_nil; cbn [tm_subst scons] in Hdl_nil.
          assert (Hu_le_nil : muIPV_nd G D2 (FmDyadicLe u (TmNil TyTwo)))
            by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hdl_nil | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]]).
          pose proof (dyadic_le_nil_l_eq_nd G D2 u HD2 Hu) as Hnil_le_u.
          pose proof (dyadic_le_antisym_nd G D2 u (TmNil TyTwo) HD2 Hu (has_type_Nil G TyTwo eq_refl Hctx) Hu_le_nil Hnil_le_u) as Hu_nil.
          assert (Hft : has_type (TyN1 :: G) (TmTal2Bin (TmVar 0)) TyW2)
            by (apply has_type_Tal2Bin, T_Var; [exact Hc1 | reflexivity]).
          pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hft (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwle Hc0)) as Hct0;
            unfold tm_subst0 in Hct0; rewrite !tm_subst_Tal2Bin in Hct0; cbn [tm_subst scons] in Hct0.
          eapply ipv_eq_trans; [exact Hct0 | eapply ipv_eq_trans; [exact Ht0 | apply ipv_eq_sym; exact Hu_nil]].
    - (* Step k = S m in G1 := TyN1 :: G (m = TmVar 0) *)
      set (G1 := TyN1 :: G).
      set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      set (r_next := TmCountLtB n1 u1 (TmSucc (TmVar 0))).
      assert (Hrn : has_type G1 r_next TyN1)
        by (apply has_type_CountLtB; [exact Hn1 | exact Hu1 | apply has_type_Succ; exact Hv0]).
      replace (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi) with
        (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) n1)
          (FmAnd (FmSub TyN1 TyN1 r_next (TmSucc (TmVar 0)))
            (FmAnd (FmImp (FmDyadicLe (TmTal2Bin (TmSucc (TmVar 0))) u1) (FmEq TyN1 r_next (TmSucc (TmVar 0))))
                   (FmImp (FmDyadicLe u1 (TmTal2Bin (TmSucc (TmVar 0)))) (FmEq TyW2 (TmTal2Bin r_next) u1))))).
      2: { unfold phi, rk, r_next, FmDyadicLe; cbn [fm_subst tm_subst scons];
             rewrite !tm_subst_DyadicLe, !tm_subst_Tal2Bin, !tm_subst_CountLtB, ?tm_subst_True; cbn [tm_subst scons].
           replace (tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) n1) with n1
             by (symmetry; unfold n1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           replace (tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) u1) with u1
             by (symmetry; unfold u1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           reflexivity. }
      apply ND_ImpI; [apply WF_Sub; [apply has_type_Succ; exact Hv0 | exact Hn1] |].
      set (D2 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) n1 :: D1).
      assert (HD2 : Forall (wf_fm G1) D2)
        by (constructor; [apply WF_Sub; [apply has_type_Succ; exact Hv0 | exact Hn1] | exact HD1]).
      assert (Hm_n1 : muIPV_nd G1 D2 (FmSub TyN1 TyN1 (TmVar 0) n1))
        by (eapply ipv_sub_trans; [apply n_sub_succ_n_nd; [exact HD2 | exact Hv0] | apply ND_Hyp; [exact Hc1 | exact HD2 | left; reflexivity]]).
      assert (HIH0 : muIPV_nd G1 D2 phi)
        by (apply ND_Hyp; [exact Hc1 | exact HD2 | right; left; reflexivity]).
      pose proof (ND_ImpE _ _ _ _ _ _ HIH0 Hm_n1) as HIH.
      pose proof (ND_AndE1 _ _ _ _ _ _ HIH) as Hrk_le_m.
      pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ HIH)) as HIH_sat.
      pose proof (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ HIH)) as HIH_rt.
      pose proof (count_lt_succ_nd G1 D2 n1 u1 (TmVar 0) HD2 Hn1 Hu1 Hv0 Hrk_le_m
                    (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as Hbeta.
      set (cond := TmDyadicLe (TmDyadicSucc (TmTal2Bin rk)) u1).
      assert (Hcond_t : has_type G1 cond TyTwo)
        by (apply has_type_DyadicLe; [apply has_type_DyadicSucc, has_type_Tal2Bin; exact Hrk | exact Hu1]).
      (* Split on cond = TmFalse vs cond = TmTrue *)
      eapply ND_OrE; [apply two_exhaust_nd; [exact HD2 | exact Hcond_t] | |].
      + (* cond = TmFalse => r_next = rk, and u1 <=_W2 Tal2Bin(rk) <=_W2 Tal2Bin(m) *)
        set (Hwcf := WF_Eq G1 TyTwo cond TmFalse Hcond_t (has_type_False G1 Hc1)).
        set (D3 := FmEq TyTwo cond TmFalse :: D2).
        assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [exact Hwcf | exact HD2]).
        pose proof (ipv_ifB_cong_nd G1 D3 TyN1 cond TmFalse (TmSucc rk) (TmSucc rk) rk rk
                      Hcond_t (has_type_False G1 Hc1) (has_type_Succ _ _ Hrk) (has_type_Succ _ _ Hrk) Hrk Hrk
                      (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl))
                      (ND_EqI _ _ _ _ _ _ HD3 (has_type_Succ _ _ Hrk))
                      (ND_EqI _ _ _ _ _ _ HD3 Hrk)) as Hif_c.
        assert (Hrn_eq_rk : muIPV_nd G1 D3 (FmEq TyN1 r_next rk))
          by (eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwcf | exact Hbeta] | eapply ipv_eq_trans; [exact Hif_c | apply ifB_false_nd; [exact HD3 | apply has_type_Succ; exact Hrk | exact Hrk]]]).
        (* From cond = TmFalse: ~(succ(Tal2Bin(rk)) <=_W2 u1), hence u1 <=_W2 succ(Tal2Bin(rk)) and u1 <> succ(Tal2Bin(rk)), so u1 <=_W2 Tal2Bin(rk) by dyadic_le_succ_r_iff_nd! *)
        pose proof (dyadic_le_false_imp_rev_nd G1 D3 (TmDyadicSucc (TmTal2Bin rk)) u1 HD3
                      (has_type_DyadicSucc _ _ (has_type_Tal2Bin _ _ Hrk)) Hu1
                      (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl))) as Hu_le_srk.
        assert (Hu_le_rk : muIPV_nd G1 D3 (FmDyadicLe u1 (TmTal2Bin rk))).
        { pose proof (nd_iff_l _ _ _ _ _ _
                        (dyadic_le_succ_r_iff_nd G1 D3 u1 (TmTal2Bin rk) HD3 Hu1 (has_type_Tal2Bin _ _ Hrk))
                        Hu_le_srk) as Hor_u.
          eapply ND_OrE; [exact Hor_u | |].
          - apply ND_Hyp; [exact Hc1 | constructor; [apply wf_fm_DyadicLe; [exact Hu1 | apply has_type_Tal2Bin; exact Hrk] | exact HD3] | left; reflexivity].
          - set (D4 := FmEq TyW2 u1 (TmDyadicSucc (TmTal2Bin rk)) :: D3).
            assert (HD4 : Forall (wf_fm G1) D4)
              by (constructor; [apply WF_Eq; [exact Hu1 | apply has_type_DyadicSucc, has_type_Tal2Bin; exact Hrk] | exact HD3]).
            apply ND_BotE; [apply wf_fm_DyadicLe; [exact Hu1 | apply has_type_Tal2Bin; exact Hrk] |].
            pose proof (dyadic_le_of_eq_nd G1 D4 _ _ HD4
                          (has_type_DyadicSucc _ _ (has_type_Tal2Bin _ _ Hrk)) Hu1
                          (ipv_eq_sym _ _ _ _ _ (ND_Hyp _ _ G1 D4 _ Hc1 HD4 (or_introl eq_refl)))) as Hsrk_u.
            assert (Hc_false : muIPV_nd G1 D4 (FmEq TyTwo cond TmFalse))
              by (apply ND_Hyp; [exact Hc1 | exact HD4 | right; left; reflexivity]).
            exact (ND_ImpE _ _ _ _ _ _ (false_neq_true_nd G1 D4 Hc1 HD4)
                     (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_sym _ _ _ _ _ Hc_false) Hsrk_u)). }
        assert (Hrk_le_m3 : muIPV_nd G1 D3 (FmSub TyN1 TyN1 rk (TmVar 0)))
          by (apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwcf | exact Hrk_le_m]).
        pose proof (tal2bin_mono_nd G1 D3 rk (TmVar 0) HD3 Hrk Hv0 Hrk_le_m3) as Htrk_le_tm.
        pose proof (dyadic_le_trans_nd G1 D3 u1 (TmTal2Bin rk) (TmTal2Bin (TmVar 0))
                      HD3 Hu1 (has_type_Tal2Bin _ _ Hrk) (has_type_Tal2Bin _ _ Hv0) Hu_le_rk Htrk_le_tm) as Hu_le_tm.
        apply ND_AndI.
        * eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hrn_eq_rk |].
          eapply ipv_sub_trans; [exact Hrk_le_m3 | apply n_sub_succ_n_nd; [exact HD3 | exact Hv0]].
        * apply ND_AndI.
          -- (* Tal2Bin(S m) <=_W2 u1 contradicts cond = TmFalse! *)
             set (Hw1 := wf_fm_DyadicLe G1 (TmTal2Bin (TmSucc (TmVar 0))) u1 (has_type_Tal2Bin _ _ (has_type_Succ _ _ Hv0)) Hu1).
             apply ND_ImpI; [exact Hw1 |].
             set (D4 := FmDyadicLe (TmTal2Bin (TmSucc (TmVar 0))) u1 :: D3).
             assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [exact Hw1 | exact HD3]).
             apply ND_BotE; [apply WF_Eq; [exact Hrn | apply has_type_Succ; exact Hv0] |].
             pose proof (tal2bin_mono_nd G1 D4 (TmSucc rk) (TmSucc (TmVar 0)) HD4 (has_type_Succ _ _ Hrk) (has_type_Succ _ _ Hv0)
                           (ipv_succ_mono _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hw1 Hrk_le_m3))) as Hsrk_le_sm.
             pose proof (dyadic_le_trans_nd G1 D4 (TmTal2Bin (TmSucc rk)) (TmTal2Bin (TmSucc (TmVar 0))) u1
                           HD4 (has_type_Tal2Bin _ _ (has_type_Succ _ _ Hrk)) (has_type_Tal2Bin _ _ (has_type_Succ _ _ Hv0)) Hu1
                           Hsrk_le_sm (ND_Hyp _ _ G1 D4 _ Hc1 HD4 (or_introl eq_refl))) as Htsrk_u.
             pose proof (tal2bin_succ_nd G1 D4 rk HD4 Hrk) as Htsrk_eq.
             assert (Hfd : has_type (TyW2 :: G1) (TmDyadicLe (TmVar 0) (tm_shift u1)) TyTwo)
               by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity] | apply has_type_weaken; [reflexivity | exact Hu1]]).
             pose proof (ipv_eq_cong G1 D4 _ _ _ _ _ Hfd Htsrk_eq) as Hcc;
               unfold tm_subst0 in Hcc; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hcc; cbn [tm_subst scons] in Hcc.
             assert (Hc_true : muIPV_nd G1 D4 (FmEq TyTwo cond TmTrue))
               by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hcc | exact Htsrk_u]).
             assert (Hc_false : muIPV_nd G1 D4 (FmEq TyTwo cond TmFalse))
               by (apply ND_Hyp; [exact Hc1 | exact HD4 | right; left; reflexivity]).
             exact (ND_ImpE _ _ _ _ _ _ (false_neq_true_nd G1 D4 Hc1 HD4)
                      (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_sym _ _ _ _ _ Hc_false) Hc_true)).
          -- (* u1 <=_W2 Tal2Bin(S m): we already have Hu_le_tm : u1 <=_W2 Tal2Bin(m), so HIH_rt gives Tal2Bin(rk) = u1! *)
             set (Hw2 := wf_fm_DyadicLe G1 u1 (TmTal2Bin (TmSucc (TmVar 0))) Hu1 (has_type_Tal2Bin _ _ (has_type_Succ _ _ Hv0))).
             apply ND_ImpI; [exact Hw2 |].
             apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hw2 |].
             pose proof (ND_ImpE _ _ _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwcf HIH_rt) Hu_le_tm) as Htrk_u.
             assert (Hft : has_type (TyN1 :: G1) (TmTal2Bin (TmVar 0)) TyW2)
               by (apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
             pose proof (ipv_eq_cong G1 D3 _ _ _ _ _ Hft Hrn_eq_rk) as Htrn_eq;
               unfold tm_subst0 in Htrn_eq; rewrite !tm_subst_Tal2Bin in Htrn_eq; cbn [tm_subst scons] in Htrn_eq.
             exact (ipv_eq_trans _ _ _ _ _ _ Htrn_eq Htrk_u).
      + (* cond = TmTrue => succ(Tal2Bin(rk)) <=_W2 u1, r_next = TmSucc rk *)
        set (Hwct := WF_Eq G1 TyTwo cond TmTrue Hcond_t (has_type_True G1 Hc1)).
        set (D3 := FmEq TyTwo cond TmTrue :: D2).
        assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [exact Hwct | exact HD2]).
        pose proof (ipv_ifB_cong_nd G1 D3 TyN1 cond TmTrue (TmSucc rk) (TmSucc rk) rk rk
                      Hcond_t (has_type_True G1 Hc1) (has_type_Succ _ _ Hrk) (has_type_Succ _ _ Hrk) Hrk Hrk
                      (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl))
                      (ND_EqI _ _ _ _ _ _ HD3 (has_type_Succ _ _ Hrk))
                      (ND_EqI _ _ _ _ _ _ HD3 Hrk)) as Hif_c.
        assert (Hrn_eq_srk : muIPV_nd G1 D3 (FmEq TyN1 r_next (TmSucc rk)))
          by (eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwct | exact Hbeta] | eapply ipv_eq_trans; [exact Hif_c | apply ifB_true_nd; [exact HD3 | apply has_type_Succ; exact Hrk | exact Hrk]]]).
        assert (Hrk_le_m3 : muIPV_nd G1 D3 (FmSub TyN1 TyN1 rk (TmVar 0)))
          by (apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwct | exact Hrk_le_m]).
        (* Crucial observation: u1 <=_W2 Tal2Bin(m) is IMPOSSIBLE when cond = TmTrue, so Tal2Bin(m) <_W2 u1, hence rk = m! *)
        assert (Htm_lt_u : muIPV_nd G1 D3 (FmDyadicLt (TmTal2Bin (TmVar 0)) u1)).
        { assert (Hdl_t : has_type G1 (TmDyadicLe u1 (TmTal2Bin (TmVar 0))) TyTwo)
            by (apply has_type_DyadicLe; [exact Hu1 | apply has_type_Tal2Bin; exact Hv0]).
          eapply ND_OrE; [apply two_exhaust_nd; [exact HD3 | exact Hdl_t] | |].
          - set (D4 := FmEq TyTwo (TmDyadicLe u1 (TmTal2Bin (TmVar 0))) TmFalse :: D3).
            assert (HD4 : Forall (wf_fm G1) D4)
              by (constructor; [apply WF_Eq; [exact Hdl_t | apply has_type_False; exact Hc1] | exact HD3]).
            pose proof (dyadic_le_false_imp_rev_nd G1 D4 u1 (TmTal2Bin (TmVar 0)) HD4 Hu1 (has_type_Tal2Bin _ _ Hv0)
                          (ND_Hyp _ _ G1 D4 _ Hc1 HD4 (or_introl eq_refl))) as Htm_le_u.
            apply ND_AndI; [exact Htm_le_u |].
            apply ND_ImpI; [apply WF_Eq; [apply has_type_Tal2Bin; exact Hv0 | exact Hu1] |].
            set (D5 := FmEq TyW2 (TmTal2Bin (TmVar 0)) u1 :: D4).
            assert (HD5 : Forall (wf_fm G1) D5)
              by (constructor; [apply WF_Eq; [apply has_type_Tal2Bin; exact Hv0 | exact Hu1] | exact HD4]).
            pose proof (dyadic_le_of_eq_nd G1 D5 _ _ HD5 Hu1 (has_type_Tal2Bin _ _ Hv0)
                          (ipv_eq_sym _ _ _ _ _ (ND_Hyp _ _ G1 D5 _ Hc1 HD5 (or_introl eq_refl)))) as Hu_le_tm5.
            assert (Hu_false5 : muIPV_nd G1 D5 (FmEq TyTwo (TmDyadicLe u1 (TmTal2Bin (TmVar 0))) TmFalse))
              by (apply ND_Hyp; [exact Hc1 | exact HD5 | right; left; reflexivity]).
            exact (ND_ImpE _ _ _ _ _ _ (false_neq_true_nd G1 D5 Hc1 HD5)
                     (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_sym _ _ _ _ _ Hu_false5) Hu_le_tm5)).
          - (* If u1 <=_W2 Tal2Bin(m), then HIH_rt gives Tal2Bin(rk) = u1, so succ(u1) <=_W2 u1, contradiction! *)
            set (Hw_utm := WF_Eq G1 TyTwo (TmDyadicLe u1 (TmTal2Bin (TmVar 0))) TmTrue Hdl_t (has_type_True G1 Hc1)).
            set (D4 := FmEq TyTwo (TmDyadicLe u1 (TmTal2Bin (TmVar 0))) TmTrue :: D3).
            assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [exact Hw_utm | exact HD3]).
            apply ND_BotE; [apply wf_fm_DyadicLt; [apply has_type_Tal2Bin; exact Hv0 | exact Hu1] |].
            pose proof (ND_ImpE _ _ _ _ _ _
                          (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hw_utm
                             (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwct HIH_rt))
                          (ND_Hyp _ _ G1 D4 _ Hc1 HD4 (or_introl eq_refl))) as Htrk_eq_u.
            assert (Hfd : has_type (TyW2 :: G1) (TmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift u1)) TyTwo)
              by (apply has_type_DyadicLe; [apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity] | apply has_type_weaken; [reflexivity | exact Hu1]]).
            pose proof (ipv_eq_cong G1 D4 _ _ _ _ _ Hfd Htrk_eq_u) as Hc_su;
              unfold tm_subst0 in Hc_su; rewrite !tm_subst_DyadicLe, !tm_subst_DyadicSucc, !tm_subst_scons_shift in Hc_su; cbn [tm_subst scons] in Hc_su.
            assert (Hsu_le_u : muIPV_nd G1 D4 (FmDyadicLe (TmDyadicSucc u1) u1))
              by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc_su | apply ND_Hyp; [exact Hc1 | exact HD4 | right; left; reflexivity]]).
            pose proof (dyadic_le_self_succ_nd G1 D4 u1 HD4 Hu1) as Hu_le_su.
            pose proof (dyadic_le_antisym_nd G1 D4 u1 (TmDyadicSucc u1) HD4 Hu1 (has_type_DyadicSucc _ _ Hu1) Hu_le_su Hsu_le_u) as Hu_eq_su.
            exact (ND_ImpE _ _ _ _ _ _ (dyadic_neq_self_succ_nd G1 D4 u1 HD4 Hu1) Hu_eq_su). }
        (* From Tal2Bin(m) <_W2 u1: both Tal2Bin(m) <=_W2 u1 (so rk = m!) AND succ(Tal2Bin(m)) <=_W2 u1! *)
        pose proof (ND_ImpE _ _ _ _ _ _
                      (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwct HIH_sat)
                      (ND_AndE1 _ _ _ _ _ _ Htm_lt_u)) as Hrk_eq_m.
        assert (Hfs : has_type (TyN1 :: G1) (TmSucc (TmVar 0)) TyN1)
          by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
        pose proof (ipv_eq_cong G1 D3 _ _ _ _ _ Hfs Hrk_eq_m) as Hsrk_sm; unfold tm_subst0 in Hsrk_sm; simpl in Hsrk_sm.
        assert (Hrn_eq_sm : muIPV_nd G1 D3 (FmEq TyN1 r_next (TmSucc (TmVar 0))))
          by (eapply ipv_eq_trans; [exact Hrn_eq_srk | exact Hsrk_sm]).
        apply ND_AndI.
        * eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hrn_eq_sm | apply sub_refl_nd; [reflexivity | exact HD3 | apply has_type_Succ; exact Hv0]].
        * apply ND_AndI.
          -- apply ND_ImpI; [apply wf_fm_DyadicLe; [apply has_type_Tal2Bin, has_type_Succ; exact Hv0 | exact Hu1] |].
             apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
               [apply wf_fm_DyadicLe; [apply has_type_Tal2Bin, has_type_Succ; exact Hv0 | exact Hu1] | exact Hrn_eq_sm].
          -- set (Hw2 := wf_fm_DyadicLe G1 u1 (TmTal2Bin (TmSucc (TmVar 0))) Hu1 (has_type_Tal2Bin _ _ (has_type_Succ _ _ Hv0))).
             apply ND_ImpI; [exact Hw2 |].
             set (D4 := FmDyadicLe u1 (TmTal2Bin (TmSucc (TmVar 0))) :: D3).
             assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [exact Hw2 | exact HD3]).
             pose proof (nd_iff_r _ _ _ _ _ _
                           (dyadic_succ_le_iff_lt_nd G1 D4 (TmTal2Bin (TmVar 0)) u1 HD4 (has_type_Tal2Bin _ _ Hv0) Hu1)
                           (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hw2 Htm_lt_u)) as Hstm_le_u.
             pose proof (tal2bin_succ_nd G1 D4 (TmVar 0) HD4 Hv0) as Htsm_eq.
             assert (Hfd : has_type (TyW2 :: G1) (TmDyadicLe (TmVar 0) (tm_shift u1)) TyTwo)
               by (apply has_type_DyadicLe; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity] | apply has_type_weaken; [reflexivity | exact Hu1]]).
             pose proof (ipv_eq_cong G1 D4 _ _ _ _ _ Hfd (ipv_eq_sym _ _ _ _ _ Htsm_eq)) as Hc_sm;
               unfold tm_subst0 in Hc_sm; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hc_sm; cbn [tm_subst scons] in Hc_sm.
             assert (Htsm_le_u : muIPV_nd G1 D4 (FmDyadicLe (TmTal2Bin (TmSucc (TmVar 0))) u1))
               by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc_sm | exact Hstm_le_u]).
             pose proof (dyadic_le_antisym_nd G1 D4 (TmTal2Bin (TmSucc (TmVar 0))) u1 HD4
                           (has_type_Tal2Bin _ _ (has_type_Succ _ _ Hv0)) Hu1
                           Htsm_le_u (ND_Hyp _ _ G1 D4 _ Hc1 HD4 (or_introl eq_refl))) as Htsm_eq_u.
             assert (Hft : has_type (TyN1 :: G1) (TmTal2Bin (TmVar 0)) TyW2)
               by (apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
             pose proof (ipv_eq_cong G1 D4 _ _ _ _ _ Hft (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hw2 Hrn_eq_sm)) as Htrn_sm;
               unfold tm_subst0 in Htrn_sm; rewrite !tm_subst_Tal2Bin in Htrn_sm; cbn [tm_subst scons] in Htrn_sm.
             exact (ipv_eq_trans _ _ _ _ _ _ Htrn_sm Htsm_eq_u). }
  unfold phi, rk, n1, u1, FmDyadicLe, fm_subst0 in Hprv; cbn [fm_subst tm_subst scons] in Hprv;
    rewrite !tm_subst_DyadicLe, !tm_subst_Tal2Bin, !tm_subst_CountLtB, !tm_subst_scons_shift, ?tm_subst_True in Hprv;
    cbn [tm_subst scons] in Hprv.
  exact (ND_ImpE _ _ _ _ _ _ Hprv Hk_n).
Qed.

Lemma count_lt_le_n_nd : forall G Delta n u,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmCountLt n u) n).
Proof.
  intros G Delta n u HDel Hn Hu.
  exact (ND_AndE1 _ _ _ _ _ _
           (count_lt_B_spec_nd G Delta n u n HDel Hn Hu Hn (sub_refl_nd TyN1 G Delta n eq_refl HDel Hn))).
Qed.

Lemma count_lt_saturates_nd : forall G Delta n u,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmDyadicLe (TmTal2Bin n) u) ->
  muIPV_nd G Delta (FmEq TyN1 (TmCountLt n u) n).
Proof.
  intros G Delta n u HDel Hn Hu Hle.
  exact (ND_ImpE _ _ _ _ _ _
           (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _
              (count_lt_B_spec_nd G Delta n u n HDel Hn Hu Hn (sub_refl_nd TyN1 G Delta n eq_refl HDel Hn))))
           Hle).
Qed.

Lemma count_lt_roundtrip_nd : forall G Delta n u,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmDyadicLe u (TmTal2Bin n)) ->
  muIPV_nd G Delta (FmEq TyW2 (TmTal2Bin (TmCountLt n u)) u).
Proof.
  intros G Delta n u HDel Hn Hu Hle.
  exact (ND_ImpE _ _ _ _ _ _
           (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _
              (count_lt_B_spec_nd G Delta n u n HDel Hn Hu Hn (sub_refl_nd TyN1 G Delta n eq_refl HDel Hn))))
           Hle).
Qed.

Lemma count_lt_nil_eq_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmCountLt n (TmNil TyTwo)) TmZeroN1).
Proof.
  intros G Delta n HDel Hn; pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  pose proof (dyadic_le_nil_l_eq_nd G Delta (TmTal2Bin n) HDel (has_type_Tal2Bin _ _ Hn)) as Hle.
  pose proof (count_lt_roundtrip_nd G Delta n (TmNil TyTwo) HDel Hn Hnil Hle) as Hrt.
  pose proof (tal2bin_zero_nd G Delta Hctx HDel) as Ht0.
  apply (tal2bin_inj_nd G Delta _ _ HDel (has_type_CountLt _ _ _ Hn Hnil) (has_type_ZeroN1 G Hctx)).
  exact (ipv_eq_trans _ _ _ _ _ _ Hrt (ipv_eq_sym _ _ _ _ _ Ht0)).
Qed.

Lemma count_lt_top_eq_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmCountLt n (TmTal2Bin n)) n).
Proof.
  intros G Delta n HDel Hn.
  apply count_lt_saturates_nd; [exact HDel | exact Hn | apply has_type_Tal2Bin; exact Hn |].
  apply dyadic_le_refl_eq_nd; [exact HDel | apply has_type_Tal2Bin; exact Hn].
Qed.

Lemma count_lt_succ_step_nd : forall G Delta n u,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmDyadicLt u (TmTal2Bin n)) ->
  muIPV_nd G Delta
    (FmAnd (FmSub TyN1 TyN1 (TmSucc (TmCountLt n u)) n)
           (FmEq TyN1 (TmCountLt n (TmDyadicSucc u)) (TmSucc (TmCountLt n u)))).
Proof.
  intros G Delta n u HDel Hn Hu Hlt.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hcu_t : has_type G (TmCountLt n u) TyN1) by (apply has_type_CountLt; [exact Hn | exact Hu]).
  pose proof (count_lt_le_n_nd G Delta n u HDel Hn Hu) as Hcu_le.
  pose proof (count_lt_roundtrip_nd G Delta n u HDel Hn Hu (ND_AndE1 _ _ _ _ _ _ Hlt)) as Hrt_u.
  (* TmCountLt n u <> n, else u = Tal2Bin(TmCountLt n u) = Tal2Bin(n), contradicting Hlt! *)
  assert (Hcu_neq_n : muIPV_nd G Delta (FmNot (FmEq TyN1 (TmCountLt n u) n))).
  { apply ND_ImpI; [apply WF_Eq; [exact Hcu_t | exact Hn] |].
    set (D1 := FmEq TyN1 (TmCountLt n u) n :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hcu_t | exact Hn] | exact HDel]).
    assert (Hweq : wf_fm G (FmEq TyN1 (TmCountLt n u) n)) by (apply WF_Eq; [exact Hcu_t | exact Hn]).
    assert (Hft : has_type (TyN1 :: G) (TmTal2Bin (TmVar 0)) TyW2)
      by (apply has_type_Tal2Bin, T_Var; [exact Hc1 | reflexivity]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hft (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hteq;
      unfold tm_subst0 in Hteq; rewrite !tm_subst_Tal2Bin in Hteq; cbn [tm_subst scons] in Hteq.
    assert (Hu_eq_tn : muIPV_nd G D1 (FmEq TyW2 u (TmTal2Bin n)))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hweq | exact Hrt_u] | exact Hteq]).
    exact (ND_ImpE _ _ _ _ _ _
             (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hweq (ND_AndE2 _ _ _ _ _ _ Hlt))
             Hu_eq_tn). }
  pose proof (n1_strict_le_succ_nd G Delta (TmCountLt n u) n HDel Hcu_t Hn Hcu_le Hcu_neq_n) as Hscu_le.
  apply ND_AndI; [exact Hscu_le |].
  pose proof (nd_iff_r _ _ _ _ _ _ (dyadic_succ_le_iff_lt_nd G Delta u (TmTal2Bin n) HDel Hu (has_type_Tal2Bin _ _ Hn)) Hlt) as Hsu_le.
  pose proof (count_lt_roundtrip_nd G Delta n (TmDyadicSucc u) HDel Hn (has_type_DyadicSucc _ _ Hu) Hsu_le) as Hrt_su.
  pose proof (tal2bin_succ_nd G Delta (TmCountLt n u) HDel Hcu_t) as Hts_cu.
  assert (Hfs : has_type (TyW2 :: G) (TmDyadicSucc (TmVar 0)) TyW2)
    by (apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfs Hrt_u) as Hds_c;
    unfold tm_subst0 in Hds_c; rewrite !tm_subst_DyadicSucc in Hds_c; cbn [tm_subst scons] in Hds_c.
  apply (tal2bin_inj_nd G Delta _ _ HDel
           (has_type_CountLt _ _ _ Hn (has_type_DyadicSucc _ _ Hu))
           (has_type_Succ _ _ Hcu_t)).
  eapply ipv_eq_trans; [exact Hrt_su | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hts_cu | exact Hds_c]].
Qed.

Local Opaque TmCountLt.

(* ========================================================================= *)
(** ** Deriving [\mathsf{LIND}] from Dyadic Step Induction & [\mu S^i_2 \subseteq \mu T^i_2] *)
(* ========================================================================= *)

Definition phi_tilde_dyadic (n : tm) (phi : fm) : fm :=
  fm_subst (scons (TmCountLt (tm_shift n) (TmVar 0)) (fun j => TmVar (S j))) phi.

Lemma wf_fm_phi_tilde_dyadic : forall G n phi,
  has_type G n TyN1 ->
  wf_fm (TyN1 :: G) phi ->
  wf_fm (TyW2 :: G) (phi_tilde_dyadic n phi).
Proof.
  intros G n phi Hn Hwphi.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (HcW : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  unfold phi_tilde_dyadic.
  apply (wf_fm_subst (TyN1 :: G) (TyW2 :: G) _ phi Hwphi HcW).
  intros [|j] s Hs; simpl in Hs.
  - inversion Hs; subst.
    apply has_type_CountLt;
      [ apply has_type_weaken; [reflexivity | exact Hn]
      | apply T_Var; [exact HcW | reflexivity] ].
  - apply T_Var; [exact HcW | exact Hs].
Qed.

Lemma fm_subst0_phi_tilde_dyadic : forall n u phi,
  fm_subst0 u (phi_tilde_dyadic n phi) = fm_subst0 (TmCountLt n u) phi.
Proof.
  intros n u phi.
  unfold fm_subst0, phi_tilde_dyadic; rewrite fm_subst_comp.
  apply fm_subst_ext; intros [|j]; cbn [scons].
  - rewrite tm_subst_CountLt, tm_subst_scons_shift; cbn [tm_subst scons]; reflexivity.
  - reflexivity.
Qed.

Lemma phi_tilde_dyadic_as_subst0 : forall n phi,
  fm_subst0 (TmCountLt (tm_shift n) (TmVar 0)) (fm_ren (up_ren S) phi) =
  phi_tilde_dyadic n phi.
Proof.
  intros n phi.
  unfold fm_subst0, phi_tilde_dyadic; rewrite fm_subst_ren.
  apply fm_subst_ext; intros [|j]; reflexivity.
Qed.

Lemma phi_tilde_dyadic_succ_as_subst0 : forall n phi,
  fm_subst0 (TmCountLt (tm_shift n) (TmDyadicSucc (TmVar 0))) (fm_ren (up_ren S) phi) =
  fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) (phi_tilde_dyadic n phi).
Proof.
  intros n phi.
  unfold fm_subst0, phi_tilde_dyadic; rewrite fm_subst_ren, fm_subst_comp.
  apply fm_subst_ext; intros [|j]; cbn [tm_subst scons up_ren].
  - symmetry; rewrite tm_subst_CountLt; cbn [tm_subst scons]; f_equal.
    unfold tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity.
  - reflexivity.
Qed.

Lemma cl_dyadic_ind_to_lind_nd : forall (Ax : ctx -> fm -> Prop),
  (forall G0 psi, Ax G0 psi -> wf_fm G0 psi) ->
  (forall G0 psi, muPV_axiom Classical G0 psi -> Ax G0 psi) ->
  forall G Delta n phi,
    Forall (wf_fm G) Delta ->
    has_type G n TyN1 ->
    wf_fm (TyN1 :: G) phi ->
    nd_prv Classical Ax G Delta (DyadicInd_fm (phi_tilde_dyadic n phi) (TmTal2Bin n)) ->
    nd_prv Classical Ax G Delta (LIND_fm phi n).
Proof.
  intros Ax HAx_wf HAx_base G Delta n phi HDel Hn Hwphi Hdyad.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (Htn : has_type G (TmTal2Bin n) TyW2) by (apply has_type_Tal2Bin; exact Hn).
  assert (Hwt : wf_fm (TyW2 :: G) (phi_tilde_dyadic n phi))
    by (apply wf_fm_phi_tilde_dyadic; [exact Hn | exact Hwphi]).
  set (Prem := FmAnd (fm_subst0 TmZeroN1 phi)
                 (FmBForallSub TyN1 TyN1 n
                    (FmImp phi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))).
  assert (HwPrem : wf_fm G Prem).
  { pose proof (wf_fm_LIND_fm G phi n Hn Hwphi) as HwL.
    destruct (wf_fm_imp_inv _ _ _ HwL) as [HwP _]; exact HwP. }
  unfold LIND_fm; apply ND_ImpI; [exact HwPrem |].
  set (D1 := Prem :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwPrem | exact HDel]).
  assert (HPrem : nd_prv Classical Ax G D1 Prem)
    by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
  pose proof (ND_AndE1 _ _ _ _ _ _ HPrem) as Hbase_n.
  pose proof (ND_AndE2 _ _ _ _ _ _ HPrem) as Hstep_n.
  (* 1. Base case u = []: fm_subst0 [] (phi_tilde_dyadic n phi) *)
  assert (Hbase_w : nd_prv Classical Ax G D1 (fm_subst0 (TmNil TyTwo) (phi_tilde_dyadic n phi))).
  { rewrite fm_subst0_phi_tilde_dyadic.
    pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G D1 _ HD1
                  (ipv_eq_sym _ _ _ _ _ (count_lt_nil_eq_nd G D1 n HD1 Hn))) as Heq0.
    exact (ND_EqE Classical Ax G D1 TyN1 TmZeroN1 (TmCountLt n (TmNil TyTwo)) phi Hwphi Heq0 Hbase_n). }
  (* 2. Step case u <=_W2 TmTal2Bin n: phi_tilde[u] -> phi_tilde[succ u] *)
  assert (Hstep_w : nd_prv Classical Ax G D1
    (FmBForallDyadicLe (TmTal2Bin n)
      (FmImp (phi_tilde_dyadic n phi)
             (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) (phi_tilde_dyadic n phi))))).
  { apply (nd_bforall_dyadic_le_intro Classical Ax G D1 (TmTal2Bin n));
      [exact HD1 | exact Htn |].
    set (G1 := TyW2 :: G).
    assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    set (n1 := tm_shift n).
    assert (Hn1 : has_type G1 n1 TyN1) by (apply has_type_weaken; [reflexivity | exact Hn]).
    assert (Hu0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
    assert (Htn1 : has_type G1 (TmTal2Bin n1) TyW2) by (apply has_type_Tal2Bin; exact Hn1).
    replace (tm_shift (TmTal2Bin n)) with (TmTal2Bin n1)
      by (symmetry; apply tm_ren_Tal2Bin).
    set (D2 := FmDyadicLe (TmVar 0) (TmTal2Bin n1)
               :: FmPrec (TmVar 0) (TmTal2Bin n1)
               :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm G1) D2).
    { constructor; [apply wf_fm_DyadicLe; [exact Hu0 | exact Htn1] |].
      constructor; [apply WF_Sub; apply (T_Norm _ _ TyW2); [exact Hu0 | exact Htn1] |].
      apply Forall_map_fm_shift; [reflexivity | exact HD1]. }
    apply ND_ImpI; [exact Hwt |].
    set (D3 := phi_tilde_dyadic n phi :: D2).
    assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [exact Hwt | exact HD2]).
    set (phi_up := fm_ren (up_ren S) phi).
    assert (Hwphi_up : wf_fm (TyN1 :: G1) phi_up).
    { unfold phi_up; apply (wf_fm_ren (TyN1 :: G) (TyN1 :: G1) (up_ren S) phi Hwphi);
        [apply wf_ctx_cons; [reflexivity | exact Hc1] | intros [|j] ty Hj; exact Hj]. }
    assert (Hphi_cu : nd_prv Classical Ax G1 D3 (fm_subst0 (TmCountLt n1 (TmVar 0)) phi_up)).
    { unfold phi_up, n1; rewrite phi_tilde_dyadic_as_subst0.
      apply ND_Hyp; [exact Hc1 | exact HD3 | left; reflexivity]. }
    rewrite <- (phi_tilde_dyadic_succ_as_subst0 n phi).
    change (tm_shift n) with n1.
    (* Split on TmDyadicLe (TmTal2Bin n1) (TmVar 0) = TmFalse vs TmTrue in muIPV_nd *)
    assert (Hor_ipv : muIPV_nd G1 D3
      (FmOr (FmDyadicLt (TmVar 0) (TmTal2Bin n1))
            (FmEq TyN1 (TmCountLt n1 (TmVar 0)) (TmCountLt n1 (TmDyadicSucc (TmVar 0)))))).
    { assert (Hu_le_tn1 : muIPV_nd G1 D3 (FmDyadicLe (TmVar 0) (TmTal2Bin n1)))
        by (apply ND_Hyp; [exact Hc1 | exact HD3 | right; left; reflexivity]).
      assert (Hdl_t : has_type G1 (TmDyadicLe (TmTal2Bin n1) (TmVar 0)) TyTwo)
        by (apply has_type_DyadicLe; [exact Htn1 | exact Hu0]).
      eapply ND_OrE; [apply two_exhaust_nd; [exact HD3 | exact Hdl_t] | |].
      - (* TmDyadicLe (TmTal2Bin n1) u0 = TmFalse => u0 <_W2 TmTal2Bin n1 *)
        set (D4 := FmEq TyTwo (TmDyadicLe (TmTal2Bin n1) (TmVar 0)) TmFalse :: D3).
        assert (HD4 : Forall (wf_fm G1) D4)
          by (constructor; [apply WF_Eq; [exact Hdl_t | apply has_type_False; exact Hc1] | exact HD3]).
        apply ND_OrI1;
          [ apply WF_Eq; [apply has_type_CountLt; [exact Hn1 | exact Hu0] | apply has_type_CountLt; [exact Hn1 | apply has_type_DyadicSucc; exact Hu0]] |].
        apply ND_AndI.
        + apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
            [apply WF_Eq; [exact Hdl_t | apply has_type_False; exact Hc1] | exact Hu_le_tn1].
        + apply ND_ImpI; [apply WF_Eq; [exact Hu0 | exact Htn1] |].
          set (D5 := FmEq TyW2 (TmVar 0) (TmTal2Bin n1) :: D4).
          assert (HD5 : Forall (wf_fm G1) D5)
            by (constructor; [apply WF_Eq; [exact Hu0 | exact Htn1] | exact HD4]).
          pose proof (dyadic_le_of_eq_nd G1 D5 _ _ HD5 Htn1 Hu0
                        (ipv_eq_sym _ _ _ _ _ (ND_Hyp _ _ G1 D5 _ Hc1 HD5 (or_introl eq_refl)))) as Htn1_le.
          assert (Hf5 : muIPV_nd G1 D5 (FmEq TyTwo (TmDyadicLe (TmTal2Bin n1) (TmVar 0)) TmFalse))
            by (apply ND_Hyp; [exact Hc1 | exact HD5 | right; left; reflexivity]).
          exact (ND_ImpE _ _ _ _ _ _ (false_neq_true_nd G1 D5 Hc1 HD5)
                   (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_sym _ _ _ _ _ Hf5) Htn1_le)).
      - (* TmDyadicLe (TmTal2Bin n1) u0 = TmTrue => both saturate to n1! *)
        set (D4 := FmEq TyTwo (TmDyadicLe (TmTal2Bin n1) (TmVar 0)) TmTrue :: D3).
        assert (HD4 : Forall (wf_fm G1) D4)
          by (constructor; [apply WF_Eq; [exact Hdl_t | apply has_type_True; exact Hc1] | exact HD3]).
        apply ND_OrI2; [apply wf_fm_DyadicLt; [exact Hu0 | exact Htn1] |].
        assert (Htn1_u0 : muIPV_nd G1 D4 (FmDyadicLe (TmTal2Bin n1) (TmVar 0)))
          by (apply ND_Hyp; [exact Hc1 | exact HD4 | left; reflexivity]).
        pose proof (dyadic_le_trans_nd G1 D4 (TmTal2Bin n1) (TmVar 0) (TmDyadicSucc (TmVar 0))
                      HD4 Htn1 Hu0 (has_type_DyadicSucc _ _ Hu0)
                      Htn1_u0 (dyadic_le_self_succ_nd G1 D4 (TmVar 0) HD4 Hu0)) as Htn1_su0.
        pose proof (count_lt_saturates_nd G1 D4 n1 (TmVar 0) HD4 Hn1 Hu0 Htn1_u0) as Hc_u0.
        pose proof (count_lt_saturates_nd G1 D4 n1 (TmDyadicSucc (TmVar 0)) HD4 Hn1 (has_type_DyadicSucc _ _ Hu0) Htn1_su0) as Hc_su0.
        exact (ipv_eq_trans _ _ _ _ _ _ Hc_u0 (ipv_eq_sym _ _ _ _ _ Hc_su0)). }
    pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 D3 _ HD3 Hor_ipv) as Hor_cl.
    eapply ND_OrE; [exact Hor_cl | |].
    - (* Case u0 <_W2 TmTal2Bin n1 *)
      set (Hwlt := wf_fm_DyadicLt G1 (TmVar 0) (TmTal2Bin n1) Hu0 Htn1).
      set (D4 := FmDyadicLt (TmVar 0) (TmTal2Bin n1) :: D3).
      assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [exact Hwlt | exact HD3]).
      pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 D4 _ HD4
                    (count_lt_succ_step_nd G1 D4 n1 (TmVar 0) HD4 Hn1 Hu0
                       (ND_Hyp _ _ G1 D4 _ Hc1 HD4 (or_introl eq_refl)))) as Hcs_step.
      pose proof (ND_AndE1 _ _ _ _ _ _ Hcs_step) as Hscu_le_n1.
      pose proof (ND_AndE2 _ _ _ _ _ _ Hcs_step) as Hc_su_eq.
      assert (Hcu_le_n1 : nd_prv Classical Ax G1 D4 (FmSub TyN1 TyN1 (TmCountLt n1 (TmVar 0)) n1)).
      { pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 D4 _ HD4
                      (n_sub_succ_n_nd G1 D4 (TmCountLt n1 (TmVar 0)) HD4 (has_type_CountLt _ _ _ Hn1 Hu0))) as Hle1.
        exact (ND_ImpE _ _ _ _ _ _
                 (ND_ImpE _ _ _ _ _ _
                    (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 D4 _ HD4
                       (ND_ImpI _ _ _ _ _ _ (WF_Sub _ _ _ _ _ (has_type_CountLt _ _ _ Hn1 Hu0) (has_type_Succ _ _ (has_type_CountLt _ _ _ Hn1 Hu0)))
                          (ND_ImpI _ _ _ _ _ _ (WF_Sub _ _ _ _ _ (has_type_Succ _ _ (has_type_CountLt _ _ _ Hn1 Hu0)) Hn1)
                             (ipv_sub_trans G1 _ TyN1 TyN1 TyN1 _ _ _
                                (ND_Hyp _ _ G1 _ _ Hc1 (Forall_cons _ (WF_Sub _ _ _ _ _ (has_type_Succ _ _ (has_type_CountLt _ _ _ Hn1 Hu0)) Hn1) (Forall_cons _ (WF_Sub _ _ _ _ _ (has_type_CountLt _ _ _ Hn1 Hu0) (has_type_Succ _ _ (has_type_CountLt _ _ _ Hn1 Hu0))) HD4)) (or_intror (or_introl eq_refl)))
                                (ND_Hyp _ _ G1 _ _ Hc1 (Forall_cons _ (WF_Sub _ _ _ _ _ (has_type_Succ _ _ (has_type_CountLt _ _ _ Hn1 Hu0)) Hn1) (Forall_cons _ (WF_Sub _ _ _ _ _ (has_type_CountLt _ _ _ Hn1 Hu0) (has_type_Succ _ _ (has_type_CountLt _ _ _ Hn1 Hu0))) HD4)) (or_introl eq_refl))))))
                    Hle1)
                 Hscu_le_n1). }
      (* Weaken Hstep_n into G1, D4 and eliminate at k := TmCountLt n1 (TmVar 0) *)
      pose proof (ND_Weak Classical Ax G D1 TyW2 _ eq_refl Hstep_n) as Hstep_w1.
      assert (Hstep_d4 : nd_prv Classical Ax G1 D4
        (FmBForallSub TyN1 TyN1 n1
          (FmImp phi_up (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) phi_up)))).
      { assert (Hsh_eq :
          fm_shift (FmBForallSub TyN1 TyN1 n
            (FmImp phi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) phi))) =
          FmBForallSub TyN1 TyN1 n1
            (FmImp phi_up (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) phi_up))).
        { unfold fm_shift, phi_up, n1; rewrite fm_ren_BForallSub; cbn [fm_ren]; f_equal; f_equal.
          rewrite fm_ren_subst, fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity. }
        rewrite Hsh_eq in Hstep_w1.
        apply ND_WeakHyp with (Delta1 := map fm_shift D1);
          [exact HD4 | intros f Hf; right; right; right; right; exact Hf | exact Hstep_w1]. }
      pose proof (nd_bforall_sub_elim Classical Ax HAx_wf G1 D4 TyN1 TyN1
                    (TmCountLt n1 (TmVar 0)) n1 _ (has_type_CountLt _ _ _ Hn1 Hu0) Hn1
                    Hstep_d4 Hcu_le_n1) as Himp_cu.
      assert (Himp_eq :
        fm_subst0 (TmCountLt n1 (TmVar 0))
          (FmImp phi_up (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) phi_up)) =
        FmImp (fm_subst0 (TmCountLt n1 (TmVar 0)) phi_up)
              (fm_subst0 (TmSucc (TmCountLt n1 (TmVar 0))) phi_up)).
      { unfold fm_subst0; cbn [fm_subst]; f_equal.
        rewrite !fm_subst_comp; apply fm_subst_ext; intros [|j]; reflexivity. }
      rewrite Himp_eq in Himp_cu.
      pose proof (ND_ImpE _ _ _ _ _ _ Himp_cu
                    (nd_weaken1 _ _ HAx_wf _ _ _ _ Hwlt Hphi_cu)) as Hphi_scu.
      pose proof (nd_eq_sym Classical Ax HAx_wf G1 D4 TyN1 _ _
                    (has_type_CountLt _ _ _ Hn1 (has_type_DyadicSucc _ _ Hu0))
                    (has_type_Succ _ _ (has_type_CountLt _ _ _ Hn1 Hu0))
                    Hc_su_eq) as Hscu_eq_csu.
      exact (ND_EqE Classical Ax G1 D4 TyN1 _ _ phi_up Hwphi_up Hscu_eq_csu Hphi_scu).
    - (* Case TmCountLt n1 u0 = TmCountLt n1 (TmDyadicSucc u0) *)
      set (Hweq := WF_Eq G1 TyN1 (TmCountLt n1 (TmVar 0)) (TmCountLt n1 (TmDyadicSucc (TmVar 0)))
                     (has_type_CountLt _ _ _ Hn1 Hu0)
                     (has_type_CountLt _ _ _ Hn1 (has_type_DyadicSucc _ _ Hu0))).
      set (D4 := FmEq TyN1 (TmCountLt n1 (TmVar 0)) (TmCountLt n1 (TmDyadicSucc (TmVar 0))) :: D3).
      assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [exact Hweq | exact HD3]).
      exact (ND_EqE Classical Ax G1 D4 TyN1 _ _ phi_up Hwphi_up
               (ND_Hyp _ _ G1 D4 _ Hc1 HD4 (or_introl eq_refl))
               (nd_weaken1 _ _ HAx_wf _ _ _ _ Hweq Hphi_cu)). }
  (* 3. Conclude fm_subst0 n phi from DyadicInd_fm at u := TmTal2Bin n *)
  pose proof (ND_ImpE _ _ _ _ _ _
                (nd_weaken1 _ _ HAx_wf _ _ _ _ HwPrem Hdyad)
                (ND_AndI _ _ _ _ _ _ Hbase_w Hstep_w)) as Hall_w.
  pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G D1 _ HD1
                (dyadic_le_refl_eq_nd G D1 (TmTal2Bin n) HD1 Htn)) as Htn_refl.
  pose proof (nd_bforall_dyadic_le_elim Classical Ax HAx_wf HAx_base G D1
                (TmTal2Bin n) (TmTal2Bin n) (phi_tilde_dyadic n phi)
                HD1 Htn Htn Hall_w Htn_refl) as Htop_w.
  rewrite fm_subst0_phi_tilde_dyadic in Htop_w.
  pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G D1 _ HD1
                (count_lt_top_eq_nd G D1 n HD1 Hn)) as Htop_eq.
  exact (ND_EqE Classical Ax G D1 TyN1 (TmCountLt n (TmTal2Bin n)) n phi Hwphi Htop_eq Htop_w).
Qed.

(** First Half of Theorem 7.8(c): [\mu S^i_2 \subseteq \mu T^i_2] for every [i >= 0]! *)
Theorem muSi2_to_muTi2 : forall i G chi,
  muSi2_prv i G chi -> muTi2_prv i G chi.
Proof.
  intros [|i] G chi Hprv.
  - exact (proj2 (proj2 (thm_7_8_a_muTi2_zero_iff_muPV G chi)) Hprv).
  - pose proof (proj1 (proj1 (proj2 (proj2 (thm_7_6_muSi2_equivalences i G chi)))) Hprv) as Hlind.
    clear Hprv; revert G chi Hlind.
    apply cl_hilbert_transfer.
    intros G0 psi [G1 psi1 Hb | G1 n phi Hn Hwphi Hsig].
    + apply H_Ax, Ax_Ti2_Base; exact Hb.
    + apply (proj1 (muTi2_nd_iff_prv (S i) G1 (LIND_fm phi n))).
      apply (cl_dyadic_ind_to_lind_nd (muTi2_axiom (S i)) (muTi2_axiom_wf (S i)) (@Ax_Ti2_Base (S i))
               G1 [] n phi (Forall_nil _) Hn Hwphi).
      apply ND_Ax; [constructor |].
      apply Ax_Ti2_Ind;
        [ apply has_type_Tal2Bin; exact Hn
        | apply wf_fm_phi_tilde_dyadic; [exact Hn | exact Hwphi]
        | unfold phi_tilde_dyadic; exact (proj1 is_PH_subst (S i) phi Hsig _) ].
Qed.

(* ========================================================================= *)
(** ** [\mathsf{TmTailList}], [\mathsf{TmDropList}], and [\mu\hat{T}^i_2 = \mu T^i_2] *)
(* ========================================================================= *)

Definition TmTailList (rho : ty) (w : tm) : tm :=
  TmCase (TmOut w) (TmNil rho) (TmSnd (TmVar 0)).

Lemma has_type_TailList : forall G rho w,
  is_closed rho = true ->
  has_type G w (TyList rho) ->
  has_type G (TmTailList rho w) (TyList rho).
Proof.
  intros G rho w Hrho Hw.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (HcP : is_closed (TyProd rho (TyList rho)) = true)
    by (apply is_closed_Prod; [exact Hrho | exact HcL]).
  unfold TmTailList.
  apply T_Case with (sigma := TyOne) (tau := TyProd rho (TyList rho)).
  - pose proof (T_Out G (FList rho) w Hw) as Ho; rewrite unfold_mu_FList in Ho; exact Ho.
  - apply has_type_Nil; [exact Hrho | apply wf_ctx_cons; [reflexivity | exact Hctx]].
  - apply T_Snd with (sigma := rho); apply T_Var;
      [apply wf_ctx_cons; [exact HcP | exact Hctx] | reflexivity].
Qed.

Lemma tm_ren_TailList : forall xi rho w,
  tm_ren xi (TmTailList rho w) = TmTailList rho (tm_ren xi w).
Proof.
  intros xi rho w; unfold TmTailList; cbn [tm_ren]; rewrite ?tm_ren_Nil; reflexivity.
Qed.

Lemma tm_subst_TailList : forall sig rho w,
  tm_subst sig (TmTailList rho w) = TmTailList rho (tm_subst sig w).
Proof.
  intros sig rho w; unfold TmTailList; cbn [tm_subst]; rewrite ?tm_subst_Nil; reflexivity.
Qed.

Lemma tail_list_nil_nd : forall G Delta rho,
  is_closed rho = true ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq (TyList rho) (TmTailList rho (TmNil rho)) (TmNil rho)).
Proof.
  intros G Delta rho Hrho Hctx HDel.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (HcP : is_closed (TyProd rho (TyList rho)) = true)
    by (apply is_closed_Prod; [exact Hrho | exact HcL]).
  assert (HcU : is_closed (unfold_mu (FList rho)) = true)
    by (rewrite unfold_mu_FList; apply is_closed_Sum; [reflexivity | exact HcP]).
  set (v0 := TmInl TyOne (TyProd rho (TyList rho)) TmUnit).
  assert (Hv0 : has_type G v0 (unfold_mu (FList rho)))
    by (rewrite unfold_mu_FList; apply T_Inl; [exact HcP | apply T_Unit; exact Hctx]).
  assert (Hout : muIPV_nd G Delta (FmEq (unfold_mu (FList rho)) (TmOut (TmNil rho)) v0))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G (FList rho) v0 HcL Hv0)]).
  assert (Hfc : has_type (unfold_mu (FList rho) :: G) (TmCase (TmVar 0) (TmNil rho) (TmSnd (TmVar 0))) (TyList rho)).
  { assert (Hc1 : wf_ctx (unfold_mu (FList rho) :: G) = true) by (apply wf_ctx_cons; [exact HcU | exact Hctx]).
    apply T_Case with (sigma := TyOne) (tau := TyProd rho (TyList rho)).
    - rewrite <- unfold_mu_FList; apply T_Var; [exact Hc1 | reflexivity].
    - apply has_type_Nil; [exact Hrho | apply wf_ctx_cons; [reflexivity | exact Hc1]].
    - apply T_Snd with (sigma := rho); apply T_Var; [apply wf_ctx_cons; [exact HcP | exact Hc1] | reflexivity]. }
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfc Hout) as Hcs;
    unfold tm_subst0 in Hcs; cbn [tm_subst up_tm scons] in Hcs; rewrite ?tm_subst_Nil in Hcs.
  eapply ipv_eq_trans; [exact Hcs |].
  assert (Hbr_r : has_type (TyProd rho (TyList rho) :: G) (TmSnd (TmVar 0)) (TyList rho))
    by (apply T_Snd with (sigma := rho); apply T_Var; [apply wf_ctx_cons; [exact HcP | exact Hctx] | reflexivity]).
  pose proof (Ax_D3_BetaL Intuitionistic G TyOne (TyProd rho (TyList rho)) (TyList rho)
                TmUnit (TmNil rho) (TmSnd (TmVar 0))
                HcP (T_Unit G Hctx)
                (has_type_Nil (TyOne :: G) rho Hrho (wf_ctx_cons TyOne G eq_refl Hctx))
                Hbr_r) as Hax.
  unfold tm_subst0 in Hax; rewrite ?tm_subst_Nil in Hax; apply ND_Ax; [exact HDel | exact Hax].
Qed.

Lemma tail_list_cons_nd : forall G Delta rho a w,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G a rho ->
  has_type G w (TyList rho) ->
  muIPV_nd G Delta (FmEq (TyList rho) (TmTailList rho (TmCons rho a w)) w).
Proof.
  intros G Delta rho a w Hrho HDel Ha Hw.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (HcP : is_closed (TyProd rho (TyList rho)) = true)
    by (apply is_closed_Prod; [exact Hrho | exact HcL]).
  assert (HcU : is_closed (unfold_mu (FList rho)) = true)
    by (rewrite unfold_mu_FList; apply is_closed_Sum; [reflexivity | exact HcP]).
  set (v0 := TmInr TyOne (TyProd rho (TyList rho)) (TmPair a w)).
  assert (Hv0 : has_type G v0 (unfold_mu (FList rho)))
    by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | apply T_Pair; [exact Ha | exact Hw]]).
  assert (Hout : muIPV_nd G Delta (FmEq (unfold_mu (FList rho)) (TmOut (TmCons rho a w)) v0))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G (FList rho) v0 HcL Hv0)]).
  assert (Hfc : has_type (unfold_mu (FList rho) :: G) (TmCase (TmVar 0) (TmNil rho) (TmSnd (TmVar 0))) (TyList rho)).
  { assert (Hc1 : wf_ctx (unfold_mu (FList rho) :: G) = true) by (apply wf_ctx_cons; [exact HcU | exact Hctx]).
    apply T_Case with (sigma := TyOne) (tau := TyProd rho (TyList rho)).
    - rewrite <- unfold_mu_FList; apply T_Var; [exact Hc1 | reflexivity].
    - apply has_type_Nil; [exact Hrho | apply wf_ctx_cons; [reflexivity | exact Hc1]].
    - apply T_Snd with (sigma := rho); apply T_Var; [apply wf_ctx_cons; [exact HcP | exact Hc1] | reflexivity]. }
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfc Hout) as Hcs;
    unfold tm_subst0 in Hcs; cbn [tm_subst up_tm scons] in Hcs; rewrite ?tm_subst_Nil in Hcs.
  assert (Hpw : has_type G (TmPair a w) (TyProd rho (TyList rho)))
    by (apply T_Pair; [exact Ha | exact Hw]).
  assert (Hbr_r : has_type (TyProd rho (TyList rho) :: G) (TmSnd (TmVar 0)) (TyList rho))
    by (apply T_Snd with (sigma := rho); apply T_Var; [apply wf_ctx_cons; [exact HcP | exact Hctx] | reflexivity]).
  pose proof (Ax_D3_BetaR Intuitionistic G TyOne (TyProd rho (TyList rho)) (TyList rho)
                (TmPair a w) (TmNil rho) (TmSnd (TmVar 0))
                eq_refl Hpw
                (has_type_Nil (TyOne :: G) rho Hrho (wf_ctx_cons TyOne G eq_refl Hctx))
                Hbr_r) as HbR;
    unfold tm_subst0 in HbR; cbn [tm_subst scons] in HbR.
  eapply ipv_eq_trans; [exact Hcs |].
  eapply ipv_eq_trans; [apply ND_Ax; [exact HDel | exact HbR] |].
  apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G rho (TyList rho) a w Ha Hw)].
Qed.

Local Opaque TmTailList.

Lemma tail_list_sub_nd : forall G Delta rho w,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G w (TyList rho) ->
  muIPV_nd G Delta (FmSub (TyList rho) (TyList rho) (TmTailList rho w) w).
Proof.
  intros G Delta rho w Hrho HDel Hw.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  set (Goal := FmSub (TyList rho) (TyList rho) (TmTailList rho w) w).
  assert (HwGoal : wf_fm G Goal)
    by (apply WF_Sub; [apply has_type_TailList; [exact Hrho | exact Hw] | exact Hw]).
  apply (ipv_list_exhaust_nd G Delta rho w Goal Hrho HDel Hw HwGoal).
  - (* w = [] *)
    set (D1 := FmEq (TyList rho) w (TmNil rho) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hw | apply has_type_Nil; [exact Hrho | exact Hctx]] | exact HDel]).
    assert (Hweq : muIPV_nd G D1 (FmEq (TyList rho) w (TmNil rho)))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    assert (Hft : has_type (TyList rho :: G) (TmTailList rho (TmVar 0)) (TyList rho))
      by (apply has_type_TailList; [exact Hrho | apply T_Var; [apply wf_ctx_cons; [exact HcL | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hft Hweq) as Hc1;
      unfold tm_subst0 in Hc1; rewrite !tm_subst_TailList in Hc1; cbn [tm_subst scons] in Hc1.
    assert (Htl_eq : muIPV_nd G D1 (FmEq (TyList rho) (TmTailList rho w) w))
      by (eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [apply tail_list_nil_nd; [exact Hrho | exact Hctx | exact HD1] | apply ipv_eq_sym; exact Hweq]]).
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Htl_eq | apply sub_refl_nd; [exact HcL | exact HD1 | exact Hw]].
  - (* w = a :: w' in G2 := TyList rho :: rho :: G *)
    unfold Goal, fm_shift; cbn [fm_ren]; rewrite !tm_ren_TailList.
    set (G2 := TyList rho :: rho :: G).
    assert (Hc2 : wf_ctx G2 = true)
      by (apply wf_ctx_cons; [exact HcL | apply wf_ctx_cons; [exact Hrho | exact Hctx]]).
    set (w2 := tm_shift (tm_shift w)).
    assert (Hw2 : has_type G2 w2 (TyList rho))
      by (apply has_type_weaken; [exact HcL | apply has_type_weaken; [exact Hrho | exact Hw]]).
    assert (Ha0 : has_type G2 (TmVar 1) rho) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hw' : has_type G2 (TmVar 0) (TyList rho)) by (apply T_Var; [exact Hc2 | reflexivity]).
    set (D2 := FmEq (TyList rho) w2 (TmCons rho (TmVar 1) (TmVar 0))
               :: FmSub rho (TyList rho) (TmVar 1) w2
               :: FmSub (TyList rho) (TyList rho) (TmVar 0) w2
               :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [apply WF_Eq; [exact Hw2 | apply has_type_Cons; [exact Ha0 | exact Hw']] |].
      constructor; [apply WF_Sub; [exact Ha0 | exact Hw2] |].
      constructor; [apply WF_Sub; [exact Hw' | exact Hw2] |].
      apply Forall_map_fm_shift; [exact HcL | apply Forall_map_fm_shift; [exact Hrho | exact HDel]]. }
    assert (Hweq : muIPV_nd G2 D2 (FmEq (TyList rho) w2 (TmCons rho (TmVar 1) (TmVar 0))))
      by (apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity]).
    assert (Hft : has_type (TyList rho :: G2) (TmTailList rho (TmVar 0)) (TyList rho))
      by (apply has_type_TailList; [exact Hrho | apply T_Var; [apply wf_ctx_cons; [exact HcL | exact Hc2] | reflexivity]]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hft Hweq) as Hc1;
      unfold tm_subst0 in Hc1; rewrite !tm_subst_TailList in Hc1; cbn [tm_subst scons] in Hc1.
    assert (Htl_eq : muIPV_nd G2 D2 (FmEq (TyList rho) (TmTailList rho w2) (TmVar 0)))
      by (eapply ipv_eq_trans; [exact Hc1 | apply tail_list_cons_nd; [exact Hrho | exact HD2 | exact Ha0 | exact Hw']]).
    eapply ipv_sub_eq_l;
      [ apply ipv_eq_sym; exact Htl_eq
      | apply ND_Hyp; [exact Hc2 | exact HD2 | right; right; left; reflexivity] ].
Qed.

Lemma tm_ren_PredN1 : forall xi x,
  tm_ren xi (TmPredN1 x) = TmPredN1 (tm_ren xi x).
Proof. intros; reflexivity. Qed.

Local Opaque TmPredN1 TmListLen.

Lemma tail_list_len_nd : forall G Delta rho w,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G w (TyList rho) ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmListLen rho (TmTailList rho w)) (TmPredN1 (TmListLen rho w))).
Proof.
  intros G Delta rho w Hrho HDel Hw.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  set (Goal := FmEq TyN1 (TmListLen rho (TmTailList rho w)) (TmPredN1 (TmListLen rho w))).
  assert (HwGoal : wf_fm G Goal)
    by (apply WF_Eq;
          [ apply has_type_ListLen, has_type_TailList; [exact Hrho | exact Hw]
          | apply has_type_PredN1, has_type_ListLen; exact Hw ]).
  apply (ipv_list_exhaust_nd G Delta rho w Goal Hrho HDel Hw HwGoal).
  - (* w = [] *)
    set (D1 := FmEq (TyList rho) w (TmNil rho) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hw | apply has_type_Nil; [exact Hrho | exact Hctx]] | exact HDel]).
    assert (Hweq : muIPV_nd G D1 (FmEq (TyList rho) w (TmNil rho)))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    assert (Hc1 : wf_ctx (TyList rho :: G) = true) by (apply wf_ctx_cons; [exact HcL | exact Hctx]).
    assert (HfL : has_type (TyList rho :: G) (TmListLen rho (TmTailList rho (TmVar 0))) TyN1)
      by (apply has_type_ListLen, has_type_TailList; [exact Hrho | apply T_Var; [exact Hc1 | reflexivity]]).
    assert (HfR : has_type (TyList rho :: G) (TmPredN1 (TmListLen rho (TmVar 0))) TyN1)
      by (apply has_type_PredN1, has_type_ListLen, T_Var; [exact Hc1 | reflexivity]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ HfL Hweq) as HL1;
      unfold tm_subst0 in HL1; rewrite !tm_subst_ListLen, !tm_subst_TailList in HL1; cbn [tm_subst scons] in HL1.
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ HfR Hweq) as HR1;
      unfold tm_subst0 in HR1; rewrite !tm_subst_PredN1, !tm_subst_ListLen in HR1; cbn [tm_subst scons] in HR1.
    assert (Hfl : has_type (TyList rho :: G) (TmListLen rho (TmVar 0)) TyN1)
      by (apply has_type_ListLen, T_Var; [exact Hc1 | reflexivity]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfl (tail_list_nil_nd G D1 rho Hrho Hctx HD1)) as HL2;
      unfold tm_subst0 in HL2; rewrite !tm_subst_ListLen in HL2; cbn [tm_subst scons] in HL2; rewrite ?tm_subst_Nil in HL2.
    pose proof (list_len_nil_nd G D1 rho Hrho Hctx HD1) as Hln0.
    assert (Hfp : has_type (TyN1 :: G) (TmPredN1 (TmVar 0)) TyN1)
      by (apply has_type_PredN1, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfp Hln0) as HR2;
      unfold tm_subst0 in HR2; rewrite !tm_subst_PredN1 in HR2; cbn [tm_subst scons] in HR2.
    eapply ipv_eq_trans; [exact HL1 | eapply ipv_eq_trans; [exact HL2 | eapply ipv_eq_trans; [exact Hln0 |]]].
    apply ipv_eq_sym; eapply ipv_eq_trans; [exact HR1 | eapply ipv_eq_trans; [exact HR2 | apply pred_zero_eq_nd; [exact Hctx | exact HD1]]].
  - (* w = a :: w' in G2 := TyList rho :: rho :: G *)
    unfold Goal, fm_shift; cbn [fm_ren];
      repeat (rewrite tm_ren_PredN1 || rewrite tm_ren_ListLen || rewrite tm_ren_TailList).
    set (G2 := TyList rho :: rho :: G).
    assert (Hc2 : wf_ctx G2 = true)
      by (apply wf_ctx_cons; [exact HcL | apply wf_ctx_cons; [exact Hrho | exact Hctx]]).
    set (w2 := tm_shift (tm_shift w)).
    assert (Hw2 : has_type G2 w2 (TyList rho))
      by (apply has_type_weaken; [exact HcL | apply has_type_weaken; [exact Hrho | exact Hw]]).
    assert (Ha0 : has_type G2 (TmVar 1) rho) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hw' : has_type G2 (TmVar 0) (TyList rho)) by (apply T_Var; [exact Hc2 | reflexivity]).
    set (D2 := FmEq (TyList rho) w2 (TmCons rho (TmVar 1) (TmVar 0))
               :: FmSub rho (TyList rho) (TmVar 1) w2
               :: FmSub (TyList rho) (TyList rho) (TmVar 0) w2
               :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [apply WF_Eq; [exact Hw2 | apply has_type_Cons; [exact Ha0 | exact Hw']] |].
      constructor; [apply WF_Sub; [exact Ha0 | exact Hw2] |].
      constructor; [apply WF_Sub; [exact Hw' | exact Hw2] |].
      apply Forall_map_fm_shift; [exact HcL | apply Forall_map_fm_shift; [exact Hrho | exact HDel]]. }
    assert (Hweq : muIPV_nd G2 D2 (FmEq (TyList rho) w2 (TmCons rho (TmVar 1) (TmVar 0))))
      by (apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity]).
    assert (Hc3 : wf_ctx (TyList rho :: G2) = true) by (apply wf_ctx_cons; [exact HcL | exact Hc2]).
    assert (HfL : has_type (TyList rho :: G2) (TmListLen rho (TmTailList rho (TmVar 0))) TyN1)
      by (apply has_type_ListLen, has_type_TailList; [exact Hrho | apply T_Var; [exact Hc3 | reflexivity]]).
    assert (HfR : has_type (TyList rho :: G2) (TmPredN1 (TmListLen rho (TmVar 0))) TyN1)
      by (apply has_type_PredN1, has_type_ListLen, T_Var; [exact Hc3 | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ HfL Hweq) as HL1;
      unfold tm_subst0 in HL1; rewrite !tm_subst_ListLen, !tm_subst_TailList in HL1; cbn [tm_subst scons] in HL1; rewrite ?tm_subst_Cons in HL1; cbn [tm_subst scons] in HL1.
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ HfR Hweq) as HR1;
      unfold tm_subst0 in HR1; rewrite !tm_subst_PredN1, !tm_subst_ListLen in HR1; cbn [tm_subst scons] in HR1; rewrite ?tm_subst_Cons in HR1; cbn [tm_subst scons] in HR1.
    assert (Hfl : has_type (TyList rho :: G2) (TmListLen rho (TmVar 0)) TyN1)
      by (apply has_type_ListLen, T_Var; [exact Hc3 | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfl (tail_list_cons_nd G2 D2 rho (TmVar 1) (TmVar 0) Hrho HD2 Ha0 Hw')) as HL2;
      unfold tm_subst0 in HL2; rewrite !tm_subst_ListLen in HL2; cbn [tm_subst scons] in HL2.
    pose proof (list_len_cons_nd G2 D2 rho (TmVar 1) (TmVar 0) HD2 Ha0 Hw') as Hlc.
    assert (Hfp : has_type (TyN1 :: G2) (TmPredN1 (TmVar 0)) TyN1)
      by (apply has_type_PredN1, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfp Hlc) as HR2;
      unfold tm_subst0 in HR2; rewrite !tm_subst_PredN1 in HR2; cbn [tm_subst scons] in HR2.
    eapply ipv_eq_trans; [exact HL1 | eapply ipv_eq_trans; [exact HL2 |]].
    apply ipv_eq_sym; eapply ipv_eq_trans; [exact HR1 | eapply ipv_eq_trans; [exact HR2 | apply pred_succ_eq_nd; [exact HD2 | apply has_type_ListLen; exact Hw']]].
Qed.

(** Bounded iterated suffix projection [\mathsf{TmDropList}\;\rho\;\ell\;m : \mathsf{List}(\rho)] *)
Definition drop_list_step (rho : ty) (ell : tm) : tm :=
  TmCase (TmVar 0) (tm_shift (tm_shift ell)) (TmTailList rho (TmVar 0)).

Definition TmDropList (rho : ty) (ell m : tm) : tm :=
  TmIter FN1 (TyList rho) m (drop_list_step rho ell) ell.

Lemma has_type_drop_list_step : forall G rho ell,
  is_closed rho = true ->
  has_type G ell (TyList rho) ->
  has_type (TySum TyOne (TyList rho) :: G) (drop_list_step rho ell) (TyList rho).
Proof.
  intros G rho ell Hrho Hell.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (HcS : is_closed (TySum TyOne (TyList rho)) = true)
    by (apply is_closed_Sum; [reflexivity | exact HcL]).
  assert (Hc1 : wf_ctx (TySum TyOne (TyList rho) :: G) = true)
    by (apply wf_ctx_cons; [exact HcS | exact Hctx]).
  unfold drop_list_step; apply T_Case with (sigma := TyOne) (tau := TyList rho).
  - apply T_Var; [exact Hc1 | reflexivity].
  - apply has_type_weaken; [reflexivity | apply has_type_weaken; [exact HcS | exact Hell]].
  - apply has_type_TailList;
      [ exact Hrho
      | apply T_Var; [apply wf_ctx_cons; [exact HcL | exact Hc1] | reflexivity] ].
Qed.

Lemma has_type_DropList : forall G rho ell m,
  is_closed rho = true ->
  has_type G ell (TyList rho) ->
  has_type G m TyN1 ->
  has_type G (TmDropList rho ell m) (TyList rho).
Proof.
  intros G rho ell m Hrho Hell Hm.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  unfold TmDropList; apply T_Iter with (tau := TyList rho);
    [ exact HcL | exact Hm
    | assert (Heq : ty_subst0 (TyList rho) FN1 = TySum TyOne (TyList rho))
        by (unfold FN1, ty_subst0; cbn [ty_subst scons]; reflexivity);
      rewrite Heq; apply has_type_drop_list_step; [exact Hrho | exact Hell]
    | exact Hell ].
Qed.

Lemma tm_ren_drop_list_step : forall xi rho ell,
  tm_ren (up_ren xi) (drop_list_step rho ell) = drop_list_step rho (tm_ren xi ell).
Proof.
  intros xi rho ell; unfold drop_list_step; cbn [tm_ren]; rewrite tm_ren_TailList; cbn [tm_ren].
  f_equal; unfold tm_shift; rewrite !tm_ren_comp; reflexivity.
Qed.

Lemma tm_subst_drop_list_step : forall sig rho ell,
  tm_subst (up_tm sig) (drop_list_step rho ell) = drop_list_step rho (tm_subst sig ell).
Proof.
  intros sig rho ell; unfold drop_list_step; cbn [tm_subst]; rewrite tm_subst_TailList; cbn [tm_subst].
  f_equal; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_subst;
    apply tm_subst_ext; intro i; unfold up_tm, tm_shift; cbn [scons]; rewrite ?tm_ren_comp; reflexivity.
Qed.

Lemma tm_ren_DropList : forall xi rho ell m,
  tm_ren xi (TmDropList rho ell m) = TmDropList rho (tm_ren xi ell) (tm_ren xi m).
Proof.
  intros xi rho ell m; unfold TmDropList; cbn [tm_ren]; rewrite tm_ren_drop_list_step; reflexivity.
Qed.

Lemma tm_subst_DropList : forall sig rho ell m,
  tm_subst sig (TmDropList rho ell m) = TmDropList rho (tm_subst sig ell) (tm_subst sig m).
Proof.
  intros sig rho ell m; unfold TmDropList; cbn [tm_subst]; rewrite tm_subst_drop_list_step; reflexivity.
Qed.

Lemma drop_list_zero_nd : forall G Delta rho ell,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList rho) ->
  muIPV_nd G Delta (FmEq (TyList rho) (TmDropList rho ell TmZeroN1) ell).
Proof.
  intros G Delta rho ell Hrho HDel Hell.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  set (v0 := TmInl TyOne TyN1 TmUnit).
  assert (Hv0 : has_type G v0 (unfold_mu FN1)) by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  set (g := TmDropList rho (tm_shift ell) (TmVar 0)).
  assert (Hg : has_type (TyN1 :: G) g (TyList rho))
    by (apply has_type_DropList;
          [ exact Hrho
          | apply has_type_weaken; [reflexivity | exact Hell]
          | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ]).
  assert (Hbr : has_type_branches G [TyN1] [TyList rho] [g]) by (apply TB_Cons; [exact Hg | apply TB_Nil]).
  assert (HcLs : forallb is_closed [TyList rho] = true) by (simpl; rewrite HcL; reflexivity).
  assert (Hd5L : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyList rho)) (TmMap FN1 v0 [g]) (TmInl TyOne (TyList rho) (TmMap TyOne TmUnit [g])))).
  { pose proof (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1] [TyList rho] [g] TmUnit
                  Hctx eq_refl eq_refl eq_refl HcLs eq_refl Hbr (T_Unit G Hctx)) as Hax.
    simpl in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hd5O : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [g]) TmUnit)).
  { pose proof (Ax_D5_One Intuitionistic G [TyN1] [TyList rho] [g]
                  Hctx eq_refl HcLs eq_refl Hbr) as Hax.
    apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hf_inl : has_type (TyOne :: G) (TmInl TyOne (TyList rho) (TmVar 0)) (TySum TyOne (TyList rho)))
    by (apply T_Inl; [exact HcL | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_inl Hd5O) as Hci; unfold tm_subst0 in Hci; simpl in Hci.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ (has_type_drop_list_step G rho ell Hrho Hell) (ipv_eq_trans _ _ _ _ _ _ Hd5L Hci)) as Hcs.
  assert (HbL : muIPV_nd G Delta (FmEq (TyList rho) (tm_subst0 (TmInl TyOne (TyList rho) TmUnit) (drop_list_step rho ell)) ell)).
  { unfold drop_list_step, tm_subst0; cbn [tm_subst scons]; rewrite tm_subst_TailList; cbn [tm_subst scons].
    replace (tm_subst (up_tm (scons (TmInl TyOne (TyList rho) TmUnit) TmVar)) (tm_shift (tm_shift ell)))
      with (tm_shift ell)
      by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    pose proof (Ax_D3_BetaL Intuitionistic G TyOne (TyList rho) (TyList rho) TmUnit (tm_shift ell) (TmTailList rho (TmVar 0))
                  HcL (T_Unit G Hctx)
                  (has_type_weaken G TyOne ell (TyList rho) eq_refl Hell)
                  (has_type_TailList (TyList rho :: G) rho (TmVar 0) Hrho
                     (T_Var (TyList rho :: G) 0 (TyList rho) (wf_ctx_cons (TyList rho) G HcL Hctx) eq_refl))) as Hax.
    unfold tm_subst0 in Hax; rewrite tm_subst_scons_shift in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hcand_eq : muIPV_nd G Delta (FmEq (TyList rho) (iter_step_cand FN1 (TyList rho) v0 (drop_list_step rho ell) ell) ell))
    by (unfold iter_step_cand; rewrite tm_ren_drop_list_step; eapply ipv_eq_trans; [exact Hcs | exact HbL]).
  assert (Hst_ty : has_type (ty_subst0 (TyList rho) FN1 :: G) (drop_list_step rho ell) (TyList rho))
    by (change (ty_subst0 (TyList rho) FN1) with (TySum TyOne (TyList rho)); apply has_type_drop_list_step; [exact Hrho | exact Hell]).
  assert (HI1 : muIPV_nd G Delta
    (FmImp (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 (TyList rho) v0 (drop_list_step rho ell) ell)) (TmNorm ell))
           (FmEq (TyList rho) (TmDropList rho ell TmZeroN1) (iter_step_cand FN1 (TyList rho) v0 (drop_list_step rho ell) ell))))
    by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G FN1 (TyList rho) (TyList rho) v0 (drop_list_step rho ell) ell eq_refl HcL Hv0 Hst_ty Hell)]).
  assert (Hfn : has_type (TyList rho :: G) (TmNorm (TmVar 0)) TyN1)
    by (apply (T_Norm _ _ (TyList rho)), T_Var; [apply wf_ctx_cons; [exact HcL | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfn Hcand_eq) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
  assert (Hcand_le : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 (TyList rho) v0 (drop_list_step rho ell) ell)) (TmNorm ell)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc | apply sub_refl_nd; [reflexivity | exact HDel | apply (T_Norm _ _ (TyList rho)); exact Hell]]).
  exact (ipv_eq_trans _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ HI1 Hcand_le) Hcand_eq).
Qed.

Lemma drop_list_succ_cond_nd : forall G Delta rho ell m,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList rho) ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub (TyList rho) (TyList rho) (TmDropList rho ell m) ell) ->
  muIPV_nd G Delta
    (FmEq (TyList rho) (TmDropList rho ell (TmSucc m)) (TmTailList rho (TmDropList rho ell m))).
Proof.
  intros G Delta rho ell m Hrho HDel Hell Hm Hr_sub.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  set (v0 := TmInr TyOne TyN1 m).
  assert (Hv0 : has_type G v0 (unfold_mu FN1)) by (apply T_Inr; [reflexivity | exact Hm]).
  set (r := TmDropList rho ell m).
  assert (Hr_t : has_type G r (TyList rho)) by (apply has_type_DropList; [exact Hrho | exact Hell | exact Hm]).
  set (g := TmDropList rho (tm_shift ell) (TmVar 0)).
  assert (Hg : has_type (TyN1 :: G) g (TyList rho))
    by (apply has_type_DropList;
          [ exact Hrho
          | apply has_type_weaken; [reflexivity | exact Hell]
          | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ]).
  assert (Hbr : has_type_branches G [TyN1] [TyList rho] [g]) by (apply TB_Cons; [exact Hg | apply TB_Nil]).
  assert (HcLs : forallb is_closed [TyList rho] = true) by (simpl; rewrite HcL; reflexivity).
  assert (Hd5R : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyList rho)) (TmMap FN1 v0 [g]) (TmInr TyOne (TyList rho) (TmMap (TyVar 0) m [g])))).
  { pose proof (Ax_D5_SumR Intuitionistic G TyOne (TyVar 0) [TyN1] [TyList rho] [g] m
                  Hctx eq_refl eq_refl eq_refl HcLs eq_refl Hbr Hm) as Hax.
    simpl in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hd5V : muIPV_nd G Delta (FmEq (TyList rho) (TmMap (TyVar 0) m [g]) r)).
  { pose proof (Ax_D5_Var Intuitionistic G [TyN1] [TyList rho] [g] 0 TyN1 (TyList rho) g m
                  Hctx eq_refl HcLs eq_refl Hbr eq_refl eq_refl eq_refl Hm) as Hax.
    unfold g in Hax; unfold tm_subst0 in Hax; rewrite tm_subst_DropList, tm_subst_scons_shift in Hax;
      cbn [tm_subst scons] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hf_inr : has_type (TyList rho :: G) (TmInr TyOne (TyList rho) (TmVar 0)) (TySum TyOne (TyList rho)))
    by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; [exact HcL | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_inr Hd5V) as Hci; unfold tm_subst0 in Hci; simpl in Hci.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ (has_type_drop_list_step G rho ell Hrho Hell) (ipv_eq_trans _ _ _ _ _ _ Hd5R Hci)) as Hcs.
  assert (HbR : muIPV_nd G Delta (FmEq (TyList rho) (tm_subst0 (TmInr TyOne (TyList rho) r) (drop_list_step rho ell)) (TmTailList rho r))).
  { unfold drop_list_step, tm_subst0; cbn [tm_subst scons]; rewrite tm_subst_TailList; cbn [tm_subst scons].
    replace (tm_subst (up_tm (scons (TmInr TyOne (TyList rho) r) TmVar)) (tm_shift (tm_shift ell)))
      with (tm_shift ell)
      by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    pose proof (Ax_D3_BetaR Intuitionistic G TyOne (TyList rho) (TyList rho) r (tm_shift ell) (TmTailList rho (TmVar 0))
                  eq_refl Hr_t
                  (has_type_weaken G TyOne ell (TyList rho) eq_refl Hell)
                  (has_type_TailList (TyList rho :: G) rho (TmVar 0) Hrho
                     (T_Var (TyList rho :: G) 0 (TyList rho) (wf_ctx_cons (TyList rho) G HcL Hctx) eq_refl))) as Hax.
    unfold tm_subst0 in Hax; rewrite tm_subst_TailList in Hax; cbn [tm_subst scons] in Hax;
      apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hcand_eq : muIPV_nd G Delta (FmEq (TyList rho) (iter_step_cand FN1 (TyList rho) v0 (drop_list_step rho ell) ell) (TmTailList rho r)))
    by (unfold iter_step_cand; rewrite tm_ren_drop_list_step; eapply ipv_eq_trans; [exact Hcs | exact HbR]).
  assert (Htl_sub : muIPV_nd G Delta (FmSub (TyList rho) (TyList rho) (TmTailList rho r) ell))
    by (eapply ipv_sub_trans; [apply tail_list_sub_nd; [exact Hrho | exact HDel | exact Hr_t] | exact Hr_sub]).
  assert (Hst_ty : has_type (ty_subst0 (TyList rho) FN1 :: G) (drop_list_step rho ell) (TyList rho))
    by (change (ty_subst0 (TyList rho) FN1) with (TySum TyOne (TyList rho)); apply has_type_drop_list_step; [exact Hrho | exact Hell]).
  assert (HI1 : muIPV_nd G Delta
    (FmImp (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 (TyList rho) v0 (drop_list_step rho ell) ell)) (TmNorm ell))
           (FmEq (TyList rho) (TmDropList rho ell (TmSucc m)) (iter_step_cand FN1 (TyList rho) v0 (drop_list_step rho ell) ell))))
    by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G FN1 (TyList rho) (TyList rho) v0 (drop_list_step rho ell) ell eq_refl HcL Hv0 Hst_ty Hell)]).
  assert (Hfn : has_type (TyList rho :: G) (TmNorm (TmVar 0)) TyN1)
    by (apply (T_Norm _ _ (TyList rho)), T_Var; [apply wf_ctx_cons; [exact HcL | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfn Hcand_eq) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
  assert (Hcand_le : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 (TyList rho) v0 (drop_list_step rho ell) ell)) (TmNorm ell)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc | eapply ipv_norm_mono; exact Htl_sub]).
  exact (ipv_eq_trans _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ HI1 Hcand_le) Hcand_eq).
Qed.

Local Opaque TmDropList.

Lemma drop_list_sub_nd : forall G Delta rho ell m,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList rho) ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub (TyList rho) (TyList rho) (TmDropList rho ell m) ell).
Proof.
  intros G Delta rho ell m Hrho HDel Hell Hm.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (ell1 := tm_shift ell).
  assert (Hell1 : has_type (TyN1 :: G) ell1 (TyList rho)) by (apply has_type_weaken; [reflexivity | exact Hell]).
  assert (Hv0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmSub (TyList rho) (TyList rho) (TmDropList rho ell1 (TmVar 0)) ell1).
  assert (Hwphi : wf_fm (TyN1 :: G) phi)
    by (unfold phi; apply WF_Sub; [apply has_type_DropList; [exact Hrho | exact Hell1 | exact Hv0] | exact Hell1]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 m phi)).
  { apply (ipv_n1_ind_nd G Delta m phi HDel Hm Hwphi (D0_Sub _ _ _ _)).
    - unfold phi, ell1, fm_subst0; cbn [fm_subst tm_subst scons];
        rewrite tm_subst_DropList, !tm_subst_scons_shift; cbn [tm_subst scons].
      eapply ipv_sub_eq_l;
        [ apply ipv_eq_sym, drop_list_zero_nd; [exact Hrho | exact HDel | exact Hell]
        | apply sub_refl_nd; [exact HcL | exact HDel | exact Hell] ].
    - set (G1 := TyN1 :: G).
      set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      replace (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi)
        with (FmSub (TyList rho) (TyList rho) (TmDropList rho ell1 (TmSucc (TmVar 0))) ell1).
      2: { unfold phi; cbn [fm_subst tm_subst scons]; rewrite tm_subst_DropList; cbn [tm_subst scons].
           replace (tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) ell1) with ell1
             by (symmetry; unfold ell1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           reflexivity. }
      assert (HIH : muIPV_nd G1 D1 phi) by (apply ND_Hyp; [exact Hc1 | exact HD1 | left; reflexivity]).
      pose proof (drop_list_succ_cond_nd G1 D1 rho ell1 (TmVar 0) Hrho HD1 Hell1 Hv0 HIH) as Hbeta.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hbeta |].
      eapply ipv_sub_trans;
        [ apply tail_list_sub_nd; [exact Hrho | exact HD1 | apply has_type_DropList; [exact Hrho | exact Hell1 | exact Hv0]]
        | exact HIH ]. }
  unfold phi, ell1, fm_subst0 in Hprv; cbn [fm_subst tm_subst scons] in Hprv;
    rewrite tm_subst_DropList, !tm_subst_scons_shift in Hprv; cbn [tm_subst scons] in Hprv;
    exact Hprv.
Qed.

Lemma drop_list_succ_nd : forall G Delta rho ell m,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList rho) ->
  has_type G m TyN1 ->
  muIPV_nd G Delta
    (FmEq (TyList rho) (TmDropList rho ell (TmSucc m)) (TmTailList rho (TmDropList rho ell m))).
Proof.
  intros G Delta rho ell m Hrho HDel Hell Hm.
  exact (drop_list_succ_cond_nd G Delta rho ell m Hrho HDel Hell Hm
           (drop_list_sub_nd G Delta rho ell m Hrho HDel Hell Hm)).
Qed.

Lemma drop_list_len_nd : forall G Delta rho ell m,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList rho) ->
  has_type G m TyN1 ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmListLen rho (TmDropList rho ell m)) (sub_N1_tm (TmListLen rho ell) m)).
Proof.
  intros G Delta rho ell m Hrho HDel Hell Hm.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (ell1 := tm_shift ell).
  assert (Hell1 : has_type (TyN1 :: G) ell1 (TyList rho)) by (apply has_type_weaken; [reflexivity | exact Hell]).
  assert (Hv0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmEq TyN1 (TmListLen rho (TmDropList rho ell1 (TmVar 0))) (sub_N1_tm (TmListLen rho ell1) (TmVar 0))).
  assert (Hwphi : wf_fm (TyN1 :: G) phi)
    by (unfold phi; apply WF_Eq;
          [ apply has_type_ListLen, has_type_DropList; [exact Hrho | exact Hell1 | exact Hv0]
          | apply has_type_sub_N1_tm; [apply has_type_ListLen; exact Hell1 | exact Hv0] ]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 m phi)).
  { apply (ipv_n1_ind_nd G Delta m phi HDel Hm Hwphi (D0_Eq _ _ _)).
    - unfold phi, ell1, fm_subst0; cbn [fm_subst tm_subst scons];
        rewrite !tm_subst_ListLen, !tm_subst_DropList, !tm_subst_sub_N1_tm, !tm_subst_ListLen, !tm_subst_scons_shift;
        cbn [tm_subst scons].
      assert (Hfl : has_type (TyList rho :: G) (TmListLen rho (TmVar 0)) TyN1)
        by (apply has_type_ListLen, T_Var; [apply wf_ctx_cons; [exact HcL | exact Hctx] | reflexivity]).
      pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfl (drop_list_zero_nd G Delta rho ell Hrho HDel Hell)) as Hc0;
        unfold tm_subst0 in Hc0; rewrite !tm_subst_ListLen in Hc0; cbn [tm_subst scons] in Hc0.
      eapply ipv_eq_trans;
        [ exact Hc0
        | apply ipv_eq_sym, sub_N1_zero_nd; [exact HDel | apply has_type_ListLen; exact Hell] ].
    - set (G1 := TyN1 :: G).
      set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      replace (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi)
        with (FmEq TyN1 (TmListLen rho (TmDropList rho ell1 (TmSucc (TmVar 0))))
                        (sub_N1_tm (TmListLen rho ell1) (TmSucc (TmVar 0)))).
      2: { unfold phi; cbn [fm_subst tm_subst scons];
             rewrite !tm_subst_ListLen, !tm_subst_DropList, !tm_subst_sub_N1_tm, !tm_subst_ListLen;
             cbn [tm_subst scons].
           replace (tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) ell1) with ell1
             by (symmetry; unfold ell1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           reflexivity. }
      assert (HIH : muIPV_nd G1 D1 phi) by (apply ND_Hyp; [exact Hc1 | exact HD1 | left; reflexivity]).
      assert (Hfl : has_type (TyList rho :: G1) (TmListLen rho (TmVar 0)) TyN1)
        by (apply has_type_ListLen, T_Var; [apply wf_ctx_cons; [exact HcL | exact Hc1] | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hfl (drop_list_succ_nd G1 D1 rho ell1 (TmVar 0) Hrho HD1 Hell1 Hv0)) as HL1;
        unfold tm_subst0 in HL1; rewrite !tm_subst_ListLen in HL1; cbn [tm_subst scons] in HL1.
      pose proof (tail_list_len_nd G1 D1 rho (TmDropList rho ell1 (TmVar 0)) Hrho HD1
                    (has_type_DropList _ _ _ _ Hrho Hell1 Hv0)) as HL2.
      assert (Hfp : has_type (TyN1 :: G1) (TmPredN1 (TmVar 0)) TyN1)
        by (apply has_type_PredN1, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hfp HIH) as HL3;
        unfold tm_subst0 in HL3; rewrite !tm_subst_PredN1 in HL3; cbn [tm_subst scons] in HL3.
      pose proof (sub_N1_succ_nd G1 D1 (TmListLen rho ell1) (TmVar 0) HD1
                    (has_type_ListLen _ _ _ Hell1) Hv0) as HR.
      eapply ipv_eq_trans; [exact HL1 | eapply ipv_eq_trans; [exact HL2 | eapply ipv_eq_trans; [exact HL3 | apply ipv_eq_sym; exact HR]]]. }
  unfold phi, ell1, fm_subst0 in Hprv; cbn [fm_subst tm_subst scons] in Hprv;
    rewrite !tm_subst_ListLen, !tm_subst_DropList, !tm_subst_sub_N1_tm, !tm_subst_ListLen, !tm_subst_scons_shift in Hprv;
    cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

Lemma drop_list_at_len_nd : forall G Delta rho ell,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList rho) ->
  muIPV_nd G Delta (FmEq (TyList rho) (TmDropList rho ell (TmListLen rho ell)) (TmNil rho)).
Proof.
  intros G Delta rho ell Hrho HDel Hell.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  set (cur := TmDropList rho ell (TmListLen rho ell)).
  assert (Hcur : has_type G cur (TyList rho))
    by (apply has_type_DropList; [exact Hrho | exact Hell | apply has_type_ListLen; exact Hell]).
  set (Goal := FmEq (TyList rho) cur (TmNil rho)).
  assert (HwGoal : wf_fm G Goal)
    by (apply WF_Eq; [exact Hcur | apply has_type_Nil; [exact Hrho | exact Hctx]]).
  apply (ipv_list_exhaust_nd G Delta rho cur Goal Hrho HDel Hcur HwGoal).
  - apply ND_Hyp; [exact Hctx | constructor; [exact HwGoal | exact HDel] | left; reflexivity].
  - set (G2 := TyList rho :: rho :: G).
    assert (Hc2 : wf_ctx G2 = true)
      by (apply wf_ctx_cons; [exact HcL | apply wf_ctx_cons; [exact Hrho | exact Hctx]]).
    set (ell2 := tm_shift (tm_shift ell)).
    assert (Hell2 : has_type G2 ell2 (TyList rho))
      by (apply has_type_weaken; [exact HcL | apply has_type_weaken; [exact Hrho | exact Hell]]).
    assert (Ha0 : has_type G2 (TmVar 1) rho) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hw' : has_type G2 (TmVar 0) (TyList rho)) by (apply T_Var; [exact Hc2 | reflexivity]).
    set (cur2 := tm_shift (tm_shift cur)).
    assert (Hcur2 : has_type G2 cur2 (TyList rho))
      by (apply has_type_weaken; [exact HcL | apply has_type_weaken; [exact Hrho | exact Hcur]]).
    set (D2 := FmEq (TyList rho) cur2 (TmCons rho (TmVar 1) (TmVar 0))
               :: FmSub rho (TyList rho) (TmVar 1) cur2
               :: FmSub (TyList rho) (TyList rho) (TmVar 0) cur2
               :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [apply WF_Eq; [exact Hcur2 | apply has_type_Cons; [exact Ha0 | exact Hw']] |].
      constructor; [apply WF_Sub; [exact Ha0 | exact Hcur2] |].
      constructor; [apply WF_Sub; [exact Hw' | exact Hcur2] |].
      apply Forall_map_fm_shift; [exact HcL | apply Forall_map_fm_shift; [exact Hrho | exact HDel]]. }
    apply ND_BotE;
      [ apply wf_fm_weaken; [exact HcL | apply wf_fm_weaken; [exact Hrho | exact HwGoal]] |].
    assert (Hcur2_eq : cur2 = TmDropList rho ell2 (TmListLen rho ell2))
      by (unfold cur2, cur, ell2, tm_shift; rewrite !tm_ren_DropList, !tm_ren_ListLen; reflexivity).
    pose proof (drop_list_len_nd G2 D2 rho ell2 (TmListLen rho ell2) Hrho HD2 Hell2
                  (has_type_ListLen _ _ _ Hell2)) as Hlen1.
    rewrite <- Hcur2_eq in Hlen1.
    pose proof (sub_N1_diag_nd G2 D2 (TmListLen rho ell2) HD2 (has_type_ListLen _ _ _ Hell2)) as Hdiag.
    assert (Hlen_cur0 : muIPV_nd G2 D2 (FmEq TyN1 (TmListLen rho cur2) TmZeroN1))
      by (eapply ipv_eq_trans; [exact Hlen1 | exact Hdiag]).
    assert (Hfl : has_type (TyList rho :: G2) (TmListLen rho (TmVar 0)) TyN1)
      by (apply has_type_ListLen, T_Var; [apply wf_ctx_cons; [exact HcL | exact Hc2] | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfl (ND_Hyp _ _ G2 D2 _ Hc2 HD2 (or_introl eq_refl))) as Hlc1;
      unfold tm_subst0 in Hlc1; rewrite !tm_subst_ListLen in Hlc1; cbn [tm_subst scons] in Hlc1; rewrite ?tm_subst_Cons in Hlc1; cbn [tm_subst scons] in Hlc1.
    pose proof (list_len_cons_nd G2 D2 rho (TmVar 1) (TmVar 0) HD2 Ha0 Hw') as Hlc2.
    assert (H0_eq_S : muIPV_nd G2 D2 (FmEq TyN1 TmZeroN1 (TmSucc (TmListLen rho (TmVar 0)))))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hlen_cur0 | eapply ipv_eq_trans; [exact Hlc1 | exact Hlc2]]).
    exact (ND_ImpE _ _ _ _ _ _ (zero_neq_succ_nd G2 D2 (TmListLen rho (TmVar 0)) HD2 (has_type_ListLen _ _ _ Hw')) H0_eq_S).
Qed.

(** Constructive reverse-step witness for [\mathsf{TmDropList}]:
    For any [k \sqsubseteq |\ell|], EITHER
    (1) [\mathsf{S}(k) \sqsubseteq |\ell|] and there exists [a \sqsubseteq \ell] such that
        [\mathsf{cons}_\rho(a, \mathsf{prev}) \sqsubseteq \ell] and [\mathsf{cur} = \mathsf{cons}_\rho(a, \mathsf{prev})], OR
    (2) [\mathsf{cur} = \mathsf{prev}],
    where [\mathsf{prev} := \mathsf{TmDropList}\;\rho\;\ell\;(|\ell| - k)]
      and [\mathsf{cur}  := \mathsf{TmDropList}\;\rho\;\ell\;(|\ell| - \mathsf{S}(k))]. *)
Lemma drop_list_rev_step_or_nd : forall G Delta rho ell k,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList rho) ->
  has_type G k TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 k (TmListLen rho ell)) ->
  muIPV_nd G Delta
    (FmOr
      (FmExists rho
        (FmAnd
          (FmSub (TyList rho) (TyList rho)
            (TmCons rho (TmVar 0) (tm_shift (TmDropList rho ell (sub_N1_tm (TmListLen rho ell) k))))
            (tm_shift ell))
          (FmEq (TyList rho)
            (tm_shift (TmDropList rho ell (sub_N1_tm (TmListLen rho ell) (TmSucc k))))
            (TmCons rho (TmVar 0) (tm_shift (TmDropList rho ell (sub_N1_tm (TmListLen rho ell) k)))))))
      (FmEq (TyList rho)
        (TmDropList rho ell (sub_N1_tm (TmListLen rho ell) (TmSucc k)))
        (TmDropList rho ell (sub_N1_tm (TmListLen rho ell) k)))).
Proof.
  intros G Delta rho ell k Hrho HDel Hell Hk Hk_le.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  set (L := TmListLen rho ell).
  assert (HL : has_type G L TyN1) by (apply has_type_ListLen; exact Hell).
  set (prev := TmDropList rho ell (sub_N1_tm L k)).
  set (cur := TmDropList rho ell (sub_N1_tm L (TmSucc k))).
  assert (Hprev : has_type G prev (TyList rho))
    by (apply has_type_DropList; [exact Hrho | exact Hell | apply has_type_sub_N1_tm; [exact HL | exact Hk]]).
  assert (Hcur : has_type G cur (TyList rho))
    by (apply has_type_DropList; [exact Hrho | exact Hell | apply has_type_sub_N1_tm; [exact HL | apply has_type_Succ; exact Hk]]).
  set (ExF := FmExists rho
    (FmAnd
      (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 0) (tm_shift prev)) (tm_shift ell))
      (FmEq (TyList rho) (tm_shift cur) (TmCons rho (TmVar 0) (tm_shift prev))))).
  assert (HwExBody : wf_fm (rho :: G)
    (FmAnd
      (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 0) (tm_shift prev)) (tm_shift ell))
      (FmEq (TyList rho) (tm_shift cur) (TmCons rho (TmVar 0) (tm_shift prev))))).
  { assert (Hcr : wf_ctx (rho :: G) = true) by (apply wf_ctx_cons; [exact Hrho | exact Hctx]).
    assert (Hc_tm : has_type (rho :: G) (TmCons rho (TmVar 0) (tm_shift prev)) (TyList rho))
      by (apply has_type_Cons; [apply T_Var; [exact Hcr | reflexivity] | apply has_type_weaken; [exact Hrho | exact Hprev]]).
    apply WF_And;
      [ apply WF_Sub; [exact Hc_tm | apply has_type_weaken; [exact Hrho | exact Hell]]
      | apply WF_Eq; [apply has_type_weaken; [exact Hrho | exact Hcur] | exact Hc_tm] ]. }
  assert (HwExF : wf_fm G ExF) by (apply WF_Exists; [exact Hrho | exact HwExBody]).
  set (EqF := FmEq (TyList rho) cur prev).
  assert (HwEqF : wf_fm G EqF) by (apply WF_Eq; [exact Hcur | exact Hprev]).
  (* Split via n1_le_eq_or_succ_le_prv: k = L \/ S k \sqsubseteq L *)
  pose proof (ipv_inst1 G Delta TyN1 L _ HDel HL n1_le_eq_or_succ_le_prv) as Hall.
  rewrite fm_subst_BForallSub in Hall; cbn [fm_subst] in Hall; rewrite ?tm_subst_Succ_local in Hall; cbn [tm_subst up_tm scons] in Hall.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 k L _ Hk HL Hall Hk_le) as Hor_k;
    unfold fm_subst0 in Hor_k; cbn [fm_subst] in Hor_k; rewrite ?tm_subst_Succ_local in Hor_k;
    cbn [tm_subst scons] in Hor_k; rewrite !tm_subst_scons_shift in Hor_k.
  eapply ND_OrE; [exact Hor_k | |].
  - (* Case k = L: both sub_N1_tm L k and sub_N1_tm L (S k) equal 0, so cur = prev! *)
    set (D1 := FmEq TyN1 k L :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hk | exact HL] | exact HDel]).
    apply ND_OrI2; [exact HwExF |].
    assert (Hkeq : muIPV_nd G D1 (FmEq TyN1 k L)) by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    assert (Hfs : has_type (TyN1 :: G) (sub_N1_tm (tm_shift L) (TmVar 0)) TyN1)
      by (apply has_type_sub_N1_tm; [apply has_type_weaken; [reflexivity | exact HL] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfs Hkeq) as Hsub_c;
      unfold tm_subst0 in Hsub_c; rewrite !tm_subst_sub_N1_tm, !tm_subst_scons_shift in Hsub_c; cbn [tm_subst scons] in Hsub_c.
    assert (Hsub0 : muIPV_nd G D1 (FmEq TyN1 (sub_N1_tm L k) TmZeroN1))
      by (eapply ipv_eq_trans; [exact Hsub_c | apply sub_N1_diag_nd; [exact HD1 | exact HL]]).
    pose proof (sub_N1_succ_nd G D1 L k HD1 HL Hk) as Hsub_sk1.
    assert (Hfp : has_type (TyN1 :: G) (TmPredN1 (TmVar 0)) TyN1)
      by (apply has_type_PredN1, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfp Hsub0) as Hpred_c;
      unfold tm_subst0 in Hpred_c; rewrite !tm_subst_PredN1 in Hpred_c; cbn [tm_subst scons] in Hpred_c.
    assert (Hsub_sk0 : muIPV_nd G D1 (FmEq TyN1 (sub_N1_tm L (TmSucc k)) TmZeroN1))
      by (eapply ipv_eq_trans; [exact Hsub_sk1 | eapply ipv_eq_trans; [exact Hpred_c | apply pred_zero_eq_nd; [exact Hctx | exact HD1]]]).
    assert (Hidx_eq : muIPV_nd G D1 (FmEq TyN1 (sub_N1_tm L (TmSucc k)) (sub_N1_tm L k)))
      by (eapply ipv_eq_trans; [exact Hsub_sk0 | apply ipv_eq_sym; exact Hsub0]).
    assert (Hfd : has_type (TyN1 :: G) (TmDropList rho (tm_shift ell) (TmVar 0)) (TyList rho))
      by (apply has_type_DropList; [exact Hrho | apply has_type_weaken; [reflexivity | exact Hell] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfd Hidx_eq) as Hdr_c;
      unfold tm_subst0 in Hdr_c; rewrite !tm_subst_DropList, !tm_subst_scons_shift in Hdr_c; cbn [tm_subst scons] in Hdr_c.
    exact Hdr_c.
  - (* Case S k \sqsubseteq L: exhaust cur via ipv_list_exhaust_nd! *)
    set (D1 := FmSub TyN1 TyN1 (TmSucc k) L :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Sub; [apply has_type_Succ; exact Hk | exact HL] | exact HDel]).
    apply ND_OrI1; [exact HwEqF |].
    assert (Hsk_le : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmSucc k) L))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    (* Key identities: L - k = S (L - S k), so prev = TmTailList rho cur, and |cur| = L - S k *)
    pose proof (sub_N1_succ_step_nd G D1 L k HD1 HL Hk Hsk_le) as Hsub_step.
    assert (Hfd : has_type (TyN1 :: G) (TmDropList rho (tm_shift ell) (TmVar 0)) (TyList rho))
      by (apply has_type_DropList; [exact Hrho | apply has_type_weaken; [reflexivity | exact Hell] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfd Hsub_step) as Hprev_c1;
      unfold tm_subst0 in Hprev_c1; rewrite !tm_subst_DropList, !tm_subst_scons_shift in Hprev_c1; cbn [tm_subst scons] in Hprev_c1.
    pose proof (drop_list_succ_nd G D1 rho ell (sub_N1_tm L (TmSucc k)) Hrho HD1 Hell
                  (has_type_sub_N1_tm _ _ _ HL (has_type_Succ _ _ Hk))) as Hprev_c2.
    assert (Hprev_eq_tl : muIPV_nd G D1 (FmEq (TyList rho) prev (TmTailList rho cur)))
      by (eapply ipv_eq_trans; [exact Hprev_c1 | exact Hprev_c2]).
    pose proof (drop_list_sub_nd G D1 rho ell (sub_N1_tm L (TmSucc k)) Hrho HD1 Hell
                  (has_type_sub_N1_tm _ _ _ HL (has_type_Succ _ _ Hk))) as Hcur_sub_ell.
    (* Also S (L - S k) = L - k \sqsubseteq L, so cur <> []! *)
    pose proof (sub_N1_le_nd G D1 L k HD1 HL Hk) as Hsub_k_le_L.
    assert (Hsm'_le_L : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmSucc (sub_N1_tm L (TmSucc k))) L))
      by (eapply ipv_sub_eq_l; [exact Hsub_step | exact Hsub_k_le_L]).
    apply (ipv_list_exhaust_nd G D1 rho cur ExF Hrho HD1 Hcur HwExF).
    + (* cur = [] => |cur| = 0 => L - S k = 0 => le_N1_tm L (L - S k) = TmTrue => L \sqsubseteq L - S k, contradicting S(L - S k) \sqsubseteq L! *)
      set (Hwc0 := WF_Eq G (TyList rho) cur (TmNil rho) Hcur (has_type_Nil G rho Hrho Hctx)).
      set (D2 := FmEq (TyList rho) cur (TmNil rho) :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Hwc0 | exact HD1]).
      apply ND_BotE; [exact HwExF |].
      assert (Hfl : has_type (TyList rho :: G) (TmListLen rho (TmVar 0)) TyN1)
        by (apply has_type_ListLen, T_Var; [apply wf_ctx_cons; [exact HcL | exact Hctx] | reflexivity]).
      pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hfl (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Hlc0;
        unfold tm_subst0 in Hlc0; rewrite !tm_subst_ListLen in Hlc0; cbn [tm_subst scons] in Hlc0; rewrite ?tm_subst_Nil in Hlc0.
      pose proof (list_len_nil_nd G D2 rho Hrho Hctx HD2) as Hln0.
      pose proof (drop_list_len_nd G D2 rho ell (sub_N1_tm L (TmSucc k)) Hrho HD2 Hell
                    (has_type_sub_N1_tm _ _ _ HL (has_type_Succ _ _ Hk))) as Hdl_m'.
      set (m' := sub_N1_tm L (TmSucc k)).
      assert (Hm'_t : has_type G m' TyN1)
        by (apply has_type_sub_N1_tm; [exact HL | apply has_type_Succ; exact Hk]).
      pose proof (sub_N1_succ_step_nd G D2 L m' HD2 HL Hm'_t
                    (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwc0 Hsm'_le_L)) as Hcur_len_succ.
      assert (H0_eq_S : muIPV_nd G D2 (FmEq TyN1 TmZeroN1 (TmSucc (sub_N1_tm L (TmSucc m')))))
        by (eapply ipv_eq_trans;
              [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hlc0 | exact Hln0]
              | eapply ipv_eq_trans; [exact Hdl_m' | exact Hcur_len_succ] ]).
      exact (ND_ImpE _ _ _ _ _ _
               (zero_neq_succ_nd G D2 (sub_N1_tm L (TmSucc m')) HD2
                  (has_type_sub_N1_tm _ _ _ HL (has_type_Succ _ _ Hm'_t)))
               H0_eq_S).
    + (* cur = a :: w' in G2 := TyList rho :: rho :: G *)
      set (G2 := TyList rho :: rho :: G).
      assert (Hc2 : wf_ctx G2 = true)
        by (apply wf_ctx_cons; [exact HcL | apply wf_ctx_cons; [exact Hrho | exact Hctx]]).
      assert (Ha0 : has_type G2 (TmVar 1) rho) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hw' : has_type G2 (TmVar 0) (TyList rho)) by (apply T_Var; [exact Hc2 | reflexivity]).
      set (ell2 := tm_shift (tm_shift ell)).
      set (prev2 := tm_shift (tm_shift prev)).
      set (cur2 := tm_shift (tm_shift cur)).
      assert (Hell2 : has_type G2 ell2 (TyList rho))
        by (apply has_type_weaken; [exact HcL | apply has_type_weaken; [exact Hrho | exact Hell]]).
      assert (Hprev2 : has_type G2 prev2 (TyList rho))
        by (apply has_type_weaken; [exact HcL | apply has_type_weaken; [exact Hrho | exact Hprev]]).
      assert (Hcur2 : has_type G2 cur2 (TyList rho))
        by (apply has_type_weaken; [exact HcL | apply has_type_weaken; [exact Hrho | exact Hcur]]).
      set (D2 := FmEq (TyList rho) cur2 (TmCons rho (TmVar 1) (TmVar 0))
                 :: FmSub rho (TyList rho) (TmVar 1) cur2
                 :: FmSub (TyList rho) (TyList rho) (TmVar 0) cur2
                 :: map fm_shift (map fm_shift D1)).
      assert (HD2 : Forall (wf_fm G2) D2).
      { constructor; [apply WF_Eq; [exact Hcur2 | apply has_type_Cons; [exact Ha0 | exact Hw']] |].
        constructor; [apply WF_Sub; [exact Ha0 | exact Hcur2] |].
        constructor; [apply WF_Sub; [exact Hw' | exact Hcur2] |].
        apply Forall_map_fm_shift; [exact HcL | apply Forall_map_fm_shift; [exact Hrho | exact HD1]]. }
      assert (Hcur_eq_cons : muIPV_nd G2 D2 (FmEq (TyList rho) cur2 (TmCons rho (TmVar 1) (TmVar 0))))
        by (apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity]).
      (* Lift Hprev_eq_tl and Hcur_sub_ell into G2, D2 *)
      pose proof (ND_Weak _ _ _ _ (TyList rho) _ HcL (ND_Weak _ _ _ _ rho _ Hrho Hprev_eq_tl)) as Hptl_w.
      assert (Hptl2 : muIPV_nd G2 D2 (FmEq (TyList rho) prev2 (TmTailList rho cur2))).
      { unfold fm_shift in Hptl_w; cbn [fm_ren] in Hptl_w; rewrite tm_ren_TailList in Hptl_w.
        apply ND_WeakHyp with (Delta1 := map fm_shift (map fm_shift D1));
          [exact HD2 | intros f Hf; right; right; right; exact Hf | exact Hptl_w]. }
      pose proof (ND_Weak _ _ _ _ (TyList rho) _ HcL (ND_Weak _ _ _ _ rho _ Hrho Hcur_sub_ell)) as Hcsub_w.
      assert (Hcsub2 : muIPV_nd G2 D2 (FmSub (TyList rho) (TyList rho) cur2 ell2)).
      { unfold fm_shift in Hcsub_w; cbn [fm_ren] in Hcsub_w.
        apply ND_WeakHyp with (Delta1 := map fm_shift (map fm_shift D1));
          [exact HD2 | intros f Hf; right; right; right; exact Hf | exact Hcsub_w]. }
      (* From cur2 = a0 :: w', TmTailList rho cur2 = w', so prev2 = w', hence cur2 = a0 :: prev2! *)
      assert (Hft : has_type (TyList rho :: G2) (TmTailList rho (TmVar 0)) (TyList rho))
        by (apply has_type_TailList; [exact Hrho | apply T_Var; [apply wf_ctx_cons; [exact HcL | exact Hc2] | reflexivity]]).
      pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hft Hcur_eq_cons) as Htl_c;
        unfold tm_subst0 in Htl_c; rewrite !tm_subst_TailList in Htl_c; cbn [tm_subst scons] in Htl_c; rewrite ?tm_subst_Cons in Htl_c; cbn [tm_subst scons] in Htl_c.
      pose proof (tail_list_cons_nd G2 D2 rho (TmVar 1) (TmVar 0) Hrho HD2 Ha0 Hw') as Htl_b.
      assert (Hprev2_eq_w' : muIPV_nd G2 D2 (FmEq (TyList rho) prev2 (TmVar 0)))
        by (eapply ipv_eq_trans; [exact Hptl2 | eapply ipv_eq_trans; [exact Htl_c | exact Htl_b]]).
      assert (Hfc : has_type (TyList rho :: G2) (TmCons rho (TmVar 2) (TmVar 0)) (TyList rho))
        by (apply has_type_Cons;
              [ apply T_Var; [apply wf_ctx_cons; [exact HcL | exact Hc2] | reflexivity]
              | apply T_Var; [apply wf_ctx_cons; [exact HcL | exact Hc2] | reflexivity] ]).
      pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfc (ipv_eq_sym _ _ _ _ _ Hprev2_eq_w')) as Hcons_c;
        unfold tm_subst0 in Hcons_c; rewrite ?tm_subst_Cons in Hcons_c; cbn [tm_subst scons] in Hcons_c.
      assert (Hcur2_eq_ap : muIPV_nd G2 D2 (FmEq (TyList rho) cur2 (TmCons rho (TmVar 1) prev2)))
        by (eapply ipv_eq_trans; [exact Hcur_eq_cons | exact Hcons_c]).
      assert (Hap_sub_ell2 : muIPV_nd G2 D2 (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 1) prev2) ell2))
        by (eapply ipv_sub_eq_l; [exact Hcur2_eq_ap | exact Hcsub2]).
      (* Witness ExF shifted into G2 at t := TmVar 1! *)
      replace (fm_shift (fm_shift ExF)) with
        (FmExists rho
          (FmAnd
            (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 0) (tm_shift prev2)) (tm_shift ell2))
            (FmEq (TyList rho) (tm_shift cur2) (TmCons rho (TmVar 0) (tm_shift prev2))))).
      2: { assert (Hsh3 : forall x, tm_ren (up_ren S) (tm_ren (up_ren S) (tm_shift x)) = tm_shift (tm_shift (tm_shift x)))
             by (intro x; unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro j; reflexivity).
           unfold ExF, prev2, cur2, ell2, fm_shift; cbn [fm_ren]; rewrite !tm_ren_Cons; cbn [tm_ren up_ren];
             rewrite !Hsh3; reflexivity. }
      assert (HwExBody2 : wf_fm (rho :: G2)
        (FmAnd
          (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 0) (tm_shift prev2)) (tm_shift ell2))
          (FmEq (TyList rho) (tm_shift cur2) (TmCons rho (TmVar 0) (tm_shift prev2))))).
      { assert (Hcr2 : wf_ctx (rho :: G2) = true) by (apply wf_ctx_cons; [exact Hrho | exact Hc2]).
        assert (Hc_tm2 : has_type (rho :: G2) (TmCons rho (TmVar 0) (tm_shift prev2)) (TyList rho))
          by (apply has_type_Cons; [apply T_Var; [exact Hcr2 | reflexivity] | apply has_type_weaken; [exact Hrho | exact Hprev2]]).
        apply WF_And;
          [ apply WF_Sub; [exact Hc_tm2 | apply has_type_weaken; [exact Hrho | exact Hell2]]
          | apply WF_Eq; [apply has_type_weaken; [exact Hrho | exact Hcur2] | exact Hc_tm2] ]. }
      apply ND_ExistsI with (t := TmVar 1); [exact HwExBody2 | exact Ha0 |].
      unfold fm_subst0; cbn [fm_subst]; rewrite !tm_subst_Cons, !tm_subst_scons_shift; cbn [tm_subst scons].
      exact (ND_AndI _ _ _ _ _ _ Hap_sub_ell2 Hcur2_eq_ap).
Qed.

(** Bounded list induction for [\hat{\Sigma}^\prec_{S i}] formulas in [\mu\hat{T}^{S i}_2]
    via [\mathsf{TmDropList}] and [\hat{\Sigma}^\prec_{S i}\text{-}\mathsf{LIND}]! *)
Lemma muHatTi2_strict_list_ind : forall i G Delta rho ell phi,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList rho) ->
  wf_fm (TyList rho :: G) phi ->
  is_HatSigmaPrec (S i) phi ->
  muHatTi2_nd (S i) G
    (FmSub (TyList rho) (TyList rho) (TmNil rho) ell :: Delta)
    (fm_subst0 (TmNil rho) phi) ->
  muHatTi2_nd (S i) (TyList rho :: rho :: G)
    (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 1) (TmVar 0)) (tm_shift (tm_shift ell))
     :: fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta))
    (fm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))) phi) ->
  muHatTi2_nd (S i) G Delta (fm_subst0 ell phi).
Proof.
  intros i G Delta rho ell phi Hrho HDel Hell Hwphi Hhat Hbase Hstep.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  set (L := TmListLen rho ell).
  assert (HL : has_type G L TyN1) by (apply has_type_ListLen; exact Hell).
  (* Define psi_drop(k) := phi[TmDropList rho ell (|ell| - k)] in TyN1 :: G *)
  set (ell1 := tm_shift ell).
  set (L1 := tm_shift L).
  set (drop_k := TmDropList rho ell1 (sub_N1_tm L1 (TmVar 0))).
  assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hell1 : has_type (TyN1 :: G) ell1 (TyList rho)) by (apply has_type_weaken; [reflexivity | exact Hell]).
  assert (HL1 : has_type (TyN1 :: G) L1 TyN1) by (apply has_type_weaken; [reflexivity | exact HL]).
  assert (Hk0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
  assert (Hdrop_k : has_type (TyN1 :: G) drop_k (TyList rho))
    by (apply has_type_DropList; [exact Hrho | exact Hell1 | apply has_type_sub_N1_tm; [exact HL1 | exact Hk0]]).
  set (psi := fm_subst (scons drop_k (fun j => TmVar (S j))) phi).
  assert (Hwpsi : wf_fm (TyN1 :: G) psi).
  { unfold psi; apply (wf_fm_subst (TyList rho :: G) (TyN1 :: G) _ phi Hwphi Hc1).
    intros [|j] s Hs; simpl in Hs; [inversion Hs; subst; exact Hdrop_k | apply T_Var; [exact Hc1 | exact Hs]]. }
  assert (Hhat_psi : is_HatSigmaPrec (S i) psi)
    by (unfold psi; exact (proj1 is_HatPH_subst (S i) phi Hhat _)).
  assert (Hpsi_sub0 : forall t,
    fm_subst0 t psi = fm_subst0 (TmDropList rho ell (sub_N1_tm L t)) phi).
  { intro t; unfold psi, drop_k, ell1, L1, fm_subst0; rewrite fm_subst_comp.
    apply fm_subst_ext; intros [|j]; cbn [scons];
      [ rewrite tm_subst_DropList, tm_subst_sub_N1_tm, !tm_subst_scons_shift; cbn [tm_subst scons]; reflexivity
      | reflexivity ]. }
  (* Derive LIND_fm psi L in muHatTi2_nd (S i) G Delta via cl_dyadic_ind_to_lind_nd! *)
  assert (Hlind : muHatTi2_nd (S i) G Delta (LIND_fm psi L)).
  { apply (cl_dyadic_ind_to_lind_nd (muHatTi2_axiom (S i)) (muHatTi2_axiom_wf (S i)) (@Ax_HatTi2_Base (S i))
             G Delta L psi HDel HL Hwpsi).
    apply ND_Ax; [exact HDel |].
    apply Ax_HatTi2_Ind;
      [ apply has_type_Tal2Bin; exact HL
      | apply wf_fm_phi_tilde_dyadic; [exact HL | exact Hwpsi]
      | unfold phi_tilde_dyadic; exact (proj1 is_HatPH_subst (S i) psi Hhat_psi _) ]. }
  (* Package Hstep as a universally quantified formula in G, Delta *)
  assert (Hstep_all : muHatTi2_nd (S i) G Delta
    (FmForall rho
      (FmForall (TyList rho)
        (FmImp (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 1) (TmVar 0)) (tm_shift (tm_shift ell)))
          (FmImp (fm_ren (up_ren S) phi)
                 (fm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))) phi)))))).
  { assert (Hc2 : wf_ctx (TyList rho :: rho :: G) = true)
      by (apply wf_ctx_cons; [exact HcL | apply wf_ctx_cons; [exact Hrho | exact Hctx]]).
    assert (Hw_s1 : wf_fm (TyList rho :: rho :: G)
      (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 1) (TmVar 0)) (tm_shift (tm_shift ell))))
      by (apply WF_Sub;
            [ apply has_type_Cons; [apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]]
            | apply has_type_weaken; [exact HcL | apply has_type_weaken; [exact Hrho | exact Hell]] ]).
    assert (Hw_s2 : wf_fm (TyList rho :: rho :: G) (fm_ren (up_ren S) phi))
      by (apply (wf_fm_ren (TyList rho :: G) (TyList rho :: rho :: G) (up_ren S) phi Hwphi Hc2);
          intros [|j] ty Hj; exact Hj).
    assert (HD_sh1 : Forall (wf_fm (rho :: G)) (map fm_shift Delta))
      by (apply Forall_map_fm_shift; [exact Hrho | exact HDel]).
    apply (ND_ForallI _ _ G Delta rho _ Hrho Hctx HDel).
    apply (ND_ForallI _ _ (rho :: G) (map fm_shift Delta) (TyList rho) _ HcL
             (wf_ctx_cons rho G Hrho Hctx) HD_sh1).
    apply ND_ImpI; [exact Hw_s1 |].
    apply ND_ImpI; [exact Hw_s2 |].
    apply ND_WeakHyp with (Delta1 := FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 1) (TmVar 0)) (tm_shift (tm_shift ell))
                                     :: fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta));
      [ constructor; [exact Hw_s2 | constructor; [exact Hw_s1 | apply Forall_map_fm_shift; [exact HcL | exact HD_sh1]]]
      | intros f [Hf | [Hf | Hf]]; [right; left; exact Hf | left; exact Hf | right; right; exact Hf]
      | exact Hstep ]. }
  (* 1. Base case of LIND: psi[0] = phi[TmDropList rho ell (L - 0)] *)
  assert (Hpsi0 : muHatTi2_nd (S i) G Delta (fm_subst0 TmZeroN1 psi)).
  { rewrite Hpsi_sub0.
    assert (Hnil_sub : muHatTi2_nd (S i) G Delta (FmSub (TyList rho) (TyList rho) (TmNil rho) ell)).
    { apply (cl_from_muIPV_nd (muHatTi2_axiom (S i)) (muHatTi2_axiom_wf (S i)) (@Ax_HatTi2_Base (S i)) G Delta _ HDel).
      eapply ipv_sub_eq_l;
        [ apply drop_list_at_len_nd; [exact Hrho | exact HDel | exact Hell]
        | apply drop_list_sub_nd; [exact Hrho | exact HDel | exact Hell | exact HL] ]. }
    pose proof (ND_ImpE _ _ _ _ _ _
                  (ND_ImpI _ _ _ _ _ _ (WF_Sub _ _ _ _ _ (has_type_Nil _ _ Hrho Hctx) Hell) Hbase)
                  Hnil_sub) as Hphi_nil.
    assert (Heq_nil : muIPV_nd G Delta (FmEq (TyList rho) (TmNil rho) (TmDropList rho ell (sub_N1_tm L TmZeroN1)))).
    { pose proof (sub_N1_zero_nd G Delta L HDel HL) as Hz.
      assert (Hfd : has_type (TyN1 :: G) (TmDropList rho ell1 (TmVar 0)) (TyList rho))
        by (apply has_type_DropList; [exact Hrho | exact Hell1 | exact Hk0]).
      pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfd (ipv_eq_sym _ _ _ _ _ Hz)) as Hdc;
        unfold ell1, tm_subst0 in Hdc; rewrite !tm_subst_DropList, !tm_subst_scons_shift in Hdc; cbn [tm_subst scons] in Hdc.
      exact (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_sym _ _ _ _ _ (drop_list_at_len_nd G Delta rho ell Hrho HDel Hell)) Hdc). }
    exact (ND_EqE _ _ G Delta (TyList rho) _ _ phi Hwphi
             (cl_from_muIPV_nd _ (muHatTi2_axiom_wf (S i)) (@Ax_HatTi2_Base (S i)) G Delta _ HDel Heq_nil)
             Hphi_nil). }
  (* 2. Step case of LIND: forall k \sqsubseteq L, psi[k] -> psi[S k] *)
  assert (Hpsi_step : muHatTi2_nd (S i) G Delta
    (FmBForallSub TyN1 TyN1 L
      (FmImp psi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) psi)))).
  { apply (nd_bforall_sub_intro Classical _ (muHatTi2_axiom_wf (S i)) G Delta TyN1 TyN1 L _ eq_refl HL HDel).
    set (G1 := TyN1 :: G).
    set (D1 := FmSub TyN1 TyN1 (TmVar 0) L1 :: map fm_shift Delta).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [exact Hk0 | exact HL1] | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
    apply ND_ImpI; [exact Hwpsi |].
    set (D2 := psi :: D1).
    assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [exact Hwpsi | exact HD1]).
    set (phi_up1 := fm_ren (up_ren S) phi).
    assert (Hwphi_up1 : wf_fm (TyList rho :: G1) phi_up1)
      by (unfold phi_up1; apply (wf_fm_ren (TyList rho :: G) (TyList rho :: G1) (up_ren S) phi Hwphi);
          [apply wf_ctx_cons; [exact HcL | exact Hc1] | intros [|j] ty Hj; exact Hj]).
    set (prev1 := TmDropList rho ell1 (sub_N1_tm L1 (TmVar 0))).
    set (cur1 := TmDropList rho ell1 (sub_N1_tm L1 (TmSucc (TmVar 0)))).
    assert (Hprev1 : has_type G1 prev1 (TyList rho)) by exact Hdrop_k.
    assert (Hcur1 : has_type G1 cur1 (TyList rho))
      by (apply has_type_DropList; [exact Hrho | exact Hell1 | apply has_type_sub_N1_tm; [exact HL1 | apply has_type_Succ; exact Hk0]]).
    assert (Hpsi_as : psi = fm_subst0 prev1 phi_up1).
    { unfold psi, phi_up1, prev1, drop_k, fm_subst0; rewrite fm_subst_ren.
      apply fm_subst_ext; intros [|j]; reflexivity. }
    assert (Hpsi_succ_as :
      fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) psi = fm_subst0 cur1 phi_up1).
    { unfold psi, phi_up1, cur1, drop_k, fm_subst0; rewrite fm_subst_comp, fm_subst_ren.
      apply fm_subst_ext; intros [|j]; cbn [tm_subst scons up_ren];
        [ rewrite tm_subst_DropList, tm_subst_sub_N1_tm; cbn [tm_subst scons];
          replace (tm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) ell1) with ell1
            by (symmetry; unfold ell1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity);
          replace (tm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) L1) with L1
            by (symmetry; unfold L1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity);
          reflexivity
        | reflexivity ]. }
    rewrite Hpsi_succ_as.
    assert (Hphi_prev1 : muHatTi2_nd (S i) G1 D2 (fm_subst0 prev1 phi_up1))
      by (rewrite <- Hpsi_as; apply ND_Hyp; [exact Hc1 | exact HD2 | left; reflexivity]).
    assert (HL1_eq : L1 = TmListLen rho ell1)
      by (unfold L1, L, ell1, tm_shift; rewrite tm_ren_ListLen; reflexivity).
    assert (Hk_le_L1 : muIPV_nd G1 D2 (FmSub TyN1 TyN1 (TmVar 0) (TmListLen rho ell1)))
      by (rewrite <- HL1_eq; apply ND_Hyp; [exact Hc1 | exact HD2 | right; left; reflexivity]).
    pose proof (cl_from_muIPV_nd _ (muHatTi2_axiom_wf (S i)) (@Ax_HatTi2_Base (S i)) G1 D2 _ HD2
                  (drop_list_rev_step_or_nd G1 D2 rho ell1 (TmVar 0) Hrho HD2 Hell1 Hk0 Hk_le_L1)) as Hor_step.
    rewrite <- HL1_eq in Hor_step; fold prev1 cur1 in Hor_step.
    eapply ND_OrE; [exact Hor_step | |].
    - (* Case exists a : rho, (a :: prev1 \sqsubseteq ell1) /\ (cur1 = a :: prev1) *)
      set (ExBody1 := FmAnd
        (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 0) (tm_shift prev1)) (tm_shift ell1))
        (FmEq (TyList rho) (tm_shift cur1) (TmCons rho (TmVar 0) (tm_shift prev1)))).
      assert (Hcr1 : wf_ctx (rho :: G1) = true) by (apply wf_ctx_cons; [exact Hrho | exact Hc1]).
      assert (HwExBody1 : wf_fm (rho :: G1) ExBody1).
      { assert (Hct : has_type (rho :: G1) (TmCons rho (TmVar 0) (tm_shift prev1)) (TyList rho))
          by (apply has_type_Cons; [apply T_Var; [exact Hcr1 | reflexivity] | apply has_type_weaken; [exact Hrho | exact Hprev1]]).
        apply WF_And;
          [ apply WF_Sub; [exact Hct | apply has_type_weaken; [exact Hrho | exact Hell1]]
          | apply WF_Eq; [apply has_type_weaken; [exact Hrho | exact Hcur1] | exact Hct] ]. }
      set (D3 := FmExists rho ExBody1 :: D2).
      assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply WF_Exists; [exact Hrho | exact HwExBody1] | exact HD2]).
      eapply ND_ExistsE with (sigma := rho) (phi := ExBody1);
        [ eapply wf_fm_subst0; [exact Hwphi_up1 | exact Hcur1]
        | apply ND_Hyp; [exact Hc1 | exact HD3 | left; reflexivity]
        |].
      set (G2 := rho :: G1).
      set (D4 := ExBody1 :: map fm_shift D3).
      assert (HD4 : Forall (wf_fm G2) D4)
        by (constructor; [exact HwExBody1 | apply Forall_map_fm_shift; [exact Hrho | exact HD3]]).
      assert (Ha0 : has_type G2 (TmVar 0) rho) by (apply T_Var; [exact Hcr1 | reflexivity]).
      assert (Hprev2 : has_type G2 (tm_shift prev1) (TyList rho)) by (apply has_type_weaken; [exact Hrho | exact Hprev1]).
      assert (Hcur2 : has_type G2 (tm_shift cur1) (TyList rho)) by (apply has_type_weaken; [exact Hrho | exact Hcur1]).
      pose proof (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Classical (muHatTi2_axiom (S i)) G2 D4 ExBody1 Hcr1 HD4 (or_introl eq_refl))) as Hcons_sub.
      pose proof (ND_AndE2 _ _ _ _ _ _ (ND_Hyp Classical (muHatTi2_axiom (S i)) G2 D4 ExBody1 Hcr1 HD4 (or_introl eq_refl))) as Hcur_eq.
      set (phi_up2 := fm_ren (up_ren S) phi_up1).
      assert (Hwphi_up2 : wf_fm (TyList rho :: G2) phi_up2)
        by (unfold phi_up2; apply (wf_fm_ren (TyList rho :: G1) (TyList rho :: G2) (up_ren S) phi_up1 Hwphi_up1);
            [apply wf_ctx_cons; [exact HcL | exact Hcr1] | intros [|j] ty Hj; exact Hj]).
      replace (fm_shift (fm_subst0 cur1 phi_up1)) with (fm_subst0 (tm_shift cur1) phi_up2)
        by (symmetry; unfold phi_up2, fm_shift, fm_subst0; rewrite fm_ren_subst, fm_subst_ren;
            apply fm_subst_ext; intros [|j]; reflexivity).
      (* Lift Hphi_prev1 to G2, D4: fm_subst0 (tm_shift prev1) phi_up2 *)
      pose proof (ND_Weak _ _ _ _ rho _ Hrho
                    (nd_weaken1 _ _ (muHatTi2_axiom_wf (S i)) _ _ _ _ (WF_Exists G1 rho ExBody1 Hrho HwExBody1) Hphi_prev1)) as Hpp_w.
      assert (Hphi_prev2 : muHatTi2_nd (S i) G2 D4 (fm_subst0 (tm_shift prev1) phi_up2)).
      { assert (Heq_pp : fm_shift (fm_subst0 prev1 phi_up1) = fm_subst0 (tm_shift prev1) phi_up2)
          by (unfold phi_up2, fm_shift, fm_subst0; rewrite fm_ren_subst, fm_subst_ren;
              apply fm_subst_ext; intros [|j]; reflexivity).
        rewrite Heq_pp in Hpp_w; exact (nd_weaken1 _ _ (muHatTi2_axiom_wf (S i)) _ _ _ _ HwExBody1 Hpp_w). }
      (* Lift Hstep_all to G2, D4 and eliminate at TmVar 0 and tm_shift prev1! *)
      pose proof (ND_Weak _ _ _ _ rho _ Hrho (ND_Weak _ _ _ _ TyN1 _ eq_refl Hstep_all)) as Hsa_w.
      assert (Hsa2 : muHatTi2_nd (S i) G2 D4 (fm_shift (fm_shift
        (FmForall rho
          (FmForall (TyList rho)
            (FmImp (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 1) (TmVar 0)) (tm_shift (tm_shift ell)))
              (FmImp (fm_ren (up_ren S) phi)
                     (fm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))) phi)))))))).
      { apply ND_WeakHyp with (Delta1 := map fm_shift (map fm_shift Delta));
          [ exact HD4
          | intros f Hf; unfold D4, D3, D2, D1; cbn [map]; right; right; right; right; exact Hf
          | exact Hsa_w ]. }
      unfold fm_shift in Hsa2; cbn [fm_ren] in Hsa2.
      pose proof (ND_ForallE _ _ G2 D4 rho _ (TmVar 0) Ha0 Hsa2) as Hsa_a;
        unfold fm_subst0 in Hsa_a; cbn [fm_subst] in Hsa_a.
      pose proof (ND_ForallE _ _ G2 D4 (TyList rho) _ (tm_shift prev1) Hprev2 Hsa_a) as Hsa_aw.
      assert (Hsa_target : muHatTi2_nd (S i) G2 D4
        (FmImp (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 0) (tm_shift prev1)) (tm_shift ell1))
          (FmImp (fm_subst0 (tm_shift prev1) phi_up2)
                 (fm_subst0 (TmCons rho (TmVar 0) (tm_shift prev1)) phi_up2)))).
      { assert (Hsa_eq :
          fm_subst0 (tm_shift prev1)
            (FmImp
              (FmSub (TyList rho) (TyList rho)
                (tm_subst (up_tm (scons (TmVar 0) TmVar))
                  (tm_ren (up_ren (up_ren S)) (tm_ren (up_ren (up_ren S)) (TmCons rho (TmVar 1) (TmVar 0)))))
                (tm_subst (up_tm (scons (TmVar 0) TmVar))
                  (tm_ren (up_ren (up_ren S)) (tm_ren (up_ren (up_ren S)) (tm_shift (tm_shift ell))))))
              (FmImp
                (fm_subst (up_tm (scons (TmVar 0) TmVar))
                  (fm_ren (up_ren (up_ren S)) (fm_ren (up_ren (up_ren S)) (fm_ren (up_ren S) phi))))
                (fm_subst (up_tm (scons (TmVar 0) TmVar))
                  (fm_ren (up_ren (up_ren S)) (fm_ren (up_ren (up_ren S))
                    (fm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))) phi)))))) =
          FmImp (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 0) (tm_shift prev1)) (tm_shift ell1))
            (FmImp (fm_subst0 (tm_shift prev1) phi_up2)
                   (fm_subst0 (TmCons rho (TmVar 0) (tm_shift prev1)) phi_up2))).
        { unfold phi_up2, phi_up1, ell1, fm_subst0;
            cbn [fm_ren fm_subst];
            rewrite !tm_ren_Cons, !tm_subst_Cons; cbn [tm_ren tm_subst up_ren up_tm scons].
          apply f_equal2.
          - apply (f_equal (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 0) (tm_shift prev1)))).
            unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_subst_comp, !tm_ren_as_subst;
              apply tm_subst_ext; intro j; reflexivity.
          - apply f_equal2.
            + rewrite !fm_ren_comp, !fm_subst_ren, !fm_subst_comp;
                apply fm_subst_ext; intros [|j]; reflexivity.
            + rewrite !fm_ren_subst, !fm_subst_comp, !fm_subst_ren;
                apply fm_subst_ext; intros [|j]; cbn [tm_ren tm_subst up_ren up_tm scons];
                [ rewrite !tm_ren_Cons, !tm_subst_Cons; cbn [tm_ren tm_subst up_ren up_tm scons]; reflexivity
                | reflexivity ]. }
        rewrite <- Hsa_eq; exact Hsa_aw. }
      pose proof (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hsa_target Hcons_sub) Hphi_prev2) as Hphi_cons.
      pose proof (nd_eq_sym Classical _ (muHatTi2_axiom_wf (S i)) G2 D4 (TyList rho)
                    (tm_shift cur1) (TmCons rho (TmVar 0) (tm_shift prev1))
                    Hcur2 (has_type_Cons _ _ _ _ Ha0 Hprev2) Hcur_eq) as Hcons_eq_cur.
      exact (ND_EqE _ _ G2 D4 (TyList rho) _ _ phi_up2 Hwphi_up2 Hcons_eq_cur Hphi_cons).
    - (* Case cur1 = prev1 *)
      set (Hweq := WF_Eq G1 (TyList rho) cur1 prev1 Hcur1 Hprev1).
      set (D3 := FmEq (TyList rho) cur1 prev1 :: D2).
      assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [exact Hweq | exact HD2]).
      pose proof (nd_eq_sym Classical _ (muHatTi2_axiom_wf (S i)) G1 D3 (TyList rho) cur1 prev1 Hcur1 Hprev1
                    (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl))) as Hprev_eq_cur.
      exact (ND_EqE _ _ G1 D3 (TyList rho) prev1 cur1 phi_up1 Hwphi_up1 Hprev_eq_cur
               (nd_weaken1 _ _ (muHatTi2_axiom_wf (S i)) _ _ _ _ Hweq Hphi_prev1)). }
  (* 3. Conclude psi[L] = phi[TmDropList rho ell (L - L)] = phi[ell] *)
  pose proof (ND_ImpE _ _ _ _ _ _ Hlind (ND_AndI _ _ _ _ _ _ Hpsi0 Hpsi_step)) as HpsiL.
  rewrite Hpsi_sub0 in HpsiL.
  assert (HdropL_eq_ell : muIPV_nd G Delta (FmEq (TyList rho) (TmDropList rho ell (sub_N1_tm L L)) ell)).
  { pose proof (sub_N1_diag_nd G Delta L HDel HL) as Hd.
    assert (Hfd : has_type (TyN1 :: G) (TmDropList rho ell1 (TmVar 0)) (TyList rho))
      by (apply has_type_DropList; [exact Hrho | exact Hell1 | exact Hk0]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfd Hd) as Hdc;
      unfold ell1, tm_subst0 in Hdc; rewrite !tm_subst_DropList, !tm_subst_scons_shift in Hdc; cbn [tm_subst scons] in Hdc.
    exact (ipv_eq_trans _ _ _ _ _ _ Hdc (drop_list_zero_nd G Delta rho ell Hrho HDel Hell)). }
  exact (ND_EqE _ _ G Delta (TyList rho) _ _ phi Hwphi
           (cl_from_muIPV_nd _ (muHatTi2_axiom_wf (S i)) (@Ax_HatTi2_Base (S i)) G Delta _ HDel HdropL_eq_ell)
           HpsiL).
Qed.

Lemma muHatTi2_axiom_mono : forall i j G phi,
  i <= j ->
  muHatTi2_axiom i G phi ->
  muHatTi2_axiom j G phi.
Proof.
  intros i j G phi Hle [G1 p0 Hb | G1 w p0 Hw Hwf Hhat].
  - apply Ax_HatTi2_Base; exact Hb.
  - apply Ax_HatTi2_Ind; [exact Hw | exact Hwf | exact (proj1 (is_HatPH_mono i j p0 Hle) Hhat)].
Qed.

Theorem muHatTi2_strict_prenex_nf :
  (forall i phi,
     is_SigmaPrec i phi ->
     forall G, wf_fm G phi ->
     exists q, is_HatSigmaPrec i q /\ wf_fm G q /\ muHatTi2_prv i G (FmIff phi q)) /\
  (forall i psi,
     is_PiPrec i psi ->
     forall G, wf_fm G psi ->
     exists q, is_HatPiPrec i q /\ wf_fm G q /\ muHatTi2_prv i G (FmIff psi q)).
Proof.
  exact (strict_prenex_nf_gen muHatTi2_axiom muHatTi2_axiom_wf (@Ax_HatTi2_Base)
           muHatTi2_axiom_mono muHatTi2_strict_list_ind).
Qed.

Lemma cl_dyadic_ind_iff_transfer_nd : forall (Ax : ctx -> fm -> Prop),
  (forall G0 psi0, Ax G0 psi0 -> wf_fm G0 psi0) ->
  (forall G0 psi0, muPV_axiom Classical G0 psi0 -> Ax G0 psi0) ->
  forall G Delta w psi q,
    Forall (wf_fm G) Delta ->
    has_type G w TyW2 ->
    wf_fm (TyW2 :: G) psi ->
    wf_fm (TyW2 :: G) q ->
    nd_prv Classical Ax (TyW2 :: G) (map fm_shift Delta) (FmIff psi q) ->
    nd_prv Classical Ax G Delta (DyadicInd_fm q w) ->
    nd_prv Classical Ax G Delta (DyadicInd_fm psi w).
Proof.
  intros Ax HAx_wf HAx_base G Delta w psi q HDel Hw Hwpsi Hwq Hiff Hdq.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Hall_iff : nd_prv Classical Ax G Delta (FmForall TyW2 (FmIff psi q)))
    by (apply (ND_ForallI Classical Ax G Delta TyW2 _ eq_refl Hctx HDel Hiff)).
  set (Prem_psi := FmAnd (fm_subst0 (TmNil TyTwo) psi)
                     (FmBForallDyadicLe w
                       (FmImp psi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi)))).
  assert (HwPrem_psi : wf_fm G Prem_psi).
  { pose proof (wf_fm_DyadicInd_fm G psi w Hw Hwpsi) as HwD;
      destruct (wf_fm_imp_inv _ _ _ HwD) as [Hp _]; exact Hp. }
  unfold DyadicInd_fm; apply ND_ImpI; [exact HwPrem_psi |].
  set (D1 := Prem_psi :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwPrem_psi | exact HDel]).
  assert (HPrem : nd_prv Classical Ax G D1 Prem_psi)
    by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
  pose proof (nd_weaken1 _ _ HAx_wf _ _ _ _ HwPrem_psi Hall_iff) as Hall1.
  (* Base q[[]] *)
  assert (Hq_nil : nd_prv Classical Ax G D1 (fm_subst0 (TmNil TyTwo) q)).
  { pose proof (ND_ForallE _ _ G D1 TyW2 _ (TmNil TyTwo) (has_type_Nil G TyTwo eq_refl Hctx) Hall1) as Hiff0;
      unfold fm_subst0 in Hiff0; cbn [fm_subst] in Hiff0.
    exact (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hiff0) (ND_AndE1 _ _ _ _ _ _ HPrem)). }
  (* Step forall u <=_W2 w, q[u] -> q[succ u] *)
  assert (Hq_step : nd_prv Classical Ax G D1
    (FmBForallDyadicLe w
      (FmImp q (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) q)))).
  { apply (nd_bforall_dyadic_le_intro Classical Ax G D1 w _ HD1 Hw).
    set (G1 := TyW2 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hu0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
    assert (Hw1 : has_type G1 (tm_shift w) TyW2) by (apply has_type_weaken; [reflexivity | exact Hw]).
    set (D2 := FmDyadicLe (TmVar 0) (tm_shift w) :: FmPrec (TmVar 0) (tm_shift w) :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm G1) D2)
      by (constructor; [apply wf_fm_DyadicLe; [exact Hu0 | exact Hw1] |
          constructor; [apply WF_Sub; apply (T_Norm _ _ TyW2); [exact Hu0 | exact Hw1] |
          apply Forall_map_fm_shift; [reflexivity | exact HD1]]]).
    apply ND_ImpI; [exact Hwq |].
    set (D3 := q :: D2).
    assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [exact Hwq | exact HD2]).
    (* Lift Hall1 to G1, D3 *)
    pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl Hall1) as Hall_w.
    assert (Hall3 : nd_prv Classical Ax G1 D3 (FmForall TyW2 (FmIff (fm_ren (up_ren S) psi) (fm_ren (up_ren S) q)))).
    { unfold fm_shift in Hall_w; cbn [fm_ren] in Hall_w.
      apply ND_WeakHyp with (Delta1 := map fm_shift D1);
        [exact HD3 | intros f Hf; right; right; right; exact Hf | exact Hall_w]. }
    (* Eliminate Hall3 at TmVar 0 to get q -> psi *)
    pose proof (ND_ForallE _ _ G1 D3 TyW2 _ (TmVar 0) Hu0 Hall3) as Hiff_u0.
    assert (Hu0_psi : fm_subst0 (TmVar 0) (fm_ren (up_ren S) psi) = psi)
      by (unfold fm_subst0; rewrite fm_subst_ren; transitivity (fm_subst TmVar psi); [apply fm_subst_ext; intros [|j]; reflexivity | apply fm_subst_id]).
    assert (Hu0_q : fm_subst0 (TmVar 0) (fm_ren (up_ren S) q) = q)
      by (unfold fm_subst0; rewrite fm_subst_ren; transitivity (fm_subst TmVar q); [apply fm_subst_ext; intros [|j]; reflexivity | apply fm_subst_id]).
    unfold FmIff, fm_subst0 in Hiff_u0; cbn [fm_subst] in Hiff_u0; fold (fm_subst0 (TmVar 0) (fm_ren (up_ren S) psi)) (fm_subst0 (TmVar 0) (fm_ren (up_ren S) q)) in Hiff_u0;
      rewrite Hu0_psi, Hu0_q in Hiff_u0.
    pose proof (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hiff_u0)
                  (ND_Hyp Classical Ax G1 D3 q Hc1 HD3 (or_introl eq_refl))) as Hpsi_u0.
    (* Eliminate Prem_psi's step at TmVar 0 <=_W2 tm_shift w *)
    pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_AndE2 _ _ _ _ _ _ HPrem)) as Hpstep_w.
    assert (Hpstep3 : nd_prv Classical Ax G1 D3
      (fm_shift (FmBForallDyadicLe w
        (FmImp psi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi))))).
    { apply ND_WeakHyp with (Delta1 := map fm_shift D1);
        [exact HD3 | intros f Hf; right; right; right; exact Hf | exact Hpstep_w]. }
    unfold fm_shift in Hpstep3; rewrite fm_ren_BForallDyadicLe in Hpstep3.
    pose proof (nd_bforall_dyadic_le_elim Classical Ax HAx_wf HAx_base G1 D3
                  (TmVar 0) (tm_shift w) _ HD3 Hu0 Hw1 Hpstep3
                  (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_intror (or_introl eq_refl)))) as Hpsi_imp.
    assert (Hpimp_eq :
      fm_subst0 (TmVar 0)
        (fm_ren (up_ren S)
          (FmImp psi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi))) =
      FmImp psi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi)).
    { unfold fm_subst0; rewrite fm_subst_ren.
      transitivity (fm_subst TmVar (FmImp psi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi)));
        [apply fm_subst_ext; intros [|j]; reflexivity | apply fm_subst_id]. }
    rewrite Hpimp_eq in Hpsi_imp.
    pose proof (ND_ImpE _ _ _ _ _ _ Hpsi_imp Hpsi_u0) as Hpsi_su0.
    (* Eliminate Hall3 at TmDyadicSucc (TmVar 0) to get psi[succ u0] -> q[succ u0] *)
    pose proof (ND_ForallE _ _ G1 D3 TyW2 _ (TmDyadicSucc (TmVar 0)) (has_type_DyadicSucc _ _ Hu0) Hall3) as Hiff_su0.
    assert (Hsu0_psi : fm_subst0 (TmDyadicSucc (TmVar 0)) (fm_ren (up_ren S) psi) =
                       fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi)
      by (unfold fm_subst0; rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity).
    assert (Hsu0_q : fm_subst0 (TmDyadicSucc (TmVar 0)) (fm_ren (up_ren S) q) =
                     fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) q)
      by (unfold fm_subst0; rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity).
    unfold FmIff, fm_subst0 in Hiff_su0; cbn [fm_subst] in Hiff_su0;
      fold (fm_subst0 (TmDyadicSucc (TmVar 0)) (fm_ren (up_ren S) psi))
           (fm_subst0 (TmDyadicSucc (TmVar 0)) (fm_ren (up_ren S) q)) in Hiff_su0;
      rewrite Hsu0_psi, Hsu0_q in Hiff_su0.
    exact (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hiff_su0) Hpsi_su0). }
  (* Conclude FmBForallDyadicLe w psi from FmBForallDyadicLe w q *)
  pose proof (ND_ImpE _ _ _ _ _ _
                (nd_weaken1 _ _ HAx_wf _ _ _ _ HwPrem_psi Hdq)
                (ND_AndI _ _ _ _ _ _ Hq_nil Hq_step)) as Hall_q.
  apply (nd_bforall_dyadic_le_intro Classical Ax G D1 w _ HD1 Hw).
  set (G1 := TyW2 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hu0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  assert (Hw1 : has_type G1 (tm_shift w) TyW2) by (apply has_type_weaken; [reflexivity | exact Hw]).
  set (D2 := FmDyadicLe (TmVar 0) (tm_shift w) :: FmPrec (TmVar 0) (tm_shift w) :: map fm_shift D1).
  assert (HD2 : Forall (wf_fm G1) D2)
    by (constructor; [apply wf_fm_DyadicLe; [exact Hu0 | exact Hw1] |
        constructor; [apply WF_Sub; apply (T_Norm _ _ TyW2); [exact Hu0 | exact Hw1] |
        apply Forall_map_fm_shift; [reflexivity | exact HD1]]]).
  pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl Hall_q) as Hq_w.
  assert (Hq2 : nd_prv Classical Ax G1 D2 (fm_shift (FmBForallDyadicLe w q))).
  { apply ND_WeakHyp with (Delta1 := map fm_shift D1);
      [exact HD2 | intros f Hf; right; right; exact Hf | exact Hq_w]. }
  unfold fm_shift in Hq2; rewrite fm_ren_BForallDyadicLe in Hq2.
  pose proof (nd_bforall_dyadic_le_elim Classical Ax HAx_wf HAx_base G1 D2
                (TmVar 0) (tm_shift w) _ HD2 Hu0 Hw1 Hq2
                (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as Hq_u0.
  assert (Hu0_q : fm_subst0 (TmVar 0) (fm_ren (up_ren S) q) = q)
    by (unfold fm_subst0; rewrite fm_subst_ren; transitivity (fm_subst TmVar q); [apply fm_subst_ext; intros [|j]; reflexivity | apply fm_subst_id]).
  rewrite Hu0_q in Hq_u0.
  pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl Hall1) as Hall_w.
  assert (Hall2 : nd_prv Classical Ax G1 D2 (FmForall TyW2 (FmIff (fm_ren (up_ren S) psi) (fm_ren (up_ren S) q)))).
  { unfold fm_shift in Hall_w; cbn [fm_ren] in Hall_w.
    apply ND_WeakHyp with (Delta1 := map fm_shift D1);
      [exact HD2 | intros f Hf; right; right; exact Hf | exact Hall_w]. }
  pose proof (ND_ForallE _ _ G1 D2 TyW2 _ (TmVar 0) Hu0 Hall2) as Hiff_u0.
  assert (Hu0_psi : fm_subst0 (TmVar 0) (fm_ren (up_ren S) psi) = psi)
    by (unfold fm_subst0; rewrite fm_subst_ren; transitivity (fm_subst TmVar psi); [apply fm_subst_ext; intros [|j]; reflexivity | apply fm_subst_id]).
  unfold FmIff, fm_subst0 in Hiff_u0; cbn [fm_subst] in Hiff_u0;
    fold (fm_subst0 (TmVar 0) (fm_ren (up_ren S) psi)) (fm_subst0 (TmVar 0) (fm_ren (up_ren S) q)) in Hiff_u0;
    rewrite Hu0_psi, Hu0_q in Hiff_u0.
  exact (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hiff_u0) Hq_u0).
Qed.

(** Equivalence of strict-prenex [\mu\hat{T}^i_2] and full [\mu T^i_2] for every [i >= 0]
    (First equivalence of Theorem 7.8(b))! *)
Theorem muHatTi2_iff_muTi2 : forall i G phi,
  muHatTi2_prv i G phi <-> muTi2_prv i G phi.
Proof.
  intros i G phi; split; [apply muHatTi2_to_muTi2 |].
  apply cl_hilbert_transfer.
  intros G0 psi [G1 psi1 Hb | G1 w psi1 Hw Hwf Hsig].
  - apply H_Ax, Ax_HatTi2_Base; exact Hb.
  - destruct (proj1 muHatTi2_strict_prenex_nf i psi1 Hsig (TyW2 :: G1) Hwf)
      as [q [Hq [Hwq Hiff]]].
    apply (proj1 (muHatTi2_nd_iff_prv i G1 (DyadicInd_fm psi1 w))).
    apply (cl_dyadic_ind_iff_transfer_nd (muHatTi2_axiom i) (muHatTi2_axiom_wf i) (@Ax_HatTi2_Base i)
             G1 [] w psi1 q (Forall_nil _) Hw Hwf Hwq).
    + exact (hilbert_to_nd_nil Classical _ (muHatTi2_axiom_wf i) (TyW2 :: G1) _ Hiff).
    + apply ND_Ax; [constructor | apply Ax_HatTi2_Ind; [exact Hw | exact Hwq | exact Hq]].
Qed.
