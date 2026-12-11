(** * BHAlignedW2 (Section 7.3):
      [\mathsf{TmAlignedW2}] Constructor Equations, [\mathsf{TmDyadicAdd}], and [\mathsf{TmDyadicSub}]. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Export BHDyadicW2.

Local Opaque TmApp TmBitPad TmDyadicSucc TmDyadicLe TmListLen sub_N1_tm TmIfB
             TmHeadOptW2 TmPredW2 TmDoubleW2 TmAlignedIter TmDropList.

(* ========================================================================= *)
(** ** Part 3B: [\mathsf{TmAlignedW2}] 4 Constructor Equations & [\mathsf{TyOptBit}] Exhaustion *)
(* ========================================================================= *)

Lemma comb_ap3_cong_nd : forall G Delta comb ou1 ou2 ov1 ov2 r1 r2,
  Forall (wf_fm G) Delta ->
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  has_type G ou1 TyOptBit -> has_type G ou2 TyOptBit ->
  has_type G ov1 TyOptBit -> has_type G ov2 TyOptBit ->
  has_type G r1 TyW2 -> has_type G r2 TyW2 ->
  muIPV_nd G Delta (FmEq TyOptBit ou1 ou2) ->
  muIPV_nd G Delta (FmEq TyOptBit ov1 ov2) ->
  muIPV_nd G Delta (FmEq TyW2 r1 r2) ->
  muIPV_nd G Delta (FmEq TyW2 (comb_ap3 comb ou1 ov1 r1) (comb_ap3 comb ou2 ov2 r2)).
Proof.
  intros G Delta comb ou1 ou2 ov1 ov2 r1 r2 HDel Hcomb Hou1 Hou2 Hov1 Hov2 Hr1 Hr2 Heu Hev Her.
  pose proof (has_type_wf_ctx _ _ _ Hr1) as Hctx.
  assert (HcO : wf_ctx (TyOptBit :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (HcW : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hf1 : has_type (TyOptBit :: G) (comb_ap3 comb (TmVar 0) (tm_shift ov1) (tm_shift r1)) TyW2)
    by (apply has_type_comb_ap3;
          [ exact Hcomb | apply T_Var; [exact HcO | reflexivity]
          | apply has_type_weaken; [reflexivity | exact Hov1]
          | apply has_type_weaken; [reflexivity | exact Hr1] ]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 Heu) as Hc1;
    unfold tm_subst0 in Hc1; rewrite !(tm_subst_comb_ap3 comb _ _ _ _ Hcomb), !tm_subst_scons_shift in Hc1;
    cbn [tm_subst scons] in Hc1.
  assert (Hf2 : has_type (TyOptBit :: G) (comb_ap3 comb (tm_shift ou2) (TmVar 0) (tm_shift r1)) TyW2)
    by (apply has_type_comb_ap3;
          [ exact Hcomb | apply has_type_weaken; [reflexivity | exact Hou2]
          | apply T_Var; [exact HcO | reflexivity]
          | apply has_type_weaken; [reflexivity | exact Hr1] ]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Hev) as Hc2;
    unfold tm_subst0 in Hc2; rewrite !(tm_subst_comb_ap3 comb _ _ _ _ Hcomb), !tm_subst_scons_shift in Hc2;
    cbn [tm_subst scons] in Hc2.
  assert (Hf3 : has_type (TyW2 :: G) (comb_ap3 comb (tm_shift ou2) (tm_shift ov2) (TmVar 0)) TyW2)
    by (apply has_type_comb_ap3;
          [ exact Hcomb
          | apply has_type_weaken; [reflexivity | exact Hou2]
          | apply has_type_weaken; [reflexivity | exact Hov2]
          | apply T_Var; [exact HcW | reflexivity] ]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf3 Her) as Hc3;
    unfold tm_subst0 in Hc3; rewrite !(tm_subst_comb_ap3 comb _ _ _ _ Hcomb), !tm_subst_scons_shift in Hc3;
    cbn [tm_subst scons] in Hc3.
  eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hc2 | exact Hc3]].
Qed.

Lemma ipv_aligned_iter_cong_nd : forall G Delta comb M1 M2 u v m1 m2,
  Forall (wf_fm G) Delta ->
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  has_type G M1 TyN1 -> has_type G M2 TyN1 ->
  has_type G u TyW2 -> has_type G v TyW2 ->
  has_type G m1 TyN1 -> has_type G m2 TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 M1 M2) ->
  muIPV_nd G Delta (FmEq TyN1 m1 m2) ->
  muIPV_nd G Delta (FmEq TyAlignSt (TmAlignedIter comb M1 u v m1) (TmAlignedIter comb M2 u v m2)).
Proof.
  intros G Delta comb M1 M2 u v m1 m2 HDel Hcomb HM1 HM2 Hu Hv Hm1 Hm2 HeM Hem.
  pose proof (has_type_wf_ctx _ _ _ HM1) as Hctx.
  assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hf1 : has_type (TyN1 :: G) (TmAlignedIter comb (TmVar 0) (tm_shift u) (tm_shift v) (tm_shift m1)) TyAlignSt)
    by (apply has_type_AlignedIter;
          [ exact Hcomb | apply T_Var; [exact Hc1 | reflexivity]
          | apply has_type_weaken; [reflexivity | exact Hu]
          | apply has_type_weaken; [reflexivity | exact Hv]
          | apply has_type_weaken; [reflexivity | exact Hm1] ]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 HeM) as Hc1';
    unfold tm_subst0 in Hc1'; rewrite !(tm_subst_AlignedIter comb _ _ _ _ _ Hcomb), !tm_subst_scons_shift in Hc1';
    cbn [tm_subst scons] in Hc1'.
  assert (Hf2 : has_type (TyN1 :: G) (TmAlignedIter comb (tm_shift M2) (tm_shift u) (tm_shift v) (TmVar 0)) TyAlignSt)
    by (apply has_type_AlignedIter;
          [ exact Hcomb | apply has_type_weaken; [reflexivity | exact HM2]
          | apply has_type_weaken; [reflexivity | exact Hu]
          | apply has_type_weaken; [reflexivity | exact Hv]
          | apply T_Var; [exact Hc1 | reflexivity] ]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Hem) as Hc2';
    unfold tm_subst0 in Hc2'; rewrite !(tm_subst_AlignedIter comb _ _ _ _ _ Hcomb), !tm_subst_scons_shift in Hc2';
    cbn [tm_subst scons] in Hc2'.
  exact (ipv_eq_trans _ _ _ _ _ _ Hc1' Hc2').
Qed.

Lemma ipv_add_zero_r_nd : forall G Delta m,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd m TmZeroN1) m).
Proof.
  intros G Delta m HDel Hm; pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  assert (Hz : has_type G TmZeroN1 TyN1) by (apply has_type_ZeroN1; exact Hctx).
  pose proof (ipv_inst2 G Delta TyN1 TyN1 m TmZeroN1 _ HDel Hm Hz add_comm_prv) as Hcm;
    cbn [fm_subst tm_subst scons] in Hcm; rewrite ?tm_subst_ZeroN1 in Hcm.
  eapply ipv_eq_trans; [exact Hcm | apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G m Hm)]].
Qed.

Section AlignedW2ConstructorEqs.
  Variable comb : tm.
  Hypothesis Hcomb_ty : has_type [TyW2; TyOptBit; TyOptBit] comb TyW2.
  Hypothesis Hcomb_empty : forall G Delta,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    muIPV_nd G Delta
      (FmEq TyW2 (comb_ap3 comb (TmInl TyOne TyTwo TmUnit) (TmInl TyOne TyTwo TmUnit) (TmNil TyTwo))
                 (TmNil TyTwo)).
  Hypothesis Hcomb_norm : forall G Delta ou ov r,
    Forall (wf_fm G) Delta ->
    has_type G ou TyOptBit ->
    has_type G ov TyOptBit ->
    has_type G r TyW2 ->
    muIPV_nd G Delta
      (FmSub TyN1 TyN1 (TmNorm (comb_ap3 comb ou ov r)) (Nat.iter 12 TmSucc (TmNorm r))).

  Lemma aligned_pair_norm_step_nd : forall G Delta m st ou ov,
    Forall (wf_fm G) Delta ->
    has_type G m TyN1 ->
    has_type G st TyAlignSt ->
    has_type G ou TyOptBit ->
    has_type G ov TyOptBit ->
    muIPV_nd G Delta (FmEq TyN1 (TmFst st) m) ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm st) (aligned_bound m)) ->
    muIPV_nd G Delta
      (FmSub TyN1 TyN1
        (TmNorm (TmPair (TmSucc m) (comb_ap3 comb ou ov (TmSnd st))))
        (aligned_bound (TmSucc m))).
  Proof.
    intros G Delta m st ou ov HDel Hm Hst Hou Hov Hfst_m Hnorm_m.
    pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
    set (rhs := TmPair (TmSucc m) (comb_ap3 comb ou ov (TmSnd st))).
    assert (Hr_st : has_type G (TmSnd st) TyW2) by (apply T_Snd with (sigma := TyN1); exact Hst).
    assert (Hk_st : has_type G (TmFst st) TyN1) by (apply T_Fst with (tau := TyW2); exact Hst).
    assert (Hcomb_t : has_type G (comb_ap3 comb ou ov (TmSnd st)) TyW2)
      by (apply has_type_comb_ap3; [exact Hcomb_ty | exact Hou | exact Hov | exact Hr_st]).
    assert (Hp_rhs : muIPV_nd G Delta (FmEq TyN1 (TmNorm rhs)
                                                 (TmSucc (TmAdd (TmNorm (TmSucc m)) (TmNorm (comb_ap3 comb ou ov (TmSnd st)))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyN1 TyW2 _ _ (has_type_Succ _ _ Hm) Hcomb_t)]).
    assert (Hnsm : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmSucc m)) (Nat.iter 2 TmSucc (TmNorm (TmFst st))))).
    { assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmSucc m)) (Nat.iter 2 TmSucc (TmNorm m))))
        by (apply norm_Succ_eq_nd; [exact HDel | exact Hm]).
      assert (HfnN : has_type (TyN1 :: G) (Nat.iter 2 TmSucc (TmNorm (TmVar 0))) TyN1)
        by (apply has_type_iter_Succ, (T_Norm _ _ TyN1), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
      pose proof (ipv_eq_cong G Delta _ _ _ _ _ HfnN (ipv_eq_sym _ _ _ _ _ Hfst_m)) as H2;
        unfold tm_subst0 in H2; simpl in H2.
      exact (ipv_eq_trans _ _ _ _ _ _ H1 H2). }
    pose proof (Hcomb_norm G Delta ou ov (TmSnd st) HDel Hou Hov Hr_st) as Hcn.
    assert (Hst_norm_eq : muIPV_nd G Delta (FmEq TyN1 (TmNorm st) (TmSucc (TmAdd (TmNorm (TmFst st)) (TmNorm (TmSnd st)))))).
    { pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel (Ax_D2_Eta Intuitionistic G TyN1 TyW2 st Hst)) as Heta.
      assert (HfnA : has_type (TyAlignSt :: G) (TmNorm (TmVar 0)) TyN1)
        by (apply (T_Norm _ _ TyAlignSt), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
      pose proof (ipv_eq_cong G Delta _ _ _ _ _ HfnA Heta) as H1; unfold tm_subst0 in H1; simpl in H1.
      eapply ipv_eq_trans; [exact H1 | apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyN1 TyW2 _ _ Hk_st Hr_st)]]. }
    assert (Hsh_15 : muIPV_nd G Delta
      (FmEq TyN1 (TmSucc (TmAdd (Nat.iter 3 TmSucc (TmNorm (TmFst st))) (Nat.iter 12 TmSucc (TmNorm (TmSnd st)))))
                 (Nat.iter 15 TmSucc (TmNorm st)))).
    { pose proof (add_iter_succ_l_nd 3 G Delta (TmNorm (TmFst st)) (Nat.iter 12 TmSucc (TmNorm (TmSnd st)))
                    HDel (T_Norm _ _ TyN1 Hk_st) (has_type_iter_Succ 12 _ _ (T_Norm _ _ TyW2 Hr_st))) as Ha1.
      pose proof (add_iter_succ_shift_nd 12 G Delta (TmNorm (TmFst st)) (TmNorm (TmSnd st))
                    HDel (T_Norm _ _ TyN1 Hk_st) (T_Norm _ _ TyW2 Hr_st)) as Ha2.
      pose proof (add_iter_succ_l_nd 12 G Delta (TmNorm (TmFst st)) (TmNorm (TmSnd st))
                    HDel (T_Norm _ _ TyN1 Hk_st) (T_Norm _ _ TyW2 Hr_st)) as Ha2b.
      eapply ipv_eq_trans; [apply ipv_succ_cong_nd; exact Ha1 |].
      eapply ipv_eq_trans;
        [ do 4 apply ipv_succ_cong_nd; exact (ipv_eq_trans _ _ _ _ _ _ Ha2 Ha2b)
        | do 15 apply ipv_succ_cong_nd; apply ipv_eq_sym; exact Hst_norm_eq ]. }
    assert (Hrhs_le_s15 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm rhs) (Nat.iter 15 TmSucc (TmNorm st)))).
    { eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hp_rhs |].
      eapply ipv_sub_eq_r; [exact Hsh_15 |].
      apply ipv_succ_mono, ipv_add_le_mono_nd;
        [ eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnsm | apply n_sub_succ_n_nd; [exact HDel | apply (has_type_iter_Succ 2), (T_Norm _ _ TyN1); exact Hk_st]]
        | exact Hcn ]. }
    assert (Hs15_B : muIPV_nd G Delta (FmEq TyN1 (Nat.iter 15 TmSucc (aligned_bound m)) (aligned_bound (TmSucc m)))).
    { unfold aligned_bound.
      assert (Ht15 : has_type G (nat_tally 15) TyN1) by (apply has_type_nat_tally; exact Hctx).
      assert (Ht7 : has_type G (nat_tally 7) TyN1) by (apply has_type_nat_tally; exact Hctx).
      assert (Hms : muIPV_nd G Delta (FmEq TyN1 (TmMul (TmSucc m) (nat_tally 15)) (TmAdd (nat_tally 15) (TmMul m (nat_tally 15)))))
        by (apply ND_Ax; [exact HDel | apply (Ax_N1_MulSucc Intuitionistic G m (nat_tally 15) Hm Ht15)]).
      pose proof (add_iter_succ_l_nd 15 G Delta TmZeroN1 (TmMul m (nat_tally 15)) HDel
                    (has_type_ZeroN1 G Hctx) (T_Mul G m _ Hm Ht15)) as Hsh1.
      assert (Hz_add : muIPV_nd G Delta (FmEq TyN1 (TmAdd TmZeroN1 (TmMul m (nat_tally 15))) (TmMul m (nat_tally 15))))
        by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G _ (T_Mul G m _ Hm Ht15))]).
      assert (Hsh2 : muIPV_nd G Delta (FmEq TyN1 (Nat.iter 15 TmSucc (TmAdd TmZeroN1 (TmMul m (nat_tally 15))))
                                                 (Nat.iter 15 TmSucc (TmMul m (nat_tally 15)))))
        by (do 15 apply ipv_succ_cong_nd; exact Hz_add).
      assert (Hmul_eq : muIPV_nd G Delta (FmEq TyN1 (TmMul (TmSucc m) (nat_tally 15)) (Nat.iter 15 TmSucc (TmMul m (nat_tally 15)))))
        by (eapply ipv_eq_trans; [exact Hms | eapply ipv_eq_trans; [exact Hsh1 | exact Hsh2]]).
      pose proof (ipv_add_cong_nd G Delta _ _ _ _ Hmul_eq (ND_EqI _ _ G Delta TyN1 _ HDel Ht7)) as Hadd_c.
      pose proof (add_iter_succ_l_nd 15 G Delta (TmMul m (nat_tally 15)) (nat_tally 7) HDel
                    (T_Mul G m _ Hm Ht15) Ht7) as Hadd_sh.
      exact (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_sym _ _ _ _ _ Hadd_sh) (ipv_eq_sym _ _ _ _ _ Hadd_c)). }
    eapply ipv_sub_trans; [exact Hrhs_le_s15 |].
    eapply ipv_sub_trans; [do 15 apply ipv_succ_mono; exact Hnorm_m |].
    eapply ipv_sub_eq_r; [exact Hs15_B |].
    apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_iter_Succ, has_type_aligned_bound; exact Hm].
  Qed.

  Lemma aligned_iter_inv_nd : forall G Delta M u v m,
    Forall (wf_fm G) Delta ->
    has_type G M TyN1 ->
    has_type G u TyW2 ->
    has_type G v TyW2 ->
    has_type G m TyN1 ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 m M) ->
    muIPV_nd G Delta
      (FmAnd (FmEq TyN1 (TmFst (TmAlignedIter comb M u v m)) m)
             (FmSub TyN1 TyN1 (TmNorm (TmAlignedIter comb M u v m)) (aligned_bound m))).
  Proof.
    intros G Delta M u v m HDel HM Hu Hv Hm Hm_M.
    pose proof (has_type_wf_ctx _ _ _ HM) as Hctx.
    assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    set (M1 := tm_shift M); set (u1 := tm_shift u); set (v1 := tm_shift v).
    assert (HM1 : has_type (TyN1 :: G) M1 TyN1) by (apply has_type_weaken; [reflexivity | exact HM]).
    assert (Hu1 : has_type (TyN1 :: G) u1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hu]).
    assert (Hv1 : has_type (TyN1 :: G) v1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hv]).
    assert (Hv0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
    set (phi := FmImp (FmSub TyN1 TyN1 (TmVar 0) M1)
                  (FmAnd (FmEq TyN1 (TmFst (TmAlignedIter comb M1 u1 v1 (TmVar 0))) (TmVar 0))
                         (FmSub TyN1 TyN1 (TmNorm (TmAlignedIter comb M1 u1 v1 (TmVar 0))) (aligned_bound (TmVar 0))))).
    assert (Hwphi : wf_fm (TyN1 :: G) phi).
    { unfold phi; apply WF_Imp; [apply WF_Sub; [exact Hv0 | exact HM1] |].
      apply WF_And;
        [ apply WF_Eq; [apply T_Fst with (tau := TyW2), has_type_AlignedIter; [exact Hcomb_ty | exact HM1 | exact Hu1 | exact Hv1 | exact Hv0] | exact Hv0]
        | apply WF_Sub; [apply (T_Norm _ _ TyAlignSt), has_type_AlignedIter; [exact Hcomb_ty | exact HM1 | exact Hu1 | exact Hv1 | exact Hv0] | apply has_type_aligned_bound; exact Hv0] ]. }
    assert (Hprv : muIPV_nd G Delta (fm_subst0 m phi)).
    { apply (ipv_n1_ind_nd G Delta m phi HDel Hm Hwphi (D0_Imp _ _ (D0_Sub _ _ _ _) (D0_And _ _ (D0_Eq _ _ _) (D0_Sub _ _ _ _)))).
      - (* Base m = 0 *)
        unfold phi, M1, u1, v1, fm_subst0; cbn [fm_subst tm_subst];
          rewrite !(tm_subst_AlignedIter comb _ _ _ _ _ Hcomb_ty), !tm_subst_scons_shift;
          unfold aligned_bound; cbn [tm_subst scons]; rewrite !tm_subst_nat_tally, ?tm_subst_ZeroN1.
        assert (Hz : has_type G TmZeroN1 TyN1) by (apply has_type_ZeroN1; exact Hctx).
        assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
        apply ND_ImpI; [apply WF_Sub; [exact Hz | exact HM] |].
        set (D1 := FmSub TyN1 TyN1 TmZeroN1 M :: Delta).
        assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; [exact Hz | exact HM] | exact HDel]).
        pose proof (aligned_iter_zero_nd comb Hcomb_ty G D1 M u v HD1 HM Hu Hv) as Hz_eq.
        assert (Hf_f : has_type (TyAlignSt :: G) (TmFst (TmVar 0)) TyN1)
          by (apply T_Fst with (tau := TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
        pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf_f Hz_eq) as Hcf; unfold tm_subst0 in Hcf; simpl in Hcf.
        apply ND_AndI.
        + eapply ipv_eq_trans; [exact Hcf | apply ND_Ax; [exact HD1 | apply (Ax_D2_Fst Intuitionistic G TyN1 TyW2 _ _ Hz Hnil)]].
        + assert (Hfn : has_type (TyAlignSt :: G) (TmNorm (TmVar 0)) TyN1)
            by (apply (T_Norm _ _ TyAlignSt), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
          pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfn Hz_eq) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
          assert (Hp : muIPV_nd G D1 (FmEq TyN1 (TmNorm (TmPair TmZeroN1 (TmNil TyTwo)))
                                                (TmSucc (TmAdd (TmNorm TmZeroN1) (TmNorm (TmNil TyTwo))))))
            by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Pair Intuitionistic G TyN1 TyW2 _ _ Hz Hnil)]).
          pose proof (norm_Nil_eq_3_nd G D1 TyTwo eq_refl Hctx HD1) as Hnn.
          assert (Hn0 : muIPV_nd G D1 (FmEq TyN1 (TmNorm TmZeroN1) (nat_tally 3)))
            by (eapply ipv_eq_trans; [apply (norm_ZeroN1_eq_Nil_nd G D1 TyTwo eq_refl Hctx HD1) | exact Hnn]).
          pose proof (ipv_add_cong_nd G D1 _ _ _ _ Hn0 Hnn) as Hadd3.
          assert (Ht3 : has_type G (nat_tally 3) TyN1) by (apply has_type_nat_tally; exact Hctx).
          assert (H33 : muIPV_nd G D1 (FmEq TyN1 (TmAdd (nat_tally 3) (nat_tally 3)) (nat_tally 6))).
          { pose proof (add_iter_succ_l_nd 3 G D1 TmZeroN1 (nat_tally 3) HD1 Hz Ht3) as Hs1.
            assert (Hs2 : muIPV_nd G D1 (FmEq TyN1 (TmAdd TmZeroN1 (nat_tally 3)) (nat_tally 3)))
              by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddZero Intuitionistic G _ Ht3)]).
            eapply ipv_eq_trans; [exact Hs1 | do 3 apply ipv_succ_cong_nd; exact Hs2]. }
          assert (Hn_p0 : muIPV_nd G D1 (FmEq TyN1 (TmNorm (TmPair TmZeroN1 (TmNil TyTwo))) (nat_tally 7)))
            by (eapply ipv_eq_trans; [exact Hp | apply ipv_succ_cong_nd; eapply ipv_eq_trans; [exact Hadd3 | exact H33]]).
          eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hnc | exact Hn_p0] |].
          apply ipv_le_add_l_nd; [exact HD1 | apply T_Mul; [exact Hz | apply has_type_nat_tally; exact Hctx] | apply has_type_nat_tally; exact Hctx].
      - (* Step m -> TmSucc m *)
        set (G1 := TyN1 :: G); set (D1 := phi :: map fm_shift Delta).
        assert (HD1 : Forall (wf_fm G1) D1)
          by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
        replace (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi)
          with (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) M1)
                  (FmAnd (FmEq TyN1 (TmFst (TmAlignedIter comb M1 u1 v1 (TmSucc (TmVar 0)))) (TmSucc (TmVar 0)))
                         (FmSub TyN1 TyN1 (TmNorm (TmAlignedIter comb M1 u1 v1 (TmSucc (TmVar 0)))) (aligned_bound (TmSucc (TmVar 0)))))).
        2: { unfold phi, aligned_bound; cbn [fm_subst tm_subst];
             rewrite !(tm_subst_AlignedIter comb _ _ _ _ _ Hcomb_ty), !tm_subst_nat_tally; cbn [tm_subst scons].
             assert (Hsh1 : forall x, tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) (tm_shift x) = tm_shift x)
               by (intro x; unfold tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
             unfold M1, u1, v1; rewrite !Hsh1; reflexivity. }
        apply ND_ImpI; [apply WF_Sub; [apply has_type_Succ; exact Hv0 | exact HM1] |].
        set (D2 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) M1 :: D1).
        assert (HD2 : Forall (wf_fm G1) D2)
          by (constructor; [apply WF_Sub; [apply has_type_Succ; exact Hv0 | exact HM1] | exact HD1]).
        assert (Hsm_M1 : muIPV_nd G1 D2 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) M1))
          by (apply ND_Hyp; [exact Hc1 | exact HD2 | left; reflexivity]).
        assert (Hm_M1 : muIPV_nd G1 D2 (FmSub TyN1 TyN1 (TmVar 0) M1))
          by (eapply ipv_sub_trans; [apply n_sub_succ_n_nd; [exact HD2 | exact Hv0] | exact Hsm_M1]).
        assert (HIH : muIPV_nd G1 D2
          (FmAnd (FmEq TyN1 (TmFst (TmAlignedIter comb M1 u1 v1 (TmVar 0))) (TmVar 0))
                 (FmSub TyN1 TyN1 (TmNorm (TmAlignedIter comb M1 u1 v1 (TmVar 0))) (aligned_bound (TmVar 0)))))
          by (exact (ND_ImpE _ _ _ _ _ _ (ND_Hyp _ _ G1 D2 phi Hc1 HD2 (or_intror (or_introl eq_refl))) Hm_M1)).
        pose proof (aligned_iter_succ_cond_nd comb Hcomb_ty Hcomb_norm G1 D2 M1 u1 v1 (TmVar 0)
                      HD2 HM1 Hu1 Hv1 Hv0 Hsm_M1
                      (ND_AndE1 _ _ _ _ _ _ HIH) (ND_AndE2 _ _ _ _ _ _ HIH)) as Hstep.
        set (j_m := sub_N1_tm M1 (TmSucc (TmVar 0))).
        set (ou_m := TmHeadOptW2 (TmDropList TyTwo u1 j_m)).
        set (ov_m := TmHeadOptW2 (TmDropList TyTwo v1 j_m)).
        set (st := TmAlignedIter comb M1 u1 v1 (TmVar 0)).
        assert (Hjm : has_type G1 j_m TyN1) by (apply has_type_sub_N1_tm; [exact HM1 | apply has_type_Succ; exact Hv0]).
        assert (Hou : has_type G1 ou_m TyOptBit) by (apply has_type_HeadOptW2, has_type_DropList; [reflexivity | exact Hu1 | exact Hjm]).
        assert (Hov : has_type G1 ov_m TyOptBit) by (apply has_type_HeadOptW2, has_type_DropList; [reflexivity | exact Hv1 | exact Hjm]).
        assert (Hst : has_type G1 st TyAlignSt) by (apply has_type_AlignedIter; [exact Hcomb_ty | exact HM1 | exact Hu1 | exact Hv1 | exact Hv0]).
        assert (Hcomb_t : has_type G1 (comb_ap3 comb ou_m ov_m (TmSnd st)) TyW2)
          by (apply has_type_comb_ap3; [exact Hcomb_ty | exact Hou | exact Hov | apply T_Snd with (sigma := TyN1); exact Hst]).
        assert (Hf_f : has_type (TyAlignSt :: G1) (TmFst (TmVar 0)) TyN1)
          by (apply T_Fst with (tau := TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
        assert (Hf_n : has_type (TyAlignSt :: G1) (TmNorm (TmVar 0)) TyN1)
          by (apply (T_Norm _ _ TyAlignSt), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_f Hstep) as Hcf; unfold tm_subst0 in Hcf; simpl in Hcf.
        pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hf_n Hstep) as Hcn; unfold tm_subst0 in Hcn; simpl in Hcn.
        apply ND_AndI.
        + eapply ipv_eq_trans; [exact Hcf | apply ND_Ax; [exact HD2 | apply (Ax_D2_Fst Intuitionistic G1 TyN1 TyW2 _ _ (has_type_Succ _ _ Hv0) Hcomb_t)]].
        + eapply ipv_sub_eq_l;
            [ apply ipv_eq_sym; exact Hcn
            | exact (aligned_pair_norm_step_nd G1 D2 (TmVar 0) st ou_m ov_m HD2 Hv0 Hst Hou Hov
                       (ND_AndE1 _ _ _ _ _ _ HIH) (ND_AndE2 _ _ _ _ _ _ HIH)) ]. }
    unfold phi, M1, u1, v1, aligned_bound, fm_subst0 in Hprv; cbn [fm_subst tm_subst] in Hprv;
      rewrite !(tm_subst_AlignedIter comb _ _ _ _ _ Hcomb_ty), !tm_subst_scons_shift, !tm_subst_nat_tally in Hprv;
      cbn [tm_subst scons] in Hprv.
    exact (ND_ImpE _ _ _ _ _ _ Hprv Hm_M).
  Qed.

  Lemma aligned_iter_zero_snd_nd : forall G Delta M u v,
    Forall (wf_fm G) Delta ->
    has_type G M TyN1 ->
    has_type G u TyW2 ->
    has_type G v TyW2 ->
    muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmAlignedIter comb M u v TmZeroN1)) (TmNil TyTwo)).
  Proof.
    intros G Delta M u v HDel HM Hu Hv; pose proof (has_type_wf_ctx _ _ _ HM) as Hctx.
    pose proof (aligned_iter_zero_nd comb Hcomb_ty G Delta M u v HDel HM Hu Hv) as Hz.
    assert (Hf_s : has_type (TyAlignSt :: G) (TmSnd (TmVar 0)) TyW2)
      by (apply T_Snd with (sigma := TyN1); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s Hz) as Hcs; unfold tm_subst0 in Hcs; simpl in Hcs.
    eapply ipv_eq_trans;
      [ exact Hcs
      | apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyN1 TyW2 _ _ (has_type_ZeroN1 G Hctx) (has_type_Nil G TyTwo eq_refl Hctx))] ].
  Qed.

  Lemma aligned_iter_succ_snd_nd : forall G Delta M u v m,
    Forall (wf_fm G) Delta ->
    has_type G M TyN1 ->
    has_type G u TyW2 ->
    has_type G v TyW2 ->
    has_type G m TyN1 ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc m) M) ->
    muIPV_nd G Delta
      (FmEq TyW2 (TmSnd (TmAlignedIter comb M u v (TmSucc m)))
        (comb_ap3 comb
          (TmHeadOptW2 (TmDropList TyTwo u (sub_N1_tm M (TmSucc m))))
          (TmHeadOptW2 (TmDropList TyTwo v (sub_N1_tm M (TmSucc m))))
          (TmSnd (TmAlignedIter comb M u v m)))).
  Proof.
    intros G Delta M u v m HDel HM Hu Hv Hm Hsm_M; pose proof (has_type_wf_ctx _ _ _ HM) as Hctx.
    assert (Hm_M : muIPV_nd G Delta (FmSub TyN1 TyN1 m M))
      by (eapply ipv_sub_trans; [apply n_sub_succ_n_nd; [exact HDel | exact Hm] | exact Hsm_M]).
    pose proof (aligned_iter_inv_nd G Delta M u v m HDel HM Hu Hv Hm Hm_M) as Hinv.
    pose proof (aligned_iter_succ_cond_nd comb Hcomb_ty Hcomb_norm G Delta M u v m HDel HM Hu Hv Hm Hsm_M
                  (ND_AndE1 _ _ _ _ _ _ Hinv) (ND_AndE2 _ _ _ _ _ _ Hinv)) as Hstep.
    assert (Hf_s : has_type (TyAlignSt :: G) (TmSnd (TmVar 0)) TyW2)
      by (apply T_Snd with (sigma := TyN1); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s Hstep) as Hcs; unfold tm_subst0 in Hcs; simpl in Hcs.
    assert (Hjm : has_type G (sub_N1_tm M (TmSucc m)) TyN1) by (apply has_type_sub_N1_tm; [exact HM | apply has_type_Succ; exact Hm]).
    assert (Hcomb_t : has_type G (comb_ap3 comb (TmHeadOptW2 (TmDropList TyTwo u (sub_N1_tm M (TmSucc m))))
                                                (TmHeadOptW2 (TmDropList TyTwo v (sub_N1_tm M (TmSucc m))))
                                                (TmSnd (TmAlignedIter comb M u v m))) TyW2)
      by (apply has_type_comb_ap3;
            [ exact Hcomb_ty
            | apply has_type_HeadOptW2, has_type_DropList; [reflexivity | exact Hu | exact Hjm]
            | apply has_type_HeadOptW2, has_type_DropList; [reflexivity | exact Hv | exact Hjm]
            | apply T_Snd with (sigma := TyN1), has_type_AlignedIter; [exact Hcomb_ty | exact HM | exact Hu | exact Hv | exact Hm] ]).
    eapply ipv_eq_trans;
      [ exact Hcs
      | apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyN1 TyW2 _ _ (has_type_Succ _ _ Hm) Hcomb_t)] ].
  Qed.

  Lemma aligned_pad_M_nd : forall G Delta M u v m,
    Forall (wf_fm G) Delta ->
    has_type G M TyN1 ->
    has_type G u TyW2 ->
    has_type G v TyW2 ->
    has_type G m TyN1 ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (TmListLen TyTwo u) M) ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (TmListLen TyTwo v) M) ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 m M) ->
    muIPV_nd G Delta
      (FmEq TyW2 (TmSnd (TmAlignedIter comb (TmSucc M) u v (TmSucc m)))
                 (TmSnd (TmAlignedIter comb M u v m))).
  Proof.
    intros G Delta M u v m HDel HM Hu Hv Hm Hlu Hlv Hm_M.
    pose proof (has_type_wf_ctx _ _ _ HM) as Hctx.
    assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    set (M1 := tm_shift M); set (u1 := tm_shift u); set (v1 := tm_shift v).
    assert (HM1 : has_type (TyN1 :: G) M1 TyN1) by (apply has_type_weaken; [reflexivity | exact HM]).
    assert (Hu1 : has_type (TyN1 :: G) u1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hu]).
    assert (Hv1 : has_type (TyN1 :: G) v1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hv]).
    assert (Hv0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
    set (phi := FmImp (FmSub TyN1 TyN1 (TmVar 0) M1)
                  (FmEq TyW2 (TmSnd (TmAlignedIter comb (TmSucc M1) u1 v1 (TmSucc (TmVar 0))))
                             (TmSnd (TmAlignedIter comb M1 u1 v1 (TmVar 0))))).
    assert (Hwphi : wf_fm (TyN1 :: G) phi)
      by (unfold phi; apply WF_Imp;
            [ apply WF_Sub; [exact Hv0 | exact HM1]
            | apply WF_Eq;
                [ apply T_Snd with (sigma := TyN1), has_type_AlignedIter; [exact Hcomb_ty | apply has_type_Succ; exact HM1 | exact Hu1 | exact Hv1 | apply has_type_Succ; exact Hv0]
                | apply T_Snd with (sigma := TyN1), has_type_AlignedIter; [exact Hcomb_ty | exact HM1 | exact Hu1 | exact Hv1 | exact Hv0] ] ]).
    assert (Hprv : muIPV_nd G Delta (fm_subst0 m phi)).
    { apply (ipv_n1_ind_nd G Delta m phi HDel Hm Hwphi (D0_Imp _ _ (D0_Sub _ _ _ _) (D0_Eq _ _ _))).
      - (* Base m = 0 *)
        unfold phi, M1, u1, v1, fm_subst0; cbn [fm_subst tm_subst];
          rewrite !(tm_subst_AlignedIter comb _ _ _ _ _ Hcomb_ty), ?tm_subst_Succ_local, !tm_subst_scons_shift;
          cbn [tm_subst scons]; rewrite ?tm_subst_ZeroN1.
        assert (Hz : has_type G TmZeroN1 TyN1) by (apply has_type_ZeroN1; exact Hctx).
        assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
        assert (Hnone : has_type G (TmInl TyOne TyTwo TmUnit) TyOptBit) by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
        apply ND_ImpI; [apply WF_Sub; [exact Hz | exact HM] |].
        set (D1 := FmSub TyN1 TyN1 TmZeroN1 M :: Delta).
        assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; [exact Hz | exact HM] | exact HDel]).
        assert (HwzM : wf_fm G (FmSub TyN1 TyN1 TmZeroN1 M)) by (apply WF_Sub; [exact Hz | exact HM]).
        assert (Hs0_sM : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmSucc M)))
          by (apply ipv_succ_mono, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
        pose proof (aligned_iter_succ_snd_nd G D1 (TmSucc M) u v TmZeroN1 HD1 (has_type_Succ _ _ HM) Hu Hv Hz Hs0_sM) as Hstep0.
        assert (Hsub0 : muIPV_nd G D1 (FmEq TyN1 (sub_N1_tm (TmSucc M) (TmSucc TmZeroN1)) M))
          by (eapply ipv_eq_trans; [apply sub_N1_succ_succ_nd; [exact HD1 | exact HM | exact Hz] | apply sub_N1_zero_nd; [exact HD1 | exact HM]]).
        assert (Hdrop_eq : forall w (Hw : has_type G w TyW2),
          muIPV_nd G Delta (FmSub TyN1 TyN1 (TmListLen TyTwo w) M) ->
          muIPV_nd G D1 (FmEq TyOptBit (TmHeadOptW2 (TmDropList TyTwo w (sub_N1_tm (TmSucc M) (TmSucc TmZeroN1))))
                                       (TmInl TyOne TyTwo TmUnit))).
        { intros w Hw Hlw.
          assert (Hfd : has_type (TyN1 :: G) (TmHeadOptW2 (TmDropList TyTwo (tm_shift w) (TmVar 0))) TyOptBit)
            by (apply has_type_HeadOptW2, has_type_DropList; [reflexivity | apply has_type_weaken; [reflexivity | exact Hw] | exact Hv0]).
          pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfd Hsub0) as Hc1';
            unfold tm_subst0 in Hc1'; rewrite !tm_subst_HeadOptW2, !tm_subst_DropList, !tm_subst_scons_shift in Hc1'; cbn [tm_subst scons] in Hc1'.
          pose proof (drop_list_ge_len_nd G D1 TyTwo w M eq_refl HD1 Hw HM
                        (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwzM Hlw)) as Hdn.
          assert (Hfh : has_type (TyW2 :: G) (TmHeadOptW2 (TmVar 0)) TyOptBit)
            by (apply has_type_HeadOptW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
          pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfh Hdn) as Hc2';
            unfold tm_subst0 in Hc2'; rewrite !tm_subst_HeadOptW2 in Hc2'; cbn [tm_subst scons] in Hc2'.
          eapply ipv_eq_trans; [exact Hc1' | eapply ipv_eq_trans; [exact Hc2' | apply head_opt_W2_nil_nd; [exact Hctx | exact HD1]]]. }
        assert (Hj0 : has_type G (sub_N1_tm (TmSucc M) (TmSucc TmZeroN1)) TyN1)
          by (apply has_type_sub_N1_tm; [apply has_type_Succ; exact HM | apply has_type_Succ; exact Hz]).
        pose proof (comb_ap3_cong_nd G D1 comb _ _ _ _ _ _ HD1 Hcomb_ty
                      (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl Hu Hj0)) Hnone
                      (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl Hv Hj0)) Hnone
                      (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty (has_type_Succ _ _ HM) Hu Hv Hz)) Hnil
                      (Hdrop_eq u Hu Hlu) (Hdrop_eq v Hv Hlv)
                      (aligned_iter_zero_snd_nd G D1 (TmSucc M) u v HD1 (has_type_Succ _ _ HM) Hu Hv)) as Hcc.
        eapply ipv_eq_trans; [exact Hstep0 | eapply ipv_eq_trans; [exact Hcc |]].
        eapply ipv_eq_trans; [apply Hcomb_empty; [exact Hctx | exact HD1] |].
        apply ipv_eq_sym, aligned_iter_zero_snd_nd; [exact HD1 | exact HM | exact Hu | exact Hv].
      - (* Step m -> TmSucc m *)
        set (G1 := TyN1 :: G); set (D1 := phi :: map fm_shift Delta).
        assert (HD1 : Forall (wf_fm G1) D1)
          by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
        replace (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi)
          with (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) M1)
                  (FmEq TyW2 (TmSnd (TmAlignedIter comb (TmSucc M1) u1 v1 (TmSucc (TmSucc (TmVar 0)))))
                             (TmSnd (TmAlignedIter comb M1 u1 v1 (TmSucc (TmVar 0)))))).
        2: { unfold phi; cbn [fm_subst tm_subst];
             rewrite !(tm_subst_AlignedIter comb _ _ _ _ _ Hcomb_ty), ?tm_subst_Succ_local; cbn [tm_subst scons].
             assert (Hsh1 : forall x, tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) (tm_shift x) = tm_shift x)
               by (intro x; unfold tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
             unfold M1, u1, v1; rewrite !Hsh1; reflexivity. }
        apply ND_ImpI; [apply WF_Sub; [apply has_type_Succ; exact Hv0 | exact HM1] |].
        set (D2 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) M1 :: D1).
        assert (HD2 : Forall (wf_fm G1) D2)
          by (constructor; [apply WF_Sub; [apply has_type_Succ; exact Hv0 | exact HM1] | exact HD1]).
        assert (Hsm_M1 : muIPV_nd G1 D2 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) M1))
          by (apply ND_Hyp; [exact Hc1 | exact HD2 | left; reflexivity]).
        assert (Hm_M1 : muIPV_nd G1 D2 (FmSub TyN1 TyN1 (TmVar 0) M1))
          by (eapply ipv_sub_trans; [apply n_sub_succ_n_nd; [exact HD2 | exact Hv0] | exact Hsm_M1]).
        assert (HIH : muIPV_nd G1 D2
          (FmEq TyW2 (TmSnd (TmAlignedIter comb (TmSucc M1) u1 v1 (TmSucc (TmVar 0))))
                     (TmSnd (TmAlignedIter comb M1 u1 v1 (TmVar 0)))))
          by (exact (ND_ImpE _ _ _ _ _ _ (ND_Hyp _ _ G1 D2 phi Hc1 HD2 (or_intror (or_introl eq_refl))) Hm_M1)).
        pose proof (aligned_iter_succ_snd_nd G1 D2 (TmSucc M1) u1 v1 (TmSucc (TmVar 0))
                      HD2 (has_type_Succ _ _ HM1) Hu1 Hv1 (has_type_Succ _ _ Hv0) (ipv_succ_mono _ _ _ _ Hsm_M1)) as HsL.
        pose proof (aligned_iter_succ_snd_nd G1 D2 M1 u1 v1 (TmVar 0)
                      HD2 HM1 Hu1 Hv1 Hv0 Hsm_M1) as HsR.
        pose proof (sub_N1_succ_succ_nd G1 D2 M1 (TmSucc (TmVar 0)) HD2 HM1 (has_type_Succ _ _ Hv0)) as Hsub_eq.
        assert (Hhd_eq : forall w1 (Hw1 : has_type G1 w1 TyW2),
          muIPV_nd G1 D2
            (FmEq TyOptBit (TmHeadOptW2 (TmDropList TyTwo w1 (sub_N1_tm (TmSucc M1) (TmSucc (TmSucc (TmVar 0))))))
                           (TmHeadOptW2 (TmDropList TyTwo w1 (sub_N1_tm M1 (TmSucc (TmVar 0))))))).
        { intros w1 Hw1.
          assert (Hfd : has_type (TyN1 :: G1) (TmHeadOptW2 (TmDropList TyTwo (tm_shift w1) (TmVar 0))) TyOptBit)
            by (apply has_type_HeadOptW2, has_type_DropList;
                  [ reflexivity | apply has_type_weaken; [reflexivity | exact Hw1]
                  | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity] ]).
          pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hfd Hsub_eq) as Hc';
            unfold tm_subst0 in Hc'; rewrite !tm_subst_HeadOptW2, !tm_subst_DropList, !tm_subst_scons_shift in Hc';
            cbn [tm_subst scons] in Hc'; exact Hc'. }
        assert (HjL : has_type G1 (sub_N1_tm (TmSucc M1) (TmSucc (TmSucc (TmVar 0)))) TyN1)
          by (apply has_type_sub_N1_tm; [apply has_type_Succ; exact HM1 | do 2 apply has_type_Succ; exact Hv0]).
        assert (HjR : has_type G1 (sub_N1_tm M1 (TmSucc (TmVar 0))) TyN1)
          by (apply has_type_sub_N1_tm; [exact HM1 | apply has_type_Succ; exact Hv0]).
        pose proof (comb_ap3_cong_nd G1 D2 comb _ _ _ _ _ _ HD2 Hcomb_ty
                      (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl Hu1 HjL))
                      (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl Hu1 HjR))
                      (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl Hv1 HjL))
                      (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl Hv1 HjR))
                      (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty (has_type_Succ _ _ HM1) Hu1 Hv1 (has_type_Succ _ _ Hv0)))
                      (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty HM1 Hu1 Hv1 Hv0))
                      (Hhd_eq u1 Hu1) (Hhd_eq v1 Hv1) HIH) as Hcc.
        eapply ipv_eq_trans; [exact HsL | eapply ipv_eq_trans; [exact Hcc | apply ipv_eq_sym; exact HsR]]. }
    unfold phi, M1, u1, v1, fm_subst0 in Hprv; cbn [fm_subst tm_subst] in Hprv;
      rewrite !(tm_subst_AlignedIter comb _ _ _ _ _ Hcomb_ty), ?tm_subst_Succ_local, !tm_subst_scons_shift in Hprv;
      cbn [tm_subst scons] in Hprv.
    exact (ND_ImpE _ _ _ _ _ _ Hprv Hm_M).
  Qed.

  Lemma aligned_pad_top_nd : forall G Delta M u v,
    Forall (wf_fm G) Delta ->
    has_type G M TyN1 ->
    has_type G u TyW2 ->
    has_type G v TyW2 ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (TmListLen TyTwo u) M) ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (TmListLen TyTwo v) M) ->
    muIPV_nd G Delta
      (FmEq TyW2 (TmSnd (TmAlignedIter comb (TmSucc M) u v (TmSucc M)))
                 (TmSnd (TmAlignedIter comb M u v M))).
  Proof.
    intros G Delta M u v HDel HM Hu Hv Hlu Hlv.
    exact (aligned_pad_M_nd G Delta M u v M HDel HM Hu Hv HM Hlu Hlv
             (sub_refl_nd TyN1 G Delta M eq_refl HDel HM)).
  Qed.

  Lemma aligned_shift_step_nd : forall G Delta M u1 u0 v1 v0,
    Forall (wf_fm G) Delta ->
    has_type G M TyN1 ->
    has_type G u1 TyW2 -> has_type G u0 TyW2 ->
    has_type G v1 TyW2 -> has_type G v0 TyW2 ->
    muIPV_nd G Delta
      (FmForall TyN1 (FmEq TyW2 (TmDropList TyTwo (tm_shift u1) (TmSucc (TmVar 0)))
                                (TmDropList TyTwo (tm_shift u0) (TmVar 0)))) ->
    muIPV_nd G Delta
      (FmForall TyN1 (FmEq TyW2 (TmDropList TyTwo (tm_shift v1) (TmSucc (TmVar 0)))
                                (TmDropList TyTwo (tm_shift v0) (TmVar 0)))) ->
    muIPV_nd G Delta
      (FmEq TyW2 (TmSnd (TmAlignedIter comb (TmSucc M) u1 v1 (TmSucc M)))
                 (comb_ap3 comb (TmHeadOptW2 u1) (TmHeadOptW2 v1)
                   (TmSnd (TmAlignedIter comb M u0 v0 M)))).
  Proof.
    intros G Delta M u1 u0 v1 v0 HDel HM Hu1 Hu0 Hv1 Hv0_t Hush Hvsh.
    pose proof (has_type_wf_ctx _ _ _ HM) as Hctx.
    assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    set (M_1 := tm_shift M);
      set (u1_1 := tm_shift u1); set (u0_1 := tm_shift u0);
      set (v1_1 := tm_shift v1); set (v0_1 := tm_shift v0).
    assert (HM_1 : has_type (TyN1 :: G) M_1 TyN1) by (apply has_type_weaken; [reflexivity | exact HM]).
    assert (Hu1_1 : has_type (TyN1 :: G) u1_1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hu1]).
    assert (Hu0_1 : has_type (TyN1 :: G) u0_1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hu0]).
    assert (Hv1_1 : has_type (TyN1 :: G) v1_1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hv1]).
    assert (Hv0_1 : has_type (TyN1 :: G) v0_1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hv0_t]).
    assert (Hv0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
    (* First prove forall m \sqsubseteq M, R(S M, u1, v1, m) = R(M, u0, v0, m) *)
    set (phi := FmImp (FmSub TyN1 TyN1 (TmVar 0) M_1)
                  (FmEq TyW2 (TmSnd (TmAlignedIter comb (TmSucc M_1) u1_1 v1_1 (TmVar 0)))
                             (TmSnd (TmAlignedIter comb M_1 u0_1 v0_1 (TmVar 0))))).
    assert (Hwphi : wf_fm (TyN1 :: G) phi)
      by (unfold phi; apply WF_Imp;
            [ apply WF_Sub; [exact Hv0 | exact HM_1]
            | apply WF_Eq;
                [ apply T_Snd with (sigma := TyN1), has_type_AlignedIter; [exact Hcomb_ty | apply has_type_Succ; exact HM_1 | exact Hu1_1 | exact Hv1_1 | exact Hv0]
                | apply T_Snd with (sigma := TyN1), has_type_AlignedIter; [exact Hcomb_ty | exact HM_1 | exact Hu0_1 | exact Hv0_1 | exact Hv0] ] ]).
    assert (Hloop : muIPV_nd G Delta (fm_subst0 M phi)).
    { apply (ipv_n1_ind_nd G Delta M phi HDel HM Hwphi (D0_Imp _ _ (D0_Sub _ _ _ _) (D0_Eq _ _ _))).
      - unfold phi, M_1, u1_1, u0_1, v1_1, v0_1, fm_subst0; cbn [fm_subst tm_subst];
          rewrite !(tm_subst_AlignedIter comb _ _ _ _ _ Hcomb_ty), ?tm_subst_Succ_local, !tm_subst_scons_shift;
          cbn [tm_subst scons]; rewrite ?tm_subst_ZeroN1.
        assert (Hz : has_type G TmZeroN1 TyN1) by (apply has_type_ZeroN1; exact Hctx).
        apply ND_ImpI; [apply WF_Sub; [exact Hz | exact HM] |].
        set (D1 := FmSub TyN1 TyN1 TmZeroN1 M :: Delta).
        assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; [exact Hz | exact HM] | exact HDel]).
        eapply ipv_eq_trans;
          [ apply aligned_iter_zero_snd_nd; [exact HD1 | apply has_type_Succ; exact HM | exact Hu1 | exact Hv1]
          | apply ipv_eq_sym, aligned_iter_zero_snd_nd; [exact HD1 | exact HM | exact Hu0 | exact Hv0_t] ].
      - set (G1 := TyN1 :: G); set (D1 := phi :: map fm_shift Delta).
        assert (HD1 : Forall (wf_fm G1) D1)
          by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
        replace (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi)
          with (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) M_1)
                  (FmEq TyW2 (TmSnd (TmAlignedIter comb (TmSucc M_1) u1_1 v1_1 (TmSucc (TmVar 0))))
                             (TmSnd (TmAlignedIter comb M_1 u0_1 v0_1 (TmSucc (TmVar 0)))))).
        2: { unfold phi; cbn [fm_subst tm_subst];
             rewrite !(tm_subst_AlignedIter comb _ _ _ _ _ Hcomb_ty), ?tm_subst_Succ_local; cbn [tm_subst scons].
             assert (Hsh1 : forall x, tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) (tm_shift x) = tm_shift x)
               by (intro x; unfold tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
             unfold M_1, u1_1, u0_1, v1_1, v0_1; rewrite !Hsh1; reflexivity. }
        apply ND_ImpI; [apply WF_Sub; [apply has_type_Succ; exact Hv0 | exact HM_1] |].
        set (D2 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) M_1 :: D1).
        assert (HD2 : Forall (wf_fm G1) D2)
          by (constructor; [apply WF_Sub; [apply has_type_Succ; exact Hv0 | exact HM_1] | exact HD1]).
        assert (Hsm_M1 : muIPV_nd G1 D2 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) M_1))
          by (apply ND_Hyp; [exact Hc1 | exact HD2 | left; reflexivity]).
        assert (Hm_M1 : muIPV_nd G1 D2 (FmSub TyN1 TyN1 (TmVar 0) M_1))
          by (eapply ipv_sub_trans; [apply n_sub_succ_n_nd; [exact HD2 | exact Hv0] | exact Hsm_M1]).
        assert (HIH : muIPV_nd G1 D2
          (FmEq TyW2 (TmSnd (TmAlignedIter comb (TmSucc M_1) u1_1 v1_1 (TmVar 0)))
                     (TmSnd (TmAlignedIter comb M_1 u0_1 v0_1 (TmVar 0)))))
          by (exact (ND_ImpE _ _ _ _ _ _ (ND_Hyp _ _ G1 D2 phi Hc1 HD2 (or_intror (or_introl eq_refl))) Hm_M1)).
        assert (Hsm_sM1 : muIPV_nd G1 D2 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc M_1)))
          by (apply ipv_succ_mono; exact Hm_M1).
        pose proof (aligned_iter_succ_snd_nd G1 D2 (TmSucc M_1) u1_1 v1_1 (TmVar 0)
                      HD2 (has_type_Succ _ _ HM_1) Hu1_1 Hv1_1 Hv0 Hsm_sM1) as HsL.
        pose proof (aligned_iter_succ_snd_nd G1 D2 M_1 u0_1 v0_1 (TmVar 0)
                      HD2 HM_1 Hu0_1 Hv0_1 Hv0 Hsm_M1) as HsR.
        (* (S M_1) - (S x) = M_1 - x = S (M_1 - S x) *)
        assert (Hj_eq : muIPV_nd G1 D2
          (FmEq TyN1 (sub_N1_tm (TmSucc M_1) (TmSucc (TmVar 0)))
                     (TmSucc (sub_N1_tm M_1 (TmSucc (TmVar 0))))))
          by (eapply ipv_eq_trans;
                [ apply sub_N1_succ_succ_nd; [exact HD2 | exact HM_1 | exact Hv0]
                | apply sub_N1_succ_step_nd; [exact HD2 | exact HM_1 | exact Hv0 | exact Hsm_M1] ]).
        set (jR := sub_N1_tm M_1 (TmSucc (TmVar 0))).
        assert (HjR : has_type G1 jR TyN1) by (apply has_type_sub_N1_tm; [exact HM_1 | apply has_type_Succ; exact Hv0]).
        assert (HjL : has_type G1 (sub_N1_tm (TmSucc M_1) (TmSucc (TmVar 0))) TyN1)
          by (apply has_type_sub_N1_tm; [apply has_type_Succ; exact HM_1 | apply has_type_Succ; exact Hv0]).
        assert (Hhd_sh : forall w1 w0 (Hw1 : has_type G w1 TyW2) (Hw0 : has_type G w0 TyW2),
          muIPV_nd G Delta
            (FmForall TyN1 (FmEq TyW2 (TmDropList TyTwo (tm_shift w1) (TmSucc (TmVar 0)))
                                      (TmDropList TyTwo (tm_shift w0) (TmVar 0)))) ->
          muIPV_nd G1 D2
            (FmEq TyOptBit (TmHeadOptW2 (TmDropList TyTwo (tm_shift w1) (sub_N1_tm (TmSucc M_1) (TmSucc (TmVar 0)))))
                           (TmHeadOptW2 (TmDropList TyTwo (tm_shift w0) jR)))).
        { intros w1 w0 Hw1 Hw0 Hwsh.
          assert (Hfd : has_type (TyN1 :: G1) (TmHeadOptW2 (TmDropList TyTwo (tm_shift (tm_shift w1)) (TmVar 0))) TyOptBit)
            by (apply has_type_HeadOptW2, has_type_DropList;
                  [ reflexivity | do 2 (apply has_type_weaken; [reflexivity |]); exact Hw1
                  | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity] ]).
          pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hfd Hj_eq) as Hc1';
            unfold tm_subst0 in Hc1'; rewrite !tm_subst_HeadOptW2, !tm_subst_DropList, !tm_subst_scons_shift in Hc1';
            cbn [tm_subst scons] in Hc1'.
          pose proof (ND_Weak _ _ _ _ TyN1 _ eq_refl Hwsh) as Hwsh1.
          assert (Hwsh2 : muIPV_nd G1 D2
            (FmForall TyN1 (FmEq TyW2 (TmDropList TyTwo (tm_shift (tm_shift w1)) (TmSucc (TmVar 0)))
                                      (TmDropList TyTwo (tm_shift (tm_shift w0)) (TmVar 0))))).
          { unfold fm_shift in Hwsh1; cbn [fm_ren] in Hwsh1; rewrite !tm_ren_DropList, ?tm_ren_Succ_local in Hwsh1;
              cbn [tm_ren up_ren] in Hwsh1.
            replace (tm_ren (up_ren S) (tm_shift w1)) with (tm_shift (tm_shift w1)) in Hwsh1
              by (symmetry; unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
            replace (tm_ren (up_ren S) (tm_shift w0)) with (tm_shift (tm_shift w0)) in Hwsh1
              by (symmetry; unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
            apply ND_WeakHyp with (Delta1 := map fm_shift Delta);
              [exact HD2 | intros f Hf; right; right; exact Hf | exact Hwsh1]. }
          pose proof (ND_ForallE _ _ G1 D2 TyN1 _ jR HjR Hwsh2) as Hinst;
            unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
            rewrite !tm_subst_DropList, ?tm_subst_Succ_local, !tm_subst_scons_shift in Hinst;
            cbn [tm_subst scons] in Hinst.
          assert (Hfh : has_type (TyW2 :: G1) (TmHeadOptW2 (TmVar 0)) TyOptBit)
            by (apply has_type_HeadOptW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
          pose proof (ipv_eq_cong G1 D2 _ _ _ _ _ Hfh Hinst) as Hc2';
            unfold tm_subst0 in Hc2'; rewrite !tm_subst_HeadOptW2 in Hc2'; cbn [tm_subst scons] in Hc2'.
          exact (ipv_eq_trans _ _ _ _ _ _ Hc1' Hc2'). }
        pose proof (comb_ap3_cong_nd G1 D2 comb _ _ _ _ _ _ HD2 Hcomb_ty
                      (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl Hu1_1 HjL))
                      (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl Hu0_1 HjR))
                      (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl Hv1_1 HjL))
                      (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl Hv0_1 HjR))
                      (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty (has_type_Succ _ _ HM_1) Hu1_1 Hv1_1 Hv0))
                      (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty HM_1 Hu0_1 Hv0_1 Hv0))
                      (Hhd_sh u1 u0 Hu1 Hu0 Hush) (Hhd_sh v1 v0 Hv1 Hv0_t Hvsh) HIH) as Hcc.
        eapply ipv_eq_trans; [exact HsL | eapply ipv_eq_trans; [exact Hcc | apply ipv_eq_sym; exact HsR]]. }
    unfold phi, M_1, u1_1, u0_1, v1_1, v0_1, fm_subst0 in Hloop; cbn [fm_subst tm_subst] in Hloop;
      rewrite !(tm_subst_AlignedIter comb _ _ _ _ _ Hcomb_ty), ?tm_subst_Succ_local, !tm_subst_scons_shift in Hloop;
      cbn [tm_subst scons] in Hloop.
    pose proof (ND_ImpE _ _ _ _ _ _ Hloop (sub_refl_nd TyN1 G Delta M eq_refl HDel HM)) as Hmid.
    (* Now take one final outer step at m := M: sub_N1_tm (S M) (S M) = 0, drop(w, 0) = w! *)
    pose proof (aligned_iter_succ_snd_nd G Delta (TmSucc M) u1 v1 M HDel
                  (has_type_Succ _ _ HM) Hu1 Hv1 HM
                  (sub_refl_nd TyN1 G Delta (TmSucc M) eq_refl HDel (has_type_Succ _ _ HM))) as Htop.
    pose proof (sub_N1_diag_nd G Delta (TmSucc M) HDel (has_type_Succ _ _ HM)) as Hdiag.
    assert (Hhd0 : forall w (Hw : has_type G w TyW2),
      muIPV_nd G Delta
        (FmEq TyOptBit (TmHeadOptW2 (TmDropList TyTwo w (sub_N1_tm (TmSucc M) (TmSucc M))))
                       (TmHeadOptW2 w))).
    { intros w Hw.
      assert (Hfd : has_type (TyN1 :: G) (TmHeadOptW2 (TmDropList TyTwo (tm_shift w) (TmVar 0))) TyOptBit)
        by (apply has_type_HeadOptW2, has_type_DropList; [reflexivity | apply has_type_weaken; [reflexivity | exact Hw] | exact Hv0]).
      pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfd Hdiag) as Hc1';
        unfold tm_subst0 in Hc1'; rewrite !tm_subst_HeadOptW2, !tm_subst_DropList, !tm_subst_scons_shift in Hc1';
        cbn [tm_subst scons] in Hc1'.
      assert (Hfh : has_type (TyW2 :: G) (TmHeadOptW2 (TmVar 0)) TyOptBit)
        by (apply has_type_HeadOptW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
      pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfh (drop_list_zero_nd G Delta TyTwo w eq_refl HDel Hw)) as Hc2';
        unfold tm_subst0 in Hc2'; rewrite !tm_subst_HeadOptW2 in Hc2'; cbn [tm_subst scons] in Hc2'.
      exact (ipv_eq_trans _ _ _ _ _ _ Hc1' Hc2'). }
    assert (HjT : has_type G (sub_N1_tm (TmSucc M) (TmSucc M)) TyN1)
      by (apply has_type_sub_N1_tm; apply has_type_Succ; exact HM).
    pose proof (comb_ap3_cong_nd G Delta comb _ _ _ _ _ _ HDel Hcomb_ty
                  (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl Hu1 HjT))
                  (has_type_HeadOptW2 _ _ Hu1)
                  (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl Hv1 HjT))
                  (has_type_HeadOptW2 _ _ Hv1)
                  (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty (has_type_Succ _ _ HM) Hu1 Hv1 HM))
                  (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty HM Hu0 Hv0_t HM))
                  (Hhd0 u1 Hu1) (Hhd0 v1 Hv1) Hmid) as Hcc.
    exact (ipv_eq_trans _ _ _ _ _ _ Htop Hcc).
  Qed.

  (** Helper shift hypotheses for [[]] and [b :: w] *)
  Lemma drop_shift_nil_forall_nd : forall G Delta,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    muIPV_nd G Delta
      (FmForall TyN1 (FmEq TyW2 (TmDropList TyTwo (tm_shift (TmNil TyTwo)) (TmSucc (TmVar 0)))
                                (TmDropList TyTwo (tm_shift (TmNil TyTwo)) (TmVar 0)))).
  Proof.
    intros G Delta Hctx HDel.
    apply (ND_ForallI _ _ G Delta TyN1 _ eq_refl Hctx HDel).
    assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (HD1 : Forall (wf_fm (TyN1 :: G)) (map fm_shift Delta)) by (apply Forall_map_fm_shift; [reflexivity | exact HDel]).
    assert (Hv0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
    unfold tm_shift; rewrite ?tm_ren_Nil.
    eapply ipv_eq_trans;
      [ apply drop_list_nil_any_nd; [reflexivity | exact HD1 | apply has_type_Succ; exact Hv0]
      | apply ipv_eq_sym, drop_list_nil_any_nd; [reflexivity | exact HD1 | exact Hv0] ].
  Qed.

  Lemma drop_shift_cons_forall_nd : forall G Delta b w,
    Forall (wf_fm G) Delta ->
    has_type G b TyTwo ->
    has_type G w TyW2 ->
    muIPV_nd G Delta
      (FmForall TyN1 (FmEq TyW2 (TmDropList TyTwo (tm_shift (TmCons TyTwo b w)) (TmSucc (TmVar 0)))
                                (TmDropList TyTwo (tm_shift w) (TmVar 0)))).
  Proof.
    intros G Delta b w HDel Hb Hw; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
    apply (ND_ForallI _ _ G Delta TyN1 _ eq_refl Hctx HDel).
    assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (HD1 : Forall (wf_fm (TyN1 :: G)) (map fm_shift Delta)) by (apply Forall_map_fm_shift; [reflexivity | exact HDel]).
    assert (Hv0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
    replace (tm_shift (TmCons TyTwo b w)) with (TmCons TyTwo (tm_shift b) (tm_shift w))
      by (symmetry; apply tm_ren_Cons).
    apply drop_list_cons_succ_nd;
      [ reflexivity | exact HD1
      | apply has_type_weaken; [reflexivity | exact Hb]
      | apply has_type_weaken; [reflexivity | exact Hw]
      | exact Hv0 ].
  Qed.

  (** The 4 constructor equations for [\mathsf{TmAlignedW2}]! *)
  Lemma aligned_W2_nil_nil_nd : forall G Delta,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    muIPV_nd G Delta (FmEq TyW2 (TmAlignedW2 comb (TmNil TyTwo) (TmNil TyTwo)) (TmNil TyTwo)).
  Proof.
    intros G Delta Hctx HDel.
    unfold TmAlignedW2; cbv zeta.
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
    assert (Hz : has_type G TmZeroN1 TyN1) by (apply has_type_ZeroN1; exact Hctx).
    pose proof (list_len_nil_nd G Delta TyTwo eq_refl Hctx HDel) as Hln.
    assert (HM0 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmListLen TyTwo (TmNil TyTwo)) (TmListLen TyTwo (TmNil TyTwo))) TmZeroN1))
      by (eapply ipv_eq_trans; [exact (ipv_add_cong_nd G Delta _ _ _ _ Hln Hln) | apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G _ Hz)]]).
    assert (HMt : has_type G (TmAdd (TmListLen TyTwo (TmNil TyTwo)) (TmListLen TyTwo (TmNil TyTwo))) TyN1)
      by (apply T_Add; apply has_type_ListLen; exact Hnil).
    pose proof (ipv_aligned_iter_cong_nd G Delta comb _ _ _ _ _ _ HDel Hcomb_ty HMt Hz Hnil Hnil HMt Hz HM0 HM0) as Hic.
    assert (Hf_s : has_type (TyAlignSt :: G) (TmSnd (TmVar 0)) TyW2)
      by (apply T_Snd with (sigma := TyN1); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s Hic) as Hcs; unfold tm_subst0 in Hcs; simpl in Hcs.
    eapply ipv_eq_trans; [exact Hcs | apply aligned_iter_zero_snd_nd; [exact HDel | exact Hz | exact Hnil | exact Hnil]].
  Qed.

  Lemma aligned_W2_nil_cons_nd : forall G Delta b2 v,
    Forall (wf_fm G) Delta ->
    has_type G b2 TyTwo ->
    has_type G v TyW2 ->
    muIPV_nd G Delta
      (FmEq TyW2 (TmAlignedW2 comb (TmNil TyTwo) (TmCons TyTwo b2 v))
                 (comb_ap3 comb (TmInl TyOne TyTwo TmUnit) (TmInr TyOne TyTwo b2)
                   (TmAlignedW2 comb (TmNil TyTwo) v))).
  Proof.
    intros G Delta b2 v HDel Hb2 Hv; pose proof (has_type_wf_ctx _ _ _ Hb2) as Hctx.
    unfold TmAlignedW2; cbv zeta.
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
    assert (Hbv : has_type G (TmCons TyTwo b2 v) TyW2) by (apply has_type_Cons; [exact Hb2 | exact Hv]).
    set (M0 := TmAdd (TmListLen TyTwo (TmNil TyTwo)) (TmListLen TyTwo v)).
    set (M1 := TmAdd (TmListLen TyTwo (TmNil TyTwo)) (TmListLen TyTwo (TmCons TyTwo b2 v))).
    assert (HM0 : has_type G M0 TyN1) by (apply T_Add; apply has_type_ListLen; [exact Hnil | exact Hv]).
    assert (HM1 : has_type G M1 TyN1) by (apply T_Add; apply has_type_ListLen; [exact Hnil | exact Hbv]).
    assert (HM1_eq : muIPV_nd G Delta (FmEq TyN1 M1 (TmSucc M0))).
    { pose proof (ipv_add_cong_nd G Delta _ _ _ _
                    (ND_EqI _ _ G Delta TyN1 _ HDel (has_type_ListLen G TyTwo _ Hnil))
                    (list_len_cons_nd G Delta TyTwo b2 v HDel Hb2 Hv)) as H1.
      eapply ipv_eq_trans; [exact H1 | apply ipv_add_succ_r_nd; [exact HDel | apply has_type_ListLen; exact Hnil | apply has_type_ListLen; exact Hv]]. }
    pose proof (ipv_aligned_iter_cong_nd G Delta comb M1 (TmSucc M0) (TmNil TyTwo) (TmCons TyTwo b2 v) M1 (TmSucc M0)
                  HDel Hcomb_ty HM1 (has_type_Succ _ _ HM0) Hnil Hbv HM1 (has_type_Succ _ _ HM0) HM1_eq HM1_eq) as Hic.
    assert (Hf_s : has_type (TyAlignSt :: G) (TmSnd (TmVar 0)) TyW2)
      by (apply T_Snd with (sigma := TyN1); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s Hic) as Hcs; unfold tm_subst0 in Hcs; simpl in Hcs.
    pose proof (aligned_shift_step_nd G Delta M0 (TmNil TyTwo) (TmNil TyTwo) (TmCons TyTwo b2 v) v
                  HDel HM0 Hnil Hnil Hbv Hv
                  (drop_shift_nil_forall_nd G Delta Hctx HDel)
                  (drop_shift_cons_forall_nd G Delta b2 v HDel Hb2 Hv)) as Hsh.
    pose proof (comb_ap3_cong_nd G Delta comb _ _ _ _ _ _ HDel Hcomb_ty
                  (has_type_HeadOptW2 _ _ Hnil) (T_Inl G TyOne TyTwo TmUnit eq_refl (T_Unit G Hctx))
                  (has_type_HeadOptW2 _ _ Hbv) (T_Inr G TyOne TyTwo b2 eq_refl Hb2)
                  (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty HM0 Hnil Hv HM0))
                  (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty HM0 Hnil Hv HM0))
                  (head_opt_W2_nil_nd G Delta Hctx HDel)
                  (head_opt_W2_cons_nd G Delta b2 v HDel Hb2 Hv)
                  (ND_EqI _ _ G Delta TyW2 _ HDel (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty HM0 Hnil Hv HM0)))) as Hcc.
    eapply ipv_eq_trans; [exact Hcs | eapply ipv_eq_trans; [exact Hsh | exact Hcc]].
  Qed.

  Lemma aligned_W2_cons_nil_nd : forall G Delta b1 u,
    Forall (wf_fm G) Delta ->
    has_type G b1 TyTwo ->
    has_type G u TyW2 ->
    muIPV_nd G Delta
      (FmEq TyW2 (TmAlignedW2 comb (TmCons TyTwo b1 u) (TmNil TyTwo))
                 (comb_ap3 comb (TmInr TyOne TyTwo b1) (TmInl TyOne TyTwo TmUnit)
                   (TmAlignedW2 comb u (TmNil TyTwo)))).
  Proof.
    intros G Delta b1 u HDel Hb1 Hu; pose proof (has_type_wf_ctx _ _ _ Hb1) as Hctx.
    unfold TmAlignedW2; cbv zeta.
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
    assert (Hbu : has_type G (TmCons TyTwo b1 u) TyW2) by (apply has_type_Cons; [exact Hb1 | exact Hu]).
    set (M0 := TmAdd (TmListLen TyTwo u) (TmListLen TyTwo (TmNil TyTwo))).
    set (M1 := TmAdd (TmListLen TyTwo (TmCons TyTwo b1 u)) (TmListLen TyTwo (TmNil TyTwo))).
    assert (HM0 : has_type G M0 TyN1) by (apply T_Add; apply has_type_ListLen; [exact Hu | exact Hnil]).
    assert (HM1 : has_type G M1 TyN1) by (apply T_Add; apply has_type_ListLen; [exact Hbu | exact Hnil]).
    assert (HM1_eq : muIPV_nd G Delta (FmEq TyN1 M1 (TmSucc M0))).
    { pose proof (ipv_add_cong_nd G Delta _ _ _ _
                    (list_len_cons_nd G Delta TyTwo b1 u HDel Hb1 Hu)
                    (ND_EqI _ _ G Delta TyN1 _ HDel (has_type_ListLen G TyTwo _ Hnil))) as H1.
      eapply ipv_eq_trans; [exact H1 | apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_ListLen G TyTwo _ Hu) (has_type_ListLen G TyTwo _ Hnil))]]. }
    pose proof (ipv_aligned_iter_cong_nd G Delta comb M1 (TmSucc M0) (TmCons TyTwo b1 u) (TmNil TyTwo) M1 (TmSucc M0)
                  HDel Hcomb_ty HM1 (has_type_Succ _ _ HM0) Hbu Hnil HM1 (has_type_Succ _ _ HM0) HM1_eq HM1_eq) as Hic.
    assert (Hf_s : has_type (TyAlignSt :: G) (TmSnd (TmVar 0)) TyW2)
      by (apply T_Snd with (sigma := TyN1); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s Hic) as Hcs; unfold tm_subst0 in Hcs; simpl in Hcs.
    pose proof (aligned_shift_step_nd G Delta M0 (TmCons TyTwo b1 u) u (TmNil TyTwo) (TmNil TyTwo)
                  HDel HM0 Hbu Hu Hnil Hnil
                  (drop_shift_cons_forall_nd G Delta b1 u HDel Hb1 Hu)
                  (drop_shift_nil_forall_nd G Delta Hctx HDel)) as Hsh.
    pose proof (comb_ap3_cong_nd G Delta comb _ _ _ _ _ _ HDel Hcomb_ty
                  (has_type_HeadOptW2 _ _ Hbu) (T_Inr G TyOne TyTwo b1 eq_refl Hb1)
                  (has_type_HeadOptW2 _ _ Hnil) (T_Inl G TyOne TyTwo TmUnit eq_refl (T_Unit G Hctx))
                  (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty HM0 Hu Hnil HM0))
                  (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty HM0 Hu Hnil HM0))
                  (head_opt_W2_cons_nd G Delta b1 u HDel Hb1 Hu)
                  (head_opt_W2_nil_nd G Delta Hctx HDel)
                  (ND_EqI _ _ G Delta TyW2 _ HDel (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty HM0 Hu Hnil HM0)))) as Hcc.
    eapply ipv_eq_trans; [exact Hcs | eapply ipv_eq_trans; [exact Hsh | exact Hcc]].
  Qed.

  Lemma aligned_W2_cons_cons_nd : forall G Delta b1 u b2 v,
    Forall (wf_fm G) Delta ->
    has_type G b1 TyTwo -> has_type G u TyW2 ->
    has_type G b2 TyTwo -> has_type G v TyW2 ->
    muIPV_nd G Delta
      (FmEq TyW2 (TmAlignedW2 comb (TmCons TyTwo b1 u) (TmCons TyTwo b2 v))
                 (comb_ap3 comb (TmInr TyOne TyTwo b1) (TmInr TyOne TyTwo b2)
                   (TmAlignedW2 comb u v))).
  Proof.
    intros G Delta b1 u b2 v HDel Hb1 Hu Hb2 Hv; pose proof (has_type_wf_ctx _ _ _ Hb1) as Hctx.
    unfold TmAlignedW2; cbv zeta.
    assert (Hbu : has_type G (TmCons TyTwo b1 u) TyW2) by (apply has_type_Cons; [exact Hb1 | exact Hu]).
    assert (Hbv : has_type G (TmCons TyTwo b2 v) TyW2) by (apply has_type_Cons; [exact Hb2 | exact Hv]).
    set (M0 := TmAdd (TmListLen TyTwo u) (TmListLen TyTwo v)).
    set (M2 := TmAdd (TmListLen TyTwo (TmCons TyTwo b1 u)) (TmListLen TyTwo (TmCons TyTwo b2 v))).
    assert (HM0 : has_type G M0 TyN1) by (apply T_Add; apply has_type_ListLen; [exact Hu | exact Hv]).
    assert (HM2 : has_type G M2 TyN1) by (apply T_Add; apply has_type_ListLen; [exact Hbu | exact Hbv]).
    assert (HM2_eq : muIPV_nd G Delta (FmEq TyN1 M2 (TmSucc (TmSucc M0)))).
    { pose proof (ipv_add_cong_nd G Delta _ _ _ _
                    (list_len_cons_nd G Delta TyTwo b1 u HDel Hb1 Hu)
                    (list_len_cons_nd G Delta TyTwo b2 v HDel Hb2 Hv)) as H1.
      assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc (TmListLen TyTwo u)) (TmSucc (TmListLen TyTwo v)))
                                               (TmSucc (TmAdd (TmListLen TyTwo u) (TmSucc (TmListLen TyTwo v))))))
        by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_ListLen G TyTwo _ Hu) (has_type_Succ _ _ (has_type_ListLen G TyTwo _ Hv)))]).
      eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | apply ipv_succ_cong_nd, ipv_add_succ_r_nd; [exact HDel | apply has_type_ListLen; exact Hu | apply has_type_ListLen; exact Hv]]]. }
    pose proof (ipv_aligned_iter_cong_nd G Delta comb M2 (TmSucc (TmSucc M0))
                  (TmCons TyTwo b1 u) (TmCons TyTwo b2 v) M2 (TmSucc (TmSucc M0))
                  HDel Hcomb_ty HM2 (has_type_Succ _ _ (has_type_Succ _ _ HM0)) Hbu Hbv HM2 (has_type_Succ _ _ (has_type_Succ _ _ HM0)) HM2_eq HM2_eq) as Hic.
    assert (Hf_s : has_type (TyAlignSt :: G) (TmSnd (TmVar 0)) TyW2)
      by (apply T_Snd with (sigma := TyN1); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s Hic) as Hcs; unfold tm_subst0 in Hcs; simpl in Hcs.
    (* |b1 :: u| = S |u| \sqsubseteq S M0 and |b2 :: v| = S |v| \sqsubseteq S M0, so aligned_pad_top_nd drops S (S M0) to S M0! *)
    assert (Hlu_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmListLen TyTwo (TmCons TyTwo b1 u)) (TmSucc M0)))
      by (eapply ipv_sub_eq_l;
            [ apply ipv_eq_sym, list_len_cons_nd; [exact HDel | exact Hb1 | exact Hu]
            | apply ipv_succ_mono, ipv_le_add_r_nd; [exact HDel | apply has_type_ListLen; exact Hu | apply has_type_ListLen; exact Hv] ]).
    assert (Hlv_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmListLen TyTwo (TmCons TyTwo b2 v)) (TmSucc M0)))
      by (eapply ipv_sub_eq_l;
            [ apply ipv_eq_sym, list_len_cons_nd; [exact HDel | exact Hb2 | exact Hv]
            | apply ipv_succ_mono, ipv_le_add_l_nd; [exact HDel | apply has_type_ListLen; exact Hu | apply has_type_ListLen; exact Hv] ]).
    pose proof (aligned_pad_top_nd G Delta (TmSucc M0) (TmCons TyTwo b1 u) (TmCons TyTwo b2 v)
                  HDel (has_type_Succ _ _ HM0) Hbu Hbv Hlu_le Hlv_le) as Hpad.
    pose proof (aligned_shift_step_nd G Delta M0 (TmCons TyTwo b1 u) u (TmCons TyTwo b2 v) v
                  HDel HM0 Hbu Hu Hbv Hv
                  (drop_shift_cons_forall_nd G Delta b1 u HDel Hb1 Hu)
                  (drop_shift_cons_forall_nd G Delta b2 v HDel Hb2 Hv)) as Hsh.
    pose proof (comb_ap3_cong_nd G Delta comb _ _ _ _ _ _ HDel Hcomb_ty
                  (has_type_HeadOptW2 _ _ Hbu) (T_Inr G TyOne TyTwo b1 eq_refl Hb1)
                  (has_type_HeadOptW2 _ _ Hbv) (T_Inr G TyOne TyTwo b2 eq_refl Hb2)
                  (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty HM0 Hu Hv HM0))
                  (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty HM0 Hu Hv HM0))
                  (head_opt_W2_cons_nd G Delta b1 u HDel Hb1 Hu)
                  (head_opt_W2_cons_nd G Delta b2 v HDel Hb2 Hv)
                  (ND_EqI _ _ G Delta TyW2 _ HDel (T_Snd _ _ TyN1 TyW2 (has_type_AlignedIter _ _ _ _ _ _ Hcomb_ty HM0 Hu Hv HM0)))) as Hcc.
    eapply ipv_eq_trans; [exact Hcs | eapply ipv_eq_trans; [exact Hpad | eapply ipv_eq_trans; [exact Hsh | exact Hcc]]].
  Qed.
End AlignedW2ConstructorEqs.

Local Opaque TmAlignedW2.

(** Ground 3-way exhaustion for [\mathsf{TyOptBit} = \mathsf{1} + \mathsf{2}] *)
Lemma opt_bit_exhaust_nd : forall G Delta o,
  Forall (wf_fm G) Delta ->
  has_type G o TyOptBit ->
  muIPV_nd G Delta
    (FmOr (FmEq TyOptBit o (TmInl TyOne TyTwo TmUnit))
          (FmOr (FmEq TyOptBit o (TmInr TyOne TyTwo TmFalse))
                (FmEq TyOptBit o (TmInr TyOne TyTwo TmTrue)))).
Proof.
  intros G Delta o HDel Ho; pose proof (has_type_wf_ctx _ _ _ Ho) as Hctx.
  set (Goal := FmOr (FmEq TyOptBit o (TmInl TyOne TyTwo TmUnit))
                    (FmOr (FmEq TyOptBit o (TmInr TyOne TyTwo TmFalse))
                          (FmEq TyOptBit o (TmInr TyOne TyTwo TmTrue)))).
  assert (HwL : wf_fm G (FmEq TyOptBit o (TmInl TyOne TyTwo TmUnit)))
    by (apply WF_Eq; [exact Ho | apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]]).
  assert (HwR1 : wf_fm G (FmEq TyOptBit o (TmInr TyOne TyTwo TmFalse)))
    by (apply WF_Eq; [exact Ho | apply T_Inr; [reflexivity | apply has_type_False; exact Hctx]]).
  assert (HwR2 : wf_fm G (FmEq TyOptBit o (TmInr TyOne TyTwo TmTrue)))
    by (apply WF_Eq; [exact Ho | apply T_Inr; [reflexivity | apply has_type_True; exact Hctx]]).
  assert (HwGoal : wf_fm G Goal) by (apply WF_Or; [exact HwL | apply WF_Or; [exact HwR1 | exact HwR2]]).
  eapply ND_OrE;
    [ apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G TyOne TyTwo o Ho)] | |].
  - set (ExL := FmBExistsSub TyOne TyOptBit o (FmEq TyOptBit (tm_shift o) (TmInl TyOne TyTwo (TmVar 0)))).
    assert (Hc1 : wf_ctx (TyOne :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (HwExL : wf_fm G ExL)
      by (apply wf_fm_BExistsSub; [reflexivity | exact Ho | apply WF_Eq; [apply has_type_weaken; [reflexivity | exact Ho] | apply T_Inl; [reflexivity | apply T_Var; [exact Hc1 | reflexivity]]]]).
    set (D1 := ExL :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwExL | exact HDel]).
    eapply ND_ExistsE; [exact HwGoal | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] |].
    set (BodyL := FmAnd (FmSub TyOne TyOptBit (TmVar 0) (tm_shift o))
                        (FmEq TyOptBit (tm_shift o) (TmInl TyOne TyTwo (TmVar 0)))).
    assert (HwBodyL : wf_fm (TyOne :: G) BodyL)
      by (apply WF_And;
            [ apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; [reflexivity | exact Ho]]
            | apply WF_Eq; [apply has_type_weaken; [reflexivity | exact Ho] | apply T_Inl; [reflexivity | apply T_Var; [exact Hc1 | reflexivity]]] ]).
    set (D2 := BodyL :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm (TyOne :: G)) D2)
      by (constructor; [exact HwBodyL | apply Forall_map_fm_shift; [reflexivity | exact HD1]]).
    unfold Goal, fm_shift; cbn [fm_ren tm_ren].
    apply ND_OrI1;
      [ apply WF_Or;
          [ apply (wf_fm_ren G (TyOne :: G) S _ HwR1 Hc1); intros i a Ha; exact Ha
          | apply (wf_fm_ren G (TyOne :: G) S _ HwR2 Hc1); intros i a Ha; exact Ha ] |].
    assert (Hu_eq : muIPV_nd (TyOne :: G) D2 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD2 | apply (Ax_D1_One Intuitionistic (TyOne :: G) (TmVar 0) (T_Var _ 0 _ Hc1 eq_refl))]).
    assert (Hfi : has_type (TyOne :: TyOne :: G) (TmInl TyOne TyTwo (TmVar 0)) TyOptBit)
      by (apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]]).
    pose proof (ipv_eq_cong (TyOne :: G) D2 _ _ _ _ _ Hfi Hu_eq) as Hc; unfold tm_subst0 in Hc; simpl in Hc.
    exact (ipv_eq_trans _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ (ND_Hyp _ _ _ D2 _ Hc1 HD2 (or_introl eq_refl))) Hc).
  - set (ExR := FmBExistsSub TyTwo TyOptBit o (FmEq TyOptBit (tm_shift o) (TmInr TyOne TyTwo (TmVar 0)))).
    assert (Hc1 : wf_ctx (TyTwo :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (HwExR : wf_fm G ExR)
      by (apply wf_fm_BExistsSub; [reflexivity | exact Ho | apply WF_Eq; [apply has_type_weaken; [reflexivity | exact Ho] | apply T_Inr; [reflexivity | apply T_Var; [exact Hc1 | reflexivity]]]]).
    set (D1 := ExR :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwExR | exact HDel]).
    eapply ND_ExistsE; [exact HwGoal | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] |].
    set (BodyR := FmAnd (FmSub TyTwo TyOptBit (TmVar 0) (tm_shift o))
                        (FmEq TyOptBit (tm_shift o) (TmInr TyOne TyTwo (TmVar 0)))).
    assert (HwBodyR : wf_fm (TyTwo :: G) BodyR)
      by (apply WF_And;
            [ apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; [reflexivity | exact Ho]]
            | apply WF_Eq; [apply has_type_weaken; [reflexivity | exact Ho] | apply T_Inr; [reflexivity | apply T_Var; [exact Hc1 | reflexivity]]] ]).
    set (D2 := BodyR :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm (TyTwo :: G)) D2)
      by (constructor; [exact HwBodyR | apply Forall_map_fm_shift; [reflexivity | exact HD1]]).
    unfold Goal, fm_shift; cbn [fm_ren tm_ren]; rewrite ?tm_ren_False_local, ?tm_ren_True_local.
    apply ND_OrI2; [apply (wf_fm_ren G (TyTwo :: G) S _ HwL Hc1); intros i a Ha; exact Ha |].
    assert (Hv0 : has_type (TyTwo :: G) (TmVar 0) TyTwo) by (apply T_Var; [exact Hc1 | reflexivity]).
    assert (Hfi : has_type (TyTwo :: TyTwo :: G) (TmInr TyOne TyTwo (TmVar 0)) TyOptBit)
      by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]]).
    eapply ND_OrE; [apply two_exhaust_nd; [exact HD2 | exact Hv0] | |].
    + set (D3 := FmEq TyTwo (TmVar 0) TmFalse :: D2).
      assert (HD3 : Forall (wf_fm (TyTwo :: G)) D3)
        by (constructor; [apply WF_Eq; [exact Hv0 | apply has_type_False; exact Hc1] | exact HD2]).
      apply ND_OrI1; [apply WF_Eq; [apply has_type_weaken; [reflexivity | exact Ho] | apply T_Inr; [reflexivity | apply has_type_True; exact Hc1]] |].
      pose proof (ipv_eq_cong (TyTwo :: G) D3 _ _ _ _ _ Hfi (ND_Hyp _ _ _ D3 _ Hc1 HD3 (or_introl eq_refl))) as Hc;
        unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc; rewrite ?tm_subst_False in Hc.
      exact (ipv_eq_trans _ _ _ _ _ _
               (ND_AndE2 _ _ _ _ _ _ (ND_Hyp _ _ _ D3 _ Hc1 HD3 (or_intror (or_introl eq_refl)))) Hc).
    + set (D3 := FmEq TyTwo (TmVar 0) TmTrue :: D2).
      assert (HD3 : Forall (wf_fm (TyTwo :: G)) D3)
        by (constructor; [apply WF_Eq; [exact Hv0 | apply has_type_True; exact Hc1] | exact HD2]).
      apply ND_OrI2; [apply WF_Eq; [apply has_type_weaken; [reflexivity | exact Ho] | apply T_Inr; [reflexivity | apply has_type_False; exact Hc1]] |].
      pose proof (ipv_eq_cong (TyTwo :: G) D3 _ _ _ _ _ Hfi (ND_Hyp _ _ _ D3 _ Hc1 HD3 (or_introl eq_refl))) as Hc;
        unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc; rewrite ?tm_subst_True in Hc.
      exact (ipv_eq_trans _ _ _ _ _ _
               (ND_AndE2 _ _ _ _ _ _ (ND_Hyp _ _ _ D3 _ Hc1 HD3 (or_intror (or_introl eq_refl)))) Hc).
Qed.
