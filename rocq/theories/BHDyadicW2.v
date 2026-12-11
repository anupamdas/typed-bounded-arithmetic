(** * BHDyadicW2 (Section 7.3):
      Aligned Dyadic Arithmetic ([\mathsf{TmDyadicAdd}], [\mathsf{TmDyadicSub}]),
      Theorem 7.8(b) ([\mu T^i_2] Equivalent Axiomatizations & Lexicographic Minimality),
      and Theorem 7.8(c) (Buss's Interleaving Hierarchy [\mu S^i_2 \subseteq \mu T^i_2 \subseteq \mu S^{i+1}_2]).

    100% Constructive, Axiom-Free Rocq Mechanisation. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Export BHTi2Bridge.

Local Opaque TmApp TmBitPad TmDyadicSucc TmDyadicLe TmListLen sub_N1_tm TmIfB.

(* ========================================================================= *)
(** ** Part 1: Additional [\mathsf{TmDropList}] Laws & [\mathsf{TmHeadOptW2}] *)
(* ========================================================================= *)

Lemma drop_list_nil_any_nd : forall G Delta rho j,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G j TyN1 ->
  muIPV_nd G Delta (FmEq (TyList rho) (TmDropList rho (TmNil rho) j) (TmNil rho)).
Proof.
  intros G Delta rho j Hrho HDel Hj.
  pose proof (has_type_wf_ctx _ _ _ Hj) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hnil : has_type G (TmNil rho) (TyList rho)) by (apply has_type_Nil; [exact Hrho | exact Hctx]).
  assert (Hnil1 : has_type (TyN1 :: G) (TmNil rho) (TyList rho)) by (apply has_type_Nil; [exact Hrho | exact Hc1]).
  assert (Hv0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmEq (TyList rho) (TmDropList rho (TmNil rho) (TmVar 0)) (TmNil rho)).
  assert (Hwphi : wf_fm (TyN1 :: G) phi)
    by (unfold phi; apply WF_Eq; [apply has_type_DropList; [exact Hrho | exact Hnil1 | exact Hv0] | exact Hnil1]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 j phi)).
  { apply (ipv_n1_ind_nd G Delta j phi HDel Hj Hwphi (D0_Eq _ _ _)).
    - unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_DropList, ?tm_subst_Nil; cbn [tm_subst scons].
      exact (drop_list_zero_nd G Delta rho (TmNil rho) Hrho HDel Hnil).
    - set (G1 := TyN1 :: G); set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      unfold phi; cbn [fm_subst]; rewrite !tm_subst_DropList, ?tm_subst_Nil; cbn [tm_subst scons].
      pose proof (drop_list_succ_nd G1 D1 rho (TmNil rho) (TmVar 0) Hrho HD1 Hnil1 Hv0) as Hs1.
      assert (Hft : has_type (TyList rho :: G1) (TmTailList rho (TmVar 0)) (TyList rho))
        by (apply has_type_TailList; [exact Hrho | apply T_Var; [apply wf_ctx_cons; [exact HcL | exact Hc1] | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hft (ND_Hyp _ _ G1 D1 _ Hc1 HD1 (or_introl eq_refl))) as Hs2;
        unfold tm_subst0 in Hs2; rewrite !tm_subst_TailList in Hs2; cbn [tm_subst scons] in Hs2; rewrite ?tm_subst_Nil in Hs2.
      eapply ipv_eq_trans; [exact Hs1 | eapply ipv_eq_trans; [exact Hs2 | apply tail_list_nil_nd; [exact Hrho | exact Hc1 | exact HD1]]]. }
  unfold phi, fm_subst0 in Hprv; cbn [fm_subst] in Hprv;
    rewrite !tm_subst_DropList, ?tm_subst_Nil in Hprv; cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

Lemma drop_list_cons_succ_nd : forall G Delta rho a u j,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G a rho ->
  has_type G u (TyList rho) ->
  has_type G j TyN1 ->
  muIPV_nd G Delta
    (FmEq (TyList rho) (TmDropList rho (TmCons rho a u) (TmSucc j)) (TmDropList rho u j)).
Proof.
  intros G Delta rho a u j Hrho HDel Ha Hu Hj.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (a1 := tm_shift a); set (u1 := tm_shift u).
  assert (Ha1 : has_type (TyN1 :: G) a1 rho) by (apply has_type_weaken; [reflexivity | exact Ha]).
  assert (Hu1 : has_type (TyN1 :: G) u1 (TyList rho)) by (apply has_type_weaken; [reflexivity | exact Hu]).
  assert (Hv0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmEq (TyList rho) (TmDropList rho (TmCons rho a1 u1) (TmSucc (TmVar 0))) (TmDropList rho u1 (TmVar 0))).
  assert (Hwphi : wf_fm (TyN1 :: G) phi)
    by (unfold phi; apply WF_Eq;
          [ apply has_type_DropList; [exact Hrho | apply has_type_Cons; [exact Ha1 | exact Hu1] | apply has_type_Succ; exact Hv0]
          | apply has_type_DropList; [exact Hrho | exact Hu1 | exact Hv0] ]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 j phi)).
  { apply (ipv_n1_ind_nd G Delta j phi HDel Hj Hwphi (D0_Eq _ _ _)).
    - unfold phi, a1, u1, fm_subst0; cbn [fm_subst];
        rewrite !tm_subst_DropList, ?tm_subst_Cons, ?tm_subst_Succ_local, !tm_subst_scons_shift;
        cbn [tm_subst scons].
      assert (Hau : has_type G (TmCons rho a u) (TyList rho)) by (apply has_type_Cons; [exact Ha | exact Hu]).
      pose proof (drop_list_succ_nd G Delta rho (TmCons rho a u) TmZeroN1 Hrho HDel Hau (has_type_ZeroN1 G Hctx)) as Hs1.
      assert (Hft : has_type (TyList rho :: G) (TmTailList rho (TmVar 0)) (TyList rho))
        by (apply has_type_TailList; [exact Hrho | apply T_Var; [apply wf_ctx_cons; [exact HcL | exact Hctx] | reflexivity]]).
      pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hft (drop_list_zero_nd G Delta rho (TmCons rho a u) Hrho HDel Hau)) as Hs2;
        unfold tm_subst0 in Hs2; rewrite !tm_subst_TailList in Hs2; cbn [tm_subst scons] in Hs2; rewrite ?tm_subst_Cons in Hs2; cbn [tm_subst scons] in Hs2.
      eapply ipv_eq_trans; [exact Hs1 | eapply ipv_eq_trans; [exact Hs2 |]].
      eapply ipv_eq_trans;
        [ apply tail_list_cons_nd; [exact Hrho | exact HDel | exact Ha | exact Hu]
        | apply ipv_eq_sym, drop_list_zero_nd; [exact Hrho | exact HDel | exact Hu] ].
    - set (G1 := TyN1 :: G); set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      replace (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi)
        with (FmEq (TyList rho) (TmDropList rho (TmCons rho a1 u1) (TmSucc (TmSucc (TmVar 0))))
                                (TmDropList rho u1 (TmSucc (TmVar 0)))).
      2: { unfold phi; cbn [fm_subst]; rewrite !tm_subst_DropList, ?tm_subst_Cons, ?tm_subst_Succ_local; cbn [tm_subst scons].
           replace (tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) a1) with a1
             by (symmetry; unfold a1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           replace (tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) u1) with u1
             by (symmetry; unfold u1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           reflexivity. }
      assert (Hau1 : has_type G1 (TmCons rho a1 u1) (TyList rho)) by (apply has_type_Cons; [exact Ha1 | exact Hu1]).
      pose proof (drop_list_succ_nd G1 D1 rho (TmCons rho a1 u1) (TmSucc (TmVar 0)) Hrho HD1 Hau1 (has_type_Succ _ _ Hv0)) as HL1.
      assert (Hft : has_type (TyList rho :: G1) (TmTailList rho (TmVar 0)) (TyList rho))
        by (apply has_type_TailList; [exact Hrho | apply T_Var; [apply wf_ctx_cons; [exact HcL | exact Hc1] | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hft (ND_Hyp _ _ G1 D1 _ Hc1 HD1 (or_introl eq_refl))) as HL2;
        unfold tm_subst0 in HL2; rewrite !tm_subst_TailList in HL2; cbn [tm_subst scons] in HL2.
      pose proof (drop_list_succ_nd G1 D1 rho u1 (TmVar 0) Hrho HD1 Hu1 Hv0) as HR.
      eapply ipv_eq_trans; [exact HL1 | eapply ipv_eq_trans; [exact HL2 | apply ipv_eq_sym; exact HR]]. }
  unfold phi, a1, u1, fm_subst0 in Hprv; cbn [fm_subst] in Hprv;
    rewrite !tm_subst_DropList, ?tm_subst_Cons, ?tm_subst_Succ_local, !tm_subst_scons_shift in Hprv;
    cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

Lemma drop_list_ge_len_nd : forall G Delta rho u m,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G u (TyList rho) ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmListLen rho u) m) ->
  muIPV_nd G Delta (FmEq (TyList rho) (TmDropList rho u m) (TmNil rho)).
Proof.
  intros G Delta rho u m Hrho HDel Hu Hm Hle.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcL.
  assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (u1 := tm_shift u).
  assert (Hu1 : has_type (TyN1 :: G) u1 (TyList rho)) by (apply has_type_weaken; [reflexivity | exact Hu]).
  assert (Hv0 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmImp (FmSub TyN1 TyN1 (TmListLen rho u1) (TmVar 0))
                    (FmEq (TyList rho) (TmDropList rho u1 (TmVar 0)) (TmNil rho))).
  assert (Hwphi : wf_fm (TyN1 :: G) phi)
    by (unfold phi; apply WF_Imp;
          [ apply WF_Sub; [apply has_type_ListLen; exact Hu1 | exact Hv0]
          | apply WF_Eq; [apply has_type_DropList; [exact Hrho | exact Hu1 | exact Hv0] | apply has_type_Nil; [exact Hrho | exact Hc1]] ]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 m phi)).
  { apply (ipv_n1_ind_nd G Delta m phi HDel Hm Hwphi (D0_Imp _ _ (D0_Sub _ _ _ _) (D0_Eq _ _ _))).
    - unfold phi, u1, fm_subst0; cbn [fm_subst];
        rewrite !tm_subst_ListLen, !tm_subst_DropList, !tm_subst_scons_shift, ?tm_subst_Nil; cbn [tm_subst scons].
      apply ND_ImpI; [apply WF_Sub; [apply has_type_ListLen; exact Hu | apply has_type_ZeroN1; exact Hctx] |].
      set (D1 := FmSub TyN1 TyN1 (TmListLen rho u) TmZeroN1 :: Delta).
      assert (HD1 : Forall (wf_fm G) D1)
        by (constructor; [apply WF_Sub; [apply has_type_ListLen; exact Hu | apply has_type_ZeroN1; exact Hctx] | exact HDel]).
      pose proof (nd_iff_l _ _ _ _ _ _ (sub_zero_n1_nd G D1 (TmListLen rho u) HD1 (has_type_ListLen _ _ _ Hu))
                    (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hlen0.
      assert (Hfd : has_type (TyN1 :: G) (TmDropList rho u1 (TmVar 0)) (TyList rho))
        by (apply has_type_DropList; [exact Hrho | exact Hu1 | exact Hv0]).
      pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfd (ipv_eq_sym _ _ _ _ _ Hlen0)) as Hdc;
        unfold u1, tm_subst0 in Hdc; rewrite !tm_subst_DropList, !tm_subst_scons_shift in Hdc; cbn [tm_subst scons] in Hdc.
      exact (ipv_eq_trans _ _ _ _ _ _ Hdc (drop_list_at_len_nd G D1 rho u Hrho HD1 Hu)).
    - set (G1 := TyN1 :: G); set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      replace (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi)
        with (FmImp (FmSub TyN1 TyN1 (TmListLen rho u1) (TmSucc (TmVar 0)))
                    (FmEq (TyList rho) (TmDropList rho u1 (TmSucc (TmVar 0))) (TmNil rho))).
      2: { unfold phi; cbn [fm_subst]; rewrite !tm_subst_ListLen, !tm_subst_DropList, ?tm_subst_Nil; cbn [tm_subst scons].
           replace (tm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) u1) with u1
             by (symmetry; unfold u1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           reflexivity. }
      apply ND_ImpI; [apply WF_Sub; [apply has_type_ListLen; exact Hu1 | apply has_type_Succ; exact Hv0] |].
      set (D2 := FmSub TyN1 TyN1 (TmListLen rho u1) (TmSucc (TmVar 0)) :: D1).
      assert (HD2 : Forall (wf_fm G1) D2)
        by (constructor; [apply WF_Sub; [apply has_type_ListLen; exact Hu1 | apply has_type_Succ; exact Hv0] | exact HD1]).
      pose proof (nd_iff_l _ _ _ _ _ _ (sub_succ_n1_nd G1 D2 (TmListLen rho u1) (TmVar 0) HD2 (has_type_ListLen _ _ _ Hu1) Hv0)
                    (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as Hor.
      eapply ND_OrE; [exact Hor | |].
      + set (D3 := FmEq TyN1 (TmListLen rho u1) (TmSucc (TmVar 0)) :: D2).
        assert (HD3 : Forall (wf_fm G1) D3)
          by (constructor; [apply WF_Eq; [apply has_type_ListLen; exact Hu1 | apply has_type_Succ; exact Hv0] | exact HD2]).
        assert (Hfd : has_type (TyN1 :: G1) (TmDropList rho (tm_shift u1) (TmVar 0)) (TyList rho))
          by (apply has_type_DropList; [exact Hrho | apply has_type_weaken; [reflexivity | exact Hu1] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]]).
        pose proof (ipv_eq_cong G1 D3 _ _ _ _ _ Hfd (ipv_eq_sym _ _ _ _ _ (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl)))) as Hdc;
          unfold tm_subst0 in Hdc; rewrite !tm_subst_DropList, !tm_subst_scons_shift in Hdc; cbn [tm_subst scons] in Hdc.
        exact (ipv_eq_trans _ _ _ _ _ _ Hdc (drop_list_at_len_nd G1 D3 rho u1 Hrho HD3 Hu1)).
      + set (D3 := FmSub TyN1 TyN1 (TmListLen rho u1) (TmVar 0) :: D2).
        assert (HD3 : Forall (wf_fm G1) D3)
          by (constructor; [apply WF_Sub; [apply has_type_ListLen; exact Hu1 | exact Hv0] | exact HD2]).
        assert (HIH : muIPV_nd G1 D3 phi)
          by (apply ND_Hyp; [exact Hc1 | exact HD3 | right; right; left; reflexivity]).
        pose proof (ND_ImpE _ _ _ _ _ _ HIH (ND_Hyp _ _ G1 D3 _ Hc1 HD3 (or_introl eq_refl))) as Hdr0.
        pose proof (drop_list_succ_nd G1 D3 rho u1 (TmVar 0) Hrho HD3 Hu1 Hv0) as Hs1.
        assert (Hft : has_type (TyList rho :: G1) (TmTailList rho (TmVar 0)) (TyList rho))
          by (apply has_type_TailList; [exact Hrho | apply T_Var; [apply wf_ctx_cons; [exact HcL | exact Hc1] | reflexivity]]).
        pose proof (ipv_eq_cong G1 D3 _ _ _ _ _ Hft Hdr0) as Hs2;
          unfold tm_subst0 in Hs2; rewrite !tm_subst_TailList in Hs2; cbn [tm_subst scons] in Hs2; rewrite ?tm_subst_Nil in Hs2.
        eapply ipv_eq_trans; [exact Hs1 | eapply ipv_eq_trans; [exact Hs2 | apply tail_list_nil_nd; [exact Hrho | exact Hc1 | exact HD3]]]. }
  unfold phi, u1, fm_subst0 in Hprv; cbn [fm_subst] in Hprv;
    rewrite !tm_subst_ListLen, !tm_subst_DropList, !tm_subst_scons_shift, ?tm_subst_Nil in Hprv;
    cbn [tm_subst scons] in Hprv.
  exact (ND_ImpE _ _ _ _ _ _ Hprv Hle).
Qed.

(** Optional head bit [\mathsf{TmHeadOptW2}(w) : \mathsf{One} + \mathsf{Two}] *)
Definition TyOptBit : ty := TySum TyOne TyTwo.

Definition TmHeadOptW2 (w : tm) : tm :=
  TmCase (TmOut w)
    (TmInl TyOne TyTwo TmUnit)
    (TmInr TyOne TyTwo (TmFst (TmVar 0))).

Lemma has_type_HeadOptW2 : forall G w,
  has_type G w TyW2 ->
  has_type G (TmHeadOptW2 w) TyOptBit.
Proof.
  intros G w Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  unfold TmHeadOptW2, TyOptBit.
  apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
  - pose proof (T_Out G (FList TyTwo) w Hw) as Ho; rewrite (unfold_mu_FList TyTwo) in Ho; exact Ho.
  - apply T_Inl; [reflexivity | apply T_Unit; apply wf_ctx_cons; [reflexivity | exact Hctx]].
  - apply T_Inr; [reflexivity | apply T_Fst with (tau := TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]].
Qed.

Lemma tm_ren_HeadOptW2 : forall xi w,
  tm_ren xi (TmHeadOptW2 w) = TmHeadOptW2 (tm_ren xi w).
Proof. intros; reflexivity. Qed.

Lemma tm_subst_HeadOptW2 : forall sig w,
  tm_subst sig (TmHeadOptW2 w) = TmHeadOptW2 (tm_subst sig w).
Proof. intros; reflexivity. Qed.

Lemma head_opt_W2_nil_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyOptBit (TmHeadOptW2 (TmNil TyTwo)) (TmInl TyOne TyTwo TmUnit)).
Proof.
  intros G Delta Hctx HDel.
  unfold TmHeadOptW2.
  pose proof (case_out_list_nil_nd G Delta TyTwo TyOptBit
                (TmInl TyOne TyTwo TmUnit)
                (TmInr TyOne TyTwo (TmFst (TmVar 0)))
                eq_refl HDel
                (T_Inl (TyOne :: G) TyOne TyTwo TmUnit eq_refl (T_Unit _ (wf_ctx_cons TyOne G eq_refl Hctx)))
                (T_Inr (TyProd TyTwo TyW2 :: G) TyOne TyTwo _ eq_refl
                   (T_Fst _ _ TyTwo TyW2 (T_Var _ 0 _ (wf_ctx_cons (TyProd TyTwo TyW2) G eq_refl Hctx) eq_refl)))) as H.
  unfold tm_subst0 in H; cbn [tm_subst scons] in H; exact H.
Qed.

Lemma head_opt_W2_cons_nd : forall G Delta b w,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyOptBit (TmHeadOptW2 (TmCons TyTwo b w)) (TmInr TyOne TyTwo b)).
Proof.
  intros G Delta b w HDel Hb Hw; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  unfold TmHeadOptW2.
  pose proof (case_out_list_cons_nd G Delta TyTwo TyOptBit b w
                (TmInl TyOne TyTwo TmUnit)
                (TmInr TyOne TyTwo (TmFst (TmVar 0)))
                eq_refl HDel Hb Hw
                (T_Inl (TyOne :: G) TyOne TyTwo TmUnit eq_refl (T_Unit _ (wf_ctx_cons TyOne G eq_refl Hctx)))
                (T_Inr (TyProd TyTwo TyW2 :: G) TyOne TyTwo _ eq_refl
                   (T_Fst _ _ TyTwo TyW2 (T_Var _ 0 _ (wf_ctx_cons (TyProd TyTwo TyW2) G eq_refl Hctx) eq_refl)))) as H1.
  unfold tm_subst0 in H1; cbn [tm_subst scons] in H1.
  assert (Hfi : has_type (TyTwo :: G) (TmInr TyOne TyTwo (TmVar 0)) TyOptBit)
    by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfi
                (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel (Ax_D2_Fst Intuitionistic G TyTwo TyW2 b w Hb Hw))) as H2;
    unfold tm_subst0 in H2; cbn [tm_subst scons] in H2.
  exact (ipv_eq_trans _ _ _ _ _ _ H1 H2).
Qed.

Local Opaque TmHeadOptW2.

(* ========================================================================= *)
(** ** Part 2: Tight-Bound Dyadic Predecessor [\mathsf{TmPredW2}] & [\mathsf{TmDoubleW2}] *)
(* ========================================================================= *)

Definition TmPredW2B (b u : tm) : tm :=
  TmListCata TyTwo TyW2Pair u dpred_nil dpred_cons (TmPair b b).

Definition TmPredW2 (u : tm) : tm :=
  TmSnd (TmPredW2B u u).

Lemma has_type_PredW2B : forall G b u,
  has_type G b TyW2 ->
  has_type G u TyW2 ->
  has_type G (TmPredW2B b u) TyW2Pair.
Proof.
  intros G b u Hb Hu; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  unfold TmPredW2B; eapply has_type_ListCata;
    [ reflexivity | reflexivity | exact Hu
    | apply has_type_dpred_nil; exact Hctx
    | apply has_type_dpred_cons; exact Hctx
    | apply T_Pair; [exact Hb | exact Hb] ].
Qed.

Lemma has_type_PredW2 : forall G u,
  has_type G u TyW2 ->
  has_type G (TmPredW2 u) TyW2.
Proof.
  intros G u Hu; unfold TmPredW2; apply T_Snd with (sigma := TyW2); apply has_type_PredW2B; [exact Hu | exact Hu].
Qed.

Lemma tm_ren_dpred_nil : forall xi, tm_ren xi dpred_nil = dpred_nil.
Proof. intro xi; unfold dpred_nil; cbn [tm_ren]; rewrite ?tm_ren_Nil; reflexivity. Qed.

Lemma tm_subst_dpred_nil : forall sig, tm_subst sig dpred_nil = dpred_nil.
Proof. intro sig; unfold dpred_nil; cbn [tm_subst]; rewrite ?tm_subst_Nil; reflexivity. Qed.

Lemma tm_ren_dpred_cons : forall xi, tm_ren (up_ren xi) dpred_cons = dpred_cons.
Proof.
  intro xi; unfold dpred_cons; cbn [tm_ren];
    rewrite ?tm_ren_Cons, ?tm_ren_Nil, ?tm_ren_True_local, ?tm_ren_False_local; reflexivity.
Qed.

Lemma tm_subst_dpred_cons : forall sig, tm_subst (up_tm sig) dpred_cons = dpred_cons.
Proof.
  intro sig; unfold dpred_cons; cbn [tm_subst];
    rewrite ?tm_subst_Cons, ?tm_subst_Nil, ?tm_subst_True, ?tm_subst_False; reflexivity.
Qed.

Lemma tm_ren_PredW2B : forall xi b u,
  tm_ren xi (TmPredW2B b u) = TmPredW2B (tm_ren xi b) (tm_ren xi u).
Proof.
  intros xi b u; unfold TmPredW2B; rewrite tm_ren_ListCata, tm_ren_dpred_nil, tm_ren_dpred_cons; reflexivity.
Qed.

Lemma tm_subst_PredW2B : forall sig b u,
  tm_subst sig (TmPredW2B b u) = TmPredW2B (tm_subst sig b) (tm_subst sig u).
Proof.
  intros sig b u; unfold TmPredW2B; rewrite tm_subst_ListCata, tm_subst_dpred_nil, tm_subst_dpred_cons; reflexivity.
Qed.

Lemma tm_ren_PredW2 : forall xi u,
  tm_ren xi (TmPredW2 u) = TmPredW2 (tm_ren xi u).
Proof. intros xi u; unfold TmPredW2; cbn [tm_ren]; rewrite tm_ren_PredW2B; reflexivity. Qed.

Lemma tm_subst_PredW2 : forall sig u,
  tm_subst sig (TmPredW2 u) = TmPredW2 (tm_subst sig u).
Proof. intros sig u; unfold TmPredW2; cbn [tm_subst]; rewrite tm_subst_PredW2B; reflexivity. Qed.

Lemma dpred_cons_eval_nd : forall G Delta bit w p,
  Forall (wf_fm G) Delta ->
  has_type G bit TyTwo ->
  has_type G w TyW2 ->
  has_type G p TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm p) (TmNorm w)) ->
  muIPV_nd G Delta
    (FmAnd
      (FmEq TyW2 (TmFst (tm_subst0 (TmPair bit (TmPair w p)) dpred_cons)) (TmCons TyTwo bit w))
      (FmAnd
        (FmSub TyN1 TyN1 (TmNorm (TmSnd (tm_subst0 (TmPair bit (TmPair w p)) dpred_cons)))
                         (TmNorm (TmCons TyTwo bit w)))
        (FmAnd
          (FmImp (FmEq TyTwo bit TmTrue)
                 (FmEq TyW2 (TmSnd (tm_subst0 (TmPair bit (TmPair w p)) dpred_cons)) (TmCons TyTwo TmFalse w)))
          (FmImp (FmEq TyTwo bit TmFalse)
                 (FmEq TyW2 (TmSnd (tm_subst0 (TmPair bit (TmPair w p)) dpred_cons))
                            (TmCase (TmOut w) (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift p)))))))).
Proof.
  intros G Delta bit w p HDel Hbit Hw Hp Hp_le.
  pose proof (has_type_wf_ctx _ _ _ Hbit) as Hctx.
  set (arg := TmPair bit (TmPair w p)).
  assert (Hwp : has_type G (TmPair w p) TyW2Pair) by (apply T_Pair; [exact Hw | exact Hp]).
  assert (Harg : has_type G arg (TyProd TyTwo TyW2Pair)) by (apply T_Pair; [exact Hbit | exact Hwp]).
  assert (Hfst_arg : muIPV_nd G Delta (FmEq TyTwo (TmFst arg) bit))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyTwo TyW2Pair bit (TmPair w p) Hbit Hwp)]).
  assert (Hsnd_arg : muIPV_nd G Delta (FmEq TyW2Pair (TmSnd arg) (TmPair w p)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2Pair bit (TmPair w p) Hbit Hwp)]).
  assert (Hf_f : has_type (TyW2Pair :: G) (TmFst (TmVar 0)) TyW2)
    by (apply T_Fst with (tau := TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  assert (Hf_s : has_type (TyW2Pair :: G) (TmSnd (TmVar 0)) TyW2)
    by (apply T_Snd with (sigma := TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_f Hsnd_arg) as Hfs1; unfold tm_subst0 in Hfs1; simpl in Hfs1.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s Hsnd_arg) as Hss1; unfold tm_subst0 in Hss1; simpl in Hss1.
  assert (Hfst_snd : muIPV_nd G Delta (FmEq TyW2 (TmFst (TmSnd arg)) w))
    by (eapply ipv_eq_trans; [exact Hfs1 | apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyW2 TyW2 w p Hw Hp)]]).
  assert (Hsnd_snd : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmSnd arg)) p))
    by (eapply ipv_eq_trans; [exact Hss1 | apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyW2 TyW2 w p Hw Hp)]]).
  unfold dpred_cons, tm_subst0; cbn [tm_subst up_tm scons];
    rewrite ?tm_subst_Cons, ?tm_subst_Nil, ?tm_subst_True, ?tm_subst_False;
    cbn [tm_subst up_tm scons]; fold arg.
  set (lhs1 := TmCons TyTwo (TmFst arg) (TmFst (TmSnd arg))).
  set (brL := TmCase (TmOut (TmFst (TmSnd arg))) (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift (TmSnd (TmSnd arg))))).
  set (brR := TmCons TyTwo TmFalse (TmFst (TmSnd arg))).
  set (lhs2 := TmCase (TmFst arg) (tm_shift brL) (tm_shift brR)).
  replace (TmCase (TmOut (TmFst (TmSnd (tm_ren S arg)))) (TmNil TyTwo)
            (TmCons TyTwo TmTrue (TmSnd (TmSnd (tm_ren S (tm_ren S arg))))))
    with (tm_shift brL)
    by (assert (Heq_ren : forall x, tm_ren (fun i => up_ren S (S i)) x = tm_ren (fun i => S (S i)) x)
          by (intro x; apply tm_ren_ext; intro i; reflexivity);
        unfold brL, tm_shift; cbn [tm_ren]; rewrite ?tm_ren_Nil, ?tm_ren_Cons, ?tm_ren_True_local;
        cbn [tm_ren]; rewrite !tm_ren_comp, !Heq_ren;
        reflexivity).
  replace (TmCons TyTwo TmFalse (TmFst (TmSnd (tm_ren S arg)))) with (tm_shift brR)
    by (unfold brR, tm_shift; cbn [tm_ren]; rewrite ?tm_ren_Cons, ?tm_ren_False_local; reflexivity).
  assert (Hlhs1_t : has_type G lhs1 TyW2)
    by (apply has_type_Cons; [apply T_Fst with (tau := TyW2Pair); exact Harg | apply T_Fst with (tau := TyW2); apply T_Snd with (sigma := TyTwo); exact Harg]).
  assert (HbrL_t : has_type G brL TyW2).
  { unfold brL; apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
    - pose proof (T_Out G (FList TyTwo) _ (T_Fst _ _ TyW2 TyW2 (T_Snd _ _ TyTwo TyW2Pair Harg))) as Ho;
        rewrite (unfold_mu_FList TyTwo) in Ho; exact Ho.
    - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]].
    - apply has_type_Cons;
        [ apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hctx]
        | apply has_type_weaken; [reflexivity | apply T_Snd with (sigma := TyW2); apply T_Snd with (sigma := TyTwo); exact Harg] ]. }
  assert (HbrR_t : has_type G brR TyW2)
    by (apply has_type_Cons; [apply has_type_False; exact Hctx | apply T_Fst with (tau := TyW2); apply T_Snd with (sigma := TyTwo); exact Harg]).
  assert (Hlhs2_t : has_type G lhs2 TyW2)
    by (apply T_Case with (sigma := TyOne) (tau := TyOne);
          [ apply T_Fst with (tau := TyW2Pair); exact Harg
          | apply has_type_weaken; [reflexivity | exact HbrL_t]
          | apply has_type_weaken; [reflexivity | exact HbrR_t] ]).
  (* 1. Fst equation *)
  assert (Heq_fst : muIPV_nd G Delta (FmEq TyW2 (TmFst (TmPair lhs1 lhs2)) (TmCons TyTwo bit w))).
  { eapply ipv_eq_trans;
      [ apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyW2 TyW2 lhs1 lhs2 Hlhs1_t Hlhs2_t)] |].
    assert (Hfc1 : has_type (TyTwo :: G) (TmCons TyTwo (TmVar 0) (tm_shift (TmFst (TmSnd arg)))) TyW2)
      by (apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | apply has_type_weaken; [reflexivity | apply T_Fst with (tau := TyW2); apply T_Snd with (sigma := TyTwo); exact Harg]]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfc1 Hfst_arg) as Hc1;
      unfold tm_subst0 in Hc1; rewrite !tm_subst_Cons, !tm_subst_scons_shift in Hc1; cbn [tm_subst scons] in Hc1.
    assert (Hfc2 : has_type (TyW2 :: G) (TmCons TyTwo (tm_shift bit) (TmVar 0)) TyW2)
      by (apply has_type_Cons; [apply has_type_weaken; [reflexivity | exact Hbit] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfc2 Hfst_snd) as Hc2;
      unfold tm_subst0 in Hc2; rewrite !tm_subst_Cons, !tm_subst_scons_shift in Hc2; cbn [tm_subst scons] in Hc2.
    exact (ipv_eq_trans _ _ _ _ _ _ Hc1 Hc2). }
  assert (Hsnd_pair : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair lhs1 lhs2)) lhs2))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyW2 TyW2 lhs1 lhs2 Hlhs1_t Hlhs2_t)]).
  (* Evaluate lhs2 under bit = TmTrue and bit = TmFalse *)
  assert (Hbit_tt : muIPV_nd G (FmEq TyTwo bit TmTrue :: Delta)
                      (FmEq TyW2 (TmSnd (TmPair lhs1 lhs2)) (TmCons TyTwo TmFalse w))).
  { set (D1 := FmEq TyTwo bit TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hbit | apply has_type_True; exact Hctx] | exact HDel]).
    assert (Hwbt : wf_fm G (FmEq TyTwo bit TmTrue))
      by (apply WF_Eq; [exact Hbit | apply has_type_True; exact Hctx]).
    assert (Hfa_tt : muIPV_nd G D1 (FmEq TyTwo (TmFst arg) TmTrue))
      by (eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwbt | exact Hfst_arg] | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]]).
    assert (Hfc : has_type (TyTwo :: G) (TmCase (TmVar 0) (tm_shift (tm_shift brL)) (tm_shift (tm_shift brR))) TyW2)
      by (apply T_Case with (sigma := TyOne) (tau := TyOne);
            [ apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]
            | apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact HbrL_t]]
            | apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact HbrR_t]] ]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfc Hfa_tt) as Hcc;
      unfold tm_subst0 in Hcc; cbn [tm_subst] in Hcc.
    replace (tm_subst (up_tm (scons (TmFst arg) TmVar)) (tm_shift (tm_shift brL))) with (tm_shift brL) in Hcc
      by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    replace (tm_subst (up_tm (scons (TmFst arg) TmVar)) (tm_shift (tm_shift brR))) with (tm_shift brR) in Hcc
      by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    replace (tm_subst (up_tm (scons TmTrue TmVar)) (tm_shift (tm_shift brL))) with (tm_shift brL) in Hcc
      by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    replace (tm_subst (up_tm (scons TmTrue TmVar)) (tm_shift (tm_shift brR))) with (tm_shift brR) in Hcc
      by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyOne TyW2 TmUnit (tm_shift brL) (tm_shift brR)
                  eq_refl (T_Unit G Hctx)
                  (has_type_weaken G TyOne brL TyW2 eq_refl HbrL_t)
                  (has_type_weaken G TyOne brR TyW2 eq_refl HbrR_t)) as HbR;
      unfold tm_subst0 in HbR; rewrite tm_subst_scons_shift in HbR.
    assert (Hfcons : has_type (TyW2 :: G) (TmCons TyTwo TmFalse (TmVar 0)) TyW2)
      by (apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; [reflexivity | exact Hctx] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfcons (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt Hfst_snd)) as HbrR_eq;
      unfold tm_subst0 in HbrR_eq; rewrite !tm_subst_Cons, ?tm_subst_False in HbrR_eq; cbn [tm_subst scons] in HbrR_eq.
    eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwbt | exact Hsnd_pair] |].
    eapply ipv_eq_trans; [exact Hcc | eapply ipv_eq_trans; [apply ND_Ax; [exact HD1 | exact HbR] | exact HbrR_eq]]. }
  assert (Hbit_ff : muIPV_nd G (FmEq TyTwo bit TmFalse :: Delta)
                      (FmEq TyW2 (TmSnd (TmPair lhs1 lhs2))
                                 (TmCase (TmOut w) (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift p))))).
  { set (D1 := FmEq TyTwo bit TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hbit | apply has_type_False; exact Hctx] | exact HDel]).
    assert (Hwbf : wf_fm G (FmEq TyTwo bit TmFalse))
      by (apply WF_Eq; [exact Hbit | apply has_type_False; exact Hctx]).
    assert (Hfa_ff : muIPV_nd G D1 (FmEq TyTwo (TmFst arg) TmFalse))
      by (eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwbf | exact Hfst_arg] | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]]).
    assert (Hfc : has_type (TyTwo :: G) (TmCase (TmVar 0) (tm_shift (tm_shift brL)) (tm_shift (tm_shift brR))) TyW2)
      by (apply T_Case with (sigma := TyOne) (tau := TyOne);
            [ apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]
            | apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact HbrL_t]]
            | apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact HbrR_t]] ]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfc Hfa_ff) as Hcc;
      unfold tm_subst0 in Hcc; cbn [tm_subst] in Hcc.
    replace (tm_subst (up_tm (scons (TmFst arg) TmVar)) (tm_shift (tm_shift brL))) with (tm_shift brL) in Hcc
      by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    replace (tm_subst (up_tm (scons (TmFst arg) TmVar)) (tm_shift (tm_shift brR))) with (tm_shift brR) in Hcc
      by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    replace (tm_subst (up_tm (scons TmFalse TmVar)) (tm_shift (tm_shift brL))) with (tm_shift brL) in Hcc
      by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    replace (tm_subst (up_tm (scons TmFalse TmVar)) (tm_shift (tm_shift brR))) with (tm_shift brR) in Hcc
      by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyOne TyW2 TmUnit (tm_shift brL) (tm_shift brR)
                  eq_refl (T_Unit G Hctx)
                  (has_type_weaken G TyOne brL TyW2 eq_refl HbrL_t)
                  (has_type_weaken G TyOne brR TyW2 eq_refl HbrR_t)) as HbL;
      unfold tm_subst0 in HbL; rewrite tm_subst_scons_shift in HbL.
    assert (Hf1 : has_type (TyW2 :: G)
                    (TmCase (TmOut (TmVar 0)) (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift (tm_shift (TmSnd (TmSnd arg)))))) TyW2).
    { assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
      - pose proof (T_Out (TyW2 :: G) (FList TyTwo) (TmVar 0) (T_Var _ 0 _ Hc1 eq_refl)) as Ho;
          rewrite (unfold_mu_FList TyTwo) in Ho; exact Ho.
      - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc1]].
      - apply has_type_Cons;
          [ apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hc1]
          | repeat (apply has_type_weaken; [reflexivity |]); apply T_Snd with (sigma := TyW2); apply T_Snd with (sigma := TyTwo); exact Harg ]. }
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf1 (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf Hfst_snd)) as Hbl1;
      unfold tm_subst0 in Hbl1; cbn [tm_subst] in Hbl1; rewrite ?tm_subst_Nil, ?tm_subst_Cons, ?tm_subst_True in Hbl1;
      cbn [tm_subst scons] in Hbl1.
    replace (tm_subst (up_tm (scons (TmFst (TmSnd arg)) TmVar)) (tm_shift (tm_shift (TmSnd (TmSnd arg)))))
      with (tm_shift (TmSnd (TmSnd arg))) in Hbl1
      by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    replace (tm_subst (up_tm (scons w TmVar)) (tm_shift (tm_shift (TmSnd (TmSnd arg)))))
      with (tm_shift (TmSnd (TmSnd arg))) in Hbl1
      by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
    assert (Hf2 : has_type (TyW2 :: G)
                    (TmCase (TmOut (tm_shift w)) (TmNil TyTwo) (TmCons TyTwo TmTrue (TmVar 1))) TyW2).
    { assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
      - pose proof (T_Out (TyW2 :: G) (FList TyTwo) (tm_shift w) (has_type_weaken G TyW2 w TyW2 eq_refl Hw)) as Ho;
          rewrite (unfold_mu_FList TyTwo) in Ho; exact Ho.
      - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc1]].
      - apply has_type_Cons;
          [ apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hc1]
          | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity] ]. }
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf2 (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf Hsnd_snd)) as Hbl2;
      unfold tm_subst0 in Hbl2; cbn [tm_subst] in Hbl2; rewrite ?tm_subst_Nil, ?tm_subst_Cons, ?tm_subst_True, !tm_subst_scons_shift in Hbl2;
      cbn [tm_subst up_tm scons] in Hbl2.
    eapply ipv_eq_trans; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact Hwbf | exact Hsnd_pair] |].
    eapply ipv_eq_trans; [exact Hcc | eapply ipv_eq_trans; [apply ND_Ax; [exact HD1 | exact HbL] | eapply ipv_eq_trans; [exact Hbl1 | exact Hbl2]]]. }
  (* 2. Norm bound ||TmSnd (TmPair lhs1 lhs2)|| \sqsubseteq ||TmCons TyTwo bit w|| *)
  assert (Hnorm_le : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (TmSnd (TmPair lhs1 lhs2))) (TmNorm (TmCons TyTwo bit w)))).
  { assert (Hfn : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
      by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact Hbit] | |].
    - (* bit = TmFalse *)
      set (D1 := FmEq TyTwo bit TmFalse :: Delta).
      assert (HD1 : Forall (wf_fm G) D1)
        by (constructor; [apply WF_Eq; [exact Hbit | apply has_type_False; exact Hctx] | exact HDel]).
      assert (Hwbf : wf_fm G (FmEq TyTwo bit TmFalse))
        by (apply WF_Eq; [exact Hbit | apply has_type_False; exact Hctx]).
      pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfn Hbit_ff) as Hn1; unfold tm_subst0 in Hn1; simpl in Hn1.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn1 |].
      (* Exhaust w: [] vs c :: w' *)
      set (GoalW := FmSub TyN1 TyN1
                      (TmNorm (TmCase (TmOut w) (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift p))))
                      (TmNorm (TmCons TyTwo bit w))).
      assert (HwGoalW : wf_fm G GoalW).
      { apply WF_Sub; [apply (T_Norm _ _ TyW2) | apply (T_Norm _ _ TyW2), has_type_Cons; [exact Hbit | exact Hw]].
        apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
        - pose proof (T_Out G (FList TyTwo) w Hw) as Ho; rewrite (unfold_mu_FList TyTwo) in Ho; exact Ho.
        - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]].
        - apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hctx] | apply has_type_weaken; [reflexivity | exact Hp]]. }
      apply (ipv_list_exhaust_nd G D1 TyTwo w GoalW eq_refl HD1 Hw HwGoalW).
      + (* w = [] *)
        set (D2 := FmEq TyW2 w (TmNil TyTwo) :: D1).
        assert (HD2 : Forall (wf_fm G) D2)
          by (constructor; [apply WF_Eq; [exact Hw | apply has_type_Nil; [reflexivity | exact Hctx]] | exact HD1]).
        assert (Hfcw : has_type (TyW2 :: G) (TmCase (TmOut (TmVar 0)) (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift (tm_shift p)))) TyW2).
        { assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
          apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
          - pose proof (T_Out (TyW2 :: G) (FList TyTwo) (TmVar 0) (T_Var _ 0 _ Hc1 eq_refl)) as Ho;
              rewrite (unfold_mu_FList TyTwo) in Ho; exact Ho.
          - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc1]].
          - apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hc1] | repeat (apply has_type_weaken; [reflexivity |]); exact Hp]. }
        pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hfcw (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))) as Hcw1;
          unfold tm_subst0 in Hcw1; cbn [tm_subst] in Hcw1; rewrite ?tm_subst_Nil, ?tm_subst_Cons, ?tm_subst_True in Hcw1.
        replace (tm_subst (up_tm (scons w TmVar)) (tm_shift (tm_shift p))) with (tm_shift p) in Hcw1
          by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
        replace (tm_subst (up_tm (scons (TmNil TyTwo) TmVar)) (tm_shift (tm_shift p))) with (tm_shift p) in Hcw1
          by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
        pose proof (case_out_list_nil_nd G D2 TyTwo TyW2 (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift p))
                      eq_refl HD2
                      (has_type_Nil (TyOne :: G) TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx))
                      (has_type_Cons (TyProd TyTwo TyW2 :: G) TyTwo TmTrue (tm_shift p)
                         (has_type_True _ (wf_ctx_cons (TyProd TyTwo TyW2) G eq_refl Hctx))
                         (has_type_weaken G (TyProd TyTwo TyW2) p TyW2 eq_refl Hp))) as Hcw2;
          unfold tm_subst0 in Hcw2; rewrite ?tm_subst_Nil in Hcw2.
        pose proof (ipv_eq_cong G D2 _ _ _ _ _ Hfn (ipv_eq_trans _ _ _ _ _ _ Hcw1 Hcw2)) as Hncw;
          unfold tm_subst0 in Hncw; simpl in Hncw.
        unfold GoalW; eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hncw |].
        eapply ipv_norm_mono; apply nil_sub_list_nd; [reflexivity | exact HD2 | apply has_type_Cons; [exact Hbit | exact Hw]].
      + (* w = c :: w' in G2 := TyW2 :: TyTwo :: G *)
        set (G2 := TyW2 :: TyTwo :: G).
        assert (Hc2 : wf_ctx G2 = true)
          by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
        set (bit2 := tm_shift (tm_shift bit)).
        set (w2 := tm_shift (tm_shift w)).
        set (p2 := tm_shift (tm_shift p)).
        assert (Hbit2 : has_type G2 bit2 TyTwo) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hbit).
        assert (Hw2 : has_type G2 w2 TyW2) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hw).
        assert (Hp2 : has_type G2 p2 TyW2) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hp).
        assert (Hc0 : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
        assert (Hw' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
        set (D2 := FmEq TyW2 w2 (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) w2
                   :: FmSub TyW2 TyW2 (TmVar 0) w2
                   :: map fm_shift (map fm_shift D1)).
        assert (HD2 : Forall (wf_fm G2) D2).
        { constructor; [apply WF_Eq; [exact Hw2 | apply has_type_Cons; [exact Hc0 | exact Hw']] |].
          constructor; [apply WF_Sub; [exact Hc0 | exact Hw2] |].
          constructor; [apply WF_Sub; [exact Hw' | exact Hw2] |].
          apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HD1]]. }
        unfold GoalW, fm_shift; cbn [fm_ren tm_ren]; rewrite ?tm_ren_Nil, ?tm_ren_Cons, ?tm_ren_True_local;
          fold bit2 w2.
        replace (tm_ren (up_ren S) (tm_ren (up_ren S) (tm_shift p))) with (tm_shift p2)
          by (symmetry; unfold p2, tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
        assert (Hfcw : has_type (TyW2 :: G2) (TmCase (TmOut (TmVar 0)) (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift (tm_shift p2)))) TyW2).
        { assert (Hc3 : wf_ctx (TyW2 :: G2) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc2]).
          apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
          - pose proof (T_Out (TyW2 :: G2) (FList TyTwo) (TmVar 0) (T_Var _ 0 _ Hc3 eq_refl)) as Ho;
              rewrite (unfold_mu_FList TyTwo) in Ho; exact Ho.
          - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc3]].
          - apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hc3] | do 2 (apply has_type_weaken; [reflexivity |]); exact Hp2]. }
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfcw (ND_Hyp _ _ G2 D2 _ Hc2 HD2 (or_introl eq_refl))) as Hcw1;
          unfold tm_subst0 in Hcw1; cbn [tm_subst] in Hcw1; rewrite ?tm_subst_Nil, ?tm_subst_Cons, ?tm_subst_True in Hcw1; cbn [tm_subst scons] in Hcw1.
        replace (tm_subst (up_tm (scons w2 TmVar)) (tm_shift (tm_shift p2))) with (tm_shift p2) in Hcw1
          by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
        replace (tm_subst (up_tm (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) TmVar)) (tm_shift (tm_shift p2))) with (tm_shift p2) in Hcw1
          by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
        pose proof (case_out_list_cons_nd G2 D2 TyTwo TyW2 (TmVar 1) (TmVar 0)
                      (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift p2))
                      eq_refl HD2 Hc0 Hw'
                      (has_type_Nil (TyOne :: G2) TyTwo eq_refl (wf_ctx_cons TyOne G2 eq_refl Hc2))
                      (has_type_Cons (TyProd TyTwo TyW2 :: G2) TyTwo TmTrue (tm_shift p2)
                         (has_type_True _ (wf_ctx_cons (TyProd TyTwo TyW2) G2 eq_refl Hc2))
                         (has_type_weaken G2 (TyProd TyTwo TyW2) p2 TyW2 eq_refl Hp2))) as Hcw2;
          unfold tm_subst0 in Hcw2; rewrite ?tm_subst_Cons, ?tm_subst_True, !tm_subst_scons_shift in Hcw2.
        assert (Hfn2 : has_type (TyW2 :: G2) (TmNorm (TmVar 0)) TyN1)
          by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfn2 (ipv_eq_trans _ _ _ _ _ _ Hcw1 Hcw2)) as Hncw;
          unfold tm_subst0 in Hncw; simpl in Hncw.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hncw |].
        (* ||tt :: p2|| = S^5 ||p2|| \sqsubseteq S^5 ||w2|| = ||bit2 :: w2||! *)
        pose proof (norm_cons_any_bit_eq_nd G2 D2 TmTrue p2 HD2 (has_type_True G2 Hc2) Hp2) as Hn_tp.
        pose proof (norm_cons_any_bit_eq_nd G2 D2 bit2 w2 HD2 Hbit2 Hw2) as Hn_bw.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_tp |].
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hn_bw |].
        pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl
                      (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf Hp_le))) as Hple_w.
        assert (Hple2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm p2) (TmNorm w2)))
          by (unfold fm_shift in Hple_w; cbn [fm_ren tm_ren] in Hple_w;
              apply ND_WeakHyp with (Delta1 := map fm_shift (map fm_shift D1));
                [exact HD2 | intros f Hf; right; right; right; exact Hf | exact Hple_w]).
        do 5 apply ipv_succ_mono; exact Hple2.
    - (* bit = TmTrue *)
      set (D1 := FmEq TyTwo bit TmTrue :: Delta).
      assert (HD1 : Forall (wf_fm G) D1)
        by (constructor; [apply WF_Eq; [exact Hbit | apply has_type_True; exact Hctx] | exact HDel]).
      pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfn Hbit_tt) as Hn1; unfold tm_subst0 in Hn1; simpl in Hn1.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn1 |].
      pose proof (norm_cons_any_bit_eq_nd G D1 TmFalse w HD1 (has_type_False G Hctx) Hw) as Hn_fw.
      pose proof (norm_cons_any_bit_eq_nd G D1 bit w HD1 Hbit Hw) as Hn_bw.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_fw |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hn_bw |].
      apply sub_refl_nd; [reflexivity | exact HD1 | apply has_type_iter_Succ, (T_Norm _ _ TyW2); exact Hw]. }
  apply ND_AndI; [exact Heq_fst |].
  apply ND_AndI; [exact Hnorm_le |].
  apply ND_AndI.
  - apply ND_ImpI; [apply WF_Eq; [exact Hbit | apply has_type_True; exact Hctx] | exact Hbit_tt].
  - apply ND_ImpI; [apply WF_Eq; [exact Hbit | apply has_type_False; exact Hctx] | exact Hbit_ff].
Qed.

Lemma pred_W2B_spec_nd : forall G Delta b u,
  Forall (wf_fm G) Delta ->
  has_type G b TyW2 ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 u b) ->
  muIPV_nd G Delta
    (FmAnd (FmEq TyW2 (TmFst (TmPredW2B b u)) u)
           (FmSub TyN1 TyN1 (TmNorm (TmSnd (TmPredW2B b u))) (TmNorm u))).
Proof.
  intros G Delta b u HDel Hb Hu Hu_b.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (b1 := tm_shift b).
  assert (Hb1 : has_type (TyW2 :: G) b1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hb]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmImp (FmSub TyW2 TyW2 (TmVar 0) b1)
                (FmAnd (FmEq TyW2 (TmFst (TmPredW2B b1 (TmVar 0))) (TmVar 0))
                       (FmSub TyN1 TyN1 (TmNorm (TmSnd (TmPredW2B b1 (TmVar 0)))) (TmNorm (TmVar 0))))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { unfold phi; apply WF_Imp; [apply WF_Sub; [exact Hv0 | exact Hb1] |].
    apply WF_And;
      [ apply WF_Eq; [apply T_Fst with (tau := TyW2), has_type_PredW2B; [exact Hb1 | exact Hv0] | exact Hv0]
      | apply WF_Sub; [apply (T_Norm _ _ TyW2), T_Snd with (sigma := TyW2), has_type_PredW2B; [exact Hb1 | exact Hv0] | apply (T_Norm _ _ TyW2); exact Hv0] ]. }
  assert (Hprv : muIPV_nd G Delta (fm_subst0 u phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo u phi eq_refl HDel Hu Hwphi
             (D0_Imp _ _ (D0_Sub _ _ _ _) (D0_And _ _ (D0_Eq _ _ _) (D0_Sub _ _ _ _)))).
    - (* Base u = [] *)
      unfold phi, b1, fm_subst0; cbn [fm_subst tm_subst];
        rewrite !tm_subst_PredW2B, !tm_subst_scons_shift, ?tm_subst_Nil; cbn [tm_subst scons].
      assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
      apply ND_ImpI; [apply WF_Sub; [exact Hnil | exact Hb] |].
      set (D1 := FmSub TyW2 TyW2 (TmNil TyTwo) b :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; [exact Hnil | exact Hb] | exact HDel]).
      assert (Hnb : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmNorm dpred_nil) (TmNorm (TmPair b b)))).
      { assert (H1 : muIPV_nd G D1 (FmEq TyN1 (TmNorm dpred_nil) (TmSucc (TmAdd (TmNorm (TmNil TyTwo)) (TmNorm (TmNil TyTwo))))))
          by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Pair Intuitionistic G TyW2 TyW2 _ _ Hnil Hnil)]).
        assert (H2 : muIPV_nd G D1 (FmEq TyN1 (TmNorm (TmPair b b)) (TmSucc (TmAdd (TmNorm b) (TmNorm b)))))
          by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Pair Intuitionistic G TyW2 TyW2 _ _ Hb Hb)]).
        assert (Hnb0 : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b)))
          by (eapply ipv_norm_mono; apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact H1 |].
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact H2 |].
        apply ipv_succ_mono, ipv_add_le_mono_nd; exact Hnb0. }
      pose proof (list_cata_beta_nil_nd G D1 TyTwo TyW2Pair TyW2Pair dpred_nil dpred_cons (TmPair b b)
                    eq_refl eq_refl HD1 (has_type_dpred_nil G Hctx) (has_type_dpred_cons G Hctx)
                    (T_Pair G b b TyW2 TyW2 Hb Hb) Hnb) as Hbeta.
      fold (TmPredW2B b (TmNil TyTwo)) in Hbeta.
      assert (Hf_f : has_type (TyW2Pair :: G) (TmFst (TmVar 0)) TyW2)
        by (apply T_Fst with (tau := TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
      assert (Hf_s : has_type (TyW2Pair :: G) (TmSnd (TmVar 0)) TyW2)
        by (apply T_Snd with (sigma := TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
      pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf_f Hbeta) as Hcf; unfold tm_subst0 in Hcf; simpl in Hcf.
      pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf_s Hbeta) as Hcs; unfold tm_subst0 in Hcs; simpl in Hcs.
      assert (Heqf : muIPV_nd G D1 (FmEq TyW2 (TmFst (TmPredW2B b (TmNil TyTwo))) (TmNil TyTwo)))
        by (eapply ipv_eq_trans; [exact Hcf | apply ND_Ax; [exact HD1 | apply (Ax_D2_Fst Intuitionistic G TyW2 TyW2 _ _ Hnil Hnil)]]).
      assert (Heqs : muIPV_nd G D1 (FmEq TyW2 (TmSnd (TmPredW2B b (TmNil TyTwo))) (TmNil TyTwo)))
        by (eapply ipv_eq_trans; [exact Hcs | apply ND_Ax; [exact HD1 | apply (Ax_D2_Snd Intuitionistic G TyW2 TyW2 _ _ Hnil Hnil)]]).
      apply ND_AndI; [exact Heqf |].
      assert (Hfn : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
        by (apply (T_Norm _ _ TyW2), T_Var; [exact Hc1 | reflexivity]).
      pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfn Heqs) as Hns; unfold tm_subst0 in Hns; simpl in Hns.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hns | apply sub_refl_nd; [reflexivity | exact HD1 | apply (T_Norm _ _ TyW2); exact Hnil]].
    - (* Step u = bit :: w in G2 := TyW2 :: TyTwo :: G *)
      set (G2 := TyW2 :: TyTwo :: G).
      assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
      set (b2 := tm_shift (tm_shift b)).
      assert (Hb2 : has_type G2 b2 TyW2) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hb).
      assert (Hbit : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hw : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      set (D1 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD1 : Forall (wf_fm G2) D1).
      { constructor;
          [ apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|i] ty Hi; exact Hi
          | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]] ]. }
      replace (fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi)
        with (FmImp (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) b2)
                (FmAnd (FmEq TyW2 (TmFst (TmPredW2B b2 (TmCons TyTwo (TmVar 1) (TmVar 0)))) (TmCons TyTwo (TmVar 1) (TmVar 0)))
                       (FmSub TyN1 TyN1 (TmNorm (TmSnd (TmPredW2B b2 (TmCons TyTwo (TmVar 1) (TmVar 0)))))
                                        (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0)))))).
      2: { unfold phi, b1; cbn [fm_subst tm_subst]; rewrite !tm_subst_PredW2B, ?tm_subst_Cons; cbn [tm_subst scons].
           replace (tm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift b)) with b2
             by (symmetry; unfold b2, tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; reflexivity).
           reflexivity. }
      apply ND_ImpI; [apply WF_Sub; [apply has_type_Cons; [exact Hbit | exact Hw] | exact Hb2] |].
      set (D2 := FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) b2 :: D1).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; [apply has_type_Cons; [exact Hbit | exact Hw] | exact Hb2] | exact HD1]).
      assert (Hw_b2 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) b2))
        by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HD2 | exact Hbit | exact Hw] | apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity]]).
      assert (HIH_raw : muIPV_nd G2 D2 (fm_ren (up_ren S) phi))
        by (apply ND_Hyp; [exact Hc2 | exact HD2 | right; left; reflexivity]).
      assert (HIH_eq : fm_ren (up_ren S) phi =
        FmImp (FmSub TyW2 TyW2 (TmVar 0) b2)
          (FmAnd (FmEq TyW2 (TmFst (TmPredW2B b2 (TmVar 0))) (TmVar 0))
                 (FmSub TyN1 TyN1 (TmNorm (TmSnd (TmPredW2B b2 (TmVar 0)))) (TmNorm (TmVar 0))))).
      { unfold phi, b1; cbn [fm_ren tm_ren]; rewrite !tm_ren_PredW2B; cbn [tm_ren up_ren].
        replace (tm_ren (up_ren S) (tm_shift b)) with b2
          by (symmetry; unfold b2, tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
        reflexivity. }
      rewrite HIH_eq in HIH_raw.
      pose proof (ND_ImpE _ _ _ _ _ _ HIH_raw Hw_b2) as HIH.
      set (r := TmPredW2B b2 (TmVar 0)).
      assert (Hr_t : has_type G2 r TyW2Pair) by (apply has_type_PredW2B; [exact Hb2 | exact Hw]).
      assert (Hr_eta : muIPV_nd G2 D2 (FmEq TyW2Pair r (TmPair (TmVar 0) (TmSnd r)))).
      { pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G2 D2 _ HD2 (Ax_D2_Eta Intuitionistic G2 TyW2 TyW2 r Hr_t)) as Heta.
        assert (Hfp : has_type (TyW2 :: G2) (TmPair (TmVar 0) (tm_shift (TmSnd r))) TyW2Pair)
          by (apply T_Pair; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity] | apply has_type_weaken; [reflexivity | apply T_Snd with (sigma := TyW2); exact Hr_t]]).
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfp (ND_AndE1 _ _ _ _ _ _ HIH)) as Hpc;
          unfold tm_subst0 in Hpc; cbn [tm_subst scons] in Hpc; rewrite !tm_subst_scons_shift in Hpc.
        exact (ipv_eq_trans _ _ _ _ _ _ Heta Hpc). }
      pose proof (dpred_cons_eval_nd G2 D2 (TmVar 1) (TmVar 0) (TmSnd r)
                    HD2 Hbit Hw (T_Snd _ _ TyW2 TyW2 Hr_t) (ND_AndE2 _ _ _ _ _ _ HIH)) as Hev.
      assert (Hfc : has_type (TyW2Pair :: G2) (tm_subst0 (TmPair (TmVar 2) (TmVar 0)) dpred_cons) TyW2Pair).
      { assert (Hc3 : wf_ctx (TyW2Pair :: G2) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc2]).
        eapply has_type_subst0_tm; [apply has_type_dpred_cons; exact Hc3 |].
        apply T_Pair; [apply T_Var; [exact Hc3 | reflexivity] | apply T_Var; [exact Hc3 | reflexivity]]. }
      pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfc Hr_eta) as Hdc_eq.
      replace (tm_subst0 r (tm_subst0 (TmPair (TmVar 2) (TmVar 0)) dpred_cons))
        with (tm_subst0 (TmPair (TmVar 1) r) dpred_cons) in Hdc_eq.
      2: { unfold tm_subst0; rewrite !tm_subst_comp.
           apply (has_type_subst_ext_on_ctx _ _ _ (has_type_dpred_cons [] eq_refl)).
           intros [|i] a Ha; [reflexivity | destruct i; discriminate]. }
      replace (tm_subst0 (TmPair (TmVar 0) (TmSnd r)) (tm_subst0 (TmPair (TmVar 2) (TmVar 0)) dpred_cons))
        with (tm_subst0 (TmPair (TmVar 1) (TmPair (TmVar 0) (TmSnd r))) dpred_cons) in Hdc_eq
        by (unfold tm_subst0; rewrite !tm_subst_comp; apply (has_type_subst_ext_on_ctx _ _ _ (has_type_dpred_cons [] eq_refl)); intros [|i] a Ha; [reflexivity | destruct i; discriminate]).
      set (c_step := tm_subst0 (TmPair (TmVar 1) (TmPair (TmVar 0) (TmSnd r))) dpred_cons).
      assert (Hcstep_t : has_type G2 c_step TyW2Pair)
        by (eapply has_type_subst0_tm; [apply has_type_dpred_cons; exact Hc2 | apply T_Pair; [exact Hbit | apply T_Pair; [exact Hw | apply T_Snd with (sigma := TyW2); exact Hr_t]]]).
      (* Show ||tm_subst0 (TmPair (TmVar 1) r) dpred_cons|| \sqsubseteq ||TmPair b2 b2|| *)
      assert (Hcand_le : muIPV_nd G2 D2
        (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair (TmVar 1) r) dpred_cons)) (TmNorm (TmPair b2 b2)))).
      { assert (HfnP : has_type (TyW2Pair :: G2) (TmNorm (TmVar 0)) TyN1)
          by (apply (T_Norm _ _ TyW2Pair), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ HfnP Hdc_eq) as Hnc1; unfold tm_subst0 in Hnc1; simpl in Hnc1.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc1 |].
        pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G2 D2 _ HD2 (Ax_D2_Eta Intuitionistic G2 TyW2 TyW2 c_step Hcstep_t)) as Heta_c.
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ HfnP Heta_c) as Hnc2; unfold tm_subst0 in Hnc2; simpl in Hnc2.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc2 |].
        assert (Hp1 : muIPV_nd G2 D2 (FmEq TyN1 (TmNorm (TmPair (TmFst c_step) (TmSnd c_step)))
                                                (TmSucc (TmAdd (TmNorm (TmFst c_step)) (TmNorm (TmSnd c_step))))))
          by (apply ND_Ax; [exact HD2 | apply (Ax_N2_Pair Intuitionistic G2 TyW2 TyW2 _ _ (T_Fst _ _ TyW2 TyW2 Hcstep_t) (T_Snd _ _ TyW2 TyW2 Hcstep_t))]).
        assert (Hp2 : muIPV_nd G2 D2 (FmEq TyN1 (TmNorm (TmPair b2 b2)) (TmSucc (TmAdd (TmNorm b2) (TmNorm b2)))))
          by (apply ND_Ax; [exact HD2 | apply (Ax_N2_Pair Intuitionistic G2 TyW2 TyW2 _ _ Hb2 Hb2)]).
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hp1 |].
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hp2 |].
        assert (HfnW : has_type (TyW2 :: G2) (TmNorm (TmVar 0)) TyN1)
          by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ HfnW (ND_AndE1 _ _ _ _ _ _ Hev)) as Hnf; unfold tm_subst0 in Hnf; simpl in Hnf.
        assert (Hbw_le_b2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm b2)))
          by (eapply ipv_norm_mono; apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity]).
        apply ipv_succ_mono, ipv_add_le_mono_nd.
        - eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnf | exact Hbw_le_b2].
        - eapply ipv_sub_trans; [exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hev)) | exact Hbw_le_b2]. }
      pose proof (list_cata_beta_cons_nd G2 D2 TyTwo TyW2Pair TyW2Pair dpred_nil dpred_cons (TmPair b2 b2)
                    (TmVar 1) (TmVar 0) eq_refl eq_refl HD2
                    (has_type_dpred_nil G2 Hc2) (has_type_dpred_cons G2 Hc2)
                    (T_Pair G2 b2 b2 TyW2 TyW2 Hb2 Hb2) Hbit Hw Hcand_le) as Hbeta.
      fold (TmPredW2B b2 (TmCons TyTwo (TmVar 1) (TmVar 0))) r in Hbeta.
      assert (Htot : muIPV_nd G2 D2 (FmEq TyW2Pair (TmPredW2B b2 (TmCons TyTwo (TmVar 1) (TmVar 0))) c_step))
        by (eapply ipv_eq_trans; [exact Hbeta | exact Hdc_eq]).
      assert (Hf_f : has_type (TyW2Pair :: G2) (TmFst (TmVar 0)) TyW2)
        by (apply T_Fst with (tau := TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
      assert (Hf_s : has_type (TyW2Pair :: G2) (TmSnd (TmVar 0)) TyW2)
        by (apply T_Snd with (sigma := TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
      pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_f Htot) as Hcf; unfold tm_subst0 in Hcf; simpl in Hcf.
      pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_s Htot) as Hcs; unfold tm_subst0 in Hcs; simpl in Hcs.
      apply ND_AndI.
      + eapply ipv_eq_trans; [exact Hcf | exact (ND_AndE1 _ _ _ _ _ _ Hev)].
      + assert (HfnW : has_type (TyW2 :: G2) (TmNorm (TmVar 0)) TyN1)
          by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ HfnW Hcs) as Hns; unfold tm_subst0 in Hns; simpl in Hns.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hns | exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hev))]. }
  unfold phi, b1, fm_subst0 in Hprv; cbn [fm_subst tm_subst] in Hprv;
    rewrite !tm_subst_PredW2B, !tm_subst_scons_shift in Hprv; cbn [tm_subst scons] in Hprv.
  exact (ND_ImpE _ _ _ _ _ _ Hprv Hu_b).
Qed.

Lemma pred_W2B_bound_indep_nd : forall G Delta b1 b2 u,
  Forall (wf_fm G) Delta ->
  has_type G b1 TyW2 ->
  has_type G b2 TyW2 ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 u b1) ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 u b2) ->
  muIPV_nd G Delta (FmEq TyW2Pair (TmPredW2B b1 u) (TmPredW2B b2 u)).
Proof.
  intros G Delta b1 b2 u HDel Hb1 Hb2 Hu Hu1 Hu2.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (b1_1 := tm_shift b1); set (b2_1 := tm_shift b2).
  assert (Hb1_1 : has_type (TyW2 :: G) b1_1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hb1]).
  assert (Hb2_1 : has_type (TyW2 :: G) b2_1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hb2]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmImp (FmSub TyW2 TyW2 (TmVar 0) (tm_shift u))
                    (FmEq TyW2Pair (TmPredW2B b1_1 (TmVar 0)) (TmPredW2B b2_1 (TmVar 0)))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (unfold phi; apply WF_Imp;
          [ apply WF_Sub; [exact Hv0 | apply has_type_weaken; [reflexivity | exact Hu]]
          | apply WF_Eq; [apply has_type_PredW2B; [exact Hb1_1 | exact Hv0] | apply has_type_PredW2B; [exact Hb2_1 | exact Hv0]] ]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 u phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo u phi eq_refl HDel Hu Hwphi (D0_Imp _ _ (D0_Sub _ _ _ _) (D0_Eq _ _ _))).
    - unfold phi, b1_1, b2_1, fm_subst0; cbn [fm_subst];
        rewrite !tm_subst_PredW2B, !tm_subst_scons_shift, ?tm_subst_Nil; cbn [tm_subst scons].
      assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
      apply ND_ImpI; [apply WF_Sub; [exact Hnil | exact Hu] |].
      set (D1 := FmSub TyW2 TyW2 (TmNil TyTwo) u :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; [exact Hnil | exact Hu] | exact HDel]).
      assert (Hnb : forall b0 (Hb0 : has_type G b0 TyW2),
        muIPV_nd G D1 (FmSub TyN1 TyN1 (TmNorm dpred_nil) (TmNorm (TmPair b0 b0)))).
      { intros b0 Hb0.
        assert (H1 : muIPV_nd G D1 (FmEq TyN1 (TmNorm dpred_nil) (TmSucc (TmAdd (TmNorm (TmNil TyTwo)) (TmNorm (TmNil TyTwo))))))
          by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Pair Intuitionistic G TyW2 TyW2 _ _ Hnil Hnil)]).
        assert (H2 : muIPV_nd G D1 (FmEq TyN1 (TmNorm (TmPair b0 b0)) (TmSucc (TmAdd (TmNorm b0) (TmNorm b0)))))
          by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Pair Intuitionistic G TyW2 TyW2 _ _ Hb0 Hb0)]).
        assert (Hnb0 : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b0)))
          by (eapply ipv_norm_mono; apply nil_sub_list_nd; [reflexivity | exact HD1 | exact Hb0]).
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact H1 |].
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact H2 |].
        apply ipv_succ_mono, ipv_add_le_mono_nd; exact Hnb0. }
      pose proof (list_cata_beta_nil_nd G D1 TyTwo TyW2Pair TyW2Pair dpred_nil dpred_cons (TmPair b1 b1)
                    eq_refl eq_refl HD1 (has_type_dpred_nil G Hctx) (has_type_dpred_cons G Hctx)
                    (T_Pair G b1 b1 TyW2 TyW2 Hb1 Hb1) (Hnb b1 Hb1)) as Hbeta1.
      pose proof (list_cata_beta_nil_nd G D1 TyTwo TyW2Pair TyW2Pair dpred_nil dpred_cons (TmPair b2 b2)
                    eq_refl eq_refl HD1 (has_type_dpred_nil G Hctx) (has_type_dpred_cons G Hctx)
                    (T_Pair G b2 b2 TyW2 TyW2 Hb2 Hb2) (Hnb b2 Hb2)) as Hbeta2.
      exact (ipv_eq_trans _ _ _ _ _ _ Hbeta1 (ipv_eq_sym _ _ _ _ _ Hbeta2)).
    - set (G2 := TyW2 :: TyTwo :: G).
      assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
      set (b1_2 := tm_shift (tm_shift b1)); set (b2_2 := tm_shift (tm_shift b2)); set (u2 := tm_shift (tm_shift u)).
      assert (Hb1_2 : has_type G2 b1_2 TyW2) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hb1).
      assert (Hb2_2 : has_type G2 b2_2 TyW2) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hb2).
      assert (Hu_2 : has_type G2 u2 TyW2) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hu).
      assert (Hbit : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hw : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      set (D1 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD1 : Forall (wf_fm G2) D1).
      { constructor;
          [ apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|i] ty Hi; exact Hi
          | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]] ]. }
      replace (fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi)
        with (FmImp (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) u2)
                    (FmEq TyW2Pair (TmPredW2B b1_2 (TmCons TyTwo (TmVar 1) (TmVar 0)))
                                   (TmPredW2B b2_2 (TmCons TyTwo (TmVar 1) (TmVar 0))))).
      2: { unfold phi, b1_1, b2_1; cbn [fm_subst]; rewrite !tm_subst_PredW2B, ?tm_subst_Cons; cbn [tm_subst scons].
           replace (tm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift u)) with u2
             by (symmetry; unfold u2, tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; reflexivity).
           replace (tm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift b1)) with b1_2
             by (symmetry; unfold b1_2, tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; reflexivity).
           replace (tm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift b2)) with b2_2
             by (symmetry; unfold b2_2, tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; reflexivity).
           reflexivity. }
      apply ND_ImpI; [apply WF_Sub; [apply has_type_Cons; [exact Hbit | exact Hw] | exact Hu_2] |].
      set (D2 := FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) u2 :: D1).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; [apply has_type_Cons; [exact Hbit | exact Hw] | exact Hu_2] | exact HD1]).
      assert (Hw_u2 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) u2))
        by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HD2 | exact Hbit | exact Hw] | apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity]]).
      assert (HIH_raw : muIPV_nd G2 D2 (fm_ren (up_ren S) phi))
        by (apply ND_Hyp; [exact Hc2 | exact HD2 | right; left; reflexivity]).
      assert (HIH_eq : fm_ren (up_ren S) phi =
        FmImp (FmSub TyW2 TyW2 (TmVar 0) u2)
              (FmEq TyW2Pair (TmPredW2B b1_2 (TmVar 0)) (TmPredW2B b2_2 (TmVar 0)))).
      { unfold phi, b1_1, b2_1; cbn [fm_ren]; rewrite !tm_ren_PredW2B; cbn [tm_ren up_ren].
        replace (tm_ren (up_ren S) (tm_shift u)) with u2
          by (symmetry; unfold u2, tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
        replace (tm_ren (up_ren S) (tm_shift b1)) with b1_2
          by (symmetry; unfold b1_2, tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
        replace (tm_ren (up_ren S) (tm_shift b2)) with b2_2
          by (symmetry; unfold b2_2, tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
        reflexivity. }
      rewrite HIH_eq in HIH_raw.
      pose proof (ND_ImpE _ _ _ _ _ _ HIH_raw Hw_u2) as HIH.
      (* Both b1_2 and b2_2 satisfy (TmCons TyTwo (TmVar 1) (TmVar 0)) \sqsubseteq b_i *)
      assert (Hu2_b1 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 u2 b1_2)).
      { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl Hu1)) as Hw1;
          unfold fm_shift in Hw1; cbn [fm_ren] in Hw1; fold u2 b1_2 in Hw1.
        apply ND_WeakHyp with (Delta1 := map fm_shift (map fm_shift Delta));
          [exact HD2 | intros f Hf; right; right; exact Hf | exact Hw1]. }
      assert (Hu2_b2 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 u2 b2_2)).
      { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl Hu2)) as Hw2;
          unfold fm_shift in Hw2; cbn [fm_ren] in Hw2; fold u2 b2_2 in Hw2.
        apply ND_WeakHyp with (Delta1 := map fm_shift (map fm_shift Delta));
          [exact HD2 | intros f Hf; right; right; exact Hf | exact Hw2]. }
      assert (Hbeta_any : forall b0 (Hb0 : has_type G2 b0 TyW2),
        muIPV_nd G2 D2 (FmSub TyW2 TyW2 u2 b0) ->
        muIPV_nd G2 D2
          (FmEq TyW2Pair (TmPredW2B b0 (TmCons TyTwo (TmVar 1) (TmVar 0)))
                         (tm_subst0 (TmPair (TmVar 1) (TmPredW2B b0 (TmVar 0))) dpred_cons))).
      { intros b0 Hb0 Hub0.
        assert (Hcw_b0 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) b0))
          by (eapply ipv_sub_trans; [apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity] | exact Hub0]).
        assert (Hw_b0 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) b0))
          by (eapply ipv_sub_trans; [exact Hw_u2 | exact Hub0]).
        pose proof (pred_W2B_spec_nd G2 D2 b0 (TmVar 0) HD2 Hb0 Hw Hw_b0) as Hsp.
        set (r0 := TmPredW2B b0 (TmVar 0)).
        assert (Hr0 : has_type G2 r0 TyW2Pair) by (apply has_type_PredW2B; [exact Hb0 | exact Hw]).
        assert (Hr0_eta : muIPV_nd G2 D2 (FmEq TyW2Pair r0 (TmPair (TmVar 0) (TmSnd r0)))).
        { pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G2 D2 _ HD2 (Ax_D2_Eta Intuitionistic G2 TyW2 TyW2 r0 Hr0)) as Heta.
          assert (Hfp : has_type (TyW2 :: G2) (TmPair (TmVar 0) (tm_shift (TmSnd r0))) TyW2Pair)
            by (apply T_Pair; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity] | apply has_type_weaken; [reflexivity | apply T_Snd with (sigma := TyW2); exact Hr0]]).
          pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfp (ND_AndE1 _ _ _ _ _ _ Hsp)) as Hpc;
            unfold tm_subst0 in Hpc; cbn [tm_subst scons] in Hpc; rewrite !tm_subst_scons_shift in Hpc.
          exact (ipv_eq_trans _ _ _ _ _ _ Heta Hpc). }
        pose proof (dpred_cons_eval_nd G2 D2 (TmVar 1) (TmVar 0) (TmSnd r0)
                      HD2 Hbit Hw (T_Snd _ _ TyW2 TyW2 Hr0) (ND_AndE2 _ _ _ _ _ _ Hsp)) as Hev.
        assert (Hfc : has_type (TyW2Pair :: G2) (tm_subst0 (TmPair (TmVar 2) (TmVar 0)) dpred_cons) TyW2Pair).
        { assert (Hc3 : wf_ctx (TyW2Pair :: G2) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc2]).
          eapply has_type_subst0_tm; [apply has_type_dpred_cons; exact Hc3 |].
          apply T_Pair; [apply T_Var; [exact Hc3 | reflexivity] | apply T_Var; [exact Hc3 | reflexivity]]. }
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfc Hr0_eta) as Hdc_eq.
        replace (tm_subst0 r0 (tm_subst0 (TmPair (TmVar 2) (TmVar 0)) dpred_cons))
          with (tm_subst0 (TmPair (TmVar 1) r0) dpred_cons) in Hdc_eq
          by (unfold tm_subst0; rewrite !tm_subst_comp; apply (has_type_subst_ext_on_ctx _ _ _ (has_type_dpred_cons [] eq_refl)); intros [|i] a Ha; [reflexivity | destruct i; discriminate]).
        replace (tm_subst0 (TmPair (TmVar 0) (TmSnd r0)) (tm_subst0 (TmPair (TmVar 2) (TmVar 0)) dpred_cons))
          with (tm_subst0 (TmPair (TmVar 1) (TmPair (TmVar 0) (TmSnd r0))) dpred_cons) in Hdc_eq
          by (unfold tm_subst0; rewrite !tm_subst_comp; apply (has_type_subst_ext_on_ctx _ _ _ (has_type_dpred_cons [] eq_refl)); intros [|i] a Ha; [reflexivity | destruct i; discriminate]).
        set (cs0 := tm_subst0 (TmPair (TmVar 1) (TmPair (TmVar 0) (TmSnd r0))) dpred_cons).
        assert (Hcs0 : has_type G2 cs0 TyW2Pair)
          by (eapply has_type_subst0_tm; [apply has_type_dpred_cons; exact Hc2 | apply T_Pair; [exact Hbit | apply T_Pair; [exact Hw | apply T_Snd with (sigma := TyW2); exact Hr0]]]).
        assert (HfnP : has_type (TyW2Pair :: G2) (TmNorm (TmVar 0)) TyN1)
          by (apply (T_Norm _ _ TyW2Pair), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ HfnP Hdc_eq) as Hnc1; unfold tm_subst0 in Hnc1; simpl in Hnc1.
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ HfnP (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G2 D2 _ HD2 (Ax_D2_Eta Intuitionistic G2 TyW2 TyW2 cs0 Hcs0))) as Hnc2;
          unfold tm_subst0 in Hnc2; simpl in Hnc2.
        assert (Hp1 : muIPV_nd G2 D2 (FmEq TyN1 (TmNorm (TmPair (TmFst cs0) (TmSnd cs0)))
                                                (TmSucc (TmAdd (TmNorm (TmFst cs0)) (TmNorm (TmSnd cs0))))))
          by (apply ND_Ax; [exact HD2 | apply (Ax_N2_Pair Intuitionistic G2 TyW2 TyW2 _ _ (T_Fst _ _ TyW2 TyW2 Hcs0) (T_Snd _ _ TyW2 TyW2 Hcs0))]).
        assert (Hp2 : muIPV_nd G2 D2 (FmEq TyN1 (TmNorm (TmPair b0 b0)) (TmSucc (TmAdd (TmNorm b0) (TmNorm b0)))))
          by (apply ND_Ax; [exact HD2 | apply (Ax_N2_Pair Intuitionistic G2 TyW2 TyW2 _ _ Hb0 Hb0)]).
        assert (HfnW : has_type (TyW2 :: G2) (TmNorm (TmVar 0)) TyN1)
          by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ HfnW (ND_AndE1 _ _ _ _ _ _ Hev)) as Hnf; unfold tm_subst0 in Hnf; simpl in Hnf.
        assert (Hbw_le : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm b0)))
          by (eapply ipv_norm_mono; exact Hcw_b0).
        assert (Hcand_le : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair (TmVar 1) r0) dpred_cons)) (TmNorm (TmPair b0 b0)))).
        { eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc1 |].
          eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc2 |].
          eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hp1 |].
          eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hp2 |].
          apply ipv_succ_mono, ipv_add_le_mono_nd;
            [ eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnf | exact Hbw_le]
            | eapply ipv_sub_trans; [exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hev)) | exact Hbw_le] ]. }
        exact (list_cata_beta_cons_nd G2 D2 TyTwo TyW2Pair TyW2Pair dpred_nil dpred_cons (TmPair b0 b0)
                 (TmVar 1) (TmVar 0) eq_refl eq_refl HD2
                 (has_type_dpred_nil G2 Hc2) (has_type_dpred_cons G2 Hc2)
                 (T_Pair G2 b0 b0 TyW2 TyW2 Hb0 Hb0) Hbit Hw Hcand_le). }
      pose proof (Hbeta_any b1_2 Hb1_2 Hu2_b1) as Hb_l.
      pose proof (Hbeta_any b2_2 Hb2_2 Hu2_b2) as Hb_r.
      assert (Hfc : has_type (TyW2Pair :: G2) (tm_subst0 (TmPair (TmVar 2) (TmVar 0)) dpred_cons) TyW2Pair).
      { assert (Hc3 : wf_ctx (TyW2Pair :: G2) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc2]).
        eapply has_type_subst0_tm; [apply has_type_dpred_cons; exact Hc3 |].
        apply T_Pair; [apply T_Var; [exact Hc3 | reflexivity] | apply T_Var; [exact Hc3 | reflexivity]]. }
      pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfc HIH) as Hcong.
      replace (tm_subst0 (TmPredW2B b1_2 (TmVar 0)) (tm_subst0 (TmPair (TmVar 2) (TmVar 0)) dpred_cons))
        with (tm_subst0 (TmPair (TmVar 1) (TmPredW2B b1_2 (TmVar 0))) dpred_cons) in Hcong
        by (unfold tm_subst0; rewrite !tm_subst_comp; apply (has_type_subst_ext_on_ctx _ _ _ (has_type_dpred_cons [] eq_refl)); intros [|i] a Ha; [reflexivity | destruct i; discriminate]).
      replace (tm_subst0 (TmPredW2B b2_2 (TmVar 0)) (tm_subst0 (TmPair (TmVar 2) (TmVar 0)) dpred_cons))
        with (tm_subst0 (TmPair (TmVar 1) (TmPredW2B b2_2 (TmVar 0))) dpred_cons) in Hcong
        by (unfold tm_subst0; rewrite !tm_subst_comp; apply (has_type_subst_ext_on_ctx _ _ _ (has_type_dpred_cons [] eq_refl)); intros [|i] a Ha; [reflexivity | destruct i; discriminate]).
      eapply ipv_eq_trans; [exact Hb_l | eapply ipv_eq_trans; [exact Hcong | apply ipv_eq_sym; exact Hb_r]]. }
  unfold phi, b1_1, b2_1, fm_subst0 in Hprv; cbn [fm_subst] in Hprv;
    rewrite !tm_subst_PredW2B, !tm_subst_scons_shift in Hprv; cbn [tm_subst scons] in Hprv.
  exact (ND_ImpE _ _ _ _ _ _ Hprv (sub_refl_nd TyW2 G Delta u eq_refl HDel Hu)).
Qed.

Lemma pred_W2_norm_le_nd : forall G Delta u,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPredW2 u)) (TmNorm u)).
Proof.
  intros G Delta u HDel Hu.
  exact (ND_AndE2 _ _ _ _ _ _ (pred_W2B_spec_nd G Delta u u HDel Hu Hu (sub_refl_nd TyW2 G Delta u eq_refl HDel Hu))).
Qed.

Lemma pred_W2_nil_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyW2 (TmPredW2 (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  intros G Delta Hctx HDel.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  pose proof (list_cata_beta_nil_nd G Delta TyTwo TyW2Pair TyW2Pair dpred_nil dpred_cons (TmPair (TmNil TyTwo) (TmNil TyTwo))
                eq_refl eq_refl HDel (has_type_dpred_nil G Hctx) (has_type_dpred_cons G Hctx)
                (T_Pair G _ _ TyW2 TyW2 Hnil Hnil)
                (sub_refl_nd TyN1 G Delta _ eq_refl HDel (T_Norm _ _ TyW2Pair (T_Pair G _ _ TyW2 TyW2 Hnil Hnil)))) as Hbeta.
  assert (Hf_s : has_type (TyW2Pair :: G) (TmSnd (TmVar 0)) TyW2)
    by (apply T_Snd with (sigma := TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s Hbeta) as Hcs; unfold tm_subst0 in Hcs; simpl in Hcs.
  eapply ipv_eq_trans; [exact Hcs | apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyW2 TyW2 _ _ Hnil Hnil)]].
Qed.

Lemma pred_W2_cons_tt_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmPredW2 (TmCons TyTwo TmTrue w)) (TmCons TyTwo TmFalse w)).
Proof.
  intros G Delta w HDel Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  set (u := TmCons TyTwo TmTrue w).
  assert (Hu : has_type G u TyW2) by (apply has_type_Cons; [exact Htt | exact Hw]).
  assert (Hw_u : muIPV_nd G Delta (FmSub TyW2 TyW2 w u)) by (apply tl_sub_cons_nd; [exact HDel | exact Htt | exact Hw]).
  pose proof (pred_W2B_spec_nd G Delta u w HDel Hu Hw Hw_u) as Hsp.
  pose proof (pred_W2B_bound_indep_nd G Delta u w w HDel Hu Hw Hw Hw_u (sub_refl_nd TyW2 G Delta w eq_refl HDel Hw)) as Hindep.
  set (r := TmPredW2B u w).
  assert (Hr : has_type G r TyW2Pair) by (apply has_type_PredW2B; [exact Hu | exact Hw]).
  assert (Hf_s : has_type (TyW2Pair :: G) (TmSnd (TmVar 0)) TyW2)
    by (apply T_Snd with (sigma := TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s Hindep) as Hsr_pw; unfold tm_subst0 in Hsr_pw; simpl in Hsr_pw.
  assert (Hr_eq : muIPV_nd G Delta (FmEq TyW2Pair r (TmPair w (TmPredW2 w)))).
  { pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel (Ax_D2_Eta Intuitionistic G TyW2 TyW2 r Hr)) as Heta.
    assert (Hf1 : has_type (TyW2 :: G) (TmPair (TmVar 0) (tm_shift (TmSnd r))) TyW2Pair)
      by (apply T_Pair; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | apply has_type_weaken; [reflexivity | apply T_Snd with (sigma := TyW2); exact Hr]]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 (ND_AndE1 _ _ _ _ _ _ Hsp)) as Hc1;
      unfold tm_subst0 in Hc1; cbn [tm_subst scons] in Hc1; rewrite !tm_subst_scons_shift in Hc1.
    assert (Hf2 : has_type (TyW2 :: G) (TmPair (tm_shift w) (TmVar 0)) TyW2Pair)
      by (apply T_Pair; [apply has_type_weaken; [reflexivity | exact Hw] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Hsr_pw) as Hc2;
      unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2; rewrite !tm_subst_scons_shift in Hc2.
    exact (ipv_eq_trans _ _ _ _ _ _ Heta (ipv_eq_trans _ _ _ _ _ _ Hc1 Hc2)). }
  pose proof (dpred_cons_eval_nd G Delta TmTrue w (TmPredW2 w) HDel Htt Hw (has_type_PredW2 G w Hw)
                (pred_W2_norm_le_nd G Delta w HDel Hw)) as Hev.
  assert (Hfc : has_type (TyW2Pair :: G) (tm_subst0 (TmPair TmTrue (TmVar 0)) dpred_cons) TyW2Pair).
  { assert (Hc1 : wf_ctx (TyW2Pair :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    eapply has_type_subst0_tm; [apply has_type_dpred_cons; exact Hc1 |].
    apply T_Pair; [apply has_type_True; exact Hc1 | apply T_Var; [exact Hc1 | reflexivity]]. }
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfc Hr_eq) as Hdc_eq.
  replace (tm_subst0 r (tm_subst0 (TmPair TmTrue (TmVar 0)) dpred_cons))
    with (tm_subst0 (TmPair TmTrue r) dpred_cons) in Hdc_eq
    by (unfold tm_subst0; rewrite !tm_subst_comp; apply (has_type_subst_ext_on_ctx _ _ _ (has_type_dpred_cons [] eq_refl)); intros [|i] a Ha; [cbn [tm_subst scons]; rewrite ?tm_subst_True; reflexivity | destruct i; discriminate]).
  replace (tm_subst0 (TmPair w (TmPredW2 w)) (tm_subst0 (TmPair TmTrue (TmVar 0)) dpred_cons))
    with (tm_subst0 (TmPair TmTrue (TmPair w (TmPredW2 w))) dpred_cons) in Hdc_eq
    by (unfold tm_subst0; rewrite !tm_subst_comp; apply (has_type_subst_ext_on_ctx _ _ _ (has_type_dpred_cons [] eq_refl)); intros [|i] a Ha; [cbn [tm_subst scons]; rewrite ?tm_subst_True; reflexivity | destruct i; discriminate]).
  set (cs := tm_subst0 (TmPair TmTrue (TmPair w (TmPredW2 w))) dpred_cons).
  assert (Hcs_t : has_type G cs TyW2Pair)
    by (eapply has_type_subst0_tm; [apply has_type_dpred_cons; exact Hctx | apply T_Pair; [exact Htt | apply T_Pair; [exact Hw | apply has_type_PredW2; exact Hw]]]).
  assert (HfnP : has_type (TyW2Pair :: G) (TmNorm (TmVar 0)) TyN1)
    by (apply (T_Norm _ _ TyW2Pair), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ HfnP Hdc_eq) as Hnc1; unfold tm_subst0 in Hnc1; simpl in Hnc1.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ HfnP (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel (Ax_D2_Eta Intuitionistic G TyW2 TyW2 cs Hcs_t))) as Hnc2;
    unfold tm_subst0 in Hnc2; simpl in Hnc2.
  assert (Hp1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair (TmFst cs) (TmSnd cs))) (TmSucc (TmAdd (TmNorm (TmFst cs)) (TmNorm (TmSnd cs))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyW2 TyW2 _ _ (T_Fst _ _ TyW2 TyW2 Hcs_t) (T_Snd _ _ TyW2 TyW2 Hcs_t))]).
  assert (Hp2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair u u)) (TmSucc (TmAdd (TmNorm u) (TmNorm u)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyW2 TyW2 _ _ Hu Hu)]).
  assert (HfnW : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
    by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ HfnW (ND_AndE1 _ _ _ _ _ _ Hev)) as Hnf; unfold tm_subst0 in Hnf; simpl in Hnf.
  assert (Hcand_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair TmTrue r) dpred_cons)) (TmNorm (TmPair u u)))).
  { eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc1 |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc2 |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hp1 |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hp2 |].
    apply ipv_succ_mono, ipv_add_le_mono_nd;
      [ eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnf | apply sub_refl_nd; [reflexivity | exact HDel | apply (T_Norm _ _ TyW2); exact Hu]]
      | exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hev)) ]. }
  pose proof (list_cata_beta_cons_nd G Delta TyTwo TyW2Pair TyW2Pair dpred_nil dpred_cons (TmPair u u)
                TmTrue w eq_refl eq_refl HDel
                (has_type_dpred_nil G Hctx) (has_type_dpred_cons G Hctx)
                (T_Pair G u u TyW2 TyW2 Hu Hu) Htt Hw Hcand_le) as Hbeta.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s (ipv_eq_trans _ _ _ _ _ _ Hbeta Hdc_eq)) as Hsnd_eq;
    unfold tm_subst0 in Hsnd_eq; simpl in Hsnd_eq.
  eapply ipv_eq_trans; [exact Hsnd_eq |].
  exact (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hev)))
           (ND_EqI _ _ G Delta TyTwo TmTrue HDel Htt)).
Qed.

Lemma pred_W2_cons_ff_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmPredW2 (TmCons TyTwo TmFalse w))
               (TmCase (TmOut w) (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift (TmPredW2 w))))).
Proof.
  intros G Delta w HDel Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  set (u := TmCons TyTwo TmFalse w).
  assert (Hu : has_type G u TyW2) by (apply has_type_Cons; [exact Hff | exact Hw]).
  assert (Hw_u : muIPV_nd G Delta (FmSub TyW2 TyW2 w u)) by (apply tl_sub_cons_nd; [exact HDel | exact Hff | exact Hw]).
  pose proof (pred_W2B_spec_nd G Delta u w HDel Hu Hw Hw_u) as Hsp.
  pose proof (pred_W2B_bound_indep_nd G Delta u w w HDel Hu Hw Hw Hw_u (sub_refl_nd TyW2 G Delta w eq_refl HDel Hw)) as Hindep.
  set (r := TmPredW2B u w).
  assert (Hr : has_type G r TyW2Pair) by (apply has_type_PredW2B; [exact Hu | exact Hw]).
  assert (Hf_s : has_type (TyW2Pair :: G) (TmSnd (TmVar 0)) TyW2)
    by (apply T_Snd with (sigma := TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s Hindep) as Hsr_pw; unfold tm_subst0 in Hsr_pw; simpl in Hsr_pw.
  assert (Hr_eq : muIPV_nd G Delta (FmEq TyW2Pair r (TmPair w (TmPredW2 w)))).
  { pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel (Ax_D2_Eta Intuitionistic G TyW2 TyW2 r Hr)) as Heta.
    assert (Hf1 : has_type (TyW2 :: G) (TmPair (TmVar 0) (tm_shift (TmSnd r))) TyW2Pair)
      by (apply T_Pair; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | apply has_type_weaken; [reflexivity | apply T_Snd with (sigma := TyW2); exact Hr]]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 (ND_AndE1 _ _ _ _ _ _ Hsp)) as Hc1;
      unfold tm_subst0 in Hc1; cbn [tm_subst scons] in Hc1; rewrite !tm_subst_scons_shift in Hc1.
    assert (Hf2 : has_type (TyW2 :: G) (TmPair (tm_shift w) (TmVar 0)) TyW2Pair)
      by (apply T_Pair; [apply has_type_weaken; [reflexivity | exact Hw] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Hsr_pw) as Hc2;
      unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2; rewrite !tm_subst_scons_shift in Hc2.
    exact (ipv_eq_trans _ _ _ _ _ _ Heta (ipv_eq_trans _ _ _ _ _ _ Hc1 Hc2)). }
  pose proof (dpred_cons_eval_nd G Delta TmFalse w (TmPredW2 w) HDel Hff Hw (has_type_PredW2 G w Hw)
                (pred_W2_norm_le_nd G Delta w HDel Hw)) as Hev.
  assert (Hfc : has_type (TyW2Pair :: G) (tm_subst0 (TmPair TmFalse (TmVar 0)) dpred_cons) TyW2Pair).
  { assert (Hc1 : wf_ctx (TyW2Pair :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    eapply has_type_subst0_tm; [apply has_type_dpred_cons; exact Hc1 |].
    apply T_Pair; [apply has_type_False; exact Hc1 | apply T_Var; [exact Hc1 | reflexivity]]. }
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfc Hr_eq) as Hdc_eq.
  replace (tm_subst0 r (tm_subst0 (TmPair TmFalse (TmVar 0)) dpred_cons))
    with (tm_subst0 (TmPair TmFalse r) dpred_cons) in Hdc_eq
    by (unfold tm_subst0; rewrite !tm_subst_comp; apply (has_type_subst_ext_on_ctx _ _ _ (has_type_dpred_cons [] eq_refl)); intros [|i] a Ha; [cbn [tm_subst scons]; rewrite ?tm_subst_False; reflexivity | destruct i; discriminate]).
  replace (tm_subst0 (TmPair w (TmPredW2 w)) (tm_subst0 (TmPair TmFalse (TmVar 0)) dpred_cons))
    with (tm_subst0 (TmPair TmFalse (TmPair w (TmPredW2 w))) dpred_cons) in Hdc_eq
    by (unfold tm_subst0; rewrite !tm_subst_comp; apply (has_type_subst_ext_on_ctx _ _ _ (has_type_dpred_cons [] eq_refl)); intros [|i] a Ha; [cbn [tm_subst scons]; rewrite ?tm_subst_False; reflexivity | destruct i; discriminate]).
  set (cs := tm_subst0 (TmPair TmFalse (TmPair w (TmPredW2 w))) dpred_cons).
  assert (Hcs_t : has_type G cs TyW2Pair)
    by (eapply has_type_subst0_tm; [apply has_type_dpred_cons; exact Hctx | apply T_Pair; [exact Hff | apply T_Pair; [exact Hw | apply has_type_PredW2; exact Hw]]]).
  assert (HfnP : has_type (TyW2Pair :: G) (TmNorm (TmVar 0)) TyN1)
    by (apply (T_Norm _ _ TyW2Pair), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ HfnP Hdc_eq) as Hnc1; unfold tm_subst0 in Hnc1; simpl in Hnc1.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ HfnP (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel (Ax_D2_Eta Intuitionistic G TyW2 TyW2 cs Hcs_t))) as Hnc2;
    unfold tm_subst0 in Hnc2; simpl in Hnc2.
  assert (Hp1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair (TmFst cs) (TmSnd cs))) (TmSucc (TmAdd (TmNorm (TmFst cs)) (TmNorm (TmSnd cs))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyW2 TyW2 _ _ (T_Fst _ _ TyW2 TyW2 Hcs_t) (T_Snd _ _ TyW2 TyW2 Hcs_t))]).
  assert (Hp2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair u u)) (TmSucc (TmAdd (TmNorm u) (TmNorm u)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyW2 TyW2 _ _ Hu Hu)]).
  assert (HfnW : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
    by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ HfnW (ND_AndE1 _ _ _ _ _ _ Hev)) as Hnf; unfold tm_subst0 in Hnf; simpl in Hnf.
  assert (Hcand_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair TmFalse r) dpred_cons)) (TmNorm (TmPair u u)))).
  { eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc1 |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc2 |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hp1 |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hp2 |].
    apply ipv_succ_mono, ipv_add_le_mono_nd;
      [ eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnf | apply sub_refl_nd; [reflexivity | exact HDel | apply (T_Norm _ _ TyW2); exact Hu]]
      | exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hev)) ]. }
  pose proof (list_cata_beta_cons_nd G Delta TyTwo TyW2Pair TyW2Pair dpred_nil dpred_cons (TmPair u u)
                TmFalse w eq_refl eq_refl HDel
                (has_type_dpred_nil G Hctx) (has_type_dpred_cons G Hctx)
                (T_Pair G u u TyW2 TyW2 Hu Hu) Hff Hw Hcand_le) as Hbeta.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_s (ipv_eq_trans _ _ _ _ _ _ Hbeta Hdc_eq)) as Hsnd_eq;
    unfold tm_subst0 in Hsnd_eq; simpl in Hsnd_eq.
  eapply ipv_eq_trans; [exact Hsnd_eq |].
  exact (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hev)))
           (ND_EqI _ _ G Delta TyTwo TmFalse HDel Hff)).
Qed.

Local Opaque TmPredW2.

Lemma pred_succ_W2_nd : forall G Delta u,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmPredW2 (TmDyadicSucc u)) u).
Proof.
  intros G Delta u HDel Hu; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmEq TyW2 (TmPredW2 (TmDyadicSucc (TmVar 0))) (TmVar 0)).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (unfold phi; apply WF_Eq; [apply has_type_PredW2, has_type_DyadicSucc; exact Hv0 | exact Hv0]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 u phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo u phi eq_refl HDel Hu Hwphi (D0_Eq _ _ _)).
    - unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_PredW2, !tm_subst_DyadicSucc; cbn [tm_subst scons].
      assert (Hfp : has_type (TyW2 :: G) (TmPredW2 (TmVar 0)) TyW2) by (apply has_type_PredW2; exact Hv0).
      pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfp (dyadic_succ_nil_nd G Delta Hctx HDel)) as Hc1';
        unfold tm_subst0 in Hc1'; rewrite !tm_subst_PredW2 in Hc1'; cbn [tm_subst scons] in Hc1'.
      assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
      pose proof (pred_W2_cons_ff_nd G Delta (TmNil TyTwo) HDel Hnil) as Hpf.
      pose proof (case_out_list_nil_nd G Delta TyTwo TyW2 (TmNil TyTwo)
                    (TmCons TyTwo TmTrue (tm_shift (TmPredW2 (TmNil TyTwo))))
                    eq_refl HDel
                    (has_type_Nil (TyOne :: G) TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx))
                    (has_type_Cons (TyProd TyTwo TyW2 :: G) TyTwo TmTrue _
                       (has_type_True _ (wf_ctx_cons (TyProd TyTwo TyW2) G eq_refl Hctx))
                       (has_type_weaken G (TyProd TyTwo TyW2) _ TyW2 eq_refl (has_type_PredW2 G _ Hnil)))) as Hcn;
        unfold tm_subst0 in Hcn; rewrite ?tm_subst_Nil in Hcn; unfold tm_shift in Hcn; rewrite !tm_ren_PredW2, ?tm_ren_Nil in Hcn.
      eapply ipv_eq_trans; [exact Hc1' | eapply ipv_eq_trans; [exact Hpf | exact Hcn]].
    - set (G2 := TyW2 :: TyTwo :: G).
      assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
      assert (Hbit : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hw : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      set (D1 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD1 : Forall (wf_fm G2) D1).
      { constructor;
          [ apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|i] ty Hi; exact Hi
          | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]] ]. }
      unfold phi; cbn [fm_subst]; rewrite !tm_subst_PredW2, !tm_subst_DyadicSucc; cbn [tm_subst scons].
      assert (HIH : muIPV_nd G2 D1 (FmEq TyW2 (TmPredW2 (TmDyadicSucc (TmVar 0))) (TmVar 0))).
      { assert (Hraw : muIPV_nd G2 D1 (fm_ren (up_ren S) phi))
          by (apply ND_Hyp; [exact Hc2 | exact HD1 | left; reflexivity]).
        unfold phi in Hraw; cbn [fm_ren] in Hraw; rewrite !tm_ren_PredW2, !tm_ren_DyadicSucc in Hraw;
          cbn [tm_ren up_ren] in Hraw; exact Hraw. }
      assert (Hfp2 : has_type (TyW2 :: G2) (TmPredW2 (TmVar 0)) TyW2)
        by (apply has_type_PredW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
      eapply ND_OrE; [apply two_exhaust_nd; [exact HD1 | exact Hbit] | |].
      + (* bit = TmFalse: succ(ff :: w) = tt :: w, pred(tt :: w) = ff :: w *)
        set (D2 := FmEq TyTwo (TmVar 1) TmFalse :: D1).
        assert (HD2 : Forall (wf_fm G2) D2)
          by (constructor; [apply WF_Eq; [exact Hbit | apply has_type_False; exact Hc2] | exact HD1]).
        assert (Hbe : muIPV_nd G2 D2 (FmEq TyTwo (TmVar 1) TmFalse))
          by (apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity]).
        assert (Hf_cw : has_type (TyTwo :: G2) (TmCons TyTwo (TmVar 0) (TmVar 1)) TyW2)
          by (apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]]).
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_cw Hbe) as Hcw_eq;
          unfold tm_subst0 in Hcw_eq; rewrite !tm_subst_Cons in Hcw_eq; cbn [tm_subst scons] in Hcw_eq; rewrite ?tm_subst_False in Hcw_eq.
        assert (Hf_ps : has_type (TyW2 :: G2) (TmPredW2 (TmDyadicSucc (TmVar 0))) TyW2)
          by (apply has_type_PredW2, has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_ps Hcw_eq) as H1;
          unfold tm_subst0 in H1; rewrite !tm_subst_PredW2, !tm_subst_DyadicSucc in H1; cbn [tm_subst scons] in H1.
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfp2 (dyadic_succ_bit0_nd G2 D2 (TmVar 0) HD2 Hw)) as H2;
          unfold tm_subst0 in H2; rewrite !tm_subst_PredW2 in H2; cbn [tm_subst scons] in H2.
        eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | eapply ipv_eq_trans; [apply pred_W2_cons_tt_nd; [exact HD2 | exact Hw] | apply ipv_eq_sym; exact Hcw_eq]]].
      + (* bit = TmTrue: succ(tt :: w) = ff :: succ(w), pred(ff :: succ(w)) = tt :: pred(succ(w)) = tt :: w! *)
        set (D2 := FmEq TyTwo (TmVar 1) TmTrue :: D1).
        assert (HD2 : Forall (wf_fm G2) D2)
          by (constructor; [apply WF_Eq; [exact Hbit | apply has_type_True; exact Hc2] | exact HD1]).
        assert (Hwbt : wf_fm G2 (FmEq TyTwo (TmVar 1) TmTrue))
          by (apply WF_Eq; [exact Hbit | apply has_type_True; exact Hc2]).
        assert (Hbe : muIPV_nd G2 D2 (FmEq TyTwo (TmVar 1) TmTrue))
          by (apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity]).
        assert (Hf_cw : has_type (TyTwo :: G2) (TmCons TyTwo (TmVar 0) (TmVar 1)) TyW2)
          by (apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]]).
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_cw Hbe) as Hcw_eq;
          unfold tm_subst0 in Hcw_eq; rewrite !tm_subst_Cons in Hcw_eq; cbn [tm_subst scons] in Hcw_eq; rewrite ?tm_subst_True in Hcw_eq.
        assert (Hf_ps : has_type (TyW2 :: G2) (TmPredW2 (TmDyadicSucc (TmVar 0))) TyW2)
          by (apply has_type_PredW2, has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_ps Hcw_eq) as H1;
          unfold tm_subst0 in H1; rewrite !tm_subst_PredW2, !tm_subst_DyadicSucc in H1; cbn [tm_subst scons] in H1.
        pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfp2 (dyadic_succ_bit1_nd G2 D2 (TmVar 0) HD2 Hw)) as H2;
          unfold tm_subst0 in H2; rewrite !tm_subst_PredW2 in H2; cbn [tm_subst scons] in H2.
        pose proof (pred_W2_cons_ff_nd G2 D2 (TmDyadicSucc (TmVar 0)) HD2 (has_type_DyadicSucc _ _ Hw)) as H3.
        (* Exhaust TmDyadicSucc (TmVar 0): [] is impossible by dyadic_succ_neq_nil_nd! *)
        set (sw := TmDyadicSucc (TmVar 0)).
        assert (Hsw : has_type G2 sw TyW2) by (apply has_type_DyadicSucc; exact Hw).
        set (GoalC := FmEq TyW2 (TmCase (TmOut sw) (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift (TmPredW2 sw))))
                                (TmCons TyTwo TmTrue (TmVar 0))).
        assert (HwGoalC : wf_fm G2 GoalC).
        { apply WF_Eq; [| apply has_type_Cons; [apply has_type_True; exact Hc2 | exact Hw]].
          apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
          - pose proof (T_Out G2 (FList TyTwo) sw Hsw) as Ho; rewrite (unfold_mu_FList TyTwo) in Ho; exact Ho.
          - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc2]].
          - apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hc2] | apply has_type_weaken; [reflexivity | apply has_type_PredW2; exact Hsw]]. }
        assert (Hcase_eq : muIPV_nd G2 D2 GoalC).
        { apply (ipv_list_exhaust_nd G2 D2 TyTwo sw GoalC eq_refl HD2 Hsw HwGoalC).
          - set (D3 := FmEq TyW2 sw (TmNil TyTwo) :: D2).
            assert (HD3 : Forall (wf_fm G2) D3)
              by (constructor; [apply WF_Eq; [exact Hsw | apply has_type_Nil; [reflexivity | exact Hc2]] | exact HD2]).
            apply ND_BotE; [exact HwGoalC |].
            exact (ND_ImpE _ _ _ _ _ _ (dyadic_succ_neq_nil_nd G2 D3 (TmVar 0) HD3 Hw)
                     (ND_Hyp _ _ G2 D3 _ Hc2 HD3 (or_introl eq_refl))).
          - set (G4 := TyW2 :: TyTwo :: G2).
            assert (Hc4 : wf_ctx G4 = true)
              by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc2]]).
            set (sw4 := tm_shift (tm_shift sw)).
            assert (Hsw4 : has_type G4 sw4 TyW2) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hsw).
            assert (Hc0 : has_type G4 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc4 | reflexivity]).
            assert (Hw'4 : has_type G4 (TmVar 0) TyW2) by (apply T_Var; [exact Hc4 | reflexivity]).
            set (D4 := FmEq TyW2 sw4 (TmCons TyTwo (TmVar 1) (TmVar 0))
                       :: FmSub TyTwo TyW2 (TmVar 1) sw4
                       :: FmSub TyW2 TyW2 (TmVar 0) sw4
                       :: map fm_shift (map fm_shift D2)).
            assert (HD4 : Forall (wf_fm G4) D4).
            { constructor; [apply WF_Eq; [exact Hsw4 | apply has_type_Cons; [exact Hc0 | exact Hw'4]] |].
              constructor; [apply WF_Sub; [exact Hc0 | exact Hsw4] |].
              constructor; [apply WF_Sub; [exact Hw'4 | exact Hsw4] |].
              apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HD2]]. }
            unfold GoalC, fm_shift; cbn [fm_ren tm_ren]; rewrite ?tm_ren_Nil, ?tm_ren_Cons, ?tm_ren_True_local; fold sw4.
            replace (tm_ren (up_ren S) (tm_ren (up_ren S) (tm_shift (TmPredW2 sw))))
              with (tm_shift (TmPredW2 sw4))
              by (symmetry; unfold sw4, tm_shift; rewrite !tm_ren_PredW2, !tm_ren_comp; f_equal; apply tm_ren_ext; intro i; reflexivity).
            cbn [tm_ren up_ren].
            assert (Hfcw : has_type (TyW2 :: G4) (TmCase (TmOut (TmVar 0)) (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift (tm_shift (TmPredW2 sw4))))) TyW2).
            { assert (Hc5 : wf_ctx (TyW2 :: G4) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc4]).
              apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
              - pose proof (T_Out (TyW2 :: G4) (FList TyTwo) (TmVar 0) (T_Var _ 0 _ Hc5 eq_refl)) as Ho;
                  rewrite (unfold_mu_FList TyTwo) in Ho; exact Ho.
              - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc5]].
              - apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hc5] | repeat (apply has_type_weaken; [reflexivity |]); apply has_type_PredW2; exact Hsw4]. }
            pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hfcw (ND_Hyp _ _ G4 D4 _ Hc4 HD4 (or_introl eq_refl))) as Hk1;
              unfold tm_subst0 in Hk1; cbn [tm_subst] in Hk1; rewrite ?tm_subst_Nil, ?tm_subst_Cons, ?tm_subst_True in Hk1; cbn [tm_subst scons] in Hk1.
            replace (tm_subst (up_tm (scons sw4 TmVar)) (tm_shift (tm_shift (TmPredW2 sw4)))) with (tm_shift (TmPredW2 sw4)) in Hk1
              by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
            replace (tm_subst (up_tm (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) TmVar)) (tm_shift (tm_shift (TmPredW2 sw4)))) with (tm_shift (TmPredW2 sw4)) in Hk1
              by (symmetry; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
            pose proof (case_out_list_cons_nd G4 D4 TyTwo TyW2 (TmVar 1) (TmVar 0)
                          (TmNil TyTwo) (TmCons TyTwo TmTrue (tm_shift (TmPredW2 sw4)))
                          eq_refl HD4 Hc0 Hw'4
                          (has_type_Nil (TyOne :: G4) TyTwo eq_refl (wf_ctx_cons TyOne G4 eq_refl Hc4))
                          (has_type_Cons (TyProd TyTwo TyW2 :: G4) TyTwo TmTrue _
                             (has_type_True _ (wf_ctx_cons (TyProd TyTwo TyW2) G4 eq_refl Hc4))
                             (has_type_weaken G4 (TyProd TyTwo TyW2) _ TyW2 eq_refl (has_type_PredW2 G4 _ Hsw4)))) as Hk2;
              unfold tm_subst0 in Hk2; rewrite ?tm_subst_Cons, ?tm_subst_True, !tm_subst_scons_shift in Hk2.
            pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl
                          (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt HIH))) as HIH_w.
            assert (HIH4 : muIPV_nd G4 D4 (FmEq TyW2 (TmPredW2 sw4) (TmVar 2))).
            { unfold fm_shift in HIH_w; cbn [fm_ren] in HIH_w; rewrite !tm_ren_PredW2, !tm_ren_DyadicSucc in HIH_w; cbn [tm_ren] in HIH_w.
              replace (TmDyadicSucc (TmVar 2)) with sw4 in HIH_w
                by (unfold sw4, sw, tm_shift; rewrite !tm_ren_DyadicSucc; reflexivity).
              apply ND_WeakHyp with (Delta1 := map fm_shift (map fm_shift D2));
                [exact HD4 | intros f Hf; right; right; right; exact Hf | exact HIH_w]. }
            assert (Hfct : has_type (TyW2 :: G4) (TmCons TyTwo TmTrue (TmVar 0)) TyW2)
              by (apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hc4] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc4] | reflexivity]]).
            pose proof (ipv_eq_cong G4 D4 _ _ _ _ _ Hfct HIH4) as Hk3;
              unfold tm_subst0 in Hk3; rewrite !tm_subst_Cons, ?tm_subst_True in Hk3; cbn [tm_subst scons] in Hk3.
            eapply ipv_eq_trans; [exact Hk1 | eapply ipv_eq_trans; [exact Hk2 | exact Hk3]]. }
        eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | eapply ipv_eq_trans; [exact H3 | eapply ipv_eq_trans; [exact Hcase_eq | apply ipv_eq_sym; exact Hcw_eq]]]]. }
  unfold phi, fm_subst0 in Hprv; cbn [fm_subst] in Hprv;
    rewrite !tm_subst_PredW2, !tm_subst_DyadicSucc in Hprv; cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

Lemma succ_pred_W2_nd : forall G Delta u,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmNot (FmEq TyW2 u (TmNil TyTwo))) ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicSucc (TmPredW2 u)) u).
Proof.
  intros G Delta u HDel Hu Hneq.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  (* By ipv_dyadic_ind_Delta0_nd on phi(v) := (v <> [] -> succ(pred(v)) = v) up to u! *)
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmImp (FmNot (FmEq TyW2 (TmVar 0) (TmNil TyTwo)))
                    (FmEq TyW2 (TmDyadicSucc (TmPredW2 (TmVar 0))) (TmVar 0))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (unfold phi; apply WF_Imp;
          [ apply wf_fm_Not, WF_Eq; [exact Hv0 | apply has_type_Nil; [reflexivity | exact Hc1]]
          | apply WF_Eq; [apply has_type_DyadicSucc, has_type_PredW2; exact Hv0 | exact Hv0] ]).
  assert (HD0phi : is_Delta0 phi) by (unfold phi; apply D0_Imp; [apply D0_Imp; [apply D0_Eq | apply D0_Bot] | apply D0_Eq]).
  pose proof (ipv_dyadic_ind_Delta0_nd G Delta phi u HDel Hu Hwphi HD0phi) as Hind.
  assert (Hbase : muIPV_nd G Delta (fm_subst0 (TmNil TyTwo) phi)).
  { unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_DyadicSucc, !tm_subst_PredW2, ?tm_subst_Nil; cbn [tm_subst scons].
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
    apply ND_ImpI; [apply wf_fm_Not, WF_Eq; [exact Hnil | exact Hnil] |].
    set (D1 := FmNot (FmEq TyW2 (TmNil TyTwo) (TmNil TyTwo)) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not, WF_Eq; [exact Hnil | exact Hnil] | exact HDel]).
    apply ND_BotE; [apply WF_Eq; [apply has_type_DyadicSucc, has_type_PredW2; exact Hnil | exact Hnil] |].
    exact (ND_ImpE _ _ _ _ _ _ (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl)) (ND_EqI _ _ G D1 TyW2 _ HD1 Hnil)). }
  assert (Hstep : muIPV_nd G Delta
    (FmBForallDyadicLe u
      (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))).
  { apply (nd_bforall_dyadic_le_intro Intuitionistic (muPV_axiom Intuitionistic) G Delta u _ HDel Hu).
    set (G1 := TyW2 :: G).
    set (D1 := FmDyadicLe (TmVar 0) (tm_shift u) :: FmPrec (TmVar 0) (tm_shift u) :: map fm_shift Delta).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply wf_fm_DyadicLe; [exact Hv0 | apply has_type_weaken; [reflexivity | exact Hu]] |
          constructor; [apply WF_Sub; apply (T_Norm _ _ TyW2); [exact Hv0 | apply has_type_weaken; [reflexivity | exact Hu]] |
          apply Forall_map_fm_shift; [reflexivity | exact HDel]]]).
    apply ND_ImpI; [exact Hwphi |].
    set (D2 := phi :: D1); assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [exact Hwphi | exact HD1]).
    unfold phi; cbn [fm_subst]; rewrite !tm_subst_DyadicSucc, !tm_subst_PredW2, ?tm_subst_Nil; cbn [tm_subst scons].
    set (Hwneq := wf_fm_Not G1 _ (WF_Eq G1 TyW2 (TmDyadicSucc (TmVar 0)) (TmNil TyTwo)
                    (has_type_DyadicSucc _ _ Hv0) (has_type_Nil G1 TyTwo eq_refl Hc1))).
    apply ND_ImpI; [exact Hwneq |].
    set (D3 := FmNot (FmEq TyW2 (TmDyadicSucc (TmVar 0)) (TmNil TyTwo)) :: D2).
    assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [exact Hwneq | exact HD2]).
    assert (Hfs : has_type (TyW2 :: G1) (TmDyadicSucc (TmVar 0)) TyW2)
      by (apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
    pose proof (ipv_eq_cong G1 D3 _ _ _ _ _ Hfs (pred_succ_W2_nd G1 D3 (TmVar 0) HD3 Hv0)) as Hc;
      unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicSucc in Hc; cbn [tm_subst scons] in Hc; exact Hc. }
  pose proof (ND_ImpE _ _ _ _ _ _ Hind (ND_AndI _ _ _ _ _ _ Hbase Hstep)) as Hall.
  pose proof (nd_bforall_dyadic_le_elim Intuitionistic (muPV_axiom Intuitionistic)
                (muPV_axiom_wf Intuitionistic) (fun G0 p Hp => Hp) G Delta u u phi HDel Hu Hu
                Hall (dyadic_le_refl_eq_nd G Delta u HDel Hu)) as Hinst.
  unfold phi, fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
    rewrite !tm_subst_DyadicSucc, !tm_subst_PredW2, ?tm_subst_Nil in Hinst; cbn [tm_subst scons] in Hinst.
  exact (ND_ImpE _ _ _ _ _ _ Hinst Hneq).
Qed.

(** Numerical doubling [\mathsf{TmDoubleW2}(r)] with [\nu(\mathsf{TmDoubleW2}(r)) = 2\nu(r)] *)
Definition TmDoubleW2 (r : tm) : tm :=
  TmCase (TmOut r) (TmNil TyTwo) (TmCons TyTwo TmTrue (TmPredW2 (tm_shift r))).

Lemma has_type_DoubleW2 : forall G r,
  has_type G r TyW2 ->
  has_type G (TmDoubleW2 r) TyW2.
Proof.
  intros G r Hr; pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
  unfold TmDoubleW2; apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
  - pose proof (T_Out G (FList TyTwo) r Hr) as Ho; rewrite (unfold_mu_FList TyTwo) in Ho; exact Ho.
  - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]].
  - apply has_type_Cons;
      [ apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hctx]
      | apply has_type_PredW2, has_type_weaken; [reflexivity | exact Hr] ].
Qed.

Lemma tm_ren_DoubleW2 : forall xi r,
  tm_ren xi (TmDoubleW2 r) = TmDoubleW2 (tm_ren xi r).
Proof.
  intros xi r; unfold TmDoubleW2; cbn [tm_ren];
    rewrite ?tm_ren_Nil, ?tm_ren_Cons, ?tm_ren_True_local, tm_ren_PredW2;
    repeat f_equal; unfold tm_shift; rewrite !tm_ren_comp; reflexivity.
Qed.

Lemma tm_subst_DoubleW2 : forall sig r,
  tm_subst sig (TmDoubleW2 r) = TmDoubleW2 (tm_subst sig r).
Proof.
  intros sig r; unfold TmDoubleW2; cbn [tm_subst];
    rewrite ?tm_subst_Nil, ?tm_subst_Cons, ?tm_subst_True, tm_subst_PredW2;
    repeat f_equal; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_subst;
    apply tm_subst_ext; intro i; reflexivity.
Qed.

Lemma double_W2_nil_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyW2 (TmDoubleW2 (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  intros G Delta Hctx HDel.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  unfold TmDoubleW2.
  pose proof (case_out_list_nil_nd G Delta TyTwo TyW2 (TmNil TyTwo)
                (TmCons TyTwo TmTrue (TmPredW2 (tm_shift (TmNil TyTwo))))
                eq_refl HDel
                (has_type_Nil (TyOne :: G) TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx))
                (has_type_Cons (TyProd TyTwo TyW2 :: G) TyTwo TmTrue _
                   (has_type_True _ (wf_ctx_cons (TyProd TyTwo TyW2) G eq_refl Hctx))
                   (has_type_PredW2 _ _ (has_type_weaken G (TyProd TyTwo TyW2) _ TyW2 eq_refl Hnil)))) as H.
  unfold tm_subst0 in H; rewrite ?tm_subst_Nil in H; exact H.
Qed.

Lemma double_W2_cons_nd : forall G Delta b r',
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G r' TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmDoubleW2 (TmCons TyTwo b r'))
               (TmCons TyTwo TmTrue (TmPredW2 (TmCons TyTwo b r')))).
Proof.
  intros G Delta b r' HDel Hb Hr'; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hbr : has_type G (TmCons TyTwo b r') TyW2) by (apply has_type_Cons; [exact Hb | exact Hr']).
  unfold TmDoubleW2.
  pose proof (case_out_list_cons_nd G Delta TyTwo TyW2 b r' (TmNil TyTwo)
                (TmCons TyTwo TmTrue (TmPredW2 (tm_shift (TmCons TyTwo b r'))))
                eq_refl HDel Hb Hr'
                (has_type_Nil (TyOne :: G) TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx))
                (has_type_Cons (TyProd TyTwo TyW2 :: G) TyTwo TmTrue _
                   (has_type_True _ (wf_ctx_cons (TyProd TyTwo TyW2) G eq_refl Hctx))
                   (has_type_PredW2 _ _ (has_type_weaken G (TyProd TyTwo TyW2) _ TyW2 eq_refl Hbr)))) as H.
  unfold tm_subst0 in H; rewrite ?tm_subst_Cons, ?tm_subst_True, tm_subst_PredW2, tm_subst_scons_shift in H; exact H.
Qed.

Lemma double_W2_norm_le_nd : forall G Delta r,
  Forall (wf_fm G) Delta ->
  has_type G r TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmDoubleW2 r)) (Nat.iter 5 TmSucc (TmNorm r))).
Proof.
  intros G Delta r HDel Hr; pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
  set (Goal := FmSub TyN1 TyN1 (TmNorm (TmDoubleW2 r)) (Nat.iter 5 TmSucc (TmNorm r))).
  assert (HwGoal : wf_fm G Goal)
    by (apply WF_Sub; [apply (T_Norm _ _ TyW2), has_type_DoubleW2; exact Hr | apply has_type_iter_Succ, (T_Norm _ _ TyW2); exact Hr]).
  apply (ipv_list_exhaust_nd G Delta TyTwo r Goal eq_refl HDel Hr HwGoal).
  - set (D1 := FmEq TyW2 r (TmNil TyTwo) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hr | apply has_type_Nil; [reflexivity | exact Hctx]] | exact HDel]).
    assert (Hfd : has_type (TyW2 :: G) (TmNorm (TmDoubleW2 (TmVar 0))) TyN1)
      by (apply (T_Norm _ _ TyW2), has_type_DoubleW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfd (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc1;
      unfold tm_subst0 in Hc1; cbn [tm_subst] in Hc1; rewrite !tm_subst_DoubleW2 in Hc1; cbn [tm_subst scons] in Hc1; rewrite ?tm_subst_Nil in Hc1.
    assert (Hfn : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
      by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfn (double_W2_nil_nd G D1 Hctx HD1)) as Hc2; unfold tm_subst0 in Hc2; simpl in Hc2.
    unfold Goal; eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc1 | exact Hc2] |].
    eapply ipv_sub_trans;
      [ eapply ipv_norm_mono; apply nil_sub_list_nd; [reflexivity | exact HD1 | exact Hr]
      | do 5 (eapply ipv_sub_trans; [| apply n_sub_succ_n_nd; [exact HD1 | repeat apply has_type_Succ; apply (T_Norm _ _ TyW2); exact Hr]]);
        apply sub_refl_nd; [reflexivity | exact HD1 | apply (T_Norm _ _ TyW2); exact Hr] ].
  - set (G2 := TyW2 :: TyTwo :: G).
    assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
    set (r2 := tm_shift (tm_shift r)).
    assert (Hr2 : has_type G2 r2 TyW2) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hr).
    assert (Hb0 : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hr' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
    set (D2 := FmEq TyW2 r2 (TmCons TyTwo (TmVar 1) (TmVar 0))
               :: FmSub TyTwo TyW2 (TmVar 1) r2
               :: FmSub TyW2 TyW2 (TmVar 0) r2
               :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [apply WF_Eq; [exact Hr2 | apply has_type_Cons; [exact Hb0 | exact Hr']] |].
      constructor; [apply WF_Sub; [exact Hb0 | exact Hr2] |].
      constructor; [apply WF_Sub; [exact Hr' | exact Hr2] |].
      apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]. }
    unfold Goal, fm_shift; cbn [fm_ren tm_ren]; rewrite !tm_ren_DoubleW2; fold r2.
    assert (Hfd : has_type (TyW2 :: G2) (TmNorm (TmDoubleW2 (TmVar 0))) TyN1)
      by (apply (T_Norm _ _ TyW2), has_type_DoubleW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfd (ND_Hyp _ _ G2 D2 _ Hc2 HD2 (or_introl eq_refl))) as Hc1;
      unfold tm_subst0 in Hc1; cbn [tm_subst] in Hc1; rewrite !tm_subst_DoubleW2 in Hc1; cbn [tm_subst scons] in Hc1; rewrite ?tm_subst_Cons in Hc1; cbn [tm_subst scons] in Hc1.
    assert (Hfn : has_type (TyW2 :: G2) (TmNorm (TmVar 0)) TyN1)
      by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfn (double_W2_cons_nd G2 D2 (TmVar 1) (TmVar 0) HD2 Hb0 Hr')) as Hc2';
      unfold tm_subst0 in Hc2'; simpl in Hc2'.
    assert (Hfp : has_type (TyW2 :: G2) (TmNorm (TmCons TyTwo TmTrue (TmPredW2 (TmVar 0)))) TyN1)
      by (apply (T_Norm _ _ TyW2), has_type_Cons; [apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hc2] | apply has_type_PredW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfp (ipv_eq_sym _ _ _ _ _ (ND_Hyp _ _ G2 D2 _ Hc2 HD2 (or_introl eq_refl)))) as Hc3;
      unfold tm_subst0 in Hc3; cbn [tm_subst] in Hc3; rewrite ?tm_subst_Cons, ?tm_subst_True, !tm_subst_PredW2 in Hc3; cbn [tm_subst scons] in Hc3.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hc2' | exact Hc3]] |].
    eapply ipv_sub_eq_l;
      [ apply ipv_eq_sym, norm_cons_any_bit_eq_nd; [exact HD2 | apply has_type_True; exact Hc2 | apply has_type_PredW2; exact Hr2] |].
    do 5 apply ipv_succ_mono.
    exact (pred_W2_norm_le_nd G2 D2 r2 HD2 Hr2).
Qed.

Local Opaque TmDoubleW2.

(* ========================================================================= *)
(** ** Part 3: Generic Fixed-Bound Aligned [\mathsf{W}_2] Combinator [\mathsf{TmAlignedW2}] *)
(* ========================================================================= *)

Definition TyAlignSt : ty := TyProd TyN1 TyW2.

Definition comb_ap3 (comb ou ov r : tm) : tm :=
  tm_subst (scons r (scons ov (scons ou TmVar))) comb.

Lemma has_type_comb_ap3 : forall G comb ou ov r,
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  has_type G ou TyOptBit ->
  has_type G ov TyOptBit ->
  has_type G r TyW2 ->
  has_type G (comb_ap3 comb ou ov r) TyW2.
Proof.
  intros G comb ou ov r Hcomb Hou Hov Hr.
  pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
  unfold comb_ap3; apply (has_type_subst [TyW2; TyOptBit; TyOptBit] G _ comb TyW2 Hcomb Hctx).
  intros [|[|[|i]]] ty Hi; simpl in Hi;
    [ inversion Hi; subst; exact Hr
    | inversion Hi; subst; exact Hov
    | inversion Hi; subst; exact Hou
    | destruct i; discriminate ].
Qed.

Lemma tm_ren_comb_ap3 : forall comb xi ou ov r,
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  tm_ren xi (comb_ap3 comb ou ov r) = comb_ap3 comb (tm_ren xi ou) (tm_ren xi ov) (tm_ren xi r).
Proof.
  intros comb xi ou ov r Hcomb.
  unfold comb_ap3; rewrite tm_ren_subst.
  apply (has_type_subst_ext_on_ctx [TyW2; TyOptBit; TyOptBit] comb TyW2 Hcomb).
  intros [|[|[|i]]] a Ha; simpl; [reflexivity | reflexivity | reflexivity | destruct i; discriminate].
Qed.

Lemma tm_subst_comb_ap3 : forall comb sig ou ov r,
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  tm_subst sig (comb_ap3 comb ou ov r) = comb_ap3 comb (tm_subst sig ou) (tm_subst sig ov) (tm_subst sig r).
Proof.
  intros comb sig ou ov r Hcomb.
  unfold comb_ap3; rewrite tm_subst_comp.
  apply (has_type_subst_ext_on_ctx [TyW2; TyOptBit; TyOptBit] comb TyW2 Hcomb).
  intros [|[|[|i]]] a Ha; simpl; [reflexivity | reflexivity | reflexivity | destruct i; discriminate].
Qed.

Definition aligned_bound (M : tm) : tm :=
  TmAdd (TmMul M (nat_tally 15)) (nat_tally 7).

Definition aligned_step (comb M u v : tm) : tm :=
  let M2 := tm_shift (tm_shift M) in
  let u2 := tm_shift (tm_shift u) in
  let v2 := tm_shift (tm_shift v) in
  let k  := TmFst (TmVar 0) in
  let r  := TmSnd (TmVar 0) in
  let j  := sub_N1_tm M2 (TmSucc k) in
  TmCase (TmVar 0)
    (TmPair TmZeroN1 (TmNil TyTwo))
    (TmPair (TmSucc k)
      (comb_ap3 comb
        (TmHeadOptW2 (TmDropList TyTwo u2 j))
        (TmHeadOptW2 (TmDropList TyTwo v2 j))
        r)).

Definition TmAlignedIter (comb M u v m : tm) : tm :=
  TmIter FN1 TyAlignSt m (aligned_step comb M u v) (aligned_bound M).

Definition TmAlignedW2 (comb u v : tm) : tm :=
  let M := TmAdd (TmListLen TyTwo u) (TmListLen TyTwo v) in
  TmSnd (TmAlignedIter comb M u v M).

Lemma has_type_aligned_bound : forall G M,
  has_type G M TyN1 ->
  has_type G (aligned_bound M) TyN1.
Proof.
  intros G M HM; pose proof (has_type_wf_ctx _ _ _ HM) as Hctx.
  unfold aligned_bound; apply T_Add;
    [ apply T_Mul; [exact HM | apply has_type_nat_tally; exact Hctx]
    | apply has_type_nat_tally; exact Hctx ].
Qed.

Lemma has_type_aligned_step : forall G comb M u v,
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  has_type G M TyN1 ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  has_type (TySum TyOne TyAlignSt :: G) (aligned_step comb M u v) TyAlignSt.
Proof.
  intros G comb M u v Hcomb HM Hu Hv; pose proof (has_type_wf_ctx _ _ _ HM) as Hctx.
  assert (Hc1 : wf_ctx (TySum TyOne TyAlignSt :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hc2 : wf_ctx (TyAlignSt :: TySum TyOne TyAlignSt :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc1]).
  assert (Hst : has_type (TyAlignSt :: TySum TyOne TyAlignSt :: G) (TmVar 0) TyAlignSt) by (apply T_Var; [exact Hc2 | reflexivity]).
  assert (Hk : has_type (TyAlignSt :: TySum TyOne TyAlignSt :: G) (TmFst (TmVar 0)) TyN1) by (apply T_Fst with (tau := TyW2); exact Hst).
  assert (Hr : has_type (TyAlignSt :: TySum TyOne TyAlignSt :: G) (TmSnd (TmVar 0)) TyW2) by (apply T_Snd with (sigma := TyN1); exact Hst).
  assert (Hj : has_type (TyAlignSt :: TySum TyOne TyAlignSt :: G) (sub_N1_tm (tm_shift (tm_shift M)) (TmSucc (TmFst (TmVar 0)))) TyN1)
    by (apply has_type_sub_N1_tm; [repeat (apply has_type_weaken; [reflexivity |]); exact HM | apply has_type_Succ; exact Hk]).
  unfold aligned_step; cbv zeta; apply T_Case with (sigma := TyOne) (tau := TyAlignSt).
  - apply T_Var; [exact Hc1 | reflexivity].
  - apply T_Pair;
      [ apply has_type_ZeroN1; apply wf_ctx_cons; [reflexivity | exact Hc1]
      | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc1]] ].
  - apply T_Pair; [apply has_type_Succ; exact Hk |].
    apply has_type_comb_ap3;
      [ exact Hcomb
      | apply has_type_HeadOptW2, has_type_DropList; [reflexivity | repeat (apply has_type_weaken; [reflexivity |]); exact Hu | exact Hj]
      | apply has_type_HeadOptW2, has_type_DropList; [reflexivity | repeat (apply has_type_weaken; [reflexivity |]); exact Hv | exact Hj]
      | exact Hr ].
Qed.

Lemma has_type_AlignedIter : forall G comb M u v m,
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  has_type G M TyN1 ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  has_type G m TyN1 ->
  has_type G (TmAlignedIter comb M u v m) TyAlignSt.
Proof.
  intros G comb M u v m Hcomb HM Hu Hv Hm.
  unfold TmAlignedIter; apply T_Iter with (tau := TyN1);
    [ reflexivity | exact Hm
    | change (ty_subst0 TyAlignSt FN1) with (TySum TyOne TyAlignSt);
      apply has_type_aligned_step; [exact Hcomb | exact HM | exact Hu | exact Hv]
    | apply has_type_aligned_bound; exact HM ].
Qed.

Lemma has_type_AlignedW2 : forall G comb u v,
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  has_type G (TmAlignedW2 comb u v) TyW2.
Proof.
  intros G comb u v Hcomb Hu Hv.
  assert (HM : has_type G (TmAdd (TmListLen TyTwo u) (TmListLen TyTwo v)) TyN1)
    by (apply T_Add; apply has_type_ListLen; [exact Hu | exact Hv]).
  unfold TmAlignedW2; cbv zeta; apply T_Snd with (sigma := TyN1);
    apply has_type_AlignedIter; [exact Hcomb | exact HM | exact Hu | exact Hv | exact HM].
Qed.

Lemma tm_ren_aligned_step : forall comb xi M u v,
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  tm_ren (up_ren xi) (aligned_step comb M u v) =
  aligned_step comb (tm_ren xi M) (tm_ren xi u) (tm_ren xi v).
Proof.
  intros comb xi M u v Hcomb.
  unfold aligned_step; cbv zeta; cbn [tm_ren];
    rewrite ?tm_ren_ZeroN1, ?tm_ren_Nil, ?tm_ren_Succ_local, (tm_ren_comb_ap3 comb _ _ _ _ Hcomb),
            !tm_ren_HeadOptW2, !tm_ren_DropList, !tm_ren_sub_N1_tm, ?tm_ren_Succ_local;
    cbn [tm_ren].
  repeat f_equal; unfold tm_shift; rewrite !tm_ren_comp; reflexivity.
Qed.

Lemma tm_subst_aligned_step : forall comb sig M u v,
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  tm_subst (up_tm sig) (aligned_step comb M u v) =
  aligned_step comb (tm_subst sig M) (tm_subst sig u) (tm_subst sig v).
Proof.
  intros comb sig M u v Hcomb.
  unfold aligned_step; cbv zeta; cbn [tm_subst];
    rewrite ?tm_subst_ZeroN1, ?tm_subst_Nil, ?tm_subst_Succ_local, (tm_subst_comb_ap3 comb _ _ _ _ Hcomb),
            !tm_subst_HeadOptW2, !tm_subst_DropList, !tm_subst_sub_N1_tm, ?tm_subst_Succ_local;
    cbn [tm_subst].
  assert (Hsh2 : forall x, tm_subst (up_tm (up_tm sig)) (tm_shift (tm_shift x)) = tm_shift (tm_shift (tm_subst sig x)))
    by (intro x; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_subst;
        apply tm_subst_ext; intro i; unfold up_tm, tm_shift; cbn [scons]; rewrite ?tm_ren_comp; reflexivity).
  rewrite !Hsh2; reflexivity.
Qed.

Lemma tm_ren_AlignedIter : forall comb xi M u v m,
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  tm_ren xi (TmAlignedIter comb M u v m) =
  TmAlignedIter comb (tm_ren xi M) (tm_ren xi u) (tm_ren xi v) (tm_ren xi m).
Proof.
  intros comb xi M u v m Hcomb; unfold TmAlignedIter, aligned_bound; cbn [tm_ren];
    rewrite (tm_ren_aligned_step comb xi M u v Hcomb), !tm_ren_nat_tally; reflexivity.
Qed.

Lemma tm_subst_AlignedIter : forall comb sig M u v m,
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  tm_subst sig (TmAlignedIter comb M u v m) =
  TmAlignedIter comb (tm_subst sig M) (tm_subst sig u) (tm_subst sig v) (tm_subst sig m).
Proof.
  intros comb sig M u v m Hcomb; unfold TmAlignedIter, aligned_bound; cbn [tm_subst];
    rewrite (tm_subst_aligned_step comb sig M u v Hcomb), !tm_subst_nat_tally; reflexivity.
Qed.

Lemma tm_ren_AlignedW2 : forall comb xi u v,
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  tm_ren xi (TmAlignedW2 comb u v) = TmAlignedW2 comb (tm_ren xi u) (tm_ren xi v).
Proof.
  intros comb xi u v Hcomb; unfold TmAlignedW2; cbv zeta; cbn [tm_ren];
    rewrite (tm_ren_AlignedIter comb _ _ _ _ _ Hcomb); cbn [tm_ren]; rewrite !tm_ren_ListLen; reflexivity.
Qed.

Lemma tm_subst_AlignedW2 : forall comb sig u v,
  has_type [TyW2; TyOptBit; TyOptBit] comb TyW2 ->
  tm_subst sig (TmAlignedW2 comb u v) = TmAlignedW2 comb (tm_subst sig u) (tm_subst sig v).
Proof.
  intros comb sig u v Hcomb; unfold TmAlignedW2; cbv zeta; cbn [tm_subst];
    rewrite (tm_subst_AlignedIter comb _ _ _ _ _ Hcomb); cbn [tm_subst]; rewrite !tm_subst_ListLen; reflexivity.
Qed.

Section AlignedW2Theory.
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

  Lemma aligned_iter_zero_nd : forall G Delta M u v,
    Forall (wf_fm G) Delta ->
    has_type G M TyN1 ->
    has_type G u TyW2 ->
    has_type G v TyW2 ->
    muIPV_nd G Delta
      (FmEq TyAlignSt (TmAlignedIter comb M u v TmZeroN1) (TmPair TmZeroN1 (TmNil TyTwo))).
  Proof.
    intros G Delta M u v HDel HM Hu Hv; pose proof (has_type_wf_ctx _ _ _ HM) as Hctx.
    set (v0 := TmInl TyOne TyN1 TmUnit).
    assert (Hv0 : has_type G v0 (unfold_mu FN1)) by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
    set (g := TmAlignedIter comb (tm_shift M) (tm_shift u) (tm_shift v) (TmVar 0)).
    assert (Hg : has_type (TyN1 :: G) g TyAlignSt)
      by (apply has_type_AlignedIter;
            [ exact Hcomb_ty
            | apply has_type_weaken; [reflexivity | exact HM]
            | apply has_type_weaken; [reflexivity | exact Hu]
            | apply has_type_weaken; [reflexivity | exact Hv]
            | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ]).
    assert (Hbr : has_type_branches G [TyN1] [TyAlignSt] [g]) by (apply TB_Cons; [exact Hg | apply TB_Nil]).
    assert (Hd5L : muIPV_nd G Delta
      (FmEq (TySum TyOne TyAlignSt) (TmMap FN1 v0 [g]) (TmInl TyOne TyAlignSt (TmMap TyOne TmUnit [g]))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1] [TyAlignSt] [g] TmUnit Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr (T_Unit G Hctx))]).
    assert (Hd5O : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [g]) TmUnit))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_One Intuitionistic G [TyN1] [TyAlignSt] [g] Hctx eq_refl eq_refl eq_refl Hbr)]).
    assert (Hf_inl : has_type (TyOne :: G) (TmInl TyOne TyAlignSt (TmVar 0)) (TySum TyOne TyAlignSt))
      by (apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_inl Hd5O) as Hci; unfold tm_subst0 in Hci; simpl in Hci.
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ (has_type_aligned_step G comb M u v Hcomb_ty HM Hu Hv)
                  (ipv_eq_trans _ _ _ _ _ _ Hd5L Hci)) as Hcs.
    assert (HbL : muIPV_nd G Delta
      (FmEq TyAlignSt (tm_subst0 (TmInl TyOne TyAlignSt TmUnit) (aligned_step comb M u v))
                      (TmPair TmZeroN1 (TmNil TyTwo)))).
    { unfold aligned_step, tm_subst0; cbv zeta; cbn [tm_subst];
        rewrite ?tm_subst_ZeroN1, ?tm_subst_Nil, ?tm_subst_Succ_local,
                (tm_subst_comb_ap3 comb _ _ _ _ Hcomb_ty), !tm_subst_HeadOptW2, !tm_subst_DropList,
                !tm_subst_sub_N1_tm, ?tm_subst_Succ_local;
        cbn [tm_subst up_tm scons].
      assert (Hsh : forall x, tm_subst (up_tm (scons (TmInl TyOne TyAlignSt TmUnit) TmVar)) (tm_shift (tm_shift x)) = tm_shift x)
        by (intro x; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
      rewrite !Hsh.
      assert (Hc1 : wf_ctx (TyAlignSt :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      assert (Hst : has_type (TyAlignSt :: G) (TmVar 0) TyAlignSt) by (apply T_Var; [exact Hc1 | reflexivity]).
      assert (Hk : has_type (TyAlignSt :: G) (TmFst (TmVar 0)) TyN1) by (apply T_Fst with (tau := TyW2); exact Hst).
      assert (Hr : has_type (TyAlignSt :: G) (TmSnd (TmVar 0)) TyW2) by (apply T_Snd with (sigma := TyN1); exact Hst).
      assert (Hj : has_type (TyAlignSt :: G) (sub_N1_tm (tm_shift M) (TmSucc (TmFst (TmVar 0)))) TyN1)
        by (apply has_type_sub_N1_tm; [apply has_type_weaken; [reflexivity | exact HM] | apply has_type_Succ; exact Hk]).
      pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyAlignSt TyAlignSt TmUnit
                    (TmPair TmZeroN1 (TmNil TyTwo))
                    (TmPair (TmSucc (TmFst (TmVar 0)))
                      (comb_ap3 comb
                        (TmHeadOptW2 (TmDropList TyTwo (tm_shift u) (sub_N1_tm (tm_shift M) (TmSucc (TmFst (TmVar 0))))))
                        (TmHeadOptW2 (TmDropList TyTwo (tm_shift v) (sub_N1_tm (tm_shift M) (TmSucc (TmFst (TmVar 0))))))
                        (TmSnd (TmVar 0))))
                    eq_refl (T_Unit G Hctx)
                    (T_Pair (TyOne :: G) TmZeroN1 (TmNil TyTwo) TyN1 TyW2
                       (has_type_ZeroN1 _ (wf_ctx_cons TyOne G eq_refl Hctx))
                       (has_type_Nil _ TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx)))
                    (T_Pair (TyAlignSt :: G) _ _ TyN1 TyW2 (has_type_Succ _ _ Hk)
                       (has_type_comb_ap3 _ comb _ _ _ Hcomb_ty
                          (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl (has_type_weaken G TyAlignSt u TyW2 eq_refl Hu) Hj))
                          (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl (has_type_weaken G TyAlignSt v TyW2 eq_refl Hv) Hj))
                          Hr))) as Hax.
      unfold tm_subst0 in Hax; cbn [tm_subst] in Hax; rewrite ?tm_subst_ZeroN1, ?tm_subst_Nil in Hax;
        apply ND_Ax; [exact HDel | exact Hax]. }
    assert (Hcand_eq : muIPV_nd G Delta
      (FmEq TyAlignSt (iter_step_cand FN1 TyAlignSt v0 (aligned_step comb M u v) (aligned_bound M))
                      (TmPair TmZeroN1 (TmNil TyTwo)))).
    { unfold iter_step_cand;
        rewrite (tm_ren_aligned_step comb S M u v Hcomb_ty);
        replace (tm_shift (aligned_bound M)) with (aligned_bound (tm_shift M))
          by (unfold aligned_bound, tm_shift; cbn [tm_ren]; rewrite !tm_ren_nat_tally; reflexivity);
        eapply ipv_eq_trans; [exact Hcs | exact HbL]. }
    (* Show ||(0, [])|| = 7 \sqsubseteq M * 15 + 7 \sqsubseteq ||aligned_bound M|| *)
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
    assert (Hz0 : has_type G TmZeroN1 TyN1) by (apply has_type_ZeroN1; exact Hctx).
    assert (Hn_p0 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair TmZeroN1 (TmNil TyTwo))) (nat_tally 7))).
    { assert (Hp : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair TmZeroN1 (TmNil TyTwo)))
                                               (TmSucc (TmAdd (TmNorm TmZeroN1) (TmNorm (TmNil TyTwo))))))
        by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyN1 TyW2 _ _ Hz0 Hnil)]).
      pose proof (norm_Nil_eq_3_nd G Delta TyTwo eq_refl Hctx HDel) as Hnn.
      assert (Hn0 : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmZeroN1) (nat_tally 3)))
        by (eapply ipv_eq_trans; [apply (norm_ZeroN1_eq_Nil_nd G Delta TyTwo eq_refl Hctx HDel) | exact Hnn]).
      pose proof (ipv_add_cong_nd G Delta _ _ _ _ Hn0 Hnn) as Hadd3.
      assert (H33 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (nat_tally 3) (nat_tally 3)) (nat_tally 6))).
      { assert (Ht3 : has_type G (nat_tally 3) TyN1) by (apply has_type_nat_tally; exact Hctx).
        assert (Hs1 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc (TmSucc (TmSucc TmZeroN1))) (nat_tally 3))
                                                  (TmSucc (TmAdd (TmSucc (TmSucc TmZeroN1)) (nat_tally 3)))))
          by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_Succ _ _ (has_type_Succ _ _ Hz0)) Ht3)]).
        assert (Hs2 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc (TmSucc TmZeroN1)) (nat_tally 3))
                                                  (TmSucc (TmAdd (TmSucc TmZeroN1) (nat_tally 3)))))
          by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_Succ _ _ Hz0) Ht3)]).
        assert (Hs3 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (nat_tally 3))
                                                  (TmSucc (TmAdd TmZeroN1 (nat_tally 3)))))
          by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ _ Hz0 Ht3)]).
        assert (Hs4 : muIPV_nd G Delta (FmEq TyN1 (TmAdd TmZeroN1 (nat_tally 3)) (nat_tally 3)))
          by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G _ Ht3)]).
        eapply ipv_eq_trans; [exact Hs1 | apply ipv_succ_cong_nd; eapply ipv_eq_trans; [exact Hs2 | apply ipv_succ_cong_nd; eapply ipv_eq_trans; [exact Hs3 | apply ipv_succ_cong_nd; exact Hs4]]]. }
      eapply ipv_eq_trans; [exact Hp | apply ipv_succ_cong_nd; eapply ipv_eq_trans; [exact Hadd3 | exact H33]]. }
    assert (HI1 : muIPV_nd G Delta
      (FmImp (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyAlignSt v0 (aligned_step comb M u v) (aligned_bound M)))
                              (TmNorm (aligned_bound M)))
             (FmEq TyAlignSt (TmAlignedIter comb M u v TmZeroN1)
                             (iter_step_cand FN1 TyAlignSt v0 (aligned_step comb M u v) (aligned_bound M)))))
      by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G FN1 TyAlignSt TyN1 v0 (aligned_step comb M u v) (aligned_bound M) eq_refl eq_refl Hv0 (has_type_aligned_step G comb M u v Hcomb_ty HM Hu Hv) (has_type_aligned_bound G M HM))]).
    assert (Hfn : has_type (TyAlignSt :: G) (TmNorm (TmVar 0)) TyN1)
      by (apply (T_Norm _ _ TyAlignSt), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfn Hcand_eq) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
    assert (H7_le_B : muIPV_nd G Delta (FmSub TyN1 TyN1 (nat_tally 7) (TmNorm (aligned_bound M)))).
    { eapply ipv_sub_trans;
        [ apply ipv_le_add_l_nd; [exact HDel | apply T_Mul; [exact HM | apply has_type_nat_tally; exact Hctx] | apply has_type_nat_tally; exact Hctx]
        | apply tally_le_own_norm_nd; [exact HDel | apply has_type_aligned_bound; exact HM] ]. }
    assert (Hcand_le : muIPV_nd G Delta
      (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyAlignSt v0 (aligned_step comb M u v) (aligned_bound M)))
                       (TmNorm (aligned_bound M))))
      by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hnc | exact Hn_p0] | exact H7_le_B]).
    exact (ipv_eq_trans _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ HI1 Hcand_le) Hcand_eq).
  Qed.

  Lemma add_iter_succ_l_nd : forall k G Delta a b,
    Forall (wf_fm G) Delta ->
    has_type G a TyN1 ->
    has_type G b TyN1 ->
    muIPV_nd G Delta
      (FmEq TyN1 (TmAdd (Nat.iter k TmSucc a) b) (Nat.iter k TmSucc (TmAdd a b))).
  Proof.
    induction k as [|k IH]; intros G Delta a b HDel Ha Hb.
    - apply ND_EqI; [exact HDel | apply T_Add; [exact Ha | exact Hb]].
    - simpl; eapply ipv_eq_trans;
        [ apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_iter_Succ k _ _ Ha) Hb)]
        | apply ipv_succ_cong_nd, IH; [exact HDel | exact Ha | exact Hb] ].
  Qed.

  Lemma aligned_iter_succ_cond_nd : forall G Delta M u v m,
    Forall (wf_fm G) Delta ->
    has_type G M TyN1 ->
    has_type G u TyW2 ->
    has_type G v TyW2 ->
    has_type G m TyN1 ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc m) M) ->
    muIPV_nd G Delta (FmEq TyN1 (TmFst (TmAlignedIter comb M u v m)) m) ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmAlignedIter comb M u v m)) (aligned_bound m)) ->
    muIPV_nd G Delta
      (FmEq TyAlignSt (TmAlignedIter comb M u v (TmSucc m))
        (TmPair (TmSucc m)
          (comb_ap3 comb
            (TmHeadOptW2 (TmDropList TyTwo u (sub_N1_tm M (TmSucc m))))
            (TmHeadOptW2 (TmDropList TyTwo v (sub_N1_tm M (TmSucc m))))
            (TmSnd (TmAlignedIter comb M u v m))))).
  Proof.
    intros G Delta M u v m HDel HM Hu Hv Hm Hsm_M Hfst_m Hnorm_m.
    pose proof (has_type_wf_ctx _ _ _ HM) as Hctx.
    set (v0 := TmInr TyOne TyN1 m).
    assert (Hv0 : has_type G v0 (unfold_mu FN1)) by (apply T_Inr; [reflexivity | exact Hm]).
    set (st := TmAlignedIter comb M u v m).
    assert (Hst : has_type G st TyAlignSt)
      by (apply has_type_AlignedIter; [exact Hcomb_ty | exact HM | exact Hu | exact Hv | exact Hm]).
    set (g := TmAlignedIter comb (tm_shift M) (tm_shift u) (tm_shift v) (TmVar 0)).
    assert (Hg : has_type (TyN1 :: G) g TyAlignSt)
      by (apply has_type_AlignedIter;
            [ exact Hcomb_ty
            | apply has_type_weaken; [reflexivity | exact HM]
            | apply has_type_weaken; [reflexivity | exact Hu]
            | apply has_type_weaken; [reflexivity | exact Hv]
            | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ]).
    assert (Hbr : has_type_branches G [TyN1] [TyAlignSt] [g]) by (apply TB_Cons; [exact Hg | apply TB_Nil]).
    assert (Hd5R : muIPV_nd G Delta
      (FmEq (TySum TyOne TyAlignSt) (TmMap FN1 v0 [g]) (TmInr TyOne TyAlignSt (TmMap (TyVar 0) m [g]))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumR Intuitionistic G TyOne (TyVar 0) [TyN1] [TyAlignSt] [g] m Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr Hm)]).
    assert (Hd5V : muIPV_nd G Delta (FmEq TyAlignSt (TmMap (TyVar 0) m [g]) st)).
    { pose proof (Ax_D5_Var Intuitionistic G [TyN1] [TyAlignSt] [g] 0 TyN1 TyAlignSt g m
                    Hctx eq_refl eq_refl eq_refl Hbr eq_refl eq_refl eq_refl Hm) as Hax.
      unfold g in Hax; unfold tm_subst0 in Hax;
        rewrite (tm_subst_AlignedIter comb _ _ _ _ _ Hcomb_ty), !tm_subst_scons_shift in Hax;
        cbn [tm_subst scons] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
    assert (Hf_inr : has_type (TyAlignSt :: G) (TmInr TyOne TyAlignSt (TmVar 0)) (TySum TyOne TyAlignSt))
      by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf_inr Hd5V) as Hci; unfold tm_subst0 in Hci; simpl in Hci.
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ (has_type_aligned_step G comb M u v Hcomb_ty HM Hu Hv)
                  (ipv_eq_trans _ _ _ _ _ _ Hd5R Hci)) as Hcs.
    set (j_st := sub_N1_tm M (TmSucc (TmFst st))).
    set (rhs0 := TmPair (TmSucc (TmFst st))
                   (comb_ap3 comb
                     (TmHeadOptW2 (TmDropList TyTwo u j_st))
                     (TmHeadOptW2 (TmDropList TyTwo v j_st))
                     (TmSnd st))).
    assert (HbR : muIPV_nd G Delta
      (FmEq TyAlignSt (tm_subst0 (TmInr TyOne TyAlignSt st) (aligned_step comb M u v)) rhs0)).
    { unfold aligned_step, tm_subst0; cbv zeta; cbn [tm_subst];
        rewrite ?tm_subst_ZeroN1, ?tm_subst_Nil, ?tm_subst_Succ_local,
                (tm_subst_comb_ap3 comb _ _ _ _ Hcomb_ty), !tm_subst_HeadOptW2, !tm_subst_DropList,
                !tm_subst_sub_N1_tm, ?tm_subst_Succ_local;
        cbn [tm_subst up_tm scons].
      assert (Hsh : forall x, tm_subst (up_tm (scons (TmInr TyOne TyAlignSt st) TmVar)) (tm_shift (tm_shift x)) = tm_shift x)
        by (intro x; unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro i; reflexivity).
      rewrite !Hsh.
      assert (Hc1 : wf_ctx (TyAlignSt :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      assert (Hst0 : has_type (TyAlignSt :: G) (TmVar 0) TyAlignSt) by (apply T_Var; [exact Hc1 | reflexivity]).
      assert (Hk0 : has_type (TyAlignSt :: G) (TmFst (TmVar 0)) TyN1) by (apply T_Fst with (tau := TyW2); exact Hst0).
      assert (Hr0 : has_type (TyAlignSt :: G) (TmSnd (TmVar 0)) TyW2) by (apply T_Snd with (sigma := TyN1); exact Hst0).
      assert (Hj0 : has_type (TyAlignSt :: G) (sub_N1_tm (tm_shift M) (TmSucc (TmFst (TmVar 0)))) TyN1)
        by (apply has_type_sub_N1_tm; [apply has_type_weaken; [reflexivity | exact HM] | apply has_type_Succ; exact Hk0]).
      pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyAlignSt TyAlignSt st
                    (TmPair TmZeroN1 (TmNil TyTwo))
                    (TmPair (TmSucc (TmFst (TmVar 0)))
                      (comb_ap3 comb
                        (TmHeadOptW2 (TmDropList TyTwo (tm_shift u) (sub_N1_tm (tm_shift M) (TmSucc (TmFst (TmVar 0))))))
                        (TmHeadOptW2 (TmDropList TyTwo (tm_shift v) (sub_N1_tm (tm_shift M) (TmSucc (TmFst (TmVar 0))))))
                        (TmSnd (TmVar 0))))
                    eq_refl Hst
                    (T_Pair (TyOne :: G) TmZeroN1 (TmNil TyTwo) TyN1 TyW2
                       (has_type_ZeroN1 _ (wf_ctx_cons TyOne G eq_refl Hctx))
                       (has_type_Nil _ TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx)))
                    (T_Pair (TyAlignSt :: G) _ _ TyN1 TyW2 (has_type_Succ _ _ Hk0)
                       (has_type_comb_ap3 _ comb _ _ _ Hcomb_ty
                          (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl (has_type_weaken G TyAlignSt u TyW2 eq_refl Hu) Hj0))
                          (has_type_HeadOptW2 _ _ (has_type_DropList _ TyTwo _ _ eq_refl (has_type_weaken G TyAlignSt v TyW2 eq_refl Hv) Hj0))
                          Hr0))) as Hax.
      unfold tm_subst0 in Hax; cbn [tm_subst] in Hax;
        rewrite ?tm_subst_Succ_local, (tm_subst_comb_ap3 comb _ _ _ _ Hcomb_ty),
                !tm_subst_HeadOptW2, !tm_subst_DropList, !tm_subst_sub_N1_tm,
                ?tm_subst_Succ_local, !tm_subst_scons_shift in Hax;
        cbn [tm_subst scons] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
    (* Substitute TmFst st = m inside rhs0 *)
    set (j_m := sub_N1_tm M (TmSucc m)).
    set (rhs := TmPair (TmSucc m)
                  (comb_ap3 comb
                    (TmHeadOptW2 (TmDropList TyTwo u j_m))
                    (TmHeadOptW2 (TmDropList TyTwo v j_m))
                    (TmSnd st))).
    assert (Hrhs0_eq : muIPV_nd G Delta (FmEq TyAlignSt rhs0 rhs)).
    { assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      assert (Hv0_1 : has_type (TyN1 :: G) (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
      assert (Hj1 : has_type (TyN1 :: G) (sub_N1_tm (tm_shift M) (TmSucc (TmVar 0))) TyN1)
        by (apply has_type_sub_N1_tm; [apply has_type_weaken; [reflexivity | exact HM] | apply has_type_Succ; exact Hv0_1]).
      assert (Hfr : has_type (TyN1 :: G)
                      (TmPair (TmSucc (TmVar 0))
                        (comb_ap3 comb
                          (TmHeadOptW2 (TmDropList TyTwo (tm_shift u) (sub_N1_tm (tm_shift M) (TmSucc (TmVar 0)))))
                          (TmHeadOptW2 (TmDropList TyTwo (tm_shift v) (sub_N1_tm (tm_shift M) (TmSucc (TmVar 0)))))
                          (tm_shift (TmSnd st)))) TyAlignSt)
        by (apply T_Pair; [apply has_type_Succ; exact Hv0_1 |];
            apply has_type_comb_ap3;
              [ exact Hcomb_ty
              | apply has_type_HeadOptW2, has_type_DropList; [reflexivity | apply has_type_weaken; [reflexivity | exact Hu] | exact Hj1]
              | apply has_type_HeadOptW2, has_type_DropList; [reflexivity | apply has_type_weaken; [reflexivity | exact Hv] | exact Hj1]
              | apply has_type_weaken; [reflexivity | apply T_Snd with (sigma := TyN1); exact Hst] ]).
      pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfr Hfst_m) as Hc;
        unfold tm_subst0 in Hc; cbn [tm_subst] in Hc;
        rewrite ?tm_subst_Succ_local, !(tm_subst_comb_ap3 comb _ _ _ _ Hcomb_ty),
                !tm_subst_HeadOptW2, !tm_subst_DropList, !tm_subst_sub_N1_tm,
                ?tm_subst_Succ_local, !tm_subst_scons_shift in Hc;
        cbn [tm_subst scons] in Hc; exact Hc. }
    assert (Hcand_eq : muIPV_nd G Delta
      (FmEq TyAlignSt (iter_step_cand FN1 TyAlignSt v0 (aligned_step comb M u v) (aligned_bound M)) rhs)).
    { unfold iter_step_cand;
        rewrite (tm_ren_aligned_step comb S M u v Hcomb_ty);
        replace (tm_shift (aligned_bound M)) with (aligned_bound (tm_shift M))
          by (unfold aligned_bound, tm_shift; cbn [tm_ren]; rewrite !tm_ren_nat_tally; reflexivity);
        eapply ipv_eq_trans; [exact Hcs | eapply ipv_eq_trans; [exact HbR | exact Hrhs0_eq]]. }
    (* Show ||rhs|| \sqsubseteq S^15 ||st|| \sqsubseteq aligned_bound (TmSucc m) \sqsubseteq aligned_bound M \sqsubseteq ||aligned_bound M|| *)
    assert (Hrhs_le_B : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm rhs) (TmNorm (aligned_bound M)))).
    { set (ou_m := TmHeadOptW2 (TmDropList TyTwo u j_m)).
      set (ov_m := TmHeadOptW2 (TmDropList TyTwo v j_m)).
      assert (Hjm : has_type G j_m TyN1) by (apply has_type_sub_N1_tm; [exact HM | apply has_type_Succ; exact Hm]).
      assert (Hou : has_type G ou_m TyOptBit) by (apply has_type_HeadOptW2, has_type_DropList; [reflexivity | exact Hu | exact Hjm]).
      assert (Hov : has_type G ov_m TyOptBit) by (apply has_type_HeadOptW2, has_type_DropList; [reflexivity | exact Hv | exact Hjm]).
      assert (Hr_st : has_type G (TmSnd st) TyW2) by (apply T_Snd with (sigma := TyN1); exact Hst).
      assert (Hk_st : has_type G (TmFst st) TyN1) by (apply T_Fst with (tau := TyW2); exact Hst).
      assert (Hcomb_t : has_type G (comb_ap3 comb ou_m ov_m (TmSnd st)) TyW2)
        by (apply has_type_comb_ap3; [exact Hcomb_ty | exact Hou | exact Hov | exact Hr_st]).
      (* ||rhs|| = S (||S m|| + ||comb||) *)
      assert (Hp_rhs : muIPV_nd G Delta (FmEq TyN1 (TmNorm rhs)
                                                   (TmSucc (TmAdd (TmNorm (TmSucc m)) (TmNorm (comb_ap3 comb ou_m ov_m (TmSnd st)))))))
        by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyN1 TyW2 _ _ (has_type_Succ _ _ Hm) Hcomb_t)]).
      (* ||S m|| = S^2 ||m|| = S^2 ||fst st|| \sqsubseteq S^3 ||fst st|| *)
      assert (Hnsm : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmSucc m)) (Nat.iter 2 TmSucc (TmNorm (TmFst st))))).
      { assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmSucc m)) (Nat.iter 2 TmSucc (TmNorm m))))
          by (apply norm_Succ_eq_nd; [exact HDel | exact Hm]).
        assert (HfnN : has_type (TyN1 :: G) (Nat.iter 2 TmSucc (TmNorm (TmVar 0))) TyN1)
          by (apply has_type_iter_Succ, (T_Norm _ _ TyN1), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
        pose proof (ipv_eq_cong G Delta _ _ _ _ _ HfnN (ipv_eq_sym _ _ _ _ _ Hfst_m)) as H2;
          unfold tm_subst0 in H2; simpl in H2.
        exact (ipv_eq_trans _ _ _ _ _ _ H1 H2). }
      pose proof (Hcomb_norm G Delta ou_m ov_m (TmSnd st) HDel Hou Hov Hr_st) as Hcn.
      (* S (S^3 ||fst st|| + S^12 ||snd st||) = S^15 (S (||fst st|| + ||snd st||)) = S^15 ||st|| *)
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
      (* S^15 (aligned_bound m) = aligned_bound (TmSucc m) *)
      assert (Hs15_B : muIPV_nd G Delta (FmEq TyN1 (Nat.iter 15 TmSucc (aligned_bound m)) (aligned_bound (TmSucc m)))).
      { unfold aligned_bound.
        assert (Ht15 : has_type G (nat_tally 15) TyN1) by (apply has_type_nat_tally; exact Hctx).
        assert (Ht7 : has_type G (nat_tally 7) TyN1) by (apply has_type_nat_tally; exact Hctx).
        assert (Hms : muIPV_nd G Delta (FmEq TyN1 (TmMul (TmSucc m) (nat_tally 15)) (TmAdd (nat_tally 15) (TmMul m (nat_tally 15)))))
          by (apply ND_Ax; [exact HDel | apply (Ax_N1_MulSucc Intuitionistic G m (nat_tally 15) Hm Ht15)]).
        (* (15 + m * 15) + 7 = S^15 (m * 15 + 7) *)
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
      (* aligned_bound (TmSucc m) \sqsubseteq aligned_bound M *)
      assert (HB_mono : muIPV_nd G Delta (FmSub TyN1 TyN1 (aligned_bound (TmSucc m)) (aligned_bound M))).
      { unfold aligned_bound.
        assert (Ht15 : has_type G (nat_tally 15) TyN1) by (apply has_type_nat_tally; exact Hctx).
        assert (Ht7 : has_type G (nat_tally 7) TyN1) by (apply has_type_nat_tally; exact Hctx).
        apply ipv_add_le_mono_nd; [| apply sub_refl_nd; [reflexivity | exact HDel | exact Ht7]].
        pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (nat_tally 15) (TmSucc m) M _ HDel
                      Ht15 (has_type_Succ _ _ Hm) HM mul_le_mono_r_prv) as Hmul;
          cbn [fm_subst tm_subst scons] in Hmul; repeat rewrite tm_subst_nat_tally in Hmul.
        exact (ND_ImpE _ _ _ _ _ _ Hmul Hsm_M). }
      eapply ipv_sub_trans; [exact Hrhs_le_s15 |].
      eapply ipv_sub_trans;
        [ do 15 apply ipv_succ_mono; exact Hnorm_m |].
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hs15_B |].
      eapply ipv_sub_trans; [exact HB_mono | apply tally_le_own_norm_nd; [exact HDel | apply has_type_aligned_bound; exact HM]]. }
    assert (HI1 : muIPV_nd G Delta
      (FmImp (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyAlignSt v0 (aligned_step comb M u v) (aligned_bound M)))
                              (TmNorm (aligned_bound M)))
             (FmEq TyAlignSt (TmAlignedIter comb M u v (TmSucc m))
                             (iter_step_cand FN1 TyAlignSt v0 (aligned_step comb M u v) (aligned_bound M)))))
      by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G FN1 TyAlignSt TyN1 v0 (aligned_step comb M u v) (aligned_bound M) eq_refl eq_refl Hv0 (has_type_aligned_step G comb M u v Hcomb_ty HM Hu Hv) (has_type_aligned_bound G M HM))]).
    assert (Hfn : has_type (TyAlignSt :: G) (TmNorm (TmVar 0)) TyN1)
      by (apply (T_Norm _ _ TyAlignSt), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hfn Hcand_eq) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
    assert (Hcand_le : muIPV_nd G Delta
      (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyAlignSt v0 (aligned_step comb M u v) (aligned_bound M)))
                       (TmNorm (aligned_bound M))))
      by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc | exact Hrhs_le_B]).
    exact (ipv_eq_trans _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ HI1 Hcand_le) Hcand_eq).
  Qed.
End AlignedW2Theory.

Local Opaque TmAlignedIter.
