(** * BHDyadicAddSub (Section 7.3):
      First-Order Aligned Dyadic Addition [\mathsf{TmDyadicAdd}] and
      Truncated Subtraction [\mathsf{TmDyadicSub}] in [\mu\mathsf{IPV}]. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Export BHAlignedW2.

Local Opaque TmApp TmBitPad TmDyadicSucc TmDyadicLe TmListLen sub_N1_tm TmIfB
             TmHeadOptW2 TmPredW2 TmDoubleW2 TmAlignedIter TmDropList TmAlignedW2.

(* ========================================================================= *)
(** ** Generic 4-Branch [\mathsf{TyOptBit} \times \mathsf{TyOptBit}] Combinator [\mathsf{mk\_opt2\_comb}] *)
(* ========================================================================= *)

Definition opt2_ren_nn (i : nat) : nat :=
  match i with 0 => 2 | S j => 3 + j end.

Definition opt2_ren_nc (i : nat) : nat :=
  match i with 0 => 0 | 1 => 2 | S (S j) => 3 + j end.

Definition opt2_ren_cn (i : nat) : nat :=
  match i with 0 => 1 | 1 => 2 | S (S j) => 3 + j end.

Definition opt2_ren_cc (i : nat) : nat :=
  match i with 0 => 0 | 1 => 1 | 2 => 2 | S (S (S j)) => 3 + j end.

Definition mk_opt2_comb (t_nn t_nc t_cn t_cc : tm) : tm :=
  TmCase (TmVar 2)
    (TmCase (TmVar 2)
      (tm_ren opt2_ren_nn t_nn)
      (tm_ren opt2_ren_nc t_nc))
    (TmCase (TmVar 2)
      (tm_ren opt2_ren_cn t_cn)
      (tm_ren opt2_ren_cc t_cc)).

Lemma has_type_mk_opt2_comb : forall t_nn t_nc t_cn t_cc,
  has_type [TyW2] t_nn TyW2 ->
  has_type [TyTwo; TyW2] t_nc TyW2 ->
  has_type [TyTwo; TyW2] t_cn TyW2 ->
  has_type [TyTwo; TyTwo; TyW2] t_cc TyW2 ->
  has_type [TyW2; TyOptBit; TyOptBit] (mk_opt2_comb t_nn t_nc t_cn t_cc) TyW2.
Proof.
  intros t_nn t_nc t_cn t_cc Hnn Hnc Hcn Hcc.
  unfold mk_opt2_comb.
  apply T_Case with (sigma := TyOne) (tau := TyTwo); [apply T_Var; reflexivity | |].
  - apply T_Case with (sigma := TyOne) (tau := TyTwo); [apply T_Var; reflexivity | |].
    + eapply has_type_ren; [exact Hnn | reflexivity | intros [|i] a Ha; simpl in Ha; [exact Ha | destruct i; discriminate]].
    + eapply has_type_ren; [exact Hnc | reflexivity | intros [|[|i]] a Ha; simpl in Ha; [exact Ha | exact Ha | destruct i; discriminate]].
  - apply T_Case with (sigma := TyOne) (tau := TyTwo); [apply T_Var; reflexivity | |].
    + eapply has_type_ren; [exact Hcn | reflexivity | intros [|[|i]] a Ha; simpl in Ha; [exact Ha | exact Ha | destruct i; discriminate]].
    + eapply has_type_ren; [exact Hcc | reflexivity | intros [|[|[|i]]] a Ha; simpl in Ha; [exact Ha | exact Ha | exact Ha | destruct i; discriminate]].
Qed.

Section MkOpt2CombEval.
  Variables t_nn t_nc t_cn t_cc : tm.
  Hypothesis Hnn : has_type [TyW2] t_nn TyW2.
  Hypothesis Hnc : has_type [TyTwo; TyW2] t_nc TyW2.
  Hypothesis Hcn : has_type [TyTwo; TyW2] t_cn TyW2.
  Hypothesis Hcc : has_type [TyTwo; TyTwo; TyW2] t_cc TyW2.

  Let comb0 := mk_opt2_comb t_nn t_nc t_cn t_cc.

  Lemma comb0_typed : has_type [TyW2; TyOptBit; TyOptBit] comb0 TyW2.
  Proof. exact (has_type_mk_opt2_comb t_nn t_nc t_cn t_cc Hnn Hnc Hcn Hcc). Qed.

  Lemma mk_opt2_comb_eval_inl_nd : forall G Delta ov r,
    Forall (wf_fm G) Delta ->
    has_type G ov TyOptBit ->
    has_type G r TyW2 ->
    muIPV_nd G Delta
      (FmEq TyW2 (comb_ap3 comb0 (TmInl TyOne TyTwo TmUnit) ov r)
                 (TmCase ov
                   (tm_subst (scons (tm_shift r) TmVar) t_nn)
                   (tm_subst (scons (TmVar 0) (scons (tm_shift r) TmVar)) t_nc))).
  Proof.
    intros G Delta ov r HDel Hov Hr; pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    unfold comb0, mk_opt2_comb, comb_ap3; cbn [tm_subst scons].
    assert (Hc1O : wf_ctx (TyOne :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hc1T : wf_ctx (TyTwo :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    set (sig0 := scons r (scons ov (scons (TmInl TyOne TyTwo TmUnit) TmVar))).
    assert (HbrL1 : has_type (TyOne :: G)
      (TmCase (tm_shift ov)
        (tm_subst (up_tm (up_tm sig0)) (tm_ren opt2_ren_nn t_nn))
        (tm_subst (up_tm (up_tm sig0)) (tm_ren opt2_ren_nc t_nc))) TyW2).
    { apply T_Case with (sigma := TyOne) (tau := TyTwo); [apply has_type_weaken; [reflexivity | exact Hov] | |].
      - rewrite tm_subst_ren; apply (has_type_subst [TyW2] (TyOne :: TyOne :: G) _ t_nn TyW2 Hnn);
          [apply wf_ctx_cons; [reflexivity | exact Hc1O] | intros [|i] a Ha; simpl in Ha; [inversion Ha; subst; simpl; do 2 (apply has_type_weaken; [reflexivity |]); exact Hr | destruct i; discriminate]].
      - rewrite tm_subst_ren; apply (has_type_subst [TyTwo; TyW2] (TyTwo :: TyOne :: G) _ t_nc TyW2 Hnc);
          [apply wf_ctx_cons; [reflexivity | exact Hc1O] | intros [|[|i]] a Ha; simpl in Ha; [inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1O] | reflexivity] | inversion Ha; subst; simpl; do 2 (apply has_type_weaken; [reflexivity |]); exact Hr | destruct i; discriminate]]. }
    assert (HbrR1 : has_type (TyTwo :: G)
      (TmCase (tm_shift ov)
        (tm_subst (up_tm (up_tm sig0)) (tm_ren opt2_ren_cn t_cn))
        (tm_subst (up_tm (up_tm sig0)) (tm_ren opt2_ren_cc t_cc))) TyW2).
    { apply T_Case with (sigma := TyOne) (tau := TyTwo); [apply has_type_weaken; [reflexivity | exact Hov] | |].
      - rewrite tm_subst_ren; apply (has_type_subst [TyTwo; TyW2] (TyOne :: TyTwo :: G) _ t_cn TyW2 Hcn);
          [apply wf_ctx_cons; [reflexivity | exact Hc1T] | intros [|[|i]] a Ha; simpl in Ha; [inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1T] | reflexivity] | inversion Ha; subst; simpl; do 2 (apply has_type_weaken; [reflexivity |]); exact Hr | destruct i; discriminate]].
      - rewrite tm_subst_ren; apply (has_type_subst [TyTwo; TyTwo; TyW2] (TyTwo :: TyTwo :: G) _ t_cc TyW2 Hcc);
          [apply wf_ctx_cons; [reflexivity | exact Hc1T] | intros [|[|[|i]]] a Ha; simpl in Ha; [inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1T] | reflexivity] | inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1T] | reflexivity] | inversion Ha; subst; simpl; do 2 (apply has_type_weaken; [reflexivity |]); exact Hr | destruct i; discriminate]]. }
    change (up_tm sig0 1) with (tm_shift ov).
    pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyTwo TyW2 TmUnit _ _ eq_refl (T_Unit G Hctx) HbrL1 HbrR1) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst] in Hax; rewrite tm_subst_scons_shift in Hax.
    replace (tm_subst (up_tm (scons TmUnit TmVar)) (tm_subst (up_tm (up_tm sig0)) (tm_ren opt2_ren_nn t_nn)))
      with (tm_subst (scons (tm_shift r) TmVar) t_nn) in Hax.
    2: { rewrite tm_subst_ren, tm_subst_comp; apply (has_type_subst_ext_on_ctx [TyW2] t_nn TyW2 Hnn);
         intros [|i] a Ha; [unfold opt2_ren_nn, opt2_ren_nc, opt2_ren_cn, opt2_ren_cc, sig0, up_tm, tm_shift; cbn [scons]; rewrite ?tm_ren_comp, ?tm_subst_ren, ?tm_ren_as_subst; apply tm_subst_ext; intro j; reflexivity | destruct i; discriminate]. }
    replace (tm_subst (up_tm (scons TmUnit TmVar)) (tm_subst (up_tm (up_tm sig0)) (tm_ren opt2_ren_nc t_nc)))
      with (tm_subst (scons (TmVar 0) (scons (tm_shift r) TmVar)) t_nc) in Hax.
    2: { rewrite tm_subst_ren, tm_subst_comp; apply (has_type_subst_ext_on_ctx [TyTwo; TyW2] t_nc TyW2 Hnc);
         intros [|[|i]] a Ha; [reflexivity | unfold opt2_ren_nn, opt2_ren_nc, opt2_ren_cn, opt2_ren_cc, sig0, up_tm, tm_shift; cbn [scons]; rewrite ?tm_ren_comp, ?tm_subst_ren, ?tm_ren_as_subst; apply tm_subst_ext; intro j; reflexivity | destruct i; discriminate]. }
    apply ND_Ax; [exact HDel | exact Hax].
  Qed.

  Lemma mk_opt2_comb_eval_inr_nd : forall G Delta b1 ov r,
    Forall (wf_fm G) Delta ->
    has_type G b1 TyTwo ->
    has_type G ov TyOptBit ->
    has_type G r TyW2 ->
    muIPV_nd G Delta
      (FmEq TyW2 (comb_ap3 comb0 (TmInr TyOne TyTwo b1) ov r)
                 (TmCase ov
                   (tm_subst (scons (tm_shift b1) (scons (tm_shift r) TmVar)) t_cn)
                   (tm_subst (scons (TmVar 0) (scons (tm_shift b1) (scons (tm_shift r) TmVar))) t_cc))).
  Proof.
    intros G Delta b1 ov r HDel Hb1 Hov Hr; pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    unfold comb0, mk_opt2_comb, comb_ap3; cbn [tm_subst scons].
    assert (Hc1O : wf_ctx (TyOne :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hc1T : wf_ctx (TyTwo :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    set (sig0 := scons r (scons ov (scons (TmInr TyOne TyTwo b1) TmVar))).
    assert (HbrL1 : has_type (TyOne :: G)
      (TmCase (tm_shift ov)
        (tm_subst (up_tm (up_tm sig0)) (tm_ren opt2_ren_nn t_nn))
        (tm_subst (up_tm (up_tm sig0)) (tm_ren opt2_ren_nc t_nc))) TyW2).
    { apply T_Case with (sigma := TyOne) (tau := TyTwo); [apply has_type_weaken; [reflexivity | exact Hov] | |].
      - rewrite tm_subst_ren; apply (has_type_subst [TyW2] (TyOne :: TyOne :: G) _ t_nn TyW2 Hnn);
          [apply wf_ctx_cons; [reflexivity | exact Hc1O] | intros [|i] a Ha; simpl in Ha; [inversion Ha; subst; simpl; do 2 (apply has_type_weaken; [reflexivity |]); exact Hr | destruct i; discriminate]].
      - rewrite tm_subst_ren; apply (has_type_subst [TyTwo; TyW2] (TyTwo :: TyOne :: G) _ t_nc TyW2 Hnc);
          [apply wf_ctx_cons; [reflexivity | exact Hc1O] | intros [|[|i]] a Ha; simpl in Ha; [inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1O] | reflexivity] | inversion Ha; subst; simpl; do 2 (apply has_type_weaken; [reflexivity |]); exact Hr | destruct i; discriminate]]. }
    assert (HbrR1 : has_type (TyTwo :: G)
      (TmCase (tm_shift ov)
        (tm_subst (up_tm (up_tm sig0)) (tm_ren opt2_ren_cn t_cn))
        (tm_subst (up_tm (up_tm sig0)) (tm_ren opt2_ren_cc t_cc))) TyW2).
    { apply T_Case with (sigma := TyOne) (tau := TyTwo); [apply has_type_weaken; [reflexivity | exact Hov] | |].
      - rewrite tm_subst_ren; apply (has_type_subst [TyTwo; TyW2] (TyOne :: TyTwo :: G) _ t_cn TyW2 Hcn);
          [apply wf_ctx_cons; [reflexivity | exact Hc1T] | intros [|[|i]] a Ha; simpl in Ha; [inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1T] | reflexivity] | inversion Ha; subst; simpl; do 2 (apply has_type_weaken; [reflexivity |]); exact Hr | destruct i; discriminate]].
      - rewrite tm_subst_ren; apply (has_type_subst [TyTwo; TyTwo; TyW2] (TyTwo :: TyTwo :: G) _ t_cc TyW2 Hcc);
          [apply wf_ctx_cons; [reflexivity | exact Hc1T] | intros [|[|[|i]]] a Ha; simpl in Ha; [inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1T] | reflexivity] | inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1T] | reflexivity] | inversion Ha; subst; simpl; do 2 (apply has_type_weaken; [reflexivity |]); exact Hr | destruct i; discriminate]]. }
    change (up_tm sig0 1) with (tm_shift ov).
    pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyTwo TyW2 b1 _ _ eq_refl Hb1 HbrL1 HbrR1) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst] in Hax; rewrite tm_subst_scons_shift in Hax.
    replace (tm_subst (up_tm (scons b1 TmVar)) (tm_subst (up_tm (up_tm sig0)) (tm_ren opt2_ren_cn t_cn)))
      with (tm_subst (scons (tm_shift b1) (scons (tm_shift r) TmVar)) t_cn) in Hax.
    2: { rewrite tm_subst_ren, tm_subst_comp; apply (has_type_subst_ext_on_ctx [TyTwo; TyW2] t_cn TyW2 Hcn);
         intros [|[|i]] a Ha;
           [ reflexivity
           | unfold opt2_ren_nn, opt2_ren_nc, opt2_ren_cn, opt2_ren_cc, sig0, up_tm, tm_shift; cbn [scons]; rewrite ?tm_ren_comp, ?tm_subst_ren, ?tm_ren_as_subst; apply tm_subst_ext; intro j; reflexivity
           | destruct i; discriminate ]. }
    replace (tm_subst (up_tm (scons b1 TmVar)) (tm_subst (up_tm (up_tm sig0)) (tm_ren opt2_ren_cc t_cc)))
      with (tm_subst (scons (TmVar 0) (scons (tm_shift b1) (scons (tm_shift r) TmVar))) t_cc) in Hax.
    2: { rewrite tm_subst_ren, tm_subst_comp; apply (has_type_subst_ext_on_ctx [TyTwo; TyTwo; TyW2] t_cc TyW2 Hcc);
         intros [|[|[|i]]] a Ha;
           [ reflexivity | reflexivity
           | unfold opt2_ren_nn, opt2_ren_nc, opt2_ren_cn, opt2_ren_cc, sig0, up_tm, tm_shift; cbn [scons]; rewrite ?tm_ren_comp, ?tm_subst_ren, ?tm_ren_as_subst; apply tm_subst_ext; intro j; reflexivity
           | destruct i; discriminate ]. }
    apply ND_Ax; [exact HDel | exact Hax].
  Qed.

  Lemma mk_opt2_comb_nn_nd : forall G Delta r,
    Forall (wf_fm G) Delta ->
    has_type G r TyW2 ->
    muIPV_nd G Delta
      (FmEq TyW2 (comb_ap3 comb0 (TmInl TyOne TyTwo TmUnit) (TmInl TyOne TyTwo TmUnit) r)
                 (tm_subst (scons r TmVar) t_nn)).
  Proof.
    intros G Delta r HDel Hr; pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    assert (Hnone : has_type G (TmInl TyOne TyTwo TmUnit) TyOptBit) by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
    pose proof (mk_opt2_comb_eval_inl_nd G Delta (TmInl TyOne TyTwo TmUnit) r HDel Hnone Hr) as H1.
    assert (Hu1 : has_type (TyOne :: G) (tm_subst (scons (tm_shift r) TmVar) t_nn) TyW2)
      by (apply (has_type_subst [TyW2] (TyOne :: G) _ t_nn TyW2 Hnn);
            [apply wf_ctx_cons; [reflexivity | exact Hctx] | intros [|i] a Ha; simpl in Ha; [inversion Ha; subst; apply has_type_weaken; [reflexivity | exact Hr] | destruct i; discriminate]]).
    assert (Hv1 : has_type (TyTwo :: G) (tm_subst (scons (TmVar 0) (scons (tm_shift r) TmVar)) t_nc) TyW2)
      by (apply (has_type_subst [TyTwo; TyW2] (TyTwo :: G) _ t_nc TyW2 Hnc);
            [apply wf_ctx_cons; [reflexivity | exact Hctx] | intros [|[|i]] a Ha; simpl in Ha; [inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | inversion Ha; subst; apply has_type_weaken; [reflexivity | exact Hr] | destruct i; discriminate]]).
    pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyTwo TyW2 TmUnit _ _ eq_refl (T_Unit G Hctx) Hu1 Hv1) as Hax.
    unfold tm_subst0 in Hax; rewrite tm_subst_comp in Hax.
    replace (tm_subst (fun i => tm_subst (scons TmUnit TmVar) (scons (tm_shift r) TmVar i)) t_nn)
      with (tm_subst (scons r TmVar) t_nn) in Hax
      by (apply (has_type_subst_ext_on_ctx [TyW2] t_nn TyW2 Hnn); intros [|i] a Ha; [simpl; symmetry; apply tm_subst_scons_shift | destruct i; discriminate]).
    exact (ipv_eq_trans _ _ _ _ _ _ H1 (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel Hax)).
  Qed.

  Lemma mk_opt2_comb_nc_nd : forall G Delta b2 r,
    Forall (wf_fm G) Delta ->
    has_type G b2 TyTwo ->
    has_type G r TyW2 ->
    muIPV_nd G Delta
      (FmEq TyW2 (comb_ap3 comb0 (TmInl TyOne TyTwo TmUnit) (TmInr TyOne TyTwo b2) r)
                 (tm_subst (scons b2 (scons r TmVar)) t_nc)).
  Proof.
    intros G Delta b2 r HDel Hb2 Hr; pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    assert (Hov : has_type G (TmInr TyOne TyTwo b2) TyOptBit) by (apply T_Inr; [reflexivity | exact Hb2]).
    pose proof (mk_opt2_comb_eval_inl_nd G Delta (TmInr TyOne TyTwo b2) r HDel Hov Hr) as H1.
    assert (Hu1 : has_type (TyOne :: G) (tm_subst (scons (tm_shift r) TmVar) t_nn) TyW2)
      by (apply (has_type_subst [TyW2] (TyOne :: G) _ t_nn TyW2 Hnn);
            [apply wf_ctx_cons; [reflexivity | exact Hctx] | intros [|i] a Ha; simpl in Ha; [inversion Ha; subst; apply has_type_weaken; [reflexivity | exact Hr] | destruct i; discriminate]]).
    assert (Hv1 : has_type (TyTwo :: G) (tm_subst (scons (TmVar 0) (scons (tm_shift r) TmVar)) t_nc) TyW2)
      by (apply (has_type_subst [TyTwo; TyW2] (TyTwo :: G) _ t_nc TyW2 Hnc);
            [apply wf_ctx_cons; [reflexivity | exact Hctx] | intros [|[|i]] a Ha; simpl in Ha; [inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | inversion Ha; subst; apply has_type_weaken; [reflexivity | exact Hr] | destruct i; discriminate]]).
    pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyTwo TyW2 b2 _ _ eq_refl Hb2 Hu1 Hv1) as Hax.
    unfold tm_subst0 in Hax; rewrite tm_subst_comp in Hax.
    replace (tm_subst (fun i => tm_subst (scons b2 TmVar) (scons (TmVar 0) (scons (tm_shift r) TmVar) i)) t_nc)
      with (tm_subst (scons b2 (scons r TmVar)) t_nc) in Hax
      by (apply (has_type_subst_ext_on_ctx [TyTwo; TyW2] t_nc TyW2 Hnc); intros [|[|i]] a Ha; [reflexivity | simpl; symmetry; apply tm_subst_scons_shift | destruct i; discriminate]).
    exact (ipv_eq_trans _ _ _ _ _ _ H1 (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel Hax)).
  Qed.

  Lemma mk_opt2_comb_cn_nd : forall G Delta b1 r,
    Forall (wf_fm G) Delta ->
    has_type G b1 TyTwo ->
    has_type G r TyW2 ->
    muIPV_nd G Delta
      (FmEq TyW2 (comb_ap3 comb0 (TmInr TyOne TyTwo b1) (TmInl TyOne TyTwo TmUnit) r)
                 (tm_subst (scons b1 (scons r TmVar)) t_cn)).
  Proof.
    intros G Delta b1 r HDel Hb1 Hr; pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    assert (Hnone : has_type G (TmInl TyOne TyTwo TmUnit) TyOptBit) by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
    pose proof (mk_opt2_comb_eval_inr_nd G Delta b1 (TmInl TyOne TyTwo TmUnit) r HDel Hb1 Hnone Hr) as H1.
    assert (Hu1 : has_type (TyOne :: G) (tm_subst (scons (tm_shift b1) (scons (tm_shift r) TmVar)) t_cn) TyW2)
      by (apply (has_type_subst [TyTwo; TyW2] (TyOne :: G) _ t_cn TyW2 Hcn);
            [apply wf_ctx_cons; [reflexivity | exact Hctx] | intros [|[|i]] a Ha; simpl in Ha; [inversion Ha; subst; apply has_type_weaken; [reflexivity | exact Hb1] | inversion Ha; subst; apply has_type_weaken; [reflexivity | exact Hr] | destruct i; discriminate]]).
    assert (Hv1 : has_type (TyTwo :: G) (tm_subst (scons (TmVar 0) (scons (tm_shift b1) (scons (tm_shift r) TmVar))) t_cc) TyW2)
      by (apply (has_type_subst [TyTwo; TyTwo; TyW2] (TyTwo :: G) _ t_cc TyW2 Hcc);
            [apply wf_ctx_cons; [reflexivity | exact Hctx] | intros [|[|[|i]]] a Ha; simpl in Ha; [inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | inversion Ha; subst; apply has_type_weaken; [reflexivity | exact Hb1] | inversion Ha; subst; apply has_type_weaken; [reflexivity | exact Hr] | destruct i; discriminate]]).
    pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyTwo TyW2 TmUnit _ _ eq_refl (T_Unit G Hctx) Hu1 Hv1) as Hax.
    unfold tm_subst0 in Hax; rewrite tm_subst_comp in Hax.
    replace (tm_subst (fun i => tm_subst (scons TmUnit TmVar) (scons (tm_shift b1) (scons (tm_shift r) TmVar) i)) t_cn)
      with (tm_subst (scons b1 (scons r TmVar)) t_cn) in Hax
      by (apply (has_type_subst_ext_on_ctx [TyTwo; TyW2] t_cn TyW2 Hcn); intros [|[|i]] a Ha; [simpl; symmetry; apply tm_subst_scons_shift | simpl; symmetry; apply tm_subst_scons_shift | destruct i; discriminate]).
    exact (ipv_eq_trans _ _ _ _ _ _ H1 (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel Hax)).
  Qed.

  Lemma mk_opt2_comb_cc_nd : forall G Delta b1 b2 r,
    Forall (wf_fm G) Delta ->
    has_type G b1 TyTwo ->
    has_type G b2 TyTwo ->
    has_type G r TyW2 ->
    muIPV_nd G Delta
      (FmEq TyW2 (comb_ap3 comb0 (TmInr TyOne TyTwo b1) (TmInr TyOne TyTwo b2) r)
                 (tm_subst (scons b2 (scons b1 (scons r TmVar))) t_cc)).
  Proof.
    intros G Delta b1 b2 r HDel Hb1 Hb2 Hr; pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    assert (Hov : has_type G (TmInr TyOne TyTwo b2) TyOptBit) by (apply T_Inr; [reflexivity | exact Hb2]).
    pose proof (mk_opt2_comb_eval_inr_nd G Delta b1 (TmInr TyOne TyTwo b2) r HDel Hb1 Hov Hr) as H1.
    assert (Hu1 : has_type (TyOne :: G) (tm_subst (scons (tm_shift b1) (scons (tm_shift r) TmVar)) t_cn) TyW2)
      by (apply (has_type_subst [TyTwo; TyW2] (TyOne :: G) _ t_cn TyW2 Hcn);
            [apply wf_ctx_cons; [reflexivity | exact Hctx] | intros [|[|i]] a Ha; simpl in Ha; [inversion Ha; subst; apply has_type_weaken; [reflexivity | exact Hb1] | inversion Ha; subst; apply has_type_weaken; [reflexivity | exact Hr] | destruct i; discriminate]]).
    assert (Hv1 : has_type (TyTwo :: G) (tm_subst (scons (TmVar 0) (scons (tm_shift b1) (scons (tm_shift r) TmVar))) t_cc) TyW2)
      by (apply (has_type_subst [TyTwo; TyTwo; TyW2] (TyTwo :: G) _ t_cc TyW2 Hcc);
            [apply wf_ctx_cons; [reflexivity | exact Hctx] | intros [|[|[|i]]] a Ha; simpl in Ha; [inversion Ha; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | inversion Ha; subst; apply has_type_weaken; [reflexivity | exact Hb1] | inversion Ha; subst; apply has_type_weaken; [reflexivity | exact Hr] | destruct i; discriminate]]).
    pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyTwo TyW2 b2 _ _ eq_refl Hb2 Hu1 Hv1) as Hax.
    unfold tm_subst0 in Hax; rewrite tm_subst_comp in Hax.
    replace (tm_subst (fun i => tm_subst (scons b2 TmVar) (scons (TmVar 0) (scons (tm_shift b1) (scons (tm_shift r) TmVar)) i)) t_cc)
      with (tm_subst (scons b2 (scons b1 (scons r TmVar))) t_cc) in Hax
      by (apply (has_type_subst_ext_on_ctx [TyTwo; TyTwo; TyW2] t_cc TyW2 Hcc);
          intros [|[|[|i]]] a Ha; [reflexivity | simpl; symmetry; apply tm_subst_scons_shift | simpl; symmetry; apply tm_subst_scons_shift | destruct i; discriminate]).
    exact (ipv_eq_trans _ _ _ _ _ _ H1 (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel Hax)).
  Qed.

  Lemma mk_opt2_comb_norm_nd :
    (forall G Delta r, Forall (wf_fm G) Delta -> has_type G r TyW2 ->
       muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (tm_subst (scons r TmVar) t_nn)) (Nat.iter 12 TmSucc (TmNorm r)))) ->
    (forall G Delta b2 r, Forall (wf_fm G) Delta -> has_type G b2 TyTwo -> has_type G r TyW2 ->
       muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (tm_subst (scons b2 (scons r TmVar)) t_nc)) (Nat.iter 12 TmSucc (TmNorm r)))) ->
    (forall G Delta b1 r, Forall (wf_fm G) Delta -> has_type G b1 TyTwo -> has_type G r TyW2 ->
       muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (tm_subst (scons b1 (scons r TmVar)) t_cn)) (Nat.iter 12 TmSucc (TmNorm r)))) ->
    (forall G Delta b1 b2 r, Forall (wf_fm G) Delta -> has_type G b1 TyTwo -> has_type G b2 TyTwo -> has_type G r TyW2 ->
       muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (tm_subst (scons b2 (scons b1 (scons r TmVar))) t_cc)) (Nat.iter 12 TmSucc (TmNorm r)))) ->
    forall G Delta ou ov r,
      Forall (wf_fm G) Delta ->
      has_type G ou TyOptBit ->
      has_type G ov TyOptBit ->
      has_type G r TyW2 ->
      muIPV_nd G Delta
        (FmSub TyN1 TyN1 (TmNorm (comb_ap3 comb0 ou ov r)) (Nat.iter 12 TmSucc (TmNorm r))).
  Proof.
    intros Hn_nn Hn_nc Hn_cn Hn_cc G Delta ou ov r HDel Hou Hov Hr.
    pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    assert (Hnone : has_type G (TmInl TyOne TyTwo TmUnit) TyOptBit) by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
    assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
    assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
    assert (HsomeF : has_type G (TmInr TyOne TyTwo TmFalse) TyOptBit) by (apply T_Inr; [reflexivity | exact Hff]).
    assert (HsomeT : has_type G (TmInr TyOne TyTwo TmTrue) TyOptBit) by (apply T_Inr; [reflexivity | exact Htt]).
    assert (Hfn : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
      by (apply (T_Norm _ _ TyW2), T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    (* Helper to discharge any concrete (ou0, ov0) pair *)
    assert (Hconcrete : forall D' ou0 ov0 (HD' : Forall (wf_fm G) D')
                          (Hou0 : has_type G ou0 TyOptBit) (Hov0 : has_type G ov0 TyOptBit),
      muIPV_nd G D' (FmEq TyOptBit ou ou0) ->
      muIPV_nd G D' (FmEq TyOptBit ov ov0) ->
      muIPV_nd G D' (FmSub TyN1 TyN1 (TmNorm (comb_ap3 comb0 ou0 ov0 r)) (Nat.iter 12 TmSucc (TmNorm r))) ->
      muIPV_nd G D' (FmSub TyN1 TyN1 (TmNorm (comb_ap3 comb0 ou ov r)) (Nat.iter 12 TmSucc (TmNorm r)))).
    { intros D' ou0 ov0 HD' Hou0 Hov0 Heu Hev Hsub0.
      pose proof (comb_ap3_cong_nd G D' comb0 ou ou0 ov ov0 r r HD' comb0_typed
                    Hou Hou0 Hov Hov0 Hr Hr Heu Hev (ND_EqI _ _ G D' TyW2 r HD' Hr)) as Hc.
      pose proof (ipv_eq_cong G D' _ _ _ _ _ Hfn Hc) as Hnorm_c; unfold tm_subst0 in Hnorm_c; simpl in Hnorm_c.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnorm_c | exact Hsub0]. }
    assert (Hsplit_ov : forall D' ou0 (HD' : Forall (wf_fm G) D') (Hou0 : has_type G ou0 TyOptBit),
      muIPV_nd G D' (FmEq TyOptBit ou ou0) ->
      (forall D'' (HD'' : Forall (wf_fm G) D''),
         muIPV_nd G D'' (FmSub TyN1 TyN1 (TmNorm (comb_ap3 comb0 ou0 (TmInl TyOne TyTwo TmUnit) r)) (Nat.iter 12 TmSucc (TmNorm r)))) ->
      (forall D'' b2 (HD'' : Forall (wf_fm G) D'') (Hb2 : has_type G b2 TyTwo),
         muIPV_nd G D'' (FmSub TyN1 TyN1 (TmNorm (comb_ap3 comb0 ou0 (TmInr TyOne TyTwo b2) r)) (Nat.iter 12 TmSucc (TmNorm r)))) ->
      muIPV_nd G D' (FmSub TyN1 TyN1 (TmNorm (comb_ap3 comb0 ou ov r)) (Nat.iter 12 TmSucc (TmNorm r)))).
    { intros D' ou0 HD' Hou0 Heu HcaseN HcaseS.
      assert (Hwue : wf_fm G (FmEq TyOptBit ou ou0)) by (apply WF_Eq; [exact Hou | exact Hou0]).
      eapply ND_OrE; [apply opt_bit_exhaust_nd; [exact HD' | exact Hov] | |].
      - set (D1 := FmEq TyOptBit ov (TmInl TyOne TyTwo TmUnit) :: D').
        assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hov | exact Hnone] | exact HD']).
        apply (Hconcrete D1 ou0 _ HD1 Hou0 Hnone
                 (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq _ _ _ _ Hov Hnone) Heu)
                 (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))
                 (HcaseN D1 HD1)).
      - set (OrR := FmOr (FmEq TyOptBit ov (TmInr TyOne TyTwo TmFalse)) (FmEq TyOptBit ov (TmInr TyOne TyTwo TmTrue))).
        assert (HwOrR : wf_fm G OrR) by (apply WF_Or; [apply WF_Eq; [exact Hov | exact HsomeF] | apply WF_Eq; [exact Hov | exact HsomeT]]).
        set (D1 := OrR :: D'); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwOrR | exact HD']).
        eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
        + set (D2 := FmEq TyOptBit ov (TmInr TyOne TyTwo TmFalse) :: D1).
          assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hov | exact HsomeF] | exact HD1]).
          apply (Hconcrete D2 ou0 _ HD2 Hou0 HsomeF
                   (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq _ _ _ _ Hov HsomeF)
                     (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwOrR Heu))
                   (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))
                   (HcaseS D2 TmFalse HD2 Hff)).
        + set (D2 := FmEq TyOptBit ov (TmInr TyOne TyTwo TmTrue) :: D1).
          assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hov | exact HsomeT] | exact HD1]).
          apply (Hconcrete D2 ou0 _ HD2 Hou0 HsomeT
                   (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq _ _ _ _ Hov HsomeT)
                     (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwOrR Heu))
                   (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))
                   (HcaseS D2 TmTrue HD2 Htt)). }
    eapply ND_OrE; [apply opt_bit_exhaust_nd; [exact HDel | exact Hou] | |].
    - set (D1 := FmEq TyOptBit ou (TmInl TyOne TyTwo TmUnit) :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hou | exact Hnone] | exact HDel]).
      apply (Hsplit_ov D1 _ HD1 Hnone (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))).
      + intros D'' HD''.
        pose proof (ipv_eq_cong G D'' _ _ _ _ _ Hfn (mk_opt2_comb_nn_nd G D'' r HD'' Hr)) as Hn; unfold tm_subst0 in Hn; simpl in Hn.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn | exact (Hn_nn G D'' r HD'' Hr)].
      + intros D'' b2 HD'' Hb2.
        pose proof (ipv_eq_cong G D'' _ _ _ _ _ Hfn (mk_opt2_comb_nc_nd G D'' b2 r HD'' Hb2 Hr)) as Hn; unfold tm_subst0 in Hn; simpl in Hn.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn | exact (Hn_nc G D'' b2 r HD'' Hb2 Hr)].
    - set (OrU := FmOr (FmEq TyOptBit ou (TmInr TyOne TyTwo TmFalse)) (FmEq TyOptBit ou (TmInr TyOne TyTwo TmTrue))).
      assert (HwOrU : wf_fm G OrU) by (apply WF_Or; [apply WF_Eq; [exact Hou | exact HsomeF] | apply WF_Eq; [exact Hou | exact HsomeT]]).
      set (D1 := OrU :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwOrU | exact HDel]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
      + set (D2 := FmEq TyOptBit ou (TmInr TyOne TyTwo TmFalse) :: D1).
        assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hou | exact HsomeF] | exact HD1]).
        apply (Hsplit_ov D2 _ HD2 HsomeF (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))).
        * intros D'' HD''.
          pose proof (ipv_eq_cong G D'' _ _ _ _ _ Hfn (mk_opt2_comb_cn_nd G D'' TmFalse r HD'' Hff Hr)) as Hn; unfold tm_subst0 in Hn; simpl in Hn.
          eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn | exact (Hn_cn G D'' TmFalse r HD'' Hff Hr)].
        * intros D'' b2 HD'' Hb2.
          pose proof (ipv_eq_cong G D'' _ _ _ _ _ Hfn (mk_opt2_comb_cc_nd G D'' TmFalse b2 r HD'' Hff Hb2 Hr)) as Hn; unfold tm_subst0 in Hn; simpl in Hn.
          eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn | exact (Hn_cc G D'' TmFalse b2 r HD'' Hff Hb2 Hr)].
      + set (D2 := FmEq TyOptBit ou (TmInr TyOne TyTwo TmTrue) :: D1).
        assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hou | exact HsomeT] | exact HD1]).
        apply (Hsplit_ov D2 _ HD2 HsomeT (ND_Hyp _ _ G D2 _ Hctx HD2 (or_introl eq_refl))).
        * intros D'' HD''.
          pose proof (ipv_eq_cong G D'' _ _ _ _ _ Hfn (mk_opt2_comb_cn_nd G D'' TmTrue r HD'' Htt Hr)) as Hn; unfold tm_subst0 in Hn; simpl in Hn.
          eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn | exact (Hn_cn G D'' TmTrue r HD'' Htt Hr)].
        * intros D'' b2 HD'' Hb2.
          pose proof (ipv_eq_cong G D'' _ _ _ _ _ Hfn (mk_opt2_comb_cc_nd G D'' TmTrue b2 r HD'' Htt Hb2 Hr)) as Hn; unfold tm_subst0 in Hn; simpl in Hn.
          eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn | exact (Hn_cc G D'' TmTrue b2 r HD'' Htt Hb2 Hr)].
  Qed.
End MkOpt2CombEval.

Lemma iter_succ_le_step_nd : forall k1 k2 G Delta t,
  k1 <= k2 ->
  Forall (wf_fm G) Delta ->
  has_type G t TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (Nat.iter k1 TmSucc t) (Nat.iter k2 TmSucc t)).
Proof.
  intros k1 k2 G Delta t Hle HDel Ht.
  replace k2 with ((k2 - k1) + k1) by lia.
  induction (k2 - k1) as [|d IH].
  - simpl; apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_iter_Succ; exact Ht].
  - change (Nat.iter (S d + k1) TmSucc t) with (TmSucc (Nat.iter (d + k1) TmSucc t)).
    eapply ipv_sub_trans; [exact IH | apply n_sub_succ_n_nd; [exact HDel | apply has_type_iter_Succ; exact Ht]].
Qed.

Lemma ifB_norm_le_nd : forall G Delta sigma c t1 t0 B,
  Forall (wf_fm G) Delta ->
  has_type G c TyTwo ->
  has_type G t1 sigma ->
  has_type G t0 sigma ->
  has_type G B TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t1) B) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t0) B) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmIfB c t1 t0)) B).
Proof.
  intros G Delta sigma c t1 t0 B HDel Hc H1 H0 HB Hle1 Hle0.
  pose proof (has_type_wf_ctx _ _ _ Hc) as Hctx.
  assert (Hfn : has_type (sigma :: G) (TmNorm (TmVar 0)) TyN1)
    by (apply (T_Norm _ _ sigma), T_Var; [apply wf_ctx_cons; [exact (has_type_closed _ _ _ H1) | exact Hctx] | reflexivity]).
  eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact Hc] | |].
  - set (D1 := FmEq TyTwo c TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hc | apply has_type_False; exact Hctx] | exact HDel]).
    assert (Hwcf : wf_fm G (FmEq TyTwo c TmFalse)) by (apply WF_Eq; [exact Hc | apply has_type_False; exact Hctx]).
    pose proof (ipv_ifB_cong_nd G D1 sigma c TmFalse t1 t1 t0 t0
                  Hc (has_type_False G Hctx) H1 H1 H0 H0
                  (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))
                  (ND_EqI _ _ G D1 sigma t1 HD1 H1) (ND_EqI _ _ G D1 sigma t0 HD1 H0)) as Hic.
    pose proof (ipv_eq_trans _ _ _ _ _ _ Hic (ifB_false_nd G D1 sigma t1 t0 HD1 H1 H0)) as Heq.
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfn Heq) as Hne; unfold tm_subst0 in Hne; simpl in Hne.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hne | exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwcf Hle0)].
  - set (D1 := FmEq TyTwo c TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hc | apply has_type_True; exact Hctx] | exact HDel]).
    assert (Hwct : wf_fm G (FmEq TyTwo c TmTrue)) by (apply WF_Eq; [exact Hc | apply has_type_True; exact Hctx]).
    pose proof (ipv_ifB_cong_nd G D1 sigma c TmTrue t1 t1 t0 t0
                  Hc (has_type_True G Hctx) H1 H1 H0 H0
                  (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))
                  (ND_EqI _ _ G D1 sigma t1 HD1 H1) (ND_EqI _ _ G D1 sigma t0 HD1 H0)) as Hic.
    pose proof (ipv_eq_trans _ _ _ _ _ _ Hic (ifB_true_nd G D1 sigma t1 t0 HD1 H1 H0)) as Heq.
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfn Heq) as Hne; unfold tm_subst0 in Hne; simpl in Hne.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hne | exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwct Hle1)].
Qed.

(* ========================================================================= *)
(** ** Part 4: Aligned Dyadic Addition [\mathsf{TmDyadicAdd}] & Algebraic Laws *)
(* ========================================================================= *)

Definition dadd_cc : tm :=
  (* [TyTwo; TyTwo; TyW2]: b2 = 0, b1 = 1, r = 2 *)
  TmIfB (TmVar 1)
    (TmIfB (TmVar 0)
      (TmCons TyTwo TmTrue (TmDyadicSucc (TmVar 2)))
      (TmCons TyTwo TmFalse (TmDyadicSucc (TmVar 2))))
    (TmIfB (TmVar 0)
      (TmCons TyTwo TmFalse (TmDyadicSucc (TmVar 2)))
      (TmCons TyTwo TmTrue (TmVar 2))).

Definition dadd_comb : tm :=
  mk_opt2_comb
    (TmVar 0)
    (TmCons TyTwo (TmVar 0) (TmVar 1))
    (TmCons TyTwo (TmVar 0) (TmVar 1))
    dadd_cc.

Definition TmDyadicAdd (u v : tm) : tm :=
  TmAlignedW2 dadd_comb u v.

Lemma has_type_dadd_comb : has_type [TyW2; TyOptBit; TyOptBit] dadd_comb TyW2.
Proof.
  apply has_type_mk_opt2_comb.
  - apply T_Var; reflexivity.
  - apply has_type_Cons; apply T_Var; reflexivity.
  - apply has_type_Cons; apply T_Var; reflexivity.
  - unfold dadd_cc; apply has_type_IfB; [apply T_Var; reflexivity | |];
      (apply has_type_IfB; [apply T_Var; reflexivity | |]);
      apply has_type_Cons; try (apply has_type_True; reflexivity); try (apply has_type_False; reflexivity);
      try (apply has_type_DyadicSucc); apply T_Var; reflexivity.
Qed.

Lemma has_type_DyadicAdd : forall G u v,
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  has_type G (TmDyadicAdd u v) TyW2.
Proof.
  intros G u v Hu Hv; apply has_type_AlignedW2; [exact has_type_dadd_comb | exact Hu | exact Hv].
Qed.

Lemma tm_ren_DyadicAdd : forall xi u v,
  tm_ren xi (TmDyadicAdd u v) = TmDyadicAdd (tm_ren xi u) (tm_ren xi v).
Proof. intros xi u v; apply (tm_ren_AlignedW2 dadd_comb xi u v has_type_dadd_comb). Qed.

Lemma tm_subst_DyadicAdd : forall sig u v,
  tm_subst sig (TmDyadicAdd u v) = TmDyadicAdd (tm_subst sig u) (tm_subst sig v).
Proof. intros sig u v; apply (tm_subst_AlignedW2 dadd_comb sig u v has_type_dadd_comb). Qed.

Lemma ipv_dadd_cong_nd : forall G Delta u1 u2 v1 v2,
  Forall (wf_fm G) Delta ->
  has_type G u1 TyW2 -> has_type G u2 TyW2 ->
  has_type G v1 TyW2 -> has_type G v2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 u1 u2) ->
  muIPV_nd G Delta (FmEq TyW2 v1 v2) ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd u1 v1) (TmDyadicAdd u2 v2)).
Proof.
  intros G Delta u1 u2 v1 v2 HDel Hu1 Hu2 Hv1 Hv2 Heu Hev.
  pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hf1 : has_type (TyW2 :: G) (TmDyadicAdd (TmVar 0) (tm_shift v1)) TyW2)
    by (apply has_type_DyadicAdd; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; [reflexivity | exact Hv1]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 Heu) as Hc1';
    unfold tm_subst0 in Hc1'; rewrite !tm_subst_DyadicAdd, !tm_subst_scons_shift in Hc1'; cbn [tm_subst scons] in Hc1'.
  assert (Hf2 : has_type (TyW2 :: G) (TmDyadicAdd (tm_shift u2) (TmVar 0)) TyW2)
    by (apply has_type_DyadicAdd; [apply has_type_weaken; [reflexivity | exact Hu2] | apply T_Var; [exact Hc1 | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Hev) as Hc2';
    unfold tm_subst0 in Hc2'; rewrite !tm_subst_DyadicAdd, !tm_subst_scons_shift in Hc2'; cbn [tm_subst scons] in Hc2'.
  exact (ipv_eq_trans _ _ _ _ _ _ Hc1' Hc2').
Qed.

Lemma dadd_comb_empty_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta
    (FmEq TyW2 (comb_ap3 dadd_comb (TmInl TyOne TyTwo TmUnit) (TmInl TyOne TyTwo TmUnit) (TmNil TyTwo))
               (TmNil TyTwo)).
Proof.
  intros G Delta Hctx HDel.
  pose proof (mk_opt2_comb_nn_nd (TmVar 0) (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 1)) dadd_cc
                (T_Var [TyW2] 0 TyW2 eq_refl eq_refl)
                (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
                (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
                (let Hcc_t : has_type [TyTwo; TyTwo; TyW2] dadd_cc TyW2 :=
                   ltac:(unfold dadd_cc; apply has_type_IfB; [apply T_Var; reflexivity | |];
                           (apply has_type_IfB; [apply T_Var; reflexivity | |]);
                           apply has_type_Cons; try (apply has_type_True; reflexivity); try (apply has_type_False; reflexivity);
                           try (apply has_type_DyadicSucc); apply T_Var; reflexivity) in Hcc_t)
                G Delta (TmNil TyTwo) HDel (has_type_Nil G TyTwo eq_refl Hctx)) as H.
  cbn [tm_subst scons] in H; exact H.
Qed.

Lemma has_type_dadd_cc : has_type [TyTwo; TyTwo; TyW2] dadd_cc TyW2.
Proof.
  unfold dadd_cc; apply has_type_IfB; [apply T_Var; reflexivity | |];
    (apply has_type_IfB; [apply T_Var; reflexivity | |]);
    apply has_type_Cons; try (apply has_type_True; reflexivity); try (apply has_type_False; reflexivity);
    try (apply has_type_DyadicSucc); apply T_Var; reflexivity.
Qed.

Lemma dadd_comb_norm_nd : forall G Delta ou ov r,
  Forall (wf_fm G) Delta ->
  has_type G ou TyOptBit ->
  has_type G ov TyOptBit ->
  has_type G r TyW2 ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (comb_ap3 dadd_comb ou ov r)) (Nat.iter 12 TmSucc (TmNorm r))).
Proof.
  apply (mk_opt2_comb_norm_nd
           (TmVar 0) (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 1)) dadd_cc
           (T_Var [TyW2] 0 TyW2 eq_refl eq_refl)
           (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
           (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
           has_type_dadd_cc).
  - intros G Delta r HDel Hr; cbn [tm_subst scons]; apply (iter_succ_le_step_nd 0 12); [lia | exact HDel | apply (T_Norm _ _ TyW2); exact Hr].
  - intros G Delta b2 r HDel Hb2 Hr; rewrite !tm_subst_Cons; cbn [tm_subst scons].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_cons_any_bit_eq_nd; [exact HDel | exact Hb2 | exact Hr] |].
    apply (iter_succ_le_step_nd 5 12); [lia | exact HDel | apply (T_Norm _ _ TyW2); exact Hr].
  - intros G Delta b1 r HDel Hb1 Hr; rewrite !tm_subst_Cons; cbn [tm_subst scons].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_cons_any_bit_eq_nd; [exact HDel | exact Hb1 | exact Hr] |].
    apply (iter_succ_le_step_nd 5 12); [lia | exact HDel | apply (T_Norm _ _ TyW2); exact Hr].
  - intros G Delta b1 b2 r HDel Hb1 Hb2 Hr; pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    unfold dadd_cc; rewrite !tm_subst_IfB, !tm_subst_Cons, ?tm_subst_True, ?tm_subst_False, !tm_subst_DyadicSucc; cbn [tm_subst scons].
    assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
    assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
    assert (Hsr : has_type G (TmDyadicSucc r) TyW2) by (apply has_type_DyadicSucc; exact Hr).
    assert (HB : has_type G (Nat.iter 12 TmSucc (TmNorm r)) TyN1) by (apply has_type_iter_Succ, (T_Norm _ _ TyW2); exact Hr).
    assert (Hcons_sr : forall bit (Hbit : has_type G bit TyTwo),
      muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo bit (TmDyadicSucc r))) (Nat.iter 12 TmSucc (TmNorm r)))).
    { intros bit Hbit.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_cons_any_bit_eq_nd; [exact HDel | exact Hbit | exact Hsr] |].
      eapply ipv_sub_trans; [do 5 apply ipv_succ_mono; apply dyadic_succ_norm_le_nd; [exact HDel | exact Hr] |].
      assert (H5eq : muIPV_nd G Delta (FmEq TyN1 (TmAdd (nat_tally 5) (TmNorm r)) (Nat.iter 5 TmSucc (TmNorm r)))).
      { eapply ipv_eq_trans;
          [ apply (add_iter_succ_l_nd 5 G Delta TmZeroN1 (TmNorm r) HDel (has_type_ZeroN1 G Hctx) (T_Norm _ _ TyW2 Hr))
          | do 5 apply ipv_succ_cong_nd; apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G _ (T_Norm _ _ TyW2 Hr))] ]. }
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; do 5 apply ipv_succ_cong_nd; exact H5eq |].
      apply (iter_succ_le_step_nd 10 12); [lia | exact HDel | apply (T_Norm _ _ TyW2); exact Hr]. }
    assert (Hcons_r : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmTrue r)) (Nat.iter 12 TmSucc (TmNorm r)))).
    { eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_cons_any_bit_eq_nd; [exact HDel | exact Htt | exact Hr] |].
      apply (iter_succ_le_step_nd 5 12); [lia | exact HDel | apply (T_Norm _ _ TyW2); exact Hr]. }
    eapply ifB_norm_le_nd;
      [ exact HDel | exact Hb1
      | apply has_type_IfB; [exact Hb2 | apply has_type_Cons; [exact Htt | exact Hsr] | apply has_type_Cons; [exact Hff | exact Hsr]]
      | apply has_type_IfB; [exact Hb2 | apply has_type_Cons; [exact Hff | exact Hsr] | apply has_type_Cons; [exact Htt | exact Hr]]
      | exact HB
      | eapply ifB_norm_le_nd; [exact HDel | exact Hb2 | apply has_type_Cons; [exact Htt | exact Hsr] | apply has_type_Cons; [exact Hff | exact Hsr] | exact HB | exact (Hcons_sr TmTrue Htt) | exact (Hcons_sr TmFalse Hff)]
      | eapply ifB_norm_le_nd; [exact HDel | exact Hb2 | apply has_type_Cons; [exact Hff | exact Hsr] | apply has_type_Cons; [exact Htt | exact Hr] | exact HB | exact (Hcons_sr TmFalse Hff) | exact Hcons_r] ].
Qed.

Lemma dadd_nil_nil_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd (TmNil TyTwo) (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  intros G Delta Hctx HDel.
  exact (aligned_W2_nil_nil_nd dadd_comb has_type_dadd_comb G Delta Hctx HDel).
Qed.

Lemma dadd_nil_cons_nd : forall G Delta b2 v,
  Forall (wf_fm G) Delta ->
  has_type G b2 TyTwo ->
  has_type G v TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmDyadicAdd (TmNil TyTwo) (TmCons TyTwo b2 v))
               (TmCons TyTwo b2 (TmDyadicAdd (TmNil TyTwo) v))).
Proof.
  intros G Delta b2 v HDel Hb2 Hv; pose proof (has_type_wf_ctx _ _ _ Hb2) as Hctx.
  pose proof (aligned_W2_nil_cons_nd dadd_comb has_type_dadd_comb dadd_comb_norm_nd G Delta b2 v HDel Hb2 Hv) as H1.
  pose proof (mk_opt2_comb_nc_nd (TmVar 0) (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 1)) dadd_cc
                (T_Var [TyW2] 0 TyW2 eq_refl eq_refl)
                (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
                (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
                has_type_dadd_cc G Delta b2 (TmDyadicAdd (TmNil TyTwo) v) HDel Hb2
                (has_type_DyadicAdd _ _ _ (has_type_Nil G TyTwo eq_refl Hctx) Hv)) as H2;
    rewrite !tm_subst_Cons in H2; cbn [tm_subst scons] in H2.
  exact (ipv_eq_trans _ _ _ _ _ _ H1 H2).
Qed.

Lemma dadd_cons_nil_nd : forall G Delta b1 u,
  Forall (wf_fm G) Delta ->
  has_type G b1 TyTwo ->
  has_type G u TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmDyadicAdd (TmCons TyTwo b1 u) (TmNil TyTwo))
               (TmCons TyTwo b1 (TmDyadicAdd u (TmNil TyTwo)))).
Proof.
  intros G Delta b1 u HDel Hb1 Hu; pose proof (has_type_wf_ctx _ _ _ Hb1) as Hctx.
  pose proof (aligned_W2_cons_nil_nd dadd_comb has_type_dadd_comb dadd_comb_norm_nd G Delta b1 u HDel Hb1 Hu) as H1.
  pose proof (mk_opt2_comb_cn_nd (TmVar 0) (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 1)) dadd_cc
                (T_Var [TyW2] 0 TyW2 eq_refl eq_refl)
                (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
                (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
                has_type_dadd_cc G Delta b1 (TmDyadicAdd u (TmNil TyTwo)) HDel Hb1
                (has_type_DyadicAdd _ _ _ Hu (has_type_Nil G TyTwo eq_refl Hctx))) as H2;
    rewrite !tm_subst_Cons in H2; cbn [tm_subst scons] in H2.
  exact (ipv_eq_trans _ _ _ _ _ _ H1 H2).
Qed.

Lemma dadd_cons_cons_raw_nd : forall G Delta b1 u b2 v,
  Forall (wf_fm G) Delta ->
  has_type G b1 TyTwo -> has_type G u TyW2 ->
  has_type G b2 TyTwo -> has_type G v TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmDyadicAdd (TmCons TyTwo b1 u) (TmCons TyTwo b2 v))
      (TmIfB b1
        (TmIfB b2
          (TmCons TyTwo TmTrue (TmDyadicSucc (TmDyadicAdd u v)))
          (TmCons TyTwo TmFalse (TmDyadicSucc (TmDyadicAdd u v))))
        (TmIfB b2
          (TmCons TyTwo TmFalse (TmDyadicSucc (TmDyadicAdd u v)))
          (TmCons TyTwo TmTrue (TmDyadicAdd u v))))).
Proof.
  intros G Delta b1 u b2 v HDel Hb1 Hu Hb2 Hv.
  pose proof (aligned_W2_cons_cons_nd dadd_comb has_type_dadd_comb dadd_comb_empty_nd dadd_comb_norm_nd
                G Delta b1 u b2 v HDel Hb1 Hu Hb2 Hv) as H1.
  pose proof (mk_opt2_comb_cc_nd (TmVar 0) (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 1)) dadd_cc
                (T_Var [TyW2] 0 TyW2 eq_refl eq_refl)
                (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
                (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
                has_type_dadd_cc G Delta b1 b2 (TmDyadicAdd u v) HDel Hb1 Hb2 (has_type_DyadicAdd _ _ _ Hu Hv)) as H2;
    unfold dadd_cc in H2; rewrite !tm_subst_IfB, !tm_subst_Cons, ?tm_subst_True, ?tm_subst_False, !tm_subst_DyadicSucc in H2;
    cbn [tm_subst scons] in H2.
  exact (ipv_eq_trans _ _ _ _ _ _ H1 H2).
Qed.

Lemma dadd_cons_eqs_nd : forall G Delta u v,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd (TmCons TyTwo TmFalse u) (TmCons TyTwo TmFalse v))
                              (TmCons TyTwo TmTrue (TmDyadicAdd u v))) /\
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd (TmCons TyTwo TmFalse u) (TmCons TyTwo TmTrue v))
                              (TmCons TyTwo TmFalse (TmDyadicSucc (TmDyadicAdd u v)))) /\
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd (TmCons TyTwo TmTrue u) (TmCons TyTwo TmFalse v))
                              (TmCons TyTwo TmFalse (TmDyadicSucc (TmDyadicAdd u v)))) /\
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd (TmCons TyTwo TmTrue u) (TmCons TyTwo TmTrue v))
                              (TmCons TyTwo TmTrue (TmDyadicSucc (TmDyadicAdd u v)))).
Proof.
  intros G Delta u v HDel Hu Hv; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  set (r := TmDyadicAdd u v); assert (Hr : has_type G r TyW2) by (apply has_type_DyadicAdd; [exact Hu | exact Hv]).
  assert (Hsr : has_type G (TmDyadicSucc r) TyW2) by (apply has_type_DyadicSucc; exact Hr).
  assert (Htr : has_type G (TmCons TyTwo TmTrue r) TyW2) by (apply has_type_Cons; [exact Htt | exact Hr]).
  assert (Htsr : has_type G (TmCons TyTwo TmTrue (TmDyadicSucc r)) TyW2) by (apply has_type_Cons; [exact Htt | exact Hsr]).
  assert (Hfsr : has_type G (TmCons TyTwo TmFalse (TmDyadicSucc r)) TyW2) by (apply has_type_Cons; [exact Hff | exact Hsr]).
  repeat split.
  - eapply ipv_eq_trans; [exact (dadd_cons_cons_raw_nd G Delta TmFalse u TmFalse v HDel Hff Hu Hff Hv) |].
    eapply ipv_eq_trans;
      [ apply ifB_false_nd; [exact HDel | apply has_type_IfB; [exact Hff | exact Htsr | exact Hfsr] | apply has_type_IfB; [exact Hff | exact Hfsr | exact Htr]]
      | apply ifB_false_nd; [exact HDel | exact Hfsr | exact Htr] ].
  - eapply ipv_eq_trans; [exact (dadd_cons_cons_raw_nd G Delta TmFalse u TmTrue v HDel Hff Hu Htt Hv) |].
    eapply ipv_eq_trans;
      [ apply ifB_false_nd; [exact HDel | apply has_type_IfB; [exact Htt | exact Htsr | exact Hfsr] | apply has_type_IfB; [exact Htt | exact Hfsr | exact Htr]]
      | apply ifB_true_nd; [exact HDel | exact Hfsr | exact Htr] ].
  - eapply ipv_eq_trans; [exact (dadd_cons_cons_raw_nd G Delta TmTrue u TmFalse v HDel Htt Hu Hff Hv) |].
    eapply ipv_eq_trans;
      [ apply ifB_true_nd; [exact HDel | apply has_type_IfB; [exact Hff | exact Htsr | exact Hfsr] | apply has_type_IfB; [exact Hff | exact Hfsr | exact Htr]]
      | apply ifB_false_nd; [exact HDel | exact Htsr | exact Hfsr] ].
  - eapply ipv_eq_trans; [exact (dadd_cons_cons_raw_nd G Delta TmTrue u TmTrue v HDel Htt Hu Htt Hv) |].
    eapply ipv_eq_trans;
      [ apply ifB_true_nd; [exact HDel | apply has_type_IfB; [exact Htt | exact Htsr | exact Hfsr] | apply has_type_IfB; [exact Htt | exact Hfsr | exact Htr]]
      | apply ifB_true_nd; [exact HDel | exact Htsr | exact Hfsr] ].
Qed.

Local Opaque TmDyadicAdd.

Lemma dadd_nil_l_nd : forall G Delta v,
  Forall (wf_fm G) Delta ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd (TmNil TyTwo) v) v).
Proof.
  intros G Delta v HDel Hv; pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmEq TyW2 (TmDyadicAdd (TmNil TyTwo) (TmVar 0)) (TmVar 0)).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (unfold phi; apply WF_Eq; [apply has_type_DyadicAdd; [apply has_type_Nil; [reflexivity | exact Hc1] | exact Hv0] | exact Hv0]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 v phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo v phi eq_refl HDel Hv Hwphi (D0_Eq _ _ _)).
    - unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_DyadicAdd, ?tm_subst_Nil; cbn [tm_subst scons].
      exact (dadd_nil_nil_nd G Delta Hctx HDel).
    - set (G2 := TyW2 :: TyTwo :: G).
      assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
      set (D1 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD1 : Forall (wf_fm G2) D1)
        by (constructor; [apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|i] a Ha; exact Ha | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]]).
      unfold phi; cbn [fm_subst]; rewrite !tm_subst_DyadicAdd, ?tm_subst_Nil, ?tm_subst_Cons; cbn [tm_subst scons].
      assert (HIH : muIPV_nd G2 D1 (FmEq TyW2 (TmDyadicAdd (TmNil TyTwo) (TmVar 0)) (TmVar 0)))
        by (pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D1 (fm_ren (up_ren S) phi) Hc2 HD1 (or_introl eq_refl)) as H;
            unfold phi in H; cbn [fm_ren] in H; rewrite !tm_ren_DyadicAdd, ?tm_ren_Nil in H; cbn [tm_ren up_ren] in H; exact H).
      assert (Hfc : has_type (TyW2 :: G2) (TmCons TyTwo (TmVar 2) (TmVar 0)) TyW2)
        by (apply has_type_Cons; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
      pose proof (ipv_eq_cong G2 D1 _ _ _ _ _ Hfc HIH) as Hc;
        unfold tm_subst0 in Hc; rewrite !tm_subst_Cons in Hc; cbn [tm_subst scons] in Hc.
      eapply ipv_eq_trans; [apply dadd_nil_cons_nd; [exact HD1 | apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]] | exact Hc]. }
  unfold phi, fm_subst0 in Hprv; cbn [fm_subst] in Hprv; rewrite !tm_subst_DyadicAdd, ?tm_subst_Nil in Hprv; cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

Lemma dadd_nil_r_nd : forall G Delta u,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd u (TmNil TyTwo)) u).
Proof.
  intros G Delta u HDel Hu; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmEq TyW2 (TmDyadicAdd (TmVar 0) (TmNil TyTwo)) (TmVar 0)).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (unfold phi; apply WF_Eq; [apply has_type_DyadicAdd; [exact Hv0 | apply has_type_Nil; [reflexivity | exact Hc1]] | exact Hv0]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 u phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo u phi eq_refl HDel Hu Hwphi (D0_Eq _ _ _)).
    - unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_DyadicAdd, ?tm_subst_Nil; cbn [tm_subst scons].
      exact (dadd_nil_nil_nd G Delta Hctx HDel).
    - set (G2 := TyW2 :: TyTwo :: G).
      assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
      set (D1 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD1 : Forall (wf_fm G2) D1)
        by (constructor; [apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|i] a Ha; exact Ha | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]]).
      unfold phi; cbn [fm_subst]; rewrite !tm_subst_DyadicAdd, ?tm_subst_Nil, ?tm_subst_Cons; cbn [tm_subst scons].
      assert (HIH : muIPV_nd G2 D1 (FmEq TyW2 (TmDyadicAdd (TmVar 0) (TmNil TyTwo)) (TmVar 0)))
        by (pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D1 (fm_ren (up_ren S) phi) Hc2 HD1 (or_introl eq_refl)) as H;
            unfold phi in H; cbn [fm_ren] in H; rewrite !tm_ren_DyadicAdd, ?tm_ren_Nil in H; cbn [tm_ren up_ren] in H; exact H).
      assert (Hfc : has_type (TyW2 :: G2) (TmCons TyTwo (TmVar 2) (TmVar 0)) TyW2)
        by (apply has_type_Cons; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
      pose proof (ipv_eq_cong G2 D1 _ _ _ _ _ Hfc HIH) as Hc;
        unfold tm_subst0 in Hc; rewrite !tm_subst_Cons in Hc; cbn [tm_subst scons] in Hc.
      eapply ipv_eq_trans; [apply dadd_cons_nil_nd; [exact HD1 | apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]] | exact Hc]. }
  unfold phi, fm_subst0 in Hprv; cbn [fm_subst] in Hprv; rewrite !tm_subst_DyadicAdd, ?tm_subst_Nil in Hprv; cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

Lemma ipv_cons_cong_W2_nd : forall G Delta b1 b2 u1 u2,
  Forall (wf_fm G) Delta ->
  has_type G b1 TyTwo -> has_type G b2 TyTwo ->
  has_type G u1 TyW2 -> has_type G u2 TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo b1 b2) ->
  muIPV_nd G Delta (FmEq TyW2 u1 u2) ->
  muIPV_nd G Delta (FmEq TyW2 (TmCons TyTwo b1 u1) (TmCons TyTwo b2 u2)).
Proof.
  intros G Delta b1 b2 u1 u2 HDel Hb1 Hb2 Hu1 Hu2 Heb Heu.
  pose proof (has_type_wf_ctx _ _ _ Hb1) as Hctx.
  assert (Hf1 : has_type (TyTwo :: G) (TmCons TyTwo (TmVar 0) (tm_shift u1)) TyW2)
    by (apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | apply has_type_weaken; [reflexivity | exact Hu1]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 Heb) as Hc1;
    unfold tm_subst0 in Hc1; rewrite !tm_subst_Cons, !tm_subst_scons_shift in Hc1; cbn [tm_subst scons] in Hc1.
  assert (Hf2 : has_type (TyW2 :: G) (TmCons TyTwo (tm_shift b2) (TmVar 0)) TyW2)
    by (apply has_type_Cons; [apply has_type_weaken; [reflexivity | exact Hb2] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Heu) as Hc2;
    unfold tm_subst0 in Hc2; rewrite !tm_subst_Cons, !tm_subst_scons_shift in Hc2; cbn [tm_subst scons] in Hc2.
  exact (ipv_eq_trans _ _ _ _ _ _ Hc1 Hc2).
Qed.

Lemma ipv_dsucc_cong_nd : forall G Delta u1 u2,
  Forall (wf_fm G) Delta ->
  has_type G u1 TyW2 -> has_type G u2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 u1 u2) ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicSucc u1) (TmDyadicSucc u2)).
Proof.
  intros G Delta u1 u2 HDel Hu1 Hu2 Heq; pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
  assert (Hf : has_type (TyW2 :: G) (TmDyadicSucc (TmVar 0)) TyW2)
    by (apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf Heq) as Hc;
    unfold tm_subst0 in Hc; rewrite !tm_subst_DyadicSucc in Hc; cbn [tm_subst scons] in Hc; exact Hc.
Qed.

Lemma dadd_succ_r_nd : forall G Delta u v,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd u (TmDyadicSucc v)) (TmDyadicSucc (TmDyadicAdd u v))).
Proof.
  intros G Delta U v HDel HU Hv; pose proof (has_type_wf_ctx _ _ _ HU) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hc2 : wf_ctx (TyW2 :: TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc1]).
  set (U1 := tm_shift U).
  assert (HU1 : has_type (TyW2 :: G) U1 TyW2) by (apply has_type_weaken; [reflexivity | exact HU]).
  (* phi(v0) := forall u0 \sqsubseteq U1, u0 + succ(v0) = succ(u0 + v0) *)
  set (phi := FmBForallSub TyW2 TyW2 U1
                (FmEq TyW2 (TmDyadicAdd (TmVar 0) (TmDyadicSucc (TmVar 1)))
                           (TmDyadicSucc (TmDyadicAdd (TmVar 0) (TmVar 1))))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (apply wf_fm_BForallSub; [reflexivity | exact HU1 |];
        apply WF_Eq;
          [ apply has_type_DyadicAdd; [apply T_Var; [exact Hc2 | reflexivity] | apply has_type_DyadicSucc, T_Var; [exact Hc2 | reflexivity]]
          | apply has_type_DyadicSucc, has_type_DyadicAdd; [apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]] ]).
  assert (HD0phi : is_Delta0 phi) by (apply D0_BForallSub; apply D0_Eq).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 v phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo v phi eq_refl HDel Hv Hwphi HD0phi).
    - (* Base v = [] *)
      unfold phi, U1, fm_subst0; rewrite fm_subst_BForallSub, !tm_subst_scons_shift;
        cbn [fm_subst]; rewrite !tm_subst_DyadicSucc, !tm_subst_DyadicAdd, !tm_subst_DyadicSucc;
        cbn [tm_subst up_tm scons]; rewrite ?tm_subst_Nil.
      apply (nd_bforall_sub_intro _ _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2 U _ eq_refl HU HDel).
      set (G1 := TyW2 :: G).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift U) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | exact HU1] | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      assert (Hu0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      assert (Hnil : has_type G1 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hc1]).
      set (Goal0 := FmEq TyW2 (TmDyadicAdd (TmVar 0) (TmDyadicSucc (TmNil TyTwo)))
                              (TmDyadicSucc (TmDyadicAdd (TmVar 0) (TmNil TyTwo)))).
      assert (HwGoal0 : wf_fm G1 Goal0)
        by (apply WF_Eq; [apply has_type_DyadicAdd; [exact Hu0 | apply has_type_DyadicSucc; exact Hnil] | apply has_type_DyadicSucc, has_type_DyadicAdd; [exact Hu0 | exact Hnil]]).
      apply (ipv_list_exhaust_nd G1 D1 TyTwo (TmVar 0) Goal0 eq_refl HD1 Hu0 HwGoal0).
      + (* u0 = [] *)
        set (D2 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D1).
        assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Eq; [exact Hu0 | exact Hnil] | exact HD1]).
        assert (Heu : muIPV_nd G1 D2 (FmEq TyW2 (TmVar 0) (TmNil TyTwo)))
          by (apply ND_Hyp; [exact Hc1 | exact HD2 | left; reflexivity]).
        unfold Goal0.
        eapply ipv_eq_trans;
          [ exact (ipv_dadd_cong_nd G1 D2 _ _ _ _ HD2 Hu0 Hnil (has_type_DyadicSucc _ _ Hnil) (has_type_DyadicSucc _ _ Hnil)
                     Heu (ND_EqI _ _ G1 D2 TyW2 _ HD2 (has_type_DyadicSucc _ _ Hnil))) |].
        eapply ipv_eq_trans; [apply dadd_nil_l_nd; [exact HD2 | apply has_type_DyadicSucc; exact Hnil] |].
        apply ipv_eq_sym; eapply ipv_eq_trans;
          [ apply ipv_dsucc_cong_nd; [exact HD2 | apply has_type_DyadicAdd; [exact Hu0 | exact Hnil] | exact Hnil |
              eapply ipv_eq_trans; [exact (ipv_dadd_cong_nd G1 D2 _ _ _ _ HD2 Hu0 Hnil Hnil Hnil Heu (ND_EqI _ _ G1 D2 TyW2 _ HD2 Hnil)) | apply dadd_nil_nil_nd; [exact Hc1 | exact HD2]]]
          | apply ND_EqI; [exact HD2 | apply has_type_DyadicSucc; exact Hnil] ].
      + (* u0 = b1 :: u' in G3 := TyW2 :: TyTwo :: G1 *)
        set (G3 := TyW2 :: TyTwo :: G1).
        assert (Hc3 : wf_ctx G3 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc1]]).
        assert (Hu0_3 : has_type G3 (TmVar 2) TyW2) by (apply T_Var; [exact Hc3 | reflexivity]).
        assert (Hb1 : has_type G3 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc3 | reflexivity]).
        assert (Hu' : has_type G3 (TmVar 0) TyW2) by (apply T_Var; [exact Hc3 | reflexivity]).
        assert (Hnil3 : has_type G3 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hc3]).
        assert (Hff3 : has_type G3 TmFalse TyTwo) by (apply has_type_False; exact Hc3).
        assert (Htt3 : has_type G3 TmTrue TyTwo) by (apply has_type_True; exact Hc3).
        set (D3 := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D1)).
        assert (HD3 : Forall (wf_fm G3) D3).
        { constructor; [apply WF_Eq; [exact Hu0_3 | apply has_type_Cons; [exact Hb1 | exact Hu']] |].
          constructor; [apply WF_Sub; [exact Hb1 | exact Hu0_3] |].
          constructor; [apply WF_Sub; [exact Hu' | exact Hu0_3] |].
          apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HD1]]. }
        unfold Goal0, fm_shift; cbn [fm_ren tm_ren]; rewrite !tm_ren_DyadicSucc, !tm_ren_DyadicAdd, !tm_ren_DyadicSucc, ?tm_ren_Nil; cbn [tm_ren].
        assert (Heu : muIPV_nd G3 D3 (FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))))
          by (apply ND_Hyp; [exact Hc3 | exact HD3 | left; reflexivity]).
        (* Rewrite TmVar 2 -> b1 :: u', succ([]) -> [ff], (b1 :: u') + [] -> b1 :: u' *)
        assert (Hbu : has_type G3 (TmCons TyTwo (TmVar 1) (TmVar 0)) TyW2) by (apply has_type_Cons; [exact Hb1 | exact Hu']).
        assert (Hl1 : muIPV_nd G3 D3 (FmEq TyW2 (TmDyadicAdd (TmVar 2) (TmDyadicSucc (TmNil TyTwo)))
                                                (TmDyadicAdd (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmCons TyTwo TmFalse (TmNil TyTwo)))))
          by (exact (ipv_dadd_cong_nd G3 D3 _ _ _ _ HD3 Hu0_3 Hbu (has_type_DyadicSucc _ _ Hnil3) (has_type_Cons _ _ _ _ Hff3 Hnil3)
                       Heu (dyadic_succ_nil_nd G3 D3 Hc3 HD3))).
        assert (Hr1 : muIPV_nd G3 D3 (FmEq TyW2 (TmDyadicSucc (TmDyadicAdd (TmVar 2) (TmNil TyTwo)))
                                                (TmDyadicSucc (TmCons TyTwo (TmVar 1) (TmVar 0)))))
          by (apply ipv_dsucc_cong_nd; [exact HD3 | apply has_type_DyadicAdd; [exact Hu0_3 | exact Hnil3] | exact Hbu |
                eapply ipv_eq_trans; [exact (ipv_dadd_cong_nd G3 D3 _ _ _ _ HD3 Hu0_3 Hbu Hnil3 Hnil3 Heu (ND_EqI _ _ G3 D3 TyW2 _ HD3 Hnil3)) | apply dadd_nil_r_nd; [exact HD3 | exact Hbu]]]).
        eapply ipv_eq_trans; [exact Hl1 |]; apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hr1 |]; apply ipv_eq_sym.
        eapply ND_OrE; [apply two_exhaust_nd; [exact HD3 | exact Hb1] | |].
        * (* b1 = ff: (ff :: u') + [ff] = tt :: (u' + []) = tt :: u' = succ(ff :: u') *)
          set (D4 := FmEq TyTwo (TmVar 1) TmFalse :: D3).
          assert (HD4 : Forall (wf_fm G3) D4) by (constructor; [apply WF_Eq; [exact Hb1 | exact Hff3] | exact HD3]).
          assert (Heb : muIPV_nd G3 D4 (FmEq TyTwo (TmVar 1) TmFalse)) by (apply ND_Hyp; [exact Hc3 | exact HD4 | left; reflexivity]).
          pose proof (ipv_cons_cong_W2_nd G3 D4 _ _ _ _ HD4 Hb1 Hff3 Hu' Hu' Heb (ND_EqI _ _ G3 D4 TyW2 _ HD4 Hu')) as Hbc.
          eapply ipv_eq_trans;
            [ exact (ipv_dadd_cong_nd G3 D4 _ _ _ _ HD4 Hbu (has_type_Cons _ _ _ _ Hff3 Hu')
                       (has_type_Cons _ _ _ _ Hff3 Hnil3) (has_type_Cons _ _ _ _ Hff3 Hnil3)
                       Hbc (ND_EqI _ _ G3 D4 TyW2 _ HD4 (has_type_Cons _ _ _ _ Hff3 Hnil3))) |].
          eapply ipv_eq_trans; [exact (proj1 (dadd_cons_eqs_nd G3 D4 (TmVar 0) (TmNil TyTwo) HD4 Hu' Hnil3)) |].
          eapply ipv_eq_trans;
            [ exact (ipv_cons_cong_W2_nd G3 D4 _ _ _ _ HD4 Htt3 Htt3 (has_type_DyadicAdd _ _ _ Hu' Hnil3) Hu'
                       (ND_EqI _ _ G3 D4 TyTwo _ HD4 Htt3) (dadd_nil_r_nd G3 D4 (TmVar 0) HD4 Hu')) |].
          apply ipv_eq_sym; eapply ipv_eq_trans;
            [ exact (ipv_dsucc_cong_nd G3 D4 _ _ HD4 Hbu (has_type_Cons _ _ _ _ Hff3 Hu') Hbc)
            | apply dyadic_succ_bit0_nd; [exact HD4 | exact Hu'] ].
        * (* b1 = tt: (tt :: u') + [ff] = ff :: succ(u' + []) = ff :: succ(u') = succ(tt :: u') *)
          set (D4 := FmEq TyTwo (TmVar 1) TmTrue :: D3).
          assert (HD4 : Forall (wf_fm G3) D4) by (constructor; [apply WF_Eq; [exact Hb1 | exact Htt3] | exact HD3]).
          assert (Heb : muIPV_nd G3 D4 (FmEq TyTwo (TmVar 1) TmTrue)) by (apply ND_Hyp; [exact Hc3 | exact HD4 | left; reflexivity]).
          pose proof (ipv_cons_cong_W2_nd G3 D4 _ _ _ _ HD4 Hb1 Htt3 Hu' Hu' Heb (ND_EqI _ _ G3 D4 TyW2 _ HD4 Hu')) as Hbc.
          eapply ipv_eq_trans;
            [ exact (ipv_dadd_cong_nd G3 D4 _ _ _ _ HD4 Hbu (has_type_Cons _ _ _ _ Htt3 Hu')
                       (has_type_Cons _ _ _ _ Hff3 Hnil3) (has_type_Cons _ _ _ _ Hff3 Hnil3)
                       Hbc (ND_EqI _ _ G3 D4 TyW2 _ HD4 (has_type_Cons _ _ _ _ Hff3 Hnil3))) |].
          eapply ipv_eq_trans; [exact (proj1 (proj2 (proj2 (dadd_cons_eqs_nd G3 D4 (TmVar 0) (TmNil TyTwo) HD4 Hu' Hnil3)))) |].
          eapply ipv_eq_trans;
            [ exact (ipv_cons_cong_W2_nd G3 D4 _ _ _ _ HD4 Hff3 Hff3
                       (has_type_DyadicSucc _ _ (has_type_DyadicAdd _ _ _ Hu' Hnil3)) (has_type_DyadicSucc _ _ Hu')
                       (ND_EqI _ _ G3 D4 TyTwo _ HD4 Hff3)
                       (ipv_dsucc_cong_nd G3 D4 _ _ HD4 (has_type_DyadicAdd _ _ _ Hu' Hnil3) Hu' (dadd_nil_r_nd G3 D4 (TmVar 0) HD4 Hu'))) |].
          apply ipv_eq_sym; eapply ipv_eq_trans;
            [ exact (ipv_dsucc_cong_nd G3 D4 _ _ HD4 Hbu (has_type_Cons _ _ _ _ Htt3 Hu') Hbc)
            | apply dyadic_succ_bit1_nd; [exact HD4 | exact Hu'] ].
    - (* Step v = b2 :: v' in G2 := TyW2 :: TyTwo :: G *)
      set (G2 := TyW2 :: TyTwo :: G).
      assert (Hc2' : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
      set (U2 := tm_shift (tm_shift U)).
      assert (HU2 : has_type G2 U2 TyW2) by (do 2 (apply has_type_weaken; [reflexivity |]); exact HU).
      set (D1 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD1 : Forall (wf_fm G2) D1)
        by (constructor; [apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2'); intros [|i] a Ha; exact Ha | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]]).
      replace (fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi)
        with (FmBForallSub TyW2 TyW2 U2
                (FmEq TyW2 (TmDyadicAdd (TmVar 0) (TmDyadicSucc (TmCons TyTwo (TmVar 2) (TmVar 1))))
                           (TmDyadicSucc (TmDyadicAdd (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1)))))).
      2: { unfold phi, U1; rewrite fm_subst_BForallSub; cbn [fm_subst];
           rewrite !tm_subst_DyadicSucc, !tm_subst_DyadicAdd, !tm_subst_DyadicSucc;
           cbn [tm_subst up_tm scons]; rewrite ?tm_subst_Cons; cbn [tm_subst tm_ren scons].
           replace (tm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift U)) with U2
             by (symmetry; unfold U2, tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; reflexivity).
           reflexivity. }
      assert (HIH_all : muIPV_nd G2 D1
        (FmBForallSub TyW2 TyW2 U2
          (FmEq TyW2 (TmDyadicAdd (TmVar 0) (TmDyadicSucc (TmVar 1)))
                     (TmDyadicSucc (TmDyadicAdd (TmVar 0) (TmVar 1)))))).
      { assert (Hraw : muIPV_nd G2 D1 (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hc2' | exact HD1 | left; reflexivity]).
        unfold phi, U1 in Hraw; rewrite fm_ren_BForallSub in Hraw; cbn [fm_ren] in Hraw;
          rewrite !tm_ren_DyadicSucc, !tm_ren_DyadicAdd, !tm_ren_DyadicSucc in Hraw; cbn [tm_ren up_ren] in Hraw.
        replace (tm_ren (up_ren S) (tm_shift U)) with U2 in Hraw
          by (symmetry; unfold U2, tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
        exact Hraw. }
      apply (nd_bforall_sub_intro _ _ (muPV_axiom_wf Intuitionistic) G2 D1 TyW2 TyW2 U2 _ eq_refl HU2 HD1).
      set (G3 := TyW2 :: G2).
      assert (Hc3 : wf_ctx G3 = true) by (apply wf_ctx_cons; [reflexivity | exact Hc2']).
      assert (Hu0 : has_type G3 (TmVar 0) TyW2) by (apply T_Var; [exact Hc3 | reflexivity]).
      assert (Hv'_3 : has_type G3 (TmVar 1) TyW2) by (apply T_Var; [exact Hc3 | reflexivity]).
      assert (Hb2_3 : has_type G3 (TmVar 2) TyTwo) by (apply T_Var; [exact Hc3 | reflexivity]).
      set (D2 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift U2) :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G3) D2)
        by (constructor; [apply WF_Sub; [exact Hu0 | apply has_type_weaken; [reflexivity | exact HU2]] | apply Forall_map_fm_shift; [reflexivity | exact HD1]]).
      set (GoalS := FmEq TyW2 (TmDyadicAdd (TmVar 0) (TmDyadicSucc (TmCons TyTwo (TmVar 2) (TmVar 1))))
                              (TmDyadicSucc (TmDyadicAdd (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1))))).
      assert (HwGoalS : wf_fm G3 GoalS)
        by (apply WF_Eq;
              [ apply has_type_DyadicAdd; [exact Hu0 | apply has_type_DyadicSucc, has_type_Cons; [exact Hb2_3 | exact Hv'_3]]
              | apply has_type_DyadicSucc, has_type_DyadicAdd; [exact Hu0 | apply has_type_Cons; [exact Hb2_3 | exact Hv'_3]] ]).
      apply (ipv_list_exhaust_nd G3 D2 TyTwo (TmVar 0) GoalS eq_refl HD2 Hu0 HwGoalS).
      + (* u0 = []: [] + succ(b2 :: v') = succ(b2 :: v') = succ([] + (b2 :: v'))! *)
        set (D3 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D2).
        assert (Hnil3 : has_type G3 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hc3]).
        assert (Hcv3 : has_type G3 (TmCons TyTwo (TmVar 2) (TmVar 1)) TyW2) by (apply has_type_Cons; [exact Hb2_3 | exact Hv'_3]).
        assert (HD3 : Forall (wf_fm G3) D3) by (constructor; [apply WF_Eq; [exact Hu0 | exact Hnil3] | exact HD2]).
        assert (Heu : muIPV_nd G3 D3 (FmEq TyW2 (TmVar 0) (TmNil TyTwo))) by (apply ND_Hyp; [exact Hc3 | exact HD3 | left; reflexivity]).
        unfold GoalS.
        eapply ipv_eq_trans;
          [ exact (ipv_dadd_cong_nd G3 D3 _ _ _ _ HD3 Hu0 Hnil3 (has_type_DyadicSucc _ _ Hcv3) (has_type_DyadicSucc _ _ Hcv3)
                     Heu (ND_EqI _ _ G3 D3 TyW2 _ HD3 (has_type_DyadicSucc _ _ Hcv3))) |].
        eapply ipv_eq_trans; [apply dadd_nil_l_nd; [exact HD3 | apply has_type_DyadicSucc; exact Hcv3] |].
        apply ipv_eq_sym; apply ipv_dsucc_cong_nd;
          [ exact HD3 | apply has_type_DyadicAdd; [exact Hu0 | exact Hcv3] | exact Hcv3
          | eapply ipv_eq_trans;
              [ exact (ipv_dadd_cong_nd G3 D3 _ _ _ _ HD3 Hu0 Hnil3 Hcv3 Hcv3 Heu (ND_EqI _ _ G3 D3 TyW2 _ HD3 Hcv3))
              | apply dadd_nil_l_nd; [exact HD3 | exact Hcv3] ] ].
      + (* u0 = b1 :: u' in G5 := TyW2 :: TyTwo :: G3 *)
        set (G5 := TyW2 :: TyTwo :: G3).
        assert (Hc5 : wf_ctx G5 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc3]]).
        assert (Hu' : has_type G5 (TmVar 0) TyW2) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hb1 : has_type G5 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hu0_5 : has_type G5 (TmVar 2) TyW2) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hv' : has_type G5 (TmVar 3) TyW2) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hb2 : has_type G5 (TmVar 4) TyTwo) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hff : has_type G5 TmFalse TyTwo) by (apply has_type_False; exact Hc5).
        assert (Htt : has_type G5 TmTrue TyTwo) by (apply has_type_True; exact Hc5).
        set (U5 := tm_shift (tm_shift (tm_shift U2))).
        assert (HU5 : has_type G5 U5 TyW2) by (do 3 (apply has_type_weaken; [reflexivity |]); exact HU2).
        set (D5 := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D2)).
        assert (HD5 : Forall (wf_fm G5) D5).
        { constructor; [apply WF_Eq; [exact Hu0_5 | apply has_type_Cons; [exact Hb1 | exact Hu']] |].
          constructor; [apply WF_Sub; [exact Hb1 | exact Hu0_5] |].
          constructor; [apply WF_Sub; [exact Hu' | exact Hu0_5] |].
          apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HD2]]. }
        unfold GoalS, fm_shift; cbn [fm_ren tm_ren];
          rewrite !tm_ren_DyadicSucc, !tm_ren_DyadicAdd, !tm_ren_DyadicSucc, ?tm_ren_Cons; cbn [tm_ren].
        (* Extract IH at u' = TmVar 0: u' \sqsubseteq u0_5 \sqsubseteq U5! *)
        assert (Hu'_U5 : muIPV_nd G5 D5 (FmSub TyW2 TyW2 (TmVar 0) U5)).
        { assert (Hu0_U5 : muIPV_nd G5 D5 (FmSub TyW2 TyW2 (TmVar 2) U5))
            by (apply ND_Hyp; [exact Hc5 | exact HD5 | right; right; right; left; reflexivity]).
          exact (ipv_sub_trans _ _ _ _ _ _ _ _ (ND_Hyp _ _ G5 D5 _ Hc5 HD5 (or_intror (or_intror (or_introl eq_refl)))) Hu0_U5). }
        assert (HIH_u' : muIPV_nd G5 D5
          (FmEq TyW2 (TmDyadicAdd (TmVar 0) (TmDyadicSucc (TmVar 3)))
                     (TmDyadicSucc (TmDyadicAdd (TmVar 0) (TmVar 3))))).
        { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl (ND_Weak _ _ _ _ TyW2 _ eq_refl HIH_all))) as Hw.
          assert (Hall5 : muIPV_nd G5 D5
            (FmBForallSub TyW2 TyW2 U5
              (FmEq TyW2 (TmDyadicAdd (TmVar 0) (TmDyadicSucc (TmVar 4)))
                         (TmDyadicSucc (TmDyadicAdd (TmVar 0) (TmVar 4)))))).
          { unfold fm_shift in Hw; rewrite !fm_ren_BForallSub in Hw; cbn [fm_ren] in Hw;
              rewrite !tm_ren_DyadicSucc, !tm_ren_DyadicAdd, !tm_ren_DyadicSucc in Hw; cbn [tm_ren up_ren] in Hw; fold U5 in Hw.
            apply ND_WeakHyp with (Delta1 := map fm_shift (map fm_shift (map fm_shift D1)));
              [exact HD5 | intros f Hf; right; right; right; right; exact Hf | exact Hw]. }
          pose proof (nd_bforall_sub_elim _ _ (muPV_axiom_wf Intuitionistic) G5 D5 TyW2 TyW2 (TmVar 0) U5 _
                        Hu' HU5 Hall5 Hu'_U5) as Hinst;
            unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
            rewrite !tm_subst_DyadicSucc, !tm_subst_DyadicAdd, !tm_subst_DyadicSucc in Hinst;
            cbn [tm_subst scons] in Hinst; exact Hinst. }
        (* First rewrite TmVar 2 -> b1 :: u' on both sides *)
        assert (Hbu : has_type G5 (TmCons TyTwo (TmVar 1) (TmVar 0)) TyW2) by (apply has_type_Cons; [exact Hb1 | exact Hu']).
        assert (Hcv : has_type G5 (TmCons TyTwo (TmVar 4) (TmVar 3)) TyW2) by (apply has_type_Cons; [exact Hb2 | exact Hv']).
        assert (Heu : muIPV_nd G5 D5 (FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))))
          by (apply ND_Hyp; [exact Hc5 | exact HD5 | left; reflexivity]).
        eapply ipv_eq_trans;
          [ exact (ipv_dadd_cong_nd G5 D5 _ _ _ _ HD5 Hu0_5 Hbu (has_type_DyadicSucc _ _ Hcv) (has_type_DyadicSucc _ _ Hcv)
                     Heu (ND_EqI _ _ G5 D5 TyW2 _ HD5 (has_type_DyadicSucc _ _ Hcv))) |].
        apply ipv_eq_sym; eapply ipv_eq_trans;
          [ exact (ipv_dsucc_cong_nd G5 D5 _ _ HD5 (has_type_DyadicAdd _ _ _ Hu0_5 Hcv) (has_type_DyadicAdd _ _ _ Hbu Hcv)
                     (ipv_dadd_cong_nd G5 D5 _ _ _ _ HD5 Hu0_5 Hbu Hcv Hcv Heu (ND_EqI _ _ G5 D5 TyW2 _ HD5 Hcv))) |];
          apply ipv_eq_sym.
        (* Split b2, then b1 *)
        eapply ND_OrE; [apply two_exhaust_nd; [exact HD5 | exact Hb2] | |].
        * (* b2 = ff: succ(ff :: v') = tt :: v' *)
          set (D6 := FmEq TyTwo (TmVar 4) TmFalse :: D5).
          assert (HD6 : Forall (wf_fm G5) D6) by (constructor; [apply WF_Eq; [exact Hb2 | exact Hff] | exact HD5]).
          assert (Heb2 : muIPV_nd G5 D6 (FmEq TyTwo (TmVar 4) TmFalse)) by (apply ND_Hyp; [exact Hc5 | exact HD6 | left; reflexivity]).
          pose proof (ipv_cons_cong_W2_nd G5 D6 _ _ _ _ HD6 Hb2 Hff Hv' Hv' Heb2 (ND_EqI _ _ G5 D6 TyW2 _ HD6 Hv')) as Hcv_f.
          assert (Hfv : has_type G5 (TmCons TyTwo TmFalse (TmVar 3)) TyW2) by (apply has_type_Cons; [exact Hff | exact Hv']).
          assert (Htv : has_type G5 (TmCons TyTwo TmTrue (TmVar 3)) TyW2) by (apply has_type_Cons; [exact Htt | exact Hv']).
          eapply ipv_eq_trans;
            [ exact (ipv_dadd_cong_nd G5 D6 _ _ _ _ HD6 Hbu Hbu (has_type_DyadicSucc _ _ Hcv) Htv
                       (ND_EqI _ _ G5 D6 TyW2 _ HD6 Hbu)
                       (ipv_eq_trans _ _ _ _ _ _ (ipv_dsucc_cong_nd G5 D6 _ _ HD6 Hcv Hfv Hcv_f) (dyadic_succ_bit0_nd G5 D6 (TmVar 3) HD6 Hv'))) |].
          apply ipv_eq_sym; eapply ipv_eq_trans;
            [ exact (ipv_dsucc_cong_nd G5 D6 _ _ HD6 (has_type_DyadicAdd _ _ _ Hbu Hcv) (has_type_DyadicAdd _ _ _ Hbu Hfv)
                       (ipv_dadd_cong_nd G5 D6 _ _ _ _ HD6 Hbu Hbu Hcv Hfv (ND_EqI _ _ G5 D6 TyW2 _ HD6 Hbu) Hcv_f)) |];
            apply ipv_eq_sym.
          eapply ND_OrE; [apply two_exhaust_nd; [exact HD6 | exact Hb1] | |].
          -- (* b1 = ff, b2 = ff *)
             set (D7 := FmEq TyTwo (TmVar 1) TmFalse :: D6).
             assert (HD7 : Forall (wf_fm G5) D7) by (constructor; [apply WF_Eq; [exact Hb1 | exact Hff] | exact HD6]).
             assert (Hfu : has_type G5 (TmCons TyTwo TmFalse (TmVar 0)) TyW2) by (apply has_type_Cons; [exact Hff | exact Hu']).
             pose proof (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Hb1 Hff Hu' Hu'
                           (ND_Hyp _ _ G5 D7 _ Hc5 HD7 (or_introl eq_refl)) (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hu')) as Hbu_f.
             eapply ipv_eq_trans;
               [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 Hbu Hfu Htv Htv Hbu_f (ND_EqI _ _ G5 D7 TyW2 _ HD7 Htv)) |].
             eapply ipv_eq_trans; [exact (proj1 (proj2 (dadd_cons_eqs_nd G5 D7 (TmVar 0) (TmVar 3) HD7 Hu' Hv'))) |].
             apply ipv_eq_sym; eapply ipv_eq_trans;
               [ exact (ipv_dsucc_cong_nd G5 D7 _ _ HD7 (has_type_DyadicAdd _ _ _ Hbu Hfv) (has_type_DyadicAdd _ _ _ Hfu Hfv)
                          (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 Hbu Hfu Hfv Hfv Hbu_f (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hfv))) |].
             eapply ipv_eq_trans;
               [ exact (ipv_dsucc_cong_nd G5 D7 _ _ HD7
                          (has_type_DyadicAdd _ _ _ Hfu Hfv)
                          (has_type_Cons _ _ _ _ Htt (has_type_DyadicAdd _ _ _ Hu' Hv'))
                          (proj1 (dadd_cons_eqs_nd G5 D7 (TmVar 0) (TmVar 3) HD7 Hu' Hv')))
               | apply dyadic_succ_bit1_nd; [exact HD7 | apply has_type_DyadicAdd; [exact Hu' | exact Hv']] ].
          -- (* b1 = tt, b2 = ff *)
             set (D7 := FmEq TyTwo (TmVar 1) TmTrue :: D6).
             assert (HD7 : Forall (wf_fm G5) D7) by (constructor; [apply WF_Eq; [exact Hb1 | exact Htt] | exact HD6]).
             assert (Htu : has_type G5 (TmCons TyTwo TmTrue (TmVar 0)) TyW2) by (apply has_type_Cons; [exact Htt | exact Hu']).
             pose proof (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Hb1 Htt Hu' Hu'
                           (ND_Hyp _ _ G5 D7 _ Hc5 HD7 (or_introl eq_refl)) (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hu')) as Hbu_t.
             eapply ipv_eq_trans;
               [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 Hbu Htu Htv Htv Hbu_t (ND_EqI _ _ G5 D7 TyW2 _ HD7 Htv)) |].
             eapply ipv_eq_trans; [exact (proj2 (proj2 (proj2 (dadd_cons_eqs_nd G5 D7 (TmVar 0) (TmVar 3) HD7 Hu' Hv')))) |].
             apply ipv_eq_sym; eapply ipv_eq_trans;
               [ exact (ipv_dsucc_cong_nd G5 D7 _ _ HD7 (has_type_DyadicAdd _ _ _ Hbu Hfv) (has_type_DyadicAdd _ _ _ Htu Hfv)
                          (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 Hbu Htu Hfv Hfv Hbu_t (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hfv))) |].
             eapply ipv_eq_trans;
               [ exact (ipv_dsucc_cong_nd G5 D7 _ _ HD7
                          (has_type_DyadicAdd _ _ _ Htu Hfv)
                          (has_type_Cons _ _ _ _ Hff (has_type_DyadicSucc _ _ (has_type_DyadicAdd _ _ _ Hu' Hv')))
                          (proj1 (proj2 (proj2 (dadd_cons_eqs_nd G5 D7 (TmVar 0) (TmVar 3) HD7 Hu' Hv')))))
               | apply dyadic_succ_bit0_nd; [exact HD7 | apply has_type_DyadicSucc, has_type_DyadicAdd; [exact Hu' | exact Hv']] ].
        * (* b2 = tt: succ(tt :: v') = ff :: succ(v') *)
          set (D6 := FmEq TyTwo (TmVar 4) TmTrue :: D5).
          assert (HD6 : Forall (wf_fm G5) D6) by (constructor; [apply WF_Eq; [exact Hb2 | exact Htt] | exact HD5]).
          assert (Hwbt2 : wf_fm G5 (FmEq TyTwo (TmVar 4) TmTrue)) by (apply WF_Eq; [exact Hb2 | exact Htt]).
          assert (Heb2 : muIPV_nd G5 D6 (FmEq TyTwo (TmVar 4) TmTrue)) by (apply ND_Hyp; [exact Hc5 | exact HD6 | left; reflexivity]).
          pose proof (ipv_cons_cong_W2_nd G5 D6 _ _ _ _ HD6 Hb2 Htt Hv' Hv' Heb2 (ND_EqI _ _ G5 D6 TyW2 _ HD6 Hv')) as Hcv_t.
          assert (Htv : has_type G5 (TmCons TyTwo TmTrue (TmVar 3)) TyW2) by (apply has_type_Cons; [exact Htt | exact Hv']).
          assert (Hsv' : has_type G5 (TmDyadicSucc (TmVar 3)) TyW2) by (apply has_type_DyadicSucc; exact Hv').
          assert (Hfsv : has_type G5 (TmCons TyTwo TmFalse (TmDyadicSucc (TmVar 3))) TyW2) by (apply has_type_Cons; [exact Hff | exact Hsv']).
          eapply ipv_eq_trans;
            [ exact (ipv_dadd_cong_nd G5 D6 _ _ _ _ HD6 Hbu Hbu (has_type_DyadicSucc _ _ Hcv) Hfsv
                       (ND_EqI _ _ G5 D6 TyW2 _ HD6 Hbu)
                       (ipv_eq_trans _ _ _ _ _ _ (ipv_dsucc_cong_nd G5 D6 _ _ HD6 Hcv Htv Hcv_t) (dyadic_succ_bit1_nd G5 D6 (TmVar 3) HD6 Hv'))) |].
          apply ipv_eq_sym; eapply ipv_eq_trans;
            [ exact (ipv_dsucc_cong_nd G5 D6 _ _ HD6 (has_type_DyadicAdd _ _ _ Hbu Hcv) (has_type_DyadicAdd _ _ _ Hbu Htv)
                       (ipv_dadd_cong_nd G5 D6 _ _ _ _ HD6 Hbu Hbu Hcv Htv (ND_EqI _ _ G5 D6 TyW2 _ HD6 Hbu) Hcv_t)) |];
            apply ipv_eq_sym.
          eapply ND_OrE; [apply two_exhaust_nd; [exact HD6 | exact Hb1] | |].
          -- (* b1 = ff, b2 = tt *)
             set (D7 := FmEq TyTwo (TmVar 1) TmFalse :: D6).
             assert (HD7 : Forall (wf_fm G5) D7) by (constructor; [apply WF_Eq; [exact Hb1 | exact Hff] | exact HD6]).
             assert (Hwbf1 : wf_fm G5 (FmEq TyTwo (TmVar 1) TmFalse)) by (apply WF_Eq; [exact Hb1 | exact Hff]).
             assert (Hfu : has_type G5 (TmCons TyTwo TmFalse (TmVar 0)) TyW2) by (apply has_type_Cons; [exact Hff | exact Hu']).
             pose proof (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Hb1 Hff Hu' Hu'
                           (ND_Hyp _ _ G5 D7 _ Hc5 HD7 (or_introl eq_refl)) (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hu')) as Hbu_f.
             assert (HIH7 : muIPV_nd G5 D7 (FmEq TyW2 (TmDyadicAdd (TmVar 0) (TmDyadicSucc (TmVar 3)))
                                                      (TmDyadicSucc (TmDyadicAdd (TmVar 0) (TmVar 3)))))
               by (exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf1
                            (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt2 HIH_u'))).
             eapply ipv_eq_trans;
               [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 Hbu Hfu Hfsv Hfsv Hbu_f (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hfsv)) |].
             eapply ipv_eq_trans; [exact (proj1 (dadd_cons_eqs_nd G5 D7 (TmVar 0) (TmDyadicSucc (TmVar 3)) HD7 Hu' Hsv')) |].
             eapply ipv_eq_trans;
               [ exact (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Htt Htt
                          (has_type_DyadicAdd _ _ _ Hu' Hsv') (has_type_DyadicSucc _ _ (has_type_DyadicAdd _ _ _ Hu' Hv'))
                          (ND_EqI _ _ G5 D7 TyTwo _ HD7 Htt) HIH7) |].
             apply ipv_eq_sym; eapply ipv_eq_trans;
               [ exact (ipv_dsucc_cong_nd G5 D7 _ _ HD7 (has_type_DyadicAdd _ _ _ Hbu Htv) (has_type_DyadicAdd _ _ _ Hfu Htv)
                          (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 Hbu Hfu Htv Htv Hbu_f (ND_EqI _ _ G5 D7 TyW2 _ HD7 Htv))) |].
             eapply ipv_eq_trans;
               [ exact (ipv_dsucc_cong_nd G5 D7 _ _ HD7
                          (has_type_DyadicAdd _ _ _ Hfu Htv)
                          (has_type_Cons _ _ _ _ Hff (has_type_DyadicSucc _ _ (has_type_DyadicAdd _ _ _ Hu' Hv')))
                          (proj1 (proj2 (dadd_cons_eqs_nd G5 D7 (TmVar 0) (TmVar 3) HD7 Hu' Hv'))))
               | apply dyadic_succ_bit0_nd; [exact HD7 | apply has_type_DyadicSucc, has_type_DyadicAdd; [exact Hu' | exact Hv']] ].
          -- (* b1 = tt, b2 = tt *)
             set (D7 := FmEq TyTwo (TmVar 1) TmTrue :: D6).
             assert (HD7 : Forall (wf_fm G5) D7) by (constructor; [apply WF_Eq; [exact Hb1 | exact Htt] | exact HD6]).
             assert (Hwbt1 : wf_fm G5 (FmEq TyTwo (TmVar 1) TmTrue)) by (apply WF_Eq; [exact Hb1 | exact Htt]).
             assert (Htu : has_type G5 (TmCons TyTwo TmTrue (TmVar 0)) TyW2) by (apply has_type_Cons; [exact Htt | exact Hu']).
             pose proof (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Hb1 Htt Hu' Hu'
                           (ND_Hyp _ _ G5 D7 _ Hc5 HD7 (or_introl eq_refl)) (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hu')) as Hbu_t.
             assert (HIH7 : muIPV_nd G5 D7 (FmEq TyW2 (TmDyadicAdd (TmVar 0) (TmDyadicSucc (TmVar 3)))
                                                      (TmDyadicSucc (TmDyadicAdd (TmVar 0) (TmVar 3)))))
               by (exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt1
                            (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt2 HIH_u'))).
             eapply ipv_eq_trans;
               [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 Hbu Htu Hfsv Hfsv Hbu_t (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hfsv)) |].
             eapply ipv_eq_trans; [exact (proj1 (proj2 (proj2 (dadd_cons_eqs_nd G5 D7 (TmVar 0) (TmDyadicSucc (TmVar 3)) HD7 Hu' Hsv')))) |].
             eapply ipv_eq_trans;
               [ exact (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Hff Hff
                          (has_type_DyadicSucc _ _ (has_type_DyadicAdd _ _ _ Hu' Hsv'))
                          (has_type_DyadicSucc _ _ (has_type_DyadicSucc _ _ (has_type_DyadicAdd _ _ _ Hu' Hv')))
                          (ND_EqI _ _ G5 D7 TyTwo _ HD7 Hff)
                          (ipv_dsucc_cong_nd G5 D7 _ _ HD7
                             (has_type_DyadicAdd _ _ _ Hu' Hsv')
                             (has_type_DyadicSucc _ _ (has_type_DyadicAdd _ _ _ Hu' Hv')) HIH7)) |].
             apply ipv_eq_sym; eapply ipv_eq_trans;
               [ exact (ipv_dsucc_cong_nd G5 D7 _ _ HD7 (has_type_DyadicAdd _ _ _ Hbu Htv) (has_type_DyadicAdd _ _ _ Htu Htv)
                          (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 Hbu Htu Htv Htv Hbu_t (ND_EqI _ _ G5 D7 TyW2 _ HD7 Htv))) |].
             eapply ipv_eq_trans;
               [ exact (ipv_dsucc_cong_nd G5 D7 _ _ HD7
                          (has_type_DyadicAdd _ _ _ Htu Htv)
                          (has_type_Cons _ _ _ _ Htt (has_type_DyadicSucc _ _ (has_type_DyadicAdd _ _ _ Hu' Hv')))
                          (proj2 (proj2 (proj2 (dadd_cons_eqs_nd G5 D7 (TmVar 0) (TmVar 3) HD7 Hu' Hv')))))
               | apply dyadic_succ_bit1_nd; [exact HD7 | apply has_type_DyadicSucc, has_type_DyadicAdd; [exact Hu' | exact Hv']] ]. }
  unfold phi, U1, fm_subst0 in Hprv; rewrite fm_subst_BForallSub, !tm_subst_scons_shift in Hprv;
    cbn [fm_subst] in Hprv; rewrite !tm_subst_DyadicSucc, !tm_subst_DyadicAdd, !tm_subst_DyadicSucc in Hprv;
    cbn [tm_subst up_tm scons] in Hprv.
  pose proof (nd_bforall_sub_elim _ _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2 U U _
                HU HU Hprv (sub_refl_nd TyW2 G Delta U eq_refl HDel HU)) as Hinst.
  unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
    rewrite !tm_subst_DyadicSucc, !tm_subst_DyadicAdd, !tm_subst_DyadicSucc, !tm_subst_scons_shift in Hinst;
    cbn [tm_subst scons] in Hinst; exact Hinst.
Qed.

(** Reusable helper to apply [\mathsf{ipv\_dyadic\_ind\_Delta0\_nd}] cleanly at [w] itself *)
Lemma ipv_dyadic_ind_apply_nd : forall G Delta phi w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  wf_fm (TyW2 :: G) phi ->
  is_Delta0 phi ->
  muIPV_nd G Delta (fm_subst0 (TmNil TyTwo) phi) ->
  muIPV_nd (TyW2 :: G) (phi :: map fm_shift Delta)
    (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi) ->
  muIPV_nd G Delta (fm_subst0 w phi).
Proof.
  intros G Delta phi w HDel Hw Hwphi HD0 Hbase Hstep.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  pose proof (ipv_dyadic_ind_Delta0_nd G Delta phi w HDel Hw Hwphi HD0) as Hind.
  assert (Hstep_all : muIPV_nd G Delta
    (FmBForallDyadicLe w
      (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))).
  { apply (nd_bforall_dyadic_le_intro Intuitionistic (muPV_axiom Intuitionistic) G Delta w _ HDel Hw).
    set (D1 := FmDyadicLe (TmVar 0) (tm_shift w) :: FmPrec (TmVar 0) (tm_shift w) :: map fm_shift Delta).
    assert (HD1 : Forall (wf_fm (TyW2 :: G)) D1)
      by (constructor; [apply wf_fm_DyadicLe; [exact Hv0 | apply has_type_weaken; [reflexivity | exact Hw]] |
          constructor; [apply WF_Sub; apply (T_Norm _ _ TyW2); [exact Hv0 | apply has_type_weaken; [reflexivity | exact Hw]] |
          apply Forall_map_fm_shift; [reflexivity | exact HDel]]]).
    apply ND_ImpI; [exact Hwphi |].
    apply ND_WeakHyp with (Delta1 := phi :: map fm_shift Delta);
      [ constructor; [exact Hwphi | exact HD1]
      | intros f [-> | Hf]; [left; reflexivity | right; right; right; exact Hf]
      | exact Hstep ]. }
  pose proof (ND_ImpE _ _ _ _ _ _ Hind (ND_AndI _ _ _ _ _ _ Hbase Hstep_all)) as Hall.
  exact (nd_bforall_dyadic_le_elim Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) (fun G0 p Hp => Hp) G Delta w w phi HDel Hw Hw
           Hall (dyadic_le_refl_eq_nd G Delta w HDel Hw)).
Qed.

Lemma dadd_succ_l_nd : forall G Delta u v,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd (TmDyadicSucc u) v) (TmDyadicSucc (TmDyadicAdd u v))).
Proof.
  intros G Delta u v HDel Hu Hv; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (u1 := tm_shift u); assert (Hu1 : has_type (TyW2 :: G) u1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hu]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmEq TyW2 (TmDyadicAdd (TmDyadicSucc u1) (TmVar 0)) (TmDyadicSucc (TmDyadicAdd u1 (TmVar 0)))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (unfold phi; apply WF_Eq;
          [ apply has_type_DyadicAdd; [apply has_type_DyadicSucc; exact Hu1 | exact Hv0]
          | apply has_type_DyadicSucc, has_type_DyadicAdd; [exact Hu1 | exact Hv0] ]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 v phi)).
  { apply (ipv_dyadic_ind_apply_nd G Delta phi v HDel Hv Hwphi (D0_Eq _ _ _)).
    - unfold phi, u1, fm_subst0; cbn [fm_subst];
        rewrite !tm_subst_DyadicSucc, !tm_subst_DyadicAdd, !tm_subst_DyadicSucc, !tm_subst_scons_shift, ?tm_subst_Nil;
        cbn [tm_subst scons].
      eapply ipv_eq_trans; [apply dadd_nil_r_nd; [exact HDel | apply has_type_DyadicSucc; exact Hu] |].
      apply ipv_eq_sym, ipv_dsucc_cong_nd;
        [exact HDel | apply has_type_DyadicAdd; [exact Hu | apply has_type_Nil; [reflexivity | exact Hctx]] | exact Hu | apply dadd_nil_r_nd; [exact HDel | exact Hu]].
    - set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm (TyW2 :: G)) D1)
        by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      replace (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)
        with (FmEq TyW2 (TmDyadicAdd (TmDyadicSucc u1) (TmDyadicSucc (TmVar 0)))
                        (TmDyadicSucc (TmDyadicAdd u1 (TmDyadicSucc (TmVar 0))))).
      2: { unfold phi; cbn [fm_subst]; rewrite !tm_subst_DyadicSucc, !tm_subst_DyadicAdd, !tm_subst_DyadicSucc; cbn [tm_subst scons].
           replace (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) u1) with u1
             by (symmetry; unfold u1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           reflexivity. }
      assert (HIH : muIPV_nd (TyW2 :: G) D1 phi) by (apply ND_Hyp; [exact Hc1 | exact HD1 | left; reflexivity]).
      eapply ipv_eq_trans; [apply dadd_succ_r_nd; [exact HD1 | apply has_type_DyadicSucc; exact Hu1 | exact Hv0] |].
      apply ipv_dsucc_cong_nd;
        [ exact HD1 | apply has_type_DyadicAdd; [apply has_type_DyadicSucc; exact Hu1 | exact Hv0]
        | apply has_type_DyadicAdd; [exact Hu1 | apply has_type_DyadicSucc; exact Hv0] |].
      eapply ipv_eq_trans; [exact HIH | apply ipv_eq_sym, dadd_succ_r_nd; [exact HD1 | exact Hu1 | exact Hv0]]. }
  unfold phi, u1, fm_subst0 in Hprv; cbn [fm_subst] in Hprv;
    rewrite !tm_subst_DyadicSucc, !tm_subst_DyadicAdd, !tm_subst_DyadicSucc, !tm_subst_scons_shift in Hprv;
    cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

Lemma dadd_comm_nd : forall G Delta u v,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd u v) (TmDyadicAdd v u)).
Proof.
  intros G Delta u v HDel Hu Hv; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (u1 := tm_shift u); assert (Hu1 : has_type (TyW2 :: G) u1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hu]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmEq TyW2 (TmDyadicAdd u1 (TmVar 0)) (TmDyadicAdd (TmVar 0) u1)).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (unfold phi; apply WF_Eq; [apply has_type_DyadicAdd; [exact Hu1 | exact Hv0] | apply has_type_DyadicAdd; [exact Hv0 | exact Hu1]]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 v phi)).
  { apply (ipv_dyadic_ind_apply_nd G Delta phi v HDel Hv Hwphi (D0_Eq _ _ _)).
    - unfold phi, u1, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_DyadicAdd, !tm_subst_scons_shift, ?tm_subst_Nil; cbn [tm_subst scons].
      eapply ipv_eq_trans; [apply dadd_nil_r_nd; [exact HDel | exact Hu] | apply ipv_eq_sym, dadd_nil_l_nd; [exact HDel | exact Hu]].
    - set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm (TyW2 :: G)) D1) by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      replace (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)
        with (FmEq TyW2 (TmDyadicAdd u1 (TmDyadicSucc (TmVar 0))) (TmDyadicAdd (TmDyadicSucc (TmVar 0)) u1)).
      2: { unfold phi; cbn [fm_subst]; rewrite !tm_subst_DyadicAdd; cbn [tm_subst scons].
           replace (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) u1) with u1
             by (symmetry; unfold u1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           reflexivity. }
      eapply ipv_eq_trans; [apply dadd_succ_r_nd; [exact HD1 | exact Hu1 | exact Hv0] |].
      eapply ipv_eq_trans;
        [ apply ipv_dsucc_cong_nd; [exact HD1 | apply has_type_DyadicAdd; [exact Hu1 | exact Hv0] | apply has_type_DyadicAdd; [exact Hv0 | exact Hu1] | apply ND_Hyp; [exact Hc1 | exact HD1 | left; reflexivity]]
        | apply ipv_eq_sym, dadd_succ_l_nd; [exact HD1 | exact Hv0 | exact Hu1] ]. }
  unfold phi, u1, fm_subst0 in Hprv; cbn [fm_subst] in Hprv;
    rewrite !tm_subst_DyadicAdd, !tm_subst_scons_shift in Hprv; cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

Lemma dadd_assoc_nd : forall G Delta u v c,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  has_type G c TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd (TmDyadicAdd u v) c) (TmDyadicAdd u (TmDyadicAdd v c))).
Proof.
  intros G Delta u v c HDel Hu Hv Hc; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (u1 := tm_shift u); set (v1 := tm_shift v).
  assert (Hu1 : has_type (TyW2 :: G) u1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hu]).
  assert (Hv1 : has_type (TyW2 :: G) v1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hv]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmEq TyW2 (TmDyadicAdd (TmDyadicAdd u1 v1) (TmVar 0)) (TmDyadicAdd u1 (TmDyadicAdd v1 (TmVar 0)))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (unfold phi; apply WF_Eq;
          [ apply has_type_DyadicAdd; [apply has_type_DyadicAdd; [exact Hu1 | exact Hv1] | exact Hv0]
          | apply has_type_DyadicAdd; [exact Hu1 | apply has_type_DyadicAdd; [exact Hv1 | exact Hv0]] ]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 c phi)).
  { apply (ipv_dyadic_ind_apply_nd G Delta phi c HDel Hc Hwphi (D0_Eq _ _ _)).
    - unfold phi, u1, v1, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_DyadicAdd, !tm_subst_scons_shift, ?tm_subst_Nil; cbn [tm_subst scons].
      eapply ipv_eq_trans; [apply dadd_nil_r_nd; [exact HDel | apply has_type_DyadicAdd; [exact Hu | exact Hv]] |].
      apply ipv_eq_sym; exact (ipv_dadd_cong_nd G Delta u u _ v HDel Hu Hu
                                 (has_type_DyadicAdd _ _ _ Hv (has_type_Nil G TyTwo eq_refl Hctx)) Hv
                                 (ND_EqI _ _ G Delta TyW2 u HDel Hu) (dadd_nil_r_nd G Delta v HDel Hv)).
    - set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm (TyW2 :: G)) D1) by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      replace (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)
        with (FmEq TyW2 (TmDyadicAdd (TmDyadicAdd u1 v1) (TmDyadicSucc (TmVar 0)))
                        (TmDyadicAdd u1 (TmDyadicAdd v1 (TmDyadicSucc (TmVar 0))))).
      2: { unfold phi; cbn [fm_subst]; rewrite !tm_subst_DyadicAdd; cbn [tm_subst scons].
           replace (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) u1) with u1
             by (symmetry; unfold u1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           replace (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) v1) with v1
             by (symmetry; unfold v1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           reflexivity. }
      eapply ipv_eq_trans; [apply dadd_succ_r_nd; [exact HD1 | apply has_type_DyadicAdd; [exact Hu1 | exact Hv1] | exact Hv0] |].
      eapply ipv_eq_trans;
        [ apply ipv_dsucc_cong_nd;
            [ exact HD1 | apply has_type_DyadicAdd; [apply has_type_DyadicAdd; [exact Hu1 | exact Hv1] | exact Hv0]
            | apply has_type_DyadicAdd; [exact Hu1 | apply has_type_DyadicAdd; [exact Hv1 | exact Hv0]]
            | apply ND_Hyp; [exact Hc1 | exact HD1 | left; reflexivity] ] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, dadd_succ_r_nd; [exact HD1 | exact Hu1 | apply has_type_DyadicAdd; [exact Hv1 | exact Hv0]]
        | apply ipv_dadd_cong_nd;
            [ exact HD1 | exact Hu1 | exact Hu1
            | apply has_type_DyadicSucc, has_type_DyadicAdd; [exact Hv1 | exact Hv0]
            | apply has_type_DyadicAdd; [exact Hv1 | apply has_type_DyadicSucc; exact Hv0]
            | apply ND_EqI; [exact HD1 | exact Hu1]
            | apply ipv_eq_sym, dadd_succ_r_nd; [exact HD1 | exact Hv1 | exact Hv0] ] ]. }
  unfold phi, u1, v1, fm_subst0 in Hprv; cbn [fm_subst] in Hprv;
    rewrite !tm_subst_DyadicAdd, !tm_subst_scons_shift in Hprv; cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

Lemma ipv_dyadic_le_cong_iff_nd : forall G Delta u1 u2 w1 w2,
  Forall (wf_fm G) Delta ->
  has_type G u1 TyW2 -> has_type G u2 TyW2 ->
  has_type G w1 TyW2 -> has_type G w2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 u1 u2) ->
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmIff (FmDyadicLe u1 w1) (FmDyadicLe u2 w2)).
Proof.
  intros G Delta u1 u2 w1 w2 HDel Hu1 Hu2 Hw1 Hw2 Heu Hew.
  pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hf1 : has_type (TyW2 :: G) (TmDyadicLe (TmVar 0) (tm_shift w1)) TyTwo)
    by (apply has_type_DyadicLe; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; [reflexivity | exact Hw1]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 Heu) as Hc1';
    unfold tm_subst0 in Hc1'; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hc1'; cbn [tm_subst scons] in Hc1'.
  assert (Hf2 : has_type (TyW2 :: G) (TmDyadicLe (tm_shift u2) (TmVar 0)) TyTwo)
    by (apply has_type_DyadicLe; [apply has_type_weaken; [reflexivity | exact Hu2] | apply T_Var; [exact Hc1 | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Hew) as Hc2';
    unfold tm_subst0 in Hc2'; rewrite !tm_subst_DyadicLe, !tm_subst_scons_shift in Hc2'; cbn [tm_subst scons] in Hc2'.
  pose proof (ipv_eq_trans _ _ _ _ _ _ Hc1' Hc2') as Hle_eq.
  apply ND_AndI.
  - apply ND_ImpI; [apply wf_fm_DyadicLe; [exact Hu1 | exact Hw1] |].
    set (D1 := FmDyadicLe u1 w1 :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_DyadicLe; [exact Hu1 | exact Hw1] | exact HDel]).
    eapply ipv_eq_trans;
      [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply wf_fm_DyadicLe; [exact Hu1 | exact Hw1] | exact Hle_eq]
      | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] ].
  - apply ND_ImpI; [apply wf_fm_DyadicLe; [exact Hu2 | exact Hw2] |].
    set (D1 := FmDyadicLe u2 w2 :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_DyadicLe; [exact Hu2 | exact Hw2] | exact HDel]).
    eapply ipv_eq_trans;
      [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply wf_fm_DyadicLe; [exact Hu2 | exact Hw2] | exact Hle_eq]
      | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] ].
Qed.

Lemma nd_iff_trans_local : forall G Delta A B C,
  muIPV_nd G Delta (FmIff A B) ->
  muIPV_nd G Delta (FmIff B C) ->
  muIPV_nd G Delta (FmIff A C).
Proof. exact ipv_iff_trans_nd. Qed.

Lemma nd_iff_sym_local : forall G Delta A B,
  muIPV_nd G Delta (FmIff A B) ->
  muIPV_nd G Delta (FmIff B A).
Proof.
  intros G Delta A B HAB.
  exact (ND_AndI _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ HAB) (ND_AndE1 _ _ _ _ _ _ HAB)).
Qed.

Lemma dadd_le_mono_r_iff_nd : forall G Delta u1 u2 c,
  Forall (wf_fm G) Delta ->
  has_type G u1 TyW2 ->
  has_type G u2 TyW2 ->
  has_type G c TyW2 ->
  muIPV_nd G Delta (FmIff (FmDyadicLe u1 u2) (FmDyadicLe (TmDyadicAdd u1 c) (TmDyadicAdd u2 c))).
Proof.
  intros G Delta u1 u2 c HDel Hu1 Hu2 Hc; pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (u1_1 := tm_shift u1); set (u2_1 := tm_shift u2).
  assert (Hu1_1 : has_type (TyW2 :: G) u1_1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hu1]).
  assert (Hu2_1 : has_type (TyW2 :: G) u2_1 TyW2) by (apply has_type_weaken; [reflexivity | exact Hu2]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmIff (FmDyadicLe u1_1 u2_1) (FmDyadicLe (TmDyadicAdd u1_1 (TmVar 0)) (TmDyadicAdd u2_1 (TmVar 0)))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (unfold phi, FmIff; apply WF_And; apply WF_Imp;
          try (apply wf_fm_DyadicLe; [exact Hu1_1 | exact Hu2_1]);
          (apply wf_fm_DyadicLe; apply has_type_DyadicAdd; [exact Hu1_1 | exact Hv0 | exact Hu2_1 | exact Hv0])).
  assert (HD0phi : is_Delta0 phi)
    by (unfold phi, FmIff, FmDyadicLe; apply D0_And; apply D0_Imp; apply D0_Eq).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 c phi)).
  { apply (ipv_dyadic_ind_apply_nd G Delta phi c HDel Hc Hwphi HD0phi).
    - unfold phi, u1_1, u2_1, fm_subst0, FmIff, FmDyadicLe; cbn [fm_subst];
        rewrite !tm_subst_DyadicLe, !tm_subst_DyadicAdd, !tm_subst_scons_shift, ?tm_subst_True, ?tm_subst_Nil;
        cbn [tm_subst scons].
      apply nd_iff_sym_local, ipv_dyadic_le_cong_iff_nd;
        [ exact HDel
        | apply has_type_DyadicAdd; [exact Hu1 | apply has_type_Nil; [reflexivity | exact Hctx]] | exact Hu1
        | apply has_type_DyadicAdd; [exact Hu2 | apply has_type_Nil; [reflexivity | exact Hctx]] | exact Hu2
        | apply dadd_nil_r_nd; [exact HDel | exact Hu1]
        | apply dadd_nil_r_nd; [exact HDel | exact Hu2] ].
    - set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm (TyW2 :: G)) D1) by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      replace (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)
        with (FmIff (FmDyadicLe u1_1 u2_1)
                    (FmDyadicLe (TmDyadicAdd u1_1 (TmDyadicSucc (TmVar 0)))
                                (TmDyadicAdd u2_1 (TmDyadicSucc (TmVar 0))))).
      2: { unfold phi, FmIff, FmDyadicLe; cbn [fm_subst];
           rewrite !tm_subst_DyadicLe, !tm_subst_DyadicAdd, ?tm_subst_True; cbn [tm_subst scons].
           replace (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) u1_1) with u1_1
             by (symmetry; unfold u1_1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           replace (tm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) u2_1) with u2_1
             by (symmetry; unfold u2_1, tm_shift; rewrite tm_subst_ren, tm_ren_as_subst; reflexivity).
           reflexivity. }
      eapply nd_iff_trans_local; [apply ND_Hyp; [exact Hc1 | exact HD1 | left; reflexivity] |].
      eapply nd_iff_trans_local;
        [ apply nd_iff_sym_local, dyadic_succ_mono_iff_nd;
            [ exact HD1 | apply has_type_DyadicAdd; [exact Hu1_1 | exact Hv0] | apply has_type_DyadicAdd; [exact Hu2_1 | exact Hv0] ] |].
      apply ipv_dyadic_le_cong_iff_nd;
        [ exact HD1
        | apply has_type_DyadicSucc, has_type_DyadicAdd; [exact Hu1_1 | exact Hv0]
        | apply has_type_DyadicAdd; [exact Hu1_1 | apply has_type_DyadicSucc; exact Hv0]
        | apply has_type_DyadicSucc, has_type_DyadicAdd; [exact Hu2_1 | exact Hv0]
        | apply has_type_DyadicAdd; [exact Hu2_1 | apply has_type_DyadicSucc; exact Hv0]
        | apply ipv_eq_sym, dadd_succ_r_nd; [exact HD1 | exact Hu1_1 | exact Hv0]
        | apply ipv_eq_sym, dadd_succ_r_nd; [exact HD1 | exact Hu2_1 | exact Hv0] ]. }
  unfold phi, u1_1, u2_1, FmIff, FmDyadicLe, fm_subst0 in Hprv; cbn [fm_subst] in Hprv;
    rewrite !tm_subst_DyadicLe, !tm_subst_DyadicAdd, !tm_subst_scons_shift, ?tm_subst_True in Hprv;
    cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

Lemma dadd_cancel_r_nd : forall G Delta u1 u2 c,
  Forall (wf_fm G) Delta ->
  has_type G u1 TyW2 ->
  has_type G u2 TyW2 ->
  has_type G c TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd u1 c) (TmDyadicAdd u2 c)) ->
  muIPV_nd G Delta (FmEq TyW2 u1 u2).
Proof.
  intros G Delta u1 u2 c HDel Hu1 Hu2 Hc Heq.
  pose proof (dyadic_le_of_eq_nd G Delta _ _ HDel (has_type_DyadicAdd _ _ _ Hu1 Hc) (has_type_DyadicAdd _ _ _ Hu2 Hc) Heq) as Hle12.
  pose proof (dyadic_le_of_eq_nd G Delta _ _ HDel (has_type_DyadicAdd _ _ _ Hu2 Hc) (has_type_DyadicAdd _ _ _ Hu1 Hc) (ipv_eq_sym _ _ _ _ _ Heq)) as Hle21.
  pose proof (nd_iff_r _ _ _ _ _ _ (dadd_le_mono_r_iff_nd G Delta u1 u2 c HDel Hu1 Hu2 Hc) Hle12) as H12.
  pose proof (nd_iff_r _ _ _ _ _ _ (dadd_le_mono_r_iff_nd G Delta u2 u1 c HDel Hu2 Hu1 Hc) Hle21) as H21.
  exact (dyadic_le_antisym_nd G Delta u1 u2 HDel Hu1 Hu2 H12 H21).
Qed.

Lemma dadd_le_self_r_nd : forall G Delta u c,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G c TyW2 ->
  muIPV_nd G Delta (FmDyadicLe u (TmDyadicAdd u c)).
Proof.
  intros G Delta u c HDel Hu Hc; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  pose proof (nd_iff_l _ _ _ _ _ _ (dadd_le_mono_r_iff_nd G Delta (TmNil TyTwo) c u HDel Hnil Hc Hu)
                (dyadic_le_nil_l_eq_nd G Delta c HDel Hc)) as H1.
  pose proof (ipv_dyadic_le_cong_iff_nd G Delta _ u _ (TmDyadicAdd u c) HDel
                (has_type_DyadicAdd _ _ _ Hnil Hu) Hu
                (has_type_DyadicAdd _ _ _ Hc Hu) (has_type_DyadicAdd _ _ _ Hu Hc)
                (dadd_nil_l_nd G Delta u HDel Hu) (dadd_comm_nd G Delta c u HDel Hc Hu)) as H2.
  exact (nd_iff_l _ _ _ _ _ _ H2 H1).
Qed.

(* ========================================================================= *)
(** ** Part 5: Aligned Truncated Subtraction [\mathsf{TmDyadicSub}] & Cancellation *)
(* ========================================================================= *)

Definition dsub_cc : tm :=
  (* [TyTwo; TyTwo; TyW2]: b2 = 0, b1 = 1, r = 2 *)
  TmIfB (TmVar 1)
    (TmIfB (TmVar 0)
      (TmDoubleW2 (TmVar 2))
      (TmCons TyTwo TmFalse (TmVar 2)))
    (TmIfB (TmVar 0)
      (TmCons TyTwo TmFalse (TmPredW2 (TmVar 2)))
      (TmDoubleW2 (TmVar 2))).

Definition dsub_comb : tm :=
  mk_opt2_comb
    (TmNil TyTwo)
    (TmNil TyTwo)
    (TmCons TyTwo (TmVar 0) (TmVar 1))
    dsub_cc.

Definition TmDyadicSub (w u : tm) : tm :=
  TmAlignedW2 dsub_comb w u.

Lemma has_type_dsub_cc : has_type [TyTwo; TyTwo; TyW2] dsub_cc TyW2.
Proof.
  unfold dsub_cc; apply has_type_IfB; [apply T_Var; reflexivity | |];
    (apply has_type_IfB; [apply T_Var; reflexivity | |]);
    [ apply has_type_DoubleW2; apply T_Var; reflexivity
    | apply has_type_Cons; [apply has_type_False; reflexivity | apply T_Var; reflexivity]
    | apply has_type_Cons; [apply has_type_False; reflexivity | apply has_type_PredW2, T_Var; reflexivity]
    | apply has_type_DoubleW2; apply T_Var; reflexivity ].
Qed.

Lemma has_type_dsub_comb : has_type [TyW2; TyOptBit; TyOptBit] dsub_comb TyW2.
Proof.
  apply has_type_mk_opt2_comb.
  - apply has_type_Nil; reflexivity.
  - apply has_type_Nil; reflexivity.
  - apply has_type_Cons; apply T_Var; reflexivity.
  - exact has_type_dsub_cc.
Qed.

Lemma has_type_DyadicSub : forall G w u,
  has_type G w TyW2 ->
  has_type G u TyW2 ->
  has_type G (TmDyadicSub w u) TyW2.
Proof.
  intros G w u Hw Hu; apply has_type_AlignedW2; [exact has_type_dsub_comb | exact Hw | exact Hu].
Qed.

Lemma tm_ren_DyadicSub : forall xi w u,
  tm_ren xi (TmDyadicSub w u) = TmDyadicSub (tm_ren xi w) (tm_ren xi u).
Proof. intros xi w u; apply (tm_ren_AlignedW2 dsub_comb xi w u has_type_dsub_comb). Qed.

Lemma tm_subst_DyadicSub : forall sig w u,
  tm_subst sig (TmDyadicSub w u) = TmDyadicSub (tm_subst sig w) (tm_subst sig u).
Proof. intros sig w u; apply (tm_subst_AlignedW2 dsub_comb sig w u has_type_dsub_comb). Qed.

Lemma ipv_dsub_cong_nd : forall G Delta w1 w2 u1 u2,
  Forall (wf_fm G) Delta ->
  has_type G w1 TyW2 -> has_type G w2 TyW2 ->
  has_type G u1 TyW2 -> has_type G u2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyW2 u1 u2) ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicSub w1 u1) (TmDyadicSub w2 u2)).
Proof.
  intros G Delta w1 w2 u1 u2 HDel Hw1 Hw2 Hu1 Hu2 Hew Heu.
  pose proof (has_type_wf_ctx _ _ _ Hw1) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hf1 : has_type (TyW2 :: G) (TmDyadicSub (TmVar 0) (tm_shift u1)) TyW2)
    by (apply has_type_DyadicSub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; [reflexivity | exact Hu1]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 Hew) as Hc1';
    unfold tm_subst0 in Hc1'; rewrite !tm_subst_DyadicSub, !tm_subst_scons_shift in Hc1'; cbn [tm_subst scons] in Hc1'.
  assert (Hf2 : has_type (TyW2 :: G) (TmDyadicSub (tm_shift w2) (TmVar 0)) TyW2)
    by (apply has_type_DyadicSub; [apply has_type_weaken; [reflexivity | exact Hw2] | apply T_Var; [exact Hc1 | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Heu) as Hc2';
    unfold tm_subst0 in Hc2'; rewrite !tm_subst_DyadicSub, !tm_subst_scons_shift in Hc2'; cbn [tm_subst scons] in Hc2'.
  exact (ipv_eq_trans _ _ _ _ _ _ Hc1' Hc2').
Qed.

Lemma dsub_comb_empty_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta
    (FmEq TyW2 (comb_ap3 dsub_comb (TmInl TyOne TyTwo TmUnit) (TmInl TyOne TyTwo TmUnit) (TmNil TyTwo))
               (TmNil TyTwo)).
Proof.
  intros G Delta Hctx HDel.
  pose proof (mk_opt2_comb_nn_nd (TmNil TyTwo) (TmNil TyTwo) (TmCons TyTwo (TmVar 0) (TmVar 1)) dsub_cc
                (has_type_Nil [TyW2] TyTwo eq_refl eq_refl)
                (has_type_Nil [TyTwo; TyW2] TyTwo eq_refl eq_refl)
                (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
                has_type_dsub_cc G Delta (TmNil TyTwo) HDel (has_type_Nil G TyTwo eq_refl Hctx)) as H.
  rewrite ?tm_subst_Nil in H; exact H.
Qed.

Lemma dsub_comb_norm_nd : forall G Delta ou ov r,
  Forall (wf_fm G) Delta ->
  has_type G ou TyOptBit ->
  has_type G ov TyOptBit ->
  has_type G r TyW2 ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (comb_ap3 dsub_comb ou ov r)) (Nat.iter 12 TmSucc (TmNorm r))).
Proof.
  apply (mk_opt2_comb_norm_nd
           (TmNil TyTwo) (TmNil TyTwo) (TmCons TyTwo (TmVar 0) (TmVar 1)) dsub_cc
           (has_type_Nil [TyW2] TyTwo eq_refl eq_refl)
           (has_type_Nil [TyTwo; TyW2] TyTwo eq_refl eq_refl)
           (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
           has_type_dsub_cc).
  - intros G Delta r HDel Hr; rewrite ?tm_subst_Nil.
    eapply ipv_sub_trans; [eapply ipv_norm_mono; apply nil_sub_list_nd; [reflexivity | exact HDel | exact Hr] |].
    apply (iter_succ_le_step_nd 0 12); [lia | exact HDel | apply (T_Norm _ _ TyW2); exact Hr].
  - intros G Delta b2 r HDel Hb2 Hr; rewrite ?tm_subst_Nil.
    eapply ipv_sub_trans; [eapply ipv_norm_mono; apply nil_sub_list_nd; [reflexivity | exact HDel | exact Hr] |].
    apply (iter_succ_le_step_nd 0 12); [lia | exact HDel | apply (T_Norm _ _ TyW2); exact Hr].
  - intros G Delta b1 r HDel Hb1 Hr; rewrite !tm_subst_Cons; cbn [tm_subst scons].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_cons_any_bit_eq_nd; [exact HDel | exact Hb1 | exact Hr] |].
    apply (iter_succ_le_step_nd 5 12); [lia | exact HDel | apply (T_Norm _ _ TyW2); exact Hr].
  - intros G Delta b1 b2 r HDel Hb1 Hb2 Hr; pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    unfold dsub_cc; rewrite !tm_subst_IfB, !tm_subst_DoubleW2, !tm_subst_Cons, ?tm_subst_False, !tm_subst_PredW2; cbn [tm_subst scons].
    assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
    assert (Hpr : has_type G (TmPredW2 r) TyW2) by (apply has_type_PredW2; exact Hr).
    assert (Hdr : has_type G (TmDoubleW2 r) TyW2) by (apply has_type_DoubleW2; exact Hr).
    assert (HB : has_type G (Nat.iter 12 TmSucc (TmNorm r)) TyN1) by (apply has_type_iter_Succ, (T_Norm _ _ TyW2); exact Hr).
    assert (Hdbl : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmDoubleW2 r)) (Nat.iter 12 TmSucc (TmNorm r))))
      by (eapply ipv_sub_trans; [apply double_W2_norm_le_nd; [exact HDel | exact Hr] | apply (iter_succ_le_step_nd 5 12); [lia | exact HDel | apply (T_Norm _ _ TyW2); exact Hr]]).
    assert (Hcr : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmFalse r)) (Nat.iter 12 TmSucc (TmNorm r))))
      by (eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_cons_any_bit_eq_nd; [exact HDel | exact Hff | exact Hr] | apply (iter_succ_le_step_nd 5 12); [lia | exact HDel | apply (T_Norm _ _ TyW2); exact Hr]]).
    assert (Hcpr : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmFalse (TmPredW2 r))) (Nat.iter 12 TmSucc (TmNorm r))))
      by (eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_cons_any_bit_eq_nd; [exact HDel | exact Hff | exact Hpr] |
            eapply ipv_sub_trans; [do 5 apply ipv_succ_mono; apply pred_W2_norm_le_nd; [exact HDel | exact Hr] | apply (iter_succ_le_step_nd 5 12); [lia | exact HDel | apply (T_Norm _ _ TyW2); exact Hr]]]).
    eapply ifB_norm_le_nd;
      [ exact HDel | exact Hb1
      | apply has_type_IfB; [exact Hb2 | exact Hdr | apply has_type_Cons; [exact Hff | exact Hr]]
      | apply has_type_IfB; [exact Hb2 | apply has_type_Cons; [exact Hff | exact Hpr] | exact Hdr]
      | exact HB
      | eapply ifB_norm_le_nd; [exact HDel | exact Hb2 | exact Hdr | apply has_type_Cons; [exact Hff | exact Hr] | exact HB | exact Hdbl | exact Hcr]
      | eapply ifB_norm_le_nd; [exact HDel | exact Hb2 | apply has_type_Cons; [exact Hff | exact Hpr] | exact Hdr | exact HB | exact Hcpr | exact Hdbl] ].
Qed.

Lemma dsub_nil_l_nd : forall G Delta u,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicSub (TmNil TyTwo) u) (TmNil TyTwo)).
Proof.
  intros G Delta u HDel Hu; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  set (Goal := FmEq TyW2 (TmDyadicSub (TmNil TyTwo) u) (TmNil TyTwo)).
  assert (HwGoal : wf_fm G Goal) by (apply WF_Eq; [apply has_type_DyadicSub; [exact Hnil | exact Hu] | exact Hnil]).
  apply (ipv_list_exhaust_nd G Delta TyTwo u Goal eq_refl HDel Hu HwGoal).
  - set (D1 := FmEq TyW2 u (TmNil TyTwo) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hu | exact Hnil] | exact HDel]).
    unfold Goal; eapply ipv_eq_trans;
      [ exact (ipv_dsub_cong_nd G D1 _ _ u _ HD1 Hnil Hnil Hu Hnil
                 (ND_EqI _ _ G D1 TyW2 _ HD1 Hnil) (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl)))
      | exact (aligned_W2_nil_nil_nd dsub_comb has_type_dsub_comb G D1 Hctx HD1) ].
  - set (G2 := TyW2 :: TyTwo :: G).
    assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
    set (u2 := tm_shift (tm_shift u)); assert (Hu2 : has_type G2 u2 TyW2) by (do 2 (apply has_type_weaken; [reflexivity |]); exact Hu).
    assert (Hb2 : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hu' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hnil2 : has_type G2 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hc2]).
    set (D2 := FmEq TyW2 u2 (TmCons TyTwo (TmVar 1) (TmVar 0))
               :: FmSub TyTwo TyW2 (TmVar 1) u2 :: FmSub TyW2 TyW2 (TmVar 0) u2
               :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Eq; [exact Hu2 | apply has_type_Cons; [exact Hb2 | exact Hu']] |
          constructor; [apply WF_Sub; [exact Hb2 | exact Hu2] |
          constructor; [apply WF_Sub; [exact Hu' | exact Hu2] |
          apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]]]]).
    unfold Goal, fm_shift; cbn [fm_ren tm_ren]; rewrite !tm_ren_DyadicSub, ?tm_ren_Nil; fold u2.
    eapply ipv_eq_trans;
      [ exact (ipv_dsub_cong_nd G2 D2 _ _ u2 _ HD2 Hnil2 Hnil2 Hu2 (has_type_Cons _ _ _ _ Hb2 Hu')
                 (ND_EqI _ _ G2 D2 TyW2 _ HD2 Hnil2) (ND_Hyp _ _ G2 D2 _ Hc2 HD2 (or_introl eq_refl))) |].
    eapply ipv_eq_trans;
      [ exact (aligned_W2_nil_cons_nd dsub_comb has_type_dsub_comb dsub_comb_norm_nd G2 D2 (TmVar 1) (TmVar 0) HD2 Hb2 Hu') |].
    pose proof (mk_opt2_comb_nc_nd (TmNil TyTwo) (TmNil TyTwo) (TmCons TyTwo (TmVar 0) (TmVar 1)) dsub_cc
                  (has_type_Nil [TyW2] TyTwo eq_refl eq_refl)
                  (has_type_Nil [TyTwo; TyW2] TyTwo eq_refl eq_refl)
                  (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
                  has_type_dsub_cc G2 D2 (TmVar 1) (TmDyadicSub (TmNil TyTwo) (TmVar 0))
                  HD2 Hb2 (has_type_DyadicSub _ _ _ Hnil2 Hu')) as H;
      rewrite ?tm_subst_Nil in H; exact H.
Qed.

Lemma dsub_cons_nil_nd : forall G Delta b1 w',
  Forall (wf_fm G) Delta ->
  has_type G b1 TyTwo ->
  has_type G w' TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmDyadicSub (TmCons TyTwo b1 w') (TmNil TyTwo))
               (TmCons TyTwo b1 (TmDyadicSub w' (TmNil TyTwo)))).
Proof.
  intros G Delta b1 w' HDel Hb1 Hw'; pose proof (has_type_wf_ctx _ _ _ Hb1) as Hctx.
  pose proof (aligned_W2_cons_nil_nd dsub_comb has_type_dsub_comb dsub_comb_norm_nd G Delta b1 w' HDel Hb1 Hw') as H1.
  pose proof (mk_opt2_comb_cn_nd (TmNil TyTwo) (TmNil TyTwo) (TmCons TyTwo (TmVar 0) (TmVar 1)) dsub_cc
                (has_type_Nil [TyW2] TyTwo eq_refl eq_refl)
                (has_type_Nil [TyTwo; TyW2] TyTwo eq_refl eq_refl)
                (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
                has_type_dsub_cc G Delta b1 (TmDyadicSub w' (TmNil TyTwo))
                HDel Hb1 (has_type_DyadicSub _ _ _ Hw' (has_type_Nil G TyTwo eq_refl Hctx))) as H2;
    rewrite !tm_subst_Cons in H2; cbn [tm_subst scons] in H2.
  exact (ipv_eq_trans _ _ _ _ _ _ H1 H2).
Qed.

Lemma dsub_cons_eqs_nd : forall G Delta w' u',
  Forall (wf_fm G) Delta ->
  has_type G w' TyW2 ->
  has_type G u' TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicSub (TmCons TyTwo TmFalse w') (TmCons TyTwo TmFalse u'))
                              (TmDoubleW2 (TmDyadicSub w' u'))) /\
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicSub (TmCons TyTwo TmTrue w') (TmCons TyTwo TmTrue u'))
                              (TmDoubleW2 (TmDyadicSub w' u'))) /\
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicSub (TmCons TyTwo TmTrue w') (TmCons TyTwo TmFalse u'))
                              (TmCons TyTwo TmFalse (TmDyadicSub w' u'))) /\
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicSub (TmCons TyTwo TmFalse w') (TmCons TyTwo TmTrue u'))
                              (TmCons TyTwo TmFalse (TmPredW2 (TmDyadicSub w' u')))).
Proof.
  intros G Delta w' u' HDel Hw' Hu'; pose proof (has_type_wf_ctx _ _ _ Hw') as Hctx.
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  set (r := TmDyadicSub w' u'); assert (Hr : has_type G r TyW2) by (apply has_type_DyadicSub; [exact Hw' | exact Hu']).
  assert (Hdr : has_type G (TmDoubleW2 r) TyW2) by (apply has_type_DoubleW2; exact Hr).
  assert (Hfr : has_type G (TmCons TyTwo TmFalse r) TyW2) by (apply has_type_Cons; [exact Hff | exact Hr]).
  assert (Hfpr : has_type G (TmCons TyTwo TmFalse (TmPredW2 r)) TyW2) by (apply has_type_Cons; [exact Hff | apply has_type_PredW2; exact Hr]).
  assert (Hraw : forall b1 b2 (Hb1 : has_type G b1 TyTwo) (Hb2 : has_type G b2 TyTwo),
    muIPV_nd G Delta
      (FmEq TyW2 (TmDyadicSub (TmCons TyTwo b1 w') (TmCons TyTwo b2 u'))
        (TmIfB b1 (TmIfB b2 (TmDoubleW2 r) (TmCons TyTwo TmFalse r))
                  (TmIfB b2 (TmCons TyTwo TmFalse (TmPredW2 r)) (TmDoubleW2 r))))).
  { intros b1 b2 Hb1 Hb2.
    pose proof (aligned_W2_cons_cons_nd dsub_comb has_type_dsub_comb dsub_comb_empty_nd dsub_comb_norm_nd
                  G Delta b1 w' b2 u' HDel Hb1 Hw' Hb2 Hu') as H1.
    pose proof (mk_opt2_comb_cc_nd (TmNil TyTwo) (TmNil TyTwo) (TmCons TyTwo (TmVar 0) (TmVar 1)) dsub_cc
                  (has_type_Nil [TyW2] TyTwo eq_refl eq_refl)
                  (has_type_Nil [TyTwo; TyW2] TyTwo eq_refl eq_refl)
                  (has_type_Cons [TyTwo; TyW2] TyTwo _ _ (T_Var [TyTwo; TyW2] 0 TyTwo eq_refl eq_refl) (T_Var [TyTwo; TyW2] 1 TyW2 eq_refl eq_refl))
                  has_type_dsub_cc G Delta b1 b2 r HDel Hb1 Hb2 Hr) as H2;
      unfold dsub_cc in H2; rewrite !tm_subst_IfB, !tm_subst_DoubleW2, !tm_subst_Cons, ?tm_subst_False, !tm_subst_PredW2 in H2;
      cbn [tm_subst scons] in H2.
    exact (ipv_eq_trans _ _ _ _ _ _ H1 H2). }
  repeat split.
  - eapply ipv_eq_trans; [exact (Hraw TmFalse TmFalse Hff Hff) |].
    eapply ipv_eq_trans;
      [ apply ifB_false_nd; [exact HDel | apply has_type_IfB; [exact Hff | exact Hdr | exact Hfr] | apply has_type_IfB; [exact Hff | exact Hfpr | exact Hdr]]
      | apply ifB_false_nd; [exact HDel | exact Hfpr | exact Hdr] ].
  - eapply ipv_eq_trans; [exact (Hraw TmTrue TmTrue Htt Htt) |].
    eapply ipv_eq_trans;
      [ apply ifB_true_nd; [exact HDel | apply has_type_IfB; [exact Htt | exact Hdr | exact Hfr] | apply has_type_IfB; [exact Htt | exact Hfpr | exact Hdr]]
      | apply ifB_true_nd; [exact HDel | exact Hdr | exact Hfr] ].
  - eapply ipv_eq_trans; [exact (Hraw TmTrue TmFalse Htt Hff) |].
    eapply ipv_eq_trans;
      [ apply ifB_true_nd; [exact HDel | apply has_type_IfB; [exact Hff | exact Hdr | exact Hfr] | apply has_type_IfB; [exact Hff | exact Hfpr | exact Hdr]]
      | apply ifB_false_nd; [exact HDel | exact Hdr | exact Hfr] ].
  - eapply ipv_eq_trans; [exact (Hraw TmFalse TmTrue Hff Htt) |].
    eapply ipv_eq_trans;
      [ apply ifB_false_nd; [exact HDel | apply has_type_IfB; [exact Htt | exact Hdr | exact Hfr] | apply has_type_IfB; [exact Htt | exact Hfpr | exact Hdr]]
      | apply ifB_true_nd; [exact HDel | exact Hfpr | exact Hdr] ].
Qed.

Local Opaque TmDyadicSub.

(** Unconditional doubling-addition identity: [\mathsf{TmDoubleW2}(r) + (b :: u') = b :: (r + u')]! *)
Lemma double_W2_add_cons_nd : forall G Delta r b u',
  Forall (wf_fm G) Delta ->
  has_type G r TyW2 ->
  has_type G b TyTwo ->
  has_type G u' TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmDyadicAdd (TmDoubleW2 r) (TmCons TyTwo b u'))
               (TmCons TyTwo b (TmDyadicAdd r u'))).
Proof.
  intros G Delta r b u' HDel Hr Hb Hu'; pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
  assert (Hbu : has_type G (TmCons TyTwo b u') TyW2) by (apply has_type_Cons; [exact Hb | exact Hu']).
  set (Goal := FmEq TyW2 (TmDyadicAdd (TmDoubleW2 r) (TmCons TyTwo b u'))
                         (TmCons TyTwo b (TmDyadicAdd r u'))).
  assert (HwGoal : wf_fm G Goal)
    by (apply WF_Eq;
          [ apply has_type_DyadicAdd; [apply has_type_DoubleW2; exact Hr | exact Hbu]
          | apply has_type_Cons; [exact Hb | apply has_type_DyadicAdd; [exact Hr | exact Hu']] ]).
  apply (ipv_list_exhaust_nd G Delta TyTwo r Goal eq_refl HDel Hr HwGoal).
  - (* r = [] *)
    set (D1 := FmEq TyW2 r (TmNil TyTwo) :: Delta).
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hr | exact Hnil] | exact HDel]).
    assert (Her : muIPV_nd G D1 (FmEq TyW2 r (TmNil TyTwo))) by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    assert (Hfd : has_type (TyW2 :: G) (TmDoubleW2 (TmVar 0)) TyW2)
      by (apply has_type_DoubleW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hfd Her) as Hd1;
      unfold tm_subst0 in Hd1; rewrite !tm_subst_DoubleW2 in Hd1; cbn [tm_subst scons] in Hd1; rewrite ?tm_subst_Nil in Hd1.
    unfold Goal.
    eapply ipv_eq_trans;
      [ exact (ipv_dadd_cong_nd G D1 _ _ _ _ HD1 (has_type_DoubleW2 _ _ Hr) Hnil Hbu Hbu
                 (ipv_eq_trans _ _ _ _ _ _ Hd1 (double_W2_nil_nd G D1 Hctx HD1)) (ND_EqI _ _ G D1 TyW2 _ HD1 Hbu)) |].
    eapply ipv_eq_trans; [apply dadd_nil_l_nd; [exact HD1 | exact Hbu] |].
    apply ipv_eq_sym; apply ipv_cons_cong_W2_nd;
      [ exact HD1 | exact Hb | exact Hb | apply has_type_DyadicAdd; [exact Hr | exact Hu'] | exact Hu'
      | apply ND_EqI; [exact HD1 | exact Hb]
      | eapply ipv_eq_trans;
          [ exact (ipv_dadd_cong_nd G D1 _ _ _ _ HD1 Hr Hnil Hu' Hu' Her (ND_EqI _ _ G D1 TyW2 _ HD1 Hu'))
          | apply dadd_nil_l_nd; [exact HD1 | exact Hu'] ] ].
  - (* r = c :: r' in G2 := TyW2 :: TyTwo :: G *)
    set (G2 := TyW2 :: TyTwo :: G).
    assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
    set (r2 := tm_shift (tm_shift r)); set (b2 := tm_shift (tm_shift b)); set (u'2 := tm_shift (tm_shift u')).
    assert (Hr2 : has_type G2 r2 TyW2) by (do 2 (apply has_type_weaken; [reflexivity |]); exact Hr).
    assert (Hb2 : has_type G2 b2 TyTwo) by (do 2 (apply has_type_weaken; [reflexivity |]); exact Hb).
    assert (Hu'2 : has_type G2 u'2 TyW2) by (do 2 (apply has_type_weaken; [reflexivity |]); exact Hu').
    assert (Hc0 : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hr' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Htt : has_type G2 TmTrue TyTwo) by (apply has_type_True; exact Hc2).
    assert (Hff : has_type G2 TmFalse TyTwo) by (apply has_type_False; exact Hc2).
    set (D2 := FmEq TyW2 r2 (TmCons TyTwo (TmVar 1) (TmVar 0))
               :: FmSub TyTwo TyW2 (TmVar 1) r2 :: FmSub TyW2 TyW2 (TmVar 0) r2
               :: map fm_shift (map fm_shift Delta)).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Eq; [exact Hr2 | apply has_type_Cons; [exact Hc0 | exact Hr']] |
          constructor; [apply WF_Sub; [exact Hc0 | exact Hr2] |
          constructor; [apply WF_Sub; [exact Hr' | exact Hr2] |
          apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]]]]).
    unfold Goal, fm_shift; cbn [fm_ren tm_ren];
      rewrite ?tm_ren_Cons, !tm_ren_DyadicAdd, !tm_ren_DoubleW2; fold r2 b2 u'2.
    assert (Her : muIPV_nd G2 D2 (FmEq TyW2 r2 (TmCons TyTwo (TmVar 1) (TmVar 0))))
      by (apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity]).
    assert (Hr_neq : muIPV_nd G2 D2 (FmNot (FmEq TyW2 r2 (TmNil TyTwo)))).
    { apply ND_ImpI; [apply WF_Eq; [exact Hr2 | apply has_type_Nil; [reflexivity | exact Hc2]] |].
      set (D3 := FmEq TyW2 r2 (TmNil TyTwo) :: D2).
      assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [exact Hr2 | apply has_type_Nil; [reflexivity | exact Hc2]] | exact HD2]).
      apply (nil_neq_cons_nd G2 D3 TyTwo (TmVar 1) (TmVar 0) eq_refl).
      eapply ipv_eq_trans; [apply ipv_eq_sym, ND_Hyp; [exact Hc2 | exact HD3 | left; reflexivity] | apply ND_Hyp; [exact Hc2 | exact HD3 | right; left; reflexivity]]. }
    (* TmDoubleW2 r2 = tt :: TmPredW2 r2 *)
    assert (Hfd : has_type (TyW2 :: G2) (TmDoubleW2 (TmVar 0)) TyW2)
      by (apply has_type_DoubleW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfd Her) as Hd1;
      unfold tm_subst0 in Hd1; rewrite !tm_subst_DoubleW2 in Hd1; cbn [tm_subst scons] in Hd1; rewrite ?tm_subst_Cons in Hd1; cbn [tm_subst scons] in Hd1.
    assert (Hfp : has_type (TyW2 :: G2) (TmCons TyTwo TmTrue (TmPredW2 (TmVar 0))) TyW2)
      by (apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hc2] | apply has_type_PredW2, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hfp (ipv_eq_sym _ _ _ _ _ Her)) as Hd3;
      unfold tm_subst0 in Hd3; rewrite !tm_subst_Cons, ?tm_subst_True, !tm_subst_PredW2 in Hd3; cbn [tm_subst scons] in Hd3.
    assert (Hdbl_eq : muIPV_nd G2 D2 (FmEq TyW2 (TmDoubleW2 r2) (TmCons TyTwo TmTrue (TmPredW2 r2))))
      by (eapply ipv_eq_trans; [exact Hd1 | eapply ipv_eq_trans; [apply double_W2_cons_nd; [exact HD2 | exact Hc0 | exact Hr'] | exact Hd3]]).
    assert (Hpr2 : has_type G2 (TmPredW2 r2) TyW2) by (apply has_type_PredW2; exact Hr2).
    assert (Hbu2 : has_type G2 (TmCons TyTwo b2 u'2) TyW2) by (apply has_type_Cons; [exact Hb2 | exact Hu'2]).
    eapply ipv_eq_trans;
      [ exact (ipv_dadd_cong_nd G2 D2 _ _ _ _ HD2 (has_type_DoubleW2 _ _ Hr2) (has_type_Cons _ _ _ _ Htt Hpr2) Hbu2 Hbu2
                 Hdbl_eq (ND_EqI _ _ G2 D2 TyW2 _ HD2 Hbu2)) |].
    (* succ(TmPredW2 r2 + u'2) = succ(TmPredW2 r2) + u'2 = r2 + u'2 *)
    assert (Htail_eq : muIPV_nd G2 D2 (FmEq TyW2 (TmDyadicSucc (TmDyadicAdd (TmPredW2 r2) u'2)) (TmDyadicAdd r2 u'2))).
    { eapply ipv_eq_trans; [apply ipv_eq_sym, dadd_succ_l_nd; [exact HD2 | exact Hpr2 | exact Hu'2] |].
      exact (ipv_dadd_cong_nd G2 D2 _ _ _ _ HD2 (has_type_DyadicSucc _ _ Hpr2) Hr2 Hu'2 Hu'2
               (succ_pred_W2_nd G2 D2 r2 HD2 Hr2 Hr_neq) (ND_EqI _ _ G2 D2 TyW2 _ HD2 Hu'2)). }
    eapply ND_OrE; [apply two_exhaust_nd; [exact HD2 | exact Hb2] | |].
    + set (D3 := FmEq TyTwo b2 TmFalse :: D2).
      assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [exact Hb2 | exact Hff] | exact HD2]).
      assert (Hwbf : wf_fm G2 (FmEq TyTwo b2 TmFalse)) by (apply WF_Eq; [exact Hb2 | exact Hff]).
      assert (Heb : muIPV_nd G2 D3 (FmEq TyTwo b2 TmFalse)) by (apply ND_Hyp; [exact Hc2 | exact HD3 | left; reflexivity]).
      pose proof (ipv_cons_cong_W2_nd G2 D3 _ _ _ _ HD3 Hb2 Hff Hu'2 Hu'2 Heb (ND_EqI _ _ G2 D3 TyW2 _ HD3 Hu'2)) as Hbc.
      eapply ipv_eq_trans;
        [ exact (ipv_dadd_cong_nd G2 D3 _ _ _ _ HD3 (has_type_Cons _ _ _ _ Htt Hpr2) (has_type_Cons _ _ _ _ Htt Hpr2)
                   Hbu2 (has_type_Cons _ _ _ _ Hff Hu'2) (ND_EqI _ _ G2 D3 TyW2 _ HD3 (has_type_Cons _ _ _ _ Htt Hpr2)) Hbc) |].
      eapply ipv_eq_trans; [exact (proj1 (proj2 (proj2 (dadd_cons_eqs_nd G2 D3 (TmPredW2 r2) u'2 HD3 Hpr2 Hu'2)))) |].
      exact (ipv_cons_cong_W2_nd G2 D3 _ _ _ _ HD3 Hff Hb2
               (has_type_DyadicSucc _ _ (has_type_DyadicAdd _ _ _ Hpr2 Hu'2)) (has_type_DyadicAdd _ _ _ Hr2 Hu'2)
               (ipv_eq_sym _ _ _ _ _ Heb)
               (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf Htail_eq)).
    + set (D3 := FmEq TyTwo b2 TmTrue :: D2).
      assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [exact Hb2 | exact Htt] | exact HD2]).
      assert (Hwbt : wf_fm G2 (FmEq TyTwo b2 TmTrue)) by (apply WF_Eq; [exact Hb2 | exact Htt]).
      assert (Heb : muIPV_nd G2 D3 (FmEq TyTwo b2 TmTrue)) by (apply ND_Hyp; [exact Hc2 | exact HD3 | left; reflexivity]).
      pose proof (ipv_cons_cong_W2_nd G2 D3 _ _ _ _ HD3 Hb2 Htt Hu'2 Hu'2 Heb (ND_EqI _ _ G2 D3 TyW2 _ HD3 Hu'2)) as Hbc.
      eapply ipv_eq_trans;
        [ exact (ipv_dadd_cong_nd G2 D3 _ _ _ _ HD3 (has_type_Cons _ _ _ _ Htt Hpr2) (has_type_Cons _ _ _ _ Htt Hpr2)
                   Hbu2 (has_type_Cons _ _ _ _ Htt Hu'2) (ND_EqI _ _ G2 D3 TyW2 _ HD3 (has_type_Cons _ _ _ _ Htt Hpr2)) Hbc) |].
      eapply ipv_eq_trans; [exact (proj2 (proj2 (proj2 (dadd_cons_eqs_nd G2 D3 (TmPredW2 r2) u'2 HD3 Hpr2 Hu'2)))) |].
      exact (ipv_cons_cong_W2_nd G2 D3 _ _ _ _ HD3 Htt Hb2
               (has_type_DyadicSucc _ _ (has_type_DyadicAdd _ _ _ Hpr2 Hu'2)) (has_type_DyadicAdd _ _ _ Hr2 Hu'2)
               (ipv_eq_sym _ _ _ _ _ Heb)
               (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt Htail_eq)).
Qed.

Lemma dsub_nil_r_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicSub w (TmNil TyTwo)) w).
Proof.
  intros G Delta w HDel Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  set (phi := FmEq TyW2 (TmDyadicSub (TmVar 0) (TmNil TyTwo)) (TmVar 0)).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (unfold phi; apply WF_Eq; [apply has_type_DyadicSub; [exact Hv0 | apply has_type_Nil; [reflexivity | exact Hc1]] | exact Hv0]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 w phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo w phi eq_refl HDel Hw Hwphi (D0_Eq _ _ _)).
    - unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_DyadicSub, ?tm_subst_Nil; cbn [tm_subst scons].
      apply dsub_nil_l_nd; [exact HDel | apply has_type_Nil; [reflexivity | exact Hctx]].
    - set (G2 := TyW2 :: TyTwo :: G).
      assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
      set (D1 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD1 : Forall (wf_fm G2) D1)
        by (constructor; [apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|i] a Ha; exact Ha | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]]).
      unfold phi; cbn [fm_subst]; rewrite !tm_subst_DyadicSub, ?tm_subst_Nil, ?tm_subst_Cons; cbn [tm_subst scons].
      assert (HIH : muIPV_nd G2 D1 (FmEq TyW2 (TmDyadicSub (TmVar 0) (TmNil TyTwo)) (TmVar 0)))
        by (pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D1 (fm_ren (up_ren S) phi) Hc2 HD1 (or_introl eq_refl)) as H;
            unfold phi in H; cbn [fm_ren] in H; rewrite !tm_ren_DyadicSub, ?tm_ren_Nil in H; cbn [tm_ren up_ren] in H; exact H).
      eapply ipv_eq_trans;
        [ apply dsub_cons_nil_nd; [exact HD1 | apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]]
        | apply ipv_cons_cong_W2_nd;
            [ exact HD1 | apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]
            | apply has_type_DyadicSub; [apply T_Var; [exact Hc2 | reflexivity] | apply has_type_Nil; [reflexivity | exact Hc2]]
            | apply T_Var; [exact Hc2 | reflexivity]
            | apply ND_EqI; [exact HD1 | apply T_Var; [exact Hc2 | reflexivity]] | exact HIH ] ]. }
  unfold phi, fm_subst0 in Hprv; cbn [fm_subst] in Hprv; rewrite !tm_subst_DyadicSub, ?tm_subst_Nil in Hprv; cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

(** Fundamental cancellation law: [u \le_{\mathsf{W}_2} w \to (w -_{\mathsf{W}_2} u) +_{\mathsf{W}_2} u = w] *)
Lemma dsub_add_cancel_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmDyadicLe u w) ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicAdd (TmDyadicSub w u) u) w).
Proof.
  intros G Delta u W HDel Hu HW Hle; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hc2 : wf_ctx (TyW2 :: TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc1]).
  set (W1 := tm_shift W); assert (HW1 : has_type (TyW2 :: G) W1 TyW2) by (apply has_type_weaken; [reflexivity | exact HW]).
  (* phi(u0) := forall w0 \sqsubseteq W1, u0 <=_W2 w0 -> (w0 - u0) + u0 = w0 *)
  set (phi := FmBForallSub TyW2 TyW2 W1
                (FmImp (FmDyadicLe (TmVar 1) (TmVar 0))
                       (FmEq TyW2 (TmDyadicAdd (TmDyadicSub (TmVar 0) (TmVar 1)) (TmVar 1)) (TmVar 0)))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (apply wf_fm_BForallSub; [reflexivity | exact HW1 |];
        apply WF_Imp;
          [ apply wf_fm_DyadicLe; [apply T_Var; [exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]]
          | apply WF_Eq; [apply has_type_DyadicAdd; [apply has_type_DyadicSub; apply T_Var; [exact Hc2 | reflexivity | exact Hc2 | reflexivity] | apply T_Var; [exact Hc2 | reflexivity]] | apply T_Var; [exact Hc2 | reflexivity]] ]).
  assert (HD0phi : is_Delta0 phi) by (apply D0_BForallSub, D0_Imp; [apply D0_Eq | apply D0_Eq]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 u phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo u phi eq_refl HDel Hu Hwphi HD0phi).
    - (* Base u = [] *)
      unfold phi, W1, FmDyadicLe, fm_subst0; rewrite fm_subst_BForallSub, !tm_subst_scons_shift;
        cbn [fm_subst]; rewrite !tm_subst_DyadicLe, !tm_subst_DyadicAdd, !tm_subst_DyadicSub, ?tm_subst_True;
        cbn [tm_subst up_tm scons]; rewrite ?tm_subst_Nil.
      apply (nd_bforall_sub_intro _ _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2 W _ eq_refl HW HDel).
      set (G1 := TyW2 :: G).
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift W) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | exact HW1] | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
      assert (Hw0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
      assert (Hnil : has_type G1 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hc1]).
      apply ND_ImpI; [apply wf_fm_DyadicLe; [exact Hnil | exact Hw0] |].
      set (D2 := FmDyadicLe (TmNil TyTwo) (TmVar 0) :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply wf_fm_DyadicLe; [exact Hnil | exact Hw0] | exact HD1]).
      eapply ipv_eq_trans; [apply dadd_nil_r_nd; [exact HD2 | apply has_type_DyadicSub; [exact Hw0 | exact Hnil]] |].
      apply dsub_nil_r_nd; [exact HD2 | exact Hw0].
    - (* Step u = b2 :: u' in G2 := TyW2 :: TyTwo :: G *)
      set (G2 := TyW2 :: TyTwo :: G).
      assert (Hc2' : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]).
      set (W2 := tm_shift (tm_shift W)).
      assert (HW2 : has_type G2 W2 TyW2) by (do 2 (apply has_type_weaken; [reflexivity |]); exact HW).
      set (D1 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD1 : Forall (wf_fm G2) D1)
        by (constructor; [apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2'); intros [|i] a Ha; exact Ha | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]]).
      replace (fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi)
        with (FmBForallSub TyW2 TyW2 W2
                (FmImp (FmDyadicLe (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmVar 0))
                       (FmEq TyW2 (TmDyadicAdd (TmDyadicSub (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1)))
                                               (TmCons TyTwo (TmVar 2) (TmVar 1)))
                                  (TmVar 0)))).
      2: { unfold phi, W1, FmDyadicLe; rewrite fm_subst_BForallSub; cbn [fm_subst];
           rewrite !tm_subst_DyadicLe, !tm_subst_DyadicAdd, !tm_subst_DyadicSub, ?tm_subst_True;
           cbn [tm_subst up_tm scons]; rewrite ?tm_subst_Cons; cbn [tm_subst tm_ren scons].
           replace (tm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift W)) with W2
             by (symmetry; unfold W2, tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; reflexivity).
           reflexivity. }
      assert (HIH_all : muIPV_nd G2 D1
        (FmBForallSub TyW2 TyW2 W2
          (FmImp (FmDyadicLe (TmVar 1) (TmVar 0))
                 (FmEq TyW2 (TmDyadicAdd (TmDyadicSub (TmVar 0) (TmVar 1)) (TmVar 1)) (TmVar 0))))).
      { assert (Hraw : muIPV_nd G2 D1 (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hc2' | exact HD1 | left; reflexivity]).
        unfold phi, W1, FmDyadicLe in Hraw; rewrite fm_ren_BForallSub in Hraw; cbn [fm_ren] in Hraw;
          rewrite !tm_ren_DyadicLe, !tm_ren_DyadicAdd, !tm_ren_DyadicSub, ?tm_ren_True_local in Hraw; cbn [tm_ren up_ren] in Hraw.
        replace (tm_ren (up_ren S) (tm_shift W)) with W2 in Hraw
          by (symmetry; unfold W2, tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
        exact Hraw. }
      apply (nd_bforall_sub_intro _ _ (muPV_axiom_wf Intuitionistic) G2 D1 TyW2 TyW2 W2 _ eq_refl HW2 HD1).
      set (G3 := TyW2 :: G2).
      assert (Hc3 : wf_ctx G3 = true) by (apply wf_ctx_cons; [reflexivity | exact Hc2']).
      assert (Hw0 : has_type G3 (TmVar 0) TyW2) by (apply T_Var; [exact Hc3 | reflexivity]).
      assert (Hu'_3 : has_type G3 (TmVar 1) TyW2) by (apply T_Var; [exact Hc3 | reflexivity]).
      assert (Hb2_3 : has_type G3 (TmVar 2) TyTwo) by (apply T_Var; [exact Hc3 | reflexivity]).
      assert (Hcu_3 : has_type G3 (TmCons TyTwo (TmVar 2) (TmVar 1)) TyW2) by (apply has_type_Cons; [exact Hb2_3 | exact Hu'_3]).
      set (D2 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift W2) :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G3) D2)
        by (constructor; [apply WF_Sub; [exact Hw0 | apply has_type_weaken; [reflexivity | exact HW2]] | apply Forall_map_fm_shift; [reflexivity | exact HD1]]).
      apply ND_ImpI; [apply wf_fm_DyadicLe; [exact Hcu_3 | exact Hw0] |].
      set (D3 := FmDyadicLe (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmVar 0) :: D2).
      assert (HD3 : Forall (wf_fm G3) D3) by (constructor; [apply wf_fm_DyadicLe; [exact Hcu_3 | exact Hw0] | exact HD2]).
      set (GoalW := FmEq TyW2 (TmDyadicAdd (TmDyadicSub (TmVar 0) (TmCons TyTwo (TmVar 2) (TmVar 1)))
                                           (TmCons TyTwo (TmVar 2) (TmVar 1)))
                              (TmVar 0)).
      assert (HwGoalW : wf_fm G3 GoalW)
        by (apply WF_Eq; [apply has_type_DyadicAdd; [apply has_type_DyadicSub; [exact Hw0 | exact Hcu_3] | exact Hcu_3] | exact Hw0]).
      apply (ipv_list_exhaust_nd G3 D3 TyTwo (TmVar 0) GoalW eq_refl HD3 Hw0 HwGoalW).
      + (* w0 = []: impossible since (b2 :: u') <=_W2 [] is false! *)
        set (D4 := FmEq TyW2 (TmVar 0) (TmNil TyTwo) :: D3).
        assert (Hnil3 : has_type G3 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hc3]).
        assert (HD4 : Forall (wf_fm G3) D4) by (constructor; [apply WF_Eq; [exact Hw0 | exact Hnil3] | exact HD3]).
        apply ND_BotE; [exact HwGoalW |].
        pose proof (nd_iff_l _ _ _ _ _ _
                      (ipv_dyadic_le_cong_iff_nd G3 D4 _ _ (TmVar 0) (TmNil TyTwo) HD4 Hcu_3 Hcu_3 Hw0 Hnil3
                         (ND_EqI _ _ G3 D4 TyW2 _ HD4 Hcu_3) (ND_Hyp _ _ G3 D4 _ Hc3 HD4 (or_introl eq_refl)))
                      (ND_Hyp _ _ G3 D4 _ Hc3 HD4 (or_intror (or_introl eq_refl)))) as Hle_nil.
        eapply ND_ImpE; [apply false_neq_true_nd; [exact Hc3 | exact HD4] |].
        eapply ipv_eq_trans; [apply ipv_eq_sym, dyadic_le_cons_nil_eq_nd; [exact HD4 | exact Hb2_3 | exact Hu'_3] | exact Hle_nil].
      + (* w0 = b1 :: w' in G5 := TyW2 :: TyTwo :: G3 *)
        set (G5 := TyW2 :: TyTwo :: G3).
        assert (Hc5 : wf_ctx G5 = true) by (apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hc3]]).
        assert (Hw' : has_type G5 (TmVar 0) TyW2) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hb1 : has_type G5 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hw0_5 : has_type G5 (TmVar 2) TyW2) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hu' : has_type G5 (TmVar 3) TyW2) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hb2 : has_type G5 (TmVar 4) TyTwo) by (apply T_Var; [exact Hc5 | reflexivity]).
        assert (Hff : has_type G5 TmFalse TyTwo) by (apply has_type_False; exact Hc5).
        assert (Htt : has_type G5 TmTrue TyTwo) by (apply has_type_True; exact Hc5).
        set (W5 := tm_shift (tm_shift (tm_shift W2))).
        assert (HW5 : has_type G5 W5 TyW2) by (do 3 (apply has_type_weaken; [reflexivity |]); exact HW2).
        set (D5 := FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))
                   :: FmSub TyTwo TyW2 (TmVar 1) (TmVar 2)
                   :: FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)
                   :: map fm_shift (map fm_shift D3)).
        assert (HD5 : Forall (wf_fm G5) D5)
          by (constructor; [apply WF_Eq; [exact Hw0_5 | apply has_type_Cons; [exact Hb1 | exact Hw']] |
              constructor; [apply WF_Sub; [exact Hb1 | exact Hw0_5] |
              constructor; [apply WF_Sub; [exact Hw' | exact Hw0_5] |
              apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HD3]]]]]).
        unfold GoalW, fm_shift; cbn [fm_ren tm_ren];
          rewrite !tm_ren_DyadicAdd, !tm_ren_DyadicSub, ?tm_ren_Cons; cbn [tm_ren].
        assert (Hew0 : muIPV_nd G5 D5 (FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))))
          by (apply ND_Hyp; [exact Hc5 | exact HD5 | left; reflexivity]).
        assert (Hcw : has_type G5 (TmCons TyTwo (TmVar 1) (TmVar 0)) TyW2) by (apply has_type_Cons; [exact Hb1 | exact Hw']).
        assert (Hcu : has_type G5 (TmCons TyTwo (TmVar 4) (TmVar 3)) TyW2) by (apply has_type_Cons; [exact Hb2 | exact Hu']).
        assert (Hle_cons : muIPV_nd G5 D5 (FmDyadicLe (TmCons TyTwo (TmVar 4) (TmVar 3)) (TmCons TyTwo (TmVar 1) (TmVar 0)))).
        { assert (Hle_raw : muIPV_nd G5 D5 (FmDyadicLe (TmCons TyTwo (TmVar 4) (TmVar 3)) (TmVar 2))).
          { pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G5 D5 (fm_shift (fm_shift (FmDyadicLe (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmVar 0))))
                          Hc5 HD5 (or_intror (or_intror (or_intror (or_introl eq_refl))))) as Hh;
              unfold fm_shift, FmDyadicLe in Hh; cbn [fm_ren tm_ren] in Hh;
              rewrite !tm_ren_DyadicLe, ?tm_ren_Cons, ?tm_ren_True_local in Hh; cbn [tm_ren] in Hh; exact Hh. }
          exact (nd_iff_l _ _ _ _ _ _ (ipv_dyadic_le_cong_iff_nd G5 D5 _ _ (TmVar 2) _ HD5 Hcu Hcu Hw0_5 Hcw
                                         (ND_EqI _ _ G5 D5 TyW2 _ HD5 Hcu) Hew0) Hle_raw). }
        pose proof (dyadic_le_cons_imp_tails_nd G5 D5 (TmVar 4) (TmVar 3) (TmVar 1) (TmVar 0)
                      HD5 Hb2 Hu' Hb1 Hw' Hle_cons) as Hle_tails.
        assert (Hw'_W5 : muIPV_nd G5 D5 (FmSub TyW2 TyW2 (TmVar 0) W5)).
        { assert (Hw0_W5 : muIPV_nd G5 D5 (FmSub TyW2 TyW2 (TmVar 2) W5))
            by (apply ND_Hyp; [exact Hc5 | exact HD5 | right; right; right; right; left; reflexivity]).
          exact (ipv_sub_trans _ _ _ _ _ _ _ _ (ND_Hyp _ _ G5 D5 _ Hc5 HD5 (or_intror (or_intror (or_introl eq_refl)))) Hw0_W5). }
        assert (HIH_w' : muIPV_nd G5 D5 (FmEq TyW2 (TmDyadicAdd (TmDyadicSub (TmVar 0) (TmVar 3)) (TmVar 3)) (TmVar 0))).
        { pose proof (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_Weak _ _ _ _ TyTwo _ eq_refl (ND_Weak _ _ _ _ TyW2 _ eq_refl HIH_all))) as Hw.
          assert (Hall5 : muIPV_nd G5 D5
            (FmBForallSub TyW2 TyW2 W5
              (FmImp (FmDyadicLe (TmVar 4) (TmVar 0))
                     (FmEq TyW2 (TmDyadicAdd (TmDyadicSub (TmVar 0) (TmVar 4)) (TmVar 4)) (TmVar 0))))).
          { unfold fm_shift, FmDyadicLe in Hw; rewrite !fm_ren_BForallSub in Hw; cbn [fm_ren] in Hw;
              rewrite !tm_ren_DyadicLe, !tm_ren_DyadicAdd, !tm_ren_DyadicSub, ?tm_ren_True_local in Hw; cbn [tm_ren up_ren] in Hw; fold W5 in Hw.
            apply ND_WeakHyp with (Delta1 := map fm_shift (map fm_shift (map fm_shift D1)));
              [exact HD5 | intros f Hf; right; right; right; right; right; exact Hf | exact Hw]. }
          pose proof (nd_bforall_sub_elim _ _ (muPV_axiom_wf Intuitionistic) G5 D5 TyW2 TyW2 (TmVar 0) W5 _
                        Hw' HW5 Hall5 Hw'_W5) as Hinst;
            unfold fm_subst0, FmDyadicLe in Hinst; cbn [fm_subst] in Hinst;
            rewrite !tm_subst_DyadicLe, !tm_subst_DyadicAdd, !tm_subst_DyadicSub, ?tm_subst_True in Hinst;
            cbn [tm_subst scons] in Hinst.
          exact (ND_ImpE _ _ _ _ _ _ Hinst Hle_tails). }
        (* Rewrite TmVar 2 -> b1 :: w' on both sides *)
        eapply ipv_eq_trans;
          [ exact (ipv_dadd_cong_nd G5 D5 _ _ _ _ HD5 (has_type_DyadicSub _ _ _ Hw0_5 Hcu) (has_type_DyadicSub _ _ _ Hcw Hcu) Hcu Hcu
                     (ipv_dsub_cong_nd G5 D5 _ _ _ _ HD5 Hw0_5 Hcw Hcu Hcu Hew0 (ND_EqI _ _ G5 D5 TyW2 _ HD5 Hcu))
                     (ND_EqI _ _ G5 D5 TyW2 _ HD5 Hcu)) |].
        apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hew0 |]; apply ipv_eq_sym.
        set (r := TmDyadicSub (TmVar 0) (TmVar 3)).
        assert (Hr : has_type G5 r TyW2) by (apply has_type_DyadicSub; [exact Hw' | exact Hu']).
        (* Split b1 and b2 *)
        eapply ND_OrE; [apply two_exhaust_nd; [exact HD5 | exact Hb1] | |].
        * (* b1 = ff *)
          set (D6 := FmEq TyTwo (TmVar 1) TmFalse :: D5).
          assert (HD6 : Forall (wf_fm G5) D6) by (constructor; [apply WF_Eq; [exact Hb1 | exact Hff] | exact HD5]).
          assert (Hwbf1 : wf_fm G5 (FmEq TyTwo (TmVar 1) TmFalse)) by (apply WF_Eq; [exact Hb1 | exact Hff]).
          assert (Heb1 : muIPV_nd G5 D6 (FmEq TyTwo (TmVar 1) TmFalse)) by (apply ND_Hyp; [exact Hc5 | exact HD6 | left; reflexivity]).
          assert (Hfw : has_type G5 (TmCons TyTwo TmFalse (TmVar 0)) TyW2) by (apply has_type_Cons; [exact Hff | exact Hw']).
          pose proof (ipv_cons_cong_W2_nd G5 D6 _ _ _ _ HD6 Hb1 Hff Hw' Hw' Heb1 (ND_EqI _ _ G5 D6 TyW2 _ HD6 Hw')) as Hcw_f.
          eapply ND_OrE; [apply two_exhaust_nd; [exact HD6 | exact Hb2] | |].
          -- (* b1 = ff, b2 = ff: TmDoubleW2 r + (ff :: u') = ff :: (r + u') = ff :: w' *)
             set (D7 := FmEq TyTwo (TmVar 4) TmFalse :: D6).
             assert (HD7 : Forall (wf_fm G5) D7) by (constructor; [apply WF_Eq; [exact Hb2 | exact Hff] | exact HD6]).
             assert (Hwbf2 : wf_fm G5 (FmEq TyTwo (TmVar 4) TmFalse)) by (apply WF_Eq; [exact Hb2 | exact Hff]).
             assert (Heb2 : muIPV_nd G5 D7 (FmEq TyTwo (TmVar 4) TmFalse)) by (apply ND_Hyp; [exact Hc5 | exact HD7 | left; reflexivity]).
             assert (Hfu : has_type G5 (TmCons TyTwo TmFalse (TmVar 3)) TyW2) by (apply has_type_Cons; [exact Hff | exact Hu']).
             pose proof (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Hb2 Hff Hu' Hu' Heb2 (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hu')) as Hcu_f.
             pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf2 Hcw_f) as Hcw_f7.
             eapply ipv_eq_trans;
               [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 (has_type_DyadicSub _ _ _ Hcw Hcu) (has_type_DyadicSub _ _ _ Hfw Hfu) Hcu Hfu
                          (ipv_dsub_cong_nd G5 D7 _ _ _ _ HD7 Hcw Hfw Hcu Hfu Hcw_f7 Hcu_f) Hcu_f) |].
             eapply ipv_eq_trans;
               [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 (has_type_DyadicSub _ _ _ Hfw Hfu) (has_type_DoubleW2 _ _ Hr) Hfu Hfu
                          (proj1 (dsub_cons_eqs_nd G5 D7 (TmVar 0) (TmVar 3) HD7 Hw' Hu')) (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hfu)) |].
             eapply ipv_eq_trans; [apply double_W2_add_cons_nd; [exact HD7 | exact Hr | exact Hff | exact Hu'] |].
             eapply ipv_eq_trans;
               [ exact (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Hff Hff (has_type_DyadicAdd _ _ _ Hr Hu') Hw'
                          (ND_EqI _ _ G5 D7 TyTwo _ HD7 Hff)
                          (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf2
                            (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf1 HIH_w')))
               | apply ipv_eq_sym; exact Hcw_f7 ].
          -- (* b1 = ff, b2 = tt: (tt :: u') <= (ff :: w') -> u' <> w' -> r <> [] -> succ(pred r) = r! *)
             set (D7 := FmEq TyTwo (TmVar 4) TmTrue :: D6).
             assert (HD7 : Forall (wf_fm G5) D7) by (constructor; [apply WF_Eq; [exact Hb2 | exact Htt] | exact HD6]).
             assert (Hwbt2 : wf_fm G5 (FmEq TyTwo (TmVar 4) TmTrue)) by (apply WF_Eq; [exact Hb2 | exact Htt]).
             assert (Heb2 : muIPV_nd G5 D7 (FmEq TyTwo (TmVar 4) TmTrue)) by (apply ND_Hyp; [exact Hc5 | exact HD7 | left; reflexivity]).
             assert (Htu : has_type G5 (TmCons TyTwo TmTrue (TmVar 3)) TyW2) by (apply has_type_Cons; [exact Htt | exact Hu']).
             pose proof (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Hb2 Htt Hu' Hu' Heb2 (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hu')) as Hcu_t.
             pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt2 Hcw_f) as Hcw_f7.
             assert (HIH7 : muIPV_nd G5 D7 (FmEq TyW2 (TmDyadicAdd r (TmVar 3)) (TmVar 0)))
               by (exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt2
                            (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf1 HIH_w'))).
             (* Show u' <> w' from (tt :: u') <=_W2 (ff :: w') *)
             assert (Hle_tf : muIPV_nd G5 D7 (FmDyadicLe (TmCons TyTwo TmTrue (TmVar 3)) (TmCons TyTwo TmFalse (TmVar 0)))).
             { pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt2
                             (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf1 Hle_cons)) as Hle7.
               exact (nd_iff_l _ _ _ _ _ _ (ipv_dyadic_le_cong_iff_nd G5 D7 _ _ _ _ HD7 Hcu Htu Hcw Hfw Hcu_t Hcw_f7) Hle7). }
             assert (Hr_neq_nil : muIPV_nd G5 D7 (FmNot (FmEq TyW2 r (TmNil TyTwo)))).
             { assert (Hnil5 : has_type G5 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hc5]).
               apply ND_ImpI; [apply WF_Eq; [exact Hr | exact Hnil5] |].
               set (D8 := FmEq TyW2 r (TmNil TyTwo) :: D7).
               assert (HD8 : Forall (wf_fm G5) D8) by (constructor; [apply WF_Eq; [exact Hr | exact Hnil5] | exact HD7]).
               assert (Hwre : wf_fm G5 (FmEq TyW2 r (TmNil TyTwo))) by (apply WF_Eq; [exact Hr | exact Hnil5]).
               (* r = [] -> w' = r + u' = [] + u' = u' *)
               assert (Hu'_eq_w' : muIPV_nd G5 D8 (FmEq TyW2 (TmVar 3) (TmVar 0))).
               { apply ipv_eq_sym.
                 eapply ipv_eq_trans; [apply ipv_eq_sym; exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwre HIH7) |].
                 eapply ipv_eq_trans;
                   [ exact (ipv_dadd_cong_nd G5 D8 _ _ _ _ HD8 Hr Hnil5 Hu' Hu'
                              (ND_Hyp _ _ G5 D8 _ Hc5 HD8 (or_introl eq_refl)) (ND_EqI _ _ G5 D8 TyW2 _ HD8 Hu'))
                   | apply dadd_nil_l_nd; [exact HD8 | exact Hu'] ]. }
               (* From Hle_tf and dyadic_le_cons_eqs_nd, TmNotB (eq_tm TyW2 u' w') = TmTrue *)
               pose proof (proj2 (proj2 (proj2 (dyadic_le_cons_eqs_nd G5 D8 (TmVar 3) (TmVar 0) HD8 Hu' Hw')))) as Htf_eq.
               assert (Hand_t : muIPV_nd G5 D8 (FmEq TyTwo (TmAndB (TmDyadicLe (TmVar 3) (TmVar 0)) (TmNotB (eq_tm TyW2 (TmVar 3) (TmVar 0)))) TmTrue))
                 by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Htf_eq | exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwre Hle_tf)]).
               pose proof (ND_AndE2 _ _ _ _ _ _
                             (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G5 D8 _ _ HD8 (has_type_DyadicLe _ _ _ Hu' Hw')
                                                      (has_type_NotB _ _ (has_type_eq_tm TyW2 G5 _ _ eq_refl Hu' Hw'))) Hand_t)) as Hnb_t.
               pose proof (nd_iff_l _ _ _ _ _ _ (notB_true_iff_nd G5 D8 _ HD8 (has_type_eq_tm TyW2 G5 _ _ eq_refl Hu' Hw')) Hnb_t) as Heq_f.
               pose proof (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd TyW2 G5 D8 (TmVar 3) (TmVar 0) eq_refl HD8 Hu' Hw') Hu'_eq_w') as Heq_t.
               eapply ND_ImpE; [apply false_neq_true_nd; [exact Hc5 | exact HD8] |].
               exact (ipv_eq_trans _ _ _ _ _ _ (ipv_eq_sym _ _ _ _ _ Heq_f) Heq_t). }
             assert (Hpr : has_type G5 (TmPredW2 r) TyW2) by (apply has_type_PredW2; exact Hr).
             assert (Hfpr : has_type G5 (TmCons TyTwo TmFalse (TmPredW2 r)) TyW2) by (apply has_type_Cons; [exact Hff | exact Hpr]).
             eapply ipv_eq_trans;
               [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 (has_type_DyadicSub _ _ _ Hcw Hcu) (has_type_DyadicSub _ _ _ Hfw Htu) Hcu Htu
                          (ipv_dsub_cong_nd G5 D7 _ _ _ _ HD7 Hcw Hfw Hcu Htu Hcw_f7 Hcu_t) Hcu_t) |].
             eapply ipv_eq_trans;
               [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 (has_type_DyadicSub _ _ _ Hfw Htu) Hfpr Htu Htu
                          (proj2 (proj2 (proj2 (dsub_cons_eqs_nd G5 D7 (TmVar 0) (TmVar 3) HD7 Hw' Hu')))) (ND_EqI _ _ G5 D7 TyW2 _ HD7 Htu)) |].
             eapply ipv_eq_trans; [exact (proj1 (proj2 (dadd_cons_eqs_nd G5 D7 (TmPredW2 r) (TmVar 3) HD7 Hpr Hu'))) |].
             assert (Htail : muIPV_nd G5 D7 (FmEq TyW2 (TmDyadicSucc (TmDyadicAdd (TmPredW2 r) (TmVar 3))) (TmVar 0))).
             { eapply ipv_eq_trans; [apply ipv_eq_sym, dadd_succ_l_nd; [exact HD7 | exact Hpr | exact Hu'] |].
               eapply ipv_eq_trans;
                 [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 (has_type_DyadicSucc _ _ Hpr) Hr Hu' Hu'
                            (succ_pred_W2_nd G5 D7 r HD7 Hr Hr_neq_nil) (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hu'))
                 | exact HIH7 ]. }
             eapply ipv_eq_trans;
               [ exact (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Hff Hff
                          (has_type_DyadicSucc _ _ (has_type_DyadicAdd _ _ _ Hpr Hu')) Hw'
                          (ND_EqI _ _ G5 D7 TyTwo _ HD7 Hff) Htail)
               | apply ipv_eq_sym; exact Hcw_f7 ].
        * (* b1 = tt *)
          set (D6 := FmEq TyTwo (TmVar 1) TmTrue :: D5).
          assert (HD6 : Forall (wf_fm G5) D6) by (constructor; [apply WF_Eq; [exact Hb1 | exact Htt] | exact HD5]).
          assert (Hwbt1 : wf_fm G5 (FmEq TyTwo (TmVar 1) TmTrue)) by (apply WF_Eq; [exact Hb1 | exact Htt]).
          assert (Heb1 : muIPV_nd G5 D6 (FmEq TyTwo (TmVar 1) TmTrue)) by (apply ND_Hyp; [exact Hc5 | exact HD6 | left; reflexivity]).
          assert (Htw : has_type G5 (TmCons TyTwo TmTrue (TmVar 0)) TyW2) by (apply has_type_Cons; [exact Htt | exact Hw']).
          pose proof (ipv_cons_cong_W2_nd G5 D6 _ _ _ _ HD6 Hb1 Htt Hw' Hw' Heb1 (ND_EqI _ _ G5 D6 TyW2 _ HD6 Hw')) as Hcw_t.
          eapply ND_OrE; [apply two_exhaust_nd; [exact HD6 | exact Hb2] | |].
          -- (* b1 = tt, b2 = ff: (ff :: r) + (ff :: u') = tt :: (r + u') = tt :: w' *)
             set (D7 := FmEq TyTwo (TmVar 4) TmFalse :: D6).
             assert (HD7 : Forall (wf_fm G5) D7) by (constructor; [apply WF_Eq; [exact Hb2 | exact Hff] | exact HD6]).
             assert (Hwbf2 : wf_fm G5 (FmEq TyTwo (TmVar 4) TmFalse)) by (apply WF_Eq; [exact Hb2 | exact Hff]).
             assert (Heb2 : muIPV_nd G5 D7 (FmEq TyTwo (TmVar 4) TmFalse)) by (apply ND_Hyp; [exact Hc5 | exact HD7 | left; reflexivity]).
             assert (Hfu : has_type G5 (TmCons TyTwo TmFalse (TmVar 3)) TyW2) by (apply has_type_Cons; [exact Hff | exact Hu']).
             assert (Hfr : has_type G5 (TmCons TyTwo TmFalse r) TyW2) by (apply has_type_Cons; [exact Hff | exact Hr]).
             pose proof (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Hb2 Hff Hu' Hu' Heb2 (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hu')) as Hcu_f.
             pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf2 Hcw_t) as Hcw_t7.
             eapply ipv_eq_trans;
               [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 (has_type_DyadicSub _ _ _ Hcw Hcu) (has_type_DyadicSub _ _ _ Htw Hfu) Hcu Hfu
                          (ipv_dsub_cong_nd G5 D7 _ _ _ _ HD7 Hcw Htw Hcu Hfu Hcw_t7 Hcu_f) Hcu_f) |].
             eapply ipv_eq_trans;
               [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 (has_type_DyadicSub _ _ _ Htw Hfu) Hfr Hfu Hfu
                          (proj1 (proj2 (proj2 (dsub_cons_eqs_nd G5 D7 (TmVar 0) (TmVar 3) HD7 Hw' Hu')))) (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hfu)) |].
             eapply ipv_eq_trans; [exact (proj1 (dadd_cons_eqs_nd G5 D7 r (TmVar 3) HD7 Hr Hu')) |].
             eapply ipv_eq_trans;
               [ exact (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Htt Htt (has_type_DyadicAdd _ _ _ Hr Hu') Hw'
                          (ND_EqI _ _ G5 D7 TyTwo _ HD7 Htt)
                          (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbf2
                            (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt1 HIH_w')))
               | apply ipv_eq_sym; exact Hcw_t7 ].
          -- (* b1 = tt, b2 = tt: TmDoubleW2 r + (tt :: u') = tt :: (r + u') = tt :: w' *)
             set (D7 := FmEq TyTwo (TmVar 4) TmTrue :: D6).
             assert (HD7 : Forall (wf_fm G5) D7) by (constructor; [apply WF_Eq; [exact Hb2 | exact Htt] | exact HD6]).
             assert (Hwbt2 : wf_fm G5 (FmEq TyTwo (TmVar 4) TmTrue)) by (apply WF_Eq; [exact Hb2 | exact Htt]).
             assert (Heb2 : muIPV_nd G5 D7 (FmEq TyTwo (TmVar 4) TmTrue)) by (apply ND_Hyp; [exact Hc5 | exact HD7 | left; reflexivity]).
             assert (Htu : has_type G5 (TmCons TyTwo TmTrue (TmVar 3)) TyW2) by (apply has_type_Cons; [exact Htt | exact Hu']).
             pose proof (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Hb2 Htt Hu' Hu' Heb2 (ND_EqI _ _ G5 D7 TyW2 _ HD7 Hu')) as Hcu_t.
             pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt2 Hcw_t) as Hcw_t7.
             eapply ipv_eq_trans;
               [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 (has_type_DyadicSub _ _ _ Hcw Hcu) (has_type_DyadicSub _ _ _ Htw Htu) Hcu Htu
                          (ipv_dsub_cong_nd G5 D7 _ _ _ _ HD7 Hcw Htw Hcu Htu Hcw_t7 Hcu_t) Hcu_t) |].
             eapply ipv_eq_trans;
               [ exact (ipv_dadd_cong_nd G5 D7 _ _ _ _ HD7 (has_type_DyadicSub _ _ _ Htw Htu) (has_type_DoubleW2 _ _ Hr) Htu Htu
                          (proj1 (proj2 (dsub_cons_eqs_nd G5 D7 (TmVar 0) (TmVar 3) HD7 Hw' Hu'))) (ND_EqI _ _ G5 D7 TyW2 _ HD7 Htu)) |].
             eapply ipv_eq_trans; [apply double_W2_add_cons_nd; [exact HD7 | exact Hr | exact Htt | exact Hu'] |].
             eapply ipv_eq_trans;
               [ exact (ipv_cons_cong_W2_nd G5 D7 _ _ _ _ HD7 Htt Htt (has_type_DyadicAdd _ _ _ Hr Hu') Hw'
                          (ND_EqI _ _ G5 D7 TyTwo _ HD7 Htt)
                          (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt2
                            (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ Hwbt1 HIH_w')))
               | apply ipv_eq_sym; exact Hcw_t7 ]. }
  unfold phi, W1, FmDyadicLe, fm_subst0 in Hprv; rewrite fm_subst_BForallSub, !tm_subst_scons_shift in Hprv;
    cbn [fm_subst] in Hprv; rewrite !tm_subst_DyadicLe, !tm_subst_DyadicAdd, !tm_subst_DyadicSub, ?tm_subst_True in Hprv;
    cbn [tm_subst up_tm scons] in Hprv.
  pose proof (nd_bforall_sub_elim _ _ (muPV_axiom_wf Intuitionistic) G Delta TyW2 TyW2 W W _
                HW HW Hprv (sub_refl_nd TyW2 G Delta W eq_refl HDel HW)) as Hinst.
  unfold fm_subst0, FmDyadicLe in Hinst; cbn [fm_subst] in Hinst;
    rewrite !tm_subst_DyadicLe, !tm_subst_DyadicAdd, !tm_subst_DyadicSub, ?tm_subst_True, !tm_subst_scons_shift in Hinst;
    cbn [tm_subst scons] in Hinst.
  exact (ND_ImpE _ _ _ _ _ _ Hinst Hle).
Qed.

(** Purely algebraic consequences of [\mathsf{dsub\_add\_cancel\_nd}] + [\mathsf{dadd\_cancel\_r\_nd}]! *)
Lemma dsub_diag_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicSub w w) (TmNil TyTwo)).
Proof.
  intros G Delta w HDel Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  apply (dadd_cancel_r_nd G Delta (TmDyadicSub w w) (TmNil TyTwo) w HDel
           (has_type_DyadicSub _ _ _ Hw Hw) Hnil Hw).
  eapply ipv_eq_trans;
    [ exact (dsub_add_cancel_nd G Delta w w HDel Hw Hw (dyadic_le_refl_eq_nd G Delta w HDel Hw))
    | apply ipv_eq_sym, dadd_nil_l_nd; [exact HDel | exact Hw] ].
Qed.

Lemma dsub_le_self_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmDyadicLe u w) ->
  muIPV_nd G Delta (FmDyadicLe (TmDyadicSub w u) w).
Proof.
  intros G Delta u w HDel Hu Hw Hle.
  assert (Hsw : has_type G (TmDyadicSub w u) TyW2) by (apply has_type_DyadicSub; [exact Hw | exact Hu]).
  pose proof (dadd_le_self_r_nd G Delta (TmDyadicSub w u) u HDel Hsw Hu) as H1.
  pose proof (ipv_dyadic_le_cong_iff_nd G Delta _ _ _ w HDel Hsw Hsw
                (has_type_DyadicAdd _ _ _ Hsw Hu) Hw
                (ND_EqI _ _ G Delta TyW2 _ HDel Hsw)
                (dsub_add_cancel_nd G Delta u w HDel Hu Hw Hle)) as H2.
  exact (nd_iff_l _ _ _ _ _ _ H2 H1).
Qed.

Lemma dsub_succ_step_nd : forall G Delta u w,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmDyadicLt u w) ->
  muIPV_nd G Delta (FmEq TyW2 (TmDyadicSucc (TmDyadicSub w (TmDyadicSucc u))) (TmDyadicSub w u)).
Proof.
  intros G Delta u w HDel Hu Hw Hlt.
  assert (Hsu : has_type G (TmDyadicSucc u) TyW2) by (apply has_type_DyadicSucc; exact Hu).
  assert (Hw_su : has_type G (TmDyadicSub w (TmDyadicSucc u)) TyW2) by (apply has_type_DyadicSub; [exact Hw | exact Hsu]).
  assert (Hw_u : has_type G (TmDyadicSub w u) TyW2) by (apply has_type_DyadicSub; [exact Hw | exact Hu]).
  pose proof (nd_iff_r _ _ _ _ _ _ (dyadic_succ_le_iff_lt_nd G Delta u w HDel Hu Hw) Hlt) as Hsu_le_w.
  pose proof (ND_AndE1 _ _ _ _ _ _ Hlt) as Hu_le_w.
  apply (dadd_cancel_r_nd G Delta (TmDyadicSucc (TmDyadicSub w (TmDyadicSucc u))) (TmDyadicSub w u) u
           HDel (has_type_DyadicSucc _ _ Hw_su) Hw_u Hu).
  (* succ(w - succ u) + u = succ((w - succ u) + u) = (w - succ u) + succ u = w = (w - u) + u *)
  eapply ipv_eq_trans; [apply dadd_succ_l_nd; [exact HDel | exact Hw_su | exact Hu] |].
  eapply ipv_eq_trans; [apply ipv_eq_sym, dadd_succ_r_nd; [exact HDel | exact Hw_su | exact Hu] |].
  eapply ipv_eq_trans;
    [ exact (dsub_add_cancel_nd G Delta (TmDyadicSucc u) w HDel Hsu Hw Hsu_le_w)
    | apply ipv_eq_sym; exact (dsub_add_cancel_nd G Delta u w HDel Hu Hw Hu_le_w) ].
Qed.
