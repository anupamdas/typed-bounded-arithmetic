(** * BHBussInterleaving: Section 7.3: Buss's interleaving [\mu S^i_2 \subseteq \mu T^i_2 \subseteq \mu S^{i+1}_2] (Theorem 7.8(c)). *)

From Coq Require Import Bool Arith Lia List.
From MuPV Require Export BHTi2Equivalences.
Import ListNotations.

Local Opaque TmDyadicAdd TmDyadicSub TmDyadicSucc TmUnaryW2B.

(* ========================================================================= *)
(** ** Section 7.3 (Part 3B.2-3b): Dyadic Powers of Two, [\mathsf{TmMinW2}],
       and Theorem 7.8(c) ([\mathsf{thm:mu-ti2-props}(c)] — Buss's Interleaving) *)
(* ========================================================================= *)

(** *** 1. Dyadic Minimum [\mathsf{TmMinW2}] and Doubling Algebra in [\mu\mathsf{IPV}] *)

Definition TmMinW2 (a b : tm) : tm :=
  TmIfB (TmDyadicLe a b) a b.

Lemma has_type_MinW2 : forall G a b,
  has_type G a TyW2 ->
  has_type G b TyW2 ->
  has_type G (TmMinW2 a b) TyW2.
Proof.
  intros G a b Ha Hb; unfold TmMinW2.
  apply has_type_IfB; [apply has_type_DyadicLe; [exact Ha | exact Hb] | exact Ha | exact Hb].
Qed.

Lemma tm_ren_MinW2 : forall xi a b,
  tm_ren xi (TmMinW2 a b) = TmMinW2 (tm_ren xi a) (tm_ren xi b).
Proof.
  intros xi a b; unfold TmMinW2.
  rewrite tm_ren_IfB, tm_ren_DyadicLe; reflexivity.
Qed.

Lemma tm_subst_MinW2 : forall sig a b,
  tm_subst sig (TmMinW2 a b) = TmMinW2 (tm_subst sig a) (tm_subst sig b).
Proof.
  intros sig a b; unfold TmMinW2.
  rewrite tm_subst_IfB, tm_subst_DyadicLe; reflexivity.
Qed.

Lemma ipv_min_W2_cong_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyW2 a1 a2) ->
  muIPV_nd G Delta (FmEq TyW2 b1 b2) ->
  muIPV_nd G Delta (FmEq TyW2 (TmMinW2 a1 b1) (TmMinW2 a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ea Eb.
  destruct (nd_wf Intuitionistic _ _ _ _ (muPV_axiom_wf Intuitionistic) Ea) as [_ [_ Hwa]].
  destruct (nd_wf Intuitionistic _ _ _ _ (muPV_axiom_wf Intuitionistic) Eb) as [_ [_ Hwb]].
  inversion Hwa; subst; inversion Hwb; subst.
  unfold TmMinW2.
  apply ipv_ifB_cong_nd;
    [ apply has_type_DyadicLe; auto
    | apply has_type_DyadicLe; auto
    | assumption | assumption | assumption | assumption
    | exact (ipv_dyadic_le_eq_cong_nd G Delta a1 a2 b1 b2 Ea Eb)
    | exact Ea | exact Eb ].
Qed.

Lemma min_W2_eq_l_of_le_nd : forall G Delta a b,
  Forall (wf_fm G) Delta ->
  has_type G a TyW2 ->
  has_type G b TyW2 ->
  muIPV_nd G Delta (FmDyadicLe a b) ->
  muIPV_nd G Delta (FmEq TyW2 (TmMinW2 a b) a).
Proof.
  intros G Delta a b HDel Ha Hb Hab; unfold TmMinW2.
  eapply ipv_eq_trans;
    [ apply ipv_ifB_cong_nd;
        [ apply has_type_DyadicLe; auto | apply has_type_True; exact (has_type_wf_ctx _ _ _ Ha)
        | exact Ha | exact Ha | exact Hb | exact Hb
        | exact Hab | apply ND_EqI; [exact HDel | exact Ha] | apply ND_EqI; [exact HDel | exact Hb] ]
    | apply ifB_true_nd; [exact HDel | exact Ha | exact Hb] ].
Qed.

Lemma min_W2_eq_r_of_false_nd : forall G Delta a b,
  Forall (wf_fm G) Delta ->
  has_type G a TyW2 ->
  has_type G b TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo (TmDyadicLe a b) TmFalse) ->
  muIPV_nd G Delta (FmEq TyW2 (TmMinW2 a b) b).
Proof.
  intros G Delta a b HDel Ha Hb Hab; unfold TmMinW2.
  eapply ipv_eq_trans;
    [ apply ipv_ifB_cong_nd;
        [ apply has_type_DyadicLe; auto | apply has_type_False; exact (has_type_wf_ctx _ _ _ Ha)
        | exact Ha | exact Ha | exact Hb | exact Hb
        | exact Hab | apply ND_EqI; [exact HDel | exact Ha] | apply ND_EqI; [exact HDel | exact Hb] ]
    | apply ifB_false_nd; [exact HDel | exact Ha | exact Hb] ].
Qed.

Lemma min_W2_eq_r_of_ge_nd : forall G Delta a b,
  Forall (wf_fm G) Delta ->
  has_type G a TyW2 ->
  has_type G b TyW2 ->
  muIPV_nd G Delta (FmDyadicLe b a) ->
  muIPV_nd G Delta (FmEq TyW2 (TmMinW2 a b) b).
Proof.
  intros G Delta a b HDel Ha Hb Hba; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  apply (bool_eq_true_or_false_nd G Delta (TmDyadicLe a b) _ HDel
           (has_type_DyadicLe _ _ _ Ha Hb)
           (WF_Eq _ _ _ _ (has_type_MinW2 _ _ _ Ha Hb) Hb)).
  - set (D1 := FmEq TyTwo (TmDyadicLe a b) TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_False; exact Hctx] | exact HDel]).
    exact (min_W2_eq_r_of_false_nd G D1 a b HD1 Ha Hb (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))).
  - set (D1 := FmEq TyTwo (TmDyadicLe a b) TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_DyadicLe; auto | exact HDel]).
    eapply ipv_eq_trans;
      [ exact (min_W2_eq_l_of_le_nd G D1 a b HD1 Ha Hb (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl)))
      | exact (dyadic_le_antisym_nd G D1 a b HD1 Ha Hb
                 (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))
                 (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (wf_fm_DyadicLe G a b Ha Hb) Hba)) ].
Qed.

Lemma min_W2_le_l_nd : forall G Delta a b,
  Forall (wf_fm G) Delta ->
  has_type G a TyW2 ->
  has_type G b TyW2 ->
  muIPV_nd G Delta (FmDyadicLe (TmMinW2 a b) a).
Proof.
  intros G Delta a b HDel Ha Hb; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  apply (bool_eq_true_or_false_nd G Delta (TmDyadicLe a b) _ HDel
           (has_type_DyadicLe _ _ _ Ha Hb)
           (wf_fm_DyadicLe _ _ _ (has_type_MinW2 _ _ _ Ha Hb) Ha)).
  - set (D1 := FmEq TyTwo (TmDyadicLe a b) TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_False; exact Hctx] | exact HDel]).
    pose proof (min_W2_eq_r_of_false_nd G D1 a b HD1 Ha Hb (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Heq.
    pose proof (dyadic_le_false_imp_rev_nd G D1 a b HD1 Ha Hb (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hba.
    exact (nd_iff_r _ _ _ _ _ _
             (ipv_dyadic_le_cong_iff_nd G D1 _ b a a HD1 (has_type_MinW2 _ _ _ Ha Hb) Hb Ha Ha Heq (ND_EqI _ _ G D1 TyW2 a HD1 Ha))
             Hba).
  - set (D1 := FmEq TyTwo (TmDyadicLe a b) TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_DyadicLe; auto | exact HDel]).
    pose proof (min_W2_eq_l_of_le_nd G D1 a b HD1 Ha Hb (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Heq.
    exact (nd_iff_r _ _ _ _ _ _
             (ipv_dyadic_le_cong_iff_nd G D1 _ a a a HD1 (has_type_MinW2 _ _ _ Ha Hb) Ha Ha Ha Heq (ND_EqI _ _ G D1 TyW2 a HD1 Ha))
             (dyadic_le_refl_eq_nd G D1 a HD1 Ha)).
Qed.

Lemma dadd_le_self_l_nd : forall G Delta u v,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmDyadicLe u (TmDyadicAdd u v)).
Proof.
  intros G Delta u v HDel Hu Hv; exact (dadd_le_self_r_nd G Delta u v HDel Hu Hv).
Qed.

Lemma min_W2_step_double_nd : forall G Delta w u p,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  has_type G u TyW2 ->
  has_type G p TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2
      (TmMinW2 w (TmDyadicAdd (TmMinW2 w (TmDyadicAdd u p)) p))
      (TmMinW2 w (TmDyadicAdd u (TmDyadicAdd p p)))).
Proof.
  intros G Delta w u p HDel Hw Hu Hp; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Hup : has_type G (TmDyadicAdd u p) TyW2) by (apply has_type_DyadicAdd; auto).
  assert (Hpp : has_type G (TmDyadicAdd p p) TyW2) by (apply has_type_DyadicAdd; auto).
  assert (Hupp : has_type G (TmDyadicAdd u (TmDyadicAdd p p)) TyW2) by (apply has_type_DyadicAdd; auto).
  assert (Hm1 : has_type G (TmMinW2 w (TmDyadicAdd u p)) TyW2) by (apply has_type_MinW2; auto).
  assert (Hm1p : has_type G (TmDyadicAdd (TmMinW2 w (TmDyadicAdd u p)) p) TyW2) by (apply has_type_DyadicAdd; auto).
  apply (bool_eq_true_or_false_nd G Delta (TmDyadicLe w (TmDyadicAdd u p)) _ HDel
           (has_type_DyadicLe _ _ _ Hw Hup)
           (WF_Eq _ _ _ _ (has_type_MinW2 _ _ _ Hw Hm1p) (has_type_MinW2 _ _ _ Hw Hupp))).
  - (* TmDyadicLe w (u + p) = TmFalse: min(w, u + p) = u + p, and (u + p) + p = u + (p + p) *)
    set (D1 := FmEq TyTwo (TmDyadicLe w (TmDyadicAdd u p)) TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_DyadicLe; auto | apply has_type_False; exact Hctx] | exact HDel]).
    pose proof (min_W2_eq_r_of_false_nd G D1 w (TmDyadicAdd u p) HD1 Hw Hup (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as He1.
    pose proof (ipv_dadd_cong_nd G D1 _ _ p p HD1 Hm1 Hup Hp Hp He1 (ND_EqI _ _ G D1 TyW2 p HD1 Hp)) as He2.
    pose proof (ipv_eq_trans _ _ _ _ _ _ He2 (dadd_assoc_nd G D1 u p p HD1 Hu Hp Hp)) as He3.
    exact (ipv_min_W2_cong_nd G D1 w w _ _ (ND_EqI _ _ G D1 TyW2 w HD1 Hw) He3).
  - (* TmDyadicLe w (u + p) = TmTrue: both sides equal w! *)
    set (D1 := FmEq TyTwo (TmDyadicLe w (TmDyadicAdd u p)) TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_DyadicLe; auto | exact HDel]).
    pose proof (min_W2_eq_l_of_le_nd G D1 w (TmDyadicAdd u p) HD1 Hw Hup (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as He1.
    pose proof (ipv_dadd_cong_nd G D1 _ _ p p HD1 Hm1 Hw Hp Hp He1 (ND_EqI _ _ G D1 TyW2 p HD1 Hp)) as He2.
    assert (Hlhs_w : muIPV_nd G D1 (FmEq TyW2 (TmMinW2 w (TmDyadicAdd (TmMinW2 w (TmDyadicAdd u p)) p)) w)).
    { eapply ipv_eq_trans;
        [ exact (ipv_min_W2_cong_nd G D1 w w _ _ (ND_EqI _ _ G D1 TyW2 w HD1 Hw) He2)
        | exact (min_W2_eq_l_of_le_nd G D1 w (TmDyadicAdd w p) HD1 Hw (has_type_DyadicAdd _ _ _ Hw Hp)
                   (dadd_le_self_l_nd G D1 w p HD1 Hw Hp)) ]. }
    assert (Hw_le_upp : muIPV_nd G D1 (FmDyadicLe w (TmDyadicAdd u (TmDyadicAdd p p)))).
    { pose proof (dyadic_le_trans_nd G D1 w (TmDyadicAdd u p) (TmDyadicAdd (TmDyadicAdd u p) p) HD1
                    Hw Hup (has_type_DyadicAdd _ _ _ Hup Hp)
                    (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))
                    (dadd_le_self_l_nd G D1 (TmDyadicAdd u p) p HD1 Hup Hp)) as Htr.
      exact (nd_iff_l _ _ _ _ _ _
               (ipv_dyadic_le_cong_iff_nd G D1 w w _ _ HD1 Hw Hw (has_type_DyadicAdd _ _ _ Hup Hp) Hupp
                  (ND_EqI _ _ G D1 TyW2 w HD1 Hw) (dadd_assoc_nd G D1 u p p HD1 Hu Hp Hp))
               Htr). }
    exact (ipv_eq_trans _ _ _ _ _ _ Hlhs_w (ipv_eq_sym _ _ _ _ _ (min_W2_eq_l_of_le_nd G D1 w _ HD1 Hw Hupp Hw_le_upp))).
Qed.

Local Opaque TmMinW2.

(** *** 2. Parameterized Dyadic Power of Two [\mathsf{TmPow2W2B}\;B\;k] for [k \sqsubseteq K] *)

Definition TmPow2W2B (B k : tm) : tm :=
  TmCase (TmOut k)
    (TmCons TyTwo TmFalse (TmNil TyTwo))
    (TmCons TyTwo TmTrue (TmUnaryW2B (tm_shift B) (TmVar 0))).

Lemma has_type_Pow2W2B : forall G B k,
  has_type G B TyN1 ->
  has_type G k TyN1 ->
  has_type G (TmPow2W2B B k) TyW2.
Proof.
  intros G B k HB Hk; pose proof (has_type_wf_ctx _ _ _ HB) as Hctx.
  unfold TmPow2W2B.
  apply T_Case with (sigma := TyOne) (tau := TyN1).
  - change (TySum TyOne TyN1) with (unfold_mu FN1); apply T_Out; exact Hk.
  - apply has_type_Cons;
      [ apply has_type_False; apply wf_ctx_cons; [reflexivity | exact Hctx]
      | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]] ].
  - apply has_type_Cons;
      [ apply has_type_True; apply wf_ctx_cons; [reflexivity | exact Hctx]
      | eapply has_type_TmUnaryW2B;
          [ apply has_type_weaken; [reflexivity | exact HB]
          | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ] ].
Qed.

Lemma tm_ren_Pow2W2B : forall xi B k,
  tm_ren xi (TmPow2W2B B k) = TmPow2W2B (tm_ren xi B) (tm_ren xi k).
Proof.
  intros xi B k; unfold TmPow2W2B; cbn [tm_ren];
    rewrite ?tm_ren_Cons, ?tm_ren_False_local, ?tm_ren_True_local, ?tm_ren_Nil, !tm_ren_TmUnaryW2B, up_ren_tm_shift;
    cbn [tm_ren up_ren]; reflexivity.
Qed.

Lemma tm_subst_Pow2W2B : forall sig B k,
  tm_subst sig (TmPow2W2B B k) = TmPow2W2B (tm_subst sig B) (tm_subst sig k).
Proof.
  intros sig B k; unfold TmPow2W2B; cbn [tm_subst];
    rewrite ?tm_subst_Cons, ?tm_subst_False, ?tm_subst_True, ?tm_subst_Nil, !tm_subst_TmUnaryW2B, up_tm_tm_shift;
    cbn [tm_subst up_tm scons]; reflexivity.
Qed.

Lemma pow2B_zero_nd : forall G Delta B,
  Forall (wf_fm G) Delta ->
  has_type G B TyN1 ->
  muIPV_nd G Delta (FmEq TyW2 (TmPow2W2B B TmZeroN1) (TmCons TyTwo TmFalse (TmNil TyTwo))).
Proof.
  intros G Delta B HDel HB; pose proof (has_type_wf_ctx _ _ _ HB) as Hctx.
  unfold TmPow2W2B.
  assert (Hout : muIPV_nd G Delta (FmEq (unfold_mu FN1) (TmOut TmZeroN1) (TmInl TyOne TyN1 TmUnit)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G FN1 (TmInl TyOne TyN1 TmUnit) eq_refl
                                            (T_Inl G TyOne TyN1 TmUnit eq_refl (T_Unit G Hctx)))]).
  set (br1 := TmCons TyTwo TmFalse (TmNil TyTwo)).
  set (br2 := TmCons TyTwo TmTrue (TmUnaryW2B (tm_shift B) (TmVar 0))).
  assert (Hbr1 : has_type (TyOne :: G) br1 TyW2)
    by (apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]).
  assert (Hbr2 : has_type (TyN1 :: G) br2 TyW2)
    by (apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | eapply has_type_TmUnaryW2B; [apply has_type_weaken; [reflexivity | exact HB] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
  assert (Hf_c : has_type (unfold_mu FN1 :: G)
                   (TmCase (TmVar 0) (tm_ren (up_ren S) br1) (tm_ren (up_ren S) br2)) TyW2).
  { apply T_Case with (sigma := TyOne) (tau := TyN1).
    - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
    - apply (has_type_ren (TyOne :: G) (TyOne :: unfold_mu FN1 :: G) (up_ren S) br1 TyW2 Hbr1);
        [repeat (apply wf_ctx_cons; auto) | intros [|i] ty Hi; exact Hi].
    - apply (has_type_ren (TyN1 :: G) (TyN1 :: unfold_mu FN1 :: G) (up_ren S) br2 TyW2 Hbr2);
        [repeat (apply wf_ctx_cons; auto) | intros [|i] ty Hi; exact Hi]. }
  pose proof (ipv_eq_cong G Delta (unfold_mu FN1) TyW2 _ _ _ Hf_c Hout) as Hc.
  assert (Hsub_c : forall v,
    tm_subst0 v (TmCase (TmVar 0) (tm_ren (up_ren S) br1) (tm_ren (up_ren S) br2)) = TmCase v br1 br2).
  { intro v; unfold tm_subst0; cbn [tm_subst scons]; f_equal;
      (rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|i]; reflexivity). }
  rewrite !Hsub_c in Hc.
  eapply ipv_eq_trans; [exact Hc |].
  pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyN1 TyW2 TmUnit br1 br2 eq_refl (T_Unit G Hctx) Hbr1 Hbr2) as Hax.
  unfold br1, tm_subst0 in Hax; rewrite ?tm_subst_Cons, ?tm_subst_False, ?tm_subst_Nil in Hax.
  apply ND_Ax; [exact HDel | exact Hax].
Qed.

Lemma pow2B_succ_nd : forall G Delta B m,
  Forall (wf_fm G) Delta ->
  has_type G B TyN1 ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmEq TyW2 (TmPow2W2B B (TmSucc m)) (TmCons TyTwo TmTrue (TmUnaryW2B B m))).
Proof.
  intros G Delta B m HDel HB Hm; pose proof (has_type_wf_ctx _ _ _ HB) as Hctx.
  unfold TmPow2W2B.
  assert (Hout : muIPV_nd G Delta (FmEq (unfold_mu FN1) (TmOut (TmSucc m)) (TmInr TyOne TyN1 m)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G FN1 (TmInr TyOne TyN1 m) eq_refl
                                            (T_Inr G TyOne TyN1 m eq_refl Hm))]).
  set (br1 := TmCons TyTwo TmFalse (TmNil TyTwo)).
  set (br2 := TmCons TyTwo TmTrue (TmUnaryW2B (tm_shift B) (TmVar 0))).
  assert (Hbr1 : has_type (TyOne :: G) br1 TyW2)
    by (apply has_type_Cons; [apply has_type_False; apply wf_ctx_cons; auto | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto]]).
  assert (Hbr2 : has_type (TyN1 :: G) br2 TyW2)
    by (apply has_type_Cons; [apply has_type_True; apply wf_ctx_cons; auto | eapply has_type_TmUnaryW2B; [apply has_type_weaken; [reflexivity | exact HB] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
  assert (Hf_c : has_type (unfold_mu FN1 :: G)
                   (TmCase (TmVar 0) (tm_ren (up_ren S) br1) (tm_ren (up_ren S) br2)) TyW2).
  { apply T_Case with (sigma := TyOne) (tau := TyN1).
    - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
    - apply (has_type_ren (TyOne :: G) (TyOne :: unfold_mu FN1 :: G) (up_ren S) br1 TyW2 Hbr1);
        [repeat (apply wf_ctx_cons; auto) | intros [|i] ty Hi; exact Hi].
    - apply (has_type_ren (TyN1 :: G) (TyN1 :: unfold_mu FN1 :: G) (up_ren S) br2 TyW2 Hbr2);
        [repeat (apply wf_ctx_cons; auto) | intros [|i] ty Hi; exact Hi]. }
  pose proof (ipv_eq_cong G Delta (unfold_mu FN1) TyW2 _ _ _ Hf_c Hout) as Hc.
  assert (Hsub_c : forall v,
    tm_subst0 v (TmCase (TmVar 0) (tm_ren (up_ren S) br1) (tm_ren (up_ren S) br2)) = TmCase v br1 br2).
  { intro v; unfold tm_subst0; cbn [tm_subst scons]; f_equal;
      (rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|i]; reflexivity). }
  rewrite !Hsub_c in Hc.
  eapply ipv_eq_trans; [exact Hc |].
  pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyN1 TyW2 m br1 br2 eq_refl Hm Hbr1 Hbr2) as Hax.
  unfold br2, tm_subst0 in Hax; rewrite ?tm_subst_Cons, ?tm_subst_True, !tm_subst_TmUnaryW2B, tm_subst_scons_shift in Hax;
    cbn [tm_subst scons] in Hax.
  apply ND_Ax; [exact HDel | exact Hax].
Qed.

(** Bounded unfolding of [\mathsf{TmUnaryW2B}(\mathsf{unary\_w2\_bound}\;N)] for [m \sqsubseteq N] *)
Lemma unary_w2B_zero_of_bound_nd : forall G Delta N,
  Forall (wf_fm G) Delta ->
  has_type G N TyN1 ->
  muIPV_nd G Delta (FmEq TyW2 (TmUnaryW2B (unary_w2_bound N) TmZeroN1) (TmNil TyTwo)).
Proof.
  intros G Delta N HDel HN; pose proof (has_type_wf_ctx _ _ _ HN) as Hctx.
  apply (unary_w2_zero_eq_nd G Delta TyN1 (unary_w2_bound N) HDel (has_type_unary_w2_bound G N HN)).
  assert (Hub0 : muIPV_nd G Delta (FmEq TyN1 (unary_w2_bound TmZeroN1) (nat_tally 3))).
  { unfold unary_w2_bound.
    assert (Hm0 : muIPV_nd G Delta (FmEq TyN1 (TmMul TmZeroN1 (nat_tally 5)) TmZeroN1))
      by (apply ND_Ax; [exact HDel | apply (Ax_N1_MulZero Intuitionistic G (nat_tally 5) (has_type_nat_tally 5 G Hctx))]).
    eapply ipv_eq_trans;
      [ apply ipv_add_cong_nd; [exact Hm0 | apply ND_EqI; [exact HDel | apply has_type_nat_tally; exact Hctx]]
      | apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G (nat_tally 3) (has_type_nat_tally 3 G Hctx))] ]. }
  eapply ipv_sub_eq_l;
    [ apply ipv_eq_sym; eapply ipv_eq_trans;
        [ exact (norm_Nil_eq_3_nd G Delta TyTwo eq_refl Hctx HDel)
        | apply ipv_eq_sym; exact Hub0 ]
    | exact (unary_w2_bound_mono_nd G Delta TmZeroN1 N HDel (has_type_ZeroN1 G Hctx) HN
               (ipv_zero_le_nd G Delta N HDel HN)) ].
Qed.

Lemma unary_w2B_succ_of_bound_nd : forall G Delta N m,
  Forall (wf_fm G) Delta ->
  has_type G N TyN1 ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc m) N) ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmUnaryW2B (unary_w2_bound N) (TmSucc m))
               (TmCons TyTwo TmFalse (TmUnaryW2B (unary_w2_bound N) m))).
Proof.
  intros G Delta N m HDel HN Hm Hsm_le; pose proof (has_type_wf_ctx _ _ _ HN) as Hctx.
  apply (unary_w2_succ_eq_nd G Delta TyN1 (unary_w2_bound N) m HDel (has_type_unary_w2_bound G N HN) Hm).
  assert (Hm_le : muIPV_nd G Delta (FmSub TyN1 TyN1 m N))
    by (exact (ipv_sub_trans _ _ _ _ _ _ _ _ (n_sub_succ_n_nd G Delta m HDel Hm) Hsm_le)).
  pose proof (ipv_inst2 G Delta TyN1 TyN1 m N _ HDel Hm HN unary_w2_len_spec_prv) as Hspec;
    cbn [fm_subst] in Hspec; rewrite !tm_subst_ListLen, !tm_subst_TmUnaryW2B, !tm_subst_unary_w2_bound in Hspec;
    cbn [tm_subst scons] in Hspec.
  pose proof (ND_AndE2 _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hspec Hm_le)) as Hnm.
  assert (HubS : muIPV_nd G Delta
    (FmEq TyN1 (unary_w2_bound (TmSucc m)) (TmAdd (nat_tally 5) (unary_w2_bound m)))).
  { unfold unary_w2_bound.
    assert (Hms : muIPV_nd G Delta (FmEq TyN1 (TmMul (TmSucc m) (nat_tally 5)) (TmAdd (nat_tally 5) (TmMul m (nat_tally 5)))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N1_MulSucc Intuitionistic G m (nat_tally 5) Hm (has_type_nat_tally 5 G Hctx))]).
    pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (nat_tally 5) (TmMul m (nat_tally 5)) (nat_tally 3) _
                  HDel (has_type_nat_tally 5 G Hctx)
                  (T_Mul G m (nat_tally 5) Hm (has_type_nat_tally 5 G Hctx))
                  (has_type_nat_tally 3 G Hctx) add_assoc_prv) as Hassoc;
      cbn [fm_subst tm_subst scons] in Hassoc.
    eapply ipv_eq_trans;
      [ apply ipv_add_cong_nd; [exact Hms | apply ND_EqI; [exact HDel | apply has_type_nat_tally; exact Hctx]]
      | exact Hassoc ]. }
  assert (Hcn : muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmCons TyTwo TmFalse (TmUnaryW2B (unary_w2_bound N) m)))
               (unary_w2_bound (TmSucc m)))).
  { eapply ipv_eq_trans;
      [ apply norm_ConsW2_eq_nd;
          [exact HDel | apply has_type_False; exact Hctx | eapply has_type_TmUnaryW2B; [apply has_type_unary_w2_bound; exact HN | exact Hm]]
      | eapply ipv_eq_trans;
          [ apply ipv_add_cong_nd; [apply ND_EqI; [exact HDel | apply has_type_nat_tally; exact Hctx] | exact Hnm]
          | apply ipv_eq_sym; exact HubS ] ]. }
  eapply ipv_sub_eq_l;
    [ apply ipv_eq_sym; exact Hcn
    | exact (unary_w2_bound_mono_nd G Delta (TmSucc m) N HDel (has_type_Succ _ _ Hm) HN Hsm_le) ].
Qed.

Lemma succ_dadd_unaryB_nd : forall G Delta N m,
  Forall (wf_fm G) Delta ->
  has_type G N TyN1 ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 m N) ->
  muIPV_nd G Delta
    (FmEq TyW2
      (TmDyadicSucc (TmDyadicAdd (TmUnaryW2B (unary_w2_bound N) m) (TmUnaryW2B (unary_w2_bound N) m)))
      (TmCons TyTwo TmFalse (TmUnaryW2B (unary_w2_bound N) m))).
Proof.
  intros G Delta N m HDel HN Hm Hm_le; pose proof (has_type_wf_ctx _ _ _ HN) as Hctx.
  assert (Hc1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (N1 := tm_shift N); assert (HN1 : has_type (TyN1 :: G) N1 TyN1) by (apply has_type_weaken; [reflexivity | exact HN]).
  set (B1 := unary_w2_bound N1); assert (HB1 : has_type (TyN1 :: G) B1 TyN1) by (apply has_type_unary_w2_bound; exact HN1).
  set (phi := FmImp (FmSub TyN1 TyN1 (TmVar 0) N1)
                (FmEq TyW2
                  (TmDyadicSucc (TmDyadicAdd (TmUnaryW2B B1 (TmVar 0)) (TmUnaryW2B B1 (TmVar 0))))
                  (TmCons TyTwo TmFalse (TmUnaryW2B B1 (TmVar 0))))).
  assert (Hwphi : wf_fm (TyN1 :: G) phi)
    by (apply WF_Imp;
          [ apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | exact HN1]
          | apply WF_Eq;
              [ apply has_type_DyadicSucc, has_type_DyadicAdd; (eapply has_type_TmUnaryW2B; [exact HB1 | apply T_Var; [exact Hc1 | reflexivity]])
              | apply has_type_Cons; [apply has_type_False; exact Hc1 | eapply has_type_TmUnaryW2B; [exact HB1 | apply T_Var; [exact Hc1 | reflexivity]]] ] ]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 m phi)).
  { apply (ipv_n1_ind_nd G Delta m phi HDel Hm Hwphi (D0_Imp _ _ (D0_Sub _ _ _ _) (D0_Eq _ _ _))).
    - (* Base m = 0 *)
      unfold phi, B1, N1, fm_subst0; cbn [fm_subst];
        rewrite !tm_subst_DyadicSucc, !tm_subst_DyadicAdd, ?tm_subst_Cons, ?tm_subst_False, !tm_subst_TmUnaryW2B, !tm_subst_unary_w2_bound, !tm_subst_scons_shift;
        cbn [tm_subst scons].
      apply ND_ImpI; [apply WF_Sub; [apply has_type_ZeroN1; exact Hctx | exact HN] |].
      set (D1 := FmSub TyN1 TyN1 TmZeroN1 N :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; [apply has_type_ZeroN1; exact Hctx | exact HN] | exact HDel]).
      assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
      assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
      assert (Hu0 : has_type G (TmUnaryW2B (unary_w2_bound N) TmZeroN1) TyW2)
        by (eapply has_type_TmUnaryW2B; [apply has_type_unary_w2_bound; exact HN | apply has_type_ZeroN1; exact Hctx]).
      pose proof (unary_w2B_zero_of_bound_nd G D1 N HD1 HN) as Hz.
      pose proof (ipv_dadd_cong_nd G D1 _ _ _ _ HD1 Hu0 Hnil Hu0 Hnil Hz Hz) as Hadd0.
      pose proof (ipv_eq_trans _ _ _ _ _ _ Hadd0 (dadd_nil_nil_nd G D1 Hctx HD1)) as Hadd_nil.
      assert (Hfs : has_type (TyW2 :: G) (TmDyadicSucc (TmVar 0)) TyW2)
        by (apply has_type_DyadicSucc, T_Var; [exact (wf_ctx_cons TyW2 G eq_refl Hctx) | reflexivity]).
      pose proof (ipv_eq_cong G D1 TyW2 TyW2 _ _ _ Hfs Hadd_nil) as Hsucc0;
        unfold tm_subst0 in Hsucc0; rewrite !tm_subst_DyadicSucc in Hsucc0; cbn [tm_subst scons] in Hsucc0.
      eapply ipv_eq_trans; [exact Hsucc0 |].
      eapply ipv_eq_trans; [apply dyadic_succ_nil_nd; [exact Hctx | exact HD1] |].
      apply ipv_cons_cong_W2_nd;
        [ exact HD1 | exact Hff | exact Hff | exact Hnil | exact Hu0
        | apply ND_EqI; [exact HD1 | exact Hff]
        | apply ipv_eq_sym; exact Hz ].
    - (* Step m -> S m in TyN1 :: G *)
      set (G1 := TyN1 :: G).
      assert (Hm' : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
      assert (Hff1 : has_type G1 TmFalse TyTwo) by (apply has_type_False; exact Hc1).
      assert (Htt1 : has_type G1 TmTrue TyTwo) by (apply has_type_True; exact Hc1).
      assert (Hum' : has_type G1 (TmUnaryW2B B1 (TmVar 0)) TyW2)
        by (eapply has_type_TmUnaryW2B; [exact HB1 | exact Hm']).
      assert (Husm' : has_type G1 (TmUnaryW2B B1 (TmSucc (TmVar 0))) TyW2)
        by (eapply has_type_TmUnaryW2B; [exact HB1 | apply has_type_Succ; exact Hm']).
      set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [exact Hwphi | apply Forall_map_fm_shift; auto]).
      replace (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) phi)
        with (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) N1)
                (FmEq TyW2
                  (TmDyadicSucc (TmDyadicAdd (TmUnaryW2B B1 (TmSucc (TmVar 0))) (TmUnaryW2B B1 (TmSucc (TmVar 0)))))
                  (TmCons TyTwo TmFalse (TmUnaryW2B B1 (TmSucc (TmVar 0)))))).
      2: { unfold phi, B1, N1; cbn [fm_subst];
             rewrite !tm_subst_DyadicSucc, !tm_subst_DyadicAdd, ?tm_subst_Cons, ?tm_subst_False, !tm_subst_TmUnaryW2B, !tm_subst_unary_w2_bound, !tm_subst_step_shift;
             cbn [tm_subst scons]; reflexivity. }
      apply ND_ImpI; [apply WF_Sub; [apply has_type_Succ; exact Hm' | exact HN1] |].
      set (D2 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) N1 :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Sub; [apply has_type_Succ; exact Hm' | exact HN1] | exact HD1]).
      assert (Hm'_le : muIPV_nd G1 D2 (FmSub TyN1 TyN1 (TmVar 0) N1))
        by (exact (ipv_sub_trans _ _ _ _ _ _ _ _ (n_sub_succ_n_nd G1 D2 (TmVar 0) HD2 Hm')
                     (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl)))).
      assert (HIH : muIPV_nd G1 D2
        (FmEq TyW2
          (TmDyadicSucc (TmDyadicAdd (TmUnaryW2B B1 (TmVar 0)) (TmUnaryW2B B1 (TmVar 0))))
          (TmCons TyTwo TmFalse (TmUnaryW2B B1 (TmVar 0)))))
        by (exact (ND_ImpE _ _ _ _ _ _
                     (ND_Hyp _ _ G1 D2 phi Hc1 HD2 (or_intror (or_introl eq_refl)))
                     Hm'_le)).
      pose proof (unary_w2B_succ_of_bound_nd G1 D2 N1 (TmVar 0) HD2 HN1 Hm'
                    (ND_Hyp _ _ G1 D2 _ Hc1 HD2 (or_introl eq_refl))) as HuS; fold B1 in HuS.
      assert (Hfu : has_type G1 (TmCons TyTwo TmFalse (TmUnaryW2B B1 (TmVar 0))) TyW2)
        by (apply has_type_Cons; [exact Hff1 | exact Hum']).
      pose proof (ipv_dadd_cong_nd G1 D2 _ _ _ _ HD2 Husm' Hfu Husm' Hfu HuS HuS) as Hadd1.
      pose proof (proj1 (dadd_cons_eqs_nd G1 D2 (TmUnaryW2B B1 (TmVar 0)) (TmUnaryW2B B1 (TmVar 0)) HD2 Hum' Hum')) as Hadd2.
      assert (Hfs : has_type (TyW2 :: G1) (TmDyadicSucc (TmVar 0)) TyW2)
        by (apply has_type_DyadicSucc, T_Var; [exact (wf_ctx_cons TyW2 G1 eq_refl Hc1) | reflexivity]).
      pose proof (ipv_eq_cong G1 D2 TyW2 TyW2 _ _ _ Hfs (ipv_eq_trans _ _ _ _ _ _ Hadd1 Hadd2)) as Hsucc1;
        unfold tm_subst0 in Hsucc1; rewrite !tm_subst_DyadicSucc in Hsucc1; cbn [tm_subst scons] in Hsucc1.
      eapply ipv_eq_trans; [exact Hsucc1 |].
      eapply ipv_eq_trans; [apply dyadic_succ_bit1_nd; [exact HD2 | apply has_type_DyadicAdd; exact Hum'] |].
      eapply ipv_eq_trans;
        [ apply ipv_cons_cong_W2_nd;
            [ exact HD2 | exact Hff1 | exact Hff1
            | apply has_type_DyadicSucc, has_type_DyadicAdd; exact Hum' | exact Hfu
            | apply ND_EqI; [exact HD2 | exact Hff1] | exact HIH ]
        | apply ipv_cons_cong_W2_nd;
            [ exact HD2 | exact Hff1 | exact Hff1 | exact Hfu | exact Husm'
            | apply ND_EqI; [exact HD2 | exact Hff1] | apply ipv_eq_sym; exact HuS ] ]. }
  unfold phi, B1, N1, fm_subst0 in Hprv; cbn [fm_subst] in Hprv;
    rewrite !tm_subst_DyadicSucc, !tm_subst_DyadicAdd, ?tm_subst_Cons, ?tm_subst_False, !tm_subst_TmUnaryW2B, !tm_subst_unary_w2_bound, !tm_subst_scons_shift in Hprv;
    cbn [tm_subst scons] in Hprv.
  exact (ND_ImpE _ _ _ _ _ _ Hprv Hm_le).
Qed.

(** Doubling Law: [2^{k+1} =_{\mathsf{W}_2} 2^k +_{\mathsf{W}_2} 2^k] for [k \sqsubseteq N] *)
Lemma pow2B_double_nd : forall G Delta N k,
  Forall (wf_fm G) Delta ->
  has_type G N TyN1 ->
  has_type G k TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 k N) ->
  muIPV_nd G Delta
    (FmEq TyW2
      (TmPow2W2B (unary_w2_bound N) (TmSucc k))
      (TmDyadicAdd (TmPow2W2B (unary_w2_bound N) k) (TmPow2W2B (unary_w2_bound N) k))).
Proof.
  intros G Delta N k HDel HN Hk Hk_le; pose proof (has_type_wf_ctx _ _ _ HN) as Hctx.
  set (B := unary_w2_bound N).
  assert (HB : has_type G B TyN1) by (apply has_type_unary_w2_bound; exact HN).
  set (GoalD := FmEq TyW2 (TmPow2W2B B (TmSucc k)) (TmDyadicAdd (TmPow2W2B B k) (TmPow2W2B B k))).
  assert (HwGD : wf_fm G GoalD)
    by (apply WF_Eq; [apply has_type_Pow2W2B; [exact HB | apply has_type_Succ; exact Hk] | apply has_type_DyadicAdd; apply has_type_Pow2W2B; auto]).
  eapply ND_OrE; [apply n1_cases_or_nd; [exact HDel | exact Hk] | |].
  - (* Case k = 0 *)
    set (D1 := FmEq TyN1 k TmZeroN1 :: Delta).
    assert (Hz0 : has_type G TmZeroN1 TyN1) by (apply has_type_ZeroN1; exact Hctx).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hk | exact Hz0] | exact HDel]).
    assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
    assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
    assert (Hf_p : has_type (TyN1 :: G) (TmPow2W2B (tm_shift B) (TmVar 0)) TyW2)
      by (apply has_type_Pow2W2B; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    assert (Hf_ps : has_type (TyN1 :: G) (TmPow2W2B (tm_shift B) (TmSucc (TmVar 0))) TyW2)
      by (apply has_type_Pow2W2B; [apply has_type_weaken; auto | apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    pose proof (ipv_eq_cong G D1 TyN1 TyW2 _ _ _ Hf_p (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hp_k0;
      unfold tm_subst0 in Hp_k0; rewrite !tm_subst_Pow2W2B, !tm_subst_scons_shift in Hp_k0; cbn [tm_subst scons] in Hp_k0.
    pose proof (ipv_eq_cong G D1 TyN1 TyW2 _ _ _ Hf_ps (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hps_k0;
      unfold tm_subst0 in Hps_k0; rewrite !tm_subst_Pow2W2B, !tm_subst_scons_shift in Hps_k0; cbn [tm_subst scons] in Hps_k0.
    pose proof (ipv_eq_trans _ _ _ _ _ _ Hp_k0 (pow2B_zero_nd G D1 B HD1 HB)) as Hpk_eq.
    assert (Hlhs : muIPV_nd G D1 (FmEq TyW2 (TmPow2W2B B (TmSucc k)) (TmCons TyTwo TmTrue (TmNil TyTwo)))).
    { eapply ipv_eq_trans; [exact Hps_k0 |].
      eapply ipv_eq_trans; [apply pow2B_succ_nd; [exact HD1 | exact HB | exact Hz0] |].
      apply ipv_cons_cong_W2_nd;
        [ exact HD1 | exact Htt | exact Htt
        | eapply has_type_TmUnaryW2B; [exact HB | exact Hz0] | exact Hnil
        | apply ND_EqI; [exact HD1 | exact Htt]
        | exact (unary_w2B_zero_of_bound_nd G D1 N HD1 HN) ]. }
    assert (Hrhs : muIPV_nd G D1 (FmEq TyW2 (TmDyadicAdd (TmPow2W2B B k) (TmPow2W2B B k)) (TmCons TyTwo TmTrue (TmNil TyTwo)))).
    { eapply ipv_eq_trans;
        [ exact (ipv_dadd_cong_nd G D1 _ _ _ _ HD1
                   (has_type_Pow2W2B _ _ _ HB Hk) (has_type_Cons _ _ _ _ Hff Hnil)
                   (has_type_Pow2W2B _ _ _ HB Hk) (has_type_Cons _ _ _ _ Hff Hnil)
                   Hpk_eq Hpk_eq) |].
      eapply ipv_eq_trans; [exact (proj1 (dadd_cons_eqs_nd G D1 (TmNil TyTwo) (TmNil TyTwo) HD1 Hnil Hnil)) |].
      apply ipv_cons_cong_W2_nd;
        [ exact HD1 | exact Htt | exact Htt | apply has_type_DyadicAdd; exact Hnil | exact Hnil
        | apply ND_EqI; [exact HD1 | exact Htt]
        | exact (dadd_nil_nil_nd G D1 Hctx HD1) ]. }
    exact (ipv_eq_trans _ _ _ _ _ _ Hlhs (ipv_eq_sym _ _ _ _ _ Hrhs)).
  - (* Case k = S m with m \sqsubseteq k *)
    set (ExS := FmBExistsSub TyN1 TyN1 k (FmEq TyN1 (tm_shift k) (TmSucc (TmVar 0)))).
    assert (HwExS : wf_fm G ExS)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hk | apply WF_Eq; [apply has_type_weaken; auto | apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) G (ExS :: Delta) TyN1 TyN1 k
              (FmEq TyN1 (tm_shift k) (TmSucc (TmVar 0))) GoalD HwGD Hk
              (ND_Hyp _ _ G (ExS :: Delta) ExS Hctx (Forall_cons _ HwExS HDel) (or_introl eq_refl))).
    set (G1 := TyN1 :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hc1 | reflexivity]).
    assert (Hk1 : has_type G1 (tm_shift k) TyN1) by (apply has_type_weaken; [reflexivity | exact Hk]).
    assert (HN1 : has_type G1 (tm_shift N) TyN1) by (apply has_type_weaken; [reflexivity | exact HN]).
    set (B1 := tm_shift B); assert (HB1 : has_type G1 B1 TyN1) by (apply has_type_weaken; [reflexivity | exact HB]).
    assert (HB1_eq : B1 = unary_w2_bound (tm_shift N)) by (unfold B1, B, tm_shift; rewrite tm_ren_unary_w2_bound; reflexivity).
    set (D1 := FmSub TyN1 TyN1 (TmVar 0) (tm_shift k)
               :: FmEq TyN1 (tm_shift k) (TmSucc (TmVar 0))
               :: map fm_shift (ExS :: Delta)).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hk1 | apply has_type_Succ; exact Hm] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    unfold GoalD, fm_shift; cbn [fm_ren tm_ren];
      rewrite !tm_ren_DyadicAdd, !tm_ren_Pow2W2B; fold B1 (tm_shift k).
    assert (Hff1 : has_type G1 TmFalse TyTwo) by (apply has_type_False; exact Hc1).
    assert (Htt1 : has_type G1 TmTrue TyTwo) by (apply has_type_True; exact Hc1).
    assert (Hum : has_type G1 (TmUnaryW2B B1 (TmVar 0)) TyW2) by (eapply has_type_TmUnaryW2B; [exact HB1 | exact Hm]).
    assert (Hk1_le_N1 : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (tm_shift k) (tm_shift N))).
    { pose proof (ND_Weak _ _ _ _ TyN1 _ eq_refl Hk_le) as Hw.
      exact (ND_WeakHyp _ _ G1 (map fm_shift Delta) D1 _ HD1 (fun f Hf => or_intror (or_intror (or_intror Hf))) Hw). }
    assert (Hsm_le_N1 : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (tm_shift N)))
      by (eapply ipv_sub_eq_l; [apply ND_Hyp; [exact Hc1 | exact HD1 | right; left; reflexivity] | exact Hk1_le_N1]).
    assert (Hm_le_N1 : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmVar 0) (tm_shift N)))
      by (exact (ipv_sub_trans _ _ _ _ _ _ _ _ (ND_Hyp _ _ G1 D1 _ Hc1 HD1 (or_introl eq_refl)) Hk1_le_N1)).
    assert (Hf_p : has_type (TyN1 :: G1) (TmPow2W2B (tm_shift B1) (TmVar 0)) TyW2)
      by (apply has_type_Pow2W2B; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    assert (Hf_ps : has_type (TyN1 :: G1) (TmPow2W2B (tm_shift B1) (TmSucc (TmVar 0))) TyW2)
      by (apply has_type_Pow2W2B; [apply has_type_weaken; auto | apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 TyN1 TyW2 _ _ _ Hf_p (ND_Hyp _ _ G1 D1 _ Hc1 HD1 (or_intror (or_introl eq_refl)))) as Hp_k1;
      unfold tm_subst0 in Hp_k1; rewrite !tm_subst_Pow2W2B, !tm_subst_scons_shift in Hp_k1; cbn [tm_subst scons] in Hp_k1.
    pose proof (ipv_eq_cong G1 D1 TyN1 TyW2 _ _ _ Hf_ps (ND_Hyp _ _ G1 D1 _ Hc1 HD1 (or_intror (or_introl eq_refl)))) as Hps_k1;
      unfold tm_subst0 in Hps_k1; rewrite !tm_subst_Pow2W2B, !tm_subst_scons_shift in Hps_k1; cbn [tm_subst scons] in Hps_k1.
    pose proof (ipv_eq_trans _ _ _ _ _ _ Hp_k1 (pow2B_succ_nd G1 D1 B1 (TmVar 0) HD1 HB1 Hm)) as Hpk1_eq.
    pose proof (unary_w2B_succ_of_bound_nd G1 D1 (tm_shift N) (TmVar 0) HD1 HN1 Hm Hsm_le_N1) as HuS;
      rewrite <- HB1_eq in HuS.
    assert (Hlhs : muIPV_nd G1 D1
      (FmEq TyW2 (TmPow2W2B B1 (TmSucc (tm_shift k)))
                 (TmCons TyTwo TmTrue (TmCons TyTwo TmFalse (TmUnaryW2B B1 (TmVar 0)))))).
    { eapply ipv_eq_trans; [exact Hps_k1 |].
      eapply ipv_eq_trans; [apply pow2B_succ_nd; [exact HD1 | exact HB1 | apply has_type_Succ; exact Hm] |].
      apply ipv_cons_cong_W2_nd;
        [ exact HD1 | exact Htt1 | exact Htt1
        | eapply has_type_TmUnaryW2B; [exact HB1 | apply has_type_Succ; exact Hm]
        | apply has_type_Cons; [exact Hff1 | exact Hum]
        | apply ND_EqI; [exact HD1 | exact Htt1] | exact HuS ]. }
    assert (Hrhs : muIPV_nd G1 D1
      (FmEq TyW2 (TmDyadicAdd (TmPow2W2B B1 (tm_shift k)) (TmPow2W2B B1 (tm_shift k)))
                 (TmCons TyTwo TmTrue (TmCons TyTwo TmFalse (TmUnaryW2B B1 (TmVar 0)))))).
    { eapply ipv_eq_trans;
        [ exact (ipv_dadd_cong_nd G1 D1 _ _ _ _ HD1
                   (has_type_Pow2W2B _ _ _ HB1 Hk1) (has_type_Cons _ _ _ _ Htt1 Hum)
                   (has_type_Pow2W2B _ _ _ HB1 Hk1) (has_type_Cons _ _ _ _ Htt1 Hum)
                   Hpk1_eq Hpk1_eq) |].
      eapply ipv_eq_trans; [exact (proj2 (proj2 (proj2 (dadd_cons_eqs_nd G1 D1 (TmUnaryW2B B1 (TmVar 0)) (TmUnaryW2B B1 (TmVar 0)) HD1 Hum Hum)))) |].
      pose proof (succ_dadd_unaryB_nd G1 D1 (tm_shift N) (TmVar 0) HD1 HN1 Hm Hm_le_N1) as Hsdu;
        rewrite <- HB1_eq in Hsdu.
      apply ipv_cons_cong_W2_nd;
        [ exact HD1 | exact Htt1 | exact Htt1
        | apply has_type_DyadicSucc, has_type_DyadicAdd; exact Hum
        | apply has_type_Cons; [exact Hff1 | exact Hum]
        | apply ND_EqI; [exact HD1 | exact Htt1] | exact Hsdu ]. }
    exact (ipv_eq_trans _ _ _ _ _ _ Hlhs (ipv_eq_sym _ _ _ _ _ Hrhs)).
Qed.

(** Top majorization: [w \le_{\mathsf{W}_2} \mathsf{TmPow2W2B}(\mathsf{unary\_w2\_bound}\;N)\;(\mathsf{TmSucc}\;\|w\|)]
    whenever [\mathsf{TmSucc}\;\|w\| \sqsubseteq N]. *)
Lemma zeros_W2_le_self_nd : forall G Delta u,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  muIPV_nd G Delta (FmDyadicLe (TmZerosW2 u) u).
Proof.
  intros G Delta u HDel Hu; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (phi := FmDyadicLe (TmZerosW2 (TmVar 0)) (TmVar 0)).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (apply wf_fm_DyadicLe; [apply has_type_ZerosW2, T_Var; [exact Hc1 | reflexivity] | apply T_Var; [exact Hc1 | reflexivity]]).
  assert (Hprv : muIPV_nd G Delta (fm_subst0 u phi)).
  { apply (ipv_list_ind_nd G Delta TyTwo u phi eq_refl HDel Hu Hwphi (is_Delta0_DyadicLe _ _)).
    - unfold phi, FmDyadicLe, fm_subst0; cbn [fm_subst];
        rewrite !tm_subst_DyadicLe, !tm_subst_ZerosW2, ?tm_subst_True; cbn [tm_subst scons]; rewrite ?tm_subst_Nil.
      eapply ipv_eq_trans;
        [ apply ipv_dyadic_le_eq_cong_nd;
            [ exact (bit_pad_nil_nd false G Delta Hctx HDel)
            | apply ND_EqI; [exact HDel | apply has_type_Nil; [reflexivity | exact Hctx]] ]
        | apply dyadic_le_refl_eq_nd; [exact HDel | apply has_type_Nil; [reflexivity | exact Hctx]] ].
    - set (G2 := TyW2 :: TyTwo :: G); assert (Hc2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
      set (D1 := fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta)).
      assert (HD1 : Forall (wf_fm G2) D1)
        by (constructor; [apply (wf_fm_ren (TyW2 :: G) G2 (up_ren S) phi Hwphi Hc2); intros [|i] a Ha; exact Ha | repeat (apply Forall_map_fm_shift; auto)]).
      assert (Hb : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hu' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hc2 | reflexivity]).
      assert (Hff : has_type G2 TmFalse TyTwo) by (apply has_type_False; exact Hc2).
      assert (Htt : has_type G2 TmTrue TyTwo) by (apply has_type_True; exact Hc2).
      assert (HIH : muIPV_nd G2 D1 (FmDyadicLe (TmZerosW2 (TmVar 0)) (TmVar 0))).
      { assert (H0 : muIPV_nd G2 D1 (fm_ren (up_ren S) phi)) by (apply ND_Hyp; [exact Hc2 | exact HD1 | left; reflexivity]).
        unfold phi, FmDyadicLe in H0; cbn [fm_ren] in H0; rewrite !tm_ren_DyadicLe, !tm_ren_ZerosW2, ?tm_ren_True_local in H0;
          cbn [tm_ren up_ren] in H0; exact H0. }
      unfold phi, FmDyadicLe; cbn [fm_subst];
        rewrite !tm_subst_DyadicLe, !tm_subst_ZerosW2, ?tm_subst_True; cbn [tm_subst scons]; rewrite ?tm_subst_Cons.
      eapply ipv_eq_trans;
        [ apply ipv_dyadic_le_eq_cong_nd;
            [ exact (bit_pad_cons_nd false G2 D1 (TmVar 1) (TmVar 0) HD1 Hb Hu')
            | apply ND_EqI; [exact HD1 | apply has_type_Cons; [exact Hb | exact Hu']] ] |].
      eapply ND_OrE; [apply two_exhaust_nd; [exact HD1 | exact Hb] | |].
      + set (D2 := FmEq TyTwo (TmVar 1) TmFalse :: D1); assert (HD2 : Forall (wf_fm G2) D2) by (constructor; [apply WF_Eq; auto | exact HD1]).
        eapply ipv_eq_trans;
          [ apply ipv_dyadic_le_eq_cong_nd;
              [ apply ND_EqI; [exact HD2 | apply has_type_Cons; [exact Hff | apply has_type_ZerosW2; exact Hu']]
              | apply ipv_cons_cong_W2_nd; [exact HD2 | exact Hb | exact Hff | exact Hu' | exact Hu' | apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity] | apply ND_EqI; auto] ]
          | eapply ipv_eq_trans;
              [ exact (proj1 (dyadic_le_cons_eqs_nd G2 D2 (TmZerosW2 (TmVar 0)) (TmVar 0) HD2 (has_type_ZerosW2 _ _ Hu') Hu'))
              | exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq G2 TyTwo (TmVar 1) TmFalse Hb Hff) HIH) ] ].
      + set (D2 := FmEq TyTwo (TmVar 1) TmTrue :: D1); assert (HD2 : Forall (wf_fm G2) D2) by (constructor; [apply WF_Eq; auto | exact HD1]).
        eapply ipv_eq_trans;
          [ apply ipv_dyadic_le_eq_cong_nd;
              [ apply ND_EqI; [exact HD2 | apply has_type_Cons; [exact Hff | apply has_type_ZerosW2; exact Hu']]
              | apply ipv_cons_cong_W2_nd; [exact HD2 | exact Hb | exact Htt | exact Hu' | exact Hu' | apply ND_Hyp; [exact Hc2 | exact HD2 | left; reflexivity] | apply ND_EqI; auto] ]
          | eapply ipv_eq_trans;
              [ exact (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd G2 D2 (TmZerosW2 (TmVar 0)) (TmVar 0) HD2 (has_type_ZerosW2 _ _ Hu') Hu'))))
              | exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq G2 TyTwo (TmVar 1) TmTrue Hb Htt) HIH) ] ]. }
  unfold phi, FmDyadicLe, fm_subst0 in Hprv; cbn [fm_subst] in Hprv;
    rewrite !tm_subst_DyadicLe, !tm_subst_ZerosW2, ?tm_subst_True in Hprv; cbn [tm_subst scons] in Hprv; exact Hprv.
Qed.

Lemma w_le_pow2B_succ_norm_nd : forall G Delta N w,
  Forall (wf_fm G) Delta ->
  has_type G N TyN1 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) N) ->
  muIPV_nd G Delta
    (FmDyadicLe w (TmPow2W2B (unary_w2_bound N) (TmSucc (TmNorm w)))).
Proof.
  intros G Delta N w HDel HN Hw Hnw_le; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  set (B := unary_w2_bound N); assert (HB : has_type G B TyN1) by (apply has_type_unary_w2_bound; exact HN).
  assert (Hnw : has_type G (TmNorm w) TyN1) by (eapply T_Norm; exact Hw).
  set (u := TmUnaryW2B B (TmNorm w)).
  assert (Hu : has_type G u TyW2) by (eapply has_type_TmUnaryW2B; [exact HB | exact Hnw]).
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  (* 1. ||w|| = TmListLen TyTwo u \sqsubseteq ||u||, so w <=_W2 TmOnesW2 u *)
  pose proof (ipv_inst2 G Delta TyN1 TyN1 (TmNorm w) N _ HDel Hnw HN unary_w2_len_spec_prv) as Hspec;
    cbn [fm_subst] in Hspec; rewrite !tm_subst_ListLen, !tm_subst_TmUnaryW2B, !tm_subst_unary_w2_bound in Hspec;
    cbn [tm_subst scons] in Hspec.
  pose proof (ND_AndE1 _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hspec Hnw_le)) as Hlen_u; fold B u in Hlen_u.
  assert (Hnw_le_nu : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm u)))
    by (eapply ipv_sub_eq_l; [exact Hlen_u | exact (list_len_le_norm_W2_nd G Delta u HDel Hu)]).
  pose proof (dyadic_le_ones_of_norm_le_nd G Delta w u HDel Hw Hu Hnw_le_nu) as Hw_le_ones.
  (* 2. TmOnesW2 u <=_W2 succ(TmOnesW2 u) = ff :: TmZerosW2 u <=_W2 tt :: u = TmPow2W2B B (S ||w||) *)
  pose proof (dyadic_le_self_succ_nd G Delta (TmOnesW2 u) HDel (has_type_OnesW2 _ _ Hu)) as Hones_le_succ.
  pose proof (ipv_eq_trans _ _ _ _ _ _
                (dyadic_succ_ones_nd G Delta TmFalse u HDel Hff Hu)
                (bit_pad_cons_nd false G Delta TmFalse u HDel Hff Hu)) as Hsucc_eq_ffz.
  assert (Hffz_le_ttu : muIPV_nd G Delta
    (FmDyadicLe (TmCons TyTwo TmFalse (TmZerosW2 u)) (TmCons TyTwo TmTrue u))).
  { unfold FmDyadicLe.
    eapply ipv_eq_trans;
      [ exact (proj1 (proj2 (proj2 (dyadic_le_cons_eqs_nd G Delta (TmZerosW2 u) u HDel (has_type_ZerosW2 _ _ Hu) Hu))))
      | exact (zeros_W2_le_self_nd G Delta u HDel Hu) ]. }
  pose proof (nd_iff_r _ _ _ _ _ _
                (ipv_dyadic_le_cong_iff_nd G Delta _ _ (TmCons TyTwo TmTrue u) (TmCons TyTwo TmTrue u) HDel
                   (has_type_DyadicSucc _ _ (has_type_OnesW2 _ _ Hu))
                   (has_type_Cons _ _ _ _ Hff (has_type_ZerosW2 _ _ Hu))
                   (has_type_Cons _ _ _ _ Htt Hu) (has_type_Cons _ _ _ _ Htt Hu)
                   Hsucc_eq_ffz (ND_EqI _ _ G Delta TyW2 _ HDel (has_type_Cons _ _ _ _ Htt Hu)))
                Hffz_le_ttu) as Hsucc_le_ttu.
  pose proof (dyadic_le_trans_nd G Delta w (TmOnesW2 u) (TmCons TyTwo TmTrue u) HDel
                Hw (has_type_OnesW2 _ _ Hu) (has_type_Cons _ _ _ _ Htt Hu)
                Hw_le_ones
                (dyadic_le_trans_nd G Delta (TmOnesW2 u) (TmDyadicSucc (TmOnesW2 u)) (TmCons TyTwo TmTrue u) HDel
                   (has_type_OnesW2 _ _ Hu) (has_type_DyadicSucc _ _ (has_type_OnesW2 _ _ Hu)) (has_type_Cons _ _ _ _ Htt Hu)
                   Hones_le_succ Hsucc_le_ttu)) as Hw_le_ttu.
  exact (nd_iff_r _ _ _ _ _ _
           (ipv_dyadic_le_cong_iff_nd G Delta w w _ _ HDel
              Hw Hw (has_type_Pow2W2B _ _ _ HB (has_type_Succ _ _ Hnw)) (has_type_Cons _ _ _ _ Htt Hu)
              (ND_EqI _ _ G Delta TyW2 w HDel Hw) (pow2B_succ_nd G Delta B (TmNorm w) HDel HB Hnw))
           Hw_le_ttu).
Qed.

Local Opaque TmPow2W2B.

(** *** 3. Buss's Interval-Doubling Inclusion [\mu T^i_2 \subseteq \mu S^{i+1}_2] and Theorem 7.8(c) *)

Theorem muTi2_to_muSi2_succ : forall i G chi,
  muTi2_prv i G chi ->
  muSi2_prv (S i) G chi.
Proof.
  intros i G chi Hprv.
  apply (proj2 (proj1 (proj2 (thm_7_6_muSi2_equivalences i G chi)))).
  revert G chi Hprv; apply cl_hilbert_transfer.
  intros G psi0 [G0 phi Hb | G0 w phi Hw Hwphi Hsig].
  - apply H_Ax, Ax_Pi2_IND_Base; exact Hb.
  - apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPi2_IND_axiom (S i)) (muPi2_IND_axiom_wf (S i)) G0 _)).
    pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    set (Prem := FmAnd (fm_subst0 (TmNil TyTwo) phi)
                   (FmBForallDyadicLe w
                     (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))).
    assert (HwDI : wf_fm G0 (DyadicInd_fm phi w)) by (apply wf_fm_DyadicInd_fm; auto).
    destruct (wf_fm_imp_inv _ _ _ HwDI) as [HwPrem HwConc].
    apply ND_ImpI; [exact HwPrem |].
    set (D1 := [Prem]); assert (HD1 : Forall (wf_fm G0) D1) by (constructor; [exact HwPrem | constructor]).
    apply (nd_bforall_dyadic_le_intro Classical _ G0 D1 w phi HD1 Hw).
    (* Context G1 := TyW2 :: G0 with target u0 := TmVar 0 <=_W2 tm_shift w *)
    set (G1 := TyW2 :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hu0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hws : has_type G1 (tm_shift w) TyW2) by (apply has_type_weaken; [reflexivity | exact Hw]).
    set (D2 := FmDyadicLe (TmVar 0) (tm_shift w) :: FmPrec (TmVar 0) (tm_shift w) :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm G1) D2)
      by (constructor; [apply wf_fm_DyadicLe; auto | constructor; [apply (wf_fm_Prec _ TyW2 TyW2); auto | apply Forall_map_fm_shift; auto]]).
    (* Cap K0 := S ||u0||, B0 := unary_w2_bound K0 *)
    set (K0 := TmSucc (TmNorm (TmVar 0))).
    set (B0 := unary_w2_bound K0).
    assert (HK0 : has_type G1 K0 TyN1) by (apply has_type_Succ; eapply T_Norm; exact Hu0).
    assert (HB0 : has_type G1 B0 TyN1) by (apply has_type_unary_w2_bound; exact HK0).
    (* Psi(k) in TyN1 :: G1:
       forall u <=_W2 u0, phi_u -> phi[TmMinW2 u0 (u + TmPow2W2B B0 k)] *)
    set (G2 := TyN1 :: G1); assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx1]).
    set (G3 := TyW2 :: G2); assert (Hctx3 : wf_ctx G3 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx2]).
    set (B0_2 := tm_shift B0); set (B0_3 := tm_shift (tm_shift B0)).
    assert (HB0_2 : has_type G2 B0_2 TyN1) by (apply has_type_weaken; [reflexivity | exact HB0]).
    assert (HB0_3 : has_type G3 B0_3 TyN1) by (apply has_type_weaken; [reflexivity | exact HB0_2]).
    set (phi_G3 := fm_ren (up_ren (fun j => S (S j))) phi).
    assert (Hwphi_G3 : wf_fm G3 phi_G3)
      by (apply (wf_fm_ren G1 G3 (up_ren (fun j => S (S j))) phi Hwphi Hctx3); intros [|j] ty Hj; exact Hj).
    set (min_term3 := TmMinW2 (TmVar 2) (TmDyadicAdd (TmVar 0) (TmPow2W2B B0_3 (TmVar 1)))).
    assert (Hmin3 : has_type G3 min_term3 TyW2).
    { apply has_type_MinW2;
        [ apply T_Var; [exact Hctx3 | reflexivity]
        | apply has_type_DyadicAdd;
            [ apply T_Var; [exact Hctx3 | reflexivity]
            | apply has_type_Pow2W2B; [exact HB0_3 | apply T_Var; [exact Hctx3 | reflexivity]] ] ]. }
    set (phi_min3 := fm_subst (scons min_term3 (fun j => TmVar (S (S (S j))))) phi).
    assert (Hwphi_min3 : wf_fm G3 phi_min3)
      by (eapply wf_fm_subst; [exact Hwphi | exact Hctx3 |];
          intros [|j] ty Hj; simpl in *; [inversion Hj; subst; exact Hmin3 | apply T_Var; [exact Hctx3 | exact Hj]]).
    set (Psi := FmBForallDyadicLe (TmVar 1) (FmImp phi_G3 phi_min3)).
    assert (HwPsi : wf_fm G2 Psi)
      by (apply wf_fm_BForallDyadicLe; [apply T_Var; [exact Hctx2 | reflexivity] | apply WF_Imp; [exact Hwphi_G3 | exact Hwphi_min3]]).
    assert (Hpi_Psi : is_PiPrec (S i) Psi).
    { apply is_PiPrec_BForallDyadicLe, PP_Imp.
      - apply SP_FromPrevSigma, (proj1 is_PH_ren); exact Hsig.
      - apply PP_FromPrevSigma, (proj1 is_PH_subst); exact Hsig. }
    set (phi1 := fm_ren (up_ren S) phi).
    assert (Hwphi1 : wf_fm (TyW2 :: G1) phi1)
      by (apply (wf_fm_ren G1 (TyW2 :: G1) (up_ren S) phi Hwphi (wf_ctx_cons TyW2 G1 eq_refl Hctx1));
          intros [|j] ty Hj; exact Hj).
    assert (HPsi_sub0 : forall tk,
      fm_subst0 tk Psi =
      FmBForallDyadicLe (TmVar 0)
        (FmImp phi1
          (fm_subst0 (TmMinW2 (TmVar 1) (TmDyadicAdd (TmVar 0) (TmPow2W2B (tm_shift B0) (tm_shift tk))))
                     (fm_ren (up_ren S) phi1)))).
    { intro tk; unfold Psi, phi_G3, phi_min3, min_term3, B0_3, phi1, fm_subst0;
        rewrite fm_subst_BForallDyadicLe; cbn [fm_subst]; f_equal; cbn [tm_subst scons]; f_equal.
      - rewrite !fm_subst_ren, (fm_ren_as_subst_local (up_ren S) phi);
          apply fm_subst_ext; intros [|j]; reflexivity.
      - rewrite !fm_subst_ren, !fm_subst_comp;
          apply fm_subst_ext; intros [|j];
          [ cbn [tm_subst up_tm up_ren scons];
            rewrite !tm_subst_MinW2, !tm_subst_DyadicAdd, !tm_subst_Pow2W2B;
            cbn [tm_subst up_tm scons];
            replace (tm_subst (up_tm (scons tk TmVar)) (tm_shift (tm_shift B0))) with (tm_shift B0)
              by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, (tm_ren_as_subst_local S B0); reflexivity);
            reflexivity
          | reflexivity ]. }
    (* 1. Base case Psi[0] *)
    assert (HPsi0 : muPi2_IND_nd (S i) G1 D2 (fm_subst0 TmZeroN1 Psi)).
    { rewrite (HPsi_sub0 TmZeroN1).
      replace (tm_shift TmZeroN1) with TmZeroN1 by reflexivity.
      apply (nd_bforall_dyadic_le_intro Classical _ G1 D2 (TmVar 0) _ HD2 Hu0).
      set (Ga := TyW2 :: G1); assert (Hca : wf_ctx Ga = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx1]).
      assert (Hu : has_type Ga (TmVar 0) TyW2) by (apply T_Var; [exact Hca | reflexivity]).
      assert (Hu0_a : has_type Ga (TmVar 1) TyW2) by (apply T_Var; [exact Hca | reflexivity]).
      assert (Hw_a : has_type Ga (tm_shift (tm_shift w)) TyW2) by (apply has_type_weaken; [reflexivity | exact Hws]).
      assert (HB0_a : has_type Ga (tm_shift B0) TyN1) by (apply has_type_weaken; [reflexivity | exact HB0]).
      set (Da := FmDyadicLe (TmVar 0) (TmVar 1) :: FmPrec (TmVar 0) (TmVar 1) :: map fm_shift D2).
      assert (HDa : Forall (wf_fm Ga) Da)
        by (constructor; [apply wf_fm_DyadicLe; auto | constructor; [apply (wf_fm_Prec _ TyW2 TyW2); auto | apply Forall_map_fm_shift; auto]]).
      apply ND_ImpI; [exact Hwphi1 |].
      set (Db := phi1 :: Da); assert (HDb : Forall (wf_fm Ga) Db) by (constructor; [exact Hwphi1 | exact HDa]).
      set (phi2 := fm_ren (up_ren S) phi1).
      assert (Hwphi2 : wf_fm (TyW2 :: Ga) phi2)
        by (apply (wf_fm_ren Ga (TyW2 :: Ga) (up_ren S) phi1 Hwphi1 (wf_ctx_cons TyW2 Ga eq_refl Hca));
            intros [|j] ty Hj; exact Hj).
      set (rhs0 := TmMinW2 (TmVar 1) (TmDyadicAdd (TmVar 0) (TmPow2W2B (tm_shift B0) TmZeroN1))).
      assert (Hrhs0 : has_type Ga rhs0 TyW2)
        by (apply has_type_MinW2; [exact Hu0_a | apply has_type_DyadicAdd; [exact Hu | apply has_type_Pow2W2B; [exact HB0_a | apply has_type_ZeroN1; exact Hca]]]).
      (* Split on u = u0 \/ u <> u0 *)
      pose proof (ND_WeakHyp Classical _ Ga [] Db _ HDb (fun _ H => match H with end)
                    (cl_from_muIPV_nd _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i)) Ga [] _ (Forall_nil _)
                       (thm_5_2_lem_Delta0_nd (FmEq TyW2 (TmVar 0) (TmVar 1)) Ga []
                          (D0_Eq _ _ _) (WF_Eq _ _ _ _ Hu Hu0_a) (Forall_nil _)))) as Hor_eq.
      eapply ND_OrE; [exact Hor_eq | |].
      - (* u = u0: u + 2^0 = u0 + [ff] = succ u0 >= u0, so rhs0 = u0 = u! *)
        set (Dc := FmEq TyW2 (TmVar 0) (TmVar 1) :: Db).
        assert (HDc : Forall (wf_fm Ga) Dc) by (constructor; [apply WF_Eq; auto | exact HDb]).
        assert (Heq_ipv : muIPV_nd Ga [FmEq TyW2 (TmVar 0) (TmVar 1)] (FmEq TyW2 (TmVar 0) rhs0)).
        { set (D_e := [FmEq TyW2 (TmVar 0) (TmVar 1)]).
          assert (HD_e : Forall (wf_fm Ga) D_e) by (constructor; [apply WF_Eq; auto | constructor]).
          pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) Ga D_e _ Hca HD_e (or_introl eq_refl)) as Hu_u0.
          pose proof (ipv_dadd_cong_nd Ga D_e (TmVar 0) (TmVar 1)
                        (TmPow2W2B (tm_shift B0) TmZeroN1) (TmPow2W2B (tm_shift B0) TmZeroN1)
                        HD_e Hu Hu0_a
                        (has_type_Pow2W2B _ _ _ HB0_a (has_type_ZeroN1 _ Hca))
                        (has_type_Pow2W2B _ _ _ HB0_a (has_type_ZeroN1 _ Hca))
                        Hu_u0 (ND_EqI _ _ Ga D_e TyW2 _ HD_e (has_type_Pow2W2B _ _ _ HB0_a (has_type_ZeroN1 _ Hca)))) as Hc1.
          pose proof (min_W2_eq_l_of_le_nd Ga D_e (TmVar 1)
                        (TmDyadicAdd (TmVar 1) (TmPow2W2B (tm_shift B0) TmZeroN1)) HD_e
                        Hu0_a (has_type_DyadicAdd _ _ _ Hu0_a (has_type_Pow2W2B _ _ _ HB0_a (has_type_ZeroN1 _ Hca)))
                        (dadd_le_self_l_nd Ga D_e (TmVar 1) _ HD_e Hu0_a (has_type_Pow2W2B _ _ _ HB0_a (has_type_ZeroN1 _ Hca)))) as Hc2.
          pose proof (ipv_eq_trans _ _ _ _ _ _
                        (ipv_min_W2_cong_nd Ga D_e (TmVar 1) (TmVar 1) _ _ (ND_EqI _ _ Ga D_e TyW2 _ HD_e Hu0_a) Hc1)
                        Hc2) as Hrhs_u0.
          exact (ipv_eq_trans _ _ _ _ _ _ Hu_u0 (ipv_eq_sym _ _ _ _ _ Hrhs_u0)). }
        assert (Hu_eq_rhs : muPi2_IND_nd (S i) Ga Dc (FmEq TyW2 (TmVar 0) rhs0)).
        { pose proof (cl_from_muIPV_nd _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i)) Ga _ _
                        (Forall_cons _ (WF_Eq _ _ _ _ Hu Hu0_a) (Forall_nil _)) Heq_ipv) as Hcl.
          exact (ND_ImpE _ _ _ _ _ _
                   (ND_WeakHyp _ _ Ga [] Dc _ HDc (fun _ H => match H with end)
                      (ND_ImpI _ _ Ga [] _ _ (WF_Eq _ _ _ _ Hu Hu0_a) Hcl))
                   (ND_Hyp _ _ Ga Dc _ Hca HDc (or_introl eq_refl))). }
        assert (Hv0_phi2 : fm_subst0 (TmVar 0) phi2 = phi1)
          by (unfold phi2, fm_subst0; exact (fm_subst0_Var0_up_ren_S phi1)).
        exact (ND_EqE Classical _ Ga Dc TyW2 (TmVar 0) rhs0 phi2 Hwphi2 Hu_eq_rhs
                 (eq_ind_r (fun f => muPi2_IND_nd (S i) Ga Dc f)
                    (ND_Hyp _ _ Ga Dc phi1 Hca HDc (or_intror (or_introl eq_refl))) Hv0_phi2)).
      - (* u <> u0: u <_W2 u0 -> succ u <=_W2 u0, and u + 2^0 = succ u, so rhs0 = succ u! *)
        set (Dc := FmNot (FmEq TyW2 (TmVar 0) (TmVar 1)) :: Db).
        assert (HDc : Forall (wf_fm Ga) Dc) by (constructor; [apply wf_fm_Not, WF_Eq; auto | exact HDb]).
        set (D_ipv := [FmDyadicLe (TmVar 1) (tm_shift (tm_shift w));
                       FmDyadicLe (TmVar 0) (TmVar 1);
                       FmNot (FmEq TyW2 (TmVar 0) (TmVar 1))]).
        assert (HD_ipv : Forall (wf_fm Ga) D_ipv)
          by (constructor; [apply wf_fm_DyadicLe; auto | constructor; [apply wf_fm_DyadicLe; auto | constructor; [apply wf_fm_Not, WF_Eq; auto | constructor]]]).
        assert (Hbnd_ipv : muIPV_nd Ga D_ipv
          (FmAnd (FmEq TyW2 (TmDyadicSucc (TmVar 0)) rhs0)
                 (FmDyadicLe (TmVar 0) (tm_shift (tm_shift w))))).
        { pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) Ga D_ipv _ Hca HD_ipv (or_intror (or_intror (or_introl eq_refl)))) as Hneq.
          pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) Ga D_ipv _ Hca HD_ipv (or_intror (or_introl eq_refl))) as Hu_le_u0.
          pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) Ga D_ipv _ Hca HD_ipv (or_introl eq_refl)) as Hu0_le_w.
          pose proof (nd_iff_r _ _ _ _ _ _ (dyadic_succ_le_iff_lt_nd Ga D_ipv (TmVar 0) (TmVar 1) HD_ipv Hu Hu0_a)
                        (ND_AndI _ _ _ _ _ _ Hu_le_u0 Hneq)) as Hsu_le_u0.
          (* u + 2^0 = u + [ff] = u + succ([]) = succ(u + []) = succ u *)
          assert (Hnil_a : has_type Ga (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hca]).
          assert (Hff_a : has_type Ga TmFalse TyTwo) by (apply has_type_False; exact Hca).
          pose proof (ipv_eq_trans _ _ _ _ _ _
                        (pow2B_zero_nd Ga D_ipv (tm_shift B0) HD_ipv HB0_a)
                        (ipv_eq_sym _ _ _ _ _ (dyadic_succ_nil_nd Ga D_ipv Hca HD_ipv))) as Hp0_snil.
          pose proof (ipv_dadd_cong_nd Ga D_ipv _ _ _ _ HD_ipv
                        Hu Hu (has_type_Pow2W2B _ _ _ HB0_a (has_type_ZeroN1 _ Hca)) (has_type_DyadicSucc _ _ Hnil_a)
                        (ND_EqI _ _ Ga D_ipv TyW2 _ HD_ipv Hu) Hp0_snil) as Ha1.
          pose proof (ipv_eq_trans _ _ _ _ _ _ Ha1 (dadd_succ_r_nd Ga D_ipv (TmVar 0) (TmNil TyTwo) HD_ipv Hu Hnil_a)) as Ha2.
          assert (Hfs : has_type (TyW2 :: Ga) (TmDyadicSucc (TmVar 0)) TyW2)
            by (apply has_type_DyadicSucc, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
          pose proof (ipv_eq_cong Ga D_ipv TyW2 TyW2 _ _ _ Hfs (dadd_nil_r_nd Ga D_ipv (TmVar 0) HD_ipv Hu)) as Ha3;
            unfold tm_subst0 in Ha3; rewrite !tm_subst_DyadicSucc in Ha3; cbn [tm_subst scons] in Ha3.
          pose proof (ipv_eq_trans _ _ _ _ _ _ Ha2 Ha3) as Hadd_su.
          pose proof (ipv_min_W2_cong_nd Ga D_ipv (TmVar 1) (TmVar 1) _ _
                        (ND_EqI _ _ Ga D_ipv TyW2 _ HD_ipv Hu0_a) Hadd_su) as Hmin_su.
          pose proof (ipv_eq_trans _ _ _ _ _ _ Hmin_su
                        (min_W2_eq_r_of_ge_nd Ga D_ipv (TmVar 1) (TmDyadicSucc (TmVar 0)) HD_ipv
                           Hu0_a (has_type_DyadicSucc _ _ Hu) Hsu_le_u0)) as Hrhs_su.
          exact (ND_AndI _ _ _ _ _ _
                   (ipv_eq_sym _ _ _ _ _ Hrhs_su)
                   (dyadic_le_trans_nd Ga D_ipv (TmVar 0) (TmVar 1) (tm_shift (tm_shift w)) HD_ipv
                      Hu Hu0_a Hw_a Hu_le_u0 Hu0_le_w)). }
        assert (Hu0_le_wa : muPi2_IND_nd (S i) Ga Dc (FmDyadicLe (TmVar 1) (tm_shift (tm_shift w)))).
        { assert (H0 : muPi2_IND_nd (S i) Ga Dc (fm_shift (FmDyadicLe (TmVar 0) (tm_shift w))))
            by (apply ND_Hyp; [exact Hca | exact HDc | right; right; right; right; left; reflexivity]).
          unfold fm_shift in H0; rewrite fm_ren_DyadicLe in H0; exact H0. }
        assert (Hbnd : muPi2_IND_nd (S i) Ga Dc
          (FmAnd (FmEq TyW2 (TmDyadicSucc (TmVar 0)) rhs0)
                 (FmDyadicLe (TmVar 0) (tm_shift (tm_shift w))))).
        { pose proof (cl_from_muIPV_nd _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i)) Ga D_ipv _ HD_ipv Hbnd_ipv) as Hcl.
          exact (ND_ImpE _ _ _ _ _ _
                   (ND_ImpE _ _ _ _ _ _
                      (ND_ImpE _ _ _ _ _ _
                         (ND_WeakHyp _ _ Ga [] Dc _ HDc (fun _ H => match H with end)
                            (ND_ImpI _ _ Ga [] _ _ (wf_fm_Not _ _ (WF_Eq _ _ _ _ Hu Hu0_a))
                               (ND_ImpI _ _ Ga _ _ _ (wf_fm_DyadicLe _ _ _ Hu Hu0_a)
                                  (ND_ImpI _ _ Ga _ _ _ (wf_fm_DyadicLe _ _ _ Hu0_a Hw_a) Hcl))))
                         (ND_Hyp _ _ Ga Dc _ Hca HDc (or_introl eq_refl)))
                      (ND_Hyp _ _ Ga Dc _ Hca HDc (or_intror (or_intror (or_introl eq_refl)))))
                   Hu0_le_wa). }
        (* Apply Prem's step at u <=_W2 w *)
        assert (HPrem_a : muPi2_IND_nd (S i) Ga Dc (fm_shift (fm_shift Prem)))
          by (apply ND_Hyp; [exact Hca | exact HDc | right; right; right; right; right; right; left; reflexivity]).
        assert (Hstep_a : muPi2_IND_nd (S i) Ga Dc
          (FmBForallDyadicLe (tm_shift (tm_shift w))
            (fm_ren (up_ren S) (fm_ren (up_ren S)
              (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))))).
        { replace (FmBForallDyadicLe (tm_shift (tm_shift w))
            (fm_ren (up_ren S) (fm_ren (up_ren S)
              (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))))
            with (fm_ren S (fm_ren S
              (FmBForallDyadicLe w
                (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))))
            by (rewrite !fm_ren_BForallDyadicLe; reflexivity).
          exact (ND_AndE2 _ _ _ _ _ _ HPrem_a). }
        pose proof (nd_bforall_dyadic_le_elim Classical _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i))
                      Ga Dc (TmVar 0) (tm_shift (tm_shift w)) _ HDc Hu Hw_a Hstep_a
                      (ND_AndE2 _ _ _ _ _ _ Hbnd)) as Hstep_u.
        assert (Hstep_u_eq :
          fm_subst0 (TmVar 0)
            (fm_ren (up_ren S) (fm_ren (up_ren S)
              (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))) =
          FmImp phi1 (fm_subst0 (TmDyadicSucc (TmVar 0)) phi2)).
        { unfold phi2, phi1, fm_subst0; cbn [fm_ren fm_subst]; f_equal.
          - rewrite !fm_subst_ren, (fm_ren_as_subst_local (up_ren S) phi);
              apply fm_subst_ext; intros [|j]; reflexivity.
          - rewrite !fm_ren_subst, !fm_subst_comp, !fm_subst_ren;
              apply fm_subst_ext; intros [|j];
              [ simpl; rewrite ?tm_ren_DyadicSucc, ?tm_subst_DyadicSucc; reflexivity | reflexivity ]. }
        rewrite Hstep_u_eq in Hstep_u.
        pose proof (ND_ImpE _ _ _ _ _ _ Hstep_u
                      (ND_Hyp _ _ Ga Dc phi1 Hca HDc (or_intror (or_introl eq_refl)))) as Hphi_su.
        exact (ND_EqE Classical _ Ga Dc TyW2 (TmDyadicSucc (TmVar 0)) rhs0 phi2 Hwphi2
                 (ND_AndE1 _ _ _ _ _ _ Hbnd) Hphi_su). }
    (* 2. Step case: forall k \sqsubseteq K0, Psi(k) -> Psi(S k) *)
    assert (HPsi_step : muPi2_IND_nd (S i) G1 D2
      (FmBForallSub TyN1 TyN1 K0
        (FmImp Psi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) Psi)))).
    { apply (nd_bforall_sub_intro Classical _ (muPi2_IND_axiom_wf (S i)) G1 D2 TyN1 TyN1 K0 _ eq_refl HK0 HD2).
      assert (Hk : has_type G2 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hu0_2 : has_type G2 (TmVar 1) TyW2) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (HK0_2 : has_type G2 (tm_shift K0) TyN1) by (apply has_type_weaken; [reflexivity | exact HK0]).
      set (D3 := FmSub TyN1 TyN1 (TmVar 0) (tm_shift K0) :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G2) D3)
        by (constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; auto]).
      apply ND_ImpI; [exact HwPsi |].
      set (D4 := Psi :: D3); assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [exact HwPsi | exact HD3]).
      set (phi_G4 := fm_ren (up_ren S) phi_G3).
      assert (Hwphi_G4 : wf_fm (TyW2 :: G3) phi_G4)
        by (apply (wf_fm_ren G3 (TyW2 :: G3) (up_ren S) phi_G3 Hwphi_G3 (wf_ctx_cons TyW2 G3 eq_refl Hctx3));
            intros [|j] ty Hj; exact Hj).
      assert (Hphi_G4_sub : forall t,
        fm_subst0 t phi_G4 = fm_subst (scons t (fun j => TmVar (S (S (S j))))) phi).
      { intro t; unfold phi_G4, phi_G3, fm_subst0; rewrite !fm_subst_ren;
          apply fm_subst_ext; intros [|j]; reflexivity. }
      set (min_succ3 := TmMinW2 (TmVar 2) (TmDyadicAdd (TmVar 0) (TmPow2W2B B0_3 (TmSucc (TmVar 1))))).
      assert (Hmin_succ3 : has_type G3 min_succ3 TyW2).
      { apply has_type_MinW2;
          [ apply T_Var; [exact Hctx3 | reflexivity]
          | apply has_type_DyadicAdd;
              [ apply T_Var; [exact Hctx3 | reflexivity]
              | apply has_type_Pow2W2B; [exact HB0_3 | apply has_type_Succ, T_Var; [exact Hctx3 | reflexivity]] ] ]. }
      assert (HPsi_succ_eq :
        fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) Psi =
        FmBForallDyadicLe (TmVar 1) (FmImp phi_G3 (fm_subst0 min_succ3 phi_G4))).
      { unfold Psi; rewrite fm_subst_BForallDyadicLe; cbn [fm_subst tm_subst scons]; f_equal; f_equal.
        - unfold phi_G3; rewrite fm_subst_ren, (fm_ren_as_subst_local (up_ren (fun j => S (S j))) phi);
            apply fm_subst_ext; intros [|j]; reflexivity.
        - rewrite (Hphi_G4_sub min_succ3); unfold phi_min3, min_term3, min_succ3, B0_3;
            rewrite !fm_subst_comp; apply fm_subst_ext; intros [|j];
            [ cbn [tm_subst up_tm scons];
              rewrite !tm_subst_MinW2, !tm_subst_DyadicAdd, !tm_subst_Pow2W2B;
              cbn [tm_subst up_tm scons];
              replace (tm_subst (up_tm (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k)))) (tm_shift (tm_shift B0)))
                with (tm_shift (tm_shift B0))
                by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, (tm_ren_as_subst_local (fun i => S (S i)) B0); reflexivity);
              reflexivity
            | reflexivity ]. }
      rewrite HPsi_succ_eq.
      apply (nd_bforall_dyadic_le_intro Classical _ G2 D4 (TmVar 1) _ HD4 Hu0_2).
      assert (Hu : has_type G3 (TmVar 0) TyW2) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hk3 : has_type G3 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hu0_3 : has_type G3 (TmVar 2) TyW2) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (HK0_3 : has_type G3 (tm_shift (tm_shift K0)) TyN1) by (apply has_type_weaken; [reflexivity | exact HK0_2]).
      set (D5 := FmDyadicLe (TmVar 0) (TmVar 2) :: FmPrec (TmVar 0) (TmVar 2) :: map fm_shift D4).
      assert (HD5 : Forall (wf_fm G3) D5)
        by (constructor; [apply wf_fm_DyadicLe; auto | constructor; [apply (wf_fm_Prec _ TyW2 TyW2); auto | apply Forall_map_fm_shift; auto]]).
      apply ND_ImpI; [exact Hwphi_G3 |].
      set (D6 := phi_G3 :: D5); assert (HD6 : Forall (wf_fm G3) D6) by (constructor; [exact Hwphi_G3 | exact HD5]).
      (* Lift Psi from D4 to G3, D6 *)
      assert (HPsi_3 : muPi2_IND_nd (S i) G3 D6
        (FmBForallDyadicLe (TmVar 2)
          (FmImp phi_G4 (fm_ren (up_ren S) phi_min3)))).
      { assert (H0 : muPi2_IND_nd (S i) G3 D6 (fm_shift Psi))
          by (apply ND_Hyp; [exact Hctx3 | exact HD6 | right; right; right; left; reflexivity]).
        unfold Psi, fm_shift in H0; rewrite fm_ren_BForallDyadicLe in H0; cbn [fm_ren tm_ren] in H0; exact H0. }
      assert (HPsi_elim : forall t_arg,
        has_type G3 t_arg TyW2 ->
        muPi2_IND_nd (S i) G3 D6 (FmDyadicLe t_arg (TmVar 2)) ->
        muPi2_IND_nd (S i) G3 D6 (fm_subst0 t_arg phi_G4) ->
        muPi2_IND_nd (S i) G3 D6
          (fm_subst0 (TmMinW2 (TmVar 2) (TmDyadicAdd t_arg (TmPow2W2B B0_3 (TmVar 1)))) phi_G4)).
      { intros t_arg Ht_arg Htle Hpt.
        pose proof (nd_bforall_dyadic_le_elim Classical _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i))
                      G3 D6 t_arg (TmVar 2) _ HD6 Ht_arg Hu0_3 HPsi_3 Htle) as Himp.
        assert (Himp_eq :
          fm_subst0 t_arg (FmImp phi_G4 (fm_ren (up_ren S) phi_min3)) =
          FmImp (fm_subst0 t_arg phi_G4)
                (fm_subst0 (TmMinW2 (TmVar 2) (TmDyadicAdd t_arg (TmPow2W2B B0_3 (TmVar 1)))) phi_G4)).
        { unfold fm_subst0 at 1; cbn [fm_subst]; f_equal.
          rewrite Hphi_G4_sub; unfold phi_min3, min_term3, B0_3, fm_subst0;
            rewrite !fm_subst_ren, !fm_subst_comp; apply fm_subst_ext; intros [|j];
            [ cbn [tm_subst up_ren scons];
              rewrite !tm_subst_MinW2, !tm_subst_DyadicAdd, !tm_subst_Pow2W2B;
              cbn [tm_subst scons];
              replace (tm_subst (scons t_arg TmVar) (tm_ren (up_ren S) (tm_shift (tm_shift B0))))
                with (tm_shift (tm_shift B0))
                by (symmetry; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, (tm_ren_as_subst_local (fun x => S (S x)) B0); reflexivity);
              reflexivity
            | reflexivity ]. }
        rewrite Himp_eq in Himp; exact (ND_ImpE _ _ _ _ _ _ Himp Hpt). }
      (* First application at t_arg := TmVar 0 (u) *)
      assert (Hphi_u : muPi2_IND_nd (S i) G3 D6 (fm_subst0 (TmVar 0) phi_G4)).
      { replace (fm_subst0 (TmVar 0) phi_G4) with phi_G3
          by (symmetry; unfold phi_G4, fm_subst0; exact (fm_subst0_Var0_up_ren_S phi_G3)).
        apply ND_Hyp; [exact Hctx3 | exact HD6 | left; reflexivity]. }
      pose proof (HPsi_elim (TmVar 0) Hu
                    (ND_Hyp _ _ G3 D6 _ Hctx3 HD6 (or_intror (or_introl eq_refl))) Hphi_u) as Hphi_m1;
        fold min_term3 in Hphi_m1.
      (* Second application at t_arg := min_term3 *)
      assert (Hm1_le_u0 : muPi2_IND_nd (S i) G3 D6 (FmDyadicLe min_term3 (TmVar 2))).
      { exact (ND_WeakHyp _ _ G3 [] D6 _ HD6 (fun _ H => match H with end)
                 (cl_from_muIPV_nd _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i)) G3 [] _ (Forall_nil _)
                    (min_W2_le_l_nd G3 [] (TmVar 2) (TmDyadicAdd (TmVar 0) (TmPow2W2B B0_3 (TmVar 1)))
                       (Forall_nil _) Hu0_3
                       (has_type_DyadicAdd _ _ _ Hu (has_type_Pow2W2B _ _ _ HB0_3 Hk3))))). }
      pose proof (HPsi_elim min_term3 Hmin3 Hm1_le_u0 Hphi_m1) as Hphi_m2.
      (* Now rewrite TmMinW2 u0 (min_term3 + 2^k) = min_succ3 using min_W2_step_double_nd + pow2B_double_nd! *)
      assert (HB0_3_eq : B0_3 = unary_w2_bound (tm_shift (tm_shift K0)))
        by (unfold B0_3, B0, tm_shift; rewrite !tm_ren_unary_w2_bound; reflexivity).
      assert (Hk3_le_K0 : muPi2_IND_nd (S i) G3 D6 (FmSub TyN1 TyN1 (TmVar 1) (tm_shift (tm_shift K0)))).
      { assert (H0 : muPi2_IND_nd (S i) G3 D6 (fm_shift (FmSub TyN1 TyN1 (TmVar 0) (tm_shift K0))))
          by (apply ND_Hyp; [exact Hctx3 | exact HD6 | right; right; right; right; left; reflexivity]).
        exact H0. }
      assert (Hm2_eq_msucc : muPi2_IND_nd (S i) G3 D6
        (FmEq TyW2 (TmMinW2 (TmVar 2) (TmDyadicAdd min_term3 (TmPow2W2B B0_3 (TmVar 1))))
                   min_succ3)).
      { set (D_k := [FmSub TyN1 TyN1 (TmVar 1) (tm_shift (tm_shift K0))]).
        assert (HD_k : Forall (wf_fm G3) D_k) by (constructor; [apply WF_Sub; auto | constructor]).
        assert (Heq_ipv : muIPV_nd G3 D_k
          (FmEq TyW2 (TmMinW2 (TmVar 2) (TmDyadicAdd min_term3 (TmPow2W2B B0_3 (TmVar 1))))
                     min_succ3)).
        { set (pk := TmPow2W2B B0_3 (TmVar 1)).
          assert (Hpk : has_type G3 pk TyW2) by (apply has_type_Pow2W2B; auto).
          pose proof (min_W2_step_double_nd G3 D_k (TmVar 2) (TmVar 0) pk HD_k Hu0_3 Hu Hpk) as Hstep_d.
          pose proof (pow2B_double_nd G3 D_k (tm_shift (tm_shift K0)) (TmVar 1) HD_k HK0_3 Hk3
                        (ND_Hyp _ _ G3 D_k _ Hctx3 HD_k (or_introl eq_refl))) as Hdbl;
            rewrite <- HB0_3_eq in Hdbl; fold pk in Hdbl.
          pose proof (ipv_dadd_cong_nd G3 D_k _ _ _ _ HD_k
                        Hu Hu (has_type_DyadicAdd _ _ _ Hpk Hpk) (has_type_Pow2W2B _ _ _ HB0_3 (has_type_Succ _ _ Hk3))
                        (ND_EqI _ _ G3 D_k TyW2 _ HD_k Hu) (ipv_eq_sym _ _ _ _ _ Hdbl)) as Hadd_d.
          exact (ipv_eq_trans _ _ _ _ _ _ Hstep_d
                   (ipv_min_W2_cong_nd G3 D_k (TmVar 2) (TmVar 2) _ _
                      (ND_EqI _ _ G3 D_k TyW2 _ HD_k Hu0_3) Hadd_d)). }
        pose proof (cl_from_muIPV_nd _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i)) G3 D_k _ HD_k Heq_ipv) as Hcl.
        exact (ND_ImpE _ _ _ _ _ _
                 (ND_WeakHyp _ _ G3 [] D6 _ HD6 (fun _ H => match H with end)
                    (ND_ImpI _ _ G3 [] _ _ (WF_Sub _ _ _ _ _ Hk3 HK0_3) Hcl))
                 Hk3_le_K0). }
      exact (ND_EqE Classical _ G3 D6 TyW2 _ min_succ3 phi_G4 Hwphi_G4 Hm2_eq_msucc Hphi_m2). }
    (* 3. Apply Pi_{S i}-LIND up to K0 and instantiate Psi[K0] at u := []! *)
    assert (Hlind_Psi : muPi2_IND_nd (S i) G1 D2 (LIND_fm Psi K0)).
    { apply (cl_subind_n1_to_lind_nd (muPi2_IND_axiom (S i)) (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i))
               G1 D2 K0 Psi HD2 HK0 HwPsi).
      apply ND_Ax; [exact HD2 | apply Ax_Pi2_IND_Ind; [reflexivity | exact HK0 | exact HwPsi | exact Hpi_Psi]]. }
    pose proof (ND_ImpE _ _ _ _ _ _ Hlind_Psi (ND_AndI _ _ _ _ _ _ HPsi0 HPsi_step)) as HPsi_K0.
    rewrite (HPsi_sub0 K0) in HPsi_K0.
    assert (Hnil1 : has_type G1 (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx1]).
    pose proof (nd_bforall_dyadic_le_elim Classical _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i))
                  G1 D2 (TmNil TyTwo) (TmVar 0) _ HD2 Hnil1 Hu0 HPsi_K0
                  (cl_from_muIPV_nd _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i)) G1 D2 _ HD2
                     (dyadic_le_nil_l_eq_nd G1 D2 (TmVar 0) HD2 Hu0))) as Hinst_nil.
    set (top_min := TmMinW2 (TmVar 0) (TmDyadicAdd (TmNil TyTwo) (TmPow2W2B B0 K0))).
    assert (Htop_min : has_type G1 top_min TyW2)
      by (apply has_type_MinW2; [exact Hu0 | apply has_type_DyadicAdd; [exact Hnil1 | apply has_type_Pow2W2B; auto]]).
    assert (Hinst_nil_eq :
      fm_subst0 (TmNil TyTwo)
        (FmImp phi1
          (fm_subst0 (TmMinW2 (TmVar 1) (TmDyadicAdd (TmVar 0) (TmPow2W2B (tm_shift B0) (tm_shift K0))))
                     (fm_ren (up_ren S) phi1))) =
      FmImp (fm_subst0 (TmNil TyTwo) phi1) (fm_subst0 top_min phi1)).
    { unfold top_min, fm_subst0; cbn [fm_subst]; f_equal.
      rewrite !fm_subst_comp, !fm_subst_ren; apply fm_subst_ext; intros [|j];
        [ cbn [tm_subst up_ren scons];
          rewrite !tm_subst_MinW2, !tm_subst_DyadicAdd, !tm_subst_Pow2W2B, !tm_subst_scons_shift;
          cbn [tm_subst scons]; rewrite ?tm_subst_Nil; reflexivity
        | reflexivity ]. }
    rewrite Hinst_nil_eq in Hinst_nil.
    assert (Hphi1_nil : muPi2_IND_nd (S i) G1 D2 (fm_subst0 (TmNil TyTwo) phi1)).
    { assert (Hnil_eq : fm_subst0 (TmNil TyTwo) phi1 = fm_shift (fm_subst0 (TmNil TyTwo) phi)).
      { unfold phi1, fm_subst0, fm_shift; rewrite fm_subst_ren, fm_ren_subst;
          apply fm_subst_ext; intros [|j]; [simpl; rewrite ?tm_ren_Nil; reflexivity | reflexivity]. }
      rewrite Hnil_eq.
      exact (ND_AndE1 _ _ _ _ _ _ (ND_Hyp _ _ G1 D2 (fm_shift Prem) Hctx1 HD2 (or_intror (or_intror (or_introl eq_refl))))). }
    pose proof (ND_ImpE _ _ _ _ _ _ Hinst_nil Hphi1_nil) as Hphi_top.
    (* Prove top_min = u0 in muIPV! *)
    assert (Htop_eq_u0 : muPi2_IND_nd (S i) G1 D2 (FmEq TyW2 top_min (TmVar 0))).
    { apply (cl_from_muIPV_nd _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i)) G1 D2 _ HD2).
      unfold top_min.
      pose proof (dadd_nil_l_nd G1 D2 (TmPow2W2B B0 K0) HD2 (has_type_Pow2W2B _ _ _ HB0 HK0)) as Hnil_add.
      pose proof (ipv_min_W2_cong_nd G1 D2 (TmVar 0) (TmVar 0) _ _
                    (ND_EqI _ _ G1 D2 TyW2 _ HD2 Hu0) Hnil_add) as Hm_cong.
      pose proof (w_le_pow2B_succ_norm_nd G1 D2 K0 (TmVar 0) HD2 HK0 Hu0
                    (n_sub_succ_n_nd G1 D2 (TmNorm (TmVar 0)) HD2 (T_Norm _ _ _ Hu0))) as Hu0_le_p;
        fold B0 K0 in Hu0_le_p.
      exact (ipv_eq_trans _ _ _ _ _ _ Hm_cong
               (min_W2_eq_l_of_le_nd G1 D2 (TmVar 0) (TmPow2W2B B0 K0) HD2 Hu0 (has_type_Pow2W2B _ _ _ HB0 HK0) Hu0_le_p)). }
    pose proof (ND_EqE Classical _ G1 D2 TyW2 top_min (TmVar 0) phi1 Hwphi1 Htop_eq_u0 Hphi_top) as Hphi_u0.
    assert (Hu0_phi1 : fm_subst0 (TmVar 0) phi1 = phi)
      by (unfold phi1, fm_subst0; exact (fm_subst0_Var0_up_ren_S phi)).
    rewrite Hu0_phi1 in Hphi_u0; exact Hphi_u0.
Qed.

(** ** Master Statement of Theorem 7.8(c) ([\mathsf{thm:mu-ti2-props}(c)] — Buss's Interleaving Hierarchy):
       For every [i : nat] (in particular every [i >= 1]), [\mu S^i_2 \subseteq \mu T^i_2 \subseteq \mu S^{i+1}_2]. *)
Theorem thm_7_8_c_buss_interleaving : forall i G chi,
  (muSi2_prv i G chi -> muTi2_prv i G chi) /\
  (muTi2_prv i G chi -> muSi2_prv (S i) G chi).
Proof.
  intros i G chi; split.
  - apply muSi2_to_muTi2.
  - apply muTi2_to_muSi2_succ.
Qed.
