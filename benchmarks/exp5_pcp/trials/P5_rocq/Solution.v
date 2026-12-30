From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).
Definition __beq  (a b : tm) : tm := TmCase a (tm_shift (__bnot b)) (tm_shift b).

Definition __list_head (elt : ty) (dflt xs : tm) : tm :=
  TmCase (TmOut xs) (tm_shift dflt) (TmFst (TmVar 0)).
Definition __list_tail (elt : ty) (xs : tm) : tm :=
  TmCase (TmOut xs) (TmNil elt) (TmSnd (TmVar 0)).
Definition __list_drop (elt : ty) (xs k : tm) : tm :=
  TmIter FN1 (TyList elt) k
    (TmCase (TmVar 0) (tm_shift (tm_shift xs)) (__list_tail elt (TmVar 0)))
    xs.
Definition __list_nth (elt : ty) (dflt xs idx : tm) : tm :=
  __list_head elt dflt (__list_drop elt xs idx).
Definition __w2_nth (w idx : tm) : tm := __list_nth TyTwo TmFF w idx.

Definition amp_unsat_at (cap u0 k : tm) : tm :=
  TmIter FN1 TyN1 k
    (TmCase (TmVar 0) (tm_shift (tm_shift u0)) (TmAdd (TmVar 0) (TmVar 0)))
    cap.

(* ========================================================================= *)
(* Local Typing, Well-Formedness, and Substitution Helpers                   *)
(* ========================================================================= *)

Local Lemma tm_ren_amp_unsat_at : forall r cap u0 k,
  tm_ren r (amp_unsat_at cap u0 k) =
  amp_unsat_at (tm_ren r cap) (tm_ren r u0) (tm_ren r k).
Proof.
  intros r cap u0 k; unfold amp_unsat_at; cbn [tm_ren].
  change (up_ren r 0) with 0.
  change (up_ren (up_ren r) 0) with 0.
  rewrite !up_ren_tm_shift; reflexivity.
Qed.

Local Lemma tm_subst_amp_unsat_at : forall sub cap u0 k,
  tm_subst sub (amp_unsat_at cap u0 k) =
  amp_unsat_at (tm_subst sub cap) (tm_subst sub u0) (tm_subst sub k).
Proof.
  intros sub cap u0 k; unfold amp_unsat_at; cbn [tm_subst].
  change (up_tm sub 0) with (TmVar 0).
  change (up_tm (up_tm sub) 0) with (TmVar 0).
  rewrite !up_tm_tm_shift; reflexivity.
Qed.

Local Lemma has_type_amp_step : forall G u0,
  has_type G u0 TyN1 ->
  has_type (ty_subst0 TyN1 FN1 :: G)
    (TmCase (TmVar 0) (tm_shift (tm_shift u0)) (TmAdd (TmVar 0) (TmVar 0)))
    TyN1.
Proof.
  intros G u0 Hu0.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  change (ty_subst0 TyN1 FN1) with (TySum TyOne TyN1).
  apply T_Case with (sigma := TyOne) (tau := TyN1).
  - apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity].
  - apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hu0]].
  - apply T_Add;
      (apply T_Var; [repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx | reflexivity]).
Qed.

Local Lemma has_type_amp_unsat_at : forall G cap u0 k,
  has_type G cap TyN1 ->
  has_type G u0 TyN1 ->
  has_type G k TyN1 ->
  has_type G (amp_unsat_at cap u0 k) TyN1.
Proof.
  intros G cap u0 k Hcap Hu0 Hk.
  unfold amp_unsat_at.
  eapply T_Iter; [reflexivity | exact Hk | apply has_type_amp_step; exact Hu0 | exact Hcap].
Qed.

Local Ltac solve_c :=
  first
    [ reflexivity
    | assumption
    | apply wf_ctx_cons; [reflexivity | solve_c] ].

Local Ltac solve_ty :=
  first
    [ assumption
    | apply has_type_amp_unsat_at; solve_ty
    | apply has_type_Succ; solve_ty
    | apply has_type_ZeroN1; solve_c
    | apply T_Add; solve_ty
    | apply T_Mul; solve_ty
    | eapply T_Norm; solve_ty
    | apply T_Unit; solve_c
    | apply T_Var; [solve_c | reflexivity]
    | apply has_type_weaken; [reflexivity | solve_ty] ].

Local Ltac solve_wf :=
  first
    [ assumption
    | apply WF_Bot; solve_c
    | apply WF_Top; solve_c
    | apply WF_Eq; solve_ty
    | apply WF_Sub; solve_ty
    | apply WF_And; solve_wf
    | apply WF_Or; solve_wf
    | apply WF_Imp; solve_wf
    | apply WF_Forall; [reflexivity | solve_wf]
    | apply WF_Exists; [reflexivity | solve_wf]
    | apply wf_fm_weaken; [reflexivity | solve_wf] ].

Local Ltac solve_del :=
  first
    [ assumption
    | apply Forall_nil
    | apply Forall_cons; [solve_wf | solve_del]
    | apply Forall_map_fm_shift; [reflexivity | solve_del] ].

(* ========================================================================= *)
(* Reusable Natural Deduction Congruence & Tally Arithmetic Combinators      *)
(* ========================================================================= *)

Local Lemma ipv_sub_trans_n1 : forall G Delta a b c,
  muIPV_nd G Delta (FmSub TyN1 TyN1 a b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b c) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a c).
Proof.
  intros G Delta a b c Hab Hbc.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hab) as [_ [HDel Hw1]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbc) as [_ [_ Hw2]].
  inversion Hw1; inversion Hw2; subst.
  eapply ND_ImpE;
    [ apply ND_Ax; [exact HDel | apply (Ax_S5_Trans Intuitionistic G TyN1 TyN1 TyN1 a b c); solve_ty]
    | apply ND_AndI; [exact Hab | exact Hbc] ].
Qed.

Local Lemma ipv_succ_cong : forall G Delta a1 a2,
  muIPV_nd G Delta (FmEq TyN1 a1 a2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc a1) (TmSucc a2)).
Proof.
  intros G Delta a1 a2 Ha.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwa]].
  inversion Hwa; subst.
  assert (Hf : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmSucc (TmVar 0)) a1 a2 Hf Ha) as Hc.
  exact Hc.
Qed.

Local Lemma ipv_add_cong : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyN1 a1 a2) ->
  muIPV_nd G Delta (FmEq TyN1 b1 b2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd a1 b1) (TmAdd a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  inversion Hwa; inversion Hwb; subst.
  assert (Hf1 : has_type (TyN1 :: G) (TmAdd (TmVar 0) (tm_shift b1)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmAdd (TmVar 0) (tm_shift b1)) a1 a2 Hf1 Ha) as Hc1.
  assert (He1 : forall x, tm_subst0 x (TmAdd (TmVar 0) (tm_shift b1)) = TmAdd x b1)
    by (intro x; unfold tm_subst0; cbn [tm_subst scons];
        change (tm_subst (scons x TmVar) (tm_shift b1)) with (tm_subst0 x (tm_shift b1));
        rewrite tm_subst0_shift; reflexivity).
  rewrite !He1 in Hc1.
  assert (Hf2 : has_type (TyN1 :: G) (TmAdd (tm_shift a2) (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmAdd (tm_shift a2) (TmVar 0)) b1 b2 Hf2 Hb) as Hc2.
  assert (He2 : forall y, tm_subst0 y (TmAdd (tm_shift a2) (TmVar 0)) = TmAdd a2 y)
    by (intro y; unfold tm_subst0; cbn [tm_subst scons];
        change (tm_subst (scons y TmVar) (tm_shift a2)) with (tm_subst0 y (tm_shift a2));
        rewrite tm_subst0_shift; reflexivity).
  rewrite !He2 in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma ipv_mul_cong : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyN1 a1 a2) ->
  muIPV_nd G Delta (FmEq TyN1 b1 b2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmMul a1 b1) (TmMul a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  inversion Hwa; inversion Hwb; subst.
  assert (Hf1 : has_type (TyN1 :: G) (TmMul (TmVar 0) (tm_shift b1)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmMul (TmVar 0) (tm_shift b1)) a1 a2 Hf1 Ha) as Hc1.
  assert (He1 : forall x, tm_subst0 x (TmMul (TmVar 0) (tm_shift b1)) = TmMul x b1)
    by (intro x; unfold tm_subst0; cbn [tm_subst scons];
        change (tm_subst (scons x TmVar) (tm_shift b1)) with (tm_subst0 x (tm_shift b1));
        rewrite tm_subst0_shift; reflexivity).
  rewrite !He1 in Hc1.
  assert (Hf2 : has_type (TyN1 :: G) (TmMul (tm_shift a2) (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmMul (tm_shift a2) (TmVar 0)) b1 b2 Hf2 Hb) as Hc2.
  assert (He2 : forall y, tm_subst0 y (TmMul (tm_shift a2) (TmVar 0)) = TmMul a2 y)
    by (intro y; unfold tm_subst0; cbn [tm_subst scons];
        change (tm_subst (scons y TmVar) (tm_shift a2)) with (tm_subst0 y (tm_shift a2));
        rewrite tm_subst0_shift; reflexivity).
  rewrite !He2 in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma zero_le_n1_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 TmZeroN1 n).
Proof.
  intros G Delta n HDel Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 TmZeroN1 n _ HDel (has_type_ZeroN1 G Hctx) Hn le_add_r_prv) as H1.
  cbn [fm_subst tm_subst scons] in H1.
  assert (H0 : muIPV_nd G Delta (FmEq TyN1 (TmAdd TmZeroN1 n) n))
    by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G n Hn)]).
  eapply ipv_sub_eq_r; [exact H0 | exact H1].
Qed.

Local Lemma add_zero_r_nd : forall G Delta m,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd m TmZeroN1) m).
Proof.
  intros G Delta m HDel Hm.
  pose proof (ipv_inst1 G Delta TyN1 m _ HDel Hm add_zero_r_prv) as H.
  exact H.
Qed.

Local Lemma add_comm_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd m n) (TmAdd n m)).
Proof.
  intros G Delta m n HDel Hm Hn.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 m n _ HDel Hm Hn add_comm_prv) as H.
  exact H.
Qed.

Local Lemma add_assoc_nd : forall G Delta k m n,
  Forall (wf_fm G) Delta ->
  has_type G k TyN1 ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmAdd k m) n) (TmAdd k (TmAdd m n))).
Proof.
  intros G Delta k m n HDel Hk Hm Hn.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 k m n _ HDel Hk Hm Hn add_assoc_prv) as H.
  exact H.
Qed.

Local Lemma add_le_mono_l_nd : forall G Delta m n1 n2,
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n1 n2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd m n1) (TmAdd m n2)).
Proof.
  intros G Delta m n1 n2 Hm Hsub.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsub) as [_ [HDel Hw]].
  inversion Hw; subst.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 m n1 n2 _ HDel Hm ltac:(solve_ty) ltac:(solve_ty) add_le_mono_l_prv) as Himp.
  cbn [fm_subst tm_subst scons] in Himp.
  eapply ND_ImpE; [exact Himp | exact Hsub].
Qed.

Local Lemma add_le_mono_r_nd : forall G Delta m1 m2 n,
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 m1 m2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd m1 n) (TmAdd m2 n)).
Proof.
  intros G Delta m1 m2 n Hn Hsub.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsub) as [_ [HDel Hw]].
  inversion Hw; subst.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 m1 m2 n _ HDel ltac:(solve_ty) ltac:(solve_ty) Hn add_le_mono_r_prv) as Himp.
  cbn [fm_subst tm_subst scons] in Himp.
  eapply ND_ImpE; [exact Himp | exact Hsub].
Qed.

Local Lemma mul_zero_r_prv :
  muIPV_prv [TyN1] (FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1).
Proof.
  apply (n1_ind_apply [] (FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1)).
  - solve_wf.
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ty].
  - simpl.
    set (D := [FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1]).
    assert (HD : Forall (wf_fm [TyN1]) D) by solve_del.
    assert (HIH : muIPV_nd [TyN1] D (FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1))
      by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (H1 : muIPV_nd [TyN1] D
                   (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) TmZeroN1)
                              (TmAdd TmZeroN1 (TmMul (TmVar 0) TmZeroN1))))
      by (apply ND_Ax; [exact HD | apply Ax_N1_MulSucc; solve_ty]).
    assert (H2 : muIPV_nd [TyN1] D
                   (FmEq TyN1 (TmAdd TmZeroN1 (TmMul (TmVar 0) TmZeroN1))
                              (TmMul (TmVar 0) TmZeroN1)))
      by (apply ND_Ax; [exact HD | apply Ax_N1_AddZero; solve_ty]).
    eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact H1 | exact H2] | exact HIH].
Qed.

Local Lemma mul_succ_r_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
               (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                      (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))).
  - solve_wf.
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    assert (H1 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmSucc (TmVar 0))) TmZeroN1))
      by (apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ty]).
    assert (H2 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmMul TmZeroN1 (TmVar 0))) (TmMul TmZeroN1 (TmVar 0))))
      by (apply ND_Ax; [constructor | apply Ax_N1_AddZero; solve_ty]).
    assert (H3 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ty]).
    eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; eapply ipv_eq_trans; [exact H2 | exact H3]].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    set (D1 := [FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                          (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    assert (HIH : muIPV_nd G1 D1
                    (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                               (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (HL1 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                               (TmAdd (TmSucc (TmVar 1)) (TmMul (TmVar 0) (TmSucc (TmVar 1))))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    assert (HL2 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 1)) (TmMul (TmVar 0) (TmSucc (TmVar 1))))
                               (TmAdd (TmSucc (TmVar 1)) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))))
      by (apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ty] | exact HIH]).
    assert (HL3 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 1)) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))
                               (TmSucc (TmAdd (TmVar 1) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ty]).
    assert (HR1 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmMul (TmSucc (TmVar 0)) (TmVar 1)))
                               (TmAdd (TmSucc (TmVar 0)) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))))))
      by (apply ipv_add_cong;
            [ apply ND_EqI; [exact HD1 | solve_ty]
            | apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty] ]).
    assert (HR2 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))))
                               (TmSucc (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ty]).
    assert (Hmid : muIPV_nd G1 D1
                     (FmEq TyN1 (TmAdd (TmVar 1) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))
                                (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))).
    { eapply ipv_eq_trans.
      - apply ipv_eq_sym, add_assoc_nd; [exact HD1 | solve_ty | solve_ty | solve_ty].
      - eapply ipv_eq_trans.
        + apply ipv_add_cong; [apply add_comm_nd; [exact HD1 | solve_ty | solve_ty] | apply ND_EqI; [exact HD1 | solve_ty]].
        + apply add_assoc_nd; [exact HD1 | solve_ty | solve_ty | solve_ty]. }
    eapply ipv_eq_trans; [eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact HL1 | exact HL2] | exact HL3] |].
    eapply ipv_eq_trans; [apply ipv_succ_cong; exact Hmid |].
    apply ipv_eq_sym; eapply ipv_eq_trans; [exact HR1 | exact HR2].
Qed.

Local Lemma mul_comm_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0)))).
  - solve_wf.
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    assert (H1 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ty]).
    pose proof (ipv_inst1 [TyN1] [] TyN1 (TmVar 0) _ (Forall_nil _) (T_Var [TyN1] 0 TyN1 eq_refl eq_refl) mul_zero_r_prv) as H2.
    simpl in H2.
    eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; exact H2].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    set (D1 := [FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (H1 : muIPV_nd G1 D1
                   (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1))
                              (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD1
                  (T_Var G1 1 TyN1 eq_refl eq_refl) (T_Var G1 0 TyN1 eq_refl eq_refl) mul_succ_r_prv) as H2.
    simpl in H2.
    eapply ipv_eq_trans; [exact H1 |].
    eapply ipv_eq_trans; [apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ty] | exact HIH] |].
    apply ipv_eq_sym; exact H2.
Qed.

Local Lemma mul_comm_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmMul m n) (TmMul n m)).
Proof.
  intros G Delta m n HDel Hm Hn.
  exact (ipv_inst2 G Delta TyN1 TyN1 m n _ HDel Hm Hn mul_comm_prv).
Qed.

Local Lemma mul_one_l_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmMul (TmSucc TmZeroN1) n) n).
Proof.
  intros G Delta n HDel Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (H1 : muIPV_nd G Delta
                 (FmEq TyN1 (TmMul (TmSucc TmZeroN1) n) (TmAdd n (TmMul TmZeroN1 n))))
    by (apply ND_Ax; [exact HDel | apply Ax_N1_MulSucc; solve_ty]).
  assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmMul TmZeroN1 n) TmZeroN1))
    by (apply ND_Ax; [exact HDel | apply Ax_N1_MulZero; exact Hn]).
  eapply ipv_eq_trans; [exact H1 |].
  eapply ipv_eq_trans;
    [ apply ipv_add_cong; [apply ND_EqI; [exact HDel | exact Hn] | exact H2]
    | apply add_zero_r_nd; [exact HDel | exact Hn] ].
Qed.

Local Lemma mul_one_r_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmMul n (TmSucc TmZeroN1)) n).
Proof.
  intros G Delta n HDel Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  eapply ipv_eq_trans;
    [ apply mul_comm_nd; [exact HDel | exact Hn | solve_ty]
    | apply mul_one_l_nd; [exact HDel | exact Hn] ].
Qed.

Local Lemma mul_add_distr_r_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
               (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                      (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2))))).
  - solve_wf.
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyN1]).
    assert (HL : muIPV_nd G0 []
                   (FmEq TyN1 (TmMul (TmAdd TmZeroN1 (TmVar 0)) (TmVar 1))
                              (TmMul (TmVar 0) (TmVar 1))))
      by (apply ipv_mul_cong;
            [ apply ND_Ax; [constructor | apply Ax_N1_AddZero; solve_ty]
            | apply ND_EqI; [constructor | solve_ty] ]).
    assert (HR1 : muIPV_nd G0 []
                    (FmEq TyN1 (TmAdd (TmMul TmZeroN1 (TmVar 1)) (TmMul (TmVar 0) (TmVar 1)))
                               (TmAdd TmZeroN1 (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ipv_add_cong;
            [ apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ty]
            | apply ND_EqI; [constructor | solve_ty] ]).
    assert (HR2 : muIPV_nd G0 []
                    (FmEq TyN1 (TmAdd TmZeroN1 (TmMul (TmVar 0) (TmVar 1)))
                               (TmMul (TmVar 0) (TmVar 1))))
      by (apply ND_Ax; [constructor | apply Ax_N1_AddZero; solve_ty]).
    eapply ipv_eq_trans; [exact HL | apply ipv_eq_sym; eapply ipv_eq_trans; [exact HR1 | exact HR2]].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    set (D1 := [FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                          (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    assert (HIH : muIPV_nd G1 D1
                    (FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                               (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (HL1 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmMul (TmAdd (TmSucc (TmVar 0)) (TmVar 1)) (TmVar 2))
                               (TmMul (TmSucc (TmAdd (TmVar 0) (TmVar 1))) (TmVar 2))))
      by (apply ipv_mul_cong;
            [ apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ty]
            | apply ND_EqI; [exact HD1 | solve_ty] ]).
    assert (HL2 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmMul (TmSucc (TmAdd (TmVar 0) (TmVar 1))) (TmVar 2))
                               (TmAdd (TmVar 2) (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    assert (HL3 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmAdd (TmVar 2) (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2)))
                               (TmAdd (TmVar 2) (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2))))))
      by (apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ty] | exact HIH]).
    assert (HR1 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmAdd (TmMul (TmSucc (TmVar 0)) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))
                               (TmAdd (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 2))) (TmMul (TmVar 1) (TmVar 2)))))
      by (apply ipv_add_cong;
            [ apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]
            | apply ND_EqI; [exact HD1 | solve_ty] ]).
    assert (HR2 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmAdd (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 2))) (TmMul (TmVar 1) (TmVar 2)))
                               (TmAdd (TmVar 2) (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2))))))
      by (apply add_assoc_nd; [exact HD1 | solve_ty | solve_ty | solve_ty]).
    eapply ipv_eq_trans; [eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact HL1 | exact HL2] | exact HL3] |].
    apply ipv_eq_sym; eapply ipv_eq_trans; [exact HR1 | exact HR2].
Qed.

Local Lemma mul_add_distr_r_nd : forall G Delta a b c,
  Forall (wf_fm G) Delta ->
  has_type G a TyN1 ->
  has_type G b TyN1 ->
  has_type G c TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmMul (TmAdd a b) c) (TmAdd (TmMul a c) (TmMul b c))).
Proof.
  intros G Delta a b c HDel Ha Hb Hc.
  exact (ipv_inst3 G Delta TyN1 TyN1 TyN1 a b c _ HDel Ha Hb Hc mul_add_distr_r_prv).
Qed.

Local Lemma mul_le_mono_l_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
           (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
                  (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2))))).
  - solve_wf.
  - apply D0_Imp; apply D0_Sub.
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyN1]).
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]).
    assert (HD0 : Forall (wf_fm G0) D0) by solve_del.
    assert (He1 : muIPV_nd G0 D0 (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [exact HD0 | apply Ax_N1_MulZero; solve_ty]).
    assert (He2 : muIPV_nd G0 D0 (FmEq TyN1 (TmMul TmZeroN1 (TmVar 1)) TmZeroN1))
      by (apply ND_Ax; [exact HD0 | apply Ax_N1_MulZero; solve_ty]).
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact He2 |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact He1 |].
    apply sub_refl_nd; [reflexivity | exact HD0 | solve_ty].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    set (IHf := FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
                      (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2)))).
    apply ND_ImpI; [solve_wf |].
    set (D1 := [FmSub TyN1 TyN1 (TmVar 1) (TmVar 2); IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    assert (Hn : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2)))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hm : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2))))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity] | exact Hn]).
    assert (H1 : muIPV_nd G1 D1
                   (FmSub TyN1 TyN1 (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))
                                    (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply add_le_mono_r_nd; [solve_ty | exact Hn]).
    assert (H2 : muIPV_nd G1 D1
                   (FmSub TyN1 TyN1 (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 1)))
                                    (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 2)))))
      by (apply add_le_mono_l_nd; [solve_ty | exact Hm]).
    assert (H12 : muIPV_nd G1 D1
                    (FmSub TyN1 TyN1 (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))
                                     (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 2)))))
      by (eapply ipv_sub_trans_n1; [exact H1 | exact H2]).
    assert (He1 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1))
                               (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    assert (He2 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 2))
                               (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact He2 |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact He1 | exact H12].
Qed.

Local Lemma mul_le_mono_l_nd : forall G Delta m n1 n2,
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n1 n2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmMul m n1) (TmMul m n2)).
Proof.
  intros G Delta m n1 n2 Hm Hsub.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsub) as [_ [HDel Hw]].
  inversion Hw; subst.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 m n1 n2 _ HDel Hm ltac:(solve_ty) ltac:(solve_ty) mul_le_mono_l_prv) as Himp.
  cbn [fm_subst tm_subst scons] in Himp.
  eapply ND_ImpE; [exact Himp | exact Hsub].
Qed.

Local Lemma mul_le_mono_r_nd : forall G Delta m1 m2 n,
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 m1 m2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmMul m1 n) (TmMul m2 n)).
Proof.
  intros G Delta m1 m2 n Hn Hsub.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsub) as [_ [HDel Hw]].
  inversion Hw; subst.
  eapply ipv_sub_eq_r; [apply mul_comm_nd; [exact HDel | exact Hn | solve_ty] |].
  eapply ipv_sub_eq_l; [apply mul_comm_nd; [exact HDel | exact Hn | solve_ty] |].
  apply mul_le_mono_l_nd; [exact Hn | exact Hsub].
Qed.

Local Lemma add_le_cancel_l_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 2)))
           (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmImp (FmSub TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 2)))
                  (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2)))).
  - solve_wf.
  - apply D0_Imp; apply D0_Sub.
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyN1]).
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmSub TyN1 TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmAdd TmZeroN1 (TmVar 1))]).
    assert (HD0 : Forall (wf_fm G0) D0) by solve_del.
    assert (He1 : muIPV_nd G0 D0 (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)))
      by (apply ND_Ax; [exact HD0 | apply Ax_N1_AddZero; solve_ty]).
    assert (He2 : muIPV_nd G0 D0 (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 1)) (TmVar 1)))
      by (apply ND_Ax; [exact HD0 | apply Ax_N1_AddZero; solve_ty]).
    eapply ipv_sub_eq_r; [exact He2 |].
    eapply ipv_sub_eq_l; [exact He1 |].
    apply ND_Hyp; [reflexivity | exact HD0 | left; reflexivity].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    set (IHf := FmImp (FmSub TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 2)))
                      (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))).
    apply ND_ImpI; [solve_wf |].
    set (D1 := [FmSub TyN1 TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1))
                                (TmAdd (TmSucc (TmVar 0)) (TmVar 2)); IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    assert (He1 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1))
                               (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ty]).
    assert (He2 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 2))
                               (TmSucc (TmAdd (TmVar 0) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ty]).
    assert (Hs : muIPV_nd G1 D1
                   (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmVar 0) (TmVar 1)))
                                    (TmSucc (TmAdd (TmVar 0) (TmVar 2))))).
    { eapply ipv_sub_eq_r; [exact He2 |].
      eapply ipv_sub_eq_l; [exact He1 |].
      apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]. }
    assert (Hc : muIPV_nd G1 D1
                   (FmSub TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 2)))).
    { eapply nd_iff_l;
        [ apply succ_cancel_nd; [exact HD1 | solve_ty | solve_ty]
        | exact Hs ]. }
    eapply ND_ImpE;
      [ apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity]
      | exact Hc ].
Qed.

Local Lemma add_le_cancel_l_nd : forall G Delta c a b,
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd c a) (TmAdd c b)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a b).
Proof.
  intros G Delta c a b Hsub.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsub) as [_ [HDel Hw]].
  inversion Hw as [| | | G0 s0 t0 lhs rhs Hlhs Hrhs | | | | |]; subst.
  inversion Hlhs; inversion Hrhs; subst.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 c a b _ HDel ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) add_le_cancel_l_prv) as Himp.
  cbn [fm_subst tm_subst scons] in Himp.
  eapply ND_ImpE; [exact Himp | exact Hsub].
Qed.

(* ========================================================================= *)
(* Unfolding Lemmas for amp_unsat_at                                         *)
(* ========================================================================= *)

Local Lemma amp_unsat_at_zero_nd : forall G Delta cap u0,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 ->
  has_type G u0 TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 u0 cap) ->
  muIPV_nd G Delta (FmEq TyN1 (amp_unsat_at cap u0 TmZeroN1) u0).
Proof.
  intros G Delta cap u0 HDel Hcap Hu0 Hsub.
  pose proof (has_type_wf_ctx _ _ _ Hcap) as Hctx.
  set (step := TmCase (TmVar 0) (tm_shift (tm_shift u0)) (TmAdd (TmVar 0) (TmVar 0))).
  set (v := TmInl TyOne TyN1 TmUnit).
  assert (Hv : has_type G v (unfold_mu FN1))
    by (change (unfold_mu FN1) with (TySum TyOne TyN1); apply T_Inl; [reflexivity | solve_ty]).
  assert (Hstep : has_type (ty_subst0 TyN1 FN1 :: G) step TyN1)
    by (apply has_type_amp_step; exact Hu0).
  set (cand := iter_step_cand FN1 TyN1 v step cap).
  assert (Hcand_ty : has_type G cand TyN1)
    by (eapply has_type_iter_step_cand; [reflexivity | reflexivity | exact Hv | exact Hstep | exact Hcap]).
  set (br := TmIter FN1 TyN1 (TmVar 0) (tm_ren (up_ren S) step) (tm_shift cap)).
  assert (Hbr_eq : br = amp_unsat_at (tm_shift cap) (tm_shift u0) (TmVar 0)).
  { unfold br, step, amp_unsat_at; cbn [tm_ren].
    change (up_ren S 0) with 0; change (up_ren (up_ren S) 0) with 0.
    rewrite !up_ren_tm_shift; reflexivity. }
  assert (Hbr : has_type_branches G [TyN1] [TyN1] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    rewrite Hbr_eq; solve_ty. }
  assert (HD5 : muIPV_nd G Delta
                  (FmEq (TySum TyOne TyN1)
                    (TmMap FN1 v [br])
                    (TmInl TyOne TyN1 (TmMap TyOne TmUnit [br]))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1] [TyN1] [br] TmUnit Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr (T_Unit G Hctx))]).
  set (m1 := TmMap TyOne TmUnit [br]).
  assert (Hm1 : has_type G m1 TyOne)
    by (unfold m1; change TyOne with (ty_inst [TyN1] TyOne) at 2;
        apply (T_Map G TyOne [TyN1] [TyN1] TmUnit [br] Hctx eq_refl eq_refl eq_refl eq_refl (T_Unit G Hctx) Hbr)).
  pose proof (ipv_eq_cong G Delta (TySum TyOne TyN1) TyN1 step (TmMap FN1 v [br]) (TmInl TyOne TyN1 m1) Hstep HD5) as Hc1.
  change (tm_subst0 (TmMap FN1 v [br]) step) with cand in Hc1.
  assert (Hstep_sub : forall w,
    tm_subst0 w step = TmCase w (tm_shift u0) (TmAdd (TmVar 0) (TmVar 0))).
  { intro w; unfold step, tm_subst0; cbn [tm_subst].
    change (up_tm (scons w TmVar) 0) with (TmVar 0).
    rewrite up_tm_tm_shift.
    change (tm_subst (scons w TmVar) (tm_shift u0)) with (tm_subst0 w (tm_shift u0)).
    rewrite tm_subst0_shift; reflexivity. }
  rewrite Hstep_sub in Hc1.
  assert (HbL : muIPV_nd G Delta
                  (FmEq TyN1 (TmCase (TmInl TyOne TyN1 m1) (tm_shift u0) (TmAdd (TmVar 0) (TmVar 0)))
                             (tm_subst0 m1 (tm_shift u0)))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaL Intuitionistic G TyOne TyN1 TyN1 m1 (tm_shift u0) (TmAdd (TmVar 0) (TmVar 0)) eq_refl Hm1);
      solve_ty. }
  rewrite tm_subst0_shift in HbL.
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyN1 cand u0))
    by (eapply ipv_eq_trans; [exact Hc1 | exact HbL]).
  assert (Hnorm_mono : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm u0) (TmNorm cap))).
  { eapply ND_ImpE;
      [ apply ND_Ax; [exact HDel | apply (Ax_S5_NormMono Intuitionistic G TyN1 TyN1 u0 cap Hu0 Hcap)]
      | exact Hsub ]. }
  assert (Hf_n : has_type (TyN1 :: G) (TmNorm (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmNorm (TmVar 0)) cand u0 Hf_n Hcand_eq) as Hncand.
  cbn [tm_subst0 tm_subst scons] in Hncand.
  assert (Hguard : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm cap)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hncand | exact Hnorm_mono]).
  assert (HI1 : muIPV_nd G Delta
                  (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm cap))
                         (FmEq TyN1 (amp_unsat_at cap u0 TmZeroN1) cand)))
    by (apply ND_Ax; [exact HDel | exact (Ax_I1 Intuitionistic G FN1 TyN1 TyN1 v step cap eq_refl eq_refl Hv Hstep Hcap)]).
  eapply ipv_eq_trans; [eapply ND_ImpE; [exact HI1 | exact Hguard] | exact Hcand_eq].
Qed.

Local Lemma amp_unsat_at_succ_nd : forall G Delta cap u0 k,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 ->
  has_type G u0 TyN1 ->
  has_type G k TyN1 ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmAdd (amp_unsat_at cap u0 k) (amp_unsat_at cap u0 k)) cap) ->
  muIPV_nd G Delta
    (FmEq TyN1 (amp_unsat_at cap u0 (TmSucc k))
               (TmAdd (amp_unsat_at cap u0 k) (amp_unsat_at cap u0 k))).
Proof.
  intros G Delta cap u0 k HDel Hcap Hu0 Hk Hsub.
  pose proof (has_type_wf_ctx _ _ _ Hcap) as Hctx.
  set (r := amp_unsat_at cap u0 k).
  assert (Hr : has_type G r TyN1) by (unfold r; solve_ty).
  set (step := TmCase (TmVar 0) (tm_shift (tm_shift u0)) (TmAdd (TmVar 0) (TmVar 0))).
  set (v := TmInr TyOne TyN1 k).
  assert (Hv : has_type G v (unfold_mu FN1))
    by (change (unfold_mu FN1) with (TySum TyOne TyN1); apply T_Inr; [reflexivity | exact Hk]).
  assert (Hstep : has_type (ty_subst0 TyN1 FN1 :: G) step TyN1)
    by (apply has_type_amp_step; exact Hu0).
  set (cand := iter_step_cand FN1 TyN1 v step cap).
  assert (Hcand_ty : has_type G cand TyN1)
    by (eapply has_type_iter_step_cand; [reflexivity | reflexivity | exact Hv | exact Hstep | exact Hcap]).
  set (br := TmIter FN1 TyN1 (TmVar 0) (tm_ren (up_ren S) step) (tm_shift cap)).
  assert (Hbr_eq : br = amp_unsat_at (tm_shift cap) (tm_shift u0) (TmVar 0)).
  { unfold br, step, amp_unsat_at; cbn [tm_ren].
    change (up_ren S 0) with 0; change (up_ren (up_ren S) 0) with 0.
    rewrite !up_ren_tm_shift; reflexivity. }
  assert (Hbr : has_type_branches G [TyN1] [TyN1] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    rewrite Hbr_eq; solve_ty. }
  assert (HD5r : muIPV_nd G Delta
                   (FmEq (TySum TyOne TyN1)
                     (TmMap FN1 v [br])
                     (TmInr TyOne TyN1 (TmMap (TyVar 0) k [br]))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D5_SumR Intuitionistic G TyOne (TyVar 0) [TyN1] [TyN1] [br] k Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr Hk)]).
  assert (HD5v : muIPV_nd G Delta
                   (FmEq TyN1 (TmMap (TyVar 0) k [br]) (tm_subst0 k br)))
    by (apply ND_Ax; [exact HDel | exact (Ax_D5_Var Intuitionistic G [TyN1] [TyN1] [br] 0 TyN1 TyN1 br k Hctx eq_refl eq_refl eq_refl Hbr eq_refl eq_refl eq_refl Hk)]).
  assert (Hsub_br : tm_subst0 k br = r).
  { rewrite Hbr_eq; unfold tm_subst0; rewrite tm_subst_amp_unsat_at.
    change (tm_subst (scons k TmVar) (tm_shift cap)) with (tm_subst0 k (tm_shift cap)).
    change (tm_subst (scons k TmVar) (tm_shift u0)) with (tm_subst0 k (tm_shift u0)).
    change (tm_subst (scons k TmVar) (TmVar 0)) with k.
    rewrite !tm_subst0_shift; reflexivity. }
  rewrite Hsub_br in HD5v.
  assert (Hf_inr : has_type (TyN1 :: G) (TmInr TyOne TyN1 (TmVar 0)) (TySum TyOne TyN1))
    by (apply T_Inr; [reflexivity | solve_ty]).
  pose proof (ipv_eq_cong G Delta TyN1 (TySum TyOne TyN1) (TmInr TyOne TyN1 (TmVar 0))
                (TmMap (TyVar 0) k [br]) r Hf_inr HD5v) as Hinr_eq.
  cbn [tm_subst0 tm_subst scons] in Hinr_eq.
  assert (Hmap_eq : muIPV_nd G Delta (FmEq (TySum TyOne TyN1) (TmMap FN1 v [br]) (TmInr TyOne TyN1 r)))
    by (eapply ipv_eq_trans; [exact HD5r | exact Hinr_eq]).
  pose proof (ipv_eq_cong G Delta (TySum TyOne TyN1) TyN1 step (TmMap FN1 v [br]) (TmInr TyOne TyN1 r) Hstep Hmap_eq) as Hc1.
  change (tm_subst0 (TmMap FN1 v [br]) step) with cand in Hc1.
  assert (Hstep_sub : forall w,
    tm_subst0 w step = TmCase w (tm_shift u0) (TmAdd (TmVar 0) (TmVar 0))).
  { intro w; unfold step, tm_subst0; cbn [tm_subst].
    change (up_tm (scons w TmVar) 0) with (TmVar 0).
    rewrite up_tm_tm_shift.
    change (tm_subst (scons w TmVar) (tm_shift u0)) with (tm_subst0 w (tm_shift u0)).
    rewrite tm_subst0_shift; reflexivity. }
  rewrite Hstep_sub in Hc1.
  assert (HbR : muIPV_nd G Delta
                  (FmEq TyN1 (TmCase (TmInr TyOne TyN1 r) (tm_shift u0) (TmAdd (TmVar 0) (TmVar 0)))
                             (TmAdd r r))).
  { change (TmAdd r r) with (tm_subst0 r (TmAdd (TmVar 0) (TmVar 0))).
    apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaR Intuitionistic G TyOne TyN1 TyN1 r (tm_shift u0) (TmAdd (TmVar 0) (TmVar 0)) eq_refl Hr);
      solve_ty. }
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyN1 cand (TmAdd r r)))
    by (eapply ipv_eq_trans; [exact Hc1 | exact HbR]).
  assert (Hnorm_mono : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmAdd r r)) (TmNorm cap))).
  { eapply ND_ImpE;
      [ apply ND_Ax; [exact HDel | apply (Ax_S5_NormMono Intuitionistic G TyN1 TyN1 (TmAdd r r) cap); solve_ty]
      | exact Hsub ]. }
  assert (Hf_n : has_type (TyN1 :: G) (TmNorm (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmNorm (TmVar 0)) cand (TmAdd r r) Hf_n Hcand_eq) as Hncand.
  cbn [tm_subst0 tm_subst scons] in Hncand.
  assert (Hguard : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm cap)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hncand | exact Hnorm_mono]).
  assert (HI1 : muIPV_nd G Delta
                  (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm cap))
                         (FmEq TyN1 (amp_unsat_at cap u0 (TmSucc k)) cand)))
    by (apply ND_Ax; [exact HDel | exact (Ax_I1 Intuitionistic G FN1 TyN1 TyN1 v step cap eq_refl eq_refl Hv Hstep Hcap)]).
  eapply ipv_eq_trans; [eapply ND_ImpE; [exact HI1 | exact Hguard] | exact Hcand_eq].
Qed.

(* ========================================================================= *)
(* Required Exported Theorems                                                *)
(* ========================================================================= *)

Theorem amp_unsat_at_zero :
  fp_prv __fp_ipv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
           (FmEq TyN1 (amp_unsat_at (TmVar 0) (TmVar 1) TmZeroN1) (TmVar 1))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [solve_wf |].
  apply amp_unsat_at_zero_nd; [solve_del | solve_ty | solve_ty |].
  apply ND_Hyp; [reflexivity | solve_del | left; reflexivity].
Qed.

Theorem amp_unsat_at_succ :
  fp_prv __fp_ipv [TyN1; TyN1; TyN1]
    (FmImp
      (FmSub TyN1 TyN1
        (TmAdd (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2))
               (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2)))
        (TmVar 0))
      (FmEq TyN1
        (amp_unsat_at (TmVar 0) (TmVar 1) (TmSucc (TmVar 2)))
        (TmAdd (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2))
               (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2))))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [solve_wf |].
  apply amp_unsat_at_succ_nd; [solve_del | solve_ty | solve_ty | solve_ty |].
  apply ND_Hyp; [reflexivity | solve_del | left; reflexivity].
Qed.

Local Lemma cl_amp_completeness_aux :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (amp_unsat_at (TmVar 1) TmZeroN1 (TmVar 0)) TmZeroN1).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmEq TyN1 (amp_unsat_at (TmVar 1) TmZeroN1 (TmVar 0)) TmZeroN1)).
  - solve_wf.
  - apply D0_Eq.
  - change (fm_subst0 TmZeroN1 (FmEq TyN1 (amp_unsat_at (TmVar 1) TmZeroN1 (TmVar 0)) TmZeroN1))
      with (FmEq TyN1 (amp_unsat_at (TmVar 0) TmZeroN1 TmZeroN1) TmZeroN1).
    apply amp_unsat_at_zero_nd; [solve_del | solve_ty | solve_ty |].
    apply zero_le_n1_nd; [solve_del | solve_ty].
  - change (fm_subst (scons (TmSucc (TmVar 0)) (fun i : nat => TmVar (S i)))
              (FmEq TyN1 (amp_unsat_at (TmVar 1) TmZeroN1 (TmVar 0)) TmZeroN1))
      with (FmEq TyN1 (amp_unsat_at (TmVar 1) TmZeroN1 (TmSucc (TmVar 0))) TmZeroN1).
    set (G1 := [TyN1; TyN1]).
    set (r := amp_unsat_at (TmVar 1) TmZeroN1 (TmVar 0)).
    set (D1 := [FmEq TyN1 r TmZeroN1]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, r; solve_del).
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 r TmZeroN1))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hrr0 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd r r) TmZeroN1)).
    { eapply ipv_eq_trans;
        [ apply ipv_add_cong; [exact HIH | exact HIH]
        | apply ND_Ax; [exact HD1 | apply Ax_N1_AddZero; solve_ty] ]. }
    assert (Hrr_le : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmAdd r r) (TmVar 1))).
    { eapply ipv_sub_eq_l;
        [ apply ipv_eq_sym; exact Hrr0
        | apply zero_le_n1_nd; [exact HD1 | solve_ty] ]. }
    eapply ipv_eq_trans.
    + apply amp_unsat_at_succ_nd; [exact HD1 | solve_ty | solve_ty | solve_ty | exact Hrr_le].
    + exact Hrr0.
Qed.

Theorem cl_amp_completeness :
  fp_prv __fp_ipv [TyN1; TyN1]
    (FmEq TyN1 (amp_unsat_at (TmVar 0) TmZeroN1 (TmVar 1)) TmZeroN1).
Proof.
  apply ipv_to_prv.
  exact (ipv_inst2 [TyN1; TyN1] [] TyN1 TyN1 (TmVar 1) (TmVar 0) _ (Forall_nil _)
           (T_Var [TyN1; TyN1] 1 TyN1 eq_refl eq_refl)
           (T_Var [TyN1; TyN1] 0 TyN1 eq_refl eq_refl)
           cl_amp_completeness_aux).
Qed.

Theorem cl_amp_linear_factor :
  fp_prv __fp_ipv [TyN1; TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 1))
      (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
        (FmImp
          (FmBForallSub TyN1 TyN1 (TmVar 2)
            (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 3))
                   (FmSub TyN1 TyN1
                     (TmAdd (amp_unsat_at (TmVar 1) (TmVar 2) (TmVar 0))
                            (amp_unsat_at (TmVar 1) (TmVar 2) (TmVar 0)))
                     (TmVar 1))))
          (FmEq TyN1
            (TmMul (amp_unsat_at (TmVar 0) (TmSucc TmZeroN1) (TmVar 2)) (TmVar 1))
            (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2)))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  set (F1 := FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 1)).
  set (F2 := FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)).
  set (Body3 :=
         FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 3))
               (FmSub TyN1 TyN1
                 (TmAdd (amp_unsat_at (TmVar 1) (TmVar 2) (TmVar 0))
                        (amp_unsat_at (TmVar 1) (TmVar 2) (TmVar 0)))
                 (TmVar 1))).
  set (F3 := FmBForallSub TyN1 TyN1 (TmVar 2) Body3).
  apply ND_ImpI; [unfold F1; solve_wf |].
  apply ND_ImpI; [unfold F2; solve_wf |].
  apply ND_ImpI; [unfold F3, Body3; solve_wf |].
  set (D := [F3; F2; F1]).
  assert (HD : Forall (wf_fm G) D) by (unfold D, F3, Body3, F2, F1; solve_del).
  set (phi :=
         FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 3))
               (FmEq TyN1
                 (TmMul (amp_unsat_at (TmVar 1) (TmSucc TmZeroN1) (TmVar 0)) (TmVar 2))
                 (amp_unsat_at (TmVar 1) (TmVar 2) (TmVar 0)))).
  assert (Hwphi : wf_fm (TyN1 :: G) phi) by (unfold phi; solve_wf).
  assert (HD0phi : is_Delta0 phi) by (apply D0_Imp; [apply D0_Sub | apply D0_Eq]).
  assert (Hind : muIPV_nd G D (n1_ind_fm phi))
    by (apply prv_to_ipv; [exact HD | apply n1_ind_prv; [exact Hwphi | exact HD0phi]]).
  assert (Hall : muIPV_nd G D (FmForall TyN1 phi)).
  { eapply ND_ImpE; [exact Hind |].
    apply ND_AndI.
    - (* Base case i = 0 *)
      change (fm_subst0 TmZeroN1 phi)
        with (FmImp (FmSub TyN1 TyN1 TmZeroN1 (TmVar 2))
                    (FmEq TyN1
                      (TmMul (amp_unsat_at (TmVar 0) (TmSucc TmZeroN1) TmZeroN1) (TmVar 1))
                      (amp_unsat_at (TmVar 0) (TmVar 1) TmZeroN1))).
      apply ND_ImpI; [solve_wf |].
      set (D0 := FmSub TyN1 TyN1 TmZeroN1 (TmVar 2) :: D).
      assert (HD0 : Forall (wf_fm G) D0) by (unfold D0, D, F3, Body3, F2, F1; solve_del).
      assert (H1_u0 : muIPV_nd G D0 F1)
        by (apply ND_Hyp; [reflexivity | exact HD0 | right; right; right; left; reflexivity]).
      assert (Hu0_cap : muIPV_nd G D0 F2)
        by (apply ND_Hyp; [reflexivity | exact HD0 | right; right; left; reflexivity]).
      assert (H1_cap : muIPV_nd G D0 (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 0)))
        by (eapply ipv_sub_trans_n1; [exact H1_u0 | exact Hu0_cap]).
      assert (Ha0 : muIPV_nd G D0
                      (FmEq TyN1 (amp_unsat_at (TmVar 0) (TmSucc TmZeroN1) TmZeroN1) (TmSucc TmZeroN1)))
        by (apply amp_unsat_at_zero_nd; [exact HD0 | solve_ty | solve_ty | exact H1_cap]).
      assert (Hb0 : muIPV_nd G D0
                      (FmEq TyN1 (amp_unsat_at (TmVar 0) (TmVar 1) TmZeroN1) (TmVar 1)))
        by (apply amp_unsat_at_zero_nd; [exact HD0 | solve_ty | solve_ty | exact Hu0_cap]).
      eapply ipv_eq_trans;
        [ apply ipv_mul_cong; [exact Ha0 | apply ND_EqI; [exact HD0 | solve_ty]]
        | eapply ipv_eq_trans;
            [ apply mul_one_l_nd; [exact HD0 | solve_ty]
            | apply ipv_eq_sym; exact Hb0 ] ].
    - (* Inductive step i = S j *)
      unfold n1_ind_step_fm.
      apply ND_ForallI; [reflexivity | reflexivity | exact HD |].
      set (G1 := TyN1 :: G).
      change (fm_subst (scons (TmSucc (TmVar 0)) (fun i : nat => TmVar (S i))) phi)
        with (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 3))
                    (FmEq TyN1
                      (TmMul (amp_unsat_at (TmVar 1) (TmSucc TmZeroN1) (TmSucc (TmVar 0))) (TmVar 2))
                      (amp_unsat_at (TmVar 1) (TmVar 2) (TmSucc (TmVar 0))))).
      apply ND_ImpI; [exact Hwphi |].
      apply ND_ImpI; [solve_wf |].
      set (D1 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 3) :: phi :: map fm_shift D).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (unfold D1, D, F3, Body3, F2, F1; solve_del).
      assert (Hsj : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 3)))
        by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
      assert (HIH : muIPV_nd G1 D1 phi)
        by (apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity]).
      assert (HF3_1 : muIPV_nd G1 D1 (fm_shift F3))
        by (apply ND_Hyp; [reflexivity | exact HD1 | right; right; left; reflexivity]).
      assert (H1_u0 : muIPV_nd G1 D1 (fm_shift F1))
        by (apply ND_Hyp; [reflexivity | exact HD1 | right; right; right; right; left; reflexivity]).
      change (fm_shift F1) with (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 2)) in H1_u0.
      assert (Hj : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 3))).
      { eapply ipv_sub_trans_n1;
          [ apply n_sub_succ_n_nd; [exact HD1 | solve_ty]
          | exact Hsj ]. }
      set (a := amp_unsat_at (TmVar 1) (TmSucc TmZeroN1) (TmVar 0)).
      set (b := amp_unsat_at (TmVar 1) (TmVar 2) (TmVar 0)).
      assert (Ha_u0_b : muIPV_nd G1 D1 (FmEq TyN1 (TmMul a (TmVar 2)) b))
        by (eapply ND_ImpE; [exact HIH | exact Hj]).
      change (fm_shift F3)
        with (FmBForallSub TyN1 TyN1 (TmVar 3) (fm_ren (up_ren S) Body3)) in HF3_1.
      pose proof (nd_bforall_sub_elim Intuitionistic (muPV_axiom Intuitionistic)
                    (muPV_axiom_wf Intuitionistic)
                    G1 D1 TyN1 TyN1 (TmVar 0) (TmVar 3) (fm_ren (up_ren S) Body3)
                    (T_Var G1 0 TyN1 eq_refl eq_refl)
                    (T_Var G1 3 TyN1 eq_refl eq_refl)
                    HF3_1 Hj) as Hinst3.
      change (fm_subst0 (TmVar 0) (fm_ren (up_ren S) Body3)) with Body3 in Hinst3.
      assert (Hb_cap : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmAdd b b) (TmVar 1)))
        by (eapply ND_ImpE; [exact Hinst3 | exact Hsj]).
      assert (Haa_mul : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmAdd a a) (TmVar 2)) (TmAdd b b))).
      { eapply ipv_eq_trans.
        - apply mul_add_distr_r_nd; [exact HD1 | unfold a; solve_ty | unfold a; solve_ty | solve_ty].
        - apply ipv_add_cong; exact Ha_u0_b. }
      assert (Haa_le_bb : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmAdd a a) (TmAdd b b))).
      { eapply ipv_sub_eq_r; [exact Haa_mul |].
        eapply ipv_sub_eq_l; [apply mul_one_r_nd; [exact HD1 | unfold a; solve_ty] |].
        apply mul_le_mono_l_nd; [unfold a; solve_ty | exact H1_u0]. }
      assert (Ha_cap : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmAdd a a) (TmVar 1)))
        by (eapply ipv_sub_trans_n1; [exact Haa_le_bb | exact Hb_cap]).
      assert (Hunf_a : muIPV_nd G1 D1
                         (FmEq TyN1 (amp_unsat_at (TmVar 1) (TmSucc TmZeroN1) (TmSucc (TmVar 0)))
                                    (TmAdd a a)))
        by (apply amp_unsat_at_succ_nd; [exact HD1 | solve_ty | solve_ty | solve_ty | exact Ha_cap]).
      assert (Hunf_b : muIPV_nd G1 D1
                         (FmEq TyN1 (amp_unsat_at (TmVar 1) (TmVar 2) (TmSucc (TmVar 0)))
                                    (TmAdd b b)))
        by (apply amp_unsat_at_succ_nd; [exact HD1 | solve_ty | solve_ty | solve_ty | exact Hb_cap]).
      eapply ipv_eq_trans;
        [ apply ipv_mul_cong; [exact Hunf_a | apply ND_EqI; [exact HD1 | solve_ty]]
        | eapply ipv_eq_trans; [exact Haa_mul | apply ipv_eq_sym; exact Hunf_b] ]. }
  pose proof (ND_ForallE _ _ G D TyN1 phi (TmVar 2) (T_Var G 2 TyN1 eq_refl eq_refl) Hall) as Hk_inst.
  change (fm_subst0 (TmVar 2) phi)
    with (FmImp (FmSub TyN1 TyN1 (TmVar 2) (TmVar 2))
                (FmEq TyN1
                  (TmMul (amp_unsat_at (TmVar 0) (TmSucc TmZeroN1) (TmVar 2)) (TmVar 1))
                  (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2)))) in Hk_inst.
  eapply ND_ImpE; [exact Hk_inst | apply sub_refl_nd; [reflexivity | exact HD | solve_ty]].
Qed.

Theorem pcp_log_rounds_reach_cap :
  fp_prv __fp_ipv [TyN1; TyN1; TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 2))
      (FmImp (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0))
        (FmImp
          (FmBForallSub TyN1 TyN1 (TmVar 3)
            (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 4))
                   (FmSub TyN1 TyN1
                     (TmAdd (amp_unsat_at (TmVar 1) (TmVar 3) (TmVar 0))
                            (amp_unsat_at (TmVar 1) (TmVar 3) (TmVar 0)))
                     (TmVar 1))))
          (FmImp
            (FmSub TyN1 TyN1 (TmVar 1)
              (TmMul (TmNat 3) (amp_unsat_at (TmVar 0) (TmSucc TmZeroN1) (TmVar 3))))
            (FmSub TyN1 TyN1 (TmVar 1)
              (TmMul (TmNat 3) (amp_unsat_at (TmVar 0) (TmVar 2) (TmVar 3)))))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1; TyN1]).
  set (F1 := FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 2)).
  set (F2 := FmSub TyN1 TyN1 (TmVar 2) (TmVar 0)).
  set (F3 := FmBForallSub TyN1 TyN1 (TmVar 3)
               (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 4))
                      (FmSub TyN1 TyN1
                        (TmAdd (amp_unsat_at (TmVar 1) (TmVar 3) (TmVar 0))
                               (amp_unsat_at (TmVar 1) (TmVar 3) (TmVar 0)))
                        (TmVar 1)))).
  set (A := amp_unsat_at (TmVar 0) (TmSucc TmZeroN1) (TmVar 3)).
  set (B := amp_unsat_at (TmVar 0) (TmVar 2) (TmVar 3)).
  set (F4 := FmSub TyN1 TyN1 (TmVar 1) (TmMul (TmNat 3) A)).
  apply ND_ImpI; [unfold F1; solve_wf |].
  apply ND_ImpI; [unfold F2; solve_wf |].
  apply ND_ImpI; [unfold F3; solve_wf |].
  apply ND_ImpI; [unfold F4, A; solve_wf |].
  set (D := [F4; F3; F2; F1]).
  assert (HD : Forall (wf_fm G) D) by (unfold D, F4, F3, F2, F1, A; solve_del).
  assert (H1 : muIPV_nd G D F1)
    by (apply ND_Hyp; [reflexivity | exact HD | right; right; right; left; reflexivity]).
  assert (H2 : muIPV_nd G D F2)
    by (apply ND_Hyp; [reflexivity | exact HD | right; right; left; reflexivity]).
  assert (H3 : muIPV_nd G D F3)
    by (apply ND_Hyp; [reflexivity | exact HD | right; left; reflexivity]).
  assert (H4 : muIPV_nd G D F4)
    by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
  pose proof (ipv_inst3 G D TyN1 TyN1 TyN1 (TmVar 0) (TmVar 2) (TmVar 3) _ HD
                (T_Var G 0 TyN1 eq_refl eq_refl)
                (T_Var G 2 TyN1 eq_refl eq_refl)
                (T_Var G 3 TyN1 eq_refl eq_refl)
                cl_amp_linear_factor) as Hlin0.
  change (muIPV_nd G D (FmImp F1 (FmImp F2 (FmImp F3 (FmEq TyN1 (TmMul A (TmVar 2)) B))))) in Hlin0.
  assert (Hlin : muIPV_nd G D (FmEq TyN1 (TmMul A (TmVar 2)) B))
    by (eapply ND_ImpE; [eapply ND_ImpE; [eapply ND_ImpE; [exact Hlin0 | exact H1] | exact H2] | exact H3]).
  assert (HA_le_B : muIPV_nd G D (FmSub TyN1 TyN1 A B)).
  { eapply ipv_sub_eq_r; [exact Hlin |].
    eapply ipv_sub_eq_l; [apply mul_one_r_nd; [exact HD | unfold A; solve_ty] |].
    apply mul_le_mono_l_nd; [unfold A; solve_ty | exact H1]. }
  assert (H3A_le_3B : muIPV_nd G D (FmSub TyN1 TyN1 (TmMul (TmNat 3) A) (TmMul (TmNat 3) B)))
    by (apply mul_le_mono_l_nd; [solve_ty | exact HA_le_B]).
  eapply ipv_sub_trans_n1; [exact H4 | exact H3A_le_3B].
Qed.

Local Lemma mul_three_l_nd : forall G Delta u,
  Forall (wf_fm G) Delta ->
  has_type G u TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmMul (TmNat 3) u) (TmAdd u (TmAdd u u))).
Proof.
  intros G Delta u HDel Hu.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (H0 : muIPV_nd G Delta (FmEq TyN1 (TmMul TmZeroN1 u) TmZeroN1))
    by (apply ND_Ax; [exact HDel | apply Ax_N1_MulZero; exact Hu]).
  assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmMul (TmNat 1) u) u)).
  { eapply ipv_eq_trans;
      [ apply ND_Ax; [exact HDel | apply Ax_N1_MulSucc; solve_ty]
      | eapply ipv_eq_trans;
          [ apply ipv_add_cong; [apply ND_EqI; [exact HDel | exact Hu] | exact H0]
          | apply add_zero_r_nd; [exact HDel | exact Hu] ] ]. }
  assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmMul (TmNat 2) u) (TmAdd u u))).
  { eapply ipv_eq_trans;
      [ apply ND_Ax; [exact HDel | apply Ax_N1_MulSucc; solve_ty]
      | apply ipv_add_cong; [apply ND_EqI; [exact HDel | exact Hu] | exact H1] ]. }
  eapply ipv_eq_trans;
    [ apply ND_Ax; [exact HDel | apply Ax_N1_MulSucc; solve_ty]
    | apply ipv_add_cong; [apply ND_EqI; [exact HDel | exact Hu] | exact H2] ].
Qed.

Theorem pcp_rep2_soundness_half :
  fp_prv __fp_ipv [TyN1; TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
      (FmImp (FmSub TyN1 TyN1 (TmVar 2) (TmMul (TmNat 3) (TmVar 1)))
             (FmSub TyN1 TyN1
               (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 0) (TmVar 0)))
               (TmMul (TmVar 2) (TmVar 2))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  set (s := TmVar 0).
  set (u := TmVar 1).
  set (m := TmVar 2).
  set (F1 := FmEq TyN1 (TmAdd s u) m).
  set (F2 := FmSub TyN1 TyN1 m (TmMul (TmNat 3) u)).
  apply ND_ImpI; [unfold F1, s, u, m; solve_wf |].
  apply ND_ImpI; [unfold F2, u, m; solve_wf |].
  set (D := [F2; F1]).
  assert (HD : Forall (wf_fm G) D) by (unfold D, F2, F1, s, u, m; solve_del).
  assert (Hsu_m : muIPV_nd G D (FmEq TyN1 (TmAdd s u) m))
    by (apply ND_Hyp; [reflexivity | exact HD | right; left; reflexivity]).
  assert (Hm_3u : muIPV_nd G D (FmSub TyN1 TyN1 m (TmMul (TmNat 3) u)))
    by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
  (* 1. Deduce u + s <= u + (u + u), hence s <= u + u *)
  assert (Hus_m : muIPV_nd G D (FmEq TyN1 (TmAdd u s) m))
    by (eapply ipv_eq_trans; [apply add_comm_nd; [exact HD | unfold u; solve_ty | unfold s; solve_ty] | exact Hsu_m]).
  assert (Hus_le : muIPV_nd G D (FmSub TyN1 TyN1 (TmAdd u s) (TmAdd u (TmAdd u u)))).
  { eapply ipv_sub_eq_r; [apply mul_three_l_nd; [exact HD | unfold u; solve_ty] |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hus_m | exact Hm_3u]. }
  assert (Hs_le_2u : muIPV_nd G D (FmSub TyN1 TyN1 s (TmAdd u u)))
    by (eapply add_le_cancel_l_nd; exact Hus_le).
  (* 2. Deduce s * s <= (u + u) * s = u * s + u * s *)
  assert (Hss_le_2us : muIPV_nd G D (FmSub TyN1 TyN1 (TmMul s s) (TmAdd (TmMul u s) (TmMul u s)))).
  { eapply ipv_sub_eq_r;
      [ apply mul_add_distr_r_nd; [exact HD | unfold u; solve_ty | unfold u; solve_ty | unfold s; solve_ty]
      | apply mul_le_mono_r_nd; [unfold s; solve_ty | exact Hs_le_2u] ]. }
  (* 3. Since s <= s + u = m, deduce u * s <= u * m, so s * s <= u * s + u * m *)
  assert (Hs_le_m : muIPV_nd G D (FmSub TyN1 TyN1 s m)).
  { eapply ipv_sub_eq_r; [exact Hsu_m |].
    exact (ipv_inst2 G D TyN1 TyN1 s u _ HD (T_Var G 0 TyN1 eq_refl eq_refl) (T_Var G 1 TyN1 eq_refl eq_refl) le_add_r_prv). }
  assert (Hus_le_um : muIPV_nd G D (FmSub TyN1 TyN1 (TmMul u s) (TmMul u m)))
    by (apply mul_le_mono_l_nd; [unfold u; solve_ty | exact Hs_le_m]).
  assert (Hss_le_us_um : muIPV_nd G D (FmSub TyN1 TyN1 (TmMul s s) (TmAdd (TmMul u s) (TmMul u m)))).
  { eapply ipv_sub_trans_n1;
      [ exact Hss_le_2us
      | apply add_le_mono_l_nd; [unfold u, s; solve_ty | exact Hus_le_um] ]. }
  (* 4. Add s * s on the left: s * s + s * s <= s * s + (u * s + u * m) *)
  assert (H2ss_le : muIPV_nd G D
                      (FmSub TyN1 TyN1 (TmAdd (TmMul s s) (TmMul s s))
                                       (TmAdd (TmMul s s) (TmAdd (TmMul u s) (TmMul u m)))))
    by (apply add_le_mono_l_nd; [unfold s; solve_ty | exact Hss_le_us_um]).
  (* 5. Show s * s + (u * s + u * m) = m * m *)
  assert (Hsm_eq : muIPV_nd G D (FmEq TyN1 (TmMul s m) (TmAdd (TmMul s s) (TmMul u s)))).
  { eapply ipv_eq_trans; [apply mul_comm_nd; [exact HD | unfold s; solve_ty | unfold m; solve_ty] |].
    eapply ipv_eq_trans.
    - apply ipv_mul_cong; [apply ipv_eq_sym; exact Hsu_m | apply ND_EqI; [exact HD | unfold s; solve_ty]].
    - apply mul_add_distr_r_nd; [exact HD | unfold s; solve_ty | unfold u; solve_ty | unfold s; solve_ty]. }
  assert (Hmm_eq : muIPV_nd G D (FmEq TyN1 (TmAdd (TmMul s s) (TmAdd (TmMul u s) (TmMul u m))) (TmMul m m))).
  { apply ipv_eq_sym.
    eapply ipv_eq_trans.
    - apply ipv_mul_cong; [apply ipv_eq_sym; exact Hsu_m | apply ND_EqI; [exact HD | unfold m; solve_ty]].
    - eapply ipv_eq_trans.
      + apply mul_add_distr_r_nd; [exact HD | unfold s; solve_ty | unfold u; solve_ty | unfold m; solve_ty].
      + eapply ipv_eq_trans.
        * apply ipv_add_cong; [exact Hsm_eq | apply ND_EqI; [exact HD | unfold u, m; solve_ty]].
        * apply add_assoc_nd; [exact HD | unfold s; solve_ty | unfold u, s; solve_ty | unfold u, m; solve_ty]. }
  eapply ipv_sub_eq_r; [exact Hmm_eq | exact H2ss_le].
Qed.

Theorem pcp_gap_target_kpt :
  fp_prv __fp_pv [TyN1; TyN1; TyN1]
    (FmExists TyN1
      (FmForall TyN1
        (FmImp
          (FmEq TyN1 (amp_unsat_at (TmVar 2) (TmVar 0) (TmVar 3)) (TmVar 4))
          (FmEq TyN1 (amp_unsat_at (TmVar 2) (TmVar 1) (TmVar 3)) (TmVar 4))))).
Proof.
  apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical)
                  (muPV_axiom_wf Classical) [TyN1; TyN1; TyN1] _)).
  set (G := [TyN1; TyN1; TyN1]).
  set (P := FmEq TyN1 (amp_unsat_at (TmVar 1) (TmVar 0) (TmVar 2)) (TmVar 3)).
  set (E := FmExists TyN1 P).
  set (Body :=
         FmForall TyN1
           (FmImp
             (FmEq TyN1 (amp_unsat_at (TmVar 2) (TmVar 0) (TmVar 3)) (TmVar 4))
             (FmEq TyN1 (amp_unsat_at (TmVar 2) (TmVar 1) (TmVar 3)) (TmVar 4)))).
  set (Goal_fm := FmExists TyN1 Body).
  assert (HwE : wf_fm G E) by (unfold E, P; solve_wf).
  assert (HwGoal : wf_fm G Goal_fm) by (unfold Goal_fm, Body; solve_wf).
  eapply ND_OrE.
  - apply (ND_LEM Classical (muPV_axiom Classical) G [] E eq_refl (Forall_nil _) HwE).
  - (* Case 1: exists w, P(w) -> witness y := w *)
    eapply ND_ExistsE with (sigma := TyN1) (phi := P).
    + exact HwGoal.
    + apply ND_Hyp; [reflexivity | unfold E, P; solve_del | left; reflexivity].
    + set (G1 := TyN1 :: G).
      set (D1 := P :: map fm_shift [E]).
      assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, E, P; solve_del).
      change (fm_shift Goal_fm)
        with (FmExists TyN1
               (FmForall TyN1
                 (FmImp
                   (FmEq TyN1 (amp_unsat_at (TmVar 3) (TmVar 0) (TmVar 4)) (TmVar 5))
                   (FmEq TyN1 (amp_unsat_at (TmVar 3) (TmVar 1) (TmVar 4)) (TmVar 5))))).
      apply ND_ExistsI with (t := TmVar 0); [solve_wf | solve_ty |].
      change (fm_subst0 (TmVar 0)
               (FmForall TyN1
                 (FmImp
                   (FmEq TyN1 (amp_unsat_at (TmVar 3) (TmVar 0) (TmVar 4)) (TmVar 5))
                   (FmEq TyN1 (amp_unsat_at (TmVar 3) (TmVar 1) (TmVar 4)) (TmVar 5)))))
        with Body.
      apply ND_ForallI; [reflexivity | reflexivity | exact HD1 |].
      apply ND_ImpI; [solve_wf |].
      apply ND_Hyp;
        [ reflexivity
        | unfold D1, E, P; solve_del
        | right; left; reflexivity ].
  - (* Case 2: ~ (exists w, P(w)) -> witness y := TmZeroN1 *)
    apply ND_ExistsI with (t := TmZeroN1); [unfold Body; solve_wf | solve_ty |].
    change (fm_subst0 TmZeroN1 Body)
      with (FmForall TyN1
             (FmImp P (FmEq TyN1 (amp_unsat_at (TmVar 1) TmZeroN1 (TmVar 2)) (TmVar 3)))).
    apply ND_ForallI; [reflexivity | reflexivity | unfold E, P; solve_del |].
    apply ND_ImpI; [unfold P; solve_wf |].
    set (G1 := TyN1 :: G).
    set (D1 := P :: map fm_shift [FmNot E]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, E, P; solve_del).
    apply ND_BotE; [solve_wf |].
    eapply ND_ImpE with (phi := fm_shift E).
    + apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity].
    + change (fm_shift E)
        with (FmExists TyN1 (FmEq TyN1 (amp_unsat_at (TmVar 2) (TmVar 0) (TmVar 3)) (TmVar 4))).
      apply ND_ExistsI with (t := TmVar 0); [solve_wf | solve_ty |].
      apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity].
Qed.
