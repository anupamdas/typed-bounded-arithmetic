From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition nb_step : tm :=
  TmCase (TmVar 0)
    (TmNil TyTwo)
    (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))).

Arguments nb_step : simpl never.

Definition nb (w b : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w nb_step b.

Definition neg_bits (w : tm) : tm := nb w (TmNorm w).

Lemma neg_bits_subst_ok (c : tm) :
  tm_subst (scons c TmVar) (neg_bits (TmVar 0)) = neg_bits c.
Proof. reflexivity. Qed.

Ltac fold_nb :=
  repeat match goal with
  | |- context [TmIter (FList TyTwo) TyW2 ?w nb_step ?b] =>
      change (TmIter (FList TyTwo) TyW2 w nb_step b) with (nb w b)
  end.

Ltac fold_neg_bits :=
  fold_nb;
  repeat match goal with
  | |- context [nb ?w (TmNorm ?w)] =>
      change (nb w (TmNorm w)) with (neg_bits w)
  end.

Ltac solve_ctx :=
  simpl;
  repeat match goal with
  | H : is_closed _ = true |- _ => rewrite H
  | H : wf_ctx _ = true |- _ => rewrite H
  end;
  try assumption;
  reflexivity.

Ltac solve_ht :=
  repeat (
    first [
      assumption
    | reflexivity
    | apply T_Unit; solve_ctx
    | apply T_Var; [solve_ctx | reflexivity]
    | apply T_Pair
    | eapply T_Inl; [solve_ctx | ]
    | eapply T_Inr; [solve_ctx | ]
    | eapply T_In; [solve_ctx | ]
    | apply T_Add
    | apply T_Mul
    | eapply T_Norm
    | eapply T_Fst
    | eapply T_Snd
    | eapply T_Case
    | eapply T_Iter; [solve_ctx | | | ]
    | eapply (T_Map _ (FList TyTwo) [TyW2] [TyW2]); [solve_ctx | reflexivity | reflexivity | reflexivity | reflexivity | | constructor; [ | constructor]]
    | eapply (T_Map _ TyOne [TyW2] [TyW2]); [solve_ctx | reflexivity | reflexivity | reflexivity | reflexivity | | constructor; [ | constructor]]
    | eapply (T_Map _ (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2]); [solve_ctx | reflexivity | reflexivity | reflexivity | reflexivity | | constructor; [ | constructor]]
    | eapply (T_Map _ (ty_shift TyTwo) [TyW2] [TyW2]); [solve_ctx | reflexivity | reflexivity | reflexivity | reflexivity | | constructor; [ | constructor]]
    | eapply (T_Map _ (TyVar 0) [TyW2] [TyW2]); [solve_ctx | reflexivity | reflexivity | reflexivity | reflexivity | | constructor; [ | constructor]]
    | match goal with
      | |- has_type _ _ (unfold_mu _) => progress (unfold unfold_mu; simpl)
      | |- has_type _ _ (ty_inst _ _) => progress (unfold FList, ty_shift; simpl)
      | |- has_type _ (TmZeroN1) _ => unfold TmZeroN1
      | |- has_type _ (TmSucc _) _ => unfold TmSucc
      | |- has_type _ TmFF _ => unfold TmFF
      | |- has_type _ TmTT _ => unfold TmTT
      | |- has_type _ (TmNil _) _ => unfold TmNil
      | |- has_type _ (TmCons _ _ _) _ => unfold TmCons
      | |- has_type _ (nb _ _) _ => unfold nb
      | |- has_type _ (neg_bits _) _ => unfold neg_bits
      | |- has_type _ nb_step _ => unfold nb_step
      | |- has_type _ (tm_ren _ nb_step) _ => unfold nb_step; simpl
      | |- has_type _ (tm_subst0 _ nb_step) _ => unfold nb_step; simpl
      | |- has_type _ (iter_step_cand _ _ _ _ _) _ => progress (unfold iter_step_cand; try unfold nb_step; simpl)
      end
    ]
  ).

Ltac solve_wf :=
  unfold FmBForallSub, FmBExistsSub, FmPrec, FmNot, FmIff in *;
  repeat (
    first [
      assumption
    | reflexivity
    | apply WF_Bot; solve_ctx
    | apply WF_Top; solve_ctx
    | apply WF_Eq; solve_ht
    | apply WF_Sub; solve_ht
    | apply WF_And
    | apply WF_Or
    | apply WF_Imp
    | apply WF_Forall; [solve_ctx | ]
    | apply WF_Exists; [solve_ctx | ]
    | match goal with
      | |- wf_ctx _ = true => solve_ctx
      | |- is_closed _ = true => solve_ctx
      end
    ]
  ).

Ltac solve_Delta :=
  cbn [map];
  repeat (apply Forall_nil || (apply Forall_cons; [solve_wf | ])).

Ltac solve_d0 :=
  unfold FmPrec in *;
  repeat constructor.

Lemma ipv_sym : forall G Delta sigma s t,
  has_type G s sigma -> has_type G t sigma ->
  muIPV_nd G Delta (FmEq sigma s t) ->
  muIPV_nd G Delta (FmEq sigma t s).
Proof.
  intros. eapply nd_eq_sym; [exact (muPV_axiom_wf Intuitionistic) | eauto | eauto | eauto].
Qed.

Lemma ipv_from_nil : forall G Delta phi,
  Forall (wf_fm G) Delta ->
  muIPV_nd G [] phi ->
  muIPV_nd G Delta phi.
Proof.
  intros. eapply nd_from_nil; [exact (muPV_axiom_wf Intuitionistic) | eauto | eauto].
Qed.

(* Concrete context helper lemmas *)

Lemma sub_n_succ_prv : muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0))).
Proof.
  apply ipv_to_prv.
  assert (Hrefl : muIPV_nd [TyN1] [] (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0))).
  { apply sub_refl_nd; [reflexivity | constructor | solve_ht]. }
  assert (Hsum : muIPV_nd [TyN1] [] (FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (TmInr TyOne TyN1 (TmVar 0)))).
  { eapply nd_iff_r.
    - apply ND_Ax; [constructor | apply Ax_S3_R; [reflexivity | solve_ht | solve_ht]].
    - apply ND_OrI2; [unfold FmGuardEq; simpl; solve_wf | exact Hrefl]. }
  eapply nd_iff_r.
  - apply ND_Ax; [constructor | apply Ax_S4; [reflexivity | solve_ht | unfold unfold_mu; simpl; solve_ht]].
  - apply ND_OrI2; [unfold FmGuardEq; simpl; solve_wf | exact Hsum].
Qed.

Lemma sub_n_succ_nd : forall G Delta n,
  Forall (wf_fm G) Delta -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmSucc n)).
Proof.
  intros G Delta n HDelta Hn.
  eapply (ipv_inst1 G Delta TyN1 n (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0))));
    [exact HDelta | exact Hn | exact sub_n_succ_prv].
Qed.

Lemma sub_trans_nd : forall G Delta sigma rho tau x y z,
  Forall (wf_fm G) Delta ->
  has_type G x sigma -> has_type G y rho -> has_type G z tau ->
  muIPV_nd G Delta (FmSub sigma rho x y) ->
  muIPV_nd G Delta (FmSub rho tau y z) ->
  muIPV_nd G Delta (FmSub sigma tau x z).
Proof.
  intros G Delta sigma rho tau x y z HDelta Hx Hy Hz Hxy Hyz.
  eapply ND_ImpE.
  - apply ND_Ax; [exact HDelta | exact (Ax_S5_Trans Intuitionistic G sigma rho tau x y z Hx Hy Hz)].
  - apply ND_AndI; [exact Hxy | exact Hyz].
Qed.

(* Concrete congruence helpers *)

Lemma eq_cong_Succ_nd : forall G Delta m1 m2,
  Forall (wf_fm G) Delta -> has_type G m1 TyN1 -> has_type G m2 TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 m1 m2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc m1) (TmSucc m2)).
Proof.
  intros G Delta m1 m2 HDelta H1 H2 Heq.
  assert (Hprv : muIPV_prv [TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1)) (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1))))).
  { apply ipv_to_prv. apply ND_ImpI; [solve_wf | ].
    eapply ND_EqE with (sigma := TyN1) (s := TmVar 0) (t := TmVar 1)
      (phi := FmEq TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0))).
    - solve_wf.
    - apply ND_Hyp; [solve_ctx | solve_Delta | simpl; left; reflexivity].
    - simpl. apply ND_EqI; [solve_Delta | solve_ht]. }
  eapply ND_ImpE; [ | exact Heq].
  eapply (ipv_inst2 G Delta TyN1 TyN1 m1 m2 _ HDelta H1 H2 Hprv).
Qed.

Lemma eq_cong_Norm_nd : forall G Delta sigma s t,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta -> has_type G s sigma -> has_type G t sigma ->
  muIPV_nd G Delta (FmEq sigma s t) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm s) (TmNorm t)).
Proof.
  intros G Delta sigma s t Hcl HDelta Hs Ht Heq.
  assert (Hprv : muIPV_prv [sigma; sigma]
    (FmImp (FmEq sigma (TmVar 0) (TmVar 1)) (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))).
  { apply ipv_to_prv. apply ND_ImpI; [solve_wf | ].
    eapply ND_EqE with (sigma := sigma) (s := TmVar 0) (t := TmVar 1)
      (phi := FmEq TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 0))).
    - solve_wf.
    - apply ND_Hyp; [solve_ctx | solve_Delta | simpl; left; reflexivity].
    - simpl. apply ND_EqI; [solve_Delta | solve_ht]. }
  eapply ND_ImpE; [ | exact Heq].
  eapply (ipv_inst2 G Delta sigma sigma s t _ HDelta Hs Ht Hprv).
Qed.

Lemma eq_cong_Inr_nd : forall G Delta sigma tau s t,
  is_closed sigma = true -> is_closed tau = true ->
  Forall (wf_fm G) Delta -> has_type G s tau -> has_type G t tau ->
  muIPV_nd G Delta (FmEq tau s t) ->
  muIPV_nd G Delta (FmEq (TySum sigma tau) (TmInr sigma tau s) (TmInr sigma tau t)).
Proof.
  intros G Delta sigma tau s t Hc1 Hc2 HDelta Hs Ht Heq.
  assert (Hprv : muIPV_prv [tau; tau]
    (FmImp (FmEq tau (TmVar 0) (TmVar 1))
           (FmEq (TySum sigma tau) (TmInr sigma tau (TmVar 0)) (TmInr sigma tau (TmVar 1))))).
  { apply ipv_to_prv. apply ND_ImpI; [solve_wf | ].
    eapply ND_EqE with (sigma := tau) (s := TmVar 0) (t := TmVar 1)
      (phi := FmEq (TySum sigma tau) (TmInr sigma tau (TmVar 1)) (TmInr sigma tau (TmVar 0))).
    - solve_wf.
    - apply ND_Hyp; [solve_ctx | solve_Delta | simpl; left; reflexivity].
    - simpl. apply ND_EqI; [solve_Delta | solve_ht]. }
  eapply ND_ImpE; [ | exact Heq].
  eapply (ipv_inst2 G Delta tau tau s t _ HDelta Hs Ht Hprv).
Qed.

Lemma eq_cong_Pair_nd : forall G Delta sigma tau a1 a2 b1 b2,
  is_closed sigma = true -> is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G a1 sigma -> has_type G a2 sigma ->
  has_type G b1 tau -> has_type G b2 tau ->
  muIPV_nd G Delta (FmEq sigma a1 a2) ->
  muIPV_nd G Delta (FmEq tau b1 b2) ->
  muIPV_nd G Delta (FmEq (TyProd sigma tau) (TmPair a1 b1) (TmPair a2 b2)).
Proof.
  intros G Delta sigma tau a1 a2 b1 b2 Hc1 Hc2 HDelta Ha1 Ha2 Hb1 Hb2 Heqa Heqb.
  assert (Hp1 : muIPV_prv [sigma; sigma; tau]
    (FmImp (FmEq sigma (TmVar 0) (TmVar 1))
           (FmEq (TyProd sigma tau) (TmPair (TmVar 0) (TmVar 2)) (TmPair (TmVar 1) (TmVar 2))))).
  { apply ipv_to_prv. apply ND_ImpI; [solve_wf | ].
    eapply ND_EqE with (sigma := sigma) (s := TmVar 0) (t := TmVar 1)
      (phi := FmEq (TyProd sigma tau) (TmPair (TmVar 1) (TmVar 3)) (TmPair (TmVar 0) (TmVar 3))).
    - solve_wf.
    - apply ND_Hyp; [solve_ctx | solve_Delta | simpl; left; reflexivity].
    - simpl. apply ND_EqI; [solve_Delta | solve_ht]. }
  assert (Hp2 : muIPV_prv [sigma; tau; tau]
    (FmImp (FmEq tau (TmVar 1) (TmVar 2))
           (FmEq (TyProd sigma tau) (TmPair (TmVar 0) (TmVar 1)) (TmPair (TmVar 0) (TmVar 2))))).
  { apply ipv_to_prv. apply ND_ImpI; [solve_wf | ].
    eapply ND_EqE with (sigma := tau) (s := TmVar 1) (t := TmVar 2)
      (phi := FmEq (TyProd sigma tau) (TmPair (TmVar 1) (TmVar 2)) (TmPair (TmVar 1) (TmVar 0))).
    - solve_wf.
    - apply ND_Hyp; [solve_ctx | solve_Delta | simpl; left; reflexivity].
    - simpl. apply ND_EqI; [solve_Delta | solve_ht]. }
  eapply ipv_eq_trans.
  - eapply ND_ImpE; [eapply (ipv_inst3 G Delta sigma sigma tau a1 a2 b1 _ HDelta Ha1 Ha2 Hb1 Hp1) | exact Heqa].
  - eapply ND_ImpE; [eapply (ipv_inst3 G Delta sigma tau tau a2 b1 b2 _ HDelta Ha2 Hb1 Hb2 Hp2) | exact Heqb].
Qed.

Lemma eq_cong_Cons_r_nd : forall G Delta h t1 t2,
  Forall (wf_fm G) Delta ->
  has_type G h TyTwo -> has_type G t1 TyW2 -> has_type G t2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 t1 t2) ->
  muIPV_nd G Delta (FmEq TyW2 (TmCons TyTwo h t1) (TmCons TyTwo h t2)).
Proof.
  intros G Delta h t1 t2 HDelta Hh Ht1 Ht2 Heqt.
  assert (Hprv : muIPV_prv [TyTwo; TyW2; TyW2]
    (FmImp (FmEq TyW2 (TmVar 1) (TmVar 2))
           (FmEq TyW2 (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 2))))).
  { apply ipv_to_prv. apply ND_ImpI; [solve_wf | ].
    eapply ND_EqE with (sigma := TyW2) (s := TmVar 1) (t := TmVar 2)
      (phi := FmEq TyW2 (TmCons TyTwo (TmVar 1) (TmVar 2)) (TmCons TyTwo (TmVar 1) (TmVar 0))).
    - solve_wf.
    - apply ND_Hyp; [solve_ctx | solve_Delta | simpl; left; reflexivity].
    - simpl. apply ND_EqI; [solve_Delta | solve_ht]. }
  eapply ND_ImpE; [ | exact Heqt].
  eapply (ipv_inst3 G Delta TyTwo TyW2 TyW2 h t1 t2 _ HDelta Hh Ht1 Ht2 Hprv).
Qed.

Lemma eq_cong_Cons_l_nd : forall G Delta h1 h2 t,
  Forall (wf_fm G) Delta ->
  has_type G h1 TyTwo -> has_type G h2 TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo h1 h2) ->
  muIPV_nd G Delta (FmEq TyW2 (TmCons TyTwo h1 t) (TmCons TyTwo h2 t)).
Proof.
  intros G Delta h1 h2 t HDelta Hh1 Hh2 Ht Heqh.
  assert (Hprv : muIPV_prv [TyTwo; TyTwo; TyW2]
    (FmImp (FmEq TyTwo (TmVar 0) (TmVar 1))
           (FmEq TyW2 (TmCons TyTwo (TmVar 0) (TmVar 2)) (TmCons TyTwo (TmVar 1) (TmVar 2))))).
  { apply ipv_to_prv. apply ND_ImpI; [solve_wf | ].
    eapply ND_EqE with (sigma := TyTwo) (s := TmVar 0) (t := TmVar 1)
      (phi := FmEq TyW2 (TmCons TyTwo (TmVar 1) (TmVar 3)) (TmCons TyTwo (TmVar 0) (TmVar 3))).
    - solve_wf.
    - apply ND_Hyp; [solve_ctx | solve_Delta | simpl; left; reflexivity].
    - simpl. apply ND_EqI; [solve_Delta | solve_ht]. }
  eapply ND_ImpE; [ | exact Heqh].
  eapply (ipv_inst3 G Delta TyTwo TyTwo TyW2 h1 h2 t _ HDelta Hh1 Hh2 Ht Hprv).
Qed.

Lemma eq_cong_neg_bits_nd : forall G Delta w1 w2,
  Forall (wf_fm G) Delta ->
  has_type G w1 TyW2 -> has_type G w2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyW2 (neg_bits w1) (neg_bits w2)).
Proof.
  intros G Delta w1 w2 HDelta Hw1 Hw2 Heq.
  assert (Hprv : muIPV_prv [TyW2; TyW2]
    (FmImp (FmEq TyW2 (TmVar 0) (TmVar 1))
           (FmEq TyW2 (neg_bits (TmVar 0)) (neg_bits (TmVar 1))))).
  { apply ipv_to_prv. apply ND_ImpI; [solve_wf | ].
    eapply ND_EqE with (sigma := TyW2) (s := TmVar 0) (t := TmVar 1)
      (phi := FmEq TyW2 (neg_bits (TmVar 1)) (neg_bits (TmVar 0))).
    - solve_wf.
    - apply ND_Hyp; [solve_ctx | solve_Delta | simpl; left; reflexivity].
    - simpl. fold_neg_bits. apply ND_EqI; [solve_Delta | solve_ht]. }
  eapply ND_ImpE; [ | exact Heq].
  eapply (ipv_inst2 G Delta TyW2 TyW2 w1 w2 _ HDelta Hw1 Hw2 Hprv).
Qed.

Lemma sub_subst_l_nd : forall G Delta sigma tau s1 s2 u,
  is_closed sigma = true -> is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G s1 sigma -> has_type G s2 sigma -> has_type G u tau ->
  muIPV_nd G Delta (FmEq sigma s1 s2) ->
  muIPV_nd G Delta (FmSub sigma tau s1 u) ->
  muIPV_nd G Delta (FmSub sigma tau s2 u).
Proof.
  intros G Delta sigma tau s1 s2 u Hc1 Hc2 HDelta Hs1 Hs2 Hu Heq Hsub.
  assert (Hprv : muIPV_prv [sigma; sigma; tau]
    (FmImp (FmEq sigma (TmVar 0) (TmVar 1))
           (FmImp (FmSub sigma tau (TmVar 0) (TmVar 2))
                  (FmSub sigma tau (TmVar 1) (TmVar 2))))).
  { apply ipv_to_prv. apply ND_ImpI; [solve_wf | ]. apply ND_ImpI; [solve_wf | ].
    eapply ND_EqE with (sigma := sigma) (s := TmVar 0) (t := TmVar 1)
      (phi := FmSub sigma tau (TmVar 0) (TmVar 3)).
    - solve_wf.
    - apply ND_Hyp; [solve_ctx | solve_Delta | simpl; right; left; reflexivity].
    - simpl. apply ND_Hyp; [solve_ctx | solve_Delta | simpl; left; reflexivity]. }
  eapply ND_ImpE; [eapply ND_ImpE; [eapply (ipv_inst3 G Delta sigma sigma tau s1 s2 u _ HDelta Hs1 Hs2 Hu Hprv) | exact Heq] | exact Hsub].
Qed.

Lemma sub_subst_r_nd : forall G Delta sigma tau s u1 u2,
  is_closed sigma = true -> is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G s sigma -> has_type G u1 tau -> has_type G u2 tau ->
  muIPV_nd G Delta (FmEq tau u1 u2) ->
  muIPV_nd G Delta (FmSub sigma tau s u1) ->
  muIPV_nd G Delta (FmSub sigma tau s u2).
Proof.
  intros G Delta sigma tau s u1 u2 Hc1 Hc2 HDelta Hs Hu1 Hu2 Heq Hsub.
  assert (Hprv : muIPV_prv [sigma; tau; tau]
    (FmImp (FmEq tau (TmVar 1) (TmVar 2))
           (FmImp (FmSub sigma tau (TmVar 0) (TmVar 1))
                  (FmSub sigma tau (TmVar 0) (TmVar 2))))).
  { apply ipv_to_prv. apply ND_ImpI; [solve_wf | ]. apply ND_ImpI; [solve_wf | ].
    eapply ND_EqE with (sigma := tau) (s := TmVar 1) (t := TmVar 2)
      (phi := FmSub sigma tau (TmVar 1) (TmVar 0)).
    - solve_wf.
    - apply ND_Hyp; [solve_ctx | solve_Delta | simpl; right; left; reflexivity].
    - simpl. apply ND_Hyp; [solve_ctx | solve_Delta | simpl; left; reflexivity]. }
  eapply ND_ImpE; [eapply ND_ImpE; [eapply (ipv_inst3 G Delta sigma tau tau s u1 u2 _ HDelta Hs Hu1 Hu2 Hprv) | exact Heq] | exact Hsub].
Qed.

(* n <= TmNorm n *)

Lemma n_le_norm_n_prv : muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))).
Proof.
  apply n1_ind_apply.
  - solve_wf.
  - solve_d0.
  - simpl.
    set (z := TmZeroN1).
    assert (Hz : has_type [] z TyN1) by (unfold z; solve_ht).
    assert (H1 : muIPV_nd [] [] (FmSub TyN1 TyN1 z (TmSucc z))) by (apply sub_n_succ_nd; [constructor | exact Hz]).
    assert (H2 : muIPV_nd [] [] (FmSub TyN1 TyN1 (TmSucc z) (TmSucc (TmSucc z)))) by (apply sub_n_succ_nd; [constructor | unfold z; solve_ht]).
    assert (H3 : muIPV_nd [] [] (FmSub TyN1 TyN1 (TmSucc (TmSucc z)) (TmSucc (TmSucc (TmSucc z))))) by (apply sub_n_succ_nd; [constructor | unfold z; solve_ht]).
    assert (H03 : muIPV_nd [] [] (FmSub TyN1 TyN1 z (TmSucc (TmSucc (TmSucc z))))).
    { eapply sub_trans_nd; [constructor | exact Hz | unfold z; solve_ht | unfold z; solve_ht | | exact H3].
      eapply sub_trans_nd; [constructor | exact Hz | unfold z; solve_ht | unfold z; solve_ht | exact H1 | exact H2]. }
    assert (Heq1 : muIPV_nd [] [] (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1))).
    { apply ND_Ax; [constructor | apply Ax_N2_Unit; reflexivity]. }
    assert (Heq2 : muIPV_nd [] [] (FmEq TyN1 (TmNorm (TmInl TyOne TyN1 TmUnit)) (TmSucc (TmNorm TmUnit)))).
    { apply ND_Ax; [constructor | apply Ax_N2_Inl; [reflexivity | solve_ht]]. }
    assert (Heq3 : muIPV_nd [] [] (FmEq TyN1 (TmNorm z) (TmSucc (TmNorm (TmInl TyOne TyN1 TmUnit))))).
    { apply ND_Ax; [constructor | unfold z, TmZeroN1; apply Ax_N2_In; [reflexivity | solve_ht]]. }
    assert (Hnorm_eq : muIPV_nd [] [] (FmEq TyN1 (TmSucc (TmSucc (TmSucc z))) (TmNorm z))).
    { apply ipv_sym; [unfold z; solve_ht | unfold z; solve_ht | ].
      eapply ipv_eq_trans; [exact Heq3 | ].
      apply eq_cong_Succ_nd; [constructor | solve_ht | unfold z; solve_ht | ].
      eapply ipv_eq_trans; [exact Heq2 | ].
      apply eq_cong_Succ_nd; [constructor | solve_ht | unfold z; solve_ht | exact Heq1]. }
    eapply sub_subst_r_nd; [reflexivity | reflexivity | constructor | exact Hz | unfold z; solve_ht | unfold z; solve_ht | exact Hnorm_eq | exact H03].
  - simpl.
    set (n := TmVar 0).
    assert (Hn : has_type [TyN1] n TyN1) by (unfold n; solve_ht).
    assert (HwfD : Forall (wf_fm [TyN1]) [FmSub TyN1 TyN1 n (TmNorm n)]) by (constructor; [solve_wf | constructor]).
    assert (HIH : muIPV_nd [TyN1] [FmSub TyN1 TyN1 n (TmNorm n)] (FmSub TyN1 TyN1 n (TmNorm n))).
    { apply ND_Hyp; [reflexivity | exact HwfD | simpl; left; reflexivity]. }
    assert (Hmono : muIPV_nd [TyN1] [FmSub TyN1 TyN1 n (TmNorm n)] (FmSub TyN1 TyN1 (TmSucc n) (TmSucc (TmNorm n)))).
    { eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HwfD | exact Hn | solve_ht] | exact HIH]. }
    assert (Hstep : muIPV_nd [TyN1] [FmSub TyN1 TyN1 n (TmNorm n)] (FmSub TyN1 TyN1 (TmSucc (TmNorm n)) (TmSucc (TmSucc (TmNorm n))))).
    { apply sub_n_succ_nd; [exact HwfD | solve_ht]. }
    assert (Htr : muIPV_nd [TyN1] [FmSub TyN1 TyN1 n (TmNorm n)] (FmSub TyN1 TyN1 (TmSucc n) (TmSucc (TmSucc (TmNorm n))))).
    { eapply sub_trans_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | exact Hmono | exact Hstep]. }
    assert (Heq : muIPV_nd [TyN1] [FmSub TyN1 TyN1 n (TmNorm n)] (FmEq TyN1 (TmSucc (TmSucc (TmNorm n))) (TmNorm (TmSucc n)))).
    { apply ipv_sym; [solve_ht | solve_ht | apply norm_Succ_eq_nd; [exact HwfD | exact Hn]]. }
    eapply sub_subst_r_nd; [reflexivity | reflexivity | exact HwfD | solve_ht | solve_ht | solve_ht | exact Heq | exact Htr].
Qed.

Lemma n_le_norm_n_nd : forall G Delta n,
  Forall (wf_fm G) Delta -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmNorm n)).
Proof.
  intros G Delta n HDelta Hn.
  eapply (ipv_inst1 G Delta TyN1 n (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))));
    [exact HDelta | exact Hn | exact n_le_norm_n_prv].
Qed.

(* Boolean TyTwo lemmas *)

Lemma two_exhaust_prv :
  muIPV_prv [TyTwo] (FmOr (FmEq TyTwo (TmVar 0) TmFF) (FmEq TyTwo (TmVar 0) TmTT)).
Proof.
  apply ipv_to_prv.
  eapply ND_OrE.
  - apply ND_Ax; [constructor | apply Ax_D3_Exhaust with (sigma := TyOne) (tau := TyOne) (z := TmVar 0); solve_ht].
  - unfold FmBExistsSub.
    eapply ND_ExistsE.
    + solve_wf.
    + apply ND_Hyp; [reflexivity | solve_Delta | simpl; left; reflexivity].
    + simpl.
      assert (Heq1 : muIPV_nd [TyOne; TyTwo] _ (FmEq TyTwo (TmVar 1) (TmInl TyOne TyOne (TmVar 0)))).
      { eapply ND_AndE2. apply ND_Hyp; [reflexivity | solve_Delta | simpl; left; reflexivity]. }
      assert (HeqU : muIPV_nd [TyOne; TyTwo] _ (FmEq TyOne (TmVar 0) TmUnit)).
      { apply ND_Ax; [solve_Delta | apply Ax_D1_One; solve_ht]. }
      assert (HeqFF : muIPV_nd [TyOne; TyTwo] _ (FmEq TyTwo (TmVar 1) TmFF)).
      { unfold TmFF. eapply ND_EqE with (sigma := TyOne) (s := TmVar 0) (t := TmUnit)
          (phi := FmEq TyTwo (TmVar 2) (TmInl TyOne TyOne (TmVar 0))).
        - solve_wf.
        - exact HeqU.
        - simpl. exact Heq1. }
      apply ND_OrI1; [solve_wf | exact HeqFF].
  - unfold FmBExistsSub.
    eapply ND_ExistsE.
    + solve_wf.
    + apply ND_Hyp; [reflexivity | solve_Delta | simpl; left; reflexivity].
    + simpl.
      assert (Heq1 : muIPV_nd [TyOne; TyTwo] _ (FmEq TyTwo (TmVar 1) (TmInr TyOne TyOne (TmVar 0)))).
      { eapply ND_AndE2. apply ND_Hyp; [reflexivity | solve_Delta | simpl; left; reflexivity]. }
      assert (HeqU : muIPV_nd [TyOne; TyTwo] _ (FmEq TyOne (TmVar 0) TmUnit)).
      { apply ND_Ax; [solve_Delta | apply Ax_D1_One; solve_ht]. }
      assert (HeqTT : muIPV_nd [TyOne; TyTwo] _ (FmEq TyTwo (TmVar 1) TmTT)).
      { unfold TmTT. eapply ND_EqE with (sigma := TyOne) (s := TmVar 0) (t := TmUnit)
          (phi := FmEq TyTwo (TmVar 2) (TmInr TyOne TyOne (TmVar 0))).
        - solve_wf.
        - exact HeqU.
        - simpl. exact Heq1. }
      apply ND_OrI2; [solve_wf | exact HeqTT].
Qed.

Lemma not_not_two_prv :
  muIPV_prv [TyTwo] (FmEq TyTwo (TmCase (TmCase (TmVar 0) TmTT TmFF) TmTT TmFF) (TmVar 0)).
Proof.
  apply ipv_to_prv.
  eapply ND_OrE.
  - apply prv_to_ipv; [constructor | exact two_exhaust_prv].
  - assert (HwfD : Forall (wf_fm [TyTwo]) [FmEq TyTwo (TmVar 0) TmFF]) by (solve_Delta).
    assert (Hb : muIPV_nd [TyTwo] [FmEq TyTwo (TmVar 0) TmFF] (FmEq TyTwo (TmVar 0) TmFF)).
    { apply ND_Hyp; [reflexivity | exact HwfD | simpl; left; reflexivity]. }
    assert (H1 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase (TmVar 0) TmTT TmFF) (TmCase TmFF TmTT TmFF))).
    { eapply ND_EqE with (sigma := TyTwo) (s := TmVar 0) (t := TmFF)
        (phi := FmEq TyTwo (TmCase (TmVar 1) TmTT TmFF) (TmCase (TmVar 0) TmTT TmFF)).
      - solve_wf.
      - exact Hb.
      - simpl. apply ND_EqI; [exact HwfD | solve_ht]. }
    assert (H2 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase TmFF TmTT TmFF) TmTT)).
    { apply ND_Ax; [exact HwfD | unfold TmFF; apply (Ax_D3_BetaL Intuitionistic [TyTwo] TyOne TyOne TyTwo TmUnit TmTT TmFF); [reflexivity | solve_ht | solve_ht | solve_ht]]. }
    assert (H3 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase (TmVar 0) TmTT TmFF) TmTT)) by (eapply ipv_eq_trans; [exact H1 | exact H2]).
    assert (H4 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase (TmCase (TmVar 0) TmTT TmFF) TmTT TmFF) (TmCase TmTT TmTT TmFF))).
    { eapply ND_EqE with (sigma := TyTwo) (s := TmCase (TmVar 0) TmTT TmFF) (t := TmTT)
        (phi := FmEq TyTwo (TmCase (TmCase (TmVar 1) TmTT TmFF) TmTT TmFF) (TmCase (TmVar 0) TmTT TmFF)).
      - solve_wf.
      - exact H3.
      - simpl. apply ND_EqI; [exact HwfD | solve_ht]. }
    assert (H5 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase TmTT TmTT TmFF) TmFF)).
    { apply ND_Ax; [exact HwfD | unfold TmTT; apply (Ax_D3_BetaR Intuitionistic [TyTwo] TyOne TyOne TyTwo TmUnit TmTT TmFF); [reflexivity | solve_ht | solve_ht | solve_ht]]. }
    eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact H4 | exact H5] | ].
    apply ipv_sym; [solve_ht | solve_ht | exact Hb].
  - assert (HwfD : Forall (wf_fm [TyTwo]) [FmEq TyTwo (TmVar 0) TmTT]) by (solve_Delta).
    assert (Hb : muIPV_nd [TyTwo] [FmEq TyTwo (TmVar 0) TmTT] (FmEq TyTwo (TmVar 0) TmTT)).
    { apply ND_Hyp; [reflexivity | exact HwfD | simpl; left; reflexivity]. }
    assert (H1 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase (TmVar 0) TmTT TmFF) (TmCase TmTT TmTT TmFF))).
    { eapply ND_EqE with (sigma := TyTwo) (s := TmVar 0) (t := TmTT)
        (phi := FmEq TyTwo (TmCase (TmVar 1) TmTT TmFF) (TmCase (TmVar 0) TmTT TmFF)).
      - solve_wf.
      - exact Hb.
      - simpl. apply ND_EqI; [exact HwfD | solve_ht]. }
    assert (H2 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase TmTT TmTT TmFF) TmFF)).
    { apply ND_Ax; [exact HwfD | unfold TmTT; apply (Ax_D3_BetaR Intuitionistic [TyTwo] TyOne TyOne TyTwo TmUnit TmTT TmFF); [reflexivity | solve_ht | solve_ht | solve_ht]]. }
    assert (H3 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase (TmVar 0) TmTT TmFF) TmFF)) by (eapply ipv_eq_trans; [exact H1 | exact H2]).
    assert (H4 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase (TmCase (TmVar 0) TmTT TmFF) TmTT TmFF) (TmCase TmFF TmTT TmFF))).
    { eapply ND_EqE with (sigma := TyTwo) (s := TmCase (TmVar 0) TmTT TmFF) (t := TmFF)
        (phi := FmEq TyTwo (TmCase (TmCase (TmVar 1) TmTT TmFF) TmTT TmFF) (TmCase (TmVar 0) TmTT TmFF)).
      - solve_wf.
      - exact H3.
      - simpl. apply ND_EqI; [exact HwfD | solve_ht]. }
    assert (H5 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase TmFF TmTT TmFF) TmTT)).
    { apply ND_Ax; [exact HwfD | unfold TmFF; apply (Ax_D3_BetaL Intuitionistic [TyTwo] TyOne TyOne TyTwo TmUnit TmTT TmFF); [reflexivity | solve_ht | solve_ht | solve_ht]]. }
    eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact H4 | exact H5] | ].
    apply ipv_sym; [solve_ht | solve_ht | exact Hb].
Qed.

Lemma not_not_two_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (TmCase (TmCase b TmTT TmFF) TmTT TmFF) b).
Proof.
  intros G Delta b HDelta Hb.
  eapply (ipv_inst1 G Delta TyTwo b _ HDelta Hb not_not_two_prv).
Qed.

Lemma norm_not_two_prv :
  muIPV_prv [TyTwo] (FmEq TyN1 (TmNorm (TmCase (TmVar 0) TmTT TmFF)) (TmNorm (TmVar 0))).
Proof.
  apply ipv_to_prv.
  assert (Hff_tt : muIPV_nd [TyTwo] [] (FmEq TyN1 (TmNorm TmFF) (TmNorm TmTT))).
  { assert (H1 : muIPV_nd [TyTwo] [] (FmEq TyN1 (TmNorm TmFF) (TmSucc (TmNorm TmUnit)))).
    { apply ND_Ax; [constructor | unfold TmFF; apply Ax_N2_Inl; [reflexivity | solve_ht]]. }
    assert (H2 : muIPV_nd [TyTwo] [] (FmEq TyN1 (TmNorm TmTT) (TmSucc (TmNorm TmUnit)))).
    { apply ND_Ax; [constructor | unfold TmTT; apply Ax_N2_Inr; [reflexivity | solve_ht]]. }
    eapply ipv_eq_trans; [exact H1 | apply ipv_sym; [solve_ht | solve_ht | exact H2]]. }
  eapply ND_OrE.
  - apply prv_to_ipv; [constructor | exact two_exhaust_prv].
  - assert (HwfD : Forall (wf_fm [TyTwo]) [FmEq TyTwo (TmVar 0) TmFF]) by (solve_Delta).
    assert (Hb : muIPV_nd [TyTwo] [FmEq TyTwo (TmVar 0) TmFF] (FmEq TyTwo (TmVar 0) TmFF)).
    { apply ND_Hyp; [reflexivity | exact HwfD | simpl; left; reflexivity]. }
    assert (H1 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase (TmVar 0) TmTT TmFF) (TmCase TmFF TmTT TmFF))).
    { eapply ND_EqE with (sigma := TyTwo) (s := TmVar 0) (t := TmFF)
        (phi := FmEq TyTwo (TmCase (TmVar 1) TmTT TmFF) (TmCase (TmVar 0) TmTT TmFF)).
      - solve_wf.
      - exact Hb.
      - simpl. apply ND_EqI; [exact HwfD | solve_ht]. }
    assert (H2 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase TmFF TmTT TmFF) TmTT)).
    { apply ND_Ax; [exact HwfD | unfold TmFF; apply (Ax_D3_BetaL Intuitionistic [TyTwo] TyOne TyOne TyTwo TmUnit TmTT TmFF); [reflexivity | solve_ht | solve_ht | solve_ht]]. }
    assert (H3 : muIPV_nd [TyTwo] _ (FmEq TyN1 (TmNorm (TmCase (TmVar 0) TmTT TmFF)) (TmNorm TmTT))).
    { apply eq_cong_Norm_nd; [reflexivity | exact HwfD | solve_ht | solve_ht | eapply ipv_eq_trans; [exact H1 | exact H2]]. }
    assert (H4 : muIPV_nd [TyTwo] _ (FmEq TyN1 (TmNorm TmFF) (TmNorm (TmVar 0)))).
    { apply eq_cong_Norm_nd; [reflexivity | exact HwfD | solve_ht | solve_ht | apply ipv_sym; [solve_ht | solve_ht | exact Hb]]. }
    eapply ipv_eq_trans; [exact H3 | ].
    eapply ipv_eq_trans; [apply ipv_sym; [solve_ht | solve_ht | apply ipv_from_nil; [exact HwfD | exact Hff_tt]] | exact H4].
  - assert (HwfD : Forall (wf_fm [TyTwo]) [FmEq TyTwo (TmVar 0) TmTT]) by (solve_Delta).
    assert (Hb : muIPV_nd [TyTwo] [FmEq TyTwo (TmVar 0) TmTT] (FmEq TyTwo (TmVar 0) TmTT)).
    { apply ND_Hyp; [reflexivity | exact HwfD | simpl; left; reflexivity]. }
    assert (H1 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase (TmVar 0) TmTT TmFF) (TmCase TmTT TmTT TmFF))).
    { eapply ND_EqE with (sigma := TyTwo) (s := TmVar 0) (t := TmTT)
        (phi := FmEq TyTwo (TmCase (TmVar 1) TmTT TmFF) (TmCase (TmVar 0) TmTT TmFF)).
      - solve_wf.
      - exact Hb.
      - simpl. apply ND_EqI; [exact HwfD | solve_ht]. }
    assert (H2 : muIPV_nd [TyTwo] _ (FmEq TyTwo (TmCase TmTT TmTT TmFF) TmFF)).
    { apply ND_Ax; [exact HwfD | unfold TmTT; apply (Ax_D3_BetaR Intuitionistic [TyTwo] TyOne TyOne TyTwo TmUnit TmTT TmFF); [reflexivity | solve_ht | solve_ht | solve_ht]]. }
    assert (H3 : muIPV_nd [TyTwo] _ (FmEq TyN1 (TmNorm (TmCase (TmVar 0) TmTT TmFF)) (TmNorm TmFF))).
    { apply eq_cong_Norm_nd; [reflexivity | exact HwfD | solve_ht | solve_ht | eapply ipv_eq_trans; [exact H1 | exact H2]]. }
    assert (H4 : muIPV_nd [TyTwo] _ (FmEq TyN1 (TmNorm TmTT) (TmNorm (TmVar 0)))).
    { apply eq_cong_Norm_nd; [reflexivity | exact HwfD | solve_ht | solve_ht | apply ipv_sym; [solve_ht | solve_ht | exact Hb]]. }
    eapply ipv_eq_trans; [exact H3 | ].
    eapply ipv_eq_trans; [apply ipv_from_nil; [exact HwfD | exact Hff_tt] | exact H4].
Qed.

Lemma norm_not_two_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCase b TmTT TmFF)) (TmNorm b)).
Proof.
  intros G Delta b HDelta Hb.
  eapply (ipv_inst1 G Delta TyTwo b _ HDelta Hb norm_not_two_prv).
Qed.

(* List norm inequalities *)

Lemma sub_cons_tail_prv :
  muIPV_prv [TyTwo; TyW2] (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  set (h := TmVar 0). set (t := TmVar 1).
  assert (Hh_ty : has_type [TyTwo; TyW2] h TyTwo) by (unfold h; solve_ht).
  assert (Ht_ty : has_type [TyTwo; TyW2] t TyW2) by (unfold t; solve_ht).
  assert (Hrefl : muIPV_nd [TyTwo; TyW2] [] (FmSub TyW2 TyW2 t t)) by (apply sub_refl_nd; [reflexivity | constructor | solve_ht]).
  assert (Hpair : muIPV_nd [TyTwo; TyW2] [] (FmSub TyW2 (TyProd TyTwo TyW2) t (TmPair h t))).
  { eapply nd_iff_r.
    - apply ND_Ax; [constructor | apply Ax_S2; solve_ht].
    - apply ND_OrI2; [unfold FmGuardEq; simpl; solve_wf | exact Hrefl]. }
  assert (Hsum : muIPV_nd [TyTwo; TyW2] [] (FmSub TyW2 (TySum TyOne (TyProd TyTwo TyW2)) t (TmInr TyOne (TyProd TyTwo TyW2) (TmPair h t)))).
  { eapply nd_iff_r.
    - apply ND_Ax; [constructor | apply Ax_S3_R; [reflexivity | solve_ht | solve_ht]].
    - apply ND_OrI2; [unfold FmGuardEq; simpl; solve_wf | exact Hpair]. }
  assert (Hcons : muIPV_nd [TyTwo; TyW2] [] (FmSub TyW2 TyW2 t (TmCons TyTwo h t))).
  { eapply nd_iff_r.
    - apply ND_Ax; [constructor | unfold TmCons; apply Ax_S4; [reflexivity | solve_ht | unfold unfold_mu; simpl; solve_ht]].
    - apply ND_OrI2; [unfold FmGuardEq; simpl; solve_wf | exact Hsum]. }
  eapply ND_ImpE; [apply ND_Ax; [constructor | apply Ax_S5_NormMono; solve_ht] | exact Hcons].
Qed.

Lemma sub_cons_tail_nd : forall G Delta h t,
  Forall (wf_fm G) Delta -> has_type G h TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo h t))).
Proof.
  intros G Delta h t HDelta Hh Ht.
  eapply (ipv_inst2 G Delta TyTwo TyW2 h t _ HDelta Hh Ht sub_cons_tail_prv).
Qed.

Lemma cons_norm_mono_prv :
  muIPV_prv [TyTwo; TyW2; TyW2]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 2)))
           (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmCase (TmVar 0) TmTT TmFF) (TmVar 1)))
                            (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 2))))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [solve_wf | ].
  set (h := TmVar 0). set (s' := TmVar 1). set (t := TmVar 2).
  assert (Hh_ty : has_type [TyTwo; TyW2; TyW2] h TyTwo) by (unfold h; solve_ht).
  assert (Hs'_ty : has_type [TyTwo; TyW2; TyW2] s' TyW2) by (unfold s'; solve_ht).
  assert (Ht_ty : has_type [TyTwo; TyW2; TyW2] t TyW2) by (unfold t; solve_ht).
  assert (HwfD : Forall (wf_fm [TyTwo; TyW2; TyW2]) [FmSub TyN1 TyN1 (TmNorm s') (TmNorm t)]) by (solve_Delta).
  assert (Hle : muIPV_nd [TyTwo; TyW2; TyW2] _ (FmSub TyN1 TyN1 (TmNorm s') (TmNorm t))).
  { apply ND_Hyp; [reflexivity | exact HwfD | simpl; left; reflexivity]. }
  assert (Hadd : muIPV_nd [TyTwo; TyW2; TyW2] _ (FmSub TyN1 TyN1 (TmAdd (TmNorm h) (TmNorm s')) (TmAdd (TmNorm h) (TmNorm t)))).
  { eapply ND_ImpE; [eapply (ipv_inst3 [TyTwo; TyW2; TyW2] _ TyN1 TyN1 TyN1 (TmNorm h) (TmNorm s') (TmNorm t) _ HwfD ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) add_le_mono_l_prv) | exact Hle]. }
  assert (Hadd' : muIPV_nd [TyTwo; TyW2; TyW2] _ (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmCase h TmTT TmFF)) (TmNorm s')) (TmAdd (TmNorm h) (TmNorm t)))).
  { assert (Hnh : muIPV_nd [TyTwo; TyW2; TyW2] _ (FmEq TyN1 (TmNorm (TmCase h TmTT TmFF)) (TmNorm h))) by (apply norm_not_two_nd; [exact HwfD | solve_ht]).
    assert (Hadd_eq : muIPV_nd [TyTwo; TyW2; TyW2] _ (FmEq TyN1 (TmAdd (TmNorm h) (TmNorm s')) (TmAdd (TmNorm (TmCase h TmTT TmFF)) (TmNorm s')))).
    { assert (Hh_sh : has_type [TyN1; TyTwo; TyW2; TyW2] (tm_shift h) TyTwo) by (unfold h; simpl; solve_ht).
      assert (Hs'_sh : has_type [TyN1; TyTwo; TyW2; TyW2] (tm_shift s') TyW2) by (unfold s'; simpl; solve_ht).
      eapply ND_EqE with (sigma := TyN1) (s := TmNorm h) (t := TmNorm (TmCase h TmTT TmFF))
        (phi := FmEq TyN1 (TmAdd (TmNorm (tm_shift h)) (TmNorm (tm_shift s'))) (TmAdd (TmVar 0) (TmNorm (tm_shift s')))).
      - solve_wf.
      - apply ipv_sym; [solve_ht | solve_ht | exact Hnh].
      - unfold h, s'; simpl. apply ND_EqI; [exact HwfD | solve_ht]. }
    eapply sub_subst_l_nd; [reflexivity | reflexivity | exact HwfD | solve_ht | solve_ht | solve_ht | exact Hadd_eq | exact Hadd]. }
  assert (H3s : muIPV_nd [TyTwo; TyW2; TyW2] _
    (FmSub TyN1 TyN1
      (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmCase h TmTT TmFF)) (TmNorm s')))))
      (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm h) (TmNorm t))))))).
  { eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HwfD | solve_ht | solve_ht] | ].
    eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HwfD | solve_ht | solve_ht] | ].
    eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HwfD | solve_ht | solve_ht] | exact Hadd']. }
  assert (HL : muIPV_nd [TyTwo; TyW2; TyW2] _
    (FmEq TyN1 (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmCase h TmTT TmFF)) (TmNorm s')))))
               (TmNorm (TmCons TyTwo (TmCase h TmTT TmFF) s')))).
  { apply ipv_sym; [solve_ht | solve_ht | apply norm_Cons_eq_nd; [exact HwfD | solve_ht | solve_ht]]. }
  assert (HR : muIPV_nd [TyTwo; TyW2; TyW2] _
    (FmEq TyN1 (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm h) (TmNorm t)))))
               (TmNorm (TmCons TyTwo h t)))).
  { apply ipv_sym; [solve_ht | solve_ht | apply norm_Cons_eq_nd; [exact HwfD | solve_ht | solve_ht]]. }
  eapply sub_subst_r_nd; [reflexivity | reflexivity | exact HwfD | solve_ht | solve_ht | solve_ht | exact HR | ].
  eapply sub_subst_l_nd; [reflexivity | reflexivity | exact HwfD | solve_ht | solve_ht | solve_ht | exact HL | exact H3s].
Qed.

Lemma cons_norm_mono_nd : forall G Delta h s' t,
  Forall (wf_fm G) Delta ->
  has_type G h TyTwo -> has_type G s' TyW2 -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm s') (TmNorm t)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmCase h TmTT TmFF) s')) (TmNorm (TmCons TyTwo h t))).
Proof.
  intros G Delta h s' t HDelta Hh Hs' Ht Hle.
  eapply ND_ImpE; [eapply (ipv_inst3 G Delta TyTwo TyW2 TyW2 h s' t _ HDelta Hh Hs' Ht cons_norm_mono_prv) | exact Hle].
Qed.

(* Unfolding nb on Nil and Cons *)

Lemma nb_unfold_nil_prv :
  muIPV_prv [TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmVar 0))
           (FmEq TyW2 (nb (TmNil TyTwo) (TmVar 0)) (TmNil TyTwo))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [solve_wf | ].
  set (b := TmVar 0).
  set (v0 := TmInl TyOne (TyProd TyTwo TyW2) TmUnit).
  set (cand0 := iter_step_cand (FList TyTwo) TyW2 v0 nb_step b).
  set (iter_br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) nb_step) (tm_shift b)).
  set (M0 := TmMap (FList TyTwo) v0 [iter_br]).
  assert (HwfD : Forall (wf_fm [TyN1]) [FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) b]) by (solve_Delta).
  assert (Hb_ty : has_type [TyN1] b TyN1) by (unfold b; solve_ht).
  assert (Hv0_ty : has_type [TyN1] v0 (TySum TyOne (TyProd TyTwo TyW2))) by (unfold v0; solve_ht).
  assert (Hbr_ty : has_type [TyW2; TyN1] iter_br TyW2) by (unfold iter_br; simpl; solve_ht).
  assert (HM0_ty : has_type [TyN1] M0 (TySum TyOne (TyProd TyTwo TyW2))) by (unfold M0; solve_ht).
  assert (Hcand0_ty : has_type [TyN1] cand0 TyW2) by (unfold cand0, iter_step_cand, nb_step, v0, b; simpl; solve_ht).
  assert (HM0 : muIPV_nd [TyN1] _ (FmEq (TySum TyOne (TyProd TyTwo TyW2)) M0 v0)).
  { assert (Hsum : muIPV_nd [TyN1] _ (FmEq (TySum TyOne (TyProd TyTwo TyW2)) M0 (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne TmUnit [iter_br])))).
    { apply ND_Ax; [exact HwfD | ].
      eapply (Ax_D5_SumL Intuitionistic [TyN1] TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [iter_br] TmUnit);
        try reflexivity.
      - constructor; [exact Hbr_ty | constructor].
      - solve_ht. }
    assert (Hone : muIPV_nd [TyN1] _ (FmEq TyOne (TmMap TyOne TmUnit [iter_br]) TmUnit)).
    { apply ND_Ax; [exact HwfD | ].
      eapply (Ax_D5_One Intuitionistic [TyN1] [TyW2] [TyW2] [iter_br]); try reflexivity.
      constructor; [exact Hbr_ty | constructor]. }
    assert (HM0_sh : has_type [TyOne; TyN1] (tm_shift M0) (TySum TyOne (TyProd TyTwo TyW2))).
    { unfold M0, v0, iter_br, b; simpl; solve_ht. }
    eapply ND_EqE with (sigma := TyOne) (s := TmMap TyOne TmUnit [iter_br]) (t := TmUnit)
      (phi := FmEq (TySum TyOne (TyProd TyTwo TyW2)) (tm_shift M0) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))).
    - solve_wf.
    - exact Hone.
    - unfold M0, v0, iter_br, b; simpl; exact Hsum. }
  assert (Hcand : muIPV_nd [TyN1] _ (FmEq TyW2 cand0 (TmNil TyTwo))).
  { assert (Hc1 : muIPV_nd [TyN1] _ (FmEq TyW2 cand0 (TmCase v0 (TmNil TyTwo) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0)))))).
    { assert (Hcand0_sh : has_type [TySum TyOne (TyProd TyTwo TyW2); TyN1] (tm_shift cand0) TyW2).
      { unfold cand0, iter_step_cand, nb_step, M0, v0, iter_br, b; simpl; solve_ht. }
      eapply ND_EqE with (sigma := TySum TyOne (TyProd TyTwo TyW2)) (s := M0) (t := v0)
        (phi := FmEq TyW2 (tm_shift cand0) (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))).
      - solve_wf.
      - exact HM0.
      - unfold cand0, iter_step_cand, nb_step, M0, v0, iter_br, b; simpl; fold_nb.
        apply ND_EqI; [exact HwfD | solve_ht]. }
    assert (Hc2 : muIPV_nd [TyN1] _ (FmEq TyW2 (TmCase v0 (TmNil TyTwo) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0)))) (TmNil TyTwo))).
    { apply ND_Ax; [exact HwfD | ].
      unfold v0.
      change (TmNil TyTwo) with (tm_subst0 TmUnit (TmNil TyTwo)) at 2.
      apply (Ax_D3_BetaL Intuitionistic [TyN1] TyOne (TyProd TyTwo TyW2) TyW2 TmUnit);
        [reflexivity | solve_ht | solve_ht | solve_ht]. }
    eapply ipv_eq_trans; [exact Hc1 | exact Hc2]. }
  assert (Hle_nil : muIPV_nd [TyN1] _ (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) b)).
  { apply ND_Hyp; [reflexivity | exact HwfD | simpl; left; reflexivity]. }
  assert (Hle_nb : muIPV_nd [TyN1] _ (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b))).
  { eapply sub_trans_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | exact Hle_nil | apply n_le_norm_n_nd; [exact HwfD | solve_ht]]. }
  assert (Hle_cand : muIPV_nd [TyN1] _ (FmSub TyN1 TyN1 (TmNorm cand0) (TmNorm b))).
  { eapply sub_subst_l_nd; [reflexivity | reflexivity | exact HwfD | solve_ht | solve_ht | solve_ht | | exact Hle_nb].
    apply eq_cong_Norm_nd; [reflexivity | exact HwfD | solve_ht | solve_ht | apply ipv_sym; [solve_ht | solve_ht | exact Hcand]]. }
  assert (HI1 : muIPV_nd [TyN1] _ (FmEq TyW2 (nb (TmNil TyTwo) b) cand0)).
  { eapply ND_ImpE; [ | exact Hle_cand].
    apply ND_Ax; [exact HwfD | ].
    unfold nb, TmNil. apply (Ax_I1 Intuitionistic [TyN1] (FList TyTwo) TyW2 TyN1 v0 nb_step b);
      [reflexivity | reflexivity | unfold v0; solve_ht | solve_ht | solve_ht]. }
  eapply ipv_eq_trans; [exact HI1 | exact Hcand].
Qed.

Lemma nb_unfold_nil_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) b) ->
  muIPV_nd G Delta (FmEq TyW2 (nb (TmNil TyTwo) b) (TmNil TyTwo)).
Proof.
  intros G Delta b HDelta Hb Hle.
  eapply ND_ImpE; [eapply (ipv_inst1 G Delta TyN1 b _ HDelta Hb nb_unfold_nil_prv) | exact Hle].
Qed.

Lemma nb_unfold_cons_prv :
  muIPV_prv [TyTwo; TyW2; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (nb (TmVar 1) (TmVar 2))) (TmNorm (TmVar 1)))
      (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmVar 2))
        (FmEq TyW2 (nb (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 2))
                   (TmCons TyTwo (TmCase (TmVar 0) TmTT TmFF) (nb (TmVar 1) (TmVar 2)))))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [solve_wf | ]. apply ND_ImpI; [solve_wf | ].
  set (h := TmVar 0). set (t := TmVar 1). set (b := TmVar 2).
  set (v := TmInr TyOne (TyProd TyTwo TyW2) (TmPair h t)).
  set (cand := iter_step_cand (FList TyTwo) TyW2 v nb_step b).
  set (iter_br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) nb_step) (tm_shift b)).
  set (M := TmMap (FList TyTwo) v [iter_br]).
  assert (HwfD : Forall (wf_fm [TyTwo; TyW2; TyN1])
    [FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo h t)) b;
     FmSub TyN1 TyN1 (TmNorm (nb t b)) (TmNorm t)]) by (solve_Delta).
  assert (Hh_ty : has_type [TyTwo; TyW2; TyN1] h TyTwo) by (unfold h; solve_ht).
  assert (Ht_ty : has_type [TyTwo; TyW2; TyN1] t TyW2) by (unfold t; solve_ht).
  assert (Hb_ty : has_type [TyTwo; TyW2; TyN1] b TyN1) by (unfold b; solve_ht).
  assert (Hv_ty : has_type [TyTwo; TyW2; TyN1] v (TySum TyOne (TyProd TyTwo TyW2))) by (unfold v; solve_ht).
  assert (Hbr_ty : has_type [TyW2; TyTwo; TyW2; TyN1] iter_br TyW2) by (unfold iter_br; simpl; solve_ht).
  assert (HM_ty : has_type [TyTwo; TyW2; TyN1] M (TySum TyOne (TyProd TyTwo TyW2))) by (unfold M; solve_ht).
  assert (Hcand_ty : has_type [TyTwo; TyW2; TyN1] cand TyW2) by (unfold cand, iter_step_cand, nb_step, v, h, t, b; simpl; solve_ht).
  assert (HM : muIPV_nd [TyTwo; TyW2; TyN1] _ (FmEq (TySum TyOne (TyProd TyTwo TyW2)) M (TmInr TyOne (TyProd TyTwo TyW2) (TmPair h (nb t b))))).
  { assert (Hsum : muIPV_nd [TyTwo; TyW2; TyN1] _
      (FmEq (TySum TyOne (TyProd TyTwo TyW2)) M
        (TmInr TyOne (TyProd TyTwo TyW2) (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair h t) [iter_br])))).
    { apply ND_Ax; [exact HwfD | ].
      eapply (Ax_D5_SumR Intuitionistic [TyTwo; TyW2; TyN1] TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [iter_br] (TmPair h t));
        try reflexivity.
      - constructor; [exact Hbr_ty | constructor].
      - solve_ht. }
    assert (Hprod : muIPV_nd [TyTwo; TyW2; TyN1] _
      (FmEq (TyProd TyTwo TyW2)
        (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair h t) [iter_br])
        (TmPair (TmMap (ty_shift TyTwo) h [iter_br]) (TmMap (TyVar 0) t [iter_br])))).
    { apply ND_Ax; [exact HwfD | ].
      eapply (Ax_D5_Prod Intuitionistic [TyTwo; TyW2; TyN1] (ty_shift TyTwo) (TyVar 0) [TyW2] [TyW2] [iter_br] h t);
        try reflexivity.
      - constructor; [exact Hbr_ty | constructor].
      - solve_ht.
      - solve_ht. }
    assert (Htwo : muIPV_nd [TyTwo; TyW2; TyN1] _ (FmEq TyTwo (TmMap (ty_shift TyTwo) h [iter_br]) h)).
    { change (ty_shift TyTwo) with TyTwo.
      eapply (map_TyTwo_id_nd [TyTwo; TyW2; TyN1] _ TyW2 TyW2 iter_br h);
        [reflexivity | reflexivity | exact HwfD | constructor; [exact Hbr_ty | constructor] | solve_ht]. }
    assert (Hvar : muIPV_nd [TyTwo; TyW2; TyN1] _ (FmEq TyW2 (TmMap (TyVar 0) t [iter_br]) (nb t b))).
    { change (nb t b) with (tm_subst0 t iter_br).
      apply ND_Ax; [exact HwfD | ].
      eapply (Ax_D5_Var Intuitionistic [TyTwo; TyW2; TyN1] [TyW2] [TyW2] [iter_br] 0 TyW2 TyW2 iter_br t);
        try reflexivity.
      - constructor; [exact Hbr_ty | constructor].
      - solve_ht. }
    assert (Hpair : muIPV_nd [TyTwo; TyW2; TyN1] _
      (FmEq (TyProd TyTwo TyW2)
        (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair h t) [iter_br])
        (TmPair h (nb t b)))).
    { eapply ipv_eq_trans; [exact Hprod | ].
      apply eq_cong_Pair_nd; [reflexivity | reflexivity | exact HwfD | solve_ht | solve_ht | solve_ht | solve_ht | exact Htwo | exact Hvar]. }
    eapply ipv_eq_trans; [exact Hsum | ].
    apply eq_cong_Inr_nd; [reflexivity | reflexivity | exact HwfD | solve_ht | solve_ht | exact Hpair]. }
  assert (Hcand : muIPV_nd [TyTwo; TyW2; TyN1] _ (FmEq TyW2 cand (TmCons TyTwo (TmCase h TmTT TmFF) (nb t b)))).
  { assert (Hc1 : muIPV_nd [TyTwo; TyW2; TyN1] _
      (FmEq TyW2 cand
        (TmCase (TmInr TyOne (TyProd TyTwo TyW2) (TmPair h (nb t b)))
          (TmNil TyTwo) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0)))))).
    { assert (Hcand_sh : has_type [TySum TyOne (TyProd TyTwo TyW2); TyTwo; TyW2; TyN1] (tm_shift cand) TyW2).
      { unfold cand, iter_step_cand, nb_step, M, v, iter_br, h, t, b; simpl; solve_ht. }
      eapply ND_EqE with (sigma := TySum TyOne (TyProd TyTwo TyW2))
        (s := M) (t := TmInr TyOne (TyProd TyTwo TyW2) (TmPair h (nb t b)))
        (phi := FmEq TyW2 (tm_shift cand)
                  (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))).
      - solve_wf.
      - exact HM.
      - unfold cand, iter_step_cand, nb_step, M, iter_br, v, h, t, b; simpl; fold_nb.
        apply ND_EqI; [exact HwfD | solve_ht]. }
    assert (Hc2 : muIPV_nd [TyTwo; TyW2; TyN1] _
      (FmEq TyW2
        (TmCase (TmInr TyOne (TyProd TyTwo TyW2) (TmPair h (nb t b)))
          (TmNil TyTwo) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))
        (TmCons TyTwo (TmCase (TmFst (TmPair h (nb t b))) TmTT TmFF) (TmSnd (TmPair h (nb t b)))))).
    { apply ND_Ax; [exact HwfD | ].
      change (TmCons TyTwo (TmCase (TmFst (TmPair h (nb t b))) TmTT TmFF) (TmSnd (TmPair h (nb t b))))
        with (tm_subst0 (TmPair h (nb t b)) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0)))).
      apply (Ax_D3_BetaR Intuitionistic [TyTwo; TyW2; TyN1] TyOne (TyProd TyTwo TyW2) TyW2 (TmPair h (nb t b)));
        [reflexivity | solve_ht | solve_ht | solve_ht]. }
    assert (Hfst : muIPV_nd [TyTwo; TyW2; TyN1] _ (FmEq TyTwo (TmFst (TmPair h (nb t b))) h)).
    { apply ND_Ax; [exact HwfD | apply Ax_D2_Fst; solve_ht]. }
    assert (Hsnd : muIPV_nd [TyTwo; TyW2; TyN1] _ (FmEq TyW2 (TmSnd (TmPair h (nb t b))) (nb t b))).
    { apply ND_Ax; [exact HwfD | apply Ax_D2_Snd; solve_ht]. }
    assert (Hcase_fst : muIPV_nd [TyTwo; TyW2; TyN1] _ (FmEq TyTwo (TmCase (TmFst (TmPair h (nb t b))) TmTT TmFF) (TmCase h TmTT TmFF))).
    { assert (Hfst_sh : has_type [TyTwo; TyTwo; TyW2; TyN1] (tm_shift (TmFst (TmPair h (nb t b)))) TyTwo).
      { unfold h, t, b; simpl; fold_nb; solve_ht. }
      eapply ND_EqE with (sigma := TyTwo) (s := TmFst (TmPair h (nb t b))) (t := h)
        (phi := FmEq TyTwo (TmCase (tm_shift (TmFst (TmPair h (nb t b)))) TmTT TmFF) (TmCase (TmVar 0) TmTT TmFF)).
      - solve_wf.
      - exact Hfst.
      - unfold h, t, b; simpl; fold_nb. apply ND_EqI; [exact HwfD | solve_ht]. }
    assert (Hc3 : muIPV_nd [TyTwo; TyW2; TyN1] _
      (FmEq TyW2
        (TmCons TyTwo (TmCase (TmFst (TmPair h (nb t b))) TmTT TmFF) (TmSnd (TmPair h (nb t b))))
        (TmCons TyTwo (TmCase h TmTT TmFF) (nb t b)))).
    { eapply ipv_eq_trans.
      - apply eq_cong_Cons_l_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | exact Hcase_fst].
      - apply eq_cong_Cons_r_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | exact Hsnd]. }
    eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hc1 | exact Hc2] | exact Hc3]. }
  assert (Hnorm_rhs : muIPV_nd [TyTwo; TyW2; TyN1] _
    (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmCase h TmTT TmFF) (nb t b))) (TmNorm (TmCons TyTwo h t)))).
  { apply cons_norm_mono_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | ].
    apply ND_Hyp; [reflexivity | exact HwfD | simpl; right; left; reflexivity]. }
  assert (Hcons_b : muIPV_nd [TyTwo; TyW2; TyN1] _ (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo h t)) b)).
  { apply ND_Hyp; [reflexivity | exact HwfD | simpl; left; reflexivity]. }
  assert (Hle_cand : muIPV_nd [TyTwo; TyW2; TyN1] _ (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))).
  { assert (Hrhs_bn : muIPV_nd [TyTwo; TyW2; TyN1] _ (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmCase h TmTT TmFF) (nb t b))) (TmNorm b))).
    { eapply sub_trans_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | | apply n_le_norm_n_nd; [exact HwfD | solve_ht]].
      eapply sub_trans_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | exact Hnorm_rhs | exact Hcons_b]. }
    eapply sub_subst_l_nd; [reflexivity | reflexivity | exact HwfD | solve_ht | solve_ht | solve_ht | | exact Hrhs_bn].
    apply eq_cong_Norm_nd; [reflexivity | exact HwfD | solve_ht | solve_ht | apply ipv_sym; [solve_ht | solve_ht | exact Hcand]]. }
  assert (HI1 : muIPV_nd [TyTwo; TyW2; TyN1] _ (FmEq TyW2 (nb (TmCons TyTwo h t) b) cand)).
  { eapply ND_ImpE; [ | exact Hle_cand].
    apply ND_Ax; [exact HwfD | ].
    unfold nb, TmCons. apply (Ax_I1 Intuitionistic [TyTwo; TyW2; TyN1] (FList TyTwo) TyW2 TyN1 v nb_step b);
      [reflexivity | reflexivity | unfold v; solve_ht | solve_ht | solve_ht]. }
  eapply ipv_eq_trans; [exact HI1 | exact Hcand].
Qed.

Lemma nb_unfold_cons_nd : forall G Delta h t b,
  Forall (wf_fm G) Delta ->
  has_type G h TyTwo -> has_type G t TyW2 -> has_type G b TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (nb t b)) (TmNorm t)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo h t)) b) ->
  muIPV_nd G Delta (FmEq TyW2 (nb (TmCons TyTwo h t) b)
                              (TmCons TyTwo (TmCase h TmTT TmFF) (nb t b))).
Proof.
  intros G Delta h t b HDelta Hh Ht Hb H1 H2.
  eapply ND_ImpE; [eapply ND_ImpE; [eapply (ipv_inst3 G Delta TyTwo TyW2 TyN1 h t b _ HDelta Hh Ht Hb nb_unfold_cons_prv) | exact H1] | exact H2].
Qed.

(* Stage 1: neg_bits_nil *)

Lemma neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
  unfold neg_bits. apply nb_unfold_nil_nd; [constructor | solve_ht | ].
  apply sub_refl_nd; [reflexivity | constructor | solve_ht].
Qed.

(* Main invariant for neg_bits_cons *)

Definition nb_inv_fm : fm :=
  FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
    (FmBForallSub TyN1 TyN1 (TmVar 1)
      (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmVar 0))
        (FmAnd
          (FmEq TyW2 (nb (TmVar 1) (TmVar 0)) (nb (TmVar 1) (TmNorm (TmVar 1))))
          (FmSub TyN1 TyN1 (TmNorm (nb (TmVar 1) (TmVar 0))) (TmNorm (TmVar 1)))))).

Lemma nb_inv_prv : muIPV_prv [TyN1] (FmForall TyW2 nb_inv_fm).
Proof.
  apply ipv_to_prv.
  eapply ND_ImpE.
  - apply prv_to_ipv; [constructor | ].
    apply (lemma_3_8_b_list_ind [TyN1] TyTwo nb_inv_fm); [reflexivity | solve_wf | solve_d0].
  - apply ND_AndI.
    + (* Base case: x = TmNil TyTwo *)
      simpl. unfold nb_inv_fm; simpl; fold_nb.
      apply ND_ImpI; [solve_wf | ].
      unfold FmBForallSub. apply ND_ForallI; [reflexivity | reflexivity | solve_Delta | ].
      simpl; fold_nb. apply ND_ImpI; [solve_wf | ]. apply ND_ImpI; [solve_wf | ].
      set (b_n := TmVar 0). set (W_n := TmVar 1).
      assert (Hbn_ty : has_type [TyN1; TyN1] b_n TyN1) by (unfold b_n; solve_ht).
      assert (HW_ty : has_type [TyN1; TyN1] W_n TyN1) by (unfold W_n; solve_ht).
      assert (HwfD : Forall (wf_fm [TyN1; TyN1])
        [FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) b_n;
         FmSub TyN1 TyN1 b_n W_n;
         FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) W_n]) by (solve_Delta).
      assert (Hnb_bn : muIPV_nd [TyN1; TyN1] _ (FmEq TyW2 (nb (TmNil TyTwo) b_n) (TmNil TyTwo))).
      { apply nb_unfold_nil_nd; [exact HwfD | solve_ht | ].
        apply ND_Hyp; [reflexivity | exact HwfD | simpl; left; reflexivity]. }
      assert (Hnb_self : muIPV_nd [TyN1; TyN1] _ (FmEq TyW2 (nb (TmNil TyTwo) (TmNorm (TmNil TyTwo))) (TmNil TyTwo))).
      { apply nb_unfold_nil_nd; [exact HwfD | solve_ht | apply sub_refl_nd; [reflexivity | exact HwfD | solve_ht]]. }
      apply ND_AndI.
      * eapply ipv_eq_trans; [exact Hnb_bn | apply ipv_sym; [solve_ht | solve_ht | exact Hnb_self]].
      * eapply sub_subst_l_nd; [reflexivity | reflexivity | exact HwfD | solve_ht | solve_ht | solve_ht | | apply sub_refl_nd; [reflexivity | exact HwfD | solve_ht]].
        apply eq_cong_Norm_nd; [reflexivity | exact HwfD | solve_ht | solve_ht | apply ipv_sym; [solve_ht | solve_ht | exact Hnb_bn]].
    + (* Step case: x = TmCons TyTwo a xs *)
      unfold list_ind_step_fm, nb_inv_fm. simpl; fold_nb.
      apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
      simpl; fold_nb.
      apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
      simpl; fold_nb.
      apply ND_ImpI; [solve_wf | ].
      apply ND_ImpI; [solve_wf | ].
      unfold FmBForallSub.
      apply ND_ForallI; [reflexivity | reflexivity | solve_Delta | ].
      simpl; fold_nb.
      apply ND_ImpI; [solve_wf | ].
      apply ND_ImpI; [solve_wf | ].
      set (b_n := TmVar 0). set (xs := TmVar 1). set (a := TmVar 2). set (W_n := TmVar 3).
      set (c := TmCons TyTwo a xs).
      assert (Hbn_ty : has_type [TyN1; TyW2; TyTwo; TyN1] b_n TyN1) by (unfold b_n; solve_ht).
      assert (Hxs_ty : has_type [TyN1; TyW2; TyTwo; TyN1] xs TyW2) by (unfold xs; solve_ht).
      assert (Ha_ty : has_type [TyN1; TyW2; TyTwo; TyN1] a TyTwo) by (unfold a; solve_ht).
      assert (HW_ty : has_type [TyN1; TyW2; TyTwo; TyN1] W_n TyN1) by (unfold W_n; solve_ht).
      assert (Hc_ty : has_type [TyN1; TyW2; TyTwo; TyN1] c TyW2) by (unfold c; solve_ht).
      assert (HwfD : Forall (wf_fm [TyN1; TyW2; TyTwo; TyN1])
        [FmSub TyN1 TyN1 (TmNorm c) b_n;
         FmSub TyN1 TyN1 b_n W_n;
         FmSub TyN1 TyN1 (TmNorm c) W_n;
         FmImp (FmSub TyN1 TyN1 (TmNorm xs) W_n)
           (FmForall TyN1
             (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 4))
               (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmVar 0))
                 (FmAnd
                   (FmEq TyW2 (nb (TmVar 2) (TmVar 0)) (nb (TmVar 2) (TmNorm (TmVar 2))))
                   (FmSub TyN1 TyN1 (TmNorm (nb (TmVar 2) (TmVar 0))) (TmNorm (TmVar 2)))))))]) by (solve_Delta).
      assert (Hcons_bn : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmSub TyN1 TyN1 (TmNorm c) b_n)).
      { apply ND_Hyp; [reflexivity | exact HwfD | simpl; left; reflexivity]. }
      assert (Hbn_W : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmSub TyN1 TyN1 b_n W_n)).
      { apply ND_Hyp; [reflexivity | exact HwfD | simpl; right; left; reflexivity]. }
      assert (Hcons_W : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmSub TyN1 TyN1 (TmNorm c) W_n)).
      { apply ND_Hyp; [reflexivity | exact HwfD | simpl; right; right; left; reflexivity]. }
      assert (Hxs_cons : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmSub TyN1 TyN1 (TmNorm xs) (TmNorm c))).
      { unfold c. apply sub_cons_tail_nd; [exact HwfD | solve_ht | solve_ht]. }
      assert (Hxs_W : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmSub TyN1 TyN1 (TmNorm xs) W_n)).
      { eapply sub_trans_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | exact Hxs_cons | exact Hcons_W]. }
      assert (HIH_all : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _
        (FmForall TyN1
          (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 4))
            (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmVar 0))
              (FmAnd
                (FmEq TyW2 (nb (TmVar 2) (TmVar 0)) (nb (TmVar 2) (TmNorm (TmVar 2))))
                (FmSub TyN1 TyN1 (TmNorm (nb (TmVar 2) (TmVar 0))) (TmNorm (TmVar 2)))))))).
      { eapply ND_ImpE.
        - apply ND_Hyp; [reflexivity | exact HwfD | simpl; right; right; right; left; reflexivity].
        - exact Hxs_W. }
      assert (Hinst1 : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _
        (FmAnd (FmEq TyW2 (nb xs b_n) (nb xs (TmNorm xs)))
               (FmSub TyN1 TyN1 (TmNorm (nb xs b_n)) (TmNorm xs)))).
      { pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) _ _ TyN1 _ b_n ltac:(solve_ht) HIH_all) as Hinst1_imp.
        unfold b_n in Hinst1_imp; simpl in Hinst1_imp; fold_nb.
        eapply ND_ImpE.
        - eapply ND_ImpE; [exact Hinst1_imp | exact Hbn_W].
        - eapply sub_trans_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | exact Hxs_cons | exact Hcons_bn]. }
      assert (Hinst2 : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _
        (FmAnd (FmEq TyW2 (nb xs (TmNorm c)) (nb xs (TmNorm xs)))
               (FmSub TyN1 TyN1 (TmNorm (nb xs (TmNorm c))) (TmNorm xs)))).
      { pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) _ _ TyN1 _ (TmNorm c) ltac:(solve_ht) HIH_all) as Hinst2_imp.
        unfold c, a, xs in Hinst2_imp; simpl in Hinst2_imp; fold_nb.
        eapply ND_ImpE.
        - eapply ND_ImpE; [exact Hinst2_imp | exact Hcons_W].
        - exact Hxs_cons. }
      assert (HE1 : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmEq TyW2 (nb xs b_n) (nb xs (TmNorm xs)))) by (eapply ND_AndE1; exact Hinst1).
      assert (HL1 : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmSub TyN1 TyN1 (TmNorm (nb xs b_n)) (TmNorm xs))) by (eapply ND_AndE2; exact Hinst1).
      assert (HE2 : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmEq TyW2 (nb xs (TmNorm c)) (nb xs (TmNorm xs)))) by (eapply ND_AndE1; exact Hinst2).
      assert (HL2 : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmSub TyN1 TyN1 (TmNorm (nb xs (TmNorm c))) (TmNorm xs))) by (eapply ND_AndE2; exact Hinst2).
      assert (HU1 : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmEq TyW2 (nb c b_n) (TmCons TyTwo (TmCase a TmTT TmFF) (nb xs b_n)))).
      { unfold c. apply nb_unfold_cons_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | exact HL1 | exact Hcons_bn]. }
      assert (HU2 : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmEq TyW2 (nb c (TmNorm c)) (TmCons TyTwo (TmCase a TmTT TmFF) (nb xs (TmNorm c))))).
      { unfold c. apply nb_unfold_cons_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | exact HL2 | apply sub_refl_nd; [reflexivity | exact HwfD | solve_ht]]. }
      assert (Htails : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmEq TyW2 (nb xs b_n) (nb xs (TmNorm c)))).
      { eapply ipv_eq_trans; [exact HE1 | apply ipv_sym; [solve_ht | solve_ht | exact HE2]]. }
      assert (Hstep_eq : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmEq TyW2 (nb c b_n) (nb c (TmNorm c)))).
      { eapply ipv_eq_trans; [exact HU1 | ].
        eapply ipv_eq_trans; [ | apply ipv_sym; [solve_ht | solve_ht | exact HU2]].
        apply eq_cong_Cons_r_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | exact Htails]. }
      assert (Hstep_le : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmSub TyN1 TyN1 (TmNorm (nb c b_n)) (TmNorm c))).
      { assert (Hm : muIPV_nd [TyN1; TyW2; TyTwo; TyN1] _ (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmCase a TmTT TmFF) (nb xs b_n))) (TmNorm c))).
        { unfold c. apply cons_norm_mono_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | exact HL1]. }
        eapply sub_subst_l_nd; [reflexivity | reflexivity | exact HwfD | solve_ht | solve_ht | solve_ht | | exact Hm].
        apply eq_cong_Norm_nd; [reflexivity | exact HwfD | solve_ht | solve_ht | apply ipv_sym; [solve_ht | solve_ht | exact HU1]]. }
      apply ND_AndI; [exact Hstep_eq | exact Hstep_le].
Qed.

(* Stage 1: neg_bits_cons *)

Lemma neg_bits_cons : fp_prv __fp [TyTwo; TyW2]
  (FmEq TyW2 (neg_bits (TmCons TyTwo (TmVar 0) (TmVar 1)))
             (TmCons TyTwo (TmCase (TmVar 0) TmTT TmFF) (neg_bits (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  set (h := TmVar 0). set (t := TmVar 1). set (c := TmCons TyTwo h t).
  assert (Hh_ty : has_type [TyTwo; TyW2] h TyTwo) by (unfold h; solve_ht).
  assert (Ht_ty : has_type [TyTwo; TyW2] t TyW2) by (unfold t; solve_ht).
  assert (Hc_ty : has_type [TyTwo; TyW2] c TyW2) by (unfold c; solve_ht).
  pose proof (ipv_inst1 [TyTwo; TyW2] [] TyN1 (TmNorm c) (FmForall TyW2 nb_inv_fm) ltac:(constructor) ltac:(solve_ht) nb_inv_prv) as Hinv.
  unfold nb_inv_fm, c, h, t in Hinv; simpl in Hinv; fold_nb.
  pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) [TyTwo; TyW2] [] TyW2 _ t ltac:(solve_ht) Hinv) as H1_imp.
  unfold t in H1_imp; simpl in H1_imp; fold_nb.
  pose proof (ND_ImpE Intuitionistic (muPV_axiom Intuitionistic) [TyTwo; TyW2] [] _ _ H1_imp
                (sub_cons_tail_nd [TyTwo; TyW2] [] h t ltac:(constructor) ltac:(solve_ht) ltac:(solve_ht))) as H1.
  pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) [TyTwo; TyW2] [] TyN1 _ (TmNorm c) ltac:(solve_ht) H1) as H2_imp.
  unfold c, h, t in H2_imp; simpl in H2_imp; fold_nb.
  pose proof (ND_ImpE Intuitionistic (muPV_axiom Intuitionistic) [TyTwo; TyW2] [] _ _ H2_imp
                (sub_refl_nd TyN1 [TyTwo; TyW2] [] (TmNorm c) ltac:(reflexivity) ltac:(constructor) ltac:(solve_ht))) as H3_imp.
  pose proof (ND_ImpE Intuitionistic (muPV_axiom Intuitionistic) [TyTwo; TyW2] [] _ _ H3_imp
                (sub_cons_tail_nd [TyTwo; TyW2] [] h t ltac:(constructor) ltac:(solve_ht) ltac:(solve_ht))) as Hinv_t.
  assert (HE : muIPV_nd [TyTwo; TyW2] [] (FmEq TyW2 (nb t (TmNorm c)) (neg_bits t))) by (eapply ND_AndE1; exact Hinv_t).
  assert (HL : muIPV_nd [TyTwo; TyW2] [] (FmSub TyN1 TyN1 (TmNorm (nb t (TmNorm c))) (TmNorm t))) by (eapply ND_AndE2; exact Hinv_t).
  assert (HU : muIPV_nd [TyTwo; TyW2] [] (FmEq TyW2 (neg_bits c) (TmCons TyTwo (TmCase h TmTT TmFF) (nb t (TmNorm c))))).
  { unfold neg_bits, c. apply nb_unfold_cons_nd; [constructor | solve_ht | solve_ht | solve_ht | exact HL | apply sub_refl_nd; [reflexivity | constructor | solve_ht]]. }
  eapply ipv_eq_trans; [exact HU | ].
  apply eq_cong_Cons_r_nd; [constructor | solve_ht | solve_ht | solve_ht | exact HE].
Qed.

(* Target Composition Theorem: d1_comp *)

Lemma d1_comp_all : muIPV_prv [] (FmForall TyW2 (FmEq TyW2 (neg_bits (neg_bits (TmVar 0))) (TmVar 0))).
Proof.
  apply ipv_to_prv.
  eapply ND_ImpE.
  - apply prv_to_ipv; [constructor | ].
    apply (lemma_3_8_b_list_ind [] TyTwo (FmEq TyW2 (neg_bits (neg_bits (TmVar 0))) (TmVar 0)));
      [reflexivity | solve_wf | solve_d0].
  - apply ND_AndI.
    + simpl; fold_neg_bits.
      assert (Hnil : muIPV_nd [] [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo))).
      { apply prv_to_ipv; [constructor | exact neg_bits_nil]. }
      eapply ipv_eq_trans; [ | exact Hnil].
      apply eq_cong_neg_bits_nd; [constructor | solve_ht | solve_ht | exact Hnil].
    + unfold list_ind_step_fm. simpl; fold_neg_bits.
      apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
      simpl; fold_neg_bits.
      apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
      simpl; fold_neg_bits.
      apply ND_ImpI; [solve_wf | ].
      set (xs := TmVar 0). set (a := TmVar 1).
      assert (Hxs_ty : has_type [TyW2; TyTwo] xs TyW2) by (unfold xs; solve_ht).
      assert (Ha_ty : has_type [TyW2; TyTwo] a TyTwo) by (unfold a; solve_ht).
      assert (HwfD : Forall (wf_fm [TyW2; TyTwo]) [FmEq TyW2 (neg_bits (neg_bits xs)) xs]) by (solve_Delta).
      assert (HIH : muIPV_nd [TyW2; TyTwo] _ (FmEq TyW2 (neg_bits (neg_bits xs)) xs)).
      { apply ND_Hyp; [reflexivity | exact HwfD | simpl; left; reflexivity]. }
      assert (H1 : muIPV_nd [TyW2; TyTwo] _
        (FmEq TyW2 (neg_bits (TmCons TyTwo a xs)) (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits xs)))).
      { eapply (ipv_inst2 [TyW2; TyTwo] _ TyTwo TyW2 a xs _ HwfD ltac:(solve_ht) ltac:(solve_ht) neg_bits_cons). }
      assert (H2 : muIPV_nd [TyW2; TyTwo] _
        (FmEq TyW2 (neg_bits (neg_bits (TmCons TyTwo a xs)))
                   (neg_bits (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits xs))))).
      { apply eq_cong_neg_bits_nd; [exact HwfD | solve_ht | solve_ht | exact H1]. }
      assert (H3 : muIPV_nd [TyW2; TyTwo] _
        (FmEq TyW2 (neg_bits (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits xs)))
                   (TmCons TyTwo (TmCase (TmCase a TmTT TmFF) TmTT TmFF) (neg_bits (neg_bits xs))))).
      { eapply (ipv_inst2 [TyW2; TyTwo] _ TyTwo TyW2 (TmCase a TmTT TmFF) (neg_bits xs) _ HwfD ltac:(solve_ht) ltac:(solve_ht) neg_bits_cons). }
      assert (H4 : muIPV_nd [TyW2; TyTwo] _
        (FmEq TyW2 (TmCons TyTwo (TmCase (TmCase a TmTT TmFF) TmTT TmFF) (neg_bits (neg_bits xs)))
                   (TmCons TyTwo a (neg_bits (neg_bits xs))))).
      { apply eq_cong_Cons_l_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | ].
        apply not_not_two_nd; [exact HwfD | solve_ht]. }
      assert (H5 : muIPV_nd [TyW2; TyTwo] _
        (FmEq TyW2 (TmCons TyTwo a (neg_bits (neg_bits xs))) (TmCons TyTwo a xs))).
      { apply eq_cong_Cons_r_nd; [exact HwfD | solve_ht | solve_ht | solve_ht | exact HIH]. }
      eapply ipv_eq_trans; [exact H2 | ].
      eapply ipv_eq_trans; [exact H3 | ].
      eapply ipv_eq_trans; [exact H4 | exact H5].
Qed.

Lemma d1_comp : fp_prv __fp [TyW2] (FmEq TyW2 (neg_bits (neg_bits (TmVar 0))) (TmVar 0)).
Proof.
  apply ipv_to_prv.
  change (FmEq TyW2 (neg_bits (neg_bits (TmVar 0))) (TmVar 0))
    with (fm_subst0 (TmVar 0) (FmEq TyW2 (neg_bits (neg_bits (TmVar 0))) (TmVar 0))).
  eapply ND_ForallE; [solve_ht | ].
  change (FmForall TyW2 (FmEq TyW2 (neg_bits (neg_bits (TmVar 0))) (TmVar 0)))
    with (fm_shift (FmForall TyW2 (FmEq TyW2 (neg_bits (neg_bits (TmVar 0))) (TmVar 0)))).
  apply ND_Weak; [reflexivity | ].
  apply prv_to_ipv; [constructor | exact d1_comp_all].
Qed.
