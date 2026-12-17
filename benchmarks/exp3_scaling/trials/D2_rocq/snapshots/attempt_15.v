From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

(* ========================================================================= *)
(* 1. Object-level macros for Stage 1 (neg_bits) and Stage 2 (dup_bits)      *)
(* ========================================================================= *)

Definition neg_bit (b : tm) : tm := TmCase b TmTT TmFF.

Definition neg_step : tm :=
  TmCase (TmVar 0)
    (TmNil TyTwo)
    (TmCons TyTwo (neg_bit (TmFst (TmVar 0))) (TmSnd (TmVar 0))).

Definition neg_bits_B (b w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w neg_step b.

Definition neg_bits (w : tm) : tm :=
  neg_bits_B w w.

Definition dup_step : tm :=
  TmCase (TmVar 0)
    (TmNil TyTwo)
    (TmCons TyTwo (TmFst (TmVar 0))
      (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))).

Definition dup_bits_B (b w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w dup_step b.

Definition dup_bits (w : tm) : tm :=
  dup_bits_B (TmPair w w) w.

(* ========================================================================= *)
(* 2. Typing helpers                                                         *)
(* ========================================================================= *)

Lemma ht_FF : forall G, wf_ctx G = true -> has_type G TmFF TyTwo.
Proof. intros G H. apply T_Inl; [reflexivity | apply T_Unit; exact H]. Qed.

Lemma ht_TT : forall G, wf_ctx G = true -> has_type G TmTT TyTwo.
Proof. intros G H. apply T_Inr; [reflexivity | apply T_Unit; exact H]. Qed.

Lemma ht_ZeroN1 : forall G, wf_ctx G = true -> has_type G TmZeroN1 TyN1.
Proof.
  intros G H. apply T_In; [reflexivity |].
  simpl. apply T_Inl; [reflexivity | apply T_Unit; exact H].
Qed.

Lemma ht_Succ : forall G r, has_type G r TyN1 -> has_type G (TmSucc r) TyN1.
Proof.
  intros G r Hr. apply T_In; [reflexivity |].
  simpl. apply T_Inr; [reflexivity | exact Hr].
Qed.

Lemma ht_Nil : forall G, wf_ctx G = true -> has_type G (TmNil TyTwo) TyW2.
Proof.
  intros G H. apply T_In; [reflexivity |].
  simpl. apply T_Inl; [reflexivity | apply T_Unit; exact H].
Qed.

Lemma ht_Cons : forall G a w,
  has_type G a TyTwo -> has_type G w TyW2 -> has_type G (TmCons TyTwo a w) TyW2.
Proof.
  intros G a w Ha Hw. apply T_In; [reflexivity |].
  simpl. apply T_Inr; [reflexivity | apply T_Pair; assumption].
Qed.

Lemma ht_nil_body : forall G, wf_ctx G = true ->
  has_type G (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) (unfold_mu (FList TyTwo)).
Proof.
  intros G H. simpl. apply T_Inl; [reflexivity | apply T_Unit; exact H].
Qed.

Lemma ht_cons_body : forall G a w,
  has_type G a TyTwo -> has_type G w TyW2 ->
  has_type G (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) (unfold_mu (FList TyTwo)).
Proof.
  intros G a w Ha Hw. simpl. apply T_Inr; [reflexivity | apply T_Pair; assumption].
Qed.

Lemma ht_neg_bit : forall G b,
  wf_ctx G = true -> has_type G b TyTwo -> has_type G (neg_bit b) TyTwo.
Proof.
  intros G b Hwf Hb.
  eapply T_Case; [exact Hb | apply ht_TT; simpl; exact Hwf | apply ht_FF; simpl; exact Hwf].
Qed.

Lemma ht_neg_step : forall G,
  wf_ctx G = true ->
  has_type (ty_subst0 TyW2 (FList TyTwo) :: G) neg_step TyW2.
Proof.
  intros G Hwf. unfold neg_step. simpl.
  eapply T_Case.
  - apply T_Var; [simpl; exact Hwf | reflexivity].
  - apply ht_Nil; simpl; exact Hwf.
  - apply ht_Cons.
    + apply ht_neg_bit; [simpl; exact Hwf |].
      eapply T_Fst. apply T_Var; [simpl; exact Hwf | reflexivity].
    + eapply T_Snd. apply T_Var; [simpl; exact Hwf | reflexivity].
Qed.

Lemma ht_neg_bits_B : forall G rho b w,
  wf_ctx G = true ->
  has_type G b rho ->
  has_type G w TyW2 ->
  has_type G (neg_bits_B b w) TyW2.
Proof.
  intros G rho b w Hwf Hb Hw.
  eapply T_Iter; [reflexivity | exact Hw | apply ht_neg_step; exact Hwf | exact Hb].
Qed.

Lemma ht_neg_bits : forall G w,
  wf_ctx G = true -> has_type G w TyW2 -> has_type G (neg_bits w) TyW2.
Proof.
  intros G w Hwf Hw. eapply ht_neg_bits_B; eassumption.
Qed.

Lemma ht_dup_step : forall G,
  wf_ctx G = true ->
  has_type (ty_subst0 TyW2 (FList TyTwo) :: G) dup_step TyW2.
Proof.
  intros G Hwf. unfold dup_step. simpl.
  eapply T_Case.
  - apply T_Var; [simpl; exact Hwf | reflexivity].
  - apply ht_Nil; simpl; exact Hwf.
  - apply ht_Cons.
    + eapply T_Fst. apply T_Var; [simpl; exact Hwf | reflexivity].
    + apply ht_Cons.
      * eapply T_Fst. apply T_Var; [simpl; exact Hwf | reflexivity].
      * eapply T_Snd. apply T_Var; [simpl; exact Hwf | reflexivity].
Qed.

Lemma ht_dup_bits_B : forall G rho b w,
  wf_ctx G = true ->
  has_type G b rho ->
  has_type G w TyW2 ->
  has_type G (dup_bits_B b w) TyW2.
Proof.
  intros G rho b w Hwf Hb Hw.
  eapply T_Iter; [reflexivity | exact Hw | apply ht_dup_step; exact Hwf | exact Hb].
Qed.

Lemma ht_dup_bits : forall G w,
  wf_ctx G = true -> has_type G w TyW2 -> has_type G (dup_bits w) TyW2.
Proof.
  intros G w Hwf Hw. eapply ht_dup_bits_B; [exact Hwf | apply T_Pair; exact Hw | exact Hw].
Qed.

(* ========================================================================= *)
(* 3. ND combinator wrappers & lifting helpers                               *)
(* ========================================================================= *)

Lemma tm_subst_scons_shift : forall arg t,
  tm_subst (scons arg TmVar) (tm_shift t) = t.
Proof. exact tm_subst0_shift. Qed.

Lemma ipv_ax : forall G Delta phi,
  Forall (wf_fm G) Delta -> muPV_axiom Intuitionistic G phi -> muIPV_nd G Delta phi.
Proof. exact (ND_Ax Intuitionistic (muPV_axiom Intuitionistic)). Qed.

Lemma ipv_cut : forall G Delta phi psi,
  muIPV_nd G Delta phi -> muIPV_nd G (phi :: Delta) psi -> muIPV_nd G Delta psi.
Proof. exact (nd_cut Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)). Qed.

Lemma ipv_weaken1 : forall G Delta chi phi,
  wf_fm G chi -> muIPV_nd G Delta phi -> muIPV_nd G (chi :: Delta) phi.
Proof. exact (nd_weaken1 Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)). Qed.

Lemma ipv_from_nil : forall G Delta phi,
  Forall (wf_fm G) Delta -> muIPV_nd G [] phi -> muIPV_nd G Delta phi.
Proof. exact (nd_from_nil Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)). Qed.

Lemma ipv_iff_l : forall G Delta phi psi,
  muIPV_nd G Delta (FmIff phi psi) -> muIPV_nd G Delta phi -> muIPV_nd G Delta psi.
Proof. exact (nd_iff_l Intuitionistic (muPV_axiom Intuitionistic)). Qed.

Lemma ipv_iff_r : forall G Delta phi psi,
  muIPV_nd G Delta (FmIff phi psi) -> muIPV_nd G Delta psi -> muIPV_nd G Delta phi.
Proof. exact (nd_iff_r Intuitionistic (muPV_axiom Intuitionistic)). Qed.

Lemma ipv_eq_refl : forall G Delta sigma t,
  Forall (wf_fm G) Delta -> has_type G t sigma -> muIPV_nd G Delta (FmEq sigma t t).
Proof. exact (ND_EqI Intuitionistic (muPV_axiom Intuitionistic)). Qed.

Lemma ipv_weaken_closed : forall G chi,
  wf_ctx G = true -> fm_shift chi = chi -> muIPV_nd [] [] chi -> muIPV_nd G [] chi.
Proof.
  induction G as [| a G IH]; intros chi Hwf Hsh H.
  - exact H.
  - simpl in Hwf. apply andb_prop in Hwf. destruct Hwf as [Ha HG].
    pose proof (ND_Weak Intuitionistic (muPV_axiom Intuitionistic) G [] a chi Ha (IH chi HG Hsh H)) as Hw.
    simpl in Hw. rewrite Hsh in Hw. exact Hw.
Qed.

Lemma ipv_lift1_eq : forall G Delta s0 phi t0 psi,
  muIPV_prv [s0] phi ->
  is_closed s0 = true ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  has_type G t0 s0 ->
  fm_shift (FmForall s0 phi) = FmForall s0 phi ->
  fm_subst0 t0 phi = psi ->
  muIPV_nd G Delta psi.
Proof.
  intros G Delta s0 phi t0 psi Hprv Hs0 HG HDelta Ht0 Hsh Hpsi.
  rewrite <- Hpsi.
  apply ipv_from_nil; [exact HDelta |].
  eapply ND_ForallE; [exact Ht0 |].
  apply ipv_weaken_closed; [exact HG | exact Hsh |].
  apply ND_ForallI; [exact Hs0 | reflexivity | constructor |].
  apply prv_to_ipv; [constructor | exact Hprv].
Qed.

Lemma ipv_lift2_eq : forall G Delta s0 s1 phi t0 t1 psi,
  muIPV_prv [s0; s1] phi ->
  is_closed s0 = true ->
  is_closed s1 = true ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  has_type G t0 s0 ->
  has_type G t1 s1 ->
  fm_shift (FmForall s1 (FmForall s0 phi)) = FmForall s1 (FmForall s0 phi) ->
  fm_subst0 t0 (fm_subst (up_tm (scons t1 TmVar)) phi) = psi ->
  muIPV_nd G Delta psi.
Proof.
  intros G Delta s0 s1 phi t0 t1 psi Hprv Hs0 Hs1 HG HDelta Ht0 Ht1 Hsh Hpsi.
  rewrite <- Hpsi.
  apply ipv_from_nil; [exact HDelta |].
  eapply ND_ForallE with (t := t0); [exact Ht0 |].
  change (FmForall s0 (fm_subst (up_tm (scons t1 TmVar)) phi)) with (fm_subst0 t1 (FmForall s0 phi)).
  eapply ND_ForallE with (t := t1); [exact Ht1 |].
  apply ipv_weaken_closed; [exact HG | exact Hsh |].
  apply ND_ForallI; [exact Hs1 | reflexivity | constructor |].
  apply ND_ForallI; [exact Hs0 | simpl; rewrite Hs1; reflexivity | constructor |].
  apply prv_to_ipv; [constructor | exact Hprv].
Qed.

Lemma ipv_lift3_eq : forall G Delta s0 s1 s2 phi t0 t1 t2 psi,
  muIPV_prv [s0; s1; s2] phi ->
  is_closed s0 = true ->
  is_closed s1 = true ->
  is_closed s2 = true ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  has_type G t0 s0 ->
  has_type G t1 s1 ->
  has_type G t2 s2 ->
  fm_shift (FmForall s2 (FmForall s1 (FmForall s0 phi))) = FmForall s2 (FmForall s1 (FmForall s0 phi)) ->
  fm_subst0 t0 (fm_subst (up_tm (scons t1 TmVar)) (fm_subst (up_tm (up_tm (scons t2 TmVar))) phi)) = psi ->
  muIPV_nd G Delta psi.
Proof.
  intros G Delta s0 s1 s2 phi t0 t1 t2 psi Hprv Hs0 Hs1 Hs2 HG HDelta Ht0 Ht1 Ht2 Hsh Hpsi.
  rewrite <- Hpsi.
  apply ipv_from_nil; [exact HDelta |].
  eapply ND_ForallE with (t := t0); [exact Ht0 |].
  change (FmForall s0 (fm_subst (up_tm (scons t1 TmVar)) (fm_subst (up_tm (up_tm (scons t2 TmVar))) phi)))
    with (fm_subst0 t1 (FmForall s0 (fm_subst (up_tm (up_tm (scons t2 TmVar))) phi))).
  eapply ND_ForallE with (t := t1); [exact Ht1 |].
  change (FmForall s1 (FmForall s0 (fm_subst (up_tm (up_tm (scons t2 TmVar))) phi)))
    with (fm_subst0 t2 (FmForall s1 (FmForall s0 phi))).
  eapply ND_ForallE with (t := t2); [exact Ht2 |].
  apply ipv_weaken_closed; [exact HG | exact Hsh |].
  apply ND_ForallI; [exact Hs2 | reflexivity | constructor |].
  apply ND_ForallI; [exact Hs1 | simpl; rewrite Hs2; reflexivity | constructor |].
  apply ND_ForallI; [exact Hs0 | simpl; rewrite Hs1, Hs2; reflexivity | constructor |].
  apply prv_to_ipv; [constructor | exact Hprv].
Qed.

(* ========================================================================= *)
(* 4. Substructure & N1 arithmetic helpers                                   *)
(* ========================================================================= *)

Lemma ipv_sub_eq_l : forall G Delta sigma tau s1 s2 t,
  wf_ctx G = true ->
  is_closed sigma = true ->
  has_type G t tau ->
  muIPV_nd G Delta (FmEq sigma s1 s2) ->
  muIPV_nd G Delta (FmSub sigma tau s1 t) ->
  muIPV_nd G Delta (FmSub sigma tau s2 t).
Proof.
  intros G Delta sigma tau s1 s2 t HG Hcl Ht Heq Hsub.
  pose proof (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) G Delta sigma s1 s2
    (FmSub sigma tau (TmVar 0) (tm_shift t))) as HE.
  change (fm_subst0 s1 (FmSub sigma tau (TmVar 0) (tm_shift t)))
    with (FmSub sigma tau s1 (tm_subst0 s1 (tm_shift t))) in HE.
  change (fm_subst0 s2 (FmSub sigma tau (TmVar 0) (tm_shift t)))
    with (FmSub sigma tau s2 (tm_subst0 s2 (tm_shift t))) in HE.
  rewrite !tm_subst0_shift in HE.
  apply HE; [| exact Heq | exact Hsub].
  apply WF_Sub.
  - apply T_Var; [simpl; rewrite Hcl; exact HG | reflexivity].
  - apply has_type_weaken; [exact Hcl | exact Ht].
Qed.

Lemma ipv_sub_eq_r : forall G Delta sigma tau s t1 t2,
  wf_ctx G = true ->
  is_closed tau = true ->
  has_type G s sigma ->
  muIPV_nd G Delta (FmEq tau t1 t2) ->
  muIPV_nd G Delta (FmSub sigma tau s t1) ->
  muIPV_nd G Delta (FmSub sigma tau s t2).
Proof.
  intros G Delta sigma tau s t1 t2 HG Hcl Hs Heq Hsub.
  pose proof (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) G Delta tau t1 t2
    (FmSub sigma tau (tm_shift s) (TmVar 0))) as HE.
  change (fm_subst0 t1 (FmSub sigma tau (tm_shift s) (TmVar 0)))
    with (FmSub sigma tau (tm_subst0 t1 (tm_shift s)) t1) in HE.
  change (fm_subst0 t2 (FmSub sigma tau (tm_shift s) (TmVar 0)))
    with (FmSub sigma tau (tm_subst0 t2 (tm_shift s)) t2) in HE.
  rewrite !tm_subst0_shift in HE.
  apply HE; [| exact Heq | exact Hsub].
  apply WF_Sub.
  - apply has_type_weaken; [exact Hcl | exact Hs].
  - apply T_Var; [simpl; rewrite Hcl; exact HG | reflexivity].
Qed.

Lemma ipv_sub_trans : forall G Delta sigma rho tau x y z,
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G y rho ->
  has_type G z tau ->
  muIPV_nd G Delta (FmSub sigma rho x y) ->
  muIPV_nd G Delta (FmSub rho tau y z) ->
  muIPV_nd G Delta (FmSub sigma tau x z).
Proof.
  intros G Delta sigma rho tau x y z HDelta Hx Hy Hz Hxy Hyz.
  eapply ND_ImpE.
  - apply ipv_ax; [exact HDelta | exact (Ax_S5_Trans Intuitionistic G sigma rho tau x y z Hx Hy Hz)].
  - apply ND_AndI; assumption.
Qed.

Lemma ipv_sub_norm_mono : forall G Delta sigma tau x y,
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G y tau ->
  muIPV_nd G Delta (FmSub sigma tau x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm x) (TmNorm y)).
Proof.
  intros G Delta sigma tau x y HDelta Hx Hy Hxy.
  eapply ND_ImpE.
  - apply ipv_ax; [exact HDelta | exact (Ax_S5_NormMono Intuitionistic G sigma tau x y Hx Hy)].
  - exact Hxy.
Qed.

Lemma ipv_sub_tail_cons : forall G Delta a w,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  has_type G a TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 w (TmCons TyTwo a w)).
Proof.
  intros G Delta a w HG HDelta Ha Hw.
  eapply ipv_iff_r.
  - apply ipv_ax; [exact HDelta |].
    exact (Ax_S4 Intuitionistic G TyW2 (FList TyTwo) w (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w))
      eq_refl Hw (ht_cons_body _ _ _ Ha Hw)).
  - apply ND_OrI2.
    + apply WF_Eq; [exact Hw | apply ht_Cons; assumption].
    + eapply ipv_iff_r.
      * apply ipv_ax; [exact HDelta |].
        exact (Ax_S3_R Intuitionistic G TyW2 TyOne (TyProd TyTwo TyW2) w (TmPair a w)
          eq_refl Hw (T_Pair _ _ _ _ _ Ha Hw)).
      * apply ND_OrI2.
        -- simpl. apply WF_Bot; exact HG.
        -- eapply ipv_iff_r.
           ++ apply ipv_ax; [exact HDelta |].
              exact (Ax_S2 Intuitionistic G TyW2 TyTwo TyW2 w a w Hw Ha Hw).
           ++ apply ND_OrI2.
              ** apply WF_Or.
                 --- simpl. apply WF_Bot; exact HG.
                 --- apply WF_Sub; assumption.
              ** apply sub_refl_nd; [reflexivity | exact HDelta | exact Hw].
Qed.

Lemma ipv_norm_tail_le_cons : forall G Delta a w,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  has_type G a TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm (TmCons TyTwo a w))).
Proof.
  intros G Delta a w HG HDelta Ha Hw.
  eapply ipv_sub_norm_mono; [exact HDelta | exact Hw | apply ht_Cons; assumption |].
  apply ipv_sub_tail_cons; assumption.
Qed.

Lemma ipv_norm_nil_le_pair_nil : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo)))).
Proof.
  intros G Delta HG HDelta.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply ht_Nil; exact HG).
  eapply ipv_sub_norm_mono; [exact HDelta | exact Hnil | apply T_Pair; exact Hnil |].
  eapply ipv_iff_r.
  - apply ipv_ax; [exact HDelta | exact (Ax_S2 Intuitionistic G TyW2 TyW2 TyW2 (TmNil TyTwo) (TmNil TyTwo) (TmNil TyTwo) Hnil Hnil Hnil)].
  - apply ND_OrI2.
    + apply WF_Or; [simpl; apply WF_Bot; exact HG | apply WF_Sub; exact Hnil].
    + apply sub_refl_nd; [reflexivity | exact HDelta | exact Hnil].
Qed.

Lemma ipv_succ_cong : forall G Delta r1 r2,
  wf_ctx G = true ->
  has_type G r1 TyN1 ->
  has_type G r2 TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 r1 r2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc r1) (TmSucc r2)).
Proof.
  intros G Delta r1 r2 HG Hr1 Hr2 Heq.
  eapply (ipv_eq_cong G Delta TyN1 TyN1 (TmSucc (TmVar 0)) r1 r2).
  - apply ht_Succ. apply T_Var; [simpl; exact HG | reflexivity].
  - exact Heq.
Qed.

Lemma ipv_norm_cong : forall G Delta sigma t1 t2,
  wf_ctx G = true ->
  is_closed sigma = true ->
  muIPV_nd G Delta (FmEq sigma t1 t2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm t1) (TmNorm t2)).
Proof.
  intros G Delta sigma t1 t2 HG Hcl Heq.
  eapply (ipv_eq_cong G Delta sigma TyN1 (TmNorm (TmVar 0)) t1 t2).
  - eapply T_Norm. apply T_Var; [simpl; rewrite Hcl; exact HG | reflexivity].
  - exact Heq.
Qed.

Lemma ipv_add_cong_l : forall G Delta x1 x2 y,
  wf_ctx G = true ->
  has_type G y TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 x1 x2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd x1 y) (TmAdd x2 y)).
Proof.
  intros G Delta x1 x2 y HG Hy Heq.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmAdd (TmVar 0) (tm_shift y)) x1 x2) as HC.
  change (tm_subst0 x1 (TmAdd (TmVar 0) (tm_shift y)))
    with (TmAdd x1 (tm_subst0 x1 (tm_shift y))) in HC.
  change (tm_subst0 x2 (TmAdd (TmVar 0) (tm_shift y)))
    with (TmAdd x2 (tm_subst0 x2 (tm_shift y))) in HC.
  rewrite !tm_subst0_shift in HC.
  apply HC; [| exact Heq].
  apply T_Add; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_weaken; [reflexivity | exact Hy]].
Qed.

Lemma ipv_add_cong_r : forall G Delta x y1 y2,
  wf_ctx G = true ->
  has_type G x TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 y1 y2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd x y1) (TmAdd x y2)).
Proof.
  intros G Delta x y1 y2 HG Hx Heq.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmAdd (tm_shift x) (TmVar 0)) y1 y2) as HC.
  change (tm_subst0 y1 (TmAdd (tm_shift x) (TmVar 0)))
    with (TmAdd (tm_subst0 y1 (tm_shift x)) y1) in HC.
  change (tm_subst0 y2 (TmAdd (tm_shift x) (TmVar 0)))
    with (TmAdd (tm_subst0 y2 (tm_shift x)) y2) in HC.
  rewrite !tm_subst0_shift in HC.
  apply HC; [| exact Heq].
  apply T_Add; [apply has_type_weaken; [reflexivity | exact Hx] | apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Lemma ipv_succ_le_mono_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [apply WF_Sub; apply T_Var; reflexivity |].
  set (G := [TyN1; TyN1]).
  set (Delta := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]).
  assert (Hwf : wf_ctx G = true) by reflexivity.
  assert (HD : Forall (wf_fm G) Delta) by (constructor; [apply WF_Sub; apply T_Var; reflexivity | constructor]).
  assert (H0 : has_type G (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (H1 : has_type G (TmVar 1) TyN1) by (apply T_Var; reflexivity).
  assert (Hone : has_type G (TmSucc TmZeroN1) TyN1) by (apply ht_Succ; apply ht_ZeroN1; exact Hwf).
  assert (Hhyp : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))).
  { apply ND_Hyp; [exact Hwf | exact HD | left; reflexivity]. }
  assert (Hadd_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmAdd (TmSucc TmZeroN1) (TmVar 1)))).
  { eapply ND_ImpE; [| exact Hhyp].
    eapply ipv_lift3_eq; [exact add_le_mono_l_prv | reflexivity | reflexivity | reflexivity | exact Hwf | exact HD | exact Hone | exact H0 | exact H1 | reflexivity | reflexivity]. }
  assert (Heq0 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmSucc (TmVar 0)))).
  { eapply ipv_eq_trans.
    - apply ipv_ax; [exact HD | exact (Ax_N1_AddSucc Intuitionistic G TmZeroN1 (TmVar 0) (ht_ZeroN1 G Hwf) H0)].
    - apply ipv_succ_cong; [exact Hwf | apply T_Add; [apply ht_ZeroN1; exact Hwf | exact H0] | exact H0 |].
      apply ipv_ax; [exact HD | exact (Ax_N1_AddZero Intuitionistic G (TmVar 0) H0)]. }
  assert (Heq1 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 1)) (TmSucc (TmVar 1)))).
  { eapply ipv_eq_trans.
    - apply ipv_ax; [exact HD | exact (Ax_N1_AddSucc Intuitionistic G TmZeroN1 (TmVar 1) (ht_ZeroN1 G Hwf) H1)].
    - apply ipv_succ_cong; [exact Hwf | apply T_Add; [apply ht_ZeroN1; exact Hwf | exact H1] | exact H1 |].
      apply ipv_ax; [exact HD | exact (Ax_N1_AddZero Intuitionistic G (TmVar 1) H1)]. }
  eapply ipv_sub_eq_r; [exact Hwf | reflexivity | apply ht_Succ; exact H0 | exact Heq1 |].
  eapply ipv_sub_eq_l; [exact Hwf | reflexivity | apply T_Add; [exact Hone | exact H1] | exact Heq0 | exact Hadd_le].
Qed.

(* ========================================================================= *)
(* 5. Bit negation norm lemma                                                *)
(* ========================================================================= *)

Lemma neg_bit_norm_prv :
  muIPV_prv [TyTwo] (FmEq TyN1 (TmNorm (neg_bit (TmVar 0))) (TmNorm (TmVar 0))).
Proof.
  apply ipv_to_prv.
  assert (Hwf0 : wf_ctx [TyTwo] = true) by reflexivity.
  assert (Hb0 : has_type [TyTwo] (TmVar 0) TyTwo) by (apply T_Var; reflexivity).
  eapply ND_OrE.
  - apply ipv_ax; [constructor | exact (Ax_D3_Exhaust Intuitionistic [TyTwo] TyOne TyOne (TmVar 0) Hb0)].
  - (* Inl branch *)
    eapply ND_ExistsE.
    + apply WF_Eq; [eapply T_Norm; apply ht_neg_bit; [exact Hwf0 | exact Hb0] | eapply T_Norm; exact Hb0].
    + apply ND_Hyp; [exact Hwf0 | | left; reflexivity].
      constructor; [| constructor].
      apply WF_Exists; [reflexivity |]. simpl.
      apply WF_And; [apply WF_Sub | apply WF_Eq]; try (apply T_Var; reflexivity);
        apply T_Inl; [reflexivity | apply T_Var; reflexivity].
    + simpl.
      set (G := [TyOne; TyTwo]).
      set (Delta := [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
                           (FmEq TyTwo (TmVar 1) (TmInl TyOne TyOne (TmVar 0)))]).
      assert (HG : wf_ctx G = true) by reflexivity.
      assert (HD : Forall (wf_fm G) Delta).
      { constructor; [| constructor].
        apply WF_And; [apply WF_Sub | apply WF_Eq]; try (apply T_Var; reflexivity);
          apply T_Inl; [reflexivity | apply T_Var; reflexivity]. }
      eapply ND_WeakHyp with (Delta1 := Delta).
      { constructor.
        - apply WF_And; [apply WF_Sub | apply WF_Eq]; try (apply T_Var; reflexivity);
            apply T_Inl; [reflexivity | apply T_Var; reflexivity].
        - constructor; [| constructor].
          apply WF_Exists; [reflexivity |]. simpl.
          apply WF_And; [apply WF_Sub | apply WF_Eq]; try (apply T_Var; reflexivity);
            apply T_Inl; [reflexivity | apply T_Var; reflexivity]. }
      { intros psi [<- | []]; left; reflexivity. }
      assert (Hv0 : has_type G (TmVar 0) TyOne) by (apply T_Var; reflexivity).
      assert (Hv1 : has_type G (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
      assert (Heq_v1_inl : muIPV_nd G Delta (FmEq TyTwo (TmVar 1) (TmInl TyOne TyOne (TmVar 0)))).
      { eapply ND_AndE2. apply ND_Hyp; [exact HG | exact HD | left; reflexivity]. }
      assert (Heq_v0_u : muIPV_nd G Delta (FmEq TyOne (TmVar 0) TmUnit)).
      { apply ipv_ax; [exact HD | exact (Ax_D1_One Intuitionistic G (TmVar 0) Hv0)]. }
      assert (Heq_inl_ff : muIPV_nd G Delta (FmEq TyTwo (TmInl TyOne TyOne (TmVar 0)) TmFF)).
      { eapply (ipv_eq_cong G Delta TyOne TyTwo (TmInl TyOne TyOne (TmVar 0)) (TmVar 0) TmUnit).
        - apply T_Inl; [reflexivity | apply T_Var; reflexivity].
        - exact Heq_v0_u. }
      assert (Heq_v1_ff : muIPV_nd G Delta (FmEq TyTwo (TmVar 1) TmFF)).
      { eapply ipv_eq_trans; [exact Heq_v1_inl | exact Heq_inl_ff]. }
      assert (Heq_neg_v1_ff : muIPV_nd G Delta (FmEq TyN1 (TmNorm (neg_bit (TmVar 1))) (TmNorm (neg_bit TmFF)))).
      { apply ipv_norm_cong; [exact HG | reflexivity |].
        eapply (ipv_eq_cong G Delta TyTwo TyTwo (neg_bit (TmVar 0)) (TmVar 1) TmFF).
        - apply ht_neg_bit; [reflexivity | apply T_Var; reflexivity].
        - exact Heq_v1_ff. }
      assert (Heq_neg_ff_tt : muIPV_nd G Delta (FmEq TyN1 (TmNorm (neg_bit TmFF)) (TmNorm TmTT))).
      { apply ipv_norm_cong; [exact HG | reflexivity |].
        apply ipv_ax; [exact HD |].
        exact (Ax_D3_BetaL Intuitionistic G TyOne TyOne TyTwo TmUnit TmTT TmFF eq_refl
          (T_Unit G HG) (ht_TT (TyOne :: G) eq_refl) (ht_FF (TyOne :: G) eq_refl)). }
      assert (Heq_norm_tt_ff : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmTT) (TmNorm TmFF))).
      { eapply ipv_eq_trans.
        - apply ipv_ax; [exact HD | exact (Ax_N2_Inr Intuitionistic G TyOne TyOne TmUnit eq_refl (T_Unit G HG))].
        - apply ipv_eq_sym.
          apply ipv_ax; [exact HD | exact (Ax_N2_Inl Intuitionistic G TyOne TyOne TmUnit eq_refl (T_Unit G HG))]. }
      assert (Heq_norm_ff_v1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmFF) (TmNorm (TmVar 1)))).
      { apply ipv_norm_cong; [exact HG | reflexivity | apply ipv_eq_sym; exact Heq_v1_ff]. }
      eapply ipv_eq_trans; [exact Heq_neg_v1_ff |].
      eapply ipv_eq_trans; [exact Heq_neg_ff_tt |].
      eapply ipv_eq_trans; [exact Heq_norm_tt_ff | exact Heq_norm_ff_v1].
  - (* Inr branch *)
    eapply ND_ExistsE.
    + apply WF_Eq; [eapply T_Norm; apply ht_neg_bit; [exact Hwf0 | exact Hb0] | eapply T_Norm; exact Hb0].
    + apply ND_Hyp; [exact Hwf0 | | left; reflexivity].
      constructor; [| constructor].
      apply WF_Exists; [reflexivity |]. simpl.
      apply WF_And; [apply WF_Sub | apply WF_Eq]; try (apply T_Var; reflexivity);
        apply T_Inr; [reflexivity | apply T_Var; reflexivity].
    + simpl.
      set (G := [TyOne; TyTwo]).
      set (Delta := [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
                           (FmEq TyTwo (TmVar 1) (TmInr TyOne TyOne (TmVar 0)))]).
      assert (HG : wf_ctx G = true) by reflexivity.
      assert (HD : Forall (wf_fm G) Delta).
      { constructor; [| constructor].
        apply WF_And; [apply WF_Sub | apply WF_Eq]; try (apply T_Var; reflexivity);
          apply T_Inr; [reflexivity | apply T_Var; reflexivity]. }
      eapply ND_WeakHyp with (Delta1 := Delta).
      { constructor.
        - apply WF_And; [apply WF_Sub | apply WF_Eq]; try (apply T_Var; reflexivity);
            apply T_Inr; [reflexivity | apply T_Var; reflexivity].
        - constructor; [| constructor].
          apply WF_Exists; [reflexivity |]. simpl.
          apply WF_And; [apply WF_Sub | apply WF_Eq]; try (apply T_Var; reflexivity);
            apply T_Inr; [reflexivity | apply T_Var; reflexivity]. }
      { intros psi [<- | []]; left; reflexivity. }
      assert (Hv0 : has_type G (TmVar 0) TyOne) by (apply T_Var; reflexivity).
      assert (Hv1 : has_type G (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
      assert (Heq_v1_inr : muIPV_nd G Delta (FmEq TyTwo (TmVar 1) (TmInr TyOne TyOne (TmVar 0)))).
      { eapply ND_AndE2. apply ND_Hyp; [exact HG | exact HD | left; reflexivity]. }
      assert (Heq_v0_u : muIPV_nd G Delta (FmEq TyOne (TmVar 0) TmUnit)).
      { apply ipv_ax; [exact HD | exact (Ax_D1_One Intuitionistic G (TmVar 0) Hv0)]. }
      assert (Heq_inr_tt : muIPV_nd G Delta (FmEq TyTwo (TmInr TyOne TyOne (TmVar 0)) TmTT)).
      { eapply (ipv_eq_cong G Delta TyOne TyTwo (TmInr TyOne TyOne (TmVar 0)) (TmVar 0) TmUnit).
        - apply T_Inr; [reflexivity | apply T_Var; reflexivity].
        - exact Heq_v0_u. }
      assert (Heq_v1_tt : muIPV_nd G Delta (FmEq TyTwo (TmVar 1) TmTT)).
      { eapply ipv_eq_trans; [exact Heq_v1_inr | exact Heq_inr_tt]. }
      assert (Heq_neg_v1_tt : muIPV_nd G Delta (FmEq TyN1 (TmNorm (neg_bit (TmVar 1))) (TmNorm (neg_bit TmTT)))).
      { apply ipv_norm_cong; [exact HG | reflexivity |].
        eapply (ipv_eq_cong G Delta TyTwo TyTwo (neg_bit (TmVar 0)) (TmVar 1) TmTT).
        - apply ht_neg_bit; [reflexivity | apply T_Var; reflexivity].
        - exact Heq_v1_tt. }
      assert (Heq_neg_tt_ff : muIPV_nd G Delta (FmEq TyN1 (TmNorm (neg_bit TmTT)) (TmNorm TmFF))).
      { apply ipv_norm_cong; [exact HG | reflexivity |].
        apply ipv_ax; [exact HD |].
        exact (Ax_D3_BetaR Intuitionistic G TyOne TyOne TyTwo TmUnit TmTT TmFF eq_refl
          (T_Unit G HG) (ht_TT (TyOne :: G) eq_refl) (ht_FF (TyOne :: G) eq_refl)). }
      assert (Heq_norm_ff_tt : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmFF) (TmNorm TmTT))).
      { eapply ipv_eq_trans.
        - apply ipv_ax; [exact HD | exact (Ax_N2_Inl Intuitionistic G TyOne TyOne TmUnit eq_refl (T_Unit G HG))].
        - apply ipv_eq_sym.
          apply ipv_ax; [exact HD | exact (Ax_N2_Inr Intuitionistic G TyOne TyOne TmUnit eq_refl (T_Unit G HG))]. }
      assert (Heq_norm_tt_v1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmTT) (TmNorm (TmVar 1)))).
      { apply ipv_norm_cong; [exact HG | reflexivity | apply ipv_eq_sym; exact Heq_v1_tt]. }
      eapply ipv_eq_trans; [exact Heq_neg_v1_tt |].
      eapply ipv_eq_trans; [exact Heq_neg_tt_ff |].
      eapply ipv_eq_trans; [exact Heq_norm_ff_tt | exact Heq_norm_tt_v1].
Qed.

(* ========================================================================= *)
(* 6. Stage 1: neg_bits candidate evaluation & bound-independence induction  *)
(* ========================================================================= *)

Lemma neg_bits_cand_nil_nd : forall G Delta rho_b b,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  muIPV_nd G Delta
    (FmEq TyW2
      (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_step b)
      (TmNil TyTwo)).
Proof.
  intros G Delta rho_b b HG HDelta Hb.
  unfold iter_step_cand.
  change (tm_ren (up_ren S) neg_step) with neg_step.
  set (iter_branch := TmIter (FList TyTwo) TyW2 (TmVar 0) neg_step (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) iter_branch TyW2).
  { eapply T_Iter; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity] | apply ht_neg_step; simpl; exact HG |].
    apply has_type_weaken; [reflexivity | exact Hb]. }
  assert (Htb : has_type_branches G [TyW2] [TyW2] [iter_branch]) by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
  assert (Hmap_one : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [iter_branch]) TmUnit)).
  { apply ipv_ax; [exact HDelta |].
    exact (Ax_D5_One Intuitionistic G [TyW2] [TyW2] [iter_branch] HG eq_refl eq_refl eq_refl Htb). }
  assert (Hmap_inl : muIPV_nd G Delta
    (FmEq (unfold_mu (FList TyTwo))
      (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [iter_branch])
      (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
  { eapply ipv_eq_trans.
    - apply ipv_ax; [exact HDelta |].
      exact (Ax_D5_SumL Intuitionistic G TyOne (TyProd TyTwo (TyVar 0)) [TyW2] [TyW2] [iter_branch] TmUnit
        HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Unit G HG)).
    - eapply (ipv_eq_cong G Delta TyOne (unfold_mu (FList TyTwo))
        (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)) (TmMap TyOne TmUnit [iter_branch]) TmUnit).
      + apply T_Inl; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]].
      + exact Hmap_one. }
  eapply ipv_eq_trans.
  - eapply (ipv_eq_cong G Delta (unfold_mu (FList TyTwo)) TyW2 neg_step
      (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [iter_branch])
      (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)).
    + exact (ht_neg_step G HG).
    - exact Hmap_inl.
  - simpl. apply ipv_ax; [exact HDelta |].
    eapply Ax_D3_BetaL; [reflexivity | apply T_Unit; exact HG | apply ht_Nil; simpl; exact HG |].
    apply ht_Cons; [apply ht_neg_bit; [simpl; exact HG | apply T_Fst with (tau := TyW2); apply T_Var; [simpl; exact HG | reflexivity]] | apply T_Snd with (sigma := TyTwo); apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Lemma neg_bits_cand_cons_nd : forall G Delta rho_b b a w,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  has_type G a TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2
      (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) neg_step b)
      (TmCons TyTwo (neg_bit a) (neg_bits_B b w))).
Proof.
  intros G Delta rho_b b a w HG HDelta Hb Ha Hw.
  unfold iter_step_cand.
  change (tm_ren (up_ren S) neg_step) with neg_step.
  set (iter_branch := TmIter (FList TyTwo) TyW2 (TmVar 0) neg_step (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) iter_branch TyW2).
  { eapply T_Iter; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity] | apply ht_neg_step; simpl; exact HG |].
    apply has_type_weaken; [reflexivity | exact Hb]. }
  assert (Htb : has_type_branches G [TyW2] [TyW2] [iter_branch]) by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
  assert (Hmap_two : muIPV_nd G Delta (FmEq TyTwo (TmMap TyTwo a [iter_branch]) a)).
  { exact (map_TyTwo_id_nd G Delta TyW2 TyW2 iter_branch a eq_refl eq_refl HDelta Htb Ha). }
  assert (Hmap_var : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) w [iter_branch]) (neg_bits_B b w))).
  { pose proof (ipv_ax G Delta _ HDelta
      (Ax_D5_Var Intuitionistic G [TyW2] [TyW2] [iter_branch] 0 TyW2 TyW2 iter_branch w
        HG eq_refl eq_refl eq_refl Htb eq_refl eq_refl eq_refl Hw)) as Hv.
    change (tm_subst0 w iter_branch) with (TmIter (FList TyTwo) TyW2 w neg_step (tm_subst0 w (tm_shift b))) in Hv.
    rewrite tm_subst0_shift in Hv. exact Hv. }
  assert (Hmap_pair : muIPV_nd G Delta
    (FmEq (TyProd TyTwo TyW2)
      (TmMap (TyProd TyTwo (TyVar 0)) (TmPair a w) [iter_branch])
      (TmPair a (neg_bits_B b w)))).
  { eapply ipv_eq_trans.
    - apply ipv_ax; [exact HDelta |].
      exact (Ax_D5_Prod Intuitionistic G TyTwo (TyVar 0) [TyW2] [TyW2] [iter_branch] a w
        HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb Ha Hw).
    - eapply ipv_eq_trans.
      + pose proof (ipv_eq_cong G Delta TyTwo (TyProd TyTwo TyW2)
          (TmPair (TmVar 0) (tm_shift (TmMap (TyVar 0) w [iter_branch])))
          (TmMap TyTwo a [iter_branch]) a) as HP1.
        change (tm_subst0 (TmMap TyTwo a [iter_branch]) (TmPair (TmVar 0) (tm_shift (TmMap (TyVar 0) w [iter_branch]))))
          with (TmPair (TmMap TyTwo a [iter_branch]) (tm_subst0 (TmMap TyTwo a [iter_branch]) (tm_shift (TmMap (TyVar 0) w [iter_branch])))) in HP1.
        change (tm_subst0 a (TmPair (TmVar 0) (tm_shift (TmMap (TyVar 0) w [iter_branch]))))
          with (TmPair a (tm_subst0 a (tm_shift (TmMap (TyVar 0) w [iter_branch])))) in HP1.
        rewrite !tm_subst0_shift in HP1.
        apply HP1; [| exact Hmap_two].
        apply T_Pair; [apply T_Var; [simpl; exact HG | reflexivity] |].
        apply has_type_weaken; [reflexivity |].
        eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]); [exact HG | reflexivity | reflexivity | reflexivity | reflexivity | exact Hw | exact Htb].
      + pose proof (ipv_eq_cong G Delta TyW2 (TyProd TyTwo TyW2)
          (TmPair (tm_shift a) (TmVar 0)) (TmMap (TyVar 0) w [iter_branch]) (neg_bits_B b w)) as HP2.
        change (tm_subst0 (TmMap (TyVar 0) w [iter_branch]) (TmPair (tm_shift a) (TmVar 0)))
          with (TmPair (tm_subst0 (TmMap (TyVar 0) w [iter_branch]) (tm_shift a)) (TmMap (TyVar 0) w [iter_branch])) in HP2.
        change (tm_subst0 (neg_bits_B b w) (TmPair (tm_shift a) (TmVar 0)))
          with (TmPair (tm_subst0 (neg_bits_B b w) (tm_shift a)) (neg_bits_B b w)) in HP2.
        rewrite !tm_subst0_shift in HP2.
        apply HP2; [| exact Hmap_var].
        apply T_Pair; [apply has_type_weaken; [reflexivity | exact Ha] | apply T_Var; [simpl; exact HG | reflexivity]]. }
  assert (Hmap_inr : muIPV_nd G Delta
    (FmEq (unfold_mu (FList TyTwo))
      (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) [iter_branch])
      (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a (neg_bits_B b w))))).
  { eapply ipv_eq_trans.
    - apply ipv_ax; [exact HDelta |].
      exact (Ax_D5_SumR Intuitionistic G TyOne (TyProd TyTwo (TyVar 0)) [TyW2] [TyW2] [iter_branch] (TmPair a w)
        HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Pair _ _ _ _ _ Ha Hw)).
    - eapply (ipv_eq_cong G Delta (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo))
        (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))
        (TmMap (TyProd TyTwo (TyVar 0)) (TmPair a w) [iter_branch])
        (TmPair a (neg_bits_B b w))).
      + apply T_Inr; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]].
      + exact Hmap_pair. }
  eapply ipv_eq_trans.
  - eapply (ipv_eq_cong G Delta (unfold_mu (FList TyTwo)) TyW2 neg_step
      (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) [iter_branch])
      (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a (neg_bits_B b w)))).
    + exact (ht_neg_step G HG).
    - exact Hmap_inr.
  - simpl.
    set (r := neg_bits_B b w).
    assert (Hr : has_type G r TyW2) by (eapply ht_neg_bits_B; eassumption).
    eapply ipv_eq_trans.
    + apply ipv_ax; [exact HDelta |].
      eapply Ax_D3_BetaR; [reflexivity | exact (T_Pair _ _ _ _ _ Ha Hr) | apply ht_Nil; simpl; exact HG |].
      apply ht_Cons; [apply ht_neg_bit; [simpl; exact HG | apply T_Fst with (tau := TyW2); apply T_Var; [simpl; exact HG | reflexivity]] | apply T_Snd with (sigma := TyTwo); apply T_Var; [simpl; exact HG | reflexivity]].
    + simpl. apply ipv_cons_cong_nd.
      * eapply (ipv_eq_cong G Delta TyTwo TyTwo (neg_bit (TmVar 0)) (TmFst (TmPair a r)) a).
        -- apply ht_neg_bit; [simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity]].
        -- apply ipv_ax; [exact HDelta | exact (Ax_D2_Fst Intuitionistic G TyTwo TyW2 a r Ha Hr)].
      * apply ipv_ax; [exact HDelta | exact (Ax_D2_Snd Intuitionistic G TyTwo TyW2 a r Ha Hr)].
Qed.

Definition phi_neg : fm :=
  FmImp
    (FmAnd
      (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
      (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
    (FmAnd
      (FmEq TyW2 (neg_bits_B (TmVar 1) (TmVar 0)) (neg_bits_B (TmVar 2) (TmVar 0)))
      (FmSub TyN1 TyN1 (TmNorm (neg_bits_B (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))).

Lemma neg_bits_B_spec_prv :
  muIPV_prv [TyW2; TyW2] (FmForall TyW2 phi_neg).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TyW2]).
  assert (HG : wf_ctx G = true) by reflexivity.
  assert (Hwf_phi : wf_fm (TyW2 :: G) phi_neg).
  { unfold phi_neg.
    repeat (apply WF_Imp || apply WF_And || apply WF_Sub || apply WF_Eq || eapply T_Norm
      || (eapply ht_neg_bits_B; [reflexivity | |]) || (apply T_Var; reflexivity)). }
  assert (Hd0_phi : is_Delta0 phi_neg).
  { unfold phi_neg. repeat constructor. }
  eapply ND_ImpE.
  - apply prv_to_ipv; [constructor |].
    exact (lemma_3_8_b_list_ind G TyTwo phi_neg eq_refl Hwf_phi Hd0_phi).
  - apply ND_AndI.
    + (* Base case: x = TmNil TyTwo *)
      simpl.
      apply ND_ImpI.
      { apply WF_And; apply WF_Sub; eapply T_Norm;
          [apply ht_Nil; reflexivity | apply T_Var; reflexivity | apply ht_Nil; reflexivity | apply T_Var; reflexivity]. }
      set (Delta := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0)))
                           (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 1)))]).
      assert (HD : Forall (wf_fm G) Delta).
      { constructor; [| constructor].
        apply WF_And; apply WF_Sub; eapply T_Norm;
          [apply ht_Nil; reflexivity | apply T_Var; reflexivity | apply ht_Nil; reflexivity | apply T_Var; reflexivity]. }
      assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply ht_Nil; exact HG).
      assert (Hv0 : has_type G (TmVar 0) TyW2) by (apply T_Var; reflexivity).
      assert (Hv1 : has_type G (TmVar 1) TyW2) by (apply T_Var; reflexivity).
      assert (Hle0 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0)))).
      { eapply ND_AndE1. apply ND_Hyp; [exact HG | exact HD | left; reflexivity]. }
      assert (Hle1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 1)))).
      { eapply ND_AndE2. apply ND_Hyp; [exact HG | exact HD | left; reflexivity]. }
      assert (Hcand0 : muIPV_nd G Delta
        (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_step (TmVar 0)) (TmNil TyTwo))).
      { eapply neg_bits_cand_nil_nd; [exact HG | exact HD | exact Hv0]. }
      assert (Hcand1 : muIPV_nd G Delta
        (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_step (TmVar 1)) (TmNil TyTwo))).
      { eapply neg_bits_cand_nil_nd; [exact HG | exact HD | exact Hv1]. }
      assert (Heq0 : muIPV_nd G Delta (FmEq TyW2 (neg_bits_B (TmVar 0) (TmNil TyTwo)) (TmNil TyTwo))).
      { eapply ipv_eq_trans; [| exact Hcand0].
        eapply ND_ImpE.
        - apply ipv_ax; [exact HD | exact (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_step (TmVar 0) eq_refl eq_refl (ht_nil_body G HG) (ht_neg_step G HG) Hv0)].
        - eapply ipv_sub_eq_l; [exact HG | reflexivity | eapply T_Norm; exact Hv0 | | exact Hle0].
          apply ipv_norm_cong; [exact HG | reflexivity | apply ipv_eq_sym; exact Hcand0]. }
      assert (Heq1 : muIPV_nd G Delta (FmEq TyW2 (neg_bits_B (TmVar 1) (TmNil TyTwo)) (TmNil TyTwo))).
      { eapply ipv_eq_trans; [| exact Hcand1].
        eapply ND_ImpE.
        - apply ipv_ax; [exact HD | exact (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_step (TmVar 1) eq_refl eq_refl (ht_nil_body G HG) (ht_neg_step G HG) Hv1)].
        - eapply ipv_sub_eq_l; [exact HG | reflexivity | eapply T_Norm; exact Hv1 | | exact Hle1].
          apply ipv_norm_cong; [exact HG | reflexivity | apply ipv_eq_sym; exact Hcand1]. }
      apply ND_AndI.
      * eapply ipv_eq_trans; [exact Heq0 | apply ipv_eq_sym; exact Heq1].
      * eapply ipv_sub_eq_l; [exact HG | reflexivity | eapply T_Norm; exact Hnil | |].
        -- apply ipv_norm_cong; [exact HG | reflexivity | apply ipv_eq_sym; exact Heq0].
        -- apply sub_refl_nd; [reflexivity | exact HD | eapply T_Norm; exact Hnil].
    + (* Step case *)
      apply ND_ForallI; [reflexivity | exact HG | constructor |].
      apply ND_ForallI; [reflexivity | reflexivity | constructor |].
      simpl.
      set (Gs := [TyW2; TyTwo; TyW2; TyW2]).
      assert (HGs : wf_ctx Gs = true) by reflexivity.
      set (x' := TmVar 0).
      set (a := TmVar 1).
      set (B1 := TmVar 2).
      set (B2 := TmVar 3).
      set (cx := TmCons TyTwo a x').
      assert (Hx' : has_type Gs x' TyW2) by (apply T_Var; reflexivity).
      assert (Ha : has_type Gs a TyTwo) by (apply T_Var; reflexivity).
      assert (HB1 : has_type Gs B1 TyW2) by (apply T_Var; reflexivity).
      assert (HB2 : has_type Gs B2 TyW2) by (apply T_Var; reflexivity).
      assert (Hcx : has_type Gs cx TyW2) by (apply ht_Cons; assumption).
      set (IH_fm := FmImp
        (FmAnd (FmSub TyN1 TyN1 (TmNorm x') (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm x') (TmNorm B2)))
        (FmAnd (FmEq TyW2 (neg_bits_B B1 x') (neg_bits_B B2 x')) (FmSub TyN1 TyN1 (TmNorm (neg_bits_B B1 x')) (TmNorm x')))).
      set (H_fm := FmAnd (FmSub TyN1 TyN1 (TmNorm cx) (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm cx) (TmNorm B2))).
      assert (Hwf_IH : wf_fm Gs IH_fm).
      { unfold IH_fm.
        repeat (apply WF_Imp || apply WF_And || apply WF_Sub || apply WF_Eq || eapply T_Norm
          || (eapply ht_neg_bits_B; [exact HGs | |]) || assumption). }
      assert (Hwf_H : wf_fm Gs H_fm).
      { apply WF_And; apply WF_Sub; eapply T_Norm; assumption. }
      apply ND_ImpI; [exact Hwf_IH |].
      apply ND_ImpI; [exact Hwf_H |].
      set (Delta := [H_fm; IH_fm]).
      assert (HD : Forall (wf_fm Gs) Delta) by (constructor; [exact Hwf_H | constructor; [exact Hwf_IH | constructor]]).
      assert (Hle_cx_B1 : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm cx) (TmNorm B1))).
      { eapply ND_AndE1. apply ND_Hyp; [exact HGs | exact HD | left; reflexivity]. }
      assert (Hle_cx_B2 : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm cx) (TmNorm B2))).
      { eapply ND_AndE2. apply ND_Hyp; [exact HGs | exact HD | left; reflexivity]. }
      assert (Hle_x'_cx : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm x') (TmNorm cx))).
      { apply ipv_norm_tail_le_cons; assumption. }
      assert (Hle_x'_B1 : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm x') (TmNorm B1))).
      { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hx' | eapply T_Norm; exact Hcx | eapply T_Norm; exact HB1 | exact Hle_x'_cx | exact Hle_cx_B1]. }
      assert (Hle_x'_B2 : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm x') (TmNorm B2))).
      { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hx' | eapply T_Norm; exact Hcx | eapply T_Norm; exact HB2 | exact Hle_x'_cx | exact Hle_cx_B2]. }
      assert (HIH : muIPV_nd Gs Delta (FmAnd (FmEq TyW2 (neg_bits_B B1 x') (neg_bits_B B2 x')) (FmSub TyN1 TyN1 (TmNorm (neg_bits_B B1 x')) (TmNorm x')))).
      { eapply ND_ImpE.
        - apply ND_Hyp; [exact HGs | exact HD | right; left; reflexivity].
        - apply ND_AndI; assumption. }
      set (r1 := neg_bits_B B1 x').
      set (r2 := neg_bits_B B2 x').
      assert (Hr1 : has_type Gs r1 TyW2) by (eapply ht_neg_bits_B; [exact HGs | exact HB1 | exact Hx']).
      assert (Hr2 : has_type Gs r2 TyW2) by (eapply ht_neg_bits_B; [exact HGs | exact HB2 | exact Hx']).
      assert (Heq_r1_r2 : muIPV_nd Gs Delta (FmEq TyW2 r1 r2)) by (eapply ND_AndE1; exact HIH).
      assert (Hle_r1_x' : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm r1) (TmNorm x'))) by (eapply ND_AndE2; exact HIH).
      assert (Hle_r2_x' : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm r2) (TmNorm x'))).
      { eapply ipv_sub_eq_l; [exact HGs | reflexivity | eapply T_Norm; exact Hx' | | exact Hle_r1_x'].
        apply ipv_norm_cong; [exact HGs | reflexivity | exact Heq_r1_r2]. }
      (* Show |TmCons (neg_bit a) r1| <= |cx| *)
      set (na := TmNorm a).
      set (nna := TmNorm (neg_bit a)).
      set (nr1 := TmNorm r1).
      set (nx' := TmNorm x').
      assert (Hna : has_type Gs na TyN1) by (eapply T_Norm; exact Ha).
      assert (Hnna : has_type Gs nna TyN1) by (eapply T_Norm; apply ht_neg_bit; [exact HGs | exact Ha]).
      assert (Hnr1 : has_type Gs nr1 TyN1) by (eapply T_Norm; exact Hr1).
      assert (Hnx' : has_type Gs nx' TyN1) by (eapply T_Norm; exact Hx').
      assert (Heq_nna_na : muIPV_nd Gs Delta (FmEq TyN1 nna na)).
      { eapply ipv_lift1_eq; [exact neg_bit_norm_prv | reflexivity | exact HGs | exact HD | exact Ha | reflexivity | reflexivity]. }
      assert (Hadd_le1 : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmAdd na nr1) (TmAdd na nx'))).
      { eapply ND_ImpE; [| exact Hle_r1_x'].
        eapply ipv_lift3_eq; [exact add_le_mono_l_prv | reflexivity | reflexivity | reflexivity | exact HGs | exact HD | exact Hna | exact Hnr1 | exact Hnx' | reflexivity | reflexivity]. }
      assert (Hadd_eq : muIPV_nd Gs Delta (FmEq TyN1 (TmAdd nna nr1) (TmAdd na nr1))).
      { apply ipv_add_cong_l; [exact HGs | exact Hnr1 | exact Heq_nna_na]. }
      assert (Hadd_le : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmAdd nna nr1) (TmAdd na nx'))).
      { eapply ipv_sub_eq_l; [exact HGs | reflexivity | apply T_Add; assumption | apply ipv_eq_sym; exact Hadd_eq | exact Hadd_le1]. }
      assert (Hs1_le : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmSucc (TmAdd nna nr1)) (TmSucc (TmAdd na nx')))).
      { eapply ND_ImpE; [| exact Hadd_le].
        eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HGs | exact HD | exact (T_Add _ _ _ Hnna Hnr1) | exact (T_Add _ _ _ Hna Hnx') | reflexivity | reflexivity]. }
      assert (Hs2_le : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmAdd nna nr1))) (TmSucc (TmSucc (TmAdd na nx'))))).
      { eapply ND_ImpE; [| exact Hs1_le].
        eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HGs | exact HD | exact (ht_Succ _ _ (T_Add _ _ _ Hnna Hnr1)) | exact (ht_Succ _ _ (T_Add _ _ _ Hna Hnx')) | reflexivity | reflexivity]. }
      assert (Hs3_le : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmSucc (TmAdd nna nr1)))) (TmSucc (TmSucc (TmSucc (TmAdd na nx')))))).
      { eapply ND_ImpE; [| exact Hs2_le].
        eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HGs | exact HD | exact (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hnna Hnr1))) | exact (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna Hnx'))) | reflexivity | reflexivity]. }
      set (c1_val := TmCons TyTwo (neg_bit a) r1).
      set (c2_val := TmCons TyTwo (neg_bit a) r2).
      assert (Hc1 : has_type Gs c1_val TyW2) by (apply ht_Cons; [apply ht_neg_bit; [exact HGs | exact Ha] | exact Hr1]).
      assert (Hc2 : has_type Gs c2_val TyW2) by (apply ht_Cons; [apply ht_neg_bit; [exact HGs | exact Ha] | exact Hr2]).
      assert (Hnorm_c1_le_cx : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm c1_val) (TmNorm cx))).
      { eapply ipv_sub_eq_r; [exact HGs | reflexivity | eapply T_Norm; exact Hc1 | |].
        - apply ipv_eq_sym. apply norm_Cons_eq_nd; [exact HD | exact Ha | exact Hx'].
        - eapply ipv_sub_eq_l; [exact HGs | reflexivity | apply ht_Succ, ht_Succ, ht_Succ, T_Add; assumption | | exact Hs3_le].
          apply ipv_eq_sym. apply norm_Cons_eq_nd; [exact HD | apply ht_neg_bit; [exact HGs | exact Ha] | exact Hr1]. }
      assert (Heq_c1_c2 : muIPV_nd Gs Delta (FmEq TyW2 c1_val c2_val)).
      { apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | apply ht_neg_bit; [exact HGs | exact Ha]] | exact Heq_r1_r2]. }
      assert (Hnorm_c2_le_cx : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm c2_val) (TmNorm cx))).
      { eapply ipv_sub_eq_l; [exact HGs | reflexivity | eapply T_Norm; exact Hcx | | exact Hnorm_c1_le_cx].
        apply ipv_norm_cong; [exact HGs | reflexivity | exact Heq_c1_c2]. }
      assert (Hcand1 : muIPV_nd Gs Delta
        (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a x')) neg_step B1) c1_val)).
      { apply neg_bits_cand_cons_nd; assumption. }
      assert (Hcand2 : muIPV_nd Gs Delta
        (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a x')) neg_step B2) c2_val)).
      { apply neg_bits_cand_cons_nd; assumption. }
      assert (Hres1 : muIPV_nd Gs Delta (FmEq TyW2 (neg_bits_B B1 cx) c1_val)).
      { eapply ipv_eq_trans; [| exact Hcand1].
        eapply ND_ImpE.
        - apply ipv_ax; [exact HD | exact (Ax_I1 Intuitionistic Gs (FList TyTwo) TyW2 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a x')) neg_step B1 eq_refl eq_refl (ht_cons_body _ _ _ Ha Hx') (ht_neg_step Gs HGs) HB1)].
        - eapply ipv_sub_eq_l; [exact HGs | reflexivity | eapply T_Norm; exact HB1 | |].
          + apply ipv_norm_cong; [exact HGs | reflexivity | apply ipv_eq_sym; exact Hcand1].
          + eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hc1 | eapply T_Norm; exact Hcx | eapply T_Norm; exact HB1 | exact Hnorm_c1_le_cx | exact Hle_cx_B1]. }
      assert (Hres2 : muIPV_nd Gs Delta (FmEq TyW2 (neg_bits_B B2 cx) c2_val)).
      { eapply ipv_eq_trans; [| exact Hcand2].
        eapply ND_ImpE.
        - apply ipv_ax; [exact HD | exact (Ax_I1 Intuitionistic Gs (FList TyTwo) TyW2 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a x')) neg_step B2 eq_refl eq_refl (ht_cons_body _ _ _ Ha Hx') (ht_neg_step Gs HGs) HB2)].
        - eapply ipv_sub_eq_l; [exact HGs | reflexivity | eapply T_Norm; exact HB2 | |].
          + apply ipv_norm_cong; [exact HGs | reflexivity | apply ipv_eq_sym; exact Hcand2].
          + eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hc2 | eapply T_Norm; exact Hcx | eapply T_Norm; exact HB2 | exact Hnorm_c2_le_cx | exact Hle_cx_B2]. }
      apply ND_AndI.
      * eapply ipv_eq_trans; [exact Hres1 |].
        eapply ipv_eq_trans; [exact Heq_c1_c2 | apply ipv_eq_sym; exact Hres2].
      * eapply ipv_sub_eq_l; [exact HGs | reflexivity | eapply T_Norm; exact Hcx | | exact Hnorm_c1_le_cx].
        apply ipv_norm_cong; [exact HGs | reflexivity | apply ipv_eq_sym; exact Hres1].
Qed.

Theorem neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
  assert (Hnil : has_type [] (TmNil TyTwo) TyW2) by (apply ht_Nil; reflexivity).
  assert (Hcand : muIPV_nd [] [] (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_step (TmNil TyTwo)) (TmNil TyTwo))).
  { eapply neg_bits_cand_nil_nd; [reflexivity | constructor | exact Hnil]. }
  eapply ipv_eq_trans; [| exact Hcand].
  eapply ND_ImpE.
  - apply ipv_ax; [constructor |].
    exact (Ax_I1 Intuitionistic [] (FList TyTwo) TyW2 TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_step (TmNil TyTwo) eq_refl eq_refl (ht_nil_body [] eq_refl) (ht_neg_step [] eq_refl) Hnil).
  - eapply ipv_sub_eq_l; [reflexivity | reflexivity | eapply T_Norm; exact Hnil | |].
    + apply ipv_norm_cong; [reflexivity | reflexivity | apply ipv_eq_sym; exact Hcand].
    + apply sub_refl_nd; [reflexivity | constructor | eapply T_Norm; exact Hnil].
Qed.

Theorem neg_bits_cons : fp_prv __fp [TyTwo; TyW2]
  (FmEq TyW2 (neg_bits (TmCons TyTwo (TmVar 0) (TmVar 1)))
             (TmCons TyTwo (TmCase (TmVar 0) TmTT TmFF) (neg_bits (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyTwo; TyW2]).
  assert (HG : wf_ctx G = true) by reflexivity.
  set (a := TmVar 0).
  set (w := TmVar 1).
  set (cw := TmCons TyTwo a w).
  assert (Ha : has_type G a TyTwo) by (apply T_Var; reflexivity).
  assert (Hw : has_type G w TyW2) by (apply T_Var; reflexivity).
  assert (Hcw : has_type G cw TyW2) by (apply ht_Cons; assumption).
  assert (Hspec_w : muIPV_nd G []
    (FmAnd (FmEq TyW2 (neg_bits_B cw w) (neg_bits w))
           (FmSub TyN1 TyN1 (TmNorm (neg_bits_B cw w)) (TmNorm w)))).
  { eapply ND_ImpE.
    - eapply ipv_lift3_eq; [exact neg_bits_B_spec_prv | reflexivity | reflexivity | reflexivity | exact HG | exact (Forall_nil _) | exact Hw | exact Hcw | exact Hw | reflexivity | reflexivity].
    - apply ND_AndI.
      + apply ipv_norm_tail_le_cons; [exact HG | constructor | exact Ha | exact Hw].
      + apply sub_refl_nd; [reflexivity | constructor | eapply T_Norm; exact Hw]. }
  assert (Heq_tail : muIPV_nd G [] (FmEq TyW2 (neg_bits_B cw w) (neg_bits w))) by (eapply ND_AndE1; exact Hspec_w).
  assert (Hle_tail : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm (neg_bits_B cw w)) (TmNorm w))) by (eapply ND_AndE2; exact Hspec_w).
  set (r := neg_bits_B cw w).
  assert (Hr : has_type G r TyW2) by (eapply ht_neg_bits_B; [exact HG | exact Hcw | exact Hw]).
  assert (Hcand : muIPV_nd G [] (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) neg_step cw) (TmCons TyTwo (neg_bit a) r))).
  { apply neg_bits_cand_cons_nd; [exact HG | constructor | exact Hcw | exact Ha | exact Hw]. }
  set (na := TmNorm a).
  set (nna := TmNorm (neg_bit a)).
  set (nr := TmNorm r).
  set (nw := TmNorm w).
  assert (Hna : has_type G na TyN1) by (eapply T_Norm; exact Ha).
  assert (Hnna : has_type G nna TyN1) by (eapply T_Norm; apply ht_neg_bit; [exact HG | exact Ha]).
  assert (Hnr : has_type G nr TyN1) by (eapply T_Norm; exact Hr).
  assert (Hnw : has_type G nw TyN1) by (eapply T_Norm; exact Hw).
  assert (Heq_nna_na : muIPV_nd G [] (FmEq TyN1 nna na)).
  { eapply ipv_lift1_eq; [exact neg_bit_norm_prv | reflexivity | exact HG | exact (Forall_nil _) | exact Ha | reflexivity | reflexivity]. }
  assert (Hadd_le1 : muIPV_nd G [] (FmSub TyN1 TyN1 (TmAdd na nr) (TmAdd na nw))).
  { eapply ND_ImpE; [| exact Hle_tail].
    eapply ipv_lift3_eq; [exact add_le_mono_l_prv | reflexivity | reflexivity | reflexivity | exact HG | exact (Forall_nil _) | exact Hna | exact Hnr | exact Hnw | reflexivity | reflexivity]. }
  assert (Hadd_le : muIPV_nd G [] (FmSub TyN1 TyN1 (TmAdd nna nr) (TmAdd na nw))).
  { eapply ipv_sub_eq_l; [exact HG | reflexivity | apply T_Add; assumption | | exact Hadd_le1].
    apply ipv_eq_sym. apply ipv_add_cong_l; [exact HG | exact Hnr | exact Heq_nna_na]. }
  assert (Hs1 : muIPV_nd G [] (FmSub TyN1 TyN1 (TmSucc (TmAdd nna nr)) (TmSucc (TmAdd na nw)))).
  { eapply ND_ImpE; [| exact Hadd_le].
    eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HG | exact (Forall_nil _) | exact (T_Add _ _ _ Hnna Hnr) | exact (T_Add _ _ _ Hna Hnw) | reflexivity | reflexivity]. }
  assert (Hs2 : muIPV_nd G [] (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmAdd nna nr))) (TmSucc (TmSucc (TmAdd na nw))))).
  { eapply ND_ImpE; [| exact Hs1].
    eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HG | exact (Forall_nil _) | exact (ht_Succ _ _ (T_Add _ _ _ Hnna Hnr)) | exact (ht_Succ _ _ (T_Add _ _ _ Hna Hnw)) | reflexivity | reflexivity]. }
  assert (Hs3 : muIPV_nd G [] (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmSucc (TmAdd nna nr)))) (TmSucc (TmSucc (TmSucc (TmAdd na nw)))))).
  { eapply ND_ImpE; [| exact Hs2].
    eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HG | exact (Forall_nil _) | exact (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hnna Hnr))) | exact (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna Hnw))) | reflexivity | reflexivity]. }
  assert (Hbound : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (neg_bit a) r)) (TmNorm cw))).
  { eapply ipv_sub_eq_r; [exact HG | reflexivity | eapply T_Norm; apply ht_Cons; [apply ht_neg_bit; [exact HG | exact Ha] | exact Hr] | |].
    - apply ipv_eq_sym. apply norm_Cons_eq_nd; [constructor | exact Ha | exact Hw].
    - eapply ipv_sub_eq_l; [exact HG | reflexivity | apply ht_Succ, ht_Succ, ht_Succ, T_Add; assumption | | exact Hs3].
      apply ipv_eq_sym. apply norm_Cons_eq_nd; [constructor | apply ht_neg_bit; [exact HG | exact Ha] | exact Hr]. }
  assert (Hunfold : muIPV_nd G [] (FmEq TyW2 (neg_bits cw) (TmCons TyTwo (neg_bit a) r))).
  { eapply ipv_eq_trans; [| exact Hcand].
    eapply ND_ImpE.
    - apply ipv_ax; [constructor | exact (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) neg_step cw eq_refl eq_refl (ht_cons_body _ _ _ Ha Hw) (ht_neg_step G HG) Hcw)].
    - eapply ipv_sub_eq_l; [exact HG | reflexivity | eapply T_Norm; exact Hcw | | exact Hbound].
      apply ipv_norm_cong; [exact HG | reflexivity | apply ipv_eq_sym; exact Hcand]. }
  eapply ipv_eq_trans; [exact Hunfold |].
  apply ipv_cons_cong_nd; [apply ipv_eq_refl; [constructor | apply ht_neg_bit; [exact HG | exact Ha]] | exact Heq_tail].
Qed.

(* ========================================================================= *)
(* 7. Stage 2: dup_bits candidate evaluation & bound-independence induction  *)
(* ========================================================================= *)

Lemma dup_bits_cand_nil_nd : forall G Delta rho_b b,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  muIPV_nd G Delta
    (FmEq TyW2
      (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_step b)
      (TmNil TyTwo)).
Proof.
  intros G Delta rho_b b HG HDelta Hb.
  unfold iter_step_cand.
  change (tm_ren (up_ren S) dup_step) with dup_step.
  set (iter_branch := TmIter (FList TyTwo) TyW2 (TmVar 0) dup_step (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) iter_branch TyW2).
  { eapply T_Iter; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity] | apply ht_dup_step; simpl; exact HG |].
    apply has_type_weaken; [reflexivity | exact Hb]. }
  assert (Htb : has_type_branches G [TyW2] [TyW2] [iter_branch]) by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
  assert (Hmap_one : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [iter_branch]) TmUnit)).
  { apply ipv_ax; [exact HDelta |].
    exact (Ax_D5_One Intuitionistic G [TyW2] [TyW2] [iter_branch] HG eq_refl eq_refl eq_refl Htb). }
  assert (Hmap_inl : muIPV_nd G Delta
    (FmEq (unfold_mu (FList TyTwo))
      (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [iter_branch])
      (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
  { eapply ipv_eq_trans.
    - apply ipv_ax; [exact HDelta |].
      exact (Ax_D5_SumL Intuitionistic G TyOne (TyProd TyTwo (TyVar 0)) [TyW2] [TyW2] [iter_branch] TmUnit
        HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Unit G HG)).
    - eapply (ipv_eq_cong G Delta TyOne (unfold_mu (FList TyTwo))
        (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)) (TmMap TyOne TmUnit [iter_branch]) TmUnit).
      + apply T_Inl; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]].
      + exact Hmap_one. }
  eapply ipv_eq_trans.
  - eapply (ipv_eq_cong G Delta (unfold_mu (FList TyTwo)) TyW2 dup_step
      (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [iter_branch])
      (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)).
    + exact (ht_dup_step G HG).
    - exact Hmap_inl.
  - simpl. apply ipv_ax; [exact HDelta |].
    eapply Ax_D3_BetaL; [reflexivity | apply T_Unit; exact HG | apply ht_Nil; simpl; exact HG |].
    apply ht_Cons; [apply T_Fst with (tau := TyW2); apply T_Var; [simpl; exact HG | reflexivity] | apply ht_Cons; [apply T_Fst with (tau := TyW2); apply T_Var; [simpl; exact HG | reflexivity] | apply T_Snd with (sigma := TyTwo); apply T_Var; [simpl; exact HG | reflexivity]]].
Qed.

Lemma dup_bits_cand_cons_nd : forall G Delta rho_b b a w,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  has_type G a TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2
      (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) dup_step b)
      (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b w)))).
Proof.
  intros G Delta rho_b b a w HG HDelta Hb Ha Hw.
  unfold iter_step_cand.
  change (tm_ren (up_ren S) dup_step) with dup_step.
  set (iter_branch := TmIter (FList TyTwo) TyW2 (TmVar 0) dup_step (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) iter_branch TyW2).
  { eapply T_Iter; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity] | apply ht_dup_step; simpl; exact HG |].
    apply has_type_weaken; [reflexivity | exact Hb]. }
  assert (Htb : has_type_branches G [TyW2] [TyW2] [iter_branch]) by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
  assert (Hmap_two : muIPV_nd G Delta (FmEq TyTwo (TmMap TyTwo a [iter_branch]) a)).
  { exact (map_TyTwo_id_nd G Delta TyW2 TyW2 iter_branch a eq_refl eq_refl HDelta Htb Ha). }
  assert (Hmap_var : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) w [iter_branch]) (dup_bits_B b w))).
  { pose proof (ipv_ax G Delta _ HDelta
      (Ax_D5_Var Intuitionistic G [TyW2] [TyW2] [iter_branch] 0 TyW2 TyW2 iter_branch w
        HG eq_refl eq_refl eq_refl Htb eq_refl eq_refl eq_refl Hw)) as Hv.
    change (tm_subst0 w iter_branch) with (TmIter (FList TyTwo) TyW2 w dup_step (tm_subst0 w (tm_shift b))) in Hv.
    rewrite tm_subst0_shift in Hv. exact Hv. }
  assert (Hmap_pair : muIPV_nd G Delta
    (FmEq (TyProd TyTwo TyW2)
      (TmMap (TyProd TyTwo (TyVar 0)) (TmPair a w) [iter_branch])
      (TmPair a (dup_bits_B b w)))).
  { eapply ipv_eq_trans.
    - apply ipv_ax; [exact HDelta |].
      exact (Ax_D5_Prod Intuitionistic G TyTwo (TyVar 0) [TyW2] [TyW2] [iter_branch] a w
        HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb Ha Hw).
    - eapply ipv_eq_trans.
      + pose proof (ipv_eq_cong G Delta TyTwo (TyProd TyTwo TyW2)
          (TmPair (TmVar 0) (tm_shift (TmMap (TyVar 0) w [iter_branch])))
          (TmMap TyTwo a [iter_branch]) a) as HP1.
        change (tm_subst0 (TmMap TyTwo a [iter_branch]) (TmPair (TmVar 0) (tm_shift (TmMap (TyVar 0) w [iter_branch]))))
          with (TmPair (TmMap TyTwo a [iter_branch]) (tm_subst0 (TmMap TyTwo a [iter_branch]) (tm_shift (TmMap (TyVar 0) w [iter_branch])))) in HP1.
        change (tm_subst0 a (TmPair (TmVar 0) (tm_shift (TmMap (TyVar 0) w [iter_branch]))))
          with (TmPair a (tm_subst0 a (tm_shift (TmMap (TyVar 0) w [iter_branch])))) in HP1.
        rewrite !tm_subst0_shift in HP1.
        apply HP1; [| exact Hmap_two].
        apply T_Pair; [apply T_Var; [simpl; exact HG | reflexivity] |].
        apply has_type_weaken; [reflexivity |].
        eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]); [exact HG | reflexivity | reflexivity | reflexivity | reflexivity | exact Hw | exact Htb].
      + pose proof (ipv_eq_cong G Delta TyW2 (TyProd TyTwo TyW2)
          (TmPair (tm_shift a) (TmVar 0)) (TmMap (TyVar 0) w [iter_branch]) (dup_bits_B b w)) as HP2.
        change (tm_subst0 (TmMap (TyVar 0) w [iter_branch]) (TmPair (tm_shift a) (TmVar 0)))
          with (TmPair (tm_subst0 (TmMap (TyVar 0) w [iter_branch]) (tm_shift a)) (TmMap (TyVar 0) w [iter_branch])) in HP2.
        change (tm_subst0 (dup_bits_B b w) (TmPair (tm_shift a) (TmVar 0)))
          with (TmPair (tm_subst0 (dup_bits_B b w) (tm_shift a)) (dup_bits_B b w)) in HP2.
        rewrite !tm_subst0_shift in HP2.
        apply HP2; [| exact Hmap_var].
        apply T_Pair; [apply has_type_weaken; [reflexivity | exact Ha] | apply T_Var; [simpl; exact HG | reflexivity]]. }
  assert (Hmap_inr : muIPV_nd G Delta
    (FmEq (unfold_mu (FList TyTwo))
      (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) [iter_branch])
      (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a (dup_bits_B b w))))).
  { eapply ipv_eq_trans.
    - apply ipv_ax; [exact HDelta |].
      exact (Ax_D5_SumR Intuitionistic G TyOne (TyProd TyTwo (TyVar 0)) [TyW2] [TyW2] [iter_branch] (TmPair a w)
        HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Pair _ _ _ _ _ Ha Hw)).
    - eapply (ipv_eq_cong G Delta (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo))
        (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))
        (TmMap (TyProd TyTwo (TyVar 0)) (TmPair a w) [iter_branch])
        (TmPair a (dup_bits_B b w))).
      + apply T_Inr; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]].
      + exact Hmap_pair. }
  eapply ipv_eq_trans.
  - eapply (ipv_eq_cong G Delta (unfold_mu (FList TyTwo)) TyW2 dup_step
      (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) [iter_branch])
      (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a (dup_bits_B b w)))).
    + exact (ht_dup_step G HG).
    - exact Hmap_inr.
  - simpl.
    set (r := dup_bits_B b w).
    assert (Hr : has_type G r TyW2) by (eapply ht_dup_bits_B; eassumption).
    eapply ipv_eq_trans.
    + apply ipv_ax; [exact HDelta |].
      eapply Ax_D3_BetaR; [reflexivity | exact (T_Pair _ _ _ _ _ Ha Hr) | apply ht_Nil; simpl; exact HG |].
      apply ht_Cons; [apply T_Fst with (tau := TyW2); apply T_Var; [simpl; exact HG | reflexivity] | apply ht_Cons; [apply T_Fst with (tau := TyW2); apply T_Var; [simpl; exact HG | reflexivity] | apply T_Snd with (sigma := TyTwo); apply T_Var; [simpl; exact HG | reflexivity]]].
    + simpl.
      assert (Hfst : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair a r)) a)).
      { apply ipv_ax; [exact HDelta | exact (Ax_D2_Fst Intuitionistic G TyTwo TyW2 a r Ha Hr)]. }
      assert (Hsnd : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair a r)) r)).
      { apply ipv_ax; [exact HDelta | exact (Ax_D2_Snd Intuitionistic G TyTwo TyW2 a r Ha Hr)]. }
      apply ipv_cons_cong_nd; [exact Hfst |].
      apply ipv_cons_cong_nd; [exact Hfst | exact Hsnd].
Qed.

Lemma dup_step_bound_prv :
  muIPV_prv [TyTwo; TyW2; TyW2]
    (FmImp
      (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmPair (TmVar 1) (TmVar 1))))
      (FmSub TyN1 TyN1
        (TmNorm (TmCons TyTwo (TmVar 0) (TmCons TyTwo (TmVar 0) (TmVar 2))))
        (TmNorm (TmPair (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 1)))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyTwo; TyW2; TyW2]).
  assert (HG : wf_ctx G = true) by reflexivity.
  set (a := TmVar 0).
  set (w := TmVar 1).
  set (r := TmVar 2).
  assert (Ha : has_type G a TyTwo) by (apply T_Var; reflexivity).
  assert (Hw : has_type G w TyW2) by (apply T_Var; reflexivity).
  assert (Hr : has_type G r TyW2) by (apply T_Var; reflexivity).
  set (cw := TmCons TyTwo a w).
  set (ccr := TmCons TyTwo a (TmCons TyTwo a r)).
  assert (Hcw : has_type G cw TyW2) by (apply ht_Cons; assumption).
  assert (Hccr : has_type G ccr TyW2) by (apply ht_Cons; [exact Ha | apply ht_Cons; assumption]).
  apply ND_ImpI; [apply WF_Sub; eapply T_Norm; [exact Hr | apply T_Pair; exact Hw] |].
  set (Delta := [FmSub TyN1 TyN1 (TmNorm r) (TmNorm (TmPair w w))]).
  assert (HD : Forall (wf_fm G) Delta).
  { constructor; [apply WF_Sub; eapply T_Norm; [exact Hr | apply T_Pair; exact Hw] | constructor]. }
  assert (Hhyp : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm (TmPair w w)))).
  { apply ND_Hyp; [exact HG | exact HD | left; reflexivity]. }
  set (na := TmNorm a).
  set (nw := TmNorm w).
  set (nr := TmNorm r).
  assert (Hna : has_type G na TyN1) by (eapply T_Norm; exact Ha).
  assert (Hnw : has_type G nw TyN1) by (eapply T_Norm; exact Hw).
  assert (Hnr : has_type G nr TyN1) by (eapply T_Norm; exact Hr).
  (* 1. |r| <= TmSucc (nw + nw) *)
  assert (Hnr_le : muIPV_nd G Delta (FmSub TyN1 TyN1 nr (TmSucc (TmAdd nw nw)))).
  { eapply ipv_sub_eq_r; [exact HG | reflexivity | exact Hnr | | exact Hhyp].
    apply ipv_ax; [exact HD | exact (Ax_N2_Pair Intuitionistic G TyW2 TyW2 w w Hw Hw)]. }
  (* 2. na + (na + nr) <= TmSucc (na + (na + (nw + nw))) *)
  assert (Hadd1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd na nr) (TmAdd na (TmSucc (TmAdd nw nw))))).
  { eapply ND_ImpE; [| exact Hnr_le].
    eapply ipv_lift3_eq; [exact add_le_mono_l_prv | reflexivity | reflexivity | reflexivity | exact HG | exact HD | exact Hna | exact Hnr | exact (ht_Succ _ _ (T_Add _ _ _ Hnw Hnw)) | reflexivity | reflexivity]. }
  assert (Hadd2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd na (TmAdd na nr)) (TmAdd na (TmAdd na (TmSucc (TmAdd nw nw)))))).
  { eapply ND_ImpE; [| exact Hadd1].
    eapply ipv_lift3_eq; [exact add_le_mono_l_prv | reflexivity | reflexivity | reflexivity | exact HG | exact HD | exact Hna | exact (T_Add _ _ _ Hna Hnr) | exact (T_Add _ _ _ Hna (ht_Succ _ _ (T_Add _ _ _ Hnw Hnw))) | reflexivity | reflexivity]. }
  assert (Heq_sr1 : muIPV_nd G Delta (FmEq TyN1 (TmAdd na (TmSucc (TmAdd nw nw))) (TmSucc (TmAdd na (TmAdd nw nw))))).
  { eapply ipv_lift2_eq; [exact add_succ_r_prv | reflexivity | reflexivity | exact HG | exact HD | exact Hna | exact (T_Add _ _ _ Hnw Hnw) | reflexivity | reflexivity]. }
  assert (Heq_sr2 : muIPV_nd G Delta
    (FmEq TyN1
      (TmAdd na (TmAdd na (TmSucc (TmAdd nw nw))))
      (TmSucc (TmAdd na (TmAdd na (TmAdd nw nw)))))).
  { eapply ipv_eq_trans.
    - apply ipv_add_cong_r; [exact HG | exact Hna | exact Heq_sr1].
    - eapply ipv_lift2_eq; [exact add_succ_r_prv | reflexivity | reflexivity | exact HG | exact HD | exact Hna | exact (T_Add _ _ _ Hna (T_Add _ _ _ Hnw Hnw)) | reflexivity | reflexivity]. }
  assert (Hle_inner : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd na (TmAdd na nr)) (TmSucc (TmAdd na (TmAdd na (TmAdd nw nw)))))).
  { eapply ipv_sub_eq_r; [exact HG | reflexivity | apply T_Add; [exact Hna | apply T_Add; assumption] | exact Heq_sr2 | exact Hadd2]. }
  (* 3. Apply succ_le_mono 6 times *)
  assert (Hs1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc (TmAdd na (TmAdd na nr))) (TmSucc (TmSucc (TmAdd na (TmAdd na (TmAdd nw nw))))))).
  { eapply ND_ImpE; [| exact Hle_inner].
    eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HG | exact HD |
      exact (T_Add _ _ _ Hna (T_Add _ _ _ Hna Hnr)) | exact (ht_Succ _ _ (T_Add _ _ _ Hna (T_Add _ _ _ Hna (T_Add _ _ _ Hnw Hnw)))) | reflexivity | reflexivity]. }
  assert (Hs2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmAdd na (TmAdd na nr)))) (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na (TmAdd nw nw)))))))).
  { eapply ND_ImpE; [| exact Hs1].
    eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HG | exact HD |
      exact (ht_Succ _ _ (T_Add _ _ _ Hna (T_Add _ _ _ Hna Hnr))) | exact (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna (T_Add _ _ _ Hna (T_Add _ _ _ Hnw Hnw))))) | reflexivity | reflexivity]. }
  assert (Hs3 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na nr))))) (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na (TmAdd nw nw))))))))).
  { eapply ND_ImpE; [| exact Hs2].
    eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HG | exact HD |
      exact (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna (T_Add _ _ _ Hna Hnr)))) |
      exact (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna (T_Add _ _ _ Hna (T_Add _ _ _ Hnw Hnw)))))) | reflexivity | reflexivity]. }
  assert (Hs4 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na nr)))))) (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na (TmAdd nw nw)))))))))).
  { eapply ND_ImpE; [| exact Hs3].
    eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HG | exact HD |
      exact (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna (T_Add _ _ _ Hna Hnr))))) |
      exact (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna (T_Add _ _ _ Hna (T_Add _ _ _ Hnw Hnw))))))) | reflexivity | reflexivity]. }
  assert (Hs5 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na nr))))))) (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na (TmAdd nw nw))))))))))).
  { eapply ND_ImpE; [| exact Hs4].
    eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HG | exact HD |
      exact (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna (T_Add _ _ _ Hna Hnr)))))) |
      exact (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna (T_Add _ _ _ Hna (T_Add _ _ _ Hnw Hnw)))))))) | reflexivity | reflexivity]. }
  assert (Hs6 : muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na nr))))))))
      (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na (TmAdd nw nw)))))))))))).
  { eapply ND_ImpE; [| exact Hs5].
    eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HG | exact HD |
      exact (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna (T_Add _ _ _ Hna Hnr))))))) |
      exact (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna (T_Add _ _ _ Hna (T_Add _ _ _ Hnw Hnw))))))))) | reflexivity | reflexivity]. }
  (* 4. Rewrite LHS to |ccr| *)
  assert (HLHS : muIPV_nd G Delta (FmEq TyN1 (TmNorm ccr) (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na nr)))))))))).
  { set (cr := TmCons TyTwo a r).
    assert (Hcr : has_type G cr TyW2) by (apply ht_Cons; assumption).
    eapply ipv_eq_trans; [apply norm_Cons_eq_nd; [exact HD | exact Ha | exact Hcr] |].
    assert (Hncr : muIPV_nd G Delta (FmEq TyN1 (TmNorm cr) (TmSucc (TmSucc (TmSucc (TmAdd na nr)))))).
    { apply norm_Cons_eq_nd; assumption. }
    assert (Hadd_cr : muIPV_nd G Delta (FmEq TyN1 (TmAdd na (TmNorm cr)) (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na nr))))))).
    { eapply ipv_eq_trans; [apply ipv_add_cong_r; [exact HG | exact Hna | exact Hncr] |].
      assert (Hstep1 : muIPV_nd G Delta (FmEq TyN1 (TmAdd na (TmSucc (TmSucc (TmSucc (TmAdd na nr))))) (TmSucc (TmAdd na (TmSucc (TmSucc (TmAdd na nr))))))).
      { eapply ipv_lift2_eq; [exact add_succ_r_prv | reflexivity | reflexivity | exact HG | exact HD | exact Hna | exact (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna Hnr))) | reflexivity | reflexivity]. }
      assert (Hstep2 : muIPV_nd G Delta (FmEq TyN1 (TmSucc (TmAdd na (TmSucc (TmSucc (TmAdd na nr))))) (TmSucc (TmSucc (TmAdd na (TmSucc (TmAdd na nr))))))).
      { apply ipv_succ_cong; [exact HG | apply T_Add; [exact Hna | apply ht_Succ, ht_Succ, T_Add; assumption] | apply ht_Succ, T_Add; [exact Hna | apply ht_Succ, T_Add; assumption] |].
        eapply ipv_lift2_eq; [exact add_succ_r_prv | reflexivity | reflexivity | exact HG | exact HD | exact Hna | exact (ht_Succ _ _ (T_Add _ _ _ Hna Hnr)) | reflexivity | reflexivity]. }
      assert (Hstep3 : muIPV_nd G Delta (FmEq TyN1 (TmSucc (TmSucc (TmAdd na (TmSucc (TmAdd na nr))))) (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na nr))))))).
      { apply ipv_succ_cong; [exact HG | apply ht_Succ, T_Add; [exact Hna | apply ht_Succ, T_Add; assumption] | apply ht_Succ, ht_Succ, T_Add; [exact Hna | apply T_Add; assumption] |].
        apply ipv_succ_cong; [exact HG | apply T_Add; [exact Hna | apply ht_Succ, T_Add; assumption] | apply ht_Succ, T_Add; [exact Hna | apply T_Add; assumption] |].
        eapply ipv_lift2_eq; [exact add_succ_r_prv | reflexivity | reflexivity | exact HG | exact HD | exact Hna | exact (T_Add _ _ _ Hna Hnr) | reflexivity | reflexivity]. }
      eapply ipv_eq_trans; [exact Hstep1 | eapply ipv_eq_trans; [exact Hstep2 | exact Hstep3]]. }
    apply ipv_succ_cong; [exact HG | apply ht_Succ, ht_Succ, T_Add; [exact Hna | eapply T_Norm; exact Hcr] | apply ht_Succ, ht_Succ, ht_Succ, ht_Succ, ht_Succ, T_Add; [exact Hna | apply T_Add; assumption] |].
    apply ipv_succ_cong; [exact HG | apply ht_Succ, T_Add; [exact Hna | eapply T_Norm; exact Hcr] | apply ht_Succ, ht_Succ, ht_Succ, ht_Succ, T_Add; [exact Hna | apply T_Add; assumption] |].
    apply ipv_succ_cong; [exact HG | apply T_Add; [exact Hna | eapply T_Norm; exact Hcr] | apply ht_Succ, ht_Succ, ht_Succ, T_Add; [exact Hna | apply T_Add; assumption] | exact Hadd_cr]. }
  (* 5. Rewrite RHS to |TmPair cw cw| *)
  assert (HRHS : muIPV_nd G Delta
    (FmEq TyN1
      (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na (TmAdd nw nw))))))))))
      (TmNorm (TmPair cw cw)))).
  { assert (Hncw : muIPV_nd G Delta (FmEq TyN1 (TmNorm cw) (TmSucc (TmSucc (TmSucc (TmAdd na nw)))))).
    { apply norm_Cons_eq_nd; assumption. }
    assert (Hadd_cw : muIPV_nd G Delta
      (FmEq TyN1
        (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd (TmAdd na nw) (TmAdd na nw))))))))
        (TmAdd (TmNorm cw) (TmNorm cw)))).
    { apply ipv_eq_sym.
      eapply ipv_eq_trans.
      - apply ipv_add_cong_l; [exact HG | eapply T_Norm; exact Hcw | exact Hncw].
      - eapply ipv_eq_trans.
        + apply ipv_add_cong_r; [exact HG | apply ht_Succ, ht_Succ, ht_Succ, T_Add; assumption | exact Hncw].
        + set (R := TmSucc (TmSucc (TmSucc (TmAdd na nw)))).
          assert (HR : has_type G R TyN1) by (apply ht_Succ, ht_Succ, ht_Succ, T_Add; assumption).
          assert (HL1 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc (TmSucc (TmSucc (TmAdd na nw)))) R) (TmSucc (TmAdd (TmSucc (TmSucc (TmAdd na nw))) R)))).
          { apply ipv_ax; [exact HD | exact (Ax_N1_AddSucc Intuitionistic G (TmSucc (TmSucc (TmAdd na nw))) R (ht_Succ _ _ (ht_Succ _ _ (T_Add _ _ _ Hna Hnw))) HR)]. }
          assert (HL2 : muIPV_nd G Delta (FmEq TyN1 (TmSucc (TmAdd (TmSucc (TmSucc (TmAdd na nw))) R)) (TmSucc (TmSucc (TmAdd (TmSucc (TmAdd na nw)) R))))).
          { apply ipv_succ_cong; [exact HG | apply T_Add; [apply ht_Succ, ht_Succ, T_Add; assumption | exact HR] | apply ht_Succ, T_Add; [apply ht_Succ, T_Add; assumption | exact HR] |].
            apply ipv_ax; [exact HD | exact (Ax_N1_AddSucc Intuitionistic G (TmSucc (TmAdd na nw)) R (ht_Succ _ _ (T_Add _ _ _ Hna Hnw)) HR)]. }
          assert (HL3 : muIPV_nd G Delta (FmEq TyN1 (TmSucc (TmSucc (TmAdd (TmSucc (TmAdd na nw)) R))) (TmSucc (TmSucc (TmSucc (TmAdd (TmAdd na nw) R)))))).
          { apply ipv_succ_cong; [exact HG | apply ht_Succ, T_Add; [apply ht_Succ, T_Add; assumption | exact HR] | apply ht_Succ, ht_Succ, T_Add; [apply T_Add; assumption | exact HR] |].
            apply ipv_succ_cong; [exact HG | apply T_Add; [apply ht_Succ, T_Add; assumption | exact HR] | apply ht_Succ, T_Add; [apply T_Add; assumption | exact HR] |].
            apply ipv_ax; [exact HD | exact (Ax_N1_AddSucc Intuitionistic G (TmAdd na nw) R (T_Add _ _ _ Hna Hnw) HR)]. }
          assert (HL_all : muIPV_nd G Delta (FmEq TyN1 (TmAdd R R) (TmSucc (TmSucc (TmSucc (TmAdd (TmAdd na nw) R)))))).
          { eapply ipv_eq_trans; [exact HL1 | eapply ipv_eq_trans; [exact HL2 | exact HL3]]. }
          set (L := TmAdd na nw).
          assert (HL : has_type G L TyN1) by (apply T_Add; assumption).
          assert (HR1 : muIPV_nd G Delta (FmEq TyN1 (TmAdd L (TmSucc (TmSucc (TmSucc L)))) (TmSucc (TmAdd L (TmSucc (TmSucc L)))))).
          { eapply ipv_lift2_eq; [exact add_succ_r_prv | reflexivity | reflexivity | exact HG | exact HD | exact HL | exact (ht_Succ _ _ (ht_Succ _ _ HL)) | reflexivity | reflexivity]. }
          assert (HR2 : muIPV_nd G Delta (FmEq TyN1 (TmSucc (TmAdd L (TmSucc (TmSucc L)))) (TmSucc (TmSucc (TmAdd L (TmSucc L)))))).
          { apply ipv_succ_cong; [exact HG | apply T_Add; [exact HL | apply ht_Succ, ht_Succ; exact HL] | apply ht_Succ, T_Add; [exact HL | apply ht_Succ; exact HL] |].
            eapply ipv_lift2_eq; [exact add_succ_r_prv | reflexivity | reflexivity | exact HG | exact HD | exact HL | exact (ht_Succ _ _ HL) | reflexivity | reflexivity]. }
          assert (HR3 : muIPV_nd G Delta (FmEq TyN1 (TmSucc (TmSucc (TmAdd L (TmSucc L)))) (TmSucc (TmSucc (TmSucc (TmAdd L L)))))).
          { apply ipv_succ_cong; [exact HG | apply ht_Succ, T_Add; [exact HL | apply ht_Succ; exact HL] | apply ht_Succ, ht_Succ, T_Add; assumption |].
            apply ipv_succ_cong; [exact HG | apply T_Add; [exact HL | apply ht_Succ; exact HL] | apply ht_Succ, T_Add; assumption |].
            eapply ipv_lift2_eq; [exact add_succ_r_prv | reflexivity | reflexivity | exact HG | exact HD | exact HL | exact HL | reflexivity | reflexivity]. }
          eapply ipv_eq_trans; [exact HL_all |].
          apply ipv_succ_cong; [exact HG | apply ht_Succ, ht_Succ, T_Add; assumption | apply ht_Succ, ht_Succ, ht_Succ, ht_Succ, ht_Succ, T_Add; assumption |].
          apply ipv_succ_cong; [exact HG | apply ht_Succ, T_Add; assumption | apply ht_Succ, ht_Succ, ht_Succ, ht_Succ, T_Add; assumption |].
          apply ipv_succ_cong; [exact HG | apply T_Add; assumption | apply ht_Succ, ht_Succ, ht_Succ, T_Add; assumption |].
          eapply ipv_eq_trans; [exact HR1 | eapply ipv_eq_trans; [exact HR2 | exact HR3]]. }
    assert (Hreassoc : muIPV_nd G Delta (FmEq TyN1 (TmAdd na (TmAdd na (TmAdd nw nw))) (TmAdd (TmAdd na nw) (TmAdd na nw)))).
    { eapply ipv_eq_trans.
      - apply ipv_add_cong_r; [exact HG | exact Hna |].
        apply ipv_eq_sym.
        eapply ipv_lift3_eq; [exact add_assoc_prv | reflexivity | reflexivity | reflexivity | exact HG | exact HD | exact Hna | exact Hnw | exact Hnw | reflexivity | reflexivity].
      - eapply ipv_eq_trans.
        + apply ipv_add_cong_r; [exact HG | exact Hna |].
          apply ipv_add_cong_l; [exact HG | exact Hnw |].
          eapply ipv_lift2_eq; [exact add_comm_prv | reflexivity | reflexivity | exact HG | exact HD | exact Hna | exact Hnw | reflexivity | reflexivity].
        + eapply ipv_eq_trans.
          * apply ipv_add_cong_r; [exact HG | exact Hna |].
            eapply ipv_lift3_eq; [exact add_assoc_prv | reflexivity | reflexivity | reflexivity | exact HG | exact HD | exact Hnw | exact Hna | exact Hnw | reflexivity | reflexivity].
          * apply ipv_eq_sym.
            eapply ipv_lift3_eq; [exact add_assoc_prv | reflexivity | reflexivity | reflexivity | exact HG | exact HD | exact Hna | exact Hnw | exact (T_Add _ _ _ Hna Hnw) | reflexivity | reflexivity]. }
    assert (Hreassoc7 : muIPV_nd G Delta
      (FmEq TyN1
        (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd na (TmAdd na (TmAdd nw nw))))))))))
        (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd (TmAdd na nw) (TmAdd na nw))))))))))).
    { do 7 (apply ipv_succ_cong; [exact HG | repeat (apply ht_Succ || apply T_Add || assumption) | repeat (apply ht_Succ || apply T_Add || assumption) |]); exact Hreassoc. }
    eapply ipv_eq_trans; [exact Hreassoc7 |].
    eapply ipv_eq_trans.
    - apply ipv_succ_cong; [exact HG | apply ht_Succ, ht_Succ, ht_Succ, ht_Succ, ht_Succ, ht_Succ, T_Add; apply T_Add; assumption | apply T_Add; eapply T_Norm; exact Hcw | exact Hadd_cw].
    - apply ipv_eq_sym. apply ipv_ax; [exact HD | exact (Ax_N2_Pair Intuitionistic G TyW2 TyW2 cw cw Hcw Hcw)]. }
  eapply ipv_sub_eq_l; [exact HG | reflexivity | eapply T_Norm; apply T_Pair; exact Hcw | apply ipv_eq_sym; exact HLHS |].
  eapply ipv_sub_eq_r; [exact HG | reflexivity | apply ht_Succ, ht_Succ, ht_Succ, ht_Succ, ht_Succ, ht_Succ, T_Add; [exact Hna | apply T_Add; [exact Hna | exact Hnr]] | exact HRHS | exact Hs6].
Qed.

Definition phi_dup : fm :=
  FmImp
    (FmAnd
      (FmSub TyN1 TyN1 (TmNorm (TmPair (TmVar 0) (TmVar 0))) (TmNorm (TmVar 1)))
      (FmSub TyN1 TyN1 (TmNorm (TmPair (TmVar 0) (TmVar 0))) (TmNorm (TmVar 2))))
    (FmAnd
      (FmEq TyW2 (dup_bits_B (TmVar 1) (TmVar 0)) (dup_bits_B (TmVar 2) (TmVar 0)))
      (FmSub TyN1 TyN1 (TmNorm (dup_bits_B (TmVar 1) (TmVar 0))) (TmNorm (TmPair (TmVar 0) (TmVar 0))))).

Lemma dup_bits_B_spec_prv :
  muIPV_prv [TyProd TyW2 TyW2; TyProd TyW2 TyW2] (FmForall TyW2 phi_dup).
Proof.
  apply ipv_to_prv.
  set (G := [TyProd TyW2 TyW2; TyProd TyW2 TyW2]).
  assert (HG : wf_ctx G = true) by reflexivity.
  assert (Hwf_phi : wf_fm (TyW2 :: G) phi_dup).
  { unfold phi_dup.
    repeat (apply WF_Imp || apply WF_And || apply WF_Sub || apply WF_Eq || eapply T_Norm || apply T_Pair
      || (eapply ht_dup_bits_B; [reflexivity | |]) || (apply T_Var; reflexivity)). }
  assert (Hd0_phi : is_Delta0 phi_dup).
  { unfold phi_dup. repeat constructor. }
  eapply ND_ImpE.
  - apply prv_to_ipv; [constructor |].
    exact (lemma_3_8_b_list_ind G TyTwo phi_dup eq_refl Hwf_phi Hd0_phi).
  - apply ND_AndI.
    + (* Base case: x = TmNil TyTwo *)
      simpl.
      apply ND_ImpI.
      { apply WF_And; apply WF_Sub; eapply T_Norm;
          [apply T_Pair; apply ht_Nil; reflexivity | apply T_Var; reflexivity | apply T_Pair; apply ht_Nil; reflexivity | apply T_Var; reflexivity]. }
      set (Delta := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))) (TmNorm (TmVar 0)))
                           (FmSub TyN1 TyN1 (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))) (TmNorm (TmVar 1)))]).
      assert (HD : Forall (wf_fm G) Delta).
      { constructor; [| constructor].
        apply WF_And; apply WF_Sub; eapply T_Norm;
          [apply T_Pair; apply ht_Nil; reflexivity | apply T_Var; reflexivity | apply T_Pair; apply ht_Nil; reflexivity | apply T_Var; reflexivity]. }
      assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply ht_Nil; exact HG).
      assert (Hpnil : has_type G (TmPair (TmNil TyTwo) (TmNil TyTwo)) (TyProd TyW2 TyW2)) by (apply T_Pair; exact Hnil).
      assert (Hv0 : has_type G (TmVar 0) (TyProd TyW2 TyW2)) by (apply T_Var; reflexivity).
      assert (Hv1 : has_type G (TmVar 1) (TyProd TyW2 TyW2)) by (apply T_Var; reflexivity).
      assert (Hle_pnil_B1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))) (TmNorm (TmVar 0)))).
      { eapply ND_AndE1. apply ND_Hyp; [exact HG | exact HD | left; reflexivity]. }
      assert (Hle_pnil_B2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))) (TmNorm (TmVar 1)))).
      { eapply ND_AndE2. apply ND_Hyp; [exact HG | exact HD | left; reflexivity]. }
      assert (Hle_nil_pnil : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))))).
      { apply ipv_norm_nil_le_pair_nil; assumption. }
      assert (Hcand0 : muIPV_nd G Delta
        (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_step (TmVar 0)) (TmNil TyTwo))).
      { eapply dup_bits_cand_nil_nd; [exact HG | exact HD | exact Hv0]. }
      assert (Hcand1 : muIPV_nd G Delta
        (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_step (TmVar 1)) (TmNil TyTwo))).
      { eapply dup_bits_cand_nil_nd; [exact HG | exact HD | exact Hv1]. }
      assert (Heq0 : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B (TmVar 0) (TmNil TyTwo)) (TmNil TyTwo))).
      { eapply ipv_eq_trans; [| exact Hcand0].
        eapply ND_ImpE.
        - apply ipv_ax; [exact HD | exact (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_step (TmVar 0) eq_refl eq_refl (ht_nil_body G HG) (ht_dup_step G HG) Hv0)].
        - eapply ipv_sub_eq_l; [exact HG | reflexivity | eapply T_Norm; exact Hv0 | |].
          + apply ipv_norm_cong; [exact HG | reflexivity | apply ipv_eq_sym; exact Hcand0].
          + eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hnil | eapply T_Norm; exact Hpnil | eapply T_Norm; exact Hv0 | exact Hle_nil_pnil | exact Hle_pnil_B1]. }
      assert (Heq1 : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B (TmVar 1) (TmNil TyTwo)) (TmNil TyTwo))).
      { eapply ipv_eq_trans; [| exact Hcand1].
        eapply ND_ImpE.
        - apply ipv_ax; [exact HD | exact (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_step (TmVar 1) eq_refl eq_refl (ht_nil_body G HG) (ht_dup_step G HG) Hv1)].
        - eapply ipv_sub_eq_l; [exact HG | reflexivity | eapply T_Norm; exact Hv1 | |].
          + apply ipv_norm_cong; [exact HG | reflexivity | apply ipv_eq_sym; exact Hcand1].
          + eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hnil | eapply T_Norm; exact Hpnil | eapply T_Norm; exact Hv1 | exact Hle_nil_pnil | exact Hle_pnil_B2]. }
      apply ND_AndI.
      * eapply ipv_eq_trans; [exact Heq0 | apply ipv_eq_sym; exact Heq1].
      * eapply ipv_sub_eq_l; [exact HG | reflexivity | eapply T_Norm; exact Hpnil | | exact Hle_nil_pnil].
        apply ipv_norm_cong; [exact HG | reflexivity | apply ipv_eq_sym; exact Heq0].
    + (* Step case *)
      apply ND_ForallI; [reflexivity | exact HG | constructor |].
      apply ND_ForallI; [reflexivity | reflexivity | constructor |].
      simpl.
      set (Gs := [TyW2; TyTwo; TyProd TyW2 TyW2; TyProd TyW2 TyW2]).
      assert (HGs : wf_ctx Gs = true) by reflexivity.
      set (x' := TmVar 0).
      set (a := TmVar 1).
      set (B1 := TmVar 2).
      set (B2 := TmVar 3).
      set (cx := TmCons TyTwo a x').
      assert (Hx' : has_type Gs x' TyW2) by (apply T_Var; reflexivity).
      assert (Ha : has_type Gs a TyTwo) by (apply T_Var; reflexivity).
      assert (HB1 : has_type Gs B1 (TyProd TyW2 TyW2)) by (apply T_Var; reflexivity).
      assert (HB2 : has_type Gs B2 (TyProd TyW2 TyW2)) by (apply T_Var; reflexivity).
      assert (Hcx : has_type Gs cx TyW2) by (apply ht_Cons; assumption).
      assert (Hpx' : has_type Gs (TmPair x' x') (TyProd TyW2 TyW2)) by (apply T_Pair; assumption).
      assert (Hpcx : has_type Gs (TmPair cx cx) (TyProd TyW2 TyW2)) by (apply T_Pair; assumption).
      set (IH_fm := FmImp
        (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmPair x' x')) (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm (TmPair x' x')) (TmNorm B2)))
        (FmAnd (FmEq TyW2 (dup_bits_B B1 x') (dup_bits_B B2 x')) (FmSub TyN1 TyN1 (TmNorm (dup_bits_B B1 x')) (TmNorm (TmPair x' x'))))).
      set (H_fm := FmAnd (FmSub TyN1 TyN1 (TmNorm (TmPair cx cx)) (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm (TmPair cx cx)) (TmNorm B2))).
      assert (Hwf_IH : wf_fm Gs IH_fm).
      { unfold IH_fm.
        repeat (apply WF_Imp || apply WF_And || apply WF_Sub || apply WF_Eq || eapply T_Norm || apply T_Pair
          || (eapply ht_dup_bits_B; [exact HGs | |]) || assumption). }
      assert (Hwf_H : wf_fm Gs H_fm).
      { apply WF_And; apply WF_Sub; eapply T_Norm; assumption. }
      apply ND_ImpI; [exact Hwf_IH |].
      apply ND_ImpI; [exact Hwf_H |].
      set (Delta := [H_fm; IH_fm]).
      assert (HD : Forall (wf_fm Gs) Delta) by (constructor; [exact Hwf_H | constructor; [exact Hwf_IH | constructor]]).
      assert (Hle_pcx_B1 : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm (TmPair cx cx)) (TmNorm B1))).
      { eapply ND_AndE1. apply ND_Hyp; [exact HGs | exact HD | left; reflexivity]. }
      assert (Hle_pcx_B2 : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm (TmPair cx cx)) (TmNorm B2))).
      { eapply ND_AndE2. apply ND_Hyp; [exact HGs | exact HD | left; reflexivity]. }
      assert (Hle_x'_cx : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm x') (TmNorm cx))).
      { apply ipv_norm_tail_le_cons; assumption. }
      assert (Hle_add1 : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm x') (TmNorm x')) (TmAdd (TmNorm x') (TmNorm cx)))).
      { eapply ND_ImpE; [| exact Hle_x'_cx].
        eapply ipv_lift3_eq; [exact add_le_mono_l_prv | reflexivity | reflexivity | reflexivity | exact HGs | exact HD | exact (T_Norm _ _ _ Hx') | exact (T_Norm _ _ _ Hx') | exact (T_Norm _ _ _ Hcx) | reflexivity | reflexivity]. }
      assert (Hle_add2 : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm x') (TmNorm cx)) (TmAdd (TmNorm cx) (TmNorm cx)))).
      { eapply ND_ImpE; [| exact Hle_x'_cx].
        eapply ipv_lift3_eq; [exact add_le_mono_r_prv | reflexivity | reflexivity | reflexivity | exact HGs | exact HD | exact (T_Norm _ _ _ Hx') | exact (T_Norm _ _ _ Hcx) | exact (T_Norm _ _ _ Hcx) | reflexivity | reflexivity]. }
      assert (Hle_add_xx_cc : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm x') (TmNorm x')) (TmAdd (TmNorm cx) (TmNorm cx)))).
      { eapply ipv_sub_trans; [exact HD | apply T_Add; eapply T_Norm; exact Hx' | apply T_Add; [eapply T_Norm; exact Hx' | eapply T_Norm; exact Hcx] | apply T_Add; eapply T_Norm; exact Hcx | exact Hle_add1 | exact Hle_add2]. }
      assert (Hle_sxx_scc : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmNorm x') (TmNorm x'))) (TmSucc (TmAdd (TmNorm cx) (TmNorm cx))))).
      { eapply ND_ImpE; [| exact Hle_add_xx_cc].
        eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HGs | exact HD | exact (T_Add _ _ _ (T_Norm _ _ _ Hx') (T_Norm _ _ _ Hx')) | exact (T_Add _ _ _ (T_Norm _ _ _ Hcx) (T_Norm _ _ _ Hcx)) | reflexivity | reflexivity]. }
      assert (Hle_px'_pcx : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm (TmPair x' x')) (TmNorm (TmPair cx cx)))).
      { eapply ipv_sub_eq_l; [exact HGs | reflexivity | eapply T_Norm; exact Hpcx | |].
        - apply ipv_eq_sym. apply ipv_ax; [exact HD | exact (Ax_N2_Pair Intuitionistic Gs TyW2 TyW2 x' x' Hx' Hx')].
        - eapply ipv_sub_eq_r; [exact HGs | reflexivity | apply ht_Succ, T_Add; eapply T_Norm; exact Hx' | | exact Hle_sxx_scc].
          apply ipv_eq_sym. apply ipv_ax; [exact HD | exact (Ax_N2_Pair Intuitionistic Gs TyW2 TyW2 cx cx Hcx Hcx)]. }
      assert (Hle_px'_B1 : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm (TmPair x' x')) (TmNorm B1))).
      { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hpx' | eapply T_Norm; exact Hpcx | eapply T_Norm; exact HB1 | exact Hle_px'_pcx | exact Hle_pcx_B1]. }
      assert (Hle_px'_B2 : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm (TmPair x' x')) (TmNorm B2))).
      { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hpx' | eapply T_Norm; exact Hpcx | eapply T_Norm; exact HB2 | exact Hle_px'_pcx | exact Hle_pcx_B2]. }
      assert (HIH : muIPV_nd Gs Delta (FmAnd (FmEq TyW2 (dup_bits_B B1 x') (dup_bits_B B2 x')) (FmSub TyN1 TyN1 (TmNorm (dup_bits_B B1 x')) (TmNorm (TmPair x' x'))))).
      { eapply ND_ImpE.
        - apply ND_Hyp; [exact HGs | exact HD | right; left; reflexivity].
        - apply ND_AndI; assumption. }
      set (r1 := dup_bits_B B1 x').
      set (r2 := dup_bits_B B2 x').
      assert (Hr1 : has_type Gs r1 TyW2) by (eapply ht_dup_bits_B; [exact HGs | exact HB1 | exact Hx']).
      assert (Hr2 : has_type Gs r2 TyW2) by (eapply ht_dup_bits_B; [exact HGs | exact HB2 | exact Hx']).
      assert (Heq_r1_r2 : muIPV_nd Gs Delta (FmEq TyW2 r1 r2)) by (eapply ND_AndE1; exact HIH).
      assert (Hle_r1_px' : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm r1) (TmNorm (TmPair x' x')))) by (eapply ND_AndE2; exact HIH).
      set (c1_val := TmCons TyTwo a (TmCons TyTwo a r1)).
      set (c2_val := TmCons TyTwo a (TmCons TyTwo a r2)).
      assert (Hc1 : has_type Gs c1_val TyW2) by (apply ht_Cons; [exact Ha | apply ht_Cons; assumption]).
      assert (Hc2 : has_type Gs c2_val TyW2) by (apply ht_Cons; [exact Ha | apply ht_Cons; assumption]).
      assert (Hnorm_c1_le_pcx : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm c1_val) (TmNorm (TmPair cx cx)))).
      { eapply ND_ImpE; [| exact Hle_r1_px'].
        eapply ipv_lift3_eq; [exact dup_step_bound_prv | reflexivity | reflexivity | reflexivity | exact HGs | exact HD | exact Ha | exact Hx' | exact Hr1 | reflexivity | reflexivity]. }
      assert (Heq_c1_c2 : muIPV_nd Gs Delta (FmEq TyW2 c1_val c2_val)).
      { apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | exact Ha] |].
        apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | exact Ha] | exact Heq_r1_r2]. }
      assert (Hnorm_c2_le_pcx : muIPV_nd Gs Delta (FmSub TyN1 TyN1 (TmNorm c2_val) (TmNorm (TmPair cx cx)))).
      { eapply ipv_sub_eq_l; [exact HGs | reflexivity | eapply T_Norm; exact Hpcx | | exact Hnorm_c1_le_pcx].
        apply ipv_norm_cong; [exact HGs | reflexivity | exact Heq_c1_c2]. }
      assert (Hcand1 : muIPV_nd Gs Delta
        (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a x')) dup_step B1) c1_val)).
      { apply dup_bits_cand_cons_nd; assumption. }
      assert (Hcand2 : muIPV_nd Gs Delta
        (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a x')) dup_step B2) c2_val)).
      { apply dup_bits_cand_cons_nd; assumption. }
      assert (Hres1 : muIPV_nd Gs Delta (FmEq TyW2 (dup_bits_B B1 cx) c1_val)).
      { eapply ipv_eq_trans; [| exact Hcand1].
        eapply ND_ImpE.
        - apply ipv_ax; [exact HD | exact (Ax_I1 Intuitionistic Gs (FList TyTwo) TyW2 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a x')) dup_step B1 eq_refl eq_refl (ht_cons_body _ _ _ Ha Hx') (ht_dup_step Gs HGs) HB1)].
        - eapply ipv_sub_eq_l; [exact HGs | reflexivity | eapply T_Norm; exact HB1 | |].
          + apply ipv_norm_cong; [exact HGs | reflexivity | apply ipv_eq_sym; exact Hcand1].
          + eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hc1 | eapply T_Norm; exact Hpcx | eapply T_Norm; exact HB1 | exact Hnorm_c1_le_pcx | exact Hle_pcx_B1]. }
      assert (Hres2 : muIPV_nd Gs Delta (FmEq TyW2 (dup_bits_B B2 cx) c2_val)).
      { eapply ipv_eq_trans; [| exact Hcand2].
        eapply ND_ImpE.
        - apply ipv_ax; [exact HD | exact (Ax_I1 Intuitionistic Gs (FList TyTwo) TyW2 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a x')) dup_step B2 eq_refl eq_refl (ht_cons_body _ _ _ Ha Hx') (ht_dup_step Gs HGs) HB2)].
        - eapply ipv_sub_eq_l; [exact HGs | reflexivity | eapply T_Norm; exact HB2 | |].
          + apply ipv_norm_cong; [exact HGs | reflexivity | apply ipv_eq_sym; exact Hcand2].
          + eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hc2 | eapply T_Norm; exact Hpcx | eapply T_Norm; exact HB2 | exact Hnorm_c2_le_pcx | exact Hle_pcx_B2]. }
      apply ND_AndI.
      * eapply ipv_eq_trans; [exact Hres1 |].
        eapply ipv_eq_trans; [exact Heq_c1_c2 | apply ipv_eq_sym; exact Hres2].
      * eapply ipv_sub_eq_l; [exact HGs | reflexivity | eapply T_Norm; exact Hpcx | | exact Hnorm_c1_le_pcx].
        apply ipv_norm_cong; [exact HGs | reflexivity | apply ipv_eq_sym; exact Hres1].
Qed.

Theorem dup_bits_nil : fp_prv __fp [] (FmEq TyW2 (dup_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
  assert (Hnil : has_type [] (TmNil TyTwo) TyW2) by (apply ht_Nil; reflexivity).
  assert (Hpnil : has_type [] (TmPair (TmNil TyTwo) (TmNil TyTwo)) (TyProd TyW2 TyW2)) by (apply T_Pair; exact Hnil).
  assert (Hcand : muIPV_nd [] [] (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_step (TmPair (TmNil TyTwo) (TmNil TyTwo))) (TmNil TyTwo))).
  { eapply dup_bits_cand_nil_nd; [reflexivity | constructor | exact Hpnil]. }
  eapply ipv_eq_trans; [| exact Hcand].
  eapply ND_ImpE.
  - apply ipv_ax; [constructor |].
    exact (Ax_I1 Intuitionistic [] (FList TyTwo) TyW2 TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_step (TmPair (TmNil TyTwo) (TmNil TyTwo)) eq_refl eq_refl (ht_nil_body [] eq_refl) (ht_dup_step [] eq_refl) Hpnil).
  - eapply ipv_sub_eq_l; [reflexivity | reflexivity | eapply T_Norm; exact Hpnil | |].
    + apply ipv_norm_cong; [reflexivity | reflexivity | apply ipv_eq_sym; exact Hcand].
    + apply ipv_norm_nil_le_pair_nil; [reflexivity | constructor].
Qed.

Theorem dup_bits_cons : fp_prv __fp [TyTwo; TyW2]
  (FmEq TyW2 (dup_bits (TmCons TyTwo (TmVar 0) (TmVar 1)))
             (TmCons TyTwo (TmVar 0) (TmCons TyTwo (TmVar 0) (dup_bits (TmVar 1))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyTwo; TyW2]).
  assert (HG : wf_ctx G = true) by reflexivity.
  set (a := TmVar 0).
  set (w := TmVar 1).
  set (cw := TmCons TyTwo a w).
  assert (Ha : has_type G a TyTwo) by (apply T_Var; reflexivity).
  assert (Hw : has_type G w TyW2) by (apply T_Var; reflexivity).
  assert (Hcw : has_type G cw TyW2) by (apply ht_Cons; assumption).
  assert (Hpw : has_type G (TmPair w w) (TyProd TyW2 TyW2)) by (apply T_Pair; exact Hw).
  assert (Hpcw : has_type G (TmPair cw cw) (TyProd TyW2 TyW2)) by (apply T_Pair; exact Hcw).
  assert (Hle_w_cw : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm w) (TmNorm cw))) by (apply ipv_norm_tail_le_cons; [exact HG | constructor | exact Ha | exact Hw]).
  assert (Hle_add1 : muIPV_nd G [] (FmSub TyN1 TyN1 (TmAdd (TmNorm w) (TmNorm w)) (TmAdd (TmNorm w) (TmNorm cw)))).
  { eapply ND_ImpE; [| exact Hle_w_cw].
    eapply ipv_lift3_eq; [exact add_le_mono_l_prv | reflexivity | reflexivity | reflexivity | exact HG | exact (Forall_nil _) | exact (T_Norm _ _ _ Hw) | exact (T_Norm _ _ _ Hw) | exact (T_Norm _ _ _ Hcw) | reflexivity | reflexivity]. }
  assert (Hle_add2 : muIPV_nd G [] (FmSub TyN1 TyN1 (TmAdd (TmNorm w) (TmNorm cw)) (TmAdd (TmNorm cw) (TmNorm cw)))).
  { eapply ND_ImpE; [| exact Hle_w_cw].
    eapply ipv_lift3_eq; [exact add_le_mono_r_prv | reflexivity | reflexivity | reflexivity | exact HG | exact (Forall_nil _) | exact (T_Norm _ _ _ Hw) | exact (T_Norm _ _ _ Hcw) | exact (T_Norm _ _ _ Hcw) | reflexivity | reflexivity]. }
  assert (Hle_add_ww_cc : muIPV_nd G [] (FmSub TyN1 TyN1 (TmAdd (TmNorm w) (TmNorm w)) (TmAdd (TmNorm cw) (TmNorm cw)))).
  { eapply ipv_sub_trans; [constructor | apply T_Add; eapply T_Norm; exact Hw | apply T_Add; [eapply T_Norm; exact Hw | eapply T_Norm; exact Hcw] | apply T_Add; eapply T_Norm; exact Hcw | exact Hle_add1 | exact Hle_add2]. }
  assert (Hle_sww_scc : muIPV_nd G [] (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmNorm w) (TmNorm w))) (TmSucc (TmAdd (TmNorm cw) (TmNorm cw))))).
  { eapply ND_ImpE; [| exact Hle_add_ww_cc].
    eapply ipv_lift2_eq; [exact ipv_succ_le_mono_prv | reflexivity | reflexivity | exact HG | exact (Forall_nil _) | exact (T_Add _ _ _ (T_Norm _ _ _ Hw) (T_Norm _ _ _ Hw)) | exact (T_Add _ _ _ (T_Norm _ _ _ Hcw) (T_Norm _ _ _ Hcw)) | reflexivity | reflexivity]. }
  assert (Hle_pw_pcw : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm (TmPair w w)) (TmNorm (TmPair cw cw)))).
  { eapply ipv_sub_eq_l; [exact HG | reflexivity | eapply T_Norm; exact Hpcw | |].
    - apply ipv_eq_sym. apply ipv_ax; [constructor | exact (Ax_N2_Pair Intuitionistic G TyW2 TyW2 w w Hw Hw)].
    - eapply ipv_sub_eq_r; [exact HG | reflexivity | apply ht_Succ, T_Add; eapply T_Norm; exact Hw | | exact Hle_sww_scc].
      apply ipv_eq_sym. apply ipv_ax; [constructor | exact (Ax_N2_Pair Intuitionistic G TyW2 TyW2 cw cw Hcw Hcw)]. }
  assert (Hspec_w : muIPV_nd G []
    (FmAnd (FmEq TyW2 (dup_bits_B (TmPair cw cw) w) (dup_bits w))
           (FmSub TyN1 TyN1 (TmNorm (dup_bits_B (TmPair cw cw) w)) (TmNorm (TmPair w w))))).
  { eapply ND_ImpE.
    - eapply ipv_lift3_eq; [exact dup_bits_B_spec_prv | reflexivity | reflexivity | reflexivity | exact HG | exact (Forall_nil _) | exact Hw | exact Hpcw | exact Hpw | reflexivity | reflexivity].
    - apply ND_AndI; [exact Hle_pw_pcw | apply sub_refl_nd; [reflexivity | constructor | eapply T_Norm; exact Hpw]]. }
  assert (Heq_tail : muIPV_nd G [] (FmEq TyW2 (dup_bits_B (TmPair cw cw) w) (dup_bits w))) by (eapply ND_AndE1; exact Hspec_w).
  assert (Hle_tail : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm (dup_bits_B (TmPair cw cw) w)) (TmNorm (TmPair w w)))) by (eapply ND_AndE2; exact Hspec_w).
  set (r := dup_bits_B (TmPair cw cw) w).
  assert (Hr : has_type G r TyW2) by (eapply ht_dup_bits_B; [exact HG | exact Hpcw | exact Hw]).
  assert (Hcand : muIPV_nd G [] (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) dup_step (TmPair cw cw)) (TmCons TyTwo a (TmCons TyTwo a r)))).
  { apply dup_bits_cand_cons_nd; [exact HG | constructor | exact Hpcw | exact Ha | exact Hw]. }
  assert (Hbound : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a (TmCons TyTwo a r))) (TmNorm (TmPair cw cw)))).
  { eapply ND_ImpE; [| exact Hle_tail].
    eapply ipv_lift3_eq; [exact dup_step_bound_prv | reflexivity | reflexivity | reflexivity | exact HG | exact (Forall_nil _) | exact Ha | exact Hw | exact Hr | reflexivity | reflexivity]. }
  assert (Hunfold : muIPV_nd G [] (FmEq TyW2 (dup_bits cw) (TmCons TyTwo a (TmCons TyTwo a r)))).
  { eapply ipv_eq_trans; [| exact Hcand].
    eapply ND_ImpE.
    - apply ipv_ax; [constructor | exact (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) dup_step (TmPair cw cw) eq_refl eq_refl (ht_cons_body _ _ _ Ha Hw) (ht_dup_step G HG) Hpcw)].
    - eapply ipv_sub_eq_l; [exact HG | reflexivity | eapply T_Norm; exact Hpcw | | exact Hbound].
      apply ipv_norm_cong; [exact HG | reflexivity | apply ipv_eq_sym; exact Hcand]. }
  eapply ipv_eq_trans; [exact Hunfold |].
  apply ipv_cons_cong_nd; [apply ipv_eq_refl; [constructor | exact Ha] |].
  apply ipv_cons_cong_nd; [apply ipv_eq_refl; [constructor | exact Ha] | exact Heq_tail].
Qed.

(* ========================================================================= *)
(* 8. Target Composition Theorem: dup_bits (neg_bits w) = neg_bits (dup_bits w) *)
(* ========================================================================= *)

Lemma ipv_neg_bits_cong : forall G Delta w1 w2,
  wf_ctx G = true ->
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyW2 (neg_bits w1) (neg_bits w2)).
Proof.
  intros G Delta w1 w2 HG Heq.
  eapply (ipv_eq_cong G Delta TyW2 TyW2 (neg_bits (TmVar 0)) w1 w2).
  - apply ht_neg_bits; [simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity]].
  - exact Heq.
Qed.

Lemma ipv_dup_bits_cong : forall G Delta w1 w2,
  wf_ctx G = true ->
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyW2 (dup_bits w1) (dup_bits w2)).
Proof.
  intros G Delta w1 w2 HG Heq.
  eapply (ipv_eq_cong G Delta TyW2 TyW2 (dup_bits (TmVar 0)) w1 w2).
  - apply ht_dup_bits; [simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity]].
  - exact Heq.
Qed.

Definition phi_comp : fm :=
  FmEq TyW2 (dup_bits (neg_bits (TmVar 0))) (neg_bits (dup_bits (TmVar 0))).

Theorem d2_comp : fp_prv __fp [TyW2] (FmEq TyW2 (dup_bits (neg_bits (TmVar 0))) (neg_bits (dup_bits (TmVar 0)))).
Proof.
  change (fp_prv __fp [TyW2] phi_comp).
  apply ipv_to_prv.
  assert (Hforall : muIPV_nd [] [] (FmForall TyW2 phi_comp)).
  { assert (Hwf_phi : wf_fm [TyW2] phi_comp).
    { apply WF_Eq;
        [ apply ht_dup_bits; [reflexivity | apply ht_neg_bits; [reflexivity | apply T_Var; reflexivity]]
        | apply ht_neg_bits; [reflexivity | apply ht_dup_bits; [reflexivity | apply T_Var; reflexivity]] ]. }
    assert (Hd0_phi : is_Delta0 phi_comp) by (unfold phi_comp; constructor).
    eapply ND_ImpE.
    - apply prv_to_ipv; [constructor | exact (lemma_3_8_b_list_ind [] TyTwo phi_comp eq_refl Hwf_phi Hd0_phi)].
    - apply ND_AndI.
      + (* Base case: w = TmNil TyTwo *)
        simpl.
        assert (Hnn : muIPV_nd [] [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)))
          by (apply prv_to_ipv; [constructor | exact neg_bits_nil]).
        assert (Hdn : muIPV_nd [] [] (FmEq TyW2 (dup_bits (TmNil TyTwo)) (TmNil TyTwo)))
          by (apply prv_to_ipv; [constructor | exact dup_bits_nil]).
        eapply ipv_eq_trans.
        * eapply ipv_eq_trans; [apply ipv_dup_bits_cong; [reflexivity | exact Hnn] | exact Hdn].
        * apply ipv_eq_sym.
          eapply ipv_eq_trans; [apply ipv_neg_bits_cong; [reflexivity | exact Hdn] | exact Hnn].
      + (* Step case: a : TyTwo, w' : TyW2 *)
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        simpl.
        set (Gs := [TyW2; TyTwo]).
        assert (HGs : wf_ctx Gs = true) by reflexivity.
        set (w' := TmVar 0).
        set (a := TmVar 1).
        assert (Hw' : has_type Gs w' TyW2) by (apply T_Var; reflexivity).
        assert (Ha : has_type Gs a TyTwo) by (apply T_Var; reflexivity).
        set (IH_fm := FmEq TyW2 (dup_bits (neg_bits w')) (neg_bits (dup_bits w'))).
        assert (Hwf_IH : wf_fm Gs IH_fm).
        { apply WF_Eq;
            [ apply ht_dup_bits; [reflexivity | apply ht_neg_bits; [reflexivity | exact Hw']]
            | apply ht_neg_bits; [reflexivity | apply ht_dup_bits; [reflexivity | exact Hw']] ]. }
        apply ND_ImpI; [exact Hwf_IH |].
        set (Delta := [IH_fm]).
        assert (HD : Forall (wf_fm Gs) Delta) by (constructor; [exact Hwf_IH | constructor]).
        assert (HIH : muIPV_nd Gs Delta IH_fm) by (apply ND_Hyp; [exact HGs | exact HD | left; reflexivity]).
        assert (Hneg_aw' : muIPV_nd Gs Delta
          (FmEq TyW2 (neg_bits (TmCons TyTwo a w')) (TmCons TyTwo (neg_bit a) (neg_bits w')))).
        { eapply ipv_lift2_eq; [exact neg_bits_cons | reflexivity | reflexivity | exact HGs | exact HD | exact Ha | exact Hw' | reflexivity | reflexivity]. }
        assert (Hdup_neg : muIPV_nd Gs Delta
          (FmEq TyW2
            (dup_bits (TmCons TyTwo (neg_bit a) (neg_bits w')))
            (TmCons TyTwo (neg_bit a) (TmCons TyTwo (neg_bit a) (dup_bits (neg_bits w')))))).
        { eapply ipv_lift2_eq; [exact dup_bits_cons | reflexivity | reflexivity | exact HGs | exact HD | exact (ht_neg_bit Gs a HGs Ha) | exact (ht_neg_bits Gs w' HGs Hw') | reflexivity | reflexivity]. }
        assert (Hdup_aw' : muIPV_nd Gs Delta
          (FmEq TyW2 (dup_bits (TmCons TyTwo a w')) (TmCons TyTwo a (TmCons TyTwo a (dup_bits w'))))).
        { eapply ipv_lift2_eq; [exact dup_bits_cons | reflexivity | reflexivity | exact HGs | exact HD | exact Ha | exact Hw' | reflexivity | reflexivity]. }
        assert (Hneg_c2 : muIPV_nd Gs Delta
          (FmEq TyW2
            (neg_bits (TmCons TyTwo a (dup_bits w')))
            (TmCons TyTwo (neg_bit a) (neg_bits (dup_bits w'))))).
        { eapply ipv_lift2_eq; [exact neg_bits_cons | reflexivity | reflexivity | exact HGs | exact HD | exact Ha | exact (ht_dup_bits Gs w' HGs Hw') | reflexivity | reflexivity]. }
        assert (Hneg_c1 : muIPV_nd Gs Delta
          (FmEq TyW2
            (neg_bits (TmCons TyTwo a (TmCons TyTwo a (dup_bits w'))))
            (TmCons TyTwo (neg_bit a) (neg_bits (TmCons TyTwo a (dup_bits w')))))).
        { eapply ipv_lift2_eq; [exact neg_bits_cons | reflexivity | reflexivity | exact HGs | exact HD | exact Ha | exact (ht_Cons _ _ _ Ha (ht_dup_bits Gs w' HGs Hw')) | reflexivity | reflexivity]. }
        assert (HLHS : muIPV_nd Gs Delta
          (FmEq TyW2
            (dup_bits (neg_bits (TmCons TyTwo a w')))
            (TmCons TyTwo (neg_bit a) (TmCons TyTwo (neg_bit a) (neg_bits (dup_bits w')))))).
        { eapply ipv_eq_trans; [apply ipv_dup_bits_cong; [exact HGs | exact Hneg_aw'] |].
          eapply ipv_eq_trans; [exact Hdup_neg |].
          apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | apply ht_neg_bit; [exact HGs | exact Ha]] |].
          apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | apply ht_neg_bit; [exact HGs | exact Ha]] | exact HIH]. }
        assert (HRHS : muIPV_nd Gs Delta
          (FmEq TyW2
            (neg_bits (dup_bits (TmCons TyTwo a w')))
            (TmCons TyTwo (neg_bit a) (TmCons TyTwo (neg_bit a) (neg_bits (dup_bits w')))))).
        { eapply ipv_eq_trans; [apply ipv_neg_bits_cong; [exact HGs | exact Hdup_aw'] |].
          eapply ipv_eq_trans; [exact Hneg_c1 |].
          apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | apply ht_neg_bit; [exact HGs | exact Ha]] | exact Hneg_c2]. }
        eapply ipv_eq_trans; [exact HLHS | apply ipv_eq_sym; exact HRHS]. }
  assert (Hinst : muIPV_nd [TyW2] [] (fm_subst0 (TmVar 0) phi_comp)).
  { eapply ND_ForallE; [apply T_Var; reflexivity |].
    apply ipv_weaken_closed; [reflexivity | reflexivity | exact Hforall]. }
  replace (fm_subst0 (TmVar 0) phi_comp) with phi_comp in Hinst by reflexivity.
  exact Hinst.
Qed.
