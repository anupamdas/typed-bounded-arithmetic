From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition ones_step : tm :=
  TmCase (TmVar 0)
    TmZeroN1
    (TmCase (TmFst (TmVar 0))
      (TmSnd (TmVar 1))
      (TmSucc (TmSnd (TmVar 1)))).

Definition ones_count (w : tm) : tm :=
  TmIter (FList TyTwo) TyN1 w ones_step w.

(* Typing helpers *)
Lemma has_type_ZeroN1 : forall G, wf_ctx G = true -> has_type G TmZeroN1 TyN1.
Proof.
  intros G HG. unfold TmZeroN1, TyN1, FN1.
  apply T_In; [reflexivity|].
  apply T_Inl; [reflexivity|].
  apply T_Unit; exact HG.
Qed.

Lemma has_type_Succ : forall G n, has_type G n TyN1 -> has_type G (TmSucc n) TyN1.
Proof.
  intros G n Hn. unfold TmSucc, TyN1, FN1.
  apply T_In; [reflexivity|].
  apply T_Inr; [reflexivity | exact Hn].
Qed.

Lemma has_type_FF : forall G, wf_ctx G = true -> has_type G TmFF TyTwo.
Proof.
  intros G HG. unfold TmFF, TyTwo.
  apply T_Inl; [reflexivity | apply T_Unit; exact HG].
Qed.

Lemma has_type_TT : forall G, wf_ctx G = true -> has_type G TmTT TyTwo.
Proof.
  intros G HG. unfold TmTT, TyTwo.
  apply T_Inr; [reflexivity | apply T_Unit; exact HG].
Qed.

Lemma has_type_Nil_W2 : forall G, wf_ctx G = true -> has_type G (TmNil TyTwo) TyW2.
Proof.
  intros G HG. unfold TmNil, TyW2, TyList, FList.
  apply T_In; [reflexivity|].
  unfold unfold_mu; simpl.
  apply T_Inl; [reflexivity | apply T_Unit; exact HG].
Qed.

Lemma has_type_Cons_W2 : forall G a w,
  has_type G a TyTwo -> has_type G w TyW2 -> has_type G (TmCons TyTwo a w) TyW2.
Proof.
  intros G a w Ha Hw. unfold TmCons, TyW2, TyList, FList in *.
  apply T_In; [reflexivity|].
  unfold unfold_mu; simpl.
  apply T_Inr; [reflexivity|].
  apply T_Pair; assumption.
Qed.

Lemma has_type_ones_step : forall G,
  wf_ctx G = true ->
  has_type (ty_subst0 TyN1 (FList TyTwo) :: G) ones_step TyN1.
Proof.
  intros G HG.
  unfold ones_step.
  assert (HG0 : wf_ctx (ty_subst0 TyN1 (FList TyTwo) :: G) = true).
  { simpl. exact HG. }
  assert (HG1 : wf_ctx (TyProd TyTwo TyN1 :: ty_subst0 TyN1 (FList TyTwo) :: G) = true).
  { simpl. exact HG. }
  assert (HG2 : wf_ctx (TyOne :: TyProd TyTwo TyN1 :: ty_subst0 TyN1 (FList TyTwo) :: G) = true).
  { simpl. exact HG. }
  eapply T_Case.
  - apply T_Var; [exact HG0 | reflexivity].
  - apply has_type_ZeroN1. simpl. exact HG.
  - eapply T_Case.
    + eapply T_Fst. apply T_Var; [exact HG1 | reflexivity].
    + eapply T_Snd. apply T_Var; [exact HG2 | reflexivity].
    + apply has_type_Succ. eapply T_Snd. apply T_Var; [exact HG2 | reflexivity].
Qed.

Lemma has_type_ones_count : forall G w,
  wf_ctx G = true -> has_type G w TyW2 -> has_type G (ones_count w) TyN1.
Proof.
  intros G w HG Hw. unfold ones_count.
  eapply T_Iter; [reflexivity | exact Hw | apply has_type_ones_step; exact HG | exact Hw].
Qed.

(* ND helpers *)
Lemma ipv_ax : forall G Delta phi,
  Forall (wf_fm G) Delta -> muPV_axiom Intuitionistic G phi -> muIPV_nd G Delta phi.
Proof. intros; apply ND_Ax; assumption. Qed.

Lemma ipv_eq_sym : forall G Delta sigma s t,
  has_type G s sigma -> has_type G t sigma ->
  muIPV_nd G Delta (FmEq sigma s t) -> muIPV_nd G Delta (FmEq sigma t s).
Proof. intros; eapply nd_eq_sym; [apply muPV_axiom_wf | ..]; eassumption. Qed.

Lemma ipv_cut : forall G Delta phi psi,
  muIPV_nd G Delta phi -> muIPV_nd G (phi :: Delta) psi -> muIPV_nd G Delta psi.
Proof. intros; eapply nd_cut; [apply muPV_axiom_wf | ..]; eassumption. Qed.

Lemma ipv_weaken1 : forall G Delta chi phi,
  wf_fm G chi -> muIPV_nd G Delta phi -> muIPV_nd G (chi :: Delta) phi.
Proof. intros; eapply nd_weaken1; [apply muPV_axiom_wf | ..]; eassumption. Qed.

Lemma ipv_from_nil : forall G Delta phi,
  Forall (wf_fm G) Delta -> muIPV_nd G [] phi -> muIPV_nd G Delta phi.
Proof. intros; eapply nd_from_nil; [apply muPV_axiom_wf | ..]; eassumption. Qed.

Lemma ipv_sub_trans : forall G Delta sigma rho tau x y z,
  Forall (wf_fm G) Delta ->
  has_type G x sigma -> has_type G y rho -> has_type G z tau ->
  muIPV_nd G Delta (FmSub sigma rho x y) ->
  muIPV_nd G Delta (FmSub rho tau y z) ->
  muIPV_nd G Delta (FmSub sigma tau x z).
Proof.
  intros G Delta sigma rho tau x y z HDel Hx Hy Hz Hxy Hyz.
  eapply ND_ImpE.
  - apply ND_Ax; [exact HDel | eapply Ax_S5_Trans; eassumption].
  - apply ND_AndI; assumption.
Qed.

Lemma ipv_norm_mono : forall G Delta sigma tau x y,
  Forall (wf_fm G) Delta ->
  has_type G x sigma -> has_type G y tau ->
  muIPV_nd G Delta (FmSub sigma tau x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm x) (TmNorm y)).
Proof.
  intros G Delta sigma tau x y HDel Hx Hy Hxy.
  eapply ND_ImpE.
  - apply ND_Ax; [exact HDel | eapply Ax_S5_NormMono; eassumption].
  - exact Hxy.
Qed.

Lemma ipv_succ_eq : forall G Delta s t,
  wf_ctx G = true ->
  has_type G s TyN1 -> has_type G t TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 s t) ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc s) (TmSucc t)).
Proof.
  intros G Delta s t HG Hs Ht Heq.
  change (TmSucc s) with (tm_subst0 s (TmSucc (TmVar 0))).
  change (TmSucc t) with (tm_subst0 t (TmSucc (TmVar 0))).
  eapply ipv_eq_cong; [| exact Heq].
  apply has_type_Succ. apply T_Var; [simpl; exact HG | reflexivity].
Qed.

Check Ax_S1.
Check Ax_S2.
Check Ax_S3_L.
Check Ax_S3_R.
Search TmInr muIPV_nd.
Search has_type wf_ctx.
Check tm_subst0_shift.
Check add_succ_r_prv.

Definition _probe_fail : False := I.
