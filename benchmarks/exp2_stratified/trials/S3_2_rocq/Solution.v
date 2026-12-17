From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).

Definition rh_step : tm :=
  TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))).

Definition right_height (t : tm) : tm :=
  TmIter FPureTree TyN1 t rh_step t.

Lemma right_height_subst_check : forall rho t,
  tm_subst rho (right_height t) = right_height (tm_subst rho t).
Proof.
  intros rho t. reflexivity.
Qed.

(* Basic typing and well-formedness helpers *)

Lemma ht_ZeroN1 : forall G, wf_ctx G = true -> has_type G TmZeroN1 TyN1.
Proof.
  intros G HG. apply T_In; [reflexivity|].
  change (unfold_mu FN1) with (TySum TyOne TyN1).
  apply T_Inl; [reflexivity|]. apply T_Unit; exact HG.
Qed.

Lemma ht_Succ : forall G n, has_type G n TyN1 -> has_type G (TmSucc n) TyN1.
Proof.
  intros G n Hn. apply T_In; [reflexivity|].
  change (unfold_mu FN1) with (TySum TyOne TyN1).
  apply T_Inr; [reflexivity| exact Hn].
Qed.

Lemma ht_rh_step : forall G, wf_ctx G = true ->
  has_type (ty_subst0 TyN1 FPureTree :: G) rh_step TyN1.
Proof.
  intros G HG. unfold rh_step.
  assert (HG1 : wf_ctx (TySum TyOne (TyProd TyN1 TyN1) :: G) = true) by (simpl; exact HG).
  eapply T_Case with (sigma := TyOne) (tau := TyProd TyN1 TyN1).
  - apply T_Var; [exact HG1 | reflexivity].
  - apply ht_ZeroN1. simpl. exact HG1.
  - apply ht_Succ. eapply T_Snd.
    apply T_Var; [simpl; exact HG1 | reflexivity].
Qed.

Lemma ht_right_height : forall G t,
  has_type G t TyPureTree -> has_type G (right_height t) TyN1.
Proof.
  intros G t Ht. unfold right_height.
  eapply T_Iter; [reflexivity | exact Ht | | exact Ht].
  apply ht_rh_step. eapply has_type_wf_ctx; exact Ht.
Qed.

Ltac solve_ht :=
  repeat match goal with
  | |- has_type _ _ _ => assumption
  | |- has_type _ (TmVar _) _ => apply T_Var; [reflexivity || assumption | reflexivity]
  | |- has_type _ TmUnit _ => apply T_Unit; (reflexivity || assumption)
  | |- has_type _ TmZeroN1 _ => apply ht_ZeroN1; (reflexivity || assumption)
  | |- has_type _ (TmSucc _) _ => apply ht_Succ
  | |- has_type _ TmLeaf _ => apply has_type_Leaf; (reflexivity || assumption)
  | |- has_type _ (TmNode _ _) _ => apply has_type_Node
  | |- has_type _ (TmPair _ _) _ => apply T_Pair
  | |- has_type _ (TmSnd _) _ => eapply T_Snd
  | |- has_type _ (TmInl _ _ _) _ => apply T_Inl; [reflexivity |]
  | |- has_type _ (TmInr _ _ _) _ => apply T_Inr; [reflexivity |]
  | |- has_type _ (TmIn _ _) _ => apply T_In; [reflexivity |]
  | |- has_type _ rh_step _ => apply ht_rh_step; (reflexivity || assumption)
  | |- has_type _ (TmNorm _) _ => eapply T_Norm
  | |- has_type _ (TmAdd _ _) _ => apply T_Add
  | |- has_type _ (TmIter FPureTree TyN1 _ rh_step _) _ => eapply T_Iter; [reflexivity | | apply ht_rh_step; (reflexivity || assumption) |]
  | |- has_type _ (right_height _) _ => apply ht_right_height
  end.

Ltac solve_wf :=
  repeat (apply Forall_cons || apply Forall_nil ||
          apply WF_Bot || apply WF_Top || apply WF_Eq || apply WF_Sub ||
          apply WF_And || apply WF_Or || apply WF_Imp ||
          apply WF_Forall || apply WF_Exists ||
          apply wf_fm_Not || apply wf_fm_Iff ||
          reflexivity || assumption || solve_ht).

(* ND combinator wrappers for muIPV *)

Lemma ipv_ax : forall G Delta phi,
  Forall (wf_fm G) Delta -> muPV_axiom Intuitionistic G phi -> muIPV_nd G Delta phi.
Proof. intros. apply ND_Ax; auto. Qed.

Lemma ipv_eq_sym : forall G Delta sigma s t,
  has_type G s sigma -> has_type G t sigma ->
  muIPV_nd G Delta (FmEq sigma s t) -> muIPV_nd G Delta (FmEq sigma t s).
Proof.
  intros. eapply nd_eq_sym; [apply muPV_axiom_wf | eauto | eauto | eauto].
Qed.

Lemma ipv_from_nil : forall G Delta phi,
  Forall (wf_fm G) Delta -> muIPV_nd G [] phi -> muIPV_nd G Delta phi.
Proof.
  intros. eapply nd_from_nil; [apply muPV_axiom_wf | eauto | eauto].
Qed.

Lemma ipv_subst : forall G1 G2 sub Delta phi,
  nd_prv Intuitionistic (muPV_axiom Intuitionistic) G1 Delta phi ->
  wf_ctx G2 = true ->
  (forall x a, nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
  muIPV_nd G2 (map (fm_subst sub) Delta) (fm_subst sub phi).
Proof.
  intros. eapply nd_subst; [apply muPV_axiom_wf | eauto | eauto | eauto].
Qed.

(* Congruence and arithmetic/substructure combinators via nd_subst *)

Lemma succ_cong_schema :
  muIPV_nd [TyN1; TyN1] []
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1)) (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
Proof.
  apply ND_ImpI; [solve_wf|].
  eapply ND_EqE with (sigma := TyN1) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | cbn [In]; left; reflexivity].
  - change (fm_subst0 (TmVar 0) (FmEq TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0))))
      with (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 0))).
    apply ND_EqI; [solve_wf | solve_ht].
Qed.

Lemma ipv_succ_cong : forall G Delta s t,
  Forall (wf_fm G) Delta -> has_type G s TyN1 -> has_type G t TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 s t) ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc s) (TmSucc t)).
Proof.
  intros G Delta s t Hwf Hs Ht Heq.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; exact Hs).
  pose (sub := fun i => match i with 0 => s | 1 => t | _ => TmUnit end).
  assert (Hinst := ipv_subst [TyN1; TyN1] G sub [] _ succ_cong_schema HG).
  change (map (fm_subst sub) []) with (@nil fm) in Hinst.
  change (fm_subst sub (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1)) (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))))
    with (FmImp (FmEq TyN1 s t) (FmEq TyN1 (TmSucc s) (TmSucc t))) in Hinst.
  assert (Himp : muIPV_nd G Delta (FmImp (FmEq TyN1 s t) (FmEq TyN1 (TmSucc s) (TmSucc t)))).
  { apply ipv_from_nil; [exact Hwf|]. apply Hinst.
    intros [| [| x]] a Ha; simpl in Ha; inversion Ha; subst; unfold sub; assumption. }
  eapply ND_ImpE; eauto.
Qed.

Lemma norm_cong_schema : forall sigma, is_closed sigma = true ->
  muIPV_nd [sigma; sigma] []
    (FmImp (FmEq sigma (TmVar 0) (TmVar 1)) (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
Proof.
  intros sigma Hc.
  assert (HwfG : wf_ctx [sigma; sigma] = true) by (simpl; rewrite Hc; reflexivity).
  assert (HwfG3 : wf_ctx [sigma; sigma; sigma] = true) by (simpl; rewrite Hc; reflexivity).
  apply ND_ImpI; [apply WF_Eq; apply T_Var; [exact HwfG | reflexivity]|].
  eapply ND_EqE with (sigma := sigma) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 0))).
  - apply WF_Eq; apply T_Norm with (sigma := sigma); apply T_Var; [exact HwfG3 | reflexivity].
  - apply ND_Hyp; [exact HwfG | apply Forall_cons; [apply WF_Eq; apply T_Var; [exact HwfG | reflexivity] | apply Forall_nil] | cbn [In]; left; reflexivity].
  - change (fm_subst0 (TmVar 0) (FmEq TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))
      with (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 0))).
    apply ND_EqI; [apply Forall_cons; [apply WF_Eq; apply T_Var; [exact HwfG | reflexivity] | apply Forall_nil] | apply T_Norm with (sigma := sigma); apply T_Var; [exact HwfG | reflexivity]].
Qed.

Lemma ipv_norm_cong : forall G Delta sigma s t,
  is_closed sigma = true -> Forall (wf_fm G) Delta ->
  has_type G s sigma -> has_type G t sigma ->
  muIPV_nd G Delta (FmEq sigma s t) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm s) (TmNorm t)).
Proof.
  intros G Delta sigma s t Hc Hwf Hs Ht Heq.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; exact Hs).
  pose (sub := fun i => match i with 0 => s | 1 => t | _ => TmUnit end).
  assert (Hinst := ipv_subst [sigma; sigma] G sub [] _ (norm_cong_schema sigma Hc) HG).
  change (map (fm_subst sub) []) with (@nil fm) in Hinst.
  change (fm_subst sub (FmImp (FmEq sigma (TmVar 0) (TmVar 1)) (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))
    with (FmImp (FmEq sigma s t) (FmEq TyN1 (TmNorm s) (TmNorm t))) in Hinst.
  assert (Himp : muIPV_nd G Delta (FmImp (FmEq sigma s t) (FmEq TyN1 (TmNorm s) (TmNorm t)))).
  { apply ipv_from_nil; [exact Hwf|]. apply Hinst.
    intros [| [| x]] a Ha; simpl in Ha; inversion Ha; subst; unfold sub; assumption. }
  eapply ND_ImpE; eauto.
Qed.

Lemma sub_rewrite_l_schema :
  muIPV_nd [TyN1; TyN1; TyN1] []
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1))
      (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2)) (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2)))).
Proof.
  apply ND_ImpI; [solve_wf|].
  apply ND_ImpI; [solve_wf|].
  eapply ND_EqE with (sigma := TyN1) (s := TmVar 0) (t := TmVar 1)
    (phi := FmSub TyN1 TyN1 (TmVar 0) (TmVar 3)).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | cbn [In]; right; left; reflexivity].
  - change (fm_subst0 (TmVar 0) (FmSub TyN1 TyN1 (TmVar 0) (TmVar 3)))
      with (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2)).
    apply ND_Hyp; [reflexivity | solve_wf | cbn [In]; left; reflexivity].
Qed.

Lemma ipv_sub_rewrite_l : forall G Delta s t b,
  Forall (wf_fm G) Delta ->
  has_type G s TyN1 -> has_type G t TyN1 -> has_type G b TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 s t) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 s b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 t b).
Proof.
  intros G Delta s t b Hwf Hs Ht Hb Heq Hsub.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; exact Hs).
  pose (sub := fun i => match i with 0 => s | 1 => t | 2 => b | _ => TmUnit end).
  assert (Hinst := ipv_subst [TyN1; TyN1; TyN1] G sub [] _ sub_rewrite_l_schema HG).
  change (map (fm_subst sub) []) with (@nil fm) in Hinst.
  change (fm_subst sub (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1))
                         (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2)) (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2)))))
    with (FmImp (FmEq TyN1 s t) (FmImp (FmSub TyN1 TyN1 s b) (FmSub TyN1 TyN1 t b))) in Hinst.
  assert (Himp : muIPV_nd G Delta (FmImp (FmEq TyN1 s t) (FmImp (FmSub TyN1 TyN1 s b) (FmSub TyN1 TyN1 t b)))).
  { apply ipv_from_nil; [exact Hwf|]. apply Hinst.
    intros [| [| [| x]]] a Ha; simpl in Ha; inversion Ha; subst; unfold sub; assumption. }
  eapply ND_ImpE; [eapply ND_ImpE; eauto | exact Hsub].
Qed.

Lemma sub_rewrite_r_schema :
  muIPV_nd [TyN1; TyN1; TyN1] []
    (FmImp (FmEq TyN1 (TmVar 1) (TmVar 2))
      (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)) (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2)))).
Proof.
  apply ND_ImpI; [solve_wf|].
  apply ND_ImpI; [solve_wf|].
  eapply ND_EqE with (sigma := TyN1) (s := TmVar 1) (t := TmVar 2)
    (phi := FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | cbn [In]; right; left; reflexivity].
  - change (fm_subst0 (TmVar 1) (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)))
      with (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)).
    apply ND_Hyp; [reflexivity | solve_wf | cbn [In]; left; reflexivity].
Qed.

Lemma ipv_sub_rewrite_r : forall G Delta a s t,
  Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G s TyN1 -> has_type G t TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 s t) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a s) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a t).
Proof.
  intros G Delta a s t Hwf Ha Hs Ht Heq Hsub.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; exact Ha).
  pose (sub := fun i => match i with 0 => a | 1 => s | 2 => t | _ => TmUnit end).
  assert (Hinst := ipv_subst [TyN1; TyN1; TyN1] G sub [] _ sub_rewrite_r_schema HG).
  change (map (fm_subst sub) []) with (@nil fm) in Hinst.
  change (fm_subst sub (FmImp (FmEq TyN1 (TmVar 1) (TmVar 2))
                         (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)) (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2)))))
    with (FmImp (FmEq TyN1 s t) (FmImp (FmSub TyN1 TyN1 a s) (FmSub TyN1 TyN1 a t))) in Hinst.
  assert (Himp : muIPV_nd G Delta (FmImp (FmEq TyN1 s t) (FmImp (FmSub TyN1 TyN1 a s) (FmSub TyN1 TyN1 a t)))).
  { apply ipv_from_nil; [exact Hwf|]. apply Hinst.
    intros [| [| [| x]]] a0 Ha0; simpl in Ha0; inversion Ha0; subst; unfold sub; assumption. }
  eapply ND_ImpE; [eapply ND_ImpE; eauto | exact Hsub].
Qed.

Lemma ipv_sub_trans : forall G Delta sigma rho tau x y z,
  Forall (wf_fm G) Delta ->
  has_type G x sigma -> has_type G y rho -> has_type G z tau ->
  muIPV_nd G Delta (FmSub sigma rho x y) ->
  muIPV_nd G Delta (FmSub rho tau y z) ->
  muIPV_nd G Delta (FmSub sigma tau x z).
Proof.
  intros G Delta sigma rho tau x y z Hwf Hx Hy Hz Hxy Hyz.
  eapply ND_ImpE.
  - apply ipv_ax; [exact Hwf | apply Ax_S5_Trans; eauto].
  - apply ND_AndI; assumption.
Qed.

Lemma ipv_le_add_l : forall G Delta a b,
  Forall (wf_fm G) Delta -> has_type G a TyN1 -> has_type G b TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b (TmAdd a b)).
Proof.
  intros G Delta a b Hwf Ha Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; exact Ha).
  assert (Hbase : muIPV_nd [TyN1; TyN1] [] (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1)))).
  { apply prv_to_ipv; [constructor | exact le_add_l_prv]. }
  pose (sub := fun i => match i with 0 => a | 1 => b | _ => TmUnit end).
  assert (Hinst := ipv_subst [TyN1; TyN1] G sub [] _ Hbase HG).
  change (map (fm_subst sub) []) with (@nil fm) in Hinst.
  change (fm_subst sub (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1))))
    with (FmSub TyN1 TyN1 b (TmAdd a b)) in Hinst.
  apply ipv_from_nil; [exact Hwf|].
  apply Hinst.
  intros [| [| x]] t Ht; simpl in Ht; inversion Ht; subst; unfold sub; assumption.
Qed.

(* Norm simplifications for ZeroN1, Leaf, Node *)

Lemma norm_ZeroN1_3 : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm TmZeroN1) (TmSucc (TmSucc (TmSucc TmZeroN1)))).
Proof.
  intros G Delta HG Hwf.
  eapply ipv_eq_trans.
  - apply ipv_ax; [exact Hwf|]. apply Ax_N2_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Unit; exact HG]].
  - apply ipv_succ_cong; [exact Hwf | apply T_Norm with (sigma := TySum TyOne TyN1); apply T_Inl; [reflexivity | apply T_Unit; exact HG] | apply ht_Succ; apply ht_Succ; apply ht_ZeroN1; exact HG |].
    eapply ipv_eq_trans.
    + apply ipv_ax; [exact Hwf|]. apply Ax_N2_Inl; [reflexivity | apply T_Unit; exact HG].
    + apply ipv_succ_cong; [exact Hwf | apply T_Norm with (sigma := TyOne); apply T_Unit; exact HG | apply ht_Succ; apply ht_ZeroN1; exact HG |].
      apply ipv_ax; [exact Hwf|]. apply Ax_N2_Unit; exact HG.
Qed.

Lemma norm_Leaf_3 : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm TmLeaf) (TmSucc (TmSucc (TmSucc TmZeroN1)))).
Proof.
  intros G Delta HG Hwf.
  eapply ipv_eq_trans.
  - apply ipv_ax; [exact Hwf|]. apply Ax_N2_In; [exact is_closed_TyPureTree |].
    apply T_Inl; [reflexivity | apply T_Unit; exact HG].
  - apply ipv_succ_cong; [exact Hwf | apply T_Norm with (sigma := TySum TyOne (TyProd TyPureTree TyPureTree)); apply T_Inl; [reflexivity | apply T_Unit; exact HG] | apply ht_Succ; apply ht_Succ; apply ht_ZeroN1; exact HG |].
    eapply ipv_eq_trans.
    + apply ipv_ax; [exact Hwf|]. apply Ax_N2_Inl; [reflexivity | apply T_Unit; exact HG].
    + apply ipv_succ_cong; [exact Hwf | apply T_Norm with (sigma := TyOne); apply T_Unit; exact HG | apply ht_Succ; apply ht_ZeroN1; exact HG |].
      apply ipv_ax; [exact Hwf|]. apply Ax_N2_Unit; exact HG.
Qed.

Lemma norm_Node_eq : forall G Delta l r,
  Forall (wf_fm G) Delta ->
  has_type G l TyPureTree -> has_type G r TyPureTree ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmNode l r)) (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm l) (TmNorm r)))))).
Proof.
  intros G Delta l r Hwf Hl Hr.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; exact Hl).
  eapply ipv_eq_trans.
  - apply ipv_ax; [exact Hwf|]. apply Ax_N2_In; [exact is_closed_TyPureTree |].
    apply T_Inr; [reflexivity | apply T_Pair; assumption].
  - apply ipv_succ_cong; [exact Hwf | apply T_Norm with (sigma := TySum TyOne (TyProd TyPureTree TyPureTree)); apply T_Inr; [reflexivity | apply T_Pair; assumption] | apply ht_Succ; apply ht_Succ; apply T_Add; eapply T_Norm; eassumption |].
    eapply ipv_eq_trans.
    + apply ipv_ax; [exact Hwf|]. apply Ax_N2_Inr; [reflexivity | apply T_Pair; assumption].
    + apply ipv_succ_cong; [exact Hwf | apply T_Norm with (sigma := TyProd TyPureTree TyPureTree); apply T_Pair; assumption | apply ht_Succ; apply T_Add; eapply T_Norm; eassumption |].
      apply ipv_ax; [exact Hwf|]. apply Ax_N2_Pair; assumption.
Qed.

Lemma norm_r_le_norm_Node : forall G Delta l r,
  Forall (wf_fm G) Delta ->
  has_type G l TyPureTree -> has_type G r TyPureTree ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm (TmNode l r))).
Proof.
  intros G Delta l r Hwf Hl Hr.
  assert (Hn1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmAdd (TmNorm l) (TmNorm r)))).
  { apply ipv_le_add_l; [exact Hwf | eapply T_Norm; exact Hl | eapply T_Norm; exact Hr]. }
  assert (Hn2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm l) (TmNorm r))
                                   (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm l) (TmNorm r))))))).
  { assert (Hadd : has_type G (TmAdd (TmNorm l) (TmNorm r)) TyN1) by (apply T_Add; eapply T_Norm; eauto).
    eapply ipv_sub_trans; [exact Hwf | exact Hadd | apply ht_Succ; exact Hadd | apply ht_Succ; apply ht_Succ; apply ht_Succ; exact Hadd | apply n_sub_succ_n_nd; assumption |].
    eapply ipv_sub_trans; [exact Hwf | apply ht_Succ; exact Hadd | apply ht_Succ; apply ht_Succ; exact Hadd | apply ht_Succ; apply ht_Succ; apply ht_Succ; exact Hadd | apply n_sub_succ_n_nd; [exact Hwf | apply ht_Succ; exact Hadd] | apply n_sub_succ_n_nd; [exact Hwf | apply ht_Succ; apply ht_Succ; exact Hadd]]. }
  eapply ipv_sub_rewrite_r; [exact Hwf | eapply T_Norm; exact Hr | | eapply T_Norm; apply has_type_Node; assumption | |].
  - apply ht_Succ; apply ht_Succ; apply ht_Succ; apply T_Add; eapply T_Norm; eauto.
  - apply ipv_eq_sym; [eapply T_Norm; apply has_type_Node; assumption | apply ht_Succ; apply ht_Succ; apply ht_Succ; apply T_Add; eapply T_Norm; eauto | apply norm_Node_eq; assumption].
  - eapply ipv_sub_trans; [exact Hwf | eapply T_Norm; exact Hr | apply T_Add; eapply T_Norm; eauto | apply ht_Succ; apply ht_Succ; apply ht_Succ; apply T_Add; eapply T_Norm; eauto | exact Hn1 | exact Hn2].
Qed.

(* Iter candidate unfolding for Leaf and Node *)

Lemma leaf_cand_schema :
  muIPV_nd [TyPureTree] []
    (FmEq TyN1
      (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) rh_step (TmVar 0))
      TmZeroN1).
Proof.
  unfold iter_step_cand.
  set (iter_branch := TmIter FPureTree TyN1 (TmVar 0) (tm_ren (up_ren S) rh_step) (tm_shift (TmVar 0))).
  assert (Hbr : has_type_branches [TyPureTree] [TyPureTree] [TyN1] [iter_branch]).
  { constructor; [| constructor].
    unfold iter_branch.
    change (tm_ren (up_ren S) rh_step) with rh_step.
    change (tm_shift (TmVar 0)) with (TmVar 1).
    solve_ht. }
  assert (Hmap1 : muIPV_nd [TyPureTree] []
    (FmEq (TySum TyOne (TyProd TyN1 TyN1))
      (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [iter_branch])
      (TmInl TyOne (TyProd TyN1 TyN1) (TmMap TyOne TmUnit [iter_branch])))).
  { apply ipv_ax; [constructor|].
    change (TySum TyOne (TyProd TyN1 TyN1)) with (TySum (ty_inst [TyN1] TyOne) (ty_inst [TyN1] (TyProd (TyVar 0) (TyVar 0)))).
    apply Ax_D5_SumL with (G1 := TyOne) (G2 := TyProd (TyVar 0) (TyVar 0)) (alphas := [TyPureTree]) (betas := [TyN1]);
      try reflexivity; [exact Hbr | solve_ht]. }
  assert (Hmap2 : muIPV_nd [TyPureTree] []
    (FmEq TyOne (TmMap TyOne TmUnit [iter_branch]) TmUnit)).
  { apply ipv_ax; [constructor|].
    apply Ax_D5_One with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; exact Hbr. }
  assert (Hmap : muIPV_nd [TyPureTree] []
    (FmEq (TySum TyOne (TyProd TyN1 TyN1))
      (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [iter_branch])
      (TmInl TyOne (TyProd TyN1 TyN1) TmUnit))).
  { eapply ipv_eq_trans; [exact Hmap1|].
    eapply ND_EqE with (sigma := TyOne) (s := TmMap TyOne TmUnit [iter_branch]) (t := TmUnit)
      (phi := FmEq (TySum TyOne (TyProd TyN1 TyN1))
                (TmInl TyOne (TyProd TyN1 TyN1) (TmMap TyOne TmUnit [tm_shift iter_branch]))
                (TmInl TyOne (TyProd TyN1 TyN1) (TmVar 0))).
    - apply WF_Eq; apply T_Inl; [reflexivity | | reflexivity | solve_ht].
      apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht |].
      constructor; [| constructor].
      change (tm_shift iter_branch) with (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 2)).
      solve_ht.
    - exact Hmap2.
    - change (fm_subst0 (TmMap TyOne TmUnit [iter_branch])
                (FmEq (TySum TyOne (TyProd TyN1 TyN1))
                  (TmInl TyOne (TyProd TyN1 TyN1) (TmMap TyOne TmUnit [tm_shift iter_branch]))
                  (TmInl TyOne (TyProd TyN1 TyN1) (TmVar 0))))
        with (FmEq (TySum TyOne (TyProd TyN1 TyN1))
               (TmInl TyOne (TyProd TyN1 TyN1) (TmMap TyOne TmUnit [iter_branch]))
               (TmInl TyOne (TyProd TyN1 TyN1) (TmMap TyOne TmUnit [iter_branch]))).
      apply ND_EqI; [constructor|].
      apply T_Inl; [reflexivity|]. apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht | exact Hbr]. }
  assert (Hbeta : muIPV_nd [TyPureTree] []
    (FmEq TyN1 (TmCase (TmInl TyOne (TyProd TyN1 TyN1) TmUnit) TmZeroN1 (TmSucc (TmSnd (TmVar 0)))) TmZeroN1)).
  { change TmZeroN1 with (tm_subst0 TmUnit TmZeroN1) at 2.
    apply ipv_ax; [constructor|].
    apply Ax_D3_BetaL with (sigma := TyOne) (tau := TyProd TyN1 TyN1); try reflexivity; solve_ht. }
  eapply ipv_eq_trans; [| exact Hbeta].
  change (tm_subst0 (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [iter_branch]) rh_step)
    with (TmCase (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [iter_branch]) TmZeroN1 (TmSucc (TmSnd (TmVar 0)))).
  eapply ND_EqE with (sigma := TySum TyOne (TyProd TyN1 TyN1))
    (s := TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [iter_branch])
    (t := TmInl TyOne (TyProd TyN1 TyN1) TmUnit)
    (phi := FmEq TyN1
              (TmCase (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [tm_shift iter_branch]) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
              (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))).
  - apply WF_Eq.
    + eapply T_Case with (sigma := TyOne) (tau := TyProd TyN1 TyN1); [| solve_ht | solve_ht].
      apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht|].
      constructor; [| constructor].
      change (tm_shift iter_branch) with (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 2)).
      solve_ht.
    + eapply T_Case with (sigma := TyOne) (tau := TyProd TyN1 TyN1); solve_ht.
  - exact Hmap.
  - change (fm_subst0 (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [iter_branch])
              (FmEq TyN1
                (TmCase (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [tm_shift iter_branch]) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
                (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))))
      with (FmEq TyN1
              (TmCase (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [iter_branch]) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
              (TmCase (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [iter_branch]) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))).
    apply ND_EqI; [constructor|].
    eapply T_Case with (sigma := TyOne) (tau := TyProd TyN1 TyN1); [| solve_ht | solve_ht].
    apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht | exact Hbr].
Qed.

Lemma node_cand_schema :
  muIPV_nd [TyPureTree; TyPureTree; TyPureTree] []
    (FmEq TyN1
      (iter_step_cand FPureTree TyN1
        (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1)))
        rh_step (TmVar 2))
      (TmSucc (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 2)))).
Proof.
  unfold iter_step_cand.
  set (v := TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))).
  set (iter_branch := TmIter FPureTree TyN1 (TmVar 0) (tm_ren (up_ren S) rh_step) (tm_shift (TmVar 2))).
  assert (Hv_ht : has_type [TyPureTree; TyPureTree; TyPureTree] v (unfold_mu FPureTree)).
  { unfold v. change (unfold_mu FPureTree) with (TySum TyOne (TyProd TyPureTree TyPureTree)). solve_ht. }
  assert (Hbr : has_type_branches [TyPureTree; TyPureTree; TyPureTree] [TyPureTree] [TyN1] [iter_branch]).
  { constructor; [| constructor].
    unfold iter_branch.
    change (tm_ren (up_ren S) rh_step) with rh_step.
    change (tm_shift (TmVar 2)) with (TmVar 3).
    solve_ht. }
  assert (Hmap1 : muIPV_nd [TyPureTree; TyPureTree; TyPureTree] []
    (FmEq (TySum TyOne (TyProd TyN1 TyN1))
      (TmMap FPureTree v [iter_branch])
      (TmInr TyOne (TyProd TyN1 TyN1) (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [iter_branch])))).
  { apply ipv_ax; [constructor|].
    change (TySum TyOne (TyProd TyN1 TyN1)) with (TySum (ty_inst [TyN1] TyOne) (ty_inst [TyN1] (TyProd (TyVar 0) (TyVar 0)))).
    apply Ax_D5_SumR with (G1 := TyOne) (G2 := TyProd (TyVar 0) (TyVar 0)) (alphas := [TyPureTree]) (betas := [TyN1]);
      try reflexivity; [exact Hbr | solve_ht]. }
  assert (Hmap2 : muIPV_nd [TyPureTree; TyPureTree; TyPureTree] []
    (FmEq (TyProd TyN1 TyN1)
      (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [iter_branch])
      (TmPair (TmMap (TyVar 0) (TmVar 0) [iter_branch]) (TmMap (TyVar 0) (TmVar 1) [iter_branch])))).
  { apply ipv_ax; [constructor|].
    change (TyProd TyN1 TyN1) with (TyProd (ty_inst [TyN1] (TyVar 0)) (ty_inst [TyN1] (TyVar 0))).
    apply Ax_D5_Prod with (G1 := TyVar 0) (G2 := TyVar 0) (alphas := [TyPureTree]) (betas := [TyN1]);
      try reflexivity; [exact Hbr | solve_ht | solve_ht]. }
  assert (Hmap_v0 : muIPV_nd [TyPureTree; TyPureTree; TyPureTree] []
    (FmEq TyN1 (TmMap (TyVar 0) (TmVar 0) [iter_branch]) (TmIter FPureTree TyN1 (TmVar 0) rh_step (TmVar 2)))).
  { change (TmIter FPureTree TyN1 (TmVar 0) rh_step (TmVar 2)) with (tm_subst0 (TmVar 0) iter_branch).
    apply ipv_ax; [constructor|].
    eapply Ax_D5_Var with (alphas := [TyPureTree]) (betas := [TyN1]) (i := 0);
      try reflexivity; [exact Hbr | solve_ht]. }
  assert (Hmap_v1 : muIPV_nd [TyPureTree; TyPureTree; TyPureTree] []
    (FmEq TyN1 (TmMap (TyVar 0) (TmVar 1) [iter_branch]) (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 2)))).
  { change (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 2)) with (tm_subst0 (TmVar 1) iter_branch).
    apply ipv_ax; [constructor|].
    eapply Ax_D5_Var with (alphas := [TyPureTree]) (betas := [TyN1]) (i := 0);
      try reflexivity; [exact Hbr | solve_ht]. }
  set (lhs_rec := TmIter FPureTree TyN1 (TmVar 0) rh_step (TmVar 2)).
  set (rhs_rec := TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 2)).
  assert (Hlhs_ht : has_type [TyPureTree; TyPureTree; TyPureTree] lhs_rec TyN1) by (unfold lhs_rec; solve_ht).
  assert (Hrhs_ht : has_type [TyPureTree; TyPureTree; TyPureTree] rhs_rec TyN1) by (unfold rhs_rec; solve_ht).
  assert (Hpair1 : muIPV_nd [TyPureTree; TyPureTree; TyPureTree] []
    (FmEq (TyProd TyN1 TyN1)
      (TmPair (TmMap (TyVar 0) (TmVar 0) [iter_branch]) (TmMap (TyVar 0) (TmVar 1) [iter_branch]))
      (TmPair lhs_rec (TmMap (TyVar 0) (TmVar 1) [iter_branch])))).
  { eapply ND_EqE with (sigma := TyN1) (s := TmMap (TyVar 0) (TmVar 0) [iter_branch]) (t := lhs_rec)
      (phi := FmEq (TyProd TyN1 TyN1)
                (TmPair (TmMap (TyVar 0) (TmVar 1) [tm_shift iter_branch]) (TmMap (TyVar 0) (TmVar 2) [tm_shift iter_branch]))
                (TmPair (TmVar 0) (TmMap (TyVar 0) (TmVar 2) [tm_shift iter_branch]))).
    - apply WF_Eq; apply T_Pair.
      + apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht|].
        constructor; [| constructor]. change (tm_shift iter_branch) with (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 4)). solve_ht.
      + apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht|].
        constructor; [| constructor]. change (tm_shift iter_branch) with (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 4)). solve_ht.
      + solve_ht.
      + apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht|].
        constructor; [| constructor]. change (tm_shift iter_branch) with (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 4)). solve_ht.
    - exact Hmap_v0.
    - change (fm_subst0 (TmMap (TyVar 0) (TmVar 0) [iter_branch])
                (FmEq (TyProd TyN1 TyN1)
                  (TmPair (TmMap (TyVar 0) (TmVar 1) [tm_shift iter_branch]) (TmMap (TyVar 0) (TmVar 2) [tm_shift iter_branch]))
                  (TmPair (TmVar 0) (TmMap (TyVar 0) (TmVar 2) [tm_shift iter_branch]))))
        with (FmEq (TyProd TyN1 TyN1)
                (TmPair (TmMap (TyVar 0) (TmVar 0) [iter_branch]) (TmMap (TyVar 0) (TmVar 1) [iter_branch]))
                (TmPair (TmMap (TyVar 0) (TmVar 0) [iter_branch]) (TmMap (TyVar 0) (TmVar 1) [iter_branch]))).
      apply ND_EqI; [constructor|].
      apply T_Pair; apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; try solve_ht; exact Hbr. }
  assert (Hpair2 : muIPV_nd [TyPureTree; TyPureTree; TyPureTree] []
    (FmEq (TyProd TyN1 TyN1)
      (TmPair lhs_rec (TmMap (TyVar 0) (TmVar 1) [iter_branch]))
      (TmPair lhs_rec rhs_rec))).
  { eapply ND_EqE with (sigma := TyN1) (s := TmMap (TyVar 0) (TmVar 1) [iter_branch]) (t := rhs_rec)
      (phi := FmEq (TyProd TyN1 TyN1)
                (TmPair (tm_shift lhs_rec) (TmMap (TyVar 0) (TmVar 2) [tm_shift iter_branch]))
                (TmPair (tm_shift lhs_rec) (TmVar 0))).
    - assert (Hlhs_sh : has_type [TyN1; TyPureTree; TyPureTree; TyPureTree] (tm_shift lhs_rec) TyN1).
      { unfold lhs_rec. change (tm_shift (TmIter FPureTree TyN1 (TmVar 0) rh_step (TmVar 2))) with (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 3)). solve_ht. }
      apply WF_Eq; apply T_Pair; [exact Hlhs_sh | | exact Hlhs_sh | solve_ht].
      apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht|].
      constructor; [| constructor]. change (tm_shift iter_branch) with (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 4)). solve_ht.
    - exact Hmap_v1.
    - change (fm_subst0 (TmMap (TyVar 0) (TmVar 1) [iter_branch])
                (FmEq (TyProd TyN1 TyN1)
                  (TmPair (tm_shift lhs_rec) (TmMap (TyVar 0) (TmVar 2) [tm_shift iter_branch]))
                  (TmPair (tm_shift lhs_rec) (TmVar 0))))
        with (FmEq (TyProd TyN1 TyN1)
                (TmPair lhs_rec (TmMap (TyVar 0) (TmVar 1) [iter_branch]))
                (TmPair lhs_rec (TmMap (TyVar 0) (TmVar 1) [iter_branch]))).
      apply ND_EqI; [constructor|].
      apply T_Pair; [exact Hlhs_ht|].
      apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht | exact Hbr]. }
  assert (Hmap_pair : muIPV_nd [TyPureTree; TyPureTree; TyPureTree] []
    (FmEq (TyProd TyN1 TyN1)
      (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [iter_branch])
      (TmPair lhs_rec rhs_rec))).
  { eapply ipv_eq_trans; [exact Hmap2 | eapply ipv_eq_trans; [exact Hpair1 | exact Hpair2]]. }
  assert (Hmap : muIPV_nd [TyPureTree; TyPureTree; TyPureTree] []
    (FmEq (TySum TyOne (TyProd TyN1 TyN1))
      (TmMap FPureTree v [iter_branch])
      (TmInr TyOne (TyProd TyN1 TyN1) (TmPair lhs_rec rhs_rec)))).
  { eapply ipv_eq_trans; [exact Hmap1|].
    eapply ND_EqE with (sigma := TyProd TyN1 TyN1)
      (s := TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [iter_branch])
      (t := TmPair lhs_rec rhs_rec)
      (phi := FmEq (TySum TyOne (TyProd TyN1 TyN1))
                (TmInr TyOne (TyProd TyN1 TyN1) (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 1) (TmVar 2)) [tm_shift iter_branch]))
                (TmInr TyOne (TyProd TyN1 TyN1) (TmVar 0))).
    - apply WF_Eq; apply T_Inr; try reflexivity; [| solve_ht].
      apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht|].
      constructor; [| constructor]. change (tm_shift iter_branch) with (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 4)). solve_ht.
    - exact Hmap_pair.
    - change (fm_subst0 (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [iter_branch])
                (FmEq (TySum TyOne (TyProd TyN1 TyN1))
                  (TmInr TyOne (TyProd TyN1 TyN1) (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 1) (TmVar 2)) [tm_shift iter_branch]))
                  (TmInr TyOne (TyProd TyN1 TyN1) (TmVar 0))))
        with (FmEq (TySum TyOne (TyProd TyN1 TyN1))
                (TmInr TyOne (TyProd TyN1 TyN1) (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [iter_branch]))
                (TmInr TyOne (TyProd TyN1 TyN1) (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [iter_branch]))).
      apply ND_EqI; [constructor|].
      apply T_Inr; [reflexivity|].
      apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht | exact Hbr]. }
  assert (Hbeta : muIPV_nd [TyPureTree; TyPureTree; TyPureTree] []
    (FmEq TyN1
      (TmCase (TmInr TyOne (TyProd TyN1 TyN1) (TmPair lhs_rec rhs_rec)) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
      (TmSucc (TmSnd (TmPair lhs_rec rhs_rec))))).
  { change (TmSucc (TmSnd (TmPair lhs_rec rhs_rec))) with (tm_subst0 (TmPair lhs_rec rhs_rec) (TmSucc (TmSnd (TmVar 0)))).
    apply ipv_ax; [constructor|].
    apply Ax_D3_BetaR with (sigma := TyOne) (tau := TyProd TyN1 TyN1); try reflexivity; solve_ht. }
  assert (Hsnd : muIPV_nd [TyPureTree; TyPureTree; TyPureTree] []
    (FmEq TyN1 (TmSucc (TmSnd (TmPair lhs_rec rhs_rec))) (TmSucc rhs_rec))).
  { apply ipv_succ_cong; [constructor | eapply T_Snd; apply T_Pair; solve_ht | exact Hrhs_ht |].
    apply ipv_ax; [constructor|]. apply Ax_D2_Snd with (sigma := TyN1); solve_ht. }
  eapply ipv_eq_trans; [| eapply ipv_eq_trans; [exact Hbeta | exact Hsnd]].
  change (tm_subst0 (TmMap FPureTree v [iter_branch]) rh_step)
    with (TmCase (TmMap FPureTree v [iter_branch]) TmZeroN1 (TmSucc (TmSnd (TmVar 0)))).
  eapply ND_EqE with (sigma := TySum TyOne (TyProd TyN1 TyN1))
    (s := TmMap FPureTree v [iter_branch])
    (t := TmInr TyOne (TyProd TyN1 TyN1) (TmPair lhs_rec rhs_rec))
    (phi := FmEq TyN1
              (TmCase (TmMap FPureTree (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 1) (TmVar 2))) [tm_shift iter_branch]) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
              (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))).
  - apply WF_Eq.
    + eapply T_Case with (sigma := TyOne) (tau := TyProd TyN1 TyN1); [| solve_ht | solve_ht].
      apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht|].
      constructor; [| constructor]. change (tm_shift iter_branch) with (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 4)). solve_ht.
    + eapply T_Case with (sigma := TyOne) (tau := TyProd TyN1 TyN1); solve_ht.
  - exact Hmap.
  - change (fm_subst0 (TmMap FPureTree v [iter_branch])
              (FmEq TyN1
                (TmCase (TmMap FPureTree (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 1) (TmVar 2))) [tm_shift iter_branch]) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
                (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))))
      with (FmEq TyN1
              (TmCase (TmMap FPureTree v [iter_branch]) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
              (TmCase (TmMap FPureTree v [iter_branch]) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))).
    apply ND_EqI; [constructor|].
    eapply T_Case with (sigma := TyOne) (tau := TyProd TyN1 TyN1); [| solve_ht | solve_ht].
    apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [exact Hv_ht | exact Hbr].
Qed.

(* Leaf evaluation with arbitrary bound >= Leaf *)

Lemma leaf_eval_schema :
  muIPV_nd [TyPureTree] []
    (FmImp (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0)))
      (FmEq TyN1 (TmIter FPureTree TyN1 TmLeaf rh_step (TmVar 0)) TmZeroN1)).
Proof.
  apply ND_ImpI; [solve_wf|].
  set (Delta := [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]).
  assert (Hwf : Forall (wf_fm [TyPureTree]) Delta) by (unfold Delta; solve_wf).
  assert (Hcand : muIPV_nd [TyPureTree] Delta
    (FmEq TyN1 (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) rh_step (TmVar 0)) TmZeroN1)).
  { apply ipv_from_nil; [exact Hwf | exact leaf_cand_schema]. }
  assert (Hcand_ht : has_type [TyPureTree]
    (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) rh_step (TmVar 0)) TyN1).
  { unfold iter_step_cand.
    change (tm_subst0 (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [TmIter FPureTree TyN1 (TmVar 0) (tm_ren (up_ren S) rh_step) (tm_shift (TmVar 0))]) rh_step)
      with (TmCase (TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [TmIter FPureTree TyN1 (TmVar 0) rh_step (TmVar 1)]) TmZeroN1 (TmSucc (TmSnd (TmVar 0)))).
    eapply T_Case with (sigma := TyOne) (tau := TyProd TyN1 TyN1); [| solve_ht | solve_ht].
    apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [solve_ht|].
    constructor; [| constructor]. solve_ht. }
  assert (Hnorm_cand : muIPV_nd [TyPureTree] Delta
    (FmEq TyN1 (TmNorm (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) rh_step (TmVar 0))) (TmNorm TmLeaf))).
  { eapply ipv_eq_trans.
    - apply ipv_norm_cong with (sigma := TyN1); [reflexivity | exact Hwf | exact Hcand_ht | solve_ht | exact Hcand].
    - eapply ipv_eq_trans; [apply norm_ZeroN1_3; [reflexivity | exact Hwf]|].
      apply ipv_eq_sym; [solve_ht | solve_ht | apply norm_Leaf_3; [reflexivity | exact Hwf]]. }
  assert (Hguard : muIPV_nd [TyPureTree] Delta
    (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) rh_step (TmVar 0))) (TmNorm (TmVar 0)))).
  { eapply ipv_sub_rewrite_l; [exact Hwf | solve_ht | eapply T_Norm; exact Hcand_ht | solve_ht | | apply ND_Hyp; [reflexivity | exact Hwf | cbn [In]; left; reflexivity]].
    apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ht | solve_ht | exact Hnorm_cand]. }
  assert (HI1 : muIPV_nd [TyPureTree] Delta
    (FmEq TyN1 (TmIter FPureTree TyN1 TmLeaf rh_step (TmVar 0))
      (iter_step_cand FPureTree TyN1 (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) rh_step (TmVar 0)))).
  { eapply ND_ImpE; [| exact Hguard].
    apply ipv_ax; [exact Hwf|].
    apply Ax_I1 with (tau := TyPureTree); try reflexivity; solve_ht. }
  eapply ipv_eq_trans; [exact HI1 | exact Hcand].
Qed.

Lemma leaf_eval_inst : forall G Delta B,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G B TyPureTree ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B)) ->
  muIPV_nd G Delta (FmEq TyN1 (TmIter FPureTree TyN1 TmLeaf rh_step B) TmZeroN1).
Proof.
  intros G Delta B HG Hwf HB Hle.
  pose (sub := fun _ : nat => B).
  assert (Hinst := ipv_subst [TyPureTree] G sub [] _ leaf_eval_schema HG).
  change (map (fm_subst sub) []) with (@nil fm) in Hinst.
  change (fm_subst sub (FmImp (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0)))
                         (FmEq TyN1 (TmIter FPureTree TyN1 TmLeaf rh_step (TmVar 0)) TmZeroN1)))
    with (FmImp (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B))
           (FmEq TyN1 (TmIter FPureTree TyN1 TmLeaf rh_step B) TmZeroN1)) in Hinst.
  eapply ND_ImpE; [| exact Hle].
  apply ipv_from_nil; [exact Hwf|]. apply Hinst.
  intros [| x] a Ha; simpl in Ha; inversion Ha; subst; unfold sub; exact HB.
Qed.

Theorem right_height_leaf :
  fp_prv __fp_ipv [] (FmEq TyN1 (right_height TmLeaf) TmZeroN1).
Proof.
  change (muIPV_prv [] (FmEq TyN1 (right_height TmLeaf) TmZeroN1)).
  apply ipv_to_prv.
  apply leaf_eval_inst; [reflexivity | constructor | solve_ht |].
  apply sub_refl_nd; [reflexivity | constructor | solve_ht].
Qed.

(* P1: For fixed B, if norm t <= norm B then norm (iter t B) <= norm t *)

Definition phi1 : fm :=
  FmImp
    (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
    (FmSub TyN1 TyN1 (TmNorm (TmIter FPureTree TyN1 (TmVar 0) rh_step (TmVar 1))) (TmNorm (TmVar 0))).

Lemma phi1_prv : muIPV_prv [TyPureTree] (FmForall TyPureTree phi1).
Proof.
  apply ipv_to_prv.
  assert (Hind : muIPV_nd [TyPureTree] [] (tree_ind_fm phi1)).
  { apply prv_to_ipv; [constructor|].
    apply lemma_3_8_c_tree_ind; [unfold phi1; solve_wf | repeat constructor]. }
  unfold tree_ind_fm in Hind.
  eapply ND_ImpE; [exact Hind|].
  apply ND_AndI.
  - (* Base case: t = Leaf *)
    change (fm_subst0 TmLeaf phi1) with
      (FmImp (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0)))
             (FmSub TyN1 TyN1 (TmNorm (TmIter FPureTree TyN1 TmLeaf rh_step (TmVar 0))) (TmNorm TmLeaf))).
    apply ND_ImpI; [solve_wf|].
    set (Delta := [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]).
    assert (Hwf : Forall (wf_fm [TyPureTree]) Delta) by (unfold Delta; solve_wf).
    assert (Hev : muIPV_nd [TyPureTree] Delta (FmEq TyN1 (TmIter FPureTree TyN1 TmLeaf rh_step (TmVar 0)) TmZeroN1)).
    { apply leaf_eval_inst; [reflexivity | exact Hwf | solve_ht | apply ND_Hyp; [reflexivity | exact Hwf | cbn [In]; left; reflexivity]]. }
    assert (Hnorm_ev : muIPV_nd [TyPureTree] Delta (FmEq TyN1 (TmNorm (TmIter FPureTree TyN1 TmLeaf rh_step (TmVar 0))) (TmNorm TmLeaf))).
    { eapply ipv_eq_trans; [apply ipv_norm_cong with (sigma := TyN1); [reflexivity | exact Hwf | solve_ht | solve_ht | exact Hev]|].
      eapply ipv_eq_trans; [apply norm_ZeroN1_3; [reflexivity | exact Hwf]|].
      apply ipv_eq_sym; [solve_ht | solve_ht | apply norm_Leaf_3; [reflexivity | exact Hwf]]. }
    eapply ipv_sub_rewrite_l; [exact Hwf | solve_ht | solve_ht | solve_ht | apply ipv_eq_sym; [solve_ht | solve_ht | exact Hnorm_ev] |].
    apply sub_refl_nd; [reflexivity | exact Hwf | solve_ht].
  - (* Step case: t = Node l r *)
    unfold tree_ind_step_fm.
    apply ND_ForallI; [exact is_closed_TyPureTree | reflexivity | constructor|].
    apply ND_ForallI; [exact is_closed_TyPureTree | reflexivity | constructor|].
    change (map fm_shift (map fm_shift (@nil fm))) with (@nil fm).
    set (G := [TyPureTree; TyPureTree; TyPureTree]).
    set (r := TmVar 0).
    set (l := TmVar 1).
    set (B := TmVar 2).
    assert (Hr : has_type G r TyPureTree) by (unfold r; solve_ht).
    assert (Hl : has_type G l TyPureTree) by (unfold l; solve_ht).
    assert (HB : has_type G B TyPureTree) by (unfold B; solve_ht).
    set (Hbound_fm := FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B)).
    set (HIH_fm := FmAnd
      (FmImp (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B))
             (FmSub TyN1 TyN1 (TmNorm (TmIter FPureTree TyN1 l rh_step B)) (TmNorm l)))
      (FmImp (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B))
             (FmSub TyN1 TyN1 (TmNorm (TmIter FPureTree TyN1 r rh_step B)) (TmNorm r)))).
    change (FmImp (FmAnd (fm_ren (scons 1 (fun i : nat => S (S i))) phi1) (fm_ren (up_ren S) phi1))
                  (fm_subst (scons (TmNode (TmVar 1) (TmVar 0)) (fun i : nat => TmVar (S (S i)))) phi1))
      with (FmImp HIH_fm (FmImp Hbound_fm
             (FmSub TyN1 TyN1 (TmNorm (TmIter FPureTree TyN1 (TmNode l r) rh_step B)) (TmNorm (TmNode l r))))).
    apply ND_ImpI; [unfold HIH_fm; solve_wf|].
    apply ND_ImpI; [unfold Hbound_fm; solve_wf|].
    set (Delta := [Hbound_fm; HIH_fm]).
    assert (Hwf : Forall (wf_fm G) Delta) by (unfold Delta, Hbound_fm, HIH_fm; solve_wf).
    assert (Hbound : muIPV_nd G Delta Hbound_fm) by (apply ND_Hyp; [reflexivity | exact Hwf | cbn [In]; left; reflexivity]).
    assert (HIH_r : muIPV_nd G Delta
      (FmImp (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B))
             (FmSub TyN1 TyN1 (TmNorm (TmIter FPureTree TyN1 r rh_step B)) (TmNorm r)))).
    { eapply ND_AndE2. apply ND_Hyp; [reflexivity | exact Hwf | cbn [In]; right; left; reflexivity]. }
    assert (Hr_le_node : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm (TmNode l r)))).
    { apply norm_r_le_norm_Node; [exact Hwf | exact Hl | exact Hr]. }
    assert (Hr_le_B : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B))).
    { eapply ipv_sub_trans; [exact Hwf | solve_ht | solve_ht | solve_ht | exact Hr_le_node | exact Hbound]. }
    assert (Hih_r_res : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmIter FPureTree TyN1 r rh_step B)) (TmNorm r))).
    { eapply ND_ImpE; [exact HIH_r | exact Hr_le_B]. }
    assert (Hsucc2_le : muIPV_nd G Delta
      (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (TmIter FPureTree TyN1 r rh_step B)))) (TmSucc (TmSucc (TmNorm r))))).
    { eapply ND_ImpE; [apply succ_sub_mono_nd; [exact Hwf | solve_ht | solve_ht]|].
      eapply ND_ImpE; [apply succ_sub_mono_nd; [exact Hwf | solve_ht | solve_ht] | exact Hih_r_res]. }
    assert (Hnorm_succ_le : muIPV_nd G Delta
      (FmSub TyN1 TyN1 (TmNorm (TmSucc (TmIter FPureTree TyN1 r rh_step B))) (TmSucc (TmSucc (TmNorm r))))).
    { eapply ipv_sub_rewrite_l; [exact Hwf | solve_ht | solve_ht | solve_ht | | exact Hsucc2_le].
      apply ipv_eq_sym; [solve_ht | solve_ht | apply norm_Succ_eq_nd; [exact Hwf | solve_ht]]. }
    assert (Hs2_le_s3 : muIPV_nd G Delta
      (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm r))) (TmSucc (TmSucc (TmSucc (TmNorm r)))))).
    { apply n_sub_succ_n_nd; [exact Hwf | solve_ht]. }
    assert (Hs3_le_add : muIPV_nd G Delta
      (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmSucc (TmNorm r)))) (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm l) (TmNorm r))))))).
    { eapply ND_ImpE; [apply succ_sub_mono_nd; [exact Hwf | solve_ht | solve_ht]|].
      eapply ND_ImpE; [apply succ_sub_mono_nd; [exact Hwf | solve_ht | solve_ht]|].
      eapply ND_ImpE; [apply succ_sub_mono_nd; [exact Hwf | solve_ht | solve_ht]|].
      apply ipv_le_add_l; [exact Hwf | solve_ht | solve_ht]. }
    assert (Hs3_le_node : muIPV_nd G Delta
      (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmSucc (TmNorm r)))) (TmNorm (TmNode l r)))).
    { eapply ipv_sub_rewrite_r; [exact Hwf | solve_ht | solve_ht | solve_ht | | exact Hs3_le_add].
      apply ipv_eq_sym; [solve_ht | solve_ht | apply norm_Node_eq; [exact Hwf | exact Hl | exact Hr]]. }
    assert (Hstep_le_node : muIPV_nd G Delta
      (FmSub TyN1 TyN1 (TmNorm (TmSucc (TmIter FPureTree TyN1 r rh_step B))) (TmNorm (TmNode l r)))).
    { eapply ipv_sub_trans; [exact Hwf | solve_ht | solve_ht | solve_ht | exact Hnorm_succ_le|].
      eapply ipv_sub_trans; [exact Hwf | solve_ht | solve_ht | solve_ht | exact Hs2_le_s3 | exact Hs3_le_node]. }
    assert (Hstep_le_B : muIPV_nd G Delta
      (FmSub TyN1 TyN1 (TmNorm (TmSucc (TmIter FPureTree TyN1 r rh_step B))) (TmNorm B))).
    { eapply ipv_sub_trans; [exact Hwf | solve_ht | solve_ht | solve_ht | exact Hstep_le_node | exact Hbound]. }
    set (v := TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair l r)).
    assert (Hv_ht : has_type G v (unfold_mu FPureTree)).
    { unfold v. change (unfold_mu FPureTree) with (TySum TyOne (TyProd TyPureTree TyPureTree)). solve_ht. }
    set (cand := iter_step_cand FPureTree TyN1 v rh_step B).
    assert (Hcand_eq : muIPV_nd G Delta (FmEq TyN1 cand (TmSucc (TmIter FPureTree TyN1 r rh_step B)))).
    { pose (sub := fun i => match i with 0 => l | 1 => r | 2 => B | _ => TmUnit end).
      assert (Hinst := ipv_subst [TyPureTree; TyPureTree; TyPureTree] G sub [] _ node_cand_schema eq_refl).
      change (map (fm_subst sub) []) with (@nil fm) in Hinst.
      change (fm_subst sub (FmEq TyN1
                (iter_step_cand FPureTree TyN1 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))) rh_step (TmVar 2))
                (TmSucc (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 2)))))
        with (FmEq TyN1 cand (TmSucc (TmIter FPureTree TyN1 r rh_step B))) in Hinst.
      apply ipv_from_nil; [exact Hwf|].
      apply Hinst. intros [| [| [| x]]] a Ha; simpl in Ha; inversion Ha; subst; unfold sub; assumption. }
    assert (Hcand_ht : has_type G cand TyN1).
    { unfold cand, iter_step_cand.
      change (tm_subst0 (TmMap FPureTree v [TmIter FPureTree TyN1 (TmVar 0) (tm_ren (up_ren S) rh_step) (tm_shift B)]) rh_step)
        with (TmCase (TmMap FPureTree v [TmIter FPureTree TyN1 (TmVar 0) rh_step (TmVar 3)]) TmZeroN1 (TmSucc (TmSnd (TmVar 0)))).
      eapply T_Case with (sigma := TyOne) (tau := TyProd TyN1 TyN1); [| solve_ht | solve_ht].
      apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [exact Hv_ht|].
      constructor; [| constructor]. solve_ht. }
    assert (Hguard : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm B))).
    { eapply ipv_sub_rewrite_l; [exact Hwf | solve_ht | eapply T_Norm; exact Hcand_ht | solve_ht | | exact Hstep_le_B].
      apply ipv_norm_cong with (sigma := TyN1); [reflexivity | exact Hwf | solve_ht | exact Hcand_ht |].
      apply ipv_eq_sym; [exact Hcand_ht | solve_ht | exact Hcand_eq]. }
    assert (HI1 : muIPV_nd G Delta (FmEq TyN1 (TmIter FPureTree TyN1 (TmNode l r) rh_step B) cand)).
    { eapply ND_ImpE; [| exact Hguard].
      apply ipv_ax; [exact Hwf|].
      apply Ax_I1 with (tau := TyPureTree); try reflexivity; solve_ht. }
    assert (Heval : muIPV_nd G Delta (FmEq TyN1 (TmIter FPureTree TyN1 (TmNode l r) rh_step B) (TmSucc (TmIter FPureTree TyN1 r rh_step B)))).
    { eapply ipv_eq_trans; [exact HI1 | exact Hcand_eq]. }
    eapply ipv_sub_rewrite_l; [exact Hwf | solve_ht | solve_ht | solve_ht | | exact Hstep_le_node].
    apply ipv_norm_cong with (sigma := TyN1); [reflexivity | exact Hwf | solve_ht | solve_ht |].
    apply ipv_eq_sym; [solve_ht | solve_ht | exact Heval].
Qed.

Lemma phi1_schema : muIPV_nd [TyPureTree; TyPureTree] [] phi1.
Proof.
  assert (H0 : muIPV_nd [TyPureTree] [] (FmForall TyPureTree phi1)).
  { apply prv_to_ipv; [constructor | exact phi1_prv]. }
  assert (H1 : muIPV_nd [TyPureTree; TyPureTree] [] (fm_shift (FmForall TyPureTree phi1))).
  { change (@nil fm) with (map fm_shift (@nil fm)).
    apply ND_Weak; [exact is_closed_TyPureTree | exact H0]. }
  change (fm_shift (FmForall TyPureTree phi1)) with (FmForall TyPureTree (fm_ren (up_ren S) phi1)) in H1.
  assert (H2 := ND_ForallE _ _ _ _ _ _ (TmVar 0) (T_Var _ 0 _ eq_refl eq_refl) H1).
  change (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi1)) with phi1 in H2.
  exact H2.
Qed.

Lemma phi1_inst : forall G Delta t B,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G t TyPureTree -> has_type G B TyPureTree ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm B)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmIter FPureTree TyN1 t rh_step B)) (TmNorm t)).
Proof.
  intros G Delta t B HG Hwf Ht HB Hle.
  pose (sub := fun i => match i with 0 => t | 1 => B | _ => TmUnit end).
  assert (Hinst := ipv_subst [TyPureTree; TyPureTree] G sub [] _ phi1_schema HG).
  change (map (fm_subst sub) []) with (@nil fm) in Hinst.
  change (fm_subst sub phi1)
    with (FmImp (FmSub TyN1 TyN1 (TmNorm t) (TmNorm B))
                (FmSub TyN1 TyN1 (TmNorm (TmIter FPureTree TyN1 t rh_step B)) (TmNorm t))) in Hinst.
  eapply ND_ImpE; [| exact Hle].
  apply ipv_from_nil; [exact Hwf|]. apply Hinst.
  intros [| [| x]] a Ha; simpl in Ha; inversion Ha; subst; unfold sub; assumption.
Qed.

(* Node evaluation schema and instance *)

Lemma node_eval_schema :
  muIPV_nd [TyPureTree; TyPureTree; TyPureTree] []
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmNode (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))
      (FmEq TyN1
        (TmIter FPureTree TyN1 (TmNode (TmVar 0) (TmVar 1)) rh_step (TmVar 2))
        (TmSucc (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 2))))).
Proof.
  apply ND_ImpI; [solve_wf|].
  set (G := [TyPureTree; TyPureTree; TyPureTree]).
  set (l := TmVar 0).
  set (r := TmVar 1).
  set (B := TmVar 2).
  assert (Hl : has_type G l TyPureTree) by (unfold l; solve_ht).
  assert (Hr : has_type G r TyPureTree) by (unfold r; solve_ht).
  assert (HB : has_type G B TyPureTree) by (unfold B; solve_ht).
  set (Delta := [FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B)]).
  assert (Hwf : Forall (wf_fm G) Delta) by (unfold Delta; solve_wf).
  assert (Hbound : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B)))
    by (apply ND_Hyp; [reflexivity | exact Hwf | cbn [In]; left; reflexivity]).
  assert (Hr_le_node : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm (TmNode l r)))).
  { apply norm_r_le_norm_Node; [exact Hwf | exact Hl | exact Hr]. }
  assert (Hr_le_B : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B))).
  { eapply ipv_sub_trans; [exact Hwf | solve_ht | solve_ht | solve_ht | exact Hr_le_node | exact Hbound]. }
  assert (Hiter_r_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmIter FPureTree TyN1 r rh_step B)) (TmNorm r))).
  { apply phi1_inst; [reflexivity | exact Hwf | exact Hr | exact HB | exact Hr_le_B]. }
  assert (Hsucc2_le : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (TmIter FPureTree TyN1 r rh_step B)))) (TmSucc (TmSucc (TmNorm r))))).
  { eapply ND_ImpE; [apply succ_sub_mono_nd; [exact Hwf | solve_ht | solve_ht]|].
    eapply ND_ImpE; [apply succ_sub_mono_nd; [exact Hwf | solve_ht | solve_ht] | exact Hiter_r_le]. }
  assert (Hnorm_succ_le : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (TmSucc (TmIter FPureTree TyN1 r rh_step B))) (TmSucc (TmSucc (TmNorm r))))).
  { eapply ipv_sub_rewrite_l; [exact Hwf | solve_ht | solve_ht | solve_ht | | exact Hsucc2_le].
    apply ipv_eq_sym; [solve_ht | solve_ht | apply norm_Succ_eq_nd; [exact Hwf | solve_ht]]. }
  assert (Hs2_le_s3 : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm r))) (TmSucc (TmSucc (TmSucc (TmNorm r)))))).
  { apply n_sub_succ_n_nd; [exact Hwf | solve_ht]. }
  assert (Hs3_le_add : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmSucc (TmNorm r)))) (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm l) (TmNorm r))))))).
  { eapply ND_ImpE; [apply succ_sub_mono_nd; [exact Hwf | solve_ht | solve_ht]|].
    eapply ND_ImpE; [apply succ_sub_mono_nd; [exact Hwf | solve_ht | solve_ht]|].
    eapply ND_ImpE; [apply succ_sub_mono_nd; [exact Hwf | solve_ht | solve_ht]|].
    apply ipv_le_add_l; [exact Hwf | solve_ht | solve_ht]. }
  assert (Hs3_le_node : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmSucc (TmNorm r)))) (TmNorm (TmNode l r)))).
  { eapply ipv_sub_rewrite_r; [exact Hwf | solve_ht | solve_ht | solve_ht | | exact Hs3_le_add].
    apply ipv_eq_sym; [solve_ht | solve_ht | apply norm_Node_eq; [exact Hwf | exact Hl | exact Hr]]. }
  assert (Hstep_le_B : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (TmSucc (TmIter FPureTree TyN1 r rh_step B))) (TmNorm B))).
  { eapply ipv_sub_trans; [exact Hwf | solve_ht | solve_ht | solve_ht | exact Hnorm_succ_le|].
    eapply ipv_sub_trans; [exact Hwf | solve_ht | solve_ht | solve_ht | exact Hs2_le_s3|].
    eapply ipv_sub_trans; [exact Hwf | solve_ht | solve_ht | solve_ht | exact Hs3_le_node | exact Hbound]. }
  set (v := TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair l r)).
  assert (Hv_ht : has_type G v (unfold_mu FPureTree)).
  { unfold v. change (unfold_mu FPureTree) with (TySum TyOne (TyProd TyPureTree TyPureTree)). solve_ht. }
  set (cand := iter_step_cand FPureTree TyN1 v rh_step B).
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyN1 cand (TmSucc (TmIter FPureTree TyN1 r rh_step B)))).
  { apply ipv_from_nil; [exact Hwf | exact node_cand_schema]. }
  assert (Hcand_ht : has_type G cand TyN1).
  { unfold cand, iter_step_cand.
    change (tm_subst0 (TmMap FPureTree v [TmIter FPureTree TyN1 (TmVar 0) (tm_ren (up_ren S) rh_step) (tm_shift B)]) rh_step)
      with (TmCase (TmMap FPureTree v [TmIter FPureTree TyN1 (TmVar 0) rh_step (TmVar 3)]) TmZeroN1 (TmSucc (TmSnd (TmVar 0)))).
    eapply T_Case with (sigma := TyOne) (tau := TyProd TyN1 TyN1); [| solve_ht | solve_ht].
    apply T_Map with (alphas := [TyPureTree]) (betas := [TyN1]); try reflexivity; [exact Hv_ht|].
    constructor; [| constructor]. solve_ht. }
  assert (Hguard : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm B))).
  { eapply ipv_sub_rewrite_l; [exact Hwf | solve_ht | eapply T_Norm; exact Hcand_ht | solve_ht | | exact Hstep_le_B].
    apply ipv_norm_cong with (sigma := TyN1); [reflexivity | exact Hwf | solve_ht | exact Hcand_ht |].
    apply ipv_eq_sym; [exact Hcand_ht | solve_ht | exact Hcand_eq]. }
  assert (HI1 : muIPV_nd G Delta (FmEq TyN1 (TmIter FPureTree TyN1 (TmNode l r) rh_step B) cand)).
  { eapply ND_ImpE; [| exact Hguard].
    apply ipv_ax; [exact Hwf|].
    apply Ax_I1 with (tau := TyPureTree); try reflexivity; solve_ht. }
  eapply ipv_eq_trans; [exact HI1 | exact Hcand_eq].
Qed.

Lemma node_eval_inst : forall G Delta l r B,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G l TyPureTree -> has_type G r TyPureTree -> has_type G B TyPureTree ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B)) ->
  muIPV_nd G Delta
    (FmEq TyN1
      (TmIter FPureTree TyN1 (TmNode l r) rh_step B)
      (TmSucc (TmIter FPureTree TyN1 r rh_step B))).
Proof.
  intros G Delta l r B HG Hwf Hl Hr HB Hbound.
  pose (sub := fun i => match i with 0 => l | 1 => r | 2 => B | _ => TmUnit end).
  assert (Hinst := ipv_subst [TyPureTree; TyPureTree; TyPureTree] G sub [] _ node_eval_schema HG).
  change (map (fm_subst sub) []) with (@nil fm) in Hinst.
  change (fm_subst sub (FmImp (FmSub TyN1 TyN1 (TmNorm (TmNode (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))
                         (FmEq TyN1
                           (TmIter FPureTree TyN1 (TmNode (TmVar 0) (TmVar 1)) rh_step (TmVar 2))
                           (TmSucc (TmIter FPureTree TyN1 (TmVar 1) rh_step (TmVar 2))))))
    with (FmImp (FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B))
                (FmEq TyN1
                  (TmIter FPureTree TyN1 (TmNode l r) rh_step B)
                  (TmSucc (TmIter FPureTree TyN1 r rh_step B)))) in Hinst.
  eapply ND_ImpE; [| exact Hbound].
  apply ipv_from_nil; [exact Hwf|]. apply Hinst.
  intros [| [| [| x]]] a Ha; simpl in Ha; inversion Ha; subst; unfold sub; assumption.
Qed.

(* P2: Bound independence whenever both bounds dominate norm t *)

Definition phi2 : fm :=
  FmImp
    (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
           (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
    (FmEq TyN1
      (TmIter FPureTree TyN1 (TmVar 0) rh_step (TmVar 1))
      (TmIter FPureTree TyN1 (TmVar 0) rh_step (TmVar 2))).

Lemma phi2_prv : muIPV_prv [TyPureTree; TyPureTree] (FmForall TyPureTree phi2).
Proof.
  apply ipv_to_prv.
  assert (Hind : muIPV_nd [TyPureTree; TyPureTree] [] (tree_ind_fm phi2)).
  { apply prv_to_ipv; [constructor|].
    apply lemma_3_8_c_tree_ind; [unfold phi2; solve_wf | repeat constructor]. }
  unfold tree_ind_fm in Hind.
  eapply ND_ImpE; [exact Hind|].
  apply ND_AndI.
  - (* Base case: t = Leaf *)
    set (G := [TyPureTree; TyPureTree]).
    set (B1 := TmVar 0).
    set (B2 := TmVar 1).
    assert (HB1 : has_type G B1 TyPureTree) by (unfold B1; solve_ht).
    assert (HB2 : has_type G B2 TyPureTree) by (unfold B2; solve_ht).
    change (fm_subst0 TmLeaf phi2) with
      (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B2)))
             (FmEq TyN1 (TmIter FPureTree TyN1 TmLeaf rh_step B1) (TmIter FPureTree TyN1 TmLeaf rh_step B2))).
    apply ND_ImpI; [solve_wf|].
    set (Delta := [FmAnd (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B2))]).
    assert (Hwf : Forall (wf_fm G) Delta) by (unfold Delta; solve_wf).
    assert (Hand : muIPV_nd G Delta (FmAnd (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B2))))
      by (apply ND_Hyp; [reflexivity | exact Hwf | cbn [In]; left; reflexivity]).
    assert (He1 : muIPV_nd G Delta (FmEq TyN1 (TmIter FPureTree TyN1 TmLeaf rh_step B1) TmZeroN1)).
    { apply leaf_eval_inst; [reflexivity | exact Hwf | exact HB1 | eapply ND_AndE1; exact Hand]. }
    assert (He2 : muIPV_nd G Delta (FmEq TyN1 (TmIter FPureTree TyN1 TmLeaf rh_step B2) TmZeroN1)).
    { apply leaf_eval_inst; [reflexivity | exact Hwf | exact HB2 | eapply ND_AndE2; exact Hand]. }
    eapply ipv_eq_trans; [exact He1 | apply ipv_eq_sym; [solve_ht | solve_ht | exact He2]].
  - (* Step case: t = Node l r *)
    unfold tree_ind_step_fm.
    apply ND_ForallI; [exact is_closed_TyPureTree | reflexivity | constructor|].
    apply ND_ForallI; [exact is_closed_TyPureTree | reflexivity | constructor|].
    change (map fm_shift (map fm_shift (@nil fm))) with (@nil fm).
    set (G := [TyPureTree; TyPureTree; TyPureTree; TyPureTree]).
    set (r := TmVar 0).
    set (l := TmVar 1).
    set (B1 := TmVar 2).
    set (B2 := TmVar 3).
    assert (Hr : has_type G r TyPureTree) by (unfold r; solve_ht).
    assert (Hl : has_type G l TyPureTree) by (unfold l; solve_ht).
    assert (HB1 : has_type G B1 TyPureTree) by (unfold B1; solve_ht).
    assert (HB2 : has_type G B2 TyPureTree) by (unfold B2; solve_ht).
    set (Hbounds_fm := FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B1))
                             (FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B2))).
    set (HIH_fm := FmAnd
      (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B2)))
             (FmEq TyN1 (TmIter FPureTree TyN1 l rh_step B1) (TmIter FPureTree TyN1 l rh_step B2)))
      (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B2)))
             (FmEq TyN1 (TmIter FPureTree TyN1 r rh_step B1) (TmIter FPureTree TyN1 r rh_step B2)))).
    change (FmImp (FmAnd (fm_ren (scons 1 (fun i : nat => S (S i))) phi2) (fm_ren (up_ren S) phi2))
                  (fm_subst (scons (TmNode (TmVar 1) (TmVar 0)) (fun i : nat => TmVar (S (S i)))) phi2))
      with (FmImp HIH_fm (FmImp Hbounds_fm
             (FmEq TyN1 (TmIter FPureTree TyN1 (TmNode l r) rh_step B1) (TmIter FPureTree TyN1 (TmNode l r) rh_step B2)))).
    apply ND_ImpI; [unfold HIH_fm; solve_wf|].
    apply ND_ImpI; [unfold Hbounds_fm; solve_wf|].
    set (Delta := [Hbounds_fm; HIH_fm]).
    assert (Hwf : Forall (wf_fm G) Delta) by (unfold Delta, Hbounds_fm, HIH_fm; solve_wf).
    assert (Hbounds : muIPV_nd G Delta Hbounds_fm) by (apply ND_Hyp; [reflexivity | exact Hwf | cbn [In]; left; reflexivity]).
    assert (HB1_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B1))) by (eapply ND_AndE1; exact Hbounds).
    assert (HB2_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B2))) by (eapply ND_AndE2; exact Hbounds).
    assert (HIH_r : muIPV_nd G Delta
      (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B2)))
             (FmEq TyN1 (TmIter FPureTree TyN1 r rh_step B1) (TmIter FPureTree TyN1 r rh_step B2)))).
    { eapply ND_AndE2. apply ND_Hyp; [reflexivity | exact Hwf | cbn [In]; right; left; reflexivity]. }
    assert (Hr_le_node : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm (TmNode l r)))).
    { apply norm_r_le_norm_Node; [exact Hwf | exact Hl | exact Hr]. }
    assert (Hr_le_B1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B1))).
    { eapply ipv_sub_trans; [exact Hwf | solve_ht | solve_ht | solve_ht | exact Hr_le_node | exact HB1_le]. }
    assert (Hr_le_B2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B2))).
    { eapply ipv_sub_trans; [exact Hwf | solve_ht | solve_ht | solve_ht | exact Hr_le_node | exact HB2_le]. }
    assert (Hrec_eq : muIPV_nd G Delta (FmEq TyN1 (TmIter FPureTree TyN1 r rh_step B1) (TmIter FPureTree TyN1 r rh_step B2))).
    { eapply ND_ImpE; [exact HIH_r | apply ND_AndI; assumption]. }
    assert (Hsucc_eq : muIPV_nd G Delta (FmEq TyN1 (TmSucc (TmIter FPureTree TyN1 r rh_step B1)) (TmSucc (TmIter FPureTree TyN1 r rh_step B2)))).
    { apply ipv_succ_cong; [exact Hwf | solve_ht | solve_ht | exact Hrec_eq]. }
    assert (Hev1 : muIPV_nd G Delta (FmEq TyN1 (TmIter FPureTree TyN1 (TmNode l r) rh_step B1) (TmSucc (TmIter FPureTree TyN1 r rh_step B1)))).
    { apply node_eval_inst; [reflexivity | exact Hwf | exact Hl | exact Hr | exact HB1 | exact HB1_le]. }
    assert (Hev2 : muIPV_nd G Delta (FmEq TyN1 (TmIter FPureTree TyN1 (TmNode l r) rh_step B2) (TmSucc (TmIter FPureTree TyN1 r rh_step B2)))).
    { apply node_eval_inst; [reflexivity | exact Hwf | exact Hl | exact Hr | exact HB2 | exact HB2_le]. }
    eapply ipv_eq_trans; [exact Hev1|].
    eapply ipv_eq_trans; [exact Hsucc_eq|].
    apply ipv_eq_sym; [solve_ht | solve_ht | exact Hev2].
Qed.

Lemma phi2_schema : muIPV_nd [TyPureTree; TyPureTree; TyPureTree] [] phi2.
Proof.
  assert (H0 : muIPV_nd [TyPureTree; TyPureTree] [] (FmForall TyPureTree phi2)).
  { apply prv_to_ipv; [constructor | exact phi2_prv]. }
  assert (H1 : muIPV_nd [TyPureTree; TyPureTree; TyPureTree] [] (fm_shift (FmForall TyPureTree phi2))).
  { change (@nil fm) with (map fm_shift (@nil fm)).
    apply ND_Weak; [exact is_closed_TyPureTree | exact H0]. }
  change (fm_shift (FmForall TyPureTree phi2)) with (FmForall TyPureTree (fm_ren (up_ren S) phi2)) in H1.
  assert (H2 := ND_ForallE _ _ _ _ _ _ (TmVar 0) (T_Var _ 0 _ eq_refl eq_refl) H1).
  change (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi2)) with phi2 in H2.
  exact H2.
Qed.

Lemma phi2_inst : forall G Delta t B1 B2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G t TyPureTree -> has_type G B1 TyPureTree -> has_type G B2 TyPureTree ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm B1)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm B2)) ->
  muIPV_nd G Delta (FmEq TyN1 (TmIter FPureTree TyN1 t rh_step B1) (TmIter FPureTree TyN1 t rh_step B2)).
Proof.
  intros G Delta t B1 B2 HG Hwf Ht HB1 HB2 H1 H2.
  pose (sub := fun i => match i with 0 => t | 1 => B1 | 2 => B2 | _ => TmUnit end).
  assert (Hinst := ipv_subst [TyPureTree; TyPureTree; TyPureTree] G sub [] _ phi2_schema HG).
  change (map (fm_subst sub) []) with (@nil fm) in Hinst.
  change (fm_subst sub phi2)
    with (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm t) (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm t) (TmNorm B2)))
                (FmEq TyN1 (TmIter FPureTree TyN1 t rh_step B1) (TmIter FPureTree TyN1 t rh_step B2))) in Hinst.
  eapply ND_ImpE; [| apply ND_AndI; [exact H1 | exact H2]].
  apply ipv_from_nil; [exact Hwf|]. apply Hinst.
  intros [| [| [| x]]] a Ha; simpl in Ha; inversion Ha; subst; unfold sub; assumption.
Qed.

Theorem right_height_node :
  fp_prv __fp_ipv [TyPureTree; TyPureTree]
    (FmEq TyN1 (right_height (TmNode (TmVar 0) (TmVar 1))) (TmSucc (right_height (TmVar 1)))).
Proof.
  change (muIPV_prv [TyPureTree; TyPureTree]
    (FmEq TyN1 (right_height (TmNode (TmVar 0) (TmVar 1))) (TmSucc (right_height (TmVar 1))))).
  apply ipv_to_prv.
  set (G := [TyPureTree; TyPureTree]).
  set (l := TmVar 0).
  set (r := TmVar 1).
  assert (Hl : has_type G l TyPureTree) by (unfold l; solve_ht).
  assert (Hr : has_type G r TyPureTree) by (unfold r; solve_ht).
  assert (Hev : muIPV_nd G [] (FmEq TyN1 (right_height (TmNode l r)) (TmSucc (TmIter FPureTree TyN1 r rh_step (TmNode l r))))).
  { unfold right_height at 1.
    apply node_eval_inst; [reflexivity | constructor | exact Hl | exact Hr | solve_ht |].
    apply sub_refl_nd; [reflexivity | constructor | solve_ht]. }
  assert (Hbind : muIPV_nd G [] (FmEq TyN1 (TmIter FPureTree TyN1 r rh_step (TmNode l r)) (right_height r))).
  { unfold right_height.
    apply phi2_inst; [reflexivity | constructor | exact Hr | solve_ht | exact Hr | |].
    - apply norm_r_le_norm_Node; [constructor | exact Hl | exact Hr].
    - apply sub_refl_nd; [reflexivity | constructor | exact Hr]. }
  eapply ipv_eq_trans; [exact Hev|].
  apply ipv_succ_cong; [constructor | solve_ht | solve_ht | exact Hbind].
Qed.

(* Tier 3 [PV]: PureTree Right-Height KPT Witnessing via Drinker's Paradox *)

Theorem right_height_hit_kpt :
  fp_prv __fp_pv [TyN1; TyPureTree]
    (FmExists TyPureTree
      (FmForall TyPureTree
        (FmImp
          (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 2)))
          (FmEq TyN1 (right_height (TmVar 1)) (TmSucc (TmVar 2)))))).
Proof.
  change (muPV_prv [TyN1; TyPureTree]
    (FmExists TyPureTree
      (FmForall TyPureTree
        (FmImp
          (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 2)))
          (FmEq TyN1 (right_height (TmVar 1)) (TmSucc (TmVar 2))))))).
  apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) _ _)).
  set (G0 := [TyN1; TyPureTree]).
  set (E := FmExists TyPureTree (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 1)))).
  set (goal := FmExists TyPureTree
                 (FmForall TyPureTree
                   (FmImp
                     (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 2)))
                     (FmEq TyN1 (right_height (TmVar 1)) (TmSucc (TmVar 2)))))).
  assert (HwfG0 : wf_ctx G0 = true) by reflexivity.
  assert (HwfE : wf_fm G0 E) by (unfold E; solve_wf).
  assert (Hwfgoal : wf_fm G0 goal) by (unfold goal; solve_wf).
  eapply ND_OrE.
  - apply (ND_LEM Classical (muPV_axiom Classical) G0 [] E eq_refl (Forall_nil _) HwfE).
  - (* Case 1: E holds -> eliminate witness w, instantiate y := w *)
    eapply ND_ExistsE with (sigma := TyPureTree)
      (phi := FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 1))).
    + exact Hwfgoal.
    + apply ND_Hyp; [exact HwfG0 | apply Forall_cons; [exact HwfE | apply Forall_nil] | cbn [In]; left; reflexivity].
    + change (map fm_shift [E]) with [FmExists TyPureTree (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 2)))].
      change (fm_shift goal) with
        (FmExists TyPureTree
          (FmForall TyPureTree
            (FmImp
              (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 3)))
              (FmEq TyN1 (right_height (TmVar 1)) (TmSucc (TmVar 3)))))).
      apply ND_ExistsI with (t := TmVar 0); [solve_wf | solve_ht |].
      change (fm_subst0 (TmVar 0)
                (FmForall TyPureTree
                  (FmImp
                    (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 3)))
                    (FmEq TyN1 (right_height (TmVar 1)) (TmSucc (TmVar 3))))))
        with (FmForall TyPureTree
               (FmImp
                 (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 2)))
                 (FmEq TyN1 (right_height (TmVar 1)) (TmSucc (TmVar 2))))).
      apply ND_ForallI; [exact is_closed_TyPureTree | reflexivity | solve_wf |].
      change (map fm_shift [FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 1));
                            FmExists TyPureTree (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 2)))])
        with [FmEq TyN1 (right_height (TmVar 1)) (TmSucc (TmVar 2));
              FmExists TyPureTree (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 3)))].
      apply ND_ImpI; [solve_wf|].
      apply ND_Hyp; [reflexivity | solve_wf | cbn [In]; right; left; reflexivity].
  - (* Case 2: FmNot E holds -> instantiate y := TmLeaf, refute z *)
    apply ND_ExistsI with (t := TmLeaf); [unfold goal; solve_wf | solve_ht |].
    change (fm_subst0 TmLeaf
              (FmForall TyPureTree
                (FmImp
                  (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 2)))
                  (FmEq TyN1 (right_height (TmVar 1)) (TmSucc (TmVar 2))))))
      with (FmForall TyPureTree
             (FmImp
               (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 1)))
               (FmEq TyN1 (right_height TmLeaf) (TmSucc (TmVar 1))))).
    apply ND_ForallI; [exact is_closed_TyPureTree | reflexivity | unfold E; solve_wf |].
    change (map fm_shift [FmNot E])
      with [FmImp (FmExists TyPureTree (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 2)))) FmBot].
    apply ND_ImpI; [solve_wf|].
    apply ND_BotE; [solve_wf|].
    eapply ND_ImpE with (phi := FmExists TyPureTree (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 2)))).
    + apply ND_Hyp; [reflexivity | solve_wf | cbn [In]; right; left; reflexivity].
    + apply ND_ExistsI with (t := TmVar 0); [solve_wf | solve_ht |].
      change (fm_subst0 (TmVar 0) (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 2))))
        with (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 1))).
      apply ND_Hyp; [reflexivity | solve_wf | cbn [In]; left; reflexivity].
Qed.
