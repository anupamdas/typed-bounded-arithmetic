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

Fixpoint n1_const (m : nat) : tm :=
  match m with
  | 0 => TmZeroN1
  | S m' => TmSucc (n1_const m')
  end.

Fixpoint iter_succ (k : nat) (t : tm) : tm :=
  match k with
  | 0 => t
  | S k' => TmSucc (iter_succ k' t)
  end.

(* ================================================================= *)
(* Typing helpers                                                    *)
(* ================================================================= *)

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

Lemma has_type_n1_const : forall G m, wf_ctx G = true -> has_type G (n1_const m) TyN1.
Proof.
  intros G m HG. induction m; simpl.
  - apply has_type_ZeroN1; exact HG.
  - apply has_type_Succ; exact IHm.
Qed.

Lemma has_type_iter_succ : forall G k t,
  has_type G t TyN1 -> has_type G (iter_succ k t) TyN1.
Proof.
  intros G k t Ht. induction k; simpl; [exact Ht | apply has_type_Succ; exact IHk].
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
  intros G HG. unfold ones_step.
  assert (HG0 : wf_ctx (ty_subst0 TyN1 (FList TyTwo) :: G) = true) by (simpl; exact HG).
  assert (HG1 : wf_ctx (TyProd TyTwo TyN1 :: ty_subst0 TyN1 (FList TyTwo) :: G) = true) by (simpl; exact HG).
  assert (HG2 : wf_ctx (TyOne :: TyProd TyTwo TyN1 :: ty_subst0 TyN1 (FList TyTwo) :: G) = true) by (simpl; exact HG).
  eapply T_Case.
  - apply T_Var; [exact HG0 | reflexivity].
  - apply has_type_ZeroN1; simpl; exact HG.
  - eapply T_Case.
    + eapply T_Fst. apply T_Var; [exact HG1 | reflexivity].
    + eapply T_Snd. apply T_Var; [exact HG2 | reflexivity].
    + apply has_type_Succ. eapply T_Snd. apply T_Var; [exact HG2 | reflexivity].
Qed.

Lemma has_type_ones_iter : forall G u b tau,
  wf_ctx G = true -> has_type G u TyW2 -> has_type G b tau ->
  has_type G (TmIter (FList TyTwo) TyN1 u ones_step b) TyN1.
Proof.
  intros G u b tau HG Hu Hb.
  eapply T_Iter; [reflexivity | exact Hu | apply has_type_ones_step; exact HG | exact Hb].
Qed.

Lemma has_type_ones_count : forall G w,
  wf_ctx G = true -> has_type G w TyW2 -> has_type G (ones_count w) TyN1.
Proof.
  intros G w HG Hw. unfold ones_count.
  eapply has_type_ones_iter; eassumption.
Qed.

(* ================================================================= *)
(* ND combinator wrappers                                            *)
(* ================================================================= *)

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
  - apply ND_Ax; [exact HDel | exact (Ax_S5_Trans Intuitionistic G sigma rho tau x y z Hx Hy Hz)].
  - apply ND_AndI; [exact Hxy | exact Hyz].
Qed.

Lemma ipv_norm_mono : forall G Delta sigma tau x y,
  Forall (wf_fm G) Delta ->
  has_type G x sigma -> has_type G y tau ->
  muIPV_nd G Delta (FmSub sigma tau x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm x) (TmNorm y)).
Proof.
  intros G Delta sigma tau x y HDel Hx Hy Hxy.
  eapply ND_ImpE.
  - apply ND_Ax; [exact HDel | exact (Ax_S5_NormMono Intuitionistic G sigma tau x y Hx Hy)].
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

Lemma ipv_iter_succ_eq : forall G Delta k s t,
  wf_ctx G = true ->
  has_type G s TyN1 -> has_type G t TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 s t) ->
  muIPV_nd G Delta (FmEq TyN1 (iter_succ k s) (iter_succ k t)).
Proof.
  intros G Delta k s t HG Hs Ht Heq.
  induction k; simpl.
  - exact Heq.
  - apply ipv_succ_eq; [exact HG | apply has_type_iter_succ; exact Hs | apply has_type_iter_succ; exact Ht | exact IHk].
Qed.

Lemma ipv_norm_eq : forall G Delta sigma s t,
  is_closed sigma = true ->
  wf_ctx G = true ->
  has_type G s sigma -> has_type G t sigma ->
  muIPV_nd G Delta (FmEq sigma s t) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm s) (TmNorm t)).
Proof.
  intros G Delta sigma s t Hcl HG Hs Ht Heq.
  change (TmNorm s) with (tm_subst0 s (TmNorm (TmVar 0))).
  change (TmNorm t) with (tm_subst0 t (TmNorm (TmVar 0))).
  eapply ipv_eq_cong; [| exact Heq].
  eapply T_Norm. apply T_Var; [simpl; rewrite Hcl; exact HG | reflexivity].
Qed.

Lemma ipv_add_l_eq : forall G Delta s1 s2 u,
  wf_ctx G = true ->
  has_type G s1 TyN1 -> has_type G s2 TyN1 ->
  has_type (TyN1 :: G) (tm_shift u) TyN1 ->
  tm_subst0 s1 (tm_shift u) = u ->
  tm_subst0 s2 (tm_shift u) = u ->
  muIPV_nd G Delta (FmEq TyN1 s1 s2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd s1 u) (TmAdd s2 u)).
Proof.
  intros G Delta s1 s2 u HG Hs1 Hs2 Hu Hsh1 Hsh2 Heq.
  assert (E1 : TmAdd s1 u = tm_subst0 s1 (TmAdd (TmVar 0) (tm_shift u))).
  { change (tm_subst0 s1 (TmAdd (TmVar 0) (tm_shift u))) with (TmAdd s1 (tm_subst0 s1 (tm_shift u))).
    rewrite Hsh1. reflexivity. }
  assert (E2 : TmAdd s2 u = tm_subst0 s2 (TmAdd (TmVar 0) (tm_shift u))).
  { change (tm_subst0 s2 (TmAdd (TmVar 0) (tm_shift u))) with (TmAdd s2 (tm_subst0 s2 (tm_shift u))).
    rewrite Hsh2. reflexivity. }
  rewrite E1, E2.
  eapply ipv_eq_cong; [| exact Heq].
  apply T_Add; [apply T_Var; [simpl; exact HG | reflexivity] | exact Hu].
Qed.

Lemma ipv_add_r_eq : forall G Delta u s1 s2,
  wf_ctx G = true ->
  has_type (TyN1 :: G) (tm_shift u) TyN1 ->
  has_type G s1 TyN1 -> has_type G s2 TyN1 ->
  tm_subst0 s1 (tm_shift u) = u ->
  tm_subst0 s2 (tm_shift u) = u ->
  muIPV_nd G Delta (FmEq TyN1 s1 s2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd u s1) (TmAdd u s2)).
Proof.
  intros G Delta u s1 s2 HG Hu Hs1 Hs2 Hsh1 Hsh2 Heq.
  assert (E1 : TmAdd u s1 = tm_subst0 s1 (TmAdd (tm_shift u) (TmVar 0))).
  { change (tm_subst0 s1 (TmAdd (tm_shift u) (TmVar 0))) with (TmAdd (tm_subst0 s1 (tm_shift u)) s1).
    rewrite Hsh1. reflexivity. }
  assert (E2 : TmAdd u s2 = tm_subst0 s2 (TmAdd (tm_shift u) (TmVar 0))).
  { change (tm_subst0 s2 (TmAdd (tm_shift u) (TmVar 0))) with (TmAdd (tm_subst0 s2 (tm_shift u)) s2).
    rewrite Hsh2. reflexivity. }
  rewrite E1, E2.
  eapply ipv_eq_cong; [| exact Heq].
  apply T_Add; [exact Hu | apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Lemma ipv_n_le_iter_succ : forall G Delta k x,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x (iter_succ k x)).
Proof.
  intros G Delta k x HG HDel Hx.
  induction k; simpl.
  - apply sub_refl_nd; [reflexivity | exact HDel | exact Hx].
  - eapply ipv_sub_trans; [exact HDel | exact Hx | apply has_type_iter_succ; exact Hx | apply has_type_Succ; apply has_type_iter_succ; exact Hx | exact IHk |].
    apply n_sub_succ_n_nd; [exact HDel | apply has_type_iter_succ; exact Hx].
Qed.

Lemma ipv_iter_succ_sub_mono : forall G Delta k x y,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 -> has_type G y TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (iter_succ k x) (iter_succ k y)).
Proof.
  intros G Delta k x y HDel Hx Hy Hxy.
  induction k; simpl; [exact Hxy |].
  eapply succ_sub_mono_nd; [exact HDel | apply has_type_iter_succ; exact Hx | apply has_type_iter_succ; exact Hy | exact IHk].
Qed.

Lemma nd_weak_ctx : forall G phi,
  wf_ctx G = true ->
  fm_shift phi = phi ->
  muIPV_nd [] [] phi ->
  muIPV_nd G [] phi.
Proof.
  induction G as [| rho G' IH]; intros phi HG Hsh Hprv.
  - exact Hprv.
  - simpl in HG. apply andb_true_iff in HG as [Hrho HG'].
    rewrite <- Hsh.
    change ([] : list fm) with (map fm_shift ([] : list fm)).
    apply ND_Weak; [exact Hrho |].
    apply IH; assumption.
Qed.

(* ================================================================= *)
(* N1 arithmetic and norm helpers                                    *)
(* ================================================================= *)

Lemma norm_Unit_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (n1_const 1)).
Proof.
  intros G Delta HG HDel. simpl.
  apply ND_Ax; [exact HDel | apply Ax_N2_Unit; exact HG].
Qed.

Lemma norm_FF_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm TmFF) (n1_const 2)).
Proof.
  intros G Delta HG HDel. unfold TmFF. simpl.
  eapply ipv_eq_trans.
  - apply ND_Ax; [exact HDel | apply Ax_N2_Inl; [reflexivity | apply T_Unit; exact HG]].
  - apply ipv_succ_eq; [exact HG | apply T_Norm; apply T_Unit; exact HG | apply has_type_n1_const; exact HG |].
    apply norm_Unit_nd; assumption.
Qed.

Lemma norm_TT_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm TmTT) (n1_const 2)).
Proof.
  intros G Delta HG HDel. unfold TmTT. simpl.
  eapply ipv_eq_trans.
  - apply ND_Ax; [exact HDel | apply Ax_N2_Inr; [reflexivity | apply T_Unit; exact HG]].
  - apply ipv_succ_eq; [exact HG | apply T_Norm; apply T_Unit; exact HG | apply has_type_n1_const; exact HG |].
    apply norm_Unit_nd; assumption.
Qed.

Lemma norm_ZeroN1_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm TmZeroN1) (n1_const 3)).
Proof.
  intros G Delta HG HDel. unfold TmZeroN1. simpl.
  eapply ipv_eq_trans.
  - apply ND_Ax; [exact HDel | apply Ax_N2_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Unit; exact HG]]].
  - apply ipv_succ_eq; [exact HG | apply T_Norm; apply T_Inl; [reflexivity | apply T_Unit; exact HG] | apply has_type_n1_const; exact HG |].
    eapply ipv_eq_trans.
    + apply ND_Ax; [exact HDel | apply Ax_N2_Inl; [reflexivity | apply T_Unit; exact HG]].
    + apply ipv_succ_eq; [exact HG | apply T_Norm; apply T_Unit; exact HG | apply has_type_n1_const; exact HG |].
      apply norm_Unit_nd; assumption.
Qed.

Lemma add_const_nd : forall G Delta k x,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (n1_const k) x) (iter_succ k x)).
Proof.
  intros G Delta k x HG HDel Hx.
  induction k; simpl.
  - apply ND_Ax; [exact HDel | apply Ax_N1_AddZero; exact Hx].
  - eapply ipv_eq_trans.
    + apply ND_Ax; [exact HDel | apply Ax_N1_AddSucc; [apply has_type_n1_const; exact HG | exact Hx]].
    + apply ipv_succ_eq; [exact HG | apply T_Add; [apply has_type_n1_const; exact HG | exact Hx] | apply has_type_iter_succ; exact Hx | exact IHk].
Qed.

Lemma add_iter_succ_l_nd : forall G Delta k x y,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G x TyN1 -> has_type G y TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (iter_succ k x) y) (iter_succ k (TmAdd x y))).
Proof.
  intros G Delta k x y HG HDel Hx Hy.
  induction k; simpl.
  - apply ND_EqI; [exact HDel | apply T_Add; assumption].
  - eapply ipv_eq_trans.
    + apply ND_Ax; [exact HDel | apply Ax_N1_AddSucc; [apply has_type_iter_succ; exact Hx | exact Hy]].
    + apply ipv_succ_eq; [exact HG | apply T_Add; [apply has_type_iter_succ; exact Hx | exact Hy] | apply has_type_iter_succ; apply T_Add; assumption | exact IHk].
Qed.

Lemma add_succ_r_closed :
  muIPV_nd [] [] (FmForall TyN1 (FmForall TyN1
    (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))).
Proof.
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  simpl. apply prv_to_ipv; [constructor | exact add_succ_r_prv].
Qed.

Lemma add_succ_r_nd : forall G Delta a b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 ->
  tm_subst0 a (tm_shift b) = b ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd a (TmSucc b)) (TmSucc (TmAdd a b))).
Proof.
  intros G Delta a b HG HDel Ha Hb Hsh.
  apply ipv_from_nil; [exact HDel |].
  assert (H0 : muIPV_nd G [] (FmForall TyN1 (FmForall TyN1
    (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1))))))).
  { apply nd_weak_ctx; [exact HG | reflexivity | exact add_succ_r_closed]. }
  assert (H1 : muIPV_nd G [] (FmForall TyN1
    (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (tm_shift b))) (TmSucc (TmAdd (TmVar 0) (tm_shift b)))))).
  { change (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (tm_shift b))) (TmSucc (TmAdd (TmVar 0) (tm_shift b)))))
      with (fm_subst0 b (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))).
    eapply ND_ForallE; [exact Hb | exact H0]. }
  assert (H2 : muIPV_nd G []
    (FmEq TyN1 (TmAdd a (TmSucc (tm_subst0 a (tm_shift b)))) (TmSucc (TmAdd a (tm_subst0 a (tm_shift b)))))).
  { change (FmEq TyN1 (TmAdd a (TmSucc (tm_subst0 a (tm_shift b)))) (TmSucc (TmAdd a (tm_subst0 a (tm_shift b)))))
      with (fm_subst0 a (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (tm_shift b))) (TmSucc (TmAdd (TmVar 0) (tm_shift b))))).
    eapply ND_ForallE; [exact Ha | exact H1]. }
  rewrite Hsh in H2. exact H2.
Qed.

Lemma add_iter_succ_r_nd : forall G Delta k a b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 ->
  (forall m, tm_subst0 a (tm_shift (iter_succ m b)) = iter_succ m b) ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd a (iter_succ k b)) (iter_succ k (TmAdd a b))).
Proof.
  intros G Delta k a b HG HDel Ha Hb Hsh.
  induction k; simpl.
  - apply ND_EqI; [exact HDel | apply T_Add; assumption].
  - eapply ipv_eq_trans.
    + apply add_succ_r_nd; [exact HG | exact HDel | exact Ha | apply has_type_iter_succ; exact Hb | apply Hsh].
    + apply ipv_succ_eq; [exact HG | apply T_Add; [exact Ha | apply has_type_iter_succ; exact Hb] | apply has_type_iter_succ; apply T_Add; assumption | exact IHk].
Qed.

Lemma norm_Cons_ff_nd : forall G Delta w,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  has_type (TyN1 :: G) (tm_shift (TmNorm w)) TyN1 ->
  tm_subst0 (TmNorm TmFF) (tm_shift (TmNorm w)) = TmNorm w ->
  tm_subst0 (n1_const 2) (tm_shift (TmNorm w)) = TmNorm w ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo TmFF w)) (iter_succ 5 (TmNorm w))).
Proof.
  intros G Delta w HG HDel Hw Hsh_t Hsh1 Hsh2.
  eapply ipv_eq_trans.
  - apply norm_Cons_eq_nd; [exact HDel | apply has_type_FF; exact HG | exact Hw].
  - apply ipv_iter_succ_eq with (k := 3); [exact HG | apply T_Add; [apply T_Norm; apply has_type_FF; exact HG | apply T_Norm; exact Hw] | apply has_type_iter_succ with (k := 2); apply T_Norm; exact Hw |].
    eapply ipv_eq_trans.
    + apply ipv_add_l_eq; [exact HG | apply T_Norm; apply has_type_FF; exact HG | apply has_type_n1_const; exact HG | exact Hsh_t | exact Hsh1 | exact Hsh2 |].
      apply norm_FF_nd; assumption.
    + apply add_const_nd with (k := 2); [exact HG | exact HDel | apply T_Norm; exact Hw].
Qed.

Lemma norm_Cons_tt_nd : forall G Delta w,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  has_type (TyN1 :: G) (tm_shift (TmNorm w)) TyN1 ->
  tm_subst0 (TmNorm TmTT) (tm_shift (TmNorm w)) = TmNorm w ->
  tm_subst0 (n1_const 2) (tm_shift (TmNorm w)) = TmNorm w ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo TmTT w)) (iter_succ 5 (TmNorm w))).
Proof.
  intros G Delta w HG HDel Hw Hsh_t Hsh1 Hsh2.
  eapply ipv_eq_trans.
  - apply norm_Cons_eq_nd; [exact HDel | apply has_type_TT; exact HG | exact Hw].
  - apply ipv_iter_succ_eq with (k := 3); [exact HG | apply T_Add; [apply T_Norm; apply has_type_TT; exact HG | apply T_Norm; exact Hw] | apply has_type_iter_succ with (k := 2); apply T_Norm; exact Hw |].
    eapply ipv_eq_trans.
    + apply ipv_add_l_eq; [exact HG | apply T_Norm; apply has_type_TT; exact HG | apply has_type_n1_const; exact HG | exact Hsh_t | exact Hsh1 | exact Hsh2 |].
      apply norm_TT_nd; assumption.
    + apply add_const_nd with (k := 2); [exact HG | exact HDel | apply T_Norm; exact Hw].
Qed.

(* ================================================================= *)
(* ones_count unfolding and two-bound invariance                     *)
(* ================================================================= *)

Lemma has_type_ones_cand : forall G v b tau,
  wf_ctx G = true ->
  has_type G v (unfold_mu (FList TyTwo)) ->
  has_type (TyW2 :: G) (tm_shift b) tau ->
  has_type G (iter_step_cand (FList TyTwo) TyN1 v ones_step b) TyN1.
Proof.
  intros G v b tau HG Hv Hsb.
  unfold iter_step_cand.
  assert (Hbr : tm_ren (up_ren S) ones_step = ones_step) by reflexivity.
  rewrite Hbr.
  set (br := TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (tm_shift b)).
  assert (Hmap : has_type G (TmMap (FList TyTwo) v [br]) (ty_subst0 TyN1 (FList TyTwo))).
  { change (ty_subst0 TyN1 (FList TyTwo)) with (ty_inst [TyN1] (FList TyTwo)).
    eapply T_Map; [exact HG | reflexivity | reflexivity | reflexivity | reflexivity | exact Hv |].
    apply TB_Cons; [| apply TB_Nil].
    unfold br. eapply T_Iter; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity] | | exact Hsb].
    apply has_type_ones_step; simpl; exact HG. }
  simpl in Hmap. unfold ones_step. simpl.
  eapply T_Case; [exact Hmap | apply has_type_ZeroN1; simpl; exact HG |].
  assert (HG1 : wf_ctx (TyProd TyTwo TyN1 :: G) = true) by (simpl; exact HG).
  assert (HG2 : wf_ctx (TyOne :: TyProd TyTwo TyN1 :: G) = true) by (simpl; exact HG).
  eapply T_Case.
  - eapply T_Fst. apply T_Var; [exact HG1 | reflexivity].
  - eapply T_Snd. apply T_Var; [exact HG2 | reflexivity].
  - apply has_type_Succ. eapply T_Snd. apply T_Var; [exact HG2 | reflexivity].
Qed.

Lemma ones_iter_nil_eq_nd : forall G Delta b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G b TyW2 ->
  has_type (TyW2 :: G) (tm_shift b) TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b)) ->
  muIPV_nd G Delta (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmNil TyTwo) ones_step b) TmZeroN1).
Proof.
  intros G Delta b HG HDel Hb Hsb Hle.
  set (v := TmInl TyOne (TyProd TyTwo TyW2) TmUnit).
  set (br := TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (tm_shift b)).
  assert (Htb : has_type_branches G [TyW2] [TyN1] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br. eapply has_type_ones_iter; [simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity] | exact Hsb]. }
  assert (Hv : has_type G v (unfold_mu (FList TyTwo))).
  { unfold unfold_mu; simpl. apply T_Inl; [reflexivity | apply T_Unit; exact HG]. }
  assert (Hmap : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyN1))
      (TmMap (FList TyTwo) v [br])
      (TmInl TyOne (TyProd TyTwo TyN1) TmUnit))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact HDel |].
      exact (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0))
               [TyW2] [TyN1] [br] TmUnit HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Unit G HG)).
    - change (TmInl TyOne (TyProd TyTwo TyN1) (TmMap TyOne TmUnit [br]))
        with (tm_subst0 (TmMap TyOne TmUnit [br]) (TmInl TyOne (TyProd TyTwo TyN1) (TmVar 0))).
      change (TmInl TyOne (TyProd TyTwo TyN1) TmUnit)
        with (tm_subst0 TmUnit (TmInl TyOne (TyProd TyTwo TyN1) (TmVar 0))).
      eapply ipv_eq_cong.
      + apply T_Inl; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]].
      + apply ND_Ax; [exact HDel |].
        exact (Ax_D5_One Intuitionistic G [TyW2] [TyN1] [br] HG eq_refl eq_refl eq_refl Htb). }
  assert (Hcand : muIPV_nd G Delta (FmEq TyN1 (iter_step_cand (FList TyTwo) TyN1 v ones_step b) TmZeroN1)).
  { unfold iter_step_cand.
    assert (Hbr : tm_ren (up_ren S) ones_step = ones_step) by reflexivity.
    rewrite Hbr. fold br.
    eapply ipv_eq_trans.
    - eapply ipv_eq_cong; [apply has_type_ones_step; exact HG | exact Hmap].
    - simpl. apply ND_Ax; [exact HDel |].
      eapply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyTwo TyN1) TyN1 TmUnit TmZeroN1
                (TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmSucc (TmSnd (TmVar 1))))
                eq_refl (T_Unit G HG)).
      + apply has_type_ZeroN1; simpl; exact HG.
      + assert (HG1 : wf_ctx (TyProd TyTwo TyN1 :: G) = true) by (simpl; exact HG).
        assert (HG2 : wf_ctx (TyOne :: TyProd TyTwo TyN1 :: G) = true) by (simpl; exact HG).
        eapply T_Case.
        * eapply T_Fst. apply T_Var; [exact HG1 | reflexivity].
        * eapply T_Snd. apply T_Var; [exact HG2 | reflexivity].
        * apply has_type_Succ. eapply T_Snd. apply T_Var; [exact HG2 | reflexivity]. }
  assert (Hcand_ty : has_type G (iter_step_cand (FList TyTwo) TyN1 v ones_step b) TyN1).
  { apply has_type_ones_cand with (tau := TyW2); assumption. }
  assert (Hguard : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (iter_step_cand (FList TyTwo) TyN1 v ones_step b)) (TmNorm b))).
  { eapply ipv_sub_eq_l.
    - apply ipv_norm_eq; [reflexivity | exact HG | apply has_type_ZeroN1; exact HG | exact Hcand_ty |].
      apply ipv_eq_sym; [exact Hcand_ty | apply has_type_ZeroN1; exact HG | exact Hcand].
    - eapply ipv_sub_eq_l.
      + apply ipv_eq_sym; [apply T_Norm; apply has_type_ZeroN1; exact HG | apply T_Norm; apply has_type_Nil_W2; exact HG |].
        apply norm_ZeroN1_eq_Nil_nd; [reflexivity | exact HG | exact HDel].
      + exact Hle. }
  eapply ipv_eq_trans; [| exact Hcand].
  change (TmNil TyTwo) with (TmIn (FList TyTwo) v).
  eapply ND_ImpE.
  - apply ND_Ax; [exact HDel |].
    exact (Ax_I1 Intuitionistic G (FList TyTwo) TyN1 TyW2 v ones_step b
             eq_refl eq_refl Hv (has_type_ones_step G HG) Hb).
  - exact Hguard.
Qed.

Lemma ones_iter_cand_bit_nd : forall G Delta bit (Hbit : bit = TmFF \/ bit = TmTT) t b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G t TyW2 -> has_type G b TyW2 ->
  has_type (TyW2 :: G) (tm_shift b) TyW2 ->
  tm_subst0 t (tm_shift b) = b ->
  has_type (TyTwo :: G) (tm_shift (TmMap (TyVar 0) t [TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (tm_shift b)])) TyN1 ->
  tm_subst0 (TmMap TyTwo bit [TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (tm_shift b)])
    (tm_shift (TmMap (TyVar 0) t [TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (tm_shift b)])) =
    TmMap (TyVar 0) t [TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (tm_shift b)] ->
  tm_subst0 bit
    (tm_shift (TmMap (TyVar 0) t [TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (tm_shift b)])) =
    TmMap (TyVar 0) t [TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (tm_shift b)] ->
  has_type (TyOne :: G) (tm_shift (TmIter (FList TyTwo) TyN1 t ones_step b)) TyN1 ->
  has_type (TyOne :: TyTwo :: G) (tm_shift (tm_shift (TmIter (FList TyTwo) TyN1 t ones_step b))) TyN1 ->
  tm_subst0 (TmFst (TmPair bit (TmIter (FList TyTwo) TyN1 t ones_step b)))
    (TmCase (TmVar 0)
      (TmSnd (TmPair bit (tm_shift (tm_shift (TmIter (FList TyTwo) TyN1 t ones_step b)))))
      (TmSucc (TmSnd (TmPair bit (tm_shift (tm_shift (TmIter (FList TyTwo) TyN1 t ones_step b))))))) =
    TmCase (TmFst (TmPair bit (TmIter (FList TyTwo) TyN1 t ones_step b)))
      (TmSnd (tm_shift (TmPair bit (TmIter (FList TyTwo) TyN1 t ones_step b))))
      (TmSucc (TmSnd (tm_shift (TmPair bit (TmIter (FList TyTwo) TyN1 t ones_step b))))) ->
  tm_subst0 bit
    (TmCase (TmVar 0)
      (TmSnd (TmPair bit (tm_shift (tm_shift (TmIter (FList TyTwo) TyN1 t ones_step b)))))
      (TmSucc (TmSnd (TmPair bit (tm_shift (tm_shift (TmIter (FList TyTwo) TyN1 t ones_step b))))))) =
    TmCase bit
      (TmSnd (TmPair bit (tm_shift (TmIter (FList TyTwo) TyN1 t ones_step b))))
      (TmSucc (TmSnd (TmPair bit (tm_shift (TmIter (FList TyTwo) TyN1 t ones_step b))))) ->
  tm_subst0 (TmPair bit (TmIter (FList TyTwo) TyN1 t ones_step b))
    (TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmSucc (TmSnd (TmVar 1)))) =
    TmCase (TmFst (TmPair bit (TmIter (FList TyTwo) TyN1 t ones_step b)))
      (TmSnd (tm_shift (TmPair bit (TmIter (FList TyTwo) TyN1 t ones_step b))))
      (TmSucc (TmSnd (tm_shift (TmPair bit (TmIter (FList TyTwo) TyN1 t ones_step b))))) ->
  tm_subst0 TmUnit (TmSnd (TmPair bit (tm_shift (TmIter (FList TyTwo) TyN1 t ones_step b)))) =
    TmSnd (TmPair bit (TmIter (FList TyTwo) TyN1 t ones_step b)) ->
  tm_subst0 TmUnit (TmSucc (TmSnd (TmPair bit (tm_shift (TmIter (FList TyTwo) TyN1 t ones_step b))))) =
    TmSucc (TmSnd (TmPair bit (TmIter (FList TyTwo) TyN1 t ones_step b))) ->
  let r := TmIter (FList TyTwo) TyN1 t ones_step b in
  muIPV_nd G Delta
    (FmEq TyN1
      (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair bit t)) ones_step b)
      (match bit with TmInl _ _ _ => r | _ => TmSucc r end)).
Proof.
  intros G Delta bit Hbit t b HG HDel Ht Hb Hsb Hsh_b Hty_m2 Hsh_p1 Hsh_p2 Hty_rsh1 Hty_rsh2 Hsh_c1 Hsh_c2 Hsh_pair Hsh_u1 Hsh_u2 r.
  set (v := TmInr TyOne (TyProd TyTwo TyW2) (TmPair bit t)).
  set (br := TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (tm_shift b)).
  assert (Hbit_ty : has_type G bit TyTwo).
  { destruct Hbit as [-> | ->]; [apply has_type_FF | apply has_type_TT]; exact HG. }
  assert (Hr : has_type G r TyN1) by (apply has_type_ones_iter with (tau := TyW2); assumption).
  assert (Htb : has_type_branches G [TyW2] [TyN1] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br. eapply has_type_ones_iter; [simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity] | exact Hsb]. }
  assert (Hmap_prod : muIPV_nd G Delta
    (FmEq (TyProd TyTwo TyN1)
      (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair bit t) [br])
      (TmPair bit r))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact HDel |].
      exact (Ax_D5_Prod Intuitionistic G (ty_shift TyTwo) (TyVar 0) [TyW2] [TyN1] [br] bit t
               HG eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Htb Hbit_ty Ht).
    - eapply ipv_eq_trans.
      + assert (Ep1 : TmPair (TmMap (ty_shift TyTwo) bit [br]) (TmMap (TyVar 0) t [br]) =
          tm_subst0 (TmMap TyTwo bit [br]) (TmPair (TmVar 0) (tm_shift (TmMap (TyVar 0) t [br])))).
        { change (tm_subst0 (TmMap TyTwo bit [br]) (TmPair (TmVar 0) (tm_shift (TmMap (TyVar 0) t [br]))))
            with (TmPair (TmMap (ty_shift TyTwo) bit [br]) (tm_subst0 (TmMap TyTwo bit [br]) (tm_shift (TmMap (TyVar 0) t [br])))).
          rewrite Hsh_p1. reflexivity. }
        assert (Ep2 : TmPair bit (TmMap (TyVar 0) t [br]) =
          tm_subst0 bit (TmPair (TmVar 0) (tm_shift (TmMap (TyVar 0) t [br])))).
        { change (tm_subst0 bit (TmPair (TmVar 0) (tm_shift (TmMap (TyVar 0) t [br]))))
            with (TmPair bit (tm_subst0 bit (tm_shift (TmMap (TyVar 0) t [br])))).
          rewrite Hsh_p2. reflexivity. }
        rewrite Ep1, Ep2.
        eapply ipv_eq_cong.
        * apply T_Pair; [apply T_Var; [simpl; exact HG | reflexivity] | exact Hty_m2].
        * apply map_TyTwo_id_nd with (alpha := TyW2) (beta := TyN1); [reflexivity | reflexivity | exact HDel | exact Htb | exact Hbit_ty].
      + change (TmPair bit (TmMap (TyVar 0) t [br]))
          with (tm_subst0 (TmMap (TyVar 0) t [br]) (TmPair bit (TmVar 0))).
        assert (Hpair_r : tm_subst0 r (TmPair bit (TmVar 0)) = TmPair bit r).
        { destruct Hbit as [-> | ->]; reflexivity. }
        rewrite <- Hpair_r.
        eapply ipv_eq_cong.
        * apply T_Pair.
          { destruct Hbit as [-> | ->]; [apply has_type_FF | apply has_type_TT]; simpl; exact HG. }
          { apply T_Var; [simpl; exact HG | reflexivity]. }
        * assert (Hr_eq : tm_subst0 t br = r).
          { unfold br, r.
            change (tm_subst0 t (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (tm_shift b)))
              with (TmIter (FList TyTwo) TyN1 t (tm_subst (up (scons t TmVar)) ones_step) (tm_subst0 t (tm_shift b))).
            assert (Hstep_sub : tm_subst (up (scons t TmVar)) ones_step = ones_step) by reflexivity.
            rewrite Hstep_sub, Hsh_b. reflexivity. }
          rewrite <- Hr_eq.
          apply ND_Ax; [exact HDel |].
          exact (Ax_D5_Var Intuitionistic G [TyW2] [TyN1] [br] 0 TyW2 TyN1 br t
                   HG eq_refl eq_refl eq_refl Htb eq_refl eq_refl eq_refl Ht). }
  assert (Hmap : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyN1))
      (TmMap (FList TyTwo) v [br])
      (TmInr TyOne (TyProd TyTwo TyN1) (TmPair bit r)))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact HDel |].
      exact (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0))
               [TyW2] [TyN1] [br] (TmPair bit t) HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Pair G bit t TyTwo TyW2 Hbit_ty Ht)).
    - change (TmInr TyOne (TyProd TyTwo TyN1) (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair bit t) [br]))
        with (tm_subst0 (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair bit t) [br]) (TmInr TyOne (TyProd TyTwo TyN1) (TmVar 0))).
      change (TmInr TyOne (TyProd TyTwo TyN1) (TmPair bit r))
        with (tm_subst0 (TmPair bit r) (TmInr TyOne (TyProd TyTwo TyN1) (TmVar 0))).
      eapply ipv_eq_cong.
      + apply T_Inr; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]].
      + exact Hmap_prod. }
  assert (Hcand1 : muIPV_nd G Delta
    (FmEq TyN1
      (iter_step_cand (FList TyTwo) TyN1 v ones_step b)
      (TmCase (TmFst (TmPair bit r))
        (TmSnd (tm_shift (TmPair bit r)))
        (TmSucc (TmSnd (tm_shift (TmPair bit r))))))).
  { unfold iter_step_cand.
    assert (Hbr : tm_ren (up_ren S) ones_step = ones_step) by reflexivity.
    rewrite Hbr. fold br.
    eapply ipv_eq_trans.
    - eapply ipv_eq_cong; [apply has_type_ones_step; exact HG | exact Hmap].
    - assert (Hsub_step : tm_subst0 (TmInr TyOne (TyProd TyTwo TyN1) (TmPair bit r)) ones_step =
        TmCase (TmInr TyOne (TyProd TyTwo TyN1) (TmPair bit r)) TmZeroN1
          (TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmSucc (TmSnd (TmVar 1))))).
      { unfold ones_step.
        change (tm_subst0 (TmInr TyOne (TyProd TyTwo TyN1) (TmPair bit r))
                  (TmCase (TmVar 0) TmZeroN1 (TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmSucc (TmSnd (TmVar 1))))))
          with (TmCase (TmInr TyOne (TyProd TyTwo TyN1) (TmPair bit r))
                 (tm_subst (up (scons (TmInr TyOne (TyProd TyTwo TyN1) (TmPair bit r)) TmVar)) TmZeroN1)
                 (tm_subst (up (scons (TmInr TyOne (TyProd TyTwo TyN1) (TmPair bit r)) TmVar))
                   (TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmSucc (TmSnd (TmVar 1)))))).
        assert (Hz : tm_subst (up (scons (TmInr TyOne (TyProd TyTwo TyN1) (TmPair bit r)) TmVar)) TmZeroN1 = TmZeroN1) by reflexivity.
        assert (Hc : tm_subst (up (scons (TmInr TyOne (TyProd TyTwo TyN1) (TmPair bit r)) TmVar))
                       (TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmSucc (TmSnd (TmVar 1)))) =
                     TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmSucc (TmSnd (TmVar 1)))) by reflexivity.
        rewrite Hz, Hc. reflexivity. }
      rewrite Hsub_step, <- Hsh_pair.
      apply ND_Ax; [exact HDel |].
      eapply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyTwo TyN1) TyN1 (TmPair bit r) TmZeroN1
                (TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmSucc (TmSnd (TmVar 1))))
                eq_refl (T_Pair G bit r TyTwo TyN1 Hbit_ty Hr)).
      + apply has_type_ZeroN1; simpl; exact HG.
      + assert (HG1 : wf_ctx (TyProd TyTwo TyN1 :: G) = true) by (simpl; exact HG).
        assert (HG2 : wf_ctx (TyOne :: TyProd TyTwo TyN1 :: G) = true) by (simpl; exact HG).
        eapply T_Case.
        * eapply T_Fst. apply T_Var; [exact HG1 | reflexivity].
        * eapply T_Snd. apply T_Var; [exact HG2 | reflexivity].
        * apply has_type_Succ. eapply T_Snd. apply T_Var; [exact HG2 | reflexivity]. }
  assert (Hcand2 : muIPV_nd G Delta
    (FmEq TyN1
      (TmCase (TmFst (TmPair bit r))
        (TmSnd (tm_shift (TmPair bit r)))
        (TmSucc (TmSnd (tm_shift (TmPair bit r)))))
      (TmCase bit
        (TmSnd (TmPair bit (tm_shift r)))
        (TmSucc (TmSnd (TmPair bit (tm_shift r))))))).
  { assert (Ec1 : TmCase (TmFst (TmPair bit r)) (TmSnd (tm_shift (TmPair bit r))) (TmSucc (TmSnd (tm_shift (TmPair bit r)))) =
      tm_subst0 (TmFst (TmPair bit r))
        (TmCase (TmVar 0)
          (TmSnd (TmPair bit (tm_shift (tm_shift r))))
          (TmSucc (TmSnd (TmPair bit (tm_shift (tm_shift r))))))) by exact (eq_sym Hsh_c1).
    assert (Ec2 : TmCase bit (TmSnd (TmPair bit (tm_shift r))) (TmSucc (TmSnd (TmPair bit (tm_shift r)))) =
      tm_subst0 bit
        (TmCase (TmVar 0)
          (TmSnd (TmPair bit (tm_shift (tm_shift r))))
          (TmSucc (TmSnd (TmPair bit (tm_shift (tm_shift r))))))) by exact (eq_sym Hsh_c2).
    rewrite Ec1, Ec2.
    eapply ipv_eq_cong.
    - assert (HG1 : wf_ctx (TyTwo :: G) = true) by (simpl; exact HG).
      assert (HG2 : wf_ctx (TyOne :: TyTwo :: G) = true) by (simpl; exact HG).
      assert (Hbit2 : has_type (TyOne :: TyTwo :: G) bit TyTwo).
      { destruct Hbit as [-> | ->]; [apply has_type_FF | apply has_type_TT]; exact HG2. }
      eapply T_Case.
      + apply T_Var; [exact HG1 | reflexivity].
      + eapply T_Snd. apply T_Pair; [exact Hbit2 | exact Hty_rsh2].
      + apply has_type_Succ. eapply T_Snd. apply T_Pair; [exact Hbit2 | exact Hty_rsh2].
    - apply ND_Ax; [exact HDel | exact (Ax_D2_Fst Intuitionistic G TyTwo TyN1 bit r Hbit_ty Hr)]. }
  assert (Hcand3 : muIPV_nd G Delta
    (FmEq TyN1
      (TmCase bit
        (TmSnd (TmPair bit (tm_shift r)))
        (TmSucc (TmSnd (TmPair bit (tm_shift r)))))
      (match bit with TmInl _ _ _ => r | _ => TmSucc r end))).
  { assert (Hbit1 : has_type (TyOne :: G) bit TyTwo).
    { destruct Hbit as [-> | ->]; [apply has_type_FF | apply has_type_TT]; simpl; exact HG. }
    destruct Hbit as [-> | ->].
    - eapply ipv_eq_trans with (t2 := TmSnd (TmPair TmFF r)).
      + rewrite <- Hsh_u1.
        apply ND_Ax; [exact HDel |].
        unfold TmFF.
        eapply (Ax_D3_BetaL Intuitionistic G TyOne TyOne TyN1 TmUnit
                  (TmSnd (TmPair TmFF (tm_shift r)))
                  (TmSucc (TmSnd (TmPair TmFF (tm_shift r))))
                  eq_refl (T_Unit G HG)).
        * eapply T_Snd. apply T_Pair; [exact Hbit1 | exact Hty_rsh1].
        * apply has_type_Succ. eapply T_Snd. apply T_Pair; [exact Hbit1 | exact Hty_rsh1].
      + apply ND_Ax; [exact HDel | exact (Ax_D2_Snd Intuitionistic G TyTwo TyN1 TmFF r (has_type_FF G HG) Hr)].
    - eapply ipv_eq_trans with (t2 := TmSucc (TmSnd (TmPair TmTT r))).
      + rewrite <- Hsh_u2.
        apply ND_Ax; [exact HDel |].
        unfold TmTT.
        eapply (Ax_D3_BetaR Intuitionistic G TyOne TyOne TyN1 TmUnit
                  (TmSnd (TmPair TmTT (tm_shift r)))
                  (TmSucc (TmSnd (TmPair TmTT (tm_shift r))))
                  eq_refl (T_Unit G HG)).
        * eapply T_Snd. apply T_Pair; [exact Hbit1 | exact Hty_rsh1].
        * apply has_type_Succ. eapply T_Snd. apply T_Pair; [exact Hbit1 | exact Hty_rsh1].
      + apply ipv_succ_eq; [exact HG | eapply T_Snd; apply T_Pair; [apply has_type_TT; exact HG | exact Hr] | exact Hr |].
        apply ND_Ax; [exact HDel | exact (Ax_D2_Snd Intuitionistic G TyTwo TyN1 TmTT r (has_type_TT G HG) Hr)]. }
  eapply ipv_eq_trans; [exact Hcand1 | eapply ipv_eq_trans; [exact Hcand2 | exact Hcand3]].
Qed.

Ltac auto_ht :=
  repeat match goal with
  | |- has_type _ (tm_shift _) _ => unfold tm_shift; simpl
  | |- has_type _ TmZeroN1 _ => apply has_type_ZeroN1; reflexivity
  | |- has_type _ (TmSucc _) _ => apply has_type_Succ
  | |- has_type _ TmFF _ => apply has_type_FF; reflexivity
  | |- has_type _ TmTT _ => apply has_type_TT; reflexivity
  | |- has_type _ (TmNil TyTwo) _ => apply has_type_Nil_W2; reflexivity
  | |- has_type _ (TmCons TyTwo _ _) _ => apply has_type_Cons_W2
  | |- has_type _ (TmPair _ _) _ => apply T_Pair
  | |- has_type _ (TmVar _) _ => apply T_Var; [reflexivity | reflexivity]
  | |- has_type _ (TmNorm _) _ => eapply T_Norm
  | |- has_type _ (TmAdd _ _) _ => apply T_Add
  | |- has_type _ (TmMul _ _) _ => apply T_Mul
  | |- has_type _ (TmIter (FList TyTwo) TyN1 _ _ _) _ =>
      eapply has_type_ones_iter; [reflexivity | | ]
  | |- has_type _ (TmMap (TyVar 0) _ [_]) _ =>
      eapply T_Map; [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | apply TB_Cons; [| apply TB_Nil]]
  | |- has_type _ (TmIn (FList TyTwo) _) _ => apply T_In; [reflexivity | unfold unfold_mu; simpl]
  | |- has_type _ (TmIn FN1 _) _ => apply T_In; [reflexivity | unfold unfold_mu; simpl]
  | |- has_type _ (TmInl _ _ _) _ => apply T_Inl; [reflexivity |]
  | |- has_type _ (TmInr _ _ _) _ => apply T_Inr; [reflexivity |]
  | |- has_type _ TmUnit _ => apply T_Unit; reflexivity
  end.

(* Prove tytwo_cases_var1 from Delta = [] first, then weaken with ipv_from_nil! *)
Lemma tytwo_cases_var1 : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  nth_error G 1 = Some TyTwo ->
  muIPV_nd G Delta (FmOr (FmEq TyTwo (TmVar 1) TmFF) (FmEq TyTwo (TmVar 1) TmTT)).
Proof.
  intros G Delta HG HDel Hvar.
  apply ipv_from_nil; [exact HDel |].
  assert (Hwf_goal : wf_fm G (FmOr (FmEq TyTwo (TmVar 1) TmFF) (FmEq TyTwo (TmVar 1) TmTT))).
  { apply WF_Or; apply WF_Eq; try (apply T_Var; assumption); [apply has_type_FF | apply has_type_TT]; exact HG. }
  eapply ND_OrE.
  - apply ND_Ax; [constructor |].
    exact (Ax_D3_Exhaust Intuitionistic G TyOne TyOne (TmVar 1) (T_Var G 1 TyTwo HG Hvar)).
  - eapply ND_ExistsE.
    + exact Hwf_goal.
    + apply ND_Hyp; [exact HG | | left; reflexivity].
      constructor; [| constructor].
      unfold FmBExistsSub. apply WF_Exists; [reflexivity|].
      apply WF_And; [apply WF_Sub; apply T_Var; [simpl; exact HG | reflexivity | simpl; exact HG | simpl; exact Hvar] |].
      apply WF_Eq; [apply T_Var; [simpl; exact HG | simpl; exact Hvar] | apply T_Inl; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]]].
    + simpl.
      assert (HG1 : wf_ctx (TyOne :: G) = true) by (simpl; exact HG).
      assert (HDel1 : Forall (wf_fm (TyOne :: G)) [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 2)) (FmEq TyTwo (TmVar 2) (TmInl TyOne TyOne (TmVar 0)))]).
      { constructor; [| constructor].
        apply WF_And; [apply WF_Sub; apply T_Var; [exact HG1 | reflexivity | exact HG1 | simpl; exact Hvar] |].
        apply WF_Eq; [apply T_Var; [exact HG1 | simpl; exact Hvar] | apply T_Inl; [reflexivity | apply T_Var; [exact HG1 | reflexivity]]]. }
      apply ND_OrI1.
      { apply WF_Eq; [apply T_Var; [exact HG1 | simpl; exact Hvar] | apply has_type_TT; exact HG1]. }
      eapply ipv_eq_trans.
      * eapply ND_AndE2. apply ND_Hyp; [exact HG1 | exact HDel1 | left; reflexivity].
      * change (TmInl TyOne TyOne (TmVar 0)) with (tm_subst0 (TmVar 0) (TmInl TyOne TyOne (TmVar 0))).
        change TmFF with (tm_subst0 TmUnit (TmInl TyOne TyOne (TmVar 0))).
        eapply ipv_eq_cong.
        { apply T_Inl; [reflexivity | apply T_Var; [simpl; exact HG1 | reflexivity]]. }
        { apply ND_Ax; [exact HDel1 | apply Ax_D1_One; apply T_Var; [exact HG1 | reflexivity]]. }
  - eapply ND_ExistsE.
    + exact Hwf_goal.
    + apply ND_Hyp; [exact HG | | left; reflexivity].
      constructor; [| constructor].
      unfold FmBExistsSub. apply WF_Exists; [reflexivity|].
      apply WF_And; [apply WF_Sub; apply T_Var; [simpl; exact HG | reflexivity | simpl; exact HG | simpl; exact Hvar] |].
      apply WF_Eq; [apply T_Var; [simpl; exact HG | simpl; exact Hvar] | apply T_Inr; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]]].
    + simpl.
      assert (HG1 : wf_ctx (TyOne :: G) = true) by (simpl; exact HG).
      assert (HDel1 : Forall (wf_fm (TyOne :: G)) [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 2)) (FmEq TyTwo (TmVar 2) (TmInr TyOne TyOne (TmVar 0)))]).
      { constructor; [| constructor].
        apply WF_And; [apply WF_Sub; apply T_Var; [exact HG1 | reflexivity | exact HG1 | simpl; exact Hvar] |].
        apply WF_Eq; [apply T_Var; [exact HG1 | simpl; exact Hvar] | apply T_Inr; [reflexivity | apply T_Var; [exact HG1 | reflexivity]]]. }
      apply ND_OrI2.
      { apply WF_Eq; [apply T_Var; [exact HG1 | simpl; exact Hvar] | apply has_type_FF; exact HG1]. }
      eapply ipv_eq_trans.
      * eapply ND_AndE2. apply ND_Hyp; [exact HG1 | exact HDel1 | left; reflexivity].
      * change (TmInr TyOne TyOne (TmVar 0)) with (tm_subst0 (TmVar 0) (TmInr TyOne TyOne (TmVar 0))).
        change TmTT with (tm_subst0 TmUnit (TmInr TyOne TyOne (TmVar 0))).
        eapply ipv_eq_cong.
        { apply T_Inr; [reflexivity | apply T_Var; [simpl; exact HG1 | reflexivity]]. }
        { apply ND_Ax; [exact HDel1 | apply Ax_D1_One; apply T_Var; [exact HG1 | reflexivity]]. }
Qed.

Definition ones_count_inv_fm : fm :=
  FmImp
    (FmAnd
      (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
      (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
    (FmAnd
      (FmEq TyN1
        (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 1))
        (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2)))
      (FmSub TyN1 TyN1
        (TmNorm (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 1)))
        (TmNorm (TmVar 0)))).

Lemma ones_count_inv_closed :
  muIPV_prv [] (FmForall TyW2 (FmForall TyW2 (FmForall TyW2 ones_count_inv_fm))).
Proof.
  apply ipv_to_prv.
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  apply prv_to_ipv; [constructor |].
  set (G := [TyW2; TyW2]).
  assert (HG : wf_ctx G = true) by reflexivity.
  assert (Hwf_inv : wf_fm (TyW2 :: G) ones_count_inv_fm).
  { unfold ones_count_inv_fm.
    apply WF_Imp; [apply WF_And; apply WF_Sub; auto_ht |].
    apply WF_And; [apply WF_Eq; auto_ht | apply WF_Sub; auto_ht]. }
  assert (Hd0_inv : is_Delta0 ones_count_inv_fm).
  { unfold ones_count_inv_fm. repeat constructor. }
  apply ipv_to_prv.
  eapply ND_ImpE.
  - apply prv_to_ipv; [constructor | exact (lemma_3_8_b_list_ind G TyTwo ones_count_inv_fm eq_refl Hwf_inv Hd0_inv)].
  - apply ND_AndI.
    + (* Base case: TmNil TyTwo *)
      simpl.
      assert (Hwf_ante : wf_fm G (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0))) (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 1))))).
      { apply WF_And; apply WF_Sub; auto_ht. }
      apply ND_ImpI; [exact Hwf_ante |].
      set (Del := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0))) (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 1)))]).
      assert (HDel : Forall (wf_fm G) Del) by (constructor; [exact Hwf_ante | constructor]).
      assert (Hle1 : muIPV_nd G Del (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0)))).
      { eapply ND_AndE1. apply ND_Hyp; [exact HG | exact HDel | left; reflexivity]. }
      assert (Hle2 : muIPV_nd G Del (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 1)))).
      { eapply ND_AndE2. apply ND_Hyp; [exact HG | exact HDel | left; reflexivity]. }
      assert (Heq1 : muIPV_nd G Del (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmNil TyTwo) ones_step (TmVar 0)) TmZeroN1)).
      { apply ones_iter_nil_eq_nd; [exact HG | exact HDel | auto_ht | auto_ht | exact Hle1]. }
      assert (Heq2 : muIPV_nd G Del (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmNil TyTwo) ones_step (TmVar 1)) TmZeroN1)).
      { apply ones_iter_nil_eq_nd; [exact HG | exact HDel | auto_ht | auto_ht | exact Hle2]. }
      apply ND_AndI.
      * eapply ipv_eq_trans; [exact Heq1 |].
        apply ipv_eq_sym; [auto_ht | auto_ht | exact Heq2].
      * eapply ipv_sub_eq_l.
        { apply ipv_eq_sym; [auto_ht | auto_ht |].
          apply ipv_norm_eq; [reflexivity | exact HG | auto_ht | auto_ht | exact Heq1]. }
        eapply ipv_sub_eq_l.
        { apply ipv_eq_sym; [auto_ht | auto_ht | apply norm_ZeroN1_eq_Nil_nd; [reflexivity | exact HG | exact HDel]]. }
        apply sub_refl_nd; [reflexivity | exact HDel | auto_ht].
    + (* Step case *)
      unfold list_ind_step_fm.
      apply ND_ForallI; [reflexivity | exact HG | constructor |].
      apply ND_ForallI; [reflexivity | reflexivity | constructor |].
      set (Gs := [TyW2; TyTwo; TyW2; TyW2]).
      assert (HGs : wf_ctx Gs = true) by reflexivity.
      assert (Hwf_ih : wf_fm Gs (fm_ren (up_ren S) ones_count_inv_fm)).
      { simpl. apply WF_Imp; [apply WF_And; apply WF_Sub; auto_ht | apply WF_And; [apply WF_Eq; auto_ht | apply WF_Sub; auto_ht]]. }
      apply ND_ImpI; [exact Hwf_ih |].
      set (IH := fm_ren (up_ren S) ones_count_inv_fm).
      assert (HDel0 : Forall (wf_fm Gs) [IH]) by (constructor; [exact Hwf_ih | constructor]).
      (* Split on d = TmVar 1 being TmFF or TmTT *)
      eapply ND_OrE.
      * apply tytwo_cases_var1; [exact HGs | exact HDel0 | reflexivity].
      * (* Case d = TmFF *)
        set (Heq_d := FmEq TyTwo (TmVar 1) TmFF).
        assert (Hwf_eqd : wf_fm Gs Heq_d) by (apply WF_Eq; auto_ht).
        assert (HDel1 : Forall (wf_fm Gs) [Heq_d; IH]) by (constructor; [exact Hwf_eqd | exact HDel0]).
        (* Prove for TmFF and transport to TmVar 1 via ND_EqE *)
        set (phi_bit :=
          FmImp
            (FmAnd
              (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmNorm (TmVar 3)))
              (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmNorm (TmVar 4))))
            (FmAnd
              (FmEq TyN1
                (TmIter (FList TyTwo) TyN1 (TmCons TyTwo (TmVar 0) (TmVar 1)) ones_step (TmVar 3))
                (TmIter (FList TyTwo) TyN1 (TmCons TyTwo (TmVar 0) (TmVar 1)) ones_step (TmVar 4)))
              (FmSub TyN1 TyN1
                (TmNorm (TmIter (FList TyTwo) TyN1 (TmCons TyTwo (TmVar 0) (TmVar 1)) ones_step (TmVar 3)))
                (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1)))))).
        assert (Hwf_pb : wf_fm (TyTwo :: Gs) phi_bit).
        { unfold phi_bit. apply WF_Imp; [apply WF_And; apply WF_Sub; auto_ht | apply WF_And; [apply WF_Eq; auto_ht | apply WF_Sub; auto_ht]]. }
        change (fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i : nat => TmVar (S (S i)))) ones_count_inv_fm)
          with (fm_subst0 (TmVar 1) phi_bit).
        eapply ND_EqE; [exact Hwf_pb | |].
        { apply ipv_eq_sym; [auto_ht | auto_ht | apply ND_Hyp; [exact HGs | exact HDel1 | left; reflexivity]]. }
        simpl.
        assert (Hwf_ante_ff : wf_fm Gs (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmFF (TmVar 0))) (TmNorm (TmVar 2))) (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmFF (TmVar 0))) (TmNorm (TmVar 3))))).
        { apply WF_And; apply WF_Sub; auto_ht. }
        apply ND_ImpI; [exact Hwf_ante_ff |].
        set (Del_ff := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmFF (TmVar 0))) (TmNorm (TmVar 2))) (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmFF (TmVar 0))) (TmNorm (TmVar 3))); Heq_d; IH]).
        assert (HDel_ff : Forall (wf_fm Gs) Del_ff) by (constructor; [exact Hwf_ante_ff | exact HDel1]).
        assert (Ht_le_cons : muIPV_nd Gs Del_ff (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyTwo TmFF (TmVar 0))))).
        { eapply ipv_sub_eq_r.
          - apply ipv_eq_sym; [auto_ht | auto_ht | apply norm_Cons_ff_nd; [exact HGs | exact HDel_ff | auto_ht | auto_ht | reflexivity | reflexivity]].
          - apply ipv_n_le_iter_succ with (k := 5); [exact HGs | exact HDel_ff | auto_ht]. }
        assert (Hle1 : muIPV_nd Gs Del_ff (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))).
        { eapply ipv_sub_trans; [exact HDel_ff | auto_ht | auto_ht | auto_ht | exact Ht_le_cons |].
          eapply ND_AndE1. apply ND_Hyp; [exact HGs | exact HDel_ff | left; reflexivity]. }
        assert (Hle2 : muIPV_nd Gs Del_ff (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 3)))).
        { eapply ipv_sub_trans; [exact HDel_ff | auto_ht | auto_ht | auto_ht | exact Ht_le_cons |].
          eapply ND_AndE2. apply ND_Hyp; [exact HGs | exact HDel_ff | left; reflexivity]. }
        assert (HIH_res : muIPV_nd Gs Del_ff
          (FmAnd
            (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2)) (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 3)))
            (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2))) (TmNorm (TmVar 0))))).
        { eapply ND_ImpE.
          - apply ND_Hyp; [exact HGs | exact HDel_ff | right; right; left; reflexivity].
          - apply ND_AndI; [exact Hle1 | exact Hle2]. }
        assert (Hr_eq : muIPV_nd Gs Del_ff (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2)) (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 3)))).
        { eapply ND_AndE1; exact HIH_res. }
        assert (Hr_le : muIPV_nd Gs Del_ff (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2))) (TmNorm (TmVar 0)))).
        { eapply ND_AndE2; exact HIH_res. }
        assert (Hcand1 : muIPV_nd Gs Del_ff (FmEq TyN1 (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmFF (TmVar 0))) ones_step (TmVar 2)) (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2)))).
        { eapply ones_iter_cand_bit_nd; [left; reflexivity | exact HGs | exact HDel_ff | auto_ht | auto_ht | auto_ht | reflexivity | auto_ht | reflexivity | reflexivity | auto_ht | auto_ht | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity]. }
        assert (Hcand2 : muIPV_nd Gs Del_ff (FmEq TyN1 (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmFF (TmVar 0))) ones_step (TmVar 3)) (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 3)))).
        { eapply ones_iter_cand_bit_nd; [left; reflexivity | exact HGs | exact HDel_ff | auto_ht | auto_ht | auto_ht | reflexivity | auto_ht | reflexivity | reflexivity | auto_ht | auto_ht | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity]. }
        assert (Hstep1 : muIPV_nd Gs Del_ff (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmCons TyTwo TmFF (TmVar 0)) ones_step (TmVar 2)) (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2)))).
        { eapply ipv_eq_trans; [| exact Hcand1].
          change (TmCons TyTwo TmFF (TmVar 0)) with (TmIn (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmFF (TmVar 0)))).
          eapply ND_ImpE.
          - apply ND_Ax; [exact HDel_ff |].
            exact (Ax_I1 Intuitionistic Gs (FList TyTwo) TyN1 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmFF (TmVar 0))) ones_step (TmVar 2)
                     eq_refl eq_refl ltac:(unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht]) (has_type_ones_step Gs HGs) ltac:(auto_ht)).
          - eapply ipv_sub_eq_l.
            + apply ipv_norm_eq; [reflexivity | exact HGs | auto_ht | apply has_type_ones_cand with (tau := TyW2); [exact HGs | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | auto_ht] |].
              apply ipv_eq_sym; [apply has_type_ones_cand with (tau := TyW2); [exact HGs | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | auto_ht] | auto_ht | exact Hcand1].
            + eapply ipv_sub_trans; [exact HDel_ff | auto_ht | auto_ht | auto_ht | exact Hr_le | exact Hle1]. }
        assert (Hstep2 : muIPV_nd Gs Del_ff (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmCons TyTwo TmFF (TmVar 0)) ones_step (TmVar 3)) (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 3)))).
        { eapply ipv_eq_trans; [| exact Hcand2].
          change (TmCons TyTwo TmFF (TmVar 0)) with (TmIn (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmFF (TmVar 0)))).
          eapply ND_ImpE.
          - apply ND_Ax; [exact HDel_ff |].
            exact (Ax_I1 Intuitionistic Gs (FList TyTwo) TyN1 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmFF (TmVar 0))) ones_step (TmVar 3)
                     eq_refl eq_refl ltac:(unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht]) (has_type_ones_step Gs HGs) ltac:(auto_ht)).
          - eapply ipv_sub_eq_l.
            + apply ipv_norm_eq; [reflexivity | exact HGs | auto_ht | apply has_type_ones_cand with (tau := TyW2); [exact HGs | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | auto_ht] |].
              apply ipv_eq_sym; [apply has_type_ones_cand with (tau := TyW2); [exact HGs | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | auto_ht] | auto_ht | exact Hcand2].
            + eapply ipv_sub_trans; [exact HDel_ff | auto_ht | auto_ht | auto_ht | | exact Hle2].
              eapply ipv_sub_eq_l; [apply ipv_norm_eq; [reflexivity | exact HGs | auto_ht | auto_ht | exact Hr_eq] | exact Hr_le]. }
        apply ND_AndI.
        { eapply ipv_eq_trans; [exact Hstep1 | eapply ipv_eq_trans; [exact Hr_eq | apply ipv_eq_sym; [auto_ht | auto_ht | exact Hstep2]]]. }
        { eapply ipv_sub_eq_l.
          - apply ipv_eq_sym; [auto_ht | auto_ht | apply ipv_norm_eq; [reflexivity | exact HGs | auto_ht | auto_ht | exact Hstep1]].
          - eapply ipv_sub_trans; [exact HDel_ff | auto_ht | auto_ht | auto_ht | exact Hr_le | exact Ht_le_cons]. }
      * (* Case d = TmTT *)
        set (Heq_d := FmEq TyTwo (TmVar 1) TmTT).
        assert (Hwf_eqd : wf_fm Gs Heq_d) by (apply WF_Eq; auto_ht).
        assert (HDel1 : Forall (wf_fm Gs) [Heq_d; IH]) by (constructor; [exact Hwf_eqd | exact HDel0]).
        set (phi_bit :=
          FmImp
            (FmAnd
              (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmNorm (TmVar 3)))
              (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmNorm (TmVar 4))))
            (FmAnd
              (FmEq TyN1
                (TmIter (FList TyTwo) TyN1 (TmCons TyTwo (TmVar 0) (TmVar 1)) ones_step (TmVar 3))
                (TmIter (FList TyTwo) TyN1 (TmCons TyTwo (TmVar 0) (TmVar 1)) ones_step (TmVar 4)))
              (FmSub TyN1 TyN1
                (TmNorm (TmIter (FList TyTwo) TyN1 (TmCons TyTwo (TmVar 0) (TmVar 1)) ones_step (TmVar 3)))
                (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1)))))).
        assert (Hwf_pb : wf_fm (TyTwo :: Gs) phi_bit).
        { unfold phi_bit. apply WF_Imp; [apply WF_And; apply WF_Sub; auto_ht | apply WF_And; [apply WF_Eq; auto_ht | apply WF_Sub; auto_ht]]. }
        change (fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i : nat => TmVar (S (S i)))) ones_count_inv_fm)
          with (fm_subst0 (TmVar 1) phi_bit).
        eapply ND_EqE; [exact Hwf_pb | |].
        { apply ipv_eq_sym; [auto_ht | auto_ht | apply ND_Hyp; [exact HGs | exact HDel1 | left; reflexivity]]. }
        simpl.
        assert (Hwf_ante_tt : wf_fm Gs (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmTT (TmVar 0))) (TmNorm (TmVar 2))) (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmTT (TmVar 0))) (TmNorm (TmVar 3))))).
        { apply WF_And; apply WF_Sub; auto_ht. }
        apply ND_ImpI; [exact Hwf_ante_tt |].
        set (Del_tt := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmTT (TmVar 0))) (TmNorm (TmVar 2))) (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmTT (TmVar 0))) (TmNorm (TmVar 3))); Heq_d; IH]).
        assert (HDel_tt : Forall (wf_fm Gs) Del_tt) by (constructor; [exact Hwf_ante_tt | exact HDel1]).
        assert (Ht_le_cons : muIPV_nd Gs Del_tt (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyTwo TmTT (TmVar 0))))).
        { eapply ipv_sub_eq_r.
          - apply ipv_eq_sym; [auto_ht | auto_ht | apply norm_Cons_tt_nd; [exact HGs | exact HDel_tt | auto_ht | auto_ht | reflexivity | reflexivity]].
          - apply ipv_n_le_iter_succ with (k := 5); [exact HGs | exact HDel_tt | auto_ht]. }
        assert (Hle1 : muIPV_nd Gs Del_tt (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))).
        { eapply ipv_sub_trans; [exact HDel_tt | auto_ht | auto_ht | auto_ht | exact Ht_le_cons |].
          eapply ND_AndE1. apply ND_Hyp; [exact HGs | exact HDel_tt | left; reflexivity]. }
        assert (Hle2 : muIPV_nd Gs Del_tt (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 3)))).
        { eapply ipv_sub_trans; [exact HDel_tt | auto_ht | auto_ht | auto_ht | exact Ht_le_cons |].
          eapply ND_AndE2. apply ND_Hyp; [exact HGs | exact HDel_tt | left; reflexivity]. }
        assert (HIH_res : muIPV_nd Gs Del_tt
          (FmAnd
            (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2)) (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 3)))
            (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2))) (TmNorm (TmVar 0))))).
        { eapply ND_ImpE.
          - apply ND_Hyp; [exact HGs | exact HDel_tt | right; right; left; reflexivity].
          - apply ND_AndI; [exact Hle1 | exact Hle2]. }
        assert (Hr_eq : muIPV_nd Gs Del_tt (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2)) (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 3)))).
        { eapply ND_AndE1; exact HIH_res. }
        assert (Hr_le : muIPV_nd Gs Del_tt (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2))) (TmNorm (TmVar 0)))).
        { eapply ND_AndE2; exact HIH_res. }
        assert (Hcand1 : muIPV_nd Gs Del_tt (FmEq TyN1 (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmTT (TmVar 0))) ones_step (TmVar 2)) (TmSucc (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2))))).
        { eapply ones_iter_cand_bit_nd; [right; reflexivity | exact HGs | exact HDel_tt | auto_ht | auto_ht | auto_ht | reflexivity | auto_ht | reflexivity | reflexivity | auto_ht | auto_ht | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity]. }
        assert (Hcand2 : muIPV_nd Gs Del_tt (FmEq TyN1 (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmTT (TmVar 0))) ones_step (TmVar 3)) (TmSucc (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 3))))).
        { eapply ones_iter_cand_bit_nd; [right; reflexivity | exact HGs | exact HDel_tt | auto_ht | auto_ht | auto_ht | reflexivity | auto_ht | reflexivity | reflexivity | auto_ht | auto_ht | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity]. }
        assert (Hstep1_le : muIPV_nd Gs Del_tt (FmSub TyN1 TyN1 (TmNorm (TmSucc (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2)))) (TmNorm (TmCons TyTwo TmTT (TmVar 0))))).
        { eapply ipv_sub_eq_l.
          - apply ipv_eq_sym; [auto_ht | auto_ht | apply norm_Succ_eq_nd; [exact HDel_tt | auto_ht]].
          - eapply ipv_sub_eq_r.
            + apply ipv_eq_sym; [auto_ht | auto_ht | apply norm_Cons_tt_nd; [exact HGs | exact HDel_tt | auto_ht | auto_ht | reflexivity | reflexivity]].
            + eapply ipv_sub_trans; [exact HDel_tt | auto_ht | auto_ht | auto_ht | | apply ipv_n_le_iter_succ with (k := 3); [exact HGs | exact HDel_tt | auto_ht]].
              apply ipv_iter_succ_sub_mono with (k := 2); [exact HDel_tt | auto_ht | auto_ht | exact Hr_le]. }
        assert (Hstep1 : muIPV_nd Gs Del_tt (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmCons TyTwo TmTT (TmVar 0)) ones_step (TmVar 2)) (TmSucc (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 2))))).
        { eapply ipv_eq_trans; [| exact Hcand1].
          change (TmCons TyTwo TmTT (TmVar 0)) with (TmIn (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmTT (TmVar 0)))).
          eapply ND_ImpE.
          - apply ND_Ax; [exact HDel_tt |].
            exact (Ax_I1 Intuitionistic Gs (FList TyTwo) TyN1 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmTT (TmVar 0))) ones_step (TmVar 2)
                     eq_refl eq_refl ltac:(unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht]) (has_type_ones_step Gs HGs) ltac:(auto_ht)).
          - eapply ipv_sub_eq_l.
            + apply ipv_norm_eq; [reflexivity | exact HGs | auto_ht | apply has_type_ones_cand with (tau := TyW2); [exact HGs | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | auto_ht] |].
              apply ipv_eq_sym; [apply has_type_ones_cand with (tau := TyW2); [exact HGs | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | auto_ht] | auto_ht | exact Hcand1].
            + eapply ipv_sub_trans; [exact HDel_tt | auto_ht | auto_ht | auto_ht | exact Hstep1_le |].
              eapply ND_AndE1. apply ND_Hyp; [exact HGs | exact HDel_tt | left; reflexivity]. }
        assert (Hstep2 : muIPV_nd Gs Del_tt (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmCons TyTwo TmTT (TmVar 0)) ones_step (TmVar 3)) (TmSucc (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmVar 3))))).
        { eapply ipv_eq_trans; [| exact Hcand2].
          change (TmCons TyTwo TmTT (TmVar 0)) with (TmIn (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmTT (TmVar 0)))).
          eapply ND_ImpE.
          - apply ND_Ax; [exact HDel_tt |].
            exact (Ax_I1 Intuitionistic Gs (FList TyTwo) TyN1 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmTT (TmVar 0))) ones_step (TmVar 3)
                     eq_refl eq_refl ltac:(unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht]) (has_type_ones_step Gs HGs) ltac:(auto_ht)).
          - eapply ipv_sub_eq_l.
            + apply ipv_norm_eq; [reflexivity | exact HGs | auto_ht | apply has_type_ones_cand with (tau := TyW2); [exact HGs | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | auto_ht] |].
              apply ipv_eq_sym; [apply has_type_ones_cand with (tau := TyW2); [exact HGs | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | auto_ht] | auto_ht | exact Hcand2].
            + eapply ipv_sub_trans; [exact HDel_tt | auto_ht | auto_ht | auto_ht | | eapply ND_AndE2; apply ND_Hyp; [exact HGs | exact HDel_tt | left; reflexivity]].
              eapply ipv_sub_eq_l.
              * apply ipv_norm_eq; [reflexivity | exact HGs | auto_ht | auto_ht | apply ipv_succ_eq; [exact HGs | auto_ht | auto_ht | exact Hr_eq]].
              * exact Hstep1_le. }
        apply ND_AndI.
        { eapply ipv_eq_trans; [exact Hstep1 |].
          eapply ipv_eq_trans; [apply ipv_succ_eq; [exact HGs | auto_ht | auto_ht | exact Hr_eq] |].
          apply ipv_eq_sym; [auto_ht | auto_ht | exact Hstep2]. }
        { eapply ipv_sub_eq_l.
          - apply ipv_eq_sym; [auto_ht | auto_ht | apply ipv_norm_eq; [reflexivity | exact HGs | auto_ht | auto_ht | exact Hstep1]].
          - exact Hstep1_le. }
Qed.

Lemma ones_count_two_bounds_nd : forall G Delta x b1 b2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G x TyW2 -> has_type G b1 TyW2 -> has_type G b2 TyW2 ->
  (match fm_subst0 b2 (FmForall TyW2 (FmForall TyW2 ones_count_inv_fm)) with
   | FmForall _ body1 =>
       match fm_subst0 b1 body1 with
       | FmForall _ body0 => fm_subst0 x body0
       | _ => FmBot
       end
   | _ => FmBot
   end) =
    FmImp
      (FmAnd (FmSub TyN1 TyN1 (TmNorm x) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm x) (TmNorm b2)))
      (FmAnd
        (FmEq TyN1 (TmIter (FList TyTwo) TyN1 x ones_step b1) (TmIter (FList TyTwo) TyN1 x ones_step b2))
        (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyTwo) TyN1 x ones_step b1)) (TmNorm x))) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm x) (TmNorm b1)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm x) (TmNorm b2)) ->
  muIPV_nd G Delta
    (FmAnd
      (FmEq TyN1 (TmIter (FList TyTwo) TyN1 x ones_step b1) (TmIter (FList TyTwo) TyN1 x ones_step b2))
      (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyTwo) TyN1 x ones_step b1)) (TmNorm x))).
Proof.
  intros G Delta x b1 b2 HG HDel Hx Hb1 Hb2 Hinst Hle1 Hle2.
  assert (Hcl : muIPV_nd G [] (FmForall TyW2 (FmForall TyW2 (FmForall TyW2 ones_count_inv_fm)))).
  { apply nd_weak_ctx; [exact HG | reflexivity | apply prv_to_ipv; [constructor | exact ones_count_inv_closed]]. }
  assert (H1 : muIPV_nd G [] (fm_subst0 b2 (FmForall TyW2 (FmForall TyW2 ones_count_inv_fm)))).
  { eapply ND_ForallE; [exact Hb2 | exact Hcl]. }
  destruct (fm_subst0 b2 (FmForall TyW2 (FmForall TyW2 ones_count_inv_fm))) eqn:E1; try discriminate Hinst.
  rewrite E1 in H1.
  assert (H2 : muIPV_nd G [] (fm_subst0 b1 f)).
  { eapply ND_ForallE; [exact Hb1 | exact H1]. }
  destruct (fm_subst0 b1 f) eqn:E2; try discriminate Hinst.
  rewrite E2 in H2.
  assert (H3 : muIPV_nd G [] (fm_subst0 x f0)).
  { eapply ND_ForallE; [exact Hx | exact H2]. }
  rewrite Hinst in H3.
  eapply ND_ImpE.
  - apply ipv_from_nil; [exact HDel | exact H3].
  - apply ND_AndI; [exact Hle1 | exact Hle2].
Qed.

(* ================================================================= *)
(* Required Theorems 1, 2, 3                                         *)
(* ================================================================= *)

Theorem ones_count_nil : muIPV_prv [] (FmEq TyN1 (ones_count (TmNil TyTwo)) TmZeroN1).
Proof.
  apply ipv_to_prv. unfold ones_count.
  apply ones_iter_nil_eq_nd; [reflexivity | constructor | auto_ht | auto_ht |].
  apply sub_refl_nd; [reflexivity | constructor | auto_ht].
Qed.

Theorem ones_count_cons_ff :
  muIPV_prv [TyW2] (FmEq TyN1 (ones_count (TmCons TyTwo TmFF (TmVar 0))) (ones_count (TmVar 0))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2]).
  assert (HG : wf_ctx G = true) by reflexivity.
  assert (Hinv : muIPV_nd G []
    (FmAnd
      (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmCons TyTwo TmFF (TmVar 0))) (ones_count (TmVar 0)))
      (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmCons TyTwo TmFF (TmVar 0)))) (TmNorm (TmVar 0))))).
  { unfold ones_count.
    eapply ones_count_two_bounds_nd; [exact HG | constructor | auto_ht | auto_ht | auto_ht | reflexivity | |].
    - eapply ipv_sub_eq_r.
      + apply ipv_eq_sym; [auto_ht | auto_ht | apply norm_Cons_ff_nd; [exact HG | constructor | auto_ht | auto_ht | reflexivity | reflexivity]].
      + apply ipv_n_le_iter_succ with (k := 5); [exact HG | constructor | auto_ht].
    - apply sub_refl_nd; [reflexivity | constructor | auto_ht]. }
  assert (Hinv_eq : muIPV_nd G [] (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmCons TyTwo TmFF (TmVar 0))) (ones_count (TmVar 0)))).
  { eapply ND_AndE1; exact Hinv. }
  assert (Hinv_le : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmCons TyTwo TmFF (TmVar 0)))) (TmNorm (TmVar 0)))).
  { eapply ND_AndE2; exact Hinv. }
  assert (Hcand : muIPV_nd G [] (FmEq TyN1 (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmFF (TmVar 0))) ones_step (TmCons TyTwo TmFF (TmVar 0))) (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmCons TyTwo TmFF (TmVar 0))))).
  { eapply ones_iter_cand_bit_nd; [left; reflexivity | exact HG | constructor | auto_ht | auto_ht | auto_ht | reflexivity | auto_ht | reflexivity | reflexivity | auto_ht | auto_ht | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity]. }
  assert (Hstep : muIPV_nd G [] (FmEq TyN1 (ones_count (TmCons TyTwo TmFF (TmVar 0))) (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmCons TyTwo TmFF (TmVar 0))))).
  { unfold ones_count. eapply ipv_eq_trans; [| exact Hcand].
    change (TmCons TyTwo TmFF (TmVar 0)) with (TmIn (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmFF (TmVar 0)))) at 1.
    eapply ND_ImpE.
    - apply ND_Ax; [constructor |].
      exact (Ax_I1 Intuitionistic G (FList TyTwo) TyN1 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmFF (TmVar 0))) ones_step (TmCons TyTwo TmFF (TmVar 0))
               eq_refl eq_refl ltac:(unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht]) (has_type_ones_step G HG) ltac:(auto_ht)).
    - eapply ipv_sub_eq_l.
      + apply ipv_norm_eq; [reflexivity | exact HG | auto_ht | apply has_type_ones_cand with (tau := TyW2); [exact HG | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | auto_ht] |].
        apply ipv_eq_sym; [apply has_type_ones_cand with (tau := TyW2); [exact HG | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | auto_ht] | auto_ht | exact Hcand].
      + eapply ipv_sub_trans; [constructor | auto_ht | auto_ht | auto_ht | exact Hinv_le |].
        eapply ipv_sub_eq_r.
        * apply ipv_eq_sym; [auto_ht | auto_ht | apply norm_Cons_ff_nd; [exact HG | constructor | auto_ht | auto_ht | reflexivity | reflexivity]].
        * apply ipv_n_le_iter_succ with (k := 5); [exact HG | constructor | auto_ht]. }
  eapply ipv_eq_trans; [exact Hstep | exact Hinv_eq].
Qed.

Theorem ones_count_cons_tt :
  muIPV_prv [TyW2] (FmEq TyN1 (ones_count (TmCons TyTwo TmTT (TmVar 0))) (TmSucc (ones_count (TmVar 0)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2]).
  assert (HG : wf_ctx G = true) by reflexivity.
  assert (Hinv : muIPV_nd G []
    (FmAnd
      (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmCons TyTwo TmTT (TmVar 0))) (ones_count (TmVar 0)))
      (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmCons TyTwo TmTT (TmVar 0)))) (TmNorm (TmVar 0))))).
  { unfold ones_count.
    eapply ones_count_two_bounds_nd; [exact HG | constructor | auto_ht | auto_ht | auto_ht | reflexivity | |].
    - eapply ipv_sub_eq_r.
      + apply ipv_eq_sym; [auto_ht | auto_ht | apply norm_Cons_tt_nd; [exact HG | constructor | auto_ht | auto_ht | reflexivity | reflexivity]].
      + apply ipv_n_le_iter_succ with (k := 5); [exact HG | constructor | auto_ht].
    - apply sub_refl_nd; [reflexivity | constructor | auto_ht]. }
  assert (Hinv_eq : muIPV_nd G [] (FmEq TyN1 (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmCons TyTwo TmTT (TmVar 0))) (ones_count (TmVar 0)))).
  { eapply ND_AndE1; exact Hinv. }
  assert (Hinv_le : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmCons TyTwo TmTT (TmVar 0)))) (TmNorm (TmVar 0)))).
  { eapply ND_AndE2; exact Hinv. }
  assert (Hcand : muIPV_nd G [] (FmEq TyN1 (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmTT (TmVar 0))) ones_step (TmCons TyTwo TmTT (TmVar 0))) (TmSucc (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmCons TyTwo TmTT (TmVar 0)))))).
  { eapply ones_iter_cand_bit_nd; [right; reflexivity | exact HG | constructor | auto_ht | auto_ht | auto_ht | reflexivity | auto_ht | reflexivity | reflexivity | auto_ht | auto_ht | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity]. }
  assert (Hstep : muIPV_nd G [] (FmEq TyN1 (ones_count (TmCons TyTwo TmTT (TmVar 0))) (TmSucc (TmIter (FList TyTwo) TyN1 (TmVar 0) ones_step (TmCons TyTwo TmTT (TmVar 0)))))).
  { unfold ones_count. eapply ipv_eq_trans; [| exact Hcand].
    change (TmCons TyTwo TmTT (TmVar 0)) with (TmIn (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmTT (TmVar 0)))) at 1.
    eapply ND_ImpE.
    - apply ND_Ax; [constructor |].
      exact (Ax_I1 Intuitionistic G (FList TyTwo) TyN1 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair TmTT (TmVar 0))) ones_step (TmCons TyTwo TmTT (TmVar 0))
               eq_refl eq_refl ltac:(unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht]) (has_type_ones_step G HG) ltac:(auto_ht)).
    - eapply ipv_sub_eq_l.
      + apply ipv_norm_eq; [reflexivity | exact HG | auto_ht | apply has_type_ones_cand with (tau := TyW2); [exact HG | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | auto_ht] |].
        apply ipv_eq_sym; [apply has_type_ones_cand with (tau := TyW2); [exact HG | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | auto_ht] | auto_ht | exact Hcand].
      + eapply ipv_sub_eq_l.
        * apply ipv_eq_sym; [auto_ht | auto_ht | apply norm_Succ_eq_nd; [constructor | auto_ht]].
        * eapply ipv_sub_eq_r.
          { apply ipv_eq_sym; [auto_ht | auto_ht | apply norm_Cons_tt_nd; [exact HG | constructor | auto_ht | auto_ht | reflexivity | reflexivity]]. }
          eapply ipv_sub_trans; [constructor | auto_ht | auto_ht | auto_ht | | apply ipv_n_le_iter_succ with (k := 3); [exact HG | constructor | auto_ht]].
          apply ipv_iter_succ_sub_mono with (k := 2); [constructor | auto_ht | auto_ht | exact Hinv_le]. }
  eapply ipv_eq_trans; [exact Hstep |].
  apply ipv_succ_eq; [exact HG | auto_ht | apply has_type_ones_count; [exact HG | auto_ht] | exact Hinv_eq].
Qed.

(* ================================================================= *)
(* Theorem 4: word_with_ones_exists                                  *)
(* ================================================================= *)

Lemma ones_count_nil_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (ones_count (TmNil TyTwo)) TmZeroN1).
Proof.
  intros G Delta HG HDel.
  apply ipv_from_nil; [exact HDel |].
  apply nd_weak_ctx; [exact HG | reflexivity | apply prv_to_ipv; [constructor | exact ones_count_nil]].
Qed.

Lemma ones_count_cons_tt_nd : forall G Delta w,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  fm_subst0 w (FmEq TyN1 (ones_count (TmCons TyTwo TmTT (TmVar 0))) (TmSucc (ones_count (TmVar 0)))) =
    FmEq TyN1 (ones_count (TmCons TyTwo TmTT w)) (TmSucc (ones_count w)) ->
  muIPV_nd G Delta (FmEq TyN1 (ones_count (TmCons TyTwo TmTT w)) (TmSucc (ones_count w))).
Proof.
  intros G Delta w HG HDel Hw Hinst.
  apply ipv_from_nil; [exact HDel |].
  assert (Hcl : muIPV_nd G [] (FmForall TyW2 (FmEq TyN1 (ones_count (TmCons TyTwo TmTT (TmVar 0))) (TmSucc (ones_count (TmVar 0)))))).
  { apply nd_weak_ctx; [exact HG | reflexivity |].
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    apply prv_to_ipv; [constructor | exact ones_count_cons_tt]. }
  rewrite <- Hinst.
  eapply ND_ForallE; [exact Hw | exact Hcl].
Qed.

Definition ones_word_step : tm :=
  TmCase (TmVar 0)
    (TmNil TyTwo)
    (TmCons TyTwo TmTT (TmVar 0)).

Definition ones_word_aux (k b : tm) : tm :=
  TmIter FN1 TyW2 k ones_word_step b.

Definition TyBound : ty := TyProd (TyProd TyN1 TyN1) TyN1.

Lemma has_type_ones_word_step : forall G,
  wf_ctx G = true ->
  has_type (ty_subst0 TyW2 FN1 :: G) ones_word_step TyW2.
Proof.
  intros G HG. unfold ones_word_step.
  assert (HG0 : wf_ctx (ty_subst0 TyW2 FN1 :: G) = true) by (simpl; exact HG).
  eapply T_Case.
  - apply T_Var; [exact HG0 | reflexivity].
  - apply has_type_Nil_W2; simpl; exact HG.
  - apply has_type_Cons_W2; [apply has_type_TT; simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Lemma has_type_ones_word_aux : forall G k b,
  wf_ctx G = true -> has_type G k TyN1 -> has_type G b TyBound ->
  has_type G (ones_word_aux k b) TyW2.
Proof.
  intros G k b HG Hk Hb. unfold ones_word_aux.
  eapply T_Iter; [reflexivity | exact Hk | apply has_type_ones_word_step; exact HG | exact Hb].
Qed.

Lemma has_type_ones_word_cand : forall G v b,
  wf_ctx G = true ->
  has_type G v (unfold_mu FN1) ->
  has_type (TyN1 :: G) (tm_shift b) TyBound ->
  has_type G (iter_step_cand FN1 TyW2 v ones_word_step b) TyW2.
Proof.
  intros G v b HG Hv Hsb.
  unfold iter_step_cand.
  assert (Hbr : tm_ren (up_ren S) ones_word_step = ones_word_step) by reflexivity.
  rewrite Hbr.
  set (br := TmIter FN1 TyW2 (TmVar 0) ones_word_step (tm_shift b)).
  assert (Hmap : has_type G (TmMap FN1 v [br]) (ty_subst0 TyW2 FN1)).
  { change (ty_subst0 TyW2 FN1) with (ty_inst [TyW2] FN1).
    eapply T_Map; [exact HG | reflexivity | reflexivity | reflexivity | reflexivity | exact Hv |].
    apply TB_Cons; [| apply TB_Nil].
    unfold br. eapply T_Iter; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_ones_word_step; simpl; exact HG | exact Hsb]. }
  simpl in Hmap. unfold ones_word_step. simpl.
  eapply T_Case; [exact Hmap | apply has_type_Nil_W2; simpl; exact HG |].
  apply has_type_Cons_W2; [apply has_type_TT; simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Definition len_formula (k : tm) : tm :=
  TmAdd (TmMul k (n1_const 5)) (n1_const 3).

Lemma len_formula_zero_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (len_formula TmZeroN1) (n1_const 3)).
Proof.
  intros G Delta HG HDel. unfold len_formula.
  eapply ipv_eq_trans.
  - apply ipv_add_l_eq; [exact HG | apply T_Mul; [apply has_type_ZeroN1; exact HG | apply has_type_n1_const; exact HG] | apply has_type_ZeroN1; exact HG | apply has_type_n1_const; simpl; exact HG | reflexivity | reflexivity |].
    apply ND_Ax; [exact HDel | apply Ax_N1_MulZero; apply has_type_n1_const; exact HG].
  - apply ND_Ax; [exact HDel | apply Ax_N1_AddZero; apply has_type_n1_const; exact HG].
Qed.

Lemma len_formula_succ_nd : forall G Delta k,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G k TyN1 ->
  has_type (TyN1 :: G) (tm_shift (TmMul k (n1_const 5))) TyN1 ->
  tm_subst0 (TmMul (TmSucc k) (n1_const 5)) (tm_shift (n1_const 3)) = n1_const 3 ->
  tm_subst0 (TmAdd (n1_const 5) (TmMul k (n1_const 5))) (tm_shift (n1_const 3)) = n1_const 3 ->
  tm_subst0 (iter_succ 5 (TmMul k (n1_const 5))) (tm_shift (n1_const 3)) = n1_const 3 ->
  muIPV_nd G Delta (FmEq TyN1 (len_formula (TmSucc k)) (iter_succ 5 (len_formula k))).
Proof.
  intros G Delta k HG HDel Hk Hsh_mul H1 H2 H3.
  unfold len_formula.
  eapply ipv_eq_trans.
  - apply ipv_add_l_eq; [exact HG | apply T_Mul; [apply has_type_Succ; exact Hk | apply has_type_n1_const; exact HG] | apply T_Add; [apply has_type_n1_const; exact HG | apply T_Mul; [exact Hk | apply has_type_n1_const; exact HG]] | apply has_type_n1_const; simpl; exact HG | exact H1 | exact H2 |].
    apply ND_Ax; [exact HDel | apply Ax_N1_MulSucc; [exact Hk | apply has_type_n1_const; exact HG]].
  - eapply ipv_eq_trans.
    + apply ipv_add_l_eq; [exact HG | apply T_Add; [apply has_type_n1_const; exact HG | apply T_Mul; [exact Hk | apply has_type_n1_const; exact HG]] | apply has_type_iter_succ; apply T_Mul; [exact Hk | apply has_type_n1_const; exact HG] | apply has_type_n1_const; simpl; exact HG | exact H2 | exact H3 |].
      apply add_const_nd with (k := 5); [exact HG | exact HDel | apply T_Mul; [exact Hk | apply has_type_n1_const; exact HG]].
    + apply add_iter_succ_l_nd with (k := 5); [exact HG | exact HDel | apply T_Mul; [exact Hk | apply has_type_n1_const; exact HG] | apply has_type_n1_const; exact HG].
Qed.

Lemma norm_Nil_W2_const3_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmNil TyTwo)) (n1_const 3)).
Proof.
  intros G Delta HG HDel.
  eapply ipv_eq_trans.
  - apply ipv_eq_sym; [apply T_Norm; apply has_type_ZeroN1; exact HG | apply T_Norm; apply has_type_Nil_W2; exact HG |].
    apply norm_ZeroN1_eq_Nil_nd; [reflexivity | exact HG | exact HDel].
  - apply norm_ZeroN1_nd; assumption.
Qed.

Lemma ones_word_cand_zero_nd : forall G Delta b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G b TyBound ->
  has_type (TyN1 :: G) (tm_shift b) TyBound ->
  muIPV_nd G Delta (FmEq TyW2 (iter_step_cand FN1 TyW2 (TmInl TyOne TyN1 TmUnit) ones_word_step b) (TmNil TyTwo)).
Proof.
  intros G Delta b HG HDel Hb Hsb.
  set (v := TmInl TyOne TyN1 TmUnit).
  set (br := TmIter FN1 TyW2 (TmVar 0) ones_word_step (tm_shift b)).
  assert (Htb : has_type_branches G [TyN1] [TyW2] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br. eapply T_Iter; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_ones_word_step; simpl; exact HG | exact Hsb]. }
  assert (Hmap : muIPV_nd G Delta (FmEq (TySum TyOne TyW2) (TmMap FN1 v [br]) (TmInl TyOne TyW2 TmUnit))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact HDel |].
      exact (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1] [TyW2] [br] TmUnit HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Unit G HG)).
    - change (TmInl TyOne TyW2 (TmMap TyOne TmUnit [br])) with (tm_subst0 (TmMap TyOne TmUnit [br]) (TmInl TyOne TyW2 (TmVar 0))).
      change (TmInl TyOne TyW2 TmUnit) with (tm_subst0 TmUnit (TmInl TyOne TyW2 (TmVar 0))).
      eapply ipv_eq_cong; [apply T_Inl; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]] |].
      apply ND_Ax; [exact HDel | exact (Ax_D5_One Intuitionistic G [TyN1] [TyW2] [br] HG eq_refl eq_refl eq_refl Htb)]. }
  unfold iter_step_cand.
  assert (Hbr : tm_ren (up_ren S) ones_word_step = ones_word_step) by reflexivity.
  rewrite Hbr. fold br.
  eapply ipv_eq_trans.
  - eapply ipv_eq_cong; [apply has_type_ones_word_step; exact HG | exact Hmap].
  - simpl. apply ND_Ax; [exact HDel |].
    eapply (Ax_D3_BetaL Intuitionistic G TyOne TyW2 TyW2 TmUnit (TmNil TyTwo) (TmCons TyTwo TmTT (TmVar 0))
              eq_refl (T_Unit G HG)).
    + apply has_type_Nil_W2; simpl; exact HG.
    + apply has_type_Cons_W2; [apply has_type_TT; simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Lemma ones_word_cand_succ_nd : forall G Delta k b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G k TyN1 -> has_type G b TyBound ->
  has_type (TyN1 :: G) (tm_shift b) TyBound ->
  tm_subst0 k (tm_shift b) = b ->
  tm_subst0 (ones_word_aux k b) (TmCons TyTwo TmTT (TmVar 0)) = TmCons TyTwo TmTT (ones_word_aux k b) ->
  muIPV_nd G Delta (FmEq TyW2 (iter_step_cand FN1 TyW2 (TmInr TyOne TyN1 k) ones_word_step b) (TmCons TyTwo TmTT (ones_word_aux k b))).
Proof.
  intros G Delta k b HG HDel Hk Hb Hsb Hsh_b Hcons.
  set (v := TmInr TyOne TyN1 k).
  set (br := TmIter FN1 TyW2 (TmVar 0) ones_word_step (tm_shift b)).
  assert (Htb : has_type_branches G [TyN1] [TyW2] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br. eapply T_Iter; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_ones_word_step; simpl; exact HG | exact Hsb]. }
  assert (Hmap : muIPV_nd G Delta (FmEq (TySum TyOne TyW2) (TmMap FN1 v [br]) (TmInr TyOne TyW2 (ones_word_aux k b)))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact HDel |].
      exact (Ax_D5_SumR Intuitionistic G TyOne (TyVar 0) [TyN1] [TyW2] [br] k HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb Hk).
    - change (TmInr TyOne TyW2 (TmMap (TyVar 0) k [br])) with (tm_subst0 (TmMap (TyVar 0) k [br]) (TmInr TyOne TyW2 (TmVar 0))).
      change (TmInr TyOne TyW2 (ones_word_aux k b)) with (tm_subst0 (ones_word_aux k b) (TmInr TyOne TyW2 (TmVar 0))).
      eapply ipv_eq_cong; [apply T_Inr; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]] |].
      assert (Hvar : tm_subst0 k br = ones_word_aux k b).
      { unfold br, ones_word_aux.
        change (tm_subst0 k (TmIter FN1 TyW2 (TmVar 0) ones_word_step (tm_shift b)))
          with (TmIter FN1 TyW2 k (tm_subst (up (scons k TmVar)) ones_word_step) (tm_subst0 k (tm_shift b))).
        assert (Hstep_sub : tm_subst (up (scons k TmVar)) ones_word_step = ones_word_step) by reflexivity.
        rewrite Hstep_sub, Hsh_b. reflexivity. }
      rewrite <- Hvar.
      apply ND_Ax; [exact HDel |].
      exact (Ax_D5_Var Intuitionistic G [TyN1] [TyW2] [br] 0 TyN1 TyW2 br k HG eq_refl eq_refl eq_refl Htb eq_refl eq_refl eq_refl Hk). }
  unfold iter_step_cand.
  assert (Hbr : tm_ren (up_ren S) ones_word_step = ones_word_step) by reflexivity.
  rewrite Hbr. fold br.
  eapply ipv_eq_trans.
  - eapply ipv_eq_cong; [apply has_type_ones_word_step; exact HG | exact Hmap].
  - assert (Hsub_step : tm_subst0 (TmInr TyOne TyW2 (ones_word_aux k b)) ones_word_step =
      TmCase (TmInr TyOne TyW2 (ones_word_aux k b)) (TmNil TyTwo) (TmCons TyTwo TmTT (TmVar 0))).
    { unfold ones_word_step.
      change (tm_subst0 (TmInr TyOne TyW2 (ones_word_aux k b)) (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo TmTT (TmVar 0))))
        with (TmCase (TmInr TyOne TyW2 (ones_word_aux k b))
               (tm_subst (up (scons (TmInr TyOne TyW2 (ones_word_aux k b)) TmVar)) (TmNil TyTwo))
               (tm_subst (up (scons (TmInr TyOne TyW2 (ones_word_aux k b)) TmVar)) (TmCons TyTwo TmTT (TmVar 0)))).
      assert (Hn : tm_subst (up (scons (TmInr TyOne TyW2 (ones_word_aux k b)) TmVar)) (TmNil TyTwo) = TmNil TyTwo) by reflexivity.
      assert (Hc : tm_subst (up (scons (TmInr TyOne TyW2 (ones_word_aux k b)) TmVar)) (TmCons TyTwo TmTT (TmVar 0)) = TmCons TyTwo TmTT (TmVar 0)) by reflexivity.
      rewrite Hn, Hc. reflexivity. }
    rewrite Hsub_step, <- Hcons.
    apply ND_Ax; [exact HDel |].
    eapply (Ax_D3_BetaR Intuitionistic G TyOne TyW2 TyW2 (ones_word_aux k b) (TmNil TyTwo) (TmCons TyTwo TmTT (TmVar 0))
              eq_refl (has_type_ones_word_aux G k b HG Hk Hb)).
    + apply has_type_Nil_W2; simpl; exact HG.
    + apply has_type_Cons_W2; [apply has_type_TT; simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Definition ones_word_inv_fm : fm :=
  FmImp
    (FmSub TyN1 TyN1 (len_formula (TmVar 0)) (TmNorm (TmVar 1)))
    (FmAnd
      (FmEq TyN1 (ones_count (ones_word_aux (TmVar 0) (TmVar 1))) (TmVar 0))
      (FmEq TyN1 (TmNorm (ones_word_aux (TmVar 0) (TmVar 1))) (len_formula (TmVar 0)))).

Lemma ones_word_inv_closed :
  muIPV_prv [] (FmForall TyBound (FmForall TyN1 ones_word_inv_fm)).
Proof.
  apply ipv_to_prv.
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  set (G := [TyBound]).
  assert (HG : wf_ctx G = true) by reflexivity.
  assert (Hwf_inv : wf_fm (TyN1 :: G) ones_word_inv_fm).
  { unfold ones_word_inv_fm, len_formula.
    apply WF_Imp; [apply WF_Sub; [apply T_Add; [apply T_Mul; [apply T_Var; [reflexivity | reflexivity] | apply has_type_n1_const; reflexivity] | apply has_type_n1_const; reflexivity] | apply T_Norm; apply T_Var; [reflexivity | reflexivity]] |].
    apply WF_And; [apply WF_Eq; [apply has_type_ones_count; [reflexivity |] | apply T_Var; [reflexivity | reflexivity]] |].
    - apply has_type_ones_word_aux; [reflexivity | apply T_Var; [reflexivity | reflexivity] | apply T_Var; [reflexivity | reflexivity]].
    - apply WF_Eq; [apply T_Norm; apply has_type_ones_word_aux; [reflexivity | apply T_Var; [reflexivity | reflexivity] | apply T_Var; [reflexivity | reflexivity]] |].
      apply T_Add; [apply T_Mul; [apply T_Var; [reflexivity | reflexivity] | apply has_type_n1_const; reflexivity] | apply has_type_n1_const; reflexivity]. }
  assert (Hd0_inv : is_Delta0 ones_word_inv_fm) by (unfold ones_word_inv_fm; repeat constructor).
  apply prv_to_ipv; [constructor |].
  apply n1_ind_apply; [exact Hwf_inv | exact Hd0_inv | |].
  - (* Base case: k = TmZeroN1 *)
    simpl.
    assert (Hwf_ante : wf_fm G (FmSub TyN1 TyN1 (len_formula TmZeroN1) (TmNorm (TmVar 0)))).
    { unfold len_formula. apply WF_Sub; [apply T_Add; [apply T_Mul; [apply has_type_ZeroN1; exact HG | apply has_type_n1_const; exact HG] | apply has_type_n1_const; exact HG] | apply T_Norm; apply T_Var; [exact HG | reflexivity]]. }
    apply ND_ImpI; [exact Hwf_ante |].
    set (Del := [FmSub TyN1 TyN1 (len_formula TmZeroN1) (TmNorm (TmVar 0))]).
    assert (HDel : Forall (wf_fm G) Del) by (constructor; [exact Hwf_ante | constructor]).
    assert (Hcand : muIPV_nd G Del (FmEq TyW2 (iter_step_cand FN1 TyW2 (TmInl TyOne TyN1 TmUnit) ones_word_step (TmVar 0)) (TmNil TyTwo))).
    { apply ones_word_cand_zero_nd; [exact HG | exact HDel | apply T_Var; [exact HG | reflexivity] | apply T_Var; [reflexivity | reflexivity]]. }
    assert (Hcand_ty : has_type G (iter_step_cand FN1 TyW2 (TmInl TyOne TyN1 TmUnit) ones_word_step (TmVar 0)) TyW2).
    { apply has_type_ones_word_cand; [exact HG | unfold unfold_mu; simpl; apply T_Inl; [reflexivity | apply T_Unit; exact HG] | apply T_Var; [reflexivity | reflexivity]]. }
    assert (Hguard : muIPV_nd G Del (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyW2 (TmInl TyOne TyN1 TmUnit) ones_word_step (TmVar 0))) (TmNorm (TmVar 0)))).
    { eapply ipv_sub_eq_l.
      - apply ipv_norm_eq; [reflexivity | exact HG | apply has_type_Nil_W2; exact HG | exact Hcand_ty |].
        apply ipv_eq_sym; [exact Hcand_ty | apply has_type_Nil_W2; exact HG | exact Hcand].
      - eapply ipv_sub_eq_l.
        + apply ipv_eq_sym; [apply T_Norm; apply has_type_Nil_W2; exact HG | apply has_type_n1_const; exact HG | apply norm_Nil_W2_const3_nd; [exact HG | exact HDel]].
        + eapply ipv_sub_eq_l.
          * apply ipv_eq_sym; [unfold len_formula; apply T_Add; [apply T_Mul; [apply has_type_ZeroN1; exact HG | apply has_type_n1_const; exact HG] | apply has_type_n1_const; exact HG] | apply has_type_n1_const; exact HG | apply len_formula_zero_nd; [exact HG | exact HDel]].
          * apply ND_Hyp; [exact HG | exact HDel | left; reflexivity]. }
    assert (Hw0 : muIPV_nd G Del (FmEq TyW2 (ones_word_aux TmZeroN1 (TmVar 0)) (TmNil TyTwo))).
    { eapply ipv_eq_trans; [| exact Hcand].
      unfold ones_word_aux, TmZeroN1.
      eapply ND_ImpE; [| exact Hguard].
      apply ND_Ax; [exact HDel |].
      exact (Ax_I1 Intuitionistic G FN1 TyW2 (TmInl TyOne TyN1 TmUnit) ones_word_step (TmVar 0)
               eq_refl eq_refl ltac:(unfold unfold_mu; simpl; apply T_Inl; [reflexivity | apply T_Unit; exact HG]) (has_type_ones_word_step G HG) ltac:(apply T_Var; [exact HG | reflexivity])). }
    apply ND_AndI.
    + eapply ipv_eq_trans; [| apply ones_count_nil_nd; [exact HG | exact HDel]].
      change (ones_count (ones_word_aux TmZeroN1 (TmVar 0))) with (tm_subst0 (ones_word_aux TmZeroN1 (TmVar 0)) (ones_count (TmVar 0))).
      change (ones_count (TmNil TyTwo)) with (tm_subst0 (TmNil TyTwo) (ones_count (TmVar 0))).
      eapply ipv_eq_cong; [apply has_type_ones_count; [reflexivity | apply T_Var; [reflexivity | reflexivity]] | exact Hw0].
    + eapply ipv_eq_trans.
      * apply ipv_norm_eq; [reflexivity | exact HG | apply has_type_ones_word_aux; [exact HG | apply has_type_ZeroN1; exact HG | apply T_Var; [exact HG | reflexivity]] | apply has_type_Nil_W2; exact HG | exact Hw0].
      * eapply ipv_eq_trans.
        { apply norm_Nil_W2_const3_nd; [exact HG | exact HDel]. }
        { apply ipv_eq_sym; [unfold len_formula; apply T_Add; [apply T_Mul; [apply has_type_ZeroN1; exact HG | apply has_type_n1_const; exact HG] | apply has_type_n1_const; exact HG] | apply has_type_n1_const; exact HG | apply len_formula_zero_nd; [exact HG | exact HDel]]. }
  - (* Step case: k -> TmSucc k *)
    set (Gs := [TyN1; TyBound]).
    assert (HGs : wf_ctx Gs = true) by reflexivity.
    assert (Hwf_ih : wf_fm Gs ones_word_inv_fm) by (simpl in Hwf_inv; exact Hwf_inv).
    assert (Hwf_ante_s : wf_fm Gs (FmSub TyN1 TyN1 (len_formula (TmSucc (TmVar 0))) (TmNorm (TmVar 1)))).
    { unfold len_formula. apply WF_Sub; [apply T_Add; [apply T_Mul; [apply has_type_Succ; auto_ht | apply has_type_n1_const; exact HGs] | apply has_type_n1_const; exact HGs] | apply T_Norm; apply T_Var; [exact HGs | reflexivity]]. }
    simpl.
    apply ND_ImpI; [exact Hwf_ante_s |].
    set (Del_s := [FmSub TyN1 TyN1 (len_formula (TmSucc (TmVar 0))) (TmNorm (TmVar 1)); ones_word_inv_fm]).
    assert (HDel_s : Forall (wf_fm Gs) Del_s) by (constructor; [exact Hwf_ante_s | constructor; [exact Hwf_ih | constructor]]).
    assert (Hlen_succ : muIPV_nd Gs Del_s (FmEq TyN1 (len_formula (TmSucc (TmVar 0))) (iter_succ 5 (len_formula (TmVar 0))))).
    { apply len_formula_succ_nd; [exact HGs | exact HDel_s | auto_ht | apply T_Mul; [auto_ht | apply has_type_n1_const; reflexivity] | reflexivity | reflexivity | reflexivity]. }
    assert (Hlen_k_le : muIPV_nd Gs Del_s (FmSub TyN1 TyN1 (len_formula (TmVar 0)) (TmNorm (TmVar 1)))).
    { eapply ipv_sub_trans; [exact HDel_s | | | apply T_Norm; apply T_Var; [exact HGs | reflexivity] | | apply ND_Hyp; [exact HGs | exact HDel_s | left; reflexivity]].
      - unfold len_formula; apply T_Add; [apply T_Mul; [auto_ht | apply has_type_n1_const; exact HGs] | apply has_type_n1_const; exact HGs].
      - unfold len_formula; apply T_Add; [apply T_Mul; [apply has_type_Succ; auto_ht | apply has_type_n1_const; exact HGs] | apply has_type_n1_const; exact HGs].
      - eapply ipv_sub_eq_r.
        + apply ipv_eq_sym; [unfold len_formula; apply T_Add; [apply T_Mul; [apply has_type_Succ; auto_ht | apply has_type_n1_const; exact HGs] | apply has_type_n1_const; exact HGs] | apply has_type_iter_succ; unfold len_formula; apply T_Add; [apply T_Mul; [auto_ht | apply has_type_n1_const; exact HGs] | apply has_type_n1_const; exact HGs] | exact Hlen_succ].
        + apply ipv_n_le_iter_succ with (k := 5); [exact HGs | exact HDel_s | unfold len_formula; apply T_Add; [apply T_Mul; [auto_ht | apply has_type_n1_const; exact HGs] | apply has_type_n1_const; exact HGs]]. }
    assert (HIH_res : muIPV_nd Gs Del_s
      (FmAnd
        (FmEq TyN1 (ones_count (ones_word_aux (TmVar 0) (TmVar 1))) (TmVar 0))
        (FmEq TyN1 (TmNorm (ones_word_aux (TmVar 0) (TmVar 1))) (len_formula (TmVar 0))))).
    { eapply ND_ImpE; [apply ND_Hyp; [exact HGs | exact HDel_s | right; left; reflexivity] | exact Hlen_k_le]. }
    assert (HIH_cnt : muIPV_nd Gs Del_s (FmEq TyN1 (ones_count (ones_word_aux (TmVar 0) (TmVar 1))) (TmVar 0))).
    { eapply ND_AndE1; exact HIH_res. }
    assert (HIH_norm : muIPV_nd Gs Del_s (FmEq TyN1 (TmNorm (ones_word_aux (TmVar 0) (TmVar 1))) (len_formula (TmVar 0)))).
    { eapply ND_AndE2; exact HIH_res. }
    assert (Hwk_ty : has_type Gs (ones_word_aux (TmVar 0) (TmVar 1)) TyW2).
    { apply has_type_ones_word_aux; [exact HGs | auto_ht | apply T_Var; [exact HGs | reflexivity]]. }
    assert (Hcand : muIPV_nd Gs Del_s (FmEq TyW2 (iter_step_cand FN1 TyW2 (TmInr TyOne TyN1 (TmVar 0)) ones_word_step (TmVar 1)) (TmCons TyTwo TmTT (ones_word_aux (TmVar 0) (TmVar 1))))).
    { apply ones_word_cand_succ_nd; [exact HGs | exact HDel_s | auto_ht | apply T_Var; [exact HGs | reflexivity] | apply T_Var; [reflexivity | reflexivity] | reflexivity | reflexivity]. }
    assert (Hcand_ty : has_type Gs (iter_step_cand FN1 TyW2 (TmInr TyOne TyN1 (TmVar 0)) ones_word_step (TmVar 1)) TyW2).
    { apply has_type_ones_word_cand; [exact HGs | unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht] | apply T_Var; [reflexivity | reflexivity]]. }
    assert (Hcons_norm : muIPV_nd Gs Del_s (FmEq TyN1 (TmNorm (TmCons TyTwo TmTT (ones_word_aux (TmVar 0) (TmVar 1)))) (len_formula (TmSucc (TmVar 0))))).
    { eapply ipv_eq_trans.
      - apply norm_Cons_tt_nd; [exact HGs | exact HDel_s | exact Hwk_ty | | reflexivity | reflexivity].
        apply T_Norm. apply has_type_ones_word_aux; [reflexivity | apply T_Var; [reflexivity | reflexivity] | apply T_Var; [reflexivity | reflexivity]].
      - eapply ipv_eq_trans.
        + apply ipv_iter_succ_eq with (k := 5); [exact HGs | apply T_Norm; exact Hwk_ty | unfold len_formula; apply T_Add; [apply T_Mul; [auto_ht | apply has_type_n1_const; exact HGs] | apply has_type_n1_const; exact HGs] | exact HIH_norm].
        + apply ipv_eq_sym; [unfold len_formula; apply T_Add; [apply T_Mul; [apply has_type_Succ; auto_ht | apply has_type_n1_const; exact HGs] | apply has_type_n1_const; exact HGs] | apply has_type_iter_succ; unfold len_formula; apply T_Add; [apply T_Mul; [auto_ht | apply has_type_n1_const; exact HGs] | apply has_type_n1_const; exact HGs] | exact Hlen_succ]. }
    assert (Hguard : muIPV_nd Gs Del_s (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyW2 (TmInr TyOne TyN1 (TmVar 0)) ones_word_step (TmVar 1))) (TmNorm (TmVar 1)))).
    { eapply ipv_sub_eq_l.
      - apply ipv_norm_eq; [reflexivity | exact HGs | apply has_type_Cons_W2; [apply has_type_TT; exact HGs | exact Hwk_ty] | exact Hcand_ty |].
        apply ipv_eq_sym; [exact Hcand_ty | apply has_type_Cons_W2; [apply has_type_TT; exact HGs | exact Hwk_ty] | exact Hcand].
      - eapply ipv_sub_eq_l.
        + apply ipv_eq_sym; [unfold len_formula; apply T_Add; [apply T_Mul; [apply has_type_Succ; auto_ht | apply has_type_n1_const; exact HGs] | apply has_type_n1_const; exact HGs] | apply T_Norm; apply has_type_Cons_W2; [apply has_type_TT; exact HGs | exact Hwk_ty] | exact Hcons_norm].
        + apply ND_Hyp; [exact HGs | exact HDel_s | left; reflexivity]. }
    assert (Hws : muIPV_nd Gs Del_s (FmEq TyW2 (ones_word_aux (TmSucc (TmVar 0)) (TmVar 1)) (TmCons TyTwo TmTT (ones_word_aux (TmVar 0) (TmVar 1))))).
    { eapply ipv_eq_trans; [| exact Hcand].
      unfold ones_word_aux at 1, TmSucc at 1.
      eapply ND_ImpE; [| exact Hguard].
      apply ND_Ax; [exact HDel_s |].
      exact (Ax_I1 Intuitionistic Gs FN1 TyW2 (TmInr TyOne TyN1 (TmVar 0)) ones_word_step (TmVar 1)
               eq_refl eq_refl ltac:(unfold unfold_mu; simpl; apply T_Inr; [reflexivity | auto_ht]) (has_type_ones_word_step Gs HGs) ltac:(apply T_Var; [exact HGs | reflexivity])). }
    apply ND_AndI.
    + eapply ipv_eq_trans.
      * change (ones_count (ones_word_aux (TmSucc (TmVar 0)) (TmVar 1))) with (tm_subst0 (ones_word_aux (TmSucc (TmVar 0)) (TmVar 1)) (ones_count (TmVar 0))).
        change (ones_count (TmCons TyTwo TmTT (ones_word_aux (TmVar 0) (TmVar 1)))) with (tm_subst0 (TmCons TyTwo TmTT (ones_word_aux (TmVar 0) (TmVar 1))) (ones_count (TmVar 0))).
        eapply ipv_eq_cong; [apply has_type_ones_count; [reflexivity | apply T_Var; [reflexivity | reflexivity]] | exact Hws].
      * eapply ipv_eq_trans.
        { apply ones_count_cons_tt_nd; [exact HGs | exact HDel_s | exact Hwk_ty | reflexivity]. }
        { apply ipv_succ_eq; [exact HGs | apply has_type_ones_count; [exact HGs | exact Hwk_ty] | auto_ht | exact HIH_cnt]. }
    + eapply ipv_eq_trans.
      * apply ipv_norm_eq; [reflexivity | exact HGs | apply has_type_ones_word_aux; [exact HGs | apply has_type_Succ; auto_ht | apply T_Var; [exact HGs | reflexivity]] | apply has_type_Cons_W2; [apply has_type_TT; exact HGs | exact Hwk_ty] | exact Hws].
      * exact Hcons_norm.
Qed.

Lemma norm_bound_zero_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair (TmPair TmZeroN1 TmZeroN1) TmZeroN1)) (n1_const 11)).
Proof.
  intros G Delta HG HDel.
  assert (H0 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair TmZeroN1 TmZeroN1)) (n1_const 7))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact HDel | apply Ax_N2_Pair; apply has_type_ZeroN1; exact HG].
    - apply ipv_succ_eq; [exact HG | apply T_Add; apply T_Norm; apply has_type_ZeroN1; exact HG | apply has_type_n1_const; exact HG |].
      eapply ipv_eq_trans.
      + apply ipv_add_l_eq; [exact HG | apply T_Norm; apply has_type_ZeroN1; exact HG | apply has_type_n1_const; exact HG | apply T_Norm; apply has_type_ZeroN1; simpl; exact HG | reflexivity | reflexivity | apply norm_ZeroN1_nd; assumption].
      + eapply ipv_eq_trans.
        * apply ipv_add_r_eq; [exact HG | apply has_type_n1_const; simpl; exact HG | apply T_Norm; apply has_type_ZeroN1; exact HG | apply has_type_n1_const; exact HG | reflexivity | reflexivity | apply norm_ZeroN1_nd; assumption].
        * apply add_const_nd with (k := 3); [exact HG | exact HDel | apply has_type_n1_const; exact HG]. }
  eapply ipv_eq_trans.
  - apply ND_Ax; [exact HDel | apply Ax_N2_Pair; [apply T_Pair; apply has_type_ZeroN1; exact HG | apply has_type_ZeroN1; exact HG]].
  - apply ipv_succ_eq; [exact HG | apply T_Add; [apply T_Norm; apply T_Pair; apply has_type_ZeroN1; exact HG | apply T_Norm; apply has_type_ZeroN1; exact HG] | apply has_type_n1_const; exact HG |].
    eapply ipv_eq_trans.
    + apply ipv_add_l_eq; [exact HG | apply T_Norm; apply T_Pair; apply has_type_ZeroN1; exact HG | apply has_type_n1_const; exact HG | apply T_Norm; apply has_type_ZeroN1; simpl; exact HG | reflexivity | reflexivity | exact H0].
    + eapply ipv_eq_trans.
      * apply ipv_add_r_eq; [exact HG | apply has_type_n1_const; simpl; exact HG | apply T_Norm; apply has_type_ZeroN1; exact HG | apply has_type_n1_const; exact HG | reflexivity | reflexivity | apply norm_ZeroN1_nd; assumption].
      * apply add_const_nd with (k := 7); [exact HG | exact HDel | apply has_type_n1_const; exact HG].
Qed.

(* Fix that 1 parameter: H5_add : forall m, tm_subst0 (TmAdd (TmNorm k) (TmNorm k)) (tm_shift (iter_succ m (TmNorm k))) = iter_succ m (TmNorm k) *)
Lemma norm_bound_succ_nd : forall G Delta k,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G k TyN1 ->
  has_type (TyN1 :: G) (tm_shift (TmNorm k)) TyN1 ->
  tm_subst0 (TmNorm (TmSucc k)) (tm_shift (TmNorm (TmSucc k))) = TmNorm (TmSucc k) ->
  tm_subst0 (iter_succ 2 (TmNorm k)) (tm_shift (TmNorm (TmSucc k))) = TmNorm (TmSucc k) ->
  tm_subst0 (TmNorm k) (tm_shift (iter_succ 2 (TmNorm k))) = iter_succ 2 (TmNorm k) ->
  (forall m, tm_subst0 (TmNorm k) (tm_shift (iter_succ m (TmNorm k))) = iter_succ m (TmNorm k)) ->
  (forall m, tm_subst0 (TmAdd (TmNorm k) (TmNorm k)) (tm_shift (iter_succ m (TmNorm k))) = iter_succ m (TmNorm k)) ->
  tm_subst0 (TmNorm (TmPair (TmSucc k) (TmSucc k))) (tm_shift (TmNorm (TmSucc k))) = TmNorm (TmSucc k) ->
  tm_subst0 (iter_succ 5 (TmAdd (TmNorm k) (TmNorm k))) (tm_shift (TmNorm (TmSucc k))) = TmNorm (TmSucc k) ->
  tm_subst0 (iter_succ 5 (TmAdd (TmNorm k) (TmNorm k))) (tm_shift (iter_succ 2 (TmNorm k))) = iter_succ 2 (TmNorm k) ->
  tm_subst0 (TmNorm (TmPair k k)) (tm_shift (TmNorm k)) = TmNorm k ->
  tm_subst0 (TmSucc (TmAdd (TmNorm k) (TmNorm k))) (tm_shift (TmNorm k)) = TmNorm k ->
  muIPV_nd G Delta
    (FmEq TyN1
      (TmNorm (TmPair (TmPair (TmSucc k) (TmSucc k)) (TmSucc k)))
      (iter_succ 6 (TmNorm (TmPair (TmPair k k) k)))).
Proof.
  intros G Delta k HG HDel Hk Hsh_nk H1 H2 H3 H4 H5 H6 H7 H8 H9 H10.
  assert (Hpair1 : muIPV_nd G Delta
    (FmEq TyN1
      (TmNorm (TmPair (TmSucc k) (TmSucc k)))
      (iter_succ 5 (TmAdd (TmNorm k) (TmNorm k))))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact HDel | apply Ax_N2_Pair; apply has_type_Succ; exact Hk].
    - apply ipv_succ_eq; [exact HG | apply T_Add; apply T_Norm; apply has_type_Succ; exact Hk | apply has_type_iter_succ; apply T_Add; apply T_Norm; exact Hk |].
      eapply ipv_eq_trans.
      + apply ipv_add_l_eq; [exact HG | apply T_Norm; apply has_type_Succ; exact Hk | apply has_type_iter_succ; exact Hsh_nk | apply T_Norm; apply has_type_Succ; exact Hsh_nk | exact H1 | exact H2 |].
        apply norm_Succ_eq_nd; [exact HDel | exact Hk].
      + eapply ipv_eq_trans.
        * apply add_iter_succ_l_nd with (k := 2); [exact HG | exact HDel | apply T_Norm; exact Hk | apply T_Norm; apply has_type_Succ; exact Hk].
        * apply ipv_iter_succ_eq with (k := 2); [exact HG | apply T_Add; [apply T_Norm; exact Hk | apply T_Norm; apply has_type_Succ; exact Hk] | apply has_type_iter_succ; apply T_Add; apply T_Norm; exact Hk |].
          eapply ipv_eq_trans.
          { apply ipv_add_r_eq; [exact HG | exact Hsh_nk | apply T_Norm; apply has_type_Succ; exact Hk | apply has_type_iter_succ; exact Hsh_nk | exact H3 | exact (H4 2) |].
            apply norm_Succ_eq_nd; [exact HDel | exact Hk]. }
          { apply add_iter_succ_r_nd with (k := 2); [exact HG | exact HDel | apply T_Norm; exact Hk | apply T_Norm; exact Hk | exact H4]. } }
  assert (Hpair2 : muIPV_nd G Delta
    (FmEq TyN1
      (iter_succ 6 (TmNorm (TmPair (TmPair k k) k)))
      (iter_succ 8 (TmAdd (TmAdd (TmNorm k) (TmNorm k)) (TmNorm k))))).
  { apply ipv_iter_succ_eq with (k := 6); [exact HG | apply T_Norm; apply T_Pair; [apply T_Pair; exact Hk | exact Hk] | apply has_type_iter_succ; apply T_Add; [apply T_Add; apply T_Norm; exact Hk | apply T_Norm; exact Hk] |].
    eapply ipv_eq_trans.
    - apply ND_Ax; [exact HDel | apply Ax_N2_Pair; [apply T_Pair; exact Hk | exact Hk]].
    - apply ipv_succ_eq; [exact HG | apply T_Add; [apply T_Norm; apply T_Pair; exact Hk | apply T_Norm; exact Hk] | apply has_type_iter_succ; apply T_Add; [apply T_Add; apply T_Norm; exact Hk | apply T_Norm; exact Hk] |].
      eapply ipv_eq_trans.
      + apply ipv_add_l_eq; [exact HG | apply T_Norm; apply T_Pair; exact Hk | apply has_type_Succ; apply T_Add; apply T_Norm; exact Hk | exact Hsh_nk | exact H9 | exact H10 |].
        apply ND_Ax; [exact HDel | apply Ax_N2_Pair; exact Hk].
      + apply add_iter_succ_l_nd with (k := 1); [exact HG | exact HDel | apply T_Add; apply T_Norm; exact Hk | apply T_Norm; exact Hk]. }
  assert (Hlhs : muIPV_nd G Delta
    (FmEq TyN1
      (TmNorm (TmPair (TmPair (TmSucc k) (TmSucc k)) (TmSucc k)))
      (iter_succ 8 (TmAdd (TmAdd (TmNorm k) (TmNorm k)) (TmNorm k))))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact HDel | apply Ax_N2_Pair; [apply T_Pair; apply has_type_Succ; exact Hk | apply has_type_Succ; exact Hk]].
    - apply ipv_succ_eq; [exact HG | apply T_Add; [apply T_Norm; apply T_Pair; apply has_type_Succ; exact Hk | apply T_Norm; apply has_type_Succ; exact Hk] | apply has_type_iter_succ; apply T_Add; [apply T_Add; apply T_Norm; exact Hk | apply T_Norm; exact Hk] |].
      eapply ipv_eq_trans.
      + apply ipv_add_l_eq; [exact HG | apply T_Norm; apply T_Pair; apply has_type_Succ; exact Hk | apply has_type_iter_succ; apply T_Add; exact Hsh_nk | apply T_Norm; apply has_type_Succ; exact Hsh_nk | exact H6 | exact H7 | exact Hpair1].
      + eapply ipv_eq_trans.
        * apply add_iter_succ_l_nd with (k := 5); [exact HG | exact HDel | apply T_Add; apply T_Norm; exact Hk | apply T_Norm; apply has_type_Succ; exact Hk].
        * apply ipv_iter_succ_eq with (k := 5); [exact HG | apply T_Add; [apply T_Add; apply T_Norm; exact Hk | apply T_Norm; apply has_type_Succ; exact Hk] | apply has_type_iter_succ; apply T_Add; [apply T_Add; apply T_Norm; exact Hk | apply T_Norm; exact Hk] |].
          eapply ipv_eq_trans.
          { apply ipv_add_r_eq; [exact HG | apply has_type_iter_succ; apply T_Add; exact Hsh_nk | apply T_Norm; apply has_type_Succ; exact Hk | apply has_type_iter_succ; exact Hsh_nk | exact H7 | exact H8 |].
            apply norm_Succ_eq_nd; [exact HDel | exact Hk]. }
          { apply add_iter_succ_r_nd with (k := 2); [exact HG | exact HDel | apply T_Add; apply T_Norm; exact Hk | apply T_Norm; exact Hk | exact H5]. } }
  eapply ipv_eq_trans; [exact Hlhs |].
  apply ipv_eq_sym; [apply has_type_iter_succ; apply T_Norm; apply T_Pair; [apply T_Pair; exact Hk | exact Hk] | apply has_type_iter_succ; apply T_Add; [apply T_Add; apply T_Norm; exact Hk | apply T_Norm; exact Hk] | exact Hpair2].
Qed.

Lemma word_bound_le :
  muIPV_prv [TyN1]
    (FmSub TyN1 TyN1 (len_formula (TmVar 0)) (TmNorm (TmPair (TmPair (TmVar 0) (TmVar 0)) (TmVar 0)))).
Proof.
  set (phi := FmSub TyN1 TyN1 (len_formula (TmVar 0)) (TmNorm (TmPair (TmPair (TmVar 0) (TmVar 0)) (TmVar 0)))).
  assert (Hwf : wf_fm [TyN1] phi).
  { unfold phi, len_formula. apply WF_Sub; auto_ht. }
  assert (Hd0 : is_Delta0 phi) by (unfold phi; repeat constructor).
  apply n1_ind_apply with (G := []); [exact Hwf | exact Hd0 | |].
  - (* Base case *)
    simpl.
    eapply ipv_sub_eq_l.
    + apply ipv_eq_sym; [unfold len_formula; auto_ht | apply has_type_n1_const; reflexivity | apply len_formula_zero_nd; [reflexivity | constructor]].
    + eapply ipv_sub_eq_r.
      * apply ipv_eq_sym; [apply T_Norm; auto_ht | apply has_type_n1_const; reflexivity | apply norm_bound_zero_nd; [reflexivity | constructor]].
      * apply ipv_n_le_iter_succ with (k := 8); [reflexivity | constructor | apply has_type_n1_const; reflexivity].
  - (* Step case *)
    simpl.
    set (G := [TyN1]).
    assert (HG : wf_ctx G = true) by reflexivity.
    assert (HDel : Forall (wf_fm G) [phi]) by (constructor; [exact Hwf | constructor]).
    eapply ipv_sub_eq_l.
    + apply ipv_eq_sym; [unfold len_formula; auto_ht | apply has_type_iter_succ; unfold len_formula; auto_ht |].
      apply len_formula_succ_nd; [exact HG | exact HDel | auto_ht | auto_ht | reflexivity | reflexivity | reflexivity].
    + eapply ipv_sub_eq_r.
      * apply ipv_eq_sym; [auto_ht | apply has_type_iter_succ; auto_ht |].
        apply norm_bound_succ_nd;
          [ exact HG | exact HDel | auto_ht | auto_ht | reflexivity | reflexivity | reflexivity
          | intro m; induction m; [reflexivity | simpl iter_succ; change (tm_subst0 (TmNorm (TmVar 0)) (tm_shift (TmSucc (iter_succ m (TmNorm (TmVar 0)))))) with (TmSucc (tm_subst0 (TmNorm (TmVar 0)) (tm_shift (iter_succ m (TmNorm (TmVar 0)))))); rewrite IHm; reflexivity]
          | intro m; induction m; [reflexivity | simpl iter_succ; change (tm_subst0 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))) (tm_shift (TmSucc (iter_succ m (TmNorm (TmVar 0)))))) with (TmSucc (tm_subst0 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))) (tm_shift (iter_succ m (TmNorm (TmVar 0)))))); rewrite IHm; reflexivity]
          | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ].
      * eapply ipv_sub_trans; [exact HDel | apply has_type_iter_succ; unfold len_formula; auto_ht | apply has_type_iter_succ; auto_ht | apply has_type_iter_succ; auto_ht | |].
        { apply ipv_iter_succ_sub_mono with (k := 5); [exact HDel | unfold len_formula; auto_ht | auto_ht | apply ND_Hyp; [exact HG | exact HDel | left; reflexivity]]. }
        { apply n_sub_succ_n_nd; [exact HDel | apply has_type_iter_succ; auto_ht]. }
Qed.

Theorem word_with_ones_exists :
  fp_prv {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1 |} [TyN1]
    (FmBExistsPrec TyW2 (TmPair (TmPair (TmVar 0) (TmVar 0)) (TmVar 0))
      (FmEq TyN1 (ones_count (TmVar 0)) (TmVar 1))).
Proof.
  simpl.
  eapply hilbert_lift_ax.
  { intros G0 psi Hax. exact (Ax_ISi2Sub_Base 1 G0 psi Hax). }
  apply ipv_to_prv.
  set (G := [TyN1]).
  assert (HG : wf_ctx G = true) by reflexivity.
  set (b := TmPair (TmPair (TmVar 0) (TmVar 0)) (TmVar 0)).
  set (w := ones_word_aux (TmVar 0) b).
  assert (Hb : has_type G b TyBound) by (unfold b, TyBound; auto_ht).
  assert (Hw : has_type G w TyW2) by (unfold w; apply has_type_ones_word_aux; [exact HG | auto_ht | exact Hb]).
  assert (Hcl : muIPV_nd G [] (FmForall TyBound (FmForall TyN1 ones_word_inv_fm))).
  { apply nd_weak_ctx; [exact HG | reflexivity | apply prv_to_ipv; [constructor | exact ones_word_inv_closed]]. }
  assert (H1 : muIPV_nd G [] (fm_subst0 b (FmForall TyN1 ones_word_inv_fm))).
  { eapply ND_ForallE; [exact Hb | exact Hcl]. }
  assert (Heq1 : fm_subst0 b (FmForall TyN1 ones_word_inv_fm) =
    FmForall TyN1 (fm_subst (up (scons b TmVar)) ones_word_inv_fm)) by reflexivity.
  rewrite Heq1 in H1.
  assert (H2 : muIPV_nd G []
    (FmImp
      (FmSub TyN1 TyN1 (len_formula (TmVar 0)) (TmNorm b))
      (FmAnd (FmEq TyN1 (ones_count w) (TmVar 0)) (FmEq TyN1 (TmNorm w) (len_formula (TmVar 0)))))).
  { assert (Heq2 : fm_subst0 (TmVar 0) (fm_subst (up (scons b TmVar)) ones_word_inv_fm) =
      FmImp
        (FmSub TyN1 TyN1 (len_formula (TmVar 0)) (TmNorm b))
        (FmAnd (FmEq TyN1 (ones_count w) (TmVar 0)) (FmEq TyN1 (TmNorm w) (len_formula (TmVar 0)))))
      by reflexivity.
    rewrite <- Heq2. eapply ND_ForallE; [auto_ht | exact H1]. }
  assert (Hres : muIPV_nd G []
    (FmAnd (FmEq TyN1 (ones_count w) (TmVar 0)) (FmEq TyN1 (TmNorm w) (len_formula (TmVar 0))))).
  { eapply ND_ImpE; [exact H2 | apply prv_to_ipv; [constructor | exact word_bound_le]]. }
  assert (Hcnt : muIPV_nd G [] (FmEq TyN1 (ones_count w) (TmVar 0))) by (eapply ND_AndE1; exact Hres).
  assert (Hnorm : muIPV_nd G [] (FmEq TyN1 (TmNorm w) (len_formula (TmVar 0)))) by (eapply ND_AndE2; exact Hres).
  assert (Hprec : muIPV_nd G [] (FmPrec w b)).
  { unfold FmPrec.
    eapply ipv_sub_eq_l.
    - apply ipv_eq_sym; [apply T_Norm; exact Hw | unfold len_formula; auto_ht | exact Hnorm].
    - apply prv_to_ipv; [constructor | exact word_bound_le]. }
  unfold FmBExistsPrec.
  eapply ND_ExistsI; [| exact Hw |].
  - apply WF_And; [unfold FmPrec; apply WF_Sub; [apply T_Norm; auto_ht | apply T_Norm; unfold b; auto_ht] | apply WF_Eq; [apply has_type_ones_count; [reflexivity | auto_ht] | auto_ht]].
  - change (fm_subst0 w (FmAnd (FmPrec (TmVar 0) (tm_shift b)) (FmEq TyN1 (ones_count (TmVar 0)) (TmVar 1))))
      with (FmAnd (FmPrec w b) (FmEq TyN1 (ones_count w) (TmVar 0))).
    apply ND_AndI; [exact Hprec | exact Hcnt].
Qed.
