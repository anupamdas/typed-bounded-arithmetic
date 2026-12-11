(** * Section 4 (Part II): Uniform Serialization, [\mathsf{FP}]-Completeness, and Propositional Reflection

    Mechanises Section 4 (Lemma 4.4, Theorem 4.5, and Example 4.7)
    of the manuscript (100% axiom-free):
    - Constructor injectivities, discriminations, and [\mathsf{app}] suffix substructure
    - Lemma 4.4: Uniform prefix serialization [\mathsf{enc}_\sigma : \sigma \to \mathsf{W}_2],
      linear norm bound ([c = 8]), unique prefix readability, and [\mu\mathsf{IPV}]-injectivity
    - Boolean word equality [\mathsf{eq}_{\mathsf{W}_2}] and tally comparison [\mathsf{le}_{\mathsf{N}_1}]
    - Theorem 4.5: [\mathsf{FP}]-Completeness over arbitrary inhabited inductive sorts
      via suffix-memoized dynamic-programming decoders and Cobham function compilation
    - Example 4.7: Native propositional formulas, Rose-tree Gentzen [\mathsf{PK}] proofs,
      and Cook's propositional semantic reflection theorem [\mathsf{RFN}] in [\mu\mathsf{IPV}]. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory ExamplesFP.

Ltac solve_closed_ext :=
  repeat (reflexivity || assumption ||
          lazymatch goal with
          | |- is_closed ?s = true =>
              tryif is_evar s then fail else
              lazymatch s with
              | TyProd _ _ => apply is_closed_Prod
              | TySum _ _ => apply is_closed_Sum
              | TyList _ => apply is_closed_TyList
              | TyRose _ => apply is_closed_TyRose
              | unfold_mu _ => apply is_closed_unfold_mu
              end
          end).

Ltac solve_weaken :=
  repeat (eassumption || (apply has_type_weaken; [solve_closed_ext |])).

(* ========================================================================= *)
(** *** Constructor Injectivity, Discrimination, and [\mathsf{app}] Suffix Substructure *)
(* ========================================================================= *)

Lemma pair_inj_nd : forall G Delta s1 s2 a1 b1 a2 b2,
  muIPV_nd G Delta (FmEq (TyProd s1 s2) (TmPair a1 b1) (TmPair a2 b2)) ->
  muIPV_nd G Delta (FmEq s1 a1 a2) /\ muIPV_nd G Delta (FmEq s2 b1 b2).
Proof.
  intros G Delta s1 s2 a1 b1 a2 b2 Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [HDel Hw]].
  inversion Hw; subst.
  assert (Hp1 : has_type G (TmPair a1 b1) (TyProd s1 s2)) by assumption.
  assert (Hp2 : has_type G (TmPair a2 b2) (TyProd s1 s2)) by assumption.
  inversion Hp1; subst; inversion Hp2; subst.
  assert (Hs1 : is_closed s1 = true) by (eapply has_type_closed; eauto).
  assert (Hs2 : is_closed s2 = true) by (eapply has_type_closed; eauto).
  split.
  - assert (Hf : has_type (TyProd s1 s2 :: G) (TmFst (TmVar 0)) s1)
      by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta (TyProd s1 s2) s1 _ _ _ Hf Heq) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    eapply ipv_eq_trans;
      [ apply ipv_eq_sym, ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G s1 s2 a1 b1); assumption]
      | eapply ipv_eq_trans;
          [exact Hc | apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G s1 s2 a2 b2); assumption]] ].
  - assert (Hf : has_type (TyProd s1 s2 :: G) (TmSnd (TmVar 0)) s2)
      by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta (TyProd s1 s2) s2 _ _ _ Hf Heq) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    eapply ipv_eq_trans;
      [ apply ipv_eq_sym, ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G s1 s2 a1 b1); assumption]
      | eapply ipv_eq_trans;
          [exact Hc | apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G s1 s2 a2 b2); assumption]] ].
Qed.

Lemma in_inj_nd : forall G Delta F v1 v2,
  muIPV_nd G Delta (FmEq (TyMu F) (TmIn F v1) (TmIn F v2)) ->
  muIPV_nd G Delta (FmEq (unfold_mu F) v1 v2).
Proof.
  intros G Delta F v1 v2 Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [HDel Hw]].
  inversion Hw; subst.
  assert (Hin1 : has_type G (TmIn F v1) (TyMu F)) by assumption.
  assert (Hin2 : has_type G (TmIn F v2) (TyMu F)) by assumption.
  inversion Hin1; subst; inversion Hin2; subst.
  assert (HcMu : is_closed (TyMu F) = true) by assumption.
  assert (Hf : has_type (TyMu F :: G) (TmOut (TmVar 0)) (unfold_mu F))
    by (apply T_Out, T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta (TyMu F) (unfold_mu F) _ _ _ Hf Heq) as Hc.
  unfold tm_subst0 in Hc; simpl in Hc.
  eapply ipv_eq_trans;
    [ apply ipv_eq_sym, ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G F v1 HcMu); assumption]
    | eapply ipv_eq_trans;
        [exact Hc | apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G F v2 HcMu); assumption]] ].
Qed.

Lemma inl_neq_inr_nd : forall G Delta s1 s2 a b,
  muIPV_nd G Delta (FmEq (TySum s1 s2) (TmInl s1 s2 a) (TmInr s1 s2 b)) ->
  muIPV_nd G Delta FmBot.
Proof.
  intros G Delta s1 s2 a b Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [HDel Hw]].
  inversion Hw; subst.
  assert (Hl : has_type G (TmInl s1 s2 a) (TySum s1 s2)) by assumption.
  assert (Hr : has_type G (TmInr s1 s2 b) (TySum s1 s2)) by assumption.
  inversion Hl; subst; inversion Hr; subst.
  assert (Hs1 : is_closed s1 = true) by assumption.
  assert (Hs2 : is_closed s2 = true) by assumption.
  assert (Hf : has_type (TySum s1 s2 :: G) (TmCase (TmVar 0) TmFalse TmTrue) TyTwo)
    by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_False; solve_ctx | apply has_type_True; solve_ctx]).
  pose proof (ipv_eq_cong G Delta (TySum s1 s2) TyTwo _ _ _ Hf Heq) as Hc.
  unfold tm_subst0 in Hc; cbn [tm_subst] in Hc.
  assert (Hbl : muIPV_nd G Delta (FmEq TyTwo (TmCase (TmInl s1 s2 a) TmFalse TmTrue) TmFalse)).
  { pose proof (Ax_D3_BetaL Intuitionistic G s1 s2 TyTwo a TmFalse TmTrue Hs2 ltac:(assumption)
                  (has_type_False (s1 :: G) ltac:(solve_ctx))
                  (has_type_True (s2 :: G) ltac:(solve_ctx))) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hbr : muIPV_nd G Delta (FmEq TyTwo (TmCase (TmInr s1 s2 b) TmFalse TmTrue) TmTrue)).
  { pose proof (Ax_D3_BetaR Intuitionistic G s1 s2 TyTwo b TmFalse TmTrue Hs1 ltac:(assumption)
                  (has_type_False (s1 :: G) ltac:(solve_ctx))
                  (has_type_True (s2 :: G) ltac:(solve_ctx))) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HDel] |].
  eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hbl | eapply ipv_eq_trans; [exact Hc | exact Hbr]].
Qed.

Lemma inl_inj_nd : forall G Delta s1 s2 a1 a2,
  muIPV_nd G Delta (FmEq (TySum s1 s2) (TmInl s1 s2 a1) (TmInl s1 s2 a2)) ->
  muIPV_nd G Delta (FmEq s1 a1 a2).
Proof.
  intros G Delta s1 s2 a1 a2 Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [HDel Hw]].
  inversion Hw; subst.
  assert (Hl1 : has_type G (TmInl s1 s2 a1) (TySum s1 s2)) by assumption.
  assert (Hl2 : has_type G (TmInl s1 s2 a2) (TySum s1 s2)) by assumption.
  inversion Hl1; subst; inversion Hl2; subst.
  assert (Ha1 : has_type G a1 s1) by assumption.
  assert (Ha2 : has_type G a2 s1) by assumption.
  assert (Hs1 : is_closed s1 = true) by (eapply has_type_closed; exact Ha1).
  assert (Hs2 : is_closed s2 = true) by assumption.
  assert (Hf : has_type (TySum s1 s2 :: G) (TmCase (TmVar 0) (TmVar 0) (tm_shift (tm_shift a1))) s1)
    by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity] | solve_weaken]).
  pose proof (ipv_eq_cong G Delta (TySum s1 s2) s1 _ _ _ Hf Heq) as Hc.
  unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc; rewrite !up_tm_tm_shift, !tm_subst_scons_shift in Hc.
  assert (Hb1 : muIPV_nd G Delta (FmEq s1 (TmCase (TmInl s1 s2 a1) (TmVar 0) (tm_shift a1)) a1)).
  { pose proof (Ax_D3_BetaL Intuitionistic G s1 s2 s1 a1 (TmVar 0) (tm_shift a1) Hs2 Ha1
                  (T_Var (s1 :: G) 0 s1 ltac:(solve_ctx) eq_refl)
                  (has_type_weaken G s2 a1 s1 Hs2 Ha1)) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst scons] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hb2 : muIPV_nd G Delta (FmEq s1 (TmCase (TmInl s1 s2 a2) (TmVar 0) (tm_shift a1)) a2)).
  { pose proof (Ax_D3_BetaL Intuitionistic G s1 s2 s1 a2 (TmVar 0) (tm_shift a1) Hs2 Ha2
                  (T_Var (s1 :: G) 0 s1 ltac:(solve_ctx) eq_refl)
                  (has_type_weaken G s2 a1 s1 Hs2 Ha1)) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst scons] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hb1 | eapply ipv_eq_trans; [exact Hc | exact Hb2]].
Qed.

Lemma inr_inj_nd : forall G Delta s1 s2 b1 b2,
  muIPV_nd G Delta (FmEq (TySum s1 s2) (TmInr s1 s2 b1) (TmInr s1 s2 b2)) ->
  muIPV_nd G Delta (FmEq s2 b1 b2).
Proof.
  intros G Delta s1 s2 b1 b2 Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [HDel Hw]].
  inversion Hw; subst.
  assert (Hr1 : has_type G (TmInr s1 s2 b1) (TySum s1 s2)) by assumption.
  assert (Hr2 : has_type G (TmInr s1 s2 b2) (TySum s1 s2)) by assumption.
  inversion Hr1; subst; inversion Hr2; subst.
  assert (Hb1 : has_type G b1 s2) by assumption.
  assert (Hb2 : has_type G b2 s2) by assumption.
  assert (Hs1 : is_closed s1 = true) by assumption.
  assert (Hs2 : is_closed s2 = true) by (eapply has_type_closed; exact Hb1).
  assert (Hf : has_type (TySum s1 s2 :: G) (TmCase (TmVar 0) (tm_shift (tm_shift b1)) (TmVar 0)) s2)
    by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | solve_weaken | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta (TySum s1 s2) s2 _ _ _ Hf Heq) as Hc.
  unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc; rewrite !up_tm_tm_shift, !tm_subst_scons_shift in Hc.
  assert (Hbr1 : muIPV_nd G Delta (FmEq s2 (TmCase (TmInr s1 s2 b1) (tm_shift b1) (TmVar 0)) b1)).
  { pose proof (Ax_D3_BetaR Intuitionistic G s1 s2 s2 b1 (tm_shift b1) (TmVar 0) Hs1 Hb1
                  (has_type_weaken G s1 b1 s2 Hs1 Hb1)
                  (T_Var (s2 :: G) 0 s2 ltac:(solve_ctx) eq_refl)) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst scons] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  assert (Hbr2 : muIPV_nd G Delta (FmEq s2 (TmCase (TmInr s1 s2 b2) (tm_shift b1) (TmVar 0)) b2)).
  { pose proof (Ax_D3_BetaR Intuitionistic G s1 s2 s2 b2 (tm_shift b1) (TmVar 0) Hs1 Hb2
                  (has_type_weaken G s1 b1 s2 Hs1 Hb1)
                  (T_Var (s2 :: G) 0 s2 ltac:(solve_ctx) eq_refl)) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst scons] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hbr1 | eapply ipv_eq_trans; [exact Hc | exact Hbr2]].
Qed.

Lemma nil_neq_cons_nd : forall G Delta tau a w,
  is_closed tau = true ->
  muIPV_nd G Delta (FmEq (TyList tau) (TmNil tau) (TmCons tau a w)) ->
  muIPV_nd G Delta FmBot.
Proof.
  intros G Delta tau a w Htau Heq.
  pose proof (in_inj_nd G Delta (FList tau) _ _ Heq) as H1.
  rewrite (unfold_mu_FList tau) in H1.
  eapply inl_neq_inr_nd; exact H1.
Qed.

Lemma cons_inj_nd : forall G Delta tau a1 w1 a2 w2,
  is_closed tau = true ->
  muIPV_nd G Delta (FmEq (TyList tau) (TmCons tau a1 w1) (TmCons tau a2 w2)) ->
  muIPV_nd G Delta (FmEq tau a1 a2) /\ muIPV_nd G Delta (FmEq (TyList tau) w1 w2).
Proof.
  intros G Delta tau a1 w1 a2 w2 Htau Heq.
  pose proof (in_inj_nd G Delta (FList tau) _ _ Heq) as H1.
  rewrite (unfold_mu_FList tau) in H1.
  pose proof (inr_inj_nd G Delta _ _ _ _ H1) as H2.
  exact (pair_inj_nd G Delta tau (TyList tau) a1 w1 a2 w2 H2).
Qed.

Theorem app_sub_r_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau; TyList tau]
    (FmSub (TyList tau) (TyList tau) (TmVar 1) (TmApp tau (TmVar 0) (TmVar 1))).
Proof.
  intros tau Htau.
  apply (list_ind_apply [TyList tau] tau
           (FmSub (TyList tau) (TyList tau) (TmVar 1) (TmApp tau (TmVar 0) (TmVar 1))) Htau).
  - apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_App; [exact Htau | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]].
  - solve_d0.
  - unfold fm_subst0; cbn [fm_subst]; rewrite tm_subst_App; cbn [tm_subst scons].
    set (G0 := [TyList tau]).
    assert (Hv : has_type G0 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    eapply ipv_sub_eq_r;
      [ apply ipv_eq_sym, app_nil_nd; [exact Htau | constructor | exact Hv]
      | apply sub_refl_nd; [solve_closed | constructor | exact Hv] ].
  - cbn [fm_ren fm_subst]; rewrite tm_ren_App, tm_subst_App; cbn [tm_ren tm_subst up_ren scons].
    set (G2 := [TyList tau; tau; TyList tau]).
    assert (Hw : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Ha : has_type G2 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hv : has_type G2 (TmVar 2) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    set (D2 := [FmSub (TyList tau) (TyList tau) (TmVar 2) (TmApp tau (TmVar 0) (TmVar 2))]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Sub; [exact Hv | apply has_type_App; auto] | constructor]).
    eapply ipv_sub_eq_r;
      [ apply ipv_eq_sym, app_cons_nd; [exact Htau | exact HD2 | exact Ha | exact Hw | exact Hv] |].
    eapply ipv_sub_trans;
      [ apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]
      | apply tl_sub_cons_nd; [exact HD2 | exact Ha | apply has_type_App; auto] ].
Qed.

Lemma app_sub_r_nd : forall G Delta tau u v,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u (TyList tau) ->
  has_type G v (TyList tau) ->
  muIPV_nd G Delta (FmSub (TyList tau) (TyList tau) v (TmApp tau u v)).
Proof.
  intros G Delta tau u v Htau HDel Hu Hv.
  pose proof (ipv_inst2 G Delta (TyList tau) (TyList tau) u v _ HDel Hu Hv (app_sub_r_prv tau Htau)) as H.
  cbn [fm_subst] in H; rewrite tm_subst_App in H; cbn [tm_subst scons] in H; exact H.
Qed.

(* ========================================================================= *)
(** *** Lemma 4.4: Uniform Prefix Serialization [\mathsf{enc}_\sigma : \sigma \to \mathsf{W}_2] *)
(* ========================================================================= *)

Definition enc_mu_bound : tm :=
  TmMul (nat_tally 8) (TmNorm (TmVar 0)).

Fixpoint penc_k (k : nat) (s : ty) : tm :=
  match s with
  | TyZero => TmAbsurd TyW2 (TmVar 0)
  | TyOne => TmCons TyTwo TmFalse (TmNil TyTwo)
  | TyVar _ => TmVar 0
  | TySum s1 s2 =>
      TmCase (TmVar 0)
        (TmCons TyTwo TmFalse (penc_k k s1))
        (TmCons TyTwo TmTrue  (penc_k k s2))
  | TyProd s1 s2 =>
      TmCons TyTwo TmFalse
        (TmApp TyTwo
          (tm_subst0 (TmFst (TmVar 0)) (penc_k k s1))
          (tm_subst0 (TmSnd (TmVar 0)) (penc_k k s2)))
  | TyMu body =>
      TmIter
        (ty_subst (up_ty (list_ty_subst (repeat TyW2 k))) body)
        TyW2
        (TmVar 0)
        (TmCons TyTwo TmTrue (penc_k (S k) body))
        enc_mu_bound
  end.

Definition enc_tm (s : ty) : tm := penc_k 0 s.
Definition enc_ap (s : ty) (t : tm) : tm := tm_subst0 t (enc_tm s).

Lemma forallb_closed_repeat_W2 : forall k,
  forallb is_closed (repeat TyW2 k) = true.
Proof.
  induction k as [|k IH]; simpl; [reflexivity | exact IH].
Qed.

Lemma is_closed_inst_repeat_W2 : forall k s,
  wf_ty k s = true ->
  is_closed (ty_inst (repeat TyW2 k) s) = true.
Proof.
  intros k s Hwf.
  apply is_closed_inst; [rewrite repeat_length; exact Hwf | apply forallb_closed_repeat_W2].
Qed.

Lemma nth_error_repeat_W2 : forall k i,
  i < k ->
  nth_error (repeat TyW2 k) i = Some TyW2.
Proof.
  induction k as [|k IH]; intros [|i] Hi; simpl in *; try lia; [reflexivity | apply IH; lia].
Qed.

Lemma ty_subst0_W2_up_repeat : forall k body,
  ty_subst0 TyW2 (ty_subst (up_ty (list_ty_subst (repeat TyW2 k))) body) =
  ty_inst (repeat TyW2 (S k)) body.
Proof.
  intros k body; unfold ty_subst0, ty_inst; rewrite ty_subst_comp.
  apply ty_subst_ext; intros [|i]; simpl; [reflexivity |].
  unfold list_ty_subst; simpl; rewrite repeat_length.
  destruct (Nat.lt_ge_cases i k) as [Hlt | Hge].
  - rewrite (nth_error_repeat_W2 k i Hlt); reflexivity.
  - rewrite (proj2 (nth_error_None (repeat TyW2 k) i) ltac:(rewrite repeat_length; lia)).
    unfold ty_shift; simpl; f_equal; lia.
Qed.

Lemma closed1_weaken_ctx : forall A B e G,
  is_closed A = true ->
  wf_ctx G = true ->
  has_type [A] e B ->
  has_type (A :: G) e B.
Proof.
  intros A B e G HA Hctx He.
  rewrite <- (closed1_ren_up A B e S He).
  eapply has_type_ren; [exact He | apply wf_ctx_cons; auto |].
  intros [| [|x]] a Ha; simpl in *; try exact Ha; discriminate.
Qed.

Lemma has_type_enc_mu_bound : forall A G,
  is_closed A = true ->
  wf_ctx G = true ->
  has_type (A :: G) enc_mu_bound TyN1.
Proof.
  intros A G HA Hctx; unfold enc_mu_bound.
  apply T_Mul;
    [ apply has_type_nat_tally; apply wf_ctx_cons; auto
    | eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] ].
Qed.

Lemma has_type_penc_k : forall s k,
  wf_ty k s = true ->
  has_type [ty_inst (repeat TyW2 k) s] (penc_k k s) TyW2.
Proof.
  induction s as [| | i | s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | body IHb]; intros k Hwf.
  - change (ty_inst (repeat TyW2 k) TyZero) with TyZero; simpl.
    apply T_Absurd; [reflexivity | apply T_Var; reflexivity].
  - change (ty_inst (repeat TyW2 k) TyOne) with TyOne; simpl.
    apply has_type_Cons; [apply has_type_False; reflexivity | apply has_type_Nil; reflexivity].
  - simpl in Hwf; apply Nat.ltb_lt in Hwf.
    unfold ty_inst, list_ty_subst; simpl; rewrite (nth_error_repeat_W2 k i Hwf).
    apply T_Var; reflexivity.
  - simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
    set (A1 := ty_inst (repeat TyW2 k) s1); set (A2 := ty_inst (repeat TyW2 k) s2).
    assert (HA1 : is_closed A1 = true) by (apply is_closed_inst_repeat_W2; exact H1).
    assert (HA2 : is_closed A2 = true) by (apply is_closed_inst_repeat_W2; exact H2).
    change (ty_inst (repeat TyW2 k) (TySum s1 s2)) with (TySum A1 A2); simpl.
    apply T_Case with (sigma := A1) (tau := A2).
    + apply T_Var; [solve_ctx | reflexivity].
    + apply has_type_Cons; [apply has_type_False; solve_ctx | apply closed1_weaken_ctx; [exact HA1 | solve_ctx | apply IH1; exact H1]].
    + apply has_type_Cons; [apply has_type_True; solve_ctx | apply closed1_weaken_ctx; [exact HA2 | solve_ctx | apply IH2; exact H2]].
  - simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
    set (A1 := ty_inst (repeat TyW2 k) s1); set (A2 := ty_inst (repeat TyW2 k) s2).
    assert (HA1 : is_closed A1 = true) by (apply is_closed_inst_repeat_W2; exact H1).
    assert (HA2 : is_closed A2 = true) by (apply is_closed_inst_repeat_W2; exact H2).
    change (ty_inst (repeat TyW2 k) (TyProd s1 s2)) with (TyProd A1 A2); simpl.
    apply has_type_Cons; [apply has_type_False; solve_ctx |].
    apply has_type_App; [reflexivity | |].
    + eapply has_type_subst0_tm;
        [ apply closed1_weaken_ctx; [exact HA1 | solve_ctx | apply IH1; exact H1]
        | eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] ].
    + eapply has_type_subst0_tm;
        [ apply closed1_weaken_ctx; [exact HA2 | solve_ctx | apply IH2; exact H2]
        | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
  - simpl in Hwf.
    set (F := ty_subst (up_ty (list_ty_subst (repeat TyW2 k))) body).
    assert (HcMu : is_closed (TyMu F) = true)
      by (exact (is_closed_inst_repeat_W2 k (TyMu body) Hwf)).
    assert (HcFs : is_closed (ty_subst0 TyW2 F) = true)
      by (apply is_closed_subst0; [reflexivity | exact HcMu]).
    change (ty_inst (repeat TyW2 k) (TyMu body)) with (TyMu F); simpl; fold F.
    eapply T_Iter with (tau := TyN1).
    + reflexivity.
    + apply T_Var; [solve_ctx | reflexivity].
    + apply has_type_Cons;
        [ apply has_type_True; apply wf_ctx_cons; [exact HcFs | solve_ctx]
        | apply closed1_weaken_ctx;
            [ exact HcFs
            | solve_ctx
            | unfold F; rewrite ty_subst0_W2_up_repeat; apply IHb; exact Hwf ] ].
    + apply has_type_enc_mu_bound; [exact HcMu | reflexivity].
Qed.

Theorem has_type_enc_tm : forall s,
  is_closed s = true ->
  has_type [s] (enc_tm s) TyW2.
Proof.
  intros s Hs; unfold enc_tm.
  pose proof (has_type_penc_k s 0 Hs) as H.
  unfold ty_inst in H; rewrite (ty_subst_closed s _ Hs) in H; exact H.
Qed.

Lemma has_type_enc_ap : forall G s t,
  is_closed s = true ->
  has_type G t s ->
  has_type G (enc_ap s t) TyW2.
Proof.
  intros G s t Hs Ht; unfold enc_ap.
  eapply has_type_subst0_tm;
    [ apply closed1_weaken_ctx; [exact Hs | eapply has_type_wf_ctx; exact Ht | apply has_type_enc_tm; exact Hs]
    | exact Ht ].
Qed.

Definition penc_map (K : ty) (k : nat) (u : tm) (bs : list tm) : tm :=
  tm_subst0 (TmMap K u bs) (penc_k k K).

Lemma has_type_penc_map : forall K G alphas bs u,
  wf_ty (length alphas) K = true ->
  forallb is_closed alphas = true ->
  has_type_branches G alphas (repeat TyW2 (length alphas)) bs ->
  has_type G u (ty_inst alphas K) ->
  has_type G (penc_map K (length alphas) u bs) TyW2.
Proof.
  intros K G alphas bs u Hwf Halp Hbs Hu.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (k := length alphas).
  assert (Hm : has_type G (TmMap K u bs) (ty_inst (repeat TyW2 k) K)).
  { apply (T_Map G K alphas (repeat TyW2 k) u bs Hctx Hwf Halp (forallb_closed_repeat_W2 k)
             (eq_sym (repeat_length TyW2 k)) Hu Hbs). }
  unfold penc_map; eapply has_type_subst0_tm;
    [ apply closed1_weaken_ctx; [apply is_closed_inst_repeat_W2; exact Hwf | exact Hctx | apply has_type_penc_k; exact Hwf]
    | exact Hm ].
Qed.

Lemma penc_map_ren : forall K k u bs xi,
  wf_ty k K = true ->
  tm_ren xi (penc_map K k u bs) =
  penc_map K k (tm_ren xi u) (map (tm_ren (up_ren xi)) bs).
Proof.
  intros K k u bs xi Hwf; unfold penc_map.
  rewrite (closed1_subst0_ren _ _ (penc_k k K) _ xi (has_type_penc_k K k Hwf)); reflexivity.
Qed.

Lemma penc_map_subst : forall K k u bs sig,
  wf_ty k K = true ->
  tm_subst sig (penc_map K k u bs) =
  penc_map K k (tm_subst sig u) (map (tm_subst (up_tm sig)) bs).
Proof.
  intros K k u bs sig Hwf; unfold penc_map.
  rewrite (closed1_subst0_subst _ _ (penc_k k K) _ sig (has_type_penc_k K k Hwf)); reflexivity.
Qed.

(** *** Arithmetic Norm Helpers for Constant [c = 8] *)

Lemma norm_bit_eq_2_nd : forall G Delta b,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  (b = TmFalse \/ b = TmTrue) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm b) (nat_tally 2)).
Proof.
  intros G Delta b Hctx HDel [-> | ->].
  - assert (Hu : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (nat_tally 1)))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Unit Intuitionistic G Hctx)]).
    assert (Hl : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmFalse) (TmSucc (TmNorm TmUnit))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Inl Intuitionistic G TyOne TyOne TmUnit eq_refl (T_Unit G Hctx))]).
    eapply ipv_eq_trans; [exact Hl | apply ipv_succ_cong_nd; exact Hu].
  - assert (Hu : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (nat_tally 1)))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Unit Intuitionistic G Hctx)]).
    assert (Hr : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmTrue) (TmSucc (TmNorm TmUnit))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Inr Intuitionistic G TyOne TyOne TmUnit eq_refl (T_Unit G Hctx))]).
    eapply ipv_eq_trans; [exact Hr | apply ipv_succ_cong_nd; exact Hu].
Qed.

Lemma add_nat_tally_l_nd : forall c G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (nat_tally c) n) (Nat.iter c TmSucc n)).
Proof.
  induction c as [|c IH]; intros G Delta n HDel Hn; simpl.
  - apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G n Hn)].
  - pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
    assert (Hs : muIPV_nd G Delta
                   (FmEq TyN1 (TmAdd (TmSucc (nat_tally c)) n) (TmSucc (TmAdd (nat_tally c) n))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ n (has_type_nat_tally c G Hctx) Hn)]).
    eapply ipv_eq_trans; [exact Hs | apply ipv_succ_cong_nd, IH; auto].
Qed.

Lemma norm_cons_bit_eq_nd : forall G Delta b w,
  Forall (wf_fm G) Delta ->
  (b = TmFalse \/ b = TmTrue) ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo b w)) (Nat.iter 5 TmSucc (TmNorm w))).
Proof.
  intros G Delta b w HDel Hb Hw.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Hbt : has_type G b TyTwo)
    by (destruct Hb as [-> | ->]; [apply has_type_False | apply has_type_True]; exact Hctx).
  pose proof (norm_Cons_eq_nd G Delta TyTwo b w HDel Hbt Hw) as Hnc.
  pose proof (norm_bit_eq_2_nd G Delta b Hctx HDel Hb) as Hnb.
  pose proof (add_nat_tally_l_nd 2 G Delta (TmNorm w) HDel (T_Norm _ _ _ Hw)) as Ha2.
  eapply ipv_eq_trans; [exact Hnc |].
  do 3 apply ipv_succ_cong_nd.
  eapply ipv_eq_trans;
    [ apply ipv_add_cong_nd; [exact Hnb | apply ND_EqI; [exact HDel | eapply T_Norm; exact Hw]]
    | exact Ha2 ].
Qed.

Lemma has_type_iter_Succ : forall c G n,
  has_type G n TyN1 ->
  has_type G (Nat.iter c TmSucc n) TyN1.
Proof.
  induction c as [|c IH]; intros G n Hn; simpl; [exact Hn | apply has_type_Succ, IH; exact Hn].
Qed.

Lemma s5_le_mul8_succ_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 m (TmMul (nat_tally 8) n)) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (Nat.iter 5 TmSucc m) (TmMul (nat_tally 8) (TmSucc n))).
Proof.
  intros G Delta m n HDel Hm Hn Hle.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  assert (H8 : has_type G (nat_tally 8) TyN1) by (apply has_type_nat_tally; exact Hctx).
  assert (H8n : has_type G (TmMul (nat_tally 8) n) TyN1) by (apply T_Mul; auto).
  pose proof (ipv_inst2 G Delta TyN1 TyN1 (nat_tally 8) n _ HDel H8 Hn mul_succ_r_prv) as Hms.
  cbn [fm_subst] in Hms; change (tm_subst (scons (nat_tally 8) (scons n TmVar)) (TmMul (TmVar 0) (TmSucc (TmVar 1))))
    with (TmMul (nat_tally 8) (TmSucc n)) in Hms.
  change (tm_subst (scons (nat_tally 8) (scons n TmVar)) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))
    with (TmAdd (nat_tally 8) (TmMul (nat_tally 8) n)) in Hms.
  pose proof (add_nat_tally_l_nd 8 G Delta (TmMul (nat_tally 8) n) HDel H8n) as Ha8.
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hms | exact Ha8] |].
  assert (Hs5 : muIPV_nd G Delta
                  (FmSub TyN1 TyN1 (Nat.iter 5 TmSucc m) (Nat.iter 5 TmSucc (TmMul (nat_tally 8) n))))
    by (do 5 apply ipv_succ_mono; exact Hle).
  eapply ipv_sub_trans; [exact Hs5 |].
  eapply ipv_sub_trans; [apply n_sub_succ_n_nd; [exact HDel | apply (has_type_iter_Succ 5); exact H8n] |].
  eapply ipv_sub_trans; [apply n_sub_succ_n_nd; [exact HDel | apply (has_type_iter_Succ 6); exact H8n] |].
  apply n_sub_succ_n_nd; [exact HDel | apply (has_type_iter_Succ 7); exact H8n].
Qed.

Lemma mul8_mono_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 m n) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmMul (nat_tally 8) m) (TmMul (nat_tally 8) n)).
Proof.
  intros G Delta m n HDel Hm Hn Hmn.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (nat_tally 8) m n _
                HDel (has_type_nat_tally 8 G Hctx) Hm Hn mul_le_mono_l_prv) as H.
  cbn [fm_subst tm_subst scons] in H.
  eapply ND_ImpE; [exact H | exact Hmn].
Qed.

Lemma mul8_add_eq_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmMul (nat_tally 8) (TmAdd m n))
               (TmAdd (TmMul (nat_tally 8) m) (TmMul (nat_tally 8) n))).
Proof.
  intros G Delta m n HDel Hm Hn.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (nat_tally 8) m n _
                HDel (has_type_nat_tally 8 G Hctx) Hm Hn mul_distrib_l_prv) as H.
  cbn [fm_subst tm_subst scons] in H; exact H.
Qed.

Lemma id_le_mul8_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmMul (nat_tally 8) n)).
Proof.
  intros G Delta n HDel Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (H7 : has_type G (nat_tally 7) TyN1) by (apply has_type_nat_tally; exact Hctx).
  assert (Heq : muIPV_nd G Delta
                  (FmEq TyN1 (TmMul (TmSucc (nat_tally 7)) n) (TmAdd n (TmMul (nat_tally 7) n))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N1_MulSucc Intuitionistic G _ n H7 Hn)]).
  change (TmSucc (nat_tally 7)) with (nat_tally 8) in Heq.
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Heq |].
  apply ipv_le_add_r_nd; [exact HDel | exact Hn | apply T_Mul; auto].
Qed.

Lemma comp_branches_id_r : forall bs cs,
  length bs = length cs ->
  comp_branches bs (id_branches cs) = bs.
Proof.
  induction bs as [|b bs IH]; intros [|c cs] Hlen; simpl in *; try lia;
    [reflexivity | f_equal; apply IH; lia].
Qed.

Lemma comp_br_closed1 : forall A B P M,
  has_type [A] P B ->
  comp_br M P = tm_subst0 M P.
Proof.
  intros A B P M HP; unfold comp_br, tm_subst0.
  eapply has_type_subst_ext_on_ctx; [exact HP |].
  intros [| [|i]] a Ha; simpl in *; try reflexivity; discriminate.
Qed.

(** Lifting a branch norm bound [\|b\| \sqsubseteq \underline{8} \otimes \|x\|] to an extended context *)
Lemma lift_branch_norm8_hyp : forall G Delta D1 alpha rho s_u s_v u v1 b,
  is_closed alpha = true ->
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  Forall (wf_fm (rho :: G)) D1 ->
  (forall p, In p (map fm_shift Delta) -> In p D1) ->
  has_type G u s_u ->
  has_type (rho :: G) v1 s_v ->
  muIPV_nd (rho :: G) D1 (FmSub s_v s_u v1 (tm_shift u)) ->
  muIPV_nd (alpha :: G)
    (FmSub alpha s_u (TmVar 0) (tm_shift u) :: map fm_shift Delta)
    (FmSub TyN1 TyN1 (TmNorm b) (TmMul (nat_tally 8) (TmNorm (TmVar 0)))) ->
  muIPV_nd (alpha :: rho :: G)
    (FmSub alpha s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1)
    (FmSub TyN1 TyN1 (TmNorm (tm_ren (up_ren S) b)) (TmMul (nat_tally 8) (TmNorm (TmVar 0)))).
Proof.
  intros G Delta D1 alpha rho s_u s_v u v1 b Halp Hrho HDel HD1 Hinc Hu Hv1 Hsub Hbr.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (HwSub0 : wf_fm (alpha :: G) (FmSub alpha s_u (TmVar 0) (tm_shift u)))
    by (apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
  pose proof (ipv_ren_up1_nd G Delta alpha rho _ _ Halp Hrho HDel HwSub0 Hbr) as Hren.
  cbn [fm_ren] in Hren.
  change (tm_ren (up_ren S) (TmNorm b)) with (TmNorm (tm_ren (up_ren S) b)) in Hren.
  change (tm_ren (up_ren S) (TmMul (nat_tally 8) (TmNorm (TmVar 0))))
    with (TmMul (tm_ren (up_ren S) (nat_tally 8)) (TmNorm (TmVar 0))) in Hren.
  rewrite tm_ren_nat_tally in Hren.
  change (tm_ren (up_ren S) (TmVar 0)) with (TmVar 0) in Hren.
  rewrite tm_ren_up_S_shift in Hren.
  set (G2 := alpha :: rho :: G).
  set (D2 := FmSub alpha s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1).
  assert (Hx0 : has_type G2 (TmVar 0) alpha)
    by (apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]).
  assert (HD2 : Forall (wf_fm G2) D2).
  { unfold D2; constructor;
      [ apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto]
      | apply Forall_map_fm_shift; [exact Halp | exact HD1] ]. }
  assert (Hv1_u : muIPV_nd G2 D2 (FmSub s_v s_u (tm_shift v1) (tm_shift (tm_shift u)))).
  { pose proof (ND_Weak _ _ (rho :: G) D1 alpha _ Halp Hsub) as Hw.
    change (fm_shift (FmSub s_v s_u v1 (tm_shift u)))
      with (FmSub s_v s_u (tm_shift v1) (tm_shift (tm_shift u))) in Hw.
    apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
      [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact Hw]. }
  assert (Hx_u : muIPV_nd G2 D2 (FmSub alpha s_u (TmVar 0) (tm_shift (tm_shift u)))).
  { eapply ipv_sub_trans;
      [ apply ND_Hyp; [repeat (apply wf_ctx_cons; auto) | exact HD2 | left; reflexivity]
      | exact Hv1_u ]. }
  eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact Hx_u |].
  eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hren).
  - constructor; [apply WF_Sub; [exact Hx0 | solve_weaken] | exact HD2].
  - intros p [-> | Hp]; [left; reflexivity |].
    right; right; apply in_map_iff in Hp as [q [<- Hq]]; apply in_map, Hinc; exact Hq.
Qed.

Lemma lift_branch_norm8_same_ctx : forall G Delta D1 alpha s_u s_v u v1 b,
  is_closed alpha = true ->
  Forall (wf_fm G) Delta ->
  Forall (wf_fm G) D1 ->
  (forall p, In p Delta -> In p D1) ->
  has_type G u s_u ->
  has_type G v1 s_v ->
  muIPV_nd G D1 (FmSub s_v s_u v1 u) ->
  muIPV_nd (alpha :: G)
    (FmSub alpha s_u (TmVar 0) (tm_shift u) :: map fm_shift Delta)
    (FmSub TyN1 TyN1 (TmNorm b) (TmMul (nat_tally 8) (TmNorm (TmVar 0)))) ->
  muIPV_nd (alpha :: G)
    (FmSub alpha s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1)
    (FmSub TyN1 TyN1 (TmNorm b) (TmMul (nat_tally 8) (TmNorm (TmVar 0)))).
Proof.
  intros G Delta D1 alpha s_u s_v u v1 b Halp HDel HD1 Hinc Hu Hv1 Hsub Hbr.
  set (G1 := alpha :: G).
  set (D2 := FmSub alpha s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1).
  assert (Hx0 : has_type G1 (TmVar 0) alpha)
    by (apply T_Var; [apply wf_ctx_cons; [exact Halp | eapply has_type_wf_ctx; exact Hu] | reflexivity]).
  assert (HD2 : Forall (wf_fm G1) D2).
  { unfold D2; constructor;
      [ apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto]
      | apply Forall_map_fm_shift; [exact Halp | exact HD1] ]. }
  assert (Hv1_u : muIPV_nd G1 D2 (FmSub s_v s_u (tm_shift v1) (tm_shift u))).
  { pose proof (ND_Weak _ _ G D1 alpha _ Halp Hsub) as Hw.
    apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
      [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact Hw]. }
  assert (Hx_u : muIPV_nd G1 D2 (FmSub alpha s_u (TmVar 0) (tm_shift u))).
  { eapply ipv_sub_trans;
      [ apply ND_Hyp; [apply wf_ctx_cons; [exact Halp | eapply has_type_wf_ctx; exact Hu] | exact HD2 | left; reflexivity]
      | exact Hv1_u ]. }
  eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact Hx_u |].
  eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbr).
  - constructor; [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact HD2].
  - intros p [-> | Hp]; [left; reflexivity |].
    right; right; apply in_map_iff in Hp as [q [<- Hq]]; apply in_map, Hinc; exact Hq.
Qed.

(** Structural unfolding helper for [\mathsf{penc\_map}\;(\mu H)] on [\mathsf{in}(v_0)],
    parameterized by the [\beta]-rule of [\mathsf{penc\_k}\;k\;(\mu H)]. *)
Lemma penc_map_mu_step_eq_nd : forall H G Delta alphas bs v0,
  wf_ty (S (length alphas)) H = true ->
  forallb is_closed alphas = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas (repeat TyW2 (length alphas)) bs ->
  has_type G v0 (unfold_mu (ty_subst (up_ty (list_ty_subst alphas)) H)) ->
  (forall G0 Delta0 w0,
     Forall (wf_fm G0) Delta0 ->
     has_type G0 w0 (unfold_mu (ty_subst (up_ty (list_ty_subst (repeat TyW2 (length alphas)))) H)) ->
     muIPV_nd G0 Delta0
       (FmEq TyW2
         (tm_subst0 (TmIn (ty_subst (up_ty (list_ty_subst (repeat TyW2 (length alphas)))) H) w0)
                    (penc_k (length alphas) (TyMu H)))
         (TmCons TyTwo TmTrue
           (tm_subst0
             (TmMap (ty_subst (up_ty (list_ty_subst (repeat TyW2 (length alphas)))) H)
                    w0 [penc_k (length alphas) (TyMu H)])
             (penc_k (S (length alphas)) H))))) ->
  muIPV_nd G Delta
    (FmEq TyW2
      (penc_map (TyMu H) (length alphas)
        (TmIn (ty_subst (up_ty (list_ty_subst alphas)) H) v0) bs)
      (TmCons TyTwo TmTrue
        (penc_map H (S (length alphas)) v0
          (penc_map (TyMu H) (length alphas) (TmVar 0) (map (tm_ren (up_ren S)) bs) :: bs)))).
Proof.
  intros H G Delta alphas bs v0 Hwf Halp HDel Hbs Hv0 Hbeta.
  pose proof (has_type_wf_ctx _ _ _ Hv0) as Hctx.
  set (k := length alphas).
  set (cs := repeat TyW2 k).
  assert (Hcs : forallb is_closed cs = true) by apply forallb_closed_repeat_W2.
  assert (Hlen_cs : length alphas = length cs) by (unfold cs, k; symmetry; apply repeat_length).
  set (F_A := ty_subst (up_ty (list_ty_subst alphas)) H).
  set (F_W := ty_subst (up_ty (list_ty_subst cs)) H).
  set (muA := TyMu F_A); set (muW := TyMu F_W).
  assert (HcMuA : is_closed muA = true)
    by (change muA with (ty_inst alphas (TyMu H)); apply is_closed_inst; [simpl; exact Hwf | exact Halp]).
  assert (HcMuW : is_closed muW = true)
    by (exact (is_closed_inst_repeat_W2 k (TyMu H) Hwf)).
  set (P := penc_k k (TyMu H)).
  assert (HP1 : has_type [muW] P TyW2) by (exact (has_type_penc_k (TyMu H) k Hwf)).
  assert (HP_G : has_type (muW :: G) P TyW2)
    by (apply closed1_weaken_ctx; [exact HcMuW | exact Hctx | exact HP1]).
  set (M := TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs)).
  assert (HM : has_type (muA :: G) M muW).
  { change muW with (ty_inst cs (TyMu H)).
    apply (T_Map (muA :: G) (TyMu H) alphas cs (TmVar 0) _
             ltac:(apply wf_ctx_cons; [exact HcMuA | exact Hctx])
             Hwf Halp Hcs Hlen_cs
             (T_Var (muA :: G) 0 muA ltac:(apply wf_ctx_cons; [exact HcMuA | exact Hctx]) eq_refl)
             (has_type_branches_weaken G muA alphas cs bs Hctx HcMuA Halp Hbs)). }
  assert (Hd5 : muIPV_nd G Delta
                  (FmEq muW
                    (TmMap (TyMu H) (TmIn F_A v0) bs)
                    (TmIn F_W (TmMap H v0 (M :: bs)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_Mu Intuitionistic G H alphas cs bs v0 Hctx Hwf Halp Hcs Hlen_cs Hbs Hv0)]).
  pose proof (ipv_eq_cong G Delta muW TyW2 P _ _ HP_G Hd5) as Hc1.
  pose proof (unfold_mu_cons_ty_inst alphas H Hwf Halp) as HunfA;
    change (ty_inst alphas (TyMu H)) with muA in HunfA; fold F_A in HunfA.
  pose proof (unfold_mu_cons_ty_inst cs H ltac:(unfold cs, k; rewrite repeat_length; exact Hwf) Hcs) as HunfW;
    change (ty_inst cs (TyMu H)) with muW in HunfW; fold F_W in HunfW.
  assert (Hv0' : has_type G v0 (ty_inst (muA :: alphas) H))
    by (rewrite <- HunfA; exact Hv0).
  set (w0 := TmMap H v0 (M :: bs)).
  assert (Hw0' : has_type G w0 (ty_inst (muW :: cs) H)).
  { apply (T_Map G H (muA :: alphas) (muW :: cs) v0 (M :: bs) Hctx
             ltac:(simpl; exact Hwf)
             ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
             ltac:(simpl; rewrite HcMuW, Hcs; reflexivity)
             ltac:(simpl; lia) Hv0'
             (TB_Cons G muA muW M alphas cs bs HM Hbs)). }
  assert (Hw0 : has_type G w0 (unfold_mu F_W)) by (rewrite HunfW; exact Hw0').
  pose proof (Hbeta G Delta w0 HDel Hw0) as Hc2.
  (* Now relate TmMap F_W w0 [P] = TmMap H w0 (P :: id_branches cs) = TmMap H v0 (tm_subst0 M P :: bs) *)
  pose proof (map_subst_closed_nd H G Delta [muW] [TyW2] cs [P] w0
                ltac:(simpl; unfold cs, k; rewrite repeat_length; exact Hwf)
                ltac:(simpl; rewrite HcMuW; reflexivity)
                eq_refl Hcs eq_refl HDel
                (TB_Cons G muW TyW2 P [] [] [] HP_G (TB_Nil G)) Hw0') as Hmsc.
  simpl app in Hmsc; fold F_W in Hmsc.
  pose proof (map_comp_nd H G Delta (muA :: alphas) (muW :: cs) (TyW2 :: cs)
                (M :: bs) (P :: id_branches cs) v0
                ltac:(simpl; exact Hwf)
                ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
                ltac:(simpl; rewrite HcMuW, Hcs; reflexivity)
                ltac:(simpl; exact Hcs)
                ltac:(simpl; lia)
                ltac:(simpl; reflexivity)
                HDel
                (TB_Cons G muA muW M alphas cs bs HM Hbs)
                (TB_Cons G muW TyW2 P cs cs (id_branches cs) HP_G (has_type_id_branches G cs Hctx Hcs))
                Hv0') as Hmc.
  assert (Hcb : comp_branches (M :: bs) (P :: id_branches cs) = tm_subst0 M P :: bs).
  { simpl; rewrite (comp_br_closed1 muW TyW2 P M HP1),
      (comp_branches_id_r bs cs ltac:(rewrite (has_type_branches_length _ _ _ _ Hbs); exact Hlen_cs));
    reflexivity. }
  rewrite Hcb in Hmc.
  assert (Hmid : muIPV_nd G Delta
                   (FmEq (ty_inst (repeat TyW2 (S k)) H)
                     (TmMap F_W w0 [P])
                     (TmMap H v0 (tm_subst0 M P :: bs)))).
  { change (repeat TyW2 (S k)) with (TyW2 :: cs).
    eapply ipv_eq_trans; [exact Hmsc | exact Hmc]. }
  set (PS := penc_k (S k) H).
  assert (HPS1 : has_type [ty_inst (repeat TyW2 (S k)) H] PS TyW2)
    by (apply has_type_penc_k; exact Hwf).
  assert (Hf_step : has_type (ty_inst (repeat TyW2 (S k)) H :: G) (TmCons TyTwo TmTrue PS) TyW2).
  { apply has_type_Cons;
      [ apply has_type_True; apply wf_ctx_cons; [apply is_closed_inst_repeat_W2; exact Hwf | exact Hctx]
      | apply closed1_weaken_ctx; [apply is_closed_inst_repeat_W2; exact Hwf | exact Hctx | exact HPS1] ]. }
  pose proof (ipv_eq_cong G Delta (ty_inst (repeat TyW2 (S k)) H) TyW2 (TmCons TyTwo TmTrue PS) _ _ Hf_step Hmid) as Hc3.
  assert (Hsub_step : forall t,
    tm_subst0 t (TmCons TyTwo TmTrue PS) = TmCons TyTwo TmTrue (tm_subst0 t PS)).
  { intro t; unfold tm_subst0 at 1; unfold TmCons; cbn [tm_subst];
      do 3 f_equal; exact (closed1_subst0_subst _ _ PS (TmVar 0) (scons t TmVar) HPS1). }
  rewrite !Hsub_step in Hc3.
  unfold penc_map; fold k P PS M w0.
  eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hc2 | exact Hc3]].
Qed.

(** ** Open-Type Uniform Linear Norm Bound ([c = 8]) for [\mathsf{penc\_k}] *)
Lemma penc_map_norm_le_nd : forall K G Delta alphas bs u,
  wf_ty (length alphas) K = true ->
  forallb is_closed alphas = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas (repeat TyW2 (length alphas)) bs ->
  has_type G u (ty_inst alphas K) ->
  (forall j aj bj,
     nth_error alphas j = Some aj ->
     nth_error bs j = Some bj ->
     muIPV_nd (aj :: G)
       (FmSub aj (ty_inst alphas K) (TmVar 0) (tm_shift u) :: map fm_shift Delta)
       (FmSub TyN1 TyN1 (TmNorm bj) (TmMul (nat_tally 8) (TmNorm (TmVar 0))))) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (penc_map K (length alphas) u bs))
      (TmMul (nat_tally 8) (TmNorm u))).
Proof.
  induction K as [| | j | K1 IH1 K2 IH2 | K1 IH1 K2 IH2 | H IHH];
    intros G Delta alphas bs u Hwf Halp HDel Hbs Hu Hbr.
  - (* TyZero *)
    pose proof (has_type_penc_map TyZero G alphas bs u Hwf Halp Hbs Hu) as Hpm.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    change (ty_inst alphas TyZero) with TyZero in Hu.
    apply ND_BotE;
      [ apply WF_Sub; [eapply T_Norm; exact Hpm | apply T_Mul; [apply has_type_nat_tally; exact Hctx | eapply T_Norm; exact Hu]]
      | apply ND_Ax; [exact HDel | apply (Ax_D1_Zero Intuitionistic G u Hu)] ].
  - (* TyOne *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    change (ty_inst alphas TyOne) with TyOne in Hu.
    unfold penc_map; simpl penc_k.
    assert (Heq_p : tm_subst0 (TmMap TyOne u bs) (TmCons TyTwo TmFalse (TmNil TyTwo)) =
                    TmCons TyTwo TmFalse (TmNil TyTwo)) by reflexivity.
    rewrite Heq_p.
    pose proof (norm_cons_bit_eq_nd G Delta TmFalse (TmNil TyTwo) HDel (or_introl eq_refl)
                  (has_type_Nil G TyTwo eq_refl Hctx)) as Hnc.
    pose proof (norm_Nil_eq_3_nd G Delta TyTwo eq_refl Hctx HDel) as Hnn.
    assert (Hn8 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo TmFalse (TmNil TyTwo))) (nat_tally 8))).
    { eapply ipv_eq_trans; [exact Hnc | simpl; do 5 apply ipv_succ_cong_nd; exact Hnn]. }
    assert (Hu1 : muIPV_nd G Delta (FmEq TyOne u TmUnit))
      by (apply ND_Ax; [exact HDel | apply (Ax_D1_One Intuitionistic G u Hu)]).
    assert (Hf_n : has_type (TyOne :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta TyOne TyN1 _ _ _ Hf_n Hu1) as Hnu1; unfold tm_subst0 in Hnu1; simpl in Hnu1.
    assert (Hnu2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1)))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Unit Intuitionistic G Hctx)]).
    assert (Hnu : muIPV_nd G Delta (FmEq TyN1 (TmNorm u) (TmSucc TmZeroN1)))
      by (eapply ipv_eq_trans; [exact Hnu1 | exact Hnu2]).
    pose proof (ipv_mul_cong_nd G Delta (nat_tally 8) (nat_tally 8) _ _
                  (ND_EqI _ _ _ _ _ _ HDel (has_type_nat_tally 8 G Hctx)) Hnu) as Hm1.
    pose proof (ipv_inst2 G Delta TyN1 TyN1 (nat_tally 8) TmZeroN1 _
                  HDel (has_type_nat_tally 8 G Hctx) (has_type_ZeroN1 G Hctx) mul_succ_r_prv) as Hm2.
    cbn [fm_subst] in Hm2;
      change (tm_subst (scons (nat_tally 8) (scons TmZeroN1 TmVar)) (TmMul (TmVar 0) (TmSucc (TmVar 1))))
        with (TmMul (nat_tally 8) (TmSucc TmZeroN1)) in Hm2;
      change (tm_subst (scons (nat_tally 8) (scons TmZeroN1 TmVar)) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))
        with (TmAdd (nat_tally 8) (TmMul (nat_tally 8) TmZeroN1)) in Hm2.
    pose proof (ipv_inst1 G Delta TyN1 (nat_tally 8) _ HDel (has_type_nat_tally 8 G Hctx) mul_zero_r_prv) as Hm3.
    cbn [fm_subst] in Hm3;
      change (tm_subst (scons (nat_tally 8) TmVar) (TmMul (TmVar 0) TmZeroN1))
        with (TmMul (nat_tally 8) TmZeroN1) in Hm3.
    pose proof (ipv_inst1 G Delta TyN1 (nat_tally 8) _ HDel (has_type_nat_tally 8 G Hctx) add_zero_r_prv) as Hm4.
    cbn [fm_subst] in Hm4;
      change (tm_subst (scons (nat_tally 8) TmVar) (TmAdd (TmVar 0) TmZeroN1))
        with (TmAdd (nat_tally 8) TmZeroN1) in Hm4;
      change (tm_subst (scons (nat_tally 8) TmVar) (TmVar 0)) with (nat_tally 8) in Hm4.
    assert (Hr8 : muIPV_nd G Delta (FmEq TyN1 (TmMul (nat_tally 8) (TmNorm u)) (nat_tally 8))).
    { eapply ipv_eq_trans; [exact Hm1 |].
      eapply ipv_eq_trans; [exact Hm2 |].
      eapply ipv_eq_trans;
        [ apply ipv_add_cong_nd; [apply ND_EqI; [exact HDel | apply has_type_nat_tally; exact Hctx] | exact Hm3]
        | exact Hm4 ]. }
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn8 |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hr8 |].
    apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_nat_tally; exact Hctx].
  - (* TyVar j *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf; apply Nat.ltb_lt in Hwf.
    destruct (nth_error alphas j) as [aj|] eqn:Eaj; [| apply nth_error_None in Eaj; lia].
    pose proof (nth_error_repeat_W2 (length alphas) j Hwf) as Ebj.
    destruct (has_type_branches_nth G alphas (repeat TyW2 (length alphas)) bs j aj TyW2 Hbs Eaj Ebj) as [br [Ebr Hbr_t]].
    assert (HinstA : ty_inst alphas (TyVar j) = aj) by (unfold ty_inst, list_ty_subst; simpl; rewrite Eaj; reflexivity).
    assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp Eaj)).
    pose proof (Hbr j aj br Eaj Ebr) as Hbr_j.
    rewrite HinstA in Hu, Hbr_j.
    assert (HwSub : wf_fm (aj :: G) (FmSub aj aj (TmVar 0) (tm_shift u)))
      by (apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
    assert (Huu : muIPV_nd G Delta (fm_subst0 u (FmSub aj aj (TmVar 0) (tm_shift u)))).
    { unfold fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift.
      apply sub_refl_nd; [exact Haj | exact HDel | exact Hu]. }
    pose proof (ipv_subst0_nd G Delta aj u _ _ Haj HDel Hu HwSub Hbr_j Huu) as Hinst.
    unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
      rewrite !tm_subst_Norm in Hinst;
      change (tm_subst (scons u TmVar) (TmMul (nat_tally 8) (TmNorm (TmVar 0))))
        with (TmMul (tm_subst (scons u TmVar) (nat_tally 8)) (TmNorm u)) in Hinst;
      rewrite tm_subst_nat_tally in Hinst.
    assert (Hd5 : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar j) u bs) (tm_subst0 u br)))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G alphas (repeat TyW2 (length alphas)) bs j aj TyW2 br u
                                               Hctx Halp (forallb_closed_repeat_W2 _) (eq_sym (repeat_length _ _)) Hbs Eaj Ebj Ebr Hu)]).
    assert (Hf_n : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta TyW2 TyN1 _ _ _ Hf_n Hd5) as Hneq; unfold tm_subst0 in Hneq at 1 2; simpl in Hneq.
    unfold penc_map; simpl penc_k; unfold tm_subst0; simpl.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hneq | exact Hinst].
  - (* TySum K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_penc_map (TySum K1 K2) G alphas bs u Hwf Halp Hbs Hu) as Hpm.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (k := length alphas); set (cs := repeat TyW2 k).
    assert (Hcs : forallb is_closed cs = true) by apply forallb_closed_repeat_W2.
    assert (Hlen_cs : length alphas = length cs) by (unfold cs, k; symmetry; apply repeat_length).
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    set (sW1 := ty_inst cs K1);     set (sW2 := ty_inst cs K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    assert (HsW1 : is_closed sW1 = true) by (apply is_closed_inst_repeat_W2; exact Hwf1).
    assert (HsW2 : is_closed sW2 = true) by (apply is_closed_inst_repeat_W2; exact Hwf2).
    change (ty_inst alphas (TySum K1 K2)) with (TySum sA1 sA2) in Hu.
    set (Goal := FmSub TyN1 TyN1 (TmNorm (penc_map (TySum K1 K2) k u bs)) (TmMul (nat_tally 8) (TmNorm u))).
    assert (HwGoal : wf_fm G Goal)
      by (apply WF_Sub; [eapply T_Norm; exact Hpm | apply T_Mul; [apply has_type_nat_tally; exact Hctx | eapply T_Norm; exact Hu]]).
    assert (Hexh : muIPV_nd G Delta
                     (FmOr (FmBExistsSub sA1 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
                           (FmBExistsSub sA2 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G sA1 sA2 u Hu)]).
    eapply ND_OrE; [exact Hexh | |].
    + set (ExL := FmBExistsSub sA1 (TySum sA1 sA2) u
                    (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0)))).
      assert (HwExL : wf_fm G ExL)
        by (eapply wf_fm_BExistsSub; [exact HsA1 | exact Hu | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact HsA2 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExL :: Delta) sA1 (TySum sA1 sA2) u
                (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))) Goal
                HwGoal Hu (ND_Hyp _ _ G (ExL :: Delta) ExL Hctx (Forall_cons _ HwExL HDel) (or_introl eq_refl))).
      set (G1 := sA1 :: G).
      set (D1 := FmSub sA1 (TySum sA1 sA2) (TmVar 0) (tm_shift u) ::
                 FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0)) ::
                 map fm_shift (ExL :: Delta)).
      assert (Hv1 : has_type G1 (TmVar 0) sA1) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; [exact Hv1 | apply has_type_weaken; auto] |].
        constructor; [apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; auto] |].
        apply Forall_map_fm_shift; [exact HsA1 | constructor; auto]. }
      set (bs' := map (tm_ren (up_ren S)) bs).
      assert (Hbs' : has_type_branches G1 alphas cs bs') by (apply has_type_branches_weaken; auto).
      unfold Goal, fm_shift; cbn [fm_ren];
        rewrite tm_ren_Norm, (penc_map_ren (TySum K1 K2) k u bs S ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity));
        fold bs';
        change (tm_ren S (TmMul (nat_tally 8) (TmNorm u)))
          with (TmMul (tm_ren S (nat_tally 8)) (TmNorm (tm_shift u)));
        rewrite tm_ren_nat_tally.
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hsub_v1 : muIPV_nd G1 D1 (FmSub sA1 (TySum sA1 sA2) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      (* penc_map (TySum K1 K2) k (tm_shift u) bs' = TmCons TyTwo TmFalse (penc_map K1 k (TmVar 0) bs') *)
      assert (Hf_pm : has_type (TySum sA1 sA2 :: G1)
                        (penc_map (TySum K1 K2) k (TmVar 0) (map (tm_ren (up_ren S)) bs')) TyW2)
        by (apply (has_type_penc_map (TySum K1 K2) _ alphas _ _ ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity) Halp
                     (has_type_branches_weaken G1 (TySum sA1 sA2) alphas cs bs' ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs')
                     (T_Var (TySum sA1 sA2 :: G1) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl))).
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) TyW2 _ _ _ Hf_pm Heq_u) as Hc_pm.
      unfold tm_subst0 in Hc_pm at 1 2;
        rewrite !(penc_map_subst (TySum K1 K2) k (TmVar 0) _ _ ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity)) in Hc_pm.
      assert (Hbs_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs') = bs').
      { intro w; rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
          apply tm_subst_ext; intros [|x]; reflexivity. }
      rewrite !Hbs_sub in Hc_pm; change (tm_subst (scons ?w TmVar) (TmVar 0)) with w in Hc_pm;
        change (tm_subst (scons (TmInl sA1 sA2 (TmVar 0)) TmVar) (TmVar 0)) with (TmInl sA1 sA2 (TmVar 0)) in Hc_pm.
      assert (Hd5 : muIPV_nd G1 D1
                      (FmEq (TySum sW1 sW2)
                        (TmMap (TySum K1 K2) (TmInl sA1 sA2 (TmVar 0)) bs')
                        (TmInl sW1 sW2 (TmMap K1 (TmVar 0) bs'))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumL Intuitionistic G1 K1 K2 alphas cs bs' (TmVar 0) ltac:(solve_ctx) Hwf1 Hwf2 Halp Hcs Hlen_cs Hbs' Hv1)]).
      set (PSum := penc_k k (TySum K1 K2)).
      assert (HPSum : has_type (TySum sW1 sW2 :: G1) PSum TyW2)
        by (apply closed1_weaken_ctx; [solve_closed | solve_ctx | apply (has_type_penc_k (TySum K1 K2) k ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity))]).
      pose proof (ipv_eq_cong G1 D1 (TySum sW1 sW2) TyW2 PSum _ _ HPSum Hd5) as Hc_d5.
      assert (Hbeta_case : muIPV_nd G1 D1
                             (FmEq TyW2
                               (tm_subst0 (TmInl sW1 sW2 (TmMap K1 (TmVar 0) bs')) PSum)
                               (TmCons TyTwo TmFalse (penc_map K1 k (TmVar 0) bs')))).
      { unfold PSum; simpl penc_k.
        set (m1 := TmMap K1 (TmVar 0) bs').
        assert (Hm1 : has_type G1 m1 sW1)
          by (apply (T_Map G1 K1 alphas cs (TmVar 0) bs' ltac:(solve_ctx) Hwf1 Halp Hcs Hlen_cs Hv1 Hbs')).
        assert (HP1 : has_type [sW1] (penc_k k K1) TyW2) by (apply has_type_penc_k; exact Hwf1).
        assert (HP2 : has_type [sW2] (penc_k k K2) TyW2) by (apply has_type_penc_k; exact Hwf2).
        unfold tm_subst0 at 1; cbn [tm_subst scons].
        assert (Hcl1 : tm_subst (up_tm (scons (TmInl sW1 sW2 m1) TmVar)) (TmCons TyTwo TmFalse (penc_k k K1)) =
                       TmCons TyTwo TmFalse (penc_k k K1))
          by (unfold TmCons; cbn [tm_subst]; do 3 f_equal; exact (closed1_subst_up sW1 TyW2 _ _ HP1)).
        assert (Hcl2 : tm_subst (up_tm (scons (TmInl sW1 sW2 m1) TmVar)) (TmCons TyTwo TmTrue (penc_k k K2)) =
                       TmCons TyTwo TmTrue (penc_k k K2))
          by (unfold TmCons; cbn [tm_subst]; do 3 f_equal; exact (closed1_subst_up sW2 TyW2 _ _ HP2)).
        rewrite Hcl1, Hcl2.
        pose proof (Ax_D3_BetaL Intuitionistic G1 sW1 sW2 TyW2 m1
                      (TmCons TyTwo TmFalse (penc_k k K1))
                      (TmCons TyTwo TmTrue (penc_k k K2))
                      HsW2 Hm1
                      (has_type_Cons (sW1 :: G1) TyTwo _ _ (has_type_False (sW1 :: G1) ltac:(solve_ctx)) (closed1_weaken_ctx sW1 TyW2 _ G1 HsW1 ltac:(solve_ctx) HP1))
                      (has_type_Cons (sW2 :: G1) TyTwo _ _ (has_type_True (sW2 :: G1) ltac:(solve_ctx)) (closed1_weaken_ctx sW2 TyW2 _ G1 HsW2 ltac:(solve_ctx) HP2))) as Hax.
        assert (Hrhs : tm_subst0 m1 (TmCons TyTwo TmFalse (penc_k k K1)) =
                       TmCons TyTwo TmFalse (penc_map K1 k (TmVar 0) bs')).
        { unfold tm_subst0, penc_map, TmCons; cbn [tm_subst]; do 3 f_equal;
            exact (closed1_subst0_subst sW1 TyW2 (penc_k k K1) (TmVar 0) (scons m1 TmVar) HP1). }
        rewrite Hrhs in Hax; apply ND_Ax; [exact HD1 | exact Hax]. }
      assert (Hpm_eq : muIPV_nd G1 D1
                         (FmEq TyW2
                           (penc_map (TySum K1 K2) k (tm_shift u) bs')
                           (TmCons TyTwo TmFalse (penc_map K1 k (TmVar 0) bs'))))
        by (eapply ipv_eq_trans; [exact Hc_pm | eapply ipv_eq_trans; [exact Hc_d5 | exact Hbeta_case]]).
      assert (HIH1 : muIPV_nd G1 D1
                       (FmSub TyN1 TyN1 (TmNorm (penc_map K1 k (TmVar 0) bs'))
                                        (TmMul (nat_tally 8) (TmNorm (TmVar 0))))).
      { apply (IH1 G1 D1 alphas bs' (TmVar 0) Hwf1 Halp HD1 Hbs' Hv1).
        intros j aj bj' Eaj Ebj'.
        unfold bs' in Ebj'; rewrite nth_error_map in Ebj'.
        destruct (nth_error bs j) as [bj|] eqn:Ebj; simpl in Ebj'; [inversion Ebj'; subst | discriminate].
        exact (lift_branch_norm8_hyp G Delta D1 aj sA1 (TySum sA1 sA2) sA1 u (TmVar 0) bj
                 (forallb_closed_nth _ _ _ Halp Eaj) HsA1 HDel HD1
                 (fun p Hp => or_intror (or_intror (or_intror Hp)))
                 Hu Hv1 Hsub_v1 (Hbr j aj bj Eaj Ebj)). }
      assert (Hpm1_t : has_type G1 (penc_map K1 k (TmVar 0) bs') TyW2)
        by (apply (has_type_penc_map K1 G1 alphas bs' (TmVar 0) Hwf1 Halp Hbs' Hv1)).
      pose proof (norm_cons_bit_eq_nd G1 D1 TmFalse _ HD1 (or_introl eq_refl) Hpm1_t) as Hnc.
      pose proof (s5_le_mul8_succ_nd G1 D1 _ _ HD1 (T_Norm _ _ _ Hpm1_t) (T_Norm _ _ _ Hv1) HIH1) as Hs5.
      assert (Hf_n1 : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 TyW2 TyN1 _ _ _ Hf_n1 Hpm_eq) as Hn_pm; unfold tm_subst0 in Hn_pm at 1 2; simpl in Hn_pm.
      assert (Hf_n2 : has_type (TySum sA1 sA2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) TyN1 _ _ _ Hf_n2 Heq_u) as Hnu1; unfold tm_subst0 in Hnu1; simpl in Hnu1.
      assert (Hnu2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmInl sA1 sA2 (TmVar 0))) (TmSucc (TmNorm (TmVar 0)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Inl Intuitionistic G1 sA1 sA2 (TmVar 0) HsA2 Hv1)]).
      pose proof (ipv_mul_cong_nd G1 D1 (nat_tally 8) (nat_tally 8) _ _
                    (ND_EqI _ _ _ _ _ _ HD1 (has_type_nat_tally 8 G1 ltac:(solve_ctx)))
                    (ipv_eq_trans _ _ _ _ _ _ Hnu1 Hnu2)) as Hmu_eq.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn_pm | exact Hnc] |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hmu_eq | exact Hs5].
    + set (ExR := FmBExistsSub sA2 (TySum sA1 sA2) u
                    (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0)))).
      assert (HwExR : wf_fm G ExR)
        by (eapply wf_fm_BExistsSub; [exact HsA2 | exact Hu | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [exact HsA1 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExR :: Delta) sA2 (TySum sA1 sA2) u
                (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))) Goal
                HwGoal Hu (ND_Hyp _ _ G (ExR :: Delta) ExR Hctx (Forall_cons _ HwExR HDel) (or_introl eq_refl))).
      set (G1 := sA2 :: G).
      set (D1 := FmSub sA2 (TySum sA1 sA2) (TmVar 0) (tm_shift u) ::
                 FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0)) ::
                 map fm_shift (ExR :: Delta)).
      assert (Hv2 : has_type G1 (TmVar 0) sA2) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; [exact Hv2 | apply has_type_weaken; auto] |].
        constructor; [apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; auto] |].
        apply Forall_map_fm_shift; [exact HsA2 | constructor; auto]. }
      set (bs' := map (tm_ren (up_ren S)) bs).
      assert (Hbs' : has_type_branches G1 alphas cs bs') by (apply has_type_branches_weaken; auto).
      unfold Goal, fm_shift; cbn [fm_ren];
        rewrite tm_ren_Norm, (penc_map_ren (TySum K1 K2) k u bs S ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity));
        fold bs';
        change (tm_ren S (TmMul (nat_tally 8) (TmNorm u)))
          with (TmMul (tm_ren S (nat_tally 8)) (TmNorm (tm_shift u)));
        rewrite tm_ren_nat_tally.
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hsub_v2 : muIPV_nd G1 D1 (FmSub sA2 (TySum sA1 sA2) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hf_pm : has_type (TySum sA1 sA2 :: G1)
                        (penc_map (TySum K1 K2) k (TmVar 0) (map (tm_ren (up_ren S)) bs')) TyW2)
        by (apply (has_type_penc_map (TySum K1 K2) _ alphas _ _ ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity) Halp
                     (has_type_branches_weaken G1 (TySum sA1 sA2) alphas cs bs' ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs')
                     (T_Var (TySum sA1 sA2 :: G1) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl))).
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) TyW2 _ _ _ Hf_pm Heq_u) as Hc_pm.
      unfold tm_subst0 in Hc_pm at 1 2;
        rewrite !(penc_map_subst (TySum K1 K2) k (TmVar 0) _ _ ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity)) in Hc_pm.
      assert (Hbs_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs') = bs').
      { intro w; rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
          apply tm_subst_ext; intros [|x]; reflexivity. }
      rewrite !Hbs_sub in Hc_pm;
        change (tm_subst (scons (tm_shift u) TmVar) (TmVar 0)) with (tm_shift u) in Hc_pm;
        change (tm_subst (scons (TmInr sA1 sA2 (TmVar 0)) TmVar) (TmVar 0)) with (TmInr sA1 sA2 (TmVar 0)) in Hc_pm.
      assert (Hd5 : muIPV_nd G1 D1
                      (FmEq (TySum sW1 sW2)
                        (TmMap (TySum K1 K2) (TmInr sA1 sA2 (TmVar 0)) bs')
                        (TmInr sW1 sW2 (TmMap K2 (TmVar 0) bs'))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumR Intuitionistic G1 K1 K2 alphas cs bs' (TmVar 0) ltac:(solve_ctx) Hwf1 Hwf2 Halp Hcs Hlen_cs Hbs' Hv2)]).
      set (PSum := penc_k k (TySum K1 K2)).
      assert (HPSum : has_type (TySum sW1 sW2 :: G1) PSum TyW2)
        by (apply closed1_weaken_ctx; [solve_closed | solve_ctx | apply (has_type_penc_k (TySum K1 K2) k ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity))]).
      pose proof (ipv_eq_cong G1 D1 (TySum sW1 sW2) TyW2 PSum _ _ HPSum Hd5) as Hc_d5.
      assert (Hbeta_case : muIPV_nd G1 D1
                             (FmEq TyW2
                               (tm_subst0 (TmInr sW1 sW2 (TmMap K2 (TmVar 0) bs')) PSum)
                               (TmCons TyTwo TmTrue (penc_map K2 k (TmVar 0) bs')))).
      { unfold PSum; simpl penc_k.
        set (m2 := TmMap K2 (TmVar 0) bs').
        assert (Hm2 : has_type G1 m2 sW2)
          by (apply (T_Map G1 K2 alphas cs (TmVar 0) bs' ltac:(solve_ctx) Hwf2 Halp Hcs Hlen_cs Hv2 Hbs')).
        assert (HP1 : has_type [sW1] (penc_k k K1) TyW2) by (apply has_type_penc_k; exact Hwf1).
        assert (HP2 : has_type [sW2] (penc_k k K2) TyW2) by (apply has_type_penc_k; exact Hwf2).
        unfold tm_subst0 at 1; cbn [tm_subst scons].
        assert (Hcl1 : tm_subst (up_tm (scons (TmInr sW1 sW2 m2) TmVar)) (TmCons TyTwo TmFalse (penc_k k K1)) =
                       TmCons TyTwo TmFalse (penc_k k K1))
          by (unfold TmCons; cbn [tm_subst]; do 3 f_equal; exact (closed1_subst_up sW1 TyW2 _ _ HP1)).
        assert (Hcl2 : tm_subst (up_tm (scons (TmInr sW1 sW2 m2) TmVar)) (TmCons TyTwo TmTrue (penc_k k K2)) =
                       TmCons TyTwo TmTrue (penc_k k K2))
          by (unfold TmCons; cbn [tm_subst]; do 3 f_equal; exact (closed1_subst_up sW2 TyW2 _ _ HP2)).
        rewrite Hcl1, Hcl2.
        pose proof (Ax_D3_BetaR Intuitionistic G1 sW1 sW2 TyW2 m2
                      (TmCons TyTwo TmFalse (penc_k k K1))
                      (TmCons TyTwo TmTrue (penc_k k K2))
                      HsW1 Hm2
                      (has_type_Cons (sW1 :: G1) TyTwo _ _ (has_type_False (sW1 :: G1) ltac:(solve_ctx)) (closed1_weaken_ctx sW1 TyW2 _ G1 HsW1 ltac:(solve_ctx) HP1))
                      (has_type_Cons (sW2 :: G1) TyTwo _ _ (has_type_True (sW2 :: G1) ltac:(solve_ctx)) (closed1_weaken_ctx sW2 TyW2 _ G1 HsW2 ltac:(solve_ctx) HP2))) as Hax.
        assert (Hrhs : tm_subst0 m2 (TmCons TyTwo TmTrue (penc_k k K2)) =
                       TmCons TyTwo TmTrue (penc_map K2 k (TmVar 0) bs')).
        { unfold tm_subst0, penc_map, TmCons; cbn [tm_subst]; do 3 f_equal;
            exact (closed1_subst0_subst sW2 TyW2 (penc_k k K2) (TmVar 0) (scons m2 TmVar) HP2). }
        rewrite Hrhs in Hax; apply ND_Ax; [exact HD1 | exact Hax]. }
      assert (Hpm_eq : muIPV_nd G1 D1
                         (FmEq TyW2
                           (penc_map (TySum K1 K2) k (tm_shift u) bs')
                           (TmCons TyTwo TmTrue (penc_map K2 k (TmVar 0) bs'))))
        by (eapply ipv_eq_trans; [exact Hc_pm | eapply ipv_eq_trans; [exact Hc_d5 | exact Hbeta_case]]).
      assert (HIH2 : muIPV_nd G1 D1
                       (FmSub TyN1 TyN1 (TmNorm (penc_map K2 k (TmVar 0) bs'))
                                        (TmMul (nat_tally 8) (TmNorm (TmVar 0))))).
      { apply (IH2 G1 D1 alphas bs' (TmVar 0) Hwf2 Halp HD1 Hbs' Hv2).
        intros j aj bj' Eaj Ebj'.
        unfold bs' in Ebj'; rewrite nth_error_map in Ebj'.
        destruct (nth_error bs j) as [bj|] eqn:Ebj; simpl in Ebj'; [inversion Ebj'; subst | discriminate].
        exact (lift_branch_norm8_hyp G Delta D1 aj sA2 (TySum sA1 sA2) sA2 u (TmVar 0) bj
                 (forallb_closed_nth _ _ _ Halp Eaj) HsA2 HDel HD1
                 (fun p Hp => or_intror (or_intror (or_intror Hp)))
                 Hu Hv2 Hsub_v2 (Hbr j aj bj Eaj Ebj)). }
      assert (Hpm2_t : has_type G1 (penc_map K2 k (TmVar 0) bs') TyW2)
        by (apply (has_type_penc_map K2 G1 alphas bs' (TmVar 0) Hwf2 Halp Hbs' Hv2)).
      pose proof (norm_cons_bit_eq_nd G1 D1 TmTrue _ HD1 (or_intror eq_refl) Hpm2_t) as Hnc.
      pose proof (s5_le_mul8_succ_nd G1 D1 _ _ HD1 (T_Norm _ _ _ Hpm2_t) (T_Norm _ _ _ Hv2) HIH2) as Hs5.
      assert (Hf_n1 : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 TyW2 TyN1 _ _ _ Hf_n1 Hpm_eq) as Hn_pm; unfold tm_subst0 in Hn_pm at 1 2; simpl in Hn_pm.
      assert (Hf_n2 : has_type (TySum sA1 sA2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) TyN1 _ _ _ Hf_n2 Heq_u) as Hnu1; unfold tm_subst0 in Hnu1; simpl in Hnu1.
      assert (Hnu2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmInr sA1 sA2 (TmVar 0))) (TmSucc (TmNorm (TmVar 0)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Inr Intuitionistic G1 sA1 sA2 (TmVar 0) HsA1 Hv2)]).
      pose proof (ipv_mul_cong_nd G1 D1 (nat_tally 8) (nat_tally 8) _ _
                    (ND_EqI _ _ _ _ _ _ HD1 (has_type_nat_tally 8 G1 ltac:(solve_ctx)))
                    (ipv_eq_trans _ _ _ _ _ _ Hnu1 Hnu2)) as Hmu_eq.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn_pm | exact Hnc] |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hmu_eq | exact Hs5].
  - (* TyProd K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (k := length alphas); set (cs := repeat TyW2 k).
    assert (Hcs : forallb is_closed cs = true) by apply forallb_closed_repeat_W2.
    assert (Hlen_cs : length alphas = length cs) by (unfold cs, k; symmetry; apply repeat_length).
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    set (sW1 := ty_inst cs K1);     set (sW2 := ty_inst cs K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    assert (HsW1 : is_closed sW1 = true) by (apply is_closed_inst_repeat_W2; exact Hwf1).
    assert (HsW2 : is_closed sW2 = true) by (apply is_closed_inst_repeat_W2; exact Hwf2).
    change (ty_inst alphas (TyProd K1 K2)) with (TyProd sA1 sA2) in Hu.
    assert (Hu1 : has_type G (TmFst u) sA1) by (eapply T_Fst; exact Hu).
    assert (Hu2 : has_type G (TmSnd u) sA2) by (eapply T_Snd; exact Hu).
    assert (Heta : muIPV_nd G Delta (FmEq (TyProd sA1 sA2) u (TmPair (TmFst u) (TmSnd u))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G sA1 sA2 u Hu)]).
    assert (Hf_m : has_type (TyProd sA1 sA2 :: G)
                     (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs)) (TyProd sW1 sW2)).
    { change (TyProd sW1 sW2) with (ty_inst cs (TyProd K1 K2)).
      apply (T_Map (TyProd sA1 sA2 :: G) (TyProd K1 K2) alphas cs (TmVar 0) _ ltac:(solve_ctx)
               ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity) Halp Hcs Hlen_cs
               (T_Var (TyProd sA1 sA2 :: G) 0 (TyProd sA1 sA2) ltac:(solve_ctx) eq_refl)
               (has_type_branches_weaken G (TyProd sA1 sA2) alphas cs bs Hctx ltac:(solve_closed) Halp Hbs)). }
    pose proof (ipv_eq_cong G Delta (TyProd sA1 sA2) (TyProd sW1 sW2) _ _ _ Hf_m Heta) as Hcm.
    assert (Hsub_m : forall w,
      tm_subst0 w (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs)) = TmMap (TyProd K1 K2) w bs).
    { intro w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
      rewrite map_map; transitivity (map (fun x => x) bs); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
        apply tm_subst_ext; intros [|x]; reflexivity. }
    rewrite !Hsub_m in Hcm.
    assert (Hd5 : muIPV_nd G Delta
                    (FmEq (TyProd sW1 sW2)
                      (TmMap (TyProd K1 K2) (TmPair (TmFst u) (TmSnd u)) bs)
                      (TmPair (TmMap K1 (TmFst u) bs) (TmMap K2 (TmSnd u) bs))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Prod Intuitionistic G K1 K2 alphas cs bs _ _ Hctx Hwf1 Hwf2 Halp Hcs Hlen_cs Hbs Hu1 Hu2)]).
    set (m1 := TmMap K1 (TmFst u) bs); set (m2 := TmMap K2 (TmSnd u) bs).
    assert (Hm1 : has_type G m1 sW1) by (apply (T_Map G K1 alphas cs (TmFst u) bs Hctx Hwf1 Halp Hcs Hlen_cs Hu1 Hbs)).
    assert (Hm2 : has_type G m2 sW2) by (apply (T_Map G K2 alphas cs (TmSnd u) bs Hctx Hwf2 Halp Hcs Hlen_cs Hu2 Hbs)).
    set (PProd := penc_k k (TyProd K1 K2)).
    assert (HPProd : has_type (TyProd sW1 sW2 :: G) PProd TyW2)
      by (apply closed1_weaken_ctx; [solve_closed | solve_ctx | apply (has_type_penc_k (TyProd K1 K2) k ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity))]).
    pose proof (ipv_eq_cong G Delta (TyProd sW1 sW2) TyW2 PProd _ _ HPProd (ipv_eq_trans _ _ _ _ _ _ Hcm Hd5)) as Hcp.
    assert (HP1 : has_type [sW1] (penc_k k K1) TyW2) by (apply has_type_penc_k; exact Hwf1).
    assert (HP2 : has_type [sW2] (penc_k k K2) TyW2) by (apply has_type_penc_k; exact Hwf2).
    assert (Hp_red : muIPV_nd G Delta
                       (FmEq TyW2
                         (tm_subst0 (TmPair m1 m2) PProd)
                         (TmCons TyTwo TmFalse (TmApp TyTwo (penc_map K1 k (TmFst u) bs) (penc_map K2 k (TmSnd u) bs))))).
    { assert (Heq_lhs : tm_subst0 (TmPair m1 m2) PProd =
        TmCons TyTwo TmFalse
          (TmApp TyTwo (tm_subst0 (TmFst (TmPair m1 m2)) (penc_k k K1))
                       (tm_subst0 (TmSnd (TmPair m1 m2)) (penc_k k K2)))).
      { unfold PProd; simpl penc_k; unfold tm_subst0 at 1; unfold TmCons; cbn [tm_subst]; do 3 f_equal.
        rewrite tm_subst_App; f_equal;
          [ exact (closed1_subst0_subst sW1 TyW2 (penc_k k K1) (TmFst (TmVar 0)) (scons (TmPair m1 m2) TmVar) HP1)
          | exact (closed1_subst0_subst sW2 TyW2 (penc_k k K2) (TmSnd (TmVar 0)) (scons (TmPair m1 m2) TmVar) HP2) ]. }
      rewrite Heq_lhs.
      assert (Hf1 : muIPV_nd G Delta (FmEq sW1 (TmFst (TmPair m1 m2)) m1))
        by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G sW1 sW2 m1 m2 Hm1 Hm2)]).
      assert (Hf2 : muIPV_nd G Delta (FmEq sW2 (TmSnd (TmPair m1 m2)) m2))
        by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G sW1 sW2 m1 m2 Hm1 Hm2)]).
      pose proof (ipv_eq_cong G Delta sW1 TyW2 (penc_k k K1) _ _ (closed1_weaken_ctx _ _ _ _ HsW1 Hctx HP1) Hf1) as Hc1.
      pose proof (ipv_eq_cong G Delta sW2 TyW2 (penc_k k K2) _ _ (closed1_weaken_ctx _ _ _ _ HsW2 Hctx HP2) Hf2) as Hc2.
      apply ipv_cons_cong_nd; [apply ND_EqI; [exact HDel | apply has_type_False; exact Hctx] |].
      apply ipv_app_cong_nd; [reflexivity | exact Hc1 | exact Hc2]. }
    assert (Hpm_eq : muIPV_nd G Delta
                       (FmEq TyW2
                         (penc_map (TyProd K1 K2) k u bs)
                         (TmCons TyTwo TmFalse (TmApp TyTwo (penc_map K1 k (TmFst u) bs) (penc_map K2 k (TmSnd u) bs)))))
      by (eapply ipv_eq_trans; [exact Hcp | exact Hp_red]).
    assert (HIH1 : muIPV_nd G Delta
                     (FmSub TyN1 TyN1 (TmNorm (penc_map K1 k (TmFst u) bs))
                                      (TmMul (nat_tally 8) (TmNorm (TmFst u))))).
    { apply (IH1 G Delta alphas bs (TmFst u) Hwf1 Halp HDel Hbs Hu1).
      intros j aj bj Eaj Ebj.
      exact (lift_branch_norm8_same_ctx G Delta Delta aj (TyProd sA1 sA2) sA1 u (TmFst u) bj
               (forallb_closed_nth _ _ _ Halp Eaj) HDel HDel (fun p Hp => Hp)
               Hu Hu1 (fst_sub_nd _ _ _ _ _ HDel Hu) (Hbr j aj bj Eaj Ebj)). }
    assert (HIH2 : muIPV_nd G Delta
                     (FmSub TyN1 TyN1 (TmNorm (penc_map K2 k (TmSnd u) bs))
                                      (TmMul (nat_tally 8) (TmNorm (TmSnd u))))).
    { apply (IH2 G Delta alphas bs (TmSnd u) Hwf2 Halp HDel Hbs Hu2).
      intros j aj bj Eaj Ebj.
      exact (lift_branch_norm8_same_ctx G Delta Delta aj (TyProd sA1 sA2) sA2 u (TmSnd u) bj
               (forallb_closed_nth _ _ _ Halp Eaj) HDel HDel (fun p Hp => Hp)
               Hu Hu2 (snd_sub_nd _ _ _ _ _ HDel Hu) (Hbr j aj bj Eaj Ebj)). }
    set (e1 := penc_map K1 k (TmFst u) bs); set (e2 := penc_map K2 k (TmSnd u) bs).
    assert (He1 : has_type G e1 TyW2) by (apply (has_type_penc_map K1 G alphas bs (TmFst u) Hwf1 Halp Hbs Hu1)).
    assert (He2 : has_type G e2 TyW2) by (apply (has_type_penc_map K2 G alphas bs (TmSnd u) Hwf2 Halp Hbs Hu2)).
    pose proof (ipv_inst2 G Delta TyW2 TyW2 e1 e2 _ HDel He1 He2 (app_norm_le_prv TyTwo eq_refl)) as Happ_le.
    cbn [fm_subst] in Happ_le; rewrite !tm_subst_Norm, !tm_subst_Add, tm_subst_App in Happ_le; cbn [tm_subst scons] in Happ_le.
    pose proof (ipv_add_le_mono_nd G Delta _ _ _ _ HIH1 HIH2) as Hadd_le.
    pose proof (mul8_add_eq_nd G Delta (TmNorm (TmFst u)) (TmNorm (TmSnd u)) HDel (T_Norm _ _ _ Hu1) (T_Norm _ _ _ Hu2)) as Hmd.
    assert (Happ_mul8 : muIPV_nd G Delta
                          (FmSub TyN1 TyN1 (TmNorm (TmApp TyTwo e1 e2))
                                           (TmMul (nat_tally 8) (TmAdd (TmNorm (TmFst u)) (TmNorm (TmSnd u))))))
      by (eapply ipv_sub_trans; [exact Happ_le | eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hmd | exact Hadd_le]]).
    pose proof (s5_le_mul8_succ_nd G Delta _ _ HDel
                  (T_Norm _ _ _ (has_type_App G TyTwo e1 e2 eq_refl He1 He2))
                  (T_Add _ _ _ (T_Norm _ _ _ Hu1) (T_Norm _ _ _ Hu2)) Happ_mul8) as Hs5.
    pose proof (norm_cons_bit_eq_nd G Delta TmFalse (TmApp TyTwo e1 e2) HDel (or_introl eq_refl)
                  (has_type_App G TyTwo e1 e2 eq_refl He1 He2)) as Hnc.
    assert (Hf_n1 : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta TyW2 TyN1 _ _ _ Hf_n1 Hpm_eq) as Hn_pm; unfold tm_subst0 in Hn_pm at 1 2; simpl in Hn_pm.
    assert (Hf_n2 : has_type (TyProd sA1 sA2 :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta (TyProd sA1 sA2) TyN1 _ _ _ Hf_n2 Heta) as Hnu1; unfold tm_subst0 in Hnu1; simpl in Hnu1.
    assert (Hnu2 : muIPV_nd G Delta
                     (FmEq TyN1 (TmNorm (TmPair (TmFst u) (TmSnd u)))
                                (TmSucc (TmAdd (TmNorm (TmFst u)) (TmNorm (TmSnd u))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G sA1 sA2 _ _ Hu1 Hu2)]).
    pose proof (ipv_mul_cong_nd G Delta (nat_tally 8) (nat_tally 8) _ _
                  (ND_EqI _ _ _ _ _ _ HDel (has_type_nat_tally 8 G Hctx))
                  (ipv_eq_trans _ _ _ _ _ _ Hnu1 Hnu2)) as Hmu_eq.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn_pm | exact Hnc] |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hmu_eq | exact Hs5].
  - (* TyMu H *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf.
    set (k := length alphas); set (cs := repeat TyW2 k).
    assert (Hcs : forallb is_closed cs = true) by apply forallb_closed_repeat_W2.
    assert (Hlen_cs : length alphas = length cs) by (unfold cs, k; symmetry; apply repeat_length).
    set (F_A := ty_subst (up_ty (list_ty_subst alphas)) H).
    set (F_W := ty_subst (up_ty (list_ty_subst cs)) H).
    set (muA := TyMu F_A); set (muW := TyMu F_W).
    assert (HcMuA : is_closed muA = true)
      by (change muA with (ty_inst alphas (TyMu H)); apply is_closed_inst; [simpl; exact Hwf | exact Halp]).
    assert (HcMuW : is_closed muW = true)
      by (exact (is_closed_inst_repeat_W2 k (TyMu H) Hwf)).
    (* Substep A: Prove unconditional beta-unfolding of penc_k k (TyMu H) on muW via iter_monotone_beta_nd *)
    assert (Hbeta_muW : forall G0 Delta0 w0,
      Forall (wf_fm G0) Delta0 ->
      has_type G0 w0 (unfold_mu F_W) ->
      muIPV_nd G0 Delta0
        (FmEq TyW2
          (tm_subst0 (TmIn F_W w0) (penc_k k (TyMu H)))
          (TmCons TyTwo TmTrue
            (tm_subst0 (TmMap F_W w0 [penc_k k (TyMu H)]) (penc_k (S k) H))))).
    { intros G0 Delta0 w0 HDel0 Hw0.
      set (step := TmCons TyTwo TmTrue (penc_k (S k) H)).
      assert (Hstep_t : has_type [ty_subst0 TyW2 F_W] step TyW2).
      { unfold step; apply has_type_Cons;
          [ apply has_type_True; apply wf_ctx_cons; [apply is_closed_subst0; [reflexivity | exact HcMuW] | reflexivity]
          | unfold F_W, cs; rewrite ty_subst0_W2_up_repeat; apply has_type_penc_k; exact Hwf ]. }
      assert (HB_t : has_type [muW] enc_mu_bound TyN1)
        by (apply has_type_enc_mu_bound; [exact HcMuW | reflexivity]).
      assert (HB_sub : forall t, tm_subst0 t enc_mu_bound = TmMul (nat_tally 8) (TmNorm t)).
      { intro t; unfold enc_mu_bound, tm_subst0; cbn [tm_subst scons]; rewrite tm_subst_nat_tally; reflexivity. }
      pose proof (iter_monotone_beta_nd F_W TyW2 step enc_mu_bound HcMuW eq_refl Hstep_t HB_t) as Himb.
      assert (Hit : muIPV_nd G0 Delta0
        (FmEq TyW2
          (TmIter F_W TyW2 (TmIn F_W w0) step (tm_subst0 (TmIn F_W w0) enc_mu_bound))
          (tm_subst0 (TmMap F_W w0 [TmIter F_W TyW2 (TmVar 0) step (tm_subst0 (TmVar 0) enc_mu_bound)]) step))).
      { apply Himb; [| | exact HDel0 | exact Hw0].
        - intros Gm Dm w1 w2 HDm Hw1 Hw2 Hsub12.
          rewrite !HB_sub; apply mul8_mono_nd; [exact HDm | eapply T_Norm; exact Hw1 | eapply T_Norm; exact Hw2 | eapply ipv_norm_mono; exact Hsub12].
        - intros Gs Ds vs gs HDs Hvs Hgs Hg_le.
          pose proof (has_type_wf_ctx _ _ _ Hvs) as Hctxs.
          rewrite HB_sub in Hg_le; rewrite HB_sub.
          pose proof (unfold_mu_cons_ty_inst cs H ltac:(unfold cs, k; rewrite repeat_length; exact Hwf) Hcs) as HunfW.
          change (ty_inst cs (TyMu H)) with muW in HunfW; fold F_W in HunfW.
          assert (Hvs' : has_type Gs vs (ty_inst (muW :: cs) H)) by (rewrite <- HunfW; exact Hvs).
          pose proof (map_subst_closed_nd H Gs Ds [muW] [TyW2] cs [gs] vs
                        ltac:(simpl; unfold cs, k; rewrite repeat_length; exact Hwf)
                        ltac:(simpl; rewrite HcMuW; reflexivity) eq_refl Hcs eq_refl HDs
                        (TB_Cons Gs muW TyW2 gs [] [] [] Hgs (TB_Nil Gs)) Hvs') as Hmsc.
          simpl app in Hmsc; fold F_W in Hmsc.
          assert (HP_H : has_type [ty_inst (repeat TyW2 (S k)) H] (penc_k (S k) H) TyW2)
            by (apply has_type_penc_k; exact Hwf).
          assert (Hf_st : has_type (ty_inst (repeat TyW2 (S k)) H :: Gs) step TyW2).
          { unfold step; apply has_type_Cons;
              [ apply has_type_True; apply wf_ctx_cons; [apply is_closed_inst_repeat_W2; exact Hwf | exact Hctxs]
              | apply closed1_weaken_ctx; [apply is_closed_inst_repeat_W2; exact Hwf | exact Hctxs | exact HP_H] ]. }
          pose proof (ipv_eq_cong Gs Ds (ty_inst (repeat TyW2 (S k)) H) TyW2 step _ _ Hf_st Hmsc) as Hcst.
          assert (Hst_sub : forall t, tm_subst0 t step = TmCons TyTwo TmTrue (tm_subst0 t (penc_k (S k) H))).
          { intro t; unfold step, tm_subst0 at 1; unfold TmCons; cbn [tm_subst]; do 3 f_equal;
              exact (closed1_subst0_subst _ _ (penc_k (S k) H) (TmVar 0) (scons t TmVar) HP_H). }
          rewrite (Hst_sub (TmMap H vs (gs :: id_branches cs))) in Hcst.
          assert (Hbr_H : has_type_branches Gs (muW :: cs) (repeat TyW2 (S k)) (gs :: id_branches cs))
            by (apply TB_Cons; [exact Hgs | apply has_type_id_branches; [exact Hctxs | exact Hcs]]).
          assert (HIH_s : muIPV_nd Gs Ds
            (FmSub TyN1 TyN1
              (TmNorm (penc_map H (S k) vs (gs :: id_branches cs)))
              (TmMul (nat_tally 8) (TmNorm vs)))).
          { replace (S k) with (length (muW :: cs)) by (unfold cs, k; simpl; rewrite repeat_length; reflexivity).
            apply (IHH Gs Ds (muW :: cs) (gs :: id_branches cs) vs
                     ltac:(unfold cs, k; simpl; rewrite repeat_length; exact Hwf)
                     ltac:(simpl; rewrite HcMuW, Hcs; reflexivity) HDs
                     ltac:(unfold cs, k; simpl; rewrite repeat_length; exact Hbr_H) Hvs').
            intros [|j] aj bj Eaj Ebj; simpl in *.
            - inversion Eaj; inversion Ebj; subst aj bj; rewrite <- HunfW; exact Hg_le.
            - assert (Hlt : j < k)
                by (rewrite <- (repeat_length TyW2 k); apply nth_error_Some; unfold cs in Eaj; rewrite Eaj; discriminate).
              pose proof (nth_error_repeat_W2 k j Hlt) as Ecj.
              unfold cs in Eaj; rewrite Ecj in Eaj; inversion Eaj; subst aj.
              pose proof (nth_error_id_branches cs j TyW2 Ecj) as Eij.
              rewrite Eij in Ebj; inversion Ebj; subst bj.
              set (G1s := TyW2 :: Gs).
              set (D1s := FmSub TyW2 (ty_inst (muW :: cs) H) (TmVar 0) (tm_shift vs) :: map fm_shift Ds).
              assert (HD1s : Forall (wf_fm G1s) D1s).
              { unfold D1s; constructor;
                  [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]
                  | apply Forall_map_fm_shift; [reflexivity | exact HDs] ]. }
              apply id_le_mul8_nd; [exact HD1s | eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]]. }
          assert (Hpm_s : has_type Gs (penc_map H (S k) vs (gs :: id_branches cs)) TyW2).
          { replace (S k) with (length (muW :: cs)) by (unfold cs, k; simpl; rewrite repeat_length; reflexivity).
            apply (has_type_penc_map H Gs (muW :: cs) (gs :: id_branches cs) vs
                     ltac:(unfold cs, k; simpl; rewrite repeat_length; exact Hwf)
                     ltac:(simpl; rewrite HcMuW, Hcs; reflexivity)
                     ltac:(unfold cs, k; simpl; rewrite repeat_length; exact Hbr_H) Hvs'). }
          pose proof (norm_cons_bit_eq_nd Gs Ds TmTrue _ HDs (or_intror eq_refl) Hpm_s) as Hnc.
          pose proof (s5_le_mul8_succ_nd Gs Ds _ _ HDs (T_Norm _ _ _ Hpm_s) (T_Norm _ _ _ Hvs) HIH_s) as Hs5.
          assert (Hn_in : muIPV_nd Gs Ds (FmEq TyN1 (TmNorm (TmIn F_W vs)) (TmSucc (TmNorm vs))))
            by (apply ND_Ax; [exact HDs | apply (Ax_N2_In Intuitionistic Gs F_W vs HcMuW Hvs)]).
          pose proof (ipv_mul_cong_nd Gs Ds (nat_tally 8) (nat_tally 8) _ _
                        (ND_EqI _ _ _ _ _ _ HDs (has_type_nat_tally 8 Gs Hctxs)) Hn_in) as Hmin.
          assert (Hf_ns : has_type (TyW2 :: Gs) (TmNorm (TmVar 0)) TyN1)
            by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
          pose proof (ipv_eq_cong Gs Ds TyW2 TyN1 _ _ _ Hf_ns Hcst) as Hncst; unfold tm_subst0 in Hncst at 1 2; simpl in Hncst.
          unfold penc_map in Hnc, Hs5.
          eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hncst | exact Hnc] |].
          eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hmin | exact Hs5]. }
      (* Rewrite LHS and RHS of Hit to match penc_k k (TyMu H) *)
      assert (Heq_lhs : tm_subst0 (TmIn F_W w0) (penc_k k (TyMu H)) =
                        TmIter F_W TyW2 (TmIn F_W w0) step (tm_subst0 (TmIn F_W w0) enc_mu_bound)).
      { simpl penc_k; fold F_W step; unfold tm_subst0 at 1; cbn [tm_subst scons]; f_equal.
        exact (closed1_subst_up _ _ step _ Hstep_t). }
      assert (Heq_p0 : TmIter F_W TyW2 (TmVar 0) step (tm_subst0 (TmVar 0) enc_mu_bound) =
                       penc_k k (TyMu H)).
      { rewrite HB_sub; reflexivity. }
      assert (Heq_rhs : tm_subst0 (TmMap F_W w0 [penc_k k (TyMu H)]) step =
                        TmCons TyTwo TmTrue (tm_subst0 (TmMap F_W w0 [penc_k k (TyMu H)]) (penc_k (S k) H))).
      { unfold step, tm_subst0 at 1; unfold TmCons; cbn [tm_subst]; do 3 f_equal. }
      rewrite Heq_p0, Heq_rhs in Hit; rewrite Heq_lhs; exact Hit. }
    (* Substep B: Run SubInd on w <= u : muA to prove ||penc_map (TyMu H) k w bs|| <= 8 * ||w|| *)
    change (ty_inst alphas (TyMu H)) with muA in Hu.
    set (bs1 := map (tm_ren (up_ren S)) bs).
    assert (Hbs1 : has_type_branches (muA :: G) alphas cs bs1) by (apply has_type_branches_weaken; auto).
    set (phi := FmSub TyN1 TyN1
                  (TmNorm (penc_map (TyMu H) k (TmVar 0) bs1))
                  (TmMul (nat_tally 8) (TmNorm (TmVar 0)))).
    assert (HwPhi : wf_fm (muA :: G) phi).
    { apply WF_Sub.
      - eapply T_Norm; apply (has_type_penc_map (TyMu H) (muA :: G) alphas bs1 (TmVar 0)
                                Hwf Halp Hbs1 (T_Var (muA :: G) 0 muA ltac:(solve_ctx) eq_refl)).
      - apply T_Mul; [apply has_type_nat_tally; solve_ctx | eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]]. }
    assert (Hax_ind : muIPV_nd G Delta (SubInd_fm Intuitionistic muA muA u phi))
      by (apply ND_Ax; [exact HDel | apply (Ax_SubInd Intuitionistic G muA muA u phi HcMuA Hu HwPhi (D0_Sub _ _ _ _))]).
    assert (Hall : muIPV_nd G Delta (FmBForallSub muA muA u phi)).
    { eapply ND_ImpE; [exact Hax_ind |].
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact HcMuA | exact Hu | exact HDel |].
      set (G1 := muA :: G).
      assert (Hw : has_type G1 (TmVar 0) muA) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F_A)) by (apply T_Out; exact Hw).
      set (IH_ante := ind_hyp_ante Intuitionistic muA phi).
      assert (HwIH : wf_fm G1 IH_ante).
      { simpl; eapply wf_fm_BForallSub; [exact HcMuA | exact Hout |].
        apply (wf_fm_ren G1 (muA :: G1) (up_ren S) phi HwPhi);
          [solve_ctx | intros [|x] a Hx; exact Hx]. }
      apply ND_ImpI; [exact HwIH |].
      set (D1 := IH_ante :: FmSub muA muA (TmVar 0) (tm_shift u) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [exact HwIH |].
        constructor; [apply WF_Sub; [exact Hw | apply has_type_weaken; auto] |].
        apply Forall_map_fm_shift; [exact HcMuA | exact HDel]. }
      assert (HIH : muIPV_nd G1 D1 IH_ante) by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hw_sub_u : muIPV_nd G1 D1 (FmSub muA muA (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Heta : muIPV_nd G1 D1 (FmEq muA (TmIn F_A (TmOut (TmVar 0))) (TmVar 0)))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Eta Intuitionistic G1 F_A (TmVar 0) Hw)]).
      assert (Hf_pm : has_type (muA :: G1)
                        (penc_map (TyMu H) k (TmVar 0) (map (tm_ren (up_ren S)) bs1)) TyW2)
        by (apply (has_type_penc_map (TyMu H) _ alphas _ _ Hwf Halp
                     (has_type_branches_weaken G1 muA alphas cs bs1 ltac:(solve_ctx) HcMuA Halp Hbs1)
                     (T_Var (muA :: G1) 0 muA ltac:(solve_ctx) eq_refl))).
      pose proof (ipv_eq_cong G1 D1 muA TyW2 _ _ _ Hf_pm (ipv_eq_sym _ _ _ _ _ Heta)) as Hc_eta.
      unfold tm_subst0 in Hc_eta at 1 2; rewrite !(penc_map_subst (TyMu H) k (TmVar 0) _ _ Hwf) in Hc_eta.
      assert (Hbs1_sub : forall t, map (tm_subst (up_tm (scons t TmVar))) (map (tm_ren (up_ren S)) bs1) = bs1).
      { intro t; rewrite map_map; transitivity (map (fun x => x) bs1); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
          apply tm_subst_ext; intros [|x]; reflexivity. }
      rewrite !Hbs1_sub in Hc_eta;
        change (tm_subst (scons (TmVar 0) TmVar) (TmVar 0)) with (TmVar 0) in Hc_eta;
        change (tm_subst (scons (TmIn F_A (TmOut (TmVar 0))) TmVar) (TmVar 0)) with (TmIn F_A (TmOut (TmVar 0))) in Hc_eta.
      pose proof (penc_map_mu_step_eq_nd H G1 D1 alphas bs1 (TmOut (TmVar 0))
                    Hwf Halp HD1 Hbs1 Hout Hbeta_muW) as Hstep_eq; fold k F_A in Hstep_eq.
      assert (Hpm_eq : muIPV_nd G1 D1
        (FmEq TyW2
          (penc_map (TyMu H) k (TmVar 0) bs1)
          (TmCons TyTwo TmTrue
            (penc_map H (S k) (TmOut (TmVar 0))
              (penc_map (TyMu H) k (TmVar 0) (map (tm_ren (up_ren S)) bs1) :: bs1)))))
        by (eapply ipv_eq_trans; [exact Hc_eta | exact Hstep_eq]).
      set (b0 := penc_map (TyMu H) k (TmVar 0) (map (tm_ren (up_ren S)) bs1)).
      assert (Hb0_t : has_type (muA :: G1) b0 TyW2) by exact Hf_pm.
      pose proof (unfold_mu_cons_ty_inst alphas H Hwf Halp) as HunfA;
        change (ty_inst alphas (TyMu H)) with muA in HunfA; fold F_A in HunfA.
      assert (Hout' : has_type G1 (TmOut (TmVar 0)) (ty_inst (muA :: alphas) H))
        by (rewrite <- HunfA; exact Hout).
      assert (Hbs_ext : has_type_branches G1 (muA :: alphas) (repeat TyW2 (S k)) (b0 :: bs1))
        by (apply TB_Cons; [exact Hb0_t | exact Hbs1]).
      assert (HIH_H : muIPV_nd G1 D1
        (FmSub TyN1 TyN1
          (TmNorm (penc_map H (S k) (TmOut (TmVar 0)) (b0 :: bs1)))
          (TmMul (nat_tally 8) (TmNorm (TmOut (TmVar 0)))))).
      { replace (S k) with (length (muA :: alphas)) by reflexivity.
        apply (IHH G1 D1 (muA :: alphas) (b0 :: bs1) (TmOut (TmVar 0))
                 Hwf ltac:(simpl; rewrite HcMuA, Halp; reflexivity) HD1 Hbs_ext Hout').
        intros [|j] aj bj Eaj Ebj; simpl in *.
        - inversion Eaj; inversion Ebj; subst aj bj; rewrite <- HunfA.
          set (G2 := muA :: G1).
          set (D2 := FmSub muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1).
          assert (HD2 : Forall (wf_fm G2) D2).
          { unfold D2; constructor;
              [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]
              | apply Forall_map_fm_shift; [exact HcMuA | exact HD1] ]. }
          assert (HIH_w : muIPV_nd G2 D2 (fm_shift IH_ante))
            by (apply ND_Hyp; [solve_ctx | exact HD2 | right; left; reflexivity]).
          unfold IH_ante in HIH_w; simpl in HIH_w.
          change (muIPV_nd G2 D2
                    (FmBForallSub muA (unfold_mu F_A) (tm_shift (TmOut (TmVar 0)))
                      (fm_ren (up_ren S) (fm_ren (up_ren S) phi)))) in HIH_w.
          pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                        G2 D2 muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                        (fm_ren (up_ren S) (fm_ren (up_ren S) phi))
                        (T_Var G2 0 muA ltac:(solve_ctx) eq_refl)
                        (has_type_weaken _ _ _ _ HcMuA Hout) HIH_w
                        (ND_Hyp _ _ G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))) as Hinst.
          rewrite fm_subst0_Var0_up_ren_S in Hinst.
          assert (Heq_p : fm_ren (up_ren S) phi =
            FmSub TyN1 TyN1 (TmNorm b0) (TmMul (nat_tally 8) (TmNorm (TmVar 0)))).
          { unfold phi, b0, bs1; cbn [fm_ren]; rewrite tm_ren_Norm, (penc_map_ren (TyMu H) k (TmVar 0) _ (up_ren S) Hwf), map_up_up_S_eq; reflexivity. }
          rewrite Heq_p in Hinst; exact Hinst.
        - unfold bs1 in Ebj; rewrite nth_error_map in Ebj.
          destruct (nth_error bs j) as [bj0|] eqn:Ebj0; simpl in Ebj; [inversion Ebj; subst bj | discriminate].
          rewrite <- HunfA.
          assert (Hout_sub_u : muIPV_nd G1 D1 (FmSub (unfold_mu F_A) muA (TmOut (TmVar 0)) (tm_shift u)))
            by (eapply ipv_sub_trans; [apply out_sub_nd; [exact HD1 | exact Hw] | exact Hw_sub_u]).
          exact (lift_branch_norm8_hyp G Delta D1 aj muA muA (unfold_mu F_A) u (TmOut (TmVar 0)) bj0
                   (forallb_closed_nth _ _ _ Halp Eaj) HcMuA HDel HD1
                   (fun p Hp => or_intror (or_intror Hp))
                   Hu Hout Hout_sub_u (Hbr j aj bj0 Eaj Ebj0)). }
      assert (Hpm_H : has_type G1 (penc_map H (S k) (TmOut (TmVar 0)) (b0 :: bs1)) TyW2)
        by (exact (has_type_penc_map H G1 (muA :: alphas) (b0 :: bs1) (TmOut (TmVar 0))
                     Hwf ltac:(simpl; rewrite HcMuA, Halp; reflexivity) Hbs_ext Hout')).
      pose proof (norm_cons_bit_eq_nd G1 D1 TmTrue _ HD1 (or_intror eq_refl) Hpm_H) as Hnc.
      pose proof (s5_le_mul8_succ_nd G1 D1 _ _ HD1 (T_Norm _ _ _ Hpm_H) (T_Norm _ _ _ Hout) HIH_H) as Hs5.
      assert (Hf_n1 : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 TyW2 TyN1 _ _ _ Hf_n1 Hpm_eq) as Hn_pm; unfold tm_subst0 in Hn_pm at 1 2; simpl in Hn_pm.
      assert (Hf_n2 : has_type (muA :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 muA TyN1 _ _ _ Hf_n2 (ipv_eq_sym _ _ _ _ _ Heta)) as Hnw1; unfold tm_subst0 in Hnw1; simpl in Hnw1.
      assert (Hnw2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmIn F_A (TmOut (TmVar 0)))) (TmSucc (TmNorm (TmOut (TmVar 0))))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_N2_In Intuitionistic G1 F_A (TmOut (TmVar 0)) HcMuA Hout)]).
      pose proof (ipv_mul_cong_nd G1 D1 (nat_tally 8) (nat_tally 8) _ _
                    (ND_EqI _ _ _ _ _ _ HD1 (has_type_nat_tally 8 G1 ltac:(solve_ctx)))
                    (ipv_eq_trans _ _ _ _ _ _ Hnw1 Hnw2)) as Hmu_eq.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn_pm | exact Hnc] |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hmu_eq | exact Hs5]. }
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta muA muA u u phi Hu Hu Hall
                  (sub_refl_nd muA G Delta u HcMuA HDel Hu)) as Hres.
    unfold phi, fm_subst0 in Hres; cbn [fm_subst] in Hres.
    rewrite !tm_subst_Norm, (penc_map_subst (TyMu H) k (TmVar 0) bs1 (scons u TmVar) Hwf) in Hres.
    change (tm_subst (scons u TmVar) (TmMul (nat_tally 8) (TmNorm (TmVar 0))))
      with (TmMul (tm_subst (scons u TmVar) (nat_tally 8)) (TmNorm u)) in Hres;
      rewrite tm_subst_nat_tally in Hres.
    assert (Hbs1_u : map (tm_subst (up_tm (scons u TmVar))) bs1 = bs).
    { unfold bs1; rewrite map_map; transitivity (map (fun x => x) bs); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
        apply tm_subst_ext; intros [|x]; reflexivity. }
    rewrite Hbs1_u in Hres; change (tm_subst (scons u TmVar) (TmVar 0)) with u in Hres; exact Hres.
Qed.

(** Lemma 4.4(a): Uniform linear norm bound [\|\mathsf{enc}_\sigma(x)\|_{\mathsf{W}_2} \sqsubseteq \underline{8} \otimes \|x\|_\sigma] in [\mu\mathsf{IPV}] *)
Theorem lemma_4_4_enc_norm_bound_prv : forall sigma,
  is_closed sigma = true ->
  muIPV_prv [sigma]
    (FmSub TyN1 TyN1
      (TmNorm (enc_ap sigma (TmVar 0)))
      (TmMul (nat_tally 8) (TmNorm (TmVar 0)))).
Proof.
  intros sigma Hs; apply ipv_to_prv.
  assert (Hx : has_type [sigma] (TmVar 0) sigma) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (Hinst : ty_inst [] sigma = sigma) by (apply ty_subst_closed; exact Hs).
  assert (Hx' : has_type [sigma] (TmVar 0) (ty_inst [] sigma)) by (rewrite Hinst; exact Hx).
  pose proof (penc_map_norm_le_nd sigma [sigma] [] [] [] (TmVar 0)
                Hs eq_refl (Forall_nil _) (TB_Nil [sigma]) Hx'
                (fun j aj bj Eaj _ => ltac:(destruct j; discriminate Eaj))) as Hpm.
  pose proof (map_closed_id_nd sigma [sigma] [] [] [] [] (TmVar 0)
                Hs eq_refl eq_refl eq_refl (Forall_nil _) (TB_Nil [sigma]) Hx) as Hmid.
  assert (Hf : has_type (sigma :: [sigma]) (TmNorm (enc_ap sigma (TmVar 0))) TyN1).
  { eapply T_Norm; apply has_type_enc_ap; [exact Hs | apply T_Var; [solve_ctx | reflexivity]]. }
  pose proof (ipv_eq_cong [sigma] [] sigma TyN1 _ _ _ Hf Hmid) as Hneq.
  unfold tm_subst0 in Hneq at 1 2; cbn [tm_subst] in Hneq.
  rewrite !(closed1_subst0_subst sigma TyW2 (enc_tm sigma) (TmVar 0) _ (has_type_enc_tm sigma Hs)) in Hneq.
  cbn [tm_subst scons] in Hneq.
  unfold penc_map in Hpm; change (penc_k 0 sigma) with (enc_tm sigma) in Hpm; fold (enc_ap sigma (TmMap sigma (TmVar 0) [])) in Hpm.
  eapply ipv_sub_eq_l; [exact Hneq | exact Hpm].
Qed.

(** Standalone unconditional [\beta]-rule for [\mathsf{penc\_k}\;k\;(\mu H)] and [\mathsf{penc\_map}\;(\mu H)] *)
Lemma penc_k_mu_beta_nd : forall H k G Delta w0,
  wf_ty (S k) H = true ->
  Forall (wf_fm G) Delta ->
  has_type G w0 (unfold_mu (ty_subst (up_ty (list_ty_subst (repeat TyW2 k))) H)) ->
  muIPV_nd G Delta
    (FmEq TyW2
      (tm_subst0 (TmIn (ty_subst (up_ty (list_ty_subst (repeat TyW2 k))) H) w0)
                 (penc_k k (TyMu H)))
      (TmCons TyTwo TmTrue
        (tm_subst0
          (TmMap (ty_subst (up_ty (list_ty_subst (repeat TyW2 k))) H)
                 w0 [penc_k k (TyMu H)])
          (penc_k (S k) H)))).
Proof.
  intros H k G Delta w0 Hwf HDel Hw0.
  set (cs := repeat TyW2 k).
  assert (Hcs : forallb is_closed cs = true) by apply forallb_closed_repeat_W2.
  set (F_W := ty_subst (up_ty (list_ty_subst cs)) H).
  set (muW := TyMu F_W).
  assert (HcMuW : is_closed muW = true) by (exact (is_closed_inst_repeat_W2 k (TyMu H) Hwf)).
  set (step := TmCons TyTwo TmTrue (penc_k (S k) H)).
  assert (Hstep_t : has_type [ty_subst0 TyW2 F_W] step TyW2).
  { unfold step; apply has_type_Cons;
      [ apply has_type_True; apply wf_ctx_cons; [apply is_closed_subst0; [reflexivity | exact HcMuW] | reflexivity]
      | unfold F_W, cs; rewrite ty_subst0_W2_up_repeat; apply has_type_penc_k; exact Hwf ]. }
  assert (HB_t : has_type [muW] enc_mu_bound TyN1)
    by (apply has_type_enc_mu_bound; [exact HcMuW | reflexivity]).
  assert (HB_sub : forall t, tm_subst0 t enc_mu_bound = TmMul (nat_tally 8) (TmNorm t))
    by (intro t; unfold enc_mu_bound, tm_subst0; cbn [tm_subst scons]; rewrite tm_subst_nat_tally; reflexivity).
  assert (Hit : muIPV_nd G Delta
    (FmEq TyW2
      (TmIter F_W TyW2 (TmIn F_W w0) step (tm_subst0 (TmIn F_W w0) enc_mu_bound))
      (tm_subst0 (TmMap F_W w0 [TmIter F_W TyW2 (TmVar 0) step (tm_subst0 (TmVar 0) enc_mu_bound)]) step))).
  { apply (iter_monotone_beta_nd F_W TyW2 step enc_mu_bound HcMuW eq_refl Hstep_t HB_t);
      [| | exact HDel | exact Hw0].
    - intros Gm Dm w1 w2 HDm Hw1 Hw2 Hsub12.
      rewrite !HB_sub; apply mul8_mono_nd; [exact HDm | eapply T_Norm; exact Hw1 | eapply T_Norm; exact Hw2 | eapply ipv_norm_mono; exact Hsub12].
    - intros Gs Ds vs gs HDs Hvs Hgs Hg_le.
      pose proof (has_type_wf_ctx _ _ _ Hvs) as Hctxs.
      rewrite HB_sub in Hg_le; rewrite HB_sub.
      pose proof (unfold_mu_cons_ty_inst cs H ltac:(unfold cs; rewrite repeat_length; exact Hwf) Hcs) as HunfW;
        change (ty_inst cs (TyMu H)) with muW in HunfW; fold F_W in HunfW.
      assert (Hvs' : has_type Gs vs (ty_inst (muW :: cs) H)) by (rewrite <- HunfW; exact Hvs).
      pose proof (map_subst_closed_nd H Gs Ds [muW] [TyW2] cs [gs] vs
                    ltac:(simpl; unfold cs; rewrite repeat_length; exact Hwf)
                    ltac:(simpl; rewrite HcMuW; reflexivity) eq_refl Hcs eq_refl HDs
                    (TB_Cons Gs muW TyW2 gs [] [] [] Hgs (TB_Nil Gs)) Hvs') as Hmsc.
      simpl app in Hmsc; fold F_W in Hmsc.
      assert (HP_H : has_type [ty_inst (repeat TyW2 (S k)) H] (penc_k (S k) H) TyW2)
        by (apply has_type_penc_k; exact Hwf).
      assert (Hf_st : has_type (ty_inst (repeat TyW2 (S k)) H :: Gs) step TyW2).
      { unfold step; apply has_type_Cons;
          [ apply has_type_True; apply wf_ctx_cons; [apply is_closed_inst_repeat_W2; exact Hwf | exact Hctxs]
          | apply closed1_weaken_ctx; [apply is_closed_inst_repeat_W2; exact Hwf | exact Hctxs | exact HP_H] ]. }
      pose proof (ipv_eq_cong Gs Ds (ty_inst (repeat TyW2 (S k)) H) TyW2 step _ _ Hf_st Hmsc) as Hcst.
      assert (Hst_sub : forall t, tm_subst0 t step = TmCons TyTwo TmTrue (tm_subst0 t (penc_k (S k) H))).
      { intro t; unfold step, tm_subst0 at 1; unfold TmCons; cbn [tm_subst]; do 3 f_equal;
          exact (closed1_subst0_subst _ _ (penc_k (S k) H) (TmVar 0) (scons t TmVar) HP_H). }
      rewrite (Hst_sub (TmMap H vs (gs :: id_branches cs))) in Hcst.
      assert (Hbr_H : has_type_branches Gs (muW :: cs) (repeat TyW2 (S k)) (gs :: id_branches cs))
        by (apply TB_Cons; [exact Hgs | apply has_type_id_branches; [exact Hctxs | exact Hcs]]).
      assert (HIH_s : muIPV_nd Gs Ds
        (FmSub TyN1 TyN1 (TmNorm (penc_map H (S k) vs (gs :: id_branches cs))) (TmMul (nat_tally 8) (TmNorm vs)))).
      { replace (S k) with (length (muW :: cs)) by (unfold cs; simpl; rewrite repeat_length; reflexivity).
        apply (penc_map_norm_le_nd H Gs Ds (muW :: cs) (gs :: id_branches cs) vs
                 ltac:(unfold cs; simpl; rewrite repeat_length; exact Hwf)
                 ltac:(simpl; rewrite HcMuW, Hcs; reflexivity) HDs
                 ltac:(unfold cs; simpl; rewrite repeat_length; exact Hbr_H) Hvs').
        intros [|j] aj bj Eaj Ebj; simpl in *.
        - inversion Eaj; inversion Ebj; subst aj bj; rewrite <- HunfW; exact Hg_le.
        - assert (Hlt : j < k)
            by (rewrite <- (repeat_length TyW2 k); apply nth_error_Some; unfold cs in Eaj; rewrite Eaj; discriminate).
          pose proof (nth_error_repeat_W2 k j Hlt) as Ecj.
          unfold cs in Eaj; rewrite Ecj in Eaj; inversion Eaj; subst aj.
          pose proof (nth_error_id_branches cs j TyW2 Ecj) as Eij;
            rewrite Eij in Ebj; inversion Ebj; subst bj.
          set (G1s := TyW2 :: Gs).
          set (D1s := FmSub TyW2 (ty_inst (muW :: cs) H) (TmVar 0) (tm_shift vs) :: map fm_shift Ds).
          assert (HD1s : Forall (wf_fm G1s) D1s).
          { unfold D1s; constructor;
              [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]
              | apply Forall_map_fm_shift; [reflexivity | exact HDs] ]. }
          apply id_le_mul8_nd; [exact HD1s | eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]]. }
      assert (Hpm_s : has_type Gs (penc_map H (S k) vs (gs :: id_branches cs)) TyW2).
      { replace (S k) with (length (muW :: cs)) by (unfold cs; simpl; rewrite repeat_length; reflexivity).
        apply (has_type_penc_map H Gs (muW :: cs) (gs :: id_branches cs) vs
                 ltac:(unfold cs; simpl; rewrite repeat_length; exact Hwf)
                 ltac:(simpl; rewrite HcMuW, Hcs; reflexivity)
                 ltac:(unfold cs; simpl; rewrite repeat_length; exact Hbr_H) Hvs'). }
      pose proof (norm_cons_bit_eq_nd Gs Ds TmTrue _ HDs (or_intror eq_refl) Hpm_s) as Hnc.
      pose proof (s5_le_mul8_succ_nd Gs Ds _ _ HDs (T_Norm _ _ _ Hpm_s) (T_Norm _ _ _ Hvs) HIH_s) as Hs5.
      assert (Hn_in : muIPV_nd Gs Ds (FmEq TyN1 (TmNorm (TmIn F_W vs)) (TmSucc (TmNorm vs))))
        by (apply ND_Ax; [exact HDs | apply (Ax_N2_In Intuitionistic Gs F_W vs HcMuW Hvs)]).
      pose proof (ipv_mul_cong_nd Gs Ds (nat_tally 8) (nat_tally 8) _ _
                    (ND_EqI _ _ _ _ _ _ HDs (has_type_nat_tally 8 Gs Hctxs)) Hn_in) as Hmin.
      assert (Hf_ns : has_type (TyW2 :: Gs) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong Gs Ds TyW2 TyN1 _ _ _ Hf_ns Hcst) as Hncst; unfold tm_subst0 in Hncst at 1 2; simpl in Hncst.
      unfold penc_map in Hnc, Hs5.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hncst | exact Hnc] |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hmin | exact Hs5]. }
  assert (Heq_lhs : tm_subst0 (TmIn F_W w0) (penc_k k (TyMu H)) =
                    TmIter F_W TyW2 (TmIn F_W w0) step (tm_subst0 (TmIn F_W w0) enc_mu_bound)).
  { simpl penc_k; fold F_W step; unfold tm_subst0 at 1; cbn [tm_subst scons]; f_equal.
    exact (closed1_subst_up _ _ step _ Hstep_t). }
  assert (Heq_p0 : TmIter F_W TyW2 (TmVar 0) step (tm_subst0 (TmVar 0) enc_mu_bound) = penc_k k (TyMu H))
    by (rewrite HB_sub; reflexivity).
  assert (Heq_rhs : tm_subst0 (TmMap F_W w0 [penc_k k (TyMu H)]) step =
                    TmCons TyTwo TmTrue (tm_subst0 (TmMap F_W w0 [penc_k k (TyMu H)]) (penc_k (S k) H))).
  { unfold step, tm_subst0 at 1; unfold TmCons; cbn [tm_subst]; do 3 f_equal. }
  rewrite Heq_p0, Heq_rhs in Hit; rewrite Heq_lhs; exact Hit.
Qed.

Lemma penc_map_mu_in_nd : forall H G Delta alphas bs v0,
  wf_ty (S (length alphas)) H = true ->
  forallb is_closed alphas = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas (repeat TyW2 (length alphas)) bs ->
  has_type G v0 (unfold_mu (ty_subst (up_ty (list_ty_subst alphas)) H)) ->
  muIPV_nd G Delta
    (FmEq TyW2
      (penc_map (TyMu H) (length alphas)
        (TmIn (ty_subst (up_ty (list_ty_subst alphas)) H) v0) bs)
      (TmCons TyTwo TmTrue
        (penc_map H (S (length alphas)) v0
          (penc_map (TyMu H) (length alphas) (TmVar 0) (map (tm_ren (up_ren S)) bs) :: bs)))).
Proof.
  intros H G Delta alphas bs v0 Hwf Halp HDel Hbs Hv0.
  apply (penc_map_mu_step_eq_nd H G Delta alphas bs v0 Hwf Halp HDel Hbs Hv0).
  intros G0 Delta0 w0 HDel0 Hw0; exact (penc_k_mu_beta_nd H (length alphas) G0 Delta0 w0 Hwf HDel0 Hw0).
Qed.

(* ========================================================================= *)
(** *** Lemma 4.4(b): Open-Type Unique Prefix Readability & [\mu\mathsf{IPV}]-Injectivity *)
(* ========================================================================= *)

Definition prefix_inj_inner_fm (sA sU : ty) (u2_1 W0_1 br : tm) : fm :=
  let e_x1 := tm_shift (tm_shift (tm_shift br)) in
  let e_x2 := tm_shift (tm_shift (tm_ren (up_ren S) br)) in
  let W0_4 := tm_shift (tm_shift (tm_shift W0_1)) in
  FmBForallSub sA sU u2_1
    (FmBForallSub TyW2 TyW2 (tm_shift W0_1)
      (FmBForallSub TyW2 TyW2 (tm_shift (tm_shift W0_1))
        (FmImp
          (FmAnd
            (FmSub TyW2 TyW2 (TmApp TyTwo e_x1 (TmVar 1)) W0_4)
            (FmEq TyW2 (TmApp TyTwo e_x1 (TmVar 1)) (TmApp TyTwo e_x2 (TmVar 0))))
          (FmAnd
            (FmEq sA (TmVar 3) (TmVar 2))
            (FmEq TyW2 (TmVar 1) (TmVar 0)))))).

Definition prefix_inj_fm (sA sU1 sU2 : ty) (u1 u2 W0 br : tm) : fm :=
  FmBForallSub sA sU1 u1 (prefix_inj_inner_fm sA sU2 (tm_shift u2) (tm_shift W0) br).

Lemma is_Delta0_prefix_inj_inner : forall sA sU u2_1 W0_1 br,
  is_Delta0 (prefix_inj_inner_fm sA sU u2_1 W0_1 br).
Proof.
  intros; unfold prefix_inj_inner_fm; solve_d0.
Qed.

Lemma is_Delta0_prefix_inj_fm : forall sA sU1 sU2 u1 u2 W0 br,
  is_Delta0 (prefix_inj_fm sA sU1 sU2 u1 u2 W0 br).
Proof.
  intros; unfold prefix_inj_fm, prefix_inj_inner_fm; solve_d0.
Qed.

Lemma wf_fm_prefix_inj_inner : forall G sA sU u2_1 W0_1 br,
  is_closed sA = true ->
  has_type (sA :: G) u2_1 sU ->
  has_type (sA :: G) W0_1 TyW2 ->
  has_type (sA :: G) br TyW2 ->
  wf_fm (sA :: G) (prefix_inj_inner_fm sA sU u2_1 W0_1 br).
Proof.
  intros G sA sU u2_1 W0_1 br HsA Hu2 HW0 Hbr.
  pose proof (has_type_wf_ctx _ _ _ Hu2) as Hctx1.
  unfold prefix_inj_inner_fm.
  assert (Hbr_x2 : has_type (sA :: sA :: G) (tm_ren (up_ren S) br) TyW2).
  { apply (has_type_ren (sA :: G) (sA :: sA :: G) (up_ren S) br TyW2 Hbr);
      [solve_ctx | intros [|k] a Hk; exact Hk]. }
  eapply wf_fm_BForallSub; [exact HsA | exact Hu2 |].
  eapply wf_fm_BForallSub; [reflexivity | apply has_type_weaken; auto |].
  eapply wf_fm_BForallSub; [reflexivity | solve_weaken |].
  set (G4 := TyW2 :: TyW2 :: sA :: sA :: G).
  assert (He1 : has_type G4 (tm_shift (tm_shift (tm_shift br))) TyW2)
    by (solve_weaken).
  assert (He2 : has_type G4 (tm_shift (tm_shift (tm_ren (up_ren S) br))) TyW2)
    by (solve_weaken).
  assert (HW4 : has_type G4 (tm_shift (tm_shift (tm_shift W0_1))) TyW2)
    by (solve_weaken).
  apply WF_Imp.
  - apply WF_And.
    + apply WF_Sub; [apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity]] | exact HW4].
    + apply WF_Eq; apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity] | reflexivity | exact He2 | apply T_Var; [solve_ctx | reflexivity]].
  - apply WF_And; apply WF_Eq; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity | solve_ctx | reflexivity | solve_ctx | reflexivity].
Qed.

Lemma wf_fm_prefix_inj_fm : forall G sA sU1 sU2 u1 u2 W0 br,
  is_closed sA = true ->
  has_type G u1 sU1 ->
  has_type G u2 sU2 ->
  has_type G W0 TyW2 ->
  has_type (sA :: G) br TyW2 ->
  wf_fm G (prefix_inj_fm sA sU1 sU2 u1 u2 W0 br).
Proof.
  intros G sA sU1 sU2 u1 u2 W0 br HsA Hu1 Hu2 HW0 Hbr.
  unfold prefix_inj_fm.
  eapply wf_fm_BForallSub; [exact HsA | exact Hu1 |].
  apply wf_fm_prefix_inj_inner; [exact HsA | apply has_type_weaken; auto | apply has_type_weaken; auto | exact Hbr].
Qed.

Lemma fm_ren_prefix_inj_inner : forall xi sA sU u2_1 W0_1 br,
  fm_ren (up_ren xi) (prefix_inj_inner_fm sA sU u2_1 W0_1 br) =
  prefix_inj_inner_fm sA sU (tm_ren (up_ren xi) u2_1) (tm_ren (up_ren xi) W0_1) (tm_ren (up_ren xi) br).
Proof.
  intros xi sA sU u2_1 W0_1 br; unfold prefix_inj_inner_fm.
  rewrite !fm_ren_BForallSub; cbn [fm_ren]; rewrite !tm_ren_App; cbn [tm_ren up_ren].
  rewrite !up_ren_tm_shift.
  assert (Hx2_ren : tm_ren (up_ren (up_ren xi)) (tm_ren (up_ren S) br) =
                    tm_ren (up_ren S) (tm_ren (up_ren xi) br))
    by (rewrite !tm_ren_comp; apply tm_ren_ext; intros [|k]; reflexivity).
  rewrite Hx2_ren; reflexivity.
Qed.

Lemma fm_ren_prefix_inj_fm : forall xi sA sU1 sU2 u1 u2 W0 br,
  fm_ren xi (prefix_inj_fm sA sU1 sU2 u1 u2 W0 br) =
  prefix_inj_fm sA sU1 sU2 (tm_ren xi u1) (tm_ren xi u2) (tm_ren xi W0) (tm_ren (up_ren xi) br).
Proof.
  intros xi sA sU1 sU2 u1 u2 W0 br; unfold prefix_inj_fm.
  rewrite fm_ren_BForallSub, fm_ren_prefix_inj_inner, !up_ren_tm_shift; reflexivity.
Qed.

Definition fm_shift3 (p : fm) : fm := fm_shift (fm_shift (fm_shift p)).
Definition fm_shift4 (p : fm) : fm := fm_shift (fm_shift3 p).

Lemma Forall_map_fm_shift3 : forall G D,
  Forall (wf_fm G) D ->
  forall sA, is_closed sA = true ->
  Forall (wf_fm (TyW2 :: TyW2 :: sA :: G)) (map fm_shift3 D).
Proof.
  intros G D HD sA HsA.
  replace (map fm_shift3 D) with (map fm_shift (map fm_shift (map fm_shift D)))
    by (rewrite !map_map; reflexivity).
  apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [exact HsA | exact HD]]].
Qed.

Lemma prefix_inj_inner_intro : forall G D1 sA sU2 u2_1 W0_1 br,
  is_closed sA = true ->
  Forall (wf_fm (sA :: G)) D1 ->
  has_type (sA :: G) u2_1 sU2 ->
  has_type (sA :: G) W0_1 TyW2 ->
  has_type (sA :: G) br TyW2 ->
  muIPV_nd (TyW2 :: TyW2 :: sA :: sA :: G)
    (FmEq TyW2 (TmApp TyTwo (tm_shift (tm_shift (tm_shift br))) (TmVar 1))
               (TmApp TyTwo (tm_shift (tm_shift (tm_ren (up_ren S) br))) (TmVar 0)) ::
     FmSub TyW2 TyW2 (TmApp TyTwo (tm_shift (tm_shift (tm_shift br))) (TmVar 1))
                     (tm_shift (tm_shift (tm_shift W0_1))) ::
     FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift (tm_shift W0_1))) ::
     FmSub TyW2 TyW2 (TmVar 1) (tm_shift (tm_shift (tm_shift W0_1))) ::
     FmSub sA sU2 (TmVar 2) (tm_shift (tm_shift (tm_shift u2_1))) ::
     map fm_shift3 D1)
    (FmAnd (FmEq sA (TmVar 3) (TmVar 2)) (FmEq TyW2 (TmVar 1) (TmVar 0))) ->
  muIPV_nd (sA :: G) D1 (prefix_inj_inner_fm sA sU2 u2_1 W0_1 br).
Proof.
  intros G D1 sA sU2 u2_1 W0_1 br HsA HD1 Hu2 HW0 Hbr Hbody.
  pose proof (has_type_wf_ctx _ _ _ Hu2) as Hctx1.
  unfold prefix_inj_inner_fm.
  set (G1 := sA :: G).
  apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [exact HsA | exact Hu2 | exact HD1 |].
  set (G2 := sA :: G1).
  set (D2 := FmSub sA sU2 (TmVar 0) (tm_shift u2_1) :: map fm_shift D1).
  assert (HD2 : Forall (wf_fm G2) D2)
    by (constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
  apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [reflexivity | apply has_type_weaken; auto | exact HD2 |].
  set (G3 := TyW2 :: G2).
  set (D3 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift W0_1)) :: map fm_shift D2).
  assert (HD3 : Forall (wf_fm G3) D3)
    by (constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | solve_weaken] | apply Forall_map_fm_shift; [reflexivity | exact HD2]]).
  apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [reflexivity | solve_weaken | exact HD3 |].
  set (G4 := TyW2 :: G3).
  set (D4 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift (tm_shift W0_1))) :: map fm_shift D3).
  assert (HD4 : Forall (wf_fm G4) D4)
    by (constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | solve_weaken] | apply Forall_map_fm_shift; [reflexivity | exact HD3]]).
  set (e1 := tm_shift (tm_shift (tm_shift br))).
  set (e2 := tm_shift (tm_shift (tm_ren (up_ren S) br))).
  set (W4 := tm_shift (tm_shift (tm_shift W0_1))).
  assert (Hbr_x2 : has_type G2 (tm_ren (up_ren S) br) TyW2)
    by (apply (has_type_ren G1 G2 (up_ren S) br TyW2 Hbr); [solve_ctx | intros [|k] a Hk; exact Hk]).
  assert (He1 : has_type G4 e1 TyW2) by (unfold e1; solve_weaken).
  assert (He2 : has_type G4 e2 TyW2) by (unfold e2; solve_weaken).
  assert (HW4 : has_type G4 W4 TyW2) by (unfold W4; solve_weaken).
  assert (HwSubA : wf_fm G4 (FmSub TyW2 TyW2 (TmApp TyTwo e1 (TmVar 1)) W4))
    by (apply WF_Sub; [apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity]] | exact HW4]).
  assert (HwEqA : wf_fm G4 (FmEq TyW2 (TmApp TyTwo e1 (TmVar 1)) (TmApp TyTwo e2 (TmVar 0))))
    by (apply WF_Eq; apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity] | reflexivity | exact He2 | apply T_Var; [solve_ctx | reflexivity]]).
  apply ND_ImpI; [apply WF_And; [exact HwSubA | exact HwEqA] |].
  set (D5 := FmAnd (FmSub TyW2 TyW2 (TmApp TyTwo e1 (TmVar 1)) W4)
                   (FmEq TyW2 (TmApp TyTwo e1 (TmVar 1)) (TmApp TyTwo e2 (TmVar 0))) :: D4).
  assert (HD5 : Forall (wf_fm G4) D5) by (constructor; [apply WF_And; auto | exact HD4]).
  assert (Hand : muIPV_nd G4 D5 (FmAnd (FmSub TyW2 TyW2 (TmApp TyTwo e1 (TmVar 1)) W4)
                                       (FmEq TyW2 (TmApp TyTwo e1 (TmVar 1)) (TmApp TyTwo e2 (TmVar 0)))))
    by (apply ND_Hyp; [solve_ctx | exact HD5 | left; reflexivity]).
  eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact (ND_AndE1 _ _ _ _ _ _ Hand) |].
  eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic));
    [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwSubA | exact (ND_AndE2 _ _ _ _ _ _ Hand)] |].
  eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbody).
  - constructor; [exact HwEqA | constructor; [exact HwSubA | exact HD5]].
  - intros p [<- | [<- | [<- | [<- | [<- | Hp]]]]].
    + left; reflexivity.
    + right; left; reflexivity.
    + right; right; right; left; reflexivity.
    + right; right; right; right; left; reflexivity.
    + right; right; right; right; right; left; reflexivity.
    + right; right; right; right; right; right.
      apply in_map_iff in Hp as [q [<- Hq]].
      unfold fm_shift3; apply in_map, in_map, in_map; exact Hq.
Qed.

Lemma prefix_inj_fm_intro : forall G Delta sA sU1 sU2 u1 u2 W0 br,
  is_closed sA = true ->
  Forall (wf_fm G) Delta ->
  has_type G u1 sU1 ->
  has_type G u2 sU2 ->
  has_type G W0 TyW2 ->
  has_type (sA :: G) br TyW2 ->
  muIPV_nd (TyW2 :: TyW2 :: sA :: sA :: G)
    (FmEq TyW2 (TmApp TyTwo (tm_shift (tm_shift (tm_shift br))) (TmVar 1))
               (TmApp TyTwo (tm_shift (tm_shift (tm_ren (up_ren S) br))) (TmVar 0)) ::
     FmSub TyW2 TyW2 (TmApp TyTwo (tm_shift (tm_shift (tm_shift br))) (TmVar 1))
                     (tm_shift (tm_shift (tm_shift (tm_shift W0)))) ::
     FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift (tm_shift (tm_shift W0)))) ::
     FmSub TyW2 TyW2 (TmVar 1) (tm_shift (tm_shift (tm_shift (tm_shift W0)))) ::
     FmSub sA sU2 (TmVar 2) (tm_shift (tm_shift (tm_shift (tm_shift u2)))) ::
     FmSub sA sU1 (TmVar 3) (tm_shift (tm_shift (tm_shift (tm_shift u1)))) ::
     map fm_shift4 Delta)
    (FmAnd (FmEq sA (TmVar 3) (TmVar 2)) (FmEq TyW2 (TmVar 1) (TmVar 0))) ->
  muIPV_nd G Delta (prefix_inj_fm sA sU1 sU2 u1 u2 W0 br).
Proof.
  intros G Delta sA sU1 sU2 u1 u2 W0 br HsA HDel Hu1 Hu2 HW0 Hbr Hbody.
  pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
  unfold prefix_inj_fm.
  apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [exact HsA | exact Hu1 | exact HDel |].
  set (D1 := FmSub sA sU1 (TmVar 0) (tm_shift u1) :: map fm_shift Delta).
  assert (HD1 : Forall (wf_fm (sA :: G)) D1)
    by (constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
  apply (prefix_inj_inner_intro G D1 sA sU2 (tm_shift u2) (tm_shift W0) br
           HsA HD1 (has_type_weaken _ _ _ _ HsA Hu2) (has_type_weaken _ _ _ _ HsA HW0) Hbr).
  unfold D1; cbn [map].
  change (fm_shift3 (FmSub sA sU1 (TmVar 0) (tm_shift u1)))
    with (FmSub sA sU1 (TmVar 3) (tm_shift (tm_shift (tm_shift (tm_shift u1))))).
  rewrite map_map; unfold fm_shift4 in Hbody; exact Hbody.
Qed.

Lemma prefix_inj_fm_elim : forall G Delta sA sU1 sU2 u1 u2 W0 br t1 t2 r1 r2,
  is_closed sA = true ->
  has_type G u1 sU1 ->
  has_type G u2 sU2 ->
  has_type G W0 TyW2 ->
  has_type (sA :: G) br TyW2 ->
  has_type G t1 sA ->
  has_type G t2 sA ->
  has_type G r1 TyW2 ->
  has_type G r2 TyW2 ->
  muIPV_nd G Delta (prefix_inj_fm sA sU1 sU2 u1 u2 W0 br) ->
  muIPV_nd G Delta (FmSub sA sU1 t1 u1) ->
  muIPV_nd G Delta (FmSub sA sU2 t2 u2) ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 r1 W0) ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 r2 W0) ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 (TmApp TyTwo (tm_subst0 t1 br) r1) W0) ->
  muIPV_nd G Delta (FmEq TyW2 (TmApp TyTwo (tm_subst0 t1 br) r1) (TmApp TyTwo (tm_subst0 t2 br) r2)) ->
  muIPV_nd G Delta (FmAnd (FmEq sA t1 t2) (FmEq TyW2 r1 r2)).
Proof.
  intros G Delta sA sU1 sU2 u1 u2 W0 br t1 t2 r1 r2
    HsA Hu1 Hu2 HW0 Hbr Ht1 Ht2 Hr1 Hr2 Hpf Hsub1 Hsub2 Hr1W Hr2W HappW HeqA.
  unfold prefix_inj_fm, prefix_inj_inner_fm in Hpf.
  (* Step 1: eliminate x1 := t1 *)
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta sA sU1 t1 u1 _ Ht1 Hu1 Hpf Hsub1) as H1.
  unfold fm_subst0 in H1; rewrite !fm_subst_BForallSub in H1;
    cbn [fm_subst] in H1; rewrite !tm_subst_App in H1;
    rewrite !up_tm_tm_shift, !tm_subst_scons_shift in H1.
  assert (Hex2_1 : tm_subst (up_tm (scons t1 TmVar)) (tm_ren (up_ren S) br) = br)
    by (rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  rewrite !Hex2_1 in H1; fold (tm_subst0 t1 br) in H1.
  change (tm_subst (up_tm (up_tm (up_tm (scons t1 TmVar)))) (TmVar 3))
    with (tm_shift (tm_shift (tm_shift t1))) in H1.
  change (tm_subst (up_tm (up_tm (up_tm (scons t1 TmVar)))) (TmVar 2)) with (TmVar 2) in H1.
  change (tm_subst (up_tm (up_tm (up_tm (scons t1 TmVar)))) (TmVar 1)) with (TmVar 1) in H1.
  change (tm_subst (up_tm (up_tm (up_tm (scons t1 TmVar)))) (TmVar 0)) with (TmVar 0) in H1.
  (* Step 2: eliminate x2 := t2 *)
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta sA sU2 t2 u2 _ Ht2 Hu2 H1 Hsub2) as H2.
  unfold fm_subst0 in H2; rewrite !fm_subst_BForallSub in H2;
    cbn [fm_subst] in H2; rewrite !tm_subst_App in H2;
    rewrite !up_tm_tm_shift, !tm_subst_scons_shift in H2; fold (tm_subst0 t2 br) in H2.
  change (tm_subst (up_tm (up_tm (scons t2 TmVar))) (TmVar 2)) with (tm_shift (tm_shift t2)) in H2.
  change (tm_subst (up_tm (up_tm (scons t2 TmVar))) (TmVar 1)) with (TmVar 1) in H2.
  change (tm_subst (up_tm (up_tm (scons t2 TmVar))) (TmVar 0)) with (TmVar 0) in H2.
  (* Step 3: eliminate q1 := r1 *)
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyW2 TyW2 r1 W0 _ Hr1 HW0 H2 Hr1W) as H3.
  unfold fm_subst0 in H3; rewrite !fm_subst_BForallSub in H3;
    cbn [fm_subst] in H3; rewrite !tm_subst_App in H3;
    rewrite !up_tm_tm_shift, !tm_subst_scons_shift in H3.
  change (tm_subst (up_tm (scons r1 TmVar)) (TmVar 1)) with (tm_shift r1) in H3.
  change (tm_subst (up_tm (scons r1 TmVar)) (TmVar 0)) with (TmVar 0) in H3.
  (* Step 4: eliminate q2 := r2 *)
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyW2 TyW2 r2 W0 _ Hr2 HW0 H3 Hr2W) as H4.
  unfold fm_subst0 in H4; cbn [fm_subst] in H4; rewrite !tm_subst_App in H4;
    rewrite !tm_subst_scons_shift in H4;
    change (tm_subst (scons r2 TmVar) (TmVar 0)) with r2 in H4.
  eapply ND_ImpE; [exact H4 | apply ND_AndI; [exact HappW | exact HeqA]].
Qed.

Lemma prefix_inj_fm_mono_u : forall G Delta sA sU1 sU2 sV1 sV2 u1 u2 v1 v2 W0 br,
  is_closed sA = true ->
  Forall (wf_fm G) Delta ->
  has_type G u1 sU1 ->
  has_type G u2 sU2 ->
  has_type G v1 sV1 ->
  has_type G v2 sV2 ->
  has_type G W0 TyW2 ->
  has_type (sA :: G) br TyW2 ->
  muIPV_nd G Delta (prefix_inj_fm sA sU1 sU2 u1 u2 W0 br) ->
  muIPV_nd G Delta (FmSub sV1 sU1 v1 u1) ->
  muIPV_nd G Delta (FmSub sV2 sU2 v2 u2) ->
  muIPV_nd G Delta (prefix_inj_fm sA sV1 sV2 v1 v2 W0 br).
Proof.
  intros G Delta sA sU1 sU2 sV1 sV2 u1 u2 v1 v2 W0 br
    HsA HDel Hu1 Hu2 Hv1 Hv2 HW0 Hbr Hpf Hvu1 Hvu2.
  pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
  apply (prefix_inj_fm_intro G Delta sA sV1 sV2 v1 v2 W0 br HsA HDel Hv1 Hv2 HW0 Hbr).
  set (G4 := TyW2 :: TyW2 :: sA :: sA :: G).
  set (e1 := tm_shift (tm_shift (tm_shift br))).
  set (e2 := tm_shift (tm_shift (tm_ren (up_ren S) br))).
  set (W4 := tm_shift (tm_shift (tm_shift (tm_shift W0)))).
  set (v1_4 := tm_shift (tm_shift (tm_shift (tm_shift v1)))).
  set (v2_4 := tm_shift (tm_shift (tm_shift (tm_shift v2)))).
  set (u1_4 := tm_shift (tm_shift (tm_shift (tm_shift u1)))).
  set (u2_4 := tm_shift (tm_shift (tm_shift (tm_shift u2)))).
  set (D4 := FmEq TyW2 (TmApp TyTwo e1 (TmVar 1)) (TmApp TyTwo e2 (TmVar 0)) ::
             FmSub TyW2 TyW2 (TmApp TyTwo e1 (TmVar 1)) W4 ::
             FmSub TyW2 TyW2 (TmVar 0) W4 ::
             FmSub TyW2 TyW2 (TmVar 1) W4 ::
             FmSub sA sV2 (TmVar 2) v2_4 ::
             FmSub sA sV1 (TmVar 3) v1_4 ::
             map fm_shift4 Delta).
  assert (Hbr_x2 : has_type (sA :: sA :: G) (tm_ren (up_ren S) br) TyW2)
    by (apply (has_type_ren (sA :: G) (sA :: sA :: G) (up_ren S) br TyW2 Hbr); [solve_ctx | intros [|k] a Hk; exact Hk]).
  assert (He1 : has_type G4 e1 TyW2) by (unfold e1; solve_weaken).
  assert (He2 : has_type G4 e2 TyW2) by (unfold e2; solve_weaken).
  assert (HW4 : has_type G4 W4 TyW2) by (unfold W4; solve_weaken).
  assert (HD4 : Forall (wf_fm G4) D4).
  { unfold D4; constructor;
      [ apply WF_Eq; apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity] | reflexivity | exact He2 | apply T_Var; [solve_ctx | reflexivity]] |].
    constructor; [apply WF_Sub; [apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity]] | exact HW4] |].
    constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | exact HW4] |].
    constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | exact HW4] |].
    constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold v2_4; solve_weaken] |].
    constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold v1_4; solve_weaken] |].
    replace (map fm_shift4 Delta) with (map fm_shift (map fm_shift (map fm_shift (map fm_shift Delta)))) by (rewrite !map_map; reflexivity).
    apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [exact HsA | apply Forall_map_fm_shift; [exact HsA | exact HDel]]]]. }
  set (xi4 := fun i => S (S (S (S i)))).
  assert (Hsh4 : forall t, tm_shift (tm_shift (tm_shift (tm_shift t))) = tm_ren xi4 t)
    by (intro t; unfold tm_shift, xi4; rewrite !tm_ren_comp; reflexivity).
  assert (Hlift4 : forall phi0, muIPV_nd G Delta phi0 -> muIPV_nd G4 D4 (fm_ren xi4 phi0)).
  { intros phi0 Hp0.
    pose proof (nd_ren Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)
                  G G4 xi4 Delta phi0 Hp0 ltac:(solve_ctx) (fun i a Hi => Hi)) as Hr0.
    eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hr0); [exact HD4 |].
    intros p Hp; apply in_map_iff in Hp as [q [<- Hq]]; do 6 right; apply in_map_iff; exists q; split; [| exact Hq].
    unfold fm_shift4, fm_shift3, fm_shift, xi4; rewrite !fm_ren_comp; reflexivity. }
  pose proof (Hlift4 _ Hpf) as Hpf4; rewrite fm_ren_prefix_inj_fm, <- !Hsh4 in Hpf4; fold u1_4 u2_4 W4 in Hpf4.
  pose proof (Hlift4 _ Hvu1) as Hvu1_4; cbn [fm_ren] in Hvu1_4; rewrite <- !Hsh4 in Hvu1_4; fold v1_4 u1_4 in Hvu1_4.
  pose proof (Hlift4 _ Hvu2) as Hvu2_4; cbn [fm_ren] in Hvu2_4; rewrite <- !Hsh4 in Hvu2_4; fold v2_4 u2_4 in Hvu2_4.
  assert (Hbr4 : has_type (sA :: G4) (tm_ren (up_ren xi4) br) TyW2)
    by (apply (has_type_ren (sA :: G) (sA :: G4) (up_ren xi4) br TyW2 Hbr); [solve_ctx | intros [|k] a Hk; exact Hk]).
  assert (Hsub_br3 : tm_subst0 (TmVar 3) (tm_ren (up_ren xi4) br) = e1).
  { unfold tm_subst0, e1, tm_shift; rewrite tm_subst_ren, !tm_ren_comp, tm_ren_as_subst;
      apply tm_subst_ext; intros [|k]; reflexivity. }
  assert (Hsub_br2 : tm_subst0 (TmVar 2) (tm_ren (up_ren xi4) br) = e2).
  { unfold tm_subst0, e2, tm_shift; rewrite tm_subst_ren, !tm_ren_comp, tm_ren_as_subst;
      apply tm_subst_ext; intros [|k]; reflexivity. }
  assert (Hx1_u1 : muIPV_nd G4 D4 (FmSub sA sU1 (TmVar 3) u1_4))
    by (eapply ipv_sub_trans; [apply ND_Hyp; [solve_ctx | exact HD4 | do 5 right; left; reflexivity] | exact Hvu1_4]).
  assert (Hx2_u2 : muIPV_nd G4 D4 (FmSub sA sU2 (TmVar 2) u2_4))
    by (eapply ipv_sub_trans; [apply ND_Hyp; [solve_ctx | exact HD4 | do 4 right; left; reflexivity] | exact Hvu2_4]).
  apply (prefix_inj_fm_elim G4 D4 sA sU1 sU2 u1_4 u2_4 W4 (tm_ren (up_ren xi4) br)
           (TmVar 3) (TmVar 2) (TmVar 1) (TmVar 0)
           HsA
           ltac:(unfold u1_4; solve_weaken)
           ltac:(unfold u2_4; solve_weaken)
           HW4 Hbr4
           (T_Var G4 3 sA ltac:(solve_ctx) eq_refl)
           (T_Var G4 2 sA ltac:(solve_ctx) eq_refl)
           (T_Var G4 1 TyW2 ltac:(solve_ctx) eq_refl)
           (T_Var G4 0 TyW2 ltac:(solve_ctx) eq_refl)
           Hpf4 Hx1_u1 Hx2_u2
           (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_intror (or_introl eq_refl)))))
           (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_introl eq_refl)))))
  ; rewrite Hsub_br3; try rewrite Hsub_br2;
    [ apply ND_Hyp; [solve_ctx | exact HD4 | right; left; reflexivity]
    | apply ND_Hyp; [solve_ctx | exact HD4 | left; reflexivity] ].
Qed.

(** Open-type Unique Prefix Readability across ALL open positive types [K] *)
Lemma lemma_4_4_enc_prefix_inj_nd : forall K G Delta alphas bs u1 u2 W0,
  wf_ty (length alphas) K = true ->
  forallb is_closed alphas = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas (repeat TyW2 (length alphas)) bs ->
  has_type G u1 (ty_inst alphas K) ->
  has_type G u2 (ty_inst alphas K) ->
  has_type G W0 TyW2 ->
  (forall j aj bj,
     nth_error alphas j = Some aj ->
     nth_error bs j = Some bj ->
     muIPV_nd G Delta (prefix_inj_fm aj (ty_inst alphas K) (ty_inst alphas K) u1 u2 W0 bj)) ->
  muIPV_nd G Delta
    (prefix_inj_fm (ty_inst alphas K) (ty_inst alphas K) (ty_inst alphas K) u1 u2 W0
      (penc_map K (length alphas) (TmVar 0) (map (tm_ren (up_ren S)) bs))).
Proof.
  induction K as [| | j | K1 IH1 K2 IH2 | K1 IH1 K2 IH2 | H IHH];
    intros G Delta alphas bs u1 u2 W0 Hwf Halp HDel Hbs Hu1 Hu2 HW0 Hbr.
  - (* TyZero *)
    pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
    change (ty_inst alphas TyZero) with TyZero in Hu1, Hu2 |- *.
    assert (Hpm0 : has_type (TyZero :: G) (penc_map TyZero (length alphas) (TmVar 0) (map (tm_ren (up_ren S)) bs)) TyW2)
      by (apply (has_type_penc_map TyZero (TyZero :: G) alphas _ (TmVar 0) eq_refl Halp
                   (has_type_branches_weaken G TyZero alphas _ bs Hctx eq_refl Halp Hbs)
                   (T_Var (TyZero :: G) 0 TyZero ltac:(solve_ctx) eq_refl))).
    apply ND_BotE;
      [ apply wf_fm_prefix_inj_fm; [reflexivity | exact Hu1 | exact Hu2 | exact HW0 | exact Hpm0]
      | apply ND_Ax; [exact HDel | apply (Ax_D1_Zero Intuitionistic G u1 Hu1)] ].
  - (* TyOne *)
    pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
    change (ty_inst alphas TyOne) with TyOne in Hu1, Hu2 |- *.
    set (br1 := penc_map TyOne (length alphas) (TmVar 0) (map (tm_ren (up_ren S)) bs)).
    assert (Hbr1 : has_type (TyOne :: G) br1 TyW2)
      by (apply (has_type_penc_map TyOne (TyOne :: G) alphas _ (TmVar 0) eq_refl Halp
                   (has_type_branches_weaken G TyOne alphas _ bs Hctx eq_refl Halp Hbs)
                   (T_Var (TyOne :: G) 0 TyOne ltac:(solve_ctx) eq_refl))).
    apply (prefix_inj_fm_intro G Delta TyOne TyOne TyOne u1 u2 W0 br1 eq_refl HDel Hu1 Hu2 HW0 Hbr1).
    set (G4 := TyW2 :: TyW2 :: TyOne :: TyOne :: G).
    set (W4 := tm_shift (tm_shift (tm_shift (tm_shift W0)))).
    set (u1_4 := tm_shift (tm_shift (tm_shift (tm_shift u1)))).
    set (u2_4 := tm_shift (tm_shift (tm_shift (tm_shift u2)))).
    assert (He1_eq : tm_shift (tm_shift (tm_shift br1)) = TmCons TyTwo TmFalse (TmNil TyTwo)) by reflexivity.
    assert (He2_eq : tm_shift (tm_shift (tm_ren (up_ren S) br1)) = TmCons TyTwo TmFalse (TmNil TyTwo)) by reflexivity.
    rewrite !He1_eq, !He2_eq.
    set (ff_nil := TmCons TyTwo TmFalse (TmNil TyTwo)).
    set (D4 := FmEq TyW2 (TmApp TyTwo ff_nil (TmVar 1)) (TmApp TyTwo ff_nil (TmVar 0)) ::
               FmSub TyW2 TyW2 (TmApp TyTwo ff_nil (TmVar 1)) W4 ::
               FmSub TyW2 TyW2 (TmVar 0) W4 ::
               FmSub TyW2 TyW2 (TmVar 1) W4 ::
               FmSub TyOne TyOne (TmVar 2) u2_4 ::
               FmSub TyOne TyOne (TmVar 3) u1_4 ::
               map fm_shift4 Delta).
    assert (Hff : has_type G4 ff_nil TyW2)
      by (apply has_type_Cons; [apply has_type_False; solve_ctx | apply has_type_Nil; solve_ctx]).
    assert (HD4 : Forall (wf_fm G4) D4).
    { unfold D4; constructor; [apply WF_Eq; apply has_type_App; [reflexivity | exact Hff | apply T_Var; [solve_ctx | reflexivity] | reflexivity | exact Hff | apply T_Var; [solve_ctx | reflexivity]] |].
      constructor; [apply WF_Sub; [apply has_type_App; [reflexivity | exact Hff | apply T_Var; [solve_ctx | reflexivity]] | unfold W4; solve_weaken] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold W4; solve_weaken] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold W4; solve_weaken] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold u2_4; solve_weaken] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold u1_4; solve_weaken] |].
      replace (map fm_shift4 Delta) with (map fm_shift (map fm_shift (map fm_shift (map fm_shift Delta)))) by (rewrite !map_map; reflexivity);
        apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]]]. }
    assert (Hq1 : has_type G4 (TmVar 1) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hq2 : has_type G4 (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hx1 : has_type G4 (TmVar 3) TyOne) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hx2 : has_type G4 (TmVar 2) TyOne) by (apply T_Var; [solve_ctx | reflexivity]).
    apply ND_AndI.
    + eapply ipv_eq_trans;
        [ apply ND_Ax; [exact HD4 | apply (Ax_D1_One Intuitionistic G4 (TmVar 3) Hx1)]
        | apply ipv_eq_sym, ND_Ax; [exact HD4 | apply (Ax_D1_One Intuitionistic G4 (TmVar 2) Hx2)] ].
    + assert (Ha1 : muIPV_nd G4 D4 (FmEq TyW2 (TmApp TyTwo ff_nil (TmVar 1)) (TmCons TyTwo TmFalse (TmVar 1)))).
      { eapply ipv_eq_trans;
          [ apply app_cons_nd; [reflexivity | exact HD4 | apply has_type_False; solve_ctx | apply has_type_Nil; solve_ctx | exact Hq1]
          | apply ipv_cons_cong_nd; [apply ND_EqI; [exact HD4 | apply has_type_False; solve_ctx] | apply app_nil_nd; [reflexivity | exact HD4 | exact Hq1]] ]. }
      assert (Ha2 : muIPV_nd G4 D4 (FmEq TyW2 (TmApp TyTwo ff_nil (TmVar 0)) (TmCons TyTwo TmFalse (TmVar 0)))).
      { eapply ipv_eq_trans;
          [ apply app_cons_nd; [reflexivity | exact HD4 | apply has_type_False; solve_ctx | apply has_type_Nil; solve_ctx | exact Hq2]
          | apply ipv_cons_cong_nd; [apply ND_EqI; [exact HD4 | apply has_type_False; solve_ctx] | apply app_nil_nd; [reflexivity | exact HD4 | exact Hq2]] ]. }
      assert (Heq_c : muIPV_nd G4 D4 (FmEq TyW2 (TmCons TyTwo TmFalse (TmVar 1)) (TmCons TyTwo TmFalse (TmVar 0)))).
      { eapply ipv_eq_trans; [apply ipv_eq_sym; exact Ha1 |].
        eapply ipv_eq_trans; [apply ND_Hyp; [solve_ctx | exact HD4 | left; reflexivity] | exact Ha2]. }
      exact (proj2 (cons_inj_nd G4 D4 TyTwo _ _ _ _ eq_refl Heq_c)).
  - (* TyVar j *)
    pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
    simpl in Hwf; apply Nat.ltb_lt in Hwf.
    destruct (nth_error alphas j) as [aj|] eqn:Eaj; [| apply nth_error_None in Eaj; lia].
    pose proof (nth_error_repeat_W2 (length alphas) j Hwf) as Ebj.
    destruct (has_type_branches_nth G alphas (repeat TyW2 (length alphas)) bs j aj TyW2 Hbs Eaj Ebj) as [br [Ebr Hbr_t]].
    assert (HinstA : ty_inst alphas (TyVar j) = aj) by (unfold ty_inst, list_ty_subst; simpl; rewrite Eaj; reflexivity).
    assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp Eaj)).
    pose proof (Hbr j aj br Eaj Ebr) as Hbr_j.
    rewrite HinstA in Hu1, Hu2, Hbr_j |- *.
    set (pm_v := penc_map (TyVar j) (length alphas) (TmVar 0) (map (tm_ren (up_ren S)) bs)).
    assert (Hpm_v : has_type (aj :: G) pm_v TyW2).
    { unfold pm_v; apply (has_type_penc_map (TyVar j) (aj :: G) alphas _ (TmVar 0)
                            ltac:(simpl; apply Nat.ltb_lt; exact Hwf) Halp
                            (has_type_branches_weaken G aj alphas _ bs Hctx Haj Halp Hbs)
                            ltac:(rewrite HinstA; apply T_Var; [solve_ctx | reflexivity])). }
    apply (prefix_inj_fm_intro G Delta aj aj aj u1 u2 W0 pm_v Haj HDel Hu1 Hu2 HW0 Hpm_v).
    set (G4 := TyW2 :: TyW2 :: aj :: aj :: G).
    set (e1 := tm_shift (tm_shift (tm_shift pm_v))).
    set (e2 := tm_shift (tm_shift (tm_ren (up_ren S) pm_v))).
    set (W4 := tm_shift (tm_shift (tm_shift (tm_shift W0)))).
    set (u1_4 := tm_shift (tm_shift (tm_shift (tm_shift u1)))).
    set (u2_4 := tm_shift (tm_shift (tm_shift (tm_shift u2)))).
    set (D4 := FmEq TyW2 (TmApp TyTwo e1 (TmVar 1)) (TmApp TyTwo e2 (TmVar 0)) ::
               FmSub TyW2 TyW2 (TmApp TyTwo e1 (TmVar 1)) W4 ::
               FmSub TyW2 TyW2 (TmVar 0) W4 ::
               FmSub TyW2 TyW2 (TmVar 1) W4 ::
               FmSub aj aj (TmVar 2) u2_4 ::
               FmSub aj aj (TmVar 3) u1_4 ::
               map fm_shift4 Delta).
    assert (Hpm_x2 : has_type (aj :: aj :: G) (tm_ren (up_ren S) pm_v) TyW2)
      by (apply (has_type_ren (aj :: G) (aj :: aj :: G) (up_ren S) pm_v TyW2 Hpm_v); [solve_ctx | intros [|k] a Hk; exact Hk]).
    assert (He1 : has_type G4 e1 TyW2) by (unfold e1; solve_weaken).
    assert (He2 : has_type G4 e2 TyW2) by (unfold e2; solve_weaken).
    assert (HW4 : has_type G4 W4 TyW2) by (unfold W4; solve_weaken).
    assert (HD4 : Forall (wf_fm G4) D4).
    { unfold D4; constructor; [apply WF_Eq; apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity] | reflexivity | exact He2 | apply T_Var; [solve_ctx | reflexivity]] |].
      constructor; [apply WF_Sub; [apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity]] | exact HW4] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | exact HW4] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | exact HW4] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold u2_4; solve_weaken] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold u1_4; solve_weaken] |].
      replace (map fm_shift4 Delta) with (map fm_shift (map fm_shift (map fm_shift (map fm_shift Delta)))) by (rewrite !map_map; reflexivity);
        apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [exact Haj | apply Forall_map_fm_shift; [exact Haj | exact HDel]]]]. }
    set (xi4 := fun i => S (S (S (S i)))).
    assert (Hsh4 : forall t, tm_shift (tm_shift (tm_shift (tm_shift t))) = tm_ren xi4 t)
      by (intro t; unfold tm_shift, xi4; rewrite !tm_ren_comp; reflexivity).
    pose proof (nd_ren Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)
                  G G4 xi4 Delta _ Hbr_j ltac:(solve_ctx) (fun i a Hi => Hi)) as Hbr4_0.
    rewrite fm_ren_prefix_inj_fm in Hbr4_0.
    assert (Hbr4 : muIPV_nd G4 D4 (prefix_inj_fm aj aj aj u1_4 u2_4 W4 (tm_ren (up_ren xi4) br))).
    { unfold u1_4, u2_4, W4; rewrite !Hsh4.
      eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbr4_0); [exact HD4 |].
      intros p Hp; apply in_map_iff in Hp as [q [<- Hq]]; do 6 right; apply in_map_iff; exists q; split; [| exact Hq];
        unfold fm_shift4, fm_shift3, fm_shift, xi4; rewrite !fm_ren_comp; reflexivity. }
    set (bs4 := map (tm_ren (up_ren xi4)) bs).
    assert (Hbs4 : has_type_branches G4 alphas (repeat TyW2 (length alphas)) bs4)
      by (eapply (proj2 has_type_ren_mut); [exact Hbs | solve_ctx | exact Halp | intros i a Hi; exact Hi]).
    assert (Ebr4 : nth_error bs4 j = Some (tm_ren (up_ren xi4) br))
      by (unfold bs4; rewrite nth_error_map, Ebr; reflexivity).
    assert (He1_eq : e1 = TmMap (TyVar j) (TmVar 3) bs4).
    { unfold e1, pm_v, penc_map; simpl penc_k; unfold tm_subst0; cbn [tm_subst scons]; unfold tm_shift; simpl; f_equal.
      unfold bs4; rewrite !map_map; apply map_ext; intro b; rewrite !tm_ren_comp;
        apply tm_ren_ext; intros [|k]; reflexivity. }
    assert (He2_eq : e2 = TmMap (TyVar j) (TmVar 2) bs4).
    { unfold e2, pm_v, penc_map; simpl penc_k; unfold tm_subst0; cbn [tm_subst scons]; unfold tm_shift; simpl; f_equal.
      unfold bs4; rewrite !map_map; apply map_ext; intro b; rewrite !tm_ren_comp;
        apply tm_ren_ext; intros [|k]; reflexivity. }
    assert (Hd5_1 : muIPV_nd G4 D4 (FmEq TyW2 e1 (tm_subst0 (TmVar 3) (tm_ren (up_ren xi4) br)))).
    { rewrite He1_eq; apply ND_Ax; [exact HD4 | apply (Ax_D5_Var Intuitionistic G4 alphas (repeat TyW2 (length alphas)) bs4 j aj TyW2 _ (TmVar 3)
                                                         ltac:(solve_ctx) Halp (forallb_closed_repeat_W2 _) (eq_sym (repeat_length _ _)) Hbs4 Eaj Ebj Ebr4
                                                         (T_Var G4 3 aj ltac:(solve_ctx) eq_refl))]. }
    assert (Hd5_2 : muIPV_nd G4 D4 (FmEq TyW2 e2 (tm_subst0 (TmVar 2) (tm_ren (up_ren xi4) br)))).
    { rewrite He2_eq; apply ND_Ax; [exact HD4 | apply (Ax_D5_Var Intuitionistic G4 alphas (repeat TyW2 (length alphas)) bs4 j aj TyW2 _ (TmVar 2)
                                                         ltac:(solve_ctx) Halp (forallb_closed_repeat_W2 _) (eq_sym (repeat_length _ _)) Hbs4 Eaj Ebj Ebr4
                                                         (T_Var G4 2 aj ltac:(solve_ctx) eq_refl))]. }
    pose proof (ipv_app_cong_nd G4 D4 TyTwo _ _ (TmVar 1) (TmVar 1) eq_refl Hd5_1
                  (ND_EqI _ _ _ _ _ _ HD4 (T_Var G4 1 TyW2 ltac:(solve_ctx) eq_refl))) as Hca1.
    pose proof (ipv_app_cong_nd G4 D4 TyTwo _ _ (TmVar 0) (TmVar 0) eq_refl Hd5_2
                  (ND_EqI _ _ _ _ _ _ HD4 (T_Var G4 0 TyW2 ltac:(solve_ctx) eq_refl))) as Hca2.
    assert (Happ_sub : muIPV_nd G4 D4 (FmSub TyW2 TyW2 (TmApp TyTwo (tm_subst0 (TmVar 3) (tm_ren (up_ren xi4) br)) (TmVar 1)) W4))
      by (eapply ipv_sub_eq_l; [exact Hca1 | apply ND_Hyp; [solve_ctx | exact HD4 | right; left; reflexivity]]).
    assert (Happ_eq : muIPV_nd G4 D4
                        (FmEq TyW2 (TmApp TyTwo (tm_subst0 (TmVar 3) (tm_ren (up_ren xi4) br)) (TmVar 1))
                                   (TmApp TyTwo (tm_subst0 (TmVar 2) (tm_ren (up_ren xi4) br)) (TmVar 0)))).
    { eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hca1 |].
      eapply ipv_eq_trans; [apply ND_Hyp; [solve_ctx | exact HD4 | left; reflexivity] | exact Hca2]. }
    apply (prefix_inj_fm_elim G4 D4 aj aj aj u1_4 u2_4 W4 (tm_ren (up_ren xi4) br)
             (TmVar 3) (TmVar 2) (TmVar 1) (TmVar 0)
             Haj
             ltac:(unfold u1_4; solve_weaken)
             ltac:(unfold u2_4; solve_weaken)
             HW4
             (has_type_ren (aj :: G) (aj :: G4) (up_ren xi4) br TyW2 Hbr_t ltac:(solve_ctx) (fun k a Hk => ltac:(destruct k; exact Hk)))
             (T_Var G4 3 aj ltac:(solve_ctx) eq_refl)
             (T_Var G4 2 aj ltac:(solve_ctx) eq_refl)
             (T_Var G4 1 TyW2 ltac:(solve_ctx) eq_refl)
             (T_Var G4 0 TyW2 ltac:(solve_ctx) eq_refl)
             Hbr4
             (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))))
             (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))
             (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_intror (or_introl eq_refl)))))
             (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_introl eq_refl))))
             Happ_sub Happ_eq).
  - (* TySum K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (k := length alphas); set (cs := repeat TyW2 k).
    assert (Hcs : forallb is_closed cs = true) by apply forallb_closed_repeat_W2.
    assert (Hlen_cs : length alphas = length cs) by (unfold cs, k; symmetry; apply repeat_length).
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    set (sW1 := ty_inst cs K1);     set (sW2 := ty_inst cs K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    assert (HsW1 : is_closed sW1 = true) by (apply is_closed_inst_repeat_W2; exact Hwf1).
    assert (HsW2 : is_closed sW2 = true) by (apply is_closed_inst_repeat_W2; exact Hwf2).
    change (ty_inst alphas (TySum K1 K2)) with (TySum sA1 sA2) in Hu1, Hu2 |- *.
    set (pm_s := penc_map (TySum K1 K2) k (TmVar 0) (map (tm_ren (up_ren S)) bs)).
    assert (Hpm_s : has_type (TySum sA1 sA2 :: G) pm_s TyW2)
      by (apply (has_type_penc_map (TySum K1 K2) _ alphas _ (TmVar 0) ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity) Halp
                   (has_type_branches_weaken G (TySum sA1 sA2) alphas cs bs Hctx ltac:(solve_closed) Halp Hbs)
                   (T_Var (TySum sA1 sA2 :: G) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl))).
    apply (prefix_inj_fm_intro G Delta (TySum sA1 sA2) (TySum sA1 sA2) (TySum sA1 sA2) u1 u2 W0 pm_s
             ltac:(solve_closed) HDel Hu1 Hu2 HW0 Hpm_s).
    set (G4 := TyW2 :: TyW2 :: TySum sA1 sA2 :: TySum sA1 sA2 :: G).
    set (e1 := tm_shift (tm_shift (tm_shift pm_s))).
    set (e2 := tm_shift (tm_shift (tm_ren (up_ren S) pm_s))).
    set (W4 := tm_shift (tm_shift (tm_shift (tm_shift W0)))).
    set (u1_4 := tm_shift (tm_shift (tm_shift (tm_shift u1)))).
    set (u2_4 := tm_shift (tm_shift (tm_shift (tm_shift u2)))).
    set (D4 := FmEq TyW2 (TmApp TyTwo e1 (TmVar 1)) (TmApp TyTwo e2 (TmVar 0)) ::
               FmSub TyW2 TyW2 (TmApp TyTwo e1 (TmVar 1)) W4 ::
               FmSub TyW2 TyW2 (TmVar 0) W4 ::
               FmSub TyW2 TyW2 (TmVar 1) W4 ::
               FmSub (TySum sA1 sA2) (TySum sA1 sA2) (TmVar 2) u2_4 ::
               FmSub (TySum sA1 sA2) (TySum sA1 sA2) (TmVar 3) u1_4 ::
               map fm_shift4 Delta).
    assert (Hpm_x2 : has_type (TySum sA1 sA2 :: TySum sA1 sA2 :: G) (tm_ren (up_ren S) pm_s) TyW2)
      by (apply (has_type_ren (TySum sA1 sA2 :: G) _ (up_ren S) pm_s TyW2 Hpm_s); [solve_ctx | intros [|x] a Hx; exact Hx]).
    assert (He1 : has_type G4 e1 TyW2) by (unfold e1; solve_weaken).
    assert (He2 : has_type G4 e2 TyW2) by (unfold e2; solve_weaken).
    assert (HW4 : has_type G4 W4 TyW2) by (unfold W4; solve_weaken).
    assert (HD4 : Forall (wf_fm G4) D4).
    { unfold D4; constructor; [apply WF_Eq; apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity] | reflexivity | exact He2 | apply T_Var; [solve_ctx | reflexivity]] |].
      constructor; [apply WF_Sub; [apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity]] | exact HW4] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | exact HW4] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | exact HW4] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold u2_4; solve_weaken] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold u1_4; solve_weaken] |].
      replace (map fm_shift4 Delta) with (map fm_shift (map fm_shift (map fm_shift (map fm_shift Delta)))) by (rewrite !map_map; reflexivity);
        apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [solve_closed | apply Forall_map_fm_shift; [solve_closed | exact HDel]]]]. }
    set (xi4 := fun i => S (S (S (S i)))).
    set (bs4 := map (tm_ren (up_ren xi4)) bs).
    assert (Hbs4 : has_type_branches G4 alphas cs bs4)
      by (eapply (proj2 has_type_ren_mut); [exact Hbs | solve_ctx | exact Halp | intros i a Hi; exact Hi]).
    assert (He1_def : e1 = penc_map (TySum K1 K2) k (TmVar 3) bs4).
    { unfold e1, pm_s; unfold tm_shift; rewrite !penc_map_ren by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity).
      cbn [tm_ren]; f_equal; unfold bs4; rewrite !map_map; apply map_ext; intro b;
        rewrite !tm_ren_comp; apply tm_ren_ext; intros [|x]; reflexivity. }
    assert (He2_def : e2 = penc_map (TySum K1 K2) k (TmVar 2) bs4).
    { unfold e2, pm_s; unfold tm_shift; rewrite !penc_map_ren by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity).
      cbn [tm_ren up_ren]; f_equal; unfold bs4; rewrite !map_map; apply map_ext; intro b;
        rewrite !tm_ren_comp; apply tm_ren_ext; intros [|x]; reflexivity. }
    assert (HsumL_eq : forall Ga Da bsa v,
      Forall (wf_fm Ga) Da ->
      has_type_branches Ga alphas cs bsa ->
      has_type Ga v sA1 ->
      muIPV_nd Ga Da
        (FmEq TyW2 (penc_map (TySum K1 K2) k (TmInl sA1 sA2 v) bsa)
                   (TmCons TyTwo TmFalse (penc_map K1 k v bsa)))).
    { intros Ga Da bsa v HDa Hbsa Hv.
      pose proof (has_type_wf_ctx _ _ _ Hv) as Hctxa.
      assert (Hd5 : muIPV_nd Ga Da
                      (FmEq (TySum sW1 sW2) (TmMap (TySum K1 K2) (TmInl sA1 sA2 v) bsa)
                                            (TmInl sW1 sW2 (TmMap K1 v bsa))))
        by (apply ND_Ax; [exact HDa | apply (Ax_D5_SumL Intuitionistic Ga K1 K2 alphas cs bsa v Hctxa Hwf1 Hwf2 Halp Hcs Hlen_cs Hbsa Hv)]).
      assert (HPS : has_type (TySum sW1 sW2 :: Ga) (penc_k k (TySum K1 K2)) TyW2)
        by (apply closed1_weaken_ctx; [solve_closed | exact Hctxa | apply (has_type_penc_k (TySum K1 K2) k ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity))]).
      pose proof (ipv_eq_cong Ga Da (TySum sW1 sW2) TyW2 _ _ _ HPS Hd5) as Hc1.
      assert (Hm1 : has_type Ga (TmMap K1 v bsa) sW1)
        by (apply (T_Map Ga K1 alphas cs v bsa Hctxa Hwf1 Halp Hcs Hlen_cs Hv Hbsa)).
      assert (HP1 : has_type [sW1] (penc_k k K1) TyW2) by (apply has_type_penc_k; exact Hwf1).
      assert (HP2 : has_type [sW2] (penc_k k K2) TyW2) by (apply has_type_penc_k; exact Hwf2).
      assert (Hb_case : muIPV_nd Ga Da
                          (FmEq TyW2 (tm_subst0 (TmInl sW1 sW2 (TmMap K1 v bsa)) (penc_k k (TySum K1 K2)))
                                     (TmCons TyTwo TmFalse (penc_map K1 k v bsa)))).
      { simpl penc_k; unfold tm_subst0 at 1; cbn [tm_subst scons].
        assert (Hc_l : tm_subst (up_tm (scons (TmInl sW1 sW2 (TmMap K1 v bsa)) TmVar)) (TmCons TyTwo TmFalse (penc_k k K1)) =
                       TmCons TyTwo TmFalse (penc_k k K1))
          by (unfold TmCons; cbn [tm_subst]; do 3 f_equal; exact (closed1_subst_up sW1 TyW2 _ _ HP1)).
        assert (Hc_r : tm_subst (up_tm (scons (TmInl sW1 sW2 (TmMap K1 v bsa)) TmVar)) (TmCons TyTwo TmTrue (penc_k k K2)) =
                       TmCons TyTwo TmTrue (penc_k k K2))
          by (unfold TmCons; cbn [tm_subst]; do 3 f_equal; exact (closed1_subst_up sW2 TyW2 _ _ HP2)).
        rewrite Hc_l, Hc_r.
        pose proof (Ax_D3_BetaL Intuitionistic Ga sW1 sW2 TyW2 (TmMap K1 v bsa)
                      (TmCons TyTwo TmFalse (penc_k k K1)) (TmCons TyTwo TmTrue (penc_k k K2))
                      HsW2 Hm1
                      (has_type_Cons (sW1 :: Ga) TyTwo _ _ (has_type_False (sW1 :: Ga) ltac:(solve_ctx)) (closed1_weaken_ctx sW1 TyW2 _ Ga HsW1 Hctxa HP1))
                      (has_type_Cons (sW2 :: Ga) TyTwo _ _ (has_type_True (sW2 :: Ga) ltac:(solve_ctx)) (closed1_weaken_ctx sW2 TyW2 _ Ga HsW2 Hctxa HP2))) as Hax.
        assert (Hrhs : tm_subst0 (TmMap K1 v bsa) (TmCons TyTwo TmFalse (penc_k k K1)) =
                       TmCons TyTwo TmFalse (penc_map K1 k v bsa))
          by (unfold tm_subst0, penc_map, TmCons; cbn [tm_subst]; do 3 f_equal;
              exact (closed1_subst0_subst sW1 TyW2 _ (TmVar 0) _ HP1)).
        rewrite Hrhs in Hax; apply ND_Ax; [exact HDa | exact Hax]. }
      eapply ipv_eq_trans; [exact Hc1 | exact Hb_case]. }
    assert (HsumR_eq : forall Ga Da bsa v,
      Forall (wf_fm Ga) Da ->
      has_type_branches Ga alphas cs bsa ->
      has_type Ga v sA2 ->
      muIPV_nd Ga Da
        (FmEq TyW2 (penc_map (TySum K1 K2) k (TmInr sA1 sA2 v) bsa)
                   (TmCons TyTwo TmTrue (penc_map K2 k v bsa)))).
    { intros Ga Da bsa v HDa Hbsa Hv.
      pose proof (has_type_wf_ctx _ _ _ Hv) as Hctxa.
      assert (Hd5 : muIPV_nd Ga Da
                      (FmEq (TySum sW1 sW2) (TmMap (TySum K1 K2) (TmInr sA1 sA2 v) bsa)
                                            (TmInr sW1 sW2 (TmMap K2 v bsa))))
        by (apply ND_Ax; [exact HDa | apply (Ax_D5_SumR Intuitionistic Ga K1 K2 alphas cs bsa v Hctxa Hwf1 Hwf2 Halp Hcs Hlen_cs Hbsa Hv)]).
      assert (HPS : has_type (TySum sW1 sW2 :: Ga) (penc_k k (TySum K1 K2)) TyW2)
        by (apply closed1_weaken_ctx; [solve_closed | exact Hctxa | apply (has_type_penc_k (TySum K1 K2) k ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity))]).
      pose proof (ipv_eq_cong Ga Da (TySum sW1 sW2) TyW2 _ _ _ HPS Hd5) as Hc1.
      assert (Hm2 : has_type Ga (TmMap K2 v bsa) sW2)
        by (apply (T_Map Ga K2 alphas cs v bsa Hctxa Hwf2 Halp Hcs Hlen_cs Hv Hbsa)).
      assert (HP1 : has_type [sW1] (penc_k k K1) TyW2) by (apply has_type_penc_k; exact Hwf1).
      assert (HP2 : has_type [sW2] (penc_k k K2) TyW2) by (apply has_type_penc_k; exact Hwf2).
      assert (Hb_case : muIPV_nd Ga Da
                          (FmEq TyW2 (tm_subst0 (TmInr sW1 sW2 (TmMap K2 v bsa)) (penc_k k (TySum K1 K2)))
                                     (TmCons TyTwo TmTrue (penc_map K2 k v bsa)))).
      { simpl penc_k; unfold tm_subst0 at 1; cbn [tm_subst scons].
        assert (Hc_l : tm_subst (up_tm (scons (TmInr sW1 sW2 (TmMap K2 v bsa)) TmVar)) (TmCons TyTwo TmFalse (penc_k k K1)) =
                       TmCons TyTwo TmFalse (penc_k k K1))
          by (unfold TmCons; cbn [tm_subst]; do 3 f_equal; exact (closed1_subst_up sW1 TyW2 _ _ HP1)).
        assert (Hc_r : tm_subst (up_tm (scons (TmInr sW1 sW2 (TmMap K2 v bsa)) TmVar)) (TmCons TyTwo TmTrue (penc_k k K2)) =
                       TmCons TyTwo TmTrue (penc_k k K2))
          by (unfold TmCons; cbn [tm_subst]; do 3 f_equal; exact (closed1_subst_up sW2 TyW2 _ _ HP2)).
        rewrite Hc_l, Hc_r.
        pose proof (Ax_D3_BetaR Intuitionistic Ga sW1 sW2 TyW2 (TmMap K2 v bsa)
                      (TmCons TyTwo TmFalse (penc_k k K1)) (TmCons TyTwo TmTrue (penc_k k K2))
                      HsW1 Hm2
                      (has_type_Cons (sW1 :: Ga) TyTwo _ _ (has_type_False (sW1 :: Ga) ltac:(solve_ctx)) (closed1_weaken_ctx sW1 TyW2 _ Ga HsW1 Hctxa HP1))
                      (has_type_Cons (sW2 :: Ga) TyTwo _ _ (has_type_True (sW2 :: Ga) ltac:(solve_ctx)) (closed1_weaken_ctx sW2 TyW2 _ Ga HsW2 Hctxa HP2))) as Hax.
        assert (Hrhs : tm_subst0 (TmMap K2 v bsa) (TmCons TyTwo TmTrue (penc_k k K2)) =
                       TmCons TyTwo TmTrue (penc_map K2 k v bsa))
          by (unfold tm_subst0, penc_map, TmCons; cbn [tm_subst]; do 3 f_equal;
              exact (closed1_subst0_subst sW2 TyW2 _ (TmVar 0) _ HP2)).
        rewrite Hrhs in Hax; apply ND_Ax; [exact HDa | exact Hax]. }
      eapply ipv_eq_trans; [exact Hc1 | exact Hb_case]. }
    assert (Hsh4 : forall t, tm_shift (tm_shift (tm_shift (tm_shift t))) = tm_ren xi4 t)
      by (intro t; unfold tm_shift, xi4; rewrite !tm_ren_comp; reflexivity).
    assert (Hbr_G4 : forall j aj bj4,
      nth_error alphas j = Some aj ->
      nth_error bs4 j = Some bj4 ->
      muIPV_nd G4 D4 (prefix_inj_fm aj (TySum sA1 sA2) (TySum sA1 sA2) u1_4 u2_4 W4 bj4)).
    { intros j aj bj4 Eaj Ebj4.
      unfold bs4 in Ebj4; rewrite nth_error_map in Ebj4.
      destruct (nth_error bs j) as [bj|] eqn:Ebj; simpl in Ebj4; [inversion Ebj4; subst bj4 | discriminate].
      pose proof (nd_ren Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)
                    G G4 xi4 Delta _ (Hbr j aj bj Eaj Ebj) ltac:(solve_ctx) (fun i a Hi => Hi)) as Hr0.
      rewrite fm_ren_prefix_inj_fm in Hr0; unfold u1_4, u2_4, W4; rewrite !Hsh4.
      eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hr0); [exact HD4 |].
      intros p Hp; apply in_map_iff in Hp as [q [<- Hq]]; do 6 right; apply in_map_iff; exists q; split; [| exact Hq];
        unfold fm_shift4, fm_shift3, fm_shift, xi4; rewrite !fm_ren_comp; reflexivity. }
    set (Goal4 := FmAnd (FmEq (TySum sA1 sA2) (TmVar 3) (TmVar 2)) (FmEq TyW2 (TmVar 1) (TmVar 0))).
    assert (HwGoal4 : wf_fm G4 Goal4)
      by (apply WF_And; apply WF_Eq; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity | solve_ctx | reflexivity | solve_ctx | reflexivity]).
    assert (Hx1_4 : has_type G4 (TmVar 3) (TySum sA1 sA2)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hx2_4 : has_type G4 (TmVar 2) (TySum sA1 sA2)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hexh1 : muIPV_nd G4 D4
                      (FmOr (FmBExistsSub sA1 (TySum sA1 sA2) (TmVar 3)
                              (FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0))))
                            (FmBExistsSub sA2 (TySum sA1 sA2) (TmVar 3)
                              (FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0))))))
      by (apply ND_Ax; [exact HD4 | apply (Ax_D3_Exhaust Intuitionistic G4 sA1 sA2 (TmVar 3) Hx1_4)]).
    eapply ND_OrE; [exact Hexh1 | |].
    + (* x1 = TmInl v1 *)
      set (Ex1L := FmBExistsSub sA1 (TySum sA1 sA2) (TmVar 3)
                     (FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0)))).
      assert (HwEx1L : wf_fm G4 Ex1L)
        by (eapply wf_fm_BExistsSub; [exact HsA1 | exact Hx1_4 | apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply T_Inl; [exact HsA2 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G4 (Ex1L :: D4) sA1 (TySum sA1 sA2) (TmVar 3)
                (FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0))) Goal4
                HwGoal4 Hx1_4 (ND_Hyp _ _ G4 (Ex1L :: D4) Ex1L ltac:(solve_ctx) (Forall_cons _ HwEx1L HD4) (or_introl eq_refl))).
      set (G5 := sA1 :: G4).
      set (D5 := FmSub sA1 (TySum sA1 sA2) (TmVar 0) (TmVar 4) ::
                 FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0)) ::
                 map fm_shift (Ex1L :: D4)).
      assert (Hv1 : has_type G5 (TmVar 0) sA1) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hx2_5 : has_type G5 (TmVar 3) (TySum sA1 sA2)) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (HD5 : Forall (wf_fm G5) D5).
      { unfold D5; constructor; [apply WF_Sub; [exact Hv1 | apply T_Var; [solve_ctx | reflexivity]] |].
        constructor; [apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply T_Inl; auto] |].
        apply Forall_map_fm_shift; [exact HsA1 | constructor; auto]. }
      set (Goal5 := fm_shift Goal4).
      assert (HwGoal5 : wf_fm G5 Goal5) by (apply wf_fm_weaken; [exact HsA1 | exact HwGoal4]).
      assert (Hexh2 : muIPV_nd G5 D5
                        (FmOr (FmBExistsSub sA1 (TySum sA1 sA2) (TmVar 3)
                                (FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0))))
                              (FmBExistsSub sA2 (TySum sA1 sA2) (TmVar 3)
                                (FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0))))))
        by (apply ND_Ax; [exact HD5 | apply (Ax_D3_Exhaust Intuitionistic G5 sA1 sA2 (TmVar 3) Hx2_5)]).
      eapply ND_OrE; [exact Hexh2 | |].
      * (* x1 = TmInl v1, x2 = TmInl v2 *)
        set (Ex2L := FmBExistsSub sA1 (TySum sA1 sA2) (TmVar 3)
                       (FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0)))).
        assert (HwEx2L : wf_fm G5 Ex2L)
          by (eapply wf_fm_BExistsSub; [exact HsA1 | exact Hx2_5 | apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply T_Inl; [exact HsA2 | apply T_Var; [solve_ctx | reflexivity]]]]).
        eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G5 (Ex2L :: D5) sA1 (TySum sA1 sA2) (TmVar 3)
                  (FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0))) Goal5
                  HwGoal5 Hx2_5 (ND_Hyp _ _ G5 (Ex2L :: D5) Ex2L ltac:(solve_ctx) (Forall_cons _ HwEx2L HD5) (or_introl eq_refl))).
        set (G6 := sA1 :: G5).
        set (D6 := FmSub sA1 (TySum sA1 sA2) (TmVar 0) (TmVar 4) ::
                   FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0)) ::
                   map fm_shift (Ex2L :: D5)).
        assert (Hv2_6 : has_type G6 (TmVar 0) sA1) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (Hv1_6 : has_type G6 (TmVar 1) sA1) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (Hq2_6 : has_type G6 (TmVar 2) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (Hq1_6 : has_type G6 (TmVar 3) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (HD6 : Forall (wf_fm G6) D6).
        { unfold D6; constructor; [apply WF_Sub; [exact Hv2_6 | apply T_Var; [solve_ctx | reflexivity]] |].
          constructor; [apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply T_Inl; auto] |].
          apply Forall_map_fm_shift; [exact HsA1 | constructor; auto]. }
        set (bs6 := map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs4)).
        assert (Hbs6 : has_type_branches G6 alphas cs bs6)
          by (repeat (apply has_type_branches_weaken; [solve_ctx | solve_closed | exact Halp |]); exact Hbs4).
        set (W6 := tm_shift (tm_shift W4)).
        assert (HW6 : has_type G6 W6 TyW2) by (unfold W6; solve_weaken).
        assert (Hx1_eq : muIPV_nd G6 D6 (FmEq (TySum sA1 sA2) (TmVar 5) (TmInl sA1 sA2 (TmVar 1))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | right; right; right; right; left; reflexivity]).
        assert (Hx2_eq : muIPV_nd G6 D6 (FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | right; left; reflexivity]).
        assert (Hv1_sub_x1 : muIPV_nd G6 D6 (FmSub sA1 (TySum sA1 sA2) (TmVar 1) (TmVar 5)))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | right; right; right; left; reflexivity]).
        assert (Hv2_sub_x2 : muIPV_nd G6 D6 (FmSub sA1 (TySum sA1 sA2) (TmVar 0) (TmVar 4)))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | left; reflexivity]).
        assert (Hx1_sub_u1 : muIPV_nd G6 D6 (FmSub (TySum sA1 sA2) (TySum sA1 sA2) (TmVar 5) (tm_shift (tm_shift u1_4))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 11 right; left; reflexivity]).
        assert (Hx2_sub_u2 : muIPV_nd G6 D6 (FmSub (TySum sA1 sA2) (TySum sA1 sA2) (TmVar 4) (tm_shift (tm_shift u2_4))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 10 right; left; reflexivity]).
        assert (Hq1_W : muIPV_nd G6 D6 (FmSub TyW2 TyW2 (TmVar 3) W6))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 9 right; left; reflexivity]).
        assert (Hq2_W : muIPV_nd G6 D6 (FmSub TyW2 TyW2 (TmVar 2) W6))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 8 right; left; reflexivity]).
        assert (Happ_W0 : muIPV_nd G6 D6 (FmSub TyW2 TyW2 (TmApp TyTwo (tm_shift (tm_shift e1)) (TmVar 3)) W6))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 7 right; left; reflexivity]).
        assert (Happ_eq0 : muIPV_nd G6 D6 (FmEq TyW2 (TmApp TyTwo (tm_shift (tm_shift e1)) (TmVar 3))
                                                     (TmApp TyTwo (tm_shift (tm_shift e2)) (TmVar 2))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 6 right; left; reflexivity]).
        assert (He1_6 : tm_shift (tm_shift e1) = penc_map (TySum K1 K2) k (TmVar 5) bs6)
          by (rewrite He1_def; unfold tm_shift; rewrite !penc_map_ren by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity); reflexivity).
        assert (He2_6 : tm_shift (tm_shift e2) = penc_map (TySum K1 K2) k (TmVar 4) bs6)
          by (rewrite He2_def; unfold tm_shift; rewrite !penc_map_ren by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity); reflexivity).
        rewrite He1_6 in Happ_W0, Happ_eq0; rewrite He2_6 in Happ_eq0.
        assert (Hf_pm6 : has_type (TySum sA1 sA2 :: G6)
                           (penc_map (TySum K1 K2) k (TmVar 0) (map (tm_ren (up_ren S)) bs6)) TyW2)
          by (apply (has_type_penc_map (TySum K1 K2) _ alphas _ (TmVar 0) ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity) Halp
                       (has_type_branches_weaken G6 (TySum sA1 sA2) alphas cs bs6 ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs6)
                       (T_Var (TySum sA1 sA2 :: G6) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl))).
        assert (Hbs6_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs6) = bs6).
        { intro w; rewrite map_map; transitivity (map (fun x => x) bs6); [| apply map_id];
            apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|x]; reflexivity. }
        pose proof (ipv_eq_cong G6 D6 (TySum sA1 sA2) TyW2 _ _ _ Hf_pm6 Hx1_eq) as Hce1;
          unfold tm_subst0 in Hce1 at 1 2; rewrite !penc_map_subst in Hce1 by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity);
          rewrite !Hbs6_sub in Hce1; cbn [tm_subst scons] in Hce1.
        pose proof (ipv_eq_cong G6 D6 (TySum sA1 sA2) TyW2 _ _ _ Hf_pm6 Hx2_eq) as Hce2;
          unfold tm_subst0 in Hce2 at 1 2; rewrite !penc_map_subst in Hce2 by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity);
          rewrite !Hbs6_sub in Hce2; cbn [tm_subst scons] in Hce2.
        pose proof (ipv_eq_trans _ _ _ _ _ _ Hce1 (HsumL_eq G6 D6 bs6 (TmVar 1) HD6 Hbs6 Hv1_6)) as Hpe1.
        pose proof (ipv_eq_trans _ _ _ _ _ _ Hce2 (HsumL_eq G6 D6 bs6 (TmVar 0) HD6 Hbs6 Hv2_6)) as Hpe2.
        assert (Hpm1_v1 : has_type G6 (penc_map K1 k (TmVar 1) bs6) TyW2)
          by (apply (has_type_penc_map K1 G6 alphas bs6 (TmVar 1) Hwf1 Halp Hbs6 Hv1_6)).
        assert (Hpm1_v2 : has_type G6 (penc_map K1 k (TmVar 0) bs6) TyW2)
          by (apply (has_type_penc_map K1 G6 alphas bs6 (TmVar 0) Hwf1 Halp Hbs6 Hv2_6)).
        assert (Hae1 : muIPV_nd G6 D6
                         (FmEq TyW2 (TmApp TyTwo (penc_map (TySum K1 K2) k (TmVar 5) bs6) (TmVar 3))
                                    (TmCons TyTwo TmFalse (TmApp TyTwo (penc_map K1 k (TmVar 1) bs6) (TmVar 3))))).
        { eapply ipv_eq_trans;
            [ apply ipv_app_cong_nd; [reflexivity | exact Hpe1 | apply ND_EqI; [exact HD6 | exact Hq1_6]]
            | apply app_cons_nd; [reflexivity | exact HD6 | apply has_type_False; solve_ctx | exact Hpm1_v1 | exact Hq1_6] ]. }
        assert (Hae2 : muIPV_nd G6 D6
                         (FmEq TyW2 (TmApp TyTwo (penc_map (TySum K1 K2) k (TmVar 4) bs6) (TmVar 2))
                                    (TmCons TyTwo TmFalse (TmApp TyTwo (penc_map K1 k (TmVar 0) bs6) (TmVar 2))))).
        { eapply ipv_eq_trans;
            [ apply ipv_app_cong_nd; [reflexivity | exact Hpe2 | apply ND_EqI; [exact HD6 | exact Hq2_6]]
            | apply app_cons_nd; [reflexivity | exact HD6 | apply has_type_False; solve_ctx | exact Hpm1_v2 | exact Hq2_6] ]. }
        assert (Hcons_eq : muIPV_nd G6 D6
                             (FmEq TyW2 (TmCons TyTwo TmFalse (TmApp TyTwo (penc_map K1 k (TmVar 1) bs6) (TmVar 3)))
                                        (TmCons TyTwo TmFalse (TmApp TyTwo (penc_map K1 k (TmVar 0) bs6) (TmVar 2))))).
        { eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hae1 | eapply ipv_eq_trans; [exact Happ_eq0 | exact Hae2]]. }
        pose proof (proj2 (cons_inj_nd G6 D6 TyTwo _ _ _ _ eq_refl Hcons_eq)) as Happ1_eq.
        assert (Happ1_W : muIPV_nd G6 D6 (FmSub TyW2 TyW2 (TmApp TyTwo (penc_map K1 k (TmVar 1) bs6) (TmVar 3)) W6)).
        { eapply ipv_sub_trans;
            [ apply tl_sub_cons_nd; [exact HD6 | apply has_type_False; solve_ctx | apply has_type_App; [reflexivity | exact Hpm1_v1 | exact Hq1_6]]
            | eapply ipv_sub_eq_l; [exact Hae1 | exact Happ_W0] ]. }
        assert (HIH1 : muIPV_nd G6 D6
                         (prefix_inj_fm sA1 sA1 sA1 (TmVar 1) (TmVar 0) W6
                           (penc_map K1 k (TmVar 0) (map (tm_ren (up_ren S)) bs6)))).
        { apply (IH1 G6 D6 alphas bs6 (TmVar 1) (TmVar 0) W6 Hwf1 Halp HD6 Hbs6 Hv1_6 Hv2_6 HW6).
          intros j aj bj6 Eaj Ebj6.
          assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp Eaj)).
          unfold bs6 in Ebj6; rewrite !nth_error_map in Ebj6.
          destruct (nth_error bs4 j) as [bj4|] eqn:Ebj4; simpl in Ebj6; [inversion Ebj6; subst bj6 | discriminate].
          pose proof (Hbr_G4 j aj bj4 Eaj Ebj4) as Hpf4.
          pose proof (nd_ren Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)
                        G4 G6 (fun i => S (S i)) D4 _ Hpf4 ltac:(solve_ctx) (fun i a Hi => Hi)) as Hpf6_0.
          rewrite fm_ren_prefix_inj_fm in Hpf6_0.
          assert (Hpf6 : muIPV_nd G6 D6
                           (prefix_inj_fm aj (TySum sA1 sA2) (TySum sA1 sA2)
                             (tm_shift (tm_shift u1_4)) (tm_shift (tm_shift u2_4)) W6
                             (tm_ren (up_ren S) (tm_ren (up_ren S) bj4)))).
          { assert (Hbj_eq : tm_ren (up_ren (fun i => S (S i))) bj4 = tm_ren (up_ren S) (tm_ren (up_ren S) bj4))
              by (rewrite !tm_ren_comp; apply tm_ren_ext; intros [|x]; reflexivity).
            assert (Hs2 : forall t, tm_ren (fun i => S (S i)) t = tm_shift (tm_shift t))
              by (intro t; unfold tm_shift; rewrite !tm_ren_comp; reflexivity).
            unfold W6; rewrite <- Hbj_eq, <- !Hs2.
            eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hpf6_0); [exact HD6 |].
            intros p Hp; apply in_map_iff in Hp as [q [<- Hq]].
            do 6 right; replace (fm_ren (fun i => S (S i)) q) with (fm_shift (fm_shift q))
              by (unfold fm_shift; rewrite !fm_ren_comp; reflexivity).
            apply in_map, in_map; exact Hq. }
          assert (Hv1_u1 : muIPV_nd G6 D6 (FmSub sA1 (TySum sA1 sA2) (TmVar 1) (tm_shift (tm_shift u1_4))))
            by (eapply ipv_sub_trans; [exact Hv1_sub_x1 | exact Hx1_sub_u1]).
          assert (Hv2_u2 : muIPV_nd G6 D6 (FmSub sA1 (TySum sA1 sA2) (TmVar 0) (tm_shift (tm_shift u2_4))))
            by (eapply ipv_sub_trans; [exact Hv2_sub_x2 | exact Hx2_sub_u2]).
          destruct (has_type_branches_nth G6 alphas cs bs6 j aj TyW2 Hbs6 Eaj (nth_error_repeat_W2 k j ltac:(unfold k; apply nth_error_Some; rewrite Eaj; discriminate))) as [br6 [Ebr6 Hbr6]].
          unfold bs6 in Ebr6; rewrite !nth_error_map, Ebj4 in Ebr6; inversion Ebr6; subst br6.
          exact (prefix_inj_fm_mono_u G6 D6 aj (TySum sA1 sA2) (TySum sA1 sA2) sA1 sA1
                   (tm_shift (tm_shift u1_4)) (tm_shift (tm_shift u2_4)) (TmVar 1) (TmVar 0) W6
                   (tm_ren (up_ren S) (tm_ren (up_ren S) bj4))
                   Haj HD6
                   ltac:(solve_weaken; unfold u1_4; solve_weaken)
                   ltac:(solve_weaken; unfold u2_4; solve_weaken)
                   Hv1_6 Hv2_6 HW6 Hbr6 Hpf6 Hv1_u1 Hv2_u2). }
        assert (Hpm1_br : has_type (sA1 :: G6) (penc_map K1 k (TmVar 0) (map (tm_ren (up_ren S)) bs6)) TyW2)
          by (apply (has_type_penc_map K1 (sA1 :: G6) alphas _ (TmVar 0) Hwf1 Halp
                       (has_type_branches_weaken G6 sA1 alphas cs bs6 ltac:(solve_ctx) HsA1 Halp Hbs6)
                       (T_Var (sA1 :: G6) 0 sA1 ltac:(solve_ctx) eq_refl))).
        assert (Hpm1_sub : forall w, tm_subst0 w (penc_map K1 k (TmVar 0) (map (tm_ren (up_ren S)) bs6)) = penc_map K1 k w bs6).
        { intro w; unfold tm_subst0; rewrite penc_map_subst by exact Hwf1; rewrite Hbs6_sub; reflexivity. }
        pose proof (prefix_inj_fm_elim G6 D6 sA1 sA1 sA1 (TmVar 1) (TmVar 0) W6
                      (penc_map K1 k (TmVar 0) (map (tm_ren (up_ren S)) bs6))
                      (TmVar 1) (TmVar 0) (TmVar 3) (TmVar 2)
                      HsA1 Hv1_6 Hv2_6 HW6 Hpm1_br Hv1_6 Hv2_6 Hq1_6 Hq2_6 HIH1
                      (sub_refl_nd sA1 G6 D6 _ HsA1 HD6 Hv1_6)
                      (sub_refl_nd sA1 G6 D6 _ HsA1 HD6 Hv2_6)
                      Hq1_W Hq2_W
                      ltac:(rewrite Hpm1_sub; exact Happ1_W)
                      ltac:(rewrite !Hpm1_sub; exact Happ1_eq)) as Hres1.
        assert (Hf_inl6 : has_type (sA1 :: G6) (TmInl sA1 sA2 (TmVar 0)) (TySum sA1 sA2))
          by (apply T_Inl; [exact HsA2 | apply T_Var; [solve_ctx | reflexivity]]).
        pose proof (ipv_eq_cong G6 D6 sA1 (TySum sA1 sA2) _ _ _ Hf_inl6 (ND_AndE1 _ _ _ _ _ _ Hres1)) as Hinl_v.
        unfold tm_subst0 in Hinl_v; simpl in Hinl_v.
        change (fm_shift Goal5) with (FmAnd (FmEq (TySum sA1 sA2) (TmVar 5) (TmVar 4)) (FmEq TyW2 (TmVar 3) (TmVar 2))).
        apply ND_AndI;
          [ eapply ipv_eq_trans; [exact Hx1_eq | eapply ipv_eq_trans; [exact Hinl_v | apply ipv_eq_sym; exact Hx2_eq]]
          | exact (ND_AndE2 _ _ _ _ _ _ Hres1) ].
      * (* x1 = TmInl v1, x2 = TmInr v2 -> tag mismatch False = True -> Bot *)
        set (Ex2R := FmBExistsSub sA2 (TySum sA1 sA2) (TmVar 3)
                       (FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0)))).
        assert (HwEx2R : wf_fm G5 Ex2R)
          by (eapply wf_fm_BExistsSub; [exact HsA2 | exact Hx2_5 | apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply T_Inr; [exact HsA1 | apply T_Var; [solve_ctx | reflexivity]]]]).
        eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G5 (Ex2R :: D5) sA2 (TySum sA1 sA2) (TmVar 3)
                  (FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0))) Goal5
                  HwGoal5 Hx2_5 (ND_Hyp _ _ G5 (Ex2R :: D5) Ex2R ltac:(solve_ctx) (Forall_cons _ HwEx2R HD5) (or_introl eq_refl))).
        set (G6 := sA2 :: G5).
        set (D6 := FmSub sA2 (TySum sA1 sA2) (TmVar 0) (TmVar 4) ::
                   FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0)) ::
                   map fm_shift (Ex2R :: D5)).
        assert (Hv2_6 : has_type G6 (TmVar 0) sA2) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (Hv1_6 : has_type G6 (TmVar 1) sA1) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (Hq2_6 : has_type G6 (TmVar 2) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (Hq1_6 : has_type G6 (TmVar 3) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (HD6 : Forall (wf_fm G6) D6).
        { unfold D6; constructor; [apply WF_Sub; [exact Hv2_6 | apply T_Var; [solve_ctx | reflexivity]] |].
          constructor; [apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply T_Inr; auto] |].
          apply Forall_map_fm_shift; [exact HsA2 | constructor; auto]. }
        set (bs6 := map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs4)).
        assert (Hbs6 : has_type_branches G6 alphas cs bs6)
          by (repeat (apply has_type_branches_weaken; [solve_ctx | solve_closed | exact Halp |]); exact Hbs4).
        assert (Hx1_eq : muIPV_nd G6 D6 (FmEq (TySum sA1 sA2) (TmVar 5) (TmInl sA1 sA2 (TmVar 1))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | right; right; right; right; left; reflexivity]).
        assert (Hx2_eq : muIPV_nd G6 D6 (FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | right; left; reflexivity]).
        assert (Happ_eq0 : muIPV_nd G6 D6 (FmEq TyW2 (TmApp TyTwo (tm_shift (tm_shift e1)) (TmVar 3))
                                                     (TmApp TyTwo (tm_shift (tm_shift e2)) (TmVar 2))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 6 right; left; reflexivity]).
        assert (He1_6 : tm_shift (tm_shift e1) = penc_map (TySum K1 K2) k (TmVar 5) bs6)
          by (rewrite He1_def; unfold tm_shift; rewrite !penc_map_ren by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity); reflexivity).
        assert (He2_6 : tm_shift (tm_shift e2) = penc_map (TySum K1 K2) k (TmVar 4) bs6)
          by (rewrite He2_def; unfold tm_shift; rewrite !penc_map_ren by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity); reflexivity).
        rewrite He1_6, He2_6 in Happ_eq0.
        assert (Hf_pm6 : has_type (TySum sA1 sA2 :: G6)
                           (penc_map (TySum K1 K2) k (TmVar 0) (map (tm_ren (up_ren S)) bs6)) TyW2)
          by (apply (has_type_penc_map (TySum K1 K2) _ alphas _ (TmVar 0) ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity) Halp
                       (has_type_branches_weaken G6 (TySum sA1 sA2) alphas cs bs6 ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs6)
                       (T_Var (TySum sA1 sA2 :: G6) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl))).
        assert (Hbs6_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs6) = bs6).
        { intro w; rewrite map_map; transitivity (map (fun x => x) bs6); [| apply map_id];
            apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|x]; reflexivity. }
        pose proof (ipv_eq_cong G6 D6 (TySum sA1 sA2) TyW2 _ _ _ Hf_pm6 Hx1_eq) as Hce1;
          unfold tm_subst0 in Hce1 at 1 2; rewrite !penc_map_subst in Hce1 by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity);
          rewrite !Hbs6_sub in Hce1; cbn [tm_subst scons] in Hce1.
        pose proof (ipv_eq_cong G6 D6 (TySum sA1 sA2) TyW2 _ _ _ Hf_pm6 Hx2_eq) as Hce2;
          unfold tm_subst0 in Hce2 at 1 2; rewrite !penc_map_subst in Hce2 by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity);
          rewrite !Hbs6_sub in Hce2; cbn [tm_subst scons] in Hce2.
        pose proof (ipv_eq_trans _ _ _ _ _ _ Hce1 (HsumL_eq G6 D6 bs6 (TmVar 1) HD6 Hbs6 Hv1_6)) as Hpe1.
        pose proof (ipv_eq_trans _ _ _ _ _ _ Hce2 (HsumR_eq G6 D6 bs6 (TmVar 0) HD6 Hbs6 Hv2_6)) as Hpe2.
        assert (Hae1 : muIPV_nd G6 D6
                         (FmEq TyW2 (TmApp TyTwo (penc_map (TySum K1 K2) k (TmVar 5) bs6) (TmVar 3))
                                    (TmCons TyTwo TmFalse (TmApp TyTwo (penc_map K1 k (TmVar 1) bs6) (TmVar 3))))).
        { eapply ipv_eq_trans;
            [ apply ipv_app_cong_nd; [reflexivity | exact Hpe1 | apply ND_EqI; [exact HD6 | exact Hq1_6]]
            | apply app_cons_nd; [reflexivity | exact HD6 | apply has_type_False; solve_ctx | apply (has_type_penc_map K1 G6 alphas bs6 (TmVar 1) Hwf1 Halp Hbs6 Hv1_6) | exact Hq1_6] ]. }
        assert (Hae2 : muIPV_nd G6 D6
                         (FmEq TyW2 (TmApp TyTwo (penc_map (TySum K1 K2) k (TmVar 4) bs6) (TmVar 2))
                                    (TmCons TyTwo TmTrue (TmApp TyTwo (penc_map K2 k (TmVar 0) bs6) (TmVar 2))))).
        { eapply ipv_eq_trans;
            [ apply ipv_app_cong_nd; [reflexivity | exact Hpe2 | apply ND_EqI; [exact HD6 | exact Hq2_6]]
            | apply app_cons_nd; [reflexivity | exact HD6 | apply has_type_True; solve_ctx | apply (has_type_penc_map K2 G6 alphas bs6 (TmVar 0) Hwf2 Halp Hbs6 Hv2_6) | exact Hq2_6] ]. }
        assert (Hcons_eq : muIPV_nd G6 D6
                             (FmEq TyW2 (TmCons TyTwo TmFalse (TmApp TyTwo (penc_map K1 k (TmVar 1) bs6) (TmVar 3)))
                                        (TmCons TyTwo TmTrue  (TmApp TyTwo (penc_map K2 k (TmVar 0) bs6) (TmVar 2)))))
          by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hae1 | eapply ipv_eq_trans; [exact Happ_eq0 | exact Hae2]]).
        apply ND_BotE; [apply wf_fm_weaken; [exact HsA2 | exact HwGoal5] |].
        eapply nd_not_elim;
          [ apply false_neq_true_nd; [solve_ctx | exact HD6]
          | exact (proj1 (cons_inj_nd G6 D6 TyTwo _ _ _ _ eq_refl Hcons_eq)) ].
    + (* x1 = TmInr v1 *)
      set (Ex1R := FmBExistsSub sA2 (TySum sA1 sA2) (TmVar 3)
                     (FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0)))).
      assert (HwEx1R : wf_fm G4 Ex1R)
        by (eapply wf_fm_BExistsSub; [exact HsA2 | exact Hx1_4 | apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply T_Inr; [exact HsA1 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G4 (Ex1R :: D4) sA2 (TySum sA1 sA2) (TmVar 3)
                (FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0))) Goal4
                HwGoal4 Hx1_4 (ND_Hyp _ _ G4 (Ex1R :: D4) Ex1R ltac:(solve_ctx) (Forall_cons _ HwEx1R HD4) (or_introl eq_refl))).
      set (G5 := sA2 :: G4).
      set (D5 := FmSub sA2 (TySum sA1 sA2) (TmVar 0) (TmVar 4) ::
                 FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0)) ::
                 map fm_shift (Ex1R :: D4)).
      assert (Hv1 : has_type G5 (TmVar 0) sA2) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hx2_5 : has_type G5 (TmVar 3) (TySum sA1 sA2)) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (HD5 : Forall (wf_fm G5) D5).
      { unfold D5; constructor; [apply WF_Sub; [exact Hv1 | apply T_Var; [solve_ctx | reflexivity]] |].
        constructor; [apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply T_Inr; auto] |].
        apply Forall_map_fm_shift; [exact HsA2 | constructor; auto]. }
      set (Goal5 := fm_shift Goal4).
      assert (HwGoal5 : wf_fm G5 Goal5) by (apply wf_fm_weaken; [exact HsA2 | exact HwGoal4]).
      assert (Hexh2 : muIPV_nd G5 D5
                        (FmOr (FmBExistsSub sA1 (TySum sA1 sA2) (TmVar 3)
                                (FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0))))
                              (FmBExistsSub sA2 (TySum sA1 sA2) (TmVar 3)
                                (FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0))))))
        by (apply ND_Ax; [exact HD5 | apply (Ax_D3_Exhaust Intuitionistic G5 sA1 sA2 (TmVar 3) Hx2_5)]).
      eapply ND_OrE; [exact Hexh2 | |].
      * (* x1 = TmInr v1, x2 = TmInl v2 -> tag mismatch True = False -> Bot *)
        set (Ex2L := FmBExistsSub sA1 (TySum sA1 sA2) (TmVar 3)
                       (FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0)))).
        assert (HwEx2L : wf_fm G5 Ex2L)
          by (eapply wf_fm_BExistsSub; [exact HsA1 | exact Hx2_5 | apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply T_Inl; [exact HsA2 | apply T_Var; [solve_ctx | reflexivity]]]]).
        eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G5 (Ex2L :: D5) sA1 (TySum sA1 sA2) (TmVar 3)
                  (FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0))) Goal5
                  HwGoal5 Hx2_5 (ND_Hyp _ _ G5 (Ex2L :: D5) Ex2L ltac:(solve_ctx) (Forall_cons _ HwEx2L HD5) (or_introl eq_refl))).
        set (G6 := sA1 :: G5).
        set (D6 := FmSub sA1 (TySum sA1 sA2) (TmVar 0) (TmVar 4) ::
                   FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0)) ::
                   map fm_shift (Ex2L :: D5)).
        assert (Hv2_6 : has_type G6 (TmVar 0) sA1) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (Hv1_6 : has_type G6 (TmVar 1) sA2) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (Hq2_6 : has_type G6 (TmVar 2) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (Hq1_6 : has_type G6 (TmVar 3) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (HD6 : Forall (wf_fm G6) D6).
        { unfold D6; constructor; [apply WF_Sub; [exact Hv2_6 | apply T_Var; [solve_ctx | reflexivity]] |].
          constructor; [apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply T_Inl; auto] |].
          apply Forall_map_fm_shift; [exact HsA1 | constructor; auto]. }
        set (bs6 := map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs4)).
        assert (Hbs6 : has_type_branches G6 alphas cs bs6)
          by (repeat (apply has_type_branches_weaken; [solve_ctx | solve_closed | exact Halp |]); exact Hbs4).
        assert (Hx1_eq : muIPV_nd G6 D6 (FmEq (TySum sA1 sA2) (TmVar 5) (TmInr sA1 sA2 (TmVar 1))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | right; right; right; right; left; reflexivity]).
        assert (Hx2_eq : muIPV_nd G6 D6 (FmEq (TySum sA1 sA2) (TmVar 4) (TmInl sA1 sA2 (TmVar 0))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | right; left; reflexivity]).
        assert (Happ_eq0 : muIPV_nd G6 D6 (FmEq TyW2 (TmApp TyTwo (tm_shift (tm_shift e1)) (TmVar 3))
                                                     (TmApp TyTwo (tm_shift (tm_shift e2)) (TmVar 2))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 6 right; left; reflexivity]).
        assert (He1_6 : tm_shift (tm_shift e1) = penc_map (TySum K1 K2) k (TmVar 5) bs6)
          by (rewrite He1_def; unfold tm_shift; rewrite !penc_map_ren by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity); reflexivity).
        assert (He2_6 : tm_shift (tm_shift e2) = penc_map (TySum K1 K2) k (TmVar 4) bs6)
          by (rewrite He2_def; unfold tm_shift; rewrite !penc_map_ren by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity); reflexivity).
        rewrite He1_6, He2_6 in Happ_eq0.
        assert (Hf_pm6 : has_type (TySum sA1 sA2 :: G6)
                           (penc_map (TySum K1 K2) k (TmVar 0) (map (tm_ren (up_ren S)) bs6)) TyW2)
          by (apply (has_type_penc_map (TySum K1 K2) _ alphas _ (TmVar 0) ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity) Halp
                       (has_type_branches_weaken G6 (TySum sA1 sA2) alphas cs bs6 ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs6)
                       (T_Var (TySum sA1 sA2 :: G6) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl))).
        assert (Hbs6_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs6) = bs6).
        { intro w; rewrite map_map; transitivity (map (fun x => x) bs6); [| apply map_id];
            apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|x]; reflexivity. }
        pose proof (ipv_eq_cong G6 D6 (TySum sA1 sA2) TyW2 _ _ _ Hf_pm6 Hx1_eq) as Hce1;
          unfold tm_subst0 in Hce1 at 1 2; rewrite !penc_map_subst in Hce1 by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity);
          rewrite !Hbs6_sub in Hce1; cbn [tm_subst scons] in Hce1.
        pose proof (ipv_eq_cong G6 D6 (TySum sA1 sA2) TyW2 _ _ _ Hf_pm6 Hx2_eq) as Hce2;
          unfold tm_subst0 in Hce2 at 1 2; rewrite !penc_map_subst in Hce2 by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity);
          rewrite !Hbs6_sub in Hce2; cbn [tm_subst scons] in Hce2.
        pose proof (ipv_eq_trans _ _ _ _ _ _ Hce1 (HsumR_eq G6 D6 bs6 (TmVar 1) HD6 Hbs6 Hv1_6)) as Hpe1.
        pose proof (ipv_eq_trans _ _ _ _ _ _ Hce2 (HsumL_eq G6 D6 bs6 (TmVar 0) HD6 Hbs6 Hv2_6)) as Hpe2.
        assert (Hae1 : muIPV_nd G6 D6
                         (FmEq TyW2 (TmApp TyTwo (penc_map (TySum K1 K2) k (TmVar 5) bs6) (TmVar 3))
                                    (TmCons TyTwo TmTrue (TmApp TyTwo (penc_map K2 k (TmVar 1) bs6) (TmVar 3))))).
        { eapply ipv_eq_trans;
            [ apply ipv_app_cong_nd; [reflexivity | exact Hpe1 | apply ND_EqI; [exact HD6 | exact Hq1_6]]
            | apply app_cons_nd; [reflexivity | exact HD6 | apply has_type_True; solve_ctx | apply (has_type_penc_map K2 G6 alphas bs6 (TmVar 1) Hwf2 Halp Hbs6 Hv1_6) | exact Hq1_6] ]. }
        assert (Hae2 : muIPV_nd G6 D6
                         (FmEq TyW2 (TmApp TyTwo (penc_map (TySum K1 K2) k (TmVar 4) bs6) (TmVar 2))
                                    (TmCons TyTwo TmFalse (TmApp TyTwo (penc_map K1 k (TmVar 0) bs6) (TmVar 2))))).
        { eapply ipv_eq_trans;
            [ apply ipv_app_cong_nd; [reflexivity | exact Hpe2 | apply ND_EqI; [exact HD6 | exact Hq2_6]]
            | apply app_cons_nd; [reflexivity | exact HD6 | apply has_type_False; solve_ctx | apply (has_type_penc_map K1 G6 alphas bs6 (TmVar 0) Hwf1 Halp Hbs6 Hv2_6) | exact Hq2_6] ]. }
        assert (Hcons_eq : muIPV_nd G6 D6
                             (FmEq TyW2 (TmCons TyTwo TmTrue  (TmApp TyTwo (penc_map K2 k (TmVar 1) bs6) (TmVar 3)))
                                        (TmCons TyTwo TmFalse (TmApp TyTwo (penc_map K1 k (TmVar 0) bs6) (TmVar 2)))))
          by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hae1 | eapply ipv_eq_trans; [exact Happ_eq0 | exact Hae2]]).
        apply ND_BotE; [apply wf_fm_weaken; [exact HsA1 | exact HwGoal5] |].
        eapply nd_not_elim;
          [ apply false_neq_true_nd; [solve_ctx | exact HD6]
          | apply ipv_eq_sym; exact (proj1 (cons_inj_nd G6 D6 TyTwo _ _ _ _ eq_refl Hcons_eq)) ].
      * (* x1 = TmInr v1, x2 = TmInr v2 *)
        set (Ex2R := FmBExistsSub sA2 (TySum sA1 sA2) (TmVar 3)
                       (FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0)))).
        assert (HwEx2R : wf_fm G5 Ex2R)
          by (eapply wf_fm_BExistsSub; [exact HsA2 | exact Hx2_5 | apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply T_Inr; [exact HsA1 | apply T_Var; [solve_ctx | reflexivity]]]]).
        eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G5 (Ex2R :: D5) sA2 (TySum sA1 sA2) (TmVar 3)
                  (FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0))) Goal5
                  HwGoal5 Hx2_5 (ND_Hyp _ _ G5 (Ex2R :: D5) Ex2R ltac:(solve_ctx) (Forall_cons _ HwEx2R HD5) (or_introl eq_refl))).
        set (G6 := sA2 :: G5).
        set (D6 := FmSub sA2 (TySum sA1 sA2) (TmVar 0) (TmVar 4) ::
                   FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0)) ::
                   map fm_shift (Ex2R :: D5)).
        assert (Hv2_6 : has_type G6 (TmVar 0) sA2) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (Hv1_6 : has_type G6 (TmVar 1) sA2) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (Hq2_6 : has_type G6 (TmVar 2) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (Hq1_6 : has_type G6 (TmVar 3) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (HD6 : Forall (wf_fm G6) D6).
        { unfold D6; constructor; [apply WF_Sub; [exact Hv2_6 | apply T_Var; [solve_ctx | reflexivity]] |].
          constructor; [apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply T_Inr; auto] |].
          apply Forall_map_fm_shift; [exact HsA2 | constructor; auto]. }
        set (bs6 := map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs4)).
        assert (Hbs6 : has_type_branches G6 alphas cs bs6)
          by (repeat (apply has_type_branches_weaken; [solve_ctx | solve_closed | exact Halp |]); exact Hbs4).
        set (W6 := tm_shift (tm_shift W4)).
        assert (HW6 : has_type G6 W6 TyW2) by (unfold W6; solve_weaken).
        assert (Hx1_eq : muIPV_nd G6 D6 (FmEq (TySum sA1 sA2) (TmVar 5) (TmInr sA1 sA2 (TmVar 1))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | right; right; right; right; left; reflexivity]).
        assert (Hx2_eq : muIPV_nd G6 D6 (FmEq (TySum sA1 sA2) (TmVar 4) (TmInr sA1 sA2 (TmVar 0))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | right; left; reflexivity]).
        assert (Hv1_sub_x1 : muIPV_nd G6 D6 (FmSub sA2 (TySum sA1 sA2) (TmVar 1) (TmVar 5)))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | right; right; right; left; reflexivity]).
        assert (Hv2_sub_x2 : muIPV_nd G6 D6 (FmSub sA2 (TySum sA1 sA2) (TmVar 0) (TmVar 4)))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | left; reflexivity]).
        assert (Hx1_sub_u1 : muIPV_nd G6 D6 (FmSub (TySum sA1 sA2) (TySum sA1 sA2) (TmVar 5) (tm_shift (tm_shift u1_4))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 11 right; left; reflexivity]).
        assert (Hx2_sub_u2 : muIPV_nd G6 D6 (FmSub (TySum sA1 sA2) (TySum sA1 sA2) (TmVar 4) (tm_shift (tm_shift u2_4))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 10 right; left; reflexivity]).
        assert (Hq1_W : muIPV_nd G6 D6 (FmSub TyW2 TyW2 (TmVar 3) W6))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 9 right; left; reflexivity]).
        assert (Hq2_W : muIPV_nd G6 D6 (FmSub TyW2 TyW2 (TmVar 2) W6))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 8 right; left; reflexivity]).
        assert (Happ_W0 : muIPV_nd G6 D6 (FmSub TyW2 TyW2 (TmApp TyTwo (tm_shift (tm_shift e1)) (TmVar 3)) W6))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 7 right; left; reflexivity]).
        assert (Happ_eq0 : muIPV_nd G6 D6 (FmEq TyW2 (TmApp TyTwo (tm_shift (tm_shift e1)) (TmVar 3))
                                                     (TmApp TyTwo (tm_shift (tm_shift e2)) (TmVar 2))))
          by (apply ND_Hyp; [solve_ctx | exact HD6 | do 6 right; left; reflexivity]).
        assert (He1_6 : tm_shift (tm_shift e1) = penc_map (TySum K1 K2) k (TmVar 5) bs6)
          by (rewrite He1_def; unfold tm_shift; rewrite !penc_map_ren by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity); reflexivity).
        assert (He2_6 : tm_shift (tm_shift e2) = penc_map (TySum K1 K2) k (TmVar 4) bs6)
          by (rewrite He2_def; unfold tm_shift; rewrite !penc_map_ren by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity); reflexivity).
        rewrite He1_6 in Happ_W0, Happ_eq0; rewrite He2_6 in Happ_eq0.
        assert (Hf_pm6 : has_type (TySum sA1 sA2 :: G6)
                           (penc_map (TySum K1 K2) k (TmVar 0) (map (tm_ren (up_ren S)) bs6)) TyW2)
          by (apply (has_type_penc_map (TySum K1 K2) _ alphas _ (TmVar 0) ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity) Halp
                       (has_type_branches_weaken G6 (TySum sA1 sA2) alphas cs bs6 ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs6)
                       (T_Var (TySum sA1 sA2 :: G6) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl))).
        assert (Hbs6_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs6) = bs6).
        { intro w; rewrite map_map; transitivity (map (fun x => x) bs6); [| apply map_id];
            apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|x]; reflexivity. }
        pose proof (ipv_eq_cong G6 D6 (TySum sA1 sA2) TyW2 _ _ _ Hf_pm6 Hx1_eq) as Hce1;
          unfold tm_subst0 in Hce1 at 1 2; rewrite !penc_map_subst in Hce1 by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity);
          rewrite !Hbs6_sub in Hce1; cbn [tm_subst scons] in Hce1.
        pose proof (ipv_eq_cong G6 D6 (TySum sA1 sA2) TyW2 _ _ _ Hf_pm6 Hx2_eq) as Hce2;
          unfold tm_subst0 in Hce2 at 1 2; rewrite !penc_map_subst in Hce2 by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity);
          rewrite !Hbs6_sub in Hce2; cbn [tm_subst scons] in Hce2.
        pose proof (ipv_eq_trans _ _ _ _ _ _ Hce1 (HsumR_eq G6 D6 bs6 (TmVar 1) HD6 Hbs6 Hv1_6)) as Hpe1.
        pose proof (ipv_eq_trans _ _ _ _ _ _ Hce2 (HsumR_eq G6 D6 bs6 (TmVar 0) HD6 Hbs6 Hv2_6)) as Hpe2.
        assert (Hpm2_v1 : has_type G6 (penc_map K2 k (TmVar 1) bs6) TyW2)
          by (apply (has_type_penc_map K2 G6 alphas bs6 (TmVar 1) Hwf2 Halp Hbs6 Hv1_6)).
        assert (Hpm2_v2 : has_type G6 (penc_map K2 k (TmVar 0) bs6) TyW2)
          by (apply (has_type_penc_map K2 G6 alphas bs6 (TmVar 0) Hwf2 Halp Hbs6 Hv2_6)).
        assert (Hae1 : muIPV_nd G6 D6
                         (FmEq TyW2 (TmApp TyTwo (penc_map (TySum K1 K2) k (TmVar 5) bs6) (TmVar 3))
                                    (TmCons TyTwo TmTrue (TmApp TyTwo (penc_map K2 k (TmVar 1) bs6) (TmVar 3))))).
        { eapply ipv_eq_trans;
            [ apply ipv_app_cong_nd; [reflexivity | exact Hpe1 | apply ND_EqI; [exact HD6 | exact Hq1_6]]
            | apply app_cons_nd; [reflexivity | exact HD6 | apply has_type_True; solve_ctx | exact Hpm2_v1 | exact Hq1_6] ]. }
        assert (Hae2 : muIPV_nd G6 D6
                         (FmEq TyW2 (TmApp TyTwo (penc_map (TySum K1 K2) k (TmVar 4) bs6) (TmVar 2))
                                    (TmCons TyTwo TmTrue (TmApp TyTwo (penc_map K2 k (TmVar 0) bs6) (TmVar 2))))).
        { eapply ipv_eq_trans;
            [ apply ipv_app_cong_nd; [reflexivity | exact Hpe2 | apply ND_EqI; [exact HD6 | exact Hq2_6]]
            | apply app_cons_nd; [reflexivity | exact HD6 | apply has_type_True; solve_ctx | exact Hpm2_v2 | exact Hq2_6] ]. }
        assert (Hcons_eq : muIPV_nd G6 D6
                             (FmEq TyW2 (TmCons TyTwo TmTrue (TmApp TyTwo (penc_map K2 k (TmVar 1) bs6) (TmVar 3)))
                                        (TmCons TyTwo TmTrue (TmApp TyTwo (penc_map K2 k (TmVar 0) bs6) (TmVar 2)))))
          by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hae1 | eapply ipv_eq_trans; [exact Happ_eq0 | exact Hae2]]).
        pose proof (proj2 (cons_inj_nd G6 D6 TyTwo _ _ _ _ eq_refl Hcons_eq)) as Happ2_eq.
        assert (Happ2_W : muIPV_nd G6 D6 (FmSub TyW2 TyW2 (TmApp TyTwo (penc_map K2 k (TmVar 1) bs6) (TmVar 3)) W6)).
        { eapply ipv_sub_trans;
            [ apply tl_sub_cons_nd; [exact HD6 | apply has_type_True; solve_ctx | apply has_type_App; [reflexivity | exact Hpm2_v1 | exact Hq1_6]]
            | eapply ipv_sub_eq_l; [exact Hae1 | exact Happ_W0] ]. }
        assert (HIH2 : muIPV_nd G6 D6
                         (prefix_inj_fm sA2 sA2 sA2 (TmVar 1) (TmVar 0) W6
                           (penc_map K2 k (TmVar 0) (map (tm_ren (up_ren S)) bs6)))).
        { apply (IH2 G6 D6 alphas bs6 (TmVar 1) (TmVar 0) W6 Hwf2 Halp HD6 Hbs6 Hv1_6 Hv2_6 HW6).
          intros j aj bj6 Eaj Ebj6.
          assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp Eaj)).
          unfold bs6 in Ebj6; rewrite !nth_error_map in Ebj6.
          destruct (nth_error bs4 j) as [bj4|] eqn:Ebj4; simpl in Ebj6; [inversion Ebj6; subst bj6 | discriminate].
          pose proof (Hbr_G4 j aj bj4 Eaj Ebj4) as Hpf4.
          pose proof (nd_ren Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)
                        G4 G6 (fun i => S (S i)) D4 _ Hpf4 ltac:(solve_ctx) (fun i a Hi => Hi)) as Hpf6_0.
          rewrite fm_ren_prefix_inj_fm in Hpf6_0.
          assert (Hpf6 : muIPV_nd G6 D6
                           (prefix_inj_fm aj (TySum sA1 sA2) (TySum sA1 sA2)
                             (tm_shift (tm_shift u1_4)) (tm_shift (tm_shift u2_4)) W6
                             (tm_ren (up_ren S) (tm_ren (up_ren S) bj4)))).
          { assert (Hbj_eq : tm_ren (up_ren (fun i => S (S i))) bj4 = tm_ren (up_ren S) (tm_ren (up_ren S) bj4))
              by (rewrite !tm_ren_comp; apply tm_ren_ext; intros [|x]; reflexivity).
            assert (Hs2 : forall t, tm_ren (fun i => S (S i)) t = tm_shift (tm_shift t))
              by (intro t; unfold tm_shift; rewrite !tm_ren_comp; reflexivity).
            unfold W6; rewrite <- Hbj_eq, <- !Hs2.
            eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hpf6_0); [exact HD6 |].
            intros p Hp; apply in_map_iff in Hp as [q [<- Hq]]; do 6 right;
              replace (fm_ren (fun i => S (S i)) q) with (fm_shift (fm_shift q))
                by (unfold fm_shift; rewrite !fm_ren_comp; reflexivity);
              apply in_map, in_map; exact Hq. }
          assert (Hv1_u1 : muIPV_nd G6 D6 (FmSub sA2 (TySum sA1 sA2) (TmVar 1) (tm_shift (tm_shift u1_4))))
            by (eapply ipv_sub_trans; [exact Hv1_sub_x1 | exact Hx1_sub_u1]).
          assert (Hv2_u2 : muIPV_nd G6 D6 (FmSub sA2 (TySum sA1 sA2) (TmVar 0) (tm_shift (tm_shift u2_4))))
            by (eapply ipv_sub_trans; [exact Hv2_sub_x2 | exact Hx2_sub_u2]).
          destruct (has_type_branches_nth G6 alphas cs bs6 j aj TyW2 Hbs6 Eaj (nth_error_repeat_W2 k j ltac:(unfold k; apply nth_error_Some; rewrite Eaj; discriminate))) as [br6 [Ebr6 Hbr6]].
          unfold bs6 in Ebr6; rewrite !nth_error_map, Ebj4 in Ebr6; inversion Ebr6; subst br6.
          exact (prefix_inj_fm_mono_u G6 D6 aj (TySum sA1 sA2) (TySum sA1 sA2) sA2 sA2
                   (tm_shift (tm_shift u1_4)) (tm_shift (tm_shift u2_4)) (TmVar 1) (TmVar 0) W6
                   (tm_ren (up_ren S) (tm_ren (up_ren S) bj4))
                   Haj HD6
                   ltac:(solve_weaken; unfold u1_4; solve_weaken)
                   ltac:(solve_weaken; unfold u2_4; solve_weaken)
                   Hv1_6 Hv2_6 HW6 Hbr6 Hpf6 Hv1_u1 Hv2_u2). }
        assert (Hpm2_br : has_type (sA2 :: G6) (penc_map K2 k (TmVar 0) (map (tm_ren (up_ren S)) bs6)) TyW2)
          by (apply (has_type_penc_map K2 (sA2 :: G6) alphas _ (TmVar 0) Hwf2 Halp
                       (has_type_branches_weaken G6 sA2 alphas cs bs6 ltac:(solve_ctx) HsA2 Halp Hbs6)
                       (T_Var (sA2 :: G6) 0 sA2 ltac:(solve_ctx) eq_refl))).
        assert (Hpm2_sub : forall w, tm_subst0 w (penc_map K2 k (TmVar 0) (map (tm_ren (up_ren S)) bs6)) = penc_map K2 k w bs6).
        { intro w; unfold tm_subst0; rewrite penc_map_subst by exact Hwf2; rewrite Hbs6_sub; reflexivity. }
        pose proof (prefix_inj_fm_elim G6 D6 sA2 sA2 sA2 (TmVar 1) (TmVar 0) W6
                      (penc_map K2 k (TmVar 0) (map (tm_ren (up_ren S)) bs6))
                      (TmVar 1) (TmVar 0) (TmVar 3) (TmVar 2)
                      HsA2 Hv1_6 Hv2_6 HW6 Hpm2_br Hv1_6 Hv2_6 Hq1_6 Hq2_6 HIH2
                      (sub_refl_nd sA2 G6 D6 _ HsA2 HD6 Hv1_6)
                      (sub_refl_nd sA2 G6 D6 _ HsA2 HD6 Hv2_6)
                      Hq1_W Hq2_W
                      ltac:(rewrite Hpm2_sub; exact Happ2_W)
                      ltac:(rewrite !Hpm2_sub; exact Happ2_eq)) as Hres2.
        assert (Hf_inr6 : has_type (sA2 :: G6) (TmInr sA1 sA2 (TmVar 0)) (TySum sA1 sA2))
          by (apply T_Inr; [exact HsA1 | apply T_Var; [solve_ctx | reflexivity]]).
        pose proof (ipv_eq_cong G6 D6 sA2 (TySum sA1 sA2) _ _ _ Hf_inr6 (ND_AndE1 _ _ _ _ _ _ Hres2)) as Hinr_v.
        unfold tm_subst0 in Hinr_v; simpl in Hinr_v.
        change (fm_shift Goal5) with (FmAnd (FmEq (TySum sA1 sA2) (TmVar 5) (TmVar 4)) (FmEq TyW2 (TmVar 3) (TmVar 2))).
        apply ND_AndI;
          [ eapply ipv_eq_trans; [exact Hx1_eq | eapply ipv_eq_trans; [exact Hinr_v | apply ipv_eq_sym; exact Hx2_eq]]
          | exact (ND_AndE2 _ _ _ _ _ _ Hres2) ].
  - (* TyProd K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (k := length alphas); set (cs := repeat TyW2 k).
    assert (Hcs : forallb is_closed cs = true) by apply forallb_closed_repeat_W2.
    assert (Hlen_cs : length alphas = length cs) by (unfold cs, k; symmetry; apply repeat_length).
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    set (sW1 := ty_inst cs K1);     set (sW2 := ty_inst cs K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    assert (HsW1 : is_closed sW1 = true) by (apply is_closed_inst_repeat_W2; exact Hwf1).
    assert (HsW2 : is_closed sW2 = true) by (apply is_closed_inst_repeat_W2; exact Hwf2).
    change (ty_inst alphas (TyProd K1 K2)) with (TyProd sA1 sA2) in Hu1, Hu2 |- *.
    set (pm_p := penc_map (TyProd K1 K2) k (TmVar 0) (map (tm_ren (up_ren S)) bs)).
    assert (Hpm_p : has_type (TyProd sA1 sA2 :: G) pm_p TyW2)
      by (apply (has_type_penc_map (TyProd K1 K2) _ alphas _ (TmVar 0) ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity) Halp
                   (has_type_branches_weaken G (TyProd sA1 sA2) alphas cs bs Hctx ltac:(solve_closed) Halp Hbs)
                   (T_Var (TyProd sA1 sA2 :: G) 0 (TyProd sA1 sA2) ltac:(solve_ctx) eq_refl))).
    apply (prefix_inj_fm_intro G Delta (TyProd sA1 sA2) (TyProd sA1 sA2) (TyProd sA1 sA2) u1 u2 W0 pm_p
             ltac:(solve_closed) HDel Hu1 Hu2 HW0 Hpm_p).
    set (G4 := TyW2 :: TyW2 :: TyProd sA1 sA2 :: TyProd sA1 sA2 :: G).
    set (e1 := tm_shift (tm_shift (tm_shift pm_p))).
    set (e2 := tm_shift (tm_shift (tm_ren (up_ren S) pm_p))).
    set (W4 := tm_shift (tm_shift (tm_shift (tm_shift W0)))).
    set (u1_4 := tm_shift (tm_shift (tm_shift (tm_shift u1)))).
    set (u2_4 := tm_shift (tm_shift (tm_shift (tm_shift u2)))).
    set (D4 := FmEq TyW2 (TmApp TyTwo e1 (TmVar 1)) (TmApp TyTwo e2 (TmVar 0)) ::
               FmSub TyW2 TyW2 (TmApp TyTwo e1 (TmVar 1)) W4 ::
               FmSub TyW2 TyW2 (TmVar 0) W4 ::
               FmSub TyW2 TyW2 (TmVar 1) W4 ::
               FmSub (TyProd sA1 sA2) (TyProd sA1 sA2) (TmVar 2) u2_4 ::
               FmSub (TyProd sA1 sA2) (TyProd sA1 sA2) (TmVar 3) u1_4 ::
               map fm_shift4 Delta).
    assert (Hpm_x2 : has_type (TyProd sA1 sA2 :: TyProd sA1 sA2 :: G) (tm_ren (up_ren S) pm_p) TyW2)
      by (apply (has_type_ren (TyProd sA1 sA2 :: G) _ (up_ren S) pm_p TyW2 Hpm_p); [solve_ctx | intros [|x] a Hx; exact Hx]).
    assert (He1 : has_type G4 e1 TyW2) by (unfold e1; solve_weaken).
    assert (He2 : has_type G4 e2 TyW2) by (unfold e2; solve_weaken).
    assert (HW4 : has_type G4 W4 TyW2) by (unfold W4; solve_weaken).
    assert (HD4 : Forall (wf_fm G4) D4).
    { unfold D4; constructor; [apply WF_Eq; apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity] | reflexivity | exact He2 | apply T_Var; [solve_ctx | reflexivity]] |].
      constructor; [apply WF_Sub; [apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity]] | exact HW4] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | exact HW4] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | exact HW4] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold u2_4; solve_weaken] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold u1_4; solve_weaken] |].
      replace (map fm_shift4 Delta) with (map fm_shift (map fm_shift (map fm_shift (map fm_shift Delta)))) by (rewrite !map_map; reflexivity);
        apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [solve_closed | apply Forall_map_fm_shift; [solve_closed | exact HDel]]]]. }
    set (xi4 := fun i => S (S (S (S i)))).
    set (bs4 := map (tm_ren (up_ren xi4)) bs).
    assert (Hbs4 : has_type_branches G4 alphas cs bs4)
      by (eapply (proj2 has_type_ren_mut); [exact Hbs | solve_ctx | exact Halp | intros i a Hi; exact Hi]).
    assert (Hsh4 : forall t, tm_shift (tm_shift (tm_shift (tm_shift t))) = tm_ren xi4 t)
      by (intro t; unfold tm_shift, xi4; rewrite !tm_ren_comp; reflexivity).
    assert (He1_def : e1 = penc_map (TyProd K1 K2) k (TmVar 3) bs4).
    { unfold e1, pm_p; unfold tm_shift; rewrite !penc_map_ren by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity).
      cbn [tm_ren]; f_equal; unfold bs4; rewrite !map_map; apply map_ext; intro b;
        rewrite !tm_ren_comp; apply tm_ren_ext; intros [|x]; reflexivity. }
    assert (He2_def : e2 = penc_map (TyProd K1 K2) k (TmVar 2) bs4).
    { unfold e2, pm_p; unfold tm_shift; rewrite !penc_map_ren by (try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity).
      cbn [tm_ren up_ren]; f_equal; unfold bs4; rewrite !map_map; apply map_ext; intro b;
        rewrite !tm_ren_comp; apply tm_ren_ext; intros [|x]; reflexivity. }
    (* Unfolding equation for penc_map (TyProd K1 K2) k x bs4 *)
    assert (Hprod_eq : forall x,
      has_type G4 x (TyProd sA1 sA2) ->
      muIPV_nd G4 D4
        (FmEq TyW2 (penc_map (TyProd K1 K2) k x bs4)
          (TmCons TyTwo TmFalse
            (TmApp TyTwo (penc_map K1 k (TmFst x) bs4) (penc_map K2 k (TmSnd x) bs4))))).
    { intros x Hx.
      assert (Hx1 : has_type G4 (TmFst x) sA1) by (eapply T_Fst; exact Hx).
      assert (Hx2 : has_type G4 (TmSnd x) sA2) by (eapply T_Snd; exact Hx).
      assert (Heta : muIPV_nd G4 D4 (FmEq (TyProd sA1 sA2) x (TmPair (TmFst x) (TmSnd x))))
        by (apply ND_Ax; [exact HD4 | apply (Ax_D2_Eta Intuitionistic G4 sA1 sA2 x Hx)]).
      assert (Hf_m : has_type (TyProd sA1 sA2 :: G4)
                       (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs4)) (TyProd sW1 sW2)).
      { change (TyProd sW1 sW2) with (ty_inst cs (TyProd K1 K2)).
        apply (T_Map (TyProd sA1 sA2 :: G4) (TyProd K1 K2) alphas cs (TmVar 0) _ ltac:(solve_ctx)
                 ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity) Halp Hcs Hlen_cs
                 (T_Var (TyProd sA1 sA2 :: G4) 0 (TyProd sA1 sA2) ltac:(solve_ctx) eq_refl)
                 (has_type_branches_weaken G4 (TyProd sA1 sA2) alphas cs bs4 ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs4)). }
      pose proof (ipv_eq_cong G4 D4 (TyProd sA1 sA2) (TyProd sW1 sW2) _ _ _ Hf_m Heta) as Hcm.
      assert (Hsub_m : forall w, tm_subst0 w (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs4)) = TmMap (TyProd K1 K2) w bs4).
      { intro w; unfold tm_subst0; cbn [tm_subst scons]; f_equal; rewrite map_map;
          transitivity (map (fun z => z) bs4); [| apply map_id];
          apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|y]; reflexivity. }
      rewrite !Hsub_m in Hcm.
      assert (Hd5 : muIPV_nd G4 D4
                      (FmEq (TyProd sW1 sW2)
                        (TmMap (TyProd K1 K2) (TmPair (TmFst x) (TmSnd x)) bs4)
                        (TmPair (TmMap K1 (TmFst x) bs4) (TmMap K2 (TmSnd x) bs4))))
        by (apply ND_Ax; [exact HD4 | apply (Ax_D5_Prod Intuitionistic G4 K1 K2 alphas cs bs4 _ _ ltac:(solve_ctx) Hwf1 Hwf2 Halp Hcs Hlen_cs Hbs4 Hx1 Hx2)]).
      assert (HPProd : has_type (TyProd sW1 sW2 :: G4) (penc_k k (TyProd K1 K2)) TyW2)
        by (apply closed1_weaken_ctx; [solve_closed | solve_ctx | apply (has_type_penc_k (TyProd K1 K2) k ltac:(try unfold k; simpl; rewrite Hwf1, Hwf2; reflexivity))]).
      pose proof (ipv_eq_cong G4 D4 (TyProd sW1 sW2) TyW2 _ _ _ HPProd (ipv_eq_trans _ _ _ _ _ _ Hcm Hd5)) as Hcp.
      set (m1 := TmMap K1 (TmFst x) bs4); set (m2 := TmMap K2 (TmSnd x) bs4).
      assert (Hm1 : has_type G4 m1 sW1) by (apply (T_Map G4 K1 alphas cs _ bs4 ltac:(solve_ctx) Hwf1 Halp Hcs Hlen_cs Hx1 Hbs4)).
      assert (Hm2 : has_type G4 m2 sW2) by (apply (T_Map G4 K2 alphas cs _ bs4 ltac:(solve_ctx) Hwf2 Halp Hcs Hlen_cs Hx2 Hbs4)).
      assert (HP1 : has_type [sW1] (penc_k k K1) TyW2) by (apply has_type_penc_k; exact Hwf1).
      assert (HP2 : has_type [sW2] (penc_k k K2) TyW2) by (apply has_type_penc_k; exact Hwf2).
      assert (Heq_lhs : tm_subst0 (TmPair m1 m2) (penc_k k (TyProd K1 K2)) =
        TmCons TyTwo TmFalse (TmApp TyTwo (tm_subst0 (TmFst (TmPair m1 m2)) (penc_k k K1))
                                          (tm_subst0 (TmSnd (TmPair m1 m2)) (penc_k k K2)))).
      { simpl penc_k; unfold tm_subst0 at 1; unfold TmCons; cbn [tm_subst]; do 3 f_equal; rewrite tm_subst_App; f_equal;
          [ exact (closed1_subst0_subst sW1 TyW2 _ (TmFst (TmVar 0)) _ HP1)
          | exact (closed1_subst0_subst sW2 TyW2 _ (TmSnd (TmVar 0)) _ HP2) ]. }
      assert (Hf1 : muIPV_nd G4 D4 (FmEq sW1 (TmFst (TmPair m1 m2)) m1))
        by (apply ND_Ax; [exact HD4 | apply (Ax_D2_Fst Intuitionistic G4 sW1 sW2 m1 m2 Hm1 Hm2)]).
      assert (Hf2 : muIPV_nd G4 D4 (FmEq sW2 (TmSnd (TmPair m1 m2)) m2))
        by (apply ND_Ax; [exact HD4 | apply (Ax_D2_Snd Intuitionistic G4 sW1 sW2 m1 m2 Hm1 Hm2)]).
      pose proof (ipv_eq_cong G4 D4 sW1 TyW2 (penc_k k K1) _ _ (closed1_weaken_ctx sW1 TyW2 _ G4 HsW1 ltac:(solve_ctx) HP1) Hf1) as Hc1.
      pose proof (ipv_eq_cong G4 D4 sW2 TyW2 (penc_k k K2) _ _ (closed1_weaken_ctx sW2 TyW2 _ G4 HsW2 ltac:(solve_ctx) HP2) Hf2) as Hc2.
      fold m1 m2 in Hcp; eapply ipv_eq_trans; [exact Hcp | rewrite Heq_lhs].
      apply ipv_cons_cong_nd; [apply ND_EqI; [exact HD4 | apply has_type_False; solve_ctx] |].
      apply ipv_app_cong_nd; [reflexivity | exact Hc1 | exact Hc2]. }
    assert (Hx1_4 : has_type G4 (TmVar 3) (TyProd sA1 sA2)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hx2_4 : has_type G4 (TmVar 2) (TyProd sA1 sA2)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hq1_4 : has_type G4 (TmVar 1) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hq2_4 : has_type G4 (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    set (e1_1 := penc_map K1 k (TmFst (TmVar 3)) bs4); set (e1_2 := penc_map K2 k (TmSnd (TmVar 3)) bs4).
    set (e2_1 := penc_map K1 k (TmFst (TmVar 2)) bs4); set (e2_2 := penc_map K2 k (TmSnd (TmVar 2)) bs4).
    assert (He1_1 : has_type G4 e1_1 TyW2) by (apply (has_type_penc_map K1 G4 alphas bs4 _ Hwf1 Halp Hbs4 (T_Fst _ _ _ _ Hx1_4))).
    assert (He1_2 : has_type G4 e1_2 TyW2) by (apply (has_type_penc_map K2 G4 alphas bs4 _ Hwf2 Halp Hbs4 (T_Snd _ _ _ _ Hx1_4))).
    assert (He2_1 : has_type G4 e2_1 TyW2) by (apply (has_type_penc_map K1 G4 alphas bs4 _ Hwf1 Halp Hbs4 (T_Fst _ _ _ _ Hx2_4))).
    assert (He2_2 : has_type G4 e2_2 TyW2) by (apply (has_type_penc_map K2 G4 alphas bs4 _ Hwf2 Halp Hbs4 (T_Snd _ _ _ _ Hx2_4))).
    assert (Hae1 : muIPV_nd G4 D4
                     (FmEq TyW2 (TmApp TyTwo e1 (TmVar 1))
                                (TmCons TyTwo TmFalse (TmApp TyTwo e1_1 (TmApp TyTwo e1_2 (TmVar 1)))))).
    { rewrite He1_def.
      pose proof (ipv_app_cong_nd G4 D4 TyTwo _ _ (TmVar 1) (TmVar 1) eq_refl (Hprod_eq (TmVar 3) Hx1_4)
                    (ND_EqI _ _ _ _ _ _ HD4 Hq1_4)) as H1.
      pose proof (app_cons_nd G4 D4 TyTwo TmFalse (TmApp TyTwo e1_1 e1_2) (TmVar 1) eq_refl HD4
                    (has_type_False G4 ltac:(solve_ctx)) (has_type_App G4 TyTwo _ _ eq_refl He1_1 He1_2) Hq1_4) as H2.
      pose proof (ipv_inst3 G4 D4 TyW2 TyW2 TyW2 e1_1 e1_2 (TmVar 1) _ HD4 He1_1 He1_2 Hq1_4 (app_assoc_prv TyTwo eq_refl)) as H3;
        cbn [fm_subst] in H3; rewrite !tm_subst_App in H3; cbn [tm_subst scons] in H3.
      eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | apply ipv_cons_cong_nd; [apply ND_EqI; [exact HD4 | apply has_type_False; solve_ctx] | exact H3]]]. }
    assert (Hae2 : muIPV_nd G4 D4
                     (FmEq TyW2 (TmApp TyTwo e2 (TmVar 0))
                                (TmCons TyTwo TmFalse (TmApp TyTwo e2_1 (TmApp TyTwo e2_2 (TmVar 0)))))).
    { rewrite He2_def.
      pose proof (ipv_app_cong_nd G4 D4 TyTwo _ _ (TmVar 0) (TmVar 0) eq_refl (Hprod_eq (TmVar 2) Hx2_4)
                    (ND_EqI _ _ _ _ _ _ HD4 Hq2_4)) as H1.
      pose proof (app_cons_nd G4 D4 TyTwo TmFalse (TmApp TyTwo e2_1 e2_2) (TmVar 0) eq_refl HD4
                    (has_type_False G4 ltac:(solve_ctx)) (has_type_App G4 TyTwo _ _ eq_refl He2_1 He2_2) Hq2_4) as H2.
      pose proof (ipv_inst3 G4 D4 TyW2 TyW2 TyW2 e2_1 e2_2 (TmVar 0) _ HD4 He2_1 He2_2 Hq2_4 (app_assoc_prv TyTwo eq_refl)) as H3;
        cbn [fm_subst] in H3; rewrite !tm_subst_App in H3; cbn [tm_subst scons] in H3.
      eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | apply ipv_cons_cong_nd; [apply ND_EqI; [exact HD4 | apply has_type_False; solve_ctx] | exact H3]]]. }
    set (r1' := TmApp TyTwo e1_2 (TmVar 1)); set (r2' := TmApp TyTwo e2_2 (TmVar 0)).
    assert (Hr1' : has_type G4 r1' TyW2) by (apply has_type_App; auto).
    assert (Hr2' : has_type G4 r2' TyW2) by (apply has_type_App; auto).
    assert (Hcons_eq : muIPV_nd G4 D4 (FmEq TyW2 (TmCons TyTwo TmFalse (TmApp TyTwo e1_1 r1'))
                                                 (TmCons TyTwo TmFalse (TmApp TyTwo e2_1 r2')))).
    { eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hae1 |].
      eapply ipv_eq_trans; [apply ND_Hyp; [solve_ctx | exact HD4 | left; reflexivity] | exact Hae2]. }
    pose proof (proj2 (cons_inj_nd G4 D4 TyTwo _ _ _ _ eq_refl Hcons_eq)) as Happ1_eq.
    assert (Happ1_W : muIPV_nd G4 D4 (FmSub TyW2 TyW2 (TmApp TyTwo e1_1 r1') W4)).
    { eapply ipv_sub_trans;
        [ apply tl_sub_cons_nd; [exact HD4 | apply has_type_False; solve_ctx | apply has_type_App; auto]
        | eapply ipv_sub_eq_l; [exact Hae1 | apply ND_Hyp; [solve_ctx | exact HD4 | right; left; reflexivity]] ]. }
    assert (Hr1'_W : muIPV_nd G4 D4 (FmSub TyW2 TyW2 r1' W4))
      by (eapply ipv_sub_trans; [apply app_sub_r_nd; [reflexivity | exact HD4 | exact He1_1 | exact Hr1'] | exact Happ1_W]).
    assert (Hr2'_W : muIPV_nd G4 D4 (FmSub TyW2 TyW2 r2' W4)).
    { eapply ipv_sub_trans;
        [ apply app_sub_r_nd; [reflexivity | exact HD4 | exact He2_1 | exact Hr2']
        | eapply ipv_sub_eq_l; [exact Happ1_eq | exact Happ1_W] ]. }
    assert (Hbr_G4 : forall j aj bj4,
      nth_error alphas j = Some aj ->
      nth_error bs4 j = Some bj4 ->
      muIPV_nd G4 D4 (prefix_inj_fm aj (TyProd sA1 sA2) (TyProd sA1 sA2) u1_4 u2_4 W4 bj4)).
    { intros j aj bj4 Eaj Ebj4.
      unfold bs4 in Ebj4; rewrite nth_error_map in Ebj4.
      destruct (nth_error bs j) as [bj|] eqn:Ebj; simpl in Ebj4; [inversion Ebj4; subst bj4 | discriminate].
      pose proof (nd_ren Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)
                    G G4 xi4 Delta _ (Hbr j aj bj Eaj Ebj) ltac:(solve_ctx) (fun i a Hi => Hi)) as Hr0.
      rewrite fm_ren_prefix_inj_fm in Hr0; unfold u1_4, u2_4, W4; rewrite !Hsh4.
      eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hr0); [exact HD4 |].
      intros p Hp; apply in_map_iff in Hp as [q [<- Hq]]; do 6 right; apply in_map_iff; exists q; split; [| exact Hq];
        unfold fm_shift4, fm_shift3, fm_shift, xi4; rewrite !fm_ren_comp; reflexivity. }
    assert (Hbs4_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs4) = bs4).
    { intro w; rewrite map_map; transitivity (map (fun x => x) bs4); [| apply map_id];
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|x]; reflexivity. }
    (* Apply IH1 on (TmFst (TmVar 3), TmFst (TmVar 2)) *)
    assert (HIH1 : muIPV_nd G4 D4
                     (prefix_inj_fm sA1 sA1 sA1 (TmFst (TmVar 3)) (TmFst (TmVar 2)) W4
                       (penc_map K1 k (TmVar 0) (map (tm_ren (up_ren S)) bs4)))).
    { apply (IH1 G4 D4 alphas bs4 (TmFst (TmVar 3)) (TmFst (TmVar 2)) W4 Hwf1 Halp HD4 Hbs4 (T_Fst _ _ _ _ Hx1_4) (T_Fst _ _ _ _ Hx2_4) HW4).
      intros j aj bj4 Eaj Ebj4.
      destruct (has_type_branches_nth G4 alphas cs bs4 j aj TyW2 Hbs4 Eaj (nth_error_repeat_W2 k j ltac:(unfold k; apply nth_error_Some; rewrite Eaj; discriminate))) as [br4 [Ebr4 Hbr4]].
      rewrite Ebj4 in Ebr4; inversion Ebr4; subst br4.
      exact (prefix_inj_fm_mono_u G4 D4 aj (TyProd sA1 sA2) (TyProd sA1 sA2) sA1 sA1
               u1_4 u2_4 (TmFst (TmVar 3)) (TmFst (TmVar 2)) W4 bj4
               (forallb_closed_nth _ _ _ Halp Eaj) HD4
               ltac:(unfold u1_4; solve_weaken)
               ltac:(unfold u2_4; solve_weaken)
               (T_Fst _ _ _ _ Hx1_4) (T_Fst _ _ _ _ Hx2_4) HW4 Hbr4
               (Hbr_G4 j aj bj4 Eaj Ebj4)
               (ipv_sub_trans _ _ _ _ _ _ _ _ (fst_sub_nd _ _ _ _ _ HD4 Hx1_4) (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))))
               (ipv_sub_trans _ _ _ _ _ _ _ _ (fst_sub_nd _ _ _ _ _ HD4 Hx2_4) (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))))). }
    assert (Hpm1_br : has_type (sA1 :: G4) (penc_map K1 k (TmVar 0) (map (tm_ren (up_ren S)) bs4)) TyW2)
      by (apply (has_type_penc_map K1 (sA1 :: G4) alphas _ (TmVar 0) Hwf1 Halp
                   (has_type_branches_weaken G4 sA1 alphas cs bs4 ltac:(solve_ctx) HsA1 Halp Hbs4)
                   (T_Var (sA1 :: G4) 0 sA1 ltac:(solve_ctx) eq_refl))).
    assert (Hpm1_sub : forall w, tm_subst0 w (penc_map K1 k (TmVar 0) (map (tm_ren (up_ren S)) bs4)) = penc_map K1 k w bs4)
      by (intro w; unfold tm_subst0; rewrite penc_map_subst by exact Hwf1; rewrite Hbs4_sub; reflexivity).
    pose proof (prefix_inj_fm_elim G4 D4 sA1 sA1 sA1 (TmFst (TmVar 3)) (TmFst (TmVar 2)) W4
                  (penc_map K1 k (TmVar 0) (map (tm_ren (up_ren S)) bs4))
                  (TmFst (TmVar 3)) (TmFst (TmVar 2)) r1' r2'
                  HsA1 (T_Fst _ _ _ _ Hx1_4) (T_Fst _ _ _ _ Hx2_4) HW4 Hpm1_br
                  (T_Fst _ _ _ _ Hx1_4) (T_Fst _ _ _ _ Hx2_4) Hr1' Hr2' HIH1
                  (sub_refl_nd sA1 G4 D4 _ HsA1 HD4 (T_Fst _ _ _ _ Hx1_4))
                  (sub_refl_nd sA1 G4 D4 _ HsA1 HD4 (T_Fst _ _ _ _ Hx2_4))
                  Hr1'_W Hr2'_W
                  ltac:(rewrite Hpm1_sub; exact Happ1_W)
                  ltac:(rewrite !Hpm1_sub; exact Happ1_eq)) as Hres1.
    (* Apply IH2 on (TmSnd (TmVar 3), TmSnd (TmVar 2)) *)
    assert (HIH2 : muIPV_nd G4 D4
                     (prefix_inj_fm sA2 sA2 sA2 (TmSnd (TmVar 3)) (TmSnd (TmVar 2)) W4
                       (penc_map K2 k (TmVar 0) (map (tm_ren (up_ren S)) bs4)))).
    { apply (IH2 G4 D4 alphas bs4 (TmSnd (TmVar 3)) (TmSnd (TmVar 2)) W4 Hwf2 Halp HD4 Hbs4 (T_Snd _ _ _ _ Hx1_4) (T_Snd _ _ _ _ Hx2_4) HW4).
      intros j aj bj4 Eaj Ebj4.
      destruct (has_type_branches_nth G4 alphas cs bs4 j aj TyW2 Hbs4 Eaj (nth_error_repeat_W2 k j ltac:(unfold k; apply nth_error_Some; rewrite Eaj; discriminate))) as [br4 [Ebr4 Hbr4]].
      rewrite Ebj4 in Ebr4; inversion Ebr4; subst br4.
      exact (prefix_inj_fm_mono_u G4 D4 aj (TyProd sA1 sA2) (TyProd sA1 sA2) sA2 sA2
               u1_4 u2_4 (TmSnd (TmVar 3)) (TmSnd (TmVar 2)) W4 bj4
               (forallb_closed_nth _ _ _ Halp Eaj) HD4
               ltac:(unfold u1_4; solve_weaken)
               ltac:(unfold u2_4; solve_weaken)
               (T_Snd _ _ _ _ Hx1_4) (T_Snd _ _ _ _ Hx2_4) HW4 Hbr4
               (Hbr_G4 j aj bj4 Eaj Ebj4)
               (ipv_sub_trans _ _ _ _ _ _ _ _ (snd_sub_nd _ _ _ _ _ HD4 Hx1_4) (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))))
               (ipv_sub_trans _ _ _ _ _ _ _ _ (snd_sub_nd _ _ _ _ _ HD4 Hx2_4) (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))))). }
    assert (Hpm2_br : has_type (sA2 :: G4) (penc_map K2 k (TmVar 0) (map (tm_ren (up_ren S)) bs4)) TyW2)
      by (apply (has_type_penc_map K2 (sA2 :: G4) alphas _ (TmVar 0) Hwf2 Halp
                   (has_type_branches_weaken G4 sA2 alphas cs bs4 ltac:(solve_ctx) HsA2 Halp Hbs4)
                   (T_Var (sA2 :: G4) 0 sA2 ltac:(solve_ctx) eq_refl))).
    assert (Hpm2_sub : forall w, tm_subst0 w (penc_map K2 k (TmVar 0) (map (tm_ren (up_ren S)) bs4)) = penc_map K2 k w bs4)
      by (intro w; unfold tm_subst0; rewrite penc_map_subst by exact Hwf2; rewrite Hbs4_sub; reflexivity).
    pose proof (prefix_inj_fm_elim G4 D4 sA2 sA2 sA2 (TmSnd (TmVar 3)) (TmSnd (TmVar 2)) W4
                  (penc_map K2 k (TmVar 0) (map (tm_ren (up_ren S)) bs4))
                  (TmSnd (TmVar 3)) (TmSnd (TmVar 2)) (TmVar 1) (TmVar 0)
                  HsA2 (T_Snd _ _ _ _ Hx1_4) (T_Snd _ _ _ _ Hx2_4) HW4 Hpm2_br
                  (T_Snd _ _ _ _ Hx1_4) (T_Snd _ _ _ _ Hx2_4) Hq1_4 Hq2_4 HIH2
                  (sub_refl_nd sA2 G4 D4 _ HsA2 HD4 (T_Snd _ _ _ _ Hx1_4))
                  (sub_refl_nd sA2 G4 D4 _ HsA2 HD4 (T_Snd _ _ _ _ Hx2_4))
                  (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_intror (or_introl eq_refl)))))
                  (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_introl eq_refl))))
                  ltac:(rewrite Hpm2_sub; exact Hr1'_W)
                  ltac:(rewrite !Hpm2_sub; exact (ND_AndE2 _ _ _ _ _ _ Hres1))) as Hres2.
    assert (Heta1 : muIPV_nd G4 D4 (FmEq (TyProd sA1 sA2) (TmVar 3) (TmPair (TmFst (TmVar 3)) (TmSnd (TmVar 3)))))
      by (apply ND_Ax; [exact HD4 | apply (Ax_D2_Eta Intuitionistic G4 sA1 sA2 (TmVar 3) Hx1_4)]).
    assert (Heta2 : muIPV_nd G4 D4 (FmEq (TyProd sA1 sA2) (TmVar 2) (TmPair (TmFst (TmVar 2)) (TmSnd (TmVar 2)))))
      by (apply ND_Ax; [exact HD4 | apply (Ax_D2_Eta Intuitionistic G4 sA1 sA2 (TmVar 2) Hx2_4)]).
    apply ND_AndI;
      [ eapply ipv_eq_trans; [exact Heta1 | eapply ipv_eq_trans; [apply ipv_pair_cong_nd; [exact (ND_AndE1 _ _ _ _ _ _ Hres1) | exact (ND_AndE1 _ _ _ _ _ _ Hres2)] | apply ipv_eq_sym; exact Heta2]]
      | exact (ND_AndE2 _ _ _ _ _ _ Hres2) ].
  - (* TyMu H *)
    pose proof (has_type_wf_ctx _ _ _ Hu1) as Hctx.
    simpl in Hwf.
    set (k := length alphas); set (cs := repeat TyW2 k).
    assert (Hcs : forallb is_closed cs = true) by apply forallb_closed_repeat_W2.
    set (F_A := ty_subst (up_ty (list_ty_subst alphas)) H).
    set (muA := TyMu F_A).
    assert (HcMuA : is_closed muA = true)
      by (change muA with (ty_inst alphas (TyMu H)); apply is_closed_inst; [simpl; exact Hwf | exact Halp]).
    change (ty_inst alphas (TyMu H)) with muA in Hu1, Hu2 |- *.
    set (bs1 := map (tm_ren (up_ren S)) bs).
    assert (Hbs1 : has_type_branches (muA :: G) alphas cs bs1) by (apply has_type_branches_weaken; auto).
    set (pm_mu := penc_map (TyMu H) k (TmVar 0) bs1).
    assert (Hpm_mu : has_type (muA :: G) pm_mu TyW2)
      by (apply (has_type_penc_map (TyMu H) (muA :: G) alphas bs1 (TmVar 0) Hwf Halp Hbs1
                   (T_Var (muA :: G) 0 muA ltac:(solve_ctx) eq_refl))).
    set (inner := prefix_inj_inner_fm muA muA (tm_shift u2) (tm_shift W0) pm_mu).
    assert (HwInner : wf_fm (muA :: G) inner)
      by (apply wf_fm_prefix_inj_inner; [exact HcMuA | apply has_type_weaken; auto | apply has_type_weaken; auto | exact Hpm_mu]).
    assert (Hax_ind : muIPV_nd G Delta (SubInd_fm Intuitionistic muA muA u1 inner))
      by (apply ND_Ax; [exact HDel | apply (Ax_SubInd Intuitionistic G muA muA u1 inner HcMuA Hu1 HwInner (is_Delta0_prefix_inj_inner _ _ _ _ _))]).
    unfold prefix_inj_fm; fold bs1 pm_mu inner.
    eapply ND_ImpE; [exact Hax_ind |].
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [exact HcMuA | exact Hu1 | exact HDel |].
    set (G1 := muA :: G).
    assert (Hw1 : has_type G1 (TmVar 0) muA) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hout1 : has_type G1 (TmOut (TmVar 0)) (unfold_mu F_A)) by (apply T_Out; exact Hw1).
    set (IH_ante := ind_hyp_ante Intuitionistic muA inner).
    assert (HwIH : wf_fm G1 IH_ante).
    { simpl; eapply wf_fm_BForallSub; [exact HcMuA | exact Hout1 |].
      apply (wf_fm_ren G1 (muA :: G1) (up_ren S) inner HwInner);
        [solve_ctx | intros [|x] a Hx; exact Hx]. }
    apply ND_ImpI; [exact HwIH |].
    set (D1 := IH_ante :: FmSub muA muA (TmVar 0) (tm_shift u1) :: map fm_shift Delta).
    assert (HD1 : Forall (wf_fm G1) D1).
    { unfold D1; constructor; [exact HwIH |].
      constructor; [apply WF_Sub; [exact Hw1 | apply has_type_weaken; auto] |].
      apply Forall_map_fm_shift; [exact HcMuA | exact HDel]. }
    (* Observe that IH_ante = prefix_inj_fm muA (unfold_mu F_A) muA (TmOut (TmVar 0)) (tm_shift u2) (tm_shift W0) (tm_ren (up_ren S) pm_mu)! *)
    assert (HIH_eq : IH_ante =
      prefix_inj_fm muA (unfold_mu F_A) muA (TmOut (TmVar 0)) (tm_shift u2) (tm_shift W0) (tm_ren (up_ren S) pm_mu)).
    { unfold IH_ante, inner, prefix_inj_fm; cbn [ind_hyp_ante].
      rewrite fm_ren_prefix_inj_inner, !up_ren_tm_shift; reflexivity. }
    apply (prefix_inj_inner_intro G D1 muA muA (tm_shift u2) (tm_shift W0) pm_mu
             HcMuA HD1 (has_type_weaken _ _ _ _ HcMuA Hu2) (has_type_weaken _ _ _ _ HcMuA HW0) Hpm_mu).
    set (G4 := TyW2 :: TyW2 :: muA :: G1).
    set (e1 := tm_shift (tm_shift (tm_shift pm_mu))).
    set (e2 := tm_shift (tm_shift (tm_ren (up_ren S) pm_mu))).
    set (W4 := tm_shift (tm_shift (tm_shift (tm_shift W0)))).
    set (u1_4 := tm_shift (tm_shift (tm_shift (tm_shift u1)))).
    set (u2_4 := tm_shift (tm_shift (tm_shift (tm_shift u2)))).
    set (D4 := FmEq TyW2 (TmApp TyTwo e1 (TmVar 1)) (TmApp TyTwo e2 (TmVar 0)) ::
               FmSub TyW2 TyW2 (TmApp TyTwo e1 (TmVar 1)) W4 ::
               FmSub TyW2 TyW2 (TmVar 0) W4 ::
               FmSub TyW2 TyW2 (TmVar 1) W4 ::
               FmSub muA muA (TmVar 2) u2_4 ::
               map fm_shift3 D1).
    assert (Hpm_x2 : has_type (muA :: G1) (tm_ren (up_ren S) pm_mu) TyW2)
      by (apply (has_type_ren G1 (muA :: G1) (up_ren S) pm_mu TyW2 Hpm_mu); [solve_ctx | intros [|x] a Hx; exact Hx]).
    assert (He1 : has_type G4 e1 TyW2) by (unfold e1; solve_weaken).
    assert (He2 : has_type G4 e2 TyW2) by (unfold e2; solve_weaken).
    assert (HW4 : has_type G4 W4 TyW2) by (unfold W4; solve_weaken).
    assert (HD4 : Forall (wf_fm G4) D4).
    { unfold D4; constructor; [apply WF_Eq; apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity] | reflexivity | exact He2 | apply T_Var; [solve_ctx | reflexivity]] |].
      constructor; [apply WF_Sub; [apply has_type_App; [reflexivity | exact He1 | apply T_Var; [solve_ctx | reflexivity]] | exact HW4] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | exact HW4] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | exact HW4] |].
      constructor; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | unfold u2_4; solve_weaken] |].
      apply Forall_map_fm_shift3; [exact HD1 | exact HcMuA]. }
    set (xi4 := fun i => S (S (S (S i)))).
    set (bs4 := map (tm_ren (up_ren xi4)) bs).
    assert (Hbs4 : has_type_branches G4 alphas cs bs4)
      by (eapply (proj2 has_type_ren_mut); [exact Hbs | solve_ctx | exact Halp | intros i a Hi; exact Hi]).
    assert (Hsh4 : forall t, tm_shift (tm_shift (tm_shift (tm_shift t))) = tm_ren xi4 t)
      by (intro t; unfold tm_shift, xi4; rewrite !tm_ren_comp; reflexivity).
    assert (He1_def : e1 = penc_map (TyMu H) k (TmVar 3) bs4).
    { unfold e1, pm_mu, bs1, tm_shift; rewrite !penc_map_ren by exact Hwf; cbn [tm_ren]; f_equal;
        unfold bs4; rewrite !map_map; apply map_ext; intro b; rewrite !tm_ren_comp; apply tm_ren_ext; intros [|x]; reflexivity. }
    assert (He2_def : e2 = penc_map (TyMu H) k (TmVar 2) bs4).
    { unfold e2, pm_mu, bs1, tm_shift; rewrite !penc_map_ren by exact Hwf; cbn [tm_ren up_ren]; f_equal;
        unfold bs4; rewrite !map_map; apply map_ext; intro b; rewrite !tm_ren_comp; apply tm_ren_ext; intros [|x]; reflexivity. }
    assert (Hx1_4 : has_type G4 (TmVar 3) muA) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hx2_4 : has_type G4 (TmVar 2) muA) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hq1_4 : has_type G4 (TmVar 1) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hq2_4 : has_type G4 (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    set (b0_4 := penc_map (TyMu H) k (TmVar 0) (map (tm_ren (up_ren S)) bs4)).
    assert (Hb0_4 : has_type (muA :: G4) b0_4 TyW2)
      by (apply (has_type_penc_map (TyMu H) (muA :: G4) alphas _ (TmVar 0) Hwf Halp
                   (has_type_branches_weaken G4 muA alphas cs bs4 ltac:(solve_ctx) HcMuA Halp Hbs4)
                   (T_Var (muA :: G4) 0 muA ltac:(solve_ctx) eq_refl))).
    assert (Hbs4_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs4) = bs4).
    { intro w; rewrite map_map; transitivity (map (fun x => x) bs4); [| apply map_id];
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|x]; reflexivity. }
    (* Unfold penc_map (TyMu H) k x bs4 = TmCons TyTwo TmTrue (penc_map H (S k) (TmOut x) (b0_4 :: bs4)) *)
    assert (Hmu_unfold : forall x,
      has_type G4 x muA ->
      muIPV_nd G4 D4
        (FmEq TyW2 (penc_map (TyMu H) k x bs4)
          (TmCons TyTwo TmTrue (penc_map H (S k) (TmOut x) (b0_4 :: bs4))))).
    { intros x Hx.
      assert (Heta : muIPV_nd G4 D4 (FmEq muA (TmIn F_A (TmOut x)) x))
        by (apply ND_Ax; [exact HD4 | apply (Ax_D4_Eta Intuitionistic G4 F_A x Hx)]).
      pose proof (ipv_eq_cong G4 D4 muA TyW2 b0_4 _ _ Hb0_4 (ipv_eq_sym _ _ _ _ _ Heta)) as Hc1.
      unfold b0_4 in Hc1; unfold tm_subst0 in Hc1 at 1 2; rewrite !penc_map_subst in Hc1 by exact Hwf;
        rewrite !Hbs4_sub in Hc1;
        change (tm_subst (scons x TmVar) (TmVar 0)) with x in Hc1;
        change (tm_subst (scons (TmIn F_A (TmOut x)) TmVar) (TmVar 0)) with (TmIn F_A (TmOut x)) in Hc1.
      pose proof (penc_map_mu_in_nd H G4 D4 alphas bs4 (TmOut x) Hwf Halp HD4 Hbs4 (T_Out _ F_A _ Hx)) as Hc2.
      fold k F_A b0_4 in Hc2; eapply ipv_eq_trans; [exact Hc1 | exact Hc2]. }
    pose proof (unfold_mu_cons_ty_inst alphas H Hwf Halp) as HunfA;
      change (ty_inst alphas (TyMu H)) with muA in HunfA; fold F_A in HunfA.
    set (v1 := TmOut (TmVar 3)); set (v2 := TmOut (TmVar 2)).
    assert (Hv1 : has_type G4 v1 (unfold_mu F_A)) by (apply T_Out; exact Hx1_4).
    assert (Hv2 : has_type G4 v2 (unfold_mu F_A)) by (apply T_Out; exact Hx2_4).
    assert (Hv1' : has_type G4 v1 (ty_inst (muA :: alphas) H)) by (rewrite <- HunfA; exact Hv1).
    assert (Hv2' : has_type G4 v2 (ty_inst (muA :: alphas) H)) by (rewrite <- HunfA; exact Hv2).
    assert (Hbs_ext4 : has_type_branches G4 (muA :: alphas) (repeat TyW2 (S k)) (b0_4 :: bs4))
      by (apply TB_Cons; [exact Hb0_4 | exact Hbs4]).
    set (eh1 := penc_map H (S k) v1 (b0_4 :: bs4)); set (eh2 := penc_map H (S k) v2 (b0_4 :: bs4)).
    assert (Heh1 : has_type G4 eh1 TyW2)
      by (exact (has_type_penc_map H G4 (muA :: alphas) (b0_4 :: bs4) v1 Hwf ltac:(simpl; rewrite HcMuA, Halp; reflexivity) Hbs_ext4 Hv1')).
    assert (Heh2 : has_type G4 eh2 TyW2)
      by (exact (has_type_penc_map H G4 (muA :: alphas) (b0_4 :: bs4) v2 Hwf ltac:(simpl; rewrite HcMuA, Halp; reflexivity) Hbs_ext4 Hv2')).
    assert (Hae1 : muIPV_nd G4 D4 (FmEq TyW2 (TmApp TyTwo e1 (TmVar 1)) (TmCons TyTwo TmTrue (TmApp TyTwo eh1 (TmVar 1))))).
    { rewrite He1_def; eapply ipv_eq_trans;
        [ apply ipv_app_cong_nd; [reflexivity | exact (Hmu_unfold (TmVar 3) Hx1_4) | apply ND_EqI; [exact HD4 | exact Hq1_4]]
        | apply app_cons_nd; [reflexivity | exact HD4 | apply has_type_True; solve_ctx | exact Heh1 | exact Hq1_4] ]. }
    assert (Hae2 : muIPV_nd G4 D4 (FmEq TyW2 (TmApp TyTwo e2 (TmVar 0)) (TmCons TyTwo TmTrue (TmApp TyTwo eh2 (TmVar 0))))).
    { rewrite He2_def; eapply ipv_eq_trans;
        [ apply ipv_app_cong_nd; [reflexivity | exact (Hmu_unfold (TmVar 2) Hx2_4) | apply ND_EqI; [exact HD4 | exact Hq2_4]]
        | apply app_cons_nd; [reflexivity | exact HD4 | apply has_type_True; solve_ctx | exact Heh2 | exact Hq2_4] ]. }
    assert (Hcons_eq : muIPV_nd G4 D4 (FmEq TyW2 (TmCons TyTwo TmTrue (TmApp TyTwo eh1 (TmVar 1)))
                                                 (TmCons TyTwo TmTrue (TmApp TyTwo eh2 (TmVar 0))))).
    { eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hae1 |].
      eapply ipv_eq_trans; [apply ND_Hyp; [solve_ctx | exact HD4 | left; reflexivity] | exact Hae2]. }
    pose proof (proj2 (cons_inj_nd G4 D4 TyTwo _ _ _ _ eq_refl Hcons_eq)) as HappH_eq.
    assert (HappH_W : muIPV_nd G4 D4 (FmSub TyW2 TyW2 (TmApp TyTwo eh1 (TmVar 1)) W4)).
    { eapply ipv_sub_trans;
        [ apply tl_sub_cons_nd; [exact HD4 | apply has_type_True; solve_ctx | apply has_type_App; auto]
        | eapply ipv_sub_eq_l; [exact Hae1 | apply ND_Hyp; [solve_ctx | exact HD4 | right; left; reflexivity]] ]. }
    (* Apply IHH on (v1, v2, W4) with branches (b0_4 :: bs4) *)
    assert (HIHH : muIPV_nd G4 D4
                     (prefix_inj_fm (ty_inst (muA :: alphas) H) (ty_inst (muA :: alphas) H) (ty_inst (muA :: alphas) H)
                       v1 v2 W4
                       (penc_map H (S k) (TmVar 0) (map (tm_ren (up_ren S)) (b0_4 :: bs4))))).
    { replace (S k) with (length (muA :: alphas)) by reflexivity.
      apply (IHH G4 D4 (muA :: alphas) (b0_4 :: bs4) v1 v2 W4 Hwf ltac:(simpl; rewrite HcMuA, Halp; reflexivity) HD4 Hbs_ext4 Hv1' Hv2' HW4).
      intros [|j] aj bj Eaj Ebj; simpl in Eaj, Ebj.
      - (* Branch 0: recursive IH_ante from D1 *)
        inversion Eaj; inversion Ebj; subst aj bj.
        assert (HIH4 : muIPV_nd G4 D4 (fm_shift3 IH_ante))
          by (apply ND_Hyp; [solve_ctx | exact HD4 | do 5 right; left; reflexivity]).
        rewrite HIH_eq in HIH4.
        assert (Hsh3_eq : fm_shift3 (prefix_inj_fm muA (unfold_mu F_A) muA (TmOut (TmVar 0)) (tm_shift u2) (tm_shift W0) (tm_ren (up_ren S) pm_mu)) =
                          prefix_inj_fm muA (unfold_mu F_A) muA v1 u2_4 W4 b0_4).
        { unfold fm_shift3, fm_shift; rewrite !fm_ren_prefix_inj_fm; f_equal.
          unfold b0_4, pm_mu, bs1; rewrite !penc_map_ren by exact Hwf; cbn [tm_ren up_ren]; f_equal.
          unfold bs4; rewrite !map_map; apply map_ext; intro b; rewrite !tm_ren_comp;
            apply tm_ren_ext; intros [|x]; reflexivity. }
        rewrite Hsh3_eq in HIH4.
        assert (Hv2_u2 : muIPV_nd G4 D4 (FmSub (unfold_mu F_A) muA v2 u2_4)).
        { eapply ipv_sub_trans;
            [ apply out_sub_nd; [exact HD4 | exact Hx2_4]
            | apply ND_Hyp; [solve_ctx | exact HD4 | do 4 right; left; reflexivity] ]. }
        rewrite <- HunfA.
        exact (prefix_inj_fm_mono_u G4 D4 muA (unfold_mu F_A) muA (unfold_mu F_A) (unfold_mu F_A)
                 v1 u2_4 v1 v2 W4 b0_4
                 HcMuA HD4 Hv1 ltac:(unfold u2_4; solve_weaken)
                 Hv1 Hv2 HW4 Hb0_4 HIH4
                 (sub_refl_nd (unfold_mu F_A) G4 D4 v1 (is_closed_unfold_mu F_A HcMuA) HD4 Hv1)
                 Hv2_u2).
      - (* Branch S j: outer branch hypothesis from Hbr *)
        unfold bs4 in Ebj; rewrite nth_error_map in Ebj.
        destruct (nth_error bs j) as [bj0|] eqn:Ebj0; simpl in Ebj; [inversion Ebj; subst bj | discriminate].
        assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp Eaj)).
        pose proof (nd_ren Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)
                      G G4 xi4 Delta _ (Hbr j aj bj0 Eaj Ebj0) ltac:(solve_ctx) (fun i a Hi => Hi)) as Hr0.
        rewrite fm_ren_prefix_inj_fm in Hr0.
        assert (Hpf4 : muIPV_nd G4 D4 (prefix_inj_fm aj muA muA u1_4 u2_4 W4 (tm_ren (up_ren xi4) bj0))).
        { unfold u1_4, u2_4, W4; rewrite !Hsh4.
          eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hr0); [exact HD4 |].
          intros p Hp; apply in_map_iff in Hp as [q [<- Hq]]; do 5 right; simpl; right; right;
            apply in_map_iff; exists (fm_shift q); split;
              [ unfold fm_shift3, fm_shift, xi4; rewrite !fm_ren_comp; reflexivity
              | apply in_map; exact Hq ]. }
        assert (Hx1_u1 : muIPV_nd G4 D4 (FmSub muA muA (TmVar 3) u1_4))
          by (apply ND_Hyp; [solve_ctx | exact HD4 | do 5 right; right; left; reflexivity]).
        assert (Hx2_u2 : muIPV_nd G4 D4 (FmSub muA muA (TmVar 2) u2_4))
          by (apply ND_Hyp; [solve_ctx | exact HD4 | do 4 right; left; reflexivity]).
        assert (Hv1_u1 : muIPV_nd G4 D4 (FmSub (unfold_mu F_A) muA v1 u1_4))
          by (eapply ipv_sub_trans; [apply out_sub_nd; [exact HD4 | exact Hx1_4] | exact Hx1_u1]).
        assert (Hv2_u2 : muIPV_nd G4 D4 (FmSub (unfold_mu F_A) muA v2 u2_4))
          by (eapply ipv_sub_trans; [apply out_sub_nd; [exact HD4 | exact Hx2_4] | exact Hx2_u2]).
        destruct (has_type_branches_nth G4 alphas cs bs4 j aj TyW2 Hbs4 Eaj (nth_error_repeat_W2 k j ltac:(unfold k; apply nth_error_Some; rewrite Eaj; discriminate))) as [br4 [Ebr4 Hbr4]].
        unfold bs4 in Ebr4; rewrite nth_error_map, Ebj0 in Ebr4; inversion Ebr4; subst br4.
        rewrite <- HunfA.
        exact (prefix_inj_fm_mono_u G4 D4 aj muA muA (unfold_mu F_A) (unfold_mu F_A)
                 u1_4 u2_4 v1 v2 W4 (tm_ren (up_ren xi4) bj0)
                 Haj HD4
                 ltac:(unfold u1_4; solve_weaken)
                 ltac:(unfold u2_4; solve_weaken)
                 Hv1 Hv2 HW4 Hbr4 Hpf4 Hv1_u1 Hv2_u2). }
    set (sH := ty_inst (muA :: alphas) H).
    assert (HsH : is_closed sH = true) by (unfold sH; rewrite <- HunfA; apply is_closed_unfold_mu; exact HcMuA).
    assert (HpmH_br : has_type (sH :: G4) (penc_map H (S k) (TmVar 0) (map (tm_ren (up_ren S)) (b0_4 :: bs4))) TyW2)
      by (apply (has_type_penc_map H (sH :: G4) (muA :: alphas) _ (TmVar 0) Hwf
                   ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
                   (has_type_branches_weaken G4 sH (muA :: alphas) (repeat TyW2 (S k)) (b0_4 :: bs4) ltac:(solve_ctx) HsH ltac:(simpl; rewrite HcMuA, Halp; reflexivity) Hbs_ext4)
                   (T_Var (sH :: G4) 0 sH ltac:(solve_ctx) eq_refl))).
    assert (HpmH_sub : forall w, tm_subst0 w (penc_map H (S k) (TmVar 0) (map (tm_ren (up_ren S)) (b0_4 :: bs4))) = penc_map H (S k) w (b0_4 :: bs4)).
    { intro w; unfold tm_subst0; rewrite penc_map_subst by exact Hwf; cbn [tm_subst scons]; f_equal.
      cbn [map]; rewrite Hbs4_sub; f_equal; rewrite tm_subst_ren; etransitivity;
        [| apply tm_subst_id]; apply tm_subst_ext; intros [|x]; reflexivity. }
    pose proof (prefix_inj_fm_elim G4 D4 sH sH sH v1 v2 W4
                  (penc_map H (S k) (TmVar 0) (map (tm_ren (up_ren S)) (b0_4 :: bs4)))
                  v1 v2 (TmVar 1) (TmVar 0)
                  HsH Hv1' Hv2' HW4 HpmH_br Hv1' Hv2' Hq1_4 Hq2_4 HIHH
                  (sub_refl_nd sH G4 D4 v1 HsH HD4 Hv1')
                  (sub_refl_nd sH G4 D4 v2 HsH HD4 Hv2')
                  (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_intror (or_introl eq_refl)))))
                  (ND_Hyp _ _ G4 D4 _ ltac:(solve_ctx) HD4 (or_intror (or_intror (or_introl eq_refl))))
                  ltac:(rewrite HpmH_sub; exact HappH_W)
                  ltac:(rewrite !HpmH_sub; exact HappH_eq)) as HresH.
    assert (Hv_eq : muIPV_nd G4 D4 (FmEq (unfold_mu F_A) v1 v2))
      by (rewrite HunfA; exact (ND_AndE1 _ _ _ _ _ _ HresH)).
    assert (Hf_inA : has_type (unfold_mu F_A :: G4) (TmIn F_A (TmVar 0)) muA)
      by (apply T_In; [exact HcMuA | apply T_Var; [apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMuA | solve_ctx] | reflexivity]]).
    pose proof (ipv_eq_cong G4 D4 (unfold_mu F_A) muA _ _ _ Hf_inA Hv_eq) as Hin_eq; unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
    assert (Heta1 : muIPV_nd G4 D4 (FmEq muA (TmIn F_A v1) (TmVar 3)))
      by (apply ND_Ax; [exact HD4 | apply (Ax_D4_Eta Intuitionistic G4 F_A (TmVar 3) Hx1_4)]).
    assert (Heta2 : muIPV_nd G4 D4 (FmEq muA (TmIn F_A v2) (TmVar 2)))
      by (apply ND_Ax; [exact HD4 | apply (Ax_D4_Eta Intuitionistic G4 F_A (TmVar 2) Hx2_4)]).
    apply ND_AndI;
      [ eapply ipv_eq_trans; [apply ipv_eq_sym; exact Heta1 | eapply ipv_eq_trans; [exact Hin_eq | exact Heta2]]
      | exact (ND_AndE2 _ _ _ _ _ _ HresH) ].
Qed.

(** Closed-sort Unique Prefix Readability in [\mu\mathsf{IPV}]:
    [\mathsf{app}(\mathsf{enc}_\sigma(x), r_1) = \mathsf{app}(\mathsf{enc}_\sigma(y), r_2) \to x =_\sigma y \land r_1 = r_2] *)
Lemma enc_prefix_readability_nd : forall sigma G Delta x y r1 r2,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G y sigma ->
  has_type G r1 TyW2 ->
  has_type G r2 TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmApp TyTwo (enc_ap sigma x) r1) (TmApp TyTwo (enc_ap sigma y) r2)) ->
  muIPV_nd G Delta (FmAnd (FmEq sigma x y) (FmEq TyW2 r1 r2)).
Proof.
  intros sigma G Delta x y r1 r2 Hs HDel Hx Hy Hr1 Hr2 Happ_eq.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  assert (Hinst : ty_inst [] sigma = sigma) by (apply ty_subst_closed; exact Hs).
  set (W0 := TmApp TyTwo (penc_map sigma 0 x []) r1).
  assert (Hpm_x : has_type G (penc_map sigma 0 x []) TyW2)
    by (apply (has_type_penc_map sigma G [] [] x Hs eq_refl (TB_Nil G)); rewrite Hinst; exact Hx).
  assert (Hpm_y : has_type G (penc_map sigma 0 y []) TyW2)
    by (apply (has_type_penc_map sigma G [] [] y Hs eq_refl (TB_Nil G)); rewrite Hinst; exact Hy).
  assert (HW0 : has_type G W0 TyW2) by (apply has_type_App; [reflexivity | exact Hpm_x | exact Hr1]).
  pose proof (lemma_4_4_enc_prefix_inj_nd sigma G Delta [] [] x y W0
                Hs eq_refl HDel (TB_Nil G)
                ltac:(rewrite Hinst; exact Hx) ltac:(rewrite Hinst; exact Hy) HW0
                (fun j aj bj Eaj _ => ltac:(destruct j; discriminate Eaj))) as Hpf.
  rewrite Hinst in Hpf.
  assert (Hpm_0 : has_type (sigma :: G) (penc_map sigma 0 (TmVar 0) []) TyW2)
    by (apply (has_type_penc_map sigma (sigma :: G) [] [] (TmVar 0) Hs eq_refl (TB_Nil _));
        rewrite Hinst; apply T_Var; [solve_ctx | reflexivity]).
  assert (Hpm_sub : forall t, tm_subst0 t (penc_map sigma 0 (TmVar 0) []) = penc_map sigma 0 t [])
    by (intro t; unfold tm_subst0; rewrite penc_map_subst by exact Hs; reflexivity).
  (* Relate penc_map sigma 0 t [] = enc_ap sigma t via map_closed_id_nd *)
  assert (Hpm_enc : forall t, has_type G t sigma ->
    muIPV_nd G Delta (FmEq TyW2 (penc_map sigma 0 t []) (enc_ap sigma t))).
  { intros t Ht.
    pose proof (map_closed_id_nd sigma G Delta [] [] [] t Hs eq_refl eq_refl eq_refl HDel (TB_Nil G) Ht) as Hmid.
    pose proof (ipv_eq_cong G Delta sigma TyW2 (enc_tm sigma) _ _
                  (closed1_weaken_ctx sigma TyW2 _ G Hs Hctx (has_type_enc_tm sigma Hs)) Hmid) as Hc.
    exact Hc. }
  pose proof (ipv_app_cong_nd G Delta TyTwo _ _ r1 r1 eq_refl (Hpm_enc x Hx) (ND_EqI _ _ _ _ _ _ HDel Hr1)) as Hax.
  pose proof (ipv_app_cong_nd G Delta TyTwo _ _ r2 r2 eq_refl (Hpm_enc y Hy) (ND_EqI _ _ _ _ _ _ HDel Hr2)) as Hay.
  assert (Happ_pm_eq : muIPV_nd G Delta
                         (FmEq TyW2 (TmApp TyTwo (penc_map sigma 0 x []) r1)
                                    (TmApp TyTwo (penc_map sigma 0 y []) r2)))
    by (eapply ipv_eq_trans; [exact Hax | eapply ipv_eq_trans; [exact Happ_eq | apply ipv_eq_sym; exact Hay]]).
  assert (Hr1_W0 : muIPV_nd G Delta (FmSub TyW2 TyW2 r1 W0))
    by (apply app_sub_r_nd; [reflexivity | exact HDel | exact Hpm_x | exact Hr1]).
  assert (Hr2_W0 : muIPV_nd G Delta (FmSub TyW2 TyW2 r2 W0)).
  { eapply ipv_sub_trans;
      [ apply app_sub_r_nd; [reflexivity | exact HDel | exact Hpm_y | exact Hr2]
      | eapply ipv_sub_eq_l; [exact Happ_pm_eq | apply sub_refl_nd; [reflexivity | exact HDel | exact HW0]] ]. }
  exact (prefix_inj_fm_elim G Delta sigma sigma sigma x y W0
           (penc_map sigma 0 (TmVar 0) []) x y r1 r2
           Hs Hx Hy HW0 Hpm_0 Hx Hy Hr1 Hr2 Hpf
           (sub_refl_nd sigma G Delta x Hs HDel Hx)
           (sub_refl_nd sigma G Delta y Hs HDel Hy)
           Hr1_W0 Hr2_W0
           ltac:(rewrite Hpm_sub; apply sub_refl_nd; [reflexivity | exact HDel | exact HW0])
           ltac:(rewrite !Hpm_sub; exact Happ_pm_eq)).
Qed.

(** Lemma 4.4(b): Constructive [\mu\mathsf{IPV}]-Injectivity of [\mathsf{enc}_\sigma] across ALL closed sorts [\sigma]! *)
Theorem lemma_4_4_enc_injective_prv : forall sigma,
  is_closed sigma = true ->
  muIPV_prv [sigma; sigma]
    (FmImp (FmEq TyW2 (enc_ap sigma (TmVar 0)) (enc_ap sigma (TmVar 1)))
           (FmEq sigma (TmVar 0) (TmVar 1))).
Proof.
  intros sigma Hs; apply ipv_to_prv.
  set (G := [sigma; sigma]).
  assert (Hx : has_type G (TmVar 0) sigma) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (Hy : has_type G (TmVar 1) sigma) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (Hex : has_type G (enc_ap sigma (TmVar 0)) TyW2) by (apply has_type_enc_ap; auto).
  assert (Hey : has_type G (enc_ap sigma (TmVar 1)) TyW2) by (apply has_type_enc_ap; auto).
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; solve_ctx).
  apply ND_ImpI; [apply WF_Eq; auto |].
  set (D := [FmEq TyW2 (enc_ap sigma (TmVar 0)) (enc_ap sigma (TmVar 1))]).
  assert (HD : Forall (wf_fm G) D) by (constructor; [apply WF_Eq; auto | constructor]).
  pose proof (ipv_app_cong_nd G D TyTwo _ _ (TmNil TyTwo) (TmNil TyTwo) eq_refl
                (ND_Hyp _ _ G D _ ltac:(solve_ctx) HD (or_introl eq_refl))
                (ND_EqI _ _ _ _ _ _ HD Hnil)) as Happ.
  pose proof (enc_prefix_readability_nd sigma G D (TmVar 0) (TmVar 1) (TmNil TyTwo) (TmNil TyTwo)
                Hs HD Hx Hy Hnil Hnil Happ) as Hres.
  exact (ND_AndE1 _ _ _ _ _ _ Hres).
Qed.


