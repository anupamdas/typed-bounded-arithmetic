From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

(* ========================================================================= *)
(* 1. Object-level Macros (Stages 1, 2, 3)                                   *)
(* ========================================================================= *)

Definition neg_bits_step : tm :=
  TmCase (TmVar 0)
    (TmNil TyTwo)
    (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))).

Definition neg_bits_aux (w b : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w neg_bits_step b.

Definition neg_bits (w : tm) : tm :=
  neg_bits_aux w w.

Definition dup_bits_step : tm :=
  TmCase (TmVar 0)
    (TmNil TyTwo)
    (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))).

Definition dup_bound (w : tm) : tm := TmPair w w.

Definition dup_bits_aux (w b : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w dup_bits_step b.

Definition dup_bits (w : tm) : tm :=
  dup_bits_aux w (dup_bound w).

Definition false_run_step : tm :=
  TmCase (TmVar 0)
    (TmNil TyTwo)
    (TmCons TyTwo TmFF (TmVar 0)).

Definition fr_bound (n : tm) : tm := TmPair n (TmPair n n).

Definition false_run_aux (n b : tm) : tm :=
  TmIter FN1 TyW2 n false_run_step b.

Definition false_run (n : tm) : tm :=
  false_run_aux n (fr_bound n).

(* ========================================================================= *)
(* 2. Typing & Well-formedness Helpers                                       *)
(* ========================================================================= *)

Lemma wf_ctx_cons : forall rho G, is_closed rho = true -> wf_ctx G = true -> wf_ctx (rho :: G) = true.
Proof. intros rho G H1 H2. unfold wf_ctx in *. simpl. rewrite H1, H2. reflexivity. Qed.

Lemma ht_ff : forall G, wf_ctx G = true -> has_type G TmFF TyTwo.
Proof. intros G Hwf. unfold TmFF, TyTwo. apply T_Inl; [reflexivity | apply T_Unit; exact Hwf]. Qed.

Lemma ht_tt : forall G, wf_ctx G = true -> has_type G TmTT TyTwo.
Proof. intros G Hwf. unfold TmTT, TyTwo. apply T_Inr; [reflexivity | apply T_Unit; exact Hwf]. Qed.

Lemma ht_zero : forall G, wf_ctx G = true -> has_type G TmZeroN1 TyN1.
Proof.
  intros G Hwf. unfold TmZeroN1, TyN1. apply T_In; [reflexivity |].
  unfold unfold_mu. simpl. apply T_Inl; [reflexivity | apply T_Unit; exact Hwf].
Qed.

Lemma ht_succ : forall G n, has_type G n TyN1 -> has_type G (TmSucc n) TyN1.
Proof.
  intros G n Hn. unfold TmSucc, TyN1 in *. apply T_In; [reflexivity |].
  unfold unfold_mu. simpl. apply T_Inr; [reflexivity | exact Hn].
Qed.

Lemma ht_nil_w2 : forall G, wf_ctx G = true -> has_type G (TmNil TyTwo) TyW2.
Proof.
  intros G Hwf. unfold TmNil, TyW2, TyList. apply T_In; [reflexivity |].
  unfold unfold_mu. simpl. apply T_Inl; [reflexivity | apply T_Unit; exact Hwf].
Qed.

Lemma ht_cons_w2 : forall G h t, has_type G h TyTwo -> has_type G t TyW2 -> has_type G (TmCons TyTwo h t) TyW2.
Proof.
  intros G h t Hh Ht. unfold TmCons, TyW2, TyList in *. apply T_In; [reflexivity |].
  unfold unfold_mu. simpl. apply T_Inr; [reflexivity | apply T_Pair; assumption].
Qed.

Lemma ht_neg_bit : forall G h, wf_ctx G = true -> has_type G h TyTwo -> has_type G (TmCase h TmTT TmFF) TyTwo.
Proof.
  intros G h Hwf Hh.
  eapply T_Case; [exact Hh | apply ht_tt; apply wf_ctx_cons; [reflexivity | exact Hwf] | apply ht_ff; apply wf_ctx_cons; [reflexivity | exact Hwf]].
Qed.

Lemma ht_neg_bits_step : forall G,
  wf_ctx G = true -> has_type (ty_subst0 TyW2 (FList TyTwo) :: G) neg_bits_step TyW2.
Proof.
  intros G Hwf.
  assert (Hwf1 : wf_ctx (ty_subst0 TyW2 (FList TyTwo) :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hwf]).
  unfold neg_bits_step. eapply T_Case.
  - apply T_Var; [exact Hwf1 | reflexivity].
  - apply ht_nil_w2. apply wf_ctx_cons; [reflexivity | exact Hwf1].
  - assert (Hwf2 : wf_ctx (TyProd (ty_shift TyTwo) TyW2 :: ty_subst0 TyW2 (FList TyTwo) :: G) = true)
      by (apply wf_ctx_cons; [reflexivity | exact Hwf1]).
    apply ht_cons_w2.
    + apply ht_neg_bit; [exact Hwf2 |].
      eapply T_Fst. apply T_Var; [exact Hwf2 | reflexivity].
    + eapply T_Snd. apply T_Var; [exact Hwf2 | reflexivity].
Qed.

Lemma ht_dup_bits_step : forall G,
  wf_ctx G = true -> has_type (ty_subst0 TyW2 (FList TyTwo) :: G) dup_bits_step TyW2.
Proof.
  intros G Hwf.
  assert (Hwf1 : wf_ctx (ty_subst0 TyW2 (FList TyTwo) :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hwf]).
  unfold dup_bits_step. eapply T_Case.
  - apply T_Var; [exact Hwf1 | reflexivity].
  - apply ht_nil_w2. apply wf_ctx_cons; [reflexivity | exact Hwf1].
  - assert (Hwf2 : wf_ctx (TyProd (ty_shift TyTwo) TyW2 :: ty_subst0 TyW2 (FList TyTwo) :: G) = true)
      by (apply wf_ctx_cons; [reflexivity | exact Hwf1]).
    apply ht_cons_w2.
    + eapply T_Fst. apply T_Var; [exact Hwf2 | reflexivity].
    + apply ht_cons_w2.
      * eapply T_Fst. apply T_Var; [exact Hwf2 | reflexivity].
      * eapply T_Snd. apply T_Var; [exact Hwf2 | reflexivity].
Qed.

Lemma ht_false_run_step : forall G,
  wf_ctx G = true -> has_type (ty_subst0 TyW2 FN1 :: G) false_run_step TyW2.
Proof.
  intros G Hwf.
  assert (Hwf1 : wf_ctx (ty_subst0 TyW2 FN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hwf]).
  unfold false_run_step. eapply T_Case.
  - apply T_Var; [exact Hwf1 | reflexivity].
  - apply ht_nil_w2. apply wf_ctx_cons; [reflexivity | exact Hwf1].
  - assert (Hwf2 : wf_ctx (TyW2 :: ty_subst0 TyW2 FN1 :: G) = true)
      by (apply wf_ctx_cons; [reflexivity | exact Hwf1]).
    apply ht_cons_w2.
    + apply ht_ff; exact Hwf2.
    + apply T_Var; [exact Hwf2 | reflexivity].
Qed.

Lemma ht_neg_bits_aux : forall G tau w b,
  wf_ctx G = true -> has_type G w TyW2 -> has_type G b tau -> has_type G (neg_bits_aux w b) TyW2.
Proof.
  intros G tau w b Hwf Hw Hb. unfold neg_bits_aux.
  eapply T_Iter; [reflexivity | exact Hw | apply ht_neg_bits_step; exact Hwf | exact Hb].
Qed.

Lemma ht_neg_bits : forall G w,
  wf_ctx G = true -> has_type G w TyW2 -> has_type G (neg_bits w) TyW2.
Proof. intros G w Hwf Hw. unfold neg_bits. eapply ht_neg_bits_aux; eassumption. Qed.

Lemma ht_dup_bits_aux : forall G tau w b,
  wf_ctx G = true -> has_type G w TyW2 -> has_type G b tau -> has_type G (dup_bits_aux w b) TyW2.
Proof.
  intros G tau w b Hwf Hw Hb. unfold dup_bits_aux.
  eapply T_Iter; [reflexivity | exact Hw | apply ht_dup_bits_step; exact Hwf | exact Hb].
Qed.

Lemma ht_dup_bits : forall G w,
  wf_ctx G = true -> has_type G w TyW2 -> has_type G (dup_bits w) TyW2.
Proof.
  intros G w Hwf Hw. unfold dup_bits, dup_bound. eapply ht_dup_bits_aux; [exact Hwf | exact Hw | apply T_Pair; exact Hw].
Qed.

Lemma ht_false_run_aux : forall G tau n b,
  wf_ctx G = true -> has_type G n TyN1 -> has_type G b tau -> has_type G (false_run_aux n b) TyW2.
Proof.
  intros G tau n b Hwf Hn Hb. unfold false_run_aux.
  eapply T_Iter; [reflexivity | exact Hn | apply ht_false_run_step; exact Hwf | exact Hb].
Qed.

Lemma ht_false_run : forall G n,
  wf_ctx G = true -> has_type G n TyN1 -> has_type G (false_run n) TyW2.
Proof.
  intros G n Hwf Hn. unfold false_run, fr_bound.
  eapply ht_false_run_aux; [exact Hwf | exact Hn | repeat (apply T_Pair; try exact Hn)].
Qed.

Lemma ht_dup_bound : forall G w,
  has_type G w TyW2 -> has_type G (dup_bound w) (TyProd TyW2 TyW2).
Proof. intros G w Hw. unfold dup_bound. apply T_Pair; exact Hw. Qed.

Lemma ht_fr_bound : forall G n,
  has_type G n TyN1 -> has_type G (fr_bound n) (TyProd TyN1 (TyProd TyN1 TyN1)).
Proof. intros G n Hn. unfold fr_bound. repeat (apply T_Pair; try exact Hn). Qed.

Ltac prove_ht :=
  repeat (
    first
    [ assumption
    | reflexivity
    | apply wf_ctx_cons
    | apply ht_ff
    | apply ht_tt
    | apply ht_zero
    | apply ht_succ
    | apply ht_nil_w2
    | apply ht_cons_w2
    | apply ht_neg_bit
    | apply ht_neg_bits
    | eapply ht_neg_bits_aux
    | apply ht_dup_bits
    | eapply ht_dup_bits_aux
    | apply ht_dup_bound
    | apply ht_false_run
    | eapply ht_false_run_aux
    | apply ht_fr_bound
    | apply T_Unit
    | apply T_Add
    | eapply T_Norm
    | apply T_Pair
    | eapply T_Fst
    | eapply T_Snd
    | eapply T_Var; [ repeat (apply wf_ctx_cons; [reflexivity |]); first [ reflexivity | assumption ] | simpl; reflexivity ]
    ]
  ).

Ltac prove_wf :=
  repeat (
    try unfold FmPrec in *;
    try unfold FmIff in *;
    try unfold FmNot in *;
    try unfold FmBExistsSub in *;
    try (unfold FmGuardEq in *; simpl);
    first
    [ assumption
    | reflexivity
    | apply WF_Bot
    | apply WF_Top
    | apply WF_Eq
    | apply WF_Sub
    | apply WF_And
    | apply WF_Or
    | apply WF_Imp
    | apply WF_Forall; [ reflexivity | ]
    | apply WF_Exists; [ reflexivity | ]
    | apply Forall_nil
    | apply Forall_cons
    ]; try prove_ht
  ).

Ltac solve_in :=
  solve [ simpl; repeat first [ left; reflexivity | right ] ].

(* ========================================================================= *)
(* 3. Basic ND, Axiom Wrappers & Instantiation Combinators                   *)
(* ========================================================================= *)

Lemma nd_ax : forall G Delta phi,
  Forall (wf_fm G) Delta -> muPV_axiom Intuitionistic G phi -> muIPV_nd G Delta phi.
Proof. intros. apply ND_Ax; assumption. Qed.

Lemma nd_hyp : forall G Delta phi,
  wf_ctx G = true -> Forall (wf_fm G) Delta -> In phi Delta -> muIPV_nd G Delta phi.
Proof. intros. apply ND_Hyp; assumption. Qed.

Lemma nd_sym : forall G Delta sigma s t,
  has_type G s sigma -> has_type G t sigma ->
  muIPV_nd G Delta (FmEq sigma s t) -> muIPV_nd G Delta (FmEq sigma t s).
Proof. intros. eapply (nd_eq_sym Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)); eassumption. Qed.

Lemma nd_trans : forall G Delta sigma t1 t2 t3,
  muIPV_nd G Delta (FmEq sigma t1 t2) ->
  muIPV_nd G Delta (FmEq sigma t2 t3) ->
  muIPV_nd G Delta (FmEq sigma t1 t3).
Proof. exact ipv_eq_trans. Qed.

Lemma nd_cut_ipv : forall G Delta phi psi,
  muIPV_nd G Delta phi -> muIPV_nd G (phi :: Delta) psi -> muIPV_nd G Delta psi.
Proof. intros. eapply (nd_cut Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)); eassumption. Qed.

Lemma nd_weak1 : forall G Delta chi phi,
  wf_fm G chi -> muIPV_nd G Delta phi -> muIPV_nd G (chi :: Delta) phi.
Proof. intros. eapply (nd_weaken1 Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)); eassumption. Qed.

Lemma nd_nil : forall G Delta phi,
  Forall (wf_fm G) Delta -> muIPV_nd G [] phi -> muIPV_nd G Delta phi.
Proof. intros. eapply (nd_from_nil Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)); eassumption. Qed.

Lemma fm_subst_Imp : forall s a b, fm_subst s (FmImp a b) = FmImp (fm_subst s a) (fm_subst s b).
Proof. reflexivity. Qed.
Lemma fm_subst_And : forall s a b, fm_subst s (FmAnd a b) = FmAnd (fm_subst s a) (fm_subst s b).
Proof. reflexivity. Qed.
Lemma fm_subst_Eq : forall s sig a b, fm_subst s (FmEq sig a b) = FmEq sig (tm_subst s a) (tm_subst s b).
Proof. reflexivity. Qed.
Lemma fm_subst_Sub : forall s sig tau a b, fm_subst s (FmSub sig tau a b) = FmSub sig tau (tm_subst s a) (tm_subst s b).
Proof. reflexivity. Qed.
Lemma fm_subst_Prec : forall s a b, fm_subst s (FmPrec a b) = FmPrec (tm_subst s a) (tm_subst s b).
Proof. reflexivity. Qed.
Lemma tm_subst_Var : forall s n, tm_subst s (TmVar n) = s n.
Proof. reflexivity. Qed.
Lemma tm_subst_Norm : forall s a, tm_subst s (TmNorm a) = TmNorm (tm_subst s a).
Proof. reflexivity. Qed.
Lemma tm_subst_Add : forall s a b, tm_subst s (TmAdd a b) = TmAdd (tm_subst s a) (tm_subst s b).
Proof. reflexivity. Qed.
Lemma tm_subst_Pair : forall s a b, tm_subst s (TmPair a b) = TmPair (tm_subst s a) (tm_subst s b).
Proof. reflexivity. Qed.
Lemma tm_subst_Succ : forall s a, tm_subst s (TmSucc a) = TmSucc (tm_subst s a).
Proof. reflexivity. Qed.
Lemma tm_subst_Cons : forall s tau a b, tm_subst s (TmCons tau a b) = TmCons tau (tm_subst s a) (tm_subst s b).
Proof. reflexivity. Qed.
Lemma tm_subst_Nil : forall s tau, tm_subst s (TmNil tau) = TmNil tau.
Proof. reflexivity. Qed.
Lemma tm_subst_Zero : forall s, tm_subst s TmZeroN1 = TmZeroN1.
Proof. reflexivity. Qed.
Lemma tm_subst_FF : forall s, tm_subst s TmFF = TmFF.
Proof. reflexivity. Qed.
Lemma tm_subst_TT : forall s, tm_subst s TmTT = TmTT.
Proof. reflexivity. Qed.
Lemma tm_subst_neg_bits_aux : forall s w b, tm_subst s (neg_bits_aux w b) = neg_bits_aux (tm_subst s w) (tm_subst s b).
Proof. reflexivity. Qed.
Lemma tm_subst_neg_bits : forall s w, tm_subst s (neg_bits w) = neg_bits (tm_subst s w).
Proof. reflexivity. Qed.
Lemma tm_subst_dup_bits_aux : forall s w b, tm_subst s (dup_bits_aux w b) = dup_bits_aux (tm_subst s w) (tm_subst s b).
Proof. reflexivity. Qed.
Lemma tm_subst_dup_bound : forall s w, tm_subst s (dup_bound w) = dup_bound (tm_subst s w).
Proof. reflexivity. Qed.
Lemma tm_subst_dup_bits : forall s w, tm_subst s (dup_bits w) = dup_bits (tm_subst s w).
Proof. reflexivity. Qed.
Lemma tm_subst_false_run_aux : forall s n b, tm_subst s (false_run_aux n b) = false_run_aux (tm_subst s n) (tm_subst s b).
Proof. reflexivity. Qed.
Lemma tm_subst_fr_bound : forall s n, tm_subst s (fr_bound n) = fr_bound (tm_subst s n).
Proof. reflexivity. Qed.
Lemma tm_subst_false_run : forall s n, tm_subst s (false_run n) = false_run (tm_subst s n).
Proof. reflexivity. Qed.

Lemma fm_ren_Imp : forall r a b, fm_ren r (FmImp a b) = FmImp (fm_ren r a) (fm_ren r b).
Proof. reflexivity. Qed.
Lemma fm_ren_And : forall r a b, fm_ren r (FmAnd a b) = FmAnd (fm_ren r a) (fm_ren r b).
Proof. reflexivity. Qed.
Lemma fm_ren_Eq : forall r sig a b, fm_ren r (FmEq sig a b) = FmEq sig (tm_ren r a) (tm_ren r b).
Proof. reflexivity. Qed.
Lemma fm_ren_Sub : forall r sig tau a b, fm_ren r (FmSub sig tau a b) = FmSub sig tau (tm_ren r a) (tm_ren r b).
Proof. reflexivity. Qed.
Lemma fm_ren_Prec : forall r a b, fm_ren r (FmPrec a b) = FmPrec (tm_ren r a) (tm_ren r b).
Proof. reflexivity. Qed.
Lemma tm_ren_Var : forall r n, tm_ren r (TmVar n) = TmVar (r n).
Proof. reflexivity. Qed.
Lemma tm_ren_Norm : forall r a, tm_ren r (TmNorm a) = TmNorm (tm_ren r a).
Proof. reflexivity. Qed.
Lemma tm_ren_Add : forall r a b, tm_ren r (TmAdd a b) = TmAdd (tm_ren r a) (tm_ren r b).
Proof. reflexivity. Qed.
Lemma tm_ren_Pair : forall r a b, tm_ren r (TmPair a b) = TmPair (tm_ren r a) (tm_ren r b).
Proof. reflexivity. Qed.
Lemma tm_ren_Succ : forall r a, tm_ren r (TmSucc a) = TmSucc (tm_ren r a).
Proof. reflexivity. Qed.
Lemma tm_ren_Cons : forall r tau a b, tm_ren r (TmCons tau a b) = TmCons tau (tm_ren r a) (tm_ren r b).
Proof. reflexivity. Qed.
Lemma tm_ren_Nil : forall r tau, tm_ren r (TmNil tau) = TmNil tau.
Proof. reflexivity. Qed.
Lemma tm_ren_Zero : forall r, tm_ren r TmZeroN1 = TmZeroN1.
Proof. reflexivity. Qed.
Lemma tm_ren_FF : forall r, tm_ren r TmFF = TmFF.
Proof. reflexivity. Qed.
Lemma tm_ren_TT : forall r, tm_ren r TmTT = TmTT.
Proof. reflexivity. Qed.
Lemma tm_ren_neg_bits_aux : forall r w b, tm_ren r (neg_bits_aux w b) = neg_bits_aux (tm_ren r w) (tm_ren r b).
Proof. reflexivity. Qed.
Lemma tm_ren_neg_bits : forall r w, tm_ren r (neg_bits w) = neg_bits (tm_ren r w).
Proof. reflexivity. Qed.
Lemma tm_ren_dup_bits_aux : forall r w b, tm_ren r (dup_bits_aux w b) = dup_bits_aux (tm_ren r w) (tm_ren r b).
Proof. reflexivity. Qed.
Lemma tm_ren_dup_bound : forall r w, tm_ren r (dup_bound w) = dup_bound (tm_ren r w).
Proof. reflexivity. Qed.
Lemma tm_ren_dup_bits : forall r w, tm_ren r (dup_bits w) = dup_bits (tm_ren r w).
Proof. reflexivity. Qed.
Lemma tm_ren_false_run_aux : forall r n b, tm_ren r (false_run_aux n b) = false_run_aux (tm_ren r n) (tm_ren r b).
Proof. reflexivity. Qed.
Lemma tm_ren_fr_bound : forall r n, tm_ren r (fr_bound n) = fr_bound (tm_ren r n).
Proof. reflexivity. Qed.
Lemma tm_ren_false_run : forall r n, tm_ren r (false_run n) = false_run (tm_ren r n).
Proof. reflexivity. Qed.

Ltac simpl_subst :=
  unfold fm_subst0, tm_subst0 in *;
  repeat (
    first
    [ rewrite fm_subst_Imp
    | rewrite fm_subst_And
    | rewrite fm_subst_Eq
    | rewrite fm_subst_Sub
    | rewrite fm_subst_Prec
    | rewrite tm_subst_Var
    | rewrite tm_subst_Norm
    | rewrite tm_subst_Add
    | rewrite tm_subst_Pair
    | rewrite tm_subst_Succ
    | rewrite tm_subst_Cons
    | rewrite tm_subst_Nil
    | rewrite tm_subst_Zero
    | rewrite tm_subst_FF
    | rewrite tm_subst_TT
    | rewrite tm_subst_neg_bits_aux
    | rewrite tm_subst_neg_bits
    | rewrite tm_subst_dup_bits_aux
    | rewrite tm_subst_dup_bound
    | rewrite tm_subst_dup_bits
    | rewrite tm_subst_false_run_aux
    | rewrite tm_subst_fr_bound
    | rewrite tm_subst_false_run
    | rewrite fm_ren_Imp
    | rewrite fm_ren_And
    | rewrite fm_ren_Eq
    | rewrite fm_ren_Sub
    | rewrite fm_ren_Prec
    | rewrite tm_ren_Var
    | rewrite tm_ren_Norm
    | rewrite tm_ren_Add
    | rewrite tm_ren_Pair
    | rewrite tm_ren_Succ
    | rewrite tm_ren_Cons
    | rewrite tm_ren_Nil
    | rewrite tm_ren_Zero
    | rewrite tm_ren_FF
    | rewrite tm_ren_TT
    | rewrite tm_ren_neg_bits_aux
    | rewrite tm_ren_neg_bits
    | rewrite tm_ren_dup_bits_aux
    | rewrite tm_ren_dup_bound
    | rewrite tm_ren_dup_bits
    | rewrite tm_ren_false_run_aux
    | rewrite tm_ren_fr_bound
    | rewrite tm_ren_false_run
    ]
  );
  cbn [scons up_ren]; cbv beta.

Lemma ax_d5_var : forall G alphas betas bs i alpha_i beta_i s_i v,
  wf_ctx G = true ->
  forallb is_closed alphas = true ->
  forallb is_closed betas = true ->
  length alphas = length betas ->
  has_type_branches G alphas betas bs ->
  nth_error alphas i = Some alpha_i ->
  nth_error betas i = Some beta_i ->
  nth_error bs i = Some s_i ->
  has_type G v alpha_i ->
  muPV_axiom Intuitionistic G (FmEq beta_i (TmMap (TyVar i) v bs) (tm_subst0 v s_i)).
Proof.
  intros G alphas betas bs i alpha_i beta_i s_i v Hwf Hal Hbe Hlen Htb Hna Hnb Hns Hv.
  apply (Ax_D5_Var Intuitionistic G alphas betas bs i alpha_i beta_i s_i v); assumption.
Qed.

Lemma ax_d5_one : forall G alphas betas bs,
  wf_ctx G = true ->
  forallb is_closed alphas = true ->
  forallb is_closed betas = true ->
  length alphas = length betas ->
  has_type_branches G alphas betas bs ->
  muPV_axiom Intuitionistic G (FmEq TyOne (TmMap TyOne TmUnit bs) TmUnit).
Proof.
  intros G alphas betas bs Hwf Hal Hbe Hlen Htb.
  econstructor; [exact Hwf | exact Hal | exact Hbe | exact Hlen | exact Htb].
Qed.

Lemma ax_d5_prod : forall G G1 G2 alphas betas bs v1 v2,
  wf_ctx G = true ->
  wf_ty (length alphas) G1 = true ->
  wf_ty (length alphas) G2 = true ->
  forallb is_closed alphas = true ->
  forallb is_closed betas = true ->
  length alphas = length betas ->
  has_type_branches G alphas betas bs ->
  has_type G v1 (ty_inst alphas G1) ->
  has_type G v2 (ty_inst alphas G2) ->
  muPV_axiom Intuitionistic G
    (FmEq (TyProd (ty_inst betas G1) (ty_inst betas G2))
      (TmMap (TyProd G1 G2) (TmPair v1 v2) bs)
      (TmPair (TmMap G1 v1 bs) (TmMap G2 v2 bs))).
Proof.
  intros G G1 G2 alphas betas bs v1 v2 Hwf Hw1 Hw2 Hal Hbe Hlen Htb Hv1 Hv2.
  econstructor; [exact Hwf | exact Hw1 | exact Hw2 | exact Hal | exact Hbe | exact Hlen | exact Htb | exact Hv1 | exact Hv2].
Qed.

Lemma ax_d5_sum_inl : forall G G1 G2 alphas betas bs v1,
  wf_ctx G = true ->
  wf_ty (length alphas) G1 = true ->
  wf_ty (length alphas) G2 = true ->
  forallb is_closed alphas = true ->
  forallb is_closed betas = true ->
  length alphas = length betas ->
  has_type_branches G alphas betas bs ->
  has_type G v1 (ty_inst alphas G1) ->
  muPV_axiom Intuitionistic G
    (FmEq (TySum (ty_inst betas G1) (ty_inst betas G2))
      (TmMap (TySum G1 G2) (TmInl (ty_inst alphas G1) (ty_inst alphas G2) v1) bs)
      (TmInl (ty_inst betas G1) (ty_inst betas G2) (TmMap G1 v1 bs))).
Proof.
  intros G G1 G2 alphas betas bs v1 Hwf Hw1 Hw2 Hal Hbe Hlen Htb Hv1.
  econstructor; [exact Hwf | exact Hw1 | exact Hw2 | exact Hal | exact Hbe | exact Hlen | exact Htb | exact Hv1].
Qed.

Lemma ax_d5_sum_inr : forall G G1 G2 alphas betas bs v2,
  wf_ctx G = true ->
  wf_ty (length alphas) G1 = true ->
  wf_ty (length alphas) G2 = true ->
  forallb is_closed alphas = true ->
  forallb is_closed betas = true ->
  length alphas = length betas ->
  has_type_branches G alphas betas bs ->
  has_type G v2 (ty_inst alphas G2) ->
  muPV_axiom Intuitionistic G
    (FmEq (TySum (ty_inst betas G1) (ty_inst betas G2))
      (TmMap (TySum G1 G2) (TmInr (ty_inst alphas G1) (ty_inst alphas G2) v2) bs)
      (TmInr (ty_inst betas G1) (ty_inst betas G2) (TmMap G2 v2 bs))).
Proof.
  intros G G1 G2 alphas betas bs v2 Hwf Hw1 Hw2 Hal Hbe Hlen Htb Hv2.
  econstructor; [exact Hwf | exact Hw1 | exact Hw2 | exact Hal | exact Hbe | exact Hlen | exact Htb | exact Hv2].
Qed.

Lemma ax_i1 : forall G F sigma tau v t b,
  is_closed (TyMu F) = true ->
  is_closed sigma = true ->
  has_type G v (unfold_mu F) ->
  has_type (ty_subst0 sigma F :: G) t sigma ->
  has_type G b tau ->
  muPV_axiom Intuitionistic G
    (FmImp
      (FmSub TyN1 TyN1 (TmNorm (iter_step_cand F sigma v t b)) (TmNorm b))
      (FmEq sigma (TmIter F sigma (TmIn F v) t b) (iter_step_cand F sigma v t b))).
Proof.
  intros G F sigma tau v t b Hc1 Hc2 Hv Ht Hb.
  econstructor; [exact Hc1 | exact Hc2 | exact Hv | exact Ht | exact Hb].
Qed.

Lemma ax_norm_unit : forall G, wf_ctx G = true ->
  muPV_axiom Intuitionistic G (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1)).
Proof. intros G Hwf. econstructor; exact Hwf. Qed.

Lemma ax_norm_pair : forall G sigma tau x y,
  has_type G x sigma -> has_type G y tau ->
  muPV_axiom Intuitionistic G (FmEq TyN1 (TmNorm (TmPair x y)) (TmSucc (TmAdd (TmNorm x) (TmNorm y)))).
Proof. intros G sigma tau x y Hx Hy. econstructor; [exact Hx | exact Hy]. Qed.

Lemma ax_norm_inl : forall G s1 s2 x,
  is_closed s2 = true -> has_type G x s1 ->
  muPV_axiom Intuitionistic G (FmEq TyN1 (TmNorm (TmInl s1 s2 x)) (TmSucc (TmNorm x))).
Proof. intros G s1 s2 x Hc Hx. econstructor; [exact Hc | exact Hx]. Qed.

Lemma ax_norm_inr : forall G s1 s2 x,
  is_closed s1 = true -> has_type G x s2 ->
  muPV_axiom Intuitionistic G (FmEq TyN1 (TmNorm (TmInr s1 s2 x)) (TmSucc (TmNorm x))).
Proof. intros G s1 s2 x Hc Hx. econstructor; [exact Hc | exact Hx]. Qed.

Lemma ax_sub_trans : forall G sigma rho tau x y z,
  has_type G x sigma -> has_type G y rho -> has_type G z tau ->
  muPV_axiom Intuitionistic G
    (FmImp (FmAnd (FmSub sigma rho x y) (FmSub rho tau y z)) (FmSub sigma tau x z)).
Proof. intros G sigma rho tau x y z Hx Hy Hz. econstructor; [exact Hx | exact Hy | exact Hz]. Qed.

Lemma ax_add_zero_l : forall G n,
  has_type G n TyN1 -> muPV_axiom Intuitionistic G (FmEq TyN1 (TmAdd TmZeroN1 n) n).
Proof. intros G n Hn. econstructor; exact Hn. Qed.

Lemma ax_add_succ_l : forall G m n,
  has_type G m TyN1 -> has_type G n TyN1 ->
  muPV_axiom Intuitionistic G (FmEq TyN1 (TmAdd (TmSucc m) n) (TmSucc (TmAdd m n))).
Proof. intros G m n Hm Hn. econstructor; [exact Hm | exact Hn]. Qed.

Lemma prv_inst1 : forall G Delta a0 s0 phi,
  wf_ctx G = true -> Forall (wf_fm G) Delta -> has_type G s0 a0 ->
  muIPV_prv [a0] phi -> muIPV_nd G Delta (fm_subst (scons s0 TmVar) phi).
Proof.
  intros G Delta a0 s0 phi Hwf HD H0 Hp.
  apply prv_to_ipv; [exact HD |].
  eapply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic) [a0] G);
    [exact Hp | exact Hwf |].
  intros [|x] a Hnth; [simpl in Hnth; inversion Hnth; subst; cbn [scons]; exact H0 | destruct x; simpl in Hnth; discriminate].
Qed.

Lemma prv_inst2 : forall G Delta a0 a1 s0 s1 phi,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G s0 a0 -> has_type G s1 a1 ->
  muIPV_prv [a0; a1] phi ->
  muIPV_nd G Delta (fm_subst (scons s0 (scons s1 TmVar)) phi).
Proof.
  intros G Delta a0 a1 s0 s1 phi Hwf HD H0 H1 Hp.
  apply prv_to_ipv; [exact HD |].
  eapply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic) [a0; a1] G);
    [exact Hp | exact Hwf |].
  intros [|[|x]] a Hnth; [simpl in Hnth; inversion Hnth; subst; cbn [scons]; exact H0 | simpl in Hnth; inversion Hnth; subst; cbn [scons]; exact H1 | destruct x; simpl in Hnth; discriminate].
Qed.

Lemma prv_inst3 : forall G Delta a0 a1 a2 s0 s1 s2 phi,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G s0 a0 -> has_type G s1 a1 -> has_type G s2 a2 ->
  muIPV_prv [a0; a1; a2] phi ->
  muIPV_nd G Delta (fm_subst (scons s0 (scons s1 (scons s2 TmVar))) phi).
Proof.
  intros G Delta a0 a1 a2 s0 s1 s2 phi Hwf HD H0 H1 H2 Hp.
  apply prv_to_ipv; [exact HD |].
  eapply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic) [a0; a1; a2] G);
    [exact Hp | exact Hwf |].
  intros [|[|[|x]]] a Hnth; [simpl in Hnth; inversion Hnth; subst; cbn [scons]; exact H0 | simpl in Hnth; inversion Hnth; subst; cbn [scons]; exact H1 | simpl in Hnth; inversion Hnth; subst; cbn [scons]; exact H2 | destruct x; simpl in Hnth; discriminate].
Qed.

Lemma prv_inst4 : forall G Delta a0 a1 a2 a3 s0 s1 s2 s3 phi,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G s0 a0 -> has_type G s1 a1 -> has_type G s2 a2 -> has_type G s3 a3 ->
  muIPV_prv [a0; a1; a2; a3] phi ->
  muIPV_nd G Delta (fm_subst (scons s0 (scons s1 (scons s2 (scons s3 TmVar)))) phi).
Proof.
  intros G Delta a0 a1 a2 a3 s0 s1 s2 s3 phi Hwf HD H0 H1 H2 H3 Hp.
  apply prv_to_ipv; [exact HD |].
  eapply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic) [a0; a1; a2; a3] G);
    [exact Hp | exact Hwf |].
  intros [|[|[|[|x]]]] a Hnth; [simpl in Hnth; inversion Hnth; subst; cbn [scons]; exact H0 | simpl in Hnth; inversion Hnth; subst; cbn [scons]; exact H1 | simpl in Hnth; inversion Hnth; subst; cbn [scons]; exact H2 | simpl in Hnth; inversion Hnth; subst; cbn [scons]; exact H3 | destruct x; simpl in Hnth; discriminate].
Qed.

(* ========================================================================= *)
(* 4. Congruence, Subterm Rewriting & Arithmetic Combinators                 *)
(* ========================================================================= *)

Lemma cong_succ_prv :
  muIPV_prv [TyN1; TyN1] (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1)) (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyN1) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0))).
  - prove_wf.
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyN1; TyN1] _ (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 0)))).
    apply ND_EqRefl; [prove_wf | prove_ht].
Qed.

Lemma nd_cong_succ : forall G Delta s1 s2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G s1 TyN1 -> has_type G s2 TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 s1 s2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc s1) (TmSucc s2)).
Proof.
  intros G Delta s1 s2 Hwf HD H1 H2 Heq.
  eapply ND_ImpE; [| exact Heq].
  exact (prv_inst2 G Delta TyN1 TyN1 s1 s2 _ Hwf HD H1 H2 cong_succ_prv).
Qed.

Lemma cong_add_prv :
  muIPV_prv [TyN1; TyN1; TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1))
      (FmImp (FmEq TyN1 (TmVar 2) (TmVar 3))
        (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 2)) (TmAdd (TmVar 1) (TmVar 3))))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |]; apply ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyN1) (s := TmVar 2) (t := TmVar 3)
    (phi := FmEq TyN1 (TmAdd (TmVar 1) (TmVar 3)) (TmAdd (TmVar 2) (TmVar 0))).
  - prove_wf.
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyN1; TyN1; TyN1; TyN1] _
      (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 2)) (TmAdd (TmVar 1) (TmVar 2)))).
    eapply ND_EqRepl with (sigma := TyN1) (s := TmVar 0) (t := TmVar 1)
      (phi := FmEq TyN1 (TmAdd (TmVar 1) (TmVar 3)) (TmAdd (TmVar 0) (TmVar 3))).
    + prove_wf.
    + apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
    + change (muIPV_nd [TyN1; TyN1; TyN1; TyN1] _
        (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 2)) (TmAdd (TmVar 0) (TmVar 2)))).
      apply ND_EqRefl; [prove_wf | prove_ht].
Qed.

Lemma nd_cong_add : forall G Delta a1 a2 b1 b2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G a1 TyN1 -> has_type G a2 TyN1 ->
  has_type G b1 TyN1 -> has_type G b2 TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 a1 a2) ->
  muIPV_nd G Delta (FmEq TyN1 b1 b2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd a1 b1) (TmAdd a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Hwf HD Ha1 Ha2 Hb1 Hb2 Ha Hb.
  eapply ND_ImpE; [eapply ND_ImpE; [| exact Ha] | exact Hb].
  exact (prv_inst4 G Delta TyN1 TyN1 TyN1 TyN1 a1 a2 b1 b2 _ Hwf HD Ha1 Ha2 Hb1 Hb2 cong_add_prv).
Qed.

Lemma cong_cons_prv :
  muIPV_prv [TyTwo; TyTwo; TyW2; TyW2]
    (FmImp (FmEq TyTwo (TmVar 0) (TmVar 1))
      (FmImp (FmEq TyW2 (TmVar 2) (TmVar 3))
        (FmEq TyW2 (TmCons TyTwo (TmVar 0) (TmVar 2)) (TmCons TyTwo (TmVar 1) (TmVar 3))))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |]; apply ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyW2) (s := TmVar 2) (t := TmVar 3)
    (phi := FmEq TyW2 (TmCons TyTwo (TmVar 1) (TmVar 3)) (TmCons TyTwo (TmVar 2) (TmVar 0))).
  - prove_wf.
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyTwo; TyTwo; TyW2; TyW2] _
      (FmEq TyW2 (TmCons TyTwo (TmVar 0) (TmVar 2)) (TmCons TyTwo (TmVar 1) (TmVar 2)))).
    eapply ND_EqRepl with (sigma := TyTwo) (s := TmVar 0) (t := TmVar 1)
      (phi := FmEq TyW2 (TmCons TyTwo (TmVar 1) (TmVar 3)) (TmCons TyTwo (TmVar 0) (TmVar 3))).
    + prove_wf.
    + apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
    + change (muIPV_nd [TyTwo; TyTwo; TyW2; TyW2] _
        (FmEq TyW2 (TmCons TyTwo (TmVar 0) (TmVar 2)) (TmCons TyTwo (TmVar 0) (TmVar 2)))).
      apply ND_EqRefl; [prove_wf | prove_ht].
Qed.

Lemma nd_cong_cons : forall G Delta h1 h2 t1 t2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G h1 TyTwo -> has_type G h2 TyTwo ->
  has_type G t1 TyW2 -> has_type G t2 TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo h1 h2) ->
  muIPV_nd G Delta (FmEq TyW2 t1 t2) ->
  muIPV_nd G Delta (FmEq TyW2 (TmCons TyTwo h1 t1) (TmCons TyTwo h2 t2)).
Proof.
  intros G Delta h1 h2 t1 t2 Hwf HD Hh1 Hh2 Ht1 Ht2 Hh Ht.
  eapply ND_ImpE; [eapply ND_ImpE; [| exact Hh] | exact Ht].
  exact (prv_inst4 G Delta TyTwo TyTwo TyW2 TyW2 h1 h2 t1 t2 _ Hwf HD Hh1 Hh2 Ht1 Ht2 cong_cons_prv).
Qed.

Lemma cong_pair_two_w2_prv :
  muIPV_prv [TyTwo; TyTwo; TyW2; TyW2]
    (FmImp (FmEq TyTwo (TmVar 0) (TmVar 1))
      (FmImp (FmEq TyW2 (TmVar 2) (TmVar 3))
        (FmEq (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 2)) (TmPair (TmVar 1) (TmVar 3))))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |]; apply ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyW2) (s := TmVar 2) (t := TmVar 3)
    (phi := FmEq (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 3)) (TmPair (TmVar 2) (TmVar 0))).
  - prove_wf.
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyTwo; TyTwo; TyW2; TyW2] _
      (FmEq (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 2)) (TmPair (TmVar 1) (TmVar 2)))).
    eapply ND_EqRepl with (sigma := TyTwo) (s := TmVar 0) (t := TmVar 1)
      (phi := FmEq (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 3)) (TmPair (TmVar 0) (TmVar 3))).
    + prove_wf.
    + apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
    + change (muIPV_nd [TyTwo; TyTwo; TyW2; TyW2] _
        (FmEq (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 2)) (TmPair (TmVar 0) (TmVar 2)))).
      apply ND_EqRefl; [prove_wf | prove_ht].
Qed.

Lemma nd_cong_pair_two_w2 : forall G Delta h1 h2 t1 t2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G h1 TyTwo -> has_type G h2 TyTwo ->
  has_type G t1 TyW2 -> has_type G t2 TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo h1 h2) ->
  muIPV_nd G Delta (FmEq TyW2 t1 t2) ->
  muIPV_nd G Delta (FmEq (TyProd TyTwo TyW2) (TmPair h1 t1) (TmPair h2 t2)).
Proof.
  intros G Delta h1 h2 t1 t2 Hwf HD Hh1 Hh2 Ht1 Ht2 Hh Ht.
  eapply ND_ImpE; [eapply ND_ImpE; [| exact Hh] | exact Ht].
  exact (prv_inst4 G Delta TyTwo TyTwo TyW2 TyW2 h1 h2 t1 t2 _ Hwf HD Hh1 Hh2 Ht1 Ht2 cong_pair_two_w2_prv).
Qed.

Lemma cong_inl_w2_prv :
  muIPV_prv [TyOne; TyOne]
    (FmImp (FmEq TyOne (TmVar 0) (TmVar 1))
      (FmEq (TySum TyOne (TyProd TyTwo TyW2))
        (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))
        (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 1)))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyOne) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq (TySum TyOne (TyProd TyTwo TyW2))
      (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 1))
      (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))).
  - prove_wf. apply T_Inl; [reflexivity | prove_ht]. apply T_Inl; [reflexivity | prove_ht].
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyOne; TyOne] _
      (FmEq (TySum TyOne (TyProd TyTwo TyW2))
        (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))
        (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)))).
    apply ND_EqRefl; [prove_wf | apply T_Inl; [reflexivity | prove_ht]].
Qed.

Lemma nd_cong_inl_w2 : forall G Delta x1 x2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G x1 TyOne -> has_type G x2 TyOne ->
  muIPV_nd G Delta (FmEq TyOne x1 x2) ->
  muIPV_nd G Delta (FmEq (TySum TyOne (TyProd TyTwo TyW2))
    (TmInl TyOne (TyProd TyTwo TyW2) x1)
    (TmInl TyOne (TyProd TyTwo TyW2) x2)).
Proof.
  intros G Delta x1 x2 Hwf HD H1 H2 Heq.
  eapply ND_ImpE; [| exact Heq].
  exact (prv_inst2 G Delta TyOne TyOne x1 x2 _ Hwf HD H1 H2 cong_inl_w2_prv).
Qed.

Lemma cong_inl_n1_w2_prv :
  muIPV_prv [TyOne; TyOne]
    (FmImp (FmEq TyOne (TmVar 0) (TmVar 1))
      (FmEq (TySum TyOne TyW2) (TmInl TyOne TyW2 (TmVar 0)) (TmInl TyOne TyW2 (TmVar 1)))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyOne) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq (TySum TyOne TyW2) (TmInl TyOne TyW2 (TmVar 1)) (TmInl TyOne TyW2 (TmVar 0))).
  - prove_wf. apply T_Inl; [reflexivity | prove_ht]. apply T_Inl; [reflexivity | prove_ht].
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyOne; TyOne] _
      (FmEq (TySum TyOne TyW2) (TmInl TyOne TyW2 (TmVar 0)) (TmInl TyOne TyW2 (TmVar 0)))).
    apply ND_EqRefl; [prove_wf | apply T_Inl; [reflexivity | prove_ht]].
Qed.

Lemma nd_cong_inl_n1_w2 : forall G Delta x1 x2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G x1 TyOne -> has_type G x2 TyOne ->
  muIPV_nd G Delta (FmEq TyOne x1 x2) ->
  muIPV_nd G Delta (FmEq (TySum TyOne TyW2) (TmInl TyOne TyW2 x1) (TmInl TyOne TyW2 x2)).
Proof.
  intros G Delta x1 x2 Hwf HD H1 H2 Heq.
  eapply ND_ImpE; [| exact Heq].
  exact (prv_inst2 G Delta TyOne TyOne x1 x2 _ Hwf HD H1 H2 cong_inl_n1_w2_prv).
Qed.

Lemma cong_inr_w2_prv :
  muIPV_prv [TyProd TyTwo TyW2; TyProd TyTwo TyW2]
    (FmImp (FmEq (TyProd TyTwo TyW2) (TmVar 0) (TmVar 1))
      (FmEq (TySum TyOne (TyProd TyTwo TyW2))
        (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))
        (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 1)))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyProd TyTwo TyW2) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq (TySum TyOne (TyProd TyTwo TyW2))
      (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 1))
      (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))).
  - prove_wf. apply T_Inr; [reflexivity | prove_ht]. apply T_Inr; [reflexivity | prove_ht].
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyProd TyTwo TyW2; TyProd TyTwo TyW2] _
      (FmEq (TySum TyOne (TyProd TyTwo TyW2))
        (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))
        (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)))).
    apply ND_EqRefl; [prove_wf | apply T_Inr; [reflexivity | prove_ht]].
Qed.

Lemma nd_cong_inr_w2 : forall G Delta x1 x2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G x1 (TyProd TyTwo TyW2) -> has_type G x2 (TyProd TyTwo TyW2) ->
  muIPV_nd G Delta (FmEq (TyProd TyTwo TyW2) x1 x2) ->
  muIPV_nd G Delta (FmEq (TySum TyOne (TyProd TyTwo TyW2))
    (TmInr TyOne (TyProd TyTwo TyW2) x1)
    (TmInr TyOne (TyProd TyTwo TyW2) x2)).
Proof.
  intros G Delta x1 x2 Hwf HD H1 H2 Heq.
  eapply ND_ImpE; [| exact Heq].
  exact (prv_inst2 G Delta (TyProd TyTwo TyW2) (TyProd TyTwo TyW2) x1 x2 _ Hwf HD H1 H2 cong_inr_w2_prv).
Qed.

Lemma cong_inr_n1_w2_prv :
  muIPV_prv [TyW2; TyW2]
    (FmImp (FmEq TyW2 (TmVar 0) (TmVar 1))
      (FmEq (TySum TyOne TyW2) (TmInr TyOne TyW2 (TmVar 0)) (TmInr TyOne TyW2 (TmVar 1)))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyW2) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq (TySum TyOne TyW2) (TmInr TyOne TyW2 (TmVar 1)) (TmInr TyOne TyW2 (TmVar 0))).
  - prove_wf. apply T_Inr; [reflexivity | prove_ht]. apply T_Inr; [reflexivity | prove_ht].
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyW2; TyW2] _
      (FmEq (TySum TyOne TyW2) (TmInr TyOne TyW2 (TmVar 0)) (TmInr TyOne TyW2 (TmVar 0)))).
    apply ND_EqRefl; [prove_wf | apply T_Inr; [reflexivity | prove_ht]].
Qed.

Lemma nd_cong_inr_n1_w2 : forall G Delta x1 x2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G x1 TyW2 -> has_type G x2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 x1 x2) ->
  muIPV_nd G Delta (FmEq (TySum TyOne TyW2) (TmInr TyOne TyW2 x1) (TmInr TyOne TyW2 x2)).
Proof.
  intros G Delta x1 x2 Hwf HD H1 H2 Heq.
  eapply ND_ImpE; [| exact Heq].
  exact (prv_inst2 G Delta TyW2 TyW2 x1 x2 _ Hwf HD H1 H2 cong_inr_n1_w2_prv).
Qed.

Lemma cong_case_two_prv :
  muIPV_prv [TyTwo; TyTwo]
    (FmImp (FmEq TyTwo (TmVar 0) (TmVar 1))
      (FmEq TyTwo (TmCase (TmVar 0) TmTT TmFF) (TmCase (TmVar 1) TmTT TmFF))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyTwo) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyTwo (TmCase (TmVar 1) TmTT TmFF) (TmCase (TmVar 0) TmTT TmFF)).
  - prove_wf.
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyTwo; TyTwo] _
      (FmEq TyTwo (TmCase (TmVar 0) TmTT TmFF) (TmCase (TmVar 0) TmTT TmFF))).
    apply ND_EqRefl; [prove_wf | prove_ht].
Qed.

Lemma nd_cong_case_two : forall G Delta h1 h2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G h1 TyTwo -> has_type G h2 TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo h1 h2) ->
  muIPV_nd G Delta (FmEq TyTwo (TmCase h1 TmTT TmFF) (TmCase h2 TmTT TmFF)).
Proof.
  intros G Delta h1 h2 Hwf HD H1 H2 Heq.
  eapply ND_ImpE; [| exact Heq].
  exact (prv_inst2 G Delta TyTwo TyTwo h1 h2 _ Hwf HD H1 H2 cong_case_two_prv).
Qed.

Lemma cong_case_neg_prv :
  muIPV_prv [TySum TyOne (TyProd TyTwo TyW2); TySum TyOne (TyProd TyTwo TyW2)]
    (FmImp (FmEq (TySum TyOne (TyProd TyTwo TyW2)) (TmVar 0) (TmVar 1))
      (FmEq TyW2
        (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))
        (TmCase (TmVar 1) (TmNil TyTwo) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0)))))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TySum TyOne (TyProd TyTwo TyW2)) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyW2
      (TmCase (TmVar 1) (TmNil TyTwo) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))
      (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))).
  - prove_wf; eapply T_Case; [prove_ht | prove_ht |];
    apply ht_cons_w2; [apply ht_neg_bit; [reflexivity |] |];
      [eapply T_Fst | eapply T_Snd]; apply T_Var; [reflexivity | reflexivity].
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TySum TyOne (TyProd TyTwo TyW2); TySum TyOne (TyProd TyTwo TyW2)] _
      (FmEq TyW2
        (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))
        (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0)))))).
    apply ND_EqRefl; [prove_wf |];
      eapply T_Case; [prove_ht | prove_ht |];
      apply ht_cons_w2; [apply ht_neg_bit; [reflexivity |] |];
        [eapply T_Fst | eapply T_Snd]; apply T_Var; [reflexivity | reflexivity].
Qed.

Lemma cong_case_dup_prv :
  muIPV_prv [TySum TyOne (TyProd TyTwo TyW2); TySum TyOne (TyProd TyTwo TyW2)]
    (FmImp (FmEq (TySum TyOne (TyProd TyTwo TyW2)) (TmVar 0) (TmVar 1))
      (FmEq TyW2
        (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
        (TmCase (TmVar 1) (TmNil TyTwo) (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))) )).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TySum TyOne (TyProd TyTwo TyW2)) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyW2
      (TmCase (TmVar 1) (TmNil TyTwo) (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
      (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))).
  - prove_wf; eapply T_Case; [prove_ht | prove_ht |];
    apply ht_cons_w2; [eapply T_Fst; apply T_Var; [reflexivity | reflexivity] |];
      apply ht_cons_w2; [eapply T_Fst | eapply T_Snd]; apply T_Var; [reflexivity | reflexivity].
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TySum TyOne (TyProd TyTwo TyW2); TySum TyOne (TyProd TyTwo TyW2)] _
      (FmEq TyW2
        (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
        (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))) )).
    apply ND_EqRefl; [prove_wf |];
      eapply T_Case; [prove_ht | prove_ht |];
      apply ht_cons_w2; [eapply T_Fst; apply T_Var; [reflexivity | reflexivity] |];
        apply ht_cons_w2; [eapply T_Fst | eapply T_Snd]; apply T_Var; [reflexivity | reflexivity].
Qed.

Lemma cong_case_fr_prv :
  muIPV_prv [TySum TyOne TyW2; TySum TyOne TyW2]
    (FmImp (FmEq (TySum TyOne TyW2) (TmVar 0) (TmVar 1))
      (FmEq TyW2
        (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo TmFF (TmVar 0)))
        (TmCase (TmVar 1) (TmNil TyTwo) (TmCons TyTwo TmFF (TmVar 0))))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TySum TyOne TyW2) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyW2
      (TmCase (TmVar 1) (TmNil TyTwo) (TmCons TyTwo TmFF (TmVar 0)))
      (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo TmFF (TmVar 0)))).
  - prove_wf; eapply T_Case; [prove_ht | prove_ht | apply ht_cons_w2; [prove_ht | prove_ht]].
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TySum TyOne TyW2; TySum TyOne TyW2] _
      (FmEq TyW2
        (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo TmFF (TmVar 0)))
        (TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo TmFF (TmVar 0))))).
    apply ND_EqRefl; [prove_wf | eapply T_Case; [prove_ht | prove_ht | apply ht_cons_w2; [prove_ht | prove_ht]]].
Qed.

Lemma cong_norm_w2_prv :
  muIPV_prv [TyW2; TyW2] (FmImp (FmEq TyW2 (TmVar 0) (TmVar 1)) (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyW2) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 0))).
  - prove_wf.
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyW2; TyW2] _ (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))).
    apply ND_EqRefl; [prove_wf | prove_ht].
Qed.

Lemma nd_cong_norm_w2 : forall G Delta s1 s2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G s1 TyW2 -> has_type G s2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 s1 s2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm s1) (TmNorm s2)).
Proof.
  intros G Delta s1 s2 Hwf HD H1 H2 Heq.
  eapply ND_ImpE; [| exact Heq].
  exact (prv_inst2 G Delta TyW2 TyW2 s1 s2 _ Hwf HD H1 H2 cong_norm_w2_prv).
Qed.

Lemma cong_norm_n1_prv :
  muIPV_prv [TyN1; TyN1] (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1)) (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyN1) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 0))).
  - prove_wf.
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyN1; TyN1] _ (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))).
    apply ND_EqRefl; [prove_wf | prove_ht].
Qed.

Lemma nd_cong_norm_n1 : forall G Delta s1 s2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G s1 TyN1 -> has_type G s2 TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 s1 s2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm s1) (TmNorm s2)).
Proof.
  intros G Delta s1 s2 Hwf HD H1 H2 Heq.
  eapply ND_ImpE; [| exact Heq].
  exact (prv_inst2 G Delta TyN1 TyN1 s1 s2 _ Hwf HD H1 H2 cong_norm_n1_prv).
Qed.

Lemma cong_neg_bits_prv :
  muIPV_prv [TyW2; TyW2] (FmImp (FmEq TyW2 (TmVar 0) (TmVar 1)) (FmEq TyW2 (neg_bits (TmVar 0)) (neg_bits (TmVar 1)))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyW2) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyW2 (neg_bits (TmVar 1)) (neg_bits (TmVar 0))).
  - prove_wf.
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyW2; TyW2] _ (FmEq TyW2 (neg_bits (TmVar 0)) (neg_bits (TmVar 0)))).
    apply ND_EqRefl; [prove_wf | prove_ht].
Qed.

Lemma nd_cong_neg_bits : forall G Delta s1 s2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G s1 TyW2 -> has_type G s2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 s1 s2) ->
  muIPV_nd G Delta (FmEq TyW2 (neg_bits s1) (neg_bits s2)).
Proof.
  intros G Delta s1 s2 Hwf HD H1 H2 Heq.
  eapply ND_ImpE; [| exact Heq].
  exact (prv_inst2 G Delta TyW2 TyW2 s1 s2 _ Hwf HD H1 H2 cong_neg_bits_prv).
Qed.

Lemma cong_dup_bits_prv :
  muIPV_prv [TyW2; TyW2] (FmImp (FmEq TyW2 (TmVar 0) (TmVar 1)) (FmEq TyW2 (dup_bits (TmVar 0)) (dup_bits (TmVar 1)))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyW2) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyW2 (dup_bits (TmVar 1)) (dup_bits (TmVar 0))).
  - prove_wf.
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyW2; TyW2] _ (FmEq TyW2 (dup_bits (TmVar 0)) (dup_bits (TmVar 0)))).
    apply ND_EqRefl; [prove_wf | prove_ht].
Qed.

Lemma nd_cong_dup_bits : forall G Delta s1 s2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G s1 TyW2 -> has_type G s2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 s1 s2) ->
  muIPV_nd G Delta (FmEq TyW2 (dup_bits s1) (dup_bits s2)).
Proof.
  intros G Delta s1 s2 Hwf HD H1 H2 Heq.
  eapply ND_ImpE; [| exact Heq].
  exact (prv_inst2 G Delta TyW2 TyW2 s1 s2 _ Hwf HD H1 H2 cong_dup_bits_prv).
Qed.

Lemma cong_false_run_prv :
  muIPV_prv [TyN1; TyN1] (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1)) (FmEq TyW2 (false_run (TmVar 0)) (false_run (TmVar 1)))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyN1) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyW2 (false_run (TmVar 1)) (false_run (TmVar 0))).
  - prove_wf.
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyN1; TyN1] _ (FmEq TyW2 (false_run (TmVar 0)) (false_run (TmVar 0)))).
    apply ND_EqRefl; [prove_wf | prove_ht].
Qed.

Lemma nd_cong_false_run : forall G Delta n1 n2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G n1 TyN1 -> has_type G n2 TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 n1 n2) ->
  muIPV_nd G Delta (FmEq TyW2 (false_run n1) (false_run n2)).
Proof.
  intros G Delta n1 n2 Hwf HD H1 H2 Heq.
  eapply ND_ImpE; [| exact Heq].
  exact (prv_inst2 G Delta TyN1 TyN1 n1 n2 _ Hwf HD H1 H2 cong_false_run_prv).
Qed.

Lemma sub_rw_l_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1))
      (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2)) (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2)))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |]; apply ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyN1) (s := TmVar 0) (t := TmVar 1)
    (phi := FmSub TyN1 TyN1 (TmVar 0) (TmVar 3)).
  - prove_wf.
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyN1; TyN1; TyN1] _ (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2))).
    apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
Qed.

Lemma nd_sub_rw_l : forall G Delta x1 x2 y,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G x1 TyN1 -> has_type G x2 TyN1 -> has_type G y TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 x1 x2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x1 y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x2 y).
Proof.
  intros G Delta x1 x2 y Hwf HD H1 H2 Hy Heq Hsub.
  eapply ND_ImpE; [eapply ND_ImpE; [| exact Heq] | exact Hsub].
  exact (prv_inst3 G Delta TyN1 TyN1 TyN1 x1 x2 y _ Hwf HD H1 H2 Hy sub_rw_l_prv).
Qed.

Lemma sub_rw_r_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 1) (TmVar 2))
      (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)) (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2)))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |]; apply ND_ImpI; [prove_wf |].
  eapply ND_EqRepl with (sigma := TyN1) (s := TmVar 1) (t := TmVar 2)
    (phi := FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)).
  - prove_wf.
  - apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
  - change (muIPV_nd [TyN1; TyN1; TyN1] _ (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))).
    apply ND_Hyp; [reflexivity | prove_wf | simpl; auto].
Qed.

Lemma nd_sub_rw_r : forall G Delta x y1 y2,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G x TyN1 -> has_type G y1 TyN1 -> has_type G y2 TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 y1 y2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x y1) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x y2).
Proof.
  intros G Delta x y1 y2 Hwf HD Hx H1 H2 Heq Hsub.
  eapply ND_ImpE; [eapply ND_ImpE; [| exact Heq] | exact Hsub].
  exact (prv_inst3 G Delta TyN1 TyN1 TyN1 x y1 y2 _ Hwf HD Hx H1 H2 sub_rw_r_prv).
Qed.

Lemma nd_sub_trans : forall G Delta x y z,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 -> has_type G y TyN1 -> has_type G z TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 y z) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x z).
Proof.
  intros G Delta x y z HD Hx Hy Hz H1 H2.
  eapply ND_ImpE; [| apply ND_AndI; [exact H1 | exact H2]].
  apply nd_ax; [exact HD | eapply ax_sub_trans; eassumption].
Qed.

Lemma nd_sub_succ_r : forall G Delta x y,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 -> has_type G y TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x (TmSucc y)).
Proof.
  intros G Delta x y HD Hx Hy Hxy.
  eapply nd_sub_trans; [exact HD | exact Hx | exact Hy | apply ht_succ; exact Hy | exact Hxy |].
  apply n_sub_succ_n_nd; assumption.
Qed.

Lemma nd_succ_sub_mono : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 m n) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc m) (TmSucc n)).
Proof.
  intros G Delta m n HD Hm Hn Hmn.
  eapply ND_ImpE; [apply succ_sub_mono_nd; assumption | exact Hmn].
Qed.

Lemma nd_le_add_l : forall G Delta m n,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G m TyN1 -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmAdd m n)).
Proof.
  intros G Delta m n Hwf HD Hm Hn.
  exact (prv_inst2 G Delta TyN1 TyN1 m n _ Hwf HD Hm Hn le_add_l_prv).
Qed.

Lemma nd_le_add_r : forall G Delta m n,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G m TyN1 -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 m (TmAdd m n)).
Proof.
  intros G Delta m n Hwf HD Hm Hn.
  exact (prv_inst2 G Delta TyN1 TyN1 m n _ Hwf HD Hm Hn le_add_r_prv).
Qed.

Lemma nd_add_le_mono_l : forall G Delta a b c,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 -> has_type G c TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b c) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd a b) (TmAdd a c)).
Proof.
  intros G Delta a b c Hwf HD Ha Hb Hc Hbc.
  eapply ND_ImpE; [| exact Hbc].
  exact (prv_inst3 G Delta TyN1 TyN1 TyN1 a b c _ Hwf HD Ha Hb Hc add_le_mono_l_prv).
Qed.

Lemma nd_add_le_mono_r : forall G Delta a b c,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 -> has_type G c TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd a c) (TmAdd b c)).
Proof.
  intros G Delta a b c Hwf HD Ha Hb Hc Hab.
  eapply ND_ImpE; [| exact Hab].
  exact (prv_inst3 G Delta TyN1 TyN1 TyN1 a b c _ Hwf HD Ha Hb Hc add_le_mono_r_prv).
Qed.

Lemma nd_add_succ_r : forall G Delta m n,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G m TyN1 -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd m (TmSucc n)) (TmSucc (TmAdd m n))).
Proof.
  intros G Delta m n Hwf HD Hm Hn.
  exact (prv_inst2 G Delta TyN1 TyN1 m n _ Hwf HD Hm Hn add_succ_r_prv).
Qed.

(* ========================================================================= *)
(* 5. TyTwo Case Splitting & list_ind_apply                                  *)
(* ========================================================================= *)

Lemma two_cases_var0 : forall G0 phi,
  wf_ctx G0 = true ->
  wf_fm (TyTwo :: G0) phi ->
  muIPV_nd (TyTwo :: G0) [FmEq TyTwo (TmVar 0) TmFF] phi ->
  muIPV_nd (TyTwo :: G0) [FmEq TyTwo (TmVar 0) TmTT] phi ->
  muIPV_nd (TyTwo :: G0) [] phi.
Proof.
  intros G0 phi Hwf0 Hwf_phi Hff Htt.
  assert (HwfG : wf_ctx (TyTwo :: G0) = true) by (apply wf_ctx_cons; [reflexivity | exact Hwf0]).
  assert (HwfG1 : wf_ctx (TyOne :: TyTwo :: G0) = true) by (apply wf_ctx_cons; [reflexivity | exact HwfG]).
  assert (HwfG2 : wf_ctx (TyOne :: TyOne :: TyTwo :: G0) = true) by (apply wf_ctx_cons; [reflexivity | exact HwfG1]).
  assert (Hex : muIPV_nd (TyTwo :: G0) []
    (FmOr
      (FmBExistsSub TyOne TyTwo (TmVar 0) (FmEq TyTwo (tm_shift (TmVar 0)) (TmInl TyOne TyOne (TmVar 0))))
      (FmBExistsSub TyOne TyTwo (TmVar 0) (FmEq TyTwo (tm_shift (TmVar 0)) (TmInr TyOne TyOne (TmVar 0)))))).
  { apply nd_ax; [constructor |]. apply (Ax_D3_Exhaust Intuitionistic (TyTwo :: G0) TyOne TyOne (TmVar 0)). prove_ht. }
  eapply ND_OrE; [exact Hex | |].
  - set (ex1 := FmBExistsSub TyOne TyTwo (TmVar 0) (FmEq TyTwo (tm_shift (TmVar 0)) (TmInl TyOne TyOne (TmVar 0)))).
    set (psi1 := FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1)) (FmEq TyTwo (TmVar 1) (TmInl TyOne TyOne (TmVar 0)))).
    assert (Hwf_ex1 : wf_fm (TyTwo :: G0) ex1).
    { unfold ex1, FmBExistsSub. prove_wf; apply T_Inl; [reflexivity | prove_ht]. }
    assert (Hwf_psi1 : wf_fm (TyOne :: TyTwo :: G0) psi1).
    { unfold psi1. prove_wf; apply T_Inl; [reflexivity | prove_ht]. }
    assert (Hwf_fex1 : wf_fm (TyOne :: TyTwo :: G0) (fm_shift ex1)).
    { unfold ex1, FmBExistsSub, fm_shift, tm_shift. simpl. cbn [up_ren]. prove_wf; apply T_Inl; [reflexivity | prove_ht]. }
    assert (HD1 : Forall (wf_fm (TyOne :: TyTwo :: G0)) [psi1; fm_shift ex1]).
    { constructor; [exact Hwf_psi1 | constructor; [exact Hwf_fex1 | constructor]]. }
    unfold FmBExistsSub.
    eapply ND_ExistsE; [exact Hwf_phi | apply nd_hyp; [exact HwfG | constructor; [exact Hwf_ex1 | constructor] | solve_in] |].
    change (muIPV_nd (TyOne :: TyTwo :: G0) [psi1; fm_shift ex1] (fm_shift phi)).
    eapply nd_cut_ipv with (phi := FmEq TyTwo (TmVar 1) TmFF).
    + eapply ND_EqRepl with (sigma := TyOne) (s := TmVar 0) (t := TmUnit)
        (phi := FmEq TyTwo (TmVar 2) (TmInl TyOne TyOne (TmVar 0))).
      * prove_wf. apply T_Inl; [reflexivity | prove_ht].
      * apply nd_ax; [exact HD1 | apply Ax_D1_One; prove_ht].
      * eapply ND_AndE2. apply nd_hyp; [exact HwfG1 | exact HD1 | solve_in].
    + eapply ND_ImpE.
      * apply nd_nil.
        { constructor; [prove_wf | exact HD1]. }
        { apply ND_ImpI; [prove_wf |].
          change (muIPV_nd (TyOne :: TyTwo :: G0) (map fm_shift [FmEq TyTwo (TmVar 0) TmFF]) (fm_shift phi)).
          apply ND_Weak; [reflexivity | exact Hff]. }
      * apply nd_hyp; [exact HwfG1 | constructor; [prove_wf | exact HD1] | solve_in].
  - set (ex2 := FmBExistsSub TyOne TyTwo (TmVar 0) (FmEq TyTwo (tm_shift (TmVar 0)) (TmInr TyOne TyOne (TmVar 0)))).
    set (psi2 := FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1)) (FmEq TyTwo (TmVar 1) (TmInr TyOne TyOne (TmVar 0)))).
    assert (Hwf_ex2 : wf_fm (TyTwo :: G0) ex2).
    { unfold ex2, FmBExistsSub. prove_wf; apply T_Inr; [reflexivity | prove_ht]. }
    assert (Hwf_psi2 : wf_fm (TyOne :: TyTwo :: G0) psi2).
    { unfold psi2. prove_wf; apply T_Inr; [reflexivity | prove_ht]. }
    assert (Hwf_fex2 : wf_fm (TyOne :: TyTwo :: G0) (fm_shift ex2)).
    { unfold ex2, FmBExistsSub, fm_shift, tm_shift. simpl. cbn [up_ren]. prove_wf; apply T_Inr; [reflexivity | prove_ht]. }
    assert (HD2 : Forall (wf_fm (TyOne :: TyTwo :: G0)) [psi2; fm_shift ex2]).
    { constructor; [exact Hwf_psi2 | constructor; [exact Hwf_fex2 | constructor]]. }
    unfold FmBExistsSub.
    eapply ND_ExistsE; [exact Hwf_phi | apply nd_hyp; [exact HwfG | constructor; [exact Hwf_ex2 | constructor] | solve_in] |].
    change (muIPV_nd (TyOne :: TyTwo :: G0) [psi2; fm_shift ex2] (fm_shift phi)).
    eapply nd_cut_ipv with (phi := FmEq TyTwo (TmVar 1) TmTT).
    + eapply ND_EqRepl with (sigma := TyOne) (s := TmVar 0) (t := TmUnit)
        (phi := FmEq TyTwo (TmVar 2) (TmInr TyOne TyOne (TmVar 0))).
      * prove_wf. apply T_Inr; [reflexivity | prove_ht].
      * apply nd_ax; [exact HD2 | apply Ax_D1_One; prove_ht].
      * eapply ND_AndE2. apply nd_hyp; [exact HwfG1 | exact HD2 | solve_in].
    + eapply ND_ImpE.
      * apply nd_nil.
        { constructor; [prove_wf | exact HD2]. }
        { apply ND_ImpI; [prove_wf |].
          change (muIPV_nd (TyOne :: TyTwo :: G0) (map fm_shift [FmEq TyTwo (TmVar 0) TmTT]) (fm_shift phi)).
          apply ND_Weak; [reflexivity | exact Htt]. }
      * apply nd_hyp; [exact HwfG1 | constructor; [prove_wf | exact HD2] | solve_in].
Qed.

Lemma norm_bit_eq2_prv :
  muIPV_prv [TyTwo] (FmEq TyN1 (TmNorm (TmVar 0)) (TmSucc (TmSucc TmZeroN1))).
Proof.
  apply ipv_to_prv. eapply two_cases_var0; [reflexivity | prove_wf | |].
  - eapply ND_EqRepl with (sigma := TyTwo) (s := TmFF) (t := TmVar 0)
      (phi := FmEq TyN1 (TmNorm (TmVar 0)) (TmSucc (TmSucc TmZeroN1))).
    + prove_wf.
    + apply nd_sym; [prove_ht | prove_ht | apply nd_hyp; [reflexivity | prove_wf | simpl; auto]].
    + change (muIPV_nd [TyTwo] [FmEq TyTwo (TmVar 0) TmFF]
        (FmEq TyN1 (TmNorm (TmInl TyOne TyOne TmUnit)) (TmSucc (TmSucc TmZeroN1)))).
      eapply nd_trans.
      * apply nd_ax; [prove_wf | apply ax_norm_inl; [reflexivity | prove_ht]].
      * apply nd_cong_succ; [reflexivity | prove_wf | prove_ht | prove_ht |].
        apply nd_ax; [prove_wf | apply ax_norm_unit; reflexivity].
  - eapply ND_EqRepl with (sigma := TyTwo) (s := TmTT) (t := TmVar 0)
      (phi := FmEq TyN1 (TmNorm (TmVar 0)) (TmSucc (TmSucc TmZeroN1))).
    + prove_wf.
    + apply nd_sym; [prove_ht | prove_ht | apply nd_hyp; [reflexivity | prove_wf | simpl; auto]].
    + change (muIPV_nd [TyTwo] [FmEq TyTwo (TmVar 0) TmTT]
        (FmEq TyN1 (TmNorm (TmInr TyOne TyOne TmUnit)) (TmSucc (TmSucc TmZeroN1)))).
      eapply nd_trans.
      * apply nd_ax; [prove_wf | apply ax_norm_inr; [reflexivity | prove_ht]].
      * apply nd_cong_succ; [reflexivity | prove_wf | prove_ht | prove_ht |].
        apply nd_ax; [prove_wf | apply ax_norm_unit; reflexivity].
Qed.

Lemma nd_norm_bit_eq2 : forall G Delta h,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G h TyTwo ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm h) (TmSucc (TmSucc TmZeroN1))).
Proof.
  intros G Delta h Hwf HD Hh.
  exact (prv_inst1 G Delta TyTwo h _ Hwf HD Hh norm_bit_eq2_prv).
Qed.

Lemma list_ind_apply : forall G tau phi,
  wf_ctx G = true ->
  is_closed tau = true ->
  is_closed (TyList tau) = true ->
  wf_fm (TyList tau :: G) phi ->
  is_Delta0 phi ->
  wf_fm (TyList tau :: tau :: G) (fm_ren (up_ren S) phi) ->
  fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi) = phi ->
  muIPV_nd G [] (fm_subst0 (TmNil tau) phi) ->
  muIPV_nd (TyList tau :: tau :: G) [fm_ren (up_ren S) phi]
    (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i : nat => TmVar (S (S i)))) phi) ->
  muIPV_prv (TyList tau :: G) phi.
Proof.
  intros G tau phi Hwf Hct Hcl Hwf_phi Hd0 Hwf_ren Hid Hbase Hstep.
  apply ipv_to_prv.
  assert (Hwf1 : wf_ctx (tau :: G) = true) by (apply wf_ctx_cons; [exact Hct | exact Hwf]).
  assert (Hnd_ind : muIPV_nd G [] (list_ind_fm tau phi)).
  { apply prv_to_ipv; [constructor | apply lemma_3_8_b_list_ind; assumption]. }
  assert (Hnd_step : muIPV_nd G [] (list_ind_step_fm tau phi)).
  { unfold list_ind_step_fm.
    apply ND_ForallI; [exact Hct | exact Hwf | constructor |].
    apply ND_ForallI; [exact Hcl | exact Hwf1 | constructor |].
    apply ND_ImpI; [exact Hwf_ren | exact Hstep]. }
  assert (Hnd_all : muIPV_nd G [] (FmForall (TyList tau) phi)).
  { eapply ND_ImpE; [exact Hnd_ind | apply ND_AndI; [exact Hbase | exact Hnd_step]]. }
  rewrite <- Hid.
  eapply ND_ForallE; [apply T_Var; [apply wf_ctx_cons; [exact Hcl | exact Hwf] | reflexivity] |].
  change (muIPV_nd (TyList tau :: G) (map fm_shift []) (fm_shift (FmForall (TyList tau) phi))).
  apply ND_Weak; [exact Hcl | exact Hnd_all].
Qed.

Lemma norm_cons_w2_le_nd : forall G Delta h t,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G h TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo h t))).
Proof.
  intros G Delta h t Hwf HD Hh Ht.
  eapply nd_sub_rw_r; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht | |].
  - apply nd_sym; [prove_ht | prove_ht | apply norm_Cons_eq_nd; assumption].
  - apply nd_sub_succ_r; [exact HD | prove_ht | prove_ht |].
    apply nd_sub_succ_r; [exact HD | prove_ht | prove_ht |].
    apply nd_sub_succ_r; [exact HD | prove_ht | prove_ht |].
    apply nd_le_add_l; [exact Hwf | exact HD | prove_ht | prove_ht].
Qed.

(* ========================================================================= *)
(* 6. Stage 1: neg_bits                                                      *)
(* ========================================================================= *)

Lemma htb_neg_bits : forall G b tau,
  wf_ctx G = true ->
  has_type (TyW2 :: G) (tm_shift b) tau ->
  has_type_branches G [TyW2] [TyW2]
    [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift b)].
Proof.
  intros G b tau Hwf Hb. apply TB_Cons; [| apply TB_Nil].
  assert (Hwf1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hwf]).
  change (tm_ren (up_ren S) neg_bits_step) with neg_bits_step.
  eapply T_Iter; [reflexivity | apply T_Var; [exact Hwf1 | reflexivity] | apply ht_neg_bits_step; exact Hwf1 | exact Hb].
Qed.

Lemma map_tytwo_neg_prv :
  muIPV_prv [TyTwo; TyW2]
    (FmEq TyTwo
      (TmMap TyTwo (TmVar 0) [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift (TmVar 1))])
      (TmVar 0)).
Proof.
  apply ipv_to_prv.
  assert (Hhtb : has_type_branches [TyTwo; TyW2] [TyW2] [TyW2]
    [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift (TmVar 1))]).
  { apply htb_neg_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]]. }
  eapply two_cases_var0; [reflexivity | | |].
  - apply WF_Eq; [| prove_ht].
    eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]); [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb].
  - eapply ND_EqRepl with (sigma := TyTwo) (s := TmFF) (t := TmVar 0)
      (phi := FmEq TyTwo
        (TmMap TyTwo (TmVar 0) [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift (TmVar 2))])
        (TmVar 0)).
    + apply WF_Eq; [| prove_ht].
      eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht |].
      apply htb_neg_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]].
    + apply nd_sym; [prove_ht | prove_ht | apply nd_hyp; [reflexivity | prove_wf | simpl; auto]].
    + change (muIPV_nd [TyTwo; TyW2] [FmEq TyTwo (TmVar 0) TmFF]
        (FmEq TyTwo
          (TmMap (TySum TyOne TyOne) (TmInl TyOne TyOne TmUnit)
            [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift (TmVar 1))])
          (TmInl TyOne TyOne TmUnit))).
      eapply nd_trans.
      * apply nd_ax; [prove_wf |].
        eapply (ax_d5_sum_inl [TyTwo; TyW2] TyOne TyOne [TyW2] [TyW2]);
          [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | prove_ht].
      * eapply ND_EqRepl with (sigma := TyOne)
          (s := TmMap TyOne TmUnit [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift (TmVar 1))])
          (t := TmUnit)
          (phi := FmEq TyTwo
            (TmInl TyOne TyOne (TmMap TyOne TmUnit [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift (TmVar 2))]))
            (TmInl TyOne TyOne (TmVar 0))).
        { prove_wf; [apply T_Inl; [reflexivity |] | apply T_Inl; [reflexivity | prove_ht]].
          eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
            [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht |].
          apply htb_neg_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]]. }
        { apply nd_ax; [prove_wf |].
          eapply (ax_d5_one [TyTwo; TyW2] [TyW2] [TyW2]);
            [reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb]. }
        { apply ND_EqRefl; [prove_wf | apply T_Inl; [reflexivity |]].
          eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
            [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb]. }
  - eapply ND_EqRepl with (sigma := TyTwo) (s := TmTT) (t := TmVar 0)
      (phi := FmEq TyTwo
        (TmMap TyTwo (TmVar 0) [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift (TmVar 2))])
        (TmVar 0)).
    + apply WF_Eq; [| prove_ht].
      eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht |].
      apply htb_neg_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]].
    + apply nd_sym; [prove_ht | prove_ht | apply nd_hyp; [reflexivity | prove_wf | simpl; auto]].
    + change (muIPV_nd [TyTwo; TyW2] [FmEq TyTwo (TmVar 0) TmTT]
        (FmEq TyTwo
          (TmMap (TySum TyOne TyOne) (TmInr TyOne TyOne TmUnit)
            [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift (TmVar 1))])
          (TmInr TyOne TyOne TmUnit))).
      eapply nd_trans.
      * apply nd_ax; [prove_wf |].
        eapply (ax_d5_sum_inr [TyTwo; TyW2] TyOne TyOne [TyW2] [TyW2]);
          [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | prove_ht].
      * eapply ND_EqRepl with (sigma := TyOne)
          (s := TmMap TyOne TmUnit [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift (TmVar 1))])
          (t := TmUnit)
          (phi := FmEq TyTwo
            (TmInr TyOne TyOne (TmMap TyOne TmUnit [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift (TmVar 2))]))
            (TmInr TyOne TyOne (TmVar 0))).
        { prove_wf; [apply T_Inr; [reflexivity |] | apply T_Inr; [reflexivity | prove_ht]].
          eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
            [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht |].
          apply htb_neg_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]]. }
        { apply nd_ax; [prove_wf |].
          eapply (ax_d5_one [TyTwo; TyW2] [TyW2] [TyW2]);
            [reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb]. }
        { apply ND_EqRefl; [prove_wf | apply T_Inr; [reflexivity |]].
          eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
            [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb]. }
Qed.

Lemma neg_bits_nil_cand_eq : forall G Delta b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type (TyW2 :: G) (tm_shift b) TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2
      (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_bits_step b)
      (TmNil TyTwo)).
Proof.
  intros G Delta b Hwf HD Hb.
  assert (Hhtb : has_type_branches G [TyW2] [TyW2]
    [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift b)]).
  { apply htb_neg_bits; assumption. }
  assert (Hmap_one : muIPV_nd G Delta
    (FmEq TyOne (TmMap TyOne TmUnit [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift b)]) TmUnit)).
  { apply nd_ax; [exact HD |].
    eapply (ax_d5_one G [TyW2] [TyW2]); [exact Hwf | reflexivity | reflexivity | reflexivity | exact Hhtb]. }
  assert (Hmap_inl : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
      (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)
        [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift b)])
      (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
  { eapply nd_trans.
    - apply nd_ax; [exact HD |].
      eapply (ax_d5_sum_inl G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2]);
        [exact Hwf | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | apply T_Unit; exact Hwf].
    - apply nd_cong_inl_w2; [exact Hwf | exact HD | | apply T_Unit; exact Hwf | exact Hmap_one].
      eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [exact Hwf | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Unit; exact Hwf | exact Hhtb]. }
  eapply nd_trans.
  - change (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_bits_step b) with
      (TmCase (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)
        [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift b)])
        (TmNil TyTwo)
        (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0)))).
    eapply ND_ImpE; [| exact Hmap_inl].
    refine (prv_inst2 G Delta (TySum TyOne (TyProd TyTwo TyW2)) (TySum TyOne (TyProd TyTwo TyW2)) _ _ _ Hwf HD _ _ cong_case_neg_prv).
    + eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [exact Hwf | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Inl; [reflexivity | apply T_Unit; exact Hwf] | exact Hhtb].
    + apply T_Inl; [reflexivity | apply T_Unit; exact Hwf].
  - apply nd_ax; [exact HD |].
    change (TmNil TyTwo) with (tm_subst0 TmUnit (TmNil TyTwo)).
    apply Ax_D3_BetaL; [reflexivity | apply T_Unit; exact Hwf | prove_ht; apply wf_ctx_cons; [reflexivity | exact Hwf] |].
    assert (Hwf2 : wf_ctx (TyProd TyTwo TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hwf]).
    apply ht_cons_w2; [apply ht_neg_bit; [exact Hwf2 | eapply T_Fst; apply T_Var; [exact Hwf2 | reflexivity]] | eapply T_Snd; apply T_Var; [exact Hwf2 | reflexivity]].
Qed.

Lemma neg_bits_nil_aux_B :
  muIPV_prv [TyW2]
    (FmImp (FmPrec (TmNil TyTwo) (TmVar 0))
      (FmEq TyW2 (neg_bits_aux (TmNil TyTwo) (TmVar 0)) (TmNil TyTwo))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  assert (Hcand : muIPV_nd [TyW2] [FmPrec (TmNil TyTwo) (TmVar 0)]
    (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_bits_step (TmVar 0)) (TmNil TyTwo))).
  { apply neg_bits_nil_cand_eq; [reflexivity | prove_wf | apply T_Var; [reflexivity | reflexivity]]. }
  assert (Hhtc : has_type [TyW2] (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_bits_step (TmVar 0)) TyW2).
  { eapply T_Case.
    - eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Inl; [reflexivity | apply T_Unit; reflexivity] |].
      apply htb_neg_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]].
    - prove_ht.
    - apply ht_cons_w2; [apply ht_neg_bit; [reflexivity | eapply T_Fst; apply T_Var; [reflexivity | reflexivity]] | eapply T_Snd; apply T_Var; [reflexivity | reflexivity]]. }
  assert (Hguard : muIPV_nd [TyW2] [FmPrec (TmNil TyTwo) (TmVar 0)]
    (FmSub TyN1 TyN1 (TmNorm (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_bits_step (TmVar 0))) (TmNorm (TmVar 0)))).
  { eapply nd_sub_rw_l; [reflexivity | prove_wf | prove_ht | prove_ht | prove_ht | |].
    - apply nd_sym; [prove_ht | prove_ht | apply nd_cong_norm_w2; [reflexivity | prove_wf | exact Hhtc | prove_ht | exact Hcand]].
    - apply nd_hyp; [reflexivity | prove_wf | solve_in]. }
  eapply nd_trans.
  - unfold neg_bits_aux.
    change (TmNil TyTwo) with (TmIn (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)) at 1.
    eapply ND_ImpE; [| exact Hguard].
    apply nd_ax; [prove_wf |].
    eapply (ax_i1 [TyW2] (FList TyTwo) TyW2 TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_bits_step (TmVar 0));
      [reflexivity | reflexivity | apply T_Inl; [reflexivity | apply T_Unit; reflexivity] | apply ht_neg_bits_step; reflexivity | prove_ht].
  - exact Hcand.
Qed.

Lemma neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  simpl. apply ipv_to_prv.
  eapply ND_ImpE.
  - exact (prv_inst1 [] [] TyW2 (TmNil TyTwo) _ eq_refl (Forall_nil _) (ht_nil_w2 [] eq_refl) neg_bits_nil_aux_B).
  - apply sub_refl_nd; [reflexivity | constructor | prove_ht].
Qed.

Lemma neg_bits_cons_cand_eq :
  muIPV_prv [TyW2; TyTwo; TyW2]
    (FmEq TyW2
      (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) neg_bits_step (TmVar 2))
      (TmCons TyTwo (TmCase (TmVar 1) TmTT TmFF) (neg_bits_aux (TmVar 0) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TyTwo; TyW2]).
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift (TmVar 2))).
  assert (Hhtb : has_type_branches G [TyW2] [TyW2] [br]).
  { apply htb_neg_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]]. }
  assert (Hmap_var : muIPV_nd G [] (FmEq TyW2 (TmMap (TyVar 0) (TmVar 0) [br]) (neg_bits_aux (TmVar 0) (TmVar 2)))).
  { change (neg_bits_aux (TmVar 0) (TmVar 2)) with (tm_subst0 (TmVar 0) br).
    apply nd_ax; [constructor |].
    eapply (ax_d5_var G [TyW2] [TyW2] [br] 0 TyW2 TyW2 br (TmVar 0));
      [reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | reflexivity | reflexivity | reflexivity | prove_ht]. }
  assert (Hmap_two : muIPV_nd G [] (FmEq TyTwo (TmMap TyTwo (TmVar 1) [br]) (TmVar 1))).
  { exact (prv_inst2 G [] TyTwo TyW2 (TmVar 1) (TmVar 2) _ eq_refl (Forall_nil _) (T_Var G 1 TyTwo eq_refl eq_refl) (T_Var G 2 TyW2 eq_refl eq_refl) map_tytwo_neg_prv). }
  assert (Hmap_prod : muIPV_nd G []
    (FmEq (TyProd TyTwo TyW2) (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmVar 1) (TmVar 0)) [br])
      (TmPair (TmVar 1) (neg_bits_aux (TmVar 0) (TmVar 2))))).
  { eapply nd_trans.
    - apply nd_ax; [constructor |].
      eapply (ax_d5_prod G (ty_shift TyTwo) (TyVar 0) [TyW2] [TyW2] [br] (TmVar 1) (TmVar 0));
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | prove_ht | prove_ht].
    - apply nd_cong_pair_two_w2; [reflexivity | constructor | | prove_ht | | prove_ht | exact Hmap_two | exact Hmap_var].
      + eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]); [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb].
      + eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]); [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb]. }
  assert (Hmap_inr : muIPV_nd G []
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
      (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) [br])
      (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (neg_bits_aux (TmVar 0) (TmVar 2)))))).
  { eapply nd_trans.
    - apply nd_ax; [constructor |].
      eapply (ax_d5_sum_inr G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [br] (TmPair (TmVar 1) (TmVar 0)));
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | prove_ht].
    - apply nd_cong_inr_w2; [reflexivity | constructor | | prove_ht | exact Hmap_prod].
      eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb]. }
  eapply nd_trans.
  - change (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) neg_bits_step (TmVar 2)) with
      (TmCase (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) [br])
        (TmNil TyTwo)
        (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0)))).
    eapply ND_ImpE; [| exact Hmap_inr].
    refine (prv_inst2 G [] (TySum TyOne (TyProd TyTwo TyW2)) (TySum TyOne (TyProd TyTwo TyW2)) _ _ _ eq_refl (Forall_nil _) _ _ cong_case_neg_prv).
    + eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Inr; [reflexivity | prove_ht] | exact Hhtb].
    + apply T_Inr; [reflexivity | prove_ht].
  - eapply nd_trans.
    + apply nd_ax; [constructor |].
      change (TmCons TyTwo (TmCase (TmFst (TmPair (TmVar 1) (neg_bits_aux (TmVar 0) (TmVar 2)))) TmTT TmFF)
                (TmSnd (TmPair (TmVar 1) (neg_bits_aux (TmVar 0) (TmVar 2)))))
        with (tm_subst0 (TmPair (TmVar 1) (neg_bits_aux (TmVar 0) (TmVar 2)))
               (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0)))).
      apply Ax_D3_BetaR; [reflexivity | prove_ht | prove_ht |].
      apply ht_cons_w2; [apply ht_neg_bit; [reflexivity | eapply T_Fst; apply T_Var; [reflexivity | reflexivity]] | eapply T_Snd; apply T_Var; [reflexivity | reflexivity]].
    + apply nd_cong_cons; [reflexivity | constructor | prove_ht | prove_ht | prove_ht | prove_ht | |].
      * apply nd_cong_case_two; [reflexivity | constructor | prove_ht | prove_ht |].
        apply nd_ax; [constructor | apply Ax_D2_Fst; prove_ht].
      * apply nd_ax; [constructor | apply Ax_D2_Snd; prove_ht].
Qed.

Lemma neg_bits_step_unfold_B :
  muIPV_prv [TyW2; TyTwo; TyW2]
    (FmImp
      (FmPrec (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
      (FmImp
        (FmEq TyN1 (TmNorm (neg_bits_aux (TmVar 0) (TmVar 2))) (TmNorm (TmVar 0)))
        (FmEq TyW2
          (neg_bits_aux (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
          (TmCons TyTwo (TmCase (TmVar 1) TmTT TmFF) (neg_bits_aux (TmVar 0) (TmVar 2)))))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |]; apply ND_ImpI; [prove_wf |].
  set (G := [TyW2; TyTwo; TyW2]).
  set (D := [FmEq TyN1 (TmNorm (neg_bits_aux (TmVar 0) (TmVar 2))) (TmNorm (TmVar 0));
             FmPrec (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2)]).
  set (cand := iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) neg_bits_step (TmVar 2)).
  assert (HD : Forall (wf_fm G) D) by prove_wf.
  assert (Hcand : muIPV_nd G D (FmEq TyW2 cand (TmCons TyTwo (TmCase (TmVar 1) TmTT TmFF) (neg_bits_aux (TmVar 0) (TmVar 2))))).
  { apply nd_nil; [exact HD | apply prv_to_ipv; [constructor | exact neg_bits_cons_cand_eq]]. }
  assert (Hhtc : has_type G cand TyW2).
  { unfold cand. eapply T_Case.
    - eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Inr; [reflexivity | prove_ht] |].
      apply htb_neg_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]].
    - prove_ht.
    - apply ht_cons_w2; [apply ht_neg_bit; [reflexivity | eapply T_Fst; apply T_Var; [reflexivity | reflexivity]] | eapply T_Snd; apply T_Var; [reflexivity | reflexivity]]. }
  assert (Hncand : muIPV_nd G D (FmEq TyN1 (TmNorm cand) (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))))).
  { eapply nd_trans; [apply nd_cong_norm_w2; [reflexivity | exact HD | exact Hhtc | prove_ht | exact Hcand] |].
    eapply nd_trans; [apply norm_Cons_eq_nd; [exact HD | prove_ht | prove_ht] |].
    eapply nd_trans; [| apply nd_sym; [prove_ht | prove_ht | apply norm_Cons_eq_nd; [exact HD | prove_ht | prove_ht]]].
    apply nd_cong_succ; [reflexivity | exact HD | prove_ht | prove_ht |].
    apply nd_cong_succ; [reflexivity | exact HD | prove_ht | prove_ht |].
    apply nd_cong_succ; [reflexivity | exact HD | prove_ht | prove_ht |].
    apply nd_cong_add; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | prove_ht | |].
    - eapply nd_trans; [apply nd_norm_bit_eq2; [reflexivity | exact HD | prove_ht] |].
      apply nd_sym; [prove_ht | prove_ht | apply nd_norm_bit_eq2; [reflexivity | exact HD | prove_ht]].
    - apply nd_hyp; [reflexivity | exact HD | solve_in]. }
  assert (Hguard : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 2)))).
  { eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | |].
    - apply nd_sym; [prove_ht | prove_ht | exact Hncand].
    - apply nd_hyp; [reflexivity | exact HD | solve_in]. }
  eapply nd_trans.
  - unfold neg_bits_aux.
    change (TmCons TyTwo (TmVar 1) (TmVar 0)) with (TmIn (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0)))) at 1.
    eapply ND_ImpE; [| exact Hguard].
    apply nd_ax; [exact HD |].
    eapply (ax_i1 G (FList TyTwo) TyW2 TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) neg_bits_step (TmVar 2));
      [reflexivity | reflexivity | apply T_Inr; [reflexivity | prove_ht] | apply ht_neg_bits_step; reflexivity | prove_ht].
  - exact Hcand.
Qed.

Lemma neg_bits_aux_norm :
  muIPV_prv [TyW2; TyW2]
    (FmImp (FmPrec (TmVar 0) (TmVar 1))
      (FmEq TyN1 (TmNorm (neg_bits_aux (TmVar 0) (TmVar 1))) (TmNorm (TmVar 0)))).
Proof.
  eapply list_ind_apply with (G := [TyW2]) (tau := TyTwo);
    [reflexivity | reflexivity | reflexivity | prove_wf | unfold FmPrec; repeat constructor | simpl_subst; prove_wf | simpl_subst; reflexivity | |].
  - simpl_subst. apply ND_ImpI; [prove_wf |].
    apply nd_cong_norm_w2; [reflexivity | prove_wf | prove_ht | prove_ht |].
    eapply ND_ImpE; [| apply nd_hyp; [reflexivity | prove_wf | solve_in]].
    exact (prv_inst1 [TyW2] [FmPrec (TmNil TyTwo) (TmVar 0)] TyW2 (TmVar 0) _ eq_refl (ltac:(prove_wf)) (T_Var [TyW2] 0 TyW2 eq_refl eq_refl) neg_bits_nil_aux_B).
  - simpl_subst. apply ND_ImpI; [prove_wf |].
    set (G := [TyW2; TyTwo; TyW2]).
    set (ih := FmImp (FmPrec (TmVar 0) (TmVar 2)) (FmEq TyN1 (TmNorm (neg_bits_aux (TmVar 0) (TmVar 2))) (TmNorm (TmVar 0)))).
    set (D := [FmPrec (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2); ih]).
    assert (HD : Forall (wf_fm G) D) by prove_wf.
    assert (Hprec_t : muIPV_nd G D (FmPrec (TmVar 0) (TmVar 2))).
    { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht | |].
      - apply norm_cons_w2_le_nd; [reflexivity | exact HD | prove_ht | prove_ht].
      - apply nd_hyp; [reflexivity | exact HD | solve_in]. }
    assert (Hih_t : muIPV_nd G D (FmEq TyN1 (TmNorm (neg_bits_aux (TmVar 0) (TmVar 2))) (TmNorm (TmVar 0)))).
    { eapply ND_ImpE; [apply nd_hyp; [reflexivity | exact HD | solve_in] | exact Hprec_t]. }
    assert (Hunf : muIPV_nd G D
      (FmEq TyW2 (neg_bits_aux (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
        (TmCons TyTwo (TmCase (TmVar 1) TmTT TmFF) (neg_bits_aux (TmVar 0) (TmVar 2))))).
    { eapply ND_ImpE; [eapply ND_ImpE; [| apply nd_hyp; [reflexivity | exact HD | solve_in]] | exact Hih_t].
      apply nd_nil; [exact HD | apply prv_to_ipv; [constructor | exact neg_bits_step_unfold_B]]. }
    eapply nd_trans; [apply nd_cong_norm_w2; [reflexivity | exact HD | prove_ht | prove_ht | exact Hunf] |].
    eapply nd_trans; [apply norm_Cons_eq_nd; [exact HD | prove_ht | prove_ht] |].
    eapply nd_trans; [| apply nd_sym; [prove_ht | prove_ht | apply norm_Cons_eq_nd; [exact HD | prove_ht | prove_ht]]].
    apply nd_cong_succ; [reflexivity | exact HD | prove_ht | prove_ht |].
    apply nd_cong_succ; [reflexivity | exact HD | prove_ht | prove_ht |].
    apply nd_cong_succ; [reflexivity | exact HD | prove_ht | prove_ht |].
    apply nd_cong_add; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | prove_ht | | exact Hih_t].
    eapply nd_trans; [apply nd_norm_bit_eq2; [reflexivity | exact HD | prove_ht] |].
    apply nd_sym; [prove_ht | prove_ht | apply nd_norm_bit_eq2; [reflexivity | exact HD | prove_ht]].
Qed.

Lemma neg_bits_aux_irrel :
  muIPV_prv [TyW2; TyW2; TyW2]
    (FmImp (FmAnd (FmPrec (TmVar 0) (TmVar 1)) (FmPrec (TmVar 0) (TmVar 2)))
      (FmEq TyW2 (neg_bits_aux (TmVar 0) (TmVar 1)) (neg_bits_aux (TmVar 0) (TmVar 2)))).
Proof.
  eapply list_ind_apply with (G := [TyW2; TyW2]) (tau := TyTwo);
    [reflexivity | reflexivity | reflexivity | prove_wf | unfold FmPrec; repeat constructor | simpl_subst; prove_wf | simpl_subst; reflexivity | |].
  - simpl_subst. apply ND_ImpI; [prove_wf |].
    set (G := [TyW2; TyW2]).
    set (D := [FmAnd (FmPrec (TmNil TyTwo) (TmVar 0)) (FmPrec (TmNil TyTwo) (TmVar 1))]).
    assert (HD : Forall (wf_fm G) D) by prove_wf.
    assert (H1 : muIPV_nd G D (FmEq TyW2 (neg_bits_aux (TmNil TyTwo) (TmVar 0)) (TmNil TyTwo))).
    { eapply ND_ImpE; [| eapply ND_AndE1; apply nd_hyp; [reflexivity | exact HD | solve_in]].
      exact (prv_inst1 G D TyW2 (TmVar 0) _ eq_refl HD (T_Var G 0 TyW2 eq_refl eq_refl) neg_bits_nil_aux_B). }
    assert (H2 : muIPV_nd G D (FmEq TyW2 (neg_bits_aux (TmNil TyTwo) (TmVar 1)) (TmNil TyTwo))).
    { eapply ND_ImpE; [| eapply ND_AndE2; apply nd_hyp; [reflexivity | exact HD | solve_in]].
      exact (prv_inst1 G D TyW2 (TmVar 1) _ eq_refl HD (T_Var G 1 TyW2 eq_refl eq_refl) neg_bits_nil_aux_B). }
    eapply nd_trans; [exact H1 | apply nd_sym; [prove_ht | prove_ht | exact H2]].
  - simpl_subst. apply ND_ImpI; [prove_wf |].
    set (G := [TyW2; TyTwo; TyW2; TyW2]).
    set (ih := FmImp (FmAnd (FmPrec (TmVar 0) (TmVar 2)) (FmPrec (TmVar 0) (TmVar 3)))
                 (FmEq TyW2 (neg_bits_aux (TmVar 0) (TmVar 2)) (neg_bits_aux (TmVar 0) (TmVar 3)))).
    set (D := [FmAnd (FmPrec (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                     (FmPrec (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3)); ih]).
    assert (HD : Forall (wf_fm G) D) by prove_wf.
    assert (Hp1 : muIPV_nd G D (FmPrec (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))).
    { eapply ND_AndE1; apply nd_hyp; [reflexivity | exact HD | solve_in]. }
    assert (Hp2 : muIPV_nd G D (FmPrec (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3))).
    { eapply ND_AndE2; apply nd_hyp; [reflexivity | exact HD | solve_in]. }
    assert (Hpt1 : muIPV_nd G D (FmPrec (TmVar 0) (TmVar 2))).
    { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht | apply norm_cons_w2_le_nd; [reflexivity | exact HD | prove_ht | prove_ht] | exact Hp1]. }
    assert (Hpt2 : muIPV_nd G D (FmPrec (TmVar 0) (TmVar 3))).
    { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht | apply norm_cons_w2_le_nd; [reflexivity | exact HD | prove_ht | prove_ht] | exact Hp2]. }
    assert (Hih_eq : muIPV_nd G D (FmEq TyW2 (neg_bits_aux (TmVar 0) (TmVar 2)) (neg_bits_aux (TmVar 0) (TmVar 3)))).
    { eapply ND_ImpE; [apply nd_hyp; [reflexivity | exact HD | solve_in] | apply ND_AndI; [exact Hpt1 | exact Hpt2]]. }
    assert (Hn1 : muIPV_nd G D (FmEq TyN1 (TmNorm (neg_bits_aux (TmVar 0) (TmVar 2))) (TmNorm (TmVar 0)))).
    { eapply ND_ImpE; [| exact Hpt1].
      exact (prv_inst2 G D TyW2 TyW2 (TmVar 0) (TmVar 2) _ eq_refl HD (T_Var G 0 TyW2 eq_refl eq_refl) (T_Var G 2 TyW2 eq_refl eq_refl) neg_bits_aux_norm). }
    assert (Hn2 : muIPV_nd G D (FmEq TyN1 (TmNorm (neg_bits_aux (TmVar 0) (TmVar 3))) (TmNorm (TmVar 0)))).
    { eapply ND_ImpE; [| exact Hpt2].
      exact (prv_inst2 G D TyW2 TyW2 (TmVar 0) (TmVar 3) _ eq_refl HD (T_Var G 0 TyW2 eq_refl eq_refl) (T_Var G 3 TyW2 eq_refl eq_refl) neg_bits_aux_norm). }
    assert (Hu1 : muIPV_nd G D
      (FmEq TyW2 (neg_bits_aux (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
        (TmCons TyTwo (TmCase (TmVar 1) TmTT TmFF) (neg_bits_aux (TmVar 0) (TmVar 2))))).
    { eapply ND_ImpE; [eapply ND_ImpE; [| exact Hp1] | exact Hn1].
      exact (prv_inst3 G D TyW2 TyTwo TyW2 (TmVar 0) (TmVar 1) (TmVar 2) _ eq_refl HD
        (T_Var G 0 TyW2 eq_refl eq_refl) (T_Var G 1 TyTwo eq_refl eq_refl) (T_Var G 2 TyW2 eq_refl eq_refl) neg_bits_step_unfold_B). }
    assert (Hu2 : muIPV_nd G D
      (FmEq TyW2 (neg_bits_aux (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3))
        (TmCons TyTwo (TmCase (TmVar 1) TmTT TmFF) (neg_bits_aux (TmVar 0) (TmVar 3))))).
    { eapply ND_ImpE; [eapply ND_ImpE; [| exact Hp2] | exact Hn2].
      exact (prv_inst3 G D TyW2 TyTwo TyW2 (TmVar 0) (TmVar 1) (TmVar 3) _ eq_refl HD
        (T_Var G 0 TyW2 eq_refl eq_refl) (T_Var G 1 TyTwo eq_refl eq_refl) (T_Var G 3 TyW2 eq_refl eq_refl) neg_bits_step_unfold_B). }
    eapply nd_trans; [exact Hu1 |].
    eapply nd_trans; [| apply nd_sym; [prove_ht | prove_ht | exact Hu2]].
    apply nd_cong_cons; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | prove_ht | apply ND_EqRefl; [exact HD | prove_ht] | exact Hih_eq].
Qed.

Lemma neg_bits_cons :
  fp_prv __fp [TyTwo; TyW2]
    (FmEq TyW2 (neg_bits (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCons TyTwo (TmCase (TmVar 0) TmTT TmFF) (neg_bits (TmVar 1)))).
Proof.
  simpl. apply ipv_to_prv.
  set (G := [TyTwo; TyW2]).
  set (w := TmCons TyTwo (TmVar 0) (TmVar 1)).
  assert (Hprec_t : muIPV_nd G [] (FmPrec (TmVar 1) w)).
  { apply norm_cons_w2_le_nd; [reflexivity | constructor | prove_ht | prove_ht]. }
  assert (Hprec_w : muIPV_nd G [] (FmPrec w w)).
  { apply sub_refl_nd; [reflexivity | constructor | prove_ht]. }
  assert (Hnorm_rec : muIPV_nd G [] (FmEq TyN1 (TmNorm (neg_bits_aux (TmVar 1) w)) (TmNorm (TmVar 1)))).
  { eapply ND_ImpE; [| exact Hprec_t].
    exact (prv_inst2 G [] TyW2 TyW2 (TmVar 1) w _ eq_refl (Forall_nil _) (T_Var G 1 TyW2 eq_refl eq_refl) (ht_cons_w2 G (TmVar 0) (TmVar 1) (T_Var G 0 TyTwo eq_refl eq_refl) (T_Var G 1 TyW2 eq_refl eq_refl)) neg_bits_aux_norm). }
  assert (Hunf : muIPV_nd G []
    (FmEq TyW2 (neg_bits w) (TmCons TyTwo (TmCase (TmVar 0) TmTT TmFF) (neg_bits_aux (TmVar 1) w)))).
  { unfold neg_bits. eapply ND_ImpE; [eapply ND_ImpE; [| exact Hprec_w] | exact Hnorm_rec].
    exact (prv_inst3 G [] TyW2 TyTwo TyW2 (TmVar 1) (TmVar 0) w _ eq_refl (Forall_nil _)
      (T_Var G 1 TyW2 eq_refl eq_refl) (T_Var G 0 TyTwo eq_refl eq_refl) (ht_cons_w2 G (TmVar 0) (TmVar 1) (T_Var G 0 TyTwo eq_refl eq_refl) (T_Var G 1 TyW2 eq_refl eq_refl)) neg_bits_step_unfold_B). }
  assert (Hirrel : muIPV_nd G [] (FmEq TyW2 (neg_bits_aux (TmVar 1) w) (neg_bits (TmVar 1)))).
  { unfold neg_bits. eapply ND_ImpE; [| apply ND_AndI; [exact Hprec_t | apply sub_refl_nd; [reflexivity | constructor | prove_ht]]].
    exact (prv_inst3 G [] TyW2 TyW2 TyW2 (TmVar 1) w (TmVar 1) _ eq_refl (Forall_nil _)
      (T_Var G 1 TyW2 eq_refl eq_refl) (ht_cons_w2 G (TmVar 0) (TmVar 1) (T_Var G 0 TyTwo eq_refl eq_refl) (T_Var G 1 TyW2 eq_refl eq_refl)) (T_Var G 1 TyW2 eq_refl eq_refl) neg_bits_aux_irrel). }
  eapply nd_trans; [exact Hunf |].
  apply nd_cong_cons; [reflexivity | constructor | prove_ht | prove_ht | prove_ht | prove_ht | apply ND_EqRefl; [constructor | prove_ht] | exact Hirrel].
Qed.

(* ========================================================================= *)
(* 7. Stage 2: dup_bits                                                      *)
(* ========================================================================= *)

Lemma htb_dup_bits : forall G b tau,
  wf_ctx G = true ->
  has_type (TyW2 :: G) (tm_shift b) tau ->
  has_type_branches G [TyW2] [TyW2]
    [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift b)].
Proof.
  intros G b tau Hwf Hb. apply TB_Cons; [| apply TB_Nil].
  assert (Hwf1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hwf]).
  change (tm_ren (up_ren S) dup_bits_step) with dup_bits_step.
  eapply T_Iter; [reflexivity | apply T_Var; [exact Hwf1 | reflexivity] | apply ht_dup_bits_step; exact Hwf1 | exact Hb].
Qed.

Lemma map_tytwo_dup_prv :
  muIPV_prv [TyTwo; TyProd TyW2 TyW2]
    (FmEq TyTwo
      (TmMap TyTwo (TmVar 0) [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift (TmVar 1))])
      (TmVar 0)).
Proof.
  apply ipv_to_prv.
  assert (Hhtb : has_type_branches [TyTwo; TyProd TyW2 TyW2] [TyW2] [TyW2]
    [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift (TmVar 1))]).
  { apply htb_dup_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]]. }
  eapply two_cases_var0; [reflexivity | | |].
  - apply WF_Eq; [| prove_ht].
    eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]); [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb].
  - eapply ND_EqRepl with (sigma := TyTwo) (s := TmFF) (t := TmVar 0)
      (phi := FmEq TyTwo
        (TmMap TyTwo (TmVar 0) [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift (TmVar 2))])
        (TmVar 0)).
    + apply WF_Eq; [| prove_ht].
      eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht |].
      apply htb_dup_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]].
    + apply nd_sym; [prove_ht | prove_ht | apply nd_hyp; [reflexivity | prove_wf | solve_in]].
    + change (muIPV_nd [TyTwo; TyProd TyW2 TyW2] [FmEq TyTwo (TmVar 0) TmFF]
        (FmEq TyTwo
          (TmMap (TySum TyOne TyOne) (TmInl TyOne TyOne TmUnit)
            [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift (TmVar 1))])
          (TmInl TyOne TyOne TmUnit))).
      eapply nd_trans.
      * apply nd_ax; [prove_wf |].
        eapply (ax_d5_sum_inl [TyTwo; TyProd TyW2 TyW2] TyOne TyOne [TyW2] [TyW2]);
          [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | prove_ht].
      * eapply ND_EqRepl with (sigma := TyOne)
          (s := TmMap TyOne TmUnit [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift (TmVar 1))])
          (t := TmUnit)
          (phi := FmEq TyTwo
            (TmInl TyOne TyOne (TmMap TyOne TmUnit [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift (TmVar 2))]))
            (TmInl TyOne TyOne (TmVar 0))).
        { prove_wf; [apply T_Inl; [reflexivity |] | apply T_Inl; [reflexivity | prove_ht]].
          eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
            [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht |].
          apply htb_dup_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]]. }
        { apply nd_ax; [prove_wf |].
          eapply (ax_d5_one [TyTwo; TyProd TyW2 TyW2] [TyW2] [TyW2]);
            [reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb]. }
        { apply ND_EqRefl; [prove_wf | apply T_Inl; [reflexivity |]].
          eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
            [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb]. }
  - eapply ND_EqRepl with (sigma := TyTwo) (s := TmTT) (t := TmVar 0)
      (phi := FmEq TyTwo
        (TmMap TyTwo (TmVar 0) [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift (TmVar 2))])
        (TmVar 0)).
    + apply WF_Eq; [| prove_ht].
      eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht |].
      apply htb_dup_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]].
    + apply nd_sym; [prove_ht | prove_ht | apply nd_hyp; [reflexivity | prove_wf | solve_in]].
    + change (muIPV_nd [TyTwo; TyProd TyW2 TyW2] [FmEq TyTwo (TmVar 0) TmTT]
        (FmEq TyTwo
          (TmMap (TySum TyOne TyOne) (TmInr TyOne TyOne TmUnit)
            [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift (TmVar 1))])
          (TmInr TyOne TyOne TmUnit))).
      eapply nd_trans.
      * apply nd_ax; [prove_wf |].
        eapply (ax_d5_sum_inr [TyTwo; TyProd TyW2 TyW2] TyOne TyOne [TyW2] [TyW2]);
          [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | prove_ht].
      * eapply ND_EqRepl with (sigma := TyOne)
          (s := TmMap TyOne TmUnit [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift (TmVar 1))])
          (t := TmUnit)
          (phi := FmEq TyTwo
            (TmInr TyOne TyOne (TmMap TyOne TmUnit [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift (TmVar 2))]))
            (TmInr TyOne TyOne (TmVar 0))).
        { prove_wf; [apply T_Inr; [reflexivity |] | apply T_Inr; [reflexivity | prove_ht]].
          eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
            [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht |].
          apply htb_dup_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]]. }
        { apply nd_ax; [prove_wf |].
          eapply (ax_d5_one [TyTwo; TyProd TyW2 TyW2] [TyW2] [TyW2]);
            [reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb]. }
        { apply ND_EqRefl; [prove_wf | apply T_Inr; [reflexivity |]].
          eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
            [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb]. }
Qed.

Lemma dup_bits_nil_cand_eq : forall G Delta b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type (TyW2 :: G) (tm_shift b) (TyProd TyW2 TyW2) ->
  muIPV_nd G Delta
    (FmEq TyW2
      (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_bits_step b)
      (TmNil TyTwo)).
Proof.
  intros G Delta b Hwf HD Hb.
  assert (Hhtb : has_type_branches G [TyW2] [TyW2]
    [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift b)]).
  { apply htb_dup_bits; assumption. }
  assert (Hmap_one : muIPV_nd G Delta
    (FmEq TyOne (TmMap TyOne TmUnit [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift b)]) TmUnit)).
  { apply nd_ax; [exact HD |].
    eapply (ax_d5_one G [TyW2] [TyW2]); [exact Hwf | reflexivity | reflexivity | reflexivity | exact Hhtb]. }
  assert (Hmap_inl : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
      (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)
        [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift b)])
      (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
  { eapply nd_trans.
    - apply nd_ax; [exact HD |].
      eapply (ax_d5_sum_inl G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2]);
        [exact Hwf | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | apply T_Unit; exact Hwf].
    - apply nd_cong_inl_w2; [exact Hwf | exact HD | | apply T_Unit; exact Hwf | exact Hmap_one].
      eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [exact Hwf | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Unit; exact Hwf | exact Hhtb]. }
  eapply nd_trans.
  - change (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_bits_step b) with
      (TmCase (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)
        [TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift b)])
        (TmNil TyTwo)
        (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))).
    eapply ND_ImpE; [| exact Hmap_inl].
    refine (prv_inst2 G Delta (TySum TyOne (TyProd TyTwo TyW2)) (TySum TyOne (TyProd TyTwo TyW2)) _ _ _ Hwf HD _ _ cong_case_dup_prv).
    + eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [exact Hwf | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Inl; [reflexivity | apply T_Unit; exact Hwf] | exact Hhtb].
    + apply T_Inl; [reflexivity | apply T_Unit; exact Hwf].
  - apply nd_ax; [exact HD |].
    change (TmNil TyTwo) with (tm_subst0 TmUnit (TmNil TyTwo)).
    apply Ax_D3_BetaL; [reflexivity | apply T_Unit; exact Hwf | prove_ht; apply wf_ctx_cons; [reflexivity | exact Hwf] |].
    assert (Hwf2 : wf_ctx (TyProd TyTwo TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hwf]).
    apply ht_cons_w2; [eapply T_Fst; apply T_Var; [exact Hwf2 | reflexivity] |];
      apply ht_cons_w2; [eapply T_Fst | eapply T_Snd]; apply T_Var; [exact Hwf2 | reflexivity].
Qed.

Lemma dup_bits_nil_aux_B :
  muIPV_prv [TyProd TyW2 TyW2]
    (FmImp (FmPrec (dup_bound (TmNil TyTwo)) (TmVar 0))
      (FmEq TyW2 (dup_bits_aux (TmNil TyTwo) (TmVar 0)) (TmNil TyTwo))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  set (G := [TyProd TyW2 TyW2]).
  set (D := [FmPrec (dup_bound (TmNil TyTwo)) (TmVar 0)]).
  set (cand := iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_bits_step (TmVar 0)).
  assert (HD : Forall (wf_fm G) D) by prove_wf.
  assert (Hcand : muIPV_nd G D (FmEq TyW2 cand (TmNil TyTwo))).
  { apply dup_bits_nil_cand_eq; [reflexivity | exact HD | apply T_Var; [reflexivity | reflexivity]]. }
  assert (Hhtc : has_type G cand TyW2).
  { unfold cand. eapply T_Case.
    - eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Inl; [reflexivity | apply T_Unit; reflexivity] |].
      apply htb_dup_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]].
    - prove_ht.
    - apply ht_cons_w2; [eapply T_Fst; apply T_Var; [reflexivity | reflexivity] |];
        apply ht_cons_w2; [eapply T_Fst | eapply T_Snd]; apply T_Var; [reflexivity | reflexivity]. }
  assert (Hle_nil_db : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (dup_bound (TmNil TyTwo))))).
  { eapply nd_sub_rw_r; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | |].
    - apply nd_sym; [prove_ht | prove_ht | apply nd_ax; [exact HD | unfold dup_bound; apply ax_norm_pair; prove_ht]].
    - apply nd_sub_succ_r; [exact HD | prove_ht | prove_ht | apply nd_le_add_r; [reflexivity | exact HD | prove_ht | prove_ht]]. }
  assert (Hguard : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 0)))).
  { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht | | apply nd_hyp; [reflexivity | exact HD | solve_in]].
    eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | | exact Hle_nil_db].
    apply nd_sym; [prove_ht | prove_ht | apply nd_cong_norm_w2; [reflexivity | exact HD | exact Hhtc | prove_ht | exact Hcand]]. }
  eapply nd_trans.
  - unfold dup_bits_aux.
    change (TmNil TyTwo) with (TmIn (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)) at 1.
    eapply ND_ImpE; [| exact Hguard].
    apply nd_ax; [exact HD |].
    eapply (ax_i1 G (FList TyTwo) TyW2 (TyProd TyW2 TyW2) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_bits_step (TmVar 0));
      [reflexivity | reflexivity | apply T_Inl; [reflexivity | apply T_Unit; reflexivity] | apply ht_dup_bits_step; reflexivity | prove_ht].
  - exact Hcand.
Qed.

Lemma dup_bits_nil : fp_prv __fp [] (FmEq TyW2 (dup_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  simpl. apply ipv_to_prv.
  eapply ND_ImpE.
  - exact (prv_inst1 [] [] (TyProd TyW2 TyW2) (dup_bound (TmNil TyTwo)) _ eq_refl (Forall_nil _) (T_Pair _ _ _ _ _ (ht_nil_w2 [] eq_refl) (ht_nil_w2 [] eq_refl)) dup_bits_nil_aux_B).
  - apply sub_refl_nd; [reflexivity | constructor | prove_ht].
Qed.

Lemma dup_bits_cons_cand_eq :
  muIPV_prv [TyW2; TyTwo; TyProd TyW2 TyW2]
    (FmEq TyW2
      (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) dup_bits_step (TmVar 2))
      (TmCons TyTwo (TmVar 1) (TmCons TyTwo (TmVar 1) (dup_bits_aux (TmVar 0) (TmVar 2))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TyTwo; TyProd TyW2 TyW2]).
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift (TmVar 2))).
  assert (Hhtb : has_type_branches G [TyW2] [TyW2] [br]).
  { apply htb_dup_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]]. }
  assert (Hmap_var : muIPV_nd G [] (FmEq TyW2 (TmMap (TyVar 0) (TmVar 0) [br]) (dup_bits_aux (TmVar 0) (TmVar 2)))).
  { change (dup_bits_aux (TmVar 0) (TmVar 2)) with (tm_subst0 (TmVar 0) br).
    apply nd_ax; [constructor |].
    eapply (ax_d5_var G [TyW2] [TyW2] [br] 0 TyW2 TyW2 br (TmVar 0));
      [reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | reflexivity | reflexivity | reflexivity | prove_ht]. }
  assert (Hmap_two : muIPV_nd G [] (FmEq TyTwo (TmMap TyTwo (TmVar 1) [br]) (TmVar 1))).
  { exact (prv_inst2 G [] TyTwo (TyProd TyW2 TyW2) (TmVar 1) (TmVar 2) _ eq_refl (Forall_nil _) (T_Var G 1 TyTwo eq_refl eq_refl) (T_Var G 2 (TyProd TyW2 TyW2) eq_refl eq_refl) map_tytwo_dup_prv). }
  assert (Hmap_prod : muIPV_nd G []
    (FmEq (TyProd TyTwo TyW2) (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmVar 1) (TmVar 0)) [br])
      (TmPair (TmVar 1) (dup_bits_aux (TmVar 0) (TmVar 2))))).
  { eapply nd_trans.
    - apply nd_ax; [constructor |].
      eapply (ax_d5_prod G (ty_shift TyTwo) (TyVar 0) [TyW2] [TyW2] [br] (TmVar 1) (TmVar 0));
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | prove_ht | prove_ht].
    - apply nd_cong_pair_two_w2; [reflexivity | constructor | | prove_ht | | prove_ht | exact Hmap_two | exact Hmap_var].
      + eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]); [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb].
      + eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]); [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb]. }
  assert (Hmap_inr : muIPV_nd G []
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
      (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) [br])
      (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (dup_bits_aux (TmVar 0) (TmVar 2)))))).
  { eapply nd_trans.
    - apply nd_ax; [constructor |].
      eapply (ax_d5_sum_inr G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [br] (TmPair (TmVar 1) (TmVar 0)));
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | prove_ht].
    - apply nd_cong_inr_w2; [reflexivity | constructor | | prove_ht | exact Hmap_prod].
      eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb]. }
  eapply nd_trans.
  - change (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) dup_bits_step (TmVar 2)) with
      (TmCase (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) [br])
        (TmNil TyTwo)
        (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))).
    eapply ND_ImpE; [| exact Hmap_inr].
    refine (prv_inst2 G [] (TySum TyOne (TyProd TyTwo TyW2)) (TySum TyOne (TyProd TyTwo TyW2)) _ _ _ eq_refl (Forall_nil _) _ _ cong_case_dup_prv).
    + eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Inr; [reflexivity | prove_ht] | exact Hhtb].
    + apply T_Inr; [reflexivity | prove_ht].
  - eapply nd_trans.
    + apply nd_ax; [constructor |].
      change (TmCons TyTwo (TmFst (TmPair (TmVar 1) (dup_bits_aux (TmVar 0) (TmVar 2))))
                (TmCons TyTwo (TmFst (TmPair (TmVar 1) (dup_bits_aux (TmVar 0) (TmVar 2))))
                  (TmSnd (TmPair (TmVar 1) (dup_bits_aux (TmVar 0) (TmVar 2))))))
        with (tm_subst0 (TmPair (TmVar 1) (dup_bits_aux (TmVar 0) (TmVar 2)))
               (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))).
      apply Ax_D3_BetaR; [reflexivity | prove_ht | prove_ht |].
      apply ht_cons_w2; [eapply T_Fst; apply T_Var; [reflexivity | reflexivity] |];
        apply ht_cons_w2; [eapply T_Fst | eapply T_Snd]; apply T_Var; [reflexivity | reflexivity].
    + apply nd_cong_cons; [reflexivity | constructor | prove_ht | prove_ht | prove_ht | prove_ht |
        apply nd_ax; [constructor | apply Ax_D2_Fst; prove_ht] |].
      apply nd_cong_cons; [reflexivity | constructor | prove_ht | prove_ht | prove_ht | prove_ht |
        apply nd_ax; [constructor | apply Ax_D2_Fst; prove_ht] |
        apply nd_ax; [constructor | apply Ax_D2_Snd; prove_ht]].
Qed.

Lemma norm_dup_bound_cons_le : forall G Delta h t,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G h TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (dup_bound t)) (TmNorm (dup_bound (TmCons TyTwo h t)))).
Proof.
  intros G Delta h t Hwf HD Hh Ht.
  assert (Hle_t : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo h t)))).
  { apply norm_cons_w2_le_nd; assumption. }
  eapply nd_sub_rw_l; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht | |].
  - apply nd_sym; [prove_ht | prove_ht | apply nd_ax; [exact HD | unfold dup_bound; apply ax_norm_pair; assumption]].
  - eapply nd_sub_rw_r; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht | |].
    + apply nd_sym; [prove_ht | prove_ht | apply nd_ax; [exact HD | unfold dup_bound; apply ax_norm_pair; apply ht_cons_w2; assumption]].
    + apply nd_succ_sub_mono; [exact HD | prove_ht | prove_ht |].
      eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht | |].
      * apply nd_add_le_mono_l; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht | exact Hle_t].
      * apply nd_add_le_mono_r; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht | exact Hle_t].
Qed.

Lemma add2_eq_succ2 : forall G Delta x,
  wf_ctx G = true -> Forall (wf_fm G) Delta -> has_type G x TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc (TmSucc TmZeroN1)) x) (TmSucc (TmSucc x))).
Proof.
  intros G Delta x Hwf HD Hx.
  eapply nd_trans; [apply nd_ax; [exact HD | apply ax_add_succ_l; prove_ht] |].
  apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |].
  eapply nd_trans; [apply nd_ax; [exact HD | apply ax_add_succ_l; prove_ht] |].
  apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |].
  apply nd_ax; [exact HD | apply ax_add_zero_l; exact Hx].
Qed.

Lemma dup_norm_10_lhs : forall G Delta h x,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G h TyTwo -> has_type G x TyW2 ->
  muIPV_nd G Delta
    (FmEq TyN1
      (TmNorm (TmCons TyTwo h (TmCons TyTwo h x)))
      (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc
        (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm x)))))))))))).
Proof.
  intros G Delta h x Hwf HD Hh Hx.
  eapply nd_trans; [apply norm_Cons_eq_nd; [exact HD | exact Hh | apply ht_cons_w2; assumption] |].
  do 3 (apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |]).
  eapply nd_trans; [apply nd_cong_add; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht | prove_ht |
    apply nd_norm_bit_eq2; [exact Hwf | exact HD | exact Hh] |
    apply norm_Cons_eq_nd; [exact HD | exact Hh | exact Hx]] |].
  eapply nd_trans; [apply add2_eq_succ2; [exact Hwf | exact HD | prove_ht] |].
  do 5 (apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |]).
  eapply nd_trans; [apply nd_cong_add; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht | prove_ht |
    apply nd_norm_bit_eq2; [exact Hwf | exact HD | exact Hh] |
    apply ND_EqRefl; [exact HD | prove_ht]] |].
  apply add2_eq_succ2; [exact Hwf | exact HD | prove_ht].
Qed.

Lemma add2_succ_r : forall G Delta a b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd a (TmSucc (TmSucc b))) (TmSucc (TmSucc (TmAdd a b)))).
Proof.
  intros G Delta a b Hwf HD Ha Hb.
  eapply nd_trans; [apply nd_add_succ_r; [exact Hwf | exact HD | exact Ha | prove_ht] |].
  apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |].
  apply nd_add_succ_r; [exact Hwf | exact HD | exact Ha | exact Hb].
Qed.

Lemma add2_succ_l : forall G Delta a b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc (TmSucc a)) b) (TmSucc (TmSucc (TmAdd a b)))).
Proof.
  intros G Delta a b Hwf HD Ha Hb.
  eapply nd_trans; [apply nd_ax; [exact HD | apply ax_add_succ_l; prove_ht] |].
  apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |].
  apply nd_ax; [exact HD | apply ax_add_succ_l; assumption].
Qed.

Lemma add4_succ_r : forall G Delta a b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 ->
  muIPV_nd G Delta
    (FmEq TyN1
      (TmAdd a (TmSucc (TmSucc (TmSucc (TmSucc b)))))
      (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd a b)))))).
Proof.
  intros G Delta a b Hwf HD Ha Hb.
  eapply nd_trans; [apply add2_succ_r; [exact Hwf | exact HD | exact Ha | prove_ht] |].
  do 2 (apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |]).
  apply add2_succ_r; [exact Hwf | exact HD | exact Ha | exact Hb].
Qed.

Lemma add5_succ_r : forall G Delta a b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 ->
  muIPV_nd G Delta
    (FmEq TyN1
      (TmAdd a (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc b))))))
      (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd a b))))))).
Proof.
  intros G Delta a b Hwf HD Ha Hb.
  eapply nd_trans; [apply nd_add_succ_r; [exact Hwf | exact HD | exact Ha | prove_ht] |].
  apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |].
  apply add4_succ_r; assumption.
Qed.

Lemma add5_succ_l : forall G Delta a b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 ->
  muIPV_nd G Delta
    (FmEq TyN1
      (TmAdd (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc a))))) b)
      (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmAdd a b))))))).
Proof.
  intros G Delta a b Hwf HD Ha Hb.
  eapply nd_trans; [apply nd_ax; [exact HD | apply ax_add_succ_l; prove_ht] |].
  apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |].
  eapply nd_trans; [apply nd_ax; [exact HD | apply ax_add_succ_l; prove_ht] |].
  apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |].
  eapply nd_trans; [apply nd_ax; [exact HD | apply ax_add_succ_l; prove_ht] |].
  apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |].
  apply add2_succ_l; assumption.
Qed.

Lemma dup_norm_10_rhs : forall G Delta h t,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G h TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta
    (FmEq TyN1
      (TmNorm (dup_bound (TmCons TyTwo h t)))
      (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc
        (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm (dup_bound t))))))))))))).
Proof.
  intros G Delta h t Hwf HD Hh Ht.
  assert (Hc5 : muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmCons TyTwo h t))
      (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm t)))))))).
  { eapply nd_trans; [apply norm_Cons_eq_nd; [exact HD | exact Hh | exact Ht] |].
    do 3 (apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |]).
    eapply nd_trans; [apply nd_cong_add; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht | prove_ht |
      apply nd_norm_bit_eq2; [exact Hwf | exact HD | exact Hh] |
      apply ND_EqRefl; [exact HD | prove_ht]] |].
    apply add2_eq_succ2; [exact Hwf | exact HD | prove_ht]. }
  unfold dup_bound.
  eapply nd_trans; [apply nd_ax; [exact HD | apply ax_norm_pair; apply ht_cons_w2; assumption] |].
  eapply nd_trans; [| apply nd_sym; [prove_ht | prove_ht |
    do 10 (apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |]);
    apply nd_ax; [exact HD | apply ax_norm_pair; exact Ht]]].
  apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |].
  eapply nd_trans; [apply nd_cong_add; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht | prove_ht | exact Hc5 | exact Hc5] |].
  eapply nd_trans; [apply add5_succ_l; [exact Hwf | exact HD | prove_ht | prove_ht] |].
  do 5 (apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |]).
  apply add5_succ_r; [exact Hwf | exact HD | prove_ht | prove_ht].
Qed.

Lemma dup_bits_step_unfold_B :
  muIPV_prv [TyW2; TyTwo; TyProd TyW2 TyW2]
    (FmImp
      (FmPrec (dup_bound (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmVar 2))
      (FmImp
        (FmPrec (dup_bits_aux (TmVar 0) (TmVar 2)) (dup_bound (TmVar 0)))
        (FmEq TyW2
          (dup_bits_aux (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
          (TmCons TyTwo (TmVar 1) (TmCons TyTwo (TmVar 1) (dup_bits_aux (TmVar 0) (TmVar 2))))))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |]; apply ND_ImpI; [prove_wf |].
  set (G := [TyW2; TyTwo; TyProd TyW2 TyW2]).
  set (D := [FmPrec (dup_bits_aux (TmVar 0) (TmVar 2)) (dup_bound (TmVar 0));
             FmPrec (dup_bound (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmVar 2)]).
  set (cand := iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) dup_bits_step (TmVar 2)).
  assert (HD : Forall (wf_fm G) D) by prove_wf.
  assert (Hcand : muIPV_nd G D (FmEq TyW2 cand (TmCons TyTwo (TmVar 1) (TmCons TyTwo (TmVar 1) (dup_bits_aux (TmVar 0) (TmVar 2)))))).
  { apply nd_nil; [exact HD | apply prv_to_ipv; [constructor | exact dup_bits_cons_cand_eq]]. }
  assert (Hhtc : has_type G cand TyW2).
  { unfold cand. eapply T_Case.
    - eapply T_Map with (alphas := [TyW2]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Inr; [reflexivity | prove_ht] |].
      apply htb_dup_bits; [reflexivity | apply T_Var; [reflexivity | reflexivity]].
    - prove_ht.
    - apply ht_cons_w2; [eapply T_Fst; apply T_Var; [reflexivity | reflexivity] |];
        apply ht_cons_w2; [eapply T_Fst | eapply T_Snd]; apply T_Var; [reflexivity | reflexivity]. }
  assert (Hncand : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (dup_bound (TmCons TyTwo (TmVar 1) (TmVar 0)))))).
  { eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply nd_cong_norm_w2; [reflexivity | exact HD | exact Hhtc | prove_ht | exact Hcand]] |].
    eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply dup_norm_10_lhs; [reflexivity | exact HD | prove_ht | prove_ht]] |].
    eapply nd_sub_rw_r; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply dup_norm_10_rhs; [reflexivity | exact HD | prove_ht | prove_ht]] |].
    do 10 (apply nd_succ_sub_mono; [exact HD | prove_ht | prove_ht |]).
    apply nd_hyp; [reflexivity | exact HD | solve_in]. }
  assert (Hguard : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 2)))).
  { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht | exact Hncand | apply nd_hyp; [reflexivity | exact HD | solve_in]]. }
  eapply nd_trans.
  - unfold dup_bits_aux.
    change (TmCons TyTwo (TmVar 1) (TmVar 0)) with (TmIn (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0)))) at 1.
    eapply ND_ImpE; [| exact Hguard].
    apply nd_ax; [exact HD |].
    eapply (ax_i1 G (FList TyTwo) TyW2 (TyProd TyW2 TyW2) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) dup_bits_step (TmVar 2));
      [reflexivity | reflexivity | apply T_Inr; [reflexivity | prove_ht] | apply ht_dup_bits_step; reflexivity | prove_ht].
  - exact Hcand.
Qed.

Lemma dup_bits_aux_norm :
  muIPV_prv [TyW2; TyProd TyW2 TyW2]
    (FmImp (FmPrec (dup_bound (TmVar 0)) (TmVar 1))
      (FmPrec (dup_bits_aux (TmVar 0) (TmVar 1)) (dup_bound (TmVar 0)))).
Proof.
  eapply list_ind_apply with (G := [TyProd TyW2 TyW2]) (tau := TyTwo);
    [reflexivity | reflexivity | reflexivity | prove_wf | unfold FmPrec; repeat constructor | simpl_subst; prove_wf | simpl_subst; reflexivity | |].
  - simpl_subst. apply ND_ImpI; [prove_wf |].
    set (G := [TyProd TyW2 TyW2]).
    set (D := [FmPrec (dup_bound (TmNil TyTwo)) (TmVar 0)]).
    assert (HD : Forall (wf_fm G) D) by prove_wf.
    assert (Hu : muIPV_nd G D (FmEq TyW2 (dup_bits_aux (TmNil TyTwo) (TmVar 0)) (TmNil TyTwo))).
    { eapply ND_ImpE; [| apply nd_hyp; [reflexivity | exact HD | solve_in]].
      exact (prv_inst1 G D (TyProd TyW2 TyW2) (TmVar 0) _ eq_refl HD (T_Var G 0 (TyProd TyW2 TyW2) eq_refl eq_refl) dup_bits_nil_aux_B). }
    eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply nd_cong_norm_w2; [reflexivity | exact HD | prove_ht | prove_ht | exact Hu]] |].
    eapply nd_sub_rw_r; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply nd_ax; [exact HD | unfold dup_bound; apply ax_norm_pair; prove_ht]] |].
    apply nd_sub_succ_r; [exact HD | prove_ht | prove_ht | apply nd_le_add_r; [reflexivity | exact HD | prove_ht | prove_ht]].
  - simpl_subst. apply ND_ImpI; [prove_wf |].
    set (G := [TyW2; TyTwo; TyProd TyW2 TyW2]).
    set (ih := FmImp (FmPrec (dup_bound (TmVar 0)) (TmVar 2)) (FmPrec (dup_bits_aux (TmVar 0) (TmVar 2)) (dup_bound (TmVar 0)))).
    set (D := [FmPrec (dup_bound (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmVar 2); ih]).
    assert (HD : Forall (wf_fm G) D) by prove_wf.
    assert (Hpt : muIPV_nd G D (FmPrec (dup_bound (TmVar 0)) (TmVar 2))).
    { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht |
        apply norm_dup_bound_cons_le; [reflexivity | exact HD | prove_ht | prove_ht] |
        apply nd_hyp; [reflexivity | exact HD | solve_in]]. }
    assert (Hih_le : muIPV_nd G D (FmPrec (dup_bits_aux (TmVar 0) (TmVar 2)) (dup_bound (TmVar 0)))).
    { eapply ND_ImpE; [apply nd_hyp; [reflexivity | exact HD | solve_in] | exact Hpt]. }
    assert (Hu : muIPV_nd G D
      (FmEq TyW2 (dup_bits_aux (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
        (TmCons TyTwo (TmVar 1) (TmCons TyTwo (TmVar 1) (dup_bits_aux (TmVar 0) (TmVar 2)))))).
    { eapply ND_ImpE; [eapply ND_ImpE; [| apply nd_hyp; [reflexivity | exact HD | solve_in]] | exact Hih_le].
      apply nd_nil; [exact HD | apply prv_to_ipv; [constructor | exact dup_bits_step_unfold_B]]. }
    eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply nd_cong_norm_w2; [reflexivity | exact HD | prove_ht | prove_ht | exact Hu]] |].
    eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply dup_norm_10_lhs; [reflexivity | exact HD | prove_ht | prove_ht]] |].
    eapply nd_sub_rw_r; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply dup_norm_10_rhs; [reflexivity | exact HD | prove_ht | prove_ht]] |].
    do 10 (apply nd_succ_sub_mono; [exact HD | prove_ht | prove_ht |]).
    exact Hih_le.
Qed.

Lemma dup_bits_aux_irrel :
  muIPV_prv [TyW2; TyProd TyW2 TyW2; TyProd TyW2 TyW2]
    (FmImp (FmAnd (FmPrec (dup_bound (TmVar 0)) (TmVar 1)) (FmPrec (dup_bound (TmVar 0)) (TmVar 2)))
      (FmEq TyW2 (dup_bits_aux (TmVar 0) (TmVar 1)) (dup_bits_aux (TmVar 0) (TmVar 2)))).
Proof.
  eapply list_ind_apply with (G := [TyProd TyW2 TyW2; TyProd TyW2 TyW2]) (tau := TyTwo);
    [reflexivity | reflexivity | reflexivity | prove_wf | unfold FmPrec; repeat constructor | simpl_subst; prove_wf | simpl_subst; reflexivity | |].
  - simpl_subst. apply ND_ImpI; [prove_wf |].
    set (G := [TyProd TyW2 TyW2; TyProd TyW2 TyW2]).
    set (D := [FmAnd (FmPrec (dup_bound (TmNil TyTwo)) (TmVar 0)) (FmPrec (dup_bound (TmNil TyTwo)) (TmVar 1))]).
    assert (HD : Forall (wf_fm G) D) by prove_wf.
    assert (H1 : muIPV_nd G D (FmEq TyW2 (dup_bits_aux (TmNil TyTwo) (TmVar 0)) (TmNil TyTwo))).
    { eapply ND_ImpE; [| eapply ND_AndE1; apply nd_hyp; [reflexivity | exact HD | solve_in]].
      exact (prv_inst1 G D (TyProd TyW2 TyW2) (TmVar 0) _ eq_refl HD (T_Var G 0 (TyProd TyW2 TyW2) eq_refl eq_refl) dup_bits_nil_aux_B). }
    assert (H2 : muIPV_nd G D (FmEq TyW2 (dup_bits_aux (TmNil TyTwo) (TmVar 1)) (TmNil TyTwo))).
    { eapply ND_ImpE; [| eapply ND_AndE2; apply nd_hyp; [reflexivity | exact HD | solve_in]].
      exact (prv_inst1 G D (TyProd TyW2 TyW2) (TmVar 1) _ eq_refl HD (T_Var G 1 (TyProd TyW2 TyW2) eq_refl eq_refl) dup_bits_nil_aux_B). }
    eapply nd_trans; [exact H1 | apply nd_sym; [prove_ht | prove_ht | exact H2]].
  - simpl_subst. apply ND_ImpI; [prove_wf |].
    set (G := [TyW2; TyTwo; TyProd TyW2 TyW2; TyProd TyW2 TyW2]).
    set (ih := FmImp (FmAnd (FmPrec (dup_bound (TmVar 0)) (TmVar 2)) (FmPrec (dup_bound (TmVar 0)) (TmVar 3)))
                 (FmEq TyW2 (dup_bits_aux (TmVar 0) (TmVar 2)) (dup_bits_aux (TmVar 0) (TmVar 3)))).
    set (D := [FmAnd (FmPrec (dup_bound (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmVar 2))
                     (FmPrec (dup_bound (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmVar 3)); ih]).
    assert (HD : Forall (wf_fm G) D) by prove_wf.
    assert (Hp1 : muIPV_nd G D (FmPrec (dup_bound (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmVar 2))).
    { eapply ND_AndE1; apply nd_hyp; [reflexivity | exact HD | solve_in]. }
    assert (Hp2 : muIPV_nd G D (FmPrec (dup_bound (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmVar 3))).
    { eapply ND_AndE2; apply nd_hyp; [reflexivity | exact HD | solve_in]. }
    assert (Hpt1 : muIPV_nd G D (FmPrec (dup_bound (TmVar 0)) (TmVar 2))).
    { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht | apply norm_dup_bound_cons_le; [reflexivity | exact HD | prove_ht | prove_ht] | exact Hp1]. }
    assert (Hpt2 : muIPV_nd G D (FmPrec (dup_bound (TmVar 0)) (TmVar 3))).
    { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht | apply norm_dup_bound_cons_le; [reflexivity | exact HD | prove_ht | prove_ht] | exact Hp2]. }
    assert (Hih_eq : muIPV_nd G D (FmEq TyW2 (dup_bits_aux (TmVar 0) (TmVar 2)) (dup_bits_aux (TmVar 0) (TmVar 3)))).
    { eapply ND_ImpE; [apply nd_hyp; [reflexivity | exact HD | solve_in] | apply ND_AndI; [exact Hpt1 | exact Hpt2]]. }
    assert (Hn1 : muIPV_nd G D (FmPrec (dup_bits_aux (TmVar 0) (TmVar 2)) (dup_bound (TmVar 0)))).
    { eapply ND_ImpE; [| exact Hpt1].
      exact (prv_inst2 G D TyW2 (TyProd TyW2 TyW2) (TmVar 0) (TmVar 2) _ eq_refl HD (T_Var G 0 TyW2 eq_refl eq_refl) (T_Var G 2 (TyProd TyW2 TyW2) eq_refl eq_refl) dup_bits_aux_norm). }
    assert (Hn2 : muIPV_nd G D (FmPrec (dup_bits_aux (TmVar 0) (TmVar 3)) (dup_bound (TmVar 0)))).
    { eapply ND_ImpE; [| exact Hpt2].
      exact (prv_inst2 G D TyW2 (TyProd TyW2 TyW2) (TmVar 0) (TmVar 3) _ eq_refl HD (T_Var G 0 TyW2 eq_refl eq_refl) (T_Var G 3 (TyProd TyW2 TyW2) eq_refl eq_refl) dup_bits_aux_norm). }
    assert (Hu1 : muIPV_nd G D
      (FmEq TyW2 (dup_bits_aux (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
        (TmCons TyTwo (TmVar 1) (TmCons TyTwo (TmVar 1) (dup_bits_aux (TmVar 0) (TmVar 2)))))).
    { eapply ND_ImpE; [eapply ND_ImpE; [| exact Hp1] | exact Hn1].
      exact (prv_inst3 G D TyW2 TyTwo (TyProd TyW2 TyW2) (TmVar 0) (TmVar 1) (TmVar 2) _ eq_refl HD
        (T_Var G 0 TyW2 eq_refl eq_refl) (T_Var G 1 TyTwo eq_refl eq_refl) (T_Var G 2 (TyProd TyW2 TyW2) eq_refl eq_refl) dup_bits_step_unfold_B). }
    assert (Hu2 : muIPV_nd G D
      (FmEq TyW2 (dup_bits_aux (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3))
        (TmCons TyTwo (TmVar 1) (TmCons TyTwo (TmVar 1) (dup_bits_aux (TmVar 0) (TmVar 3)))))).
    { eapply ND_ImpE; [eapply ND_ImpE; [| exact Hp2] | exact Hn2].
      exact (prv_inst3 G D TyW2 TyTwo (TyProd TyW2 TyW2) (TmVar 0) (TmVar 1) (TmVar 3) _ eq_refl HD
        (T_Var G 0 TyW2 eq_refl eq_refl) (T_Var G 1 TyTwo eq_refl eq_refl) (T_Var G 3 (TyProd TyW2 TyW2) eq_refl eq_refl) dup_bits_step_unfold_B). }
    eapply nd_trans; [exact Hu1 |].
    eapply nd_trans; [| apply nd_sym; [prove_ht | prove_ht | exact Hu2]].
    apply nd_cong_cons; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | prove_ht | apply ND_EqRefl; [exact HD | prove_ht] |].
    apply nd_cong_cons; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | prove_ht | apply ND_EqRefl; [exact HD | prove_ht] | exact Hih_eq].
Qed.

Lemma dup_bits_cons :
  fp_prv __fp [TyTwo; TyW2]
    (FmEq TyW2 (dup_bits (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCons TyTwo (TmVar 0) (TmCons TyTwo (TmVar 0) (dup_bits (TmVar 1))))).
Proof.
  simpl. apply ipv_to_prv.
  set (G := [TyTwo; TyW2]).
  set (w := TmCons TyTwo (TmVar 0) (TmVar 1)).
  assert (Hdbw : has_type G (dup_bound w) (TyProd TyW2 TyW2)) by (unfold dup_bound; prove_ht).
  assert (Hdbt : has_type G (dup_bound (TmVar 1)) (TyProd TyW2 TyW2)) by (unfold dup_bound; prove_ht).
  assert (Hprec_t : muIPV_nd G [] (FmPrec (dup_bound (TmVar 1)) (dup_bound w))).
  { apply norm_dup_bound_cons_le; [reflexivity | constructor | prove_ht | prove_ht]. }
  assert (Hprec_w : muIPV_nd G [] (FmPrec (dup_bound w) (dup_bound w))).
  { apply sub_refl_nd; [reflexivity | constructor | prove_ht]. }
  assert (Hnorm_rec : muIPV_nd G [] (FmPrec (dup_bits_aux (TmVar 1) (dup_bound w)) (dup_bound (TmVar 1)))).
  { eapply ND_ImpE; [| exact Hprec_t].
    exact (prv_inst2 G [] TyW2 (TyProd TyW2 TyW2) (TmVar 1) (dup_bound w) _ eq_refl (Forall_nil _) (T_Var G 1 TyW2 eq_refl eq_refl) Hdbw dup_bits_aux_norm). }
  assert (Hunf : muIPV_nd G []
    (FmEq TyW2 (dup_bits w) (TmCons TyTwo (TmVar 0) (TmCons TyTwo (TmVar 0) (dup_bits_aux (TmVar 1) (dup_bound w)))))).
  { unfold dup_bits. eapply ND_ImpE; [eapply ND_ImpE; [| exact Hprec_w] | exact Hnorm_rec].
    exact (prv_inst3 G [] TyW2 TyTwo (TyProd TyW2 TyW2) (TmVar 1) (TmVar 0) (dup_bound w) _ eq_refl (Forall_nil _)
      (T_Var G 1 TyW2 eq_refl eq_refl) (T_Var G 0 TyTwo eq_refl eq_refl) Hdbw dup_bits_step_unfold_B). }
  assert (Hirrel : muIPV_nd G [] (FmEq TyW2 (dup_bits_aux (TmVar 1) (dup_bound w)) (dup_bits (TmVar 1)))).
  { unfold dup_bits. eapply ND_ImpE; [| apply ND_AndI; [exact Hprec_t | apply sub_refl_nd; [reflexivity | constructor | prove_ht]]].
    exact (prv_inst3 G [] TyW2 (TyProd TyW2 TyW2) (TyProd TyW2 TyW2) (TmVar 1) (dup_bound w) (dup_bound (TmVar 1)) _ eq_refl (Forall_nil _)
      (T_Var G 1 TyW2 eq_refl eq_refl) Hdbw Hdbt dup_bits_aux_irrel). }
  eapply nd_trans; [exact Hunf |].
  apply nd_cong_cons; [reflexivity | constructor | prove_ht | prove_ht | prove_ht | prove_ht | apply ND_EqRefl; [constructor | prove_ht] |].
  apply nd_cong_cons; [reflexivity | constructor | prove_ht | prove_ht | prove_ht | prove_ht | apply ND_EqRefl; [constructor | prove_ht] | exact Hirrel].
Qed.

(* ========================================================================= *)
(* 8. Stage 3: false_run                                                     *)
(* ========================================================================= *)

Lemma htb_false_run : forall G b tau,
  wf_ctx G = true ->
  has_type (TyN1 :: G) (tm_shift b) tau ->
  has_type_branches G [TyN1] [TyW2]
    [TmIter FN1 TyW2 (TmVar 0) (tm_ren (up_ren S) false_run_step) (tm_shift b)].
Proof.
  intros G b tau Hwf Hb. apply TB_Cons; [| apply TB_Nil].
  assert (Hwf1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hwf]).
  change (tm_ren (up_ren S) false_run_step) with false_run_step.
  eapply T_Iter; [reflexivity | apply T_Var; [exact Hwf1 | reflexivity] | apply ht_false_run_step; exact Hwf1 | exact Hb].
Qed.

Lemma false_run_zero_cand_eq : forall G Delta b,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type (TyN1 :: G) (tm_shift b) (TyProd TyN1 (TyProd TyN1 TyN1)) ->
  muIPV_nd G Delta
    (FmEq TyW2
      (iter_step_cand FN1 TyW2 (TmInl TyOne TyN1 TmUnit) false_run_step b)
      (TmNil TyTwo)).
Proof.
  intros G Delta b Hwf HD Hb.
  assert (Hhtb : has_type_branches G [TyN1] [TyW2]
    [TmIter FN1 TyW2 (TmVar 0) (tm_ren (up_ren S) false_run_step) (tm_shift b)]).
  { apply htb_false_run; assumption. }
  assert (Hmap_one : muIPV_nd G Delta
    (FmEq TyOne (TmMap TyOne TmUnit [TmIter FN1 TyW2 (TmVar 0) (tm_ren (up_ren S) false_run_step) (tm_shift b)]) TmUnit)).
  { apply nd_ax; [exact HD |].
    eapply (ax_d5_one G [TyN1] [TyW2]); [exact Hwf | reflexivity | reflexivity | reflexivity | exact Hhtb]. }
  assert (Hmap_inl : muIPV_nd G Delta
    (FmEq (TySum TyOne TyW2)
      (TmMap FN1 (TmInl TyOne TyN1 TmUnit)
        [TmIter FN1 TyW2 (TmVar 0) (tm_ren (up_ren S) false_run_step) (tm_shift b)])
      (TmInl TyOne TyW2 TmUnit))).
  { eapply nd_trans.
    - apply nd_ax; [exact HD |].
      eapply (ax_d5_sum_inl G TyOne (TyVar 0) [TyN1] [TyW2]);
        [exact Hwf | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | apply T_Unit; exact Hwf].
    - apply nd_cong_inl_n1_w2; [exact Hwf | exact HD | | apply T_Unit; exact Hwf | exact Hmap_one].
      eapply T_Map with (alphas := [TyN1]) (betas := [TyW2]);
        [exact Hwf | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Unit; exact Hwf | exact Hhtb]. }
  eapply nd_trans.
  - change (iter_step_cand FN1 TyW2 (TmInl TyOne TyN1 TmUnit) false_run_step b) with
      (TmCase (TmMap FN1 (TmInl TyOne TyN1 TmUnit)
        [TmIter FN1 TyW2 (TmVar 0) (tm_ren (up_ren S) false_run_step) (tm_shift b)])
        (TmNil TyTwo)
        (TmCons TyTwo TmFF (TmVar 0))).
    eapply ND_ImpE; [| exact Hmap_inl].
    refine (prv_inst2 G Delta (TySum TyOne TyW2) (TySum TyOne TyW2) _ _ _ Hwf HD _ _ cong_case_fr_prv).
    + eapply T_Map with (alphas := [TyN1]) (betas := [TyW2]);
        [exact Hwf | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Inl; [reflexivity | apply T_Unit; exact Hwf] | exact Hhtb].
    + apply T_Inl; [reflexivity | apply T_Unit; exact Hwf].
  - apply nd_ax; [exact HD |].
    change (TmNil TyTwo) with (tm_subst0 TmUnit (TmNil TyTwo)).
    apply Ax_D3_BetaL; [reflexivity | apply T_Unit; exact Hwf | prove_ht; apply wf_ctx_cons; [reflexivity | exact Hwf] |].
    assert (Hwf2 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hwf]).
    apply ht_cons_w2; [apply ht_ff; exact Hwf2 | apply T_Var; [exact Hwf2 | reflexivity]].
Qed.

Lemma false_run_zero_aux_B :
  muIPV_prv [TyProd TyN1 (TyProd TyN1 TyN1)]
    (FmImp (FmPrec (fr_bound TmZeroN1) (TmVar 0))
      (FmEq TyW2 (false_run_aux TmZeroN1 (TmVar 0)) (TmNil TyTwo))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |].
  set (G := [TyProd TyN1 (TyProd TyN1 TyN1)]).
  set (D := [FmPrec (fr_bound TmZeroN1) (TmVar 0)]).
  set (cand := iter_step_cand FN1 TyW2 (TmInl TyOne TyN1 TmUnit) false_run_step (TmVar 0)).
  assert (HD : Forall (wf_fm G) D) by prove_wf.
  assert (Hcand : muIPV_nd G D (FmEq TyW2 cand (TmNil TyTwo))).
  { apply false_run_zero_cand_eq; [reflexivity | exact HD | apply T_Var; [reflexivity | reflexivity]]. }
  assert (Hhtc : has_type G cand TyW2).
  { unfold cand. eapply T_Case.
    - eapply T_Map with (alphas := [TyN1]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Inl; [reflexivity | apply T_Unit; reflexivity] |].
      apply htb_false_run; [reflexivity | apply T_Var; [reflexivity | reflexivity]].
    - prove_ht.
    - apply ht_cons_w2; [apply ht_ff; reflexivity | apply T_Var; [reflexivity | reflexivity]]. }
  assert (Hle_nil_fb : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (fr_bound TmZeroN1)))).
  { eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply (norm_ZeroN1_eq_Nil_nd G D TyTwo eq_refl eq_refl HD) |].
    eapply nd_sub_rw_r; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply nd_ax; [exact HD | unfold fr_bound; apply ax_norm_pair; prove_ht]] |].
    apply nd_sub_succ_r; [exact HD | prove_ht | prove_ht | apply nd_le_add_r; [reflexivity | exact HD | prove_ht | prove_ht]]. }
  assert (Hguard : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 0)))).
  { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht | | apply nd_hyp; [reflexivity | exact HD | solve_in]].
    eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | | exact Hle_nil_fb].
    apply nd_sym; [prove_ht | prove_ht | apply nd_cong_norm_w2; [reflexivity | exact HD | exact Hhtc | prove_ht | exact Hcand]]. }
  eapply nd_trans.
  - unfold false_run_aux.
    change TmZeroN1 with (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) at 1.
    eapply ND_ImpE; [| exact Hguard].
    apply nd_ax; [exact HD |].
    eapply (ax_i1 G FN1 TyW2 (TyProd TyN1 (TyProd TyN1 TyN1)) (TmInl TyOne TyN1 TmUnit) false_run_step (TmVar 0));
      [reflexivity | reflexivity | apply T_Inl; [reflexivity | apply T_Unit; reflexivity] | apply ht_false_run_step; reflexivity | prove_ht].
  - exact Hcand.
Qed.

Lemma false_run_zero : fp_prv __fp [] (FmEq TyW2 (false_run TmZeroN1) (TmNil TyTwo)).
Proof.
  simpl. apply ipv_to_prv.
  eapply ND_ImpE.
  - exact (prv_inst1 [] [] (TyProd TyN1 (TyProd TyN1 TyN1)) (fr_bound TmZeroN1) _ eq_refl (Forall_nil _)
      (T_Pair _ _ _ _ _ (ht_zero [] eq_refl) (T_Pair _ _ _ _ _ (ht_zero [] eq_refl) (ht_zero [] eq_refl))) false_run_zero_aux_B).
  - apply sub_refl_nd; [reflexivity | constructor | prove_ht].
Qed.

Lemma false_run_succ_cand_eq :
  muIPV_prv [TyN1; TyProd TyN1 (TyProd TyN1 TyN1)]
    (FmEq TyW2
      (iter_step_cand FN1 TyW2 (TmInr TyOne TyN1 (TmVar 0)) false_run_step (TmVar 1))
      (TmCons TyTwo TmFF (false_run_aux (TmVar 0) (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyProd TyN1 (TyProd TyN1 TyN1)]).
  set (br := TmIter FN1 TyW2 (TmVar 0) (tm_ren (up_ren S) false_run_step) (tm_shift (TmVar 1))).
  assert (Hhtb : has_type_branches G [TyN1] [TyW2] [br]).
  { apply htb_false_run; [reflexivity | apply T_Var; [reflexivity | reflexivity]]. }
  assert (Hmap_var : muIPV_nd G [] (FmEq TyW2 (TmMap (TyVar 0) (TmVar 0) [br]) (false_run_aux (TmVar 0) (TmVar 1)))).
  { change (false_run_aux (TmVar 0) (TmVar 1)) with (tm_subst0 (TmVar 0) br).
    apply nd_ax; [constructor |].
    eapply (ax_d5_var G [TyN1] [TyW2] [br] 0 TyN1 TyW2 br (TmVar 0));
      [reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | reflexivity | reflexivity | reflexivity | prove_ht]. }
  assert (Hmap_inr : muIPV_nd G []
    (FmEq (TySum TyOne TyW2)
      (TmMap FN1 (TmInr TyOne TyN1 (TmVar 0)) [br])
      (TmInr TyOne TyW2 (false_run_aux (TmVar 0) (TmVar 1))))).
  { eapply nd_trans.
    - apply nd_ax; [constructor |].
      eapply (ax_d5_sum_inr G TyOne (TyVar 0) [TyN1] [TyW2] [br] (TmVar 0));
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact Hhtb | prove_ht].
    - apply nd_cong_inr_n1_w2; [reflexivity | constructor | | prove_ht | exact Hmap_var].
      eapply T_Map with (alphas := [TyN1]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | prove_ht | exact Hhtb]. }
  eapply nd_trans.
  - change (iter_step_cand FN1 TyW2 (TmInr TyOne TyN1 (TmVar 0)) false_run_step (TmVar 1)) with
      (TmCase (TmMap FN1 (TmInr TyOne TyN1 (TmVar 0)) [br]) (TmNil TyTwo) (TmCons TyTwo TmFF (TmVar 0))).
    eapply ND_ImpE; [| exact Hmap_inr].
    refine (prv_inst2 G [] (TySum TyOne TyW2) (TySum TyOne TyW2) _ _ _ eq_refl (Forall_nil _) _ _ cong_case_fr_prv).
    + eapply T_Map with (alphas := [TyN1]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Inr; [reflexivity | prove_ht] | exact Hhtb].
    + apply T_Inr; [reflexivity | prove_ht].
  - apply nd_ax; [constructor |].
    change (TmCons TyTwo TmFF (false_run_aux (TmVar 0) (TmVar 1))) with
      (tm_subst0 (false_run_aux (TmVar 0) (TmVar 1)) (TmCons TyTwo TmFF (TmVar 0))).
    apply Ax_D3_BetaR; [reflexivity | prove_ht | prove_ht | apply ht_cons_w2; prove_ht].
Qed.

Lemma norm_fr_bound_succ_eq : forall G Delta m,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muIPV_nd G Delta
    (FmEq TyN1
      (TmNorm (fr_bound (TmSucc m)))
      (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm (fr_bound m))))))))).
Proof.
  intros G Delta m Hwf HD Hm.
  assert (Hp2 : muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmPair (TmSucc m) (TmSucc m)))
      (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm (TmPair m m)))))))).
  { eapply nd_trans; [apply nd_ax; [exact HD | apply ax_norm_pair; apply ht_succ; exact Hm] |].
    eapply nd_trans; [| apply nd_sym; [prove_ht | prove_ht |
      do 4 (apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |]);
      apply nd_ax; [exact HD | apply ax_norm_pair; exact Hm]]].
    apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |].
    eapply nd_trans; [apply nd_cong_add; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht | prove_ht |
      apply norm_Succ_eq_nd; [exact HD | exact Hm] | apply norm_Succ_eq_nd; [exact HD | exact Hm]] |].
    eapply nd_trans; [apply add2_succ_l; [exact Hwf | exact HD | prove_ht | prove_ht] |].
    do 2 (apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |]).
    apply add2_succ_r; [exact Hwf | exact HD | prove_ht | prove_ht]. }
  unfold fr_bound.
  eapply nd_trans; [apply nd_ax; [exact HD | apply ax_norm_pair; [apply ht_succ; exact Hm | apply T_Pair; apply ht_succ; exact Hm]] |].
  eapply nd_trans; [| apply nd_sym; [prove_ht | prove_ht |
    do 6 (apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |]);
    apply nd_ax; [exact HD | apply ax_norm_pair; [exact Hm | apply T_Pair; exact Hm]]]].
  apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |].
  eapply nd_trans; [apply nd_cong_add; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht | prove_ht |
    apply norm_Succ_eq_nd; [exact HD | exact Hm] | exact Hp2] |].
  eapply nd_trans; [apply add2_succ_l; [exact Hwf | exact HD | prove_ht | prove_ht] |].
  do 2 (apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |]).
  apply add4_succ_r; [exact Hwf | exact HD | prove_ht | prove_ht].
Qed.

Lemma norm_fr_bound_succ_le : forall G Delta m,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (fr_bound m)) (TmNorm (fr_bound (TmSucc m)))).
Proof.
  intros G Delta m Hwf HD Hm.
  eapply nd_sub_rw_r; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht |
    apply nd_sym; [prove_ht | prove_ht | apply norm_fr_bound_succ_eq; assumption] |].
  do 6 (apply nd_sub_succ_r; [exact HD | prove_ht | prove_ht |]).
  apply sub_refl_nd; [reflexivity | exact HD | prove_ht].
Qed.

Lemma fr_norm_5_lhs : forall G Delta x,
  wf_ctx G = true -> Forall (wf_fm G) Delta -> has_type G x TyW2 ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmCons TyTwo TmFF x)) (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm x))))))).
Proof.
  intros G Delta x Hwf HD Hx.
  eapply nd_trans; [apply norm_Cons_eq_nd; [exact HD | apply ht_ff; exact Hwf | exact Hx] |].
  do 3 (apply nd_cong_succ; [exact Hwf | exact HD | prove_ht | prove_ht |]).
  eapply nd_trans; [apply nd_cong_add; [exact Hwf | exact HD | prove_ht | prove_ht | prove_ht | prove_ht |
    apply nd_norm_bit_eq2; [exact Hwf | exact HD | apply ht_ff; exact Hwf] | apply ND_EqRefl; [exact HD | prove_ht]] |].
  apply add2_eq_succ2; [exact Hwf | exact HD | prove_ht].
Qed.

Lemma false_run_step_unfold_B :
  muIPV_prv [TyN1; TyProd TyN1 (TyProd TyN1 TyN1)]
    (FmImp
      (FmPrec (fr_bound (TmSucc (TmVar 0))) (TmVar 1))
      (FmImp
        (FmPrec (false_run_aux (TmVar 0) (TmVar 1)) (fr_bound (TmVar 0)))
        (FmEq TyW2
          (false_run_aux (TmSucc (TmVar 0)) (TmVar 1))
          (TmCons TyTwo TmFF (false_run_aux (TmVar 0) (TmVar 1)))))).
Proof.
  apply ipv_to_prv, ND_ImpI; [prove_wf |]; apply ND_ImpI; [prove_wf |].
  set (G := [TyN1; TyProd TyN1 (TyProd TyN1 TyN1)]).
  set (D := [FmPrec (false_run_aux (TmVar 0) (TmVar 1)) (fr_bound (TmVar 0));
             FmPrec (fr_bound (TmSucc (TmVar 0))) (TmVar 1)]).
  set (cand := iter_step_cand FN1 TyW2 (TmInr TyOne TyN1 (TmVar 0)) false_run_step (TmVar 1)).
  assert (HD : Forall (wf_fm G) D) by prove_wf.
  assert (Hcand : muIPV_nd G D (FmEq TyW2 cand (TmCons TyTwo TmFF (false_run_aux (TmVar 0) (TmVar 1))))).
  { apply nd_nil; [exact HD | apply prv_to_ipv; [constructor | exact false_run_succ_cand_eq]]. }
  assert (Hhtc : has_type G cand TyW2).
  { unfold cand. eapply T_Case.
    - eapply T_Map with (alphas := [TyN1]) (betas := [TyW2]);
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | apply T_Inr; [reflexivity | prove_ht] |].
      apply htb_false_run; [reflexivity | apply T_Var; [reflexivity | reflexivity]].
    - prove_ht.
    - apply ht_cons_w2; [apply ht_ff; reflexivity | apply T_Var; [reflexivity | reflexivity]]. }
  assert (Hncand : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (fr_bound (TmSucc (TmVar 0)))))).
  { eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply nd_cong_norm_w2; [reflexivity | exact HD | exact Hhtc | prove_ht | exact Hcand]] |].
    eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply fr_norm_5_lhs; [reflexivity | exact HD | prove_ht]] |].
    eapply nd_sub_rw_r; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply norm_fr_bound_succ_eq; [reflexivity | exact HD | prove_ht]] |].
    do 5 (apply nd_succ_sub_mono; [exact HD | prove_ht | prove_ht |]).
    apply nd_sub_succ_r; [exact HD | prove_ht | prove_ht |].
    apply nd_hyp; [reflexivity | exact HD | solve_in]. }
  assert (Hguard : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 1)))).
  { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht | exact Hncand | apply nd_hyp; [reflexivity | exact HD | solve_in]]. }
  eapply nd_trans.
  - unfold false_run_aux.
    change (TmSucc (TmVar 0)) with (TmIn FN1 (TmInr TyOne TyN1 (TmVar 0))) at 1.
    eapply ND_ImpE; [| exact Hguard].
    apply nd_ax; [exact HD |].
    eapply (ax_i1 G FN1 TyW2 (TyProd TyN1 (TyProd TyN1 TyN1)) (TmInr TyOne TyN1 (TmVar 0)) false_run_step (TmVar 1));
      [reflexivity | reflexivity | apply T_Inr; [reflexivity | prove_ht] | apply ht_false_run_step; reflexivity | prove_ht].
  - exact Hcand.
Qed.

Lemma false_run_aux_norm :
  muIPV_prv [TyN1; TyProd TyN1 (TyProd TyN1 TyN1)]
    (FmImp (FmPrec (fr_bound (TmVar 0)) (TmVar 1))
      (FmPrec (false_run_aux (TmVar 0) (TmVar 1)) (fr_bound (TmVar 0)))).
Proof.
  apply n1_ind_apply; [prove_wf | unfold FmPrec; repeat constructor | |].
  - simpl_subst. apply ND_ImpI; [prove_wf |].
    set (G := [TyProd TyN1 (TyProd TyN1 TyN1)]).
    set (D := [FmPrec (fr_bound TmZeroN1) (TmVar 0)]).
    assert (HD : Forall (wf_fm G) D) by prove_wf.
    assert (Hu : muIPV_nd G D (FmEq TyW2 (false_run_aux TmZeroN1 (TmVar 0)) (TmNil TyTwo))).
    { eapply ND_ImpE; [| apply nd_hyp; [reflexivity | exact HD | solve_in]].
      exact (prv_inst1 G D (TyProd TyN1 (TyProd TyN1 TyN1)) (TmVar 0) _ eq_refl HD (T_Var G 0 (TyProd TyN1 (TyProd TyN1 TyN1)) eq_refl eq_refl) false_run_zero_aux_B). }
    eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply nd_cong_norm_w2; [reflexivity | exact HD | prove_ht | prove_ht | exact Hu]] |].
    eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply (norm_ZeroN1_eq_Nil_nd G D TyTwo eq_refl eq_refl HD) |].
    eapply nd_sub_rw_r; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply nd_ax; [exact HD | unfold fr_bound; apply ax_norm_pair; prove_ht]] |].
    apply nd_sub_succ_r; [exact HD | prove_ht | prove_ht | apply nd_le_add_r; [reflexivity | exact HD | prove_ht | prove_ht]].
  - simpl_subst. apply ND_ImpI; [prove_wf |].
    set (G := [TyN1; TyProd TyN1 (TyProd TyN1 TyN1)]).
    set (ih := FmImp (FmPrec (fr_bound (TmVar 0)) (TmVar 1)) (FmPrec (false_run_aux (TmVar 0) (TmVar 1)) (fr_bound (TmVar 0)))).
    set (D := [FmPrec (fr_bound (TmSucc (TmVar 0))) (TmVar 1); ih]).
    assert (HD : Forall (wf_fm G) D) by prove_wf.
    assert (Hpt : muIPV_nd G D (FmPrec (fr_bound (TmVar 0)) (TmVar 1))).
    { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht |
        apply norm_fr_bound_succ_le; [reflexivity | exact HD | prove_ht] |
        apply nd_hyp; [reflexivity | exact HD | solve_in]]. }
    assert (Hih_le : muIPV_nd G D (FmPrec (false_run_aux (TmVar 0) (TmVar 1)) (fr_bound (TmVar 0)))).
    { eapply ND_ImpE; [apply nd_hyp; [reflexivity | exact HD | solve_in] | exact Hpt]. }
    assert (Hu : muIPV_nd G D
      (FmEq TyW2 (false_run_aux (TmSucc (TmVar 0)) (TmVar 1)) (TmCons TyTwo TmFF (false_run_aux (TmVar 0) (TmVar 1))))).
    { eapply ND_ImpE; [eapply ND_ImpE; [| apply nd_hyp; [reflexivity | exact HD | solve_in]] | exact Hih_le].
      apply nd_nil; [exact HD | apply prv_to_ipv; [constructor | exact false_run_step_unfold_B]]. }
    eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply nd_cong_norm_w2; [reflexivity | exact HD | prove_ht | prove_ht | exact Hu]] |].
    eapply nd_sub_rw_l; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply fr_norm_5_lhs; [reflexivity | exact HD | prove_ht]] |].
    eapply nd_sub_rw_r; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht |
      apply nd_sym; [prove_ht | prove_ht | apply norm_fr_bound_succ_eq; [reflexivity | exact HD | prove_ht]] |].
    do 5 (apply nd_succ_sub_mono; [exact HD | prove_ht | prove_ht |]).
    apply nd_sub_succ_r; [exact HD | prove_ht | prove_ht | exact Hih_le].
Qed.

Lemma false_run_aux_irrel :
  muIPV_prv [TyN1; TyProd TyN1 (TyProd TyN1 TyN1); TyProd TyN1 (TyProd TyN1 TyN1)]
    (FmImp (FmAnd (FmPrec (fr_bound (TmVar 0)) (TmVar 1)) (FmPrec (fr_bound (TmVar 0)) (TmVar 2)))
      (FmEq TyW2 (false_run_aux (TmVar 0) (TmVar 1)) (false_run_aux (TmVar 0) (TmVar 2)))).
Proof.
  apply n1_ind_apply; [prove_wf | unfold FmPrec; repeat constructor | |].
  - simpl_subst. apply ND_ImpI; [prove_wf |].
    set (G := [TyProd TyN1 (TyProd TyN1 TyN1); TyProd TyN1 (TyProd TyN1 TyN1)]).
    set (D := [FmAnd (FmPrec (fr_bound TmZeroN1) (TmVar 0)) (FmPrec (fr_bound TmZeroN1) (TmVar 1))]).
    assert (HD : Forall (wf_fm G) D) by prove_wf.
    assert (H1 : muIPV_nd G D (FmEq TyW2 (false_run_aux TmZeroN1 (TmVar 0)) (TmNil TyTwo))).
    { eapply ND_ImpE; [| eapply ND_AndE1; apply nd_hyp; [reflexivity | exact HD | solve_in]].
      exact (prv_inst1 G D (TyProd TyN1 (TyProd TyN1 TyN1)) (TmVar 0) _ eq_refl HD (T_Var G 0 (TyProd TyN1 (TyProd TyN1 TyN1)) eq_refl eq_refl) false_run_zero_aux_B). }
    assert (H2 : muIPV_nd G D (FmEq TyW2 (false_run_aux TmZeroN1 (TmVar 1)) (TmNil TyTwo))).
    { eapply ND_ImpE; [| eapply ND_AndE2; apply nd_hyp; [reflexivity | exact HD | solve_in]].
      exact (prv_inst1 G D (TyProd TyN1 (TyProd TyN1 TyN1)) (TmVar 1) _ eq_refl HD (T_Var G 1 (TyProd TyN1 (TyProd TyN1 TyN1)) eq_refl eq_refl) false_run_zero_aux_B). }
    eapply nd_trans; [exact H1 | apply nd_sym; [prove_ht | prove_ht | exact H2]].
  - simpl_subst. apply ND_ImpI; [prove_wf |].
    set (G := [TyN1; TyProd TyN1 (TyProd TyN1 TyN1); TyProd TyN1 (TyProd TyN1 TyN1)]).
    set (ih := FmImp (FmAnd (FmPrec (fr_bound (TmVar 0)) (TmVar 1)) (FmPrec (fr_bound (TmVar 0)) (TmVar 2)))
                 (FmEq TyW2 (false_run_aux (TmVar 0) (TmVar 1)) (false_run_aux (TmVar 0) (TmVar 2)))).
    set (D := [FmAnd (FmPrec (fr_bound (TmSucc (TmVar 0))) (TmVar 1)) (FmPrec (fr_bound (TmSucc (TmVar 0))) (TmVar 2)); ih]).
    assert (HD : Forall (wf_fm G) D) by prove_wf.
    assert (Hp1 : muIPV_nd G D (FmPrec (fr_bound (TmSucc (TmVar 0))) (TmVar 1))).
    { eapply ND_AndE1; apply nd_hyp; [reflexivity | exact HD | solve_in]. }
    assert (Hp2 : muIPV_nd G D (FmPrec (fr_bound (TmSucc (TmVar 0))) (TmVar 2))).
    { eapply ND_AndE2; apply nd_hyp; [reflexivity | exact HD | solve_in]. }
    assert (Hpt1 : muIPV_nd G D (FmPrec (fr_bound (TmVar 0)) (TmVar 1))).
    { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht | apply norm_fr_bound_succ_le; [reflexivity | exact HD | prove_ht] | exact Hp1]. }
    assert (Hpt2 : muIPV_nd G D (FmPrec (fr_bound (TmVar 0)) (TmVar 2))).
    { eapply nd_sub_trans; [exact HD | prove_ht | prove_ht | prove_ht | apply norm_fr_bound_succ_le; [reflexivity | exact HD | prove_ht] | exact Hp2]. }
    assert (Hih_eq : muIPV_nd G D (FmEq TyW2 (false_run_aux (TmVar 0) (TmVar 1)) (false_run_aux (TmVar 0) (TmVar 2)))).
    { eapply ND_ImpE; [apply nd_hyp; [reflexivity | exact HD | solve_in] | apply ND_AndI; [exact Hpt1 | exact Hpt2]]. }
    assert (Hn1 : muIPV_nd G D (FmPrec (false_run_aux (TmVar 0) (TmVar 1)) (fr_bound (TmVar 0)))).
    { eapply ND_ImpE; [| exact Hpt1].
      exact (prv_inst2 G D TyN1 (TyProd TyN1 (TyProd TyN1 TyN1)) (TmVar 0) (TmVar 1) _ eq_refl HD
        (T_Var G 0 TyN1 eq_refl eq_refl) (T_Var G 1 (TyProd TyN1 (TyProd TyN1 TyN1)) eq_refl eq_refl) false_run_aux_norm). }
    assert (Hn2 : muIPV_nd G D (FmPrec (false_run_aux (TmVar 0) (TmVar 2)) (fr_bound (TmVar 0)))).
    { eapply ND_ImpE; [| exact Hpt2].
      exact (prv_inst2 G D TyN1 (TyProd TyN1 (TyProd TyN1 TyN1)) (TmVar 0) (TmVar 2) _ eq_refl HD
        (T_Var G 0 TyN1 eq_refl eq_refl) (T_Var G 2 (TyProd TyN1 (TyProd TyN1 TyN1)) eq_refl eq_refl) false_run_aux_norm). }
    assert (Hu1 : muIPV_nd G D (FmEq TyW2 (false_run_aux (TmSucc (TmVar 0)) (TmVar 1)) (TmCons TyTwo TmFF (false_run_aux (TmVar 0) (TmVar 1))))).
    { eapply ND_ImpE; [eapply ND_ImpE; [| exact Hp1] | exact Hn1].
      exact (prv_inst2 G D TyN1 (TyProd TyN1 (TyProd TyN1 TyN1)) (TmVar 0) (TmVar 1) _ eq_refl HD
        (T_Var G 0 TyN1 eq_refl eq_refl) (T_Var G 1 (TyProd TyN1 (TyProd TyN1 TyN1)) eq_refl eq_refl) false_run_step_unfold_B). }
    assert (Hu2 : muIPV_nd G D (FmEq TyW2 (false_run_aux (TmSucc (TmVar 0)) (TmVar 2)) (TmCons TyTwo TmFF (false_run_aux (TmVar 0) (TmVar 2))))).
    { eapply ND_ImpE; [eapply ND_ImpE; [| exact Hp2] | exact Hn2].
      exact (prv_inst2 G D TyN1 (TyProd TyN1 (TyProd TyN1 TyN1)) (TmVar 0) (TmVar 2) _ eq_refl HD
        (T_Var G 0 TyN1 eq_refl eq_refl) (T_Var G 2 (TyProd TyN1 (TyProd TyN1 TyN1)) eq_refl eq_refl) false_run_step_unfold_B). }
    eapply nd_trans; [exact Hu1 |].
    eapply nd_trans; [| apply nd_sym; [prove_ht | prove_ht | exact Hu2]].
    apply nd_cong_cons; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | prove_ht | apply ND_EqRefl; [exact HD | prove_ht] | exact Hih_eq].
Qed.

Lemma false_run_succ :
  fp_prv __fp [TyN1] (FmEq TyW2 (false_run (TmSucc (TmVar 0))) (TmCons TyTwo TmFF (false_run (TmVar 0)))).
Proof.
  simpl. apply ipv_to_prv.
  set (G := [TyN1]).
  set (n := TmSucc (TmVar 0)).
  assert (Hfb_sn : has_type G (fr_bound n) (TyProd TyN1 (TyProd TyN1 TyN1))) by (unfold fr_bound, n; prove_ht).
  assert (Hfb_m : has_type G (fr_bound (TmVar 0)) (TyProd TyN1 (TyProd TyN1 TyN1))) by (unfold fr_bound; prove_ht).
  assert (Hprec_m : muIPV_nd G [] (FmPrec (fr_bound (TmVar 0)) (fr_bound n))).
  { unfold n. apply norm_fr_bound_succ_le; [reflexivity | constructor | prove_ht]. }
  assert (Hprec_sn : muIPV_nd G [] (FmPrec (fr_bound n) (fr_bound n))).
  { apply sub_refl_nd; [reflexivity | constructor | prove_ht]. }
  assert (Hnorm_rec : muIPV_nd G [] (FmPrec (false_run_aux (TmVar 0) (fr_bound n)) (fr_bound (TmVar 0)))).
  { eapply ND_ImpE; [| exact Hprec_m].
    exact (prv_inst2 G [] TyN1 (TyProd TyN1 (TyProd TyN1 TyN1)) (TmVar 0) (fr_bound n) _ eq_refl (Forall_nil _)
      (T_Var G 0 TyN1 eq_refl eq_refl) Hfb_sn false_run_aux_norm). }
  assert (Hunf : muIPV_nd G [] (FmEq TyW2 (false_run n) (TmCons TyTwo TmFF (false_run_aux (TmVar 0) (fr_bound n))))).
  { unfold false_run. eapply ND_ImpE; [eapply ND_ImpE; [| exact Hprec_sn] | exact Hnorm_rec].
    exact (prv_inst2 G [] TyN1 (TyProd TyN1 (TyProd TyN1 TyN1)) (TmVar 0) (fr_bound n) _ eq_refl (Forall_nil _)
      (T_Var G 0 TyN1 eq_refl eq_refl) Hfb_sn false_run_step_unfold_B). }
  assert (Hirrel : muIPV_nd G [] (FmEq TyW2 (false_run_aux (TmVar 0) (fr_bound n)) (false_run (TmVar 0)))).
  { unfold false_run. eapply ND_ImpE; [| apply ND_AndI; [exact Hprec_m | apply sub_refl_nd; [reflexivity | constructor | prove_ht]]].
    exact (prv_inst3 G [] TyN1 (TyProd TyN1 (TyProd TyN1 TyN1)) (TyProd TyN1 (TyProd TyN1 TyN1)) (TmVar 0) (fr_bound n) (fr_bound (TmVar 0)) _ eq_refl (Forall_nil _)
      (T_Var G 0 TyN1 eq_refl eq_refl) Hfb_sn Hfb_m false_run_aux_irrel). }
  eapply nd_trans; [exact Hunf |].
  apply nd_cong_cons; [reflexivity | constructor | prove_ht | prove_ht | prove_ht | prove_ht | apply ND_EqRefl; [constructor | prove_ht] | exact Hirrel].
Qed.

(* ========================================================================= *)
(* 9. Target Composition Theorem: d3_comp                                    *)
(* ========================================================================= *)

Lemma d3_comp :
  fp_prv __fp [TyN1]
    (FmEq TyW2
      (dup_bits (neg_bits (false_run (TmVar 0))))
      (neg_bits (false_run (TmAdd (TmVar 0) (TmVar 0))))).
Proof.
  simpl. apply n1_ind_apply; [prove_wf | repeat constructor | |].
  - simpl_subst.
    assert (Hl : muIPV_nd [] [] (FmEq TyW2 (dup_bits (neg_bits (false_run TmZeroN1))) (TmNil TyTwo))).
    { eapply nd_trans; [apply nd_cong_dup_bits; [reflexivity | constructor | prove_ht | prove_ht |
        apply nd_cong_neg_bits; [reflexivity | constructor | prove_ht | prove_ht |
          apply prv_to_ipv; [constructor | exact false_run_zero]]] |].
      eapply nd_trans; [apply nd_cong_dup_bits; [reflexivity | constructor | prove_ht | prove_ht |
        apply prv_to_ipv; [constructor | exact neg_bits_nil]] |].
      apply prv_to_ipv; [constructor | exact dup_bits_nil]. }
    assert (Hr : muIPV_nd [] [] (FmEq TyW2 (neg_bits (false_run (TmAdd TmZeroN1 TmZeroN1))) (TmNil TyTwo))).
    { eapply nd_trans; [apply nd_cong_neg_bits; [reflexivity | constructor | prove_ht | prove_ht |
        apply nd_cong_false_run; [reflexivity | constructor | prove_ht | prove_ht |
          apply nd_ax; [constructor | apply ax_add_zero_l; prove_ht]]] |].
      eapply nd_trans; [apply nd_cong_neg_bits; [reflexivity | constructor | prove_ht | prove_ht |
        apply prv_to_ipv; [constructor | exact false_run_zero]] |].
      apply prv_to_ipv; [constructor | exact neg_bits_nil]. }
    eapply nd_trans; [exact Hl | apply nd_sym; [prove_ht | prove_ht | exact Hr]].
  - simpl_subst.
    set (G := [TyN1]).
    set (m := TmVar 0).
    set (ih := FmEq TyW2 (dup_bits (neg_bits (false_run m))) (neg_bits (false_run (TmAdd m m)))).
    set (D := [ih]).
    assert (HD : Forall (wf_fm G) D) by prove_wf.
    assert (Hih : muIPV_nd G D ih) by (apply nd_hyp; [reflexivity | exact HD | solve_in]).
    assert (Hflip : muIPV_nd G D (FmEq TyTwo (TmCase TmFF TmTT TmFF) TmTT)).
    { apply nd_ax; [exact HD |].
      change TmTT with (tm_subst0 TmUnit TmTT).
      apply Ax_D3_BetaL; [reflexivity | prove_ht | prove_ht | prove_ht]. }
    assert (Hfr_sn : muIPV_nd G D (FmEq TyW2 (false_run (TmSucc m)) (TmCons TyTwo TmFF (false_run m)))).
    { apply prv_to_ipv; [exact HD | exact false_run_succ]. }
    assert (Hneg_ff : forall t, has_type G t TyW2 ->
      muIPV_nd G D (FmEq TyW2 (neg_bits (TmCons TyTwo TmFF t)) (TmCons TyTwo TmTT (neg_bits t)))).
    { intros t Ht.
      eapply nd_trans.
      - exact (prv_inst2 G D TyTwo TyW2 TmFF t _ eq_refl HD (ht_ff G eq_refl) Ht neg_bits_cons).
      - apply nd_cong_cons; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | prove_ht | exact Hflip | apply ND_EqRefl; [exact HD | prove_ht]]. }
    assert (Hl : muIPV_nd G D
      (FmEq TyW2 (dup_bits (neg_bits (false_run (TmSucc m))))
        (TmCons TyTwo TmTT (TmCons TyTwo TmTT (neg_bits (false_run (TmAdd m m))))))).
    { eapply nd_trans; [apply nd_cong_dup_bits; [reflexivity | exact HD | prove_ht | prove_ht |
        apply nd_cong_neg_bits; [reflexivity | exact HD | prove_ht | prove_ht | exact Hfr_sn]] |].
      eapply nd_trans; [apply nd_cong_dup_bits; [reflexivity | exact HD | prove_ht | prove_ht |
        apply Hneg_ff; prove_ht] |].
      eapply nd_trans.
      - exact (prv_inst2 G D TyTwo TyW2 TmTT (neg_bits (false_run m)) _ eq_refl HD (ht_tt G eq_refl) (ltac:(prove_ht)) dup_bits_cons).
      - apply nd_cong_cons; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | prove_ht | apply ND_EqRefl; [exact HD | prove_ht] |].
        apply nd_cong_cons; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | prove_ht | apply ND_EqRefl; [exact HD | prove_ht] | exact Hih]. }
    assert (Hadd : muIPV_nd G D (FmEq TyN1 (TmAdd (TmSucc m) (TmSucc m)) (TmSucc (TmSucc (TmAdd m m))))).
    { eapply nd_trans; [apply nd_ax; [exact HD | apply ax_add_succ_l; prove_ht] |].
      apply nd_cong_succ; [reflexivity | exact HD | prove_ht | prove_ht |].
      apply nd_add_succ_r; [reflexivity | exact HD | prove_ht | prove_ht]. }
    assert (Hr : muIPV_nd G D
      (FmEq TyW2 (neg_bits (false_run (TmAdd (TmSucc m) (TmSucc m))))
        (TmCons TyTwo TmTT (TmCons TyTwo TmTT (neg_bits (false_run (TmAdd m m))))))).
    { eapply nd_trans; [apply nd_cong_neg_bits; [reflexivity | exact HD | prove_ht | prove_ht |
        apply nd_cong_false_run; [reflexivity | exact HD | prove_ht | prove_ht | exact Hadd]] |].
      eapply nd_trans; [apply nd_cong_neg_bits; [reflexivity | exact HD | prove_ht | prove_ht |
        exact (prv_inst1 G D TyN1 (TmSucc (TmAdd m m)) _ eq_refl HD (ltac:(prove_ht)) false_run_succ)] |].
      eapply nd_trans; [apply nd_cong_neg_bits; [reflexivity | exact HD | prove_ht | prove_ht |
        apply nd_cong_cons; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | prove_ht |
          apply ND_EqRefl; [exact HD | prove_ht] |
          exact (prv_inst1 G D TyN1 (TmAdd m m) _ eq_refl HD (ltac:(prove_ht)) false_run_succ)]] |].
      eapply nd_trans; [apply Hneg_ff; prove_ht |].
      apply nd_cong_cons; [reflexivity | exact HD | prove_ht | prove_ht | prove_ht | prove_ht |
        apply ND_EqRefl; [exact HD | prove_ht] | apply Hneg_ff; prove_ht]. }
    eapply nd_trans; [exact Hl | apply nd_sym; [prove_ht | prove_ht | exact Hr]].
Qed.
