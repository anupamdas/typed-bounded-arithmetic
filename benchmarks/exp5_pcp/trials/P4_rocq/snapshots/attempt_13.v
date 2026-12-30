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

(* ========================================================================= *)
(* Object-level term macros                                                  *)
(* ========================================================================= *)

Local Definition sum_vals_rbranch : tm :=
  TmAdd (TmFst (TmVar 0)) (TmSnd (TmVar 0)).

Local Definition sum_vals_step : tm :=
  TmCase (TmVar 0) TmZeroN1 sum_vals_rbranch.

Local Definition sum_vals_B (b vs : tm) : tm :=
  TmIter (FList TyN1) TyN1 vs sum_vals_step b.

Definition sum_vals (vs : tm) : tm :=
  TmIter (FList TyN1) TyN1 vs sum_vals_step vs.

Local Definition count_pos_rbranch : tm :=
  TmCase (TmOut (TmFst (TmVar 0)))
    (TmSnd (TmVar 1))
    (TmSucc (TmSnd (TmVar 1))).

Local Definition count_pos_step : tm :=
  TmCase (TmVar 0) TmZeroN1 count_pos_rbranch.

Local Definition count_pos_B (b vs : tm) : tm :=
  TmIter (FList TyN1) TyN1 vs count_pos_step b.

Definition count_pos (vs : tm) : tm :=
  TmIter (FList TyN1) TyN1 vs count_pos_step vs.

Local Definition sum_sq_rbranch : tm :=
  TmAdd (TmMul (TmFst (TmVar 0)) (TmFst (TmVar 0))) (TmSnd (TmVar 0)).

Local Definition sum_sq_step : tm :=
  TmCase (TmVar 0) TmZeroN1 sum_sq_rbranch.

Definition sum_sq_at (cap vs : tm) : tm :=
  TmIter (FList TyN1) TyN1 vs sum_sq_step cap.

Definition sum_sq_vals (vs : tm) : tm :=
  sum_sq_at (TmMul (sum_vals vs) (sum_vals vs)) vs.

(* Definitional substitution commutation sanity checks *)
Local Lemma check_subst_sum_vals : forall sub vs,
  tm_subst sub (sum_vals vs) = sum_vals (tm_subst sub vs).
Proof. reflexivity. Qed.

Local Lemma check_subst_count_pos : forall sub vs,
  tm_subst sub (count_pos vs) = count_pos (tm_subst sub vs).
Proof. reflexivity. Qed.

Local Lemma check_subst_sum_sq_at : forall sub cap vs,
  tm_subst sub (sum_sq_at cap vs) = sum_sq_at (tm_subst sub cap) (tm_subst sub vs).
Proof. reflexivity. Qed.

Local Lemma check_subst_sum_sq_vals : forall sub vs,
  tm_subst sub (sum_sq_vals vs) = sum_sq_vals (tm_subst sub vs).
Proof. reflexivity. Qed.

Local Lemma check_sum_sq_vals_def : forall vs,
  sum_sq_vals vs = sum_sq_at (TmMul (sum_vals vs) (sum_vals vs)) vs.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* Typing & Well-Formedness Automation                                       *)
(* ========================================================================= *)

Local Ltac unfold_lets :=
  repeat match goal with
  | x := _ |- _ => progress unfold x
  end.

Local Ltac solve_ctx :=
  unfold_lets;
  unfold wf_ctx in *; simpl in *;
  repeat match goal with
  | H : _ = true |- _ => progress (rewrite H; simpl)
  end;
  try reflexivity;
  repeat match goal with
  | |- is_closed (TyList _) = true => apply is_closed_TyList
  | |- is_closed (TyProd _ _) = true => apply is_closed_Prod
  | |- is_closed (TySum _ _) = true => apply is_closed_Sum
  | |- true = true => reflexivity
  | H : ?P |- ?P => exact H
  end;
  try reflexivity.

Local Lemma has_type_sum_vals_rbranch : forall G,
  wf_ctx G = true ->
  has_type (TyProd TyN1 TyN1 :: G) sum_vals_rbranch TyN1.
Proof.
  intros G Hctx. unfold sum_vals_rbranch.
  apply T_Add.
  - eapply T_Fst; apply T_Var; [solve_ctx | reflexivity].
  - eapply T_Snd; apply T_Var; [solve_ctx | reflexivity].
Qed.

Local Lemma has_type_count_pos_rbranch : forall G,
  wf_ctx G = true ->
  has_type (TyProd TyN1 TyN1 :: G) count_pos_rbranch TyN1.
Proof.
  intros G Hctx. unfold count_pos_rbranch.
  apply T_Case with (sigma := TyOne) (tau := TyN1).
  - change (TySum TyOne TyN1) with (unfold_mu FN1).
    apply T_Out; eapply T_Fst; apply T_Var; [solve_ctx | reflexivity].
  - eapply T_Snd; apply T_Var; [solve_ctx | reflexivity].
  - apply has_type_Succ; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity].
Qed.

Local Lemma has_type_sum_sq_rbranch : forall G,
  wf_ctx G = true ->
  has_type (TyProd TyN1 TyN1 :: G) sum_sq_rbranch TyN1.
Proof.
  intros G Hctx. unfold sum_sq_rbranch.
  apply T_Add.
  - apply T_Mul; (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
  - eapply T_Snd; apply T_Var; [solve_ctx | reflexivity].
Qed.

Local Lemma has_type_rbranch_step : forall rbranch G,
  tm_ren (up_ren S) rbranch = rbranch ->
  (forall G0, wf_ctx G0 = true -> has_type (TyProd TyN1 TyN1 :: G0) rbranch TyN1) ->
  wf_ctx G = true ->
  has_type (ty_subst0 TyN1 (FList TyN1) :: G) (TmCase (TmVar 0) TmZeroN1 rbranch) TyN1.
Proof.
  intros rbranch G Hren Hr Hctx.
  change (ty_subst0 TyN1 (FList TyN1)) with (TySum TyOne (TyProd TyN1 TyN1)).
  apply T_Case with (sigma := TyOne) (tau := TyProd TyN1 TyN1).
  - apply T_Var; [solve_ctx | reflexivity].
  - apply has_type_ZeroN1; solve_ctx.
  - apply Hr; solve_ctx.
Qed.

Local Lemma has_type_sum_vals_B : forall G rho_b b vs,
  has_type G vs (TyList TyN1) ->
  has_type G b rho_b ->
  has_type G (sum_vals_B b vs) TyN1.
Proof.
  intros G rho_b b vs Hvs Hb.
  pose proof (has_type_wf_ctx _ _ _ Hvs) as Hctx.
  unfold sum_vals_B, sum_vals_step.
  eapply T_Iter; [reflexivity | exact Hvs | | exact Hb].
  apply has_type_rbranch_step; [reflexivity | apply has_type_sum_vals_rbranch | exact Hctx].
Qed.

Local Lemma has_type_sum_vals : forall G vs,
  has_type G vs (TyList TyN1) ->
  has_type G (sum_vals vs) TyN1.
Proof.
  intros G vs Hvs; eapply has_type_sum_vals_B; exact Hvs.
Qed.

Local Lemma has_type_count_pos_B : forall G rho_b b vs,
  has_type G vs (TyList TyN1) ->
  has_type G b rho_b ->
  has_type G (count_pos_B b vs) TyN1.
Proof.
  intros G rho_b b vs Hvs Hb.
  pose proof (has_type_wf_ctx _ _ _ Hvs) as Hctx.
  unfold count_pos_B, count_pos_step.
  eapply T_Iter; [reflexivity | exact Hvs | | exact Hb].
  apply has_type_rbranch_step; [reflexivity | apply has_type_count_pos_rbranch | exact Hctx].
Qed.

Local Lemma has_type_count_pos : forall G vs,
  has_type G vs (TyList TyN1) ->
  has_type G (count_pos vs) TyN1.
Proof.
  intros G vs Hvs; eapply has_type_count_pos_B; exact Hvs.
Qed.

Local Lemma has_type_sum_sq_at : forall G rho_b cap vs,
  has_type G vs (TyList TyN1) ->
  has_type G cap rho_b ->
  has_type G (sum_sq_at cap vs) TyN1.
Proof.
  intros G rho_b cap vs Hvs Hcap.
  pose proof (has_type_wf_ctx _ _ _ Hvs) as Hctx.
  unfold sum_sq_at, sum_sq_step.
  eapply T_Iter; [reflexivity | exact Hvs | | exact Hcap].
  apply has_type_rbranch_step; [reflexivity | apply has_type_sum_sq_rbranch | exact Hctx].
Qed.

Local Lemma has_type_sum_sq_vals : forall G vs,
  has_type G vs (TyList TyN1) ->
  has_type G (sum_sq_vals vs) TyN1.
Proof.
  intros G vs Hvs.
  eapply has_type_sum_sq_at; [exact Hvs | apply T_Mul; apply has_type_sum_vals; exact Hvs].
Qed.

Local Ltac solve_ty_core :=
  match goal with
  | H : has_type ?G ?t ?s |- has_type ?G ?t _ => exact H
  | |- has_type _ (TmVar _) _ => apply T_Var; [solve_ctx | reflexivity]
  | |- has_type _ TmUnit _ => apply T_Unit; solve_ctx
  | |- has_type _ TmZeroN1 _ => apply has_type_ZeroN1; solve_ctx
  | |- has_type _ (TmSucc _) _ => apply has_type_Succ; solve_ty_core
  | |- has_type _ (TmAdd _ _) _ => apply T_Add; solve_ty_core
  | |- has_type _ (TmMul _ _) _ => apply T_Mul; solve_ty_core
  | |- has_type _ (TmNil _) _ => apply has_type_Nil; [solve_ctx | solve_ctx]
  | |- has_type _ (TmCons _ _ _) _ => apply has_type_Cons; solve_ty_core
  | |- has_type _ (sum_vals _) _ => apply has_type_sum_vals; solve_ty_core
  | |- has_type _ (sum_vals_B _ _) _ => eapply has_type_sum_vals_B; [solve_ty_core | solve_ty_core]
  | |- has_type _ (count_pos _) _ => apply has_type_count_pos; solve_ty_core
  | |- has_type _ (count_pos_B _ _) _ => eapply has_type_count_pos_B; [solve_ty_core | solve_ty_core]
  | |- has_type _ (sum_sq_vals _) _ => apply has_type_sum_sq_vals; solve_ty_core
  | |- has_type _ (sum_sq_at _ _) _ => eapply has_type_sum_sq_at; [solve_ty_core | solve_ty_core]
  | |- has_type (_ :: _) sum_vals_rbranch _ => apply has_type_sum_vals_rbranch; solve_ctx
  | |- has_type (_ :: _) count_pos_rbranch _ => apply has_type_count_pos_rbranch; solve_ctx
  | |- has_type (_ :: _) sum_sq_rbranch _ => apply has_type_sum_sq_rbranch; solve_ctx
  | |- has_type _ (TmNorm _) _ => eapply T_Norm; solve_ty_core
  | |- has_type _ (TmPair _ _) _ => apply T_Pair; solve_ty_core
  | |- has_type _ (TmFst _) _ => eapply T_Fst; solve_ty_core
  | |- has_type _ (TmSnd _) _ => eapply T_Snd; solve_ty_core
  | |- has_type _ (TmIn FN1 _) _ =>
      apply (T_In _ FN1); [solve_ctx | change (unfold_mu FN1) with (TySum TyOne TyN1); solve_ty_core]
  | |- has_type _ (TmIn (FList ?tau) _) _ =>
      apply (T_In _ (FList tau)); [solve_ctx | rewrite unfold_mu_FList; solve_ty_core]
  | |- has_type _ (TmInl _ _ _) _ => apply T_Inl; [solve_ctx | solve_ty_core]
  | |- has_type _ (TmInr _ _ _) _ => apply T_Inr; [solve_ctx | solve_ty_core]
  | |- has_type (_ :: _) (tm_shift _) _ => apply has_type_weaken; [solve_ctx | solve_ty_core]
  | |- has_type (_ :: _) (tm_ren S _) _ => apply has_type_weaken; [solve_ctx | solve_ty_core]
  | |- has_type _ (TmIter (FList TyN1) TyN1 _ _ _) _ =>
      eapply T_Iter; [reflexivity | solve_ty_core | solve_ty_core | solve_ty_core]
  | |- has_type _ (TmCase (TmOut _) _ _) _ =>
      apply T_Case with (sigma := TyOne) (tau := TyN1);
      [change (TySum TyOne TyN1) with (unfold_mu FN1); apply T_Out; solve_ty_core | solve_ty_core | solve_ty_core]
  | |- has_type _ (TmCase _ _ _) _ =>
      eapply T_Case; [solve_ty_core | solve_ty_core | solve_ty_core]
  end.

Local Ltac solve_ty := unfold_lets; solve_ty_core.

Local Ltac solve_wf_core :=
  match goal with
  | H : wf_fm ?G ?p |- wf_fm ?G ?p => exact H
  | |- wf_fm _ FmBot => apply WF_Bot; solve_ctx
  | |- wf_fm _ FmTop => apply WF_Top; solve_ctx
  | |- wf_fm _ (FmNot _) => apply wf_fm_Not; solve_wf_core
  | |- wf_fm _ (FmIff _ _) => apply wf_fm_Iff; solve_wf_core
  | |- wf_fm _ (FmBExistsSub _ _ _ _) => eapply wf_fm_BExistsSub; [solve_ctx | solve_ty_core | solve_wf_core]
  | |- wf_fm _ (FmBForallSub _ _ _ _) => eapply wf_fm_BForallSub; [solve_ctx | solve_ty_core | solve_wf_core]
  | |- wf_fm _ (FmEq _ _ _) => apply WF_Eq; solve_ty_core
  | |- wf_fm _ (FmSub _ _ _ _) => apply WF_Sub; solve_ty_core
  | |- wf_fm _ (FmAnd _ _) => apply WF_And; solve_wf_core
  | |- wf_fm _ (FmOr _ _) => apply WF_Or; solve_wf_core
  | |- wf_fm _ (FmImp _ _) => apply WF_Imp; solve_wf_core
  | |- wf_fm _ (FmForall _ _) => apply WF_Forall; [solve_ctx | solve_wf_core]
  | |- wf_fm _ (FmExists _ _) => apply WF_Exists; [solve_ctx | solve_wf_core]
  | |- wf_fm (_ :: _) (fm_shift _) => apply wf_fm_weaken; [solve_ctx | solve_wf_core]
  | |- wf_fm (_ :: _) (fm_ren S _) => apply wf_fm_weaken; [solve_ctx | solve_wf_core]
  end.

Local Ltac solve_wf := unfold_lets; solve_wf_core.

Local Ltac solve_del :=
  unfold_lets;
  repeat match goal with
  | H : Forall (wf_fm ?G) ?D |- Forall (wf_fm ?G) ?D => exact H
  | |- Forall (wf_fm _) [] => constructor
  | |- Forall (wf_fm _) (_ :: _) => constructor; [solve_wf_core | ]
  | |- Forall (wf_fm (_ :: _)) (map fm_shift _) => apply Forall_map_fm_shift; [solve_ctx | ]
  end.

Local Ltac solve_d0 :=
  unfold_lets;
  repeat (
    apply is_Delta0_Not || apply is_Delta0_Iff ||
    apply D0_BForallSub || apply D0_BExistsSub ||
    apply D0_Bot || apply D0_Top || apply D0_Eq || apply D0_Sub ||
    apply D0_And || apply D0_Or || apply D0_Imp
  ).

(* ========================================================================= *)
(* Natural Deduction & Induction Combinators                                 *)
(* ========================================================================= *)

Local Lemma ipv_inst4 : forall G Delta s0 s1 s2 s3 a b c d phi,
  Forall (wf_fm G) Delta ->
  has_type G a s0 ->
  has_type G b s1 ->
  has_type G c s2 ->
  has_type G d s3 ->
  muIPV_prv [s0; s1; s2; s3] phi ->
  muIPV_nd G Delta (fm_subst (scons a (scons b (scons c (scons d TmVar)))) phi).
Proof.
  intros G Delta s0 s1 s2 s3 a b c d phi HDel Ha Hb Hc Hd Hprv.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  apply prv_to_ipv; [exact HDel |].
  apply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) [s0; s1; s2; s3] G
           (scons a (scons b (scons c (scons d TmVar)))) phi Hprv Hctx).
  intros [| [| [| [| [|x]]]]] ty Hnth; simpl in Hnth; try discriminate;
    inversion Hnth; subst; assumption.
Qed.

Local Lemma ipv_sub_trans : forall G Delta s1 s2 s3 a b c,
  muIPV_nd G Delta (FmSub s1 s2 a b) ->
  muIPV_nd G Delta (FmSub s2 s3 b c) ->
  muIPV_nd G Delta (FmSub s1 s3 a c).
Proof.
  intros G Delta s1 s2 s3 a b c H12 H23.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H12) as [_ [HDel Hwf12]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H23) as [_ [_ Hwf23]].
  inversion Hwf12; inversion Hwf23; subst.
  eapply ND_ImpE.
  - apply ND_Ax; [exact HDel | apply (Ax_S5_Trans Intuitionistic G s1 s2 s3 a b c); assumption].
  - apply ND_AndI; [exact H12 | exact H23].
Qed.

Local Lemma ipv_norm_mono : forall G Delta s1 s2 a b,
  muIPV_nd G Delta (FmSub s1 s2 a b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm a) (TmNorm b)).
Proof.
  intros G Delta s1 s2 a b H12.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H12) as [_ [HDel Hwf12]].
  inversion Hwf12; subst.
  eapply ND_ImpE.
  - apply ND_Ax; [exact HDel | apply (Ax_S5_NormMono Intuitionistic G s1 s2 a b); assumption].
  - exact H12.
Qed.

Local Lemma ipv_bexists_sub_intro : forall G Delta sigma tau s t phi,
  wf_fm (sigma :: G) phi ->
  has_type G s sigma ->
  has_type G t tau ->
  muIPV_nd G Delta (FmSub sigma tau s t) ->
  muIPV_nd G Delta (fm_subst0 s phi) ->
  muIPV_nd G Delta (FmBExistsSub sigma tau t phi).
Proof.
  intros G Delta sigma tau s t phi Hwphi Hs Ht Hsub Hphi.
  pose proof (has_type_closed _ _ _ Hs) as Hsig.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  unfold FmBExistsSub.
  apply ND_ExistsI with (t := s).
  - apply WF_And;
      [ apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; assumption | reflexivity] | apply has_type_weaken; assumption]
      | exact Hwphi ].
  - exact Hs.
  - unfold fm_subst0; simpl.
    rewrite tm_subst_scons_shift.
    apply ND_AndI; [exact Hsub | exact Hphi].
Qed.

Local Lemma ipv_succ_cong : forall G Delta a b,
  muIPV_nd G Delta (FmEq TyN1 a b) ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc a) (TmSucc b)).
Proof.
  intros G Delta a b Hab.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hab) as [Hctx _].
  assert (Hf : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1) by solve_ty.
  exact (ipv_eq_cong G Delta TyN1 TyN1 (TmSucc (TmVar 0)) a b Hf Hab).
Qed.

Local Lemma wf_fm_eq_inv : forall G s a b,
  wf_fm G (FmEq s a b) -> has_type G a s /\ has_type G b s.
Proof. intros G s a b H; inversion H; subst; auto. Qed.

Local Lemma wf_fm_sub_inv : forall G s1 s2 a b,
  wf_fm G (FmSub s1 s2 a b) -> has_type G a s1 /\ has_type G b s2.
Proof. intros G s1 s2 a b H; inversion H; subst; auto. Qed.

Local Lemma ipv_norm_cong : forall G Delta sig a b,
  muIPV_nd G Delta (FmEq sig a b) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm a) (TmNorm b)).
Proof.
  intros G Delta sig a b Hab.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hab) as [Hctx [_ Hwf]].
  destruct (wf_fm_eq_inv _ _ _ _ Hwf) as [Hta _].
  pose proof (has_type_closed _ _ _ Hta) as Hsig.
  assert (Hf : has_type (sig :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; assumption | reflexivity]).
  exact (ipv_eq_cong G Delta sig TyN1 (TmNorm (TmVar 0)) a b Hf Hab).
Qed.

Local Lemma ipv_add_cong : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyN1 a1 a2) ->
  muIPV_nd G Delta (FmEq TyN1 b1 b2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd a1 b1) (TmAdd a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwfa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwfb]].
  destruct (wf_fm_eq_inv _ _ _ _ Hwfa) as [Ha1 Ha2].
  destruct (wf_fm_eq_inv _ _ _ _ Hwfb) as [Hb1 Hb2].
  assert (Hf1 : has_type (TyN1 :: G) (TmAdd (TmVar 0) (tm_shift b1)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmAdd (TmVar 0) (tm_shift b1)) a1 a2 Hf1 Ha) as Hc1.
  unfold tm_subst0 in Hc1; simpl in Hc1; rewrite !tm_subst_scons_shift in Hc1.
  assert (Hf2 : has_type (TyN1 :: G) (TmAdd (tm_shift a2) (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmAdd (tm_shift a2) (TmVar 0)) b1 b2 Hf2 Hb) as Hc2.
  unfold tm_subst0 in Hc2; simpl in Hc2; rewrite !tm_subst_scons_shift in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma ipv_mul_cong : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyN1 a1 a2) ->
  muIPV_nd G Delta (FmEq TyN1 b1 b2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmMul a1 b1) (TmMul a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwfa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwfb]].
  destruct (wf_fm_eq_inv _ _ _ _ Hwfa) as [Ha1 Ha2].
  destruct (wf_fm_eq_inv _ _ _ _ Hwfb) as [Hb1 Hb2].
  assert (Hf1 : has_type (TyN1 :: G) (TmMul (TmVar 0) (tm_shift b1)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmMul (TmVar 0) (tm_shift b1)) a1 a2 Hf1 Ha) as Hc1.
  unfold tm_subst0 in Hc1; simpl in Hc1; rewrite !tm_subst_scons_shift in Hc1.
  assert (Hf2 : has_type (TyN1 :: G) (TmMul (tm_shift a2) (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmMul (tm_shift a2) (TmVar 0)) b1 b2 Hf2 Hb) as Hc2.
  unfold tm_subst0 in Hc2; simpl in Hc2; rewrite !tm_subst_scons_shift in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma ipv_pair_cong : forall G Delta s1 s2 a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq s1 a1 a2) ->
  muIPV_nd G Delta (FmEq s2 b1 b2) ->
  muIPV_nd G Delta (FmEq (TyProd s1 s2) (TmPair a1 b1) (TmPair a2 b2)).
Proof.
  intros G Delta s1 s2 a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwfa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwfb]].
  destruct (wf_fm_eq_inv _ _ _ _ Hwfa) as [Ha1 Ha2].
  destruct (wf_fm_eq_inv _ _ _ _ Hwfb) as [Hb1 Hb2].
  pose proof (has_type_closed _ _ _ Ha1) as Hs1.
  pose proof (has_type_closed _ _ _ Hb1) as Hs2.
  assert (Hf1 : has_type (s1 :: G) (TmPair (TmVar 0) (tm_shift b1)) (TyProd s1 s2))
    by (apply T_Pair; [apply T_Var; [apply wf_ctx_cons; assumption | reflexivity] | apply has_type_weaken; assumption]).
  pose proof (ipv_eq_cong G Delta s1 (TyProd s1 s2) _ a1 a2 Hf1 Ha) as Hc1.
  unfold tm_subst0 in Hc1; simpl in Hc1; rewrite !tm_subst_scons_shift in Hc1.
  assert (Hf2 : has_type (s2 :: G) (TmPair (tm_shift a2) (TmVar 0)) (TyProd s1 s2))
    by (apply T_Pair; [apply has_type_weaken; assumption | apply T_Var; [apply wf_ctx_cons; assumption | reflexivity]]).
  pose proof (ipv_eq_cong G Delta s2 (TyProd s1 s2) _ b1 b2 Hf2 Hb) as Hc2.
  unfold tm_subst0 in Hc2; simpl in Hc2; rewrite !tm_subst_scons_shift in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma ipv_succ_le_mono : forall G Delta a b,
  muIPV_nd G Delta (FmSub TyN1 TyN1 a b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc a) (TmSucc b)).
Proof.
  intros G Delta a b Hab.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hab) as [_ [HDel Hwf]].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hwf) as [Hta Htb].
  eapply ND_ImpE; [apply succ_sub_mono_nd; assumption | exact Hab].
Qed.

Local Lemma ipv_add_le_mono : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmSub TyN1 TyN1 a1 a2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b1 b2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd a1 b1) (TmAdd a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [_ [HDel Hwfa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwfb]].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hwfa) as [Ha1 Ha2].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hwfb) as [Hb1 Hb2].
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a1 a2 b1 _ HDel Ha1 Ha2 Hb1 add_le_mono_r_prv) as Hr.
  simpl in Hr.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a2 b1 b2 _ HDel Ha2 Hb1 Hb2 add_le_mono_l_prv) as Hl.
  simpl in Hl.
  eapply ipv_sub_trans; [eapply ND_ImpE; [exact Hr | exact Ha] | eapply ND_ImpE; [exact Hl | exact Hb]].
Qed.

Local Lemma list_ind_apply : forall G tau phi,
  is_closed tau = true ->
  wf_fm (TyList tau :: G) phi ->
  is_Delta0 phi ->
  muIPV_nd G [] (fm_subst0 (TmNil tau) phi) ->
  muIPV_nd (TyList tau :: tau :: G) [fm_ren (up_ren S) phi]
    (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi) ->
  muIPV_prv (TyList tau :: G) phi.
Proof.
  intros G tau phi Htau Hphi HD0 Hbase Hstep.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as HctxL.
  unfold wf_ctx in HctxL; simpl in HctxL; apply andb_true_iff in HctxL as [_ Hctx].
  apply ipv_to_prv.
  assert (Hind : muIPV_nd G [] (list_ind_fm tau phi))
    by (apply prv_to_ipv; [constructor | apply lemma_3_8_b_list_ind; assumption]).
  assert (HwIH : wf_fm (TyList tau :: tau :: G) (fm_ren (up_ren S) phi)).
  { apply (wf_fm_ren (TyList tau :: G) (TyList tau :: tau :: G) (up_ren S) phi Hphi);
      [solve_ctx | intros [|k] a Hk; exact Hk]. }
  assert (Hall : muIPV_nd G [] (FmForall (TyList tau) phi)).
  { eapply ND_ImpE; [exact Hind |].
    apply ND_AndI; [exact Hbase |].
    apply ND_ForallI; [exact Htau | exact Hctx | constructor |].
    apply ND_ForallI; [exact HcL | solve_ctx | constructor |].
    apply ND_ImpI; [exact HwIH | exact Hstep]. }
  assert (Hall1 : muIPV_nd (TyList tau :: G) [] (fm_shift (FmForall (TyList tau) phi)))
    by (apply prv_to_ipv; [constructor | apply H_Weak; [exact HcL | apply ipv_to_prv; exact Hall]]).
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0)
                (T_Var (TyList tau :: G) 0 (TyList tau) (wf_fm_wf_ctx _ _ Hphi) eq_refl) Hall1) as Hinst.
  change (muIPV_nd (TyList tau :: G) [] (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi))) in Hinst.
  replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi)) with phi in Hinst; [exact Hinst |].
  symmetry; unfold fm_subst0; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar phi);
    [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id].
Qed.

(* ========================================================================= *)
(* Tally Semiring (N1) Arithmetic, Norms, Order, and Cancellation            *)
(* ========================================================================= *)

Local Lemma zero_le_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0))).
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    apply sub_refl_nd; [reflexivity | constructor | solve_ty].
  - simpl.
    set (D1 := [FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)]).
    assert (HD1 : Forall (wf_fm [TyN1]) D1) by solve_del.
    eapply ipv_sub_trans.
    + apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity].
    + apply n_sub_succ_n_nd; [exact HD1 | solve_ty].
Qed.

Local Lemma zero_le_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 TmZeroN1 n).
Proof.
  intros G Delta n HDel Hn.
  exact (ipv_inst1 G Delta TyN1 n _ HDel Hn zero_le_prv).
Qed.

Local Lemma le_ss_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmSucc (TmSucc n))).
Proof.
  intros G Delta n HDel Hn.
  eapply ipv_sub_trans.
  - apply n_sub_succ_n_nd; [exact HDel | exact Hn].
  - apply n_sub_succ_n_nd; [exact HDel | apply has_type_Succ; exact Hn].
Qed.

Local Lemma le_sss_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmSucc (TmSucc (TmSucc n)))).
Proof.
  intros G Delta n HDel Hn.
  eapply ipv_sub_trans.
  - apply le_ss_nd; [exact HDel | exact Hn].
  - apply n_sub_succ_n_nd; [exact HDel | apply has_type_Succ, has_type_Succ; exact Hn].
Qed.

Local Lemma norm_add_le_prv :
  muIPV_prv [TyN1; TyN1]
    (FmSub TyN1 TyN1
      (TmNorm (TmAdd (TmVar 0) (TmVar 1)))
      (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmSub TyN1 TyN1
             (TmNorm (TmAdd (TmVar 0) (TmVar 1)))
             (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))).
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    assert (Hy : has_type [TyN1] (TmVar 0) TyN1) by solve_ty.
    assert (H0y : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)))
      by (apply ND_Ax; [constructor | apply Ax_N1_AddZero; exact Hy]).
    pose proof (ipv_norm_cong _ _ _ _ _ H0y) as Hn0y.
    pose proof (ipv_inst2 [TyN1] [] TyN1 TyN1 (TmNorm TmZeroN1) (TmNorm (TmVar 0)) _
                  (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) le_add_l_prv) as Hle.
    simpl in Hle.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn0y | exact Hle].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    set (D1 := [FmSub TyN1 TyN1 (TmNorm (TmAdd (TmVar 0) (TmVar 1))) (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    assert (Hx : has_type G1 (TmVar 0) TyN1) by solve_ty.
    assert (Hy : has_type G1 (TmVar 1) TyN1) by solve_ty.
    assert (HIH : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm (TmAdd (TmVar 0) (TmVar 1))) (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Ha_s : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1)) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; assumption]).
    pose proof (ipv_eq_trans _ _ _ _ _ _
                  (ipv_norm_cong _ _ _ _ _ Ha_s)
                  (norm_Succ_eq_nd G1 D1 _ HD1 (T_Add _ _ _ Hx Hy))) as Hlhs.
    pose proof (norm_Succ_eq_nd G1 D1 _ HD1 Hx) as Hnsx.
    assert (Hrhs1 : muIPV_nd G1 D1
                      (FmEq TyN1 (TmAdd (TmNorm (TmSucc (TmVar 0))) (TmNorm (TmVar 1)))
                                 (TmAdd (TmSucc (TmSucc (TmNorm (TmVar 0)))) (TmNorm (TmVar 1)))))
      by (apply ipv_add_cong; [exact Hnsx | apply ND_EqI; [exact HD1 | solve_ty]]).
    assert (Hrhs2 : muIPV_nd G1 D1
                      (FmEq TyN1 (TmAdd (TmSucc (TmSucc (TmNorm (TmVar 0)))) (TmNorm (TmVar 1)))
                                 (TmSucc (TmAdd (TmSucc (TmNorm (TmVar 0))) (TmNorm (TmVar 1))))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ty]).
    assert (Hrhs3 : muIPV_nd G1 D1
                      (FmEq TyN1 (TmAdd (TmSucc (TmNorm (TmVar 0))) (TmNorm (TmVar 1)))
                                 (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ty]).
    pose proof (ipv_eq_trans _ _ _ _ _ _ Hrhs1
                  (ipv_eq_trans _ _ _ _ _ _ Hrhs2 (ipv_succ_cong _ _ _ _ Hrhs3))) as Hrhs.
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hrhs |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hlhs |].
    apply ipv_succ_le_mono, ipv_succ_le_mono; exact HIH.
Qed.

Local Lemma add_swap_l_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1
      (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))
      (TmAdd (TmVar 1) (TmAdd (TmVar 0) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 (TmVar 0) (TmVar 1) (TmVar 2) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) add_assoc_prv) as Ha1.
  simpl in Ha1.
  pose proof (ipv_inst2 G [] TyN1 TyN1 (TmVar 0) (TmVar 1) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) add_comm_prv) as Hc.
  simpl in Hc.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 (TmVar 1) (TmVar 0) (TmVar 2) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) add_assoc_prv) as Ha2.
  simpl in Ha2.
  eapply ipv_eq_trans; [apply ipv_eq_sym; exact Ha1 |].
  eapply ipv_eq_trans; [apply ipv_add_cong; [exact Hc | apply ND_EqI; [constructor | solve_ty]] | exact Ha2].
Qed.

Local Lemma mul_zero_r_prv :
  muIPV_prv [TyN1] (FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1).
Proof.
  apply (n1_ind_apply [] (FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1)).
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ty].
  - simpl.
    set (D1 := [FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1]).
    assert (HD1 : Forall (wf_fm [TyN1]) D1) by solve_del.
    assert (H1 : muIPV_nd [TyN1] D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) TmZeroN1) (TmAdd TmZeroN1 (TmMul (TmVar 0) TmZeroN1))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    assert (H2 : muIPV_nd [TyN1] D1 (FmEq TyN1 (TmAdd TmZeroN1 (TmMul (TmVar 0) TmZeroN1)) (TmMul (TmVar 0) TmZeroN1)))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddZero; solve_ty]).
    eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]]].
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
  - solve_d0.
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
    set (D1 := [FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1))) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1))) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hl1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 1))) (TmAdd (TmSucc (TmVar 1)) (TmMul (TmVar 0) (TmSucc (TmVar 1))))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    assert (Hl2 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 1)) (TmMul (TmVar 0) (TmSucc (TmVar 1))))
                                            (TmAdd (TmSucc (TmVar 1)) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))))
      by (apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ty] | exact HIH]).
    assert (Hl3 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 1)) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))
                                            (TmSucc (TmAdd (TmVar 1) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ty]).
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 1) (TmVar 0) (TmMul (TmVar 0) (TmVar 1)) _
                  HD1 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) add_swap_l_prv) as Hsw.
    simpl in Hsw.
    assert (Hr1 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmMul (TmSucc (TmVar 0)) (TmVar 1)))
                                            (TmAdd (TmSucc (TmVar 0)) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))))))
      by (apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ty] | apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]]).
    assert (Hr2 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))))
                                            (TmSucc (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ty]).
    eapply ipv_eq_trans; [exact Hl1 |].
    eapply ipv_eq_trans; [exact Hl2 |].
    eapply ipv_eq_trans; [exact Hl3 |].
    eapply ipv_eq_trans; [apply ipv_succ_cong; exact Hsw |].
    apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hr1 | exact Hr2].
Qed.

Local Lemma mul_comm_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))).
Proof.
  apply (n1_ind_apply [TyN1] (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0)))).
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    assert (H1 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ty]).
    pose proof (ipv_inst1 [TyN1] [] TyN1 (TmVar 0) _ (Forall_nil _) ltac:(solve_ty) mul_zero_r_prv) as H2.
    simpl in H2.
    eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; exact H2].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    set (D1 := [FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (H1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1)) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD1 ltac:(solve_ty) ltac:(solve_ty) mul_succ_r_prv) as H2.
    simpl in H2.
    eapply ipv_eq_trans; [exact H1 |].
    eapply ipv_eq_trans; [apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ty] | exact HIH] |].
    apply ipv_eq_sym; exact H2.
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
  - solve_d0.
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyN1]).
    assert (Ha : muIPV_nd G0 [] (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)))
      by (apply ND_Ax; [constructor | apply Ax_N1_AddZero; solve_ty]).
    assert (Hl : muIPV_nd G0 [] (FmEq TyN1 (TmMul (TmAdd TmZeroN1 (TmVar 0)) (TmVar 1)) (TmMul (TmVar 0) (TmVar 1))))
      by (apply ipv_mul_cong; [exact Ha | apply ND_EqI; [constructor | solve_ty]]).
    assert (Hm0 : muIPV_nd G0 [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 1)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ty]).
    assert (Hr1 : muIPV_nd G0 [] (FmEq TyN1 (TmAdd (TmMul TmZeroN1 (TmVar 1)) (TmMul (TmVar 0) (TmVar 1)))
                                            (TmAdd TmZeroN1 (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ipv_add_cong; [exact Hm0 | apply ND_EqI; [constructor | solve_ty]]).
    assert (Hr2 : muIPV_nd G0 [] (FmEq TyN1 (TmAdd TmZeroN1 (TmMul (TmVar 0) (TmVar 1))) (TmMul (TmVar 0) (TmVar 1))))
      by (apply ND_Ax; [constructor | apply Ax_N1_AddZero; solve_ty]).
    eapply ipv_eq_trans; [exact Hl | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hr1 | exact Hr2]].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    set (D1 := [FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                          (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                                            (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (H1 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1)) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ty]).
    assert (H2 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmAdd (TmSucc (TmVar 0)) (TmVar 1)) (TmVar 2))
                                           (TmMul (TmSucc (TmAdd (TmVar 0) (TmVar 1))) (TmVar 2))))
      by (apply ipv_mul_cong; [exact H1 | apply ND_EqI; [exact HD1 | solve_ty]]).
    assert (H3 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmAdd (TmVar 0) (TmVar 1))) (TmVar 2))
                                           (TmAdd (TmVar 2) (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    assert (H4 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmVar 2) (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2)))
                                           (TmAdd (TmVar 2) (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2))))))
      by (apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ty] | exact HIH]).
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 2) (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)) _
                  HD1 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) add_assoc_prv) as H5.
    simpl in H5.
    assert (H6 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmMul (TmSucc (TmVar 0)) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))
                                           (TmAdd (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 2))) (TmMul (TmVar 1) (TmVar 2)))))
      by (apply ipv_add_cong; [apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty] | apply ND_EqI; [exact HD1 | solve_ty]]).
    eapply ipv_eq_trans; [exact H2 |].
    eapply ipv_eq_trans; [exact H3 |].
    eapply ipv_eq_trans; [exact H4 |].
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact H5 |].
    apply ipv_eq_sym; exact H6.
Qed.

Local Lemma mul_add_distr_l_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))
               (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  pose proof (ipv_inst2 G [] TyN1 TyN1 (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) mul_comm_prv) as Hc0.
  simpl in Hc0.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 (TmVar 1) (TmVar 2) (TmVar 0) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_r_prv) as Hd.
  simpl in Hd.
  pose proof (ipv_inst2 G [] TyN1 TyN1 (TmVar 1) (TmVar 0) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) mul_comm_prv) as Hc1.
  simpl in Hc1.
  pose proof (ipv_inst2 G [] TyN1 TyN1 (TmVar 2) (TmVar 0) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) mul_comm_prv) as Hc2.
  simpl in Hc2.
  eapply ipv_eq_trans; [exact Hc0 |].
  eapply ipv_eq_trans; [exact Hd |].
  apply ipv_add_cong; [exact Hc1 | exact Hc2].
Qed.

Local Lemma mul_assoc_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
               (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
                      (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2))))).
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyN1]).
    assert (H1 : muIPV_nd G0 [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ty]).
    assert (H2 : muIPV_nd G0 [] (FmEq TyN1 (TmMul (TmMul TmZeroN1 (TmVar 0)) (TmVar 1)) (TmMul TmZeroN1 (TmVar 1))))
      by (apply ipv_mul_cong; [exact H1 | apply ND_EqI; [constructor | solve_ty]]).
    assert (H3 : muIPV_nd G0 [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 1)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ty]).
    assert (H4 : muIPV_nd G0 [] (FmEq TyN1 (TmMul TmZeroN1 (TmMul (TmVar 0) (TmVar 1))) TmZeroN1))
      by (apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ty]).
    eapply ipv_eq_trans; [exact H2 | eapply ipv_eq_trans; [exact H3 | apply ipv_eq_sym; exact H4]].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    set (D1 := [FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
                          (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2)))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
                                            (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2)))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (H1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1)) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    assert (H2 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmMul (TmSucc (TmVar 0)) (TmVar 1)) (TmVar 2))
                                           (TmMul (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 2))))
      by (apply ipv_mul_cong; [exact H1 | apply ND_EqI; [exact HD1 | solve_ty]]).
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 1) (TmMul (TmVar 0) (TmVar 1)) (TmVar 2) _
                  HD1 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_r_prv) as H3.
    simpl in H3.
    assert (H4 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmMul (TmVar 1) (TmVar 2)) (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2)))
                                           (TmAdd (TmMul (TmVar 1) (TmVar 2)) (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2))))))
      by (apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ty] | exact HIH]).
    assert (H5 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmMul (TmVar 1) (TmVar 2)))
                                           (TmAdd (TmMul (TmVar 1) (TmVar 2)) (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2))))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    eapply ipv_eq_trans; [exact H2 |].
    eapply ipv_eq_trans; [exact H3 |].
    eapply ipv_eq_trans; [exact H4 | apply ipv_eq_sym; exact H5].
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
  - solve_d0.
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]).
    assert (HD0 : Forall (wf_fm [TyN1; TyN1]) D0) by solve_del.
    assert (H1 : muIPV_nd [TyN1; TyN1] D0 (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [exact HD0 | apply Ax_N1_MulZero; solve_ty]).
    assert (H2 : muIPV_nd [TyN1; TyN1] D0 (FmEq TyN1 (TmMul TmZeroN1 (TmVar 1)) TmZeroN1))
      by (apply ND_Ax; [exact HD0 | apply Ax_N1_MulZero; solve_ty]).
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact H2 |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact H1 |].
    apply sub_refl_nd; [reflexivity | exact HD0 | solve_ty].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    set (IHf := FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
                      (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2)))).
    apply ND_ImpI; [solve_wf |].
    set (D1 := [FmSub TyN1 TyN1 (TmVar 1) (TmVar 2); IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, IHf; solve_del).
    assert (Hb : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2)))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (HIH : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2))))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity] | exact Hb]).
    assert (Ha1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1)) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    assert (Ha2 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 2)) (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Ha2 |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Ha1 |].
    apply ipv_add_le_mono; [exact Hb | exact HIH].
Qed.

Local Lemma mul_le_mono_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmSub TyN1 TyN1 a1 a2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b1 b2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmMul a1 b1) (TmMul a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [_ [HDel Hwfa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwfb]].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hwfa) as [Ha1 Ha2].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hwfb) as [Hb1 Hb2].
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 b1 a1 a2 _ HDel Hb1 Ha1 Ha2 mul_le_mono_l_prv) as Hm1.
  simpl in Hm1.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 b1 a1 _ HDel Hb1 Ha1 mul_comm_prv) as Hc1; simpl in Hc1.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 b1 a2 _ HDel Hb1 Ha2 mul_comm_prv) as Hc2; simpl in Hc2.
  assert (Hstep1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmMul a1 b1) (TmMul a2 b1))).
  { eapply ipv_sub_eq_r; [exact Hc2 | eapply ipv_sub_eq_l; [exact Hc1 | eapply ND_ImpE; [exact Hm1 | exact Ha]]]. }
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a2 b1 b2 _ HDel Ha2 Hb1 Hb2 mul_le_mono_l_prv) as Hm2.
  simpl in Hm2.
  eapply ipv_sub_trans; [exact Hstep1 | eapply ND_ImpE; [exact Hm2 | exact Hb]].
Qed.

Local Lemma le_imp_eq_or_succ_le_rev_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
           (FmOr (FmEq TyN1 (TmVar 1) (TmVar 0))
                 (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0)))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
                  (FmOr (FmEq TyN1 (TmVar 1) (TmVar 0))
                        (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0))))).
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmSub TyN1 TyN1 (TmVar 0) TmZeroN1]).
    assert (HD0 : Forall (wf_fm [TyN1]) D0) by solve_del.
    apply ND_OrI1; [solve_wf |].
    eapply (nd_iff_l _ _ _ _ _ _ (sub_zero_n1_nd [TyN1] D0 (TmVar 0) HD0 ltac:(solve_ty))).
    apply ND_Hyp; [reflexivity | exact HD0 | left; reflexivity].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    set (IHf := FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
                      (FmOr (FmEq TyN1 (TmVar 1) (TmVar 0))
                            (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0)))).
    apply ND_ImpI; [solve_wf |].
    set (D1 := [FmSub TyN1 TyN1 (TmVar 1) (TmSucc (TmVar 0)); IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, IHf; solve_del).
    assert (Hor : muIPV_nd G1 D1 (FmOr (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))) (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)))).
    { eapply (nd_iff_l _ _ _ _ _ _ (sub_succ_n1_nd G1 D1 (TmVar 1) (TmVar 0) HD1 ltac:(solve_ty) ltac:(solve_ty))).
      apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]. }
    eapply ND_OrE; [exact Hor | |].
    + apply ND_OrI1; [solve_wf | apply ND_Hyp; [reflexivity | constructor; [solve_wf | exact HD1] | left; reflexivity]].
    + set (D2 := FmSub TyN1 TyN1 (TmVar 1) (TmVar 0) :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (unfold D2; constructor; [solve_wf | exact HD1]).
      assert (Hor2 : muIPV_nd G1 D2 (FmOr (FmEq TyN1 (TmVar 1) (TmVar 0)) (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0)))).
      { eapply ND_ImpE.
        - apply ND_Hyp; [reflexivity | exact HD2 | right; right; left; reflexivity].
        - apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]. }
      eapply ND_OrE; [exact Hor2 | |].
      * set (D3 := FmEq TyN1 (TmVar 1) (TmVar 0) :: D2).
        assert (HD3 : Forall (wf_fm G1) D3) by (unfold D3; constructor; [solve_wf | exact HD2]).
        apply ND_OrI2; [solve_wf |].
        assert (Heq_s : muIPV_nd G1 D3 (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1))))
          by (apply ipv_succ_cong, ipv_eq_sym, ND_Hyp; [reflexivity | exact HD3 | left; reflexivity]).
        eapply ipv_sub_eq_l; [exact Heq_s | apply sub_refl_nd; [reflexivity | exact HD3 | solve_ty]].
      * set (D3 := FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0) :: D2).
        assert (HD3 : Forall (wf_fm G1) D3) by (unfold D3; constructor; [solve_wf | exact HD2]).
        apply ND_OrI2; [solve_wf |].
        eapply ipv_sub_trans;
          [apply ND_Hyp; [reflexivity | exact HD3 | left; reflexivity] | apply n_sub_succ_n_nd; [exact HD3 | solve_ty]].
Qed.

Local Lemma le_dichotomy_prv :
  muIPV_prv [TyN1; TyN1]
    (FmOr (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
          (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmOr (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
                 (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0)))).
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    apply ND_OrI1; [solve_wf | apply zero_le_nd; [constructor | solve_ty]].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    set (IHf := FmOr (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)) (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0))).
    set (D1 := [IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, IHf; solve_del).
    eapply ND_OrE; [apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity] | |].
    + set (D2 := FmSub TyN1 TyN1 (TmVar 0) (TmVar 1) :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (unfold D2; constructor; [solve_wf | exact HD1]).
      pose proof (ipv_inst2 G1 D2 TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD2 ltac:(solve_ty) ltac:(solve_ty) le_imp_eq_or_succ_le_rev_prv) as Himp.
      simpl in Himp.
      assert (Hor2 : muIPV_nd G1 D2 (FmOr (FmEq TyN1 (TmVar 0) (TmVar 1)) (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1))))
        by (eapply ND_ImpE; [exact Himp | apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]]).
      eapply ND_OrE; [exact Hor2 | |].
      * set (D3 := FmEq TyN1 (TmVar 0) (TmVar 1) :: D2).
        assert (HD3 : Forall (wf_fm G1) D3) by (unfold D3; constructor; [solve_wf | exact HD2]).
        apply ND_OrI2; [solve_wf |].
        assert (Heq_s : muIPV_nd G1 D3 (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1))))
          by (apply ipv_succ_cong, ND_Hyp; [reflexivity | exact HD3 | left; reflexivity]).
        eapply ipv_sub_eq_l; [exact Heq_s | apply sub_refl_nd; [reflexivity | exact HD3 | solve_ty]].
      * set (D3 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1) :: D2).
        assert (HD3 : Forall (wf_fm G1) D3) by (unfold D3; constructor; [solve_wf | exact HD2]).
        apply ND_OrI1; [solve_wf | apply ND_Hyp; [reflexivity | exact HD3 | left; reflexivity]].
    + set (D2 := FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0) :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (unfold D2; constructor; [solve_wf | exact HD1]).
      apply ND_OrI2; [solve_wf |].
      eapply ipv_sub_trans;
        [apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity] | apply n_sub_succ_n_nd; [exact HD2 | solve_ty]].
Qed.

Local Lemma le_total_prv :
  muIPV_prv [TyN1; TyN1]
    (FmOr (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
          (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1]).
  pose proof (prv_to_ipv G [] _ (Forall_nil _) le_dichotomy_prv) as Hdic.
  eapply ND_OrE; [exact Hdic | |].
  - apply ND_OrI1; [solve_wf | apply ND_Hyp; [reflexivity | solve_del | left; reflexivity]].
  - set (D1 := [FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0)]).
    assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    apply ND_OrI2; [solve_wf |].
    eapply ipv_sub_trans;
      [apply n_sub_succ_n_nd; [exact HD1 | solve_ty] | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]].
Qed.

Local Lemma mul_succ_le_cancel_l_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1)) (TmMul (TmSucc (TmVar 0)) (TmVar 2)))
           (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  apply ND_ImpI; [solve_wf |].
  set (D := [FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1)) (TmMul (TmSucc (TmVar 0)) (TmVar 2))]).
  assert (HD : Forall (wf_fm G) D) by solve_del.
  pose proof (ipv_inst2 G D TyN1 TyN1 (TmVar 1) (TmVar 2) _ HD ltac:(solve_ty) ltac:(solve_ty) le_dichotomy_prv) as Hdic.
  simpl in Hdic.
  eapply ND_OrE; [exact Hdic | |].
  - apply ND_Hyp; [reflexivity | constructor; [solve_wf | exact HD] | left; reflexivity].
  - set (D1 := FmSub TyN1 TyN1 (TmSucc (TmVar 2)) (TmVar 1) :: D).
    assert (HD1 : Forall (wf_fm G) D1) by (unfold D1; constructor; [solve_wf | exact HD]).
    apply ND_BotE; [solve_wf |].
    assert (Hsb_a : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmSucc (TmVar 2)) (TmVar 1)))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hma_mb : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1)) (TmMul (TmSucc (TmVar 0)) (TmVar 2))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity]).
    assert (Hmsb_ma : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 2))) (TmMul (TmSucc (TmVar 0)) (TmVar 1))))
      by (apply mul_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HD1 | solve_ty] | exact Hsb_a]).
    pose proof (ipv_sub_trans _ _ _ _ _ _ _ _ Hmsb_ma Hma_mb) as Hmsb_mb.
    pose proof (ipv_inst2 G D1 TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 2) _ HD1 ltac:(solve_ty) ltac:(solve_ty) mul_succ_r_prv) as Hmr.
    simpl in Hmr.
    assert (Hadd_s : muIPV_nd G D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmMul (TmSucc (TmVar 0)) (TmVar 2)))
                                              (TmSucc (TmAdd (TmVar 0) (TmMul (TmSucc (TmVar 0)) (TmVar 2))))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ty]).
    pose proof (ipv_eq_trans _ _ _ _ _ _ Hmr Hadd_s) as Hmsb_eq.
    pose proof (ipv_inst2 G D1 TyN1 TyN1 (TmVar 0) (TmMul (TmSucc (TmVar 0)) (TmVar 2)) _
                  HD1 ltac:(solve_ty) ltac:(solve_ty) le_add_l_prv) as Hle_add.
    simpl in Hle_add.
    pose proof (ipv_succ_le_mono _ _ _ _ Hle_add) as Hs_le_s.
    assert (Hbad : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmSucc (TmMul (TmSucc (TmVar 0)) (TmVar 2))) (TmMul (TmSucc (TmVar 0)) (TmVar 2)))).
    { eapply ipv_sub_trans; [exact Hs_le_s | eapply ipv_sub_eq_l; [exact Hmsb_eq | exact Hmsb_mb]]. }
    eapply (nd_not_elim Intuitionistic _); [| exact Hbad]; apply succ_not_sub_self_nd; [exact HD1 | solve_ty].
Qed.

Local Lemma sq_zero_imp_zero_prv :
  muIPV_prv [TyN1]
    (FmImp (FmEq TyN1 (TmMul (TmVar 0) (TmVar 0)) TmZeroN1)
           (FmEq TyN1 (TmVar 0) TmZeroN1)).
Proof.
  apply (n1_ind_apply []
           (FmImp (FmEq TyN1 (TmMul (TmVar 0) (TmVar 0)) TmZeroN1)
                  (FmEq TyN1 (TmVar 0) TmZeroN1))).
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf | apply ND_EqI; [solve_del | solve_ty]].
  - simpl.
    set (G1 := [TyN1]).
    set (IHf := FmImp (FmEq TyN1 (TmMul (TmVar 0) (TmVar 0)) TmZeroN1) (FmEq TyN1 (TmVar 0) TmZeroN1)).
    apply ND_ImpI; [solve_wf |].
    set (D1 := [FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) TmZeroN1; IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, IHf; solve_del).
    apply ND_BotE; [solve_wf |].
    assert (Heq0 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) TmZeroN1))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hm1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0)))
                                            (TmAdd (TmSucc (TmVar 0)) (TmMul (TmVar 0) (TmSucc (TmVar 0))))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ty]).
    assert (Hm2 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmMul (TmVar 0) (TmSucc (TmVar 0))))
                                            (TmSucc (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0)))))))
      by (apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ty]).
    assert (H0_s : muIPV_nd G1 D1 (FmEq TyN1 TmZeroN1 (TmSucc (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0))))))).
    { eapply ipv_eq_trans; [apply ipv_eq_sym; exact Heq0 | eapply ipv_eq_trans; [exact Hm1 | exact Hm2]]. }
    eapply (nd_not_elim Intuitionistic _); [| exact H0_s]; apply zero_neq_succ_nd; [exact HD1 | solve_ty].
Qed.

Local Lemma le_exists_diff_rev_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
           (FmBExistsSub TyN1 TyN1 (TmVar 0)
             (FmEq TyN1 (TmVar 1) (TmAdd (TmVar 2) (TmVar 0))))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
                  (FmBExistsSub TyN1 TyN1 (TmVar 0)
                    (FmEq TyN1 (TmVar 1) (TmAdd (TmVar 2) (TmVar 0)))))).
  - solve_wf.
  - solve_d0.
  - change (muIPV_nd [TyN1] []
              (FmImp (FmSub TyN1 TyN1 (TmVar 0) TmZeroN1)
                     (FmBExistsSub TyN1 TyN1 TmZeroN1
                       (FmEq TyN1 TmZeroN1 (TmAdd (TmVar 1) (TmVar 0)))))).
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmSub TyN1 TyN1 (TmVar 0) TmZeroN1]).
    assert (HD0 : Forall (wf_fm [TyN1]) D0) by solve_del.
    assert (Ha0 : muIPV_nd [TyN1] D0 (FmEq TyN1 (TmVar 0) TmZeroN1)).
    { eapply (nd_iff_l _ _ _ _ _ _ (sub_zero_n1_nd [TyN1] D0 (TmVar 0) HD0 ltac:(solve_ty))).
      apply ND_Hyp; [reflexivity | exact HD0 | left; reflexivity]. }
    eapply ipv_bexists_sub_intro with (s := TmZeroN1).
    + solve_wf.
    + solve_ty.
    + solve_ty.
    + apply sub_refl_nd; [reflexivity | exact HD0 | solve_ty].
    + unfold fm_subst0; simpl.
      pose proof (ipv_inst1 [TyN1] D0 TyN1 (TmVar 0) _ HD0 ltac:(solve_ty) add_zero_r_prv) as Hz.
      simpl in Hz.
      apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hz | exact Ha0].
  - set (G1 := [TyN1; TyN1]).
    set (ExB := FmBExistsSub TyN1 TyN1 (TmVar 0) (FmEq TyN1 (TmVar 1) (TmAdd (TmVar 2) (TmVar 0)))).
    set (GoalS := FmBExistsSub TyN1 TyN1 (TmSucc (TmVar 0)) (FmEq TyN1 (TmSucc (TmVar 1)) (TmAdd (TmVar 2) (TmVar 0)))).
    set (IHf := FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)) ExB).
    change (muIPV_nd G1 [IHf] (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmSucc (TmVar 0))) GoalS)).
    apply ND_ImpI; [solve_wf |].
    set (D1 := [FmSub TyN1 TyN1 (TmVar 1) (TmSucc (TmVar 0)); IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, IHf, ExB; solve_del).
    assert (Hor : muIPV_nd G1 D1 (FmOr (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))) (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)))).
    { eapply (nd_iff_l _ _ _ _ _ _ (sub_succ_n1_nd G1 D1 (TmVar 1) (TmVar 0) HD1 ltac:(solve_ty) ltac:(solve_ty))).
      apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]. }
    eapply ND_OrE; [exact Hor | |].
    + set (D2 := FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)) :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (unfold D2; constructor; [solve_wf | exact HD1]).
      eapply ipv_bexists_sub_intro with (s := TmZeroN1).
      * solve_wf.
      * solve_ty.
      * solve_ty.
      * apply zero_le_nd; [exact HD2 | solve_ty].
      * unfold fm_subst0; simpl.
        pose proof (ipv_inst1 G1 D2 TyN1 (TmVar 1) _ HD2 ltac:(solve_ty) add_zero_r_prv) as Hz.
        simpl in Hz.
        apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hz | apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]].
    + set (D2 := FmSub TyN1 TyN1 (TmVar 1) (TmVar 0) :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (unfold D2; constructor; [solve_wf | exact HD1]).
      assert (Hex : muIPV_nd G1 D2 ExB).
      { eapply ND_ImpE.
        - apply ND_Hyp; [reflexivity | exact HD2 | right; right; left; reflexivity].
        - apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]. }
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G1 D2 TyN1 TyN1 (TmVar 0) (FmEq TyN1 (TmVar 1) (TmAdd (TmVar 2) (TmVar 0))) GoalS);
        [unfold GoalS; solve_wf | solve_ty | exact Hex |].
      change (fm_shift GoalS) with
        (FmBExistsSub TyN1 TyN1 (TmSucc (TmVar 1))
          (FmEq TyN1 (TmSucc (TmVar 2)) (TmAdd (TmVar 3) (TmVar 0)))).
      set (G2 := TyN1 :: G1).
      set (D3 := FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)
                 :: FmEq TyN1 (TmVar 1) (TmAdd (TmVar 2) (TmVar 0))
                 :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G2) D3) by (unfold D3, G2; solve_del).
      eapply ipv_bexists_sub_intro with (s := TmSucc (TmVar 0)).
      * solve_wf.
      * solve_ty.
      * solve_ty.
      * apply ipv_succ_le_mono, ND_Hyp; [reflexivity | exact HD3 | left; reflexivity].
      * unfold fm_subst0; simpl.
        assert (Hbeq : muIPV_nd G2 D3 (FmEq TyN1 (TmVar 1) (TmAdd (TmVar 2) (TmVar 0))))
          by (apply ND_Hyp; [reflexivity | exact HD3 | right; left; reflexivity]).
        pose proof (ipv_inst2 G2 D3 TyN1 TyN1 (TmVar 2) (TmVar 0) _ HD3 ltac:(solve_ty) ltac:(solve_ty) add_succ_r_prv) as Has.
        simpl in Has.
        eapply ipv_eq_trans; [apply ipv_succ_cong; exact Hbeq | apply ipv_eq_sym; exact Has].
Qed.

(* ========================================================================= *)
(* Proof of two_ab_le_sq_add_sq                                              *)
(* ========================================================================= *)

Local Lemma two_ab_add_d_ident_prv :
  muIPV_prv [TyN1; TyN1]
    (FmSub TyN1 TyN1
      (TmAdd (TmMul (TmVar 0) (TmAdd (TmVar 0) (TmVar 1)))
             (TmMul (TmVar 0) (TmAdd (TmVar 0) (TmVar 1))))
      (TmAdd (TmMul (TmVar 0) (TmVar 0))
             (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 1))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1]).
  set (a := TmVar 0).
  set (d := TmVar 1).
  set (b := TmAdd a d).
  set (P := TmMul a b).
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 a d b _ (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_r_prv) as Hbb1.
  simpl in Hbb1.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 d a d _ (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_l_prv) as Hdb1.
  simpl in Hdb1.
  pose proof (ipv_inst2 G [] TyN1 TyN1 d a _ (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) mul_comm_prv) as Hda.
  simpl in Hda.
  assert (Hdb : muIPV_nd G [] (FmEq TyN1 (TmMul d b) (TmAdd (TmMul a d) (TmMul d d))))
    by (eapply ipv_eq_trans; [exact Hdb1 | apply ipv_add_cong; [exact Hda | apply ND_EqI; [constructor | solve_ty]]]).
  assert (Hbb : muIPV_nd G [] (FmEq TyN1 (TmMul b b) (TmAdd P (TmAdd (TmMul a d) (TmMul d d)))))
    by (eapply ipv_eq_trans; [exact Hbb1 | apply ipv_add_cong; [apply ND_EqI; [constructor | solve_ty] | exact Hdb]]).
  assert (Hr1 : muIPV_nd G [] (FmEq TyN1 (TmAdd (TmMul a a) (TmMul b b))
                                         (TmAdd (TmMul a a) (TmAdd P (TmAdd (TmMul a d) (TmMul d d))))))
    by (apply ipv_add_cong; [apply ND_EqI; [constructor | solve_ty] | exact Hbb]).
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 (TmMul a a) P (TmAdd (TmMul a d) (TmMul d d)) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) add_swap_l_prv) as Hr2.
  simpl in Hr2.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 (TmMul a a) (TmMul a d) (TmMul d d) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) add_assoc_prv) as Ha_inner.
  simpl in Ha_inner.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 a a d _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_l_prv) as HP_exp.
  simpl in HP_exp.
  assert (Hinner : muIPV_nd G [] (FmEq TyN1 (TmAdd (TmMul a a) (TmAdd (TmMul a d) (TmMul d d)))
                                            (TmAdd P (TmMul d d)))).
  { eapply ipv_eq_trans; [apply ipv_eq_sym; exact Ha_inner |].
    apply ipv_add_cong; [apply ipv_eq_sym; exact HP_exp | apply ND_EqI; [constructor | solve_ty]]. }
  assert (Hr3 : muIPV_nd G [] (FmEq TyN1 (TmAdd P (TmAdd (TmMul a a) (TmAdd (TmMul a d) (TmMul d d))))
                                         (TmAdd P (TmAdd P (TmMul d d)))))
    by (apply ipv_add_cong; [apply ND_EqI; [constructor | solve_ty] | exact Hinner]).
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 P P (TmMul d d) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) add_assoc_prv) as Hr4.
  simpl in Hr4.
  assert (Htot : muIPV_nd G [] (FmEq TyN1 (TmAdd (TmMul a a) (TmMul b b))
                                          (TmAdd (TmAdd P P) (TmMul d d)))).
  { eapply ipv_eq_trans; [exact Hr1 |].
    eapply ipv_eq_trans; [exact Hr2 |].
    eapply ipv_eq_trans; [exact Hr3 | apply ipv_eq_sym; exact Hr4]. }
  pose proof (ipv_inst2 G [] TyN1 TyN1 (TmAdd P P) (TmMul d d) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) le_add_r_prv) as Hle.
  simpl in Hle.
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Htot | exact Hle].
Qed.

Local Lemma two_ab_le_when_le_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1
             (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 1)))
             (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 1) (TmVar 1))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1]).
  set (Goal := FmSub TyN1 TyN1
                 (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 1)))
                 (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 1) (TmVar 1)))).
  apply ND_ImpI; [solve_wf |].
  set (D := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]).
  assert (HD : Forall (wf_fm G) D) by solve_del.
  pose proof (ipv_inst2 G D TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD ltac:(solve_ty) ltac:(solve_ty) le_exists_diff_rev_prv) as Hdiff.
  cbn [fm_subst] in Hdiff; rewrite fm_subst_BExistsSub in Hdiff; cbn [fm_subst tm_subst scons up_tm tm_ren tm_shift] in Hdiff.
  assert (Hex : muIPV_nd G D (FmBExistsSub TyN1 TyN1 (TmVar 1) (FmEq TyN1 (TmVar 2) (TmAdd (TmVar 1) (TmVar 0)))))
    by (eapply ND_ImpE; [exact Hdiff | apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]]).
  eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
            G D TyN1 TyN1 (TmVar 1) (FmEq TyN1 (TmVar 2) (TmAdd (TmVar 1) (TmVar 0))) Goal);
    [unfold Goal; solve_wf | solve_ty | exact Hex |].
  unfold Goal; cbn [fm_shift fm_ren tm_ren].
  set (G1 := [TyN1; TyN1; TyN1]).
  set (D1 := FmSub TyN1 TyN1 (TmVar 0) (TmVar 2)
             :: FmEq TyN1 (TmVar 2) (TmAdd (TmVar 1) (TmVar 0))
             :: map fm_shift D).
  assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, G1; solve_del).
  assert (Hbeq : muIPV_nd G1 D1 (FmEq TyN1 (TmVar 2) (TmAdd (TmVar 1) (TmVar 0))))
    by (apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity]).
  assert (Har : muIPV_nd G1 D1 (FmEq TyN1 (TmVar 1) (TmVar 1)))
    by (apply ND_EqI; [exact HD1 | solve_ty]).
  assert (Hab_eq : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmVar 1) (TmVar 2)) (TmMul (TmVar 1) (TmAdd (TmVar 1) (TmVar 0)))))
    by (apply ipv_mul_cong; [exact Har | exact Hbeq]).
  assert (Hlhs_eq : muIPV_nd G1 D1
                      (FmEq TyN1 (TmAdd (TmMul (TmVar 1) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))
                                 (TmAdd (TmMul (TmVar 1) (TmAdd (TmVar 1) (TmVar 0))) (TmMul (TmVar 1) (TmAdd (TmVar 1) (TmVar 0))))))
    by (apply ipv_add_cong; exact Hab_eq).
  assert (Hrhs_eq : muIPV_nd G1 D1
                      (FmEq TyN1 (TmAdd (TmMul (TmVar 1) (TmVar 1)) (TmMul (TmVar 2) (TmVar 2)))
                                 (TmAdd (TmMul (TmVar 1) (TmVar 1)) (TmMul (TmAdd (TmVar 1) (TmVar 0)) (TmAdd (TmVar 1) (TmVar 0))))))
    by (apply ipv_add_cong; [apply ipv_mul_cong; exact Har | apply ipv_mul_cong; exact Hbeq]).
  pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD1 ltac:(solve_ty) ltac:(solve_ty) two_ab_add_d_ident_prv) as Hid.
  simpl in Hid.
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hrhs_eq |].
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hlhs_eq | exact Hid].
Qed.

Theorem two_ab_le_sq_add_sq :
  fp_prv __fp_ipv [TyN1; TyN1]
    (FmSub TyN1 TyN1
      (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 1)))
      (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 1) (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1]).
  pose proof (prv_to_ipv G [] _ (Forall_nil _) le_total_prv) as Htot.
  eapply ND_OrE; [exact Htot | |].
  - set (D1 := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]).
    assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    eapply ND_ImpE;
      [ apply prv_to_ipv; [exact HD1 | exact two_ab_le_when_le_prv]
      | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity] ].
  - set (D1 := [FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)]).
    assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    pose proof (ipv_inst2 G D1 TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD1 ltac:(solve_ty) ltac:(solve_ty) two_ab_le_when_le_prv) as Hrev.
    simpl in Hrev.
    assert (Hba : muIPV_nd G D1
                    (FmSub TyN1 TyN1
                      (TmAdd (TmMul (TmVar 1) (TmVar 0)) (TmMul (TmVar 1) (TmVar 0)))
                      (TmAdd (TmMul (TmVar 1) (TmVar 1)) (TmMul (TmVar 0) (TmVar 0)))))
      by (eapply ND_ImpE; [exact Hrev | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]]).
    pose proof (ipv_inst2 G D1 TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD1 ltac:(solve_ty) ltac:(solve_ty) mul_comm_prv) as Hmc.
    simpl in Hmc.
    pose proof (ipv_inst2 G D1 TyN1 TyN1 (TmMul (TmVar 1) (TmVar 1)) (TmMul (TmVar 0) (TmVar 0)) _
                  HD1 ltac:(solve_ty) ltac:(solve_ty) add_comm_prv) as Hac.
    simpl in Hac.
    eapply ipv_sub_eq_r; [exact Hac |].
    eapply ipv_sub_eq_l; [apply ipv_add_cong; exact Hmc | exact Hba].
Qed.

(* ========================================================================= *)
(* Functorial Map on Closed Sort TyN1 & Generic List(N1) Unfolding           *)
(* ========================================================================= *)

Local Lemma map_TyN1_id_prv : forall G alpha beta br,
  wf_ctx G = true ->
  is_closed alpha = true ->
  is_closed beta = true ->
  has_type (alpha :: G) br beta ->
  muIPV_prv (TyN1 :: G)
    (FmEq TyN1 (TmMap TyN1 (TmVar 0) [tm_ren (up_ren S) br]) (TmVar 0)).
Proof.
  intros G alpha beta br Hctx Halp Hbet Hbr.
  set (br1 := tm_ren (up_ren S) br).
  assert (Hbr1 : has_type (alpha :: TyN1 :: G) br1 beta).
  { unfold br1; apply (has_type_ren (alpha :: G) (alpha :: TyN1 :: G) (up_ren S) br beta Hbr);
      [solve_ctx | intros [|k] s Hk; exact Hk]. }
  assert (Hmap_v0 : forall G0 b0,
    wf_ctx G0 = true ->
    has_type (alpha :: TyN1 :: G0) b0 beta ->
    has_type (TyN1 :: G0) (TmMap TyN1 (TmVar 0) [b0]) TyN1).
  { intros G0 b0 Hc0 Hb0.
    change TyN1 with (ty_inst [beta] TyN1) at 3.
    apply (T_Map (TyN1 :: G0) TyN1 [alpha] [beta] (TmVar 0) [b0]);
      [ apply wf_ctx_cons; [reflexivity | exact Hc0]
      | reflexivity
      | simpl; rewrite Halp; reflexivity
      | simpl; rewrite Hbet; reflexivity
      | reflexivity
      | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc0] | reflexivity]
      | apply TB_Cons; [exact Hb0 | apply TB_Nil] ]. }
  set (phi := FmEq TyN1 (TmMap TyN1 (TmVar 0) [br1]) (TmVar 0)).
  apply (n1_ind_apply G phi).
  - unfold phi; apply WF_Eq;
      [ apply Hmap_v0; [exact Hctx | exact Hbr1]
      | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ].
  - unfold phi; solve_d0.
  - (* Base: x = TmZeroN1 *)
    unfold phi, fm_subst0; cbn [fm_subst tm_subst map scons].
    unfold br1; rewrite tm_subst0_up_ren_S.
    set (br0 := TmMap TyN1 (TmVar 0) [tm_ren (up_ren S) br]).
    assert (Hbr_1 : has_type_branches G [alpha] [beta] [br])
      by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
    assert (Hbr_2 : has_type_branches G [TyN1; alpha] [TyN1; beta] [br0; br])
      by (apply TB_Cons; [apply Hmap_v0; [exact Hctx | exact Hbr1] | exact Hbr_1]).
    assert (Hinl : has_type G (TmInl TyOne TyN1 TmUnit) (unfold_mu FN1))
      by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
    assert (Hmu : muIPV_nd G []
                    (FmEq TyN1 (TmMap TyN1 TmZeroN1 [br])
                      (TmIn FN1 (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [br0; br])))).
    { apply ND_Ax; [constructor |].
      exact (Ax_D5_Mu Intuitionistic G FN1 [alpha] [beta] [br] (TmInl TyOne TyN1 TmUnit)
               Hctx eq_refl
               ltac:(simpl; rewrite Halp; reflexivity)
               ltac:(simpl; rewrite Hbet; reflexivity)
               eq_refl Hbr_1 Hinl). }
    assert (HsumL : muIPV_nd G []
                      (FmEq (TySum TyOne TyN1)
                        (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [br0; br])
                        (TmInl TyOne TyN1 (TmMap TyOne TmUnit [br0; br])))).
    { apply ND_Ax; [constructor |].
      exact (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1; alpha] [TyN1; beta] [br0; br] TmUnit
               Hctx eq_refl eq_refl
               ltac:(simpl; rewrite Halp; reflexivity)
               ltac:(simpl; rewrite Hbet; reflexivity)
               eq_refl Hbr_2 (T_Unit G Hctx)). }
    assert (Hone : muIPV_nd G [] (FmEq TyOne (TmMap TyOne TmUnit [br0; br]) TmUnit)).
    { apply ND_Ax; [constructor |].
      exact (Ax_D5_One Intuitionistic G [TyN1; alpha] [TyN1; beta] [br0; br]
               Hctx
               ltac:(simpl; rewrite Halp; reflexivity)
               ltac:(simpl; rewrite Hbet; reflexivity)
               eq_refl Hbr_2). }
    assert (Hf_inl : has_type (TyOne :: G) (TmInl TyOne TyN1 (TmVar 0)) (TySum TyOne TyN1))
      by (apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G [] TyOne (TySum TyOne TyN1) _ _ _ Hf_inl Hone) as Hinl_eq.
    unfold tm_subst0 in Hinl_eq; simpl in Hinl_eq.
    assert (Hf_in : has_type (TySum TyOne TyN1 :: G) (TmIn FN1 (TmVar 0)) TyN1)
      by (apply T_In; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G [] (TySum TyOne TyN1) TyN1 _ _ _ Hf_in (ipv_eq_trans _ _ _ _ _ _ HsumL Hinl_eq)) as Hin_eq.
    unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
    eapply ipv_eq_trans; [exact Hmu | exact Hin_eq].
  - (* Step: x -> TmSucc (TmVar 0) *)
    unfold phi at 2; cbn [fm_subst tm_subst map scons].
    assert (Hsub_br1 : tm_subst (up_tm (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i)))) br1 = br1).
    { unfold br1; rewrite tm_subst_ren, tm_ren_as_subst.
      apply tm_subst_ext; intros [|k]; reflexivity. }
    rewrite Hsub_br1.
    set (G1 := TyN1 :: G).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    set (D1 := [phi]).
    assert (HD1 : Forall (wf_fm G1) D1).
    { constructor; [| constructor].
      unfold phi; apply WF_Eq;
        [ apply Hmap_v0; [exact Hctx | exact Hbr1]
        | apply T_Var; [exact Hctx1 | reflexivity] ]. }
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmMap TyN1 (TmVar 0) [br1]) (TmVar 0)))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    set (br1_2 := tm_ren (up_ren S) br1).
    assert (Hbr1_2 : has_type (alpha :: TyN1 :: G1) br1_2 beta).
    { unfold br1_2; apply (has_type_ren (alpha :: G1) (alpha :: TyN1 :: G1) (up_ren S) br1 beta Hbr1);
        [unfold G1; solve_ctx | intros [|k] s Hk; exact Hk]. }
    set (br1_0 := TmMap TyN1 (TmVar 0) [br1_2]).
    assert (Hbr_s1 : has_type_branches G1 [alpha] [beta] [br1])
      by (apply TB_Cons; [exact Hbr1 | apply TB_Nil]).
    assert (Hbr_s2 : has_type_branches G1 [TyN1; alpha] [TyN1; beta] [br1_0; br1])
      by (apply TB_Cons; [apply Hmap_v0; [exact Hctx1 | exact Hbr1_2] | exact Hbr_s1]).
    assert (Hv0 : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hinr : has_type G1 (TmInr TyOne TyN1 (TmVar 0)) (unfold_mu FN1))
      by (apply T_Inr; [reflexivity | exact Hv0]).
    assert (Hmu : muIPV_nd G1 D1
                    (FmEq TyN1 (TmMap TyN1 (TmSucc (TmVar 0)) [br1])
                      (TmIn FN1 (TmMap FN1 (TmInr TyOne TyN1 (TmVar 0)) [br1_0; br1])))).
    { apply ND_Ax; [exact HD1 |].
      exact (Ax_D5_Mu Intuitionistic G1 FN1 [alpha] [beta] [br1] (TmInr TyOne TyN1 (TmVar 0))
               Hctx1 eq_refl
               ltac:(simpl; rewrite Halp; reflexivity)
               ltac:(simpl; rewrite Hbet; reflexivity)
               eq_refl Hbr_s1 Hinr). }
    assert (HsumR : muIPV_nd G1 D1
                      (FmEq (TySum TyOne TyN1)
                        (TmMap FN1 (TmInr TyOne TyN1 (TmVar 0)) [br1_0; br1])
                        (TmInr TyOne TyN1 (TmMap (TyVar 0) (TmVar 0) [br1_0; br1])))).
    { apply ND_Ax; [exact HD1 |].
      exact (Ax_D5_SumR Intuitionistic G1 TyOne (TyVar 0) [TyN1; alpha] [TyN1; beta] [br1_0; br1] (TmVar 0)
               Hctx1 eq_refl eq_refl
               ltac:(simpl; rewrite Halp; reflexivity)
               ltac:(simpl; rewrite Hbet; reflexivity)
               eq_refl Hbr_s2 Hv0). }
    assert (Hvar : muIPV_nd G1 D1
                     (FmEq TyN1 (TmMap (TyVar 0) (TmVar 0) [br1_0; br1]) (tm_subst0 (TmVar 0) br1_0))).
    { apply ND_Ax; [exact HD1 |].
      exact (Ax_D5_Var Intuitionistic G1 [TyN1; alpha] [TyN1; beta] [br1_0; br1] 0 TyN1 TyN1 br1_0 (TmVar 0)
               Hctx1
               ltac:(simpl; rewrite Halp; reflexivity)
               ltac:(simpl; rewrite Hbet; reflexivity)
               eq_refl Hbr_s2 eq_refl eq_refl eq_refl Hv0). }
    unfold br1_0, br1_2 in Hvar; cbn [tm_subst0 tm_subst map scons] in Hvar.
    rewrite tm_subst0_up_ren_S in Hvar.
    pose proof (ipv_eq_trans _ _ _ _ _ _ Hvar HIH) as Hvar_id.
    assert (Hf_inr : has_type (TyN1 :: G1) (TmInr TyOne TyN1 (TmVar 0)) (TySum TyOne TyN1))
      by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx1] | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 TyN1 (TySum TyOne TyN1) _ _ _ Hf_inr Hvar_id) as Hinr_eq.
    unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
    assert (Hf_in : has_type (TySum TyOne TyN1 :: G1) (TmIn FN1 (TmVar 0)) TyN1)
      by (apply T_In; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx1] | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 (TySum TyOne TyN1) TyN1 _ _ _ Hf_in (ipv_eq_trans _ _ _ _ _ _ HsumR Hinr_eq)) as Hin_eq.
    unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
    eapply ipv_eq_trans; [exact Hmu | exact Hin_eq].
Qed.

Local Lemma map_TyN1_id_nd : forall G Delta alpha beta br x,
  is_closed alpha = true ->
  is_closed beta = true ->
  Forall (wf_fm G) Delta ->
  has_type (alpha :: G) br beta ->
  has_type G x TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmMap TyN1 x [br]) x).
Proof.
  intros G Delta alpha beta br x Halp Hbet HDel Hbr Hx.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  pose proof (map_TyN1_id_prv G alpha beta br Hctx Halp Hbet Hbr) as Hprv.
  pose proof (hilbert_subst0 Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)
                G TyN1 _ x Hprv Hx) as Hsub.
  unfold fm_subst0 in Hsub; cbn [fm_subst tm_subst map scons] in Hsub.
  rewrite tm_subst0_up_ren_S in Hsub.
  apply prv_to_ipv; [exact HDel | exact Hsub].
Qed.

Local Lemma iter_rbranch_nil_nd : forall rbranch G Delta rho_b b,
  tm_ren (up_ren S) rbranch = rbranch ->
  tm_subst (up_tm (scons TmUnit TmVar)) rbranch = rbranch ->
  (forall G0, wf_ctx G0 = true -> has_type (TyProd TyN1 TyN1 :: G0) rbranch TyN1) ->
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm TmZeroN1) (TmNorm b)) ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmIter (FList TyN1) TyN1 (TmNil TyN1) (TmCase (TmVar 0) TmZeroN1 rbranch) b) TmZeroN1).
Proof.
  intros rbranch G Delta rho_b b Hren Hsub_u Hr HDel Hb Hguard0.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  set (step := TmCase (TmVar 0) TmZeroN1 rbranch).
  assert (Hstep_ren : tm_ren (up_ren S) step = step).
  { unfold step; cbn [tm_ren]; f_equal.
    rewrite <- Hren at 1; rewrite tm_ren_comp.
    transitivity (tm_ren (up_ren S) (tm_ren (up_ren S) rbranch));
      [rewrite tm_ren_comp; apply tm_ren_ext; intros [|k]; reflexivity | rewrite !Hren; reflexivity]. }
  assert (Hstep_ty : forall G0, wf_ctx G0 = true -> has_type (ty_subst0 TyN1 (FList TyN1) :: G0) step TyN1)
    by (intros G0 Hc0; apply has_type_rbranch_step; [exact Hren | exact Hr | exact Hc0]).
  set (br := TmIter (FList TyN1) TyN1 (TmVar 0) (tm_ren (up_ren S) step) (tm_shift b)).
  assert (Hbr0 : has_type (TyList TyN1 :: G) br TyN1).
  { unfold br; rewrite Hstep_ren.
    eapply T_Iter;
      [ reflexivity
      | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]
      | apply Hstep_ty; apply wf_ctx_cons; [reflexivity | exact Hctx]
      | apply has_type_weaken; [reflexivity | exact Hb] ]. }
  assert (Hbr : has_type_branches G [TyList TyN1] [TyN1] [br])
    by (apply TB_Cons; [exact Hbr0 | apply TB_Nil]).
  assert (HD5 : muIPV_nd G Delta
                  (FmEq (TySum TyOne (TyProd TyN1 TyN1))
                    (TmMap (FList TyN1) (TmInl TyOne (TyProd TyN1 (TyList TyN1)) TmUnit) [br])
                    (TmInl TyOne (TyProd TyN1 TyN1) (TmMap TyOne TmUnit [br])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift TyN1) (TyVar 0))
             [TyList TyN1] [TyN1] [br] TmUnit Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr (T_Unit G Hctx)). }
  assert (Hmap1 : has_type G (TmMap TyOne TmUnit [br]) TyOne).
  { change TyOne with (ty_inst [TyN1] TyOne) at 2.
    apply (T_Map G TyOne [TyList TyN1] [TyN1] TmUnit [br] Hctx eq_refl eq_refl eq_refl eq_refl (T_Unit G Hctx) Hbr). }
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd TyN1 TyN1)) TyN1 step _ _ (Hstep_ty G Hctx) HD5) as Hc1.
  assert (Hbeta : muIPV_nd G Delta
                    (FmEq TyN1
                      (tm_subst0 (TmInl TyOne (TyProd TyN1 TyN1) (TmMap TyOne TmUnit [br])) step)
                      TmZeroN1)).
  { unfold step; cbn [tm_subst0 tm_subst].
    assert (Hrb_eq : tm_subst (up_tm (scons (TmInl TyOne (TyProd TyN1 TyN1) (TmMap TyOne TmUnit [br])) TmVar)) rbranch = rbranch)
      by (rewrite <- Hren at 1; apply tm_subst0_up_ren_S).
    rewrite Hrb_eq.
    change TmZeroN1 with (tm_subst0 (TmMap TyOne TmUnit [br]) TmZeroN1) at 2.
    apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyN1 TyN1) TyN1 (TmMap TyOne TmUnit [br]) TmZeroN1 rbranch eq_refl Hmap1).
    - apply has_type_ZeroN1; solve_ctx.
    - apply Hr; solve_ctx. }
  assert (Hcand_eq : muIPV_nd G Delta
                       (FmEq TyN1
                         (iter_step_cand (FList TyN1) TyN1 (TmInl TyOne (TyProd TyN1 (TyList TyN1)) TmUnit) step b)
                         TmZeroN1))
    by (unfold iter_step_cand; fold br; eapply ipv_eq_trans; [exact Hc1 | exact Hbeta]).
  assert (Hguard : muIPV_nd G Delta
                     (FmSub TyN1 TyN1
                       (TmNorm (iter_step_cand (FList TyN1) TyN1 (TmInl TyOne (TyProd TyN1 (TyList TyN1)) TmUnit) step b))
                       (TmNorm b)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hcand_eq | exact Hguard0]).
  assert (HI1 : muIPV_nd G Delta
                  (FmImp
                    (FmSub TyN1 TyN1
                      (TmNorm (iter_step_cand (FList TyN1) TyN1 (TmInl TyOne (TyProd TyN1 (TyList TyN1)) TmUnit) step b))
                      (TmNorm b))
                    (FmEq TyN1
                      (TmIter (FList TyN1) TyN1 (TmNil TyN1) step b)
                      (iter_step_cand (FList TyN1) TyN1 (TmInl TyOne (TyProd TyN1 (TyList TyN1)) TmUnit) step b)))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_I1 Intuitionistic G (FList TyN1) TyN1 rho_b (TmInl TyOne (TyProd TyN1 (TyList TyN1)) TmUnit) step b
             eq_refl eq_refl);
      [solve_ty | apply Hstep_ty; exact Hctx | exact Hb]. }
  eapply ipv_eq_trans; [eapply ND_ImpE; [exact HI1 | exact Hguard] | exact Hcand_eq].
Qed.

Local Lemma iter_rbranch_cons_nd : forall rbranch G Delta rho_b b x xs target,
  tm_ren (up_ren S) rbranch = rbranch ->
  (forall G0, wf_ctx G0 = true -> has_type (TyProd TyN1 TyN1 :: G0) rbranch TyN1) ->
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  has_type G xs (TyList TyN1) ->
  has_type G b rho_b ->
  muIPV_nd G Delta
    (FmEq TyN1
      (tm_subst0 (TmPair x (TmIter (FList TyN1) TyN1 xs (TmCase (TmVar 0) TmZeroN1 rbranch) b)) rbranch)
      target) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm target) (TmNorm b)) ->
  muIPV_nd G Delta
    (FmEq TyN1
      (TmIter (FList TyN1) TyN1 (TmCons TyN1 x xs) (TmCase (TmVar 0) TmZeroN1 rbranch) b)
      target).
Proof.
  intros rbranch G Delta rho_b b x xs target Hren Hr HDel Hx Hxs Hb Hred Hguard_t.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  set (step := TmCase (TmVar 0) TmZeroN1 rbranch).
  set (rec_xs := TmIter (FList TyN1) TyN1 xs step b).
  assert (Hstep_ren : tm_ren (up_ren S) step = step).
  { unfold step; cbn [tm_ren]; f_equal.
    rewrite <- Hren at 1; rewrite tm_ren_comp.
    transitivity (tm_ren (up_ren S) (tm_ren (up_ren S) rbranch));
      [rewrite tm_ren_comp; apply tm_ren_ext; intros [|k]; reflexivity | rewrite !Hren; reflexivity]. }
  assert (Hstep_ty : forall G0, wf_ctx G0 = true -> has_type (ty_subst0 TyN1 (FList TyN1) :: G0) step TyN1)
    by (intros G0 Hc0; apply has_type_rbranch_step; [exact Hren | exact Hr | exact Hc0]).
  assert (Hrec_ty : has_type G rec_xs TyN1)
    by (unfold rec_xs; eapply T_Iter; [reflexivity | exact Hxs | apply Hstep_ty; exact Hctx | exact Hb]).
  set (br := TmIter (FList TyN1) TyN1 (TmVar 0) (tm_ren (up_ren S) step) (tm_shift b)).
  assert (Hbr0 : has_type (TyList TyN1 :: G) br TyN1).
  { unfold br; rewrite Hstep_ren.
    eapply T_Iter;
      [ reflexivity
      | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]
      | apply Hstep_ty; apply wf_ctx_cons; [reflexivity | exact Hctx]
      | apply has_type_weaken; [reflexivity | exact Hb] ]. }
  assert (Hbr : has_type_branches G [TyList TyN1] [TyN1] [br])
    by (apply TB_Cons; [exact Hbr0 | apply TB_Nil]).
  assert (HD5r : muIPV_nd G Delta
                   (FmEq (TySum TyOne (TyProd TyN1 TyN1))
                     (TmMap (FList TyN1) (TmInr TyOne (TyProd TyN1 (TyList TyN1)) (TmPair x xs)) [br])
                     (TmInr TyOne (TyProd TyN1 TyN1)
                       (TmMap (TyProd (ty_shift TyN1) (TyVar 0)) (TmPair x xs) [br])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift TyN1) (TyVar 0))
             [TyList TyN1] [TyN1] [br] (TmPair x xs) Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr (T_Pair _ _ _ _ _ Hx Hxs)). }
  assert (HD5p : muIPV_nd G Delta
                   (FmEq (TyProd TyN1 TyN1)
                     (TmMap (TyProd (ty_shift TyN1) (TyVar 0)) (TmPair x xs) [br])
                     (TmPair (TmMap TyN1 x [br]) (TmMap (TyVar 0) xs [br])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_Prod Intuitionistic G (ty_shift TyN1) (TyVar 0)
             [TyList TyN1] [TyN1] [br] x xs Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr Hx Hxs). }
  pose proof (map_TyN1_id_nd G Delta (TyList TyN1) TyN1 br x eq_refl eq_refl HDel Hbr0 Hx) as HD5x.
  assert (HD5v : muIPV_nd G Delta (FmEq TyN1 (TmMap (TyVar 0) xs [br]) rec_xs)).
  { assert (Hsub_br : tm_subst0 xs br = rec_xs)
      by (unfold br, rec_xs, tm_subst0; cbn [tm_subst scons]; rewrite tm_subst0_up_ren_S, tm_subst_scons_shift; reflexivity).
    rewrite <- Hsub_br.
    apply ND_Ax; [exact HDel |].
    exact (Ax_D5_Var Intuitionistic G [TyList TyN1] [TyN1] [br] 0 (TyList TyN1) TyN1 br xs
             Hctx eq_refl eq_refl eq_refl Hbr eq_refl eq_refl eq_refl Hxs). }
  pose proof (ipv_eq_trans _ _ _ _ _ _ HD5p (ipv_pair_cong _ _ _ _ _ _ _ _ HD5x HD5v)) as Hpair_eq.
  assert (Hf_inr : has_type (TyProd TyN1 TyN1 :: G) (TmInr TyOne (TyProd TyN1 TyN1) (TmVar 0)) (TySum TyOne (TyProd TyN1 TyN1)))
    by (apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta (TyProd TyN1 TyN1) (TySum TyOne (TyProd TyN1 TyN1)) _ _ _ Hf_inr Hpair_eq) as Hinr_eq.
  unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd TyN1 TyN1)) TyN1 step _ _ (Hstep_ty G Hctx)
                (ipv_eq_trans _ _ _ _ _ _ HD5r Hinr_eq)) as Hc1.
  assert (Hbeta : muIPV_nd G Delta
                    (FmEq TyN1
                      (tm_subst0 (TmInr TyOne (TyProd TyN1 TyN1) (TmPair x rec_xs)) step)
                      (tm_subst0 (TmPair x rec_xs) rbranch))).
  { unfold step; cbn [tm_subst0 tm_subst].
    assert (Hrb_eq : tm_subst (up_tm (scons (TmInr TyOne (TyProd TyN1 TyN1) (TmPair x rec_xs)) TmVar)) rbranch = rbranch)
      by (rewrite <- Hren at 1; apply tm_subst0_up_ren_S).
    rewrite Hrb_eq.
    apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyN1 TyN1) TyN1 (TmPair x rec_xs) TmZeroN1 rbranch eq_refl (T_Pair _ _ _ _ _ Hx Hrec_ty)).
    - apply has_type_ZeroN1; solve_ctx.
    - apply Hr; solve_ctx. }
  assert (Hcand_eq : muIPV_nd G Delta
                       (FmEq TyN1
                         (iter_step_cand (FList TyN1) TyN1 (TmInr TyOne (TyProd TyN1 (TyList TyN1)) (TmPair x xs)) step b)
                         target)).
  { unfold iter_step_cand; fold br.
    eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hbeta | exact Hred]]. }
  assert (Hguard : muIPV_nd G Delta
                     (FmSub TyN1 TyN1
                       (TmNorm (iter_step_cand (FList TyN1) TyN1 (TmInr TyOne (TyProd TyN1 (TyList TyN1)) (TmPair x xs)) step b))
                       (TmNorm b)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hcand_eq | exact Hguard_t]).
  assert (HI1 : muIPV_nd G Delta
                  (FmImp
                    (FmSub TyN1 TyN1
                      (TmNorm (iter_step_cand (FList TyN1) TyN1 (TmInr TyOne (TyProd TyN1 (TyList TyN1)) (TmPair x xs)) step b))
                      (TmNorm b))
                    (FmEq TyN1
                      (TmIter (FList TyN1) TyN1 (TmCons TyN1 x xs) step b)
                      (iter_step_cand (FList TyN1) TyN1 (TmInr TyOne (TyProd TyN1 (TyList TyN1)) (TmPair x xs)) step b)))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_I1 Intuitionistic G (FList TyN1) TyN1 rho_b
             (TmInr TyOne (TyProd TyN1 (TyList TyN1)) (TmPair x xs)) step b eq_refl eq_refl);
      [solve_ty | apply Hstep_ty; exact Hctx | exact Hb]. }
  eapply ipv_eq_trans; [eapply ND_ImpE; [exact HI1 | exact Hguard] | exact Hcand_eq].
Qed.

(* ========================================================================= *)
(* Unfolding Equations for sum_vals                                          *)
(* ========================================================================= *)

Local Lemma sum_vals_B_nil_nd : forall G Delta rho_b b,
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  muIPV_nd G Delta (FmSub (TyList TyN1) rho_b (TmNil TyN1) b) ->
  muIPV_nd G Delta (FmEq TyN1 (sum_vals_B b (TmNil TyN1)) TmZeroN1).
Proof.
  intros G Delta rho_b b HDel Hb Hsub.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  eapply iter_rbranch_nil_nd;
    [reflexivity | reflexivity | apply has_type_sum_vals_rbranch | exact HDel | exact Hb |].
  eapply ipv_sub_eq_l;
    [ apply ipv_eq_sym, (norm_ZeroN1_eq_Nil_nd G Delta TyN1 eq_refl Hctx HDel)
    | eapply ipv_norm_mono; exact Hsub ].
Qed.

Theorem sum_vals_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 (sum_vals (TmNil TyN1)) TmZeroN1).
Proof.
  apply ipv_to_prv.
  unfold sum_vals.
  eapply sum_vals_B_nil_nd; [constructor | solve_ty | apply sub_refl_nd; [reflexivity | constructor | solve_ty]].
Qed.

Local Lemma sum_vals_rbranch_red_nd : forall G Delta x r,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  has_type G r TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (tm_subst0 (TmPair x r) sum_vals_rbranch) (TmAdd x r)).
Proof.
  intros G Delta x r HDel Hx Hr.
  unfold sum_vals_rbranch, tm_subst0; simpl.
  apply ipv_add_cong;
    [ apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyN1 TyN1 x r Hx Hr)]
    | apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyN1 TyN1 x r Hx Hr)] ].
Qed.

Local Lemma sum_vals_cand_norm_le_cons_nd : forall G Delta x xs r,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  has_type G xs (TyList TyN1) ->
  has_type G r TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm xs)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmAdd x r)) (TmNorm (TmCons TyN1 x xs))).
Proof.
  intros G Delta x xs r HDel Hx Hxs Hr Hr_xs.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 x r _ HDel Hx Hr norm_add_le_prv) as Hna; simpl in Hna.
  assert (Hadd_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm x) (TmNorm r)) (TmAdd (TmNorm x) (TmNorm xs))))
    by (apply ipv_add_le_mono; [apply sub_refl_nd; [reflexivity | exact HDel | solve_ty] | exact Hr_xs]).
  pose proof (le_sss_nd G Delta (TmAdd (TmNorm x) (TmNorm xs)) HDel ltac:(solve_ty)) as Hsss.
  pose proof (norm_Cons_eq_nd G Delta TyN1 x xs HDel Hx Hxs) as Hnc.
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hnc |].
  eapply ipv_sub_trans; [exact Hna | eapply ipv_sub_trans; [exact Hadd_le | exact Hsss]].
Qed.

Local Lemma sum_vals_B_norm_prv : forall rho_b,
  is_closed rho_b = true ->
  muIPV_prv [TyList TyN1; rho_b]
    (FmImp (FmSub (TyList TyN1) rho_b (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1 (TmNorm (sum_vals_B (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))).
Proof.
  intros rho_b Hrb.
  apply (list_ind_apply [rho_b] TyN1
           (FmImp (FmSub (TyList TyN1) rho_b (TmVar 0) (TmVar 1))
                  (FmSub TyN1 TyN1 (TmNorm (sum_vals_B (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0))))).
  - reflexivity.
  - apply WF_Imp; [apply WF_Sub; solve_ty | apply WF_Sub; eapply T_Norm; [eapply has_type_sum_vals_B; solve_ty | solve_ty]].
  - solve_d0.
  - unfold fm_subst0; simpl.
    assert (Hb : has_type [rho_b] (TmVar 0) rho_b) by (apply T_Var; [solve_ctx | reflexivity]).
    apply ND_ImpI; [apply WF_Sub; [solve_ty | exact Hb] |].
    set (D0 := [FmSub (TyList TyN1) rho_b (TmNil TyN1) (TmVar 0)]).
    assert (HD0 : Forall (wf_fm [rho_b]) D0) by (unfold D0; constructor; [apply WF_Sub; [solve_ty | exact Hb] | constructor]).
    assert (Hsub0 : muIPV_nd [rho_b] D0 (FmSub (TyList TyN1) rho_b (TmNil TyN1) (TmVar 0)))
      by (apply ND_Hyp; [solve_ctx | exact HD0 | left; reflexivity]).
    pose proof (sum_vals_B_nil_nd [rho_b] D0 rho_b (TmVar 0) HD0 Hb Hsub0) as Heq0.
    pose proof (ipv_eq_trans _ _ _ _ _ _
                  (ipv_norm_cong _ _ _ _ _ Heq0)
                  (norm_ZeroN1_eq_Nil_nd [rho_b] D0 TyN1 eq_refl ltac:(solve_ctx) HD0)) as Hneq.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hneq | apply sub_refl_nd; [reflexivity | exact HD0 | solve_ty]].
  - simpl.
    set (G1 := [TyList TyN1; TyN1; rho_b]).
    assert (Hctx1 : wf_ctx G1 = true) by (unfold G1; solve_ctx).
    assert (Hxs : has_type G1 (TmVar 0) (TyList TyN1)) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hx : has_type G1 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hb : has_type G1 (TmVar 2) rho_b) by (apply T_Var; [exact Hctx1 | reflexivity]).
    set (IHf := FmImp (FmSub (TyList TyN1) rho_b (TmVar 0) (TmVar 2))
                      (FmSub TyN1 TyN1 (TmNorm (sum_vals_B (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0)))).
    assert (HwIH : wf_fm G1 IHf)
      by (apply WF_Imp; [apply WF_Sub; assumption | apply WF_Sub; eapply T_Norm; [eapply has_type_sum_vals_B; eassumption | exact Hxs]]).
    apply ND_ImpI; [apply WF_Sub; [apply has_type_Cons; assumption | exact Hb] |].
    set (D1 := [FmSub (TyList TyN1) rho_b (TmCons TyN1 (TmVar 1) (TmVar 0)) (TmVar 2); IHf]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [apply has_type_Cons; assumption | exact Hb] | constructor; [exact HwIH | constructor]]).
    assert (Hc_sub_b : muIPV_nd G1 D1 (FmSub (TyList TyN1) rho_b (TmCons TyN1 (TmVar 1) (TmVar 0)) (TmVar 2)))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    assert (Hxs_sub_b : muIPV_nd G1 D1 (FmSub (TyList TyN1) rho_b (TmVar 0) (TmVar 2)))
      by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HD1 | exact Hx | exact Hxs] | exact Hc_sub_b]).
    assert (Hr_le_xs : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm (sum_vals_B (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0))))
      by (eapply ND_ImpE; [apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hxs_sub_b]).
    pose proof (sum_vals_cand_norm_le_cons_nd G1 D1 (TmVar 1) (TmVar 0) (sum_vals_B (TmVar 2) (TmVar 0))
                  HD1 Hx Hxs (has_type_sum_vals_B _ _ _ _ Hxs Hb) Hr_le_xs) as Hcand_le_c.
    pose proof (ipv_sub_trans _ _ _ _ _ _ _ _ Hcand_le_c (ipv_norm_mono _ _ _ _ _ _ Hc_sub_b)) as Hcand_le_b.
    pose proof (iter_rbranch_cons_nd sum_vals_rbranch G1 D1 rho_b (TmVar 2) (TmVar 1) (TmVar 0)
                  (TmAdd (TmVar 1) (sum_vals_B (TmVar 2) (TmVar 0)))
                  eq_refl has_type_sum_vals_rbranch HD1 Hx Hxs Hb
                  (sum_vals_rbranch_red_nd G1 D1 _ _ HD1 Hx (has_type_sum_vals_B _ _ _ _ Hxs Hb))
                  Hcand_le_b) as Hunf.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hunf | exact Hcand_le_c].
Qed.

Local Lemma sum_vals_B_cons_nd : forall G Delta rho_b b x xs,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  has_type G xs (TyList TyN1) ->
  has_type G b rho_b ->
  muIPV_nd G Delta (FmSub (TyList TyN1) rho_b (TmCons TyN1 x xs) b) ->
  muIPV_nd G Delta (FmEq TyN1 (sum_vals_B b (TmCons TyN1 x xs)) (TmAdd x (sum_vals_B b xs))).
Proof.
  intros G Delta rho_b b x xs HDel Hx Hxs Hb Hsub.
  pose proof (has_type_closed _ _ _ Hb) as Hrb.
  assert (Hxs_b : muIPV_nd G Delta (FmSub (TyList TyN1) rho_b xs b))
    by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HDel | exact Hx | exact Hxs] | exact Hsub]).
  pose proof (ipv_inst2 G Delta (TyList TyN1) rho_b xs b _ HDel Hxs Hb (sum_vals_B_norm_prv rho_b Hrb)) as Hnorm_imp.
  simpl in Hnorm_imp.
  assert (Hr_le_xs : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (sum_vals_B b xs)) (TmNorm xs)))
    by (eapply ND_ImpE; [exact Hnorm_imp | exact Hxs_b]).
  pose proof (sum_vals_cand_norm_le_cons_nd G Delta x xs (sum_vals_B b xs)
                HDel Hx Hxs (has_type_sum_vals_B _ _ _ _ Hxs Hb) Hr_le_xs) as Hcand_le_c.
  eapply iter_rbranch_cons_nd;
    [ reflexivity | apply has_type_sum_vals_rbranch | exact HDel | exact Hx | exact Hxs | exact Hb
    | apply sum_vals_rbranch_red_nd; [exact HDel | exact Hx | eapply has_type_sum_vals_B; eassumption]
    | eapply ipv_sub_trans; [exact Hcand_le_c | eapply ipv_norm_mono; exact Hsub] ].
Qed.

Local Lemma sum_vals_two_bounds_prv :
  muIPV_prv [TyList TyN1; TyList TyN1; TyList TyN1]
    (FmImp (FmAnd (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmVar 1))
                  (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmVar 2)))
           (FmEq TyN1 (sum_vals_B (TmVar 1) (TmVar 0)) (sum_vals_B (TmVar 2) (TmVar 0)))).
Proof.
  apply (list_ind_apply [TyList TyN1; TyList TyN1] TyN1
           (FmImp (FmAnd (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmVar 1))
                         (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmVar 2)))
                  (FmEq TyN1 (sum_vals_B (TmVar 1) (TmVar 0)) (sum_vals_B (TmVar 2) (TmVar 0))))).
  - reflexivity.
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmAnd (FmSub (TyList TyN1) (TyList TyN1) (TmNil TyN1) (TmVar 0))
                      (FmSub (TyList TyN1) (TyList TyN1) (TmNil TyN1) (TmVar 1))]).
    assert (HD0 : Forall (wf_fm [TyList TyN1; TyList TyN1]) D0) by solve_del.
    assert (HA : muIPV_nd [TyList TyN1; TyList TyN1] D0
                   (FmAnd (FmSub (TyList TyN1) (TyList TyN1) (TmNil TyN1) (TmVar 0))
                          (FmSub (TyList TyN1) (TyList TyN1) (TmNil TyN1) (TmVar 1))))
      by (apply ND_Hyp; [reflexivity | exact HD0 | left; reflexivity]).
    eapply ipv_eq_trans.
    + eapply sum_vals_B_nil_nd; [exact HD0 | solve_ty | eapply ND_AndE1; exact HA].
    + apply ipv_eq_sym; eapply sum_vals_B_nil_nd; [exact HD0 | solve_ty | eapply ND_AndE2; exact HA].
  - simpl.
    set (G1 := [TyList TyN1; TyN1; TyList TyN1; TyList TyN1]).
    set (IHf := FmImp (FmAnd (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmVar 2))
                             (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmVar 3)))
                      (FmEq TyN1 (sum_vals_B (TmVar 2) (TmVar 0)) (sum_vals_B (TmVar 3) (TmVar 0)))).
    set (Ac := FmAnd (FmSub (TyList TyN1) (TyList TyN1) (TmCons TyN1 (TmVar 1) (TmVar 0)) (TmVar 2))
                     (FmSub (TyList TyN1) (TyList TyN1) (TmCons TyN1 (TmVar 1) (TmVar 0)) (TmVar 3))).
    apply ND_ImpI; [unfold Ac; solve_wf |].
    set (D1 := [Ac; IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, Ac, IHf; solve_del).
    assert (HAc : muIPV_nd G1 D1 Ac) by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hc1 : muIPV_nd G1 D1 (FmSub (TyList TyN1) (TyList TyN1) (TmCons TyN1 (TmVar 1) (TmVar 0)) (TmVar 2)))
      by (eapply ND_AndE1; exact HAc).
    assert (Hc2 : muIPV_nd G1 D1 (FmSub (TyList TyN1) (TyList TyN1) (TmCons TyN1 (TmVar 1) (TmVar 0)) (TmVar 3)))
      by (eapply ND_AndE2; exact HAc).
    assert (Htl : muIPV_nd G1 D1 (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmCons TyN1 (TmVar 1) (TmVar 0))))
      by (apply tl_sub_cons_nd; [exact HD1 | solve_ty | solve_ty]).
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (sum_vals_B (TmVar 2) (TmVar 0)) (sum_vals_B (TmVar 3) (TmVar 0)))).
    { eapply ND_ImpE.
      - apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity].
      - apply ND_AndI; [eapply ipv_sub_trans; [exact Htl | exact Hc1] | eapply ipv_sub_trans; [exact Htl | exact Hc2]]. }
    eapply ipv_eq_trans; [eapply sum_vals_B_cons_nd; [exact HD1 | solve_ty | solve_ty | solve_ty | exact Hc1] |].
    eapply ipv_eq_trans; [eapply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ty] | exact HIH] |].
    apply ipv_eq_sym; eapply sum_vals_B_cons_nd; [exact HD1 | solve_ty | solve_ty | solve_ty | exact Hc2].
Qed.

Theorem sum_vals_cons :
  fp_prv __fp_ipv [TyN1; TyList TyN1]
    (FmEq TyN1 (sum_vals (TmCons TyN1 (TmVar 0) (TmVar 1)))
               (TmAdd (TmVar 0) (sum_vals (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyList TyN1]).
  set (c := TmCons TyN1 (TmVar 0) (TmVar 1)).
  pose proof (sum_vals_B_cons_nd G [] (TyList TyN1) c (TmVar 0) (TmVar 1)
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(unfold c; solve_ty)
                (sub_refl_nd (TyList TyN1) G [] c eq_refl (Forall_nil _) ltac:(unfold c; solve_ty))) as Hunf.
  pose proof (ipv_inst3 G [] (TyList TyN1) (TyList TyN1) (TyList TyN1) (TmVar 1) c (TmVar 1) _
                (Forall_nil _) ltac:(solve_ty) ltac:(unfold c; solve_ty) ltac:(solve_ty) sum_vals_two_bounds_prv) as H2b.
  simpl in H2b.
  assert (Hindep : muIPV_nd G [] (FmEq TyN1 (sum_vals_B c (TmVar 1)) (sum_vals (TmVar 1)))).
  { eapply ND_ImpE; [exact H2b |].
    apply ND_AndI.
    - unfold c; apply tl_sub_cons_nd; [constructor | solve_ty | solve_ty].
    - apply sub_refl_nd; [reflexivity | constructor | solve_ty]. }
  unfold sum_vals at 1; fold c.
  eapply ipv_eq_trans; [exact Hunf | apply ipv_add_cong; [apply ND_EqI; [constructor | solve_ty] | exact Hindep]].
Qed.

(* ========================================================================= *)
(* Unfolding Equations for count_pos                                         *)
(* ========================================================================= *)

Local Lemma case_out_zero_prv :
  muIPV_prv [TyN1]
    (FmEq TyN1 (TmCase (TmOut TmZeroN1) (tm_shift (TmVar 0)) (TmSucc (tm_shift (TmVar 0)))) (TmVar 0)).
Proof.
  apply ipv_to_prv.
  assert (Hb1 : muIPV_nd [TyN1] [] (FmEq (unfold_mu FN1) (TmOut TmZeroN1) (TmInl TyOne TyN1 TmUnit)))
    by (apply ND_Ax; [constructor | apply (Ax_D4_Beta Intuitionistic [TyN1] FN1 _ eq_refl); solve_ty]).
  set (fc := TmCase (TmVar 0) (TmVar 2) (TmSucc (TmVar 2))).
  assert (Hfc : has_type (TySum TyOne TyN1 :: [TyN1]) fc TyN1).
  { unfold fc; apply T_Case with (sigma := TyOne) (tau := TyN1); solve_ty. }
  pose proof (ipv_eq_cong [TyN1] [] (TySum TyOne TyN1) TyN1 fc _ _ Hfc Hb1) as Hc1.
  unfold fc, tm_subst0 in Hc1; simpl in Hc1.
  assert (Hb2 : muIPV_nd [TyN1] []
                  (FmEq TyN1 (TmCase (TmInl TyOne TyN1 TmUnit) (TmVar 1) (TmSucc (TmVar 1))) (TmVar 0))).
  { change (TmVar 0) with (tm_subst0 TmUnit (TmVar 1)) at 3.
    apply ND_Ax; [constructor | apply (Ax_D3_BetaL Intuitionistic [TyN1] TyOne TyN1 TyN1 TmUnit (TmVar 1) (TmSucc (TmVar 1)) eq_refl); solve_ty]. }
  eapply ipv_eq_trans; [exact Hc1 | exact Hb2].
Qed.

Local Lemma case_out_succ_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (TmCase (TmOut (TmSucc (TmVar 0))) (tm_shift (TmVar 1)) (TmSucc (tm_shift (TmVar 1))))
               (TmSucc (TmVar 1))).
Proof.
  apply ipv_to_prv.
  assert (Hb1 : muIPV_nd [TyN1; TyN1] [] (FmEq (unfold_mu FN1) (TmOut (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0))))
    by (apply ND_Ax; [constructor | apply (Ax_D4_Beta Intuitionistic [TyN1; TyN1] FN1 _ eq_refl); solve_ty]).
  set (fc := TmCase (TmVar 0) (TmVar 3) (TmSucc (TmVar 3))).
  assert (Hfc : has_type (TySum TyOne TyN1 :: [TyN1; TyN1]) fc TyN1).
  { unfold fc; apply T_Case with (sigma := TyOne) (tau := TyN1); solve_ty. }
  pose proof (ipv_eq_cong [TyN1; TyN1] [] (TySum TyOne TyN1) TyN1 fc _ _ Hfc Hb1) as Hc1.
  unfold fc, tm_subst0 in Hc1; simpl in Hc1.
  assert (Hb2 : muIPV_nd [TyN1; TyN1] []
                  (FmEq TyN1 (TmCase (TmInr TyOne TyN1 (TmVar 0)) (TmVar 2) (TmSucc (TmVar 2))) (TmSucc (TmVar 1)))).
  { change (TmSucc (TmVar 1)) with (tm_subst0 (TmVar 0) (TmSucc (TmVar 2))).
    apply ND_Ax; [constructor | apply (Ax_D3_BetaR Intuitionistic [TyN1; TyN1] TyOne TyN1 TyN1 (TmVar 0) (TmVar 2) (TmSucc (TmVar 2)) eq_refl); solve_ty]. }
  eapply ipv_eq_trans; [exact Hc1 | exact Hb2].
Qed.

Local Lemma norm_case_out_le_ss_prv :
  muIPV_prv [TyN1; TyN1]
    (FmSub TyN1 TyN1
      (TmNorm (TmCase (TmOut (TmVar 0)) (tm_shift (TmVar 1)) (TmSucc (tm_shift (TmVar 1)))))
      (TmSucc (TmSucc (TmNorm (TmVar 1))))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmSub TyN1 TyN1
             (TmNorm (TmCase (TmOut (TmVar 0)) (tm_shift (TmVar 1)) (TmSucc (tm_shift (TmVar 1)))))
             (TmSucc (TmSucc (TmNorm (TmVar 1)))))).
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    pose proof (prv_to_ipv [TyN1] [] _ (Forall_nil _) case_out_zero_prv) as Hz.
    simpl in Hz.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hz | apply le_ss_nd; [constructor | solve_ty]].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    set (D1 := [FmSub TyN1 TyN1
                  (TmNorm (TmCase (TmOut (TmVar 0)) (TmVar 2) (TmSucc (TmVar 2))))
                  (TmSucc (TmSucc (TmNorm (TmVar 1))))]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, G1; solve_del).
    pose proof (prv_to_ipv G1 D1 _ HD1 case_out_succ_prv) as Hs; simpl in Hs.
    pose proof (ipv_eq_trans _ _ _ _ _ _ (ipv_norm_cong _ _ _ _ _ Hs) (norm_Succ_eq_nd G1 D1 (TmVar 1) HD1 ltac:(solve_ty))) as Hns.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hns | apply sub_refl_nd; [reflexivity | exact HD1 | solve_ty]].
Qed.

Local Lemma count_pos_B_nil_nd : forall G Delta rho_b b,
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  muIPV_nd G Delta (FmSub (TyList TyN1) rho_b (TmNil TyN1) b) ->
  muIPV_nd G Delta (FmEq TyN1 (count_pos_B b (TmNil TyN1)) TmZeroN1).
Proof.
  intros G Delta rho_b b HDel Hb Hsub.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  eapply iter_rbranch_nil_nd;
    [reflexivity | reflexivity | apply has_type_count_pos_rbranch | exact HDel | exact Hb |].
  eapply ipv_sub_eq_l;
    [ apply ipv_eq_sym, (norm_ZeroN1_eq_Nil_nd G Delta TyN1 eq_refl Hctx HDel)
    | eapply ipv_norm_mono; exact Hsub ].
Qed.

Theorem count_pos_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 (count_pos (TmNil TyN1)) TmZeroN1).
Proof.
  apply ipv_to_prv.
  unfold count_pos.
  eapply count_pos_B_nil_nd; [constructor | solve_ty | apply sub_refl_nd; [reflexivity | constructor | solve_ty]].
Qed.

Local Lemma count_pos_rbranch_red_nd : forall G Delta x r,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  has_type G r TyN1 ->
  muIPV_nd G Delta
    (FmEq TyN1 (tm_subst0 (TmPair x r) count_pos_rbranch)
               (TmCase (TmOut x) (tm_shift r) (TmSucc (tm_shift r)))).
Proof.
  intros G Delta x r HDel Hx Hr.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  unfold count_pos_rbranch; cbn [tm_subst0 tm_subst scons up_tm tm_ren].
  assert (Hfst : muIPV_nd G Delta (FmEq TyN1 (TmFst (TmPair x r)) x))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyN1 TyN1 x r Hx Hr)]).
  assert (Hsnd : muIPV_nd G Delta (FmEq TyN1 (TmSnd (TmPair x r)) r))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyN1 TyN1 x r Hx Hr)]).
  set (k0 := TmSnd (TmPair x r)).
  assert (Hk0 : has_type G k0 TyN1) by (unfold k0; eapply T_Snd; solve_ty).
  set (f1 := TmCase (TmOut (TmVar 0)) (tm_shift (tm_shift k0)) (TmSucc (tm_shift (tm_shift k0)))).
  assert (Hf1 : has_type (TyN1 :: G) f1 TyN1) by (unfold f1; solve_ty).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 f1 (TmFst (TmPair x r)) x Hf1 Hfst) as Hc1.
  assert (Hsub_f1 : forall u,
    tm_subst0 u f1 = TmCase (TmOut u) (tm_shift k0) (TmSucc (tm_shift k0))).
  { intro u; unfold f1, TmSucc, tm_subst0; cbn [tm_subst scons].
    rewrite !up_tm_tm_shift, !tm_subst_scons_shift; reflexivity. }
  rewrite !Hsub_f1 in Hc1.
  set (f2 := TmCase (TmOut (tm_shift x)) (TmVar 1) (TmSucc (TmVar 1))).
  assert (Hf2 : has_type (TyN1 :: G) f2 TyN1).
  { unfold f2; apply T_Case with (sigma := TyOne) (tau := TyN1).
    - change (TySum TyOne TyN1) with (unfold_mu FN1); apply T_Out; solve_ty.
    - apply T_Var; [solve_ctx | reflexivity].
    - apply has_type_Succ, T_Var; [solve_ctx | reflexivity]. }
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 f2 k0 r Hf2 Hsnd) as Hc2.
  assert (Hsub_f2 : forall u,
    tm_subst0 u f2 = TmCase (TmOut x) (tm_shift u) (TmSucc (tm_shift u))).
  { intro u; unfold f2, tm_subst0; cbn [tm_subst scons up_tm].
    rewrite tm_subst_scons_shift; reflexivity. }
  rewrite !Hsub_f2 in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma count_pos_cand_norm_le_cons_nd : forall G Delta x xs r,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  has_type G xs (TyList TyN1) ->
  has_type G r TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm xs)) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (TmCase (TmOut x) (tm_shift r) (TmSucc (tm_shift r))))
      (TmNorm (TmCons TyN1 x xs))).
Proof.
  intros G Delta x xs r HDel Hx Hxs Hr Hr_xs.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 x r _ HDel Hx Hr norm_case_out_le_ss_prv) as Hncase.
  assert (Hncase_eq :
    fm_subst (scons x (scons r TmVar))
      (FmSub TyN1 TyN1
        (TmNorm (TmCase (TmOut (TmVar 0)) (tm_shift (TmVar 1)) (TmSucc (tm_shift (TmVar 1)))))
        (TmSucc (TmSucc (TmNorm (TmVar 1))))) =
    FmSub TyN1 TyN1
      (TmNorm (TmCase (TmOut x) (tm_shift r) (TmSucc (tm_shift r))))
      (TmSucc (TmSucc (TmNorm r)))).
  { reflexivity. }
  rewrite Hncase_eq in Hncase.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 (TmNorm x) (TmNorm xs) _ HDel ltac:(solve_ty) ltac:(solve_ty) le_add_l_prv) as Hxs_add.
  simpl in Hxs_add.
  pose proof (ipv_succ_le_mono _ _ _ _ (ipv_succ_le_mono _ _ _ _ (ipv_sub_trans _ _ _ _ _ _ _ _ Hr_xs Hxs_add))) as Hss_add.
  pose proof (n_sub_succ_n_nd G Delta (TmSucc (TmSucc (TmAdd (TmNorm x) (TmNorm xs)))) HDel ltac:(solve_ty)) as Hs_sss.
  pose proof (norm_Cons_eq_nd G Delta TyN1 x xs HDel Hx Hxs) as Hnc.
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hnc |].
  eapply ipv_sub_trans; [exact Hncase | eapply ipv_sub_trans; [exact Hss_add | exact Hs_sss]].
Qed.

Local Lemma count_pos_B_norm_prv : forall rho_b,
  is_closed rho_b = true ->
  muIPV_prv [TyList TyN1; rho_b]
    (FmImp (FmSub (TyList TyN1) rho_b (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1 (TmNorm (count_pos_B (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))).
Proof.
  intros rho_b Hrb.
  apply (list_ind_apply [rho_b] TyN1
           (FmImp (FmSub (TyList TyN1) rho_b (TmVar 0) (TmVar 1))
                  (FmSub TyN1 TyN1 (TmNorm (count_pos_B (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0))))).
  - reflexivity.
  - apply WF_Imp; [apply WF_Sub; solve_ty | apply WF_Sub; eapply T_Norm; [eapply has_type_count_pos_B; solve_ty | solve_ty]].
  - solve_d0.
  - unfold fm_subst0; simpl.
    assert (Hb : has_type [rho_b] (TmVar 0) rho_b) by (apply T_Var; [solve_ctx | reflexivity]).
    apply ND_ImpI; [apply WF_Sub; [solve_ty | exact Hb] |].
    set (D0 := [FmSub (TyList TyN1) rho_b (TmNil TyN1) (TmVar 0)]).
    assert (HD0 : Forall (wf_fm [rho_b]) D0) by (unfold D0; constructor; [apply WF_Sub; [solve_ty | exact Hb] | constructor]).
    assert (Hsub0 : muIPV_nd [rho_b] D0 (FmSub (TyList TyN1) rho_b (TmNil TyN1) (TmVar 0)))
      by (apply ND_Hyp; [solve_ctx | exact HD0 | left; reflexivity]).
    pose proof (count_pos_B_nil_nd [rho_b] D0 rho_b (TmVar 0) HD0 Hb Hsub0) as Heq0.
    pose proof (ipv_eq_trans _ _ _ _ _ _
                  (ipv_norm_cong _ _ _ _ _ Heq0)
                  (norm_ZeroN1_eq_Nil_nd [rho_b] D0 TyN1 eq_refl ltac:(solve_ctx) HD0)) as Hneq.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hneq | apply sub_refl_nd; [reflexivity | exact HD0 | solve_ty]].
  - simpl.
    set (G1 := [TyList TyN1; TyN1; rho_b]).
    assert (Hctx1 : wf_ctx G1 = true) by (unfold G1; solve_ctx).
    assert (Hxs : has_type G1 (TmVar 0) (TyList TyN1)) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hx : has_type G1 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hb : has_type G1 (TmVar 2) rho_b) by (apply T_Var; [exact Hctx1 | reflexivity]).
    set (IHf := FmImp (FmSub (TyList TyN1) rho_b (TmVar 0) (TmVar 2))
                      (FmSub TyN1 TyN1 (TmNorm (count_pos_B (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0)))).
    assert (HwIH : wf_fm G1 IHf)
      by (apply WF_Imp; [apply WF_Sub; assumption | apply WF_Sub; eapply T_Norm; [eapply has_type_count_pos_B; eassumption | exact Hxs]]).
    apply ND_ImpI; [apply WF_Sub; [apply has_type_Cons; assumption | exact Hb] |].
    set (D1 := [FmSub (TyList TyN1) rho_b (TmCons TyN1 (TmVar 1) (TmVar 0)) (TmVar 2); IHf]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [apply has_type_Cons; assumption | exact Hb] | constructor; [exact HwIH | constructor]]).
    assert (Hc_sub_b : muIPV_nd G1 D1 (FmSub (TyList TyN1) rho_b (TmCons TyN1 (TmVar 1) (TmVar 0)) (TmVar 2)))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    assert (Hxs_sub_b : muIPV_nd G1 D1 (FmSub (TyList TyN1) rho_b (TmVar 0) (TmVar 2)))
      by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HD1 | exact Hx | exact Hxs] | exact Hc_sub_b]).
    assert (Hr_le_xs : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm (count_pos_B (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0))))
      by (eapply ND_ImpE; [apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hxs_sub_b]).
    set (r := count_pos_B (TmVar 2) (TmVar 0)).
    pose proof (count_pos_cand_norm_le_cons_nd G1 D1 (TmVar 1) (TmVar 0) r
                  HD1 Hx Hxs (has_type_count_pos_B _ _ _ _ Hxs Hb) Hr_le_xs) as Hcand_le_c.
    pose proof (ipv_sub_trans _ _ _ _ _ _ _ _ Hcand_le_c (ipv_norm_mono _ _ _ _ _ _ Hc_sub_b)) as Hcand_le_b.
    pose proof (iter_rbranch_cons_nd count_pos_rbranch G1 D1 rho_b (TmVar 2) (TmVar 1) (TmVar 0)
                  (TmCase (TmOut (TmVar 1)) (tm_shift r) (TmSucc (tm_shift r)))
                  eq_refl has_type_count_pos_rbranch HD1 Hx Hxs Hb
                  (count_pos_rbranch_red_nd G1 D1 _ _ HD1 Hx (has_type_count_pos_B _ _ _ _ Hxs Hb))
                  Hcand_le_b) as Hunf.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hunf | exact Hcand_le_c].
Qed.

Local Lemma count_pos_B_cons_nd : forall G Delta rho_b b x xs,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  has_type G xs (TyList TyN1) ->
  has_type G b rho_b ->
  muIPV_nd G Delta (FmSub (TyList TyN1) rho_b (TmCons TyN1 x xs) b) ->
  muIPV_nd G Delta
    (FmEq TyN1 (count_pos_B b (TmCons TyN1 x xs))
               (TmCase (TmOut x) (tm_shift (count_pos_B b xs)) (TmSucc (tm_shift (count_pos_B b xs))))).
Proof.
  intros G Delta rho_b b x xs HDel Hx Hxs Hb Hsub.
  pose proof (has_type_closed _ _ _ Hb) as Hrb.
  assert (Hxs_b : muIPV_nd G Delta (FmSub (TyList TyN1) rho_b xs b))
    by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HDel | exact Hx | exact Hxs] | exact Hsub]).
  pose proof (ipv_inst2 G Delta (TyList TyN1) rho_b xs b _ HDel Hxs Hb (count_pos_B_norm_prv rho_b Hrb)) as Hnorm_imp.
  simpl in Hnorm_imp.
  assert (Hr_le_xs : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (count_pos_B b xs)) (TmNorm xs)))
    by (eapply ND_ImpE; [exact Hnorm_imp | exact Hxs_b]).
  pose proof (count_pos_cand_norm_le_cons_nd G Delta x xs (count_pos_B b xs)
                HDel Hx Hxs (has_type_count_pos_B _ _ _ _ Hxs Hb) Hr_le_xs) as Hcand_le_c.
  eapply iter_rbranch_cons_nd;
    [ reflexivity | apply has_type_count_pos_rbranch | exact HDel | exact Hx | exact Hxs | exact Hb
    | apply count_pos_rbranch_red_nd; [exact HDel | exact Hx | eapply has_type_count_pos_B; eassumption]
    | eapply ipv_sub_trans; [exact Hcand_le_c | eapply ipv_norm_mono; exact Hsub] ].
Qed.

Local Lemma case_out_cong_r_nd : forall G Delta x u1 u2,
  has_type G x TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 u1 u2) ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmCase (TmOut x) (tm_shift u1) (TmSucc (tm_shift u1)))
               (TmCase (TmOut x) (tm_shift u2) (TmSucc (tm_shift u2)))).
Proof.
  intros G Delta x u1 u2 Hx Hu.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  set (f := TmCase (TmOut (tm_shift x)) (TmVar 1) (TmSucc (TmVar 1))).
  assert (Hf : has_type (TyN1 :: G) f TyN1).
  { unfold f; apply T_Case with (sigma := TyOne) (tau := TyN1).
    - change (TySum TyOne TyN1) with (unfold_mu FN1); apply T_Out; solve_ty.
    - apply T_Var; [solve_ctx | reflexivity].
    - apply has_type_Succ, T_Var; [solve_ctx | reflexivity]. }
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 f u1 u2 Hf Hu) as Hc.
  assert (Hsub : forall u, tm_subst0 u f = TmCase (TmOut x) (tm_shift u) (TmSucc (tm_shift u))).
  { intro u; unfold f, tm_subst0; cbn [tm_subst scons up_tm].
    rewrite tm_subst_scons_shift; reflexivity. }
  rewrite !Hsub in Hc; exact Hc.
Qed.

Local Lemma count_pos_two_bounds_prv :
  muIPV_prv [TyList TyN1; TyList TyN1; TyList TyN1]
    (FmImp (FmAnd (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmVar 1))
                  (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmVar 2)))
           (FmEq TyN1 (count_pos_B (TmVar 1) (TmVar 0)) (count_pos_B (TmVar 2) (TmVar 0)))).
Proof.
  apply (list_ind_apply [TyList TyN1; TyList TyN1] TyN1
           (FmImp (FmAnd (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmVar 1))
                         (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmVar 2)))
                  (FmEq TyN1 (count_pos_B (TmVar 1) (TmVar 0)) (count_pos_B (TmVar 2) (TmVar 0))))).
  - reflexivity.
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmAnd (FmSub (TyList TyN1) (TyList TyN1) (TmNil TyN1) (TmVar 0))
                      (FmSub (TyList TyN1) (TyList TyN1) (TmNil TyN1) (TmVar 1))]).
    assert (HD0 : Forall (wf_fm [TyList TyN1; TyList TyN1]) D0) by solve_del.
    assert (HA : muIPV_nd [TyList TyN1; TyList TyN1] D0
                   (FmAnd (FmSub (TyList TyN1) (TyList TyN1) (TmNil TyN1) (TmVar 0))
                          (FmSub (TyList TyN1) (TyList TyN1) (TmNil TyN1) (TmVar 1))))
      by (apply ND_Hyp; [reflexivity | exact HD0 | left; reflexivity]).
    eapply ipv_eq_trans.
    + eapply count_pos_B_nil_nd; [exact HD0 | solve_ty | eapply ND_AndE1; exact HA].
    + apply ipv_eq_sym; eapply count_pos_B_nil_nd; [exact HD0 | solve_ty | eapply ND_AndE2; exact HA].
  - simpl.
    set (G1 := [TyList TyN1; TyN1; TyList TyN1; TyList TyN1]).
    set (IHf := FmImp (FmAnd (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmVar 2))
                             (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmVar 3)))
                      (FmEq TyN1 (count_pos_B (TmVar 2) (TmVar 0)) (count_pos_B (TmVar 3) (TmVar 0)))).
    set (Ac := FmAnd (FmSub (TyList TyN1) (TyList TyN1) (TmCons TyN1 (TmVar 1) (TmVar 0)) (TmVar 2))
                     (FmSub (TyList TyN1) (TyList TyN1) (TmCons TyN1 (TmVar 1) (TmVar 0)) (TmVar 3))).
    apply ND_ImpI; [unfold Ac; solve_wf |].
    set (D1 := [Ac; IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, Ac, IHf; solve_del).
    assert (HAc : muIPV_nd G1 D1 Ac) by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hc1 : muIPV_nd G1 D1 (FmSub (TyList TyN1) (TyList TyN1) (TmCons TyN1 (TmVar 1) (TmVar 0)) (TmVar 2)))
      by (eapply ND_AndE1; exact HAc).
    assert (Hc2 : muIPV_nd G1 D1 (FmSub (TyList TyN1) (TyList TyN1) (TmCons TyN1 (TmVar 1) (TmVar 0)) (TmVar 3)))
      by (eapply ND_AndE2; exact HAc).
    assert (Htl : muIPV_nd G1 D1 (FmSub (TyList TyN1) (TyList TyN1) (TmVar 0) (TmCons TyN1 (TmVar 1) (TmVar 0))))
      by (apply tl_sub_cons_nd; [exact HD1 | solve_ty | solve_ty]).
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (count_pos_B (TmVar 2) (TmVar 0)) (count_pos_B (TmVar 3) (TmVar 0)))).
    { eapply ND_ImpE.
      - apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity].
      - apply ND_AndI; [eapply ipv_sub_trans; [exact Htl | exact Hc1] | eapply ipv_sub_trans; [exact Htl | exact Hc2]]. }
    eapply ipv_eq_trans; [eapply count_pos_B_cons_nd; [exact HD1 | solve_ty | solve_ty | solve_ty | exact Hc1] |].
    eapply ipv_eq_trans; [apply (case_out_cong_r_nd G1 D1 (TmVar 1) (count_pos_B (TmVar 2) (TmVar 0)) (count_pos_B (TmVar 3) (TmVar 0))); [solve_ty | exact HIH] |].
    apply ipv_eq_sym; eapply count_pos_B_cons_nd; [exact HD1 | solve_ty | solve_ty | solve_ty | exact Hc2].
Qed.

Theorem count_pos_cons :
  fp_prv __fp_ipv [TyN1; TyList TyN1]
    (FmEq TyN1 (count_pos (TmCons TyN1 (TmVar 0) (TmVar 1)))
               (TmCase (TmOut (TmVar 0))
                 (tm_shift (count_pos (TmVar 1)))
                 (TmSucc (tm_shift (count_pos (TmVar 1)))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyList TyN1]).
  set (c := TmCons TyN1 (TmVar 0) (TmVar 1)).
  pose proof (count_pos_B_cons_nd G [] (TyList TyN1) c (TmVar 0) (TmVar 1)
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(unfold c; solve_ty)
                (sub_refl_nd (TyList TyN1) G [] c eq_refl (Forall_nil _) ltac:(unfold c; solve_ty))) as Hunf.
  pose proof (ipv_inst3 G [] (TyList TyN1) (TyList TyN1) (TyList TyN1) (TmVar 1) c (TmVar 1) _
                (Forall_nil _) ltac:(solve_ty) ltac:(unfold c; solve_ty) ltac:(solve_ty) count_pos_two_bounds_prv) as H2b.
  simpl in H2b.
  assert (Hindep : muIPV_nd G [] (FmEq TyN1 (count_pos_B c (TmVar 1)) (count_pos (TmVar 1)))).
  { eapply ND_ImpE; [exact H2b |].
    apply ND_AndI.
    - unfold c; apply tl_sub_cons_nd; [constructor | solve_ty | solve_ty].
    - apply sub_refl_nd; [reflexivity | constructor | solve_ty]. }
  unfold count_pos at 1; fold c.
  eapply ipv_eq_trans; [exact Hunf | apply (case_out_cong_r_nd G [] (TmVar 0) (count_pos_B c (TmVar 1)) (count_pos (TmVar 1))); [solve_ty | exact Hindep]].
Qed.

(* ========================================================================= *)
(* Unfolding Equations for sum_sq_at and sum_sq_vals                         *)
(* ========================================================================= *)

Theorem sum_sq_at_nil :
  fp_prv __fp_ipv [TyN1]
    (FmEq TyN1 (sum_sq_at (TmVar 0) (TmNil TyN1)) TmZeroN1).
Proof.
  apply ipv_to_prv.
  unfold sum_sq_at, sum_sq_step.
  eapply iter_rbranch_nil_nd;
    [ reflexivity | reflexivity | apply has_type_sum_sq_rbranch | constructor | solve_ty
    | eapply ipv_norm_mono; apply zero_le_nd; [constructor | solve_ty] ].
Qed.

Local Lemma sum_sq_rbranch_red_nd : forall G Delta x r,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  has_type G r TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (tm_subst0 (TmPair x r) sum_sq_rbranch) (TmAdd (TmMul x x) r)).
Proof.
  intros G Delta x r HDel Hx Hr.
  unfold sum_sq_rbranch, tm_subst0; simpl.
  assert (Hfst : muIPV_nd G Delta (FmEq TyN1 (TmFst (TmPair x r)) x))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyN1 TyN1 x r Hx Hr)]).
  apply ipv_add_cong;
    [ apply ipv_mul_cong; exact Hfst
    | apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyN1 TyN1 x r Hx Hr)] ].
Qed.

Local Lemma sq_add_sq_le_sq_sum_prv :
  muIPV_prv [TyN1; TyN1]
    (FmSub TyN1 TyN1
      (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 1) (TmVar 1)))
      (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1]).
  set (x := TmVar 0).
  set (s := TmVar 1).
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 x s (TmAdd x s) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_r_prv) as Hd.
  simpl in Hd.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 x x s _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_l_prv) as Hdx.
  simpl in Hdx.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 s x s _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_l_prv) as Hds.
  simpl in Hds.
  pose proof (ipv_inst2 G [] TyN1 TyN1 (TmMul x x) (TmMul x s) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) le_add_r_prv) as Hlex.
  simpl in Hlex.
  pose proof (ipv_inst2 G [] TyN1 TyN1 (TmMul s x) (TmMul s s) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) le_add_l_prv) as Hles.
  simpl in Hles.
  assert (Hx1 : muIPV_nd G [] (FmSub TyN1 TyN1 (TmMul x x) (TmMul x (TmAdd x s))))
    by (eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hdx | exact Hlex]).
  assert (Hs1 : muIPV_nd G [] (FmSub TyN1 TyN1 (TmMul s s) (TmMul s (TmAdd x s))))
    by (eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hds | exact Hles]).
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hd | apply ipv_add_le_mono; [exact Hx1 | exact Hs1]].
Qed.

Local Lemma sq_add_sq_le_cons_sq_nd : forall G Delta x xs,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  has_type G xs (TyList TyN1) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmAdd (TmMul x x) (TmMul (sum_vals xs) (sum_vals xs)))
      (TmMul (sum_vals (TmCons TyN1 x xs)) (sum_vals (TmCons TyN1 x xs)))).
Proof.
  intros G Delta x xs HDel Hx Hxs.
  pose proof (ipv_inst2 G Delta TyN1 (TyList TyN1) x xs _ HDel Hx Hxs sum_vals_cons) as Hsc.
  simpl in Hsc.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 x (sum_vals xs) _ HDel Hx ltac:(solve_ty) sq_add_sq_le_sq_sum_prv) as Hsq.
  simpl in Hsq.
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_mul_cong; exact Hsc | exact Hsq].
Qed.

Local Lemma sum_sq_at_bound_prv :
  muIPV_prv [TyList TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) (TmVar 1))
           (FmSub TyN1 TyN1 (sum_sq_at (TmVar 1) (TmVar 0))
                            (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))))).
Proof.
  apply (list_ind_apply [TyN1] TyN1
           (FmImp (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) (TmVar 1))
                  (FmSub TyN1 TyN1 (sum_sq_at (TmVar 1) (TmVar 0))
                                   (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0)))))).
  - reflexivity.
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmSub TyN1 TyN1 (TmMul (sum_vals (TmNil TyN1)) (sum_vals (TmNil TyN1))) (TmVar 0)]).
    assert (HD0 : Forall (wf_fm [TyN1]) D0) by solve_del.
    pose proof (prv_to_ipv [TyN1] D0 _ HD0 sum_sq_at_nil) as Hnil.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnil | apply zero_le_nd; [exact HD0 | solve_ty]].
  - simpl.
    set (G1 := [TyList TyN1; TyN1; TyN1]).
    set (IHf := FmImp (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) (TmVar 2))
                      (FmSub TyN1 TyN1 (sum_sq_at (TmVar 2) (TmVar 0))
                                       (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))))).
    set (c := TmCons TyN1 (TmVar 1) (TmVar 0)).
    apply ND_ImpI; [unfold c; solve_wf |].
    set (D1 := [FmSub TyN1 TyN1 (TmMul (sum_vals c) (sum_vals c)) (TmVar 2); IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, c, IHf; solve_del).
    assert (Hcap : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul (sum_vals c) (sum_vals c)) (TmVar 2)))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    pose proof (sq_add_sq_le_cons_sq_nd G1 D1 (TmVar 1) (TmVar 0) HD1 ltac:(solve_ty) ltac:(solve_ty)) as Hle_csq.
    fold c in Hle_csq.
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmMul (TmVar 1) (TmVar 1)) (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) _
                  HD1 ltac:(solve_ty) ltac:(solve_ty) le_add_l_prv) as Hxs_le_add.
    simpl in Hxs_le_add.
    assert (Hxs_cap : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) (TmVar 2)))
      by (eapply ipv_sub_trans; [exact Hxs_le_add | eapply ipv_sub_trans; [exact Hle_csq | exact Hcap]]).
    assert (HIH : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (sum_sq_at (TmVar 2) (TmVar 0)) (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0)))))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity] | exact Hxs_cap]).
    assert (Hcand_le_csq : muIPV_nd G1 D1
                             (FmSub TyN1 TyN1
                               (TmAdd (TmMul (TmVar 1) (TmVar 1)) (sum_sq_at (TmVar 2) (TmVar 0)))
                               (TmMul (sum_vals c) (sum_vals c)))).
    { eapply ipv_sub_trans; [| exact Hle_csq].
      apply ipv_add_le_mono; [apply sub_refl_nd; [reflexivity | exact HD1 | solve_ty] | exact HIH]. }
    pose proof (ipv_sub_trans _ _ _ _ _ _ _ _ Hcand_le_csq Hcap) as Hcand_le_cap.
    pose proof (iter_rbranch_cons_nd sum_sq_rbranch G1 D1 TyN1 (TmVar 2) (TmVar 1) (TmVar 0)
                  (TmAdd (TmMul (TmVar 1) (TmVar 1)) (sum_sq_at (TmVar 2) (TmVar 0)))
                  eq_refl has_type_sum_sq_rbranch HD1 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty)
                  (sum_sq_rbranch_red_nd G1 D1 (TmVar 1) (sum_sq_at (TmVar 2) (TmVar 0)) HD1 ltac:(solve_ty) ltac:(solve_ty))
                  (ipv_norm_mono _ _ _ _ _ _ Hcand_le_cap)) as Hunf.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hunf | exact Hcand_le_csq].
Qed.

Theorem sum_sq_at_cons :
  fp_prv __fp_ipv [TyN1; TyN1; TyList TyN1]
    (FmImp
      (FmSub TyN1 TyN1
        (TmMul (sum_vals (TmCons TyN1 (TmVar 1) (TmVar 2)))
               (sum_vals (TmCons TyN1 (TmVar 1) (TmVar 2))))
        (TmVar 0))
      (FmEq TyN1
        (sum_sq_at (TmVar 0) (TmCons TyN1 (TmVar 1) (TmVar 2)))
        (TmAdd (TmMul (TmVar 1) (TmVar 1)) (sum_sq_at (TmVar 0) (TmVar 2))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyList TyN1]).
  set (c := TmCons TyN1 (TmVar 1) (TmVar 2)).
  apply ND_ImpI; [unfold c; solve_wf |].
  set (D := [FmSub TyN1 TyN1 (TmMul (sum_vals c) (sum_vals c)) (TmVar 0)]).
  assert (HD : Forall (wf_fm G) D) by (unfold D, c; solve_del).
  assert (Hcap : muIPV_nd G D (FmSub TyN1 TyN1 (TmMul (sum_vals c) (sum_vals c)) (TmVar 0)))
    by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
  pose proof (sq_add_sq_le_cons_sq_nd G D (TmVar 1) (TmVar 2) HD ltac:(solve_ty) ltac:(solve_ty)) as Hle_csq.
  fold c in Hle_csq.
  pose proof (ipv_inst2 G D TyN1 TyN1 (TmMul (TmVar 1) (TmVar 1)) (TmMul (sum_vals (TmVar 2)) (sum_vals (TmVar 2))) _
                HD ltac:(solve_ty) ltac:(solve_ty) le_add_l_prv) as Hxs_le_add.
  simpl in Hxs_le_add.
  assert (Hxs_cap : muIPV_nd G D (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 2)) (sum_vals (TmVar 2))) (TmVar 0)))
    by (eapply ipv_sub_trans; [exact Hxs_le_add | eapply ipv_sub_trans; [exact Hle_csq | exact Hcap]]).
  pose proof (ipv_inst2 G D (TyList TyN1) TyN1 (TmVar 2) (TmVar 0) _ HD ltac:(solve_ty) ltac:(solve_ty) sum_sq_at_bound_prv) as Hbnd_imp.
  simpl in Hbnd_imp.
  assert (Hbnd : muIPV_nd G D (FmSub TyN1 TyN1 (sum_sq_at (TmVar 0) (TmVar 2)) (TmMul (sum_vals (TmVar 2)) (sum_vals (TmVar 2)))))
    by (eapply ND_ImpE; [exact Hbnd_imp | exact Hxs_cap]).
  assert (Hcand_le_cap : muIPV_nd G D
                           (FmSub TyN1 TyN1
                             (TmAdd (TmMul (TmVar 1) (TmVar 1)) (sum_sq_at (TmVar 0) (TmVar 2)))
                             (TmVar 0))).
  { eapply ipv_sub_trans; [| exact Hcap].
    eapply ipv_sub_trans; [| exact Hle_csq].
    apply ipv_add_le_mono; [apply sub_refl_nd; [reflexivity | exact HD | solve_ty] | exact Hbnd]. }
  unfold sum_sq_at at 1, sum_sq_step.
  eapply iter_rbranch_cons_nd;
    [ reflexivity | apply has_type_sum_sq_rbranch | exact HD | solve_ty | solve_ty | solve_ty
    | apply sum_sq_rbranch_red_nd; [exact HD | solve_ty | eapply has_type_sum_sq_at; solve_ty]
    | eapply ipv_norm_mono; exact Hcand_le_cap ].
Qed.

Local Lemma sum_sq_at_two_caps_prv :
  muIPV_prv [TyList TyN1; TyN1; TyN1]
    (FmImp
      (FmAnd (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) (TmVar 1))
             (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) (TmVar 2)))
      (FmEq TyN1 (sum_sq_at (TmVar 1) (TmVar 0)) (sum_sq_at (TmVar 2) (TmVar 0)))).
Proof.
  apply (list_ind_apply [TyN1; TyN1] TyN1
           (FmImp
             (FmAnd (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) (TmVar 1))
                    (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) (TmVar 2)))
             (FmEq TyN1 (sum_sq_at (TmVar 1) (TmVar 0)) (sum_sq_at (TmVar 2) (TmVar 0))))).
  - reflexivity.
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmAnd (FmSub TyN1 TyN1 (TmMul (sum_vals (TmNil TyN1)) (sum_vals (TmNil TyN1))) (TmVar 0))
                      (FmSub TyN1 TyN1 (TmMul (sum_vals (TmNil TyN1)) (sum_vals (TmNil TyN1))) (TmVar 1))]).
    assert (HD0 : Forall (wf_fm [TyN1; TyN1]) D0) by solve_del.
    pose proof (ipv_inst1 [TyN1; TyN1] D0 TyN1 (TmVar 0) _ HD0 ltac:(solve_ty) sum_sq_at_nil) as Hn1; simpl in Hn1.
    pose proof (ipv_inst1 [TyN1; TyN1] D0 TyN1 (TmVar 1) _ HD0 ltac:(solve_ty) sum_sq_at_nil) as Hn2; simpl in Hn2.
    eapply ipv_eq_trans; [exact Hn1 | apply ipv_eq_sym; exact Hn2].
  - simpl.
    set (G1 := [TyList TyN1; TyN1; TyN1; TyN1]).
    set (c := TmCons TyN1 (TmVar 1) (TmVar 0)).
    set (IHf := FmImp
                  (FmAnd (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) (TmVar 2))
                         (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) (TmVar 3)))
                  (FmEq TyN1 (sum_sq_at (TmVar 2) (TmVar 0)) (sum_sq_at (TmVar 3) (TmVar 0)))).
    set (Ac := FmAnd (FmSub TyN1 TyN1 (TmMul (sum_vals c) (sum_vals c)) (TmVar 2))
                     (FmSub TyN1 TyN1 (TmMul (sum_vals c) (sum_vals c)) (TmVar 3))).
    apply ND_ImpI; [unfold Ac, c; solve_wf |].
    set (D1 := [Ac; IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, Ac, IHf, c; solve_del).
    assert (HAc : muIPV_nd G1 D1 Ac) by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hc1 : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul (sum_vals c) (sum_vals c)) (TmVar 2)))
      by (eapply ND_AndE1; exact HAc).
    assert (Hc2 : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul (sum_vals c) (sum_vals c)) (TmVar 3)))
      by (eapply ND_AndE2; exact HAc).
    pose proof (sq_add_sq_le_cons_sq_nd G1 D1 (TmVar 1) (TmVar 0) HD1 ltac:(solve_ty) ltac:(solve_ty)) as Hle_csq.
    fold c in Hle_csq.
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmMul (TmVar 1) (TmVar 1)) (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) _
                  HD1 ltac:(solve_ty) ltac:(solve_ty) le_add_l_prv) as Hxs_le_add.
    simpl in Hxs_le_add.
    pose proof (ipv_sub_trans _ _ _ _ _ _ _ _ Hxs_le_add Hle_csq) as Hxs_le_c.
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (sum_sq_at (TmVar 2) (TmVar 0)) (sum_sq_at (TmVar 3) (TmVar 0)))).
    { eapply ND_ImpE.
      - apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity].
      - apply ND_AndI; [eapply ipv_sub_trans; [exact Hxs_le_c | exact Hc1] | eapply ipv_sub_trans; [exact Hxs_le_c | exact Hc2]]. }
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 (TyList TyN1) (TmVar 2) (TmVar 1) (TmVar 0) _
                  HD1 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) sum_sq_at_cons) as Hu1.
    simpl in Hu1; fold c in Hu1.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 (TyList TyN1) (TmVar 3) (TmVar 1) (TmVar 0) _
                  HD1 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) sum_sq_at_cons) as Hu2.
    simpl in Hu2; fold c in Hu2.
    eapply ipv_eq_trans; [eapply ND_ImpE; [exact Hu1 | exact Hc1] |].
    eapply ipv_eq_trans; [eapply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ty] | exact HIH] |].
    apply ipv_eq_sym; eapply ND_ImpE; [exact Hu2 | exact Hc2].
Qed.

Local Lemma sum_sq_vals_nil_prv :
  muIPV_prv [] (FmEq TyN1 (sum_sq_vals (TmNil TyN1)) TmZeroN1).
Proof.
  apply ipv_to_prv.
  unfold sum_sq_vals.
  exact (ipv_inst1 [] [] TyN1 (TmMul (sum_vals (TmNil TyN1)) (sum_vals (TmNil TyN1))) _
           (Forall_nil _) ltac:(solve_ty) sum_sq_at_nil).
Qed.

Local Lemma sum_sq_vals_cons_prv :
  muIPV_prv [TyN1; TyList TyN1]
    (FmEq TyN1 (sum_sq_vals (TmCons TyN1 (TmVar 0) (TmVar 1)))
               (TmAdd (TmMul (TmVar 0) (TmVar 0)) (sum_sq_vals (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyList TyN1]).
  set (c := TmCons TyN1 (TmVar 0) (TmVar 1)).
  set (cap_c := TmMul (sum_vals c) (sum_vals c)).
  set (cap_xs := TmMul (sum_vals (TmVar 1)) (sum_vals (TmVar 1))).
  pose proof (ipv_inst3 G [] TyN1 TyN1 (TyList TyN1) cap_c (TmVar 0) (TmVar 1) _
                (Forall_nil _) ltac:(unfold cap_c, c; solve_ty) ltac:(solve_ty) ltac:(solve_ty) sum_sq_at_cons) as Hunf_imp.
  simpl in Hunf_imp; fold c in Hunf_imp; fold cap_c in Hunf_imp.
  assert (Hunf : muIPV_nd G [] (FmEq TyN1 (sum_sq_at cap_c c) (TmAdd (TmMul (TmVar 0) (TmVar 0)) (sum_sq_at cap_c (TmVar 1)))))
    by (eapply ND_ImpE; [exact Hunf_imp | apply sub_refl_nd; [reflexivity | constructor | unfold cap_c, c; solve_ty]]).
  pose proof (sq_add_sq_le_cons_sq_nd G [] (TmVar 0) (TmVar 1) (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty)) as Hle_csq.
  fold c in Hle_csq; fold cap_c in Hle_csq; fold cap_xs in Hle_csq.
  pose proof (ipv_inst2 G [] TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) cap_xs _
                (Forall_nil _) ltac:(solve_ty) ltac:(unfold cap_xs; solve_ty) le_add_l_prv) as Hxs_add.
  simpl in Hxs_add.
  pose proof (ipv_inst3 G [] (TyList TyN1) TyN1 TyN1 (TmVar 1) cap_c cap_xs _
                (Forall_nil _) ltac:(solve_ty) ltac:(unfold cap_c, c; solve_ty) ltac:(unfold cap_xs; solve_ty) sum_sq_at_two_caps_prv) as H2c.
  simpl in H2c; fold cap_xs in H2c.
  assert (Hindep : muIPV_nd G [] (FmEq TyN1 (sum_sq_at cap_c (TmVar 1)) (sum_sq_at cap_xs (TmVar 1)))).
  { eapply ND_ImpE; [exact H2c |].
    apply ND_AndI.
    - eapply ipv_sub_trans; [exact Hxs_add | exact Hle_csq].
    - apply sub_refl_nd; [reflexivity | constructor | unfold cap_xs; solve_ty]. }
  unfold sum_sq_vals; fold c; fold cap_c; fold cap_xs.
  eapply ipv_eq_trans; [exact Hunf | apply ipv_add_cong; [apply ND_EqI; [constructor | solve_ty] | exact Hindep]].
Qed.

(* ========================================================================= *)
(* Paley-Zygmund Second Moment & Dinur Walk Amplification                    *)
(* ========================================================================= *)

Local Lemma pz_lhs_expand_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1
      (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 1)))
      (TmAdd (TmAdd (TmMul (TmVar 0) (TmVar 0))
                    (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 1))))
             (TmMul (TmVar 1) (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1]).
  set (x := TmVar 0).
  set (s := TmVar 1).
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 x s (TmAdd x s) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_r_prv) as H1; simpl in H1.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 x x s _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_l_prv) as H2; simpl in H2.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 s x s _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_l_prv) as H3; simpl in H3.
  pose proof (ipv_inst2 G [] TyN1 TyN1 s x _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) mul_comm_prv) as Hsx; simpl in Hsx.
  assert (H3' : muIPV_nd G [] (FmEq TyN1 (TmMul s (TmAdd x s)) (TmAdd (TmMul x s) (TmMul s s))))
    by (eapply ipv_eq_trans; [exact H3 | apply ipv_add_cong; [exact Hsx | apply ND_EqI; [constructor | solve_ty]]]).
  assert (H4 : muIPV_nd G [] (FmEq TyN1 (TmMul (TmAdd x s) (TmAdd x s))
                                        (TmAdd (TmAdd (TmMul x x) (TmMul x s)) (TmAdd (TmMul x s) (TmMul s s)))))
    by (eapply ipv_eq_trans; [exact H1 | apply ipv_add_cong; [exact H2 | exact H3']]).
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 (TmAdd (TmMul x x) (TmMul x s)) (TmMul x s) (TmMul s s) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) add_assoc_prv) as Ha1; simpl in Ha1.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 (TmMul x x) (TmMul x s) (TmMul x s) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) add_assoc_prv) as Ha2; simpl in Ha2.
  eapply ipv_eq_trans; [exact H4 |].
  eapply ipv_eq_trans; [apply ipv_eq_sym; exact Ha1 |].
  apply ipv_add_cong; [exact Ha2 | apply ND_EqI; [constructor | solve_ty]].
Qed.

Local Lemma pz_rhs_expand_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1
      (TmMul (TmSucc (TmVar 0)) (TmAdd (TmMul (TmVar 1) (TmVar 1)) (TmVar 2)))
      (TmAdd (TmAdd (TmMul (TmVar 1) (TmVar 1))
                    (TmAdd (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 1))) (TmVar 2)))
             (TmMul (TmVar 0) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  set (C := TmVar 0).
  set (xx := TmMul (TmVar 1) (TmVar 1)).
  set (Q := TmVar 2).
  assert (H1 : muIPV_nd G [] (FmEq TyN1 (TmMul (TmSucc C) (TmAdd xx Q)) (TmAdd (TmAdd xx Q) (TmMul C (TmAdd xx Q)))))
    by (apply ND_Ax; [constructor | apply Ax_N1_MulSucc; unfold C, xx, Q; solve_ty]).
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 C xx Q _
                (Forall_nil _) ltac:(unfold C; solve_ty) ltac:(unfold xx; solve_ty) ltac:(unfold Q; solve_ty) mul_add_distr_l_prv) as H2; simpl in H2.
  assert (H3 : muIPV_nd G [] (FmEq TyN1 (TmMul (TmSucc C) (TmAdd xx Q))
                                        (TmAdd (TmAdd xx Q) (TmAdd (TmMul C xx) (TmMul C Q)))))
    by (eapply ipv_eq_trans; [exact H1 | apply ipv_add_cong; [apply ND_EqI; [constructor | unfold xx, Q; solve_ty] | exact H2]]).
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 (TmAdd xx Q) (TmMul C xx) (TmMul C Q) _
                (Forall_nil _) ltac:(unfold xx, Q; solve_ty) ltac:(unfold C, xx; solve_ty) ltac:(unfold C, Q; solve_ty) add_assoc_prv) as Ha1; simpl in Ha1.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 xx Q (TmMul C xx) _
                (Forall_nil _) ltac:(unfold xx; solve_ty) ltac:(unfold Q; solve_ty) ltac:(unfold C, xx; solve_ty) add_assoc_prv) as Ha2; simpl in Ha2.
  pose proof (ipv_inst2 G [] TyN1 TyN1 Q (TmMul C xx) _
                (Forall_nil _) ltac:(unfold Q; solve_ty) ltac:(unfold C, xx; solve_ty) add_comm_prv) as Hc; simpl in Hc.
  assert (Hmid : muIPV_nd G [] (FmEq TyN1 (TmAdd (TmAdd xx Q) (TmMul C xx)) (TmAdd xx (TmAdd (TmMul C xx) Q)))).
  { eapply ipv_eq_trans; [exact Ha2 | apply ipv_add_cong; [apply ND_EqI; [constructor | unfold xx; solve_ty] | exact Hc]]. }
  eapply ipv_eq_trans; [exact H3 |].
  eapply ipv_eq_trans; [apply ipv_eq_sym; exact Ha1 |].
  apply ipv_add_cong; [exact Hmid | apply ND_EqI; [constructor | unfold C, Q; solve_ty]].
Qed.

Local Lemma pz_mid_lhs_factor_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1
      (TmAdd (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
             (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2)))
      (TmMul (TmVar 0) (TmAdd (TmMul (TmVar 1) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 (TmVar 0) (TmVar 1) (TmVar 2) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_assoc_prv) as Ha; simpl in Ha.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 (TmVar 0) (TmMul (TmVar 1) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_l_prv) as Hd; simpl in Hd.
  eapply ipv_eq_trans; [eapply ipv_add_cong; exact Ha | apply ipv_eq_sym; exact Hd].
Qed.

Local Lemma pz_mid_rhs_factor_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1
      (TmAdd (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 1)))
             (TmMul (TmVar 0) (TmVar 2)))
      (TmMul (TmVar 0) (TmAdd (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 1))) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  set (C := TmVar 0).
  set (x := TmVar 1).
  set (Q := TmVar 2).
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 C x (TmMul C x) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_assoc_prv) as Ha1; simpl in Ha1.
  pose proof (ipv_inst2 G [] TyN1 TyN1 x (TmMul C x) _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) mul_comm_prv) as Hc; simpl in Hc.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 C x x _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_assoc_prv) as Ha2; simpl in Ha2.
  assert (Hcxcx : muIPV_nd G [] (FmEq TyN1 (TmMul (TmMul C x) (TmMul C x)) (TmMul C (TmMul C (TmMul x x))))).
  { eapply ipv_eq_trans; [exact Ha1 |].
    apply ipv_mul_cong; [apply ND_EqI; [constructor | unfold C; solve_ty] | eapply ipv_eq_trans; [exact Hc | exact Ha2]]. }
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 C (TmMul C (TmMul x x)) Q _
                (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) mul_add_distr_l_prv) as Hd; simpl in Hd.
  eapply ipv_eq_trans.
  - eapply ipv_add_cong; [exact Hcxcx | apply ND_EqI; [constructor | unfold C, Q; solve_ty]].
  - apply ipv_eq_sym; exact Hd.
Qed.

Local Lemma pz_arith_core_prv :
  muIPV_prv [TyN1; TyN1; TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmMul (TmVar 2) (TmVar 2)) (TmMul (TmVar 0) (TmVar 3)))
           (FmSub TyN1 TyN1
             (TmMul (TmAdd (TmVar 1) (TmVar 2)) (TmAdd (TmVar 1) (TmVar 2)))
             (TmMul (TmSucc (TmVar 0)) (TmAdd (TmMul (TmVar 1) (TmVar 1)) (TmVar 3))))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1; TyN1]
           (FmImp (FmSub TyN1 TyN1 (TmMul (TmVar 2) (TmVar 2)) (TmMul (TmVar 0) (TmVar 3)))
                  (FmSub TyN1 TyN1
                    (TmMul (TmAdd (TmVar 1) (TmVar 2)) (TmAdd (TmVar 1) (TmVar 2)))
                    (TmMul (TmSucc (TmVar 0)) (TmAdd (TmMul (TmVar 1) (TmVar 1)) (TmVar 3)))))).
  - solve_wf.
  - solve_d0.
  - (* C = 0; context [TyN1; TyN1; TyN1] has x = 0, S = 1, Q = 2 *)
    unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyN1; TyN1]).
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmSub TyN1 TyN1 (TmMul (TmVar 1) (TmVar 1)) (TmMul TmZeroN1 (TmVar 2))]).
    assert (HD0 : Forall (wf_fm G0) D0) by solve_del.
    assert (Hm0 : muIPV_nd G0 D0 (FmEq TyN1 (TmMul TmZeroN1 (TmVar 2)) TmZeroN1))
      by (apply ND_Ax; [exact HD0 | apply Ax_N1_MulZero; solve_ty]).
    assert (Hss_le0 : muIPV_nd G0 D0 (FmSub TyN1 TyN1 (TmMul (TmVar 1) (TmVar 1)) TmZeroN1))
      by (eapply ipv_sub_eq_r; [exact Hm0 | apply ND_Hyp; [reflexivity | exact HD0 | left; reflexivity]]).
    assert (Hss_eq0 : muIPV_nd G0 D0 (FmEq TyN1 (TmMul (TmVar 1) (TmVar 1)) TmZeroN1))
      by (eapply (nd_iff_l _ _ _ _ _ _ (sub_zero_n1_nd G0 D0 (TmMul (TmVar 1) (TmVar 1)) HD0 ltac:(solve_ty))); exact Hss_le0).
    pose proof (ipv_inst1 G0 D0 TyN1 (TmVar 1) _ HD0 ltac:(solve_ty) sq_zero_imp_zero_prv) as Hsz; simpl in Hsz.
    assert (Hs0 : muIPV_nd G0 D0 (FmEq TyN1 (TmVar 1) TmZeroN1))
      by (eapply ND_ImpE; [exact Hsz | exact Hss_eq0]).
    pose proof (ipv_inst1 G0 D0 TyN1 (TmVar 0) _ HD0 ltac:(solve_ty) add_zero_r_prv) as Hx0; simpl in Hx0.
    assert (Hxs_eq_x : muIPV_nd G0 D0 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmVar 0))).
    { eapply ipv_eq_trans; [eapply ipv_add_cong; [apply ND_EqI; [exact HD0 | solve_ty] | exact Hs0] | exact Hx0]. }
    assert (Hlhs_eq : muIPV_nd G0 D0 (FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 1)))
                                                (TmMul (TmVar 0) (TmVar 0))))
      by (apply ipv_mul_cong; exact Hxs_eq_x).
    set (xxQ := TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmVar 2)).
    assert (Hr1 : muIPV_nd G0 D0 (FmEq TyN1 (TmMul (TmSucc TmZeroN1) xxQ) (TmAdd xxQ (TmMul TmZeroN1 xxQ))))
      by (apply ND_Ax; [exact HD0 | apply Ax_N1_MulSucc; unfold xxQ; solve_ty]).
    assert (Hr2 : muIPV_nd G0 D0 (FmEq TyN1 (TmMul TmZeroN1 xxQ) TmZeroN1))
      by (apply ND_Ax; [exact HD0 | apply Ax_N1_MulZero; unfold xxQ; solve_ty]).
    pose proof (ipv_inst1 G0 D0 TyN1 xxQ _ HD0 ltac:(unfold xxQ; solve_ty) add_zero_r_prv) as Hr3; simpl in Hr3.
    assert (Hrhs_eq : muIPV_nd G0 D0 (FmEq TyN1 (TmMul (TmSucc TmZeroN1) xxQ) xxQ)).
    { eapply ipv_eq_trans; [exact Hr1 | eapply ipv_eq_trans; [eapply ipv_add_cong; [apply ND_EqI; [exact HD0 | unfold xxQ; solve_ty] | exact Hr2] | exact Hr3]]. }
    pose proof (ipv_inst2 G0 D0 TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) (TmVar 2) _
                  HD0 ltac:(solve_ty) ltac:(solve_ty) le_add_r_prv) as Hle; simpl in Hle.
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hrhs_eq |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hlhs_eq | exact Hle].
  - (* C = TmSucc c'; context [TyN1; TyN1; TyN1; TyN1] has c' = 0, x = 1, S = 2, Q = 3 *)
    simpl.
    set (G1 := [TyN1; TyN1; TyN1; TyN1]).
    set (C := TmSucc (TmVar 0)).
    set (x := TmVar 1).
    set (S0 := TmVar 2).
    set (Q := TmVar 3).
    set (IHf := FmImp (FmSub TyN1 TyN1 (TmMul S0 S0) (TmMul (TmVar 0) Q))
                      (FmSub TyN1 TyN1
                        (TmMul (TmAdd x S0) (TmAdd x S0))
                        (TmMul C (TmAdd (TmMul x x) Q)))).
    apply ND_ImpI; [unfold C, x, S0, Q; solve_wf |].
    set (D1 := [FmSub TyN1 TyN1 (TmMul S0 S0) (TmMul C Q); IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, IHf, C, x, S0, Q; solve_del).
    assert (Hss_cq : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul S0 S0) (TmMul C Q)))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmMul C x) S0 _
                  HD1 ltac:(unfold C, x; solve_ty) ltac:(unfold S0; solve_ty) two_ab_le_sq_add_sq) as H2ab.
    simpl in H2ab.
    assert (Hadd_cq : muIPV_nd G1 D1
                        (FmSub TyN1 TyN1
                          (TmAdd (TmMul (TmMul C x) (TmMul C x)) (TmMul S0 S0))
                          (TmAdd (TmMul (TmMul C x) (TmMul C x)) (TmMul C Q))))
      by (apply ipv_add_le_mono; [apply sub_refl_nd; [reflexivity | exact HD1 | unfold C, x; solve_ty] | exact Hss_cq]).
    pose proof (ipv_sub_trans _ _ _ _ _ _ _ _ H2ab Hadd_cq) as Hmid_mul0.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 C x S0 _
                  HD1 ltac:(unfold C; solve_ty) ltac:(unfold x; solve_ty) ltac:(unfold S0; solve_ty) pz_mid_lhs_factor_prv) as Hfl; simpl in Hfl.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 C x Q _
                  HD1 ltac:(unfold C; solve_ty) ltac:(unfold x; solve_ty) ltac:(unfold Q; solve_ty) pz_mid_rhs_factor_prv) as Hfr; simpl in Hfr.
    assert (Hmid_mul : muIPV_nd G1 D1
                         (FmSub TyN1 TyN1
                           (TmMul C (TmAdd (TmMul x S0) (TmMul x S0)))
                           (TmMul C (TmAdd (TmMul C (TmMul x x)) Q)))).
    { eapply ipv_sub_eq_r; [exact Hfr | eapply ipv_sub_eq_l; [exact Hfl | exact Hmid_mul0]]. }
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 0)
                  (TmAdd (TmMul x S0) (TmMul x S0))
                  (TmAdd (TmMul C (TmMul x x)) Q) _
                  HD1 ltac:(solve_ty) ltac:(unfold x, S0; solve_ty) ltac:(unfold C, x, Q; solve_ty) mul_succ_le_cancel_l_prv) as Hcan; simpl in Hcan.
    assert (Hmid : muIPV_nd G1 D1
                     (FmSub TyN1 TyN1
                       (TmAdd (TmMul x S0) (TmMul x S0))
                       (TmAdd (TmMul C (TmMul x x)) Q)))
      by (eapply ND_ImpE; [exact Hcan | exact Hmid_mul]).
    assert (Hcomb : muIPV_nd G1 D1
                      (FmSub TyN1 TyN1
                        (TmAdd (TmAdd (TmMul x x) (TmAdd (TmMul x S0) (TmMul x S0))) (TmMul S0 S0))
                        (TmAdd (TmAdd (TmMul x x) (TmAdd (TmMul C (TmMul x x)) Q)) (TmMul C Q)))).
    { apply ipv_add_le_mono; [| exact Hss_cq].
      apply ipv_add_le_mono; [apply sub_refl_nd; [reflexivity | exact HD1 | unfold x; solve_ty] | exact Hmid]. }
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 x S0 _
                  HD1 ltac:(unfold x; solve_ty) ltac:(unfold S0; solve_ty) pz_lhs_expand_prv) as Hlexp; simpl in Hlexp.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 C x Q _
                  HD1 ltac:(unfold C; solve_ty) ltac:(unfold x; solve_ty) ltac:(unfold Q; solve_ty) pz_rhs_expand_prv) as Hrexp; simpl in Hrexp.
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hrexp |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hlexp | exact Hcomb].
Qed.

Local Lemma pz_step_prv :
  muIPV_prv [TyN1; TyList TyN1]
    (FmImp
      (FmSub TyN1 TyN1
        (TmMul (sum_vals (TmVar 1)) (sum_vals (TmVar 1)))
        (TmMul (count_pos (TmVar 1)) (sum_sq_vals (TmVar 1))))
      (FmSub TyN1 TyN1
        (TmMul (sum_vals (TmCons TyN1 (TmVar 0) (TmVar 1)))
               (sum_vals (TmCons TyN1 (TmVar 0) (TmVar 1))))
        (TmMul (count_pos (TmCons TyN1 (TmVar 0) (TmVar 1)))
               (sum_sq_vals (TmCons TyN1 (TmVar 0) (TmVar 1)))))).
Proof.
  apply (n1_ind_apply [TyList TyN1]
           (FmImp
             (FmSub TyN1 TyN1
               (TmMul (sum_vals (TmVar 1)) (sum_vals (TmVar 1)))
               (TmMul (count_pos (TmVar 1)) (sum_sq_vals (TmVar 1))))
             (FmSub TyN1 TyN1
               (TmMul (sum_vals (TmCons TyN1 (TmVar 0) (TmVar 1)))
                      (sum_vals (TmCons TyN1 (TmVar 0) (TmVar 1))))
               (TmMul (count_pos (TmCons TyN1 (TmVar 0) (TmVar 1)))
                      (sum_sq_vals (TmCons TyN1 (TmVar 0) (TmVar 1))))))).
  - solve_wf.
  - solve_d0.
  - (* x = 0; context [TyList TyN1] has xs = TmVar 0 *)
    unfold fm_subst0; simpl.
    set (G0 := [TyList TyN1]).
    set (xs := TmVar 0).
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmSub TyN1 TyN1 (TmMul (sum_vals xs) (sum_vals xs)) (TmMul (count_pos xs) (sum_sq_vals xs))]).
    assert (HD0 : Forall (wf_fm G0) D0) by (unfold D0, xs; solve_del).
    pose proof (ipv_inst2 G0 D0 TyN1 (TyList TyN1) TmZeroN1 xs _ HD0 ltac:(solve_ty) ltac:(unfold xs; solve_ty) sum_vals_cons) as Hsv1; simpl in Hsv1.
    assert (Hsv2 : muIPV_nd G0 D0 (FmEq TyN1 (TmAdd TmZeroN1 (sum_vals xs)) (sum_vals xs)))
      by (apply ND_Ax; [exact HD0 | apply Ax_N1_AddZero; unfold xs; solve_ty]).
    pose proof (ipv_eq_trans _ _ _ _ _ _ Hsv1 Hsv2) as Hsv.
    pose proof (ipv_inst2 G0 D0 TyN1 (TyList TyN1) TmZeroN1 xs _ HD0 ltac:(solve_ty) ltac:(unfold xs; solve_ty) count_pos_cons) as Hcp1.
    assert (Hcp1_eq :
      fm_subst (scons TmZeroN1 (scons xs TmVar))
        (FmEq TyN1 (count_pos (TmCons TyN1 (TmVar 0) (TmVar 1)))
                   (TmCase (TmOut (TmVar 0)) (tm_shift (count_pos (TmVar 1))) (TmSucc (tm_shift (count_pos (TmVar 1)))))) =
      FmEq TyN1 (count_pos (TmCons TyN1 TmZeroN1 xs))
                (TmCase (TmOut TmZeroN1) (tm_shift (count_pos xs)) (TmSucc (tm_shift (count_pos xs)))))
      by reflexivity.
    rewrite Hcp1_eq in Hcp1.
    pose proof (ipv_inst1 G0 D0 TyN1 (count_pos xs) _ HD0 ltac:(unfold xs; solve_ty) case_out_zero_prv) as Hcp2.
    assert (Hcp2_eq :
      fm_subst (scons (count_pos xs) TmVar)
        (FmEq TyN1 (TmCase (TmOut TmZeroN1) (tm_shift (TmVar 0)) (TmSucc (tm_shift (TmVar 0)))) (TmVar 0)) =
      FmEq TyN1 (TmCase (TmOut TmZeroN1) (tm_shift (count_pos xs)) (TmSucc (tm_shift (count_pos xs)))) (count_pos xs))
      by reflexivity.
    rewrite Hcp2_eq in Hcp2.
    pose proof (ipv_eq_trans _ _ _ _ _ _ Hcp1 Hcp2) as Hcp.
    pose proof (ipv_inst2 G0 D0 TyN1 (TyList TyN1) TmZeroN1 xs _ HD0 ltac:(solve_ty) ltac:(unfold xs; solve_ty) sum_sq_vals_cons_prv) as Hsq1; simpl in Hsq1.
    assert (Hm0 : muIPV_nd G0 D0 (FmEq TyN1 (TmMul TmZeroN1 TmZeroN1) TmZeroN1))
      by (apply ND_Ax; [exact HD0 | apply Ax_N1_MulZero; solve_ty]).
    assert (Ha0 : muIPV_nd G0 D0 (FmEq TyN1 (TmAdd TmZeroN1 (sum_sq_vals xs)) (sum_sq_vals xs)))
      by (apply ND_Ax; [exact HD0 | apply Ax_N1_AddZero; unfold xs; solve_ty]).
    assert (Hsq : muIPV_nd G0 D0 (FmEq TyN1 (sum_sq_vals (TmCons TyN1 TmZeroN1 xs)) (sum_sq_vals xs))).
    { eapply ipv_eq_trans; [exact Hsq1 | eapply ipv_eq_trans; [eapply ipv_add_cong; [exact Hm0 | apply ND_EqI; [exact HD0 | unfold xs; solve_ty]] | exact Ha0]]. }
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_mul_cong; [exact Hcp | exact Hsq] |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_mul_cong; exact Hsv |].
    apply ND_Hyp; [reflexivity | exact HD0 | left; reflexivity].
  - (* x = TmSucc y; context [TyN1; TyList TyN1] has y = TmVar 0, xs = TmVar 1 *)
    simpl.
    set (G1 := [TyN1; TyList TyN1]).
    set (y := TmVar 0).
    set (x := TmSucc y).
    set (xs := TmVar 1).
    set (IH_y := FmImp
                   (FmSub TyN1 TyN1
                     (TmMul (sum_vals xs) (sum_vals xs))
                     (TmMul (count_pos xs) (sum_sq_vals xs)))
                   (FmSub TyN1 TyN1
                     (TmMul (sum_vals (TmCons TyN1 y xs)) (sum_vals (TmCons TyN1 y xs)))
                     (TmMul (count_pos (TmCons TyN1 y xs)) (sum_sq_vals (TmCons TyN1 y xs))))).
    apply ND_ImpI; [unfold xs; solve_wf |].
    set (D1 := [FmSub TyN1 TyN1 (TmMul (sum_vals xs) (sum_vals xs)) (TmMul (count_pos xs) (sum_sq_vals xs)); IH_y]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, IH_y, y, xs; solve_del).
    pose proof (ipv_inst2 G1 D1 TyN1 (TyList TyN1) x xs _ HD1 ltac:(unfold x, y; solve_ty) ltac:(unfold xs; solve_ty) sum_vals_cons) as Hsv; simpl in Hsv.
    pose proof (ipv_inst2 G1 D1 TyN1 (TyList TyN1) x xs _ HD1 ltac:(unfold x, y; solve_ty) ltac:(unfold xs; solve_ty) count_pos_cons) as Hcp1.
    assert (Hcp1_eq :
      fm_subst (scons x (scons xs TmVar))
        (FmEq TyN1 (count_pos (TmCons TyN1 (TmVar 0) (TmVar 1)))
                   (TmCase (TmOut (TmVar 0)) (tm_shift (count_pos (TmVar 1))) (TmSucc (tm_shift (count_pos (TmVar 1)))))) =
      FmEq TyN1 (count_pos (TmCons TyN1 x xs))
                (TmCase (TmOut x) (tm_shift (count_pos xs)) (TmSucc (tm_shift (count_pos xs)))))
      by reflexivity.
    rewrite Hcp1_eq in Hcp1.
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 y (count_pos xs) _ HD1 ltac:(unfold y; solve_ty) ltac:(unfold xs; solve_ty) case_out_succ_prv) as Hcp2.
    assert (Hcp2_eq :
      fm_subst (scons y (scons (count_pos xs) TmVar))
        (FmEq TyN1 (TmCase (TmOut (TmSucc (TmVar 0))) (tm_shift (TmVar 1)) (TmSucc (tm_shift (TmVar 1))))
                   (TmSucc (TmVar 1))) =
      FmEq TyN1 (TmCase (TmOut x) (tm_shift (count_pos xs)) (TmSucc (tm_shift (count_pos xs))))
                (TmSucc (count_pos xs)))
      by reflexivity.
    rewrite Hcp2_eq in Hcp2.
    pose proof (ipv_eq_trans _ _ _ _ _ _ Hcp1 Hcp2) as Hcp.
    pose proof (ipv_inst2 G1 D1 TyN1 (TyList TyN1) x xs _ HD1 ltac:(unfold x, y; solve_ty) ltac:(unfold xs; solve_ty) sum_sq_vals_cons_prv) as Hsq; simpl in Hsq.
    pose proof (ipv_inst4 G1 D1 TyN1 TyN1 TyN1 TyN1
                  (count_pos xs) x (sum_vals xs) (sum_sq_vals xs) _
                  HD1 ltac:(unfold xs; solve_ty) ltac:(unfold x, y; solve_ty) ltac:(unfold xs; solve_ty) ltac:(unfold xs; solve_ty)
                  pz_arith_core_prv) as Hcore; simpl in Hcore.
    assert (Hle : muIPV_nd G1 D1
                    (FmSub TyN1 TyN1
                      (TmMul (TmAdd x (sum_vals xs)) (TmAdd x (sum_vals xs)))
                      (TmMul (TmSucc (count_pos xs)) (TmAdd (TmMul x x) (sum_sq_vals xs)))))
      by (eapply ND_ImpE; [exact Hcore | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]]).
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_mul_cong; [exact Hcp | exact Hsq] |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_mul_cong; exact Hsv | exact Hle].
Qed.

Theorem paley_zygmund_second_moment :
  fp_prv __fp_ipv [TyList TyN1]
    (FmSub TyN1 TyN1
      (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0)))
      (TmMul (count_pos (TmVar 0)) (sum_sq_vals (TmVar 0)))).
Proof.
  apply (list_ind_apply [] TyN1
           (FmSub TyN1 TyN1
             (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0)))
             (TmMul (count_pos (TmVar 0)) (sum_sq_vals (TmVar 0))))).
  - reflexivity.
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    pose proof (prv_to_ipv [] [] _ (Forall_nil _) sum_vals_nil) as Hsv.
    pose proof (prv_to_ipv [] [] _ (Forall_nil _) count_pos_nil) as Hcp.
    pose proof (prv_to_ipv [] [] _ (Forall_nil _) sum_sq_vals_nil_prv) as Hsq.
    assert (Hm0 : muIPV_nd [] [] (FmEq TyN1 (TmMul TmZeroN1 TmZeroN1) TmZeroN1))
      by (apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ty]).
    pose proof (ipv_eq_trans _ _ _ _ _ _ (ipv_mul_cong _ _ _ _ _ _ Hsv Hsv) Hm0) as Hl.
    pose proof (ipv_eq_trans _ _ _ _ _ _ (ipv_mul_cong _ _ _ _ _ _ Hcp Hsq) Hm0) as Hr.
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hr |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hl | apply sub_refl_nd; [reflexivity | constructor | solve_ty]].
  - simpl.
    set (G1 := [TyList TyN1; TyN1]).
    set (D1 := [FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0)))
                                (TmMul (count_pos (TmVar 0)) (sum_sq_vals (TmVar 0)))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    pose proof (ipv_inst2 G1 D1 TyN1 (TyList TyN1) (TmVar 1) (TmVar 0) _
                  HD1 ltac:(solve_ty) ltac:(solve_ty) pz_step_prv) as Hstep; simpl in Hstep.
    eapply ND_ImpE; [exact Hstep | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]].
Qed.

Local Lemma dinur_arith_core_prv :
  muIPV_prv [TyN1; TyN1; TyN1; TyN1]
    (FmImp
      (FmAnd (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 1) (TmVar 2)))
             (FmSub TyN1 TyN1 (TmVar 2) (TmMul (TmVar 3) (TmVar 0))))
      (FmSub TyN1 TyN1 (TmVar 0) (TmMul (TmVar 3) (TmVar 1)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1; TyN1]
           (FmImp
             (FmAnd (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 1) (TmVar 2)))
                    (FmSub TyN1 TyN1 (TmVar 2) (TmMul (TmVar 3) (TmVar 0))))
             (FmSub TyN1 TyN1 (TmVar 0) (TmMul (TmVar 3) (TmVar 1))))).
  - solve_wf.
  - solve_d0.
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf | apply zero_le_nd; [solve_del | solve_ty]].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1; TyN1]).
    set (S0 := TmSucc (TmVar 0)).
    set (C := TmVar 1).
    set (Q := TmVar 2).
    set (k := TmVar 3).
    set (IHf := FmImp
                  (FmAnd (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) (TmMul C Q))
                         (FmSub TyN1 TyN1 Q (TmMul k (TmVar 0))))
                  (FmSub TyN1 TyN1 (TmVar 0) (TmMul k C))).
    set (Prem := FmAnd (FmSub TyN1 TyN1 (TmMul S0 S0) (TmMul C Q))
                       (FmSub TyN1 TyN1 Q (TmMul k S0))).
    apply ND_ImpI; [unfold Prem, S0, C, Q, k; solve_wf |].
    set (D1 := [Prem; IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, Prem, IHf, S0, C, Q, k; solve_del).
    assert (HP : muIPV_nd G1 D1 Prem) by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hpz : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul S0 S0) (TmMul C Q)))
      by (eapply ND_AndE1; exact HP).
    assert (Hq_ks : muIPV_nd G1 D1 (FmSub TyN1 TyN1 Q (TmMul k S0)))
      by (eapply ND_AndE2; exact HP).
    assert (Hcq_cks : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul C Q) (TmMul C (TmMul k S0))))
      by (apply mul_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HD1 | unfold C; solve_ty] | exact Hq_ks]).
    pose proof (ipv_sub_trans _ _ _ _ _ _ _ _ Hpz Hcq_cks) as Hss_cks.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 C k S0 _
                  HD1 ltac:(unfold C; solve_ty) ltac:(unfold k; solve_ty) ltac:(unfold S0; solve_ty) mul_assoc_prv) as Ha; simpl in Ha.
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 C k _
                  HD1 ltac:(unfold C; solve_ty) ltac:(unfold k; solve_ty) mul_comm_prv) as Hck; simpl in Hck.
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmMul k C) S0 _
                  HD1 ltac:(unfold k, C; solve_ty) ltac:(unfold S0; solve_ty) mul_comm_prv) as Hkcs; simpl in Hkcs.
    assert (Hrhs_eq : muIPV_nd G1 D1 (FmEq TyN1 (TmMul C (TmMul k S0)) (TmMul S0 (TmMul k C)))).
    { eapply ipv_eq_trans; [apply ipv_eq_sym; exact Ha |].
      eapply ipv_eq_trans; [eapply ipv_mul_cong; [exact Hck | apply ND_EqI; [exact HD1 | unfold S0; solve_ty]] | exact Hkcs]. }
    assert (Hss_skc : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul S0 S0) (TmMul S0 (TmMul k C))))
      by (eapply ipv_sub_eq_r; [exact Hrhs_eq | exact Hss_cks]).
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 0) S0 (TmMul k C) _
                  HD1 ltac:(solve_ty) ltac:(unfold S0; solve_ty) ltac:(unfold k, C; solve_ty) mul_succ_le_cancel_l_prv) as Hcan; simpl in Hcan.
    eapply ND_ImpE; [exact Hcan | exact Hss_skc].
Qed.

Theorem dinur_walk_amplification :
  fp_prv __fp_ipv [TyList TyN1; TyN1]
    (FmImp
      (FmSub TyN1 TyN1 (sum_sq_vals (TmVar 0)) (TmMul (TmVar 1) (sum_vals (TmVar 0))))
      (FmSub TyN1 TyN1 (sum_vals (TmVar 0)) (TmMul (TmVar 1) (count_pos (TmVar 0))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyList TyN1; TyN1]).
  apply ND_ImpI; [solve_wf |].
  set (D := [FmSub TyN1 TyN1 (sum_sq_vals (TmVar 0)) (TmMul (TmVar 1) (sum_vals (TmVar 0)))]).
  assert (HD : Forall (wf_fm G) D) by solve_del.
  pose proof (ipv_inst1 G D (TyList TyN1) (TmVar 0) _ HD ltac:(solve_ty) paley_zygmund_second_moment) as Hpz; simpl in Hpz.
  pose proof (ipv_inst4 G D TyN1 TyN1 TyN1 TyN1
                (sum_vals (TmVar 0)) (count_pos (TmVar 0)) (sum_sq_vals (TmVar 0)) (TmVar 1) _
                HD ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) dinur_arith_core_prv) as Hcore; simpl in Hcore.
  eapply ND_ImpE; [exact Hcore |].
  apply ND_AndI; [exact Hpz | apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]].
Qed.
