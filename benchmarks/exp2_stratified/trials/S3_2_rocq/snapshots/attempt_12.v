From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 120.
Set Printing Depth 100.

Print wf_fm.
Print is_Delta0.
Print fm_subst0.
Print tm_subst0.
Print scons.
Print up_ren.
Print fm_shift.
Print tm_shift.

Definition rh_step : tm :=
  TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))).
Definition right_height (t : tm) : tm :=
  TmIter FPureTree TyN1 t rh_step t.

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

Ltac solve_ht :=
  repeat match goal with
  | |- has_type _ (TmVar _) _ => apply T_Var; [reflexivity || assumption | reflexivity]
  | |- has_type _ TmUnit _ => apply T_Unit; (reflexivity || assumption)
  | |- has_type _ TmZeroN1 _ => apply ht_ZeroN1; (reflexivity || assumption)
  | |- has_type _ (TmSucc _) _ => apply ht_Succ
  | |- has_type _ (TmInl _ _ _) _ => apply T_Inl; [reflexivity |]
  | |- has_type _ (TmInr _ _ _) _ => apply T_Inr; [reflexivity |]
  | |- has_type _ (TmIn _ _) _ => apply T_In; [reflexivity |]
  end.

Ltac solve_wf :=
  repeat (apply WF_Imp || apply WF_And || apply WF_Or || apply wf_fm_Not || apply wf_fm_Iff || constructor || reflexivity || assumption || solve_ht).

Lemma succ_cong_schema :
  muIPV_nd [TyN1; TyN1] []
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1)) (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
Proof.
  apply ND_ImpI; [solve_wf|].
  eapply ND_EqE with (sigma := TyN1) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | simpl; auto].
  - cbn [fm_subst0 fm_subst]. apply ND_EqI; [solve_wf | solve_ht].
  all: match goal with |- ?G => fail 0 "OPEN_GOAL:" G end.
Qed.
