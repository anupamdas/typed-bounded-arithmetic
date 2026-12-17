From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition bor (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition bnor (x y : tm) : tm := bnot (bor x y).

Definition swap_step : tm :=
  TmCase (TmVar 0) TmLeaf (TmNode (TmSnd (TmVar 0)) (TmFst (TmVar 0))).

Definition swap_tree (t : tm) : tm :=
  TmIter FPureTree TyPureTree t swap_step t.

Definition eval_nor_step (v : tm) : tm :=
  TmCase (TmVar 0)
    (tm_shift (tm_shift v))
    (bnor (TmFst (TmVar 0)) (TmSnd (TmVar 0))).

Definition eval_nor (v t : tm) : tm :=
  TmIter FPureTree TyTwo t (eval_nor_step v) TmTT.

(* --- Typing & Well-Formedness Helpers --- *)

Lemma ht_map_FPureTree :
  forall G sig v br,
    wf_ctx G = true ->
    has_type G v (unfold_mu FPureTree) ->
    has_type (TyPureTree :: G) br sig ->
    is_closed sig = true ->
    has_type G (TmMap FPureTree v [br]) (ty_subst0 sig FPureTree).
Proof.
  intros G sig v br Hwf Hv Hbr Hcl.
  change (ty_subst0 sig FPureTree) with (ty_inst [sig] FPureTree).
  eapply T_Map with (alphas := [TyPureTree]) (betas := [sig]); cbn; auto.
  - rewrite Hcl; reflexivity.
  - repeat constructor; auto.
Qed.

Lemma ht_map_Prod :
  forall G sig v1 v2 br,
    wf_ctx G = true ->
    has_type G v1 TyPureTree ->
    has_type G v2 TyPureTree ->
    has_type (TyPureTree :: G) br sig ->
    is_closed sig = true ->
    has_type G (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair v1 v2) [br]) (TyProd sig sig).
Proof.
  intros G sig v1 v2 br Hwf Hv1 Hv2 Hbr Hcl.
  change (TyProd sig sig) with (ty_inst [sig] (TyProd (TyVar 0) (TyVar 0))).
  eapply T_Map with (alphas := [TyPureTree]) (betas := [sig]); cbn; auto.
  - rewrite Hcl; reflexivity.
  - apply T_Pair; auto.
  - repeat constructor; auto.
Qed.

Lemma ht_map_Var0 :
  forall G sig v br,
    wf_ctx G = true ->
    has_type G v TyPureTree ->
    has_type (TyPureTree :: G) br sig ->
    is_closed sig = true ->
    has_type G (TmMap (TyVar 0) v [br]) sig.
Proof.
  intros G sig v br Hwf Hv Hbr Hcl.
  change sig with (ty_inst [sig] (TyVar 0)).
  eapply T_Map with (alphas := [TyPureTree]) (betas := [sig]); cbn; auto.
  - rewrite Hcl; reflexivity.
  - repeat constructor; auto.
Qed.

Lemma ht_map_One :
  forall G sig br,
    wf_ctx G = true ->
    has_type (TyPureTree :: G) br sig ->
    is_closed sig = true ->
    has_type G (TmMap TyOne TmUnit [br]) TyOne.
Proof.
  intros G sig br Hwf Hbr Hcl.
  change TyOne with (ty_inst [sig] TyOne).
  eapply T_Map with (alphas := [TyPureTree]) (betas := [sig]); cbn; auto.
  - rewrite Hcl; reflexivity.
  - apply T_Unit; auto.
  - repeat constructor; auto.
Qed.

Ltac solve_closed :=
  cbn;
  repeat match goal with
  | H : is_closed _ = true |- _ => rewrite H
  end;
  try reflexivity; auto.

Ltac solve_ht :=
  cbn -[FPureTree TyPureTree TyTwo TyN1 FN1];
  match goal with
  | |- has_type_branches _ [] [] [] => apply TB_Nil
  | |- has_type_branches _ (_ :: _) (_ :: _) (_ :: _) => eapply TB_Cons; solve_ht
  | |- has_type _ (TmVar _) _ => eapply T_Var; [solve_closed | reflexivity]
  | |- has_type _ TmUnit _ => apply T_Unit; solve_closed
  | |- has_type _ (TmInl _ _ _) _ => apply T_Inl; [solve_closed | solve_ht]
  | |- has_type _ (TmInr _ _ _) _ => apply T_Inr; [solve_closed | solve_ht]
  | |- has_type _ (TmPair _ _) _ => apply T_Pair; solve_ht
  | |- has_type _ (TmFst _) _ => eapply T_Fst; solve_ht
  | |- has_type _ (TmSnd _) _ => eapply T_Snd; solve_ht
  | |- has_type _ (TmCase _ _ _) _ => eapply T_Case; solve_ht
  | |- has_type _ (TmIn _ _) _ => apply T_In; [solve_closed | solve_ht]
  | |- has_type _ (TmOut _) _ => apply T_Out; solve_ht
  | |- has_type _ (TmNorm _) _ => eapply T_Norm; solve_ht
  | |- has_type _ (TmAdd _ _) _ => apply T_Add; solve_ht
  | |- has_type _ (TmMul _ _) _ => apply T_Mul; solve_ht
  | |- has_type _ (TmIter _ _ _ _ _) _ =>
         eapply T_Iter; [solve_closed | solve_ht | solve_ht | solve_ht]
  | |- has_type _ (TmMap FPureTree _ [_]) _ =>
         eapply ht_map_FPureTree; [solve_closed | solve_ht | solve_ht | solve_closed]
  | |- has_type _ (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair _ _) [_]) _ =>
         eapply ht_map_Prod; [solve_closed | solve_ht | solve_ht | solve_ht | solve_closed]
  | |- has_type _ (TmMap (TyVar 0) _ [_]) _ =>
         eapply ht_map_Var0; [solve_closed | solve_ht | solve_ht | solve_closed]
  | |- has_type _ (TmMap TyOne TmUnit [_]) _ =>
         eapply ht_map_One; [solve_closed | solve_ht | solve_closed]
  | |- has_type _ _ _ =>
         eassumption ||
         (progress unfold bnot, bor, bnor, swap_tree, swap_step,
                          eval_nor, eval_nor_step,
                          TmLeaf, TmNode, TmFF, TmTT, TmZeroN1, TmSucc;
          solve_ht)
  end.

Ltac solve_wf :=
  cbn -[FPureTree TyPureTree TyTwo TyN1 FN1];
  repeat match goal with
  | |- Forall (wf_fm _) [] => apply Forall_nil
  | |- Forall (wf_fm _) (_ :: _) => apply Forall_cons; [solve_wf | ]
  | |- wf_fm _ FmBot => apply WF_Bot; solve_closed
  | |- wf_fm _ FmTop => apply WF_Top; solve_closed
  | |- wf_fm _ (FmEq _ _ _) => apply WF_Eq; solve_ht
  | |- wf_fm _ (FmSub _ _ _ _) => apply WF_Sub; solve_ht
  | |- wf_fm _ (FmAnd _ _) => apply WF_And; solve_wf
  | |- wf_fm _ (FmOr _ _) => apply WF_Or; solve_wf
  | |- wf_fm _ (FmImp _ _) => apply WF_Imp; solve_wf
  | |- wf_fm _ (FmForall _ _) => apply WF_Forall; [solve_closed | solve_wf]
  | |- wf_fm _ (FmExists _ _) => apply WF_Exists; [solve_closed | solve_wf]
  | |- wf_fm _ _ =>
         progress unfold FmNot, FmIff, FmPrec, FmBForallSub, FmBExistsSub,
                         FmBForallStrictSub, FmBExistsStrictSub, FmGuardEq;
         solve_wf
  end; auto.

(* --- ND Combinators --- *)

Definition ipv_wf := muPV_axiom_wf Intuitionistic.

Lemma ipv_ax :
  forall G Delta phi,
    Forall (wf_fm G) Delta ->
    muPV_axiom Intuitionistic G phi ->
    muIPV_nd G Delta phi.
Proof.
  intros; apply ND_Ax; auto.
Qed.

Lemma ipv_refl :
  forall G Delta sig t,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    has_type G t sig ->
    muIPV_nd G Delta (FmEq sig t t).
Proof.
  intros; apply ND_EqI; auto.
Qed.

Lemma ipv_sym :
  forall G Delta sig s t,
    has_type G s sig ->
    has_type G t sig ->
    muIPV_nd G Delta (FmEq sig s t) ->
    muIPV_nd G Delta (FmEq sig t s).
Proof.
  intros; eapply nd_eq_sym; eauto; exact ipv_wf.
Qed.

Lemma ipv_cut :
  forall G Delta phi psi,
    muIPV_nd G Delta phi ->
    muIPV_nd G (phi :: Delta) psi ->
    muIPV_nd G Delta psi.
Proof.
  intros; eapply nd_cut; eauto; exact ipv_wf.
Qed.

Lemma ipv_from_nil :
  forall G Delta phi,
    Forall (wf_fm G) Delta ->
    muIPV_nd G [] phi ->
    muIPV_nd G Delta phi.
Proof.
  intros; eapply nd_from_nil; eauto; exact ipv_wf.
Qed.

Lemma ipv_subst :
  forall G1 G2 sub Delta phi,
    muIPV_nd G1 Delta phi ->
    wf_ctx G2 = true ->
    (forall x a, nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
    muIPV_nd G2 (map (fm_subst sub) Delta) (fm_subst sub phi).
Proof.
  intros; eapply nd_subst; eauto; exact ipv_wf.
Qed.

Lemma ipv_inst_nil :
  forall G1 G2 s Delta phi,
    muIPV_prv G1 phi ->
    Forall (wf_fm G2) Delta ->
    wf_ctx G2 = true ->
    (forall x a, nth_error G1 x = Some a -> has_type G2 (s x) a) ->
    muIPV_nd G2 Delta (fm_subst s phi).
Proof.
  intros G1 G2 s Delta phi Hprv HD Hwf Hs.
  eapply ipv_from_nil; [exact HD | ].
  replace (@nil fm) with (map (fm_subst s) (@nil fm)) by reflexivity.
  eapply ipv_subst; [exact (prv_to_ipv _ [] _ (Forall_nil _) Hprv) | exact Hwf | exact Hs].
Qed.

Ltac inst_prv Hprv s :=
  eapply (@ipv_inst_nil _ _ s _ _ Hprv);
    [ solve_wf
    | solve_closed
    | intros [|[|[|[|[|?]]]]] ? Hnth; cbn in Hnth;
      inversion Hnth; subst; solve_ht ].

(* --- Congruence Lemmas in Canonical Contexts --- *)

Lemma congr_norm_prv :
  forall sig, is_closed sig = true ->
  muIPV_prv [sig; sig]
    (FmImp (FmEq sig (TmVar 0) (TmVar 1))
           (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
Proof.
  intros sig Hcl.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := sig) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 0))).
  - solve_wf.
  - apply ND_Hyp; [solve_closed | solve_wf | left; reflexivity].
  - cbn. apply ipv_refl; [solve_closed | solve_wf | solve_ht].
Qed.

Lemma congr_succ_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1))
           (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyN1) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_add_prv :
  muIPV_prv [TyN1; TyN1; TyN1; TyN1]
    (FmImp (FmAnd (FmEq TyN1 (TmVar 0) (TmVar 2)) (FmEq TyN1 (TmVar 1) (TmVar 3)))
           (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 2) (TmVar 3)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyN1) (s := TmVar 0) (t := TmVar 2)
    (phi := FmEq TyN1 (TmAdd (TmVar 1) (TmVar 2)) (TmAdd (TmVar 0) (TmVar 4))).
  - solve_wf.
  - eapply ND_AndE1. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn.
    eapply ND_EqE with (sigma := TyN1) (s := TmVar 1) (t := TmVar 3)
      (phi := FmEq TyN1 (TmAdd (TmVar 1) (TmVar 2)) (TmAdd (TmVar 1) (TmVar 0))).
    + solve_wf.
    + eapply ND_AndE2. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
    + cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_pair_PureTree_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree; TyPureTree]
    (FmImp (FmAnd (FmEq TyPureTree (TmVar 0) (TmVar 2)) (FmEq TyPureTree (TmVar 1) (TmVar 3)))
           (FmEq (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1)) (TmPair (TmVar 2) (TmVar 3)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyPureTree) (s := TmVar 0) (t := TmVar 2)
    (phi := FmEq (TyProd TyPureTree TyPureTree) (TmPair (TmVar 1) (TmVar 2)) (TmPair (TmVar 0) (TmVar 4))).
  - solve_wf.
  - eapply ND_AndE1. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn.
    eapply ND_EqE with (sigma := TyPureTree) (s := TmVar 1) (t := TmVar 3)
      (phi := FmEq (TyProd TyPureTree TyPureTree) (TmPair (TmVar 1) (TmVar 2)) (TmPair (TmVar 1) (TmVar 0))).
    + solve_wf.
    + eapply ND_AndE2. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
    + cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_pair_Two_prv :
  muIPV_prv [TyTwo; TyTwo; TyTwo; TyTwo]
    (FmImp (FmAnd (FmEq TyTwo (TmVar 0) (TmVar 2)) (FmEq TyTwo (TmVar 1) (TmVar 3)))
           (FmEq (TyProd TyTwo TyTwo) (TmPair (TmVar 0) (TmVar 1)) (TmPair (TmVar 2) (TmVar 3)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyTwo) (s := TmVar 0) (t := TmVar 2)
    (phi := FmEq (TyProd TyTwo TyTwo) (TmPair (TmVar 1) (TmVar 2)) (TmPair (TmVar 0) (TmVar 4))).
  - solve_wf.
  - eapply ND_AndE1. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn.
    eapply ND_EqE with (sigma := TyTwo) (s := TmVar 1) (t := TmVar 3)
      (phi := FmEq (TyProd TyTwo TyTwo) (TmPair (TmVar 1) (TmVar 2)) (TmPair (TmVar 1) (TmVar 0))).
    + solve_wf.
    + eapply ND_AndE2. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
    + cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_inl_Two_prv :
  muIPV_prv [TyOne; TyOne]
    (FmImp (FmEq TyOne (TmVar 0) (TmVar 1))
           (FmEq TyTwo (TmInl TyOne TyOne (TmVar 0)) (TmInl TyOne TyOne (TmVar 1)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyOne) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyTwo (TmInl TyOne TyOne (TmVar 1)) (TmInl TyOne TyOne (TmVar 0))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_inr_Two_prv :
  muIPV_prv [TyOne; TyOne]
    (FmImp (FmEq TyOne (TmVar 0) (TmVar 1))
           (FmEq TyTwo (TmInr TyOne TyOne (TmVar 0)) (TmInr TyOne TyOne (TmVar 1)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyOne) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyTwo (TmInr TyOne TyOne (TmVar 1)) (TmInr TyOne TyOne (TmVar 0))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_inl_FPureTree_prv :
  muIPV_prv [TyOne; TyOne]
    (FmImp (FmEq TyOne (TmVar 0) (TmVar 1))
           (FmEq (unfold_mu FPureTree)
                 (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))
                 (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 1)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyOne) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq (unfold_mu FPureTree)
                 (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 1))
                 (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_inl_FTwo_prv :
  muIPV_prv [TyOne; TyOne]
    (FmImp (FmEq TyOne (TmVar 0) (TmVar 1))
           (FmEq (ty_subst0 TyTwo FPureTree)
                 (TmInl TyOne (TyProd TyTwo TyTwo) (TmVar 0))
                 (TmInl TyOne (TyProd TyTwo TyTwo) (TmVar 1)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyOne) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq (ty_subst0 TyTwo FPureTree)
                 (TmInl TyOne (TyProd TyTwo TyTwo) (TmVar 1))
                 (TmInl TyOne (TyProd TyTwo TyTwo) (TmVar 0))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_inr_FPureTree_prv :
  muIPV_prv [TyProd TyPureTree TyPureTree; TyProd TyPureTree TyPureTree]
    (FmImp (FmEq (TyProd TyPureTree TyPureTree) (TmVar 0) (TmVar 1))
           (FmEq (unfold_mu FPureTree)
                 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))
                 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 1)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyProd TyPureTree TyPureTree) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq (unfold_mu FPureTree)
                 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 1))
                 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_inr_FTwo_prv :
  muIPV_prv [TyProd TyTwo TyTwo; TyProd TyTwo TyTwo]
    (FmImp (FmEq (TyProd TyTwo TyTwo) (TmVar 0) (TmVar 1))
           (FmEq (ty_subst0 TyTwo FPureTree)
                 (TmInr TyOne (TyProd TyTwo TyTwo) (TmVar 0))
                 (TmInr TyOne (TyProd TyTwo TyTwo) (TmVar 1)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyProd TyTwo TyTwo) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq (ty_subst0 TyTwo FPureTree)
                 (TmInr TyOne (TyProd TyTwo TyTwo) (TmVar 1))
                 (TmInr TyOne (TyProd TyTwo TyTwo) (TmVar 0))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_node_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree; TyPureTree]
    (FmImp (FmAnd (FmEq TyPureTree (TmVar 0) (TmVar 2)) (FmEq TyPureTree (TmVar 1) (TmVar 3)))
           (FmEq TyPureTree (TmNode (TmVar 0) (TmVar 1)) (TmNode (TmVar 2) (TmVar 3)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyPureTree) (s := TmVar 0) (t := TmVar 2)
    (phi := FmEq TyPureTree (TmNode (TmVar 1) (TmVar 2)) (TmNode (TmVar 0) (TmVar 4))).
  - solve_wf.
  - eapply ND_AndE1. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn.
    eapply ND_EqE with (sigma := TyPureTree) (s := TmVar 1) (t := TmVar 3)
      (phi := FmEq TyPureTree (TmNode (TmVar 1) (TmVar 2)) (TmNode (TmVar 1) (TmVar 0))).
    + solve_wf.
    + eapply ND_AndE2. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
    + cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_bnot_prv :
  muIPV_prv [TyTwo; TyTwo]
    (FmImp (FmEq TyTwo (TmVar 0) (TmVar 1))
           (FmEq TyTwo (bnot (TmVar 0)) (bnot (TmVar 1)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyTwo) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyTwo (bnot (TmVar 1)) (bnot (TmVar 0))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_bnor_prv :
  muIPV_prv [TyTwo; TyTwo; TyTwo; TyTwo]
    (FmImp (FmAnd (FmEq TyTwo (TmVar 0) (TmVar 2)) (FmEq TyTwo (TmVar 1) (TmVar 3)))
           (FmEq TyTwo (bnor (TmVar 0) (TmVar 1)) (bnor (TmVar 2) (TmVar 3)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyTwo) (s := TmVar 0) (t := TmVar 2)
    (phi := FmEq TyTwo (bnor (TmVar 1) (TmVar 2)) (bnor (TmVar 0) (TmVar 4))).
  - solve_wf.
  - eapply ND_AndE1. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn.
    eapply ND_EqE with (sigma := TyTwo) (s := TmVar 1) (t := TmVar 3)
      (phi := FmEq TyTwo (bnor (TmVar 1) (TmVar 2)) (bnor (TmVar 1) (TmVar 0))).
    + solve_wf.
    + eapply ND_AndE2. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
    + cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_swap_case_prv :
  muIPV_prv [unfold_mu FPureTree; unfold_mu FPureTree]
    (FmImp (FmEq (unfold_mu FPureTree) (TmVar 0) (TmVar 1))
           (FmEq TyPureTree
              (TmCase (TmVar 0) TmLeaf (TmNode (TmSnd (TmVar 0)) (TmFst (TmVar 0))))
              (TmCase (TmVar 1) TmLeaf (TmNode (TmSnd (TmVar 0)) (TmFst (TmVar 0)))))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := unfold_mu FPureTree) (s := TmVar 0) (t := TmVar 1)
    (phi := FmEq TyPureTree
              (TmCase (TmVar 1) TmLeaf (TmNode (TmSnd (TmVar 0)) (TmFst (TmVar 0))))
              (TmCase (TmVar 0) TmLeaf (TmNode (TmSnd (TmVar 0)) (TmFst (TmVar 0))))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_eval_case_prv :
  muIPV_prv [TyTwo; ty_subst0 TyTwo FPureTree; ty_subst0 TyTwo FPureTree]
    (FmImp (FmEq (ty_subst0 TyTwo FPureTree) (TmVar 1) (TmVar 2))
           (FmEq TyTwo
              (TmCase (TmVar 1) (TmVar 1) (bnor (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
              (TmCase (TmVar 2) (TmVar 1) (bnor (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := ty_subst0 TyTwo FPureTree) (s := TmVar 1) (t := TmVar 2)
    (phi := FmEq TyTwo
              (TmCase (TmVar 2) (TmVar 2) (bnor (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
              (TmCase (TmVar 0) (TmVar 2) (bnor (TmFst (TmVar 0)) (TmSnd (TmVar 0))))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma congr_eval_nor_tree_prv :
  muIPV_prv [TyTwo; TyPureTree; TyPureTree]
    (FmImp (FmEq TyPureTree (TmVar 1) (TmVar 2))
           (FmEq TyTwo (eval_nor (TmVar 0) (TmVar 1)) (eval_nor (TmVar 0) (TmVar 2)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyPureTree) (s := TmVar 1) (t := TmVar 2)
    (phi := FmEq TyTwo (eval_nor (TmVar 1) (TmVar 2)) (eval_nor (TmVar 1) (TmVar 0))).
  - solve_wf.
  - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - cbn. apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

Lemma sub_n1_congr_prv :
  muIPV_prv [TyN1; TyN1; TyN1; TyN1]
    (FmImp (FmAnd (FmEq TyN1 (TmVar 0) (TmVar 2)) (FmEq TyN1 (TmVar 1) (TmVar 3)))
           (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
                  (FmSub TyN1 TyN1 (TmVar 2) (TmVar 3)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ]; apply ND_ImpI; [solve_wf | ].
  eapply ND_EqE with (sigma := TyN1) (s := TmVar 0) (t := TmVar 2)
    (phi := FmSub TyN1 TyN1 (TmVar 0) (TmVar 4)).
  - solve_wf.
  - eapply ND_AndE1. apply ND_Hyp; [reflexivity | solve_wf | right; left; reflexivity].
  - cbn.
    eapply ND_EqE with (sigma := TyN1) (s := TmVar 1) (t := TmVar 3)
      (phi := FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)).
    + solve_wf.
    + eapply ND_AndE2. apply ND_Hyp; [reflexivity | solve_wf | right; left; reflexivity].
    + cbn. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
Qed.

(* --- N1 Arithmetic Helpers --- *)

Lemma n1_sub_trans_nd :
  forall G Delta x y z,
    Forall (wf_fm G) Delta ->
    has_type G x TyN1 ->
    has_type G y TyN1 ->
    has_type G z TyN1 ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 x y) ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 y z) ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 x z).
Proof.
  intros G Delta x y z HD Hx Hy Hz Hxy Hyz.
  eapply ND_ImpE.
  - apply ipv_ax; [exact HD | exact (Ax_S5_Trans Intuitionistic G TyN1 TyN1 TyN1 x y z Hx Hy Hz)].
  - apply ND_AndI; [exact Hxy | exact Hyz].
Qed.

Lemma n1_le_succ_r_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 1)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply nd_iff_r.
  - apply ipv_from_nil; [solve_wf | ].
    exact (prv_to_ipv _ [] _ (Forall_nil _) prop_3_7_a_succ_iff).
  - apply ND_OrI2; [solve_wf | ].
    apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
Qed.

Lemma n1_succ_le_mono_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply nd_iff_r.
  - apply ipv_from_nil; [solve_wf | ].
    exact (prv_to_ipv _ [] _ (Forall_nil _) prop_3_7_a_succ_cancel).
  - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
Qed.

Lemma n1_add_le_mono_prv :
  muIPV_prv [TyN1; TyN1; TyN1; TyN1]
    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2)) (FmSub TyN1 TyN1 (TmVar 1) (TmVar 3)))
           (FmSub TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 2) (TmVar 3)))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  eapply n1_sub_trans_nd with (y := TmAdd (TmVar 2) (TmVar 1));
    [solve_wf | solve_ht | solve_ht | solve_ht | | ].
  - eapply ND_ImpE.
    + inst_prv add_le_mono_r_prv (scons (TmVar 0) (scons (TmVar 2) (scons (TmVar 1) TmVar))).
    + eapply ND_AndE1. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
  - eapply ND_ImpE.
    + inst_prv add_le_mono_l_prv (scons (TmVar 2) (scons (TmVar 1) (scons (TmVar 3) TmVar))).
    + eapply ND_AndE2. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
Qed.

(* --- Norm of Leaf & Node --- *)

Lemma norm_node_eq_prv :
  muIPV_prv [TyPureTree; TyPureTree]
    (FmEq TyN1
       (TmNorm (TmNode (TmVar 0) (TmVar 1)))
       (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))))).
Proof.
  apply ipv_to_prv.
  eapply ipv_eq_trans.
  - apply ipv_ax; [apply Forall_nil | eapply Ax_N2_In; [reflexivity | solve_ht]].
  - eapply ND_ImpE.
    + inst_prv congr_succ_prv
        (scons (TmNorm (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1))))
               (scons (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))) TmVar)).
    + eapply ipv_eq_trans.
      * apply ipv_ax; [apply Forall_nil | eapply Ax_N2_Inr; [reflexivity | solve_ht]].
      * eapply ND_ImpE.
        -- inst_prv congr_succ_prv
             (scons (TmNorm (TmPair (TmVar 0) (TmVar 1)))
                    (scons (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))) TmVar)).
        -- apply ipv_ax; [apply Forall_nil | eapply Ax_N2_Pair; solve_ht].
Qed.

Lemma norm_node_bounds_prv :
  muIPV_prv [TyPureTree; TyPureTree]
    (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmNode (TmVar 0) (TmVar 1))))
           (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmNode (TmVar 0) (TmVar 1))))).
Proof.
  apply ipv_to_prv.
  assert (Hlift : forall a,
    has_type [TyPureTree; TyPureTree] a TyN1 ->
    muIPV_nd [TyPureTree; TyPureTree] []
      (FmSub TyN1 TyN1 a (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))) ->
    muIPV_nd [TyPureTree; TyPureTree] []
      (FmSub TyN1 TyN1 a (TmNorm (TmNode (TmVar 0) (TmVar 1))))).
  { intros a Ha Hle.
    set (s0 := TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))).
    assert (H1 : muIPV_nd [TyPureTree; TyPureTree] [] (FmSub TyN1 TyN1 a (TmSucc s0))).
    { eapply ND_ImpE; [| exact Hle].
      inst_prv n1_le_succ_r_prv (scons a (scons s0 TmVar)). }
    assert (H2 : muIPV_nd [TyPureTree; TyPureTree] [] (FmSub TyN1 TyN1 a (TmSucc (TmSucc s0)))).
    { eapply ND_ImpE; [| exact H1].
      inst_prv n1_le_succ_r_prv (scons a (scons (TmSucc s0) TmVar)). }
    assert (H3 : muIPV_nd [TyPureTree; TyPureTree] [] (FmSub TyN1 TyN1 a (TmSucc (TmSucc (TmSucc s0))))).
    { eapply ND_ImpE; [| exact H2].
      inst_prv n1_le_succ_r_prv (scons a (scons (TmSucc (TmSucc s0)) TmVar)). }
    eapply ND_ImpE; [eapply ND_ImpE | exact H3].
    - inst_prv sub_n1_congr_prv
        (scons a (scons (TmSucc (TmSucc (TmSucc s0)))
        (scons a (scons (TmNorm (TmNode (TmVar 0) (TmVar 1))) TmVar)))).
    - apply ND_AndI.
      + apply ipv_refl; [reflexivity | apply Forall_nil | exact Ha].
      + apply ipv_sym; [solve_ht | solve_ht | ].
        exact (prv_to_ipv _ [] _ (Forall_nil _) norm_node_eq_prv). }
  apply ND_AndI; apply Hlift; try solve_ht.
  - inst_prv le_add_r_prv (scons (TmNorm (TmVar 0)) (scons (TmNorm (TmVar 1)) TmVar)).
  - inst_prv le_add_l_prv (scons (TmNorm (TmVar 0)) (scons (TmNorm (TmVar 1)) TmVar)).
Qed.

Lemma norm_node_mono_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree; TyPureTree]
    (FmImp
       (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 3)))
              (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 2))))
       (FmSub TyN1 TyN1
              (TmNorm (TmNode (TmVar 0) (TmVar 1)))
              (TmNorm (TmNode (TmVar 2) (TmVar 3))))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  set (G := [TyPureTree; TyPureTree; TyPureTree; TyPureTree]).
  set (D := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 3)))
                   (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 2)))]).
  assert (Hadd : muIPV_nd G D
    (FmSub TyN1 TyN1
      (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
      (TmAdd (TmNorm (TmVar 3)) (TmNorm (TmVar 2))))).
  { eapply ND_ImpE.
    - inst_prv n1_add_le_mono_prv
        (scons (TmNorm (TmVar 0)) (scons (TmNorm (TmVar 1))
        (scons (TmNorm (TmVar 3)) (scons (TmNorm (TmVar 2)) TmVar)))).
    - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity]. }
  assert (Hadd2 : muIPV_nd G D
    (FmSub TyN1 TyN1
      (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
      (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 3))))).
  { eapply ND_ImpE; [eapply ND_ImpE | exact Hadd].
    - inst_prv sub_n1_congr_prv
        (scons (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
        (scons (TmAdd (TmNorm (TmVar 3)) (TmNorm (TmVar 2)))
        (scons (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
        (scons (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 3))) TmVar)))).
    - apply ND_AndI.
      + apply ipv_refl; [reflexivity | solve_wf | solve_ht].
      + inst_prv add_comm_prv (scons (TmNorm (TmVar 3)) (scons (TmNorm (TmVar 2)) TmVar)). }
  assert (Hs1 : muIPV_nd G D
    (FmSub TyN1 TyN1
      (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))
      (TmSucc (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 3)))))).
  { eapply ND_ImpE; [| exact Hadd2].
    inst_prv n1_succ_le_mono_prv
      (scons (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
             (scons (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 3))) TmVar)). }
  assert (Hs2 : muIPV_nd G D
    (FmSub TyN1 TyN1
      (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))
      (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 3))))))).
  { eapply ND_ImpE; [| exact Hs1].
    inst_prv n1_succ_le_mono_prv
      (scons (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))
             (scons (TmSucc (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 3)))) TmVar)). }
  assert (Hs3 : muIPV_nd G D
    (FmSub TyN1 TyN1
      (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))))
      (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 3)))))))).
  { eapply ND_ImpE; [| exact Hs2].
    inst_prv n1_succ_le_mono_prv
      (scons (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))
             (scons (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 3))))) TmVar)). }
  eapply ND_ImpE; [eapply ND_ImpE | exact Hs3].
  - inst_prv sub_n1_congr_prv
      (scons (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))))
      (scons (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 3))))))
      (scons (TmNorm (TmNode (TmVar 0) (TmVar 1)))
      (scons (TmNorm (TmNode (TmVar 2) (TmVar 3))) TmVar)))).
  - apply ND_AndI; apply ipv_sym; try solve_ht.
    + inst_prv norm_node_eq_prv (scons (TmVar 0) (scons (TmVar 1) TmVar)).
    + inst_prv norm_node_eq_prv (scons (TmVar 2) (scons (TmVar 3) TmVar)).
Qed.

(* --- swap_tree Unfolding Lemmas --- *)

Lemma swap_cand_leaf_prv :
  muIPV_prv [TyPureTree]
    (FmEq TyPureTree
      (iter_step_cand FPureTree TyPureTree
         (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) swap_step (TmVar 0))
      TmLeaf).
Proof.
  apply ipv_to_prv.
  cbn -[TmMap TmInl TmInr TmPair TmCase TmIter TmIn TmFst TmSnd TmUnit TmLeaf TmNode].
  set (G := [TyPureTree]).
  set (br := TmIter FPureTree TyPureTree (TmVar 0) (tm_ren (up_ren S) swap_step) (tm_shift (TmVar 0))).
  set (mp := TmMap FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) [br]).
  assert (Hmp1 : muIPV_nd G []
    (FmEq (unfold_mu FPureTree) mp
       (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmMap TyOne TmUnit [br])))).
  { apply ipv_ax; [apply Forall_nil | ].
    change (unfold_mu FPureTree) with (TySum (ty_inst [TyPureTree] TyOne) (ty_inst [TyPureTree] (TyProd (TyVar 0) (TyVar 0)))).
    eapply (Ax_D5_SumL Intuitionistic G TyOne (TyProd (TyVar 0) (TyVar 0)) [TyPureTree] [TyPureTree] [br] TmUnit);
      try reflexivity; solve_ht. }
  assert (Hmp2 : muIPV_nd G []
    (FmEq (unfold_mu FPureTree) mp (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit))).
  { eapply ipv_eq_trans; [exact Hmp1 | ].
    eapply ND_ImpE.
    - inst_prv congr_inl_FPureTree_prv (scons (TmMap TyOne TmUnit [br]) (scons TmUnit TmVar)).
    - apply ipv_ax; [apply Forall_nil | ].
      eapply (Ax_D5_One Intuitionistic G [TyPureTree] [TyPureTree] [br]);
        try reflexivity; solve_ht. }
  eapply ipv_eq_trans.
  - eapply ND_ImpE; [| exact Hmp2].
    inst_prv congr_swap_case_prv
      (scons mp (scons (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) TmVar)).
  - apply ipv_ax; [apply Forall_nil | ].
    eapply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyPureTree TyPureTree) TyPureTree TmUnit TmLeaf (TmNode (TmSnd (TmVar 0)) (TmFst (TmVar 0))));
      try reflexivity; solve_ht.
Qed.

Lemma swap_cand_node_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree]
    (FmEq TyPureTree
      (iter_step_cand FPureTree TyPureTree
         (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1)))
         swap_step (TmVar 2))
      (TmNode (TmIter FPureTree TyPureTree (TmVar 1) swap_step (TmVar 2))
              (TmIter FPureTree TyPureTree (TmVar 0) swap_step (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyPureTree; TyPureTree; TyPureTree]).
  set (l := TmVar 0).
  set (r := TmVar 1).
  set (B := TmVar 2).
  set (br := TmIter FPureTree TyPureTree (TmVar 0) (tm_ren (up_ren S) swap_step) (tm_shift B)).
  set (mp := TmMap FPureTree (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair l r)) [br]).
  set (sl := TmIter FPureTree TyPureTree l swap_step B).
  set (sr := TmIter FPureTree TyPureTree r swap_step B).
  assert (Hmp1 : muIPV_nd G []
    (FmEq (unfold_mu FPureTree) mp
       (TmInr TyOne (TyProd TyPureTree TyPureTree)
          (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair l r) [br])))).
  { apply ipv_ax; [apply Forall_nil | ].
    change (unfold_mu FPureTree) with (TySum (ty_inst [TyPureTree] TyOne) (ty_inst [TyPureTree] (TyProd (TyVar 0) (TyVar 0)))).
    eapply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (TyVar 0) (TyVar 0)) [TyPureTree] [TyPureTree] [br] (TmPair l r));
      try reflexivity; solve_ht. }
  assert (Hprod1 : muIPV_nd G []
    (FmEq (TyProd TyPureTree TyPureTree)
       (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair l r) [br])
       (TmPair (TmMap (TyVar 0) l [br]) (TmMap (TyVar 0) r [br])))).
  { apply ipv_ax; [apply Forall_nil | ].
    change (TyProd TyPureTree TyPureTree) with (TyProd (ty_inst [TyPureTree] (TyVar 0)) (ty_inst [TyPureTree] (TyVar 0))).
    eapply (Ax_D5_Prod Intuitionistic G (TyVar 0) (TyVar 0) [TyPureTree] [TyPureTree] [br] l r);
      try reflexivity; solve_ht. }
  assert (Hvar_l : muIPV_nd G [] (FmEq TyPureTree (TmMap (TyVar 0) l [br]) sl)).
  { apply ipv_ax; [apply Forall_nil | ].
    change sl with (tm_subst0 l br).
    eapply (Ax_D5_Var Intuitionistic G [TyPureTree] [TyPureTree] [br] 0 TyPureTree TyPureTree br l);
      try reflexivity; solve_ht. }
  assert (Hvar_r : muIPV_nd G [] (FmEq TyPureTree (TmMap (TyVar 0) r [br]) sr)).
  { apply ipv_ax; [apply Forall_nil | ].
    change sr with (tm_subst0 r br).
    eapply (Ax_D5_Var Intuitionistic G [TyPureTree] [TyPureTree] [br] 0 TyPureTree TyPureTree br r);
      try reflexivity; solve_ht. }
  assert (Hmp2 : muIPV_nd G []
    (FmEq (unfold_mu FPureTree) mp
       (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair sl sr)))).
  { eapply ipv_eq_trans; [exact Hmp1 | ].
    eapply ND_ImpE.
    - inst_prv congr_inr_FPureTree_prv
        (scons (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair l r) [br])
               (scons (TmPair sl sr) TmVar)).
    - eapply ipv_eq_trans; [exact Hprod1 | ].
      eapply ND_ImpE.
      + inst_prv congr_pair_PureTree_prv
          (scons (TmMap (TyVar 0) l [br]) (scons (TmMap (TyVar 0) r [br])
          (scons sl (scons sr TmVar)))).
      + apply ND_AndI; [exact Hvar_l | exact Hvar_r]. }
  cbn -[TmMap TmInl TmInr TmPair TmCase TmIter TmIn TmFst TmSnd TmUnit TmLeaf TmNode].
  eapply ipv_eq_trans.
  - eapply ND_ImpE; [| exact Hmp2].
    inst_prv congr_swap_case_prv
      (scons mp (scons (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair sl sr)) TmVar)).
  - eapply ipv_eq_trans with (t2 := TmNode (TmSnd (TmPair sl sr)) (TmFst (TmPair sl sr))).
    + apply ipv_ax; [apply Forall_nil | ].
      eapply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyPureTree TyPureTree) TyPureTree (TmPair sl sr) TmLeaf (TmNode (TmSnd (TmVar 0)) (TmFst (TmVar 0))));
        try reflexivity; solve_ht.
    + eapply ND_ImpE.
      * inst_prv congr_node_prv
          (scons (TmSnd (TmPair sl sr)) (scons (TmFst (TmPair sl sr))
          (scons sr (scons sl TmVar)))).
      * apply ND_AndI; apply ipv_ax;
          [ apply Forall_nil | eapply Ax_D2_Snd; solve_ht
          | apply Forall_nil | eapply Ax_D2_Fst; solve_ht ].
Qed.

Lemma swap_iter_leaf_prv :
  muIPV_prv [TyPureTree]
    (FmImp (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0)))
           (FmEq TyPureTree (TmIter FPureTree TyPureTree TmLeaf swap_step (TmVar 0)) TmLeaf)).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  set (G := [TyPureTree]).
  set (D := [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]).
  set (v := TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit).
  set (cand := iter_step_cand FPureTree TyPureTree v swap_step (TmVar 0)).
  assert (Hcand : muIPV_nd G D (FmEq TyPureTree cand TmLeaf)).
  { apply ipv_from_nil; [solve_wf | ].
    exact (prv_to_ipv _ [] _ (Forall_nil _) swap_cand_leaf_prv). }
  assert (Hnorm_eq : muIPV_nd G D (FmEq TyN1 (TmNorm cand) (TmNorm TmLeaf))).
  { eapply ND_ImpE; [| exact Hcand].
    inst_prv (congr_norm_prv TyPureTree eq_refl) (scons cand (scons TmLeaf TmVar)). }
  assert (Hnorm_le : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm TmLeaf))).
  { eapply ND_ImpE; [eapply ND_ImpE | ].
    - inst_prv sub_n1_congr_prv
        (scons (TmNorm TmLeaf) (scons (TmNorm TmLeaf) (scons (TmNorm cand) (scons (TmNorm TmLeaf) TmVar)))).
    - apply ND_AndI.
      + apply ipv_sym; [solve_ht | solve_ht | exact Hnorm_eq].
      + apply ipv_refl; [reflexivity | solve_wf | solve_ht].
    - apply sub_refl_nd; [reflexivity | solve_wf | solve_ht]. }
  assert (HI1_guard : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 0)))).
  { eapply n1_sub_trans_nd; [solve_wf | solve_ht | solve_ht | solve_ht | exact Hnorm_le | ].
    apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity]. }
  eapply ipv_eq_trans; [| exact Hcand].
  eapply ND_ImpE; [| exact HI1_guard].
  apply ipv_ax; [solve_wf | ].
  eapply (Ax_I1 Intuitionistic G FPureTree TyPureTree TyPureTree v swap_step (TmVar 0));
    try reflexivity; solve_ht.
Qed.

(* --- Tree Induction Combinator --- *)

Lemma tree_ind_apply_forall :
  forall G phi,
    wf_ctx G = true ->
    wf_fm (TyPureTree :: G) phi ->
    is_Delta0 phi ->
    wf_fm (TyPureTree :: TyPureTree :: G)
      (FmAnd (fm_ren (scons 1 (fun i => S (S i))) phi) (fm_ren (up_ren S) phi)) ->
    muIPV_nd G [] (fm_subst0 TmLeaf phi) ->
    muIPV_nd (TyPureTree :: TyPureTree :: G)
      [FmAnd (fm_ren (scons 1 (fun i => S (S i))) phi) (fm_ren (up_ren S) phi)]
      (fm_subst (scons (TmNode (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi) ->
    muIPV_prv G (FmForall TyPureTree phi).
Proof.
  intros G phi HwfG Hwfphi Hd0 HwfIH Hbase Hstep.
  apply ipv_to_prv.
  eapply ND_ImpE.
  - apply prv_to_ipv; [apply Forall_nil | ].
    apply lemma_3_8_c_tree_ind; auto.
  - apply ND_AndI; [exact Hbase | ].
    apply ND_ForallI; [reflexivity | exact HwfG | apply Forall_nil | ].
    apply ND_ForallI; [reflexivity | cbn; exact HwfG | apply Forall_nil | ].
    apply ND_ImpI; [exact HwfIH | exact Hstep].
Qed.

(* --- Inductive Proofs for swap_tree --- *)

Lemma swap_iter_norm_le_prv :
  muIPV_prv [TyPureTree; TyPureTree]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
           (FmSub TyN1 TyN1
              (TmNorm (TmIter FPureTree TyPureTree (TmVar 0) swap_step (TmVar 1)))
              (TmNorm (TmVar 0)))).
Proof.
  set (phi :=
    FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
          (FmSub TyN1 TyN1
             (TmNorm (TmIter FPureTree TyPureTree (TmVar 0) swap_step (TmVar 1)))
             (TmNorm (TmVar 0)))).
  assert (Hall : muIPV_prv [TyPureTree] (FmForall TyPureTree phi)).
  { apply tree_ind_apply_forall;
      [ solve_closed
      | subst phi; solve_wf
      | subst phi; repeat constructor
      | subst phi; solve_wf
      | | ].
    - (* Base: s = TmLeaf, G = [TyPureTree] *)
      subst phi; cbn -[TmIter TmNorm TmLeaf].
      apply ND_ImpI; [solve_wf | ].
      set (G := [TyPureTree]).
      set (D := [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]).
      assert (Heq : muIPV_nd G D (FmEq TyPureTree (TmIter FPureTree TyPureTree TmLeaf swap_step (TmVar 0)) TmLeaf)).
      { eapply ND_ImpE.
        - inst_prv swap_iter_leaf_prv (scons (TmVar 0) TmVar).
        - apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity]. }
      eapply ND_ImpE; [eapply ND_ImpE | ].
      + inst_prv sub_n1_congr_prv
          (scons (TmNorm TmLeaf) (scons (TmNorm TmLeaf)
          (scons (TmNorm (TmIter FPureTree TyPureTree TmLeaf swap_step (TmVar 0))) (scons (TmNorm TmLeaf) TmVar)))).
      + apply ND_AndI.
        * apply ipv_sym; [solve_ht | solve_ht | ].
          eapply ND_ImpE; [| exact Heq].
          inst_prv (congr_norm_prv TyPureTree eq_refl)
            (scons (TmIter FPureTree TyPureTree TmLeaf swap_step (TmVar 0)) (scons TmLeaf TmVar)).
        * apply ipv_refl; [reflexivity | solve_wf | solve_ht].
      + apply sub_refl_nd; [reflexivity | solve_wf | solve_ht].
    - (* Step: l = TmVar 1, r = TmVar 0, B = TmVar 2, G = [TyPureTree; TyPureTree; TyPureTree] *)
      subst phi; cbn -[TmIter TmNorm TmLeaf TmNode].
      apply ND_ImpI; [solve_wf | ].
      set (G := [TyPureTree; TyPureTree; TyPureTree]).
      set (r := TmVar 0).
      set (l := TmVar 1).
      set (B := TmVar 2).
      set (IH_and := FmAnd
        (FmImp (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B))
               (FmSub TyN1 TyN1 (TmNorm (TmIter FPureTree TyPureTree l swap_step B)) (TmNorm l)))
        (FmImp (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B))
               (FmSub TyN1 TyN1 (TmNorm (TmIter FPureTree TyPureTree r swap_step B)) (TmNorm r)))).
      set (Hle_def := FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B)).
      set (D := [Hle_def; IH_and]).
      assert (Hle : muIPV_nd G D Hle_def) by (apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity]).
      assert (Hih : muIPV_nd G D IH_and) by (apply ND_Hyp; [reflexivity | solve_wf | right; left; reflexivity]).
      assert (Hbnds : muIPV_nd G D
        (FmAnd (FmSub TyN1 TyN1 (TmNorm l) (TmNorm (TmNode l r)))
               (FmSub TyN1 TyN1 (TmNorm r) (TmNorm (TmNode l r))))).
      { inst_prv norm_node_bounds_prv (scons l (scons r TmVar)). }
      assert (HlB : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B))).
      { eapply n1_sub_trans_nd; [solve_wf | solve_ht | solve_ht | solve_ht | eapply ND_AndE1; exact Hbnds | exact Hle]. }
      assert (HrB : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B))).
      { eapply n1_sub_trans_nd; [solve_wf | solve_ht | solve_ht | solve_ht | eapply ND_AndE2; exact Hbnds | exact Hle]. }
      set (sl := TmIter FPureTree TyPureTree l swap_step B).
      set (sr := TmIter FPureTree TyPureTree r swap_step B).
      assert (Hsl : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm sl) (TmNorm l))).
      { eapply ND_ImpE; [eapply ND_AndE1; exact Hih | exact HlB]. }
      assert (Hsr : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm sr) (TmNorm r))).
      { eapply ND_ImpE; [eapply ND_AndE2; exact Hih | exact HrB]. }
      assert (Hnode_le : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmNode sr sl)) (TmNorm (TmNode l r)))).
      { eapply ND_ImpE.
        - inst_prv norm_node_mono_prv (scons sr (scons sl (scons l (scons r TmVar)))).
        - apply ND_AndI; [exact Hsr | exact Hsl]. }
      set (v := TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair l r)).
      set (cand := iter_step_cand FPureTree TyPureTree v swap_step B).
      assert (Hcand_eq : muIPV_nd G D (FmEq TyPureTree cand (TmNode sr sl))).
      { apply ipv_from_nil; [solve_wf | ].
        inst_prv swap_cand_node_prv (scons l (scons r (scons B TmVar))). }
      assert (Hcand_le : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmNode l r)))).
      { eapply ND_ImpE; [eapply ND_ImpE | exact Hnode_le].
        - inst_prv sub_n1_congr_prv
            (scons (TmNorm (TmNode sr sl)) (scons (TmNorm (TmNode l r))
            (scons (TmNorm cand) (scons (TmNorm (TmNode l r)) TmVar)))).
        - apply ND_AndI.
          + apply ipv_sym; [solve_ht | solve_ht | ].
            eapply ND_ImpE; [| exact Hcand_eq].
            inst_prv (congr_norm_prv TyPureTree eq_refl) (scons cand (scons (TmNode sr sl) TmVar)).
          + apply ipv_refl; [reflexivity | solve_wf | solve_ht]. }
      assert (HI1_guard : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm B))).
      { eapply n1_sub_trans_nd; [solve_wf | solve_ht | solve_ht | solve_ht | exact Hcand_le | exact Hle]. }
      assert (HI1_eq : muIPV_nd G D (FmEq TyPureTree (TmIter FPureTree TyPureTree (TmNode l r) swap_step B) cand)).
      { eapply ND_ImpE; [| exact HI1_guard].
        apply ipv_ax; [solve_wf | ].
        eapply (Ax_I1 Intuitionistic G FPureTree TyPureTree TyPureTree v swap_step B);
          try reflexivity; solve_ht. }
      eapply ND_ImpE; [eapply ND_ImpE | exact Hcand_le].
      - inst_prv sub_n1_congr_prv
          (scons (TmNorm cand) (scons (TmNorm (TmNode l r))
          (scons (TmNorm (TmIter FPureTree TyPureTree (TmNode l r) swap_step B))
          (scons (TmNorm (TmNode l r)) TmVar)))).
      - apply ND_AndI.
        + apply ipv_sym; [solve_ht | solve_ht | ].
          eapply ND_ImpE; [| exact HI1_eq].
          inst_prv (congr_norm_prv TyPureTree eq_refl)
            (scons (TmIter FPureTree TyPureTree (TmNode l r) swap_step B) (scons cand TmVar)).
        + apply ipv_refl; [reflexivity | solve_wf | solve_ht]. }
  apply ipv_to_prv.
  change phi with (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi)).
  eapply ND_ForallE; [| solve_ht].
  change [TyPureTree; TyPureTree] with (TyPureTree :: [TyPureTree]).
  change [] with (map fm_shift ([] : list fm)).
  change (FmForall TyPureTree (fm_ren (up_ren S) phi)) with (fm_shift (FmForall TyPureTree phi)).
  apply ND_Weak; [reflexivity | ].
  apply prv_to_ipv; [apply Forall_nil | exact Hall].
Qed.

Lemma swap_iter_node_unfold_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmNode (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))
           (FmEq TyPureTree
              (TmIter FPureTree TyPureTree (TmNode (TmVar 0) (TmVar 1)) swap_step (TmVar 2))
              (TmNode (TmIter FPureTree TyPureTree (TmVar 1) swap_step (TmVar 2))
                      (TmIter FPureTree TyPureTree (TmVar 0) swap_step (TmVar 2))))).
Proof.
  apply ipv_to_prv; apply ND_ImpI; [solve_wf | ].
  set (G := [TyPureTree; TyPureTree; TyPureTree]).
  set (l := TmVar 0).
  set (r := TmVar 1).
  set (B := TmVar 2).
  set (D := [FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B)]).
  assert (Hle : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B)))
    by (apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity]).
  assert (Hbnds : muIPV_nd G D
    (FmAnd (FmSub TyN1 TyN1 (TmNorm l) (TmNorm (TmNode l r)))
           (FmSub TyN1 TyN1 (TmNorm r) (TmNorm (TmNode l r))))).
  { inst_prv norm_node_bounds_prv (scons l (scons r TmVar)). }
  assert (HlB : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B))).
  { eapply n1_sub_trans_nd; [solve_wf | solve_ht | solve_ht | solve_ht | eapply ND_AndE1; exact Hbnds | exact Hle]. }
  assert (HrB : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B))).
  { eapply n1_sub_trans_nd; [solve_wf | solve_ht | solve_ht | solve_ht | eapply ND_AndE2; exact Hbnds | exact Hle]. }
  set (sl := TmIter FPureTree TyPureTree l swap_step B).
  set (sr := TmIter FPureTree TyPureTree r swap_step B).
  assert (Hsl : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm sl) (TmNorm l))).
  { eapply ND_ImpE; [| exact HlB].
    inst_prv swap_iter_norm_le_prv (scons l (scons B TmVar)). }
  assert (Hsr : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm sr) (TmNorm r))).
  { eapply ND_ImpE; [| exact HrB].
    inst_prv swap_iter_norm_le_prv (scons r (scons B TmVar)). }
  set (v := TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair l r)).
  set (cand := iter_step_cand FPureTree TyPureTree v swap_step B).
  assert (Hcand_eq : muIPV_nd G D (FmEq TyPureTree cand (TmNode sr sl))).
  { apply ipv_from_nil; [solve_wf | ].
    exact (prv_to_ipv _ [] _ (Forall_nil _) swap_cand_node_prv). }
  assert (Hnode_le : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmNode sr sl)) (TmNorm (TmNode l r)))).
  { eapply ND_ImpE.
    - inst_prv norm_node_mono_prv (scons sr (scons sl (scons l (scons r TmVar)))).
    - apply ND_AndI; [exact Hsr | exact Hsl]. }
  assert (Hcand_le : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm B))).
  { eapply n1_sub_trans_nd; [solve_wf | solve_ht | solve_ht | solve_ht | | exact Hle].
    eapply ND_ImpE; [eapply ND_ImpE | exact Hnode_le].
    - inst_prv sub_n1_congr_prv
        (scons (TmNorm (TmNode sr sl)) (scons (TmNorm (TmNode l r))
        (scons (TmNorm cand) (scons (TmNorm (TmNode l r)) TmVar)))).
    - apply ND_AndI.
      + apply ipv_sym; [solve_ht | solve_ht | ].
        eapply ND_ImpE; [| exact Hcand_eq].
        inst_prv (congr_norm_prv TyPureTree eq_refl) (scons cand (scons (TmNode sr sl) TmVar)).
      + apply ipv_refl; [reflexivity | solve_wf | solve_ht]. }
  eapply ipv_eq_trans; [| exact Hcand_eq].
  eapply ND_ImpE; [| exact Hcand_le].
  apply ipv_ax; [solve_wf | ].
  eapply (Ax_I1 Intuitionistic G FPureTree TyPureTree TyPureTree v swap_step B);
    try reflexivity; solve_ht.
Qed.

Lemma swap_iter_bound_indep_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree]
    (FmImp
       (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
              (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
       (FmEq TyPureTree
          (TmIter FPureTree TyPureTree (TmVar 0) swap_step (TmVar 1))
          (TmIter FPureTree TyPureTree (TmVar 0) swap_step (TmVar 2)))).
Proof.
  set (phi :=
    FmImp
       (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
              (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
       (FmEq TyPureTree
          (TmIter FPureTree TyPureTree (TmVar 0) swap_step (TmVar 1))
          (TmIter FPureTree TyPureTree (TmVar 0) swap_step (TmVar 2)))).
  assert (Hall : muIPV_prv [TyPureTree; TyPureTree] (FmForall TyPureTree phi)).
  { apply tree_ind_apply_forall;
      [ solve_closed
      | subst phi; solve_wf
      | subst phi; repeat constructor
      | subst phi; solve_wf
      | | ].
    - (* Base: s = TmLeaf, G = [TyPureTree; TyPureTree] *)
      subst phi; cbn -[TmIter TmNorm TmLeaf].
      apply ND_ImpI; [solve_wf | ].
      set (G := [TyPureTree; TyPureTree]).
      set (B1 := TmVar 0).
      set (B2 := TmVar 1).
      set (D := [FmAnd (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B1))
                       (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B2))]).
      assert (Hhyp : muIPV_nd G D
        (FmAnd (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B1))
               (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B2))))
        by (apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity]).
      assert (H1 : muIPV_nd G D (FmEq TyPureTree (TmIter FPureTree TyPureTree TmLeaf swap_step B1) TmLeaf)).
      { eapply ND_ImpE; [| eapply ND_AndE1; exact Hhyp].
        inst_prv swap_iter_leaf_prv (scons B1 TmVar). }
      assert (H2 : muIPV_nd G D (FmEq TyPureTree (TmIter FPureTree TyPureTree TmLeaf swap_step B2) TmLeaf)).
      { eapply ND_ImpE; [| eapply ND_AndE2; exact Hhyp].
        inst_prv swap_iter_leaf_prv (scons B2 TmVar). }
      eapply ipv_eq_trans; [exact H1 | apply ipv_sym; [solve_ht | solve_ht | exact H2]].
    - (* Step: 0=r, 1=l, 2=B1, 3=B2, G = [TyPureTree; TyPureTree; TyPureTree; TyPureTree] *)
      subst phi; cbn -[TmIter TmNorm TmLeaf TmNode].
      apply ND_ImpI; [solve_wf | ].
      set (G := [TyPureTree; TyPureTree; TyPureTree; TyPureTree]).
      set (r := TmVar 0).
      set (l := TmVar 1).
      set (B1 := TmVar 2).
      set (B2 := TmVar 3).
      set (Hle_def := FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B1))
                            (FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B2))).
      set (IH_l_fm := FmImp
        (FmAnd (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B2)))
        (FmEq TyPureTree (TmIter FPureTree TyPureTree l swap_step B1) (TmIter FPureTree TyPureTree l swap_step B2))).
      set (IH_r_fm := FmImp
        (FmAnd (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B1)) (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B2)))
        (FmEq TyPureTree (TmIter FPureTree TyPureTree r swap_step B1) (TmIter FPureTree TyPureTree r swap_step B2))).
      set (D := [Hle_def; FmAnd IH_l_fm IH_r_fm]).
      assert (Hle : muIPV_nd G D Hle_def) by (apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity]).
      assert (Hih : muIPV_nd G D (FmAnd IH_l_fm IH_r_fm)) by (apply ND_Hyp; [reflexivity | solve_wf | right; left; reflexivity]).
      assert (Hbnds : muIPV_nd G D
        (FmAnd (FmSub TyN1 TyN1 (TmNorm l) (TmNorm (TmNode l r)))
               (FmSub TyN1 TyN1 (TmNorm r) (TmNorm (TmNode l r))))).
      { inst_prv norm_node_bounds_prv (scons l (scons r TmVar)). }
      assert (HlB1 : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B1))).
      { eapply n1_sub_trans_nd; [solve_wf | solve_ht | solve_ht | solve_ht | eapply ND_AndE1; exact Hbnds | eapply ND_AndE1; exact Hle]. }
      assert (HlB2 : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B2))).
      { eapply n1_sub_trans_nd; [solve_wf | solve_ht | solve_ht | solve_ht | eapply ND_AndE1; exact Hbnds | eapply ND_AndE2; exact Hle]. }
      assert (HrB1 : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B1))).
      { eapply n1_sub_trans_nd; [solve_wf | solve_ht | solve_ht | solve_ht | eapply ND_AndE2; exact Hbnds | eapply ND_AndE1; exact Hle]. }
      assert (HrB2 : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B2))).
      { eapply n1_sub_trans_nd; [solve_wf | solve_ht | solve_ht | solve_ht | eapply ND_AndE2; exact Hbnds | eapply ND_AndE2; exact Hle]. }
      assert (Heq_l : muIPV_nd G D (FmEq TyPureTree (TmIter FPureTree TyPureTree l swap_step B1) (TmIter FPureTree TyPureTree l swap_step B2))).
      { eapply ND_ImpE; [eapply ND_AndE1; exact Hih | apply ND_AndI; [exact HlB1 | exact HlB2]]. }
      assert (Heq_r : muIPV_nd G D (FmEq TyPureTree (TmIter FPureTree TyPureTree r swap_step B1) (TmIter FPureTree TyPureTree r swap_step B2))).
      { eapply ND_ImpE; [eapply ND_AndE2; exact Hih | apply ND_AndI; [exact HrB1 | exact HrB2]]. }
      assert (Hunf1 : muIPV_nd G D
        (FmEq TyPureTree (TmIter FPureTree TyPureTree (TmNode l r) swap_step B1)
          (TmNode (TmIter FPureTree TyPureTree r swap_step B1) (TmIter FPureTree TyPureTree l swap_step B1)))).
      { eapply ND_ImpE; [| eapply ND_AndE1; exact Hle].
        inst_prv swap_iter_node_unfold_prv (scons l (scons r (scons B1 TmVar))). }
      assert (Hunf2 : muIPV_nd G D
        (FmEq TyPureTree (TmIter FPureTree TyPureTree (TmNode l r) swap_step B2)
          (TmNode (TmIter FPureTree TyPureTree r swap_step B2) (TmIter FPureTree TyPureTree l swap_step B2)))).
      { eapply ND_ImpE; [| eapply ND_AndE2; exact Hle].
        inst_prv swap_iter_node_unfold_prv (scons l (scons r (scons B2 TmVar))). }
      eapply ipv_eq_trans; [exact Hunf1 | ].
      eapply ipv_eq_trans; [| apply ipv_sym; [solve_ht | solve_ht | exact Hunf2]].
      eapply ND_ImpE.
      - inst_prv congr_node_prv
          (scons (TmIter FPureTree TyPureTree r swap_step B1)
          (scons (TmIter FPureTree TyPureTree l swap_step B1)
          (scons (TmIter FPureTree TyPureTree r swap_step B2)
          (scons (TmIter FPureTree TyPureTree l swap_step B2) TmVar)))).
      - apply ND_AndI; [exact Heq_r | exact Heq_l]. }
  apply ipv_to_prv.
  change phi with (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi)).
  eapply ND_ForallE; [| solve_ht].
  change [TyPureTree; TyPureTree; TyPureTree] with (TyPureTree :: [TyPureTree; TyPureTree]).
  change [] with (map fm_shift ([] : list fm)).
  change (FmForall TyPureTree (fm_ren (up_ren S) phi)) with (fm_shift (FmForall TyPureTree phi)).
  apply ND_Weak; [reflexivity | ].
  apply prv_to_ipv; [apply Forall_nil | exact Hall].
Qed.

Theorem swap_tree_leaf :
  muIPV_prv [] (FmEq TyPureTree (swap_tree TmLeaf) TmLeaf).
Proof.
  apply ipv_to_prv.
  unfold swap_tree.
  eapply ND_ImpE.
  - inst_prv swap_iter_leaf_prv (scons TmLeaf TmVar).
  - apply sub_refl_nd; [reflexivity | apply Forall_nil | solve_ht].
Qed.

Theorem swap_tree_node :
  muIPV_prv [TyPureTree; TyPureTree]
    (FmEq TyPureTree
       (swap_tree (TmNode (TmVar 0) (TmVar 1)))
       (TmNode (swap_tree (TmVar 1)) (swap_tree (TmVar 0)))).
Proof.
  apply ipv_to_prv.
  unfold swap_tree.
  set (G := [TyPureTree; TyPureTree]).
  set (l := TmVar 0).
  set (r := TmVar 1).
  assert (Hunf : muIPV_nd G []
    (FmEq TyPureTree
       (TmIter FPureTree TyPureTree (TmNode l r) swap_step (TmNode l r))
       (TmNode (TmIter FPureTree TyPureTree r swap_step (TmNode l r))
               (TmIter FPureTree TyPureTree l swap_step (TmNode l r))))).
  { eapply ND_ImpE.
    - inst_prv swap_iter_node_unfold_prv (scons l (scons r (scons (TmNode l r) TmVar))).
    - apply sub_refl_nd; [reflexivity | apply Forall_nil | solve_ht]. }
  assert (Hbnds : muIPV_nd G []
    (FmAnd (FmSub TyN1 TyN1 (TmNorm l) (TmNorm (TmNode l r)))
           (FmSub TyN1 TyN1 (TmNorm r) (TmNorm (TmNode l r))))).
  { exact (prv_to_ipv _ [] _ (Forall_nil _) norm_node_bounds_prv). }
  assert (Heq_r : muIPV_nd G []
    (FmEq TyPureTree
       (TmIter FPureTree TyPureTree r swap_step (TmNode l r))
       (TmIter FPureTree TyPureTree r swap_step r))).
  { eapply ND_ImpE.
    - inst_prv swap_iter_bound_indep_prv (scons r (scons (TmNode l r) (scons r TmVar))).
    - apply ND_AndI.
      + eapply ND_AndE2; exact Hbnds.
      + apply sub_refl_nd; [reflexivity | apply Forall_nil | solve_ht]. }
  assert (Heq_l : muIPV_nd G []
    (FmEq TyPureTree
       (TmIter FPureTree TyPureTree l swap_step (TmNode l r))
       (TmIter FPureTree TyPureTree l swap_step l))).
  { eapply ND_ImpE.
    - inst_prv swap_iter_bound_indep_prv (scons l (scons (TmNode l r) (scons l TmVar))).
    - apply ND_AndI.
      + eapply ND_AndE1; exact Hbnds.
      + apply sub_refl_nd; [reflexivity | apply Forall_nil | solve_ht]. }
  eapply ipv_eq_trans; [exact Hunf | ].
  eapply ND_ImpE.
  - inst_prv congr_node_prv
      (scons (TmIter FPureTree TyPureTree r swap_step (TmNode l r))
      (scons (TmIter FPureTree TyPureTree l swap_step (TmNode l r))
      (scons (TmIter FPureTree TyPureTree r swap_step r)
      (scons (TmIter FPureTree TyPureTree l swap_step l) TmVar)))).
  - apply ND_AndI; [exact Heq_r | exact Heq_l].
Qed.

(* --- Two Case Analysis, Norm & bnor Commutativity --- *)

Lemma two_norm_eq_prv :
  muIPV_prv [TyTwo] (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm TmTT)).
Proof.
  apply ipv_to_prv.
  assert (Hexh : muIPV_nd [TyTwo] []
    (FmOr
       (FmBExistsSub TyOne TyTwo (TmVar 0) (FmEq TyTwo (TmVar 1) (TmInl TyOne TyOne (TmVar 0))))
       (FmBExistsSub TyOne TyTwo (TmVar 0) (FmEq TyTwo (TmVar 1) (TmInr TyOne TyOne (TmVar 0)))))).
  { apply ipv_ax; [apply Forall_nil | ].
    change (TmVar 1) with (tm_shift (TmVar 0)).
    eapply Ax_D3_Exhaust; solve_ht. }
  eapply ND_OrE; [exact Hexh | | ].
  - (* Left: Inl *)
    eapply ND_ExistsE.
    + apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
    + cbn -[TmNorm TmFF TmTT TmInl TmInr TmUnit].
      assert (Hx0 : muIPV_nd [TyOne; TyTwo]
        [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
               (FmEq TyTwo (TmVar 1) (TmInl TyOne TyOne (TmVar 0)))]
        (FmEq TyOne (TmVar 0) TmUnit)).
      { apply ipv_ax; [solve_wf | eapply Ax_D1_One; solve_ht]. }
      assert (Hx_ff : muIPV_nd [TyOne; TyTwo]
        [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
               (FmEq TyTwo (TmVar 1) (TmInl TyOne TyOne (TmVar 0)))]
        (FmEq TyTwo (TmVar 1) TmFF)).
      { eapply ipv_eq_trans.
        - eapply ND_AndE2. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
        - eapply ND_ImpE; [| exact Hx0].
          inst_prv congr_inl_Two_prv (scons (TmVar 0) (scons TmUnit TmVar)). }
      eapply ipv_eq_trans.
      * eapply ND_ImpE; [| exact Hx_ff].
        inst_prv (congr_norm_prv TyTwo eq_refl) (scons (TmVar 1) (scons TmFF TmVar)).
      * eapply ipv_eq_trans.
        -- apply ipv_ax; [solve_wf | eapply Ax_N2_Inl; [reflexivity | solve_ht]].
        -- apply ipv_sym; [solve_ht | solve_ht | ].
           apply ipv_ax; [solve_wf | eapply Ax_N2_Inr; [reflexivity | solve_ht]].
  - (* Right: Inr *)
    eapply ND_ExistsE.
    + apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
    + cbn -[TmNorm TmFF TmTT TmInl TmInr TmUnit].
      assert (Hx0 : muIPV_nd [TyOne; TyTwo]
        [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
               (FmEq TyTwo (TmVar 1) (TmInr TyOne TyOne (TmVar 0)))]
        (FmEq TyOne (TmVar 0) TmUnit)).
      { apply ipv_ax; [solve_wf | eapply Ax_D1_One; solve_ht]. }
      assert (Hx_tt : muIPV_nd [TyOne; TyTwo]
        [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
               (FmEq TyTwo (TmVar 1) (TmInr TyOne TyOne (TmVar 0)))]
        (FmEq TyTwo (TmVar 1) TmTT)).
      { eapply ipv_eq_trans.
        - eapply ND_AndE2. apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
        - eapply ND_ImpE; [| exact Hx0].
          inst_prv congr_inr_Two_prv (scons (TmVar 0) (scons TmUnit TmVar)). }
      eapply ND_ImpE; [| exact Hx_tt].
      inst_prv (congr_norm_prv TyTwo eq_refl) (scons (TmVar 1) (scons TmTT TmVar)).
Qed.

Lemma bnor_ff_ff_prv : muIPV_prv [] (FmEq TyTwo (bnor TmFF TmFF) TmTT).
Proof.
  apply ipv_to_prv; unfold bnor, bor, bnot.
  eapply ipv_eq_trans with (t2 := TmCase TmFF TmTT TmFF).
  - eapply ND_ImpE.
    + inst_prv congr_bnot_prv (scons (TmCase TmFF (tm_shift TmFF) TmTT) (scons TmFF TmVar)).
    + apply ipv_ax; [apply Forall_nil | ].
      eapply (Ax_D3_BetaL Intuitionistic [] TyOne TyOne TyTwo TmUnit (tm_shift TmFF) TmTT);
        try reflexivity; solve_ht.
  - apply ipv_ax; [apply Forall_nil | ].
    eapply (Ax_D3_BetaL Intuitionistic [] TyOne TyOne TyTwo TmUnit TmTT TmFF);
      try reflexivity; solve_ht.
Qed.

Lemma bnor_ff_tt_prv : muIPV_prv [] (FmEq TyTwo (bnor TmFF TmTT) TmFF).
Proof.
  apply ipv_to_prv; unfold bnor, bor, bnot.
  eapply ipv_eq_trans with (t2 := TmCase TmTT TmTT TmFF).
  - eapply ND_ImpE.
    + inst_prv congr_bnot_prv (scons (TmCase TmFF (tm_shift TmTT) TmTT) (scons TmTT TmVar)).
    + apply ipv_ax; [apply Forall_nil | ].
      eapply (Ax_D3_BetaL Intuitionistic [] TyOne TyOne TyTwo TmUnit (tm_shift TmTT) TmTT);
        try reflexivity; solve_ht.
  - apply ipv_ax; [apply Forall_nil | ].
    eapply (Ax_D3_BetaR Intuitionistic [] TyOne TyOne TyTwo TmUnit TmTT TmFF);
      try reflexivity; solve_ht.
Qed.

Lemma bnor_tt_ff_prv : muIPV_prv [] (FmEq TyTwo (bnor TmTT TmFF) TmFF).
Proof.
  apply ipv_to_prv; unfold bnor, bor, bnot.
  eapply ipv_eq_trans with (t2 := TmCase TmTT TmTT TmFF).
  - eapply ND_ImpE.
    + inst_prv congr_bnot_prv (scons (TmCase TmTT (tm_shift TmFF) TmTT) (scons TmTT TmVar)).
    + apply ipv_ax; [apply Forall_nil | ].
      eapply (Ax_D3_BetaR Intuitionistic [] TyOne TyOne TyTwo TmUnit (tm_shift TmFF) TmTT);
        try reflexivity; solve_ht.
  - apply ipv_ax; [apply Forall_nil | ].
    eapply (Ax_D3_BetaR Intuitionistic [] TyOne TyOne TyTwo TmUnit TmTT TmFF);
      try reflexivity; solve_ht.
Qed.

Lemma bnor_tt_tt_prv : muIPV_prv [] (FmEq TyTwo (bnor TmTT TmTT) TmFF).
Proof.
  apply ipv_to_prv; unfold bnor, bor, bnot.
  eapply ipv_eq_trans with (t2 := TmCase TmTT TmTT TmFF).
  - eapply ND_ImpE.
    + inst_prv congr_bnot_prv (scons (TmCase TmTT (tm_shift TmTT) TmTT) (scons TmTT TmVar)).
    + apply ipv_ax; [apply Forall_nil | ].
      eapply (Ax_D3_BetaR Intuitionistic [] TyOne TyOne TyTwo TmUnit (tm_shift TmTT) TmTT);
        try reflexivity; solve_ht.
  - apply ipv_ax; [apply Forall_nil | ].
    eapply (Ax_D3_BetaR Intuitionistic [] TyOne TyOne TyTwo TmUnit TmTT TmFF);
      try reflexivity; solve_ht.
Qed.

Lemma bnor_comm_prv :
  muIPV_prv [TyTwo; TyTwo]
    (FmEq TyTwo (bnor (TmVar 0) (TmVar 1)) (bnor (TmVar 1) (TmVar 0))).
Proof.
  apply ipv_to_prv.
  assert (Hexh0 : muIPV_nd [TyTwo; TyTwo] []
    (FmOr
       (FmBExistsSub TyOne TyTwo (TmVar 0) (FmEq TyTwo (TmVar 1) (TmInl TyOne TyOne (TmVar 0))))
       (FmBExistsSub TyOne TyTwo (TmVar 0) (FmEq TyTwo (TmVar 1) (TmInr TyOne TyOne (TmVar 0)))))).
  { apply ipv_ax; [apply Forall_nil | ].
    change (TmVar 1) with (tm_shift (TmVar 0)).
    eapply Ax_D3_Exhaust; solve_ht. }
  eapply ND_OrE; [exact Hexh0 | | ].
  - (* x = Inl _ *)
    eapply ND_ExistsE; [apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity] | ].
    cbn -[bnor TmFF TmTT TmInl TmInr TmUnit].
    assert (Hx_ff : muIPV_nd [TyOne; TyTwo; TyTwo]
      [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
             (FmEq TyTwo (TmVar 1) (TmInl TyOne TyOne (TmVar 0)))]
      (FmEq TyTwo (TmVar 1) TmFF)).
    { eapply ipv_eq_trans.
      - eapply ND_AndE2; apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
      - eapply ND_ImpE; [inst_prv congr_inl_Two_prv (scons (TmVar 0) (scons TmUnit TmVar)) | ].
        apply ipv_ax; [solve_wf | eapply Ax_D1_One; solve_ht]. }
    eapply ND_EqE with (sigma := TyTwo) (s := TmFF) (t := TmVar 1)
      (phi := FmEq TyTwo (bnor (TmVar 0) (TmVar 3)) (bnor (TmVar 3) (TmVar 0)));
      [solve_wf | apply ipv_sym; [solve_ht | solve_ht | exact Hx_ff] | cbn -[bnor TmFF TmTT]].
    assert (Hexh1 : muIPV_nd [TyOne; TyTwo; TyTwo]
      [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
             (FmEq TyTwo (TmVar 1) (TmInl TyOne TyOne (TmVar 0)))]
      (FmOr
         (FmBExistsSub TyOne TyTwo (TmVar 2) (FmEq TyTwo (TmVar 3) (TmInl TyOne TyOne (TmVar 0))))
         (FmBExistsSub TyOne TyTwo (TmVar 2) (FmEq TyTwo (TmVar 3) (TmInr TyOne TyOne (TmVar 0)))))).
    { apply ipv_ax; [solve_wf | change (TmVar 3) with (tm_shift (TmVar 2)); eapply Ax_D3_Exhaust; solve_ht]. }
    eapply ND_OrE; [exact Hexh1 | | ].
    + (* y = Inl _ -> (FF, FF) *)
      eapply ND_ExistsE; [apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity] | ].
      cbn -[bnor TmFF TmTT TmInl TmInr TmUnit].
      assert (Hy_ff : muIPV_nd [TyOne; TyOne; TyTwo; TyTwo]
        (FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 3))
               (FmEq TyTwo (TmVar 3) (TmInl TyOne TyOne (TmVar 0)))
         :: map fm_shift [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
                                (FmEq TyTwo (TmVar 1) (TmInl TyOne TyOne (TmVar 0)))])
        (FmEq TyTwo (TmVar 3) TmFF)).
      { eapply ipv_eq_trans.
        - eapply ND_AndE2; apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
        - eapply ND_ImpE; [inst_prv congr_inl_Two_prv (scons (TmVar 0) (scons TmUnit TmVar)) | ].
          apply ipv_ax; [solve_wf | eapply Ax_D1_One; solve_ht]. }
      eapply ND_EqE with (sigma := TyTwo) (s := TmFF) (t := TmVar 3)
        (phi := FmEq TyTwo (bnor TmFF (TmVar 0)) (bnor (TmVar 0) TmFF));
        [solve_wf | apply ipv_sym; [solve_ht | solve_ht | exact Hy_ff] | cbn -[bnor TmFF TmTT]].
      apply ipv_refl; [reflexivity | solve_wf | solve_ht].
    + (* y = Inr _ -> (FF, TT) *)
      eapply ND_ExistsE; [apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity] | ].
      cbn -[bnor TmFF TmTT TmInl TmInr TmUnit].
      assert (Hy_tt : muIPV_nd [TyOne; TyOne; TyTwo; TyTwo]
        (FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 3))
               (FmEq TyTwo (TmVar 3) (TmInr TyOne TyOne (TmVar 0)))
         :: map fm_shift [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
                                (FmEq TyTwo (TmVar 1) (TmInl TyOne TyOne (TmVar 0)))])
        (FmEq TyTwo (TmVar 3) TmTT)).
      { eapply ipv_eq_trans.
        - eapply ND_AndE2; apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
        - eapply ND_ImpE; [inst_prv congr_inr_Two_prv (scons (TmVar 0) (scons TmUnit TmVar)) | ].
          apply ipv_ax; [solve_wf | eapply Ax_D1_One; solve_ht]. }
      eapply ND_EqE with (sigma := TyTwo) (s := TmTT) (t := TmVar 3)
        (phi := FmEq TyTwo (bnor TmFF (TmVar 0)) (bnor (TmVar 0) TmFF));
        [solve_wf | apply ipv_sym; [solve_ht | solve_ht | exact Hy_tt] | cbn -[bnor TmFF TmTT]].
      eapply ipv_eq_trans.
      * apply ipv_from_nil; [solve_wf | exact (prv_to_ipv _ [] _ (Forall_nil _) bnor_ff_tt_prv)].
      * apply ipv_sym; [solve_ht | solve_ht | ].
        apply ipv_from_nil; [solve_wf | exact (prv_to_ipv _ [] _ (Forall_nil _) bnor_tt_ff_prv)].
  - (* x = Inr _ *)
    eapply ND_ExistsE; [apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity] | ].
    cbn -[bnor TmFF TmTT TmInl TmInr TmUnit].
    assert (Hx_tt : muIPV_nd [TyOne; TyTwo; TyTwo]
      [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
             (FmEq TyTwo (TmVar 1) (TmInr TyOne TyOne (TmVar 0)))]
      (FmEq TyTwo (TmVar 1) TmTT)).
    { eapply ipv_eq_trans.
      - eapply ND_AndE2; apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
      - eapply ND_ImpE; [inst_prv congr_inr_Two_prv (scons (TmVar 0) (scons TmUnit TmVar)) | ].
        apply ipv_ax; [solve_wf | eapply Ax_D1_One; solve_ht]. }
    eapply ND_EqE with (sigma := TyTwo) (s := TmTT) (t := TmVar 1)
      (phi := FmEq TyTwo (bnor (TmVar 0) (TmVar 3)) (bnor (TmVar 3) (TmVar 0)));
      [solve_wf | apply ipv_sym; [solve_ht | solve_ht | exact Hx_tt] | cbn -[bnor TmFF TmTT]].
    assert (Hexh1 : muIPV_nd [TyOne; TyTwo; TyTwo]
      [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
             (FmEq TyTwo (TmVar 1) (TmInr TyOne TyOne (TmVar 0)))]
      (FmOr
         (FmBExistsSub TyOne TyTwo (TmVar 2) (FmEq TyTwo (TmVar 3) (TmInl TyOne TyOne (TmVar 0))))
         (FmBExistsSub TyOne TyTwo (TmVar 2) (FmEq TyTwo (TmVar 3) (TmInr TyOne TyOne (TmVar 0)))))).
    { apply ipv_ax; [solve_wf | change (TmVar 3) with (tm_shift (TmVar 2)); eapply Ax_D3_Exhaust; solve_ht]. }
    eapply ND_OrE; [exact Hexh1 | | ].
    + (* y = Inl _ -> (TT, FF) *)
      eapply ND_ExistsE; [apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity] | ].
      cbn -[bnor TmFF TmTT TmInl TmInr TmUnit].
      assert (Hy_ff : muIPV_nd [TyOne; TyOne; TyTwo; TyTwo]
        (FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 3))
               (FmEq TyTwo (TmVar 3) (TmInl TyOne TyOne (TmVar 0)))
         :: map fm_shift [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
                                (FmEq TyTwo (TmVar 1) (TmInr TyOne TyOne (TmVar 0)))])
        (FmEq TyTwo (TmVar 3) TmFF)).
      { eapply ipv_eq_trans.
        - eapply ND_AndE2; apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
        - eapply ND_ImpE; [inst_prv congr_inl_Two_prv (scons (TmVar 0) (scons TmUnit TmVar)) | ].
          apply ipv_ax; [solve_wf | eapply Ax_D1_One; solve_ht]. }
      eapply ND_EqE with (sigma := TyTwo) (s := TmFF) (t := TmVar 3)
        (phi := FmEq TyTwo (bnor TmTT (TmVar 0)) (bnor (TmVar 0) TmTT));
        [solve_wf | apply ipv_sym; [solve_ht | solve_ht | exact Hy_ff] | cbn -[bnor TmFF TmTT]].
      eapply ipv_eq_trans.
      * apply ipv_from_nil; [solve_wf | exact (prv_to_ipv _ [] _ (Forall_nil _) bnor_tt_ff_prv)].
      * apply ipv_sym; [solve_ht | solve_ht | ].
        apply ipv_from_nil; [solve_wf | exact (prv_to_ipv _ [] _ (Forall_nil _) bnor_ff_tt_prv)].
    + (* y = Inr _ -> (TT, TT) *)
      eapply ND_ExistsE; [apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity] | ].
      cbn -[bnor TmFF TmTT TmInl TmInr TmUnit].
      assert (Hy_tt : muIPV_nd [TyOne; TyOne; TyTwo; TyTwo]
        (FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 3))
               (FmEq TyTwo (TmVar 3) (TmInr TyOne TyOne (TmVar 0)))
         :: map fm_shift [FmAnd (FmSub TyOne TyTwo (TmVar 0) (TmVar 1))
                                (FmEq TyTwo (TmVar 1) (TmInr TyOne TyOne (TmVar 0)))])
        (FmEq TyTwo (TmVar 3) TmTT)).
      { eapply ipv_eq_trans.
        - eapply ND_AndE2; apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
        - eapply ND_ImpE; [inst_prv congr_inr_Two_prv (scons (TmVar 0) (scons TmUnit TmVar)) | ].
          apply ipv_ax; [solve_wf | eapply Ax_D1_One; solve_ht]. }
      eapply ND_EqE with (sigma := TyTwo) (s := TmTT) (t := TmVar 3)
        (phi := FmEq TyTwo (bnor TmTT (TmVar 0)) (bnor (TmVar 0) TmTT));
        [solve_wf | apply ipv_sym; [solve_ht | solve_ht | exact Hy_tt] | cbn -[bnor TmFF TmTT]].
      apply ipv_refl; [reflexivity | solve_wf | solve_ht].
Qed.

(* --- eval_nor Theorems --- *)

Theorem eval_nor_leaf :
  muIPV_prv [TyTwo] (FmEq TyTwo (eval_nor (TmVar 0) TmLeaf) (TmVar 0)).
Proof.
  apply ipv_to_prv.
  unfold eval_nor.
  set (G := [TyTwo]).
  set (v := TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit).
  set (cand := iter_step_cand FPureTree TyTwo v (eval_nor_step (TmVar 0)) TmTT).
  assert (Hguard : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm TmTT))).
  { eapply ND_ImpE; [eapply ND_ImpE | ].
    - inst_prv sub_n1_congr_prv
        (scons (TmNorm TmTT) (scons (TmNorm TmTT) (scons (TmNorm cand) (scons (TmNorm TmTT) TmVar)))).
    - apply ND_AndI.
      + apply ipv_sym; [solve_ht | solve_ht | ].
        inst_prv two_norm_eq_prv (scons cand TmVar).
      + apply ipv_refl; [reflexivity | apply Forall_nil | solve_ht].
    - apply sub_refl_nd; [reflexivity | apply Forall_nil | solve_ht]. }
  assert (HI1 : muIPV_nd G [] (FmEq TyTwo (TmIter FPureTree TyTwo TmLeaf (eval_nor_step (TmVar 0)) TmTT) cand)).
  { eapply ND_ImpE; [| exact Hguard].
    apply ipv_ax; [apply Forall_nil | ].
    eapply (Ax_I1 Intuitionistic G FPureTree TyTwo TyTwo v (eval_nor_step (TmVar 0)) TmTT);
      try reflexivity; solve_ht. }
  eapply ipv_eq_trans; [exact HI1 | ].
  unfold cand; cbn -[TmMap TmInl TmInr TmPair TmCase TmIter TmIn TmFst TmSnd TmUnit TmLeaf TmNode].
  set (br := TmIter FPureTree TyTwo (TmVar 0) (tm_ren (up_ren S) (eval_nor_step (TmVar 0))) (tm_shift TmTT)).
  set (mp := TmMap FPureTree v [br]).
  assert (Hmp1 : muIPV_nd G []
    (FmEq (ty_subst0 TyTwo FPureTree) mp
       (TmInl TyOne (TyProd TyTwo TyTwo) (TmMap TyOne TmUnit [br])))).
  { apply ipv_ax; [apply Forall_nil | ].
    change (ty_subst0 TyTwo FPureTree) with (TySum (ty_inst [TyTwo] TyOne) (ty_inst [TyTwo] (TyProd (TyVar 0) (TyVar 0)))).
    eapply (Ax_D5_SumL Intuitionistic G TyOne (TyProd (TyVar 0) (TyVar 0)) [TyPureTree] [TyTwo] [br] TmUnit);
      try reflexivity; solve_ht. }
  assert (Hmp2 : muIPV_nd G []
    (FmEq (ty_subst0 TyTwo FPureTree) mp (TmInl TyOne (TyProd TyTwo TyTwo) TmUnit))).
  { eapply ipv_eq_trans; [exact Hmp1 | ].
    eapply ND_ImpE.
    - inst_prv congr_inl_FTwo_prv (scons (TmMap TyOne TmUnit [br]) (scons TmUnit TmVar)).
    - apply ipv_ax; [apply Forall_nil | ].
      eapply (Ax_D5_One Intuitionistic G [TyPureTree] [TyTwo] [br]);
        try reflexivity; solve_ht. }
  eapply ipv_eq_trans.
  - eapply ND_ImpE; [| exact Hmp2].
    inst_prv congr_eval_case_prv
      (scons (TmVar 0) (scons mp (scons (TmInl TyOne (TyProd TyTwo TyTwo) TmUnit) TmVar))).
  - apply ipv_ax; [apply Forall_nil | ].
    eapply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyTwo TyTwo) TyTwo TmUnit (TmVar 1) (bnor (TmFst (TmVar 0)) (TmSnd (TmVar 0))));
      try reflexivity; solve_ht.
Qed.

Theorem eval_nor_node :
  muIPV_prv [TyTwo; TyPureTree; TyPureTree]
    (FmEq TyTwo
       (eval_nor (TmVar 0) (TmNode (TmVar 1) (TmVar 2)))
       (bnor (eval_nor (TmVar 0) (TmVar 1)) (eval_nor (TmVar 0) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  unfold eval_nor.
  set (G := [TyTwo; TyPureTree; TyPureTree]).
  set (l := TmVar 1).
  set (r := TmVar 2).
  set (v := TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair l r)).
  set (cand := iter_step_cand FPureTree TyTwo v (eval_nor_step (TmVar 0)) TmTT).
  assert (Hguard : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm TmTT))).
  { eapply ND_ImpE; [eapply ND_ImpE | ].
    - inst_prv sub_n1_congr_prv
        (scons (TmNorm TmTT) (scons (TmNorm TmTT) (scons (TmNorm cand) (scons (TmNorm TmTT) TmVar)))).
    - apply ND_AndI.
      + apply ipv_sym; [solve_ht | solve_ht | ].
        inst_prv two_norm_eq_prv (scons cand TmVar).
      + apply ipv_refl; [reflexivity | apply Forall_nil | solve_ht].
    - apply sub_refl_nd; [reflexivity | apply Forall_nil | solve_ht]. }
  assert (HI1 : muIPV_nd G [] (FmEq TyTwo (TmIter FPureTree TyTwo (TmNode l r) (eval_nor_step (TmVar 0)) TmTT) cand)).
  { eapply ND_ImpE; [| exact Hguard].
    apply ipv_ax; [apply Forall_nil | ].
    eapply (Ax_I1 Intuitionistic G FPureTree TyTwo TyTwo v (eval_nor_step (TmVar 0)) TmTT);
      try reflexivity; solve_ht. }
  eapply ipv_eq_trans; [exact HI1 | ].
  unfold cand; cbn -[TmMap TmInl TmInr TmPair TmCase TmIter TmIn TmFst TmSnd TmUnit TmLeaf TmNode bnor].
  set (br := TmIter FPureTree TyTwo (TmVar 0) (tm_ren (up_ren S) (eval_nor_step (TmVar 0))) (tm_shift TmTT)).
  set (mp := TmMap FPureTree v [br]).
  set (el := TmIter FPureTree TyTwo l (eval_nor_step (TmVar 0)) TmTT).
  set (er := TmIter FPureTree TyTwo r (eval_nor_step (TmVar 0)) TmTT).
  assert (Hmp1 : muIPV_nd G []
    (FmEq (ty_subst0 TyTwo FPureTree) mp
       (TmInr TyOne (TyProd TyTwo TyTwo) (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair l r) [br])))).
  { apply ipv_ax; [apply Forall_nil | ].
    change (ty_subst0 TyTwo FPureTree) with (TySum (ty_inst [TyTwo] TyOne) (ty_inst [TyTwo] (TyProd (TyVar 0) (TyVar 0)))).
    eapply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (TyVar 0) (TyVar 0)) [TyPureTree] [TyTwo] [br] (TmPair l r));
      try reflexivity; solve_ht. }
  assert (Hprod1 : muIPV_nd G []
    (FmEq (TyProd TyTwo TyTwo)
       (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair l r) [br])
       (TmPair (TmMap (TyVar 0) l [br]) (TmMap (TyVar 0) r [br])))).
  { apply ipv_ax; [apply Forall_nil | ].
    change (TyProd TyTwo TyTwo) with (TyProd (ty_inst [TyTwo] (TyVar 0)) (ty_inst [TyTwo] (TyVar 0))).
    eapply (Ax_D5_Prod Intuitionistic G (TyVar 0) (TyVar 0) [TyPureTree] [TyTwo] [br] l r);
      try reflexivity; solve_ht. }
  assert (Hvar_l : muIPV_nd G [] (FmEq TyTwo (TmMap (TyVar 0) l [br]) el)).
  { apply ipv_ax; [apply Forall_nil | ].
    change el with (tm_subst0 l br).
    eapply (Ax_D5_Var Intuitionistic G [TyPureTree] [TyTwo] [br] 0 TyPureTree TyTwo br l);
      try reflexivity; solve_ht. }
  assert (Hvar_r : muIPV_nd G [] (FmEq TyTwo (TmMap (TyVar 0) r [br]) er)).
  { apply ipv_ax; [apply Forall_nil | ].
    change er with (tm_subst0 r br).
    eapply (Ax_D5_Var Intuitionistic G [TyPureTree] [TyTwo] [br] 0 TyPureTree TyTwo br r);
      try reflexivity; solve_ht. }
  assert (Hmp2 : muIPV_nd G []
    (FmEq (ty_subst0 TyTwo FPureTree) mp (TmInr TyOne (TyProd TyTwo TyTwo) (TmPair el er)))).
  { eapply ipv_eq_trans; [exact Hmp1 | ].
    eapply ND_ImpE.
    - inst_prv congr_inr_FTwo_prv
        (scons (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair l r) [br]) (scons (TmPair el er) TmVar)).
    - eapply ipv_eq_trans; [exact Hprod1 | ].
      eapply ND_ImpE.
      + inst_prv congr_pair_Two_prv
          (scons (TmMap (TyVar 0) l [br]) (scons (TmMap (TyVar 0) r [br])
          (scons el (scons er TmVar)))).
      + apply ND_AndI; [exact Hvar_l | exact Hvar_r]. }
  eapply ipv_eq_trans.
  - eapply ND_ImpE; [| exact Hmp2].
    inst_prv congr_eval_case_prv
      (scons (TmVar 0) (scons mp (scons (TmInr TyOne (TyProd TyTwo TyTwo) (TmPair el er)) TmVar))).
  - eapply ipv_eq_trans with (t2 := bnor (TmFst (TmPair el er)) (TmSnd (TmPair el er))).
    + apply ipv_ax; [apply Forall_nil | ].
      eapply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyTwo TyTwo) TyTwo (TmPair el er) (TmVar 1) (bnor (TmFst (TmVar 0)) (TmSnd (TmVar 0))));
        try reflexivity; solve_ht.
    + eapply ND_ImpE.
      * inst_prv congr_bnor_prv
          (scons (TmFst (TmPair el er)) (scons (TmSnd (TmPair el er))
          (scons el (scons er TmVar)))).
      * apply ND_AndI; apply ipv_ax;
          [ apply Forall_nil | eapply Ax_D2_Fst; solve_ht
          | apply Forall_nil | eapply Ax_D2_Snd; solve_ht ].
Qed.

Theorem eval_nor_swap_sound :
  muIPV_prv [TyTwo; TyPureTree]
    (FmEq TyTwo (eval_nor (TmVar 0) (swap_tree (TmVar 1))) (eval_nor (TmVar 0) (TmVar 1))).
Proof.
  set (phi :=
    FmEq TyTwo (eval_nor (TmVar 1) (swap_tree (TmVar 0))) (eval_nor (TmVar 1) (TmVar 0))).
  assert (Hall : muIPV_prv [TyTwo] (FmForall TyPureTree phi)).
  { apply tree_ind_apply_forall;
      [ solve_closed
      | subst phi; solve_wf
      | subst phi; repeat constructor
      | subst phi; solve_wf
      | | ].
    - (* Base: t = TmLeaf, G = [TyTwo], 0 = v *)
      subst phi; cbn -[eval_nor swap_tree].
      eapply ND_ImpE.
      + inst_prv congr_eval_nor_tree_prv (scons (TmVar 0) (scons (swap_tree TmLeaf) (scons TmLeaf TmVar))).
      + apply ipv_from_nil; [apply Forall_nil | ].
        exact (prv_to_ipv _ [] _ (Forall_nil _) swap_tree_leaf).
    - (* Step: 0=r, 1=l, 2=v *)
      subst phi; cbn -[eval_nor swap_tree bnor].
      set (G := [TyPureTree; TyPureTree; TyTwo]).
      set (r := TmVar 0).
      set (l := TmVar 1).
      set (v := TmVar 2).
      set (IH_l := FmEq TyTwo (eval_nor v (swap_tree l)) (eval_nor v l)).
      set (IH_r := FmEq TyTwo (eval_nor v (swap_tree r)) (eval_nor v r)).
      set (D := [FmAnd IH_l IH_r]).
      assert (Hih : muIPV_nd G D (FmAnd IH_l IH_r))
        by (apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity]).
      assert (H1 : muIPV_nd G D (FmEq TyTwo (eval_nor v (swap_tree (TmNode l r))) (eval_nor v (TmNode (swap_tree r) (swap_tree l))))).
      { eapply ND_ImpE.
        - inst_prv congr_eval_nor_tree_prv
            (scons v (scons (swap_tree (TmNode l r)) (scons (TmNode (swap_tree r) (swap_tree l)) TmVar))).
        - inst_prv swap_tree_node (scons l (scons r TmVar)). }
      assert (H2 : muIPV_nd G D (FmEq TyTwo (eval_nor v (TmNode (swap_tree r) (swap_tree l))) (bnor (eval_nor v (swap_tree r)) (eval_nor v (swap_tree l))))).
      { inst_prv eval_nor_node (scons v (scons (swap_tree r) (scons (swap_tree l) TmVar))). }
      assert (H3 : muIPV_nd G D (FmEq TyTwo (bnor (eval_nor v (swap_tree r)) (eval_nor v (swap_tree l))) (bnor (eval_nor v r) (eval_nor v l)))).
      { eapply ND_ImpE.
        - inst_prv congr_bnor_prv
            (scons (eval_nor v (swap_tree r)) (scons (eval_nor v (swap_tree l))
            (scons (eval_nor v r) (scons (eval_nor v l) TmVar)))).
        - apply ND_AndI; [eapply ND_AndE2 | eapply ND_AndE1]; exact Hih. }
      assert (H4 : muIPV_nd G D (FmEq TyTwo (bnor (eval_nor v r) (eval_nor v l)) (bnor (eval_nor v l) (eval_nor v r)))).
      { inst_prv bnor_comm_prv (scons (eval_nor v r) (scons (eval_nor v l) TmVar)). }
      assert (H5 : muIPV_nd G D (FmEq TyTwo (bnor (eval_nor v l) (eval_nor v r)) (eval_nor v (TmNode l r)))).
      { apply ipv_sym; [solve_ht | solve_ht | ].
        inst_prv eval_nor_node (scons v (scons l (scons r TmVar))). }
      eapply ipv_eq_trans; [exact H1 | ].
      eapply ipv_eq_trans; [exact H2 | ].
      eapply ipv_eq_trans; [exact H3 | ].
      eapply ipv_eq_trans; [exact H4 | exact H5]. }
  eapply hilbert_subst with (G1 := [TyPureTree; TyTwo]) (sub := scons (TmVar 1) (scons (TmVar 0) TmVar)).
  - exact ipv_wf.
  - apply ipv_to_prv.
    change phi with (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi)).
    eapply ND_ForallE; [| solve_ht].
    change [TyPureTree; TyTwo] with (TyPureTree :: [TyTwo]).
    change [] with (map fm_shift ([] : list fm)).
    change (FmForall TyPureTree (fm_ren (up_ren S) phi)) with (fm_shift (FmForall TyPureTree phi)).
    apply ND_Weak; [reflexivity | ].
    apply prv_to_ipv; [apply Forall_nil | exact Hall].
  - reflexivity.
  - intros [|[|?]] ? Hnth; cbn in Hnth; inversion Hnth; subst; solve_ht.
Qed.
