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

Search tm_subst0 tm_shift.
Search fm_subst0 fm_shift.
Search (muIPV_prv _ _ -> muIPV_prv _ _).
Search (nd_prv _ _ _ _ (FmEq _ _ _) -> nd_prv _ _ _ _ (FmEq _ _ _)).
Search (muIPV_prv _ (fm_subst _ _)).
Search (muIPV_prv _ (fm_ren _ _)).
Search (nd_prv _ _ _ _ (fm_subst _ _)).

Definition prune_right (t : tm) : tm :=
  TmIter FPureTree TyPureTree t
    (TmCase (TmVar 0) TmLeaf (TmNode (TmFst (TmVar 0)) TmLeaf))
    t.

Definition left_depth (t : tm) : tm :=
  TmIter FPureTree TyN1 t
    (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmFst (TmVar 0))))
    t.

Ltac prove_ty :=
  repeat match goal with
  | |- wf_ctx _ = true => reflexivity
  | |- is_closed _ = true => reflexivity
  | |- wf_ty _ _ = true => reflexivity
  | |- forallb _ _ = true => reflexivity
  | |- nth_error _ _ = Some _ => reflexivity
  | |- Forall (wf_fm _) [] => constructor
  | |- Forall (wf_fm _) (_ :: _) => constructor
  | |- wf_fm _ (FmEq _ _ _) => apply WF_Eq
  | |- wf_fm _ (FmSub _ _ _ _) => apply WF_Sub
  | |- wf_fm _ (FmAnd _ _) => apply WF_And
  | |- wf_fm _ (FmOr _ _) => apply WF_Or
  | |- wf_fm _ (FmImp _ _) => apply WF_Imp
  | |- has_type _ (TmVar _) _ => eapply T_Var; [reflexivity | reflexivity]
  | |- has_type _ TmUnit _ => apply T_Unit; reflexivity
  | |- has_type _ (TmPair _ _) _ => eapply T_Pair
  | |- has_type _ (TmFst _) _ => eapply T_Fst
  | |- has_type _ (TmSnd _) _ => eapply T_Snd
  | |- has_type _ (TmInl _ _ _) _ => eapply T_Inl; [reflexivity |]
  | |- has_type _ (TmInr _ _ _) _ => eapply T_Inr; [reflexivity |]
  | |- has_type _ (TmCase _ _ _) _ => eapply T_Case
  | |- has_type _ (TmIn _ _) _ => eapply T_In; [reflexivity |]
  | |- has_type _ (TmOut _) _ => eapply T_Out
  | |- has_type _ (TmMap _ _ _) _ => eapply T_Map
  | |- has_type _ (TmNorm _) _ => eapply T_Norm
  | |- has_type _ (TmAdd _ _) _ => eapply T_Add
  | |- has_type _ (TmMul _ _) _ => eapply T_Mul
  | |- has_type _ (TmIter _ _ _ _ _) _ => eapply T_Iter; [reflexivity | ..]
  | |- has_type_branches _ [] [] [] => apply TB_Nil
  | |- has_type_branches _ (_ :: _) (_ :: _) (_ :: _) => apply TB_Cons
  | |- has_type _ TmLeaf _ => unfold TmLeaf
  | |- has_type _ (TmNode _ _) _ => unfold TmNode
  | |- has_type _ TmZeroN1 _ => unfold TmZeroN1
  | |- has_type _ (TmSucc _) _ => unfold TmSucc
  | |- has_type _ (prune_right _) _ => unfold prune_right
  | |- has_type _ (left_depth _) _ => unfold left_depth
  | |- has_type _ (iter_step_cand _ _ _ _ _) _ => unfold iter_step_cand
  end.

Lemma prune_right_leaf :
  fp_prv __fp_ipv [] (FmEq TyPureTree (prune_right TmLeaf) TmLeaf).
Proof.
  simpl. apply ipv_to_prv.
  set (step := TmCase (TmVar 0) TmLeaf (TmNode (TmFst (TmVar 0)) TmLeaf)).
  set (vleaf := TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit).
  set (cand := iter_step_cand FPureTree TyPureTree vleaf step TmLeaf).
  assert (Hcand_eq : muIPV_nd [] [] (FmEq TyPureTree cand TmLeaf)).
  { unfold cand, iter_step_cand.
    set (iter_br := TmIter FPureTree TyPureTree (TmVar 0) (tm_ren (up_ren S) step) (tm_shift TmLeaf)).
    assert (Hmap1 : muIPV_nd [] [] (FmEq TyOne (TmMap TyOne TmUnit [iter_br]) TmUnit)).
    { apply ND_Ax; [constructor |].
      eapply (Ax_D5_One Intuitionistic [] [TyPureTree] [TyPureTree] [iter_br]); prove_ty. }
    assert (Hmap2 : muIPV_nd [] [] (FmEq (unfold_mu FPureTree) (TmMap FPureTree vleaf [iter_br]) vleaf)).
    { eapply ipv_eq_trans.
      - apply ND_Ax; [constructor |].
        eapply (Ax_D5_SumL Intuitionistic [] TyOne (TyProd (TyVar 0) (TyVar 0))
                  [TyPureTree] [TyPureTree] [iter_br] TmUnit); prove_ty.
      - apply (nd_eq_sym Intuitionistic _ muPV_axiom_wf); [prove_ty | prove_ty |].
        eapply ND_EqE with (phi := FmEq (unfold_mu FPureTree)
          (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit)
          (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))).
        + prove_ty.
        + apply (nd_eq_sym Intuitionistic _ muPV_axiom_wf); [prove_ty | prove_ty | exact Hmap1].
        + apply ND_EqI; prove_ty. }
    eapply ipv_eq_trans.
    - apply (nd_eq_sym Intuitionistic _ muPV_axiom_wf); [prove_ty | prove_ty |].
      eapply ND_EqE with (phi := FmEq TyPureTree
        (tm_subst0 vleaf step)
        (tm_subst0 (TmVar 0) step)).
      + prove_ty.
      + apply (nd_eq_sym Intuitionistic _ muPV_axiom_wf); [prove_ty | prove_ty | exact Hmap2].
      + apply ND_EqI; prove_ty.
    - unfold step. simpl.
      apply ND_Ax; [constructor |].
      eapply (Ax_D3_BetaL Intuitionistic [] TyOne (TyProd TyPureTree TyPureTree) TyPureTree TmUnit
                TmLeaf (TmNode (TmFst (TmVar 0)) TmLeaf)); prove_ty. }
  eapply ipv_eq_trans; [| exact Hcand_eq].
  eapply ND_ImpE.
  - apply ND_Ax; [constructor |].
    eapply (Ax_I1 Intuitionistic [] FPureTree TyPureTree TyPureTree vleaf step TmLeaf); prove_ty.
  - apply (nd_eq_sym Intuitionistic _ muPV_axiom_wf) in Hcand_eq; [| prove_ty | prove_ty].
    eapply ND_EqE with (phi := FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm TmLeaf)).
    + prove_ty.
    + exact Hcand_eq.
    + apply sub_refl_nd; prove_ty.
Qed.
