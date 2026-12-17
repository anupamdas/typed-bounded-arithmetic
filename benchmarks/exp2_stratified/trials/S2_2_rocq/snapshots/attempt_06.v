From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Print tree_ind_fm.
Print FPureTree.
Print TmLeaf.
Print TmNode.
Check TB_Cons.
Check ND_Ax.
Check ND_Hyp.
Check ND_ImpI.
Check ND_OrI1.
Check ND_OrI2.
Check ND_AndI.
Check ND_ForallI.
Check ND_ForallE.
Search (muPV_axiom _ _ _ -> wf_fm _ _).
Search TmSucc FmSub.
Search fm_subst muIPV_prv.
Search fm_subst nd_prv.
Search TmIter.

Definition prune_right (t : tm) : tm :=
  TmIter FPureTree TyPureTree t
    (TmCase (TmVar 0) TmLeaf (TmNode (TmFst (TmVar 0)) TmLeaf))
    t.

Definition left_depth (t : tm) : tm :=
  TmIter FPureTree TyN1 t
    (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmFst (TmVar 0))))
    t.

Lemma prune_right_leaf :
  fp_prv __fp_ipv [] (FmEq TyPureTree (prune_right TmLeaf) TmLeaf).
Proof.
Qed.
