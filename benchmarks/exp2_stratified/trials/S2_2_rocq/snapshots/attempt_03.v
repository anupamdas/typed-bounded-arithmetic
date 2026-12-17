From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Check Ax_I1.
Check Ax_D5_Var.
Check Ax_D5_One.
Check Ax_D5_Prod.
Check Ax_D5_SumL.
Check Ax_D5_SumR.
Check Ax_N2_Unit.
Check Ax_N2_Pair.
Check Ax_N2_Inl.
Check Ax_N2_Inr.
Check Ax_N2_In.
Check Ax_S1.
Check Ax_S2.
Check Ax_S3_L.
Check Ax_S3_R.
Check Ax_S4.
Check Ax_S5_Trans.
Check Ax_S5_NormMono.
Print tree_ind_fm.
Print nd_prv.

Definition prune_right (t : tm) : tm :=
  TmIter FPureTree TyPureTree t
    (TmCase (TmVar 0) TmLeaf (TmNode (TmFst (TmVar 0)) TmLeaf))
    t.

Definition left_depth (t : tm) : tm :=
  TmIter FPureTree TyN1 t
    (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmFst (TmVar 0))))
    (TmNorm t).

Lemma prune_right_leaf :
  fp_prv __fp_ipv [] (FmEq TyPureTree (prune_right TmLeaf) TmLeaf).
Proof.
Qed.
