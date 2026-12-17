From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Print has_type.
Print tree_ind_fm.
Print FPureTree.
Print TmLeaf.
Print TmNode.
Check ND_Ax.
Check ND_Hyp.
Check ND_ImpI.
Check ND_ImpE.
Check ND_EqI.
Check nd_eq_sym.
Check ipv_eq_trans.
Check nd_cut.
Check nd_weaken1.
Check prv_to_ipv.
Check ipv_to_prv.
Check le_add_l_prv.
Check le_add_r_prv.
Check add_le_mono_l_prv.
Check add_le_mono_r_prv.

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
