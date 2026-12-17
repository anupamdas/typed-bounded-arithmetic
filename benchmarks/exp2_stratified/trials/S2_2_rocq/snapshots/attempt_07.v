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

Print tree_ind_step_fm.
Print wf_fm.
Print is_Delta0.
Print unfold_mu.
Print ty_inst.
Check nd_iff_l.
Check nd_iff_r.
Check ND_OrE.
Check ND_AndE1.
Check ND_AndE2.
Check FmGuardEq.
Print FmGuardEq.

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
  simpl. apply ipv_to_prv.
  assert (Hwf_ctx : wf_ctx [] = true) by reflexivity.
  assert (Hwf_tree : is_closed TyPureTree = true) by reflexivity.
  assert (Hleaf_ty : has_type [] TmLeaf TyPureTree).
  { repeat constructor; reflexivity. }
  assert (Hvleaf_ty : has_type [] (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit) (unfold_mu FPureTree)).
  { repeat constructor; reflexivity. }
  eapply ipv_eq_trans.
  - (* TmIter ... = iter_step_cand ... *)
    eapply ND_ImpE.
    + apply ND_Ax; [constructor |].
      eapply (Ax_I1 Intuitionistic [] FPureTree TyPureTree TyPureTree
                (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit)
                (TmCase (TmVar 0) TmLeaf (TmNode (TmFst (TmVar 0)) TmLeaf))
                TmLeaf); try reflexivity; try assumption.
      repeat constructor; reflexivity.
    + (* sub proof *)
      idtac.
Qed.
