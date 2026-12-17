From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Search (hilbert_prv _ _ _ (fm_subst _ _)).
Search (nd_prv _ _ _ _ (fm_subst _ _)).
Search (fm_subst0 _ (fm_ren _ _)).
Search (tm_subst0 _ (tm_ren _ _)).
Search (tm_subst _ (tm_shift _)).
Check @Ax_D3_BetaR.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Lemma ht_zero_n1 : forall G, wf_ctx G = true -> has_type G TmZeroN1 TyN1.
Proof.
  intros G HG. unfold TmZeroN1. apply T_In; [reflexivity|].
  change (unfold_mu FN1) with (TySum TyOne TyN1).
  apply T_Inl; [reflexivity | apply T_Unit; exact HG].
Qed.

Lemma ht_succ_n1 : forall G t, has_type G t TyN1 -> has_type G (TmSucc t) TyN1.
Proof.
  intros G t Ht. unfold TmSucc. apply T_In; [reflexivity|].
  change (unfold_mu FN1) with (TySum TyOne TyN1).
  apply T_Inr; [reflexivity | exact Ht].
Qed.

Lemma ipv_n1_le_succ_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0))).
Proof.
  apply ipv_to_prv.
  assert (Hle_add : muIPV_nd [TyN1] []
                      (FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmSucc TmZeroN1) (TmVar 0)))).
  { refine (@ipv_inst2 [TyN1] [] TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 0)
              (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1)))
              (Forall_nil _) _ _ le_add_l_prv).
    - apply ht_succ_n1, ht_zero_n1; reflexivity.
    - apply T_Var; reflexivity. }
  assert (Heq1 : muIPV_nd [TyN1] []
                   (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0))
                              (TmSucc (TmAdd TmZeroN1 (TmVar 0))))).
  { apply ND_Ax; [constructor|].
    apply Ax_N1_AddSucc; [apply ht_zero_n1; reflexivity | apply T_Var; reflexivity]. }
  assert (Heq2 : muIPV_nd [TyN1] []
                   (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0))).
  { apply ND_Ax; [constructor|].
    apply Ax_N1_AddZero; apply T_Var; reflexivity. }
  assert (Heq3 : muIPV_nd [TyN1] []
                   (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmSucc (TmVar 0)))).
  { refine (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) [TyN1] [] TyN1
              (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)
              (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 1)) (TmSucc (TmVar 0)))
              _ Heq2 Heq1).
    apply WF_Eq.
    - apply T_Add; [apply ht_succ_n1, ht_zero_n1; reflexivity | apply T_Var; reflexivity].
    - apply ht_succ_n1, T_Var; reflexivity. }
  refine (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) [TyN1] [] TyN1
            (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmSucc (TmVar 0))
            (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
            _ Heq3 Hle_add).
  apply WF_Sub; apply T_Var; reflexivity.
Qed.

Lemma zero_le_n1_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0))).
  - apply WF_Sub; [apply ht_zero_n1; reflexivity | apply T_Var; reflexivity].
  - apply D0_Sub.
  - simpl. apply sub_refl_nd; [reflexivity | constructor | apply ht_zero_n1; reflexivity].
  - simpl.
    assert (HwfD : Forall (wf_fm [TyN1]) [FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)]).
    { constructor; [apply WF_Sub; [apply ht_zero_n1; reflexivity | apply T_Var; reflexivity] | constructor]. }
    assert (H0 : muIPV_nd [TyN1] [FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)]
                   (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0))).
    { apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
    assert (H1 : muIPV_nd [TyN1] [FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)]
                   (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0)))).
    { apply prv_to_ipv; [exact HwfD | exact ipv_n1_le_succ_prv]. }
    refine (ND_ImpE _ _ _ _ _ _ _ (ND_AndI _ _ _ _ _ _ H0 H1)).
    apply ND_Ax; [exact HwfD|].
    apply Ax_S5_Trans; [apply ht_zero_n1; reflexivity | apply T_Var; reflexivity | apply ht_succ_n1, T_Var; reflexivity].
Qed.

Definition zero_sq_le :
  fp_prv __fp_ipv [TyN1] (FmSub TyN1 TyN1 (TmMul TmZeroN1 TmZeroN1) (TmVar 0)).
Proof.
  change (muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmMul TmZeroN1 TmZeroN1) (TmVar 0))).
  apply ipv_to_prv.
  assert (H0 : muIPV_nd [TyN1] [] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0))).
  { apply prv_to_ipv; [constructor | exact zero_le_n1_prv]. }
  assert (Heq : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 TmZeroN1) TmZeroN1)).
  { apply ND_Ax; [constructor | apply Ax_N1_MulZero, ht_zero_n1; reflexivity]. }
  assert (Heqs : muIPV_nd [TyN1] [] (FmEq TyN1 TmZeroN1 (TmMul TmZeroN1 TmZeroN1))).
  { apply (nd_eq_sym Intuitionistic (muPV_axiom Intuitionistic) muPV_axiom_wf).
    - apply T_Mul; apply ht_zero_n1; reflexivity.
    - apply ht_zero_n1; reflexivity.
    - exact Heq. }
  refine (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) [TyN1] [] TyN1
            TmZeroN1 (TmMul TmZeroN1 TmZeroN1)
            (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
            _ Heqs H0).
  apply WF_Sub; apply T_Var; reflexivity.
Qed.

Definition __probe : True := 0.
