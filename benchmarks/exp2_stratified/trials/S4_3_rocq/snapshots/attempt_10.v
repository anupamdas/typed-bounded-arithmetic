From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Check @Ax_D1_One.
Check @Ax_D3_Exhaust.
Check @Ax_S5_Trans.
Check @Ax_S5_NormMono.
Check @Ax_N1_AddZero.
Check @Ax_N1_AddSucc.
Check @Ax_N1_MulZero.
Check @Ax_N1_MulSucc.
Check @Ax_N2_In.
Search (nd_prv Classical _ _ _ (FmOr _ _)).
Search (nd_prv Classical _ _ _ (FmSub TyN1 TyN1 _ _)).
Search (has_type _ _ _ -> wf_ctx _ = true).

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

Definition __probe : True := 0.
