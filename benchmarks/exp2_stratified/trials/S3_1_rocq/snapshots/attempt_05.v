From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Print module_valid_go.
Search entry_valid.
Print SubInd_fm.
About Ax_I1.
About Ax_S1.
About Ax_S2.
About Ax_S3_L.
About Ax_S4.
About Ax_S5_Trans.
About Ax_S5_NormMono.
Search TmIter.
Search TmMap.
Search (muIPV_nd _ _ (FmSub TyN1 TyN1 _ _)).
Search (muIPV_prv _ (FmSub TyN1 TyN1 _ _)).

Definition zero_count_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 TmZeroN1 TmZeroN1).
Proof.
  exact I.
Qed.
