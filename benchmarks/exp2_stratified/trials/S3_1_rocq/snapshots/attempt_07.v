From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Print check_proof.
Print has_type.
About ND_EqI.
About ND_EqE.
About ND_LEM.
About Ax_S5_Trans.
About Ax_D5_SumL.
About Ax_D5_SumR.
About Ax_D5_Mu.

Definition zero_count_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 TmZeroN1 TmZeroN1).
Proof.
  exact I.
Qed.
