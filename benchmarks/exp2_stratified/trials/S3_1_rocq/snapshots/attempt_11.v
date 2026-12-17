From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Print cobham_step_obligation.
Search cobham_step_obligation.
Search (FmOr (FmEq TyTwo _ TmFF) (FmEq TyTwo _ TmTT)).
Search (FmSub TyN1 TyN1 (TmSucc _) (TmSucc _)).
Search (muIPV_nd _ _ (FmSub _ _ _ _)).

Definition zero_count_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 TmZeroN1 TmZeroN1).
Proof.
  exact I.
Qed.
