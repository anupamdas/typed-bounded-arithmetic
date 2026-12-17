From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition triple (q : tm) : tm := TmAdd (TmAdd q q) q.

Print TyN1.
Print FN1.
Print TmZeroN1.
Print TmSucc.
Print muPV_axiom.
About ND_ForallI.
About ND_ForallE.
About ND_ExistsI.
About ND_ExistsE.
About ND_EqI.
About ND_EqE.

Check __inspect_done_error__.
