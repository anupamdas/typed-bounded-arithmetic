From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Print nd_prv.
Search (muPV_axiom _ _ (FmEq _ (TmIter _ _ _ _ _) _)).
Search (muPV_axiom _ _ (FmSub _ _ _ _)).
Search (nd_prv _ _ _) "subst".
Search (hilbert_prv _ _ _ _) "subst".
Search (muIPV_nd _ _ (FmSub _ _ _ _)).

Definition __probe : False := fp_prv.
