From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Print list_ind_step_fm.
Print FmBExistsSub.
Print FmGuardEq.
Print tm_shift.
Print fm_shift.
Print tm_subst0.
Print fm_subst0.
Search (tm_subst0 _ (tm_shift _)).
Search (fm_subst0 _ (fm_shift _)).
Search (FmSub TyN1 TyN1 _ (TmSucc _)).
Search (FmSub TyN1 TyN1 (TmSucc _) (TmSucc _)).

Definition _stop : False := 0.
