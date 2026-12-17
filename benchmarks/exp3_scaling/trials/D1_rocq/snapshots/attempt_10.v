From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition neg_bits (w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w
    (TmCase (TmVar 0)
      (TmNil TyTwo)
      (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))
    (TmNorm w).

Print FmGuardEq.
Search list_ind_fm.
Search (FmSub TyN1 TyN1 (TmSucc _) (TmSucc _)).
Search TmMap.
Search FmBForallSub.
Search FmBExistsSub.
Search has_type bool.

Lemma neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
Qed.
