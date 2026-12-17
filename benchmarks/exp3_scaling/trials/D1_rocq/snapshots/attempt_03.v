From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition neg_bits (w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w
    (TmCase (TmVar 0)
      (TmNil TyTwo)
      (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))
    w.

Print nd_prv.
Check @Ax_I1.
Print iter_step_cand.
Print FList.
Check @Ax_N2_Inl.
Check @Ax_N2_Inr.
Check @Ax_S5_NormMono.
Check @Ax_S5_Trans.
Check @Ax_D5_SumL.
Check @Ax_D5_SumR.
Check @Ax_D5_Prod.
Check @Ax_D5_Var.

Lemma neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
Qed.
