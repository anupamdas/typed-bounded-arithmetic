From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition bor (a b : tm) : tm := TmCase a (tm_shift b) TmTT.

Definition has_tt (w : tm) : tm :=
  TmIter (FList TyTwo) TyTwo w
    (TmCase (TmVar 0) TmFF (bor (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
    TmTT.

Print check_entry.
About Ax_D5_One.
About Ax_D5_Prod.
About Ax_D5_SumL.
About Ax_D5_SumR.
About Ax_D5_Var.
About Ax_S3_L.
About Ax_S3_R.

Theorem has_tt_nil : muIPV_prv [] (FmEq TyTwo (has_tt (TmNil TyTwo)) TmFF).
Proof.
  Fail exact I.
Qed.
