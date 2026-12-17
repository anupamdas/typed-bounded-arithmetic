From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition bor (a b : tm) : tm := TmCase a (tm_shift b) TmTT.

Definition has_tt (w : tm) : tm :=
  TmIter (FList TyTwo) TyTwo w
    (TmCase (TmVar 0) TmFF (bor (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
    TmTT.

Print ktm.
Print kfm.
Print kfootprint.
Print entry_valid.
Print module_valid.
About Ax_S5_NormMono.
About Ax_S5_Trans.
About Ax_S4.
About sub_refl_nd.

Theorem has_tt_nil : muIPV_prv [] (FmEq TyTwo (has_tt (TmNil TyTwo)) TmFF).
Proof.
  Fail exact I.
Qed.
