From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition bor (a b : tm) : tm := TmCase a (tm_shift b) TmTT.

Definition has_tt (w : tm) : tm :=
  TmIter (FList TyTwo) TyTwo w
    (TmCase (TmVar 0) TmFF (bor (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
    TmTT.

Print TyW2.
Print FList.
Print TmNil.
Print TmCons.
Print fp_muIPV.
Print fp_muPV.
Print module_valid_go.
Print check_module.

Theorem has_tt_nil : muIPV_prv [] (FmEq TyTwo (has_tt (TmNil TyTwo)) TmFF).
Proof.
  Fail exact I.
Qed.
