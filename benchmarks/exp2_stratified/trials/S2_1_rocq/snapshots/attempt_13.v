From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print nd_prv.
Print muPV_axiom.
Eval cbv delta [go_branches] in go_branches.

Eval vm_compute in
  ( check_kaxiom [TyTwo] (KAx_D3_Exhaust (KTmVar 0))
  , check_kaxiom [] (KAx_D4_Beta (FList TyTwo) (KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit))
  , check_kaxiom [TyW2] (KAx_D4_Eta (KTmVar 0))
  , check_kaxiom [TyW2] (KAx_D5_Var [TyW2] [KTmVar 0] 0 (KTmVar 0))
  , check_kaxiom [] (KAx_D5_One [TyW2] [KTmVar 0])
  , check_kaxiom [] (KAx_D5_Prod TyOne TyOne [TyW2] [KTmVar 0] KTmUnit KTmUnit)
  , check_kaxiom [] (KAx_D5_SumL TyOne (TyVar 0) [TyW2] [KTmVar 0] KTmUnit)
  , check_kaxiom [TyW2] (KAx_D5_SumR TyOne (TyVar 0) [TyW2] [KTmVar 0] (KTmVar 0))
  , check_kaxiom [TyW2] (KAx_S1 (KTmVar 0))
  , check_kaxiom [TyW2; TyW2; TyW2] (KAx_S2 (KTmVar 0) (KTmVar 1) (KTmVar 2))
  , check_kaxiom [] (KAx_S3_L TyOne KTmUnit KTmUnit)
  , check_kaxiom [] (KAx_S3_R TyOne KTmUnit KTmUnit)
  , check_kaxiom [TyW2; TyW2] (KAx_S4 (KTmVar 0) (KTmVar 1))
  , check_kaxiom [TyN1; TyN1; TyN1] (KAx_S5_Trans (KTmVar 0) (KTmVar 1) (KTmVar 2))
  , check_kaxiom [TyW2; TyW2] (KAx_S5_NormMono (KTmVar 0) (KTmVar 1))
  , check_kaxiom [] KAx_N2_Unit
  , check_kaxiom [] (KAx_N2_Pair KTmUnit KTmUnit)
  , check_kaxiom [] (KAx_N2_Inl TyOne KTmUnit)
  , check_kaxiom [] (KAx_N2_Inr TyOne KTmUnit)
  ).

Goal False. fail 0 "DONE". Qed.
