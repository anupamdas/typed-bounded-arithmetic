From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).

Definition mux2 (sel x y : tm) : tm := TmCase sel (tm_shift x) (tm_shift y).

Eval vm_compute in (check_kaxiom [TyTwo] (KAx_D3_Exhaust (KTmVar 0))).
Eval vm_compute in (check_kaxiom [TyOne] (KAx_D1_One (KTmVar 0))).
Eval vm_compute in (check_kaxiom [TyTwo; TyTwo] (KAx_D3_BetaL TyOne KTmUnit (KTmVar 1) (KTmVar 2))).
Eval vm_compute in (check_kaxiom [TyTwo; TyTwo] (KAx_D3_BetaR TyOne KTmUnit (KTmVar 1) (KTmVar 2))).
Print synth_proof.

Definition mux2_ff : fp_prv __fp_ipv [TyTwo; TyTwo] (FmEq TyTwo (mux2 TmFF (TmVar 0) (TmVar 1)) (TmVar 0)).
Proof.
  exact I.
Defined.
