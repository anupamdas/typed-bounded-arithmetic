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

Print fp_prv.
Print muIPV_prv.
Print hilbert_prv.
Print muPV_axiom.
Print kthm_entry.
Print kproof.
Print kaxiom.
Print ktm.
Print kfm.
About check_module_sound.
About entry_valid.
Search TyTwo.
Search TmCase.

Definition mux2_ff : fp_prv __fp_ipv [TyTwo; TyTwo] (FmEq TyTwo (mux2 TmFF (TmVar 0) (TmVar 1)) (TmVar 0)).
Proof.
  exact I.
Defined.
