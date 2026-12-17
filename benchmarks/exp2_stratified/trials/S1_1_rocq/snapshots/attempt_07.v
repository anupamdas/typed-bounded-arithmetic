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

Example __check_mux2_subst :
  tm_subst (scons TmTT (scons TmFF (scons TmTT TmVar))) (mux2 (TmVar 0) (TmVar 1) (TmVar 2))
  = mux2 TmTT TmFF TmTT.
Proof. reflexivity. Qed.

Print list_tm_subst.
Print check_kargs.
Search ktm -"_ind" -"_rect" -"_rec" -"_sind".
Search kfm -"_ind" -"_rect" -"_rec" -"_sind".

Definition mux2_ff : fp_prv __fp_ipv [TyTwo; TyTwo] (FmEq TyTwo (mux2 TmFF (TmVar 0) (TmVar 1)) (TmVar 0)).
Proof.
  exact I.
Defined.
