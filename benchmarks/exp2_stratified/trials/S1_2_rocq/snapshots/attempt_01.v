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

Definition fa_sum (a b cin : tm) : tm :=
  let b1 := tm_shift b in
  let c2 := tm_shift (tm_shift cin) in
  let not_c2 := TmCase c2 TmTT TmFF in
  TmCase a
    (TmCase b1 c2 not_c2)
    (TmCase b1 not_c2 c2).

Definition fa_carry (a b cin : tm) : tm :=
  let b1 := tm_shift b in
  let c2 := tm_shift (tm_shift cin) in
  TmCase a
    (TmCase b1 TmFF c2)
    (TmCase b1 c2 TmTT).

Goal forall a b c sigma,
  tm_subst (scons a (scons b (scons c sigma))) (fa_sum (TmVar 0) (TmVar 1) (TmVar 2)) = fa_sum a b c.
Proof. intros. reflexivity. Qed.

Goal forall a b c sigma,
  tm_subst (scons a (scons b (scons c sigma))) (fa_carry (TmVar 0) (TmVar 1) (TmVar 2)) = fa_carry a b c.
Proof. intros. reflexivity. Qed.

Print ktm.
Print kfm.
Print kaxiom.
Print kproof.
Print kthm_entry.
Check check_module_sound.
Print entry_valid.
Print fp_prv.
Print muIPV_nd.
Print muPV_axiom.
Print tm_shift.
Print tm_subst.
Print scons.

Check __probe_stop.
