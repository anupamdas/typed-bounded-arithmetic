From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Print fp_prv.
Print nd_prv.
Print kproof.
About check_module_sound.
About norm_Succ_eq_nd.
About norm_Cons_eq_nd.
About ipv_to_prv.
About prv_to_ipv.
About prop_A_2_hilbert_nd_nil.
About nd_to_hilbert.
About list_ind_fm.

Definition zero_count_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 (TmZeroN1) TmZeroN1).
Proof.
  exact I.
Qed.
