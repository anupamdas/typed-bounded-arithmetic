From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Local Definition fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Local Definition fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Definition poly_f (x : tm) : tm := TmAdd (TmMul x x) x.

Print fp_prv.
Print muIPV_prv.
Print muPV_prv.
Print hilbert_prv.
Print muPV_axiom.
Print muIPV_nd.
About H_LEM.
About ND_LEM.
About prv_to_ipv.
About ipv_to_prv.
About nd_to_hilbert.
About prop_A_2_hilbert_nd_nil.
Print ktm.
Print kfm.
Print kaxiom.
Print kproof.
Print kthm_entry.
Print entry_valid.
Print module_valid.
About check_module_sound.
About add_zero_r_prv.
About add_succ_r_prv.
About nd_eq_sym.
About ipv_eq_trans.

Lemma poly_f_zero : fp_prv fp_ipv [] (FmEq TyN1 (poly_f TmZeroN1) TmZeroN1).
Proof.
  apply ipv_to_prv.
Qed.
