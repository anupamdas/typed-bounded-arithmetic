From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Local Definition fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Local Definition fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Definition poly_f (x : tm) : tm := TmAdd (TmMul x x) x.

Print ktm.
Print kfm.
Print kaxiom.
Print kproof.
Print module_valid_go.
Print erase_kfm.
About nd_to_hilbert.
About prop_A_2_hilbert_nd_nil.

Lemma poly_f_zero : fp_prv fp_ipv [] (FmEq TyN1 (poly_f TmZeroN1) TmZeroN1).
Proof.
  apply ipv_to_prv.
Qed.
