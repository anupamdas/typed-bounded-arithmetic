From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition triple (q : tm) : tm := TmAdd (TmAdd q q) q.

Print has_type.
Print wf_fm.
Print is_SigmaPrecPos.
About Ax_S5_Trans.
About Ax_S5_NormMono.
Print fm_subst0.
Print tm_subst0.
Print scons.

Check __inspect_done_error__.
