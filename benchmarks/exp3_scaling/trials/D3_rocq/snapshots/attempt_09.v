From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Print list_ind_fm.
Search list_ind_fm.
Print wf_fm.
Print is_Delta0.
Print wf_ctx.
Print unfold_mu.
Print ty_inst.
Print scons.

Definition _stop : False := 0.
