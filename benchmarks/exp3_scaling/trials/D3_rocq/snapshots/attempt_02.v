From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Print muPV_axiom.
Print nd_prv.
Print hilbert_prv.
Print kthm_entry.
Print entry_valid.
About prv_to_ipv.
About ipv_to_prv.
About nd_eq_sym.
About ipv_eq_trans.
About nd_cut.
About nd_weaken1.
About nd_from_nil.
About le_add_l_prv.
About le_add_r_prv.
About add_le_mono_l_prv.
About add_le_mono_r_prv.
About add_comm_prv.
About add_assoc_prv.
Search TmIter.

Definition _stop : False := 0.
