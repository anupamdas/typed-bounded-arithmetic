From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 160.
Print nd_prv.
Print list_ind_fm.
About sub_refl_nd.
About nd_from_nil.
About add_zero_r_prv.
About add_succ_r_prv.
About add_comm_prv.
About add_assoc_prv.
About le_add_l_prv.
About le_add_r_prv.
About add_le_mono_l_prv.
About muPV_axiom_wf.
Definition __probe_fail : nat := true.
