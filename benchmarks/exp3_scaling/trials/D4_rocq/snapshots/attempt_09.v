From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 160.
Print FmGuardEq.
Print list_ind_step_fm.
Print unfold_mu.
About wf_fm.
About is_Delta0.
Search "map" muIPV_nd.
Search "map" muIPV_prv.
Search "Two" muIPV_nd.
Search "Two" muIPV_prv.
Search "le_" muIPV_prv.
Search "le_" muIPV_nd.
Search "succ" muIPV_nd.
Definition __probe_fail : nat := true.
