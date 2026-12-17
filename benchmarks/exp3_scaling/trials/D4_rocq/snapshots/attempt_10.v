From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 160.
Print wf_fm.
Print is_Delta0.
Print wf_ctx.
Search tm_subst0.
Search fm_subst0.
Search "add_" muIPV_nd.
Search "norm_" muIPV_nd.
Search "case" muIPV_nd.
Search "sub_" muIPV_nd.
Definition __probe_fail : nat := true.
