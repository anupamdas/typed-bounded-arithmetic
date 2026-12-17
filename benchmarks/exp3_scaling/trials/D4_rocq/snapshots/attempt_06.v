From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 160.
Print nd_prv.
Print list_ind_fm.
About sub_refl_nd.
Search "cong" muIPV_nd.
Search "eq_subst".
Search "weak" muIPV_prv.
Definition __probe_fail : nat := true.
