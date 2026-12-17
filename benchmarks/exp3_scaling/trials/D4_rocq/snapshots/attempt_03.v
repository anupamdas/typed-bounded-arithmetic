From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 160.
About Ax_I1.
About Ax_N1_AddZero.
About Ax_N1_AddSucc.
About Ax_N2_Unit.
About Ax_N2_Pair.
About Ax_N2_Inl.
About Ax_N2_Inr.
About Ax_N2_In.
Print cobham_cand_out_w.
Print cobham_iter_w.
Print cobham_Psi.
Print has_type.
Definition __probe_fail : nat := true.
