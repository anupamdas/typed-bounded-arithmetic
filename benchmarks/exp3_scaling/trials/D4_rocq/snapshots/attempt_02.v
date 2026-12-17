From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 160.
Print muPV_axiom.
Print cobham_step_obligation.
Print fp_prv.
Definition __probe_fail : nat := true.
