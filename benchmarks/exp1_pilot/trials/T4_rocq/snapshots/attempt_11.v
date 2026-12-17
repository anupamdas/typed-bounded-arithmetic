From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Search "wf" muPV_axiom.
Search "wf" muISi2_sub_axiom.
Search "norm_" muIPV_nd.
Search "sub_" muIPV_nd.
Search "eq_" muIPV_nd.

Definition _probe_fail : False := I.
