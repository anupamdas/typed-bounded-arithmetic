From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print module_valid_go.
Print check_module.
Search kaxiom.
Search kproof.
Search module_valid.

Definition __probe_stop : False := I.
