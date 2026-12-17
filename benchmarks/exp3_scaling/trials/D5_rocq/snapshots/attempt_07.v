From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print check_module_go.
Print check_kaxiom.

Definition __probe_stop : False := I.
