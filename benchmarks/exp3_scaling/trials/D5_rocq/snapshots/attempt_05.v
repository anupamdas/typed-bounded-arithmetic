From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print module_valid.
Print erase_ktm.
Print erase_kfm.
Print check_axiom.

Definition __probe_stop : False := I.
