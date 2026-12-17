From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print check_module_go.
Print erase_ktm.
Search (ktm -> ktm).
Search (kfm -> kfm).

Definition _probe5 : False := tt.
