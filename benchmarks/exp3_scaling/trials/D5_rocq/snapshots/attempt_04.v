From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print ktm.
Print kfm.
Print kproof.
Print entry_valid.
About check_module_sound.

Definition __probe_stop : False := I.
