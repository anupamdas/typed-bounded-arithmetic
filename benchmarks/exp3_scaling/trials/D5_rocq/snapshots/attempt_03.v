From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print kfootprint.
Print fp_prv.
Print kthm_entry.
Print kaxiom.
Print kproof.
About check_module_sound.
About entry_valid.
Print nd_prv.
About prv_to_ipv.
About ipv_to_prv.
About n1_ind_prv.
About n1_ind_apply.

Definition __probe_stop : False := I.
