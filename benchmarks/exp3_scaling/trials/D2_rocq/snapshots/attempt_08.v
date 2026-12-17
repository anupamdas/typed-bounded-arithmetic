From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print wf_fm.
Print is_Delta0.
Search muPV_axiom wf_fm.
Search nd_prv wf_fm.
Search tm_subst0 tm_shift.
Search tm_ren up_ren.
Search has_type tm_ren.
Search has_type tm_subst.

Definition _probe_stop : nat := _missing_probe_symbol.
