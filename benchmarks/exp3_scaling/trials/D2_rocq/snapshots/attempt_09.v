From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Search concl:(wf_fm _ _) muPV_axiom.
Search concl:(wf_fm _ _) nd_prv.
Search concl:(_ = _) tm_subst0 tm_shift.
Search concl:(_ = _) fm_subst0 fm_shift.
Search concl:(has_type _ (tm_shift _) _).
Search concl:(muIPV_nd _ _ (FmEq _ _ _)).

Definition _probe_stop : nat := _missing_probe_symbol.
