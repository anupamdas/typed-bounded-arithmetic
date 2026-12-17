From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print FmBExistsSub.
Print FmGuardEq.
Search muPV_axiom wf_fm.
Search "subst" nd_prv.
Search "subst" hilbert_prv.
Search "weak" hilbert_prv.
Search "congr" nd_prv.
Search "Two" muIPV_prv.

Check __STOP_10__.
