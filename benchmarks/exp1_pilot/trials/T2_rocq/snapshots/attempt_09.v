From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print wf_fm.
Print is_Delta0.
Print FmBExistsSub.
Print FmGuardEq.
About norm_Succ_eq_nd.
Search muPV_axiom wf_fm.
Search nd_prv fm_subst.
Search hilbert_prv fm_subst.
Search nd_prv FmEq.
Search muIPV_prv TmSucc.
Search muIPV_prv TyTwo.

Check __STOP_9__.
