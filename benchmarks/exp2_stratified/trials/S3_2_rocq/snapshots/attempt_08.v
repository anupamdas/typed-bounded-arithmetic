From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 120.
Set Printing Depth 100.

Search (muIPV_prv _ (FmImp (FmSub TyN1 TyN1 _ _) _)).
Search (muIPV_nd _ _ (FmImp (FmSub TyN1 TyN1 _ _) _)).
Search "trans" muIPV_nd.
Search "trans" muIPV_prv.
Search "succ" muIPV_nd.
Search "succ" muIPV_prv.
Search "iter" muIPV_nd.
Search "iter" muIPV_prv.
Search has_type wf_ctx.
Search has_type wf_fm.

Goal False.
  fail 0 "PROBE8".
Qed.
