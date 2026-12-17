From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 160.
About Ax_S1.
About Ax_S2.
About Ax_S3_L.
About Ax_S3_R.
Search TmIter.
Search TmMap.
Search TmFF muIPV_prv.
Search TmFF muIPV_nd.
Search TmNorm FmSub.
Search FmSub muIPV_prv.
Definition __probe_fail : nat := true.
