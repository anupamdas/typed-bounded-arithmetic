From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print wf_ctx.
Print has_type_branches.
Print wf_fm.
Print has_type.

Goal True. fail 0 "END". Qed.
