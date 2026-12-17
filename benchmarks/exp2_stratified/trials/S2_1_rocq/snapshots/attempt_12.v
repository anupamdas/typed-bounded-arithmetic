From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print kproof.
Print kaxiom.

Goal False.
  let d_sp := eval cbv delta [synth_proof] in synth_proof in
  fail 0 "SP=" d_sp.
Qed.
