From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition _probe_nd (m : mode) (Ax : ctx -> fm -> Prop) (G : ctx) (D : list fm) (phi : fm)
  (H : nd_prv m Ax G D phi) : False :=
  match H with end.
