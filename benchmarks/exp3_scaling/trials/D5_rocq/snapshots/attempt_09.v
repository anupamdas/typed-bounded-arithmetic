From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print synth_proof.
Print ind_hyp_ante.
Print FmBForallSub.

Definition __probe_stop : False := I.
