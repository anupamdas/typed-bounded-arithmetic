From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print FmBForallSub.
Print FmBForallStrictSub.
Print nd_prv.
Check @prv_to_ipv.
Check @ipv_to_prv.
Check @nd_to_hilbert.
Check @prop_A_2_hilbert_nd_nil.
Check @hilbert_lift_ax.

Definition __probe : True := 0.
