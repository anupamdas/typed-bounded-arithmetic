From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print muISi2_sub_axiom.
Print hilbert_prv.
Print muIPV_nd.
Print fp_prv.
Check Ax_I1.
Check Ax_D5_One.
Check Ax_D5_Prod.
Check Ax_D5_SumL.
Check Ax_D5_SumR.
Check Ax_S5_Trans.
Check Ax_S5_NormMono.
Check Ax_N2_Unit.
Check Ax_N2_Pair.
Check Ax_N2_Inl.
Check Ax_N2_Inr.
Check Ax_N2_In.
Check hilbert_lift_ax.
Check nd_to_hilbert.
Check prop_A_2_hilbert_nd_nil.
Check prv_to_ipv.
Check ipv_to_prv.

Definition _probe_fail : False := I.
