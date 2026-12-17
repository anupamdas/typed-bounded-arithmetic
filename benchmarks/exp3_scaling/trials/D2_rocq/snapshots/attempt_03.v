From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print list_ind_fm.
Print nd_prv.
Check Ax_D3_Exhaust.
Check Ax_D4_Beta.
Check Ax_D5_SumR.
Check Ax_D5_Prod.
Check Ax_D5_Mu.
Check Ax_S1.
Check Ax_S2.
Check Ax_S4.
Check Ax_S5_Trans.
Check Ax_S5_NormMono.
Check Ax_N2_Unit.
Check Ax_N2_Pair.
Check Ax_N2_Inl.
Check Ax_N2_Inr.
Check Ax_N2_In.
Check Ax_I1.
Check nd_eq_sym.
Check ipv_eq_trans.
Check nd_cut.
Check nd_weaken1.
Check nd_from_nil.
Check add_zero_r_prv.
Check add_succ_r_prv.
Check add_comm_prv.
Check add_assoc_prv.
Check le_add_l_prv.
Check le_add_r_prv.
Check add_le_mono_l_prv.

Definition _probe_stop : nat := _missing_probe_symbol.
