From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Check Ax_S1.
Check Ax_S2.
Check Ax_S3_L.
Check Ax_S3_R.
Check Ax_S4.
Check Ax_S5_Trans.
Check Ax_S5_NormMono.
Check Ax_N1_AddZero.
Check Ax_N1_AddSucc.
Check Ax_N1_MulZero.
Check Ax_N1_MulSucc.
Check Ax_N2_Unit.
Check Ax_N2_Pair.
Check Ax_N2_Inl.
Check Ax_N2_Inr.
Check Ax_N2_In.
Check Ax_D5_Var.
Check Ax_D5_One.
Check Ax_D5_Prod.
Check Ax_D5_SumL.
Check Ax_D5_SumR.
Check Ax_D5_Mu.
Check le_add_l_prv.
Check le_add_r_prv.
Check add_le_mono_l_prv.
Check add_le_mono_r_prv.
Check lemma_3_8_b_list_ind.
Check gen_list_ind_nd.
Search TmIter.
Search TmMap.

Definition __probe_stop : False := I.
