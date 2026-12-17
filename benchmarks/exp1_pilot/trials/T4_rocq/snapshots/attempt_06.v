From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Check ND_ExistsI.
Check ND_ExistsE.
Check ND_EqI.
Check ND_EqE.
Check ND_WeakHyp.
Check H_ExistsIntro.
Print ind_hyp_ante.
Print FmBForallSub.
Print n1_ind_step_fm.
Print list_ind_step_fm.
Print is_SigmaPrecPos.
Check Ax_D5_One.
Check Ax_D5_Prod.
Check Ax_D5_SumL.
Check Ax_D5_SumR.
Check Ax_D5_Var.

Definition _probe_fail : False := I.
