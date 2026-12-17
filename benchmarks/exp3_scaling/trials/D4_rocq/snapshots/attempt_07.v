From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 160.
About ND_EqI.
About ND_EqE.
About ND_WeakHyp.
About Ax_D5_One.
About Ax_D5_Prod.
About Ax_D5_SumL.
About Ax_D5_SumR.
About Ax_D5_Mu.
About Ax_S1.
About Ax_S2.
About Ax_S3_L.
About Ax_S3_R.
About Ax_S4.
About Ax_S5_Trans.
About Ax_S5_NormMono.
Print FN1.
Print FList.
Print TmZeroN1.
Print TmSucc.
Print TmNil.
Print TmCons.
Print FmBForallSub.
Print scons.
Print tm_shift.
Definition __probe_fail : nat := true.
