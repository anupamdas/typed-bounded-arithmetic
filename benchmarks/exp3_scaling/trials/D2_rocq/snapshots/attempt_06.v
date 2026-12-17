From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print FmBExistsSub.
Print FmGuardEq.
Check Ax_S1.
Check Ax_S2.
Check Ax_S3_L.
Check Ax_S3_R.
Check Ax_S4.
Check Ax_N1_AddZero.
Check Ax_N1_AddSucc.
Check Ax_D1_One.
Check sub_refl_gen_nd.
Search TmSucc FmSub.
Search TmZeroN1 FmSub.
Search TmAdd FmSub.

Definition _probe_stop : nat := _missing_probe_symbol.
