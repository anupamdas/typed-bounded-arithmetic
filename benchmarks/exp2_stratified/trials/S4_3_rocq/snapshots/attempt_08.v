From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print is_SigmaPrec.
Print has_type.
Search (muIPV_prv _ _ -> muPV_prv _ _).
Search (muIPV_prv _ _ -> muSi2_prv _ _ _).
Search (muSi2_prv _ _ _).
Search (nd_prv Classical _ _ _ (FmSub TyN1 TyN1 _ _)).
Search (nd_prv Classical _ _ _ (FmEq TyN1 _ _)).
Check @Ax_S2.
Check @Ax_S3_L.
Check @Ax_S3_R.
Check @Ax_D3_Disj.

Definition __probe : True := 0.
