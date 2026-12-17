From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print wf_fm.
Print is_Delta0.
Print is_SigmaPrec.
Search (muSi2_prv _ _ _).
Search (muPV_axiom Intuitionistic _ _ -> _).
Search (nd_prv Intuitionistic _ _ _ _ -> nd_prv Classical _ _ _ _).
Search "cl_ax_".
Search "SubInd".
Check @Ax_S1.
Check @Ax_S4.
Check @check_module_sound.
Check @entry_valid.

Definition __probe : True := 0.
