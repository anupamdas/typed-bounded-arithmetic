From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print FmStrictSub.
Check @ND_ForallI.
Check @ND_ForallE.
Check @ND_ExistsI.
Check @ND_ExistsE.
Check @ND_EqI.
Check @ND_EqE.
Check @ND_LEM.
Check @ND_WeakHyp.
Search (hilbert_prv Intuitionistic _ _ _ -> hilbert_prv Classical _ _ _).
Search (muSi2_axiom _ _ _ -> wf_fm _ _).
Search (muPV_axiom _ _ _ -> wf_fm _ _).
Check @n1_ind_prv.
Check @n1_ind_apply.
Check @sub_refl_nd.
Check @sub_refl_gen_nd.
Check @nd_eq_sym.
Check @ipv_eq_trans.
Check @nd_cut.
Check @nd_weaken1.
Check @nd_from_nil.
Search (hilbert_prv _ _ _ (FmEq _ (TmMul _ _) _)).

Definition __probe : True := 0.
