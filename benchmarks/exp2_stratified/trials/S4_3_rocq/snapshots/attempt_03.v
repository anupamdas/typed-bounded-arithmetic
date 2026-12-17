From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print muSi2_axiom.
Print ind_hyp_ante.
Print nd_prv.
Check @prv_to_ipv.
Check @ipv_to_prv.
Check @nd_to_hilbert.
Check @prop_A_2_hilbert_nd_nil.
Check @hilbert_lift_ax.
Check @nd_eq_sym.
Check @ipv_eq_trans.
Check @nd_cut.
Check @nd_weaken1.
Check @nd_from_nil.
Check @sub_refl_nd.
Check @sub_refl_gen_nd.
Check @n1_ind_prv.
Check @n1_ind_apply.
Check @le_add_l_prv.
Check @le_add_r_prv.
Check @add_le_mono_l_prv.
Check @add_le_mono_r_prv.
Check @norm_ZeroN1_eq_Nil_nd.
Check @norm_Succ_eq_nd.
Check @Ax_N1_MulZero.
Check @Ax_N1_MulSucc.
Search TmMul.
Search TmZeroN1 FmSub.
Search TmSucc FmSub.

Definition __probe : True := 0.
