From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print fp_prv.
Print muIPV_nd.
Print hilbert_prv.
Print muPV_axiom.
Print muSi2_sub_axiom.
Print FmBExistsPrec.
Print FmPrec.
Print TmZeroN1.
Print TmSucc.
Search "mul".
Search "sub_".
Search "le_".
Search "norm_".
Search "succ".

Definition __probe : True :=
  ( @fp_prv,
    @muIPV_prv,
    @muIPV_nd,
    @hilbert_prv,
    @muPV_axiom,
    @muSi2_sub_axiom,
    @Ax_Si2Sub_Ind,
    @is_SigmaPrec,
    @H_LEM,
    @ND_LEM,
    @hilbert_lift_ax,
    @prv_to_ipv,
    @ipv_to_prv,
    @nd_to_hilbert,
    @prop_A_2_hilbert_nd_nil,
    @nd_eq_sym,
    @ipv_eq_trans,
    @nd_cut,
    @nd_weaken1,
    @nd_from_nil,
    @sub_refl_nd,
    @sub_refl_gen_nd,
    @n1_ind_prv,
    @n1_ind_apply,
    @add_zero_r_prv,
    @add_succ_r_prv,
    @add_comm_prv,
    @add_assoc_prv,
    @le_add_l_prv,
    @le_add_r_prv,
    @add_le_mono_l_prv,
    @add_le_mono_r_prv,
    @norm_ZeroN1_eq_Nil_nd,
    @norm_Succ_eq_nd
  ).
