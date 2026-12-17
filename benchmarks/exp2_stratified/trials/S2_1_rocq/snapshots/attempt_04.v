From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Goal False.
  let d_fp := eval cbv delta [fp_prv] in fp_prv in
  let d_ipv := eval cbv delta [muIPV_prv] in muIPV_prv in
  let d_ev := eval cbv delta [entry_valid] in entry_valid in
  let d_mv := eval cbv delta [module_valid] in module_valid in
  let d_lifm := eval cbv delta [list_ind_fm] in list_ind_fm in
  let d_sifm := eval cbv delta [SubInd_fm] in SubInd_fm in
  let d_prims := eval cbv delta [TmFF TmTT FN1 TmZeroN1 TmSucc] in (TmFF, TmTT, FN1, TmZeroN1, TmSucc) in
  let t_ii := type of nd_iff_intro in
  let t_il := type of nd_iff_l in
  let t_ir := type of nd_iff_r in
  let t_n2h := type of nd_to_hilbert in
  let t_pa2 := type of prop_A_2_hilbert_nd_nil in
  let t_az := type of add_zero_r_prv in
  let t_as := type of add_succ_r_prv in
  let t_lal := type of le_add_l_prv in
  let t_lar := type of le_add_r_prv in
  let t_all := type of add_le_mono_l_prv in
  let t_wffm := type of wf_fm in
  let t_ht := type of has_type in
  let t_d0 := type of is_Delta0 in
  fail 0
    "FP_DEF=" d_fp
    "IPV_DEF=" d_ipv
    "EV_DEF=" d_ev
    "MV_DEF=" d_mv
    "LIFM=" d_lifm
    "SIFM=" d_sifm
    "PRIMS=" d_prims
    "II=" t_ii
    "IL=" t_il
    "IR=" t_ir
    "N2H=" t_n2h
    "PA2=" t_pa2
    "AZ=" t_az
    "AS=" t_as
    "LAL=" t_lal
    "LAR=" t_lar
    "ALL=" t_all
    "WFFM=" t_wffm
    "HT=" t_ht
    "D0=" t_d0.
Qed.
