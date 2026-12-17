From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Goal False.
  let d_flist := eval cbv delta [FList] in FList in
  let d_nil := eval cbv delta [TmNil] in TmNil in
  let d_cons := eval cbv delta [TmCons] in TmCons in
  let d_isc := eval cbv delta [iter_step_cand] in iter_step_cand in
  let t_fp := type of fp_prv in
  let t_ipv := type of muIPV_prv in
  let t_nd := type of muIPV_nd in
  let t_p2i := type of prv_to_ipv in
  let t_i2p := type of ipv_to_prv in
  let t_sym := type of nd_eq_sym in
  let t_trans := type of ipv_eq_trans in
  let t_cut := type of nd_cut in
  let t_weak := type of nd_weaken1 in
  let t_fnil := type of nd_from_nil in
  let t_srefl := type of sub_refl_nd in
  let t_sgen := type of sub_refl_gen_nd in
  let t_lind := type of lemma_3_8_b_list_ind in
  let t_glind := type of gen_list_ind_nd in
  let t_nz := type of norm_ZeroN1_eq_Nil_nd in
  let t_ns := type of norm_Succ_eq_nd in
  let t_nc := type of norm_Cons_eq_nd in
  let t_le_r := type of add_le_mono_r_prv in
  let t_cms := type of check_module_sound in
  let t_ev := type of entry_valid in
  fail 0
    "FLIST=" d_flist
    "NIL=" d_nil
    "CONS=" d_cons
    "ISC=" d_isc
    "FP=" t_fp
    "IPV=" t_ipv
    "ND=" t_nd
    "P2I=" t_p2i
    "I2P=" t_i2p
    "SYM=" t_sym
    "TRANS=" t_trans
    "CUT=" t_cut
    "WEAK=" t_weak
    "FNIL=" t_fnil
    "SREFL=" t_srefl
    "SGEN=" t_sgen
    "LIND=" t_lind
    "GLIND=" t_glind
    "NZ=" t_nz
    "NS=" t_ns
    "NC=" t_nc
    "LER=" t_le_r
    "CMS=" t_cms
    "EV=" t_ev.
Abort.
