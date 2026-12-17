From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Goal False.
  let d_cm := eval cbv delta [check_module] in check_module in
  let d_mvg := eval cbv delta [module_valid_go] in module_valid_go in
  let d_lisf := eval cbv delta [list_ind_step_fm] in list_ind_step_fm in
  let d_iha := eval cbv delta [ind_hyp_ante] in ind_hyp_ante in
  let d_ekfm := eval cbv delta [erase_kfm] in erase_kfm in
  let t_kctx := type of kthm_ctx in
  let t_kgoal := type of kthm_goal in
  let t_acomm := type of add_comm_prv in
  let t_aassoc := type of add_assoc_prv in
  let t_n1p := type of n1_ind_prv in
  let t_n1a := type of n1_ind_apply in
  fail 0
    "CM=" d_cm
    "MVG=" d_mvg
    "LISF=" d_lisf
    "IHA=" d_iha
    "EKFM=" d_ekfm
    "KCTX=" t_kctx
    "KGOAL=" t_kgoal
    "ACOMM=" t_acomm
    "AASSOC=" t_aassoc
    "N1P=" t_n1p
    "N1A=" t_n1a.
Qed.
