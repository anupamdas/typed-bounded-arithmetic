From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print muIPV_nd.
Print muPV_axiom.
Print hilbert_prv.
Print kthm_entry.
Print ktm.
Print kfm.
Print kproof.
Print kaxiom.
Print module_valid.
Print entry_valid.
Print check_module_sound.
Print fp_prv.

Search "bnot".
Search "band".
Search "bor".
Search TySum.
Search TyTwo.
Search TmCase.
Search TmUnit.
Search muIPV_nd.
Search muIPV_prv.

Definition _probe : False := (
  @muIPV_nd, @muIPV_prv, @check_module_sound, @entry_valid,
  @nd_eq_sym, @ipv_eq_trans, @nd_cut, @nd_weaken1, @nd_from_nil,
  @prv_to_ipv, @ipv_to_prv, @tm_shift, @tm_subst, @scons
).
