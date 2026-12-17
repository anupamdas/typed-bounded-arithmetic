From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print kproof.
Print kthm_entry.
Check check_module_sound.
Print entry_valid.
Print fp_prv.
Print muIPV_nd.
Check ipv_to_prv.
Check prv_to_ipv.
Check nd_eq_sym.
Check ipv_eq_trans.
Check nd_cut.
Check nd_weaken1.
Check nd_from_nil.
Print TyTwo.
Print TmFF.
Print TmTT.

Check __probe_stop.
