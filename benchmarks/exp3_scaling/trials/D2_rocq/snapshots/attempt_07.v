From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print has_type.
Print wf_fm.
Print is_Delta0.
Print has_type_branches.
Print unfold_mu.
Print ty_inst.
Check nd_iff_intro.
Check nd_iff_l.
Check nd_iff_r.
Check sub_refl_gen_nd.

Definition _probe_stop : nat := _missing_probe_symbol.
