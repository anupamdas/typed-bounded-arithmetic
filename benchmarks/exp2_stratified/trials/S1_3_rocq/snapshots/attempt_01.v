From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition cond_swap (flag p : tm) : tm :=
  TmCase flag (tm_shift p) (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))).

Lemma cond_swap_subst_ok (f p : tm) :
  tm_subst (scons f (scons p TmVar)) (cond_swap (TmVar 0) (TmVar 1)) = cond_swap f p.
Proof. reflexivity. Qed.

Print fp_prv.
Print muIPV_prv.
Print muIPV_nd.
Print muPV_axiom.
Print hilbert_prv.
Print kthm_entry.
Print ktm.
Print kfm.
Print kproof.
Print kaxiom.
About check_module_sound.
About entry_valid.
About module_valid.
About ipv_to_prv.
About prv_to_ipv.
About add_comm_prv.
About sub_refl_nd.
About sub_refl_gen_nd.
About nd_eq_sym.
About ipv_eq_trans.
About nd_cut.
About nd_weaken1.
About nd_from_nil.

Definition cond_swap_ff :
  fp_prv __fp_ipv [TyProd TyN1 TyN1]
    (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (TmVar 0)) (TmVar 0)).
Proof.
  unfold fp_prv.
  apply ipv_to_prv.
  exact I.
Qed.
