From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Local Definition fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Local Definition fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Definition poly_f (x : tm) : tm := TmAdd (TmMul x x) x.

Print check_module.
Print TmZeroN1.
Print TmSucc.
Print FN1.
Print FmNot.
Print muPV_axiom.

Local Definition kpoly_f (x : ktm) : ktm := KTmAdd (KTmMul x x) x.

Local Definition k_goal : kfm :=
  KFmExists TyN1
    (KFmForall TyN1
      (KFmImp
        (KFmEq TyN1 (kpoly_f (KTmVar 0)) (KTmVar 2))
        (KFmEq TyN1 (kpoly_f (KTmVar 1)) (KTmVar 2)))).

Local Definition k_ex : kfm :=
  KFmExists TyN1 (KFmEq TyN1 (kpoly_f (KTmVar 0)) (KTmVar 1)).

Local Definition k_prf : kproof :=
  KP_OrE
    (KP_LEM k_ex)
    (KP_ExistsE k_goal
      (KP_Hyp 0)
      (KP_ExistsI TyN1
        (KFmForall TyN1
          (KFmImp
            (KFmEq TyN1 (kpoly_f (KTmVar 0)) (KTmVar 3))
            (KFmEq TyN1 (kpoly_f (KTmVar 1)) (KTmVar 3))))
        (KTmVar 0)
        (KP_ForallI TyN1
          (KP_ImpI
            (KFmEq TyN1 (kpoly_f (KTmVar 0)) (KTmVar 2))
            (KP_Hyp 1)))))
    (KP_ExistsI TyN1
      (KFmForall TyN1
        (KFmImp
          (KFmEq TyN1 (kpoly_f (KTmVar 0)) (KTmVar 2))
          (KFmEq TyN1 (kpoly_f (KTmVar 1)) (KTmVar 2))))
      (KTmVar 0)
      (KP_ForallI TyN1
        (KP_ImpI
          (KFmEq TyN1 (kpoly_f (KTmVar 0)) (KTmVar 1))
          (KP_BotE
            (KFmEq TyN1 (kpoly_f (KTmVar 1)) (KTmVar 1))
            (KP_ImpE
              (KP_Hyp 1)
              (KP_ExistsI TyN1
                (KFmEq TyN1 (kpoly_f (KTmVar 0)) (KTmVar 2))
                (KTmVar 0)
                (KP_Hyp 0))))))).

Local Definition test_mod : list kthm_entry :=
  [ {| kthm_ctx := [TyN1; TyN1];
       kthm_goal := k_goal;
       kthm_budget := Some fp_pv;
       kthm_proof := k_prf |} ].

Lemma test_mod_valid : module_valid test_mod.
Proof.
  apply check_module_sound.
  vm_compute. reflexivity.
Qed.

Lemma poly_f_zero : fp_prv fp_ipv [] (FmEq TyN1 (poly_f TmZeroN1) TmZeroN1).
Proof.
  apply ipv_to_prv.
Qed.
