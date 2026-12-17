From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Local Definition fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Local Definition fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Definition poly_f (x : tm) : tm := TmAdd (TmMul x x) x.

Local Definition kzero : ktm := KTmIn FN1 (KTmInl TyOne TyN1 KTmUnit).
Local Definition ksucc (n : ktm) : ktm := KTmIn FN1 (KTmInr TyOne TyN1 n).
Local Definition kone : ktm := ksucc kzero.
Local Definition ktwo : ktm := ksucc kone.
Local Definition kpoly_f (x : ktm) : ktm := KTmAdd (KTmMul x x) x.

Local Definition kp_eq_sym_closed (sig : ty) (s : ktm) (p_eq : kproof) : kproof :=
  KP_EqE (KFmEq sig (KTmVar 0) s) p_eq (KP_EqI s).

Local Definition kp_eq_trans_closed (sig : ty) (a : ktm) (p1 p2 : kproof) : kproof :=
  KP_EqE (KFmEq sig a (KTmVar 0)) p2 p1.

Local Definition k_goal_zero : kfm :=
  KFmEq TyN1 (kpoly_f kzero) kzero.

Local Definition k_prf_zero : kproof :=
  KP_EqE
    (KFmEq TyN1 (KTmAdd (KTmVar 0) kzero) kzero)
    (kp_eq_sym_closed TyN1 (KTmMul kzero kzero) (KP_Ax (KAx_N1_MulZero kzero)))
    (KP_Ax (KAx_N1_AddZero kzero)).

Local Definition k_goal_one : kfm :=
  KFmEq TyN1 (kpoly_f kone) ktwo.

Local Definition k_prf_one : kproof :=
  let p_mul_0_1 := KP_Ax (KAx_N1_MulZero kone) in
  let p_mul_1_1_step := KP_Ax (KAx_N1_MulSucc kzero kone) in
  let p_mul_1_1_to_1_plus_0 :=
    KP_EqE (KFmEq TyN1 (KTmMul kone kone) (KTmAdd kone (KTmVar 0))) p_mul_0_1 p_mul_1_1_step in
  let p_1_plus_0_step := KP_Ax (KAx_N1_AddSucc kzero kzero) in
  let p_0_plus_0 := KP_Ax (KAx_N1_AddZero kzero) in
  let p_1_plus_0 :=
    KP_EqE (KFmEq TyN1 (KTmAdd kone kzero) (ksucc (KTmVar 0))) p_0_plus_0 p_1_plus_0_step in
  let p_mul_1_1 := kp_eq_trans_closed TyN1 (KTmMul kone kone) p_mul_1_1_to_1_plus_0 p_1_plus_0 in
  let p_1_plus_1_step := KP_Ax (KAx_N1_AddSucc kzero kone) in
  let p_0_plus_1 := KP_Ax (KAx_N1_AddZero kone) in
  let p_1_plus_1 :=
    KP_EqE (KFmEq TyN1 (KTmAdd kone kone) (ksucc (KTmVar 0))) p_0_plus_1 p_1_plus_1_step in
  KP_EqE
    (KFmEq TyN1 (KTmAdd (KTmVar 0) kone) ktwo)
    (kp_eq_sym_closed TyN1 (KTmMul kone kone) p_mul_1_1)
    p_1_plus_1.

Local Definition k_goal_kpt : kfm :=
  KFmExists TyN1
    (KFmForall TyN1
      (KFmImp
        (KFmEq TyN1 (kpoly_f (KTmVar 0)) (KTmVar 2))
        (KFmEq TyN1 (kpoly_f (KTmVar 1)) (KTmVar 2)))).

Local Definition k_ex : kfm :=
  KFmExists TyN1 (KFmEq TyN1 (kpoly_f (KTmVar 0)) (KTmVar 1)).

Local Definition k_prf_kpt : kproof :=
  KP_OrE
    (KP_LEM k_ex)
    (KP_ExistsE k_goal_kpt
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

Local Definition __mod : list kthm_entry :=
  [ {| kthm_ctx := [];
       kthm_goal := k_goal_zero;
       kthm_budget := Some fp_ipv;
       kthm_proof := k_prf_zero |};
    {| kthm_ctx := [];
       kthm_goal := k_goal_one;
       kthm_budget := Some fp_ipv;
       kthm_proof := k_prf_one |};
    {| kthm_ctx := [TyN1; TyN1];
       kthm_goal := k_goal_kpt;
       kthm_budget := Some fp_pv;
       kthm_proof := k_prf_kpt |} ].

Local Lemma __mod_valid : module_valid __mod.
Proof.
  apply check_module_sound.
  vm_compute. reflexivity.
Qed.

Lemma poly_f_zero : fp_prv fp_ipv [] (FmEq TyN1 (poly_f TmZeroN1) TmZeroN1).
Proof.
  pose proof __mod_valid as [H0 _].
  exact H0.
Qed.

Lemma poly_f_one : fp_prv fp_ipv [] (FmEq TyN1 (poly_f (TmSucc TmZeroN1)) (TmSucc (TmSucc TmZeroN1))).
Proof.
  pose proof __mod_valid as [_ [H1 _]].
  exact H1.
Qed.

Lemma poly_root_kpt :
  fp_prv fp_pv [TyN1; TyN1]
    (FmExists TyN1
      (FmForall TyN1
        (FmImp
          (FmEq TyN1 (poly_f (TmVar 0)) (TmVar 2))
          (FmEq TyN1 (poly_f (TmVar 1)) (TmVar 2))))).
Proof.
  pose proof __mod_valid as [_ [_ [H2 _]]].
  exact H2.
Qed.
