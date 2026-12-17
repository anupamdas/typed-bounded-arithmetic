From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Definition zero_count_step : tm :=
  TmCase (TmVar 0)
    TmZeroN1
    (TmCase (TmFst (TmVar 0))
      (TmSucc (TmSnd (TmVar 1)))
      (TmSnd (TmVar 1))).

Definition zero_count (w : tm) : tm :=
  TmIter (FList TyTwo) TyN1 w zero_count_step w.

Fixpoint of_tm (t : tm) : ktm :=
  match t with
  | TmVar n => KTmVar n
  | TmAbsurd s r => KTmAbsurd s (of_tm r)
  | TmUnit => KTmUnit
  | TmPair a b => KTmPair (of_tm a) (of_tm b)
  | TmFst r => KTmFst (of_tm r)
  | TmSnd r => KTmSnd (of_tm r)
  | TmInl a b r => KTmInl a b (of_tm r)
  | TmInr a b r => KTmInr a b (of_tm r)
  | TmCase r u v => KTmCase (of_tm r) (of_tm u) (of_tm v)
  | TmIn F r => KTmIn F (of_tm r)
  | TmOut r => KTmOut (of_tm r)
  | TmMap G v bs => KTmMap G [] (of_tm v) (map of_tm bs)
  | TmNorm r => KTmNorm (of_tm r)
  | TmAdd m n => KTmAdd (of_tm m) (of_tm n)
  | TmMul m n => KTmMul (of_tm m) (of_tm n)
  | TmIter F s u st b => KTmIter F s (of_tm u) (of_tm st) (of_tm b)
  end.

Definition kzc (w : ktm) : ktm :=
  KTmIter (FList TyTwo) TyN1 w (of_tm zero_count_step) w.

Definition kpt_E : kfm :=
  KFmExists TyW2 (KFmEq TyN1 (kzc (KTmVar 0)) (KTmVar 1)).

Definition kpt_body_y : kfm :=
  KFmForall TyW2
    (KFmImp
      (KFmEq TyN1 (kzc (KTmVar 0)) (KTmVar 2))
      (KFmEq TyN1 (kzc (KTmVar 1)) (KTmVar 2))).

Definition kpt_body_y_shifted : kfm :=
  KFmForall TyW2
    (KFmImp
      (KFmEq TyN1 (kzc (KTmVar 0)) (KTmVar 3))
      (KFmEq TyN1 (kzc (KTmVar 1)) (KTmVar 3))).

Definition kpt_goal : kfm := KFmExists TyW2 kpt_body_y.

Definition kpt_proof : kproof :=
  KP_OrE
    (KP_LEM kpt_E)
    (KP_ExistsE kpt_goal (KP_Hyp 0)
      (KP_ExistsI TyW2 kpt_body_y_shifted (KTmVar 0)
        (KP_ForallI TyW2
          (KP_ImpI (KFmEq TyN1 (kzc (KTmVar 0)) (KTmVar 2))
            (KP_Hyp 1)))))
    (KP_ExistsI TyW2 kpt_body_y (KTmVar 1)
      (KP_ForallI TyW2
        (KP_ImpI (KFmEq TyN1 (kzc (KTmVar 0)) (KTmVar 1))
          (KP_BotE (KFmEq TyN1 (kzc (KTmVar 2)) (KTmVar 1))
            (KP_ImpE
              (KP_Hyp 1)
              (KP_ExistsI TyW2 (KFmEq TyN1 (kzc (KTmVar 0)) (KTmVar 2)) (KTmVar 0)
                (KP_Hyp 0))))))).

Definition kpt_entry : kthm_entry :=
  {| kthm_ctx := [TyN1; TyW2];
     kthm_goal := kpt_goal;
     kthm_budget := Some __fp_pv;
     kthm_proof := kpt_proof |}.

Lemma kpt_module_ok : module_valid [kpt_entry].
Proof.
  apply check_module_sound.
  vm_compute. reflexivity.
Qed.

Definition zero_count_hit_kpt :
  fp_prv __fp_pv [TyN1; TyW2]
    (FmExists TyW2
      (FmForall TyW2
        (FmImp
          (FmEq TyN1 (zero_count (TmVar 0)) (TmVar 2))
          (FmEq TyN1 (zero_count (TmVar 1)) (TmVar 2))))).
Proof.
  exact (proj1 kpt_module_ok).
Qed.

Search TyTwo.
Search (muIPV_nd _ _ (FmSub TyN1 TyN1 _ _)).
Search (muIPV_prv _ (FmSub TyN1 TyN1 _ _)).
Search (muIPV_nd _ _ (FmEq _ (TmCase _ _ _) _)).

Definition zero_count_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 (zero_count (TmNil TyTwo)) TmZeroN1).
Proof.
  exact I.
Qed.
