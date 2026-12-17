From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition bor (a b : tm) : tm := TmCase a (tm_shift b) TmTT.

Definition bxor (a b : tm) : tm :=
  TmCase a (tm_shift b) (bnot (tm_shift b)).

Definition maj3 (a b c : tm) : tm :=
  TmCase a (band (tm_shift b) (tm_shift c)) (bor (tm_shift b) (tm_shift c)).

Definition KTmFF : ktm := KTmInl TyOne TyOne KTmUnit.
Definition KTmTT : ktm := KTmInr TyOne TyOne KTmUnit.

Definition ren_lift (r : nat -> nat) (n : nat) : nat :=
  match n with
  | 0 => 0
  | S k => S (r k)
  end.

Fixpoint ktm_ren (r : nat -> nat) (t : ktm) : ktm :=
  match t with
  | KTmVar x => KTmVar (r x)
  | KTmAbsurd s u => KTmAbsurd s (ktm_ren r u)
  | KTmUnit => KTmUnit
  | KTmPair a b => KTmPair (ktm_ren r a) (ktm_ren r b)
  | KTmFst u => KTmFst (ktm_ren r u)
  | KTmSnd u => KTmSnd (ktm_ren r u)
  | KTmInl s1 s2 u => KTmInl s1 s2 (ktm_ren r u)
  | KTmInr s1 s2 u => KTmInr s1 s2 (ktm_ren r u)
  | KTmCase c u v => KTmCase (ktm_ren r c) (ktm_ren (ren_lift r) u) (ktm_ren (ren_lift r) v)
  | KTmIn F u => KTmIn F (ktm_ren r u)
  | KTmOut u => KTmOut (ktm_ren r u)
  | KTmMap G0 tys v bs => KTmMap G0 tys (ktm_ren r v) (map (ktm_ren (ren_lift r)) bs)
  | KTmNorm u => KTmNorm (ktm_ren r u)
  | KTmAdd m n => KTmAdd (ktm_ren r m) (ktm_ren r n)
  | KTmMul m n => KTmMul (ktm_ren r m) (ktm_ren r n)
  | KTmIter F sig u step b =>
      KTmIter F sig (ktm_ren r u) (ktm_ren (ren_lift r) step) (ktm_ren r b)
  end.

Definition ktm_shift (t : ktm) : ktm := ktm_ren S t.

Fixpoint ktm_subst (s : nat -> ktm) (t : ktm) : ktm :=
  let s' := fun n => match n with 0 => KTmVar 0 | S k => ktm_shift (s k) end in
  match t with
  | KTmVar x => s x
  | KTmAbsurd ty0 u => KTmAbsurd ty0 (ktm_subst s u)
  | KTmUnit => KTmUnit
  | KTmPair a b => KTmPair (ktm_subst s a) (ktm_subst s b)
  | KTmFst u => KTmFst (ktm_subst s u)
  | KTmSnd u => KTmSnd (ktm_subst s u)
  | KTmInl s1 s2 u => KTmInl s1 s2 (ktm_subst s u)
  | KTmInr s1 s2 u => KTmInr s1 s2 (ktm_subst s u)
  | KTmCase c u v => KTmCase (ktm_subst s c) (ktm_subst s' u) (ktm_subst s' v)
  | KTmIn F u => KTmIn F (ktm_subst s u)
  | KTmOut u => KTmOut (ktm_subst s u)
  | KTmMap G0 tys v bs => KTmMap G0 tys (ktm_subst s v) (map (ktm_subst s') bs)
  | KTmNorm u => KTmNorm (ktm_subst s u)
  | KTmAdd m n => KTmAdd (ktm_subst s m) (ktm_subst s n)
  | KTmMul m n => KTmMul (ktm_subst s m) (ktm_subst s n)
  | KTmIter F sig u step b => KTmIter F sig (ktm_subst s u) (ktm_subst s' step) (ktm_subst s b)
  end.

Definition ktm_subst0 (arg body : ktm) : ktm :=
  ktm_subst (fun n => match n with 0 => arg | S k => KTmVar k end) body.

Fixpoint kfm_ren (r : nat -> nat) (phi : kfm) : kfm :=
  match phi with
  | KFmBot => KFmBot
  | KFmTop => KFmTop
  | KFmEq sig s t => KFmEq sig (ktm_ren r s) (ktm_ren r t)
  | KFmSub sig tau s t => KFmSub sig tau (ktm_ren r s) (ktm_ren r t)
  | KFmAnd a b => KFmAnd (kfm_ren r a) (kfm_ren r b)
  | KFmOr a b => KFmOr (kfm_ren r a) (kfm_ren r b)
  | KFmImp a b => KFmImp (kfm_ren r a) (kfm_ren r b)
  | KFmForall sig a => KFmForall sig (kfm_ren (ren_lift r) a)
  | KFmExists sig a => KFmExists sig (kfm_ren (ren_lift r) a)
  end.

Fixpoint kfm_subst (s : nat -> ktm) (phi : kfm) : kfm :=
  let s' := fun n => match n with 0 => KTmVar 0 | S k => ktm_shift (s k) end in
  match phi with
  | KFmBot => KFmBot
  | KFmTop => KFmTop
  | KFmEq sig a b => KFmEq sig (ktm_subst s a) (ktm_subst s b)
  | KFmSub sig tau a b => KFmSub sig tau (ktm_subst s a) (ktm_subst s b)
  | KFmAnd a b => KFmAnd (kfm_subst s a) (kfm_subst s b)
  | KFmOr a b => KFmOr (kfm_subst s a) (kfm_subst s b)
  | KFmImp a b => KFmImp (kfm_subst s a) (kfm_subst s b)
  | KFmForall sig a => KFmForall sig (kfm_subst s' a)
  | KFmExists sig a => KFmExists sig (kfm_subst s' a)
  end.

Definition kfm_subst0 (arg : ktm) (phi : kfm) : kfm :=
  kfm_subst (fun n => match n with 0 => arg | S k => KTmVar k end) phi.

Definition kbnot (x : ktm) : ktm := KTmCase x KTmTT KTmFF.
Definition kband (a b : ktm) : ktm := KTmCase a KTmFF (ktm_shift b).
Definition kbor (a b : ktm) : ktm := KTmCase a (ktm_shift b) KTmTT.
Definition kbxor (a b : ktm) : ktm := KTmCase a (ktm_shift b) (kbnot (ktm_shift b)).
Definition kmaj3 (a b c : ktm) : ktm :=
  KTmCase a (kband (ktm_shift b) (ktm_shift c)) (kbor (ktm_shift b) (ktm_shift c)).

Definition kp_sym (sig : ty) (s : ktm) (p_eq : kproof) : kproof :=
  KP_EqE (KFmEq sig (KTmVar 0) (ktm_shift s)) p_eq (KP_EqI s).

Definition kp_trans (sig : ty) (s : ktm) (p_st p_tu : kproof) : kproof :=
  KP_EqE (KFmEq sig (ktm_shift s) (KTmVar 0)) p_tu p_st.

Definition kp_cong (sig rho : ty) (ctx_term s : ktm) (p_eq : kproof) : kproof :=
  let lhs := ktm_subst0 s ctx_term in
  KP_EqE (KFmEq rho (ktm_shift lhs) ctx_term) p_eq (KP_EqI lhs).

Fixpoint norm_two (fuel : nat) (t : ktm) : option (bool * kproof) :=
  match fuel with
  | 0 => None
  | S fuel' =>
      match t with
      | KTmInl TyOne TyOne KTmUnit => Some (false, KP_EqI KTmFF)
      | KTmInr TyOne TyOne KTmUnit => Some (true, KP_EqI KTmTT)
      | KTmCase c u v =>
          match norm_two fuel' c with
          | Some (bc, pf_c) =>
              let shift_under := ktm_ren (fun n => match n with 0 => 0 | S k => S (S k) end) in
              let ctx_case := KTmCase (KTmVar 0) (shift_under u) (shift_under v) in
              let pf1 := kp_cong TyTwo TyTwo ctx_case c pf_c in
              let pf2 :=
                if bc then KP_Ax (KAx_D3_BetaR TyOne KTmUnit u v)
                else KP_Ax (KAx_D3_BetaL TyOne KTmUnit u v) in
              let body := ktm_subst0 KTmUnit (if bc then v else u) in
              match norm_two fuel' body with
              | Some (bres, pf3) =>
                  let mid := KTmCase (if bc then KTmTT else KTmFF) u v in
                  Some (bres, kp_trans TyTwo t pf1 (kp_trans TyTwo mid pf2 pf3))
              | None => None
              end
          | None => None
          end
      | _ => None
      end
  end.

Definition prove_ground_two_eq (goal : kfm) : option kproof :=
  match goal with
  | KFmEq TyTwo lhs rhs =>
      match norm_two 60 lhs, norm_two 60 rhs with
      | Some (b1, pf1), Some (b2, pf2) =>
          if Bool.eqb b1 b2 then
            Some (kp_trans TyTwo lhs pf1 (kp_sym TyTwo rhs pf2))
          else None
      | _, _ => None
      end
  | _ => None
  end.

Definition abs_ren (i n : nat) : nat :=
  if Nat.eqb n i then 0 else S n.

Fixpoint prove_two_cases (rem idx : nat) (goal : kfm) : option kproof :=
  match rem with
  | 0 => prove_ground_two_eq goal
  | S rem' =>
      let abs_g := kfm_ren (abs_ren idx) goal in
      let g_ff := kfm_subst0 KTmFF abs_g in
      let g_tt := kfm_subst0 KTmTT abs_g in
      match prove_two_cases rem' (S idx) g_ff,
            prove_two_cases rem' (S idx) g_tt with
      | Some pf_ff, Some pf_tt =>
          let branch_ff := KP_EqE abs_g (kp_sym TyTwo (KTmVar idx) (KP_Hyp 0)) pf_ff in
          let branch_tt := KP_EqE abs_g (kp_sym TyTwo (KTmVar idx) (KP_Hyp 0)) pf_tt in
          Some (KP_OrE (KP_Lemma 0 [KTmVar idx]) branch_ff branch_tt)
      | _, _ => None
      end
  end.

Definition unwrap_proof (opt : option kproof) : kproof :=
  match opt with
  | Some p => p
  | None => KP_TopI
  end.

Definition two_exhaust_goal : kfm :=
  KFmOr (KFmEq TyTwo (KTmVar 0) KTmFF) (KFmEq TyTwo (KTmVar 0) KTmTT).

Definition two_exhaust_proof : kproof :=
  let goal_shifted := KFmOr (KFmEq TyTwo (KTmVar 1) KTmFF) (KFmEq TyTwo (KTmVar 1) KTmTT) in
  let p_one := KP_Ax (KAx_D1_One (KTmVar 0)) in
  let p_l :=
    KP_ExistsE two_exhaust_goal (KP_Hyp 0)
      (KP_OrI1
         (KP_EqE (KFmEq TyTwo (KTmVar 2) (KTmInl TyOne TyOne (KTmVar 0))) p_one (KP_AndE2 (KP_Hyp 0)))
         (KFmEq TyTwo (KTmVar 1) KTmTT)) in
  let p_r :=
    KP_ExistsE two_exhaust_goal (KP_Hyp 0)
      (KP_OrI2
         (KFmEq TyTwo (KTmVar 1) KTmFF)
         (KP_EqE (KFmEq TyTwo (KTmVar 2) (KTmInr TyOne TyOne (KTmVar 0))) p_one (KP_AndE2 (KP_Hyp 0)))) in
  KP_OrE (KP_Ax (KAx_D3_Exhaust (KTmVar 0))) p_l p_r.

Definition e_two_exhaust : kthm_entry :=
  {| kthm_ctx := [TyTwo];
     kthm_goal := two_exhaust_goal;
     kthm_budget := Some fp_base;
     kthm_proof := two_exhaust_proof |}.

Definition e_bxor_spec : kthm_entry :=
  let g1 := KFmEq TyTwo (kbxor KTmFF KTmFF) KTmFF in
  let g2 := KFmEq TyTwo (kbxor KTmFF KTmTT) KTmTT in
  let g3 := KFmEq TyTwo (kbxor KTmTT KTmFF) KTmTT in
  let g4 := KFmEq TyTwo (kbxor KTmTT KTmTT) KTmFF in
  {| kthm_ctx := [];
     kthm_goal := KFmAnd g1 (KFmAnd g2 (KFmAnd g3 g4));
     kthm_budget := Some fp_base;
     kthm_proof :=
       KP_AndI (unwrap_proof (prove_ground_two_eq g1))
         (KP_AndI (unwrap_proof (prove_ground_two_eq g2))
           (KP_AndI (unwrap_proof (prove_ground_two_eq g3))
             (unwrap_proof (prove_ground_two_eq g4)))) |}.

Definition e_maj3_spec : kthm_entry :=
  let u := kband (ktm_shift (KTmVar 0)) (ktm_shift (KTmVar 1)) in
  let v := kbor (ktm_shift (KTmVar 0)) (ktm_shift (KTmVar 1)) in
  {| kthm_ctx := [TyTwo; TyTwo];
     kthm_goal :=
       KFmAnd
         (KFmEq TyTwo (kmaj3 KTmFF (KTmVar 0) (KTmVar 1)) (kband (KTmVar 0) (KTmVar 1)))
         (KFmEq TyTwo (kmaj3 KTmTT (KTmVar 0) (KTmVar 1)) (kbor (KTmVar 0) (KTmVar 1)));
     kthm_budget := Some fp_base;
     kthm_proof :=
       KP_AndI
         (KP_Ax (KAx_D3_BetaL TyOne KTmUnit u v))
         (KP_Ax (KAx_D3_BetaR TyOne KTmUnit u v)) |}.

Definition e_bxor_cancel_l : kthm_entry :=
  let g := KFmEq TyTwo (kbxor (KTmVar 0) (kbxor (KTmVar 0) (KTmVar 1))) (KTmVar 1) in
  {| kthm_ctx := [TyTwo; TyTwo];
     kthm_goal := g;
     kthm_budget := Some fp_base;
     kthm_proof := unwrap_proof (prove_two_cases 2 0 g) |}.

Definition e_maj3_demorgan : kthm_entry :=
  let g :=
    KFmEq TyTwo
      (kmaj3 (kbnot (KTmVar 0)) (kbnot (KTmVar 1)) (kbnot (KTmVar 2)))
      (kbnot (kmaj3 (KTmVar 0) (KTmVar 1) (KTmVar 2))) in
  {| kthm_ctx := [TyTwo; TyTwo; TyTwo];
     kthm_goal := g;
     kthm_budget := Some fp_base;
     kthm_proof := unwrap_proof (prove_two_cases 3 0 g) |}.

Definition all_entries : list kthm_entry :=
  [e_two_exhaust; e_bxor_spec; e_maj3_spec; e_bxor_cancel_l; e_maj3_demorgan].

Lemma all_entries_valid : module_valid all_entries.
Proof.
  apply check_module_sound.
  vm_compute. reflexivity.
Qed.

Theorem bxor_spec :
  muIPV_prv []
    (FmAnd (FmEq TyTwo (bxor TmFF TmFF) TmFF)
      (FmAnd (FmEq TyTwo (bxor TmFF TmTT) TmTT)
        (FmAnd (FmEq TyTwo (bxor TmTT TmFF) TmTT)
               (FmEq TyTwo (bxor TmTT TmTT) TmFF)))).
Proof.
  pose proof all_entries_valid as H.
  cbv [all_entries module_valid module_valid_go entry_valid kthm_budget kthm_ctx kthm_goal fp_prv kfp_mode kfp_tier norm_tier fp_base] in H.
  destruct H as [_ [H _]].
  assert (Heq : erase_kfm (kthm_goal e_bxor_spec) =
    FmAnd (FmEq TyTwo (bxor TmFF TmFF) TmFF)
      (FmAnd (FmEq TyTwo (bxor TmFF TmTT) TmTT)
        (FmAnd (FmEq TyTwo (bxor TmTT TmFF) TmTT)
               (FmEq TyTwo (bxor TmTT TmTT) TmFF)))) by (vm_compute; reflexivity).
  rewrite <- Heq. exact H.
Qed.

Theorem maj3_spec :
  muIPV_prv [TyTwo; TyTwo]
    (FmAnd (FmEq TyTwo (maj3 TmFF (TmVar 0) (TmVar 1)) (band (TmVar 0) (TmVar 1)))
           (FmEq TyTwo (maj3 TmTT (TmVar 0) (TmVar 1)) (bor (TmVar 0) (TmVar 1)))).
Proof.
  pose proof all_entries_valid as H.
  cbv [all_entries module_valid module_valid_go entry_valid kthm_budget kthm_ctx kthm_goal fp_prv kfp_mode kfp_tier norm_tier fp_base] in H.
  destruct H as [_ [_ [H _]]].
  assert (Heq : erase_kfm (kthm_goal e_maj3_spec) =
    FmAnd (FmEq TyTwo (maj3 TmFF (TmVar 0) (TmVar 1)) (band (TmVar 0) (TmVar 1)))
           (FmEq TyTwo (maj3 TmTT (TmVar 0) (TmVar 1)) (bor (TmVar 0) (TmVar 1)))) by (vm_compute; reflexivity).
  rewrite <- Heq. exact H.
Qed.

Theorem bxor_cancel_l :
  muIPV_prv [TyTwo; TyTwo]
    (FmEq TyTwo (bxor (TmVar 0) (bxor (TmVar 0) (TmVar 1))) (TmVar 1)).
Proof.
  pose proof all_entries_valid as H.
  cbv [all_entries module_valid module_valid_go entry_valid kthm_budget kthm_ctx kthm_goal fp_prv kfp_mode kfp_tier norm_tier fp_base] in H.
  destruct H as [_ [_ [_ [H _]]]].
  assert (Heq : erase_kfm (kthm_goal e_bxor_cancel_l) =
    FmEq TyTwo (bxor (TmVar 0) (bxor (TmVar 0) (TmVar 1))) (TmVar 1)) by (vm_compute; reflexivity).
  rewrite <- Heq. exact H.
Qed.

Theorem maj3_demorgan :
  muIPV_prv [TyTwo; TyTwo; TyTwo]
    (FmEq TyTwo
      (maj3 (bnot (TmVar 0)) (bnot (TmVar 1)) (bnot (TmVar 2)))
      (bnot (maj3 (TmVar 0) (TmVar 1) (TmVar 2)))).
Proof.
  pose proof all_entries_valid as H.
  cbv [all_entries module_valid module_valid_go entry_valid kthm_budget kthm_ctx kthm_goal fp_prv kfp_mode kfp_tier norm_tier fp_base] in H.
  destruct H as [_ [_ [_ [_ [H _]]]]].
  assert (Heq : erase_kfm (kthm_goal e_maj3_demorgan) =
    FmEq TyTwo
      (maj3 (bnot (TmVar 0)) (bnot (TmVar 1)) (bnot (TmVar 2)))
      (bnot (maj3 (TmVar 0) (TmVar 1) (TmVar 2)))) by (vm_compute; reflexivity).
  rewrite <- Heq. exact H.
Qed.
