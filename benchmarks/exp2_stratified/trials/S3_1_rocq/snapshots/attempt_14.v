From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

About ND_ForallE.
About ND_ExistsE.
About Ax_S5_NormMono.
About Ax_D4_Eta.
About Ax_D4_Beta.
About Ax_S3_R.
About FmGuardEq.
About muPV_axiom_wf.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).

Definition zero_count_step : tm :=
  TmCase (TmVar 0)
    TmZeroN1
    (TmCase (TmFst (TmVar 0))
      (TmSucc (TmSnd (TmVar 1)))
      (TmSnd (TmVar 1))).

Definition zero_count (w : tm) : tm :=
  TmIter (FList TyTwo) TyN1 w zero_count_step w.

Definition zc_B (b w : tm) : tm :=
  TmIter (FList TyTwo) TyN1 w zero_count_step b.

Lemma zero_count_subst_ok :
  forall sigma w, tm_subst sigma (zero_count w) = zero_count (tm_subst sigma w).
Proof.
  intros sigma w. reflexivity.
Qed.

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

Fixpoint ktm_ren (f : nat -> nat) (t : ktm) : ktm :=
  match t with
  | KTmVar n => KTmVar (f n)
  | KTmAbsurd s r => KTmAbsurd s (ktm_ren f r)
  | KTmUnit => KTmUnit
  | KTmPair a b => KTmPair (ktm_ren f a) (ktm_ren f b)
  | KTmFst r => KTmFst (ktm_ren f r)
  | KTmSnd r => KTmSnd (ktm_ren f r)
  | KTmInl a b r => KTmInl a b (ktm_ren f r)
  | KTmInr a b r => KTmInr a b (ktm_ren f r)
  | KTmCase r u v => KTmCase (ktm_ren f r) (ktm_ren (up_ren f) u) (ktm_ren (up_ren f) v)
  | KTmIn F r => KTmIn F (ktm_ren f r)
  | KTmOut r => KTmOut (ktm_ren f r)
  | KTmMap F alphas v bs =>
      KTmMap F alphas (ktm_ren f v) (map (ktm_ren (Nat.iter (length alphas) up_ren f)) bs)
  | KTmNorm r => KTmNorm (ktm_ren f r)
  | KTmAdd m n => KTmAdd (ktm_ren f m) (ktm_ren f n)
  | KTmMul m n => KTmMul (ktm_ren f m) (ktm_ren f n)
  | KTmIter F sig u st b =>
      KTmIter F sig (ktm_ren f u) (ktm_ren (up_ren f) st) (ktm_ren f b)
  end.

Definition ktm_shift (t : ktm) : ktm := ktm_ren S t.

Definition kzc (w : ktm) : ktm :=
  KTmIter (FList TyTwo) TyN1 w (of_tm zero_count_step) w.

Definition kzc_B (b w : ktm) : ktm :=
  KTmIter (FList TyTwo) TyN1 w (of_tm zero_count_step) b.

Definition k_ff : ktm := KTmInl TyOne TyOne KTmUnit.
Definition k_tt : ktm := KTmInr TyOne TyOne KTmUnit.
Definition k_zeroN1 : ktm := KTmIn FN1 (KTmInl TyOne (TyVar 0) KTmUnit).
Definition k_succ (n : ktm) : ktm := KTmIn FN1 (KTmInr TyOne (TyVar 0) n).
Definition k_nil (tau : ty) : ktm :=
  KTmIn (FList tau) (KTmInl TyOne (TyProd tau (TyList tau)) KTmUnit).
Definition k_cons (tau : ty) (h t : ktm) : ktm :=
  KTmIn (FList tau) (KTmInr TyOne (TyProd tau (TyList tau)) (KTmPair h t)).

Definition kp_trans (sig : ty) (lhs : ktm) (p1 p2 : kproof) : kproof :=
  KP_EqE (KFmEq sig (ktm_shift lhs) (KTmVar 0)) p2 p1.

Definition kp_sym (sig : ty) (s : ktm) (p : kproof) : kproof :=
  KP_EqE (KFmEq sig (KTmVar 0) (ktm_shift s)) p (KP_EqI s).

(* 1. zero_count_hit_kpt *)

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

(* 2. KernelChecker helper entries *)

Definition e_two_exhaust_goal : kfm :=
  KFmOr (KFmEq TyTwo (KTmVar 0) k_ff) (KFmEq TyTwo (KTmVar 0) k_tt).

Definition e_two_exhaust : kthm_entry :=
  {| kthm_ctx := [TyTwo];
     kthm_goal := e_two_exhaust_goal;
     kthm_budget := Some __fp_ipv;
     kthm_proof :=
       KP_OrE (KP_Ax (KAx_D3_Exhaust (KTmVar 0)))
         (KP_ExistsE e_two_exhaust_goal (KP_Hyp 0)
           (KP_OrI1
             (KP_EqE
               (KFmEq TyTwo (KTmVar 2) (KTmInl TyOne TyOne (KTmVar 0)))
               (KP_Ax (KAx_D1_One (KTmVar 0)))
               (KP_AndE2 (KP_Hyp 0)))
             (KFmEq TyTwo (KTmVar 1) k_tt)))
         (KP_ExistsE e_two_exhaust_goal (KP_Hyp 0)
           (KP_OrI2
             (KFmEq TyTwo (KTmVar 1) k_ff)
             (KP_EqE
               (KFmEq TyTwo (KTmVar 2) (KTmInr TyOne TyOne (KTmVar 0)))
               (KP_Ax (KAx_D1_One (KTmVar 0)))
               (KP_AndE2 (KP_Hyp 0))))) |}.

Lemma ok_two_exhaust : module_valid [e_two_exhaust].
Proof. apply check_module_sound. vm_compute. reflexivity. Qed.

Definition e_w2_exhaust_goal : kfm :=
  KFmOr
    (KFmEq TyW2 (KTmVar 0) (k_nil TyTwo))
    (KFmExists (TyProd TyTwo TyW2)
      (KFmAnd
        (KFmSub (TyProd TyTwo TyW2) (TySum TyOne (TyProd TyTwo TyW2))
          (KTmVar 0) (KTmOut (KTmVar 1)))
        (KFmEq TyW2 (KTmVar 1) (k_cons TyTwo (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0)))))).

Definition e_w2_exhaust : kthm_entry :=
  {| kthm_ctx := [TyW2];
     kthm_goal := e_w2_exhaust_goal;
     kthm_budget := Some __fp_ipv;
     kthm_proof :=
       KP_OrE (KP_Ax (KAx_D3_Exhaust (KTmOut (KTmVar 0))))
         (KP_ExistsE e_w2_exhaust_goal (KP_Hyp 0)
           (KP_OrI1
             (KP_EqE
               (KFmEq TyW2 (KTmVar 2) (KTmIn (FList TyTwo) (KTmVar 0)))
               (KP_EqE
                 (KFmEq (TySum TyOne (TyProd TyTwo TyW2))
                   (KTmOut (KTmVar 2))
                   (KTmInl TyOne (TyProd TyTwo TyW2) (KTmVar 0)))
                 (KP_Ax (KAx_D1_One (KTmVar 0)))
                 (KP_AndE2 (KP_Hyp 0)))
               (KP_Ax (KAx_D4_Eta (KTmVar 1))))
             (KFmExists (TyProd TyTwo TyW2)
               (KFmAnd
                 (KFmSub (TyProd TyTwo TyW2) (TySum TyOne (TyProd TyTwo TyW2))
                   (KTmVar 0) (KTmOut (KTmVar 2)))
                 (KFmEq TyW2 (KTmVar 2) (k_cons TyTwo (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0))))))))
         (KP_ExistsE e_w2_exhaust_goal (KP_Hyp 0)
           (KP_OrI2
             (KFmEq TyW2 (KTmVar 1) (k_nil TyTwo))
             (KP_ExistsI (TyProd TyTwo TyW2)
               (KFmAnd
                 (KFmSub (TyProd TyTwo TyW2) (TySum TyOne (TyProd TyTwo TyW2))
                   (KTmVar 0) (KTmOut (KTmVar 2)))
                 (KFmEq TyW2 (KTmVar 2) (k_cons TyTwo (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0)))))
               (KTmVar 0)
               (KP_AndI
                 (KP_AndE1 (KP_Hyp 0))
                 (KP_EqE
                   (KFmEq TyW2 (KTmVar 2) (KTmIn (FList TyTwo) (KTmVar 0)))
                   (KP_EqE
                     (KFmEq (TySum TyOne (TyProd TyTwo TyW2))
                       (KTmOut (KTmVar 2))
                       (KTmInr TyOne (TyProd TyTwo TyW2) (KTmVar 0)))
                     (KP_Ax (KAx_D2_Eta (KTmVar 0)))
                     (KP_AndE2 (KP_Hyp 0)))
                   (KP_Ax (KAx_D4_Eta (KTmVar 1)))))))) |}.

Lemma ok_w2_exhaust : module_valid [e_w2_exhaust].
Proof. apply check_module_sound. vm_compute. reflexivity. Qed.

Definition k_zc_cand (v b_shifted : ktm) : ktm :=
  let br := KTmIter (FList TyTwo) TyN1 (KTmVar 0) (of_tm zero_count_step) b_shifted in
  KTmCase (KTmMap (FList TyTwo) [TyW2] v [br])
    k_zeroN1
    (KTmCase (KTmFst (KTmVar 0))
      (k_succ (KTmSnd (KTmVar 1)))
      (KTmSnd (KTmVar 1))).

Definition e_cand_nil : kthm_entry :=
  {| kthm_ctx := [TyW2; TyOne];
     kthm_goal :=
       KFmEq TyN1
         (k_zc_cand (KTmInl TyOne (TyProd TyTwo TyW2) (KTmVar 1)) (KTmVar 1))
         k_zeroN1;
     kthm_budget := Some __fp_ipv;
     kthm_proof :=
       let br := KTmIter (FList TyTwo) TyN1 (KTmVar 0) (of_tm zero_count_step) (KTmVar 1) in
       let br_s := KTmIter (FList TyTwo) TyN1 (KTmVar 0) (of_tm zero_count_step) (KTmVar 2) in
       let step_r :=
         KTmCase (KTmFst (KTmVar 0))
           (k_succ (KTmSnd (KTmVar 1)))
           (KTmSnd (KTmVar 1)) in
       let lhs := k_zc_cand (KTmInl TyOne (TyProd TyTwo TyW2) (KTmVar 1)) (KTmVar 1) in
       let p_map_a :=
         KP_EqE
           (KFmEq (TySum TyOne (TyProd TyTwo TyN1))
             (KTmMap (FList TyTwo) [TyW2] (KTmInl TyOne (TyProd TyTwo TyW2) (KTmVar 2)) [br_s])
             (KTmInl TyOne (TyProd TyTwo TyN1) (KTmMap TyOne [TyW2] (KTmVar 0) [br_s])))
           (KP_Ax (KAx_D1_One (KTmVar 1)))
           (KP_Ax (KAx_D5_SumL TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [br] (KTmVar 1))) in
       let p_map :=
         KP_EqE
           (KFmEq (TySum TyOne (TyProd TyTwo TyN1))
             (KTmMap (FList TyTwo) [TyW2] (KTmInl TyOne (TyProd TyTwo TyW2) (KTmVar 2)) [br_s])
             (KTmInl TyOne (TyProd TyTwo TyN1) (KTmVar 0)))
           (KP_Ax (KAx_D5_One [TyW2] [br]))
           p_map_a in
       let p_case1 :=
         KP_EqE
           (KFmEq TyN1 (ktm_shift lhs) (KTmCase (KTmVar 0) k_zeroN1 step_r))
           p_map
           (KP_EqI lhs) in
       kp_trans TyN1 lhs p_case1
         (KP_Ax (KAx_D3_BetaL (TyProd TyTwo TyN1) KTmUnit k_zeroN1 step_r)) |}.

Lemma ok_cand_nil : module_valid [e_cand_nil].
Proof. apply check_module_sound. vm_compute. reflexivity. Qed.

Definition e_cand_cons : kthm_entry :=
  {| kthm_ctx := [TyTwo; TyW2; TyW2];
     kthm_goal :=
       KFmEq TyN1
         (k_zc_cand (KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) (KTmVar 1))) (KTmVar 3))
         (KTmCase (KTmVar 0) (k_succ (kzc_B (KTmVar 3) (KTmVar 2))) (kzc_B (KTmVar 3) (KTmVar 2)));
     kthm_budget := Some __fp_ipv;
     kthm_proof :=
       let h := KTmVar 0 in
       let t := KTmVar 1 in
       let b := KTmVar 2 in
       let br := KTmIter (FList TyTwo) TyN1 (KTmVar 0) (of_tm zero_count_step) (KTmVar 3) in
       let br_s := KTmIter (FList TyTwo) TyN1 (KTmVar 0) (of_tm zero_count_step) (KTmVar 4) in
       let rec := kzc_B b t in
       let step_r :=
         KTmCase (KTmFst (KTmVar 0))
           (k_succ (KTmSnd (KTmVar 1)))
           (KTmSnd (KTmVar 1)) in
       let v := KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair h t) in
       let lhs := k_zc_cand v (KTmVar 3) in
       let rhs := KTmCase h (k_succ (kzc_B (KTmVar 3) (KTmVar 2))) (kzc_B (KTmVar 3) (KTmVar 2)) in
       let p_map_h_ff :=
         KP_EqE
           (KFmEq TyTwo (KTmMap TyTwo [TyW2] (KTmVar 0) [br_s]) (KTmVar 0))
           (kp_sym TyTwo h (KP_Hyp 0))
           (KP_EqE
             (KFmEq TyTwo (KTmMap TyTwo [TyW2] k_ff [br_s]) (KTmInl TyOne TyOne (KTmVar 0)))
             (KP_Ax (KAx_D5_One [TyW2] [br]))
             (KP_Ax (KAx_D5_SumL TyOne TyOne [TyW2] [br] KTmUnit))) in
       let p_map_h_tt :=
         KP_EqE
           (KFmEq TyTwo (KTmMap TyTwo [TyW2] (KTmVar 0) [br_s]) (KTmVar 0))
           (kp_sym TyTwo h (KP_Hyp 0))
           (KP_EqE
             (KFmEq TyTwo (KTmMap TyTwo [TyW2] k_tt [br_s]) (KTmInr TyOne TyOne (KTmVar 0)))
             (KP_Ax (KAx_D5_One [TyW2] [br]))
             (KP_Ax (KAx_D5_SumR TyOne TyOne [TyW2] [br] KTmUnit))) in
       let p_map_h := KP_OrE (KP_Lemma 0 [h]) p_map_h_ff p_map_h_tt in
       let p_map_t := KP_Ax (KAx_D5_Var [TyW2] [br] 0 t) in
       let p_map_prod :=
         KP_EqE
           (KFmEq (TyProd TyTwo TyN1)
             (KTmMap (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] (KTmPair (KTmVar 1) (KTmVar 2)) [br_s])
             (KTmPair (KTmVar 0) (ktm_shift rec)))
           p_map_h
           (KP_EqE
             (KFmEq (TyProd TyTwo TyN1)
               (KTmMap (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] (KTmPair (KTmVar 1) (KTmVar 2)) [br_s])
               (KTmPair (KTmMap TyTwo [TyW2] (KTmVar 1) [br_s]) (KTmVar 0)))
             p_map_t
             (KP_Ax (KAx_D5_Prod (ty_shift TyTwo) (TyVar 0) [TyW2] [br] h t))) in
       let p_map :=
         KP_EqE
           (KFmEq (TySum TyOne (TyProd TyTwo TyN1))
             (KTmMap (FList TyTwo) [TyW2] (KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 1) (KTmVar 2))) [br_s])
             (KTmInr TyOne (TyProd TyTwo TyN1) (KTmVar 0)))
           p_map_prod
           (KP_Ax (KAx_D5_SumR TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [br] (KTmPair h t))) in
       let p_ff :=
         let lhs_s := ktm_shift lhs in
         let rhs_s := ktm_shift rhs in
         let rec_s := ktm_shift rec in
         let rec_ss := ktm_shift rec_s in
         let p_l1 :=
           KP_EqE
             (KFmEq TyN1 lhs_s
               (KTmCase (KTmInr TyOne (TyProd TyTwo TyN1) (KTmPair (KTmVar 0) rec_s)) k_zeroN1 step_r))
             (KP_Hyp 0)
             (KP_EqE
               (KFmEq TyN1 lhs_s (KTmCase (KTmVar 0) k_zeroN1 step_r))
               p_map
               (KP_EqI lhs)) in
         let p_l2 :=
           kp_trans TyN1 lhs p_l1
             (KP_Ax (KAx_D3_BetaR TyOne (KTmPair k_ff rec) k_zeroN1 step_r)) in
         let p_l3 :=
           KP_EqE
             (KFmEq TyN1 lhs_s
               (KTmCase (KTmVar 0)
                 (k_succ (KTmSnd (KTmPair k_ff rec_ss)))
                 (KTmSnd (KTmPair k_ff rec_ss))))
             (KP_Ax (KAx_D2_Fst k_ff rec))
             p_l2 in
         let p_l4 :=
           kp_trans TyN1 lhs p_l3
             (KP_Ax (KAx_D3_BetaL TyOne KTmUnit
               (k_succ (KTmSnd (KTmPair k_ff rec_s)))
               (KTmSnd (KTmPair k_ff rec_s)))) in
         let p_l5 :=
           KP_EqE
             (KFmEq TyN1 lhs_s (k_succ (KTmVar 0)))
             (KP_Ax (KAx_D2_Snd k_ff rec))
             p_l4 in
         let p_r1 :=
           kp_trans TyN1 rhs
             (KP_EqE
               (KFmEq TyN1 rhs_s (KTmCase (KTmVar 0) (k_succ (kzc_B (KTmVar 4) (KTmVar 3))) (kzc_B (KTmVar 4) (KTmVar 3))))
               (KP_Hyp 0)
               (KP_EqI rhs))
             (KP_Ax (KAx_D3_BetaL TyOne KTmUnit (k_succ (kzc_B (KTmVar 3) (KTmVar 2))) (kzc_B (KTmVar 3) (KTmVar 2)))) in
         kp_trans TyN1 lhs p_l5 (kp_sym TyN1 rhs p_r1) in
       let p_tt :=
         let lhs_s := ktm_shift lhs in
         let rhs_s := ktm_shift rhs in
         let rec_s := ktm_shift rec in
         let rec_ss := ktm_shift rec_s in
         let p_l1 :=
           KP_EqE
             (KFmEq TyN1 lhs_s
               (KTmCase (KTmInr TyOne (TyProd TyTwo TyN1) (KTmPair (KTmVar 0) rec_s)) k_zeroN1 step_r))
             (KP_Hyp 0)
             (KP_EqE
               (KFmEq TyN1 lhs_s (KTmCase (KTmVar 0) k_zeroN1 step_r))
               p_map
               (KP_EqI lhs)) in
         let p_l2 :=
           kp_trans TyN1 lhs p_l1
             (KP_Ax (KAx_D3_BetaR TyOne (KTmPair k_tt rec) k_zeroN1 step_r)) in
         let p_l3 :=
           KP_EqE
             (KFmEq TyN1 lhs_s
               (KTmCase (KTmVar 0)
                 (k_succ (KTmSnd (KTmPair k_tt rec_ss)))
                 (KTmSnd (KTmPair k_tt rec_ss))))
             (KP_Ax (KAx_D2_Fst k_tt rec))
             p_l2 in
         let p_l4 :=
           kp_trans TyN1 lhs p_l3
             (KP_Ax (KAx_D3_BetaR TyOne KTmUnit
               (k_succ (KTmSnd (KTmPair k_tt rec_s)))
               (KTmSnd (KTmPair k_tt rec_s)))) in
         let p_l5 :=
           kp_trans TyN1 lhs p_l4
             (KP_Ax (KAx_D2_Snd k_tt rec)) in
         let p_r1 :=
           kp_trans TyN1 rhs
             (KP_EqE
               (KFmEq TyN1 rhs_s (KTmCase (KTmVar 0) (k_succ (kzc_B (KTmVar 4) (KTmVar 3))) (kzc_B (KTmVar 4) (KTmVar 3))))
               (KP_Hyp 0)
               (KP_EqI rhs))
             (KP_Ax (KAx_D3_BetaR TyOne KTmUnit (k_succ (kzc_B (KTmVar 3) (KTmVar 2))) (kzc_B (KTmVar 3) (KTmVar 2)))) in
         kp_trans TyN1 lhs p_l5 (kp_sym TyN1 rhs p_r1) in
       KP_OrE (KP_Lemma 0 [h]) p_ff p_tt |}.

Lemma ok_cand_cons : module_valid [e_two_exhaust; e_cand_cons].
Proof. apply check_module_sound. vm_compute. reflexivity. Qed.

Definition e_out_nil : kthm_entry :=
  {| kthm_ctx := [];
     kthm_goal :=
       KFmEq (TySum TyOne (TyProd TyTwo TyW2))
         (KTmOut (k_nil TyTwo))
         (KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit);
     kthm_budget := Some __fp_ipv;
     kthm_proof :=
       KP_Ax (KAx_D4_Beta (FList TyTwo) (KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit)) |}.

Definition e_out_cons : kthm_entry :=
  {| kthm_ctx := [TyTwo; TyW2];
     kthm_goal :=
       KFmEq (TySum TyOne (TyProd TyTwo TyW2))
         (KTmOut (k_cons TyTwo (KTmVar 0) (KTmVar 1)))
         (KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) (KTmVar 1)));
     kthm_budget := Some __fp_ipv;
     kthm_proof :=
       KP_Ax (KAx_D4_Beta (FList TyTwo) (KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) (KTmVar 1)))) |}.

Lemma ok_out : module_valid [e_out_nil; e_out_cons].
Proof. apply check_module_sound. vm_compute. reflexivity. Qed.

(* 3. zero_count_nil via ok_cand_nil + Ax_I1 + norm_ZeroN1_eq_Nil_nd + sub_refl_nd *)

Lemma cand_nil_nd :
  forall (G : ctx) (Delta : list fm) (b u1 : tm),
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    has_type G b TyW2 ->
    has_type G u1 TyOne ->
    muIPV_nd G Delta
      (FmEq TyN1
        (iter_step_cand (FList TyTwo) TyN1 (TmInl TyOne (TyProd TyTwo TyW2) u1) zero_count_step b)
        TmZeroN1).
Proof.
  intros G Delta b u1 HwfG HwfD Hb Hu1.
  pose proof (proj1 ok_cand_nil) as H0.
  cbn in H0.
  assert (Hcl : muIPV_prv []
    (FmForall TyOne (FmForall TyW2
      (FmEq TyN1
        (iter_step_cand (FList TyTwo) TyN1 (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 1)) zero_count_step (TmVar 0))
        TmZeroN1)))).
  { apply ipv_to_prv.
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    apply prv_to_ipv; [constructor | exact H0]. }
  (* Wait: check variable order in ok_cand_nil: [TyW2; TyOne] -> ForallI quantifies TyW2 first! *)
  exact I.
Qed.
