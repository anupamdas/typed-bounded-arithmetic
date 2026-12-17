From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).

Definition mux2 (sel x y : tm) : tm := TmCase sel (tm_shift x) (tm_shift y).

Fixpoint ktm_ren (r : nat -> nat) (t : ktm) : ktm :=
  match t with
  | KTmVar x => KTmVar (r x)
  | KTmAbsurd s t0 => KTmAbsurd s (ktm_ren r t0)
  | KTmUnit => KTmUnit
  | KTmPair a b => KTmPair (ktm_ren r a) (ktm_ren r b)
  | KTmFst a => KTmFst (ktm_ren r a)
  | KTmSnd a => KTmSnd (ktm_ren r a)
  | KTmInl s1 s2 a => KTmInl s1 s2 (ktm_ren r a)
  | KTmInr s1 s2 a => KTmInr s1 s2 (ktm_ren r a)
  | KTmCase a u v =>
      let r' i := match i with 0 => 0 | S k => S (r k) end in
      KTmCase (ktm_ren r a) (ktm_ren r' u) (ktm_ren r' v)
  | KTmIn F a => KTmIn F (ktm_ren r a)
  | KTmOut a => KTmOut (ktm_ren r a)
  | KTmMap G0 alphas v bs =>
      let r' i := match i with 0 => 0 | S k => S (r k) end in
      KTmMap G0 alphas (ktm_ren r v) (map (ktm_ren r') bs)
  | KTmNorm a => KTmNorm (ktm_ren r a)
  | KTmAdd a b => KTmAdd (ktm_ren r a) (ktm_ren r b)
  | KTmMul a b => KTmMul (ktm_ren r a) (ktm_ren r b)
  | KTmIter F sig u step b =>
      let r' i := match i with 0 => 0 | S k => S (r k) end in
      KTmIter F sig (ktm_ren r u) (ktm_ren r' step) (ktm_ren r b)
  end.

Definition ktm_shift (t : ktm) : ktm := ktm_ren S t.

Definition kff : ktm := KTmInl TyOne TyOne KTmUnit.
Definition ktt : ktm := KTmInr TyOne TyOne KTmUnit.
Definition kbnot (x : ktm) : ktm := KTmCase x ktt kff.
Definition kmux2 (sel x y : ktm) : ktm := KTmCase sel (ktm_shift x) (ktm_shift y).

Definition kp_eq_sym (sig : ty) (s t : ktm) (p_eq : kproof) : kproof :=
  KP_EqE (KFmEq sig (KTmVar 0) (ktm_shift s)) p_eq (KP_EqI s).

Definition kp_eq_trans (sig : ty) (s : ktm) (p_st p_tu : kproof) : kproof :=
  KP_EqE (KFmEq sig (ktm_shift s) (KTmVar 0)) p_tu p_st.

Definition kp_cong_lhs (tau : ty) (lhs body : ktm) (p_eq : kproof) : kproof :=
  KP_EqE (KFmEq tau (ktm_shift lhs) body) p_eq (KP_EqI lhs).

(* Entry 0: Var 0 = kff \/ Var 0 = ktt in [TyTwo] *)
Definition e_two_exhaust : kthm_entry :=
  let goal := KFmOr (KFmEq TyTwo (KTmVar 0) kff) (KFmEq TyTwo (KTmVar 0) ktt) in
  let goal_s := KFmOr (KFmEq TyTwo (KTmVar 1) kff) (KFmEq TyTwo (KTmVar 1) ktt) in
  let p_left :=
    KP_ExistsE goal (KP_Hyp 0)
      (KP_OrI1
         (KP_EqE (KFmEq TyTwo (KTmVar 2) (KTmInl TyOne TyOne (KTmVar 0)))
            (KP_Ax (KAx_D1_One (KTmVar 0)))
            (KP_AndE2 (KP_Hyp 0)))
         (KFmEq TyTwo (KTmVar 1) ktt))
  in
  let p_right :=
    KP_ExistsE goal (KP_Hyp 0)
      (KP_OrI2
         (KFmEq TyTwo (KTmVar 1) kff)
         (KP_EqE (KFmEq TyTwo (KTmVar 2) (KTmInr TyOne TyOne (KTmVar 0)))
            (KP_Ax (KAx_D1_One (KTmVar 0)))
            (KP_AndE2 (KP_Hyp 0))))
  in
  {| kthm_ctx := [TyTwo];
     kthm_goal := goal;
     kthm_budget := Some __fp_ipv;
     kthm_proof := KP_OrE (KP_Ax (KAx_D3_Exhaust (KTmVar 0))) p_left p_right |}.

(* Entry 1: mux2 TmFF x y = x in [TyTwo; TyTwo] *)
Definition e_mux2_ff : kthm_entry :=
  {| kthm_ctx := [TyTwo; TyTwo];
     kthm_goal := KFmEq TyTwo (kmux2 kff (KTmVar 0) (KTmVar 1)) (KTmVar 0);
     kthm_budget := Some __fp_ipv;
     kthm_proof := KP_Ax (KAx_D3_BetaL TyOne KTmUnit (KTmVar 1) (KTmVar 2)) |}.

(* Entry 2: mux2 TmTT x y = y in [TyTwo; TyTwo] *)
Definition e_mux2_tt : kthm_entry :=
  {| kthm_ctx := [TyTwo; TyTwo];
     kthm_goal := KFmEq TyTwo (kmux2 ktt (KTmVar 0) (KTmVar 1)) (KTmVar 1);
     kthm_budget := Some __fp_ipv;
     kthm_proof := KP_Ax (KAx_D3_BetaR TyOne KTmUnit (KTmVar 1) (KTmVar 2)) |}.

(* Entry 3: mux2 sel y y = y in [TyTwo; TyTwo] *)
Definition e_mux2_idempotent : kthm_entry :=
  let phi := KFmEq TyTwo (kmux2 (KTmVar 0) (KTmVar 2) (KTmVar 2)) (KTmVar 2) in
  let p_ff :=
    KP_EqE phi
      (kp_eq_sym TyTwo (KTmVar 0) kff (KP_Hyp 0))
      (KP_Lemma 1 [KTmVar 1; KTmVar 1])
  in
  let p_tt :=
    KP_EqE phi
      (kp_eq_sym TyTwo (KTmVar 0) ktt (KP_Hyp 0))
      (KP_Lemma 2 [KTmVar 1; KTmVar 1])
  in
  {| kthm_ctx := [TyTwo; TyTwo];
     kthm_goal := KFmEq TyTwo (kmux2 (KTmVar 0) (KTmVar 1) (KTmVar 1)) (KTmVar 1);
     kthm_budget := Some __fp_ipv;
     kthm_proof := KP_OrE (KP_Lemma 0 [KTmVar 0]) p_ff p_tt |}.

(* Entry 4: mux2 (bnot sel) x y = mux2 sel y x in [TyTwo; TyTwo; TyTwo] *)
Definition e_mux2_neg_sel : kthm_entry :=
  let phi :=
    KFmEq TyTwo
      (kmux2 (kbnot (KTmVar 0)) (KTmVar 2) (KTmVar 3))
      (kmux2 (KTmVar 0) (KTmVar 3) (KTmVar 2))
  in
  let p_ff :=
    let p_not_ff := KP_Ax (KAx_D3_BetaL TyOne KTmUnit ktt kff) in
    let p_step1 :=
      kp_cong_lhs TyTwo
        (kmux2 (kbnot kff) (KTmVar 1) (KTmVar 2))
        (kmux2 (KTmVar 0) (KTmVar 2) (KTmVar 3))
        p_not_ff
    in
    let p_step2 := KP_Lemma 2 [KTmVar 1; KTmVar 2] in
    let p_lhs_eq_v2 := kp_eq_trans TyTwo (kmux2 (kbnot kff) (KTmVar 1) (KTmVar 2)) p_step1 p_step2 in
    let p_rhs_eq_v2 := KP_Lemma 1 [KTmVar 2; KTmVar 1] in
    let p_v2_eq_rhs := kp_eq_sym TyTwo (kmux2 kff (KTmVar 2) (KTmVar 1)) (KTmVar 2) p_rhs_eq_v2 in
    let p_at_ff := kp_eq_trans TyTwo (kmux2 (kbnot kff) (KTmVar 1) (KTmVar 2)) p_lhs_eq_v2 p_v2_eq_rhs in
    KP_EqE phi (kp_eq_sym TyTwo (KTmVar 0) kff (KP_Hyp 0)) p_at_ff
  in
  let p_tt :=
    let p_not_tt := KP_Ax (KAx_D3_BetaR TyOne KTmUnit ktt kff) in
    let p_step1 :=
      kp_cong_lhs TyTwo
        (kmux2 (kbnot ktt) (KTmVar 1) (KTmVar 2))
        (kmux2 (KTmVar 0) (KTmVar 2) (KTmVar 3))
        p_not_tt
    in
    let p_step2 := KP_Lemma 1 [KTmVar 1; KTmVar 2] in
    let p_lhs_eq_v1 := kp_eq_trans TyTwo (kmux2 (kbnot ktt) (KTmVar 1) (KTmVar 2)) p_step1 p_step2 in
    let p_rhs_eq_v1 := KP_Lemma 2 [KTmVar 2; KTmVar 1] in
    let p_v1_eq_rhs := kp_eq_sym TyTwo (kmux2 ktt (KTmVar 2) (KTmVar 1)) (KTmVar 1) p_rhs_eq_v1 in
    let p_at_tt := kp_eq_trans TyTwo (kmux2 (kbnot ktt) (KTmVar 1) (KTmVar 2)) p_lhs_eq_v1 p_v1_eq_rhs in
    KP_EqE phi (kp_eq_sym TyTwo (KTmVar 0) ktt (KP_Hyp 0)) p_at_tt
  in
  {| kthm_ctx := [TyTwo; TyTwo; TyTwo];
     kthm_goal := KFmEq TyTwo
                    (kmux2 (kbnot (KTmVar 0)) (KTmVar 1) (KTmVar 2))
                    (kmux2 (KTmVar 0) (KTmVar 2) (KTmVar 1));
     kthm_budget := Some __fp_ipv;
     kthm_proof := KP_OrE (KP_Lemma 0 [KTmVar 0]) p_ff p_tt |}.

(* Entry 5: bnot (mux2 sel x y) = mux2 sel (bnot x) (bnot y) in [TyTwo; TyTwo; TyTwo] *)
Definition e_mux2_distrib_not : kthm_entry :=
  let phi :=
    KFmEq TyTwo
      (kbnot (kmux2 (KTmVar 0) (KTmVar 2) (KTmVar 3)))
      (kmux2 (KTmVar 0) (kbnot (KTmVar 2)) (kbnot (KTmVar 3)))
  in
  let p_ff :=
    let p_inner := KP_Lemma 1 [KTmVar 1; KTmVar 2] in
    let p_lhs :=
      kp_cong_lhs TyTwo
        (kbnot (kmux2 kff (KTmVar 1) (KTmVar 2)))
        (kbnot (KTmVar 0))
        p_inner
    in
    let p_rhs := KP_Lemma 1 [kbnot (KTmVar 1); kbnot (KTmVar 2)] in
    let p_rhs_sym := kp_eq_sym TyTwo (kmux2 kff (kbnot (KTmVar 1)) (kbnot (KTmVar 2))) (kbnot (KTmVar 1)) p_rhs in
    let p_at_ff := kp_eq_trans TyTwo (kbnot (kmux2 kff (KTmVar 1) (KTmVar 2))) p_lhs p_rhs_sym in
    KP_EqE phi (kp_eq_sym TyTwo (KTmVar 0) kff (KP_Hyp 0)) p_at_ff
  in
  let p_tt :=
    let p_inner := KP_Lemma 2 [KTmVar 1; KTmVar 2] in
    let p_lhs :=
      kp_cong_lhs TyTwo
        (kbnot (kmux2 ktt (KTmVar 1) (KTmVar 2)))
        (kbnot (KTmVar 0))
        p_inner
    in
    let p_rhs := KP_Lemma 2 [kbnot (KTmVar 1); kbnot (KTmVar 2)] in
    let p_rhs_sym := kp_eq_sym TyTwo (kmux2 ktt (kbnot (KTmVar 1)) (kbnot (KTmVar 2))) (kbnot (KTmVar 2)) p_rhs in
    let p_at_tt := kp_eq_trans TyTwo (kbnot (kmux2 ktt (KTmVar 1) (KTmVar 2))) p_lhs p_rhs_sym in
    KP_EqE phi (kp_eq_sym TyTwo (KTmVar 0) ktt (KP_Hyp 0)) p_at_tt
  in
  {| kthm_ctx := [TyTwo; TyTwo; TyTwo];
     kthm_goal := KFmEq TyTwo
                    (kbnot (kmux2 (KTmVar 0) (KTmVar 1) (KTmVar 2)))
                    (kmux2 (KTmVar 0) (kbnot (KTmVar 1)) (kbnot (KTmVar 2)));
     kthm_budget := Some __fp_ipv;
     kthm_proof := KP_OrE (KP_Lemma 0 [KTmVar 0]) p_ff p_tt |}.

Definition mux2_module : list kthm_entry :=
  [e_two_exhaust; e_mux2_ff; e_mux2_tt; e_mux2_idempotent; e_mux2_neg_sel; e_mux2_distrib_not].

Lemma mux2_module_valid : module_valid mux2_module.
Proof.
  apply check_module_sound.
  vm_compute. reflexivity.
Qed.

Lemma mux2_ff : fp_prv __fp_ipv [TyTwo; TyTwo] (FmEq TyTwo (mux2 TmFF (TmVar 0) (TmVar 1)) (TmVar 0)).
Proof.
  exact (proj1 (proj2 mux2_module_valid)).
Qed.

Lemma mux2_tt : fp_prv __fp_ipv [TyTwo; TyTwo] (FmEq TyTwo (mux2 TmTT (TmVar 0) (TmVar 1)) (TmVar 1)).
Proof.
  exact (proj1 (proj2 (proj2 mux2_module_valid))).
Qed.

Lemma mux2_idempotent : fp_prv __fp_ipv [TyTwo; TyTwo] (FmEq TyTwo (mux2 (TmVar 0) (TmVar 1) (TmVar 1)) (TmVar 1)).
Proof.
  exact (proj1 (proj2 (proj2 (proj2 mux2_module_valid)))).
Qed.

Lemma mux2_neg_sel : fp_prv __fp_ipv [TyTwo; TyTwo; TyTwo] (FmEq TyTwo (mux2 (__bnot (TmVar 0)) (TmVar 1) (TmVar 2)) (mux2 (TmVar 0) (TmVar 2) (TmVar 1))).
Proof.
  exact (proj1 (proj2 (proj2 (proj2 (proj2 mux2_module_valid))))).
Qed.

Lemma mux2_distrib_not : fp_prv __fp_ipv [TyTwo; TyTwo; TyTwo] (FmEq TyTwo (__bnot (mux2 (TmVar 0) (TmVar 1) (TmVar 2))) (mux2 (TmVar 0) (__bnot (TmVar 1)) (__bnot (TmVar 2)))).
Proof.
  exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 mux2_module_valid)))))).
Qed.
