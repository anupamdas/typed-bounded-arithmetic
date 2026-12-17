From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition bor (a b : tm) : tm := TmCase a (tm_shift b) TmTT.

Definition has_tt (w : tm) : tm :=
  TmIter (FList TyTwo) TyTwo w
    (TmCase (TmVar 0) TmFF (bor (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
    TmTT.

(* Kernel-level helpers *)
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
  | KTmCase a u v => KTmCase (ktm_ren r a) (ktm_ren (up_ren r) u) (ktm_ren (up_ren r) v)
  | KTmIn F a => KTmIn F (ktm_ren r a)
  | KTmOut a => KTmOut (ktm_ren r a)
  | KTmMap G alphas v bs => KTmMap G alphas (ktm_ren r v) (map (ktm_ren (up_ren r)) bs)
  | KTmNorm a => KTmNorm (ktm_ren r a)
  | KTmAdd a b => KTmAdd (ktm_ren r a) (ktm_ren r b)
  | KTmMul a b => KTmMul (ktm_ren r a) (ktm_ren r b)
  | KTmIter F sig u step b => KTmIter F sig (ktm_ren r u) (ktm_ren (up_ren r) step) (ktm_ren r b)
  end.

Definition ktm_shift (t : ktm) : ktm := ktm_ren S t.

Fixpoint ktm_subst (sig : nat -> ktm) (t : ktm) : ktm :=
  match t with
  | KTmVar x => sig x
  | KTmAbsurd s t0 => KTmAbsurd s (ktm_subst sig t0)
  | KTmUnit => KTmUnit
  | KTmPair a b => KTmPair (ktm_subst sig a) (ktm_subst sig b)
  | KTmFst a => KTmFst (ktm_subst sig a)
  | KTmSnd a => KTmSnd (ktm_subst sig a)
  | KTmInl s1 s2 a => KTmInl s1 s2 (ktm_subst sig a)
  | KTmInr s1 s2 a => KTmInr s1 s2 (ktm_subst sig a)
  | KTmCase a u v =>
      let sig' := fun n => match n with 0 => KTmVar 0 | S k => ktm_shift (sig k) end in
      KTmCase (ktm_subst sig a) (ktm_subst sig' u) (ktm_subst sig' v)
  | KTmIn F a => KTmIn F (ktm_subst sig a)
  | KTmOut a => KTmOut (ktm_subst sig a)
  | KTmMap G alphas v bs =>
      let sig' := fun n => match n with 0 => KTmVar 0 | S k => ktm_shift (sig k) end in
      KTmMap G alphas (ktm_subst sig v) (map (ktm_subst sig') bs)
  | KTmNorm a => KTmNorm (ktm_subst sig a)
  | KTmAdd a b => KTmAdd (ktm_subst sig a) (ktm_subst sig b)
  | KTmMul a b => KTmMul (ktm_subst sig a) (ktm_subst sig b)
  | KTmIter F sig0 u step b =>
      let sig' := fun n => match n with 0 => KTmVar 0 | S k => ktm_shift (sig k) end in
      KTmIter F sig0 (ktm_subst sig u) (ktm_subst sig' step) (ktm_subst sig b)
  end.

Definition ktm_subst0 (s t : ktm) : ktm :=
  ktm_subst (fun n => match n with 0 => s | S k => KTmVar k end) t.

Definition kFF : ktm := KTmInl TyOne TyOne KTmUnit.
Definition kTT : ktm := KTmInr TyOne TyOne KTmUnit.
Definition kNil (tau : ty) : ktm :=
  KTmIn (FList tau) (KTmInl TyOne (TyProd tau (TyList tau)) KTmUnit).
Definition kCons (tau : ty) (hd tl : ktm) : ktm :=
  KTmIn (FList tau) (KTmInr TyOne (TyProd tau (TyList tau)) (KTmPair hd tl)).

Definition kband (a b : ktm) : ktm := KTmCase a kFF (ktm_shift b).
Definition kbor (a b : ktm) : ktm := KTmCase a (ktm_shift b) kTT.
Definition k_step : ktm :=
  KTmCase (KTmVar 0) kFF (kbor (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0))).
Definition k_has_tt (w : ktm) : ktm :=
  KTmIter (FList TyTwo) TyTwo w k_step kTT.
Definition k_iter_branch : ktm :=
  KTmIter (FList TyTwo) TyTwo (KTmVar 0) k_step kTT.

Definition fp_muIPV : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition fp_muPV  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

(* Proof combinators *)
Definition kp_eq_sym (sig : ty) (s : ktm) (p : kproof) : kproof :=
  KP_EqE (KFmEq sig (KTmVar 0) (ktm_shift s)) p (KP_EqI s).

Definition kp_eq_trans (sig : ty) (s : ktm) (p1 p2 : kproof) : kproof :=
  KP_EqE (KFmEq sig (ktm_shift s) (KTmVar 0)) p2 p1.

Definition kp_cong (sig rho : ty) (s ctx_term : ktm) (p_eq : kproof) : kproof :=
  KP_EqE (KFmEq rho (ktm_shift (ktm_subst0 s ctx_term)) ctx_term) p_eq (KP_EqI (ktm_subst0 s ctx_term)).

Definition kp_iff_mp1 (p_iff p_a : kproof) : kproof :=
  KP_ImpE (KP_AndE1 p_iff) p_a.

Definition kp_iff_mp2 (p_iff p_b : kproof) : kproof :=
  KP_ImpE (KP_AndE2 p_iff) p_b.

(* Entry 0: [TyTwo] |- Var 0 = ff \/ Var 0 = tt *)
Definition entry0_two_exhaust : kthm_entry :=
  {| kthm_ctx := [TyTwo];
     kthm_goal := KFmOr (KFmEq TyTwo (KTmVar 0) kFF) (KFmEq TyTwo (KTmVar 0) kTT);
     kthm_budget := Some fp_muIPV;
     kthm_proof :=
       let goal0 := KFmOr (KFmEq TyTwo (KTmVar 0) kFF) (KFmEq TyTwo (KTmVar 0) kTT) in
       let br_l :=
         KP_ExistsE goal0 (KP_Hyp 0)
           (KP_OrI1
              (kp_eq_trans TyTwo (KTmVar 1)
                 (KP_AndE2 (KP_Hyp 0))
                 (kp_cong TyOne TyTwo (KTmVar 0) (KTmInl TyOne TyOne (KTmVar 0))
                    (KP_Ax (KAx_D1_One (KTmVar 0)))))
              (KFmEq TyTwo (KTmVar 1) kTT))
       in
       let br_r :=
         KP_ExistsE goal0 (KP_Hyp 0)
           (KP_OrI2
              (KFmEq TyTwo (KTmVar 1) kFF)
              (kp_eq_trans TyTwo (KTmVar 1)
                 (KP_AndE2 (KP_Hyp 0))
                 (kp_cong TyOne TyTwo (KTmVar 0) (KTmInr TyOne TyOne (KTmVar 0))
                    (KP_Ax (KAx_D1_One (KTmVar 0))))))
       in
       KP_OrE (KP_Ax (KAx_D3_Exhaust (KTmVar 0))) br_l br_r
  |}.

(* Entry 1: [TyTwo] |- Norm (Var 0) <=_sub Norm tt *)
Definition entry1_two_norm_le_tt : kthm_entry :=
  let p_sub_tt :=
    KP_ImpE
      (KP_Ax (KAx_S5_NormMono kTT kTT))
      (kp_iff_mp2
         (KP_Ax (KAx_S3_R TyOne kTT KTmUnit))
         (KP_OrI1 (KP_EqI kTT) (KFmSub TyTwo TyOne kTT KTmUnit)))
  in
  let p_nff_eq_ntt :=
    kp_eq_trans TyN1 (KTmNorm kFF)
      (KP_Ax (KAx_N2_Inl TyOne KTmUnit))
      (kp_eq_sym TyN1 (KTmNorm kTT) (KP_Ax (KAx_N2_Inr TyOne KTmUnit)))
  in
  let br_ff :=
    let p_eq :=
      kp_eq_trans TyN1 (KTmNorm (KTmVar 0))
        (kp_cong TyTwo TyN1 (KTmVar 0) (KTmNorm (KTmVar 0)) (KP_Hyp 0))
        p_nff_eq_ntt
    in
    KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (KTmNorm kTT))
      (kp_eq_sym TyN1 (KTmNorm (KTmVar 0)) p_eq)
      p_sub_tt
  in
  let br_tt :=
    let p_eq := kp_cong TyTwo TyN1 (KTmVar 0) (KTmNorm (KTmVar 0)) (KP_Hyp 0) in
    KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (KTmNorm kTT))
      (kp_eq_sym TyN1 (KTmNorm (KTmVar 0)) p_eq)
      p_sub_tt
  in
  {| kthm_ctx := [TyTwo];
     kthm_goal := KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm kTT);
     kthm_budget := Some fp_muIPV;
     kthm_proof := KP_OrE (KP_Lemma 0 [KTmVar 0]) br_ff br_tt
  |}.

(* Entry 2: [TyTwo] |- Map TyTwo (Var 0) [k_iter_branch] = Var 0 *)
Definition entry2_two_map_id : kthm_entry :=
  let br_ff :=
    let p1 := kp_cong TyTwo TyTwo (KTmVar 0) (KTmMap TyTwo [TyW2] (KTmVar 0) [k_iter_branch]) (KP_Hyp 0) in
    let p2 := KP_Ax (KAx_D5_SumL TyOne TyOne [TyW2] [k_iter_branch] KTmUnit) in
    let p3 := kp_cong TyOne TyTwo (KTmMap TyOne [TyW2] KTmUnit [k_iter_branch]) (KTmInl TyOne TyOne (KTmVar 0)) (KP_Ax (KAx_D5_One [TyW2] [k_iter_branch])) in
    let p4 := kp_eq_sym TyTwo (KTmVar 0) (KP_Hyp 0) in
    kp_eq_trans TyTwo (KTmMap TyTwo [TyW2] (KTmVar 0) [k_iter_branch])
      p1
      (kp_eq_trans TyTwo (KTmMap TyTwo [TyW2] kFF [k_iter_branch])
         p2
         (kp_eq_trans TyTwo (KTmInl TyOne TyOne (KTmMap TyOne [TyW2] KTmUnit [k_iter_branch])) p3 p4))
  in
  let br_tt :=
    let p1 := kp_cong TyTwo TyTwo (KTmVar 0) (KTmMap TyTwo [TyW2] (KTmVar 0) [k_iter_branch]) (KP_Hyp 0) in
    let p2 := KP_Ax (KAx_D5_SumR TyOne TyOne [TyW2] [k_iter_branch] KTmUnit) in
    let p3 := kp_cong TyOne TyTwo (KTmMap TyOne [TyW2] KTmUnit [k_iter_branch]) (KTmInr TyOne TyOne (KTmVar 0)) (KP_Ax (KAx_D5_One [TyW2] [k_iter_branch])) in
    let p4 := kp_eq_sym TyTwo (KTmVar 0) (KP_Hyp 0) in
    kp_eq_trans TyTwo (KTmMap TyTwo [TyW2] (KTmVar 0) [k_iter_branch])
      p1
      (kp_eq_trans TyTwo (KTmMap TyTwo [TyW2] kTT [k_iter_branch])
         p2
         (kp_eq_trans TyTwo (KTmInr TyOne TyOne (KTmMap TyOne [TyW2] KTmUnit [k_iter_branch])) p3 p4))
  in
  {| kthm_ctx := [TyTwo];
     kthm_goal := KFmEq TyTwo (KTmMap TyTwo [TyW2] (KTmVar 0) [k_iter_branch]) (KTmVar 0);
     kthm_budget := Some fp_muIPV;
     kthm_proof := KP_OrE (KP_Lemma 0 [KTmVar 0]) br_ff br_tt
  |}.

(* Entry 3: [] |- has_tt (Nil TyTwo) = ff *)
Definition entry3_has_tt_nil : kthm_entry :=
  let v0 := KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit in
  let step_outer_ctx := KTmCase (KTmVar 0) kFF (kbor (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0))) in
  let cand0 := ktm_subst0 (KTmMap (FList TyTwo) [TyW2] v0 [k_iter_branch]) step_outer_ctx in
  let p_map1 := KP_Ax (KAx_D5_SumL TyOne (TyProd TyTwo (TyVar 0)) [TyW2] [k_iter_branch] KTmUnit) in
  let p_map2 :=
    kp_cong TyOne (TySum TyOne (TyProd TyTwo TyTwo))
      (KTmMap TyOne [TyW2] KTmUnit [k_iter_branch])
      (KTmInl TyOne (TyProd TyTwo TyTwo) (KTmVar 0))
      (KP_Ax (KAx_D5_One [TyW2] [k_iter_branch]))
  in
  let p_map := kp_eq_trans (TySum TyOne (TyProd TyTwo TyTwo)) (KTmMap (FList TyTwo) [TyW2] v0 [k_iter_branch]) p_map1 p_map2 in
  let p_cand1 := kp_cong (TySum TyOne (TyProd TyTwo TyTwo)) TyTwo (KTmMap (FList TyTwo) [TyW2] v0 [k_iter_branch]) step_outer_ctx p_map in
  let p_beta := KP_Ax (KAx_D3_BetaL (TyProd TyTwo TyTwo) KTmUnit kFF (kbor (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0)))) in
  let p_cand_ff := kp_eq_trans TyTwo cand0 p_cand1 p_beta in
  let p_guard := KP_Lemma 1 [cand0] in
  let p_unfold := KP_ImpE (KP_Ax (KAx_I1 (FList TyTwo) TyTwo v0 k_step kTT)) p_guard in
  {| kthm_ctx := [];
     kthm_goal := KFmEq TyTwo (k_has_tt (kNil TyTwo)) kFF;
     kthm_budget := Some fp_muIPV;
     kthm_proof := kp_eq_trans TyTwo (k_has_tt (kNil TyTwo)) p_unfold p_cand_ff
  |}.

(* Entry 4: [TyTwo; TyW2] |- has_tt (Cons TyTwo (Var 0) (Var 1)) = bor (Var 0) (has_tt (Var 1)) *)
Definition entry4_has_tt_cons : kthm_entry :=
  let v1 := KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) (KTmVar 1)) in
  let step_outer_ctx := KTmCase (KTmVar 0) kFF (kbor (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0))) in
  let cand1 := ktm_subst0 (KTmMap (FList TyTwo) [TyW2] v1 [k_iter_branch]) step_outer_ctx in
  let sum_prod := TySum TyOne (TyProd TyTwo TyTwo) in
  let p_map1 := KP_Ax (KAx_D5_SumR TyOne (TyProd TyTwo (TyVar 0)) [TyW2] [k_iter_branch] (KTmPair (KTmVar 0) (KTmVar 1))) in
  let p_map2 :=
    kp_cong (TyProd TyTwo TyTwo) sum_prod
      (KTmMap (TyProd TyTwo (TyVar 0)) [TyW2] (KTmPair (KTmVar 0) (KTmVar 1)) [k_iter_branch])
      (KTmInr TyOne (TyProd TyTwo TyTwo) (KTmVar 0))
      (KP_Ax (KAx_D5_Prod TyTwo (TyVar 0) [TyW2] [k_iter_branch] (KTmVar 0) (KTmVar 1)))
  in
  let p_map3 :=
    kp_cong TyTwo sum_prod
      (KTmMap TyTwo [TyW2] (KTmVar 0) [k_iter_branch])
      (KTmInr TyOne (TyProd TyTwo TyTwo) (KTmPair (KTmVar 0) (KTmMap (TyVar 0) [TyW2] (KTmVar 2) [k_iter_branch])))
      (KP_Lemma 2 [KTmVar 0])
  in
  let p_map4 :=
    kp_cong TyTwo sum_prod
      (KTmMap (TyVar 0) [TyW2] (KTmVar 1) [k_iter_branch])
      (KTmInr TyOne (TyProd TyTwo TyTwo) (KTmPair (KTmVar 1) (KTmVar 0)))
      (KP_Ax (KAx_D5_Var [TyW2] [k_iter_branch] 0 (KTmVar 1)))
  in
  let p_map :=
    kp_eq_trans sum_prod (KTmMap (FList TyTwo) [TyW2] v1 [k_iter_branch])
      p_map1
      (kp_eq_trans sum_prod
         (KTmInr TyOne (TyProd TyTwo TyTwo) (KTmMap (TyProd TyTwo (TyVar 0)) [TyW2] (KTmPair (KTmVar 0) (KTmVar 1)) [k_iter_branch]))
         p_map2
         (kp_eq_trans sum_prod
            (KTmInr TyOne (TyProd TyTwo TyTwo) (KTmPair (KTmMap TyTwo [TyW2] (KTmVar 0) [k_iter_branch]) (KTmMap (TyVar 0) [TyW2] (KTmVar 1) [k_iter_branch])))
            p_map3 p_map4))
  in
  let p_cand1 := kp_cong sum_prod TyTwo (KTmMap (FList TyTwo) [TyW2] v1 [k_iter_branch]) step_outer_ctx p_map in
  let p_beta := KP_Ax (KAx_D3_BetaR TyOne (KTmPair (KTmVar 0) (k_has_tt (KTmVar 1))) kFF (kbor (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0)))) in
  let p_fst :=
    kp_cong TyTwo TyTwo
      (KTmFst (KTmPair (KTmVar 0) (k_has_tt (KTmVar 1))))
      (kbor (KTmVar 0) (KTmSnd (KTmPair (KTmVar 1) (k_has_tt (KTmVar 2)))))
      (KP_Ax (KAx_D2_Fst (KTmVar 0) (k_has_tt (KTmVar 1))))
  in
  let p_snd :=
    kp_cong TyTwo TyTwo
      (KTmSnd (KTmPair (KTmVar 0) (k_has_tt (KTmVar 1))))
      (kbor (KTmVar 1) (KTmVar 0))
      (KP_Ax (KAx_D2_Snd (KTmVar 0) (k_has_tt (KTmVar 1))))
  in
  let p_cand_bor :=
    kp_eq_trans TyTwo cand1 p_cand1
      (kp_eq_trans TyTwo
         (KTmCase (KTmInr TyOne (TyProd TyTwo TyTwo) (KTmPair (KTmVar 0) (k_has_tt (KTmVar 1)))) kFF (kbor (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0))))
         p_beta
         (kp_eq_trans TyTwo
            (kbor (KTmFst (KTmPair (KTmVar 0) (k_has_tt (KTmVar 1)))) (KTmSnd (KTmPair (KTmVar 0) (k_has_tt (KTmVar 1)))))
            p_fst p_snd))
  in
  let p_guard := KP_Lemma 1 [cand1] in
  let p_unfold := KP_ImpE (KP_Ax (KAx_I1 (FList TyTwo) TyTwo v1 k_step kTT)) p_guard in
  {| kthm_ctx := [TyTwo; TyW2];
     kthm_goal := KFmEq TyTwo (k_has_tt (kCons TyTwo (KTmVar 0) (KTmVar 1))) (kbor (KTmVar 0) (k_has_tt (KTmVar 1)));
     kthm_budget := Some fp_muIPV;
     kthm_proof := kp_eq_trans TyTwo (k_has_tt (kCons TyTwo (KTmVar 0) (KTmVar 1))) p_unfold p_cand_bor
  |}.

(* Entry 5: [TyW2; TyTwo] |- exists w, forall w_star, band mask (has_tt w_star) = tt -> band mask (has_tt w) = tt *)
Definition entry5_has_tt_kpt : kthm_entry :=
  let body_exists :=
    KFmForall TyW2
      (KFmImp
         (KFmEq TyTwo (kband (KTmVar 3) (k_has_tt (KTmVar 0))) kTT)
         (KFmEq TyTwo (kband (KTmVar 3) (k_has_tt (KTmVar 1))) kTT))
  in
  let w_wit := kCons TyTwo kTT (kNil TyTwo) in
  let p_hw :=
    kp_eq_trans TyTwo (k_has_tt w_wit)
      (KP_Lemma 4 [kTT; kNil TyTwo])
      (KP_Ax (KAx_D3_BetaR TyOne KTmUnit (ktm_shift (k_has_tt (kNil TyTwo))) kTT))
  in
  let br_ff :=
    let p_band1 :=
      kp_cong TyTwo TyTwo (KTmVar 2)
        (kband (KTmVar 0) (k_has_tt (KTmVar 1)))
        (KP_Hyp 0)
    in
    let p_band2 := KP_Ax (KAx_D3_BetaL TyOne KTmUnit kFF (ktm_shift (k_has_tt (KTmVar 0)))) in
    let p_tt_ff :=
      kp_eq_trans TyTwo kTT
        (kp_eq_sym TyTwo (kband (KTmVar 2) (k_has_tt (KTmVar 0))) (KP_Hyp 1))
        (kp_eq_trans TyTwo (kband (KTmVar 2) (k_has_tt (KTmVar 0))) p_band1 p_band2)
    in
    let p_ff_tt := kp_eq_sym TyTwo kTT p_tt_ff in
    let p_bot := KP_ImpE (KP_Ax (KAx_D3_Disj KTmUnit KTmUnit)) p_ff_tt in
    KP_BotE (KFmEq TyTwo (kband (KTmVar 2) (k_has_tt w_wit)) kTT) p_bot
  in
  let br_tt :=
    let p_band1 :=
      kp_cong TyTwo TyTwo (KTmVar 2)
        (kband (KTmVar 0) (k_has_tt w_wit))
        (KP_Hyp 0)
    in
    let p_band2 := KP_Ax (KAx_D3_BetaR TyOne KTmUnit kFF (ktm_shift (k_has_tt w_wit))) in
    kp_eq_trans TyTwo (kband (KTmVar 2) (k_has_tt w_wit))
      p_band1 (kp_eq_trans TyTwo (kband kTT (k_has_tt w_wit)) p_band2 p_hw)
  in
  let p_inner :=
    KP_ForallI TyW2
      (KP_ImpI (KFmEq TyTwo (kband (KTmVar 2) (k_has_tt (KTmVar 0))) kTT)
         (KP_OrE (KP_Lemma 0 [KTmVar 2]) br_ff br_tt))
  in
  {| kthm_ctx := [TyW2; TyTwo];
     kthm_goal := KFmExists TyW2 body_exists;
     kthm_budget := Some fp_muPV;
     kthm_proof := KP_ExistsI TyW2 body_exists w_wit p_inner
  |}.

Definition has_tt_module : list kthm_entry :=
  [ entry0_two_exhaust;
    entry1_two_norm_le_tt;
    entry2_two_map_id;
    entry3_has_tt_nil;
    entry4_has_tt_cons;
    entry5_has_tt_kpt ].

Lemma dbg0 : check_module [entry0_two_exhaust] = true. Proof. vm_compute. reflexivity. Qed.
Lemma dbg1 : check_module [entry0_two_exhaust; entry1_two_norm_le_tt] = true. Proof. vm_compute. reflexivity. Qed.
Lemma dbg2 : check_module [entry0_two_exhaust; entry1_two_norm_le_tt; entry2_two_map_id] = true. Proof. vm_compute. reflexivity. Qed.
Lemma dbg3 : check_module [entry0_two_exhaust; entry1_two_norm_le_tt; entry2_two_map_id; entry3_has_tt_nil] = true. Proof. vm_compute. reflexivity. Qed.
Lemma dbg4 : check_module [entry0_two_exhaust; entry1_two_norm_le_tt; entry2_two_map_id; entry3_has_tt_nil; entry4_has_tt_cons] = true. Proof. vm_compute. reflexivity. Qed.

Lemma has_tt_module_valid : module_valid has_tt_module.
Proof.
  apply check_module_sound.
  vm_compute. reflexivity.
Qed.

Theorem has_tt_nil : muIPV_prv [] (FmEq TyTwo (has_tt (TmNil TyTwo)) TmFF).
Proof.
  destruct has_tt_module_valid as (_ & _ & _ & H & _).
  exact H.
Qed.

Theorem has_tt_cons :
  muIPV_prv [TyTwo; TyW2]
    (FmEq TyTwo (has_tt (TmCons TyTwo (TmVar 0) (TmVar 1))) (bor (TmVar 0) (has_tt (TmVar 1)))).
Proof.
  destruct has_tt_module_valid as (_ & _ & _ & _ & H & _).
  exact H.
Qed.

Theorem has_tt_kpt :
  muPV_prv [TyW2; TyTwo]
    (FmExists TyW2 (FmForall TyW2
      (FmImp (FmEq TyTwo (band (TmVar 3) (has_tt (TmVar 0))) TmTT)
             (FmEq TyTwo (band (TmVar 3) (has_tt (TmVar 1))) TmTT)))).
Proof.
  destruct has_tt_module_valid as (_ & _ & _ & _ & _ & H & _).
  exact H.
Qed.
