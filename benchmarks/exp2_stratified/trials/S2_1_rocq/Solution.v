From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Local Definition s2_fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Local Definition s2_bnot (x : tm) : tm := TmCase x TmTT TmFF.
Local Definition s2_band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Local Definition s2_bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (s2_bnot b)).

Definition word_parity (w : tm) : tm :=
  TmIter (FList TyTwo) TyTwo w
    (TmCase (TmVar 0) TmFF (s2_bxor (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
    TmTT.

Local Definition mask_bits_b (m w bnd : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w
    (TmCase (TmVar 0)
      (TmNil TyTwo)
      (TmCons TyTwo (s2_band (tm_shift (tm_shift m)) (TmFst (TmVar 0))) (TmSnd (TmVar 0))))
    bnd.

Definition mask_bits (m w : tm) : tm := mask_bits_b m w w.

Local Fixpoint ktm_ren (r : nat -> nat) (t : ktm) : ktm :=
  match t with
  | KTmVar x => KTmVar (r x)
  | KTmAbsurd s u => KTmAbsurd s (ktm_ren r u)
  | KTmUnit => KTmUnit
  | KTmPair a b => KTmPair (ktm_ren r a) (ktm_ren r b)
  | KTmFst u => KTmFst (ktm_ren r u)
  | KTmSnd u => KTmSnd (ktm_ren r u)
  | KTmInl a b u => KTmInl a b (ktm_ren r u)
  | KTmInr a b u => KTmInr a b (ktm_ren r u)
  | KTmCase u a b => KTmCase (ktm_ren r u) (ktm_ren (up_ren r) a) (ktm_ren (up_ren r) b)
  | KTmIn F u => KTmIn F (ktm_ren r u)
  | KTmOut u => KTmOut (ktm_ren r u)
  | KTmMap G alphas v bs => KTmMap G alphas (ktm_ren r v) (map (ktm_ren (up_ren r)) bs)
  | KTmNorm u => KTmNorm (ktm_ren r u)
  | KTmAdd m n => KTmAdd (ktm_ren r m) (ktm_ren r n)
  | KTmMul m n => KTmMul (ktm_ren r m) (ktm_ren r n)
  | KTmIter F sig u step b => KTmIter F sig (ktm_ren r u) (ktm_ren (up_ren r) step) (ktm_ren r b)
  end.

Local Definition ktm_shift (t : ktm) : ktm := ktm_ren S t.

Local Definition kTmFF : ktm := KTmInl TyOne TyOne KTmUnit.
Local Definition kTmTT : ktm := KTmInr TyOne TyOne KTmUnit.
Local Definition kBnot (x : ktm) : ktm := KTmCase x kTmTT kTmFF.
Local Definition kBand (a b : ktm) : ktm := KTmCase a kTmFF (ktm_shift b).
Local Definition kBxor (a b : ktm) : ktm := KTmCase a (ktm_shift b) (ktm_shift (kBnot b)).
Local Definition kTmZeroN1 : ktm := KTmIn FN1 (KTmInl TyOne TyN1 KTmUnit).
Local Definition kTmSucc (n : ktm) : ktm := KTmIn FN1 (KTmInr TyOne TyN1 n).
Local Definition kTmNil (a : ty) : ktm := KTmIn (FList a) (KTmInl TyOne (TyProd a (TyList a)) KTmUnit).
Local Definition kTmCons (a : ty) (h t : ktm) : ktm := KTmIn (FList a) (KTmInr TyOne (TyProd a (TyList a)) (KTmPair h t)).

Local Definition wp_step : ktm :=
  KTmCase (KTmVar 0) kTmFF (kBxor (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0))).

Local Definition kword_parity (w : ktm) : ktm :=
  KTmIter (FList TyTwo) TyTwo w wp_step kTmTT.

Local Definition mb_step (m : ktm) : ktm :=
  KTmCase (KTmVar 0)
    (kTmNil TyTwo)
    (kTmCons TyTwo (kBand (ktm_shift (ktm_shift m)) (KTmFst (KTmVar 0))) (KTmSnd (KTmVar 0))).

Local Definition kmask_bits_b (m w bnd : ktm) : ktm :=
  KTmIter (FList TyTwo) TyW2 w (mb_step m) bnd.

Local Definition kmask_bits (m w : ktm) : ktm := kmask_bits_b m w w.

Local Definition kp_sym (sig : ty) (s t : ktm) (p : kproof) : kproof :=
  KP_EqE (KFmEq sig (KTmVar 0) (ktm_shift s)) p (KP_EqI s).

Local Definition kp_trans (sig : ty) (s : ktm) (p12 p23 : kproof) : kproof :=
  KP_EqE (KFmEq sig (ktm_shift s) (KTmVar 0)) p23 p12.

(* Entry 0: [TyTwo] |- x = FF \/ x = TT *)
Local Definition kp_two_exhaust : kproof :=
  let g_ex := KFmOr (KFmEq TyTwo (KTmVar 0) kTmFF) (KFmEq TyTwo (KTmVar 0) kTmTT) in
  let p1L := KP_OrI1 (KP_EqE (KFmEq TyTwo (KTmVar 2) (KTmInl TyOne TyOne (KTmVar 0))) (KP_Ax (KAx_D1_One (KTmVar 0))) (KP_Hyp 0)) (KFmEq TyTwo (KTmVar 1) kTmTT) in
  let p1R := KP_OrI2 (KFmEq TyTwo (KTmVar 1) kTmFF) (KP_EqE (KFmEq TyTwo (KTmVar 2) (KTmInr TyOne TyOne (KTmVar 0))) (KP_Ax (KAx_D1_One (KTmVar 0))) (KP_Hyp 0)) in
  let p1 := KP_OrE (KP_Ax (KAx_D3_Exhaust (KTmVar 0))) (KP_ExistsE g_ex (KP_Hyp 0) p1L) (KP_ExistsE g_ex (KP_Hyp 0) p1R) in
  let p2L := KP_OrI1 (kp_sym TyTwo kTmFF (KTmVar 1) (KP_EqE (KFmEq TyTwo (KTmInl TyOne TyOne (KTmVar 0)) (KTmVar 2)) (KP_Ax (KAx_D1_One (KTmVar 0))) (KP_Hyp 0))) (KFmEq TyTwo (KTmVar 1) kTmTT) in
  let p2R := KP_OrI2 (KFmEq TyTwo (KTmVar 1) kTmFF) (kp_sym TyTwo kTmTT (KTmVar 1) (KP_EqE (KFmEq TyTwo (KTmInr TyOne TyOne (KTmVar 0)) (KTmVar 2)) (KP_Ax (KAx_D1_One (KTmVar 0))) (KP_Hyp 0))) in
  let p2 := KP_OrE (KP_Ax (KAx_D3_Exhaust (KTmVar 0))) (KP_ExistsE g_ex (KP_Hyp 0) p2L) (KP_ExistsE g_ex (KP_Hyp 0) p2R) in
  match synth_proof [] [TyTwo] [] p1 with
  | Some _ => p1
  | None => p2
  end.

(* Entry 1: [TyTwo] |- band FF x = FF *)
Local Definition kp_band_ff_l : kproof :=
  KP_Ax (KAx_D3_BetaL TyOne KTmUnit kTmFF (KTmVar 1)).

(* Entry 2: [TyTwo] |- band TT x = x *)
Local Definition kp_band_tt_l : kproof :=
  KP_Ax (KAx_D3_BetaR TyOne KTmUnit kTmFF (KTmVar 1)).

(* Entry 3: [TyTwo] |- bxor FF x = x *)
Local Definition kp_bxor_ff_l : kproof :=
  KP_Ax (KAx_D3_BetaL TyOne KTmUnit (KTmVar 1) (ktm_shift (kBnot (KTmVar 0)))).

(* Entry 4: [TyTwo] |- bxor TT x = bnot x *)
Local Definition kp_bxor_tt_l : kproof :=
  KP_Ax (KAx_D3_BetaR TyOne KTmUnit (KTmVar 1) (ktm_shift (kBnot (KTmVar 0)))).

(* Entry 5: [TyTwo] |- band x FF = FF *)
Local Definition kp_band_ff_r : kproof :=
  let phi := KFmEq TyTwo (kBand (KTmVar 0) kTmFF) kTmFF in
  let p_ff := KP_EqE phi (kp_sym TyTwo (KTmVar 0) kTmFF (KP_Hyp 0)) (KP_Lemma 1 [kTmFF]) in
  let p_tt := KP_EqE phi (kp_sym TyTwo (KTmVar 0) kTmTT (KP_Hyp 0)) (KP_Lemma 2 [kTmFF]) in
  KP_OrE (KP_Lemma 0 [KTmVar 0]) p_ff p_tt.

(* Entry 6: [TyTwo; TyTwo; TyTwo] |- bxor (band m a) (band m b) = band m (bxor a b) *)
Local Definition kp_band_bxor_dist : kproof :=
  let m := KTmVar 0 in
  let a := KTmVar 1 in
  let b := KTmVar 2 in
  let phi_m := KFmEq TyTwo (kBxor (kBand (KTmVar 0) (KTmVar 2)) (kBand (KTmVar 0) (KTmVar 3))) (kBand (KTmVar 0) (kBxor (KTmVar 2) (KTmVar 3))) in
  (* m = FF *)
  let p_ff_1 := KP_Lemma 1 [a] in
  let p_ff_2 := KP_Lemma 1 [b] in
  let p_ff_3 := KP_Lemma 3 [kTmFF] in
  let p_ff_4 := KP_Lemma 1 [kBxor a b] in
  let p_ff_l1 := KP_EqE (KFmEq TyTwo (kBxor (KTmVar 0) (kBand kTmFF (ktm_shift b))) kTmFF) (kp_sym TyTwo (kBand kTmFF a) kTmFF p_ff_1)
                   (KP_EqE (KFmEq TyTwo (kBxor kTmFF (KTmVar 0)) kTmFF) (kp_sym TyTwo (kBand kTmFF b) kTmFF p_ff_2) p_ff_3) in
  let p_ff_eq := kp_trans TyTwo (kBxor (kBand kTmFF a) (kBand kTmFF b)) p_ff_l1 (kp_sym TyTwo (kBand kTmFF (kBxor a b)) kTmFF p_ff_4) in
  let p_ff := KP_EqE phi_m (kp_sym TyTwo m kTmFF (KP_Hyp 0)) p_ff_eq in
  (* m = TT *)
  let p_tt_1 := KP_Lemma 2 [a] in
  let p_tt_2 := KP_Lemma 2 [b] in
  let p_tt_4 := KP_Lemma 2 [kBxor a b] in
  let p_tt_eq :=
    KP_EqE (KFmEq TyTwo (kBxor (KTmVar 0) (kBand kTmTT (ktm_shift b))) (kBand kTmTT (kBxor (ktm_shift a) (ktm_shift b))))
      (kp_sym TyTwo (kBand kTmTT a) a p_tt_1)
      (KP_EqE (KFmEq TyTwo (kBxor (ktm_shift a) (KTmVar 0)) (kBand kTmTT (kBxor (ktm_shift a) (ktm_shift b))))
         (kp_sym TyTwo (kBand kTmTT b) b p_tt_2)
         (KP_EqE (KFmEq TyTwo (kBxor (ktm_shift a) (ktm_shift b)) (KTmVar 0))
            (kp_sym TyTwo (kBand kTmTT (kBxor a b)) (kBxor a b) p_tt_4)
            (KP_EqI (kBxor a b)))) in
  let p_tt := KP_EqE phi_m (kp_sym TyTwo m kTmTT (KP_Hyp 0)) p_tt_eq in
  KP_OrE (KP_Lemma 0 [m]) p_ff p_tt.

(* Entry 7: [] |- ||FF|| <= ||TT|| *)
Local Definition kp_norm_ff_le_tt : kproof :=
  let eq_l := KP_Ax (KAx_N2_Inl TyOne KTmUnit) in
  let eq_r := KP_Ax (KAx_N2_Inr TyOne KTmUnit) in
  let eq_lt := kp_trans TyN1 (KTmNorm kTmFF) eq_l (kp_sym TyN1 (KTmNorm kTmTT) (kTmSucc (KTmNorm KTmUnit)) eq_r) in
  let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (KTmNorm kTmTT)) (kp_sym TyN1 (KTmNorm kTmFF) (KTmNorm kTmTT) eq_lt) (KP_Ax (KAx_S1 (KTmNorm kTmTT))) in
  let z := KTmNorm KTmUnit in
  let p2a := KP_ImpE (KP_Ax (KAx_S3_R TyOne z z)) (KP_Ax (KAx_S1 z)) in
  let p2b := KP_ImpE (KP_Ax (KAx_S4 z (kTmSucc z))) p2a in
  let p2 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (KTmNorm kTmTT)) (kp_sym TyN1 (KTmNorm kTmFF) z eq_l)
              (KP_EqE (KFmSub TyN1 TyN1 z (KTmVar 0)) (kp_sym TyN1 (KTmNorm kTmTT) (kTmSucc z) eq_r) p2b) in
  match synth_proof [] [] [] p1 with
  | Some _ => p1
  | None => p2
  end.

(* Entry 8: [TyTwo; TyTwo] |- ||band m b|| <= ||b|| *)
Local Definition kp_norm_band_le : kproof :=
  let m := KTmVar 0 in
  let b := KTmVar 1 in
  let phi_m := KFmSub TyN1 TyN1 (KTmNorm (kBand (KTmVar 0) (KTmVar 2))) (KTmNorm (KTmVar 2)) in
  (* m = TT *)
  let p_tt_eq := KP_Lemma 2 [b] in
  let p_tt_sub := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm (ktm_shift b))) (kp_sym TyTwo (kBand kTmTT b) b p_tt_eq) (KP_Ax (KAx_S1 (KTmNorm b))) in
  let p_tt := KP_EqE phi_m (kp_sym TyTwo m kTmTT (KP_Hyp 0)) p_tt_sub in
  (* m = FF *)
  let phi_b := KFmSub TyN1 TyN1 (KTmNorm (kBand kTmFF (KTmVar 0))) (KTmNorm (KTmVar 0)) in
  let p_ff_bf :=
    let p_eq := KP_Lemma 1 [kTmFF] in
    let p_sub := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm kTmFF)) (kp_sym TyTwo (kBand kTmFF kTmFF) kTmFF p_eq) (KP_Ax (KAx_S1 (KTmNorm kTmFF))) in
    KP_EqE phi_b (kp_sym TyTwo b kTmFF (KP_Hyp 0)) p_sub in
  let p_ff_bt :=
    let p_eq := KP_Lemma 1 [kTmTT] in
    let p_sub := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm kTmTT)) (kp_sym TyTwo (kBand kTmFF kTmTT) kTmFF p_eq) (KP_Lemma 7 []) in
    KP_EqE phi_b (kp_sym TyTwo b kTmTT (KP_Hyp 0)) p_sub in
  let p_ff_sub := KP_OrE (KP_Lemma 0 [b]) p_ff_bf p_ff_bt in
  let p_ff := KP_EqE phi_m (kp_sym TyTwo m kTmFF (KP_Hyp 0)) p_ff_sub in
  KP_OrE (KP_Lemma 0 [m]) p_ff p_tt.

(* Helper: TmMap (TySum TyOne TyOne) x bs = x *)
Local Definition mk_map_two_id (x : ktm) (alphas : list ty) (bs : list ktm) : kproof :=
  let bs' := map (ktm_ren (up_ren S)) bs in
  let phi := KFmEq TyTwo (KTmMap (TySum TyOne TyOne) alphas (KTmVar 0) bs') (KTmVar 0) in
  let p_ff :=
    let p1 := KP_Ax (KAx_D5_SumL TyOne TyOne alphas bs KTmUnit) in
    let p2 := KP_Ax (KAx_D5_One alphas bs) in
    let p_eq := KP_EqE (KFmEq TyTwo (KTmMap (TySum TyOne TyOne) alphas kTmFF bs') (KTmInl TyOne TyOne (KTmVar 0))) p2 p1 in
    KP_EqE phi (kp_sym TyTwo x kTmFF (KP_Hyp 0)) p_eq in
  let p_tt :=
    let p1 := KP_Ax (KAx_D5_SumR TyOne TyOne alphas bs KTmUnit) in
    let p2 := KP_Ax (KAx_D5_One alphas bs) in
    let p_eq := KP_EqE (KFmEq TyTwo (KTmMap (TySum TyOne TyOne) alphas kTmTT bs') (KTmInr TyOne TyOne (KTmVar 0))) p2 p1 in
    KP_EqE phi (kp_sym TyTwo x kTmTT (KP_Hyp 0)) p_eq in
  KP_OrE (KP_Lemma 0 [x]) p_ff p_tt.

(* Entry 9: [] |- word_parity (TmNil TyTwo) = FF *)
Local Definition kp_word_parity_nil : kproof :=
  let v_nil := KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit in
  let ib := KTmIter (FList TyTwo) TyTwo (KTmVar 0) (ktm_ren (up_ren S) wp_step) (ktm_shift kTmTT) in
  let g2 := TyProd (ty_shift TyTwo) (TyVar 0) in
  let p_map1 := KP_Ax (KAx_D5_SumL TyOne g2 [TyW2] [ib] KTmUnit) in
  let p_map2 := KP_Ax (KAx_D5_One [TyW2] [ib]) in
  let p_map := KP_EqE (KFmEq (TySum TyOne (TyProd TyTwo TyTwo)) (KTmMap (FList TyTwo) [TyW2] v_nil [ib]) (KTmInl TyOne (TyProd TyTwo TyTwo) (KTmVar 0))) p_map2 p_map1 in
  let v_mapped := KTmInl TyOne (TyProd TyTwo TyTwo) KTmUnit in
  let br_r := kBxor (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0)) in
  let p_beta := KP_Ax (KAx_D3_BetaL (TyProd TyTwo TyTwo) KTmUnit kTmFF br_r) in
  let k_cand := KTmCase (KTmMap (FList TyTwo) [TyW2] v_nil [ib]) kTmFF br_r in
  let p_cand := KP_EqE (KFmEq TyTwo (KTmCase (KTmVar 0) kTmFF br_r) kTmFF) (kp_sym (TySum TyOne (TyProd TyTwo TyTwo)) (KTmMap (FList TyTwo) [TyW2] v_nil [ib]) v_mapped p_map) p_beta in
  let p_guard := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm kTmTT)) (kp_sym TyTwo k_cand kTmFF p_cand) (KP_Lemma 7 []) in
  let p_i1 := KP_ImpE (KP_Ax (KAx_I1 (FList TyTwo) TyTwo v_nil wp_step kTmTT)) p_guard in
  kp_trans TyTwo (kword_parity (kTmNil TyTwo)) p_i1 p_cand.

(* Entry 10: [TyTwo; TyW2] |- word_parity (Cons b w') = bxor b (word_parity w') *)
Local Definition kp_word_parity_cons : kproof :=
  let b := KTmVar 0 in
  let w' := KTmVar 1 in
  let v_cons := KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair b w') in
  let ib := KTmIter (FList TyTwo) TyTwo (KTmVar 0) (ktm_ren (up_ren S) wp_step) (ktm_shift kTmTT) in
  let ib_s := ktm_ren (up_ren S) ib in
  let g2 := TyProd (ty_shift TyTwo) (TyVar 0) in
  let p_sumr := KP_Ax (KAx_D5_SumR TyOne g2 [TyW2] [ib] (KTmPair b w')) in
  let p_prod := KP_Ax (KAx_D5_Prod (ty_shift TyTwo) (TyVar 0) [TyW2] [ib] b w') in
  let p_hd := mk_map_two_id b [TyW2] [ib] in
  let p_tl := KP_Ax (KAx_D5_Var [TyW2] [ib] 0 w') in
  let p_pair1 := KP_EqE (KFmEq (TyProd TyTwo TyTwo) (KTmMap g2 (KTmPair (ktm_shift b) (ktm_shift w')) [ib_s]) (KTmPair (KTmVar 0) (KTmMap (TyVar 0) (ktm_shift w') [ib_s]))) p_hd p_prod in
  let p_pair2 := KP_EqE (KFmEq (TyProd TyTwo TyTwo) (KTmMap g2 (KTmPair (ktm_shift b) (ktm_shift w')) [ib_s]) (KTmPair (ktm_shift b) (KTmVar 0))) p_tl p_pair1 in
  let p_map := KP_EqE (KFmEq (TySum TyOne (TyProd TyTwo TyTwo)) (KTmMap (FList TyTwo) [TyW2] (ktm_shift v_cons) [ib_s]) (KTmInr TyOne (TyProd TyTwo TyTwo) (KTmVar 0))) p_pair2 p_sumr in
  let pr := KTmPair b (kword_parity w') in
  let v_mapped := KTmInr TyOne (TyProd TyTwo TyTwo) pr in
  let br_r := kBxor (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0)) in
  let p_beta := KP_Ax (KAx_D3_BetaR TyOne pr kTmFF br_r) in
  let p_fst := KP_Ax (KAx_D2_Fst b (kword_parity w')) in
  let p_snd := KP_Ax (KAx_D2_Snd b (kword_parity w')) in
  let p_rhs1 := KP_EqE (KFmEq TyTwo (KTmCase (ktm_shift v_mapped) kTmFF br_r) (kBxor (KTmVar 0) (KTmSnd (ktm_shift pr)))) p_fst p_beta in
  let p_rhs2 := KP_EqE (KFmEq TyTwo (KTmCase (ktm_shift v_mapped) kTmFF br_r) (kBxor (ktm_shift b) (KTmVar 0))) p_snd p_rhs1 in
  let k_cand := KTmCase (KTmMap (FList TyTwo) [TyW2] v_cons [ib]) kTmFF br_r in
  let p_cand := KP_EqE (KFmEq TyTwo (KTmCase (KTmVar 0) kTmFF br_r) (kBxor (ktm_shift b) (kword_parity (ktm_shift w'))))
                  (kp_sym (TySum TyOne (TyProd TyTwo TyTwo)) (KTmMap (FList TyTwo) [TyW2] v_cons [ib]) v_mapped p_map) p_rhs2 in
  let p_guard :=
    let p_g_ff := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm kTmTT)) (kp_sym TyTwo k_cand kTmFF (KP_Hyp 0)) (KP_Lemma 7 []) in
    let p_g_tt := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm kTmTT)) (kp_sym TyTwo k_cand kTmTT (KP_Hyp 0)) (KP_Ax (KAx_S1 (KTmNorm kTmTT))) in
    KP_OrE (KP_Lemma 0 [k_cand]) p_g_ff p_g_tt in
  let p_i1 := KP_ImpE (KP_Ax (KAx_I1 (FList TyTwo) TyTwo v_cons wp_step kTmTT)) p_guard in
  kp_trans TyTwo (kword_parity (kTmCons TyTwo b w')) p_i1 p_cand.

Local Definition mk_mask_bits_b_nil (m bnd : ktm) : kproof :=
  let v_nil := KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit in
  let step_m := mb_step m in
  let ib := KTmIter (FList TyTwo) TyW2 (KTmVar 0) (ktm_ren (up_ren S) step_m) (ktm_shift bnd) in
  let ib_s := ktm_ren (up_ren S) ib in
  let g2 := TyProd (ty_shift TyTwo) (TyVar 0) in
  let p_map1 := KP_Ax (KAx_D5_SumL TyOne g2 [TyW2] [ib] KTmUnit) in
  let p_map2 := KP_Ax (KAx_D5_One [TyW2] [ib]) in
  let p_map := KP_EqE (KFmEq (TySum TyOne (TyProd TyTwo TyW2)) (KTmMap (FList TyTwo) [TyW2] v_nil [ib_s]) (KTmInl TyOne (TyProd TyTwo TyW2) (KTmVar 0))) p_map2 p_map1 in
  let v_mapped := KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit in
  let br_r := kTmCons TyTwo (kBand (ktm_shift m) (KTmFst (KTmVar 0))) (KTmSnd (KTmVar 0)) in
  let br_rs := ktm_ren (up_ren S) br_r in
  let p_beta := KP_Ax (KAx_D3_BetaL (TyProd TyTwo TyW2) KTmUnit (kTmNil TyTwo) br_r) in
  let k_cand := KTmCase (KTmMap (FList TyTwo) [TyW2] v_nil [ib]) (kTmNil TyTwo) br_r in
  let p_cand := KP_EqE (KFmEq TyW2 (KTmCase (KTmVar 0) (kTmNil TyTwo) br_rs) (kTmNil TyTwo))
                  (kp_sym (TySum TyOne (TyProd TyTwo TyW2)) (KTmMap (FList TyTwo) [TyW2] v_nil [ib]) v_mapped p_map) p_beta in
  let p_guard := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm (ktm_shift bnd)))
                   (kp_sym TyW2 k_cand (kTmNil TyTwo) p_cand) (KP_Hyp 0) in
  let p_i1 := KP_ImpE (KP_Ax (KAx_I1 (FList TyTwo) TyW2 v_nil step_m bnd)) p_guard in
  kp_trans TyW2 (kmask_bits_b m (kTmNil TyTwo) bnd) p_i1 p_cand.

(* Entry 11: [TyTwo] |- mask_bits m Nil = Nil *)
Local Definition kp_mask_bits_nil : kproof :=
  let m := KTmVar 0 in
  let v_nil := KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit in
  let step_m := mb_step m in
  let ib := KTmIter (FList TyTwo) TyW2 (KTmVar 0) (ktm_ren (up_ren S) step_m) (ktm_shift (kTmNil TyTwo)) in
  let ib_s := ktm_ren (up_ren S) ib in
  let g2 := TyProd (ty_shift TyTwo) (TyVar 0) in
  let p_map1 := KP_Ax (KAx_D5_SumL TyOne g2 [TyW2] [ib] KTmUnit) in
  let p_map2 := KP_Ax (KAx_D5_One [TyW2] [ib]) in
  let p_map := KP_EqE (KFmEq (TySum TyOne (TyProd TyTwo TyW2)) (KTmMap (FList TyTwo) [TyW2] v_nil [ib_s]) (KTmInl TyOne (TyProd TyTwo TyW2) (KTmVar 0))) p_map2 p_map1 in
  let v_mapped := KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit in
  let br_r := kTmCons TyTwo (kBand (ktm_shift m) (KTmFst (KTmVar 0))) (KTmSnd (KTmVar 0)) in
  let br_rs := ktm_ren (up_ren S) br_r in
  let p_beta := KP_Ax (KAx_D3_BetaL (TyProd TyTwo TyW2) KTmUnit (kTmNil TyTwo) br_r) in
  let k_cand := KTmCase (KTmMap (FList TyTwo) [TyW2] v_nil [ib]) (kTmNil TyTwo) br_r in
  let p_cand := KP_EqE (KFmEq TyW2 (KTmCase (KTmVar 0) (kTmNil TyTwo) br_rs) (kTmNil TyTwo))
                  (kp_sym (TySum TyOne (TyProd TyTwo TyW2)) (KTmMap (FList TyTwo) [TyW2] v_nil [ib]) v_mapped p_map) p_beta in
  let p_guard := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm (kTmNil TyTwo)))
                   (kp_sym TyW2 k_cand (kTmNil TyTwo) p_cand) (KP_Ax (KAx_S1 (KTmNorm (kTmNil TyTwo)))) in
  let p_i1 := KP_ImpE (KP_Ax (KAx_I1 (FList TyTwo) TyW2 v_nil step_m (kTmNil TyTwo))) p_guard in
  kp_trans TyW2 (kmask_bits m (kTmNil TyTwo)) p_i1 p_cand.

(* Entry 12: [TyW2; TyTwo] |- ||Nil|| <= ||bnd|| -> mask_bits_b m Nil bnd = Nil *)
Local Definition kp_mask_bits_b_nil : kproof :=
  KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm (kTmNil TyTwo)) (KTmNorm (KTmVar 0)))
    (mk_mask_bits_b_nil (KTmVar 1) (KTmVar 0)).

(* Entry 13: [TyW2; TyTwo] |- ||Nil|| <= ||bnd|| -> ||mask_bits_b m Nil bnd|| <= ||Nil|| *)
Local Definition kp_mask_bits_b_nil_norm : kproof :=
  let bnd := KTmVar 0 in
  let m := KTmVar 1 in
  let p_eq := KP_ImpE (KP_Lemma 12 [bnd; m]) (KP_Hyp 0) in
  KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm (kTmNil TyTwo)) (KTmNorm bnd))
    (KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm (kTmNil TyTwo)))
       (kp_sym TyW2 (kmask_bits_b m (kTmNil TyTwo) bnd) (kTmNil TyTwo) p_eq)
       (KP_Ax (KAx_S1 (KTmNorm (kTmNil TyTwo))))).

(* Entry 14: [TyW2; TyTwo; TyTwo; TyW2] (bnd=0, m=1, a=2, x'=3) *)
Local Definition kp_mask_bits_b_cons_step : kproof :=
  let bnd := KTmVar 0 in
  let m := KTmVar 1 in
  let a := KTmVar 2 in
  let x' := KTmVar 3 in
  let v_cons := KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair a x') in
  let step_m := mb_step m in
  let ib := KTmIter (FList TyTwo) TyW2 (KTmVar 0) (ktm_ren (up_ren S) step_m) (ktm_shift bnd) in
  let ib_s := ktm_ren (up_ren S) ib in
  let g2 := TyProd (ty_shift TyTwo) (TyVar 0) in
  let p_sumr := KP_Ax (KAx_D5_SumR TyOne g2 [TyW2] [ib] (KTmPair a x')) in
  let p_prod := KP_Ax (KAx_D5_Prod (ty_shift TyTwo) (TyVar 0) [TyW2] [ib] a x') in
  let p_hd := mk_map_two_id a [TyW2] [ib] in
  let p_tl := KP_Ax (KAx_D5_Var [TyW2] [ib] 0 x') in
  let p_pair1 := KP_EqE (KFmEq (TyProd TyTwo TyW2) (KTmMap g2 (KTmPair (ktm_shift a) (ktm_shift x')) [ib_s]) (KTmPair (KTmVar 0) (KTmMap (TyVar 0) (ktm_shift x') [ib_s]))) p_hd p_prod in
  let p_pair2 := KP_EqE (KFmEq (TyProd TyTwo TyW2) (KTmMap g2 (KTmPair (ktm_shift a) (ktm_shift x')) [ib_s]) (KTmPair (ktm_shift a) (KTmVar 0))) p_tl p_pair1 in
  let p_map := KP_EqE (KFmEq (TySum TyOne (TyProd TyTwo TyW2)) (KTmMap (FList TyTwo) [TyW2] (ktm_shift v_cons) [ib_s]) (KTmInr TyOne (TyProd TyTwo TyW2) (KTmVar 0))) p_pair2 p_sumr in
  let rec_r := kmask_bits_b m x' bnd in
  let pr := KTmPair a rec_r in
  let v_mapped := KTmInr TyOne (TyProd TyTwo TyW2) pr in
  let br_r := kTmCons TyTwo (kBand (ktm_shift m) (KTmFst (KTmVar 0))) (KTmSnd (KTmVar 0)) in
  let br_rs := ktm_ren (up_ren S) br_r in
  let p_beta := KP_Ax (KAx_D3_BetaR TyOne pr (kTmNil TyTwo) br_r) in
  let p_fst := KP_Ax (KAx_D2_Fst a rec_r) in
  let p_snd := KP_Ax (KAx_D2_Snd a rec_r) in
  let p_rhs1 := KP_EqE (KFmEq TyW2 (KTmCase (ktm_shift v_mapped) (kTmNil TyTwo) br_rs) (kTmCons TyTwo (kBand (ktm_shift m) (KTmVar 0)) (KTmSnd (ktm_shift pr)))) p_fst p_beta in
  let p_rhs2 := KP_EqE (KFmEq TyW2 (KTmCase (ktm_shift v_mapped) (kTmNil TyTwo) br_rs) (kTmCons TyTwo (kBand (ktm_shift m) (ktm_shift a)) (KTmVar 0))) p_snd p_rhs1 in
  let k_cand := KTmCase (KTmMap (FList TyTwo) [TyW2] v_cons [ib]) (kTmNil TyTwo) br_r in
  let rhs_term := kTmCons TyTwo (kBand m a) rec_r in
  let p_cand := KP_EqE (KFmEq TyW2 (KTmCase (KTmVar 0) (kTmNil TyTwo) br_rs) (ktm_shift rhs_term))
                  (kp_sym (TySum TyOne (TyProd TyTwo TyW2)) (KTmMap (FList TyTwo) [TyW2] v_cons [ib]) v_mapped p_map) p_rhs2 in
  let p_guard := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm (ktm_shift bnd)))
                   (kp_sym TyW2 k_cand rhs_term p_cand) (KP_Hyp 0) in
  let p_i1 := KP_ImpE (KP_Ax (KAx_I1 (FList TyTwo) TyW2 v_cons step_m bnd)) p_guard in
  KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm rhs_term) (KTmNorm bnd))
    (kp_trans TyW2 (kmask_bits_b m (kTmCons TyTwo a x') bnd) p_i1 p_cand).

(* Entry 15: [TyTwo; TyW2; TyW2] (a=0, x=1, y=2) |- x = y -> Cons a x = Cons a y *)
Local Definition kp_cons_cong_r : kproof :=
  let a := KTmVar 0 in
  let x := KTmVar 1 in
  let y := KTmVar 2 in
  KP_ImpI (KFmEq TyW2 x y)
    (KP_EqE (KFmEq TyW2 (kTmCons TyTwo (ktm_shift a) (ktm_shift x)) (kTmCons TyTwo (ktm_shift a) (KTmVar 0)))
       (KP_Hyp 0)
       (KP_EqI (kTmCons TyTwo a x))).

(* Entry 16: [TyTwo; TyTwo; TyW2] (m=0, b=1, w'=2) *)
Local Definition kp_wpm_step_alg : kproof :=
  let m := KTmVar 0 in
  let b := KTmVar 1 in
  let w' := KTmVar 2 in
  let h1 := KFmEq TyW2 (kmask_bits m (kTmCons TyTwo b w')) (kTmCons TyTwo (kBand m b) (kmask_bits m w')) in
  let h2 := KFmEq TyTwo (kword_parity (kmask_bits m w')) (kBand m (kword_parity w')) in
  let p_wp_cons_mb := KP_Lemma 10 [kBand m b; kmask_bits m w'] in
  let p_wp_cons_b := KP_Lemma 10 [b; w'] in
  let p_dist := KP_Lemma 6 [m; b; kword_parity w'] in
  let p_lhs1 := KP_EqE (KFmEq TyTwo (kword_parity (KTmVar 0)) (kBxor (kBand (ktm_shift m) (ktm_shift b)) (kword_parity (kmask_bits (ktm_shift m) (ktm_shift w')))))
                  (kp_sym TyW2 (kmask_bits m (kTmCons TyTwo b w')) (kTmCons TyTwo (kBand m b) (kmask_bits m w')) (KP_Hyp 1))
                  p_wp_cons_mb in
  let p_lhs2 := KP_EqE (KFmEq TyTwo (kword_parity (kmask_bits (ktm_shift m) (kTmCons TyTwo (ktm_shift b) (ktm_shift w'))))
                          (kBxor (kBand (ktm_shift m) (ktm_shift b)) (KTmVar 0)))
                  (KP_Hyp 0) p_lhs1 in
  let p_lhs3 := kp_trans TyTwo (kword_parity (kmask_bits m (kTmCons TyTwo b w'))) p_lhs2 p_dist in
  let p_final := KP_EqE (KFmEq TyTwo (kword_parity (kmask_bits (ktm_shift m) (kTmCons TyTwo (ktm_shift b) (ktm_shift w'))))
                           (kBand (ktm_shift m) (KTmVar 0)))
                   (kp_sym TyTwo (kword_parity (kTmCons TyTwo b w')) (kBxor b (kword_parity w')) p_wp_cons_b) p_lhs3 in
  KP_ImpI h1 (KP_ImpI h2 p_final).

(* Entry 17: [TyTwo] (m=0) *)
Local Definition kp_wpm_base_alg : kproof :=
  let m := KTmVar 0 in
  let p_mb := KP_Lemma 11 [m] in
  let p_wp := KP_Lemma 9 [] in
  let p_bfr := KP_Lemma 5 [m] in
  let p_lhs := KP_EqE (KFmEq TyTwo (kword_parity (KTmVar 0)) kTmFF)
                 (kp_sym TyW2 (kmask_bits m (kTmNil TyTwo)) (kTmNil TyTwo) p_mb) p_wp in
  let p_rhs := KP_EqE (KFmEq TyTwo (kBand (ktm_shift m) (KTmVar 0)) kTmFF)
                 (kp_sym TyTwo (kword_parity (kTmNil TyTwo)) kTmFF p_wp) p_bfr in
  kp_trans TyTwo (kword_parity (kmask_bits m (kTmNil TyTwo))) p_lhs (kp_sym TyTwo (kBand m (kword_parity (kTmNil TyTwo))) kTmFF p_rhs).

Local Definition es_base : list kthm_entry :=
  [ {| kthm_ctx := [TyTwo]; kthm_goal := KFmOr (KFmEq TyTwo (KTmVar 0) kTmFF) (KFmEq TyTwo (KTmVar 0) kTmTT); kthm_proof := kp_two_exhaust; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyTwo]; kthm_goal := KFmEq TyTwo (kBand kTmFF (KTmVar 0)) kTmFF; kthm_proof := kp_band_ff_l; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyTwo]; kthm_goal := KFmEq TyTwo (kBand kTmTT (KTmVar 0)) (KTmVar 0); kthm_proof := kp_band_tt_l; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyTwo]; kthm_goal := KFmEq TyTwo (kBxor kTmFF (KTmVar 0)) (KTmVar 0); kthm_proof := kp_bxor_ff_l; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyTwo]; kthm_goal := KFmEq TyTwo (kBxor kTmTT (KTmVar 0)) (kBnot (KTmVar 0)); kthm_proof := kp_bxor_tt_l; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyTwo]; kthm_goal := KFmEq TyTwo (kBand (KTmVar 0) kTmFF) kTmFF; kthm_proof := kp_band_ff_r; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyTwo; TyTwo; TyTwo]; kthm_goal := KFmEq TyTwo (kBxor (kBand (KTmVar 0) (KTmVar 1)) (kBand (KTmVar 0) (KTmVar 2))) (kBand (KTmVar 0) (kBxor (KTmVar 1) (KTmVar 2))); kthm_proof := kp_band_bxor_dist; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := []; kthm_goal := KFmSub TyN1 TyN1 (KTmNorm kTmFF) (KTmNorm kTmTT); kthm_proof := kp_norm_ff_le_tt; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyTwo; TyTwo]; kthm_goal := KFmSub TyN1 TyN1 (KTmNorm (kBand (KTmVar 0) (KTmVar 1))) (KTmNorm (KTmVar 1)); kthm_proof := kp_norm_band_le; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := []; kthm_goal := KFmEq TyTwo (kword_parity (kTmNil TyTwo)) kTmFF; kthm_proof := kp_word_parity_nil; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyTwo; TyW2]; kthm_goal := KFmEq TyTwo (kword_parity (kTmCons TyTwo (KTmVar 0) (KTmVar 1))) (kBxor (KTmVar 0) (kword_parity (KTmVar 1))); kthm_proof := kp_word_parity_cons; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyTwo]; kthm_goal := KFmEq TyW2 (kmask_bits (KTmVar 0) (kTmNil TyTwo)) (kTmNil TyTwo); kthm_proof := kp_mask_bits_nil; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyW2; TyTwo]; kthm_goal := KFmImp (KFmSub TyN1 TyN1 (KTmNorm (kTmNil TyTwo)) (KTmNorm (KTmVar 0))) (KFmEq TyW2 (kmask_bits_b (KTmVar 1) (kTmNil TyTwo) (KTmVar 0)) (kTmNil TyTwo)); kthm_proof := kp_mask_bits_b_nil; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyW2; TyTwo]; kthm_goal := KFmImp (KFmSub TyN1 TyN1 (KTmNorm (kTmNil TyTwo)) (KTmNorm (KTmVar 0))) (KFmSub TyN1 TyN1 (KTmNorm (kmask_bits_b (KTmVar 1) (kTmNil TyTwo) (KTmVar 0))) (KTmNorm (kTmNil TyTwo))); kthm_proof := kp_mask_bits_b_nil_norm; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyW2; TyTwo; TyTwo; TyW2]; kthm_goal := KFmImp (KFmSub TyN1 TyN1 (KTmNorm (kTmCons TyTwo (kBand (KTmVar 1) (KTmVar 2)) (kmask_bits_b (KTmVar 1) (KTmVar 3) (KTmVar 0)))) (KTmNorm (KTmVar 0))) (KFmEq TyW2 (kmask_bits_b (KTmVar 1) (kTmCons TyTwo (KTmVar 2) (KTmVar 3)) (KTmVar 0)) (kTmCons TyTwo (kBand (KTmVar 1) (KTmVar 2)) (kmask_bits_b (KTmVar 1) (KTmVar 3) (KTmVar 0)))); kthm_proof := kp_mask_bits_b_cons_step; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyTwo; TyW2; TyW2]; kthm_goal := KFmImp (KFmEq TyW2 (KTmVar 1) (KTmVar 2)) (KFmEq TyW2 (kTmCons TyTwo (KTmVar 0) (KTmVar 1)) (kTmCons TyTwo (KTmVar 0) (KTmVar 2))); kthm_proof := kp_cons_cong_r; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyTwo; TyTwo; TyW2]; kthm_goal := KFmImp (KFmEq TyW2 (kmask_bits (KTmVar 0) (kTmCons TyTwo (KTmVar 1) (KTmVar 2))) (kTmCons TyTwo (kBand (KTmVar 0) (KTmVar 1)) (kmask_bits (KTmVar 0) (KTmVar 2)))) (KFmImp (KFmEq TyTwo (kword_parity (kmask_bits (KTmVar 0) (KTmVar 2))) (kBand (KTmVar 0) (kword_parity (KTmVar 2)))) (KFmEq TyTwo (kword_parity (kmask_bits (KTmVar 0) (kTmCons TyTwo (KTmVar 1) (KTmVar 2)))) (kBand (KTmVar 0) (kword_parity (kTmCons TyTwo (KTmVar 1) (KTmVar 2)))))); kthm_proof := kp_wpm_step_alg; kthm_budget := Some s2_fp_ipv |}
  ; {| kthm_ctx := [TyTwo]; kthm_goal := KFmEq TyTwo (kword_parity (kmask_bits (KTmVar 0) (kTmNil TyTwo))) (kBand (KTmVar 0) (kword_parity (kTmNil TyTwo))); kthm_proof := kp_wpm_base_alg; kthm_budget := Some s2_fp_ipv |}
  ].

Local Lemma es_base_valid : module_valid es_base.
Proof.
  apply check_module_sound. vm_compute. reflexivity.
Qed.

Local Lemma k_norm_band_le :
  fp_prv s2_fp_ipv [TyTwo; TyTwo] (FmSub TyN1 TyN1 (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 1))).
Proof.
  pose proof es_base_valid as H.
  destruct H as [_ [_ [_ [_ [_ [_ [_ [_ [H8 _]]]]]]]]]. exact H8.
Qed.

Lemma word_parity_nil :
  fp_prv s2_fp_ipv [] (FmEq TyTwo (word_parity (TmNil TyTwo)) TmFF).
Proof.
  pose proof es_base_valid as H.
  destruct H as [_ [_ [_ [_ [_ [_ [_ [_ [_ [H9 _]]]]]]]]]]. exact H9.
Qed.

Lemma word_parity_cons :
  fp_prv s2_fp_ipv [TyTwo; TyW2]
    (FmEq TyTwo (word_parity (TmCons TyTwo (TmVar 0) (TmVar 1))) (s2_bxor (TmVar 0) (word_parity (TmVar 1)))).
Proof.
  pose proof es_base_valid as H.
  destruct H as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [H10 _]]]]]]]]]]]. exact H10.
Qed.

Lemma mask_bits_nil :
  fp_prv s2_fp_ipv [TyTwo]
    (FmEq TyW2 (mask_bits (TmVar 0) (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  pose proof es_base_valid as H.
  destruct H as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [H11 _]]]]]]]]]]]]. exact H11.
Qed.

Local Lemma k_mb_nil :
  fp_prv s2_fp_ipv [TyW2; TyTwo]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0)))
       (FmEq TyW2 (mask_bits_b (TmVar 1) (TmNil TyTwo) (TmVar 0)) (TmNil TyTwo))).
Proof.
  pose proof es_base_valid as H.
  destruct H as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [H12 _]]]]]]]]]]]]]. exact H12.
Qed.

Local Lemma k_mb_nil_norm :
  fp_prv s2_fp_ipv [TyW2; TyTwo]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0)))
       (FmSub TyN1 TyN1 (TmNorm (mask_bits_b (TmVar 1) (TmNil TyTwo) (TmVar 0))) (TmNorm (TmNil TyTwo)))).
Proof.
  pose proof es_base_valid as H.
  destruct H as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [H13 _]]]]]]]]]]]]]]. exact H13.
Qed.

Local Lemma k_mb_cons_step :
  fp_prv s2_fp_ipv [TyW2; TyTwo; TyTwo; TyW2]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (s2_band (TmVar 1) (TmVar 2)) (mask_bits_b (TmVar 1) (TmVar 3) (TmVar 0)))) (TmNorm (TmVar 0)))
       (FmEq TyW2 (mask_bits_b (TmVar 1) (TmCons TyTwo (TmVar 2) (TmVar 3)) (TmVar 0))
          (TmCons TyTwo (s2_band (TmVar 1) (TmVar 2)) (mask_bits_b (TmVar 1) (TmVar 3) (TmVar 0))))).
Proof.
  pose proof es_base_valid as H.
  destruct H as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [H14 _]]]]]]]]]]]]]]]. exact H14.
Qed.

Local Lemma k_cons_cong_r :
  fp_prv s2_fp_ipv [TyTwo; TyW2; TyW2]
    (FmImp (FmEq TyW2 (TmVar 1) (TmVar 2))
       (FmEq TyW2 (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmCons TyTwo (TmVar 0) (TmVar 2)))).
Proof.
  pose proof es_base_valid as H.
  destruct H as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [H15 _]]]]]]]]]]]]]]]]. exact H15.
Qed.

Local Lemma k_wpm_step_alg :
  fp_prv s2_fp_ipv [TyTwo; TyTwo; TyW2]
    (FmImp (FmEq TyW2 (mask_bits (TmVar 0) (TmCons TyTwo (TmVar 1) (TmVar 2)))
              (TmCons TyTwo (s2_band (TmVar 0) (TmVar 1)) (mask_bits (TmVar 0) (TmVar 2))))
       (FmImp (FmEq TyTwo (word_parity (mask_bits (TmVar 0) (TmVar 2))) (s2_band (TmVar 0) (word_parity (TmVar 2))))
          (FmEq TyTwo (word_parity (mask_bits (TmVar 0) (TmCons TyTwo (TmVar 1) (TmVar 2))))
             (s2_band (TmVar 0) (word_parity (TmCons TyTwo (TmVar 1) (TmVar 2))))))).
Proof.
  pose proof es_base_valid as H.
  destruct H as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [H16 _]]]]]]]]]]]]]]]]]. exact H16.
Qed.

Local Lemma k_wpm_base_alg :
  fp_prv s2_fp_ipv [TyTwo]
    (FmEq TyTwo (word_parity (mask_bits (TmVar 0) (TmNil TyTwo))) (s2_band (TmVar 0) (word_parity (TmNil TyTwo)))).
Proof.
  pose proof es_base_valid as H.
  destruct H as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [H17 _]]]]]]]]]]]]]]]]]]. exact H17.
Qed.

Local Ltac solve_side :=
  try unfold word_parity, mask_bits, mask_bits_b, s2_bxor, s2_band, s2_bnot;
  repeat (simpl; first [ reflexivity | econstructor | lia ]).

Local Ltac solve_in :=
  simpl; repeat (first [ left; reflexivity | right ]).

Local Ltac weaken_closed_go G phi :=
  lazymatch G with
  | [] => idtac
  | ?rho :: ?G' =>
      change phi with (fm_shift phi);
      apply (ND_Weak Intuitionistic (muPV_axiom Intuitionistic) G' [] rho phi eq_refl);
      weaken_closed_go G' phi
  end.

Local Lemma k_eq_subst_nd : forall (G : ctx) (Delta : list fm) (sig : ty) (s t : ktm) (phi phi_s phi_t : kfm),
  check_module [ {| kthm_ctx := G; kthm_goal := KFmImp (KFmEq sig s t) (KFmImp phi_s phi_t); kthm_proof := KP_ImpI (KFmEq sig s t) (KP_ImpI phi_s (KP_EqE phi (KP_Hyp 1) (KP_Hyp 0))); kthm_budget := Some s2_fp_ipv |} ] = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq sig (erase_ktm s) (erase_ktm t)) ->
  muIPV_nd G Delta (erase_kfm phi_s) ->
  muIPV_nd G Delta (erase_kfm phi_t).
Proof.
  intros G Delta sig s t phi phi_s phi_t Hcm Hwf Heq Hs.
  pose proof (check_module_sound _ Hcm) as Hmv.
  destruct Hmv as [Hev _].
  eapply ND_ImpE; [eapply ND_ImpE; [apply prv_to_ipv; [exact Hwf | exact Hev] | exact Heq] | exact Hs].
Qed.

Local Lemma k_eq_sym_nd : forall (G : ctx) (Delta : list fm) (sig : ty) (s t : ktm),
  check_module [ {| kthm_ctx := G; kthm_goal := KFmImp (KFmEq sig s t) (KFmEq sig t s); kthm_proof := KP_ImpI (KFmEq sig s t) (kp_sym sig s t (KP_Hyp 0)); kthm_budget := Some s2_fp_ipv |} ] = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq sig (erase_ktm s) (erase_ktm t)) ->
  muIPV_nd G Delta (FmEq sig (erase_ktm t) (erase_ktm s)).
Proof.
  intros G Delta sig s t Hcm Hwf Heq.
  pose proof (check_module_sound _ Hcm) as Hmv.
  destruct Hmv as [Hev _].
  eapply ND_ImpE; [apply prv_to_ipv; [exact Hwf | exact Hev] | exact Heq].
Qed.

Local Ltac n1_trans Hxy Hyz :=
  match type of Hxy with
  | muIPV_nd ?G ?Delta (FmSub TyN1 TyN1 ?x ?y) =>
      match type of Hyz with
      | muIPV_nd G Delta (FmSub TyN1 TyN1 y ?z) =>
          let Hx := fresh in let Hy := fresh in let Hz := fresh in
          assert (Hx : has_type G x TyN1) by solve_side;
          assert (Hy : has_type G y TyN1) by solve_side;
          assert (Hz : has_type G z TyN1) by solve_side;
          let Hax := constr:(Ax_S5_Trans Intuitionistic G TyN1 TyN1 TyN1 x y z Hx Hy Hz) in
          let tax := type of Hax in
          lazymatch tax with
          | muPV_axiom Intuitionistic G (FmImp (FmAnd _ _) _) =>
              exact (ND_ImpE _ _ G Delta _ _ (ND_Ax _ _ G Delta _ ltac:(solve_side) Hax) (ND_AndI _ _ G Delta _ _ Hxy Hyz))
          | muPV_axiom Intuitionistic G (FmImp _ (FmImp _ _)) =>
              exact (ND_ImpE _ _ G Delta _ _ (ND_ImpE _ _ G Delta _ _ (ND_Ax _ _ G Delta _ ltac:(solve_side) Hax) Hxy) Hyz)
          end
      end
  end.

Local Ltac inst1_nd G Hprv t0 :=
  apply prv_to_ipv; [solve_side |
    apply ipv_to_prv;
    let Hnd := fresh in
    pose proof (prv_to_ipv _ [] _ (Forall_nil _) Hprv) as Hnd;
    match type of Hnd with
    | muIPV_nd [?S0] [] ?body =>
        let Hcl := constr:(ND_ForallI Intuitionistic (muPV_axiom Intuitionistic) [] [] S0 body eq_refl eq_refl (Forall_nil _) Hnd) in
        let Hw := fresh in
        assert (Hw : muIPV_nd G [] (FmForall S0 body)) by (weaken_closed_go G (FmForall S0 body); exact Hcl);
        exact (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) G [] S0 body t0 ltac:(solve_side) Hw)
    end].

Local Ltac inst2_nd G Hprv t0 t1 :=
  apply prv_to_ipv; [solve_side |
    apply ipv_to_prv;
    let Hnd := fresh in
    pose proof (prv_to_ipv _ [] _ (Forall_nil _) Hprv) as Hnd;
    match type of Hnd with
    | muIPV_nd [?S0; ?S1] [] ?body =>
        let H1 := constr:(ND_ForallI Intuitionistic (muPV_axiom Intuitionistic) [S1] [] S0 body eq_refl eq_refl (Forall_nil _) Hnd) in
        let Hcl := constr:(ND_ForallI Intuitionistic (muPV_axiom Intuitionistic) [] [] S1 (FmForall S0 body) eq_refl eq_refl (Forall_nil _) H1) in
        let Hw := fresh in
        assert (Hw : muIPV_nd G [] (FmForall S1 (FmForall S0 body))) by (weaken_closed_go G (FmForall S1 (FmForall S0 body)); exact Hcl);
        let He1 := constr:(ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) G [] S1 (FmForall S0 body) t1 ltac:(solve_side) Hw) in
        let b1 := eval vm_compute in (fm_subst0 t1 (FmForall S0 body)) in
        match b1 with
        | FmForall ?S0' ?body1 =>
            exact (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) G [] S0' body1 t0 ltac:(solve_side) He1)
        end
    end].

Local Ltac inst3_nd G Hprv t0 t1 t2 :=
  apply prv_to_ipv; [solve_side |
    apply ipv_to_prv;
    let Hnd := fresh in
    pose proof (prv_to_ipv _ [] _ (Forall_nil _) Hprv) as Hnd;
    match type of Hnd with
    | muIPV_nd [?S0; ?S1; ?S2] [] ?body =>
        let H1 := constr:(ND_ForallI Intuitionistic (muPV_axiom Intuitionistic) [S1; S2] [] S0 body eq_refl eq_refl (Forall_nil _) Hnd) in
        let H2 := constr:(ND_ForallI Intuitionistic (muPV_axiom Intuitionistic) [S2] [] S1 (FmForall S0 body) eq_refl eq_refl (Forall_nil _) H1) in
        let Hcl := constr:(ND_ForallI Intuitionistic (muPV_axiom Intuitionistic) [] [] S2 (FmForall S1 (FmForall S0 body)) eq_refl eq_refl (Forall_nil _) H2) in
        let Hw := fresh in
        assert (Hw : muIPV_nd G [] (FmForall S2 (FmForall S1 (FmForall S0 body)))) by (weaken_closed_go G (FmForall S2 (FmForall S1 (FmForall S0 body))); exact Hcl);
        let He2 := constr:(ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) G [] S2 (FmForall S1 (FmForall S0 body)) t2 ltac:(solve_side) Hw) in
        let b2 := eval vm_compute in (fm_subst0 t2 (FmForall S1 (FmForall S0 body))) in
        match b2 with
        | FmForall ?S1' (FmForall ?S0' ?body2) =>
            let He1 := constr:(ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) G [] S1' (FmForall S0' body2) t1 ltac:(solve_side) He2) in
            let b1 := eval vm_compute in (fm_subst0 t1 (FmForall S0' body2)) in
            match b1 with
            | FmForall ?S0'' ?body1 =>
                exact (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) G [] S0'' body1 t0 ltac:(solve_side) He1)
            end
        end
    end].

Local Ltac inst4_nd G Hprv t0 t1 t2 t3 :=
  apply prv_to_ipv; [solve_side |
    apply ipv_to_prv;
    let Hnd := fresh in
    pose proof (prv_to_ipv _ [] _ (Forall_nil _) Hprv) as Hnd;
    match type of Hnd with
    | muIPV_nd [?S0; ?S1; ?S2; ?S3] [] ?body =>
        let H1 := constr:(ND_ForallI Intuitionistic (muPV_axiom Intuitionistic) [S1; S2; S3] [] S0 body eq_refl eq_refl (Forall_nil _) Hnd) in
        let H2 := constr:(ND_ForallI Intuitionistic (muPV_axiom Intuitionistic) [S2; S3] [] S1 (FmForall S0 body) eq_refl eq_refl (Forall_nil _) H1) in
        let H3 := constr:(ND_ForallI Intuitionistic (muPV_axiom Intuitionistic) [S3] [] S2 (FmForall S1 (FmForall S0 body)) eq_refl eq_refl (Forall_nil _) H2) in
        let Hcl := constr:(ND_ForallI Intuitionistic (muPV_axiom Intuitionistic) [] [] S3 (FmForall S2 (FmForall S1 (FmForall S0 body))) eq_refl eq_refl (Forall_nil _) H3) in
        let Hw := fresh in
        assert (Hw : muIPV_nd G [] (FmForall S3 (FmForall S2 (FmForall S1 (FmForall S0 body))))) by (weaken_closed_go G (FmForall S3 (FmForall S2 (FmForall S1 (FmForall S0 body)))); exact Hcl);
        let He3 := constr:(ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) G [] S3 (FmForall S2 (FmForall S1 (FmForall S0 body))) t3 ltac:(solve_side) Hw) in
        let b3 := eval vm_compute in (fm_subst0 t3 (FmForall S2 (FmForall S1 (FmForall S0 body)))) in
        match b3 with
        | FmForall ?S2' (FmForall ?S1' (FmForall ?S0' ?body3)) =>
            let He2 := constr:(ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) G [] S2' (FmForall S1' (FmForall S0' body3)) t2 ltac:(solve_side) He3) in
            let b2 := eval vm_compute in (fm_subst0 t2 (FmForall S1' (FmForall S0' body3))) in
            match b2 with
            | FmForall ?S1'' (FmForall ?S0'' ?body2) =>
                let He1 := constr:(ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) G [] S1'' (FmForall S0'' body2) t1 ltac:(solve_side) He2) in
                let b1 := eval vm_compute in (fm_subst0 t1 (FmForall S0'' body2)) in
                match b1 with
                | FmForall ?S0''' ?body1 =>
                    exact (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) G [] S0''' body1 t0 ltac:(solve_side) He1)
                end
            end
        end
    end].

Local Lemma n1_le_succ_nd :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0))).
Proof.
  apply ipv_to_prv.
  assert (H1 : muIPV_nd [TyN1] [] (FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmVar 0) (TmSucc TmZeroN1)))).
  { inst2_nd [TyN1] le_add_r_prv (TmVar 0) (TmSucc TmZeroN1). }
  assert (H2 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc TmZeroN1)) (TmSucc (TmAdd (TmVar 0) TmZeroN1)))).
  { inst2_nd [TyN1] add_succ_r_prv (TmVar 0) TmZeroN1. }
  assert (H3 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0))).
  { inst1_nd [TyN1] add_zero_r_prv (TmVar 0). }
  assert (H23 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc TmZeroN1)) (TmSucc (TmVar 0)))).
  { eapply (k_eq_subst_nd [TyN1] [] TyN1 (KTmAdd (KTmVar 0) kTmZeroN1) (KTmVar 0)
              (KFmEq TyN1 (KTmAdd (KTmVar 1) (kTmSucc kTmZeroN1)) (kTmSucc (KTmVar 0)))
              (KFmEq TyN1 (KTmAdd (KTmVar 0) (kTmSucc kTmZeroN1)) (kTmSucc (KTmAdd (KTmVar 0) kTmZeroN1)))
              (KFmEq TyN1 (KTmAdd (KTmVar 0) (kTmSucc kTmZeroN1)) (kTmSucc (KTmVar 0)))
              ltac:(vm_compute; reflexivity) (Forall_nil _) H3 H2). }
  eapply (k_eq_subst_nd [TyN1] [] TyN1 (KTmAdd (KTmVar 0) (kTmSucc kTmZeroN1)) (kTmSucc (KTmVar 0))
            (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 0))
            (KFmSub TyN1 TyN1 (KTmVar 0) (KTmAdd (KTmVar 0) (kTmSucc kTmZeroN1)))
            (KFmSub TyN1 TyN1 (KTmVar 0) (kTmSucc (KTmVar 0)))
            ltac:(vm_compute; reflexivity) (Forall_nil _) H23 H1).
Qed.

Local Lemma succ0_add_eq_prv :
  muIPV_prv [TyN1] (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmSucc (TmVar 0))).
Proof.
  apply ipv_to_prv.
  assert (H1 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmAdd (TmVar 0) (TmSucc TmZeroN1)))).
  { inst2_nd [TyN1] add_comm_prv (TmSucc TmZeroN1) (TmVar 0). }
  assert (H2 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc TmZeroN1)) (TmSucc (TmAdd (TmVar 0) TmZeroN1)))).
  { inst2_nd [TyN1] add_succ_r_prv (TmVar 0) TmZeroN1. }
  assert (H3 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0))).
  { inst1_nd [TyN1] add_zero_r_prv (TmVar 0). }
  assert (H23 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc TmZeroN1)) (TmSucc (TmVar 0)))).
  { eapply (k_eq_subst_nd [TyN1] [] TyN1 (KTmAdd (KTmVar 0) kTmZeroN1) (KTmVar 0)
              (KFmEq TyN1 (KTmAdd (KTmVar 1) (kTmSucc kTmZeroN1)) (kTmSucc (KTmVar 0)))
              (KFmEq TyN1 (KTmAdd (KTmVar 0) (kTmSucc kTmZeroN1)) (kTmSucc (KTmAdd (KTmVar 0) kTmZeroN1)))
              (KFmEq TyN1 (KTmAdd (KTmVar 0) (kTmSucc kTmZeroN1)) (kTmSucc (KTmVar 0)))
              ltac:(vm_compute; reflexivity) (Forall_nil _) H3 H2). }
  exact (ipv_eq_trans [TyN1] [] TyN1 _ _ _ H1 H23).
Qed.

Local Lemma n1_succ_le_mono_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
       (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  assert (Hm : muIPV_nd [TyN1; TyN1] []
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
       (FmSub TyN1 TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmAdd (TmSucc TmZeroN1) (TmVar 1))))).
  { inst3_nd [TyN1; TyN1] add_le_mono_l_prv (TmSucc TmZeroN1) (TmVar 0) (TmVar 1). }
  assert (He0 : muIPV_nd [TyN1; TyN1] [] (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmSucc (TmVar 0)))).
  { inst1_nd [TyN1; TyN1] succ0_add_eq_prv (TmVar 0). }
  assert (He1 : muIPV_nd [TyN1; TyN1] [] (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 1)) (TmSucc (TmVar 1)))).
  { inst1_nd [TyN1; TyN1] succ0_add_eq_prv (TmVar 1). }
  assert (Hm1 : muIPV_nd [TyN1; TyN1] []
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
       (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmAdd (TmSucc TmZeroN1) (TmVar 1))))).
  { eapply (k_eq_subst_nd [TyN1; TyN1] [] TyN1
              (KTmAdd (kTmSucc kTmZeroN1) (KTmVar 0)) (kTmSucc (KTmVar 0))
              (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
                 (KFmSub TyN1 TyN1 (KTmVar 0) (KTmAdd (kTmSucc kTmZeroN1) (KTmVar 2))))
              (KFmImp (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 1))
                 (KFmSub TyN1 TyN1 (KTmAdd (kTmSucc kTmZeroN1) (KTmVar 0)) (KTmAdd (kTmSucc kTmZeroN1) (KTmVar 1))))
              (KFmImp (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 1))
                 (KFmSub TyN1 TyN1 (kTmSucc (KTmVar 0)) (KTmAdd (kTmSucc kTmZeroN1) (KTmVar 1))))
              ltac:(vm_compute; reflexivity) (Forall_nil _) He0 Hm). }
  eapply (k_eq_subst_nd [TyN1; TyN1] [] TyN1
            (KTmAdd (kTmSucc kTmZeroN1) (KTmVar 1)) (kTmSucc (KTmVar 1))
            (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
               (KFmSub TyN1 TyN1 (kTmSucc (KTmVar 1)) (KTmVar 0)))
            (KFmImp (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 1))
               (KFmSub TyN1 TyN1 (kTmSucc (KTmVar 0)) (KTmAdd (kTmSucc kTmZeroN1) (KTmVar 1))))
            (KFmImp (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 1))
               (KFmSub TyN1 TyN1 (kTmSucc (KTmVar 0)) (kTmSucc (KTmVar 1))))
            ltac:(vm_compute; reflexivity) (Forall_nil _) He1 Hm1).
Qed.

Local Lemma norm_tl_le_cons_prv :
  muIPV_prv [TyTwo; TyW2]
    (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  assert (H0 : muIPV_nd [TyTwo; TyW2] []
    (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))).
  { inst2_nd [TyTwo; TyW2] le_add_l_prv (TmNorm (TmVar 0)) (TmNorm (TmVar 1)). }
  assert (Hs1 : muIPV_nd [TyTwo; TyW2] []
    (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
       (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))).
  { inst1_nd [TyTwo; TyW2] n1_le_succ_nd (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))). }
  assert (H1 : muIPV_nd [TyTwo; TyW2] []
    (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))).
  { n1_trans H0 Hs1. }
  assert (Hs2 : muIPV_nd [TyTwo; TyW2] []
    (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))
       (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))))).
  { inst1_nd [TyTwo; TyW2] n1_le_succ_nd (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))). }
  assert (H2 : muIPV_nd [TyTwo; TyW2] []
    (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))))).
  { n1_trans H1 Hs2. }
  assert (Hs3 : muIPV_nd [TyTwo; TyW2] []
    (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))
       (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))))).
  { inst1_nd [TyTwo; TyW2] n1_le_succ_nd (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))). }
  assert (H3 : muIPV_nd [TyTwo; TyW2] []
    (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))))).
  { n1_trans H2 Hs3. }
  assert (Hnc : muIPV_nd [TyTwo; TyW2] []
    (FmEq TyN1 (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1)))
       (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))))))).
  { apply norm_Cons_eq_nd; solve_side. }
  assert (Hncs : muIPV_nd [TyTwo; TyW2] []
    (FmEq TyN1 (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))))
       (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))))).
  { eapply (k_eq_sym_nd [TyTwo; TyW2] [] TyN1
              (KTmNorm (kTmCons TyTwo (KTmVar 0) (KTmVar 1)))
              (kTmSucc (kTmSucc (kTmSucc (KTmAdd (KTmNorm (KTmVar 0)) (KTmNorm (KTmVar 1))))))
              ltac:(vm_compute; reflexivity) (Forall_nil _) Hnc). }
  eapply (k_eq_subst_nd [TyTwo; TyW2] [] TyN1
            (kTmSucc (kTmSucc (kTmSucc (KTmAdd (KTmNorm (KTmVar 0)) (KTmNorm (KTmVar 1))))))
            (KTmNorm (kTmCons TyTwo (KTmVar 0) (KTmVar 1)))
            (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 2)) (KTmVar 0))
            (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (kTmSucc (kTmSucc (kTmSucc (KTmAdd (KTmNorm (KTmVar 0)) (KTmNorm (KTmVar 1)))))))
            (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmNorm (kTmCons TyTwo (KTmVar 0) (KTmVar 1))))
            ltac:(vm_compute; reflexivity) (Forall_nil _) Hncs H3).
Qed.

Local Lemma norm_cons_band_mono_prv :
  muIPV_prv [TyTwo; TyTwo; TyW2; TyW2]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmVar 3)))
       (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (s2_band (TmVar 0) (TmVar 1)) (TmVar 2)))
          (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 3))))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [solve_side | ].
  set (G := [TyTwo; TyTwo; TyW2; TyW2]).
  set (D := [FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmVar 3))]).
  assert (Hb : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 1)))).
  { inst2_nd G k_norm_band_le (TmVar 0) (TmVar 1). }
  assert (Hmr_imp : muIPV_nd G D
    (FmImp (FmSub TyN1 TyN1 (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 1)))
       (FmSub TyN1 TyN1 (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))
          (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 2)))))).
  { inst3_nd G add_le_mono_r_prv (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 1)) (TmNorm (TmVar 2)). }
  assert (Hmr : muIPV_nd G D
    (FmSub TyN1 TyN1 (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))
       (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 2))))).
  { eapply ND_ImpE; [exact Hmr_imp | exact Hb]. }
  assert (Hml_imp : muIPV_nd G D
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmVar 3)))
       (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 2)))
          (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3)))))).
  { inst3_nd G add_le_mono_l_prv (TmNorm (TmVar 1)) (TmNorm (TmVar 2)) (TmNorm (TmVar 3)). }
  assert (Hml : muIPV_nd G D
    (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 2)))
       (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3))))).
  { eapply ND_ImpE; [exact Hml_imp | apply ND_Hyp; [reflexivity | solve_side | solve_in]]. }
  assert (Hsum : muIPV_nd G D
    (FmSub TyN1 TyN1 (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))
       (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3))))).
  { n1_trans Hmr Hml. }
  assert (Hs1_imp : muIPV_nd G D
    (FmImp (FmSub TyN1 TyN1 (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))
       (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3))))
       (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2))))
          (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3))))))).
  { inst2_nd G n1_succ_le_mono_prv (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2))) (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3))). }
  assert (Hs1 : muIPV_nd G D
    (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2))))
       (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3)))))).
  { eapply ND_ImpE; [exact Hs1_imp | exact Hsum]. }
  assert (Hs2_imp : muIPV_nd G D
    (FmImp (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2))))
       (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3)))))
       (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))))
          (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3)))))))).
  { inst2_nd G n1_succ_le_mono_prv (TmSucc (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))) (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3)))). }
  assert (Hs2 : muIPV_nd G D
    (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))))
       (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3))))))).
  { eapply ND_ImpE; [exact Hs2_imp | exact Hs1]. }
  assert (Hs3_imp : muIPV_nd G D
    (FmImp (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))))
       (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3))))))
       (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2))))))
          (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3))))))))).
  { inst2_nd G n1_succ_le_mono_prv (TmSucc (TmSucc (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2))))) (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3))))). }
  assert (Hs3 : muIPV_nd G D
    (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2))))))
       (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3)))))))).
  { eapply ND_ImpE; [exact Hs3_imp | exact Hs2]. }
  assert (HnL : muIPV_nd G D
    (FmEq TyN1 (TmNorm (TmCons TyTwo (s2_band (TmVar 0) (TmVar 1)) (TmVar 2)))
       (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))))))).
  { apply norm_Cons_eq_nd; solve_side. }
  assert (HnLs : muIPV_nd G D
    (FmEq TyN1 (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (s2_band (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2))))))
       (TmNorm (TmCons TyTwo (s2_band (TmVar 0) (TmVar 1)) (TmVar 2))))).
  { eapply (k_eq_sym_nd G D TyN1
              (KTmNorm (kTmCons TyTwo (kBand (KTmVar 0) (KTmVar 1)) (KTmVar 2)))
              (kTmSucc (kTmSucc (kTmSucc (KTmAdd (KTmNorm (kBand (KTmVar 0) (KTmVar 1))) (KTmNorm (KTmVar 2))))))
              ltac:(vm_compute; reflexivity) ltac:(solve_side) HnL). }
  assert (HnR : muIPV_nd G D
    (FmEq TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 3)))
       (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3)))))))).
  { apply norm_Cons_eq_nd; solve_side. }
  assert (HnRs : muIPV_nd G D
    (FmEq TyN1 (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3))))))
       (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 3))))).
  { eapply (k_eq_sym_nd G D TyN1
              (KTmNorm (kTmCons TyTwo (KTmVar 1) (KTmVar 3)))
              (kTmSucc (kTmSucc (kTmSucc (KTmAdd (KTmNorm (KTmVar 1)) (KTmNorm (KTmVar 3))))))
              ltac:(vm_compute; reflexivity) ltac:(solve_side) HnR). }
  assert (Hs3_l : muIPV_nd G D
    (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (s2_band (TmVar 0) (TmVar 1)) (TmVar 2)))
       (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 3)))))))).
  { eapply (k_eq_subst_nd G D TyN1
              (kTmSucc (kTmSucc (kTmSucc (KTmAdd (KTmNorm (kBand (KTmVar 0) (KTmVar 1))) (KTmNorm (KTmVar 2))))))
              (KTmNorm (kTmCons TyTwo (kBand (KTmVar 0) (KTmVar 1)) (KTmVar 2)))
              (KFmSub TyN1 TyN1 (KTmVar 0) (kTmSucc (kTmSucc (kTmSucc (KTmAdd (KTmNorm (KTmVar 2)) (KTmNorm (KTmVar 4)))))))
              (KFmSub TyN1 TyN1 (kTmSucc (kTmSucc (kTmSucc (KTmAdd (KTmNorm (kBand (KTmVar 0) (KTmVar 1))) (KTmNorm (KTmVar 2)))))) (kTmSucc (kTmSucc (kTmSucc (KTmAdd (KTmNorm (KTmVar 1)) (KTmNorm (KTmVar 3)))))))
              (KFmSub TyN1 TyN1 (KTmNorm (kTmCons TyTwo (kBand (KTmVar 0) (KTmVar 1)) (KTmVar 2))) (kTmSucc (kTmSucc (kTmSucc (KTmAdd (KTmNorm (KTmVar 1)) (KTmNorm (KTmVar 3)))))))
              ltac:(vm_compute; reflexivity) ltac:(solve_side) HnLs Hs3). }
  eapply (k_eq_subst_nd G D TyN1
            (kTmSucc (kTmSucc (kTmSucc (KTmAdd (KTmNorm (KTmVar 1)) (KTmNorm (KTmVar 3))))))
            (KTmNorm (kTmCons TyTwo (KTmVar 1) (KTmVar 3)))
            (KFmSub TyN1 TyN1 (KTmNorm (kTmCons TyTwo (kBand (KTmVar 1) (KTmVar 2)) (KTmVar 3))) (KTmVar 0))
            (KFmSub TyN1 TyN1 (KTmNorm (kTmCons TyTwo (kBand (KTmVar 0) (KTmVar 1)) (KTmVar 2))) (kTmSucc (kTmSucc (kTmSucc (KTmAdd (KTmNorm (KTmVar 1)) (KTmNorm (KTmVar 3)))))))
            (KFmSub TyN1 TyN1 (KTmNorm (kTmCons TyTwo (kBand (KTmVar 0) (KTmVar 1)) (KTmVar 2))) (KTmNorm (kTmCons TyTwo (KTmVar 1) (KTmVar 3))))
            ltac:(vm_compute; reflexivity) ltac:(solve_side) HnRs Hs3_l).
Qed.

Local Definition phi_mb_norm : fm :=
  FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
    (FmSub TyN1 TyN1 (TmNorm (mask_bits_b (TmVar 2) (TmVar 0) (TmVar 1))) (TmNorm (TmVar 0))).

Local Lemma mask_bits_b_norm_prv :
  muIPV_prv [TyW2; TyW2; TyTwo] phi_mb_norm.
Proof.
  assert (Hind : muIPV_prv [TyW2; TyTwo] (list_ind_fm TyTwo phi_mb_norm)).
  { apply lemma_3_8_b_list_ind; [reflexivity | unfold phi_mb_norm; solve_side | unfold phi_mb_norm; solve_side]. }
  assert (Hbase : muIPV_nd [TyW2; TyTwo] [] (fm_subst0 (TmNil TyTwo) phi_mb_norm)).
  { apply prv_to_ipv; [constructor | exact k_mb_nil_norm]. }
  assert (Hstep : muIPV_nd [TyW2; TyTwo] [] (list_ind_step_fm TyTwo phi_mb_norm)).
  { unfold list_ind_step_fm.
    apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
    apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
    unfold phi_mb_norm; simpl; apply ND_ImpI; [solve_side | ].
    apply ND_ImpI; [solve_side | ].
    set (G := [TyW2; TyTwo; TyW2; TyTwo]).
    set (D := [FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmVar 2)); fm_ren (up_ren S) phi_mb_norm]).
    assert (Htl : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))))).
    { inst2_nd G norm_tl_le_cons_prv (TmVar 1) (TmVar 0). }
    assert (Hle : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmVar 2)))).
    { apply ND_Hyp; [reflexivity | solve_side | solve_in]. }
    assert (Hx_bnd : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))).
    { n1_trans Htl Hle. }
    assert (Hih : muIPV_nd G D (fm_ren (up_ren S) phi_mb_norm)).
    { apply ND_Hyp; [reflexivity | solve_side | solve_in]. }
    assert (Hih_res : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (mask_bits_b (TmVar 3) (TmVar 0) (TmVar 2))) (TmNorm (TmVar 0)))).
    { eapply ND_ImpE; [exact Hih | exact Hx_bnd]. }
    assert (Hmono_imp : muIPV_nd G D
      (FmImp (FmSub TyN1 TyN1 (TmNorm (mask_bits_b (TmVar 3) (TmVar 0) (TmVar 2))) (TmNorm (TmVar 0)))
         (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (s2_band (TmVar 3) (TmVar 1)) (mask_bits_b (TmVar 3) (TmVar 0) (TmVar 2))))
            (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0)))))).
    { inst4_nd G norm_cons_band_mono_prv (TmVar 3) (TmVar 1) (mask_bits_b (TmVar 3) (TmVar 0) (TmVar 2)) (TmVar 0). }
    assert (Hmono : muIPV_nd G D
      (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (s2_band (TmVar 3) (TmVar 1)) (mask_bits_b (TmVar 3) (TmVar 0) (TmVar 2))))
         (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))))).
    { eapply ND_ImpE; [exact Hmono_imp | exact Hih_res]. }
    assert (Hcand_bnd : muIPV_nd G D
      (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (s2_band (TmVar 3) (TmVar 1)) (mask_bits_b (TmVar 3) (TmVar 0) (TmVar 2))))
         (TmNorm (TmVar 2)))).
    { n1_trans Hmono Hle. }
    assert (Hu_imp : muIPV_nd G D
      (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (s2_band (TmVar 3) (TmVar 1)) (mask_bits_b (TmVar 3) (TmVar 0) (TmVar 2)))) (TmNorm (TmVar 2)))
         (FmEq TyW2 (mask_bits_b (TmVar 3) (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
            (TmCons TyTwo (s2_band (TmVar 3) (TmVar 1)) (mask_bits_b (TmVar 3) (TmVar 0) (TmVar 2)))))).
    { inst4_nd G k_mb_cons_step (TmVar 2) (TmVar 3) (TmVar 1) (TmVar 0). }
    assert (Hu : muIPV_nd G D
      (FmEq TyW2 (mask_bits_b (TmVar 3) (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
         (TmCons TyTwo (s2_band (TmVar 3) (TmVar 1)) (mask_bits_b (TmVar 3) (TmVar 0) (TmVar 2))))).
    { eapply ND_ImpE; [exact Hu_imp | exact Hcand_bnd]. }
    assert (Hus : muIPV_nd G D
      (FmEq TyW2 (TmCons TyTwo (s2_band (TmVar 3) (TmVar 1)) (mask_bits_b (TmVar 3) (TmVar 0) (TmVar 2)))
         (mask_bits_b (TmVar 3) (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2)))).
    { eapply (k_eq_sym_nd G D TyW2
                (kmask_bits_b (KTmVar 3) (kTmCons TyTwo (KTmVar 1) (KTmVar 0)) (KTmVar 2))
                (kTmCons TyTwo (kBand (KTmVar 3) (KTmVar 1)) (kmask_bits_b (KTmVar 3) (KTmVar 0) (KTmVar 2)))
                ltac:(vm_compute; reflexivity) ltac:(solve_side) Hu). }
    eapply (k_eq_subst_nd G D TyW2
              (kTmCons TyTwo (kBand (KTmVar 3) (KTmVar 1)) (kmask_bits_b (KTmVar 3) (KTmVar 0) (KTmVar 2)))
              (kmask_bits_b (KTmVar 3) (kTmCons TyTwo (KTmVar 1) (KTmVar 0)) (KTmVar 2))
              (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm (kTmCons TyTwo (KTmVar 2) (KTmVar 1))))
              (KFmSub TyN1 TyN1 (KTmNorm (kTmCons TyTwo (kBand (KTmVar 3) (KTmVar 1)) (kmask_bits_b (KTmVar 3) (KTmVar 0) (KTmVar 2)))) (KTmNorm (kTmCons TyTwo (KTmVar 1) (KTmVar 0))))
              (KFmSub TyN1 TyN1 (KTmNorm (kmask_bits_b (KTmVar 3) (kTmCons TyTwo (KTmVar 1) (KTmVar 0)) (KTmVar 2))) (KTmNorm (kTmCons TyTwo (KTmVar 1) (KTmVar 0))))
              ltac:(vm_compute; reflexivity) ltac:(solve_side) Hus Hmono). }
  assert (Hfa : muIPV_nd [TyW2; TyTwo] [] (FmForall TyW2 phi_mb_norm)).
  { eapply ND_ImpE; [apply prv_to_ipv; [constructor | exact Hind] | exact (ND_AndI _ _ [TyW2; TyTwo] [] _ _ Hbase Hstep)]. }
  assert (Hcl : muIPV_nd [] [] (FmForall TyTwo (FmForall TyW2 (FmForall TyW2 phi_mb_norm)))).
  { apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
    apply ND_ForallI; [reflexivity | reflexivity | constructor | exact Hfa]. }
  apply ipv_to_prv.
  assert (Hw : muIPV_nd [TyW2; TyW2; TyTwo] [] (FmForall TyTwo (FmForall TyW2 (FmForall TyW2 phi_mb_norm)))).
  { weaken_closed_go [TyW2; TyW2; TyTwo] (FmForall TyTwo (FmForall TyW2 (FmForall TyW2 phi_mb_norm))). exact Hcl. }
  pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) [TyW2; TyW2; TyTwo] [] TyTwo _ (TmVar 2) ltac:(solve_side) Hw) as He1.
  simpl in He1.
  pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) [TyW2; TyW2; TyTwo] [] TyW2 _ (TmVar 1) ltac:(solve_side) He1) as He2.
  simpl in He2.
  pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) [TyW2; TyW2; TyTwo] [] TyW2 _ (TmVar 0) ltac:(solve_side) He2) as He3.
  exact He3.
Qed.

Local Lemma mask_bits_b_unfold_cons_prv :
  muIPV_prv [TyW2; TyTwo; TyTwo; TyW2]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 2) (TmVar 3))) (TmNorm (TmVar 0)))
       (FmEq TyW2 (mask_bits_b (TmVar 1) (TmCons TyTwo (TmVar 2) (TmVar 3)) (TmVar 0))
          (TmCons TyTwo (s2_band (TmVar 1) (TmVar 2)) (mask_bits_b (TmVar 1) (TmVar 3) (TmVar 0))))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [solve_side | ].
  set (G := [TyW2; TyTwo; TyTwo; TyW2]).
  set (D := [FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 2) (TmVar 3))) (TmNorm (TmVar 0))]).
  assert (Htl : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 3)) (TmNorm (TmCons TyTwo (TmVar 2) (TmVar 3))))).
  { inst2_nd G norm_tl_le_cons_prv (TmVar 2) (TmVar 3). }
  assert (Hle : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 2) (TmVar 3))) (TmNorm (TmVar 0)))).
  { apply ND_Hyp; [reflexivity | solve_side | solve_in]. }
  assert (Hx_bnd : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 3)) (TmNorm (TmVar 0)))).
  { n1_trans Htl Hle. }
  assert (Hnorm_imp : muIPV_nd G D
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 3)) (TmNorm (TmVar 0)))
       (FmSub TyN1 TyN1 (TmNorm (mask_bits_b (TmVar 1) (TmVar 3) (TmVar 0))) (TmNorm (TmVar 3))))).
  { inst3_nd G mask_bits_b_norm_prv (TmVar 3) (TmVar 0) (TmVar 1). }
  assert (Hnorm : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (mask_bits_b (TmVar 1) (TmVar 3) (TmVar 0))) (TmNorm (TmVar 3)))).
  { eapply ND_ImpE; [exact Hnorm_imp | exact Hx_bnd]. }
  assert (Hmono_imp : muIPV_nd G D
    (FmImp (FmSub TyN1 TyN1 (TmNorm (mask_bits_b (TmVar 1) (TmVar 3) (TmVar 0))) (TmNorm (TmVar 3)))
       (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (s2_band (TmVar 1) (TmVar 2)) (mask_bits_b (TmVar 1) (TmVar 3) (TmVar 0))))
          (TmNorm (TmCons TyTwo (TmVar 2) (TmVar 3)))))).
  { inst4_nd G norm_cons_band_mono_prv (TmVar 1) (TmVar 2) (mask_bits_b (TmVar 1) (TmVar 3) (TmVar 0)) (TmVar 3). }
  assert (Hmono : muIPV_nd G D
    (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (s2_band (TmVar 1) (TmVar 2)) (mask_bits_b (TmVar 1) (TmVar 3) (TmVar 0))))
       (TmNorm (TmCons TyTwo (TmVar 2) (TmVar 3))))).
  { eapply ND_ImpE; [exact Hmono_imp | exact Hnorm]. }
  assert (Hcand_bnd : muIPV_nd G D
    (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (s2_band (TmVar 1) (TmVar 2)) (mask_bits_b (TmVar 1) (TmVar 3) (TmVar 0))))
       (TmNorm (TmVar 0)))).
  { n1_trans Hmono Hle. }
  eapply ND_ImpE; [apply prv_to_ipv; [solve_side | exact k_mb_cons_step] | exact Hcand_bnd].
Qed.

Local Definition phi_mb_irrel : fm :=
  FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
               (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
    (FmEq TyW2 (mask_bits_b (TmVar 3) (TmVar 0) (TmVar 1))
               (mask_bits_b (TmVar 3) (TmVar 0) (TmVar 2))).

Local Lemma mask_bits_b_irrel_prv :
  muIPV_prv [TyW2; TyW2; TyW2; TyTwo] phi_mb_irrel.
Proof.
  assert (Hind : muIPV_prv [TyW2; TyW2; TyTwo] (list_ind_fm TyTwo phi_mb_irrel)).
  { apply lemma_3_8_b_list_ind; [reflexivity | unfold phi_mb_irrel; solve_side | unfold phi_mb_irrel; solve_side]. }
  assert (Hbase : muIPV_nd [TyW2; TyW2; TyTwo] [] (fm_subst0 (TmNil TyTwo) phi_mb_irrel)).
  { unfold phi_mb_irrel; simpl; apply ND_ImpI; [solve_side | ].
    set (G := [TyW2; TyW2; TyTwo]).
    set (D := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0)))
                     (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 1)))]).
    assert (H1_imp : muIPV_nd G D
      (FmImp (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0)))
         (FmEq TyW2 (mask_bits_b (TmVar 2) (TmNil TyTwo) (TmVar 0)) (TmNil TyTwo)))).
    { inst2_nd G k_mb_nil (TmVar 0) (TmVar 2). }
    assert (H2_imp : muIPV_nd G D
      (FmImp (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 1)))
         (FmEq TyW2 (mask_bits_b (TmVar 2) (TmNil TyTwo) (TmVar 1)) (TmNil TyTwo)))).
    { inst2_nd G k_mb_nil (TmVar 1) (TmVar 2). }
    assert (H1 : muIPV_nd G D (FmEq TyW2 (mask_bits_b (TmVar 2) (TmNil TyTwo) (TmVar 0)) (TmNil TyTwo))).
    { eapply ND_ImpE; [exact H1_imp | eapply ND_AndE1; apply ND_Hyp; [reflexivity | solve_side | solve_in]]. }
    assert (H2 : muIPV_nd G D (FmEq TyW2 (mask_bits_b (TmVar 2) (TmNil TyTwo) (TmVar 1)) (TmNil TyTwo))).
    { eapply ND_ImpE; [exact H2_imp | eapply ND_AndE2; apply ND_Hyp; [reflexivity | solve_side | solve_in]]. }
    assert (H2s : muIPV_nd G D (FmEq TyW2 (TmNil TyTwo) (mask_bits_b (TmVar 2) (TmNil TyTwo) (TmVar 1)))).
    { eapply (k_eq_sym_nd G D TyW2 (kmask_bits_b (KTmVar 2) (kTmNil TyTwo) (KTmVar 1)) (kTmNil TyTwo)
                ltac:(vm_compute; reflexivity) ltac:(solve_side) H2). }
    exact (ipv_eq_trans G D TyW2 _ _ _ H1 H2s). }
  assert (Hstep : muIPV_nd [TyW2; TyW2; TyTwo] [] (list_ind_step_fm TyTwo phi_mb_irrel)).
  { unfold list_ind_step_fm.
    apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
    apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
    unfold phi_mb_irrel; simpl; apply ND_ImpI; [solve_side | ].
    apply ND_ImpI; [solve_side | ].
    set (G := [TyW2; TyTwo; TyW2; TyW2; TyTwo]).
    set (D := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmVar 2)))
                     (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmVar 3)));
               fm_ren (up_ren S) phi_mb_irrel]).
    assert (Htl : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))))).
    { inst2_nd G norm_tl_le_cons_prv (TmVar 1) (TmVar 0). }
    assert (Hle1 : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmVar 2)))).
    { eapply ND_AndE1; apply ND_Hyp; [reflexivity | solve_side | solve_in]. }
    assert (Hle2 : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmVar 3)))).
    { eapply ND_AndE2; apply ND_Hyp; [reflexivity | solve_side | solve_in]. }
    assert (Hx1 : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))).
    { n1_trans Htl Hle1. }
    assert (Hx2 : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 3)))).
    { n1_trans Htl Hle2. }
    assert (Hih : muIPV_nd G D (fm_ren (up_ren S) phi_mb_irrel)).
    { apply ND_Hyp; [reflexivity | solve_side | solve_in]. }
    assert (Heq_x : muIPV_nd G D (FmEq TyW2 (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 2)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 3)))).
    { eapply ND_ImpE; [exact Hih | exact (ND_AndI _ _ G D _ _ Hx1 Hx2)]. }
    assert (Hu1_imp : muIPV_nd G D
      (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmVar 2)))
         (FmEq TyW2 (mask_bits_b (TmVar 4) (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
            (TmCons TyTwo (s2_band (TmVar 4) (TmVar 1)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 2)))))).
    { inst4_nd G mask_bits_b_unfold_cons_prv (TmVar 2) (TmVar 4) (TmVar 1) (TmVar 0). }
    assert (Hu2_imp : muIPV_nd G D
      (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmVar 3)))
         (FmEq TyW2 (mask_bits_b (TmVar 4) (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3))
            (TmCons TyTwo (s2_band (TmVar 4) (TmVar 1)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 3)))))).
    { inst4_nd G mask_bits_b_unfold_cons_prv (TmVar 3) (TmVar 4) (TmVar 1) (TmVar 0). }
    assert (Hu1 : muIPV_nd G D
      (FmEq TyW2 (mask_bits_b (TmVar 4) (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
         (TmCons TyTwo (s2_band (TmVar 4) (TmVar 1)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 2))))).
    { eapply ND_ImpE; [exact Hu1_imp | exact Hle1]. }
    assert (Hu2 : muIPV_nd G D
      (FmEq TyW2 (mask_bits_b (TmVar 4) (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3))
         (TmCons TyTwo (s2_band (TmVar 4) (TmVar 1)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 3))))).
    { eapply ND_ImpE; [exact Hu2_imp | exact Hle2]. }
    assert (Hu2s : muIPV_nd G D
      (FmEq TyW2 (TmCons TyTwo (s2_band (TmVar 4) (TmVar 1)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 3)))
         (mask_bits_b (TmVar 4) (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3)))).
    { eapply (k_eq_sym_nd G D TyW2
                (kmask_bits_b (KTmVar 4) (kTmCons TyTwo (KTmVar 1) (KTmVar 0)) (KTmVar 3))
                (kTmCons TyTwo (kBand (KTmVar 4) (KTmVar 1)) (kmask_bits_b (KTmVar 4) (KTmVar 0) (KTmVar 3)))
                ltac:(vm_compute; reflexivity) ltac:(solve_side) Hu2). }
    assert (Hcg_imp : muIPV_nd G D
      (FmImp (FmEq TyW2 (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 2)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 3)))
         (FmEq TyW2 (TmCons TyTwo (s2_band (TmVar 4) (TmVar 1)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 2)))
            (TmCons TyTwo (s2_band (TmVar 4) (TmVar 1)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 3)))))).
    { inst3_nd G k_cons_cong_r (s2_band (TmVar 4) (TmVar 1)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 2)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 3)). }
    assert (Hcg : muIPV_nd G D
      (FmEq TyW2 (TmCons TyTwo (s2_band (TmVar 4) (TmVar 1)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 2)))
         (TmCons TyTwo (s2_band (TmVar 4) (TmVar 1)) (mask_bits_b (TmVar 4) (TmVar 0) (TmVar 3))))).
    { eapply ND_ImpE; [exact Hcg_imp | exact Heq_x]. }
    exact (ipv_eq_trans G D TyW2 _ _ _ (ipv_eq_trans G D TyW2 _ _ _ Hu1 Hcg) Hu2s). }
  assert (Hfa : muIPV_nd [TyW2; TyW2; TyTwo] [] (FmForall TyW2 phi_mb_irrel)).
  { eapply ND_ImpE; [apply prv_to_ipv; [constructor | exact Hind] | exact (ND_AndI _ _ [TyW2; TyW2; TyTwo] [] _ _ Hbase Hstep)]. }
  assert (Hcl : muIPV_nd [] [] (FmForall TyTwo (FmForall TyW2 (FmForall TyW2 (FmForall TyW2 phi_mb_irrel))))).
  { apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
    apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
    apply ND_ForallI; [reflexivity | reflexivity | constructor | exact Hfa]. }
  apply ipv_to_prv.
  assert (Hw : muIPV_nd [TyW2; TyW2; TyW2; TyTwo] [] (FmForall TyTwo (FmForall TyW2 (FmForall TyW2 (FmForall TyW2 phi_mb_irrel))))).
  { weaken_closed_go [TyW2; TyW2; TyW2; TyTwo] (FmForall TyTwo (FmForall TyW2 (FmForall TyW2 (FmForall TyW2 phi_mb_irrel)))). exact Hcl. }
  pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) [TyW2; TyW2; TyW2; TyTwo] [] TyTwo _ (TmVar 3) ltac:(solve_side) Hw) as He1.
  simpl in He1.
  pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) [TyW2; TyW2; TyW2; TyTwo] [] TyW2 _ (TmVar 2) ltac:(solve_side) He1) as He2.
  simpl in He2.
  pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) [TyW2; TyW2; TyW2; TyTwo] [] TyW2 _ (TmVar 1) ltac:(solve_side) He2) as He3.
  simpl in He3.
  pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) [TyW2; TyW2; TyW2; TyTwo] [] TyW2 _ (TmVar 0) ltac:(solve_side) He3) as He4.
  exact He4.
Qed.

Lemma mask_bits_cons :
  fp_prv s2_fp_ipv [TyTwo; TyTwo; TyW2]
    (FmEq TyW2 (mask_bits (TmVar 0) (TmCons TyTwo (TmVar 1) (TmVar 2)))
       (TmCons TyTwo (s2_band (TmVar 0) (TmVar 1)) (mask_bits (TmVar 0) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyTwo; TyTwo; TyW2]).
  assert (Hu_imp : muIPV_nd G []
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 2))) (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 2))))
       (FmEq TyW2 (mask_bits (TmVar 0) (TmCons TyTwo (TmVar 1) (TmVar 2)))
          (TmCons TyTwo (s2_band (TmVar 0) (TmVar 1)) (mask_bits_b (TmVar 0) (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 2))))))).
  { inst4_nd G mask_bits_b_unfold_cons_prv (TmCons TyTwo (TmVar 1) (TmVar 2)) (TmVar 0) (TmVar 1) (TmVar 2). }
  assert (Hrefl1 : muIPV_nd G []
    (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 2))) (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 2))))).
  { apply sub_refl_nd; [reflexivity | constructor | solve_side]. }
  assert (Hu : muIPV_nd G []
    (FmEq TyW2 (mask_bits (TmVar 0) (TmCons TyTwo (TmVar 1) (TmVar 2)))
       (TmCons TyTwo (s2_band (TmVar 0) (TmVar 1)) (mask_bits_b (TmVar 0) (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 2)))))).
  { eapply ND_ImpE; [exact Hu_imp | exact Hrefl1]. }
  assert (Hir_imp : muIPV_nd G []
    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 2))))
                  (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmVar 2))))
       (FmEq TyW2 (mask_bits_b (TmVar 0) (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 2)))
          (mask_bits (TmVar 0) (TmVar 2))))).
  { inst4_nd G mask_bits_b_irrel_prv (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 2)) (TmVar 2) (TmVar 0). }
  assert (Htl : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 2))))).
  { inst2_nd G norm_tl_le_cons_prv (TmVar 1) (TmVar 2). }
  assert (Hrefl2 : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmVar 2)))).
  { apply sub_refl_nd; [reflexivity | constructor | solve_side]. }
  assert (Hir : muIPV_nd G [] (FmEq TyW2 (mask_bits_b (TmVar 0) (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 2))) (mask_bits (TmVar 0) (TmVar 2)))).
  { eapply ND_ImpE; [exact Hir_imp | exact (ND_AndI _ _ G [] _ _ Htl Hrefl2)]. }
  assert (Hcg_imp : muIPV_nd G []
    (FmImp (FmEq TyW2 (mask_bits_b (TmVar 0) (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 2))) (mask_bits (TmVar 0) (TmVar 2)))
       (FmEq TyW2 (TmCons TyTwo (s2_band (TmVar 0) (TmVar 1)) (mask_bits_b (TmVar 0) (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 2))))
          (TmCons TyTwo (s2_band (TmVar 0) (TmVar 1)) (mask_bits (TmVar 0) (TmVar 2)))))).
  { inst3_nd G k_cons_cong_r (s2_band (TmVar 0) (TmVar 1)) (mask_bits_b (TmVar 0) (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 2))) (mask_bits (TmVar 0) (TmVar 2)). }
  assert (Hcg : muIPV_nd G []
    (FmEq TyW2 (TmCons TyTwo (s2_band (TmVar 0) (TmVar 1)) (mask_bits_b (TmVar 0) (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 2))))
       (TmCons TyTwo (s2_band (TmVar 0) (TmVar 1)) (mask_bits (TmVar 0) (TmVar 2))))).
  { eapply ND_ImpE; [exact Hcg_imp | exact Hir]. }
  exact (ipv_eq_trans G [] TyW2 _ _ _ Hu Hcg).
Qed.

Local Definition phi_wpm : fm :=
  FmEq TyTwo (word_parity (mask_bits (TmVar 1) (TmVar 0))) (s2_band (TmVar 1) (word_parity (TmVar 0))).

Lemma word_parity_mask :
  fp_prv s2_fp_ipv [TyTwo; TyW2]
    (FmEq TyTwo (word_parity (mask_bits (TmVar 0) (TmVar 1))) (s2_band (TmVar 0) (word_parity (TmVar 1)))).
Proof.
  assert (Hind : muIPV_prv [TyTwo] (list_ind_fm TyTwo phi_wpm)).
  { apply lemma_3_8_b_list_ind; [reflexivity | unfold phi_wpm; solve_side | unfold phi_wpm; solve_side]. }
  assert (Hbase : muIPV_nd [TyTwo] [] (fm_subst0 (TmNil TyTwo) phi_wpm)).
  { apply prv_to_ipv; [constructor | exact k_wpm_base_alg]. }
  assert (Hstep : muIPV_nd [TyTwo] [] (list_ind_step_fm TyTwo phi_wpm)).
  { unfold list_ind_step_fm.
    apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
    apply ND_ForallI; [reflexivity | reflexivity | constructor | ].
    unfold phi_wpm; simpl; apply ND_ImpI; [solve_side | ].
    set (G := [TyW2; TyTwo; TyTwo]).
    set (D := [fm_ren (up_ren S) phi_wpm]).
    assert (Halg_imp : muIPV_nd G D
      (FmImp (FmEq TyW2 (mask_bits (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)))
                (TmCons TyTwo (s2_band (TmVar 2) (TmVar 1)) (mask_bits (TmVar 2) (TmVar 0))))
         (FmImp (FmEq TyTwo (word_parity (mask_bits (TmVar 2) (TmVar 0))) (s2_band (TmVar 2) (word_parity (TmVar 0))))
            (FmEq TyTwo (word_parity (mask_bits (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))))
               (s2_band (TmVar 2) (word_parity (TmCons TyTwo (TmVar 1) (TmVar 0)))))))).
    { inst3_nd G k_wpm_step_alg (TmVar 2) (TmVar 1) (TmVar 0). }
    assert (Hmb_cons : muIPV_nd G D
      (FmEq TyW2 (mask_bits (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)))
         (TmCons TyTwo (s2_band (TmVar 2) (TmVar 1)) (mask_bits (TmVar 2) (TmVar 0))))).
    { inst3_nd G mask_bits_cons (TmVar 2) (TmVar 1) (TmVar 0). }
    assert (Hih : muIPV_nd G D (fm_ren (up_ren S) phi_wpm)).
    { apply ND_Hyp; [reflexivity | solve_side | solve_in]. }
    eapply ND_ImpE; [eapply ND_ImpE; [exact Halg_imp | exact Hmb_cons] | exact Hih]. }
  assert (Hfa : muIPV_nd [TyTwo] [] (FmForall TyW2 phi_wpm)).
  { eapply ND_ImpE; [apply prv_to_ipv; [constructor | exact Hind] | exact (ND_AndI _ _ [TyTwo] [] _ _ Hbase Hstep)]. }
  assert (Hcl : muIPV_nd [] [] (FmForall TyTwo (FmForall TyW2 phi_wpm))).
  { apply ND_ForallI; [reflexivity | reflexivity | constructor | exact Hfa]. }
  apply ipv_to_prv.
  assert (Hw : muIPV_nd [TyTwo; TyW2] [] (FmForall TyTwo (FmForall TyW2 phi_wpm))).
  { weaken_closed_go [TyTwo; TyW2] (FmForall TyTwo (FmForall TyW2 phi_wpm)). exact Hcl. }
  pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) [TyTwo; TyW2] [] TyTwo _ (TmVar 0) ltac:(solve_side) Hw) as He1.
  simpl in He1.
  pose proof (ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) [TyTwo; TyW2] [] TyW2 _ (TmVar 1) ltac:(solve_side) He1) as He2.
  exact He2.
Qed.
