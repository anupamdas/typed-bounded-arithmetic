From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint :=
  {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

(* Object-level term macros *)
Definition neg_bits (w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w
    (TmCase (TmVar 0)
      (TmNil TyTwo)
      (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))
    (TmNorm w).

Definition dup_bits (w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w
    (TmCase (TmVar 0)
      (TmNil TyTwo)
      (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
    (TmAdd (TmNorm w) (TmNorm w)).

Definition false_run (n : tm) : tm :=
  TmIter FN1 TyW2 n
    (TmCase (TmVar 0)
      (TmNil TyTwo)
      (TmCons TyTwo TmFF (TmVar 0)))
    (TmAdd (TmNorm n) (TmAdd (TmNorm n) (TmNorm n))).

Definition keep_tt (w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w
    (TmCase (TmVar 0)
      (TmNil TyTwo)
      (TmCase (TmFst (TmVar 0))
        (TmSnd (TmVar 1))
        (TmCons TyTwo TmTT (TmSnd (TmVar 1)))))
    (TmNorm w).

Definition step_cost (w : tm) : tm :=
  TmIter (FList TyTwo) TyN1 w
    (TmCase (TmVar 0)
      TmZeroN1
      (TmCase (TmFst (TmVar 0))
        (TmSucc (TmSnd (TmVar 1)))
        (TmSucc (TmSucc (TmSnd (TmVar 1))))))
    (TmNorm w).

(* Kernel-level term/formula helpers *)
Definition KTmFF : ktm := KTmInl TyOne TyOne KTmUnit.
Definition KTmTT : ktm := KTmInr TyOne TyOne KTmUnit.
Definition KTmZeroN1 : ktm := KTmIn FN1 (KTmInl TyOne TyN1 KTmUnit).
Definition KTmSucc (n : ktm) : ktm := KTmIn FN1 (KTmInr TyOne TyN1 n).
Definition KTmNil (tau : ty) : ktm :=
  KTmIn (FList tau) (KTmInl TyOne (TyProd tau (TyList tau)) KTmUnit).
Definition KTmCons (tau : ty) (hd tl : ktm) : ktm :=
  KTmIn (FList tau) (KTmInr TyOne (TyProd tau (TyList tau)) (KTmPair hd tl)).

Definition k_up_ren (xi : nat -> nat) (n : nat) : nat :=
  match n with 0 => 0 | S k => S (xi k) end.

Fixpoint ktm_ren (xi : nat -> nat) (t : ktm) : ktm :=
  match t with
  | KTmVar x => KTmVar (xi x)
  | KTmAbsurd s r => KTmAbsurd s (ktm_ren xi r)
  | KTmUnit => KTmUnit
  | KTmPair a b => KTmPair (ktm_ren xi a) (ktm_ren xi b)
  | KTmFst r => KTmFst (ktm_ren xi r)
  | KTmSnd r => KTmSnd (ktm_ren xi r)
  | KTmInl s1 s2 r => KTmInl s1 s2 (ktm_ren xi r)
  | KTmInr s1 s2 r => KTmInr s1 s2 (ktm_ren xi r)
  | KTmCase r u v => KTmCase (ktm_ren xi r) (ktm_ren (k_up_ren xi) u) (ktm_ren (k_up_ren xi) v)
  | KTmIn F r => KTmIn F (ktm_ren xi r)
  | KTmOut r => KTmOut (ktm_ren xi r)
  | KTmMap G_ty alphas v bs => KTmMap G_ty alphas (ktm_ren xi v) (map (ktm_ren (k_up_ren xi)) bs)
  | KTmNorm r => KTmNorm (ktm_ren xi r)
  | KTmAdd m n => KTmAdd (ktm_ren xi m) (ktm_ren xi n)
  | KTmMul m n => KTmMul (ktm_ren xi m) (ktm_ren xi n)
  | KTmIter F sig u t0 b => KTmIter F sig (ktm_ren xi u) (ktm_ren (k_up_ren xi) t0) (ktm_ren xi b)
  end.

Definition ktm_shift (t : ktm) : ktm := ktm_ren S t.

Definition k_scons (t : ktm) (s : nat -> ktm) (n : nat) : ktm :=
  match n with 0 => t | S k => s k end.

Definition k_up_subst (s : nat -> ktm) (n : nat) : ktm :=
  match n with 0 => KTmVar 0 | S k => ktm_shift (s k) end.

Fixpoint ktm_subst (s : nat -> ktm) (t : ktm) : ktm :=
  match t with
  | KTmVar x => s x
  | KTmAbsurd sg r => KTmAbsurd sg (ktm_subst s r)
  | KTmUnit => KTmUnit
  | KTmPair a b => KTmPair (ktm_subst s a) (ktm_subst s b)
  | KTmFst r => KTmFst (ktm_subst s r)
  | KTmSnd r => KTmSnd (ktm_subst s r)
  | KTmInl s1 s2 r => KTmInl s1 s2 (ktm_subst s r)
  | KTmInr s1 s2 r => KTmInr s1 s2 (ktm_subst s r)
  | KTmCase r u v => KTmCase (ktm_subst s r) (ktm_subst (k_up_subst s) u) (ktm_subst (k_up_subst s) v)
  | KTmIn F r => KTmIn F (ktm_subst s r)
  | KTmOut r => KTmOut (ktm_subst s r)
  | KTmMap G_ty alphas v bs => KTmMap G_ty alphas (ktm_subst s v) (map (ktm_subst (k_up_subst s)) bs)
  | KTmNorm r => KTmNorm (ktm_subst s r)
  | KTmAdd m n => KTmAdd (ktm_subst s m) (ktm_subst s n)
  | KTmMul m n => KTmMul (ktm_subst s m) (ktm_subst s n)
  | KTmIter F sig u t0 b => KTmIter F sig (ktm_subst s u) (ktm_subst (k_up_subst s) t0) (ktm_subst s b)
  end.

Definition ktm_subst0 (arg t : ktm) : ktm := ktm_subst (k_scons arg KTmVar) t.

Fixpoint kfm_ren (xi : nat -> nat) (phi : kfm) : kfm :=
  match phi with
  | KFmBot => KFmBot
  | KFmTop => KFmTop
  | KFmEq sg a b => KFmEq sg (ktm_ren xi a) (ktm_ren xi b)
  | KFmSub sg ta a b => KFmSub sg ta (ktm_ren xi a) (ktm_ren xi b)
  | KFmAnd a b => KFmAnd (kfm_ren xi a) (kfm_ren xi b)
  | KFmOr a b => KFmOr (kfm_ren xi a) (kfm_ren xi b)
  | KFmImp a b => KFmImp (kfm_ren xi a) (kfm_ren xi b)
  | KFmForall sg a => KFmForall sg (kfm_ren (k_up_ren xi) a)
  | KFmExists sg a => KFmExists sg (kfm_ren (k_up_ren xi) a)
  end.

Definition kfm_shift (phi : kfm) : kfm := kfm_ren S phi.

Fixpoint kfm_subst (s : nat -> ktm) (phi : kfm) : kfm :=
  match phi with
  | KFmBot => KFmBot
  | KFmTop => KFmTop
  | KFmEq sg a b => KFmEq sg (ktm_subst s a) (ktm_subst s b)
  | KFmSub sg ta a b => KFmSub sg ta (ktm_subst s a) (ktm_subst s b)
  | KFmAnd a b => KFmAnd (kfm_subst s a) (kfm_subst s b)
  | KFmOr a b => KFmOr (kfm_subst s a) (kfm_subst s b)
  | KFmImp a b => KFmImp (kfm_subst s a) (kfm_subst s b)
  | KFmForall sg a => KFmForall sg (kfm_subst (k_up_subst s) a)
  | KFmExists sg a => KFmExists sg (kfm_subst (k_up_subst s) a)
  end.

Definition kfm_subst0 (arg : ktm) (phi : kfm) : kfm := kfm_subst (k_scons arg KTmVar) phi.

Definition KFmBForallSub (sig tau : ty) (t : ktm) (phi : kfm) : kfm :=
  KFmForall sig (KFmImp (KFmSub sig tau (KTmVar 0) (ktm_shift t)) phi).

Definition k_ind_hyp_ante (tau : ty) (phi : kfm) : kfm :=
  match tau with
  | TyMu F => KFmBForallSub (TyMu F) (unfold_mu F) (KTmOut (KTmVar 0)) (kfm_ren (k_up_ren S) phi)
  | _ => phi
  end.

Definition k_skip1 (n : nat) : nat := match n with 0 => 0 | S k => S (S k) end.
Definition k_skip2 (n : nat) : nat := match n with 0 => 0 | S k => S (S (S k)) end.
Definition k_skip3 (n : nat) : nat := match n with 0 => 0 | S k => S (S (S (S k))) end.

(* Proof combinators *)
Definition k_sym (sig : ty) (s : ktm) (p : kproof) : kproof :=
  KP_EqE (KFmEq sig (KTmVar 0) (ktm_shift s)) p (KP_EqI s).

Definition k_trans (sig : ty) (a : ktm) (p1 p2 : kproof) : kproof :=
  KP_EqE (KFmEq sig (ktm_shift a) (KTmVar 0)) p2 p1.

Definition k_cong (tau : ty) (s : ktm) (tmpl : ktm) (p_eq : kproof) : kproof :=
  KP_EqE (KFmEq tau (ktm_shift (ktm_subst0 s tmpl)) tmpl) p_eq (KP_EqI (ktm_subst0 s tmpl)).

Definition k_sub_trans (x y z : ktm) (px py : kproof) : kproof :=
  KP_ImpE (KP_Ax (KAx_S5_Trans x y z)) (KP_AndI px py).

Definition k_norm_mono (x y : ktm) (pxy : kproof) : kproof :=
  KP_ImpE (KP_Ax (KAx_S5_NormMono x y)) pxy.

Fixpoint k_succ_n (k : nat) (t : ktm) : ktm :=
  match k with 0 => t | S k' => KTmSucc (k_succ_n k' t) end.

Definition k_guard_eq (tau : ty) (t : ktm) (p_eta : kproof) : kproof :=
  match tau with
  | TyMu F =>
      let rhs := KTmIn F (KTmOut t) in
      let ax := KP_Ax (KAx_S4 F t (KTmOut t)) in
      let p_sub_rhs := KP_ImpE (KP_AndE2 ax) (KP_OrI1 p_eta (KFmSub tau (unfold_mu F) t (KTmOut t))) in
      KP_EqE (KFmSub tau tau (ktm_shift t) (KTmVar 0)) (k_sym tau t p_eta) p_sub_rhs
  | _ => KP_TopI
  end.

Definition k_mk_entry (G : ctx) (g : kfm) (p : kproof) : kthm_entry :=
  {| kthm_ctx := G; kthm_goal := g; kthm_budget := Some __fp; kthm_proof := p |}.

Definition k_iter_step_cand (F sig : ty) (v t b : ktm) : ktm :=
  let ib := KTmIter F sig (KTmVar 0) (ktm_ren (k_up_ren S) t) (ktm_shift b) in
  ktm_subst0 (KTmMap F [TyMu F] v [ib]) t.

(* Macro kernel constructors *)
Definition k_neg_step : ktm :=
  KTmCase (KTmVar 0)
    (KTmNil TyTwo)
    (KTmCons TyTwo (KTmCase (KTmFst (KTmVar 0)) KTmTT KTmFF) (KTmSnd (KTmVar 0))).
Definition k_neg_iter (w b : ktm) : ktm := KTmIter (FList TyTwo) TyW2 w k_neg_step b.
Definition k_neg_bits (w : ktm) : ktm := k_neg_iter w (KTmNorm w).

Definition k_dup_step : ktm :=
  KTmCase (KTmVar 0)
    (KTmNil TyTwo)
    (KTmCons TyTwo (KTmFst (KTmVar 0)) (KTmCons TyTwo (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0)))).
Definition k_dup_iter (w b : ktm) : ktm := KTmIter (FList TyTwo) TyW2 w k_dup_step b.
Definition k_dup_bits (w : ktm) : ktm := k_dup_iter w (KTmAdd (KTmNorm w) (KTmNorm w)).

Definition k_false_step : ktm :=
  KTmCase (KTmVar 0)
    (KTmNil TyTwo)
    (KTmCons TyTwo KTmFF (KTmVar 0)).
Definition k_false_iter (n b : ktm) : ktm := KTmIter FN1 TyW2 n k_false_step b.
Definition k_false_run (n : ktm) : ktm :=
  k_false_iter n (KTmAdd (KTmNorm n) (KTmAdd (KTmNorm n) (KTmNorm n))).

Definition k_keep_step : ktm :=
  KTmCase (KTmVar 0)
    (KTmNil TyTwo)
    (KTmCase (KTmFst (KTmVar 0))
      (KTmSnd (KTmVar 1))
      (KTmCons TyTwo KTmTT (KTmSnd (KTmVar 1)))).
Definition k_keep_iter (w b : ktm) : ktm := KTmIter (FList TyTwo) TyW2 w k_keep_step b.
Definition k_keep_tt (w : ktm) : ktm := k_keep_iter w (KTmNorm w).

Definition k_step_step : ktm :=
  KTmCase (KTmVar 0)
    KTmZeroN1
    (KTmCase (KTmFst (KTmVar 0))
      (KTmSucc (KTmSnd (KTmVar 1)))
      (KTmSucc (KTmSucc (KTmSnd (KTmVar 1))))).
Definition k_step_iter (w b : ktm) : ktm := KTmIter (FList TyTwo) TyN1 w k_step_step b.
Definition k_step_cost (w : ktm) : ktm := k_step_iter w (KTmNorm w).

(* Infrastructure IDs (0..34) *)
Definition id_sub_refl_n1   := 0.
Definition id_sub_refl_w2   := 1.
Definition id_two_exhaust   := 2.
Definition id_n_sub_succ    := 3.
Definition id_w_sub_cons    := 4.
Definition id_norm_ff       := 5.
Definition id_norm_tt       := 6.
Definition id_norm_two      := 7.
Definition id_norm_zero     := 8.
Definition id_norm_nil      := 9.
Definition id_norm_succ     := 10.
Definition id_norm_cons     := 11.
Definition id_le_zero_eq    := 12.
Definition id_le_succ_cases := 13.
Definition id_succ_le_0     := 14.
Definition id_succ_le_S     := 15.
Definition id_succ_le_succ  := 16.
Definition id_n_le_norm_0   := 17.
Definition id_n_le_norm_S   := 18.
Definition id_n_le_norm     := 19.
Definition id_add_zero_r_0  := 20.
Definition id_add_zero_r_S  := 21.
Definition id_add_zero_r    := 22.
Definition id_add_succ_r_0  := 23.
Definition id_add_succ_r_S  := 24.
Definition id_add_succ_r    := 25.
Definition id_add_mono_r_0  := 26.
Definition id_add_mono_r_S  := 27.
Definition id_add_mono_r    := 28.
Definition id_add_mono_l_0  := 29.
Definition id_add_mono_l_S  := 30.
Definition id_add_mono_l    := 31.
Definition id_le_add_r_0    := 32.
Definition id_le_add_r_S    := 33.
Definition id_le_add_r      := 34.

Definition args_at (d k : nat) : list ktm := map (fun i => KTmVar (d + i)) (seq 0 k).

Definition k_n1_ind (k : nat) (phi : kfm) (lid_zero lid_succ : nat) : kproof :=
  let phi_ind := kfm_ren k_skip1 phi in
  let phi_in_y := kfm_ren k_skip3 phi in
  let p_zero := KP_Lemma lid_zero (args_at 3 k) in
  let p_x_zero :=
    let p_y_unit := KP_Ax (KAx_D1_One (KTmVar 0)) in
    let p_out := KP_EqE (KFmEq (TySum TyOne TyN1) (KTmOut (KTmVar 2)) (KTmInl TyOne TyN1 (KTmVar 0)))
                        p_y_unit (KP_AndE2 (KP_Hyp 0)) in
    let p_eta := KP_Ax (KAx_D4_Eta (KTmVar 1)) in
    KP_EqE (KFmEq TyN1 (KTmVar 2) (KTmIn FN1 (KTmVar 0))) p_out p_eta in
  let p_inl := KP_EqE phi_in_y (k_sym TyN1 (KTmVar 1) p_x_zero) p_zero in
  let p_ih := KP_ImpE (KP_ForallE (KP_Hyp 2) (KTmVar 0)) (KP_AndE1 (KP_Hyp 0)) in
  let p_step := KP_Lemma lid_succ (KTmVar 0 :: args_at 3 k) in
  let p_ps := KP_ImpE p_step p_ih in
  let p_x_succ :=
    let p_eta := KP_Ax (KAx_D4_Eta (KTmVar 1)) in
    KP_EqE (KFmEq TyN1 (KTmVar 2) (KTmIn FN1 (KTmVar 0))) (KP_AndE2 (KP_Hyp 0)) p_eta in
  let p_inr := KP_EqE phi_in_y (k_sym TyN1 (KTmVar 1) p_x_succ) p_ps in
  let p_exh := KP_OrE (KP_Ax (KAx_D3_Exhaust (KTmOut (KTmVar 0))))
                      (KP_ExistsE phi_ind (KP_Hyp 0) p_inl)
                      (KP_ExistsE phi_ind (KP_Hyp 0) p_inr) in
  let p_all := KP_ForallI TyN1
                 (KP_ImpI (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 1))
                   (KP_ImpI (k_ind_hyp_ante TyN1 phi_ind) p_exh)) in
  let p_bforall := KP_ImpE (KP_Ax (KAx_SubInd Intuitionistic TyN1 (KTmVar 0) phi_ind)) p_all in
  KP_ImpE (KP_ForallE p_bforall (KTmVar 0)) (KP_Lemma id_sub_refl_n1 [KTmVar 0]).

Definition k_w2_ind (k : nat) (phi : kfm) (lid_nil lid_cons : nat) : kproof :=
  let phi_ind := kfm_ren k_skip1 phi in
  let phi_in_y := kfm_ren k_skip3 phi in
  let p_nil := KP_Lemma lid_nil (args_at 3 k) in
  let p_x_nil :=
    let p_y_unit := KP_Ax (KAx_D1_One (KTmVar 0)) in
    let p_out := KP_EqE (KFmEq (TySum TyOne (TyProd TyTwo TyW2)) (KTmOut (KTmVar 2))
                               (KTmInl TyOne (TyProd TyTwo TyW2) (KTmVar 0)))
                        p_y_unit (KP_AndE2 (KP_Hyp 0)) in
    let p_eta := KP_Ax (KAx_D4_Eta (KTmVar 1)) in
    KP_EqE (KFmEq TyW2 (KTmVar 2) (KTmIn (FList TyTwo) (KTmVar 0))) p_out p_eta in
  let p_inl := KP_EqE phi_in_y (k_sym TyW2 (KTmVar 1) p_x_nil) p_nil in
  let p_eta_p := KP_Ax (KAx_D2_Eta (KTmVar 0)) in
  let p_snd_le_pair :=
    KP_ImpE (KP_AndE2 (KP_Ax (KAx_S2 (KTmSnd (KTmVar 0)) (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0)))))
            (KP_OrI2 (KFmOr KFmBot (KFmSub TyW2 TyTwo (KTmSnd (KTmVar 0)) (KTmFst (KTmVar 0))))
                     (KP_Lemma id_sub_refl_w2 [KTmSnd (KTmVar 0)])) in
  let p_snd_le_p :=
    KP_EqE (KFmSub TyW2 (TyProd TyTwo TyW2) (KTmSnd (KTmVar 1)) (KTmVar 0))
           (k_sym (TyProd TyTwo TyW2) (KTmVar 0) p_eta_p)
           p_snd_le_pair in
  let p_snd_le_out := k_sub_trans (KTmSnd (KTmVar 0)) (KTmVar 0) (KTmOut (KTmVar 1))
                                  p_snd_le_p (KP_AndE1 (KP_Hyp 0)) in
  let p_ih := KP_ImpE (KP_ForallE (KP_Hyp 2) (KTmSnd (KTmVar 0))) p_snd_le_out in
  let p_step := KP_Lemma lid_cons (KTmFst (KTmVar 0) :: KTmSnd (KTmVar 0) :: args_at 3 k) in
  let p_pc := KP_ImpE p_step p_ih in
  let p_out_cons :=
    KP_EqE (KFmEq (TySum TyOne (TyProd TyTwo TyW2)) (KTmOut (KTmVar 2))
                  (KTmInr TyOne (TyProd TyTwo TyW2) (KTmVar 0)))
           p_eta_p (KP_AndE2 (KP_Hyp 0)) in
  let p_w_cons :=
    KP_EqE (KFmEq TyW2 (KTmVar 2) (KTmIn (FList TyTwo) (KTmVar 0)))
           p_out_cons (KP_Ax (KAx_D4_Eta (KTmVar 1))) in
  let p_inr :=
    KP_EqE phi_in_y (k_sym TyW2 (KTmVar 1) p_w_cons) p_pc in
  let p_exh := KP_OrE (KP_Ax (KAx_D3_Exhaust (KTmOut (KTmVar 0))))
                      (KP_ExistsE phi_ind (KP_Hyp 0) p_inl)
                      (KP_ExistsE phi_ind (KP_Hyp 0) p_inr) in
  let p_all := KP_ForallI TyW2
                 (KP_ImpI (KFmSub TyW2 TyW2 (KTmVar 0) (KTmVar 1))
                   (KP_ImpI (k_ind_hyp_ante TyW2 phi_ind) p_exh)) in
  let p_bforall := KP_ImpE (KP_Ax (KAx_SubInd Intuitionistic TyW2 (KTmVar 0) phi_ind)) p_all in
  KP_ImpE (KP_ForallE p_bforall (KTmVar 0)) (KP_Lemma id_sub_refl_w2 [KTmVar 0]).

(* Arithmetic helpers *)
Fixpoint k_succ_le_n (k : nat) (x y : ktm) (pxy : kproof) : kproof :=
  match k with
  | 0 => pxy
  | S k' =>
      let p' := k_succ_le_n k' x y pxy in
      KP_ImpE (KP_Lemma id_succ_le_succ [k_succ_n k' y; k_succ_n k' x]) p'
  end.

Fixpoint k_n_sub_succ_n (k : nat) (x : ktm) : kproof :=
  match k with
  | 0 => KP_Lemma id_sub_refl_n1 [x]
  | S k' =>
      let p' := k_n_sub_succ_n k' x in
      k_sub_trans x (k_succ_n k' x) (KTmSucc (k_succ_n k' x))
                  p' (KP_Lemma id_n_sub_succ [k_succ_n k' x])
  end.

Fixpoint k_add_succ_l_n (k : nat) (x y : ktm) : kproof :=
  match k with
  | 0 => KP_EqI (KTmAdd x y)
  | S k' =>
      let p_head := KP_Ax (KAx_N1_AddSucc (k_succ_n k' x) y) in
      let p_tail := k_cong TyN1 (KTmAdd (k_succ_n k' x) y) (KTmSucc (KTmVar 0)) (k_add_succ_l_n k' x y) in
      k_trans TyN1 (KTmAdd (k_succ_n k x) y) p_head p_tail
  end.

Fixpoint k_add_succ_r_n (k : nat) (x y : ktm) : kproof :=
  match k with
  | 0 => KP_EqI (KTmAdd x y)
  | S k' =>
      let p_head := KP_Lemma id_add_succ_r [x; k_succ_n k' y] in
      let p_tail := k_cong TyN1 (KTmAdd x (k_succ_n k' y)) (KTmSucc (KTmVar 0)) (k_add_succ_r_n k' x y) in
      k_trans TyN1 (KTmAdd x (k_succ_n k y)) p_head p_tail
  end.

Definition entries_infra : list kthm_entry :=
  [ (* 0: sub_refl_n1 *)
    k_mk_entry [TyN1] (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 0))
      (k_guard_eq TyN1 (KTmVar 0) (KP_Ax (KAx_D4_Eta (KTmVar 0))))
  ; (* 1: sub_refl_w2 *)
    k_mk_entry [TyW2] (KFmSub TyW2 TyW2 (KTmVar 0) (KTmVar 0))
      (k_guard_eq TyW2 (KTmVar 0) (KP_Ax (KAx_D4_Eta (KTmVar 0))))
  ; (* 2: two_exhaust *)
    k_mk_entry [TyTwo] (KFmOr (KFmEq TyTwo (KTmVar 0) KTmFF) (KFmEq TyTwo (KTmVar 0) KTmTT))
      (let goal := KFmOr (KFmEq TyTwo (KTmVar 0) KTmFF) (KFmEq TyTwo (KTmVar 0) KTmTT) in
       let p_l :=
         KP_ExistsE goal (KP_Hyp 0)
           (let p_eq := KP_EqE (KFmEq TyTwo (KTmVar 2) (KTmInl TyOne TyOne (KTmVar 0)))
                               (KP_Ax (KAx_D1_One (KTmVar 0))) (KP_AndE2 (KP_Hyp 0)) in
            KP_OrI1 p_eq (KFmEq TyTwo (KTmVar 1) KTmTT)) in
       let p_r :=
         KP_ExistsE goal (KP_Hyp 0)
           (let p_eq := KP_EqE (KFmEq TyTwo (KTmVar 2) (KTmInr TyOne TyOne (KTmVar 0)))
                               (KP_Ax (KAx_D1_One (KTmVar 0))) (KP_AndE2 (KP_Hyp 0)) in
            KP_OrI2 (KFmEq TyTwo (KTmVar 1) KTmFF) p_eq) in
       KP_OrE (KP_Ax (KAx_D3_Exhaust (KTmVar 0))) p_l p_r)
  ; (* 3: n_sub_succ *)
    k_mk_entry [TyN1] (KFmSub TyN1 TyN1 (KTmVar 0) (KTmSucc (KTmVar 0)))
      (let p_r := KP_ImpE (KP_AndE2 (KP_Ax (KAx_S3_R TyOne (KTmVar 0) (KTmVar 0))))
                          (KP_OrI2 KFmBot (KP_Lemma id_sub_refl_n1 [KTmVar 0])) in
       KP_ImpE (KP_AndE2 (KP_Ax (KAx_S4 FN1 (KTmVar 0) (KTmInr TyOne TyN1 (KTmVar 0)))))
               (KP_OrI2 (KFmEq TyN1 (KTmVar 0) (KTmSucc (KTmVar 0))) p_r))
  ; (* 4: w_sub_cons *)
    k_mk_entry [TyTwo; TyW2] (KFmSub TyW2 TyW2 (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1)))
      (let p_p := KP_ImpE (KP_AndE2 (KP_Ax (KAx_S2 (KTmVar 1) (KTmVar 0) (KTmVar 1))))
                          (KP_OrI2 (KFmOr KFmBot (KFmSub TyW2 TyTwo (KTmVar 1) (KTmVar 0)))
                                   (KP_Lemma id_sub_refl_w2 [KTmVar 1])) in
       let p_r := KP_ImpE (KP_AndE2 (KP_Ax (KAx_S3_R TyOne (KTmVar 1) (KTmPair (KTmVar 0) (KTmVar 1)))))
                          (KP_OrI2 KFmBot p_p) in
       KP_ImpE (KP_AndE2 (KP_Ax (KAx_S4 (FList TyTwo) (KTmVar 1) (KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) (KTmVar 1))))))
               (KP_OrI2 (KFmEq TyW2 (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p_r))
  ; (* 5: norm_ff *)
    k_mk_entry [] (KFmEq TyN1 (KTmNorm KTmFF) (k_succ_n 2 KTmZeroN1))
      (k_trans TyN1 (KTmNorm KTmFF)
        (KP_Ax (KAx_N2_Inl TyOne KTmUnit))
        (k_cong TyN1 (KTmNorm KTmUnit) (KTmSucc (KTmVar 0)) (KP_Ax KAx_N2_Unit)))
  ; (* 6: norm_tt *)
    k_mk_entry [] (KFmEq TyN1 (KTmNorm KTmTT) (k_succ_n 2 KTmZeroN1))
      (k_trans TyN1 (KTmNorm KTmTT)
        (KP_Ax (KAx_N2_Inr TyOne KTmUnit))
        (k_cong TyN1 (KTmNorm KTmUnit) (KTmSucc (KTmVar 0)) (KP_Ax KAx_N2_Unit)))
  ; (* 7: norm_two *)
    k_mk_entry [TyTwo] (KFmEq TyN1 (KTmNorm (KTmVar 0)) (k_succ_n 2 KTmZeroN1))
      (KP_OrE (KP_Lemma id_two_exhaust [KTmVar 0])
        (KP_EqE (KFmEq TyN1 (KTmNorm (KTmVar 0)) (k_succ_n 2 KTmZeroN1))
                (k_sym TyTwo (KTmVar 0) (KP_Hyp 0)) (KP_Lemma id_norm_ff []))
        (KP_EqE (KFmEq TyN1 (KTmNorm (KTmVar 0)) (k_succ_n 2 KTmZeroN1))
                (k_sym TyTwo (KTmVar 0) (KP_Hyp 0)) (KP_Lemma id_norm_tt [])))
  ; (* 8: norm_zero *)
    k_mk_entry [] (KFmEq TyN1 (KTmNorm KTmZeroN1) (k_succ_n 3 KTmZeroN1))
      (let p1 := KP_Ax (KAx_N2_In FN1 (KTmInl TyOne TyN1 KTmUnit)) in
       let p2 := k_cong TyN1 (KTmNorm (KTmInl TyOne TyN1 KTmUnit)) (KTmSucc (KTmVar 0))
                        (KP_Ax (KAx_N2_Inl TyN1 KTmUnit)) in
       let p3 := k_cong TyN1 (KTmNorm KTmUnit) (k_succ_n 2 (KTmVar 0)) (KP_Ax KAx_N2_Unit) in
       k_trans TyN1 (KTmNorm KTmZeroN1)
               p1 (k_trans TyN1 (KTmSucc (KTmNorm (KTmInl TyOne TyN1 KTmUnit))) p2 p3))
  ; (* 9: norm_nil *)
    k_mk_entry [] (KFmEq TyN1 (KTmNorm (KTmNil TyTwo)) (k_succ_n 3 KTmZeroN1))
      (let p1 := KP_Ax (KAx_N2_In (FList TyTwo) (KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit)) in
       let p2 := k_cong TyN1 (KTmNorm (KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit)) (KTmSucc (KTmVar 0))
                        (KP_Ax (KAx_N2_Inl (TyProd TyTwo TyW2) KTmUnit)) in
       let p3 := k_cong TyN1 (KTmNorm KTmUnit) (k_succ_n 2 (KTmVar 0)) (KP_Ax KAx_N2_Unit) in
       k_trans TyN1 (KTmNorm (KTmNil TyTwo))
               p1 (k_trans TyN1 (KTmSucc (KTmNorm (KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit))) p2 p3))
  ; (* 10: norm_succ *)
    k_mk_entry [TyN1] (KFmEq TyN1 (KTmNorm (KTmSucc (KTmVar 0))) (k_succ_n 2 (KTmNorm (KTmVar 0))))
      (k_trans TyN1 (KTmNorm (KTmSucc (KTmVar 0)))
        (KP_Ax (KAx_N2_In FN1 (KTmInr TyOne TyN1 (KTmVar 0))))
        (k_cong TyN1 (KTmNorm (KTmInr TyOne TyN1 (KTmVar 0))) (KTmSucc (KTmVar 0))
                (KP_Ax (KAx_N2_Inr TyOne (KTmVar 0)))))
  ; (* 11: norm_cons *)
    k_mk_entry [TyTwo; TyW2]
      (KFmEq TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (k_succ_n 5 (KTmNorm (KTmVar 1))))
      (let p1 := KP_Ax (KAx_N2_In (FList TyTwo) (KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) (KTmVar 1)))) in
       let p2 := k_cong TyN1 (KTmNorm (KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) (KTmVar 1))))
                        (KTmSucc (KTmVar 0))
                        (KP_Ax (KAx_N2_Inr TyOne (KTmPair (KTmVar 0) (KTmVar 1)))) in
       let p3 := k_cong TyN1 (KTmNorm (KTmPair (KTmVar 0) (KTmVar 1))) (k_succ_n 2 (KTmVar 0))
                        (KP_Ax (KAx_N2_Pair (KTmVar 0) (KTmVar 1))) in
       let p4 := k_cong TyN1 (KTmNorm (KTmVar 0)) (k_succ_n 3 (KTmAdd (KTmVar 0) (KTmNorm (KTmVar 2))))
                        (KP_Lemma id_norm_two [KTmVar 0]) in
       let p5 := k_cong TyN1 (KTmAdd (k_succ_n 2 KTmZeroN1) (KTmNorm (KTmVar 1))) (k_succ_n 3 (KTmVar 0))
                        (k_trans TyN1 (KTmAdd (k_succ_n 2 KTmZeroN1) (KTmNorm (KTmVar 1)))
                          (k_add_succ_l_n 2 KTmZeroN1 (KTmNorm (KTmVar 1)))
                          (k_cong TyN1 (KTmAdd KTmZeroN1 (KTmNorm (KTmVar 1))) (k_succ_n 2 (KTmVar 0))
                                  (KP_Ax (KAx_N1_AddZero (KTmNorm (KTmVar 1)))))) in
       k_trans TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p1
         (k_trans TyN1 (KTmSucc (KTmNorm (KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) (KTmVar 1))))) p2
           (k_trans TyN1 (k_succ_n 2 (KTmNorm (KTmPair (KTmVar 0) (KTmVar 1)))) p3
             (k_trans TyN1 (k_succ_n 3 (KTmAdd (KTmNorm (KTmVar 0)) (KTmNorm (KTmVar 1)))) p4 p5))))
  ; (* 12: le_zero_eq *)
    k_mk_entry [TyN1] (KFmImp (KFmSub TyN1 TyN1 (KTmVar 0) KTmZeroN1) (KFmEq TyN1 (KTmVar 0) KTmZeroN1))
      (KP_ImpI (KFmSub TyN1 TyN1 (KTmVar 0) KTmZeroN1)
        (let p_s4 := KP_ImpE (KP_AndE1 (KP_Ax (KAx_S4 FN1 (KTmVar 0) (KTmInl TyOne TyN1 KTmUnit)))) (KP_Hyp 0) in
         let p_r :=
           let p_s3 := KP_ImpE (KP_AndE1 (KP_Ax (KAx_S3_L TyN1 (KTmVar 0) KTmUnit))) (KP_Hyp 0) in
           KP_OrE p_s3
             (KP_BotE (KFmEq TyN1 (KTmVar 0) KTmZeroN1) (KP_Hyp 0))
             (KP_BotE (KFmEq TyN1 (KTmVar 0) KTmZeroN1)
               (KP_ImpE (KP_AndE1 (KP_Ax (KAx_S1 (KTmVar 0)))) (KP_Hyp 0))) in
         KP_OrE p_s4 (KP_Hyp 0) p_r))
  ; (* 13: le_succ_cases *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmVar 0) (KTmSucc (KTmVar 1)))
              (KFmOr (KFmEq TyN1 (KTmVar 0) (KTmSucc (KTmVar 1)))
                     (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 1))))
      (let g := KFmOr (KFmEq TyN1 (KTmVar 0) (KTmSucc (KTmVar 1))) (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 1)) in
       KP_ImpI (KFmSub TyN1 TyN1 (KTmVar 0) (KTmSucc (KTmVar 1)))
         (KP_OrE (KP_ImpE (KP_AndE1 (KP_Ax (KAx_S4 FN1 (KTmVar 0) (KTmInr TyOne TyN1 (KTmVar 1))))) (KP_Hyp 0))
           (KP_OrI1 (KP_Hyp 0) (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 1)))
           (KP_OrE (KP_ImpE (KP_AndE1 (KP_Ax (KAx_S3_R TyOne (KTmVar 0) (KTmVar 1)))) (KP_Hyp 0))
             (KP_BotE g (KP_Hyp 0))
             (KP_OrI2 (KFmEq TyN1 (KTmVar 0) (KTmSucc (KTmVar 1))) (KP_Hyp 0)))))
  ; (* 14: succ_le_0 : G=[x:TyN1] *)
    k_mk_entry [TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmVar 0) KTmZeroN1)
              (KFmSub TyN1 TyN1 (KTmSucc (KTmVar 0)) (KTmSucc KTmZeroN1)))
      (KP_ImpI (KFmSub TyN1 TyN1 (KTmVar 0) KTmZeroN1)
        (let p_eq := KP_ImpE (KP_Lemma id_le_zero_eq [KTmVar 0]) (KP_Hyp 0) in
         KP_EqE (KFmSub TyN1 TyN1 (KTmSucc (KTmVar 1)) (KTmSucc (KTmVar 0)))
                p_eq (KP_Lemma id_sub_refl_n1 [KTmSucc (KTmVar 0)])))
  ; (* 15: succ_le_S : G=[m:TyN1; x:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 0))
                      (KFmSub TyN1 TyN1 (KTmSucc (KTmVar 1)) (KTmSucc (KTmVar 0))))
              (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmSucc (KTmVar 0)))
                      (KFmSub TyN1 TyN1 (KTmSucc (KTmVar 1)) (KTmSucc (KTmSucc (KTmVar 0))))))
      (KP_ImpI (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 0))
                       (KFmSub TyN1 TyN1 (KTmSucc (KTmVar 1)) (KTmSucc (KTmVar 0))))
        (KP_ImpI (KFmSub TyN1 TyN1 (KTmVar 1) (KTmSucc (KTmVar 0)))
          (KP_OrE (KP_ImpE (KP_Lemma id_le_succ_cases [KTmVar 1; KTmVar 0]) (KP_Hyp 0))
            (KP_EqE (KFmSub TyN1 TyN1 (KTmSucc (KTmVar 2)) (KTmSucc (KTmVar 0)))
                    (KP_Hyp 0) (KP_Lemma id_sub_refl_n1 [KTmSucc (KTmVar 1)]))
            (k_sub_trans (KTmSucc (KTmVar 1)) (KTmSucc (KTmVar 0)) (KTmSucc (KTmSucc (KTmVar 0)))
                         (KP_ImpE (KP_Hyp 2) (KP_Hyp 0))
                         (KP_Lemma id_n_sub_succ [KTmSucc (KTmVar 0)])))))
  ; (* 16: succ_le_succ : G=[y:TyN1; x:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 0))
              (KFmSub TyN1 TyN1 (KTmSucc (KTmVar 1)) (KTmSucc (KTmVar 0))))
      (k_n1_ind 1 (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 0))
                          (KFmSub TyN1 TyN1 (KTmSucc (KTmVar 1)) (KTmSucc (KTmVar 0))))
                id_succ_le_0 id_succ_le_S)
  ; (* 17: n_le_norm_0 *)
    k_mk_entry [] (KFmSub TyN1 TyN1 KTmZeroN1 (KTmNorm KTmZeroN1))
      (KP_EqE (KFmSub TyN1 TyN1 KTmZeroN1 (KTmVar 0))
              (k_sym TyN1 (KTmNorm KTmZeroN1) (KP_Lemma id_norm_zero []))
              (k_n_sub_succ_n 3 KTmZeroN1))
  ; (* 18: n_le_norm_S *)
    k_mk_entry [TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmVar 0) (KTmNorm (KTmVar 0)))
              (KFmSub TyN1 TyN1 (KTmSucc (KTmVar 0)) (KTmNorm (KTmSucc (KTmVar 0)))))
      (KP_ImpI (KFmSub TyN1 TyN1 (KTmVar 0) (KTmNorm (KTmVar 0)))
        (let p1 := KP_ImpE (KP_Lemma id_succ_le_succ [KTmNorm (KTmVar 0); KTmVar 0]) (KP_Hyp 0) in
         let p2 := k_sub_trans (KTmSucc (KTmVar 0)) (KTmSucc (KTmNorm (KTmVar 0))) (k_succ_n 2 (KTmNorm (KTmVar 0)))
                               p1 (KP_Lemma id_n_sub_succ [KTmSucc (KTmNorm (KTmVar 0))]) in
         KP_EqE (KFmSub TyN1 TyN1 (KTmSucc (KTmVar 1)) (KTmVar 0))
                (k_sym TyN1 (KTmNorm (KTmSucc (KTmVar 0))) (KP_Lemma id_norm_succ [KTmVar 0]))
                p2))
  ; (* 19: n_le_norm *)
    k_mk_entry [TyN1] (KFmSub TyN1 TyN1 (KTmVar 0) (KTmNorm (KTmVar 0)))
      (k_n1_ind 0 (KFmSub TyN1 TyN1 (KTmVar 0) (KTmNorm (KTmVar 0))) id_n_le_norm_0 id_n_le_norm_S)
  ; (* 20: add_zero_r_0 *)
    k_mk_entry [] (KFmEq TyN1 (KTmAdd KTmZeroN1 KTmZeroN1) KTmZeroN1)
      (KP_Ax (KAx_N1_AddZero KTmZeroN1))
  ; (* 21: add_zero_r_S *)
    k_mk_entry [TyN1]
      (KFmImp (KFmEq TyN1 (KTmAdd (KTmVar 0) KTmZeroN1) (KTmVar 0))
              (KFmEq TyN1 (KTmAdd (KTmSucc (KTmVar 0)) KTmZeroN1) (KTmSucc (KTmVar 0))))
      (KP_ImpI (KFmEq TyN1 (KTmAdd (KTmVar 0) KTmZeroN1) (KTmVar 0))
        (k_trans TyN1 (KTmAdd (KTmSucc (KTmVar 0)) KTmZeroN1)
          (KP_Ax (KAx_N1_AddSucc (KTmVar 0) KTmZeroN1))
          (k_cong TyN1 (KTmAdd (KTmVar 0) KTmZeroN1) (KTmSucc (KTmVar 0)) (KP_Hyp 0))))
  ; (* 22: add_zero_r *)
    k_mk_entry [TyN1] (KFmEq TyN1 (KTmAdd (KTmVar 0) KTmZeroN1) (KTmVar 0))
      (k_n1_ind 0 (KFmEq TyN1 (KTmAdd (KTmVar 0) KTmZeroN1) (KTmVar 0)) id_add_zero_r_0 id_add_zero_r_S)
  ; (* 23: add_succ_r_0 : G=[y:TyN1] *)
    k_mk_entry [TyN1]
      (KFmEq TyN1 (KTmAdd KTmZeroN1 (KTmSucc (KTmVar 0))) (KTmSucc (KTmAdd KTmZeroN1 (KTmVar 0))))
      (k_trans TyN1 (KTmAdd KTmZeroN1 (KTmSucc (KTmVar 0)))
        (KP_Ax (KAx_N1_AddZero (KTmSucc (KTmVar 0))))
        (k_cong TyN1 (KTmVar 0) (KTmSucc (KTmVar 0)) (k_sym TyN1 (KTmAdd KTmZeroN1 (KTmVar 0)) (KP_Ax (KAx_N1_AddZero (KTmVar 0))))))
  ; (* 24: add_succ_r_S : G=[m:TyN1; y:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmEq TyN1 (KTmAdd (KTmVar 0) (KTmSucc (KTmVar 1))) (KTmSucc (KTmAdd (KTmVar 0) (KTmVar 1))))
              (KFmEq TyN1 (KTmAdd (KTmSucc (KTmVar 0)) (KTmSucc (KTmVar 1))) (KTmSucc (KTmAdd (KTmSucc (KTmVar 0)) (KTmVar 1)))))
      (KP_ImpI (KFmEq TyN1 (KTmAdd (KTmVar 0) (KTmSucc (KTmVar 1))) (KTmSucc (KTmAdd (KTmVar 0) (KTmVar 1))))
        (let p1 := KP_Ax (KAx_N1_AddSucc (KTmVar 0) (KTmSucc (KTmVar 1))) in
         let p2 := k_cong TyN1 (KTmAdd (KTmVar 0) (KTmSucc (KTmVar 1))) (KTmSucc (KTmVar 0)) (KP_Hyp 0) in
         let p3 := k_cong TyN1 (KTmSucc (KTmAdd (KTmVar 0) (KTmVar 1))) (KTmSucc (KTmVar 0))
                          (k_sym TyN1 (KTmAdd (KTmSucc (KTmVar 0)) (KTmVar 1))
                                 (KP_Ax (KAx_N1_AddSucc (KTmVar 0) (KTmVar 1)))) in
         k_trans TyN1 (KTmAdd (KTmSucc (KTmVar 0)) (KTmSucc (KTmVar 1))) p1
           (k_trans TyN1 (KTmSucc (KTmAdd (KTmVar 0) (KTmSucc (KTmVar 1)))) p2 p3)))
  ; (* 25: add_succ_r : G=[x:TyN1; y:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmEq TyN1 (KTmAdd (KTmVar 0) (KTmSucc (KTmVar 1))) (KTmSucc (KTmAdd (KTmVar 0) (KTmVar 1))))
      (k_n1_ind 1 (KFmEq TyN1 (KTmAdd (KTmVar 0) (KTmSucc (KTmVar 1))) (KTmSucc (KTmAdd (KTmVar 0) (KTmVar 1))))
                id_add_succ_r_0 id_add_succ_r_S)
  ; (* 26: add_mono_r_0 : G=[x:TyN1; y:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 1))
              (KFmSub TyN1 TyN1 (KTmAdd (KTmVar 0) KTmZeroN1) (KTmAdd (KTmVar 1) KTmZeroN1)))
      (KP_ImpI (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 1))
        (let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 2))
                          (k_sym TyN1 (KTmAdd (KTmVar 0) KTmZeroN1) (KP_Lemma id_add_zero_r [KTmVar 0]))
                          (KP_Hyp 0) in
         KP_EqE (KFmSub TyN1 TyN1 (KTmAdd (KTmVar 1) KTmZeroN1) (KTmVar 0))
                (k_sym TyN1 (KTmAdd (KTmVar 1) KTmZeroN1) (KP_Lemma id_add_zero_r [KTmVar 1]))
                p1))
  ; (* 27: add_mono_r_S : G=[m:TyN1; x:TyN1; y:TyN1] *)
    k_mk_entry [TyN1; TyN1; TyN1]
      (KFmImp (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmAdd (KTmVar 1) (KTmVar 0)) (KTmAdd (KTmVar 2) (KTmVar 0))))
              (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmAdd (KTmVar 1) (KTmSucc (KTmVar 0))) (KTmAdd (KTmVar 2) (KTmSucc (KTmVar 0))))))
      (KP_ImpI (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
                       (KFmSub TyN1 TyN1 (KTmAdd (KTmVar 1) (KTmVar 0)) (KTmAdd (KTmVar 2) (KTmVar 0))))
        (KP_ImpI (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
          (let p_le := KP_ImpE (KP_Lemma id_succ_le_succ [KTmAdd (KTmVar 2) (KTmVar 0); KTmAdd (KTmVar 1) (KTmVar 0)])
                               (KP_ImpE (KP_Hyp 1) (KP_Hyp 0)) in
           let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (KTmSucc (KTmAdd (KTmVar 3) (KTmVar 1))))
                            (k_sym TyN1 (KTmAdd (KTmVar 1) (KTmSucc (KTmVar 0)))
                                   (KP_Lemma id_add_succ_r [KTmVar 1; KTmVar 0]))
                            p_le in
           KP_EqE (KFmSub TyN1 TyN1 (KTmAdd (KTmVar 2) (KTmSucc (KTmVar 1))) (KTmVar 0))
                  (k_sym TyN1 (KTmAdd (KTmVar 2) (KTmSucc (KTmVar 0)))
                         (KP_Lemma id_add_succ_r [KTmVar 2; KTmVar 0]))
                  p1)))
  ; (* 28: add_mono_r : G=[z:TyN1; x:TyN1; y:TyN1] *)
    k_mk_entry [TyN1; TyN1; TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
              (KFmSub TyN1 TyN1 (KTmAdd (KTmVar 1) (KTmVar 0)) (KTmAdd (KTmVar 2) (KTmVar 0))))
      (k_n1_ind 2 (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
                          (KFmSub TyN1 TyN1 (KTmAdd (KTmVar 1) (KTmVar 0)) (KTmAdd (KTmVar 2) (KTmVar 0))))
                id_add_mono_r_0 id_add_mono_r_S)
  ; (* 29: add_mono_l_0 : G=[x:TyN1; y:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 1))
              (KFmSub TyN1 TyN1 (KTmAdd KTmZeroN1 (KTmVar 0)) (KTmAdd KTmZeroN1 (KTmVar 1))))
      (KP_ImpI (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 1))
        (let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (KTmVar 2))
                          (k_sym TyN1 (KTmAdd KTmZeroN1 (KTmVar 0)) (KP_Ax (KAx_N1_AddZero (KTmVar 0))))
                          (KP_Hyp 0) in
         KP_EqE (KFmSub TyN1 TyN1 (KTmAdd KTmZeroN1 (KTmVar 1)) (KTmVar 0))
                (k_sym TyN1 (KTmAdd KTmZeroN1 (KTmVar 1)) (KP_Ax (KAx_N1_AddZero (KTmVar 1))))
                p1))
  ; (* 30: add_mono_l_S : G=[m:TyN1; x:TyN1; y:TyN1] *)
    k_mk_entry [TyN1; TyN1; TyN1]
      (KFmImp (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmAdd (KTmVar 0) (KTmVar 1)) (KTmAdd (KTmVar 0) (KTmVar 2))))
              (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmAdd (KTmSucc (KTmVar 0)) (KTmVar 1)) (KTmAdd (KTmSucc (KTmVar 0)) (KTmVar 2)))))
      (KP_ImpI (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
                       (KFmSub TyN1 TyN1 (KTmAdd (KTmVar 0) (KTmVar 1)) (KTmAdd (KTmVar 0) (KTmVar 2))))
        (KP_ImpI (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
          (let p_le := KP_ImpE (KP_Lemma id_succ_le_succ [KTmAdd (KTmVar 0) (KTmVar 2); KTmAdd (KTmVar 0) (KTmVar 1)])
                               (KP_ImpE (KP_Hyp 1) (KP_Hyp 0)) in
           let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (KTmSucc (KTmAdd (KTmVar 1) (KTmVar 3))))
                            (k_sym TyN1 (KTmAdd (KTmSucc (KTmVar 0)) (KTmVar 1))
                                   (KP_Ax (KAx_N1_AddSucc (KTmVar 0) (KTmVar 1))))
                            p_le in
           KP_EqE (KFmSub TyN1 TyN1 (KTmAdd (KTmSucc (KTmVar 1)) (KTmVar 2)) (KTmVar 0))
                  (k_sym TyN1 (KTmAdd (KTmSucc (KTmVar 0)) (KTmVar 2))
                         (KP_Ax (KAx_N1_AddSucc (KTmVar 0) (KTmVar 2))))
                  p1)))
  ; (* 31: add_mono_l : G=[z:TyN1; x:TyN1; y:TyN1] *)
    k_mk_entry [TyN1; TyN1; TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
              (KFmSub TyN1 TyN1 (KTmAdd (KTmVar 0) (KTmVar 1)) (KTmAdd (KTmVar 0) (KTmVar 2))))
      (k_n1_ind 2 (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 2))
                          (KFmSub TyN1 TyN1 (KTmAdd (KTmVar 0) (KTmVar 1)) (KTmAdd (KTmVar 0) (KTmVar 2))))
                id_add_mono_l_0 id_add_mono_l_S)
  ; (* 32: le_add_r_0 : G=[x:TyN1] *)
    k_mk_entry [TyN1] (KFmSub TyN1 TyN1 (KTmVar 0) (KTmAdd (KTmVar 0) KTmZeroN1))
      (KP_EqE (KFmSub TyN1 TyN1 (KTmVar 1) (KTmVar 0))
              (k_sym TyN1 (KTmAdd (KTmVar 0) KTmZeroN1) (KP_Lemma id_add_zero_r [KTmVar 0]))
              (KP_Lemma id_sub_refl_n1 [KTmVar 0]))
  ; (* 33: le_add_r_S : G=[m:TyN1; x:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmVar 1) (KTmAdd (KTmVar 1) (KTmVar 0)))
              (KFmSub TyN1 TyN1 (KTmVar 1) (KTmAdd (KTmVar 1) (KTmSucc (KTmVar 0)))))
      (KP_ImpI (KFmSub TyN1 TyN1 (KTmVar 1) (KTmAdd (KTmVar 1) (KTmVar 0)))
        (let p_le := k_sub_trans (KTmVar 1) (KTmAdd (KTmVar 1) (KTmVar 0)) (KTmSucc (KTmAdd (KTmVar 1) (KTmVar 0)))
                                 (KP_Hyp 0) (KP_Lemma id_n_sub_succ [KTmAdd (KTmVar 1) (KTmVar 0)]) in
         KP_EqE (KFmSub TyN1 TyN1 (KTmVar 2) (KTmVar 0))
                (k_sym TyN1 (KTmAdd (KTmVar 1) (KTmSucc (KTmVar 0)))
                       (KP_Lemma id_add_succ_r [KTmVar 1; KTmVar 0]))
                p_le))
  ; (* 34: le_add_r : G=[y:TyN1; x:TyN1] *)
    k_mk_entry [TyN1; TyN1] (KFmSub TyN1 TyN1 (KTmVar 1) (KTmAdd (KTmVar 1) (KTmVar 0)))
      (k_n1_ind 1 (KFmSub TyN1 TyN1 (KTmVar 1) (KTmAdd (KTmVar 1) (KTmVar 0))) id_le_add_r_0 id_le_add_r_S)
  ].

Lemma __chk_infra : check_module entries_infra = true.
Proof. vm_compute. reflexivity. Qed.

(* Generic map helpers *)
Definition k_map_list_nil (sig : ty) (t_step b : ktm) : kproof :=
  let ib := KTmIter (FList TyTwo) sig (KTmVar 0) (ktm_ren (k_up_ren S) t_step) (ktm_shift b) in
  let p1 := KP_Ax (KAx_D5_SumL TyOne (TyProd TyTwo (TyVar 0)) [TyW2] [ib] KTmUnit) in
  let p2 := KP_Ax (KAx_D5_One [TyW2] [ib]) in
  KP_EqE (KFmEq (TySum TyOne (TyProd TyTwo sig))
                (ktm_shift (KTmMap (FList TyTwo) [TyW2] (KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit) [ib]))
                (KTmInl TyOne (TyProd TyTwo sig) (KTmVar 0))) p2 p1.

Definition k_map_two (h_eq : ktm) (ib : ktm) : kproof :=
  let p_ff :=
    k_trans TyTwo (KTmMap TyTwo [TyW2] KTmFF [ib])
      (KP_Ax (KAx_D5_SumL TyOne TyOne [TyW2] [ib] KTmUnit))
      (k_cong TyTwo (KTmMap TyOne [TyW2] KTmUnit [ib]) (KTmInl TyOne TyOne (KTmVar 0)) (KP_Ax (KAx_D5_One [TyW2] [ib]))) in
  let p_tt :=
    k_trans TyTwo (KTmMap TyTwo [TyW2] KTmTT [ib])
      (KP_Ax (KAx_D5_SumR TyOne TyOne [TyW2] [ib] KTmUnit))
      (k_cong TyTwo (KTmMap TyOne [TyW2] KTmUnit [ib]) (KTmInr TyOne TyOne (KTmVar 0)) (KP_Ax (KAx_D5_One [TyW2] [ib]))) in
  let phi_rw := KFmEq TyTwo (KTmMap TyTwo [TyW2] (KTmVar 0) [ktm_ren (k_up_ren S) ib]) (KTmVar 0) in
  KP_OrE (KP_Lemma id_two_exhaust [h_eq])
    (KP_EqE phi_rw (k_sym TyTwo h_eq (KP_Hyp 0)) p_ff)
    (KP_EqE phi_rw (k_sym TyTwo h_eq (KP_Hyp 0)) p_tt).

Definition k_map_list_cons (sig : ty) (t_step b h t : ktm) : kproof :=
  let ib := KTmIter (FList TyTwo) sig (KTmVar 0) (ktm_ren (k_up_ren S) t_step) (ktm_shift b) in
  let p_sum := KP_Ax (KAx_D5_SumR TyOne (TyProd TyTwo (TyVar 0)) [TyW2] [ib] (KTmPair h t)) in
  let p_prod := KP_Ax (KAx_D5_Prod TyTwo (TyVar 0) [TyW2] [ib] h t) in
  let p_h := k_map_two h ib in
  let p_t := KP_Ax (KAx_D5_Var [TyW2] [ib] 0 t) in
  let p_pair :=
    let p_h' := k_cong (TyProd TyTwo sig) (KTmMap TyTwo [TyW2] h [ib])
                       (KTmPair (KTmVar 0) (ktm_shift (KTmMap (TyVar 0) [TyW2] t [ib]))) p_h in
    let p_t' := k_cong (TyProd TyTwo sig) (KTmMap (TyVar 0) [TyW2] t [ib])
                       (KTmPair (ktm_shift h) (KTmVar 0)) p_t in
    k_trans (TyProd TyTwo sig) (KTmMap (TyProd TyTwo (TyVar 0)) [TyW2] (KTmPair h t) [ib])
      p_prod (k_trans (TyProd TyTwo sig) (KTmPair (KTmMap TyTwo [TyW2] h [ib]) (KTmMap (TyVar 0) [TyW2] t [ib])) p_h' p_t') in
  k_trans (TySum TyOne (TyProd TyTwo sig))
          (KTmMap (FList TyTwo) [TyW2] (KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair h t)) [ib])
    p_sum
    (k_cong (TySum TyOne (TyProd TyTwo sig))
            (KTmMap (TyProd TyTwo (TyVar 0)) [TyW2] (KTmPair h t) [ib])
            (KTmInr TyOne (TyProd TyTwo sig) (KTmVar 0))
            p_pair).

Definition k_cand_from_map (F sig : ty) (v t_step b v_mapped : ktm) (p_map : kproof) : kproof :=
  let v_map := KTmMap F [TyMu F] v [KTmIter F sig (KTmVar 0) (ktm_ren (k_up_ren S) t_step) (ktm_shift b)] in
  let cand_mapped := ktm_subst0 v_mapped t_step in
  KP_EqE (KFmEq sig (ktm_shift cand_mapped) t_step)
         (k_sym (ty_subst0 sig F) v_map p_map)
         (KP_EqI cand_mapped).

Definition k_fire_i1 (F sig : ty) (v t_step b rhs : ktm) (p_cand_eq : kproof) (p_bound : kproof) : kproof :=
  let cand := k_iter_step_cand F sig v t_step b in
  let p_guard := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm (ktm_shift b)))
                        (k_sym sig cand p_cand_eq) p_bound in
  let p_ax := KP_ImpE (KP_Ax (KAx_I1 F sig v t_step b)) p_guard in
  k_trans sig (KTmIter F sig (KTmIn F v) t_step b) p_ax p_cand_eq.

(* Stage 1: neg_bits (entries 35..44) *)
Definition id_neg_u0     := 35.
Definition id_neg_uc     := 36.
Definition id_neg_bnd_0  := 37.
Definition id_neg_bnd_S  := 38.
Definition id_neg_bnd    := 39.
Definition id_neg_irr_0  := 40.
Definition id_neg_irr_S  := 41.
Definition id_neg_irr    := 42.
Definition id_neg_nil    := 43.
Definition id_neg_cons   := 44.

Definition entries_s1 : list kthm_entry :=
  let F := FList TyTwo in
  let v_nil := KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit in
  let p_nil_cand (b : ktm) :=
    let p_map := k_map_list_nil TyW2 k_neg_step b in
    let p_c1 := k_cand_from_map F TyW2 v_nil k_neg_step b v_nil p_map in
    let p_c2 := KP_Ax (KAx_D3_BetaL (TyProd TyTwo TyW2) KTmUnit (KTmNil TyTwo)
                       (KTmCons TyTwo (KTmCase (KTmFst (KTmVar 0)) KTmTT KTmFF) (KTmSnd (KTmVar 0)))) in
    k_sym TyW2 (k_iter_step_cand F TyW2 v_nil k_neg_step b)
      (k_trans TyW2 (k_iter_step_cand F TyW2 v_nil k_neg_step b) p_c1 p_c2) in
  let v_cons := KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) (KTmVar 1)) in
  let rec := k_neg_iter (KTmVar 1) (KTmVar 2) in
  let v_cons_m := KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) rec) in
  let rhs_cons := KTmCons TyTwo (KTmCase (KTmVar 0) KTmTT KTmFF) rec in
  let p_cons_cand :=
    let p_map := k_map_list_cons TyW2 k_neg_step (KTmVar 2) (KTmVar 0) (KTmVar 1) in
    let p_c1 := k_cand_from_map F TyW2 v_cons k_neg_step (KTmVar 2) v_cons_m p_map in
    let p_c2 := KP_Ax (KAx_D3_BetaR TyOne (KTmPair (KTmVar 0) rec)
                       (KTmNil TyTwo)
                       (KTmCons TyTwo (KTmCase (KTmFst (KTmVar 0)) KTmTT KTmFF) (KTmSnd (KTmVar 0)))) in
    let pair_tm := KTmPair (KTmVar 0) rec in
    let p_fst := KP_Ax (KAx_D2_Fst (KTmVar 0) rec) in
    let p_snd := KP_Ax (KAx_D2_Snd (KTmVar 0) rec) in
    let p_c3 := k_cong TyW2 (KTmFst pair_tm)
                       (KTmCons TyTwo (KTmCase (KTmVar 0) KTmTT KTmFF) (KTmSnd (ktm_shift pair_tm))) p_fst in
    let p_c4 := k_cong TyW2 (KTmSnd pair_tm)
                       (KTmCons TyTwo (KTmCase (KTmVar 1) KTmTT KTmFF) (KTmVar 0)) p_snd in
    let t_cand := k_iter_step_cand F TyW2 v_cons k_neg_step (KTmVar 2) in
    let t_b2 := ktm_subst0 v_cons_m k_neg_step in
    let t_b3 := KTmCons TyTwo (KTmCase (KTmFst pair_tm) KTmTT KTmFF) (KTmSnd pair_tm) in
    let t_b4 := KTmCons TyTwo (KTmCase (KTmVar 0) KTmTT KTmFF) (KTmSnd pair_tm) in
    k_sym TyW2 t_cand
      (k_trans TyW2 t_cand p_c1 (k_trans TyW2 t_b2 p_c2 (k_trans TyW2 t_b3 p_c3 p_c4))) in
  [ (* 35: neg_u0 : [b:TyN1] *)
    k_mk_entry [TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
              (KFmEq TyW2 (k_neg_iter (KTmNil TyTwo) (KTmVar 0)) (KTmNil TyTwo)))
      (KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
        (let p_le := k_sub_trans (KTmNorm (KTmNil TyTwo)) (KTmVar 0) (KTmNorm (KTmVar 0))
                                 (KP_Hyp 0) (KP_Lemma id_n_le_norm [KTmVar 0]) in
         k_fire_i1 F TyW2 v_nil k_neg_step (KTmVar 0) (KTmNil TyTwo) (p_nil_cand (KTmVar 0)) p_le))
  ; (* 36: neg_uc : [h:TyTwo; t:TyW2; b:TyN1] *)
    k_mk_entry [TyTwo; TyW2; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1))))
              (KFmEq TyW2 (k_neg_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)) rhs_cons))
      (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                       (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1))))
        (let p_le_rec := KP_AndE2 (KP_Hyp 0) in
         let p_le_b := KP_AndE1 (KP_Hyp 0) in
         let p_n_rhs := KP_Lemma id_norm_cons [KTmCase (KTmVar 0) KTmTT KTmFF; rec] in
         let p_n_con := KP_Lemma id_norm_cons [KTmVar 0; KTmVar 1] in
         let p_s5 := k_succ_le_n 5 (KTmNorm rec) (KTmNorm (KTmVar 1)) p_le_rec in
         let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (k_succ_n 5 (KTmNorm (KTmVar 2))))
                          (k_sym TyN1 (KTmNorm rhs_cons) p_n_rhs) p_s5 in
         let p2 := KP_EqE (KFmSub TyN1 TyN1 (ktm_shift (KTmNorm rhs_cons)) (KTmVar 0))
                          (k_sym TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p_n_con) p1 in
         let p_bound := k_sub_trans (KTmNorm rhs_cons) (KTmVar 2) (KTmNorm (KTmVar 2))
                          (k_sub_trans (KTmNorm rhs_cons) (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2) p2 p_le_b)
                          (KP_Lemma id_n_le_norm [KTmVar 2]) in
         k_fire_i1 F TyW2 v_cons k_neg_step (KTmVar 2) rhs_cons p_cons_cand p_bound))
  ; (* 37: neg_bnd_0 : [b:TyN1] *)
    k_mk_entry [TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
              (KFmSub TyN1 TyN1 (KTmNorm (k_neg_iter (KTmNil TyTwo) (KTmVar 0))) (KTmNorm (KTmNil TyTwo))))
      (KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
        (let p_eq := KP_ImpE (KP_Lemma id_neg_u0 [KTmVar 0]) (KP_Hyp 0) in
         KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm (KTmNil TyTwo)))
                (k_sym TyW2 (k_neg_iter (KTmNil TyTwo) (KTmVar 0)) p_eq)
                (KP_Lemma id_sub_refl_n1 [KTmNorm (KTmNil TyTwo)])))
  ; (* 38: neg_bnd_S : [h:TyTwo; t:TyW2; b:TyN1] *)
    k_mk_entry [TyTwo; TyW2; TyN1]
      (KFmImp (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1))))
              (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmNorm (k_neg_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)))
                                       (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))))))
      (KP_ImpI (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 2))
                       (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1))))
        (KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
          (let p_tb := k_sub_trans (KTmNorm (KTmVar 1)) (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2)
                                   (k_norm_mono (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1))
                                                (KP_Lemma id_w_sub_cons [KTmVar 0; KTmVar 1]))
                                   (KP_Hyp 0) in
           let p_rec := KP_ImpE (KP_Hyp 1) p_tb in
           let p_eq := KP_ImpE (KP_Lemma id_neg_uc [KTmVar 0; KTmVar 1; KTmVar 2]) (KP_AndI (KP_Hyp 0) p_rec) in
           let p_s5 := k_succ_le_n 5 (KTmNorm rec) (KTmNorm (KTmVar 1)) p_rec in
           let p_n1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (k_succ_n 5 (KTmNorm (KTmVar 2))))
                              (k_sym TyN1 (KTmNorm rhs_cons) (KP_Lemma id_norm_cons [KTmCase (KTmVar 0) KTmTT KTmFF; rec])) p_s5 in
           let p_n2 := KP_EqE (KFmSub TyN1 TyN1 (ktm_shift (KTmNorm rhs_cons)) (KTmVar 0))
                              (k_sym TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KP_Lemma id_norm_cons [KTmVar 0; KTmVar 1])) p_n1 in
           KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (ktm_shift (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1)))))
                  (k_sym TyW2 (k_neg_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)) p_eq) p_n2)))
  ; (* 39: neg_bnd : [w:TyW2; b:TyN1] *)
    k_mk_entry [TyW2; TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 1))
              (KFmSub TyN1 TyN1 (KTmNorm (k_neg_iter (KTmVar 0) (KTmVar 1))) (KTmNorm (KTmVar 0))))
      (k_w2_ind 1 (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 1))
                          (KFmSub TyN1 TyN1 (KTmNorm (k_neg_iter (KTmVar 0) (KTmVar 1))) (KTmNorm (KTmVar 0))))
                id_neg_bnd_0 id_neg_bnd_S)
  ; (* 40: neg_irr_0 : [b1:TyN1; b2:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
                      (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 1)))
              (KFmEq TyW2 (k_neg_iter (KTmNil TyTwo) (KTmVar 0)) (k_neg_iter (KTmNil TyTwo) (KTmVar 1))))
      (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
                       (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 1)))
        (let p1 := KP_ImpE (KP_Lemma id_neg_u0 [KTmVar 0]) (KP_AndE1 (KP_Hyp 0)) in
         let p2 := KP_ImpE (KP_Lemma id_neg_u0 [KTmVar 1]) (KP_AndE2 (KP_Hyp 0)) in
         k_trans TyW2 (k_neg_iter (KTmNil TyTwo) (KTmVar 0)) p1
                 (k_sym TyW2 (k_neg_iter (KTmNil TyTwo) (KTmVar 1)) p2)))
  ; (* 41: neg_irr_S : [h:TyTwo; t:TyW2; b1:TyN1; b2:TyN1] *)
    k_mk_entry [TyTwo; TyW2; TyN1; TyN1]
      (KFmImp (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 2))
                              (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 3)))
                      (KFmEq TyW2 (k_neg_iter (KTmVar 1) (KTmVar 2)) (k_neg_iter (KTmVar 1) (KTmVar 3))))
              (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                              (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 3)))
                      (KFmEq TyW2 (k_neg_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2))
                                  (k_neg_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 3)))))
      (KP_ImpI (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 2))
                               (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 3)))
                       (KFmEq TyW2 (k_neg_iter (KTmVar 1) (KTmVar 2)) (k_neg_iter (KTmVar 1) (KTmVar 3))))
        (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                         (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 3)))
          (let p_tc := k_norm_mono (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KP_Lemma id_w_sub_cons [KTmVar 0; KTmVar 1]) in
           let p_b1 := KP_AndE1 (KP_Hyp 0) in
           let p_b2 := KP_AndE2 (KP_Hyp 0) in
           let p_t1 := k_sub_trans (KTmNorm (KTmVar 1)) (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2) p_tc p_b1 in
           let p_t2 := k_sub_trans (KTmNorm (KTmVar 1)) (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 3) p_tc p_b2 in
           let p_ih := KP_ImpE (KP_Hyp 1) (KP_AndI p_t1 p_t2) in
           let p_rec1 := KP_ImpE (KP_Lemma id_neg_bnd [KTmVar 1; KTmVar 2]) p_t1 in
           let p_rec2 := KP_ImpE (KP_Lemma id_neg_bnd [KTmVar 1; KTmVar 3]) p_t2 in
           let p_u1 := KP_ImpE (KP_Lemma id_neg_uc [KTmVar 0; KTmVar 1; KTmVar 2]) (KP_AndI p_b1 p_rec1) in
           let p_u2 := KP_ImpE (KP_Lemma id_neg_uc [KTmVar 0; KTmVar 1; KTmVar 3]) (KP_AndI p_b2 p_rec2) in
           let p_mid := k_cong TyW2 (k_neg_iter (KTmVar 1) (KTmVar 2))
                               (KTmCons TyTwo (KTmCase (KTmVar 1) KTmTT KTmFF) (KTmVar 0)) p_ih in
           k_trans TyW2 (k_neg_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)) p_u1
             (k_trans TyW2 (KTmCons TyTwo (KTmCase (KTmVar 0) KTmTT KTmFF) (k_neg_iter (KTmVar 1) (KTmVar 2)))
               p_mid (k_sym TyW2 (k_neg_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 3)) p_u2)))))
  ; (* 42: neg_irr : [w:TyW2; b1:TyN1; b2:TyN1] *)
    k_mk_entry [TyW2; TyN1; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 1))
                      (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 2)))
              (KFmEq TyW2 (k_neg_iter (KTmVar 0) (KTmVar 1)) (k_neg_iter (KTmVar 0) (KTmVar 2))))
      (k_w2_ind 2 (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 1))
                                  (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 2)))
                          (KFmEq TyW2 (k_neg_iter (KTmVar 0) (KTmVar 1)) (k_neg_iter (KTmVar 0) (KTmVar 2))))
                id_neg_irr_0 id_neg_irr_S)
  ; (* 43: neg_bits_nil *)
    k_mk_entry [] (KFmEq TyW2 (k_neg_bits (KTmNil TyTwo)) (KTmNil TyTwo))
      (KP_ImpE (KP_Lemma id_neg_u0 [KTmNorm (KTmNil TyTwo)]) (KP_Lemma id_sub_refl_n1 [KTmNorm (KTmNil TyTwo)]))
  ; (* 44: neg_bits_cons *)
    k_mk_entry [TyTwo; TyW2]
      (KFmEq TyW2 (k_neg_bits (KTmCons TyTwo (KTmVar 0) (KTmVar 1)))
                  (KTmCons TyTwo (KTmCase (KTmVar 0) KTmTT KTmFF) (k_neg_bits (KTmVar 1))))
      (let b_c := KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) in
       let b_t := KTmNorm (KTmVar 1) in
       let p_tc := k_norm_mono (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KP_Lemma id_w_sub_cons [KTmVar 0; KTmVar 1]) in
       let p_rec := KP_ImpE (KP_Lemma id_neg_bnd [KTmVar 1; b_c]) p_tc in
       let p_u := KP_ImpE (KP_Lemma id_neg_uc [KTmVar 0; KTmVar 1; b_c])
                          (KP_AndI (KP_Lemma id_sub_refl_n1 [b_c]) p_rec) in
       let p_ir := KP_ImpE (KP_Lemma id_neg_irr [KTmVar 1; b_c; b_t])
                           (KP_AndI p_tc (KP_Lemma id_sub_refl_n1 [b_t])) in
       let p_c := k_cong TyW2 (k_neg_iter (KTmVar 1) b_c)
                         (KTmCons TyTwo (KTmCase (KTmVar 1) KTmTT KTmFF) (KTmVar 0)) p_ir in
       k_trans TyW2 (k_neg_bits (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p_u p_c)
  ].

Lemma __chk_s1 : check_module (entries_infra ++ entries_s1) = true.
Proof. vm_compute. reflexivity. Qed.

(* Stage 2: dup_bits (entries 45..54) *)
Definition id_dup_u0     := 45.
Definition id_dup_uc     := 46.
Definition id_dup_bnd_0  := 47.
Definition id_dup_bnd_S  := 48.
Definition id_dup_bnd    := 49.
Definition id_dup_irr_0  := 50.
Definition id_dup_irr_S  := 51.
Definition id_dup_irr    := 52.
Definition id_dup_nil    := 53.
Definition id_dup_cons   := 54.

Definition dup_bnd_term (w : ktm) : ktm := KTmAdd (KTmNorm w) (KTmNorm w).

Definition entries_s2 : list kthm_entry :=
  let F := FList TyTwo in
  let v_nil := KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit in
  let p_nil_cand (b : ktm) :=
    let p_map := k_map_list_nil TyW2 k_dup_step b in
    let p_c1 := k_cand_from_map F TyW2 v_nil k_dup_step b v_nil p_map in
    let p_c2 := KP_Ax (KAx_D3_BetaL (TyProd TyTwo TyW2) KTmUnit (KTmNil TyTwo)
                       (KTmCons TyTwo (KTmFst (KTmVar 0)) (KTmCons TyTwo (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0))))) in
    k_sym TyW2 (k_iter_step_cand F TyW2 v_nil k_dup_step b)
      (k_trans TyW2 (k_iter_step_cand F TyW2 v_nil k_dup_step b) p_c1 p_c2) in
  let v_cons := KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) (KTmVar 1)) in
  let rec := k_dup_iter (KTmVar 1) (KTmVar 2) in
  let v_cons_m := KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) rec) in
  let rhs_cons := KTmCons TyTwo (KTmVar 0) (KTmCons TyTwo (KTmVar 0) rec) in
  let p_cons_cand :=
    let p_map := k_map_list_cons TyW2 k_dup_step (KTmVar 2) (KTmVar 0) (KTmVar 1) in
    let p_c1 := k_cand_from_map F TyW2 v_cons k_dup_step (KTmVar 2) v_cons_m p_map in
    let p_c2 := KP_Ax (KAx_D3_BetaR TyOne (KTmPair (KTmVar 0) rec)
                       (KTmNil TyTwo)
                       (KTmCons TyTwo (KTmFst (KTmVar 0)) (KTmCons TyTwo (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 0))))) in
    let pair_tm := KTmPair (KTmVar 0) rec in
    let p_fst := KP_Ax (KAx_D2_Fst (KTmVar 0) rec) in
    let p_snd := KP_Ax (KAx_D2_Snd (KTmVar 0) rec) in
    let p_c3 := k_cong TyW2 (KTmFst pair_tm)
                       (KTmCons TyTwo (KTmVar 0) (KTmCons TyTwo (KTmVar 0) (KTmSnd (ktm_shift pair_tm)))) p_fst in
    let p_c4 := k_cong TyW2 (KTmSnd pair_tm)
                       (KTmCons TyTwo (KTmVar 1) (KTmCons TyTwo (KTmVar 1) (KTmVar 0))) p_snd in
    let t_cand := k_iter_step_cand F TyW2 v_cons k_dup_step (KTmVar 2) in
    let t_b2 := ktm_subst0 v_cons_m k_dup_step in
    let t_b3 := KTmCons TyTwo (KTmFst pair_tm) (KTmCons TyTwo (KTmFst pair_tm) (KTmSnd pair_tm)) in
    k_sym TyW2 t_cand
      (k_trans TyW2 t_cand p_c1 (k_trans TyW2 t_b2 p_c2 (k_trans TyW2 t_b3 p_c3 p_c4))) in
  let p_dup_norm_cons :=
    let p_n1 := KP_Lemma id_norm_cons [KTmVar 0; KTmCons TyTwo (KTmVar 0) rec] in
    let p_n2 := k_cong TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) rec)) (k_succ_n 5 (KTmVar 0))
                       (KP_Lemma id_norm_cons [KTmVar 0; rec]) in
    k_trans TyN1 (KTmNorm rhs_cons) p_n1 p_n2 in
  let p_dup_bnd_cons :=
    let nt := KTmNorm (KTmVar 1) in
    let nc := KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) in
    let p_nc := KP_Lemma id_norm_cons [KTmVar 0; KTmVar 1] in
    let p1 := k_cong TyN1 nc (KTmAdd (KTmVar 0) (ktm_shift nc)) p_nc in
    let p2 := k_cong TyN1 nc (KTmAdd (k_succ_n 5 (ktm_shift nt)) (KTmVar 0)) p_nc in
    let p3 := k_add_succ_l_n 5 nt (k_succ_n 5 nt) in
    let p4 := k_cong TyN1 (KTmAdd nt (k_succ_n 5 nt)) (k_succ_n 5 (KTmVar 0)) (k_add_succ_r_n 5 nt nt) in
    k_trans TyN1 (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p1
      (k_trans TyN1 (KTmAdd (k_succ_n 5 nt) nc) p2
        (k_trans TyN1 (KTmAdd (k_succ_n 5 nt) (k_succ_n 5 nt)) p3 p4)) in
  let p_dup_bnd_mono (x y : ktm) (pxy : kproof) :=
    let p_nx := k_norm_mono x y pxy in
    k_sub_trans (KTmAdd (KTmNorm x) (KTmNorm x)) (KTmAdd (KTmNorm x) (KTmNorm y)) (KTmAdd (KTmNorm y) (KTmNorm y))
      (KP_ImpE (KP_Lemma id_add_mono_l [KTmNorm x; KTmNorm x; KTmNorm y]) p_nx)
      (KP_ImpE (KP_Lemma id_add_mono_r [KTmNorm y; KTmNorm x; KTmNorm y]) p_nx) in
  [ (* 45: dup_u0 : [b:TyN1] *)
    k_mk_entry [TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (dup_bnd_term (KTmNil TyTwo)) (KTmVar 0))
              (KFmEq TyW2 (k_dup_iter (KTmNil TyTwo) (KTmVar 0)) (KTmNil TyTwo)))
      (KP_ImpI (KFmSub TyN1 TyN1 (dup_bnd_term (KTmNil TyTwo)) (KTmVar 0))
        (let p_le := k_sub_trans (KTmNorm (KTmNil TyTwo)) (dup_bnd_term (KTmNil TyTwo)) (KTmNorm (KTmVar 0))
                       (KP_Lemma id_le_add_r [KTmNorm (KTmNil TyTwo); KTmNorm (KTmNil TyTwo)])
                       (k_sub_trans (dup_bnd_term (KTmNil TyTwo)) (KTmVar 0) (KTmNorm (KTmVar 0))
                         (KP_Hyp 0) (KP_Lemma id_n_le_norm [KTmVar 0])) in
         k_fire_i1 F TyW2 v_nil k_dup_step (KTmVar 0) (KTmNil TyTwo) (p_nil_cand (KTmVar 0)) p_le))
  ; (* 46: dup_uc : [h:TyTwo; t:TyW2; b:TyN1] *)
    k_mk_entry [TyTwo; TyW2; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmNorm rec) (dup_bnd_term (KTmVar 1))))
              (KFmEq TyW2 (k_dup_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)) rhs_cons))
      (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                       (KFmSub TyN1 TyN1 (KTmNorm rec) (dup_bnd_term (KTmVar 1))))
        (let p_le_rec := KP_AndE2 (KP_Hyp 0) in
         let p_le_b := KP_AndE1 (KP_Hyp 0) in
         let p_s10 := k_succ_le_n 10 (KTmNorm rec) (dup_bnd_term (KTmVar 1)) p_le_rec in
         let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (k_succ_n 10 (dup_bnd_term (KTmVar 2))))
                          (k_sym TyN1 (KTmNorm rhs_cons) p_dup_norm_cons) p_s10 in
         let p2 := KP_EqE (KFmSub TyN1 TyN1 (ktm_shift (KTmNorm rhs_cons)) (KTmVar 0))
                          (k_sym TyN1 (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p_dup_bnd_cons) p1 in
         let p_bound := k_sub_trans (KTmNorm rhs_cons) (KTmVar 2) (KTmNorm (KTmVar 2))
                          (k_sub_trans (KTmNorm rhs_cons) (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2) p2 p_le_b)
                          (KP_Lemma id_n_le_norm [KTmVar 2]) in
         k_fire_i1 F TyW2 v_cons k_dup_step (KTmVar 2) rhs_cons p_cons_cand p_bound))
  ; (* 47: dup_bnd_0 : [b:TyN1] *)
    k_mk_entry [TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (dup_bnd_term (KTmNil TyTwo)) (KTmVar 0))
              (KFmSub TyN1 TyN1 (KTmNorm (k_dup_iter (KTmNil TyTwo) (KTmVar 0))) (dup_bnd_term (KTmNil TyTwo))))
      (KP_ImpI (KFmSub TyN1 TyN1 (dup_bnd_term (KTmNil TyTwo)) (KTmVar 0))
        (let p_eq := KP_ImpE (KP_Lemma id_dup_u0 [KTmVar 0]) (KP_Hyp 0) in
         KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (dup_bnd_term (KTmNil TyTwo)))
                (k_sym TyW2 (k_dup_iter (KTmNil TyTwo) (KTmVar 0)) p_eq)
                (KP_Lemma id_le_add_r [KTmNorm (KTmNil TyTwo); KTmNorm (KTmNil TyTwo)])))
  ; (* 48: dup_bnd_S : [h:TyTwo; t:TyW2; b:TyN1] *)
    k_mk_entry [TyTwo; TyW2; TyN1]
      (KFmImp (KFmImp (KFmSub TyN1 TyN1 (dup_bnd_term (KTmVar 1)) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmNorm rec) (dup_bnd_term (KTmVar 1))))
              (KFmImp (KFmSub TyN1 TyN1 (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmNorm (k_dup_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)))
                                       (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))))))
      (KP_ImpI (KFmImp (KFmSub TyN1 TyN1 (dup_bnd_term (KTmVar 1)) (KTmVar 2))
                       (KFmSub TyN1 TyN1 (KTmNorm rec) (dup_bnd_term (KTmVar 1))))
        (KP_ImpI (KFmSub TyN1 TyN1 (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
          (let p_tb := k_sub_trans (dup_bnd_term (KTmVar 1)) (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2)
                                   (p_dup_bnd_mono (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1))
                                                   (KP_Lemma id_w_sub_cons [KTmVar 0; KTmVar 1]))
                                   (KP_Hyp 0) in
           let p_rec := KP_ImpE (KP_Hyp 1) p_tb in
           let p_eq := KP_ImpE (KP_Lemma id_dup_uc [KTmVar 0; KTmVar 1; KTmVar 2]) (KP_AndI (KP_Hyp 0) p_rec) in
           let p_s10 := k_succ_le_n 10 (KTmNorm rec) (dup_bnd_term (KTmVar 1)) p_rec in
           let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (k_succ_n 10 (dup_bnd_term (KTmVar 2))))
                            (k_sym TyN1 (KTmNorm rhs_cons) p_dup_norm_cons) p_s10 in
           let p2 := KP_EqE (KFmSub TyN1 TyN1 (ktm_shift (KTmNorm rhs_cons)) (KTmVar 0))
                            (k_sym TyN1 (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p_dup_bnd_cons) p1 in
           KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (ktm_shift (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1)))))
                  (k_sym TyW2 (k_dup_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)) p_eq) p2)))
  ; (* 49: dup_bnd : [w:TyW2; b:TyN1] *)
    k_mk_entry [TyW2; TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (dup_bnd_term (KTmVar 0)) (KTmVar 1))
              (KFmSub TyN1 TyN1 (KTmNorm (k_dup_iter (KTmVar 0) (KTmVar 1))) (dup_bnd_term (KTmVar 0))))
      (k_w2_ind 1 (KFmImp (KFmSub TyN1 TyN1 (dup_bnd_term (KTmVar 0)) (KTmVar 1))
                          (KFmSub TyN1 TyN1 (KTmNorm (k_dup_iter (KTmVar 0) (KTmVar 1))) (dup_bnd_term (KTmVar 0))))
                id_dup_bnd_0 id_dup_bnd_S)
  ; (* 50: dup_irr_0 : [b1:TyN1; b2:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (dup_bnd_term (KTmNil TyTwo)) (KTmVar 0))
                      (KFmSub TyN1 TyN1 (dup_bnd_term (KTmNil TyTwo)) (KTmVar 1)))
              (KFmEq TyW2 (k_dup_iter (KTmNil TyTwo) (KTmVar 0)) (k_dup_iter (KTmNil TyTwo) (KTmVar 1))))
      (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (dup_bnd_term (KTmNil TyTwo)) (KTmVar 0))
                       (KFmSub TyN1 TyN1 (dup_bnd_term (KTmNil TyTwo)) (KTmVar 1)))
        (let p1 := KP_ImpE (KP_Lemma id_dup_u0 [KTmVar 0]) (KP_AndE1 (KP_Hyp 0)) in
         let p2 := KP_ImpE (KP_Lemma id_dup_u0 [KTmVar 1]) (KP_AndE2 (KP_Hyp 0)) in
         k_trans TyW2 (k_dup_iter (KTmNil TyTwo) (KTmVar 0)) p1
                 (k_sym TyW2 (k_dup_iter (KTmNil TyTwo) (KTmVar 1)) p2)))
  ; (* 51: dup_irr_S : [h:TyTwo; t:TyW2; b1:TyN1; b2:TyN1] *)
    k_mk_entry [TyTwo; TyW2; TyN1; TyN1]
      (KFmImp (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (dup_bnd_term (KTmVar 1)) (KTmVar 2))
                              (KFmSub TyN1 TyN1 (dup_bnd_term (KTmVar 1)) (KTmVar 3)))
                      (KFmEq TyW2 (k_dup_iter (KTmVar 1) (KTmVar 2)) (k_dup_iter (KTmVar 1) (KTmVar 3))))
              (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                              (KFmSub TyN1 TyN1 (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 3)))
                      (KFmEq TyW2 (k_dup_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2))
                                  (k_dup_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 3)))))
      (KP_ImpI (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (dup_bnd_term (KTmVar 1)) (KTmVar 2))
                               (KFmSub TyN1 TyN1 (dup_bnd_term (KTmVar 1)) (KTmVar 3)))
                       (KFmEq TyW2 (k_dup_iter (KTmVar 1) (KTmVar 2)) (k_dup_iter (KTmVar 1) (KTmVar 3))))
        (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                         (KFmSub TyN1 TyN1 (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 3)))
          (let p_tc := p_dup_bnd_mono (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1))
                                      (KP_Lemma id_w_sub_cons [KTmVar 0; KTmVar 1]) in
           let p_b1 := KP_AndE1 (KP_Hyp 0) in
           let p_b2 := KP_AndE2 (KP_Hyp 0) in
           let p_t1 := k_sub_trans (dup_bnd_term (KTmVar 1)) (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2) p_tc p_b1 in
           let p_t2 := k_sub_trans (dup_bnd_term (KTmVar 1)) (dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 3) p_tc p_b2 in
           let p_ih := KP_ImpE (KP_Hyp 1) (KP_AndI p_t1 p_t2) in
           let p_rec1 := KP_ImpE (KP_Lemma id_dup_bnd [KTmVar 1; KTmVar 2]) p_t1 in
           let p_rec2 := KP_ImpE (KP_Lemma id_dup_bnd [KTmVar 1; KTmVar 3]) p_t2 in
           let p_u1 := KP_ImpE (KP_Lemma id_dup_uc [KTmVar 0; KTmVar 1; KTmVar 2]) (KP_AndI p_b1 p_rec1) in
           let p_u2 := KP_ImpE (KP_Lemma id_dup_uc [KTmVar 0; KTmVar 1; KTmVar 3]) (KP_AndI p_b2 p_rec2) in
           let p_mid := k_cong TyW2 (k_dup_iter (KTmVar 1) (KTmVar 2))
                               (KTmCons TyTwo (KTmVar 1) (KTmCons TyTwo (KTmVar 1) (KTmVar 0))) p_ih in
           k_trans TyW2 (k_dup_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)) p_u1
             (k_trans TyW2 (KTmCons TyTwo (KTmVar 0) (KTmCons TyTwo (KTmVar 0) (k_dup_iter (KTmVar 1) (KTmVar 2))))
               p_mid (k_sym TyW2 (k_dup_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 3)) p_u2)))))
  ; (* 52: dup_irr : [w:TyW2; b1:TyN1; b2:TyN1] *)
    k_mk_entry [TyW2; TyN1; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (dup_bnd_term (KTmVar 0)) (KTmVar 1))
                      (KFmSub TyN1 TyN1 (dup_bnd_term (KTmVar 0)) (KTmVar 2)))
              (KFmEq TyW2 (k_dup_iter (KTmVar 0) (KTmVar 1)) (k_dup_iter (KTmVar 0) (KTmVar 2))))
      (k_w2_ind 2 (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (dup_bnd_term (KTmVar 0)) (KTmVar 1))
                                  (KFmSub TyN1 TyN1 (dup_bnd_term (KTmVar 0)) (KTmVar 2)))
                          (KFmEq TyW2 (k_dup_iter (KTmVar 0) (KTmVar 1)) (k_dup_iter (KTmVar 0) (KTmVar 2))))
                id_dup_irr_0 id_dup_irr_S)
  ; (* 53: dup_bits_nil *)
    k_mk_entry [] (KFmEq TyW2 (k_dup_bits (KTmNil TyTwo)) (KTmNil TyTwo))
      (KP_ImpE (KP_Lemma id_dup_u0 [dup_bnd_term (KTmNil TyTwo)])
               (KP_Lemma id_sub_refl_n1 [dup_bnd_term (KTmNil TyTwo)]))
  ; (* 54: dup_bits_cons *)
    k_mk_entry [TyTwo; TyW2]
      (KFmEq TyW2 (k_dup_bits (KTmCons TyTwo (KTmVar 0) (KTmVar 1)))
                  (KTmCons TyTwo (KTmVar 0) (KTmCons TyTwo (KTmVar 0) (k_dup_bits (KTmVar 1)))))
      (let b_c := dup_bnd_term (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) in
       let b_t := dup_bnd_term (KTmVar 1) in
       let p_tc := p_dup_bnd_mono (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1))
                                   (KP_Lemma id_w_sub_cons [KTmVar 0; KTmVar 1]) in
       let p_rec := KP_ImpE (KP_Lemma id_dup_bnd [KTmVar 1; b_c]) p_tc in
       let p_u := KP_ImpE (KP_Lemma id_dup_uc [KTmVar 0; KTmVar 1; b_c])
                          (KP_AndI (KP_Lemma id_sub_refl_n1 [b_c]) p_rec) in
       let p_ir := KP_ImpE (KP_Lemma id_dup_irr [KTmVar 1; b_c; b_t])
                           (KP_AndI p_tc (KP_Lemma id_sub_refl_n1 [b_t])) in
       let p_c := k_cong TyW2 (k_dup_iter (KTmVar 1) b_c)
                         (KTmCons TyTwo (KTmVar 1) (KTmCons TyTwo (KTmVar 1) (KTmVar 0))) p_ir in
       k_trans TyW2 (k_dup_bits (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p_u p_c)
  ].

Lemma __chk_s2 : check_module (entries_infra ++ entries_s1 ++ entries_s2) = true.
Proof. vm_compute. reflexivity. Qed.

(* Stage 3: false_run (entries 55..64) *)
Definition id_false_u0    := 55.
Definition id_false_us    := 56.
Definition id_false_bnd_0 := 57.
Definition id_false_bnd_S := 58.
Definition id_false_bnd   := 59.
Definition id_false_irr_0 := 60.
Definition id_false_irr_S := 61.
Definition id_false_irr   := 62.
Definition id_false_zero  := 63.
Definition id_false_succ  := 64.

Definition false_bnd_term (n : ktm) : ktm :=
  KTmAdd (KTmNorm n) (KTmAdd (KTmNorm n) (KTmNorm n)).

Definition k_map_n1_zero (b : ktm) : kproof :=
  let ib := KTmIter FN1 TyW2 (KTmVar 0) (ktm_ren (k_up_ren S) k_false_step) (ktm_shift b) in
  let p1 := KP_Ax (KAx_D5_SumL TyOne (TyVar 0) [TyN1] [ib] KTmUnit) in
  let p2 := KP_Ax (KAx_D5_One [TyN1] [ib]) in
  KP_EqE (KFmEq (TySum TyOne TyW2) (ktm_shift (KTmMap FN1 [TyN1] (KTmInl TyOne TyN1 KTmUnit) [ib]))
                (KTmInl TyOne TyW2 (KTmVar 0))) p2 p1.

Definition k_map_n1_succ (b m : ktm) : kproof :=
  let ib := KTmIter FN1 TyW2 (KTmVar 0) (ktm_ren (k_up_ren S) k_false_step) (ktm_shift b) in
  let p1 := KP_Ax (KAx_D5_SumR TyOne (TyVar 0) [TyN1] [ib] m) in
  let p2 := KP_Ax (KAx_D5_Var [TyN1] [ib] 0 m) in
  KP_EqE (KFmEq (TySum TyOne TyW2) (ktm_shift (KTmMap FN1 [TyN1] (KTmInr TyOne TyN1 m) [ib]))
                (KTmInr TyOne TyW2 (KTmVar 0))) p2 p1.

Definition entries_s3 : list kthm_entry :=
  let v_zero := KTmInl TyOne TyN1 KTmUnit in
  let v_zero_m := KTmInl TyOne TyW2 KTmUnit in
  let p_zero_cand (b : ktm) :=
    let p_map := k_map_n1_zero b in
    let p_c1 := k_cand_from_map FN1 TyW2 v_zero k_false_step b v_zero_m p_map in
    let p_c2 := KP_Ax (KAx_D3_BetaL TyW2 KTmUnit (KTmNil TyTwo) (KTmCons TyTwo KTmFF (KTmVar 0))) in
    k_sym TyW2 (k_iter_step_cand FN1 TyW2 v_zero k_false_step b)
      (k_trans TyW2 (k_iter_step_cand FN1 TyW2 v_zero k_false_step b) p_c1 p_c2) in
  let v_succ := KTmInr TyOne TyN1 (KTmVar 0) in
  let rec := k_false_iter (KTmVar 0) (KTmVar 1) in
  let v_succ_m := KTmInr TyOne TyW2 rec in
  let rhs_succ := KTmCons TyTwo KTmFF rec in
  let p_succ_cand :=
    let p_map := k_map_n1_succ (KTmVar 1) (KTmVar 0) in
    let p_c1 := k_cand_from_map FN1 TyW2 v_succ k_false_step (KTmVar 1) v_succ_m p_map in
    let p_c2 := KP_Ax (KAx_D3_BetaR TyOne rec (KTmNil TyTwo) (KTmCons TyTwo KTmFF (KTmVar 0))) in
    k_sym TyW2 (k_iter_step_cand FN1 TyW2 v_succ k_false_step (KTmVar 1))
      (k_trans TyW2 (k_iter_step_cand FN1 TyW2 v_succ k_false_step (KTmVar 1)) p_c1 p_c2) in
  let p_nil_eq_zero :=
    k_trans TyN1 (KTmNorm (KTmNil TyTwo))
      (KP_Lemma id_norm_nil []) (k_sym TyN1 (KTmNorm KTmZeroN1) (KP_Lemma id_norm_zero [])) in
  let p_nil_le_bnd0 :=
    KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (false_bnd_term KTmZeroN1))
           (k_sym TyN1 (KTmNorm (KTmNil TyTwo)) p_nil_eq_zero)
           (KP_Lemma id_le_add_r [KTmAdd (KTmNorm KTmZeroN1) (KTmNorm KTmZeroN1); KTmNorm KTmZeroN1]) in
  let p_false_bnd_succ :=
    let nm := KTmNorm (KTmVar 0) in
    let ns := KTmNorm (KTmSucc (KTmVar 0)) in
    let p_ns := KP_Lemma id_norm_succ [KTmVar 0] in
    let p1 := k_cong TyN1 ns (KTmAdd (KTmVar 0) (KTmAdd (ktm_shift ns) (ktm_shift ns))) p_ns in
    let p2 := k_cong TyN1 ns (KTmAdd (k_succ_n 2 (ktm_shift nm)) (KTmAdd (KTmVar 0) (ktm_shift ns))) p_ns in
    let p3 := k_cong TyN1 ns (KTmAdd (k_succ_n 2 (ktm_shift nm)) (KTmAdd (k_succ_n 2 (ktm_shift nm)) (KTmVar 0))) p_ns in
    let p4 := k_cong TyN1 (KTmAdd (k_succ_n 2 nm) (k_succ_n 2 nm)) (KTmAdd (k_succ_n 2 (ktm_shift nm)) (KTmVar 0))
                     (k_trans TyN1 (KTmAdd (k_succ_n 2 nm) (k_succ_n 2 nm)) (k_add_succ_l_n 2 nm (k_succ_n 2 nm))
                       (k_cong TyN1 (KTmAdd nm (k_succ_n 2 nm)) (k_succ_n 2 (KTmVar 0)) (k_add_succ_r_n 2 nm nm))) in
    let p5 := k_add_succ_l_n 2 nm (k_succ_n 4 (KTmAdd nm nm)) in
    let p6 := k_cong TyN1 (KTmAdd nm (k_succ_n 4 (KTmAdd nm nm))) (k_succ_n 2 (KTmVar 0))
                     (k_add_succ_r_n 4 nm (KTmAdd nm nm)) in
    k_trans TyN1 (false_bnd_term (KTmSucc (KTmVar 0))) p1
      (k_trans TyN1 (KTmAdd (k_succ_n 2 nm) (KTmAdd ns ns)) p2
        (k_trans TyN1 (KTmAdd (k_succ_n 2 nm) (KTmAdd (k_succ_n 2 nm) ns)) p3
          (k_trans TyN1 (KTmAdd (k_succ_n 2 nm) (KTmAdd (k_succ_n 2 nm) (k_succ_n 2 nm))) p4
            (k_trans TyN1 (KTmAdd (k_succ_n 2 nm) (k_succ_n 4 (KTmAdd nm nm))) p5 p6)))) in
  let p_false_bnd_mono (x y : ktm) (pxy : kproof) :=
    let p_nx := k_norm_mono x y pxy in
    let p_2 := k_sub_trans (KTmAdd (KTmNorm x) (KTmNorm x)) (KTmAdd (KTmNorm x) (KTmNorm y)) (KTmAdd (KTmNorm y) (KTmNorm y))
                 (KP_ImpE (KP_Lemma id_add_mono_l [KTmNorm x; KTmNorm x; KTmNorm y]) p_nx)
                 (KP_ImpE (KP_Lemma id_add_mono_r [KTmNorm y; KTmNorm x; KTmNorm y]) p_nx) in
    k_sub_trans (false_bnd_term x) (KTmAdd (KTmNorm x) (KTmAdd (KTmNorm y) (KTmNorm y))) (false_bnd_term y)
      (KP_ImpE (KP_Lemma id_add_mono_l [KTmNorm x; KTmAdd (KTmNorm x) (KTmNorm x); KTmAdd (KTmNorm y) (KTmNorm y)]) p_2)
      (KP_ImpE (KP_Lemma id_add_mono_r [KTmAdd (KTmNorm y) (KTmNorm y); KTmNorm x; KTmNorm y]) p_nx) in
  [ (* 55: false_u0 : [b:TyN1] *)
    k_mk_entry [TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (false_bnd_term KTmZeroN1) (KTmVar 0))
              (KFmEq TyW2 (k_false_iter KTmZeroN1 (KTmVar 0)) (KTmNil TyTwo)))
      (KP_ImpI (KFmSub TyN1 TyN1 (false_bnd_term KTmZeroN1) (KTmVar 0))
        (let p_le := k_sub_trans (KTmNorm (KTmNil TyTwo)) (false_bnd_term KTmZeroN1) (KTmNorm (KTmVar 0))
                       p_nil_le_bnd0
                       (k_sub_trans (false_bnd_term KTmZeroN1) (KTmVar 0) (KTmNorm (KTmVar 0))
                         (KP_Hyp 0) (KP_Lemma id_n_le_norm [KTmVar 0])) in
         k_fire_i1 FN1 TyW2 v_zero k_false_step (KTmVar 0) (KTmNil TyTwo) (p_zero_cand (KTmVar 0)) p_le))
  ; (* 56: false_us : [m:TyN1; b:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (false_bnd_term (KTmSucc (KTmVar 0))) (KTmVar 1))
                      (KFmSub TyN1 TyN1 (KTmNorm rec) (false_bnd_term (KTmVar 0))))
              (KFmEq TyW2 (k_false_iter (KTmSucc (KTmVar 0)) (KTmVar 1)) rhs_succ))
      (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (false_bnd_term (KTmSucc (KTmVar 0))) (KTmVar 1))
                       (KFmSub TyN1 TyN1 (KTmNorm rec) (false_bnd_term (KTmVar 0))))
        (let p_le_rec := KP_AndE2 (KP_Hyp 0) in
         let p_le_b := KP_AndE1 (KP_Hyp 0) in
         let p_s5 := k_succ_le_n 5 (KTmNorm rec) (false_bnd_term (KTmVar 0)) p_le_rec in
         let p_s6 := k_sub_trans (k_succ_n 5 (KTmNorm rec)) (k_succ_n 5 (false_bnd_term (KTmVar 0)))
                                 (k_succ_n 6 (false_bnd_term (KTmVar 0)))
                                 p_s5 (KP_Lemma id_n_sub_succ [k_succ_n 5 (false_bnd_term (KTmVar 0))]) in
         let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (k_succ_n 6 (false_bnd_term (KTmVar 1))))
                          (k_sym TyN1 (KTmNorm rhs_succ) (KP_Lemma id_norm_cons [KTmFF; rec])) p_s6 in
         let p2 := KP_EqE (KFmSub TyN1 TyN1 (ktm_shift (KTmNorm rhs_succ)) (KTmVar 0))
                          (k_sym TyN1 (false_bnd_term (KTmSucc (KTmVar 0))) p_false_bnd_succ) p1 in
         let p_bound := k_sub_trans (KTmNorm rhs_succ) (KTmVar 1) (KTmNorm (KTmVar 1))
                          (k_sub_trans (KTmNorm rhs_succ) (false_bnd_term (KTmSucc (KTmVar 0))) (KTmVar 1) p2 p_le_b)
                          (KP_Lemma id_n_le_norm [KTmVar 1]) in
         k_fire_i1 FN1 TyW2 v_succ k_false_step (KTmVar 1) rhs_succ p_succ_cand p_bound))
  ; (* 57: false_bnd_0 : [b:TyN1] *)
    k_mk_entry [TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (false_bnd_term KTmZeroN1) (KTmVar 0))
              (KFmSub TyN1 TyN1 (KTmNorm (k_false_iter KTmZeroN1 (KTmVar 0))) (false_bnd_term KTmZeroN1)))
      (KP_ImpI (KFmSub TyN1 TyN1 (false_bnd_term KTmZeroN1) (KTmVar 0))
        (let p_eq := KP_ImpE (KP_Lemma id_false_u0 [KTmVar 0]) (KP_Hyp 0) in
         KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (false_bnd_term KTmZeroN1))
                (k_sym TyW2 (k_false_iter KTmZeroN1 (KTmVar 0)) p_eq) p_nil_le_bnd0))
  ; (* 58: false_bnd_S : [m:TyN1; b:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmImp (KFmSub TyN1 TyN1 (false_bnd_term (KTmVar 0)) (KTmVar 1))
                      (KFmSub TyN1 TyN1 (KTmNorm rec) (false_bnd_term (KTmVar 0))))
              (KFmImp (KFmSub TyN1 TyN1 (false_bnd_term (KTmSucc (KTmVar 0))) (KTmVar 1))
                      (KFmSub TyN1 TyN1 (KTmNorm (k_false_iter (KTmSucc (KTmVar 0)) (KTmVar 1)))
                                       (false_bnd_term (KTmSucc (KTmVar 0))))))
      (KP_ImpI (KFmImp (KFmSub TyN1 TyN1 (false_bnd_term (KTmVar 0)) (KTmVar 1))
                       (KFmSub TyN1 TyN1 (KTmNorm rec) (false_bnd_term (KTmVar 0))))
        (KP_ImpI (KFmSub TyN1 TyN1 (false_bnd_term (KTmSucc (KTmVar 0))) (KTmVar 1))
          (let p_mb := k_sub_trans (false_bnd_term (KTmVar 0)) (false_bnd_term (KTmSucc (KTmVar 0))) (KTmVar 1)
                                   (p_false_bnd_mono (KTmVar 0) (KTmSucc (KTmVar 0))
                                                     (KP_Lemma id_n_sub_succ [KTmVar 0]))
                                   (KP_Hyp 0) in
           let p_rec := KP_ImpE (KP_Hyp 1) p_mb in
           let p_eq := KP_ImpE (KP_Lemma id_false_us [KTmVar 0; KTmVar 1]) (KP_AndI (KP_Hyp 0) p_rec) in
           let p_s5 := k_succ_le_n 5 (KTmNorm rec) (false_bnd_term (KTmVar 0)) p_rec in
           let p_s6 := k_sub_trans (k_succ_n 5 (KTmNorm rec)) (k_succ_n 5 (false_bnd_term (KTmVar 0)))
                                   (k_succ_n 6 (false_bnd_term (KTmVar 0)))
                                   p_s5 (KP_Lemma id_n_sub_succ [k_succ_n 5 (false_bnd_term (KTmVar 0))]) in
           let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (k_succ_n 6 (false_bnd_term (KTmVar 1))))
                            (k_sym TyN1 (KTmNorm rhs_succ) (KP_Lemma id_norm_cons [KTmFF; rec])) p_s6 in
           let p2 := KP_EqE (KFmSub TyN1 TyN1 (ktm_shift (KTmNorm rhs_succ)) (KTmVar 0))
                            (k_sym TyN1 (false_bnd_term (KTmSucc (KTmVar 0))) p_false_bnd_succ) p1 in
           KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (ktm_shift (false_bnd_term (KTmSucc (KTmVar 0)))))
                  (k_sym TyW2 (k_false_iter (KTmSucc (KTmVar 0)) (KTmVar 1)) p_eq) p2)))
  ; (* 59: false_bnd : [n:TyN1; b:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (false_bnd_term (KTmVar 0)) (KTmVar 1))
              (KFmSub TyN1 TyN1 (KTmNorm (k_false_iter (KTmVar 0) (KTmVar 1))) (false_bnd_term (KTmVar 0))))
      (k_n1_ind 1 (KFmImp (KFmSub TyN1 TyN1 (false_bnd_term (KTmVar 0)) (KTmVar 1))
                          (KFmSub TyN1 TyN1 (KTmNorm (k_false_iter (KTmVar 0) (KTmVar 1))) (false_bnd_term (KTmVar 0))))
                id_false_bnd_0 id_false_bnd_S)
  ; (* 60: false_irr_0 : [b1:TyN1; b2:TyN1] *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (false_bnd_term KTmZeroN1) (KTmVar 0))
                      (KFmSub TyN1 TyN1 (false_bnd_term KTmZeroN1) (KTmVar 1)))
              (KFmEq TyW2 (k_false_iter KTmZeroN1 (KTmVar 0)) (k_false_iter KTmZeroN1 (KTmVar 1))))
      (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (false_bnd_term KTmZeroN1) (KTmVar 0))
                       (KFmSub TyN1 TyN1 (false_bnd_term KTmZeroN1) (KTmVar 1)))
        (let p1 := KP_ImpE (KP_Lemma id_false_u0 [KTmVar 0]) (KP_AndE1 (KP_Hyp 0)) in
         let p2 := KP_ImpE (KP_Lemma id_false_u0 [KTmVar 1]) (KP_AndE2 (KP_Hyp 0)) in
         k_trans TyW2 (k_false_iter KTmZeroN1 (KTmVar 0)) p1
                 (k_sym TyW2 (k_false_iter KTmZeroN1 (KTmVar 1)) p2)))
  ; (* 61: false_irr_S : [m:TyN1; b1:TyN1; b2:TyN1] *)
    k_mk_entry [TyN1; TyN1; TyN1]
      (KFmImp (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (false_bnd_term (KTmVar 0)) (KTmVar 1))
                              (KFmSub TyN1 TyN1 (false_bnd_term (KTmVar 0)) (KTmVar 2)))
                      (KFmEq TyW2 (k_false_iter (KTmVar 0) (KTmVar 1)) (k_false_iter (KTmVar 0) (KTmVar 2))))
              (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (false_bnd_term (KTmSucc (KTmVar 0))) (KTmVar 1))
                              (KFmSub TyN1 TyN1 (false_bnd_term (KTmSucc (KTmVar 0))) (KTmVar 2)))
                      (KFmEq TyW2 (k_false_iter (KTmSucc (KTmVar 0)) (KTmVar 1))
                                  (k_false_iter (KTmSucc (KTmVar 0)) (KTmVar 2)))))
      (KP_ImpI (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (false_bnd_term (KTmVar 0)) (KTmVar 1))
                               (KFmSub TyN1 TyN1 (false_bnd_term (KTmVar 0)) (KTmVar 2)))
                       (KFmEq TyW2 (k_false_iter (KTmVar 0) (KTmVar 1)) (k_false_iter (KTmVar 0) (KTmVar 2))))
        (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (false_bnd_term (KTmSucc (KTmVar 0))) (KTmVar 1))
                         (KFmSub TyN1 TyN1 (false_bnd_term (KTmSucc (KTmVar 0))) (KTmVar 2)))
          (let p_mc := p_false_bnd_mono (KTmVar 0) (KTmSucc (KTmVar 0)) (KP_Lemma id_n_sub_succ [KTmVar 0]) in
           let p_b1 := KP_AndE1 (KP_Hyp 0) in
           let p_b2 := KP_AndE2 (KP_Hyp 0) in
           let p_m1 := k_sub_trans (false_bnd_term (KTmVar 0)) (false_bnd_term (KTmSucc (KTmVar 0))) (KTmVar 1) p_mc p_b1 in
           let p_m2 := k_sub_trans (false_bnd_term (KTmVar 0)) (false_bnd_term (KTmSucc (KTmVar 0))) (KTmVar 2) p_mc p_b2 in
           let p_ih := KP_ImpE (KP_Hyp 1) (KP_AndI p_m1 p_m2) in
           let p_rec1 := KP_ImpE (KP_Lemma id_false_bnd [KTmVar 0; KTmVar 1]) p_m1 in
           let p_rec2 := KP_ImpE (KP_Lemma id_false_bnd [KTmVar 0; KTmVar 2]) p_m2 in
           let p_u1 := KP_ImpE (KP_Lemma id_false_us [KTmVar 0; KTmVar 1]) (KP_AndI p_b1 p_rec1) in
           let p_u2 := KP_ImpE (KP_Lemma id_false_us [KTmVar 0; KTmVar 2]) (KP_AndI p_b2 p_rec2) in
           let p_mid := k_cong TyW2 (k_false_iter (KTmVar 0) (KTmVar 1))
                               (KTmCons TyTwo KTmFF (KTmVar 0)) p_ih in
           k_trans TyW2 (k_false_iter (KTmSucc (KTmVar 0)) (KTmVar 1)) p_u1
             (k_trans TyW2 (KTmCons TyTwo KTmFF (k_false_iter (KTmVar 0) (KTmVar 1)))
               p_mid (k_sym TyW2 (k_false_iter (KTmSucc (KTmVar 0)) (KTmVar 2)) p_u2)))))
  ; (* 62: false_irr : [n:TyN1; b1:TyN1; b2:TyN1] *)
    k_mk_entry [TyN1; TyN1; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (false_bnd_term (KTmVar 0)) (KTmVar 1))
                      (KFmSub TyN1 TyN1 (false_bnd_term (KTmVar 0)) (KTmVar 2)))
              (KFmEq TyW2 (k_false_iter (KTmVar 0) (KTmVar 1)) (k_false_iter (KTmVar 0) (KTmVar 2))))
      (k_n1_ind 2 (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (false_bnd_term (KTmVar 0)) (KTmVar 1))
                                  (KFmSub TyN1 TyN1 (false_bnd_term (KTmVar 0)) (KTmVar 2)))
                          (KFmEq TyW2 (k_false_iter (KTmVar 0) (KTmVar 1)) (k_false_iter (KTmVar 0) (KTmVar 2))))
                id_false_irr_0 id_false_irr_S)
  ; (* 63: false_run_zero *)
    k_mk_entry [] (KFmEq TyW2 (k_false_run KTmZeroN1) (KTmNil TyTwo))
      (KP_ImpE (KP_Lemma id_false_u0 [false_bnd_term KTmZeroN1])
               (KP_Lemma id_sub_refl_n1 [false_bnd_term KTmZeroN1]))
  ; (* 64: false_run_succ *)
    k_mk_entry [TyN1]
      (KFmEq TyW2 (k_false_run (KTmSucc (KTmVar 0))) (KTmCons TyTwo KTmFF (k_false_run (KTmVar 0))))
      (let b_s := false_bnd_term (KTmSucc (KTmVar 0)) in
       let b_m := false_bnd_term (KTmVar 0) in
       let p_ms := p_false_bnd_mono (KTmVar 0) (KTmSucc (KTmVar 0)) (KP_Lemma id_n_sub_succ [KTmVar 0]) in
       let p_rec := KP_ImpE (KP_Lemma id_false_bnd [KTmVar 0; b_s]) p_ms in
       let p_u := KP_ImpE (KP_Lemma id_false_us [KTmVar 0; b_s]) (KP_AndI (KP_Lemma id_sub_refl_n1 [b_s]) p_rec) in
       let p_ir := KP_ImpE (KP_Lemma id_false_irr [KTmVar 0; b_s; b_m]) (KP_AndI p_ms (KP_Lemma id_sub_refl_n1 [b_m])) in
       let p_c := k_cong TyW2 (k_false_iter (KTmVar 0) b_s) (KTmCons TyTwo KTmFF (KTmVar 0)) p_ir in
       k_trans TyW2 (k_false_run (KTmSucc (KTmVar 0))) p_u p_c)
  ].

Lemma __chk_s3 : check_module (entries_infra ++ entries_s1 ++ entries_s2 ++ entries_s3) = true.
Proof. vm_compute. reflexivity. Qed.

(* Stage 4: keep_tt (entries 65..74) *)
Definition id_keep_u0    := 65.
Definition id_keep_uc    := 66.
Definition id_keep_bnd_0 := 67.
Definition id_keep_bnd_S := 68.
Definition id_keep_bnd   := 69.
Definition id_keep_irr_0 := 70.
Definition id_keep_irr_S := 71.
Definition id_keep_irr   := 72.
Definition id_keep_nil   := 73.
Definition id_keep_cons  := 74.

Definition entries_s4 : list kthm_entry :=
  let F := FList TyTwo in
  let v_nil := KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit in
  let p_nil_cand (b : ktm) :=
    let p_map := k_map_list_nil TyW2 k_keep_step b in
    let p_c1 := k_cand_from_map F TyW2 v_nil k_keep_step b v_nil p_map in
    let p_c2 := KP_Ax (KAx_D3_BetaL (TyProd TyTwo TyW2) KTmUnit (KTmNil TyTwo)
                       (KTmCase (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 1)) (KTmCons TyTwo KTmTT (KTmSnd (KTmVar 1))))) in
    k_sym TyW2 (k_iter_step_cand F TyW2 v_nil k_keep_step b)
      (k_trans TyW2 (k_iter_step_cand F TyW2 v_nil k_keep_step b) p_c1 p_c2) in
  let v_cons := KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) (KTmVar 1)) in
  let rec := k_keep_iter (KTmVar 1) (KTmVar 2) in
  let v_cons_m := KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) rec) in
  let rhs_cons := KTmCase (KTmVar 0) (ktm_shift rec) (KTmCons TyTwo KTmTT (ktm_shift rec)) in
  let p_cons_cand :=
    let p_map := k_map_list_cons TyW2 k_keep_step (KTmVar 2) (KTmVar 0) (KTmVar 1) in
    let p_c1 := k_cand_from_map F TyW2 v_cons k_keep_step (KTmVar 2) v_cons_m p_map in
    let p_c2 := KP_Ax (KAx_D3_BetaR TyOne (KTmPair (KTmVar 0) rec)
                       (KTmNil TyTwo)
                       (KTmCase (KTmFst (KTmVar 0)) (KTmSnd (KTmVar 1)) (KTmCons TyTwo KTmTT (KTmSnd (KTmVar 1))))) in
    let pair_tm := KTmPair (KTmVar 0) rec in
    let p_fst := KP_Ax (KAx_D2_Fst (KTmVar 0) rec) in
    let p_snd := KP_Ax (KAx_D2_Snd (KTmVar 0) rec) in
    let p_c3 := k_cong TyW2 (KTmFst pair_tm)
                       (KTmCase (KTmVar 0) (KTmSnd (ktm_shift (ktm_shift pair_tm)))
                                           (KTmCons TyTwo KTmTT (KTmSnd (ktm_shift (ktm_shift pair_tm))))) p_fst in
    let p_c4 := k_cong TyW2 (KTmSnd pair_tm)
                       (KTmCase (KTmVar 1) (KTmVar 1) (KTmCons TyTwo KTmTT (KTmVar 1))) p_snd in
    let t_cand := k_iter_step_cand F TyW2 v_cons k_keep_step (KTmVar 2) in
    let t_b2 := ktm_subst0 v_cons_m k_keep_step in
    let t_b3 := KTmCase (KTmFst pair_tm) (KTmSnd (ktm_shift pair_tm)) (KTmCons TyTwo KTmTT (KTmSnd (ktm_shift pair_tm))) in
    k_sym TyW2 t_cand
      (k_trans TyW2 t_cand p_c1 (k_trans TyW2 t_b2 p_c2 (k_trans TyW2 t_b3 p_c3 p_c4))) in
  let p_rhs_norm_le (p_rec : kproof) : kproof :=
    let p_n_con := KP_Lemma id_norm_cons [KTmVar 0; KTmVar 1] in
    let p_case_ff :=
      let p_b := KP_Ax (KAx_D3_BetaL TyOne KTmUnit (ktm_shift rec) (KTmCons TyTwo KTmTT (ktm_shift rec))) in
      let p_rw := k_cong TyW2 (KTmVar 0) (KTmCase (KTmVar 0) (ktm_shift (ktm_shift rec))
                                                 (KTmCons TyTwo KTmTT (ktm_shift (ktm_shift rec)))) (KP_Hyp 0) in
      let p_eq := k_trans TyW2 rhs_cons p_rw p_b in
      let p_le := k_sub_trans (KTmNorm rec) (KTmNorm (KTmVar 1)) (k_succ_n 5 (KTmNorm (KTmVar 1)))
                              (KP_Hyp 1) (k_n_sub_succ_n 5 (KTmNorm (KTmVar 1))) in
      let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (k_succ_n 5 (KTmNorm (KTmVar 2)))) (k_sym TyW2 rhs_cons p_eq) p_le in
      KP_EqE (KFmSub TyN1 TyN1 (ktm_shift (KTmNorm rhs_cons)) (KTmVar 0))
             (k_sym TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p_n_con) p1 in
    let p_case_tt :=
      let p_b := KP_Ax (KAx_D3_BetaR TyOne KTmUnit (ktm_shift rec) (KTmCons TyTwo KTmTT (ktm_shift rec))) in
      let p_rw := k_cong TyW2 (KTmVar 0) (KTmCase (KTmVar 0) (ktm_shift (ktm_shift rec))
                                                 (KTmCons TyTwo KTmTT (ktm_shift (ktm_shift rec)))) (KP_Hyp 0) in
      let p_eq := k_trans TyW2 rhs_cons p_rw p_b in
      let p_s5 := k_succ_le_n 5 (KTmNorm rec) (KTmNorm (KTmVar 1)) (KP_Hyp 1) in
      let p_n := KP_Lemma id_norm_cons [KTmTT; rec] in
      let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (k_succ_n 5 (KTmNorm (KTmVar 2))))
                       (k_sym TyN1 (KTmNorm (KTmCons TyTwo KTmTT rec)) p_n) p_s5 in
      let p2 := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (k_succ_n 5 (KTmNorm (KTmVar 2))))
                       (k_sym TyW2 rhs_cons p_eq) p1 in
      KP_EqE (KFmSub TyN1 TyN1 (ktm_shift (KTmNorm rhs_cons)) (KTmVar 0))
             (k_sym TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p_n_con) p2 in
    KP_ImpE (KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1)))
                     (KP_OrE (KP_Lemma id_two_exhaust [KTmVar 0]) p_case_ff p_case_tt))
            p_rec in
  [ (* 65: keep_u0 *)
    k_mk_entry [TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
              (KFmEq TyW2 (k_keep_iter (KTmNil TyTwo) (KTmVar 0)) (KTmNil TyTwo)))
      (KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
        (let p_le := k_sub_trans (KTmNorm (KTmNil TyTwo)) (KTmVar 0) (KTmNorm (KTmVar 0))
                                 (KP_Hyp 0) (KP_Lemma id_n_le_norm [KTmVar 0]) in
         k_fire_i1 F TyW2 v_nil k_keep_step (KTmVar 0) (KTmNil TyTwo) (p_nil_cand (KTmVar 0)) p_le))
  ; (* 66: keep_uc *)
    k_mk_entry [TyTwo; TyW2; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1))))
              (KFmEq TyW2 (k_keep_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)) rhs_cons))
      (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                       (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1))))
        (let p_bound := k_sub_trans (KTmNorm rhs_cons) (KTmVar 2) (KTmNorm (KTmVar 2))
                          (k_sub_trans (KTmNorm rhs_cons) (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2)
                            (p_rhs_norm_le (KP_AndE2 (KP_Hyp 0))) (KP_AndE1 (KP_Hyp 0)))
                          (KP_Lemma id_n_le_norm [KTmVar 2]) in
         k_fire_i1 F TyW2 v_cons k_keep_step (KTmVar 2) rhs_cons p_cons_cand p_bound))
  ; (* 67: keep_bnd_0 *)
    k_mk_entry [TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
              (KFmSub TyN1 TyN1 (KTmNorm (k_keep_iter (KTmNil TyTwo) (KTmVar 0))) (KTmNorm (KTmNil TyTwo))))
      (KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
        (let p_eq := KP_ImpE (KP_Lemma id_keep_u0 [KTmVar 0]) (KP_Hyp 0) in
         KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm (KTmNil TyTwo)))
                (k_sym TyW2 (k_keep_iter (KTmNil TyTwo) (KTmVar 0)) p_eq)
                (KP_Lemma id_sub_refl_n1 [KTmNorm (KTmNil TyTwo)])))
  ; (* 68: keep_bnd_S *)
    k_mk_entry [TyTwo; TyW2; TyN1]
      (KFmImp (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1))))
              (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmNorm (k_keep_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)))
                                       (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))))))
      (KP_ImpI (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 2))
                       (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1))))
        (KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
          (let p_tb := k_sub_trans (KTmNorm (KTmVar 1)) (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2)
                                   (k_norm_mono (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1))
                                                (KP_Lemma id_w_sub_cons [KTmVar 0; KTmVar 1]))
                                   (KP_Hyp 0) in
           let p_rec := KP_ImpE (KP_Hyp 1) p_tb in
           let p_eq := KP_ImpE (KP_Lemma id_keep_uc [KTmVar 0; KTmVar 1; KTmVar 2]) (KP_AndI (KP_Hyp 0) p_rec) in
           KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (ktm_shift (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1)))))
                  (k_sym TyW2 (k_keep_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)) p_eq)
                  (p_rhs_norm_le p_rec))))
  ; (* 69: keep_bnd *)
    k_mk_entry [TyW2; TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 1))
              (KFmSub TyN1 TyN1 (KTmNorm (k_keep_iter (KTmVar 0) (KTmVar 1))) (KTmNorm (KTmVar 0))))
      (k_w2_ind 1 (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 1))
                          (KFmSub TyN1 TyN1 (KTmNorm (k_keep_iter (KTmVar 0) (KTmVar 1))) (KTmNorm (KTmVar 0))))
                id_keep_bnd_0 id_keep_bnd_S)
  ; (* 70: keep_irr_0 *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
                      (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 1)))
              (KFmEq TyW2 (k_keep_iter (KTmNil TyTwo) (KTmVar 0)) (k_keep_iter (KTmNil TyTwo) (KTmVar 1))))
      (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
                       (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 1)))
        (let p1 := KP_ImpE (KP_Lemma id_keep_u0 [KTmVar 0]) (KP_AndE1 (KP_Hyp 0)) in
         let p2 := KP_ImpE (KP_Lemma id_keep_u0 [KTmVar 1]) (KP_AndE2 (KP_Hyp 0)) in
         k_trans TyW2 (k_keep_iter (KTmNil TyTwo) (KTmVar 0)) p1
                 (k_sym TyW2 (k_keep_iter (KTmNil TyTwo) (KTmVar 1)) p2)))
  ; (* 71: keep_irr_S *)
    k_mk_entry [TyTwo; TyW2; TyN1; TyN1]
      (KFmImp (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 2))
                              (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 3)))
                      (KFmEq TyW2 (k_keep_iter (KTmVar 1) (KTmVar 2)) (k_keep_iter (KTmVar 1) (KTmVar 3))))
              (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                              (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 3)))
                      (KFmEq TyW2 (k_keep_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2))
                                  (k_keep_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 3)))))
      (KP_ImpI (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 2))
                               (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 3)))
                       (KFmEq TyW2 (k_keep_iter (KTmVar 1) (KTmVar 2)) (k_keep_iter (KTmVar 1) (KTmVar 3))))
        (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                         (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 3)))
          (let p_tc := k_norm_mono (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KP_Lemma id_w_sub_cons [KTmVar 0; KTmVar 1]) in
           let p_b1 := KP_AndE1 (KP_Hyp 0) in
           let p_b2 := KP_AndE2 (KP_Hyp 0) in
           let p_t1 := k_sub_trans (KTmNorm (KTmVar 1)) (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2) p_tc p_b1 in
           let p_t2 := k_sub_trans (KTmNorm (KTmVar 1)) (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 3) p_tc p_b2 in
           let p_ih := KP_ImpE (KP_Hyp 1) (KP_AndI p_t1 p_t2) in
           let p_rec1 := KP_ImpE (KP_Lemma id_keep_bnd [KTmVar 1; KTmVar 2]) p_t1 in
           let p_rec2 := KP_ImpE (KP_Lemma id_keep_bnd [KTmVar 1; KTmVar 3]) p_t2 in
           let p_u1 := KP_ImpE (KP_Lemma id_keep_uc [KTmVar 0; KTmVar 1; KTmVar 2]) (KP_AndI p_b1 p_rec1) in
           let p_u2 := KP_ImpE (KP_Lemma id_keep_uc [KTmVar 0; KTmVar 1; KTmVar 3]) (KP_AndI p_b2 p_rec2) in
           let p_mid := k_cong TyW2 (k_keep_iter (KTmVar 1) (KTmVar 2))
                               (KTmCase (KTmVar 1) (KTmVar 1) (KTmCons TyTwo KTmTT (KTmVar 1))) p_ih in
           k_trans TyW2 (k_keep_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)) p_u1
             (k_trans TyW2 (KTmCase (KTmVar 0) (ktm_shift (k_keep_iter (KTmVar 1) (KTmVar 2)))
                                    (KTmCons TyTwo KTmTT (ktm_shift (k_keep_iter (KTmVar 1) (KTmVar 2)))))
               p_mid (k_sym TyW2 (k_keep_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 3)) p_u2)))))
  ; (* 72: keep_irr *)
    k_mk_entry [TyW2; TyN1; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 1))
                      (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 2)))
              (KFmEq TyW2 (k_keep_iter (KTmVar 0) (KTmVar 1)) (k_keep_iter (KTmVar 0) (KTmVar 2))))
      (k_w2_ind 2 (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 1))
                                  (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 2)))
                          (KFmEq TyW2 (k_keep_iter (KTmVar 0) (KTmVar 1)) (k_keep_iter (KTmVar 0) (KTmVar 2))))
                id_keep_irr_0 id_keep_irr_S)
  ; (* 73: keep_tt_nil *)
    k_mk_entry [] (KFmEq TyW2 (k_keep_tt (KTmNil TyTwo)) (KTmNil TyTwo))
      (KP_ImpE (KP_Lemma id_keep_u0 [KTmNorm (KTmNil TyTwo)]) (KP_Lemma id_sub_refl_n1 [KTmNorm (KTmNil TyTwo)]))
  ; (* 74: keep_tt_cons *)
    k_mk_entry [TyTwo; TyW2]
      (KFmEq TyW2 (k_keep_tt (KTmCons TyTwo (KTmVar 0) (KTmVar 1)))
                  (KTmCase (KTmVar 0) (ktm_shift (k_keep_tt (KTmVar 1)))
                                      (KTmCons TyTwo KTmTT (ktm_shift (k_keep_tt (KTmVar 1))))))
      (let b_c := KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) in
       let b_t := KTmNorm (KTmVar 1) in
       let p_tc := k_norm_mono (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KP_Lemma id_w_sub_cons [KTmVar 0; KTmVar 1]) in
       let p_rec := KP_ImpE (KP_Lemma id_keep_bnd [KTmVar 1; b_c]) p_tc in
       let p_u := KP_ImpE (KP_Lemma id_keep_uc [KTmVar 0; KTmVar 1; b_c])
                          (KP_AndI (KP_Lemma id_sub_refl_n1 [b_c]) p_rec) in
       let p_ir := KP_ImpE (KP_Lemma id_keep_irr [KTmVar 1; b_c; b_t])
                           (KP_AndI p_tc (KP_Lemma id_sub_refl_n1 [b_t])) in
       let p_c := k_cong TyW2 (k_keep_iter (KTmVar 1) b_c)
                         (KTmCase (KTmVar 1) (KTmVar 1) (KTmCons TyTwo KTmTT (KTmVar 1))) p_ir in
       k_trans TyW2 (k_keep_tt (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p_u p_c)
  ].

Lemma __chk_s4 : check_module (entries_infra ++ entries_s1 ++ entries_s2 ++ entries_s3 ++ entries_s4) = true.
Proof. vm_compute. reflexivity. Qed.

(* Stage 5: step_cost (entries 75..84) *)
Definition id_step_u0    := 75.
Definition id_step_uc    := 76.
Definition id_step_bnd_0 := 77.
Definition id_step_bnd_S := 78.
Definition id_step_bnd   := 79.
Definition id_step_irr_0 := 80.
Definition id_step_irr_S := 81.
Definition id_step_irr   := 82.
Definition id_step_nil   := 83.
Definition id_step_cons  := 84.

Definition entries_s5 : list kthm_entry :=
  let F := FList TyTwo in
  let v_nil := KTmInl TyOne (TyProd TyTwo TyW2) KTmUnit in
  let v_nil_m := KTmInl TyOne (TyProd TyTwo TyN1) KTmUnit in
  let p_nil_cand (b : ktm) :=
    let p_map := k_map_list_nil TyN1 k_step_step b in
    let p_c1 := k_cand_from_map F TyN1 v_nil k_step_step b v_nil_m p_map in
    let p_c2 := KP_Ax (KAx_D3_BetaL (TyProd TyTwo TyN1) KTmUnit KTmZeroN1
                       (KTmCase (KTmFst (KTmVar 0)) (KTmSucc (KTmSnd (KTmVar 1))) (KTmSucc (KTmSucc (KTmSnd (KTmVar 1)))))) in
    k_sym TyN1 (k_iter_step_cand F TyN1 v_nil k_step_step b)
      (k_trans TyN1 (k_iter_step_cand F TyN1 v_nil k_step_step b) p_c1 p_c2) in
  let v_cons := KTmInr TyOne (TyProd TyTwo TyW2) (KTmPair (KTmVar 0) (KTmVar 1)) in
  let rec := k_step_iter (KTmVar 1) (KTmVar 2) in
  let v_cons_m := KTmInr TyOne (TyProd TyTwo TyN1) (KTmPair (KTmVar 0) rec) in
  let rhs_cons := KTmCase (KTmVar 0) (KTmSucc (ktm_shift rec)) (KTmSucc (KTmSucc (ktm_shift rec))) in
  let p_cons_cand :=
    let p_map := k_map_list_cons TyN1 k_step_step (KTmVar 2) (KTmVar 0) (KTmVar 1) in
    let p_c1 := k_cand_from_map F TyN1 v_cons k_step_step (KTmVar 2) v_cons_m p_map in
    let p_c2 := KP_Ax (KAx_D3_BetaR TyOne (KTmPair (KTmVar 0) rec)
                       KTmZeroN1
                       (KTmCase (KTmFst (KTmVar 0)) (KTmSucc (KTmSnd (KTmVar 1))) (KTmSucc (KTmSucc (KTmSnd (KTmVar 1)))))) in
    let pair_tm := KTmPair (KTmVar 0) rec in
    let p_fst := KP_Ax (KAx_D2_Fst (KTmVar 0) rec) in
    let p_snd := KP_Ax (KAx_D2_Snd (KTmVar 0) rec) in
    let p_c3 := k_cong TyN1 (KTmFst pair_tm)
                       (KTmCase (KTmVar 0) (KTmSucc (KTmSnd (ktm_shift (ktm_shift pair_tm))))
                                           (KTmSucc (KTmSucc (KTmSnd (ktm_shift (ktm_shift pair_tm)))))) p_fst in
    let p_c4 := k_cong TyN1 (KTmSnd pair_tm)
                       (KTmCase (KTmVar 1) (KTmSucc (KTmVar 1)) (KTmSucc (KTmSucc (KTmVar 1)))) p_snd in
    let t_cand := k_iter_step_cand F TyN1 v_cons k_step_step (KTmVar 2) in
    let t_b2 := ktm_subst0 v_cons_m k_step_step in
    let t_b3 := KTmCase (KTmFst pair_tm) (KTmSucc (KTmSnd (ktm_shift pair_tm))) (KTmSucc (KTmSucc (KTmSnd (ktm_shift pair_tm)))) in
    k_sym TyN1 t_cand
      (k_trans TyN1 t_cand p_c1 (k_trans TyN1 t_b2 p_c2 (k_trans TyN1 t_b3 p_c3 p_c4))) in
  let p_nil_eq_zero :=
    k_trans TyN1 (KTmNorm KTmZeroN1)
      (KP_Lemma id_norm_zero []) (k_sym TyN1 (KTmNorm (KTmNil TyTwo)) (KP_Lemma id_norm_nil [])) in
  let p_rhs_norm_le (p_rec : kproof) : kproof :=
    let p_n_con := KP_Lemma id_norm_cons [KTmVar 0; KTmVar 1] in
    let p_case_ff :=
      let p_b := KP_Ax (KAx_D3_BetaL TyOne KTmUnit (KTmSucc (ktm_shift rec)) (KTmSucc (KTmSucc (ktm_shift rec)))) in
      let p_rw := k_cong TyN1 (KTmVar 0) (KTmCase (KTmVar 0) (KTmSucc (ktm_shift (ktm_shift rec)))
                                                 (KTmSucc (KTmSucc (ktm_shift (ktm_shift rec))))) (KP_Hyp 0) in
      let p_eq := k_trans TyN1 rhs_cons p_rw p_b in
      let p_s2 := k_succ_le_n 2 (KTmNorm rec) (KTmNorm (KTmVar 1)) (KP_Hyp 1) in
      let p_s5 := k_sub_trans (k_succ_n 2 (KTmNorm rec)) (k_succ_n 2 (KTmNorm (KTmVar 1))) (k_succ_n 5 (KTmNorm (KTmVar 1)))
                              p_s2 (k_n_sub_succ_n 3 (k_succ_n 2 (KTmNorm (KTmVar 1)))) in
      let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (k_succ_n 5 (KTmNorm (KTmVar 2))))
                       (k_sym TyN1 (KTmNorm (KTmSucc rec)) (KP_Lemma id_norm_succ [rec])) p_s5 in
      let p2 := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (k_succ_n 5 (KTmNorm (KTmVar 2))))
                       (k_sym TyN1 rhs_cons p_eq) p1 in
      KP_EqE (KFmSub TyN1 TyN1 (ktm_shift (KTmNorm rhs_cons)) (KTmVar 0))
             (k_sym TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p_n_con) p2 in
    let p_case_tt :=
      let p_b := KP_Ax (KAx_D3_BetaR TyOne KTmUnit (KTmSucc (ktm_shift rec)) (KTmSucc (KTmSucc (ktm_shift rec)))) in
      let p_rw := k_cong TyN1 (KTmVar 0) (KTmCase (KTmVar 0) (KTmSucc (ktm_shift (ktm_shift rec)))
                                                 (KTmSucc (KTmSucc (ktm_shift (ktm_shift rec))))) (KP_Hyp 0) in
      let p_eq := k_trans TyN1 rhs_cons p_rw p_b in
      let p_s4 := k_succ_le_n 4 (KTmNorm rec) (KTmNorm (KTmVar 1)) (KP_Hyp 1) in
      let p_s5 := k_sub_trans (k_succ_n 4 (KTmNorm rec)) (k_succ_n 4 (KTmNorm (KTmVar 1))) (k_succ_n 5 (KTmNorm (KTmVar 1)))
                              p_s4 (KP_Lemma id_n_sub_succ [k_succ_n 4 (KTmNorm (KTmVar 1))]) in
      let p_n_s2 := k_trans TyN1 (KTmNorm (KTmSucc (KTmSucc rec)))
                            (KP_Lemma id_norm_succ [KTmSucc rec])
                            (k_cong TyN1 (KTmNorm (KTmSucc rec)) (k_succ_n 2 (KTmVar 0)) (KP_Lemma id_norm_succ [rec])) in
      let p1 := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (k_succ_n 5 (KTmNorm (KTmVar 2))))
                       (k_sym TyN1 (KTmNorm (KTmSucc (KTmSucc rec))) p_n_s2) p_s5 in
      let p2 := KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (k_succ_n 5 (KTmNorm (KTmVar 2))))
                       (k_sym TyN1 rhs_cons p_eq) p1 in
      KP_EqE (KFmSub TyN1 TyN1 (ktm_shift (KTmNorm rhs_cons)) (KTmVar 0))
             (k_sym TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p_n_con) p2 in
    KP_ImpE (KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1)))
                     (KP_OrE (KP_Lemma id_two_exhaust [KTmVar 0]) p_case_ff p_case_tt))
            p_rec in
  [ (* 75: step_u0 *)
    k_mk_entry [TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
              (KFmEq TyN1 (k_step_iter (KTmNil TyTwo) (KTmVar 0)) KTmZeroN1))
      (KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
        (let p_le := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (KTmNorm (ktm_shift (KTmVar 0))))
                            (k_sym TyN1 (KTmNorm KTmZeroN1) p_nil_eq_zero)
                            (k_sub_trans (KTmNorm (KTmNil TyTwo)) (KTmVar 0) (KTmNorm (KTmVar 0))
                              (KP_Hyp 0) (KP_Lemma id_n_le_norm [KTmVar 0])) in
         k_fire_i1 F TyN1 v_nil k_step_step (KTmVar 0) KTmZeroN1 (p_nil_cand (KTmVar 0)) p_le))
  ; (* 76: step_uc *)
    k_mk_entry [TyTwo; TyW2; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1))))
              (KFmEq TyN1 (k_step_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)) rhs_cons))
      (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                       (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1))))
        (let p_bound := k_sub_trans (KTmNorm rhs_cons) (KTmVar 2) (KTmNorm (KTmVar 2))
                          (k_sub_trans (KTmNorm rhs_cons) (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2)
                            (p_rhs_norm_le (KP_AndE2 (KP_Hyp 0))) (KP_AndE1 (KP_Hyp 0)))
                          (KP_Lemma id_n_le_norm [KTmVar 2]) in
         k_fire_i1 F TyN1 v_cons k_step_step (KTmVar 2) rhs_cons p_cons_cand p_bound))
  ; (* 77: step_bnd_0 *)
    k_mk_entry [TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
              (KFmSub TyN1 TyN1 (KTmNorm (k_step_iter (KTmNil TyTwo) (KTmVar 0))) (KTmNorm (KTmNil TyTwo))))
      (KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
        (let p_eq := KP_ImpE (KP_Lemma id_step_u0 [KTmVar 0]) (KP_Hyp 0) in
         let p_le := KP_EqE (KFmSub TyN1 TyN1 (KTmVar 0) (KTmNorm (KTmNil TyTwo)))
                            (k_sym TyN1 (KTmNorm KTmZeroN1) p_nil_eq_zero)
                            (KP_Lemma id_sub_refl_n1 [KTmNorm (KTmNil TyTwo)]) in
         KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmNorm (KTmNil TyTwo)))
                (k_sym TyN1 (k_step_iter (KTmNil TyTwo) (KTmVar 0)) p_eq) p_le))
  ; (* 78: step_bnd_S *)
    k_mk_entry [TyTwo; TyW2; TyN1]
      (KFmImp (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1))))
              (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                      (KFmSub TyN1 TyN1 (KTmNorm (k_step_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)))
                                       (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))))))
      (KP_ImpI (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 2))
                       (KFmSub TyN1 TyN1 (KTmNorm rec) (KTmNorm (KTmVar 1))))
        (KP_ImpI (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
          (let p_tb := k_sub_trans (KTmNorm (KTmVar 1)) (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2)
                                   (k_norm_mono (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1))
                                                (KP_Lemma id_w_sub_cons [KTmVar 0; KTmVar 1]))
                                   (KP_Hyp 0) in
           let p_rec := KP_ImpE (KP_Hyp 1) p_tb in
           let p_eq := KP_ImpE (KP_Lemma id_step_uc [KTmVar 0; KTmVar 1; KTmVar 2]) (KP_AndI (KP_Hyp 0) p_rec) in
           KP_EqE (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (ktm_shift (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1)))))
                  (k_sym TyN1 (k_step_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)) p_eq)
                  (p_rhs_norm_le p_rec))))
  ; (* 79: step_bnd *)
    k_mk_entry [TyW2; TyN1]
      (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 1))
              (KFmSub TyN1 TyN1 (KTmNorm (k_step_iter (KTmVar 0) (KTmVar 1))) (KTmNorm (KTmVar 0))))
      (k_w2_ind 1 (KFmImp (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 1))
                          (KFmSub TyN1 TyN1 (KTmNorm (k_step_iter (KTmVar 0) (KTmVar 1))) (KTmNorm (KTmVar 0))))
                id_step_bnd_0 id_step_bnd_S)
  ; (* 80: step_irr_0 *)
    k_mk_entry [TyN1; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
                      (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 1)))
              (KFmEq TyN1 (k_step_iter (KTmNil TyTwo) (KTmVar 0)) (k_step_iter (KTmNil TyTwo) (KTmVar 1))))
      (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 0))
                       (KFmSub TyN1 TyN1 (KTmNorm (KTmNil TyTwo)) (KTmVar 1)))
        (let p1 := KP_ImpE (KP_Lemma id_step_u0 [KTmVar 0]) (KP_AndE1 (KP_Hyp 0)) in
         let p2 := KP_ImpE (KP_Lemma id_step_u0 [KTmVar 1]) (KP_AndE2 (KP_Hyp 0)) in
         k_trans TyN1 (k_step_iter (KTmNil TyTwo) (KTmVar 0)) p1
                 (k_sym TyN1 (k_step_iter (KTmNil TyTwo) (KTmVar 1)) p2)))
  ; (* 81: step_irr_S *)
    k_mk_entry [TyTwo; TyW2; TyN1; TyN1]
      (KFmImp (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 2))
                              (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 3)))
                      (KFmEq TyN1 (k_step_iter (KTmVar 1) (KTmVar 2)) (k_step_iter (KTmVar 1) (KTmVar 3))))
              (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                              (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 3)))
                      (KFmEq TyN1 (k_step_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2))
                                  (k_step_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 3)))))
      (KP_ImpI (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 2))
                               (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 1)) (KTmVar 3)))
                       (KFmEq TyN1 (k_step_iter (KTmVar 1) (KTmVar 2)) (k_step_iter (KTmVar 1) (KTmVar 3))))
        (KP_ImpI (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2))
                         (KFmSub TyN1 TyN1 (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 3)))
          (let p_tc := k_norm_mono (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KP_Lemma id_w_sub_cons [KTmVar 0; KTmVar 1]) in
           let p_b1 := KP_AndE1 (KP_Hyp 0) in
           let p_b2 := KP_AndE2 (KP_Hyp 0) in
           let p_t1 := k_sub_trans (KTmNorm (KTmVar 1)) (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 2) p_tc p_b1 in
           let p_t2 := k_sub_trans (KTmNorm (KTmVar 1)) (KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) (KTmVar 3) p_tc p_b2 in
           let p_ih := KP_ImpE (KP_Hyp 1) (KP_AndI p_t1 p_t2) in
           let p_rec1 := KP_ImpE (KP_Lemma id_step_bnd [KTmVar 1; KTmVar 2]) p_t1 in
           let p_rec2 := KP_ImpE (KP_Lemma id_step_bnd [KTmVar 1; KTmVar 3]) p_t2 in
           let p_u1 := KP_ImpE (KP_Lemma id_step_uc [KTmVar 0; KTmVar 1; KTmVar 2]) (KP_AndI p_b1 p_rec1) in
           let p_u2 := KP_ImpE (KP_Lemma id_step_uc [KTmVar 0; KTmVar 1; KTmVar 3]) (KP_AndI p_b2 p_rec2) in
           let p_mid := k_cong TyN1 (k_step_iter (KTmVar 1) (KTmVar 2))
                               (KTmCase (KTmVar 1) (KTmSucc (KTmVar 1)) (KTmSucc (KTmSucc (KTmVar 1)))) p_ih in
           k_trans TyN1 (k_step_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 2)) p_u1
             (k_trans TyN1 (KTmCase (KTmVar 0) (KTmSucc (ktm_shift (k_step_iter (KTmVar 1) (KTmVar 2))))
                                    (KTmSucc (KTmSucc (ktm_shift (k_step_iter (KTmVar 1) (KTmVar 2))))))
               p_mid (k_sym TyN1 (k_step_iter (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KTmVar 3)) p_u2)))))
  ; (* 82: step_irr *)
    k_mk_entry [TyW2; TyN1; TyN1]
      (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 1))
                      (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 2)))
              (KFmEq TyN1 (k_step_iter (KTmVar 0) (KTmVar 1)) (k_step_iter (KTmVar 0) (KTmVar 2))))
      (k_w2_ind 2 (KFmImp (KFmAnd (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 1))
                                  (KFmSub TyN1 TyN1 (KTmNorm (KTmVar 0)) (KTmVar 2)))
                          (KFmEq TyN1 (k_step_iter (KTmVar 0) (KTmVar 1)) (k_step_iter (KTmVar 0) (KTmVar 2))))
                id_step_irr_0 id_step_irr_S)
  ; (* 83: step_cost_nil *)
    k_mk_entry [] (KFmEq TyN1 (k_step_cost (KTmNil TyTwo)) KTmZeroN1)
      (KP_ImpE (KP_Lemma id_step_u0 [KTmNorm (KTmNil TyTwo)]) (KP_Lemma id_sub_refl_n1 [KTmNorm (KTmNil TyTwo)]))
  ; (* 84: step_cost_cons *)
    k_mk_entry [TyTwo; TyW2]
      (KFmEq TyN1 (k_step_cost (KTmCons TyTwo (KTmVar 0) (KTmVar 1)))
                  (KTmCase (KTmVar 0) (KTmSucc (ktm_shift (k_step_cost (KTmVar 1))))
                                      (KTmSucc (KTmSucc (ktm_shift (k_step_cost (KTmVar 1)))))))
      (let b_c := KTmNorm (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) in
       let b_t := KTmNorm (KTmVar 1) in
       let p_tc := k_norm_mono (KTmVar 1) (KTmCons TyTwo (KTmVar 0) (KTmVar 1)) (KP_Lemma id_w_sub_cons [KTmVar 0; KTmVar 1]) in
       let p_rec := KP_ImpE (KP_Lemma id_step_bnd [KTmVar 1; b_c]) p_tc in
       let p_u := KP_ImpE (KP_Lemma id_step_uc [KTmVar 0; KTmVar 1; b_c])
                          (KP_AndI (KP_Lemma id_sub_refl_n1 [b_c]) p_rec) in
       let p_ir := KP_ImpE (KP_Lemma id_step_irr [KTmVar 1; b_c; b_t])
                           (KP_AndI p_tc (KP_Lemma id_sub_refl_n1 [b_t])) in
       let p_c := k_cong TyN1 (k_step_iter (KTmVar 1) b_c)
                         (KTmCase (KTmVar 1) (KTmSucc (KTmVar 1)) (KTmSucc (KTmSucc (KTmVar 1)))) p_ir in
       k_trans TyN1 (k_step_cost (KTmCons TyTwo (KTmVar 0) (KTmVar 1))) p_u p_c)
  ].

Lemma __chk_s5 : check_module (entries_infra ++ entries_s1 ++ entries_s2 ++ entries_s3 ++ entries_s4 ++ entries_s5) = true.
Proof. vm_compute. reflexivity. Qed.

(* Target composition theorem (entries 85..89) *)
Definition id_keep_tt_tt    := 85.
Definition id_step_cost_tt  := 86.
Definition id_d5_comp_0     := 87.
Definition id_d5_comp_S     := 88.
Definition id_d5_comp       := 89.

Definition d5_lhs (n : ktm) : ktm :=
  k_step_cost (k_keep_tt (k_dup_bits (k_neg_bits (k_false_run n)))).
Definition d5_rhs (n : ktm) : ktm :=
  KTmAdd (KTmAdd n n) (KTmAdd n n).

Definition entries_comp : list kthm_entry :=
  [ (* 85: keep_tt_tt : [w:TyW2] *)
    k_mk_entry [TyW2] (KFmEq TyW2 (k_keep_tt (KTmCons TyTwo KTmTT (KTmVar 0))) (KTmCons TyTwo KTmTT (k_keep_tt (KTmVar 0))))
      (k_trans TyW2 (k_keep_tt (KTmCons TyTwo KTmTT (KTmVar 0)))
        (KP_Lemma id_keep_cons [KTmTT; KTmVar 0])
        (KP_Ax (KAx_D3_BetaR TyOne KTmUnit (ktm_shift (k_keep_tt (KTmVar 0))) (KTmCons TyTwo KTmTT (ktm_shift (k_keep_tt (KTmVar 0)))))))
  ; (* 86: step_cost_tt : [w:TyW2] *)
    k_mk_entry [TyW2] (KFmEq TyN1 (k_step_cost (KTmCons TyTwo KTmTT (KTmVar 0))) (k_succ_n 2 (k_step_cost (KTmVar 0))))
      (k_trans TyN1 (k_step_cost (KTmCons TyTwo KTmTT (KTmVar 0)))
        (KP_Lemma id_step_cons [KTmTT; KTmVar 0])
        (KP_Ax (KAx_D3_BetaR TyOne KTmUnit (KTmSucc (ktm_shift (k_step_cost (KTmVar 0))))
                             (KTmSucc (KTmSucc (ktm_shift (k_step_cost (KTmVar 0))))))))
  ; (* 87: d5_comp_0 : [] *)
    k_mk_entry [] (KFmEq TyN1 (d5_lhs KTmZeroN1) (d5_rhs KTmZeroN1))
      (let p1 := k_cong TyN1 (k_false_run KTmZeroN1)
                        (k_step_cost (k_keep_tt (k_dup_bits (k_neg_bits (KTmVar 0)))))
                        (KP_Lemma id_false_zero []) in
       let p2 := k_cong TyN1 (k_neg_bits (KTmNil TyTwo))
                        (k_step_cost (k_keep_tt (k_dup_bits (KTmVar 0))))
                        (KP_Lemma id_neg_nil []) in
       let p3 := k_cong TyN1 (k_dup_bits (KTmNil TyTwo))
                        (k_step_cost (k_keep_tt (KTmVar 0)))
                        (KP_Lemma id_dup_nil []) in
       let p4 := k_cong TyN1 (k_keep_tt (KTmNil TyTwo))
                        (k_step_cost (KTmVar 0))
                        (KP_Lemma id_keep_nil []) in
       let p5 := KP_Lemma id_step_nil [] in
       let p_lhs :=
         k_trans TyN1 (d5_lhs KTmZeroN1) p1
           (k_trans TyN1 (k_step_cost (k_keep_tt (k_dup_bits (k_neg_bits (KTmNil TyTwo))))) p2
             (k_trans TyN1 (k_step_cost (k_keep_tt (k_dup_bits (KTmNil TyTwo)))) p3
               (k_trans TyN1 (k_step_cost (k_keep_tt (KTmNil TyTwo))) p4 p5))) in
       let p_z := KP_Ax (KAx_N1_AddZero KTmZeroN1) in
       let p_r1 := k_cong TyN1 (KTmAdd KTmZeroN1 KTmZeroN1) (KTmAdd (KTmVar 0) (KTmAdd KTmZeroN1 KTmZeroN1)) p_z in
       let p_r2 := k_cong TyN1 (KTmAdd KTmZeroN1 KTmZeroN1) (KTmAdd KTmZeroN1 (KTmVar 0)) p_z in
       let p_rhs := k_trans TyN1 (d5_rhs KTmZeroN1)
                            (k_trans TyN1 (d5_rhs KTmZeroN1) p_r1 p_r2) p_z in
       k_trans TyN1 (d5_lhs KTmZeroN1) p_lhs (k_sym TyN1 (d5_rhs KTmZeroN1) p_rhs))
  ; (* 88: d5_comp_S : [m:TyN1] *)
    k_mk_entry [TyN1]
      (KFmImp (KFmEq TyN1 (d5_lhs (KTmVar 0)) (d5_rhs (KTmVar 0)))
              (KFmEq TyN1 (d5_lhs (KTmSucc (KTmVar 0))) (d5_rhs (KTmSucc (KTmVar 0)))))
      (KP_ImpI (KFmEq TyN1 (d5_lhs (KTmVar 0)) (d5_rhs (KTmVar 0)))
        (let m := KTmVar 0 in
         let w0 := k_false_run m in
         let w1 := k_neg_bits w0 in
         let w2 := k_dup_bits w1 in
         let w3 := k_keep_tt w2 in
         let p1 := k_cong TyN1 (k_false_run (KTmSucc m))
                          (k_step_cost (k_keep_tt (k_dup_bits (k_neg_bits (KTmVar 0)))))
                          (KP_Lemma id_false_succ [m]) in
         let p2a := k_cong TyN1 (k_neg_bits (KTmCons TyTwo KTmFF w0))
                           (k_step_cost (k_keep_tt (k_dup_bits (KTmVar 0))))
                           (KP_Lemma id_neg_cons [KTmFF; w0]) in
         let p2b := k_cong TyN1 (KTmCase KTmFF KTmTT KTmFF)
                           (k_step_cost (k_keep_tt (k_dup_bits (KTmCons TyTwo (KTmVar 0) (ktm_shift w1)))))
                           (KP_Ax (KAx_D3_BetaL TyOne KTmUnit KTmTT KTmFF)) in
         let p3 := k_cong TyN1 (k_dup_bits (KTmCons TyTwo KTmTT w1))
                          (k_step_cost (k_keep_tt (KTmVar 0)))
                          (KP_Lemma id_dup_cons [KTmTT; w1]) in
         let p4a := k_cong TyN1 (k_keep_tt (KTmCons TyTwo KTmTT (KTmCons TyTwo KTmTT w2)))
                           (k_step_cost (KTmVar 0))
                           (KP_Lemma id_keep_tt_tt [KTmCons TyTwo KTmTT w2]) in
         let p4b := k_cong TyN1 (k_keep_tt (KTmCons TyTwo KTmTT w2))
                           (k_step_cost (KTmCons TyTwo KTmTT (KTmVar 0)))
                           (KP_Lemma id_keep_tt_tt [w2]) in
         let p5a := KP_Lemma id_step_cost_tt [KTmCons TyTwo KTmTT w3] in
         let p5b := k_cong TyN1 (k_step_cost (KTmCons TyTwo KTmTT w3)) (k_succ_n 2 (KTmVar 0))
                           (KP_Lemma id_step_cost_tt [w3]) in
         let p6 := k_cong TyN1 (d5_lhs m) (k_succ_n 4 (KTmVar 0)) (KP_Hyp 0) in
         let p_lhs :=
           k_trans TyN1 (d5_lhs (KTmSucc m)) p1
             (k_trans TyN1 (k_step_cost (k_keep_tt (k_dup_bits (k_neg_bits (KTmCons TyTwo KTmFF w0))))) p2a
               (k_trans TyN1 (k_step_cost (k_keep_tt (k_dup_bits (KTmCons TyTwo (KTmCase KTmFF KTmTT KTmFF) w1)))) p2b
                 (k_trans TyN1 (k_step_cost (k_keep_tt (k_dup_bits (KTmCons TyTwo KTmTT w1)))) p3
                   (k_trans TyN1 (k_step_cost (k_keep_tt (KTmCons TyTwo KTmTT (KTmCons TyTwo KTmTT w2)))) p4a
                     (k_trans TyN1 (k_step_cost (KTmCons TyTwo KTmTT (k_keep_tt (KTmCons TyTwo KTmTT w2)))) p4b
                       (k_trans TyN1 (k_step_cost (KTmCons TyTwo KTmTT (KTmCons TyTwo KTmTT w3))) p5a
                         (k_trans TyN1 (k_succ_n 2 (k_step_cost (KTmCons TyTwo KTmTT w3))) p5b p6))))))) in
         let mm := KTmAdd m m in
         let sm := KTmSucc m in
         let p_sm := k_trans TyN1 (KTmAdd sm sm)
                             (KP_Ax (KAx_N1_AddSucc m sm))
                             (k_cong TyN1 (KTmAdd m sm) (KTmSucc (KTmVar 0)) (KP_Lemma id_add_succ_r [m; m])) in
         let p_r1 := k_cong TyN1 (KTmAdd sm sm) (KTmAdd (KTmVar 0) (KTmAdd (ktm_shift sm) (ktm_shift sm))) p_sm in
         let p_r2 := k_cong TyN1 (KTmAdd sm sm) (KTmAdd (k_succ_n 2 (ktm_shift mm)) (KTmVar 0)) p_sm in
         let p_r3 := k_add_succ_l_n 2 mm (k_succ_n 2 mm) in
         let p_r4 := k_cong TyN1 (KTmAdd mm (k_succ_n 2 mm)) (k_succ_n 2 (KTmVar 0)) (k_add_succ_r_n 2 mm mm) in
         let p_rhs :=
           k_trans TyN1 (d5_rhs (KTmSucc m)) p_r1
             (k_trans TyN1 (KTmAdd (k_succ_n 2 mm) (KTmAdd sm sm)) p_r2
               (k_trans TyN1 (KTmAdd (k_succ_n 2 mm) (k_succ_n 2 mm)) p_r3 p_r4)) in
         k_trans TyN1 (d5_lhs (KTmSucc m)) p_lhs (k_sym TyN1 (d5_rhs (KTmSucc m)) p_rhs)))
  ; (* 89: d5_comp : [n:TyN1] *)
    k_mk_entry [TyN1] (KFmEq TyN1 (d5_lhs (KTmVar 0)) (d5_rhs (KTmVar 0)))
      (k_n1_ind 0 (KFmEq TyN1 (d5_lhs (KTmVar 0)) (d5_rhs (KTmVar 0))) id_d5_comp_0 id_d5_comp_S)
  ].

Definition __es : list kthm_entry :=
  entries_infra ++ entries_s1 ++ entries_s2 ++ entries_s3 ++ entries_s4 ++ entries_s5 ++ entries_comp.

Lemma __module_ok : module_valid __es.
Proof. apply check_module_sound. vm_compute. reflexivity. Qed.

Lemma __extract_entry : forall es i e,
  module_valid es -> nth_error es i = Some e -> kthm_budget e = Some __fp ->
  fp_prv __fp (kthm_ctx e) (erase_kfm (kthm_goal e)).
Proof.
  induction es as [|x xs IH]; intros [|i] e Hval Hnth Hbud; simpl in *.
  - discriminate.
  - discriminate.
  - injection Hnth as ->. rewrite Hbud in Hval. exact (proj1 Hval).
  - apply (IH i e (proj2 Hval) Hnth Hbud).
Qed.

Lemma neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  refine (eq_rect _ (fp_prv __fp []) (__extract_entry __es id_neg_nil _ __module_ok eq_refl eq_refl) _ _); vm_compute; reflexivity.
Qed.

Lemma neg_bits_cons : fp_prv __fp [TyTwo; TyW2] (FmEq TyW2 (neg_bits (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCons TyTwo (TmCase (TmVar 0) TmTT TmFF) (neg_bits (TmVar 1)))).
Proof.
  refine (eq_rect _ (fp_prv __fp [TyTwo; TyW2]) (__extract_entry __es id_neg_cons _ __module_ok eq_refl eq_refl) _ _); vm_compute; reflexivity.
Qed.

Lemma dup_bits_nil : fp_prv __fp [] (FmEq TyW2 (dup_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  refine (eq_rect _ (fp_prv __fp []) (__extract_entry __es id_dup_nil _ __module_ok eq_refl eq_refl) _ _); vm_compute; reflexivity.
Qed.

Lemma dup_bits_cons : fp_prv __fp [TyTwo; TyW2] (FmEq TyW2 (dup_bits (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCons TyTwo (TmVar 0) (TmCons TyTwo (TmVar 0) (dup_bits (TmVar 1))))).
Proof.
  refine (eq_rect _ (fp_prv __fp [TyTwo; TyW2]) (__extract_entry __es id_dup_cons _ __module_ok eq_refl eq_refl) _ _); vm_compute; reflexivity.
Qed.

Lemma false_run_zero : fp_prv __fp [] (FmEq TyW2 (false_run TmZeroN1) (TmNil TyTwo)).
Proof.
  refine (eq_rect _ (fp_prv __fp []) (__extract_entry __es id_false_zero _ __module_ok eq_refl eq_refl) _ _); vm_compute; reflexivity.
Qed.

Lemma false_run_succ : fp_prv __fp [TyN1] (FmEq TyW2 (false_run (TmSucc (TmVar 0))) (TmCons TyTwo TmFF (false_run (TmVar 0)))).
Proof.
  refine (eq_rect _ (fp_prv __fp [TyN1]) (__extract_entry __es id_false_succ _ __module_ok eq_refl eq_refl) _ _); vm_compute; reflexivity.
Qed.

Lemma keep_tt_nil : fp_prv __fp [] (FmEq TyW2 (keep_tt (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  refine (eq_rect _ (fp_prv __fp []) (__extract_entry __es id_keep_nil _ __module_ok eq_refl eq_refl) _ _); vm_compute; reflexivity.
Qed.

Lemma keep_tt_cons : fp_prv __fp [TyTwo; TyW2] (FmEq TyW2 (keep_tt (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCase (TmVar 0) (tm_shift (keep_tt (TmVar 1))) (TmCons TyTwo TmTT (tm_shift (keep_tt (TmVar 1)))))).
Proof.
  refine (eq_rect _ (fp_prv __fp [TyTwo; TyW2]) (__extract_entry __es id_keep_cons _ __module_ok eq_refl eq_refl) _ _); vm_compute; reflexivity.
Qed.

Lemma step_cost_nil : fp_prv __fp [] (FmEq TyN1 (step_cost (TmNil TyTwo)) TmZeroN1).
Proof.
  refine (eq_rect _ (fp_prv __fp []) (__extract_entry __es id_step_nil _ __module_ok eq_refl eq_refl) _ _); vm_compute; reflexivity.
Qed.

Lemma step_cost_cons : fp_prv __fp [TyTwo; TyW2] (FmEq TyN1 (step_cost (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCase (TmVar 0) (TmSucc (tm_shift (step_cost (TmVar 1)))) (TmSucc (TmSucc (tm_shift (step_cost (TmVar 1))))))).
Proof.
  refine (eq_rect _ (fp_prv __fp [TyTwo; TyW2]) (__extract_entry __es id_step_cons _ __module_ok eq_refl eq_refl) _ _); vm_compute; reflexivity.
Qed.

Lemma d5_comp : fp_prv __fp [TyN1] (FmEq TyN1 (step_cost (keep_tt (dup_bits (neg_bits (false_run (TmVar 0)))))) (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmAdd (TmVar 0) (TmVar 0)))).
Proof.
  refine (eq_rect _ (fp_prv __fp [TyN1]) (__extract_entry __es id_d5_comp _ __module_ok eq_refl eq_refl) _ _); vm_compute; reflexivity.
Qed.
