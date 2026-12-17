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

Definition fa_sum (a b cin : tm) : tm :=
  let b1 := tm_shift b in
  let c2 := tm_shift (tm_shift cin) in
  let not_c2 := TmCase c2 TmTT TmFF in
  TmCase a
    (TmCase b1 c2 not_c2)
    (TmCase b1 not_c2 c2).

Definition fa_carry (a b cin : tm) : tm :=
  let b1 := tm_shift b in
  let c2 := tm_shift (tm_shift cin) in
  TmCase a
    (TmCase b1 TmFF c2)
    (TmCase b1 c2 TmTT).

(* Kernel-level term helpers and automated TyTwo case-splitting proof builder *)

Definition kup_ren (r : nat -> nat) (n : nat) : nat :=
  match n with
  | 0 => 0
  | S n' => S (r n')
  end.

Fixpoint ktm_ren (r : nat -> nat) (t : ktm) : ktm :=
  match t with
  | KTmVar x => KTmVar (r x)
  | KTmAbsurd s u => KTmAbsurd s (ktm_ren r u)
  | KTmUnit => KTmUnit
  | KTmPair a b => KTmPair (ktm_ren r a) (ktm_ren r b)
  | KTmFst a => KTmFst (ktm_ren r a)
  | KTmSnd a => KTmSnd (ktm_ren r a)
  | KTmInl s1 s2 a => KTmInl s1 s2 (ktm_ren r a)
  | KTmInr s1 s2 a => KTmInr s1 s2 (ktm_ren r a)
  | KTmCase a u v => KTmCase (ktm_ren r a) (ktm_ren (kup_ren r) u) (ktm_ren (kup_ren r) v)
  | KTmIn F a => KTmIn F (ktm_ren r a)
  | KTmOut a => KTmOut (ktm_ren r a)
  | KTmMap G alphas v bs => KTmMap G alphas (ktm_ren r v) (map (ktm_ren (kup_ren r)) bs)
  | KTmNorm a => KTmNorm (ktm_ren r a)
  | KTmAdd a b => KTmAdd (ktm_ren r a) (ktm_ren r b)
  | KTmMul a b => KTmMul (ktm_ren r a) (ktm_ren r b)
  | KTmIter F sig u step b => KTmIter F sig (ktm_ren r u) (ktm_ren (kup_ren r) step) (ktm_ren r b)
  end.

Definition ktm_shift (t : ktm) : ktm := ktm_ren S t.

Definition kscons {A : Type} (x : A) (f : nat -> A) (n : nat) : A :=
  match n with
  | 0 => x
  | S n' => f n'
  end.

Definition kup_tm (sigma : nat -> ktm) : nat -> ktm :=
  kscons (KTmVar 0) (fun n => ktm_shift (sigma n)).

Fixpoint ktm_subst (sigma : nat -> ktm) (t : ktm) : ktm :=
  match t with
  | KTmVar x => sigma x
  | KTmAbsurd s r => KTmAbsurd s (ktm_subst sigma r)
  | KTmUnit => KTmUnit
  | KTmPair s1 t1 => KTmPair (ktm_subst sigma s1) (ktm_subst sigma t1)
  | KTmFst r => KTmFst (ktm_subst sigma r)
  | KTmSnd r => KTmSnd (ktm_subst sigma r)
  | KTmInl s1 s2 s0 => KTmInl s1 s2 (ktm_subst sigma s0)
  | KTmInr s1 s2 t0 => KTmInr s1 s2 (ktm_subst sigma t0)
  | KTmCase r u v =>
      KTmCase (ktm_subst sigma r) (ktm_subst (kup_tm sigma) u) (ktm_subst (kup_tm sigma) v)
  | KTmIn F t0 => KTmIn F (ktm_subst sigma t0)
  | KTmOut u => KTmOut (ktm_subst sigma u)
  | KTmMap G alphas v bs =>
      KTmMap G alphas (ktm_subst sigma v) (map (ktm_subst (kup_tm sigma)) bs)
  | KTmNorm t0 => KTmNorm (ktm_subst sigma t0)
  | KTmAdd m n => KTmAdd (ktm_subst sigma m) (ktm_subst sigma n)
  | KTmMul m n => KTmMul (ktm_subst sigma m) (ktm_subst sigma n)
  | KTmIter F sig u step b =>
      KTmIter F sig (ktm_subst sigma u) (ktm_subst (kup_tm sigma) step) (ktm_subst sigma b)
  end.

Definition ktm_subst0 (s t : ktm) : ktm := ktm_subst (kscons s KTmVar) t.

Definition KTmFF : ktm := KTmInl TyOne TyOne KTmUnit.
Definition KTmTT : ktm := KTmInr TyOne TyOne KTmUnit.
Definition bool_to_ktm (b : bool) : ktm := if b then KTmTT else KTmFF.

Definition kbnot (x : ktm) : ktm := KTmCase x KTmTT KTmFF.

Definition kfa_sum (a b cin : ktm) : ktm :=
  let b1 := ktm_shift b in
  let c2 := ktm_shift (ktm_shift cin) in
  let not_c2 := KTmCase c2 KTmTT KTmFF in
  KTmCase a
    (KTmCase b1 c2 not_c2)
    (KTmCase b1 not_c2 c2).

Definition kfa_carry (a b cin : ktm) : ktm :=
  let b1 := ktm_shift b in
  let c2 := ktm_shift (ktm_shift cin) in
  KTmCase a
    (KTmCase b1 KTmFF c2)
    (KTmCase b1 c2 KTmTT).

Definition kp_eq_sym (sig : ty) (s t : ktm) (p_eq : kproof) : kproof :=
  KP_EqE (KFmEq sig (KTmVar 0) (ktm_shift s)) p_eq (KP_EqI s).

Definition kp_eq_trans (sig : ty) (t1 t2 t3 : ktm) (p12 p23 : kproof) : kproof :=
  KP_EqE (KFmEq sig (ktm_shift t1) (KTmVar 0)) p23 p12.

Fixpoint eval_bool_kproof (fuel : nat) (t : ktm) : option (bool * kproof) :=
  match fuel with
  | 0 => None
  | S fuel' =>
      match t with
      | KTmInl TyOne TyOne KTmUnit => Some (false, KP_EqI KTmFF)
      | KTmInr TyOne TyOne KTmUnit => Some (true, KP_EqI KTmTT)
      | KTmCase scr u v =>
          match eval_bool_kproof fuel' scr with
          | Some (b_scr, pf_scr) =>
              let scr_val := bool_to_ktm b_scr in
              let lhs_sh := ktm_shift (KTmCase scr u v) in
              let rhs_hole := KTmCase (KTmVar 0) (ktm_ren (kup_ren S) u) (ktm_ren (kup_ren S) v) in
              let pf_congr := KP_EqE (KFmEq TyTwo lhs_sh rhs_hole) pf_scr (KP_EqI (KTmCase scr u v)) in
              if b_scr then
                let pf_beta := KP_Ax (KAx_D3_BetaR TyOne KTmUnit u v) in
                let v' := ktm_subst0 KTmUnit v in
                match eval_bool_kproof fuel' v' with
                | Some (b_res, pf_v) =>
                    let p1 := kp_eq_trans TyTwo (KTmCase scr u v) (KTmCase scr_val u v) v' pf_congr pf_beta in
                    Some (b_res, kp_eq_trans TyTwo (KTmCase scr u v) v' (bool_to_ktm b_res) p1 pf_v)
                | None => None
                end
              else
                let pf_beta := KP_Ax (KAx_D3_BetaL TyOne KTmUnit u v) in
                let u' := ktm_subst0 KTmUnit u in
                match eval_bool_kproof fuel' u' with
                | Some (b_res, pf_u) =>
                    let p1 := kp_eq_trans TyTwo (KTmCase scr u v) (KTmCase scr_val u v) u' pf_congr pf_beta in
                    Some (b_res, kp_eq_trans TyTwo (KTmCase scr u v) u' (bool_to_ktm b_res) p1 pf_u)
                | None => None
                end
          | None => None
          end
      | _ => None
      end
  end.

Definition prove_ground_bool_eq (lhs rhs : ktm) : kproof :=
  match eval_bool_kproof 64 lhs, eval_bool_kproof 64 rhs with
  | Some (b1, pf_l), Some (b2, pf_r) =>
      if Bool.eqb b1 b2 then
        kp_eq_trans TyTwo lhs (bool_to_ktm b1) rhs pf_l
          (kp_eq_sym TyTwo rhs (bool_to_ktm b2) pf_r)
      else KP_TopI
  | _, _ => KP_TopI
  end.

Fixpoint kabstract_var_at (d v : nat) (t : ktm) : ktm :=
  match t with
  | KTmVar x =>
      if x <? d then KTmVar x
      else if x =? d + v then KTmVar d
      else KTmVar (S x)
  | KTmAbsurd s u => KTmAbsurd s (kabstract_var_at d v u)
  | KTmUnit => KTmUnit
  | KTmPair a b => KTmPair (kabstract_var_at d v a) (kabstract_var_at d v b)
  | KTmFst a => KTmFst (kabstract_var_at d v a)
  | KTmSnd a => KTmSnd (kabstract_var_at d v a)
  | KTmInl s1 s2 a => KTmInl s1 s2 (kabstract_var_at d v a)
  | KTmInr s1 s2 a => KTmInr s1 s2 (kabstract_var_at d v a)
  | KTmCase a u b =>
      KTmCase (kabstract_var_at d v a) (kabstract_var_at (S d) v u) (kabstract_var_at (S d) v b)
  | KTmIn F a => KTmIn F (kabstract_var_at d v a)
  | KTmOut a => KTmOut (kabstract_var_at d v a)
  | KTmMap G alphas a bs =>
      KTmMap G alphas (kabstract_var_at d v a) (map (kabstract_var_at (S d) v) bs)
  | KTmNorm a => KTmNorm (kabstract_var_at d v a)
  | KTmAdd a b => KTmAdd (kabstract_var_at d v a) (kabstract_var_at d v b)
  | KTmMul a b => KTmMul (kabstract_var_at d v a) (kabstract_var_at d v b)
  | KTmIter F sig u step b =>
      KTmIter F sig (kabstract_var_at d v u) (kabstract_var_at (S d) v step) (kabstract_var_at d v b)
  end.

Fixpoint ksubst_var_at (d v : nat) (val t : ktm) : ktm :=
  match t with
  | KTmVar x =>
      if x <? d then KTmVar x
      else if x =? d + v then val
      else KTmVar x
  | KTmAbsurd s u => KTmAbsurd s (ksubst_var_at d v val u)
  | KTmUnit => KTmUnit
  | KTmPair a b => KTmPair (ksubst_var_at d v val a) (ksubst_var_at d v val b)
  | KTmFst a => KTmFst (ksubst_var_at d v val a)
  | KTmSnd a => KTmSnd (ksubst_var_at d v val a)
  | KTmInl s1 s2 a => KTmInl s1 s2 (ksubst_var_at d v val a)
  | KTmInr s1 s2 a => KTmInr s1 s2 (ksubst_var_at d v val a)
  | KTmCase a u b =>
      KTmCase (ksubst_var_at d v val a) (ksubst_var_at (S d) v val u) (ksubst_var_at (S d) v val b)
  | KTmIn F a => KTmIn F (ksubst_var_at d v val a)
  | KTmOut a => KTmOut (ksubst_var_at d v val a)
  | KTmMap G alphas a bs =>
      KTmMap G alphas (ksubst_var_at d v val a) (map (ksubst_var_at (S d) v val) bs)
  | KTmNorm a => KTmNorm (ksubst_var_at d v val a)
  | KTmAdd a b => KTmAdd (ksubst_var_at d v val a) (ksubst_var_at d v val b)
  | KTmMul a b => KTmMul (ksubst_var_at d v val a) (ksubst_var_at d v val b)
  | KTmIter F sig u step b =>
      KTmIter F sig (ksubst_var_at d v val u) (ksubst_var_at (S d) v val step) (ksubst_var_at d v val b)
  end.

Fixpoint prove_under_eqs (eqs : list (nat * nat * bool)) (lhs rhs : ktm) : kproof :=
  match eqs with
  | [] => prove_ground_bool_eq lhs rhs
  | (v, h, b) :: rest =>
      let val := bool_to_ktm b in
      let lhs' := ksubst_var_at 0 v val lhs in
      let rhs' := ksubst_var_at 0 v val rhs in
      let p_sub := prove_under_eqs rest lhs' rhs' in
      let p_eq_rev := kp_eq_sym TyTwo (KTmVar v) val (KP_Hyp h) in
      let phi := KFmEq TyTwo (kabstract_var_at 0 v lhs) (kabstract_var_at 0 v rhs) in
      KP_EqE phi p_eq_rev p_sub
  end.

Fixpoint prove_two_eq_vars (vars : list nat) (eqs : list (nat * nat * bool)) (lhs rhs : ktm) : kproof :=
  match vars with
  | [] => prove_under_eqs eqs lhs rhs
  | v :: rest =>
      let shift_eqs := map (fun '(x, h, b) => (x, S h, b)) eqs in
      KP_OrE (KP_Lemma 0 [KTmVar v])
        (prove_two_eq_vars rest ((v, 0, false) :: shift_eqs) lhs rhs)
        (prove_two_eq_vars rest ((v, 0, true)  :: shift_eqs) lhs rhs)
  end.

Definition prove_two_eq (vars : list nat) (lhs rhs : ktm) : kproof :=
  prove_two_eq_vars vars [] lhs rhs.

Definition p_two_exhaust : kproof :=
  let goal := KFmOr (KFmEq TyTwo (KTmVar 0) KTmFF) (KFmEq TyTwo (KTmVar 0) KTmTT) in
  let p_exh := KP_Ax (KAx_D3_Exhaust (KTmVar 0)) in
  let p_L_body :=
    let p_eq_inl := KP_AndE2 (KP_Hyp 0) in
    let p_unit := KP_Ax (KAx_D1_One (KTmVar 0)) in
    let p_eq_ff := KP_EqE (KFmEq TyTwo (KTmVar 2) (KTmInl TyOne TyOne (KTmVar 0))) p_unit p_eq_inl in
    KP_OrI1 p_eq_ff (KFmEq TyTwo (KTmVar 1) KTmTT) in
  let p_R_body :=
    let p_eq_inr := KP_AndE2 (KP_Hyp 0) in
    let p_unit := KP_Ax (KAx_D1_One (KTmVar 0)) in
    let p_eq_tt := KP_EqE (KFmEq TyTwo (KTmVar 2) (KTmInr TyOne TyOne (KTmVar 0))) p_unit p_eq_inr in
    KP_OrI2 (KFmEq TyTwo (KTmVar 1) KTmFF) p_eq_tt in
  KP_OrE p_exh
    (KP_ExistsE goal (KP_Hyp 0) p_L_body)
    (KP_ExistsE goal (KP_Hyp 0) p_R_body).

Definition entry_two_exhaust : kthm_entry :=
  {| kthm_ctx := [TyTwo];
     kthm_goal := KFmOr (KFmEq TyTwo (KTmVar 0) KTmFF) (KFmEq TyTwo (KTmVar 0) KTmTT);
     kthm_budget := Some __fp_ipv;
     kthm_proof := p_two_exhaust |}.

Definition entry_zero_cin : kthm_entry :=
  let l1 := kfa_sum (KTmVar 0) KTmFF KTmFF in
  let r1 := KTmVar 0 in
  let l2 := kfa_carry (KTmVar 0) KTmFF KTmFF in
  let r2 := KTmFF in
  {| kthm_ctx := [TyTwo];
     kthm_goal := KFmAnd (KFmEq TyTwo l1 r1) (KFmEq TyTwo l2 r2);
     kthm_budget := Some __fp_ipv;
     kthm_proof := KP_AndI (prove_two_eq [0] l1 r1) (prove_two_eq [0] l2 r2) |}.

Definition entry_all_tt : kthm_entry :=
  let l1 := kfa_sum KTmTT KTmTT KTmTT in
  let r1 := KTmTT in
  let l2 := kfa_carry KTmTT KTmTT KTmTT in
  let r2 := KTmTT in
  {| kthm_ctx := [];
     kthm_goal := KFmAnd (KFmEq TyTwo l1 r1) (KFmEq TyTwo l2 r2);
     kthm_budget := Some __fp_ipv;
     kthm_proof := KP_AndI (prove_two_eq [] l1 r1) (prove_two_eq [] l2 r2) |}.

Definition entry_comm_ab : kthm_entry :=
  let l1 := kfa_sum (KTmVar 0) (KTmVar 1) (KTmVar 2) in
  let r1 := kfa_sum (KTmVar 1) (KTmVar 0) (KTmVar 2) in
  let l2 := kfa_carry (KTmVar 0) (KTmVar 1) (KTmVar 2) in
  let r2 := kfa_carry (KTmVar 1) (KTmVar 0) (KTmVar 2) in
  {| kthm_ctx := [TyTwo; TyTwo; TyTwo];
     kthm_goal := KFmAnd (KFmEq TyTwo l1 r1) (KFmEq TyTwo l2 r2);
     kthm_budget := Some __fp_ipv;
     kthm_proof := KP_AndI (prove_two_eq [0; 1; 2] l1 r1) (prove_two_eq [0; 1; 2] l2 r2) |}.

Definition entry_self_carry : kthm_entry :=
  let l1 := kfa_sum (KTmVar 0) (KTmVar 0) (KTmVar 1) in
  let r1 := KTmVar 1 in
  let l2 := kfa_carry (KTmVar 0) (KTmVar 0) (KTmVar 1) in
  let r2 := KTmVar 0 in
  {| kthm_ctx := [TyTwo; TyTwo];
     kthm_goal := KFmAnd (KFmEq TyTwo l1 r1) (KFmEq TyTwo l2 r2);
     kthm_budget := Some __fp_ipv;
     kthm_proof := KP_AndI (prove_two_eq [0; 1] l1 r1) (prove_two_eq [0; 1] l2 r2) |}.

Definition entry_invert_all : kthm_entry :=
  let l1 := kfa_sum (kbnot (KTmVar 0)) (kbnot (KTmVar 1)) (kbnot (KTmVar 2)) in
  let r1 := kbnot (kfa_sum (KTmVar 0) (KTmVar 1) (KTmVar 2)) in
  let l2 := kfa_carry (kbnot (KTmVar 0)) (kbnot (KTmVar 1)) (kbnot (KTmVar 2)) in
  let r2 := kbnot (kfa_carry (KTmVar 0) (KTmVar 1) (KTmVar 2)) in
  {| kthm_ctx := [TyTwo; TyTwo; TyTwo];
     kthm_goal := KFmAnd (KFmEq TyTwo l1 r1) (KFmEq TyTwo l2 r2);
     kthm_budget := Some __fp_ipv;
     kthm_proof := KP_AndI (prove_two_eq [0; 1; 2] l1 r1) (prove_two_eq [0; 1; 2] l2 r2) |}.

Definition solution_module : list kthm_entry :=
  [ entry_two_exhaust;
    entry_zero_cin;
    entry_all_tt;
    entry_comm_ab;
    entry_self_carry;
    entry_invert_all ].

Lemma solution_module_valid : module_valid solution_module.
Proof.
  apply check_module_sound.
  vm_compute. reflexivity.
Qed.

Lemma fa_zero_cin : fp_prv __fp_ipv [TyTwo]
  (FmAnd (FmEq TyTwo (fa_sum (TmVar 0) TmFF TmFF) (TmVar 0))
         (FmEq TyTwo (fa_carry (TmVar 0) TmFF TmFF) TmFF)).
Proof.
  assert (Heq : erase_kfm (kthm_goal entry_zero_cin) =
    FmAnd (FmEq TyTwo (fa_sum (TmVar 0) TmFF TmFF) (TmVar 0))
          (FmEq TyTwo (fa_carry (TmVar 0) TmFF TmFF) TmFF)) by (vm_compute; reflexivity).
  rewrite <- Heq.
  exact (proj1 (proj2 solution_module_valid)).
Qed.

Lemma fa_all_tt : fp_prv __fp_ipv []
  (FmAnd (FmEq TyTwo (fa_sum TmTT TmTT TmTT) TmTT)
         (FmEq TyTwo (fa_carry TmTT TmTT TmTT) TmTT)).
Proof.
  assert (Heq : erase_kfm (kthm_goal entry_all_tt) =
    FmAnd (FmEq TyTwo (fa_sum TmTT TmTT TmTT) TmTT)
          (FmEq TyTwo (fa_carry TmTT TmTT TmTT) TmTT)) by (vm_compute; reflexivity).
  rewrite <- Heq.
  exact (proj1 (proj2 (proj2 solution_module_valid))).
Qed.

Lemma fa_comm_ab : fp_prv __fp_ipv [TyTwo; TyTwo; TyTwo]
  (FmAnd (FmEq TyTwo (fa_sum (TmVar 0) (TmVar 1) (TmVar 2)) (fa_sum (TmVar 1) (TmVar 0) (TmVar 2)))
         (FmEq TyTwo (fa_carry (TmVar 0) (TmVar 1) (TmVar 2)) (fa_carry (TmVar 1) (TmVar 0) (TmVar 2)))).
Proof.
  assert (Heq : erase_kfm (kthm_goal entry_comm_ab) =
    FmAnd (FmEq TyTwo (fa_sum (TmVar 0) (TmVar 1) (TmVar 2)) (fa_sum (TmVar 1) (TmVar 0) (TmVar 2)))
          (FmEq TyTwo (fa_carry (TmVar 0) (TmVar 1) (TmVar 2)) (fa_carry (TmVar 1) (TmVar 0) (TmVar 2)))) by (vm_compute; reflexivity).
  rewrite <- Heq.
  exact (proj1 (proj2 (proj2 (proj2 solution_module_valid)))).
Qed.

Lemma fa_self_carry : fp_prv __fp_ipv [TyTwo; TyTwo]
  (FmAnd (FmEq TyTwo (fa_sum (TmVar 0) (TmVar 0) (TmVar 1)) (TmVar 1))
         (FmEq TyTwo (fa_carry (TmVar 0) (TmVar 0) (TmVar 1)) (TmVar 0))).
Proof.
  assert (Heq : erase_kfm (kthm_goal entry_self_carry) =
    FmAnd (FmEq TyTwo (fa_sum (TmVar 0) (TmVar 0) (TmVar 1)) (TmVar 1))
          (FmEq TyTwo (fa_carry (TmVar 0) (TmVar 0) (TmVar 1)) (TmVar 0))) by (vm_compute; reflexivity).
  rewrite <- Heq.
  exact (proj1 (proj2 (proj2 (proj2 (proj2 solution_module_valid))))).
Qed.

Lemma fa_invert_all : fp_prv __fp_ipv [TyTwo; TyTwo; TyTwo]
  (FmAnd (FmEq TyTwo (fa_sum (__bnot (TmVar 0)) (__bnot (TmVar 1)) (__bnot (TmVar 2))) (__bnot (fa_sum (TmVar 0) (TmVar 1) (TmVar 2))))
         (FmEq TyTwo (fa_carry (__bnot (TmVar 0)) (__bnot (TmVar 1)) (__bnot (TmVar 2))) (__bnot (fa_carry (TmVar 0) (TmVar 1) (TmVar 2))))).
Proof.
  assert (Heq : erase_kfm (kthm_goal entry_invert_all) =
    FmAnd (FmEq TyTwo (fa_sum (__bnot (TmVar 0)) (__bnot (TmVar 1)) (__bnot (TmVar 2))) (__bnot (fa_sum (TmVar 0) (TmVar 1) (TmVar 2))))
          (FmEq TyTwo (fa_carry (__bnot (TmVar 0)) (__bnot (TmVar 1)) (__bnot (TmVar 2))) (__bnot (fa_carry (TmVar 0) (TmVar 1) (TmVar 2))))) by (vm_compute; reflexivity).
  rewrite <- Heq.
  exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 solution_module_valid)))))).
Qed.
