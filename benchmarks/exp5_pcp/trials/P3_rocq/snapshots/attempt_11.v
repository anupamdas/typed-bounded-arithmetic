From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

(* ========================================================================= *)
(* 1. Specification Footprints, Types, and Object-Level Macros               *)
(* ========================================================================= *)

Definition __fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).
Definition __beq  (a b : tm) : tm := TmCase a (tm_shift (__bnot b)) (tm_shift b).

Definition __list_head (elt : ty) (dflt xs : tm) : tm :=
  TmCase (TmOut xs) (tm_shift dflt) (TmFst (TmVar 0)).
Definition __list_tail (elt : ty) (xs : tm) : tm :=
  TmCase (TmOut xs) (TmNil elt) (TmSnd (TmVar 0)).
Definition __list_drop (elt : ty) (xs k : tm) : tm :=
  TmIter FN1 (TyList elt) k
    (TmCase (TmVar 0) (tm_shift (tm_shift xs)) (__list_tail elt (TmVar 0)))
    xs.
Definition __list_nth (elt : ty) (dflt xs idx : tm) : tm :=
  __list_head elt dflt (__list_drop elt xs idx).
Definition __w2_nth (w idx : tm) : tm := __list_nth TyTwo TmFF w idx.

Definition TySym4 : ty := TyProd TyTwo TyTwo.
Definition TyWH4 : ty := TyProd (TyProd TyTwo TyTwo) (TyProd TyTwo TyTwo).
Definition TyAssign4 : ty := TyList TySym4.
Definition TyProofWH : ty := TyList TyWH4.
Definition TyCon2_4 : ty := TyProd (TyProd TyN1 TyN1) TySym4.
Definition TyCSP2_4 : ty := TyList TyCon2_4.

Definition __sym4_nth (u idx : tm) : tm := __list_nth TySym4 (TmPair TmFF TmFF) u idx.
Definition __wh4_nth (p idx : tm) : tm := __list_nth TyWH4 (TmPair (TmPair TmFF TmFF) (TmPair TmFF TmFF)) p idx.
Definition __wh_encode (a : tm) : tm :=
  TmPair (TmPair TmFF (TmSnd a)) (TmPair (TmFst a) (__bxor (TmFst a) (TmSnd a))).
Definition __wh_decode (t : tm) : tm := TmPair (TmFst (TmSnd t)) (TmSnd (TmFst t)).
Definition __wh_is_linear (t : tm) : tm :=
  __band (__beq (TmFst (TmFst t)) TmFF)
         (__beq (__bxor (TmFst (TmSnd t)) (TmSnd (TmFst t))) (TmSnd (TmSnd t))).
Definition __wh4_eq (a b : tm) : tm :=
  __band (__band (__beq (TmFst (TmFst a)) (TmFst (TmFst b))) (__beq (TmSnd (TmFst a)) (TmSnd (TmFst b))))
         (__band (__beq (TmFst (TmSnd a)) (TmFst (TmSnd b))) (__beq (TmSnd (TmSnd a)) (TmSnd (TmSnd b)))).
Definition __eval_con2_4_vals (a b d : tm) : tm :=
  __band (__beq (__bxor (TmFst a) (TmFst b)) (TmFst d)) (__beq (__bxor (TmSnd a) (TmSnd b)) (TmSnd d)).
Definition __chk_blr0_i (p c : tm) : tm :=
  __beq (TmFst (TmFst (__wh4_nth p (TmFst (TmFst c))))) TmFF.
Definition __chk_blr1_i (p c : tm) : tm :=
  __beq (__bxor (TmFst (TmSnd (__wh4_nth p (TmFst (TmFst c))))) (TmSnd (TmFst (__wh4_nth p (TmFst (TmFst c))))))
        (TmSnd (TmSnd (__wh4_nth p (TmFst (TmFst c))))).
Definition __chk_blr0_j (p c : tm) : tm :=
  __beq (TmFst (TmFst (__wh4_nth p (TmSnd (TmFst c))))) TmFF.
Definition __chk_blr1_j (p c : tm) : tm :=
  __beq (__bxor (TmFst (TmSnd (__wh4_nth p (TmSnd (TmFst c))))) (TmSnd (TmFst (__wh4_nth p (TmSnd (TmFst c))))))
        (TmSnd (TmSnd (__wh4_nth p (TmSnd (TmFst c))))).
Definition __chk_xor_e1 (p c : tm) : tm :=
  __beq (__bxor (TmFst (TmSnd (__wh4_nth p (TmFst (TmFst c))))) (TmFst (TmSnd (__wh4_nth p (TmSnd (TmFst c))))))
        (TmFst (TmSnd c)).
Definition __chk_xor_e12 (p c : tm) : tm :=
  __beq (__bxor (TmSnd (TmSnd (__wh4_nth p (TmFst (TmFst c))))) (TmSnd (TmSnd (__wh4_nth p (TmSnd (TmFst c))))))
        (__bxor (TmFst (TmSnd c)) (TmSnd (TmSnd c))).

Definition eval_2csp4_at (cap u phi : tm) : tm :=
  TmIter (FList TyCon2_4) TyW2 phi
    (TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo
        (__eval_con2_4_vals (__sym4_nth (tm_shift (tm_shift u)) (TmFst (TmFst (TmFst (TmVar 0)))))
                            (__sym4_nth (tm_shift (tm_shift u)) (TmSnd (TmFst (TmFst (TmVar 0)))))
                            (TmSnd (TmFst (TmVar 0))))
        (TmSnd (TmVar 0))))
    cap.
Definition eval_2csp4 (u phi : tm) : tm := eval_2csp4_at (TmNorm phi) u phi.

Definition eval_2csp4_dec_at (cap p phi : tm) : tm :=
  TmIter (FList TyCon2_4) TyW2 phi
    (TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo
        (__eval_con2_4_vals (__wh_decode (__wh4_nth (tm_shift (tm_shift p)) (TmFst (TmFst (TmFst (TmVar 0))))))
                            (__wh_decode (__wh4_nth (tm_shift (tm_shift p)) (TmSnd (TmFst (TmFst (TmVar 0))))))
                            (TmSnd (TmFst (TmVar 0))))
        (TmSnd (TmVar 0))))
    cap.
Definition eval_2csp4_dec (p phi : tm) : tm := eval_2csp4_dec_at (TmNorm phi) p phi.

Definition alpha_red_at (cap p phi : tm) : tm :=
  TmIter (FList TyCon2_4) TyW2 phi
    (TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo (__chk_blr0_i (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
        (TmCons TyTwo (__chk_blr1_i (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
          (TmCons TyTwo (__chk_blr0_j (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
            (TmCons TyTwo (__chk_blr1_j (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
              (TmCons TyTwo (__chk_xor_e1 (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
                (TmCons TyTwo (__chk_xor_e12 (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
                  (TmSnd (TmVar 0)))))))))
    cap.
Definition alpha_red (p phi : tm) : tm := alpha_red_at (TmAdd (TmNorm phi) (TmNorm phi)) p phi.

Definition wh_consistent (u p phi : tm) : tm :=
  TmIter (FList TyCon2_4) TyTwo phi
    (TmCase (TmVar 0) TmTT
      (__band
        (__band (__wh4_eq (__wh4_nth (tm_shift (tm_shift p)) (TmFst (TmFst (TmFst (TmVar 0)))))
                          (__wh_encode (__sym4_nth (tm_shift (tm_shift u)) (TmFst (TmFst (TmFst (TmVar 0)))))))
                (__wh4_eq (__wh4_nth (tm_shift (tm_shift p)) (TmSnd (TmFst (TmFst (TmVar 0)))))
                          (__wh_encode (__sym4_nth (tm_shift (tm_shift u)) (TmSnd (TmFst (TmFst (TmVar 0))))))))
        (TmSnd (TmVar 0))))
    TmTT.

Definition w2_len (w : tm) : tm := TmListLen TyTwo w.

Definition __count_ff_step : tm :=
  TmCase (TmVar 0) TmZeroN1
    (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))).

Definition __count_ff_at (b w : tm) : tm :=
  TmIter (FList TyTwo) TyN1 w __count_ff_step b.

Definition count_ff (w : tm) : tm := __count_ff_at w w.

(* ========================================================================= *)
(* 2. Typing, Substitution, Renaming, and Well-Formedness Infrastructure     *)
(* ========================================================================= *)

Fixpoint __iter_succ (k : nat) (t : tm) : tm :=
  match k with
  | 0 => t
  | S k' => TmSucc (__iter_succ k' t)
  end.

Local Ltac solve_closed :=
  first [ assumption
        | reflexivity
        | match goal with
          | |- is_closed (TyList _) = true => apply is_closed_TyList; solve_closed
          | |- is_closed (TyProd _ _) = true => apply is_closed_Prod; [solve_closed | solve_closed]
          | |- is_closed (TySum _ _) = true => apply is_closed_Sum; [solve_closed | solve_closed]
          | |- is_closed (unfold_mu _) = true => apply is_closed_unfold_mu; solve_closed
          | |- is_closed ?s = true => is_var s; progress unfold s; solve_closed
          end ].

Local Ltac solve_ctx :=
  match goal with
  | H : wf_ctx ?G = true |- wf_ctx ?G = true => exact H
  | |- wf_ctx [] = true => reflexivity
  | |- wf_ctx (_ :: _) = true => apply wf_ctx_cons; [solve_closed | solve_ctx]
  | |- wf_ctx ?G = true => is_var G; progress unfold G; solve_ctx
  | |- _ =>
      unfold wf_ctx, is_closed in *; simpl in *;
      repeat match goal with
      | H : wf_ty _ _ = true |- _ => rewrite H
      | H : forallb _ _ = true |- _ => rewrite H
      end;
      try reflexivity
  end.

Local Lemma ht_FF : forall G, wf_ctx G = true -> has_type G TmFF TyTwo.
Proof. intros G Hctx; apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]. Qed.

Local Lemma ht_TT : forall G, wf_ctx G = true -> has_type G TmTT TyTwo.
Proof. intros G Hctx; apply T_Inr; [reflexivity | apply T_Unit; exact Hctx]. Qed.

Local Lemma ht_Nat : forall k G, wf_ctx G = true -> has_type G (TmNat k) TyN1.
Proof.
  induction k as [|k' IH]; intros G Hctx; simpl.
  - apply has_type_ZeroN1; exact Hctx.
  - apply has_type_Succ, IH; exact Hctx.
Qed.

Local Lemma ht_iter_succ : forall k G t, has_type G t TyN1 -> has_type G (__iter_succ k t) TyN1.
Proof.
  induction k as [|k' IH]; intros G t Ht; simpl; [exact Ht | apply has_type_Succ, IH, Ht].
Qed.

Local Lemma tm_ren_FF : forall xi, tm_ren xi TmFF = TmFF.
Proof. reflexivity. Qed.

Local Lemma tm_ren_TT : forall xi, tm_ren xi TmTT = TmTT.
Proof. reflexivity. Qed.

Local Lemma tm_subst_FF : forall sub, tm_subst sub TmFF = TmFF.
Proof. reflexivity. Qed.

Local Lemma tm_subst_TT : forall sub, tm_subst sub TmTT = TmTT.
Proof. reflexivity. Qed.

Local Lemma tm_ren_ZeroN1 : forall xi, tm_ren xi TmZeroN1 = TmZeroN1.
Proof. reflexivity. Qed.

Local Lemma tm_subst_ZeroN1 : forall sub, tm_subst sub TmZeroN1 = TmZeroN1.
Proof. reflexivity. Qed.

Local Lemma tm_ren_Succ : forall xi t, tm_ren xi (TmSucc t) = TmSucc (tm_ren xi t).
Proof. reflexivity. Qed.

Local Lemma tm_subst_Succ : forall sub t, tm_subst sub (TmSucc t) = TmSucc (tm_subst sub t).
Proof. reflexivity. Qed.

Local Lemma tm_ren_Nat : forall xi k, tm_ren xi (TmNat k) = TmNat k.
Proof. induction k; simpl; [reflexivity | rewrite IHk; reflexivity]. Qed.

Local Lemma tm_subst_Nat : forall sub k, tm_subst sub (TmNat k) = TmNat k.
Proof. induction k; simpl; [reflexivity | rewrite IHk; reflexivity]. Qed.

Local Lemma tm_ren_iter_succ : forall xi k t, tm_ren xi (__iter_succ k t) = __iter_succ k (tm_ren xi t).
Proof. induction k; intros; simpl; [reflexivity | rewrite IHk; reflexivity]. Qed.

Local Lemma tm_subst_iter_succ : forall sub k t, tm_subst sub (__iter_succ k t) = __iter_succ k (tm_subst sub t).
Proof. induction k; intros; simpl; [reflexivity | rewrite IHk; reflexivity]. Qed.

Local Lemma tm_ren_Nil : forall xi tau, tm_ren xi (TmNil tau) = TmNil tau.
Proof. reflexivity. Qed.

Local Lemma tm_subst_Nil : forall sub tau, tm_subst sub (TmNil tau) = TmNil tau.
Proof. reflexivity. Qed.

Local Lemma tm_ren_Cons : forall xi tau h t, tm_ren xi (TmCons tau h t) = TmCons tau (tm_ren xi h) (tm_ren xi t).
Proof. reflexivity. Qed.

Local Lemma tm_subst_Cons : forall sub tau h t, tm_subst sub (TmCons tau h t) = TmCons tau (tm_subst sub h) (tm_subst sub t).
Proof. reflexivity. Qed.

Local Lemma ht_bnot : forall G x, has_type G x TyTwo -> has_type G (__bnot x) TyTwo.
Proof.
  intros G x Hx; pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  unfold __bnot; eapply T_Case; [exact Hx | apply ht_TT; solve_ctx | apply ht_FF; solve_ctx].
Qed.

Local Lemma tm_ren_bnot : forall xi x, tm_ren xi (__bnot x) = __bnot (tm_ren xi x).
Proof. reflexivity. Qed.

Local Lemma tm_subst_bnot : forall sub x, tm_subst sub (__bnot x) = __bnot (tm_subst sub x).
Proof. reflexivity. Qed.

Local Opaque __bnot.

Local Lemma ht_band : forall G a b, has_type G a TyTwo -> has_type G b TyTwo -> has_type G (__band a b) TyTwo.
Proof.
  intros G a b Ha Hb; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  unfold __band; eapply T_Case; [exact Ha | apply ht_FF; solve_ctx | apply has_type_weaken; [reflexivity | exact Hb]].
Qed.

Local Lemma tm_ren_band : forall xi a b, tm_ren xi (__band a b) = __band (tm_ren xi a) (tm_ren xi b).
Proof. intros; unfold __band; simpl; rewrite up_ren_tm_shift; reflexivity. Qed.

Local Lemma tm_subst_band : forall sub a b, tm_subst sub (__band a b) = __band (tm_subst sub a) (tm_subst sub b).
Proof. intros; unfold __band; simpl; rewrite up_tm_tm_shift; reflexivity. Qed.

Local Opaque __band.

Local Lemma ht_bor : forall G a b, has_type G a TyTwo -> has_type G b TyTwo -> has_type G (__bor a b) TyTwo.
Proof.
  intros G a b Ha Hb; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  unfold __bor; eapply T_Case; [exact Ha | apply has_type_weaken; [reflexivity | exact Hb] | apply ht_TT; solve_ctx].
Qed.

Local Lemma tm_ren_bor : forall xi a b, tm_ren xi (__bor a b) = __bor (tm_ren xi a) (tm_ren xi b).
Proof. intros; unfold __bor; simpl; rewrite up_ren_tm_shift; reflexivity. Qed.

Local Lemma tm_subst_bor : forall sub a b, tm_subst sub (__bor a b) = __bor (tm_subst sub a) (tm_subst sub b).
Proof. intros; unfold __bor; simpl; rewrite up_tm_tm_shift; reflexivity. Qed.

Local Opaque __bor.

Local Lemma ht_bxor : forall G a b, has_type G a TyTwo -> has_type G b TyTwo -> has_type G (__bxor a b) TyTwo.
Proof.
  intros G a b Ha Hb; unfold __bxor; eapply T_Case;
    [exact Ha | apply has_type_weaken; [reflexivity | exact Hb] | apply has_type_weaken; [reflexivity | apply ht_bnot, Hb]].
Qed.

Local Lemma tm_ren_bxor : forall xi a b, tm_ren xi (__bxor a b) = __bxor (tm_ren xi a) (tm_ren xi b).
Proof. intros; unfold __bxor; cbn [tm_ren]; rewrite !up_ren_tm_shift, tm_ren_bnot; reflexivity. Qed.

Local Lemma tm_subst_bxor : forall sub a b, tm_subst sub (__bxor a b) = __bxor (tm_subst sub a) (tm_subst sub b).
Proof. intros; unfold __bxor; cbn [tm_subst]; rewrite !up_tm_tm_shift, tm_subst_bnot; reflexivity. Qed.

Local Opaque __bxor.

Local Lemma ht_beq : forall G a b, has_type G a TyTwo -> has_type G b TyTwo -> has_type G (__beq a b) TyTwo.
Proof.
  intros G a b Ha Hb; unfold __beq; eapply T_Case;
    [exact Ha | apply has_type_weaken; [reflexivity | apply ht_bnot, Hb] | apply has_type_weaken; [reflexivity | exact Hb]].
Qed.

Local Lemma tm_ren_beq : forall xi a b, tm_ren xi (__beq a b) = __beq (tm_ren xi a) (tm_ren xi b).
Proof. intros; unfold __beq; cbn [tm_ren]; rewrite !up_ren_tm_shift, tm_ren_bnot; reflexivity. Qed.

Local Lemma tm_subst_beq : forall sub a b, tm_subst sub (__beq a b) = __beq (tm_subst sub a) (tm_subst sub b).
Proof. intros; unfold __beq; cbn [tm_subst]; rewrite !up_tm_tm_shift, tm_subst_bnot; reflexivity. Qed.

Local Opaque __beq.

Local Lemma ht_list_head : forall G elt dflt xs,
  is_closed elt = true ->
  has_type G dflt elt ->
  has_type G xs (TyList elt) ->
  has_type G (__list_head elt dflt xs) elt.
Proof.
  intros G elt dflt xs Helt Hd Hxs.
  pose proof (has_type_wf_ctx _ _ _ Hd) as Hctx.
  pose proof (is_closed_TyList elt Helt) as HcL.
  pose proof (is_closed_Prod elt (TyList elt) Helt HcL) as HcP.
  unfold __list_head.
  eapply T_Case with (sigma := TyOne) (tau := TyProd elt (TyList elt)).
  - rewrite <- unfold_mu_FList; exact (T_Out G (FList elt) xs Hxs).
  - apply has_type_weaken; [reflexivity | exact Hd].
  - eapply T_Fst; apply T_Var; [solve_ctx | reflexivity].
Qed.

Local Lemma tm_ren_list_head : forall xi elt dflt xs,
  tm_ren xi (__list_head elt dflt xs) = __list_head elt (tm_ren xi dflt) (tm_ren xi xs).
Proof. intros; unfold __list_head; simpl; rewrite up_ren_tm_shift; reflexivity. Qed.

Local Lemma tm_subst_list_head : forall sub elt dflt xs,
  tm_subst sub (__list_head elt dflt xs) = __list_head elt (tm_subst sub dflt) (tm_subst sub xs).
Proof. intros; unfold __list_head; simpl; rewrite up_tm_tm_shift; reflexivity. Qed.

Local Opaque __list_head.

Local Lemma ht_list_tail : forall G elt xs,
  is_closed elt = true ->
  has_type G xs (TyList elt) ->
  has_type G (__list_tail elt xs) (TyList elt).
Proof.
  intros G elt xs Helt Hxs.
  pose proof (has_type_wf_ctx _ _ _ Hxs) as Hctx.
  pose proof (is_closed_TyList elt Helt) as HcL.
  pose proof (is_closed_Prod elt (TyList elt) Helt HcL) as HcP.
  unfold __list_tail.
  eapply T_Case with (sigma := TyOne) (tau := TyProd elt (TyList elt)).
  - rewrite <- unfold_mu_FList; exact (T_Out G (FList elt) xs Hxs).
  - apply has_type_Nil; [exact Helt | solve_ctx].
  - eapply T_Snd; apply T_Var; [solve_ctx | reflexivity].
Qed.

Local Lemma tm_ren_list_tail : forall xi elt xs,
  tm_ren xi (__list_tail elt xs) = __list_tail elt (tm_ren xi xs).
Proof. reflexivity. Qed.

Local Lemma tm_subst_list_tail : forall sub elt xs,
  tm_subst sub (__list_tail elt xs) = __list_tail elt (tm_subst sub xs).
Proof. reflexivity. Qed.

Local Opaque __list_tail.

Local Lemma ht_list_drop : forall G elt xs k,
  is_closed elt = true ->
  has_type G xs (TyList elt) ->
  has_type G k TyN1 ->
  has_type G (__list_drop elt xs k) (TyList elt).
Proof.
  intros G elt xs k Helt Hxs Hk.
  pose proof (has_type_wf_ctx _ _ _ Hxs) as Hctx.
  pose proof (is_closed_TyList elt Helt) as HcL.
  assert (HcSum : is_closed (TySum TyOne (TyList elt)) = true) by (apply is_closed_Sum; [reflexivity | exact HcL]).
  unfold __list_drop.
  eapply T_Iter; [exact HcL | exact Hk | | exact Hxs].
  change (ty_subst0 (TyList elt) FN1) with (TySum TyOne (TyList elt)).
  eapply T_Case with (sigma := TyOne) (tau := TyList elt).
  - apply T_Var; [solve_ctx | reflexivity].
  - apply has_type_weaken; [reflexivity | apply has_type_weaken; [exact HcSum | exact Hxs]].
  - apply ht_list_tail; [exact Helt | apply T_Var; [solve_ctx | reflexivity]].
Qed.

Local Lemma tm_ren_list_drop : forall xi elt xs k,
  tm_ren xi (__list_drop elt xs k) = __list_drop elt (tm_ren xi xs) (tm_ren xi k).
Proof.
  intros; unfold __list_drop; cbn [tm_ren]; rewrite !up_ren_tm_shift, tm_ren_list_tail; reflexivity.
Qed.

Local Lemma tm_subst_list_drop : forall sub elt xs k,
  tm_subst sub (__list_drop elt xs k) = __list_drop elt (tm_subst sub xs) (tm_subst sub k).
Proof.
  intros; unfold __list_drop; cbn [tm_subst]; rewrite !up_tm_tm_shift, tm_subst_list_tail; reflexivity.
Qed.

Local Opaque __list_drop.

Local Lemma ht_list_nth : forall G elt dflt xs idx,
  is_closed elt = true ->
  has_type G dflt elt ->
  has_type G xs (TyList elt) ->
  has_type G idx TyN1 ->
  has_type G (__list_nth elt dflt xs idx) elt.
Proof.
  intros G elt dflt xs idx Helt Hd Hxs Hidx.
  apply ht_list_head; [exact Helt | exact Hd | apply ht_list_drop; assumption].
Qed.

Local Lemma tm_ren_list_nth : forall xi elt dflt xs idx,
  tm_ren xi (__list_nth elt dflt xs idx) = __list_nth elt (tm_ren xi dflt) (tm_ren xi xs) (tm_ren xi idx).
Proof.
  intros; unfold __list_nth; rewrite tm_ren_list_head, tm_ren_list_drop; reflexivity.
Qed.

Local Lemma tm_subst_list_nth : forall sub elt dflt xs idx,
  tm_subst sub (__list_nth elt dflt xs idx) = __list_nth elt (tm_subst sub dflt) (tm_subst sub xs) (tm_subst sub idx).
Proof.
  intros; unfold __list_nth; rewrite tm_subst_list_head, tm_subst_list_drop; reflexivity.
Qed.

Local Opaque __list_nth __w2_nth.

Local Lemma ht_sym4_nth : forall G u idx,
  has_type G u TyAssign4 -> has_type G idx TyN1 -> has_type G (__sym4_nth u idx) TySym4.
Proof.
  intros G u idx Hu Hidx; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  apply ht_list_nth; [reflexivity | apply T_Pair; apply ht_FF; exact Hctx | exact Hu | exact Hidx].
Qed.

Local Lemma tm_ren_sym4_nth : forall xi u idx,
  tm_ren xi (__sym4_nth u idx) = __sym4_nth (tm_ren xi u) (tm_ren xi idx).
Proof. intros; unfold __sym4_nth; rewrite tm_ren_list_nth; reflexivity. Qed.

Local Lemma tm_subst_sym4_nth : forall sub u idx,
  tm_subst sub (__sym4_nth u idx) = __sym4_nth (tm_subst sub u) (tm_subst sub idx).
Proof. intros; unfold __sym4_nth; rewrite tm_subst_list_nth; reflexivity. Qed.

Local Opaque __sym4_nth.

Local Lemma ht_wh4_nth : forall G p idx,
  has_type G p TyProofWH -> has_type G idx TyN1 -> has_type G (__wh4_nth p idx) TyWH4.
Proof.
  intros G p idx Hp Hidx; pose proof (has_type_wf_ctx _ _ _ Hp) as Hctx.
  apply ht_list_nth; [reflexivity | repeat apply T_Pair; apply ht_FF; exact Hctx | exact Hp | exact Hidx].
Qed.

Local Lemma tm_ren_wh4_nth : forall xi p idx,
  tm_ren xi (__wh4_nth p idx) = __wh4_nth (tm_ren xi p) (tm_ren xi idx).
Proof. intros; unfold __wh4_nth; rewrite tm_ren_list_nth; reflexivity. Qed.

Local Lemma tm_subst_wh4_nth : forall sub p idx,
  tm_subst sub (__wh4_nth p idx) = __wh4_nth (tm_subst sub p) (tm_subst sub idx).
Proof. intros; unfold __wh4_nth; rewrite tm_subst_list_nth; reflexivity. Qed.

Local Opaque __wh4_nth.

Local Lemma ht_wh_encode : forall G a,
  has_type G a TySym4 -> has_type G (__wh_encode a) TyWH4.
Proof.
  intros G a Ha; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  unfold __wh_encode.
  apply T_Pair; [apply T_Pair; [apply ht_FF; exact Hctx | eapply T_Snd; exact Ha] |].
  apply T_Pair; [eapply T_Fst; exact Ha | apply ht_bxor; [eapply T_Fst | eapply T_Snd]; exact Ha].
Qed.

Local Lemma tm_ren_wh_encode : forall xi a,
  tm_ren xi (__wh_encode a) = __wh_encode (tm_ren xi a).
Proof. intros; unfold __wh_encode; cbn [tm_ren]; rewrite tm_ren_bxor; reflexivity. Qed.

Local Lemma tm_subst_wh_encode : forall sub a,
  tm_subst sub (__wh_encode a) = __wh_encode (tm_subst sub a).
Proof. intros; unfold __wh_encode; cbn [tm_subst]; rewrite tm_subst_bxor; reflexivity. Qed.

Local Opaque __wh_encode.

Local Lemma ht_wh_decode : forall G t,
  has_type G t TyWH4 -> has_type G (__wh_decode t) TySym4.
Proof.
  intros G t Ht; unfold __wh_decode; apply T_Pair;
    [eapply T_Fst; eapply T_Snd; exact Ht | eapply T_Snd; eapply T_Fst; exact Ht].
Qed.

Local Lemma tm_ren_wh_decode : forall xi t,
  tm_ren xi (__wh_decode t) = __wh_decode (tm_ren xi t).
Proof. reflexivity. Qed.

Local Lemma tm_subst_wh_decode : forall sub t,
  tm_subst sub (__wh_decode t) = __wh_decode (tm_subst sub t).
Proof. reflexivity. Qed.

Local Opaque __wh_decode.

Local Lemma ht_wh_is_linear : forall G t,
  has_type G t TyWH4 -> has_type G (__wh_is_linear t) TyTwo.
Proof.
  intros G t Ht; pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  unfold __wh_is_linear; apply ht_band.
  - apply ht_beq; [eapply T_Fst; eapply T_Fst; exact Ht | apply ht_FF; exact Hctx].
  - apply ht_beq; [apply ht_bxor; [eapply T_Fst; eapply T_Snd | eapply T_Snd; eapply T_Fst]; exact Ht | eapply T_Snd; eapply T_Snd; exact Ht].
Qed.

Local Lemma tm_ren_wh_is_linear : forall xi t,
  tm_ren xi (__wh_is_linear t) = __wh_is_linear (tm_ren xi t).
Proof.
  intros; unfold __wh_is_linear; rewrite tm_ren_band, !tm_ren_beq, tm_ren_bxor; reflexivity.
Qed.

Local Lemma tm_subst_wh_is_linear : forall sub t,
  tm_subst sub (__wh_is_linear t) = __wh_is_linear (tm_subst sub t).
Proof.
  intros; unfold __wh_is_linear; rewrite tm_subst_band, !tm_subst_beq, tm_subst_bxor; reflexivity.
Qed.

Local Opaque __wh_is_linear.

Local Lemma ht_wh4_eq : forall G a b,
  has_type G a TyWH4 -> has_type G b TyWH4 -> has_type G (__wh4_eq a b) TyTwo.
Proof.
  intros G a b Ha Hb; unfold __wh4_eq; apply ht_band; apply ht_band; apply ht_beq;
    first [ eapply T_Fst; eapply T_Fst; eassumption
          | eapply T_Snd; eapply T_Fst; eassumption
          | eapply T_Fst; eapply T_Snd; eassumption
          | eapply T_Snd; eapply T_Snd; eassumption ].
Qed.

Local Lemma tm_ren_wh4_eq : forall xi a b,
  tm_ren xi (__wh4_eq a b) = __wh4_eq (tm_ren xi a) (tm_ren xi b).
Proof. intros; unfold __wh4_eq; rewrite !tm_ren_band, !tm_ren_beq; reflexivity. Qed.

Local Lemma tm_subst_wh4_eq : forall sub a b,
  tm_subst sub (__wh4_eq a b) = __wh4_eq (tm_subst sub a) (tm_subst sub b).
Proof. intros; unfold __wh4_eq; rewrite !tm_subst_band, !tm_subst_beq; reflexivity. Qed.

Local Opaque __wh4_eq.

Local Lemma ht_eval_con2_4_vals : forall G a b d,
  has_type G a TySym4 -> has_type G b TySym4 -> has_type G d TySym4 ->
  has_type G (__eval_con2_4_vals a b d) TyTwo.
Proof.
  intros G a b d Ha Hb Hd; unfold __eval_con2_4_vals; apply ht_band; apply ht_beq.
  - apply ht_bxor; [eapply T_Fst; exact Ha | eapply T_Fst; exact Hb].
  - eapply T_Fst; exact Hd.
  - apply ht_bxor; [eapply T_Snd; exact Ha | eapply T_Snd; exact Hb].
  - eapply T_Snd; exact Hd.
Qed.

Local Lemma tm_ren_eval_con2_4_vals : forall xi a b d,
  tm_ren xi (__eval_con2_4_vals a b d) = __eval_con2_4_vals (tm_ren xi a) (tm_ren xi b) (tm_ren xi d).
Proof.
  intros; unfold __eval_con2_4_vals; rewrite tm_ren_band, !tm_ren_beq, !tm_ren_bxor; reflexivity.
Qed.

Local Lemma tm_subst_eval_con2_4_vals : forall sub a b d,
  tm_subst sub (__eval_con2_4_vals a b d) = __eval_con2_4_vals (tm_subst sub a) (tm_subst sub b) (tm_subst sub d).
Proof.
  intros; unfold __eval_con2_4_vals; rewrite tm_subst_band, !tm_subst_beq, !tm_subst_bxor; reflexivity.
Qed.

Local Opaque __eval_con2_4_vals.

Local Lemma ht_chk_blr0_i : forall G p c,
  has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G (__chk_blr0_i p c) TyTwo.
Proof.
  intros G p c Hp Hc; pose proof (has_type_wf_ctx _ _ _ Hp) as Hctx.
  unfold __chk_blr0_i; apply ht_beq; [| apply ht_FF; exact Hctx].
  eapply T_Fst; eapply T_Fst; apply ht_wh4_nth; [exact Hp | eapply T_Fst; eapply T_Fst; exact Hc].
Qed.

Local Lemma ht_chk_blr1_i : forall G p c,
  has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G (__chk_blr1_i p c) TyTwo.
Proof.
  intros G p c Hp Hc; assert (Ht : has_type G (__wh4_nth p (TmFst (TmFst c))) TyWH4)
    by (apply ht_wh4_nth; [exact Hp | eapply T_Fst; eapply T_Fst; exact Hc]).
  unfold __chk_blr1_i; apply ht_beq.
  - apply ht_bxor; [eapply T_Fst; eapply T_Snd | eapply T_Snd; eapply T_Fst]; exact Ht.
  - eapply T_Snd; eapply T_Snd; exact Ht.
Qed.

Local Lemma ht_chk_blr0_j : forall G p c,
  has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G (__chk_blr0_j p c) TyTwo.
Proof.
  intros G p c Hp Hc; pose proof (has_type_wf_ctx _ _ _ Hp) as Hctx.
  unfold __chk_blr0_j; apply ht_beq; [| apply ht_FF; exact Hctx].
  eapply T_Fst; eapply T_Fst; apply ht_wh4_nth; [exact Hp | eapply T_Snd; eapply T_Fst; exact Hc].
Qed.

Local Lemma ht_chk_blr1_j : forall G p c,
  has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G (__chk_blr1_j p c) TyTwo.
Proof.
  intros G p c Hp Hc; assert (Ht : has_type G (__wh4_nth p (TmSnd (TmFst c))) TyWH4)
    by (apply ht_wh4_nth; [exact Hp | eapply T_Snd; eapply T_Fst; exact Hc]).
  unfold __chk_blr1_j; apply ht_beq.
  - apply ht_bxor; [eapply T_Fst; eapply T_Snd | eapply T_Snd; eapply T_Fst]; exact Ht.
  - eapply T_Snd; eapply T_Snd; exact Ht.
Qed.

Local Lemma ht_chk_xor_e1 : forall G p c,
  has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G (__chk_xor_e1 p c) TyTwo.
Proof.
  intros G p c Hp Hc; unfold __chk_xor_e1; apply ht_beq.
  - apply ht_bxor.
    + eapply T_Fst; eapply T_Snd; apply ht_wh4_nth; [exact Hp | eapply T_Fst; eapply T_Fst; exact Hc].
    + eapply T_Fst; eapply T_Snd; apply ht_wh4_nth; [exact Hp | eapply T_Snd; eapply T_Fst; exact Hc].
  - eapply T_Fst; eapply T_Snd; exact Hc.
Qed.

Local Lemma ht_chk_xor_e12 : forall G p c,
  has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G (__chk_xor_e12 p c) TyTwo.
Proof.
  intros G p c Hp Hc; unfold __chk_xor_e12; apply ht_beq.
  - apply ht_bxor.
    + eapply T_Snd; eapply T_Snd; apply ht_wh4_nth; [exact Hp | eapply T_Fst; eapply T_Fst; exact Hc].
    + eapply T_Snd; eapply T_Snd; apply ht_wh4_nth; [exact Hp | eapply T_Snd; eapply T_Fst; exact Hc].
  - apply ht_bxor; [eapply T_Fst | eapply T_Snd]; eapply T_Snd; exact Hc.
Qed.

Local Lemma tm_ren_chk_blr0_i : forall xi p c, tm_ren xi (__chk_blr0_i p c) = __chk_blr0_i (tm_ren xi p) (tm_ren xi c).
Proof. intros; unfold __chk_blr0_i; rewrite tm_ren_beq; cbn [tm_ren]; rewrite tm_ren_wh4_nth; reflexivity. Qed.

Local Lemma tm_subst_chk_blr0_i : forall sub p c, tm_subst sub (__chk_blr0_i p c) = __chk_blr0_i (tm_subst sub p) (tm_subst sub c).
Proof. intros; unfold __chk_blr0_i; rewrite tm_subst_beq; cbn [tm_subst]; rewrite tm_subst_wh4_nth; reflexivity. Qed.

Local Lemma tm_ren_chk_blr1_i : forall xi p c, tm_ren xi (__chk_blr1_i p c) = __chk_blr1_i (tm_ren xi p) (tm_ren xi c).
Proof. intros; unfold __chk_blr1_i; rewrite tm_ren_beq, tm_ren_bxor; cbn [tm_ren]; rewrite !tm_ren_wh4_nth; reflexivity. Qed.

Local Lemma tm_subst_chk_blr1_i : forall sub p c, tm_subst sub (__chk_blr1_i p c) = __chk_blr1_i (tm_subst sub p) (tm_subst sub c).
Proof. intros; unfold __chk_blr1_i; rewrite tm_subst_beq, tm_subst_bxor; cbn [tm_subst]; rewrite !tm_subst_wh4_nth; reflexivity. Qed.

Local Lemma tm_ren_chk_blr0_j : forall xi p c, tm_ren xi (__chk_blr0_j p c) = __chk_blr0_j (tm_ren xi p) (tm_ren xi c).
Proof. intros; unfold __chk_blr0_j; rewrite tm_ren_beq; cbn [tm_ren]; rewrite tm_ren_wh4_nth; reflexivity. Qed.

Local Lemma tm_subst_chk_blr0_j : forall sub p c, tm_subst sub (__chk_blr0_j p c) = __chk_blr0_j (tm_subst sub p) (tm_subst sub c).
Proof. intros; unfold __chk_blr0_j; rewrite tm_subst_beq; cbn [tm_subst]; rewrite tm_subst_wh4_nth; reflexivity. Qed.

Local Lemma tm_ren_chk_blr1_j : forall xi p c, tm_ren xi (__chk_blr1_j p c) = __chk_blr1_j (tm_ren xi p) (tm_ren xi c).
Proof. intros; unfold __chk_blr1_j; rewrite tm_ren_beq, tm_ren_bxor; cbn [tm_ren]; rewrite !tm_ren_wh4_nth; reflexivity. Qed.

Local Lemma tm_subst_chk_blr1_j : forall sub p c, tm_subst sub (__chk_blr1_j p c) = __chk_blr1_j (tm_subst sub p) (tm_subst sub c).
Proof. intros; unfold __chk_blr1_j; rewrite tm_subst_beq, tm_subst_bxor; cbn [tm_subst]; rewrite !tm_subst_wh4_nth; reflexivity. Qed.

Local Lemma tm_ren_chk_xor_e1 : forall xi p c, tm_ren xi (__chk_xor_e1 p c) = __chk_xor_e1 (tm_ren xi p) (tm_ren xi c).
Proof. intros; unfold __chk_xor_e1; rewrite tm_ren_beq, tm_ren_bxor; cbn [tm_ren]; rewrite !tm_ren_wh4_nth; reflexivity. Qed.

Local Lemma tm_subst_chk_xor_e1 : forall sub p c, tm_subst sub (__chk_xor_e1 p c) = __chk_xor_e1 (tm_subst sub p) (tm_subst sub c).
Proof. intros; unfold __chk_xor_e1; rewrite tm_subst_beq, tm_subst_bxor; cbn [tm_subst]; rewrite !tm_subst_wh4_nth; reflexivity. Qed.

Local Lemma tm_ren_chk_xor_e12 : forall xi p c, tm_ren xi (__chk_xor_e12 p c) = __chk_xor_e12 (tm_ren xi p) (tm_ren xi c).
Proof. intros; unfold __chk_xor_e12; rewrite tm_ren_beq, !tm_ren_bxor; cbn [tm_ren]; rewrite !tm_ren_wh4_nth; reflexivity. Qed.

Local Lemma tm_subst_chk_xor_e12 : forall sub p c, tm_subst sub (__chk_xor_e12 p c) = __chk_xor_e12 (tm_subst sub p) (tm_subst sub c).
Proof. intros; unfold __chk_xor_e12; rewrite tm_subst_beq, !tm_subst_bxor; cbn [tm_subst]; rewrite !tm_subst_wh4_nth; reflexivity. Qed.

Local Opaque __chk_blr0_i __chk_blr1_i __chk_blr0_j __chk_blr1_j __chk_xor_e1 __chk_xor_e12.

Local Lemma ht_w2_len : forall G w, has_type G w TyW2 -> has_type G (w2_len w) TyN1.
Proof. intros; apply has_type_ListLen; assumption. Qed.

Local Lemma tm_ren_w2_len : forall xi w, tm_ren xi (w2_len w) = w2_len (tm_ren xi w).
Proof. reflexivity. Qed.

Local Lemma tm_subst_w2_len : forall sub w, tm_subst sub (w2_len w) = w2_len (tm_subst sub w).
Proof. reflexivity. Qed.

Local Opaque w2_len.

Local Lemma ht_count_ff_step : forall G,
  wf_ctx G = true ->
  has_type (ty_subst0 TyN1 (FList TyTwo) :: G) __count_ff_step TyN1.
Proof.
  intros G Hctx.
  change (ty_subst0 TyN1 (FList TyTwo)) with (TySum TyOne (TyProd TyTwo TyN1)).
  unfold __count_ff_step.
  eapply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyN1).
  - apply T_Var; [solve_ctx | reflexivity].
  - apply has_type_ZeroN1; solve_ctx.
  - eapply T_Case with (sigma := TyOne) (tau := TyOne).
    + eapply T_Fst; apply T_Var; [solve_ctx | reflexivity].
    + apply has_type_Succ; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity].
    + eapply T_Snd; apply T_Var; [solve_ctx | reflexivity].
Qed.

Local Lemma ht_count_ff_at : forall G rho_b b w,
  has_type G w TyW2 -> has_type G b rho_b -> has_type G (__count_ff_at b w) TyN1.
Proof.
  intros G rho_b b w Hw Hb; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  unfold __count_ff_at; eapply T_Iter;
    [reflexivity | exact Hw | apply ht_count_ff_step; exact Hctx | exact Hb].
Qed.

Local Lemma ht_count_ff : forall G w,
  has_type G w TyW2 -> has_type G (count_ff w) TyN1.
Proof. intros G w Hw; eapply ht_count_ff_at; eexact Hw. Qed.

Local Lemma tm_ren_count_ff_at : forall xi b w,
  tm_ren xi (__count_ff_at b w) = __count_ff_at (tm_ren xi b) (tm_ren xi w).
Proof. reflexivity. Qed.

Local Lemma tm_subst_count_ff_at : forall sub b w,
  tm_subst sub (__count_ff_at b w) = __count_ff_at (tm_subst sub b) (tm_subst sub w).
Proof. reflexivity. Qed.

Local Lemma tm_ren_count_ff : forall xi w,
  tm_ren xi (count_ff w) = count_ff (tm_ren xi w).
Proof. reflexivity. Qed.

Local Lemma tm_subst_count_ff : forall sub w,
  tm_subst sub (count_ff w) = count_ff (tm_subst sub w).
Proof. reflexivity. Qed.

Local Opaque __count_ff_at count_ff.

Local Lemma ht_eval_2csp4_at : forall G cap u phi,
  has_type G cap TyN1 -> has_type G u TyAssign4 -> has_type G phi TyCSP2_4 ->
  has_type G (eval_2csp4_at cap u phi) TyW2.
Proof.
  intros G cap u phi Hcap Hu Hphi; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold eval_2csp4_at; eapply T_Iter; [reflexivity | exact Hphi | | exact Hcap].
  change (ty_subst0 TyW2 (FList TyCon2_4)) with (TySum TyOne (TyProd TyCon2_4 TyW2)).
  eapply T_Case with (sigma := TyOne) (tau := TyProd TyCon2_4 TyW2).
  - apply T_Var; [solve_ctx | reflexivity].
  - apply has_type_Nil; [reflexivity | solve_ctx].
  - assert (Hp0 : has_type (TyProd TyCon2_4 TyW2 :: TySum TyOne (TyProd TyCon2_4 TyW2) :: G) (TmVar 0) (TyProd TyCon2_4 TyW2))
      by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hc0 : has_type (TyProd TyCon2_4 TyW2 :: TySum TyOne (TyProd TyCon2_4 TyW2) :: G) (TmFst (TmVar 0)) TyCon2_4)
      by (eapply T_Fst; exact Hp0).
    assert (Hu2 : has_type (TyProd TyCon2_4 TyW2 :: TySum TyOne (TyProd TyCon2_4 TyW2) :: G) (tm_shift (tm_shift u)) TyAssign4)
      by (apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hu]]).
    apply has_type_Cons; [| eapply T_Snd; exact Hp0].
    apply ht_eval_con2_4_vals.
    + apply ht_sym4_nth; [exact Hu2 | eapply T_Fst; eapply T_Fst; exact Hc0].
    + apply ht_sym4_nth; [exact Hu2 | eapply T_Snd; eapply T_Fst; exact Hc0].
    + eapply T_Snd; exact Hc0.
Qed.

Local Lemma ht_eval_2csp4 : forall G u phi,
  has_type G u TyAssign4 -> has_type G phi TyCSP2_4 -> has_type G (eval_2csp4 u phi) TyW2.
Proof. intros G u phi Hu Hphi; apply ht_eval_2csp4_at; [eapply T_Norm; exact Hphi | exact Hu | exact Hphi]. Qed.

Local Lemma tm_ren_eval_2csp4_at : forall xi cap u phi,
  tm_ren xi (eval_2csp4_at cap u phi) = eval_2csp4_at (tm_ren xi cap) (tm_ren xi u) (tm_ren xi phi).
Proof.
  intros; unfold eval_2csp4_at; cbn [tm_ren]; rewrite ?tm_ren_Cons, tm_ren_eval_con2_4_vals, !tm_ren_sym4_nth, !up_ren_tm_shift; reflexivity.
Qed.

Local Lemma tm_subst_eval_2csp4_at : forall sub cap u phi,
  tm_subst sub (eval_2csp4_at cap u phi) = eval_2csp4_at (tm_subst sub cap) (tm_subst sub u) (tm_subst sub phi).
Proof.
  intros; unfold eval_2csp4_at; cbn [tm_subst]; rewrite ?tm_subst_Cons, tm_subst_eval_con2_4_vals, !tm_subst_sym4_nth, !up_tm_tm_shift; reflexivity.
Qed.

Local Lemma tm_ren_eval_2csp4 : forall xi u phi,
  tm_ren xi (eval_2csp4 u phi) = eval_2csp4 (tm_ren xi u) (tm_ren xi phi).
Proof. intros; unfold eval_2csp4; rewrite tm_ren_eval_2csp4_at; reflexivity. Qed.

Local Lemma tm_subst_eval_2csp4 : forall sub u phi,
  tm_subst sub (eval_2csp4 u phi) = eval_2csp4 (tm_subst sub u) (tm_subst sub phi).
Proof. intros; unfold eval_2csp4; rewrite tm_subst_eval_2csp4_at; reflexivity. Qed.

Local Opaque eval_2csp4_at eval_2csp4.

Local Lemma ht_eval_2csp4_dec_at : forall G cap p phi,
  has_type G cap TyN1 -> has_type G p TyProofWH -> has_type G phi TyCSP2_4 ->
  has_type G (eval_2csp4_dec_at cap p phi) TyW2.
Proof.
  intros G cap p phi Hcap Hp Hphi; pose proof (has_type_wf_ctx _ _ _ Hp) as Hctx.
  unfold eval_2csp4_dec_at; eapply T_Iter; [reflexivity | exact Hphi | | exact Hcap].
  change (ty_subst0 TyW2 (FList TyCon2_4)) with (TySum TyOne (TyProd TyCon2_4 TyW2)).
  eapply T_Case with (sigma := TyOne) (tau := TyProd TyCon2_4 TyW2).
  - apply T_Var; [solve_ctx | reflexivity].
  - apply has_type_Nil; [reflexivity | solve_ctx].
  - assert (Hp0 : has_type (TyProd TyCon2_4 TyW2 :: TySum TyOne (TyProd TyCon2_4 TyW2) :: G) (TmVar 0) (TyProd TyCon2_4 TyW2))
      by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hc0 : has_type (TyProd TyCon2_4 TyW2 :: TySum TyOne (TyProd TyCon2_4 TyW2) :: G) (TmFst (TmVar 0)) TyCon2_4)
      by (eapply T_Fst; exact Hp0).
    assert (Hp2 : has_type (TyProd TyCon2_4 TyW2 :: TySum TyOne (TyProd TyCon2_4 TyW2) :: G) (tm_shift (tm_shift p)) TyProofWH)
      by (apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hp]]).
    apply has_type_Cons; [| eapply T_Snd; exact Hp0].
    apply ht_eval_con2_4_vals.
    + apply ht_wh_decode, ht_wh4_nth; [exact Hp2 | eapply T_Fst; eapply T_Fst; exact Hc0].
    + apply ht_wh_decode, ht_wh4_nth; [exact Hp2 | eapply T_Snd; eapply T_Fst; exact Hc0].
    + eapply T_Snd; exact Hc0.
Qed.

Local Lemma ht_eval_2csp4_dec : forall G p phi,
  has_type G p TyProofWH -> has_type G phi TyCSP2_4 -> has_type G (eval_2csp4_dec p phi) TyW2.
Proof. intros G p phi Hp Hphi; apply ht_eval_2csp4_dec_at; [eapply T_Norm; exact Hphi | exact Hp | exact Hphi]. Qed.

Local Lemma tm_ren_eval_2csp4_dec_at : forall xi cap p phi,
  tm_ren xi (eval_2csp4_dec_at cap p phi) = eval_2csp4_dec_at (tm_ren xi cap) (tm_ren xi p) (tm_ren xi phi).
Proof.
  intros; unfold eval_2csp4_dec_at; cbn [tm_ren]; rewrite ?tm_ren_Cons, tm_ren_eval_con2_4_vals, !tm_ren_wh_decode, !tm_ren_wh4_nth, !up_ren_tm_shift; reflexivity.
Qed.

Local Lemma tm_subst_eval_2csp4_dec_at : forall sub cap p phi,
  tm_subst sub (eval_2csp4_dec_at cap p phi) = eval_2csp4_dec_at (tm_subst sub cap) (tm_subst sub p) (tm_subst sub phi).
Proof.
  intros; unfold eval_2csp4_dec_at; cbn [tm_subst]; rewrite ?tm_subst_Cons, tm_subst_eval_con2_4_vals, !tm_subst_wh_decode, !tm_subst_wh4_nth, !up_tm_tm_shift; reflexivity.
Qed.

Local Lemma tm_ren_eval_2csp4_dec : forall xi p phi,
  tm_ren xi (eval_2csp4_dec p phi) = eval_2csp4_dec (tm_ren xi p) (tm_ren xi phi).
Proof. intros; unfold eval_2csp4_dec; rewrite tm_ren_eval_2csp4_dec_at; reflexivity. Qed.

Local Lemma tm_subst_eval_2csp4_dec : forall sub p phi,
  tm_subst sub (eval_2csp4_dec p phi) = eval_2csp4_dec (tm_subst sub p) (tm_subst sub phi).
Proof. intros; unfold eval_2csp4_dec; rewrite tm_subst_eval_2csp4_dec_at; reflexivity. Qed.

Local Opaque eval_2csp4_dec_at eval_2csp4_dec.

Local Lemma ht_alpha_red_at : forall G cap p phi,
  has_type G cap TyN1 -> has_type G p TyProofWH -> has_type G phi TyCSP2_4 ->
  has_type G (alpha_red_at cap p phi) TyW2.
Proof.
  intros G cap p phi Hcap Hp Hphi; pose proof (has_type_wf_ctx _ _ _ Hp) as Hctx.
  unfold alpha_red_at; eapply T_Iter; [reflexivity | exact Hphi | | exact Hcap].
  change (ty_subst0 TyW2 (FList TyCon2_4)) with (TySum TyOne (TyProd TyCon2_4 TyW2)).
  eapply T_Case with (sigma := TyOne) (tau := TyProd TyCon2_4 TyW2).
  - apply T_Var; [solve_ctx | reflexivity].
  - apply has_type_Nil; [reflexivity | solve_ctx].
  - assert (Hp0 : has_type (TyProd TyCon2_4 TyW2 :: TySum TyOne (TyProd TyCon2_4 TyW2) :: G) (TmVar 0) (TyProd TyCon2_4 TyW2))
      by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hc0 : has_type (TyProd TyCon2_4 TyW2 :: TySum TyOne (TyProd TyCon2_4 TyW2) :: G) (TmFst (TmVar 0)) TyCon2_4)
      by (eapply T_Fst; exact Hp0).
    assert (Hp2 : has_type (TyProd TyCon2_4 TyW2 :: TySum TyOne (TyProd TyCon2_4 TyW2) :: G) (tm_shift (tm_shift p)) TyProofWH)
      by (apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hp]]).
    apply has_type_Cons; [apply ht_chk_blr0_i; assumption |].
    apply has_type_Cons; [apply ht_chk_blr1_i; assumption |].
    apply has_type_Cons; [apply ht_chk_blr0_j; assumption |].
    apply has_type_Cons; [apply ht_chk_blr1_j; assumption |].
    apply has_type_Cons; [apply ht_chk_xor_e1; assumption |].
    apply has_type_Cons; [apply ht_chk_xor_e12; assumption |].
    eapply T_Snd; exact Hp0.
Qed.

Local Lemma ht_alpha_red : forall G p phi,
  has_type G p TyProofWH -> has_type G phi TyCSP2_4 -> has_type G (alpha_red p phi) TyW2.
Proof.
  intros G p phi Hp Hphi; apply ht_alpha_red_at; [apply T_Add; eapply T_Norm; exact Hphi | exact Hp | exact Hphi].
Qed.

Local Lemma tm_ren_alpha_red_at : forall xi cap p phi,
  tm_ren xi (alpha_red_at cap p phi) = alpha_red_at (tm_ren xi cap) (tm_ren xi p) (tm_ren xi phi).
Proof.
  intros; unfold alpha_red_at; cbn [tm_ren];
    rewrite ?tm_ren_Cons, tm_ren_chk_blr0_i, tm_ren_chk_blr1_i, tm_ren_chk_blr0_j, tm_ren_chk_blr1_j,
            tm_ren_chk_xor_e1, tm_ren_chk_xor_e12, !up_ren_tm_shift; reflexivity.
Qed.

Local Lemma tm_subst_alpha_red_at : forall sub cap p phi,
  tm_subst sub (alpha_red_at cap p phi) = alpha_red_at (tm_subst sub cap) (tm_subst sub p) (tm_subst sub phi).
Proof.
  intros; unfold alpha_red_at; cbn [tm_subst];
    rewrite ?tm_subst_Cons, tm_subst_chk_blr0_i, tm_subst_chk_blr1_i, tm_subst_chk_blr0_j, tm_subst_chk_blr1_j,
            tm_subst_chk_xor_e1, tm_subst_chk_xor_e12, !up_tm_tm_shift; reflexivity.
Qed.

Local Lemma tm_ren_alpha_red : forall xi p phi,
  tm_ren xi (alpha_red p phi) = alpha_red (tm_ren xi p) (tm_ren xi phi).
Proof. intros; unfold alpha_red; rewrite tm_ren_alpha_red_at; reflexivity. Qed.

Local Lemma tm_subst_alpha_red : forall sub p phi,
  tm_subst sub (alpha_red p phi) = alpha_red (tm_subst sub p) (tm_subst sub phi).
Proof. intros; unfold alpha_red; rewrite tm_subst_alpha_red_at; reflexivity. Qed.

Local Opaque alpha_red_at alpha_red.

Local Lemma ht_wh_consistent : forall G u p phi,
  has_type G u TyAssign4 -> has_type G p TyProofWH -> has_type G phi TyCSP2_4 ->
  has_type G (wh_consistent u p phi) TyTwo.
Proof.
  intros G u p phi Hu Hp Hphi; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold wh_consistent; eapply T_Iter; [reflexivity | exact Hphi | | apply ht_TT; exact Hctx].
  change (ty_subst0 TyTwo (FList TyCon2_4)) with (TySum TyOne (TyProd TyCon2_4 TyTwo)).
  eapply T_Case with (sigma := TyOne) (tau := TyProd TyCon2_4 TyTwo).
  - apply T_Var; [solve_ctx | reflexivity].
  - apply ht_TT; solve_ctx.
  - assert (Hp0 : has_type (TyProd TyCon2_4 TyTwo :: TySum TyOne (TyProd TyCon2_4 TyTwo) :: G) (TmVar 0) (TyProd TyCon2_4 TyTwo))
      by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hc0 : has_type (TyProd TyCon2_4 TyTwo :: TySum TyOne (TyProd TyCon2_4 TyTwo) :: G) (TmFst (TmVar 0)) TyCon2_4)
      by (eapply T_Fst; exact Hp0).
    assert (Hu2 : has_type (TyProd TyCon2_4 TyTwo :: TySum TyOne (TyProd TyCon2_4 TyTwo) :: G) (tm_shift (tm_shift u)) TyAssign4)
      by (apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hu]]).
    assert (Hp2 : has_type (TyProd TyCon2_4 TyTwo :: TySum TyOne (TyProd TyCon2_4 TyTwo) :: G) (tm_shift (tm_shift p)) TyProofWH)
      by (apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hp]]).
    apply ht_band; [| eapply T_Snd; exact Hp0].
    apply ht_band.
    + apply ht_wh4_eq.
      * apply ht_wh4_nth; [exact Hp2 | eapply T_Fst; eapply T_Fst; exact Hc0].
      * apply ht_wh_encode, ht_sym4_nth; [exact Hu2 | eapply T_Fst; eapply T_Fst; exact Hc0].
    + apply ht_wh4_eq.
      * apply ht_wh4_nth; [exact Hp2 | eapply T_Snd; eapply T_Fst; exact Hc0].
      * apply ht_wh_encode, ht_sym4_nth; [exact Hu2 | eapply T_Snd; eapply T_Fst; exact Hc0].
Qed.

Local Lemma tm_ren_wh_consistent : forall xi u p phi,
  tm_ren xi (wh_consistent u p phi) = wh_consistent (tm_ren xi u) (tm_ren xi p) (tm_ren xi phi).
Proof.
  intros; unfold wh_consistent; cbn [tm_ren];
    rewrite !tm_ren_band, !tm_ren_wh4_eq, !tm_ren_wh4_nth, !tm_ren_wh_encode, !tm_ren_sym4_nth, !up_ren_tm_shift; reflexivity.
Qed.

Local Lemma tm_subst_wh_consistent : forall sub u p phi,
  tm_subst sub (wh_consistent u p phi) = wh_consistent (tm_subst sub u) (tm_subst sub p) (tm_subst sub phi).
Proof.
  intros; unfold wh_consistent; cbn [tm_subst];
    rewrite !tm_subst_band, !tm_subst_wh4_eq, !tm_subst_wh4_nth, !tm_subst_wh_encode, !tm_subst_sym4_nth, !up_tm_tm_shift; reflexivity.
Qed.

Local Opaque wh_consistent.

Local Ltac solve_ht :=
  match goal with
  | H : has_type ?G ?t _ |- has_type ?G ?t _ => exact H
  | H : has_type ?G ?t _ |- has_type ?G1 ?t _ => change G1 with G; exact H
  | |- has_type _ (TmVar _) _ => apply T_Var; [solve_ctx | reflexivity]
  | |- has_type _ TmUnit _ => apply T_Unit; solve_ctx
  | |- has_type _ TmFF _ => apply ht_FF; solve_ctx
  | |- has_type _ TmTT _ => apply ht_TT; solve_ctx
  | |- has_type _ TmZeroN1 _ => apply has_type_ZeroN1; solve_ctx
  | |- has_type _ (TmNat _) _ => apply ht_Nat; solve_ctx
  | |- has_type _ (__iter_succ _ _) _ => apply ht_iter_succ; solve_ht
  | |- has_type _ (TmSucc _) _ => apply has_type_Succ; solve_ht
  | |- has_type _ (TmNil _) _ => apply has_type_Nil; [solve_closed | solve_ctx]
  | |- has_type _ (TmCons _ _ _) _ => apply has_type_Cons; [solve_ht | solve_ht]
  | |- has_type _ (TmPair _ _) _ => apply T_Pair; [solve_ht | solve_ht]
  | |- has_type _ (TmFst _) _ => eapply T_Fst; solve_ht
  | |- has_type _ (TmSnd _) _ => eapply T_Snd; solve_ht
  | |- has_type _ (TmAdd _ _) _ => apply T_Add; [solve_ht | solve_ht]
  | |- has_type _ (TmMul _ _) _ => apply T_Mul; [solve_ht | solve_ht]
  | |- has_type _ (TmNorm _) _ => eapply T_Norm; solve_ht
  | |- has_type _ (__bnot _) _ => apply ht_bnot; solve_ht
  | |- has_type _ (__band _ _) _ => apply ht_band; [solve_ht | solve_ht]
  | |- has_type _ (__bor _ _) _ => apply ht_bor; [solve_ht | solve_ht]
  | |- has_type _ (__bxor _ _) _ => apply ht_bxor; [solve_ht | solve_ht]
  | |- has_type _ (__beq _ _) _ => apply ht_beq; [solve_ht | solve_ht]
  | |- has_type _ (__sym4_nth _ _) _ => apply ht_sym4_nth; [solve_ht | solve_ht]
  | |- has_type _ (__wh4_nth _ _) _ => apply ht_wh4_nth; [solve_ht | solve_ht]
  | |- has_type _ (__wh_encode _) _ => apply ht_wh_encode; solve_ht
  | |- has_type _ (__wh_decode _) _ => apply ht_wh_decode; solve_ht
  | |- has_type _ (__wh_is_linear _) _ => apply ht_wh_is_linear; solve_ht
  | |- has_type _ (__wh4_eq _ _) _ => apply ht_wh4_eq; [solve_ht | solve_ht]
  | |- has_type _ (__eval_con2_4_vals _ _ _) _ => apply ht_eval_con2_4_vals; [solve_ht | solve_ht | solve_ht]
  | |- has_type _ (__chk_blr0_i _ _) _ => apply ht_chk_blr0_i; [solve_ht | solve_ht]
  | |- has_type _ (__chk_blr1_i _ _) _ => apply ht_chk_blr1_i; [solve_ht | solve_ht]
  | |- has_type _ (__chk_blr0_j _ _) _ => apply ht_chk_blr0_j; [solve_ht | solve_ht]
  | |- has_type _ (__chk_blr1_j _ _) _ => apply ht_chk_blr1_j; [solve_ht | solve_ht]
  | |- has_type _ (__chk_xor_e1 _ _) _ => apply ht_chk_xor_e1; [solve_ht | solve_ht]
  | |- has_type _ (__chk_xor_e12 _ _) _ => apply ht_chk_xor_e12; [solve_ht | solve_ht]
  | |- has_type _ (w2_len _) _ => apply ht_w2_len; solve_ht
  | |- has_type _ (__count_ff_at _ _) _ => eapply ht_count_ff_at; [solve_ht | solve_ht]
  | |- has_type _ (count_ff _) _ => apply ht_count_ff; solve_ht
  | |- has_type _ (eval_2csp4_at _ _ _) _ => apply ht_eval_2csp4_at; [solve_ht | solve_ht | solve_ht]
  | |- has_type _ (eval_2csp4 _ _) _ => apply ht_eval_2csp4; [solve_ht | solve_ht]
  | |- has_type _ (eval_2csp4_dec_at _ _ _) _ => apply ht_eval_2csp4_dec_at; [solve_ht | solve_ht | solve_ht]
  | |- has_type _ (eval_2csp4_dec _ _) _ => apply ht_eval_2csp4_dec; [solve_ht | solve_ht]
  | |- has_type _ (alpha_red_at _ _ _) _ => apply ht_alpha_red_at; [solve_ht | solve_ht | solve_ht]
  | |- has_type _ (alpha_red _ _) _ => apply ht_alpha_red; [solve_ht | solve_ht]
  | |- has_type _ (wh_consistent _ _ _) _ => apply ht_wh_consistent; [solve_ht | solve_ht | solve_ht]
  | |- has_type _ (tm_shift _) _ => apply has_type_weaken; [solve_closed | solve_ht]
  | |- has_type _ (TmCase _ _ _) _ => eapply T_Case; [solve_ht | solve_ht | solve_ht]
  | |- has_type _ (TmInl _ _ _) _ => apply T_Inl; [solve_closed | solve_ht]
  | |- has_type _ (TmInr _ _ _) _ => apply T_Inr; [solve_closed | solve_ht]
  | |- has_type _ (TmIn _ _) _ => apply T_In; [solve_closed | simpl unfold_mu; solve_ht]
  | |- has_type _ (TmOut _) _ => eapply T_Out; solve_ht
  | |- has_type _ ?t _ => is_var t; progress unfold t; solve_ht
  end.

Local Ltac solve_wf :=
  match goal with
  | H : wf_fm ?G ?p |- wf_fm ?G ?p => exact H
  | H : wf_fm ?G ?p |- wf_fm ?G1 ?p => change G1 with G; exact H
  | |- wf_fm _ FmBot => apply WF_Bot; solve_ctx
  | |- wf_fm _ FmTop => apply WF_Top; solve_ctx
  | |- wf_fm _ (FmNot _) => apply WF_Imp; [solve_wf | apply WF_Bot; solve_ctx]
  | |- wf_fm _ (FmIff _ _) => apply WF_And; apply WF_Imp; solve_wf
  | |- wf_fm _ (FmEq _ _ _) => apply WF_Eq; [solve_ht | solve_ht]
  | |- wf_fm _ (FmSub _ _ _ _) => apply WF_Sub; [solve_ht | solve_ht]
  | |- wf_fm _ (FmAnd _ _) => apply WF_And; [solve_wf | solve_wf]
  | |- wf_fm _ (FmOr _ _) => apply WF_Or; [solve_wf | solve_wf]
  | |- wf_fm _ (FmImp _ _) => apply WF_Imp; [solve_wf | solve_wf]
  | |- wf_fm _ (FmForall _ _) => apply WF_Forall; [solve_closed | solve_wf]
  | |- wf_fm _ (FmExists _ _) => apply WF_Exists; [solve_closed | solve_wf]
  | |- wf_fm _ (fm_shift _) => apply wf_fm_weaken; [solve_closed | solve_wf]
  | |- wf_fm _ ?p => is_var p; progress unfold p; solve_wf
  end.

Local Ltac solve_del :=
  repeat match goal with
  | H : Forall (wf_fm ?G) ?D |- Forall (wf_fm ?G) ?D => exact H
  | H : Forall (wf_fm ?G) ?D |- Forall (wf_fm ?G1) ?D => change G1 with G; exact H
  | |- Forall (wf_fm _) [] => constructor
  | |- Forall (wf_fm _) (_ :: _) => constructor; [solve_wf | ]
  | |- Forall (wf_fm _) (map fm_shift _) => apply Forall_map_fm_shift; [solve_closed | ]
  | |- Forall (wf_fm _) ?D => is_var D; progress unfold D
  end.

Local Ltac solve_d0 :=
  repeat first
    [ apply D0_Bot | apply D0_Top | apply D0_Eq | apply D0_Sub
    | apply D0_And | apply D0_Or | apply D0_Imp ].

Local Lemma tm_subst_shift_scons2 : forall a b t,
  tm_subst (scons a (scons b (fun i => TmVar (S (S i))))) (tm_shift (tm_shift t)) =
  tm_shift (tm_shift t).
Proof.
  intros a b t; unfold tm_shift.
  rewrite tm_ren_comp, tm_subst_ren, tm_ren_as_subst.
  apply tm_subst_ext; intro i; reflexivity.
Qed.

Local Lemma tm_subst_val_scons2 : forall a b t,
  tm_subst (scons a (scons b TmVar)) (tm_shift (tm_shift t)) = t.
Proof.
  intros a b t; unfold tm_shift.
  rewrite tm_ren_comp, tm_subst_ren.
  transitivity (tm_subst TmVar t); [apply tm_subst_ext; intro i; reflexivity | apply tm_subst_id].
Qed.

Local Lemma tm_subst_scons1_shift : forall a t,
  tm_subst (scons a (fun i => TmVar (S i))) (tm_shift t) = tm_shift t.
Proof.
  intros a t; unfold tm_shift.
  rewrite tm_subst_ren, tm_ren_as_subst.
  apply tm_subst_ext; intro i; reflexivity.
Qed.

Local Lemma tm_subst_scons_SS_shift : forall a t,
  tm_subst (scons a (fun i => TmVar (S (S i)))) (tm_shift t) = tm_shift (tm_shift t).
Proof.
  intros a t; unfold tm_shift.
  rewrite tm_ren_comp, tm_subst_ren, tm_ren_as_subst.
  apply tm_subst_ext; intro i; reflexivity.
Qed.

Local Lemma tm_ren_up_S_shift : forall t,
  tm_ren (up_ren S) (tm_shift t) = tm_shift (tm_shift t).
Proof.
  intro t; unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity.
Qed.

Local Ltac simp_sub :=
  repeat first
    [ progress unfold fm_subst0, tm_subst0, fm_shift
    | progress cbn [fm_subst fm_ren]
    | rewrite tm_subst_scons_shift
    | rewrite tm_subst0_shift
    | rewrite tm_subst_shift_scons2
    | rewrite tm_subst_val_scons2
    | rewrite tm_subst_scons1_shift
    | rewrite tm_subst_scons_SS_shift
    | rewrite tm_ren_up_S_shift
    | rewrite up_tm_tm_shift
    | rewrite up_ren_tm_shift
    | rewrite tm_ren_FF | rewrite tm_ren_TT | rewrite tm_subst_FF | rewrite tm_subst_TT
    | rewrite tm_ren_ZeroN1 | rewrite tm_subst_ZeroN1
    | rewrite tm_ren_Succ | rewrite tm_subst_Succ
    | rewrite tm_ren_Nat | rewrite tm_subst_Nat
    | rewrite tm_ren_iter_succ | rewrite tm_subst_iter_succ
    | rewrite tm_ren_Nil | rewrite tm_subst_Nil
    | rewrite tm_ren_Cons | rewrite tm_subst_Cons
    | rewrite tm_ren_bnot | rewrite tm_subst_bnot
    | rewrite tm_ren_band | rewrite tm_subst_band
    | rewrite tm_ren_bor | rewrite tm_subst_bor
    | rewrite tm_ren_bxor | rewrite tm_subst_bxor
    | rewrite tm_ren_beq | rewrite tm_subst_beq
    | rewrite tm_ren_sym4_nth | rewrite tm_subst_sym4_nth
    | rewrite tm_ren_wh4_nth | rewrite tm_subst_wh4_nth
    | rewrite tm_ren_wh_encode | rewrite tm_subst_wh_encode
    | rewrite tm_ren_wh_decode | rewrite tm_subst_wh_decode
    | rewrite tm_ren_wh_is_linear | rewrite tm_subst_wh_is_linear
    | rewrite tm_ren_wh4_eq | rewrite tm_subst_wh4_eq
    | rewrite tm_ren_eval_con2_4_vals | rewrite tm_subst_eval_con2_4_vals
    | rewrite tm_ren_chk_blr0_i | rewrite tm_subst_chk_blr0_i
    | rewrite tm_ren_chk_blr1_i | rewrite tm_subst_chk_blr1_i
    | rewrite tm_ren_chk_blr0_j | rewrite tm_subst_chk_blr0_j
    | rewrite tm_ren_chk_blr1_j | rewrite tm_subst_chk_blr1_j
    | rewrite tm_ren_chk_xor_e1 | rewrite tm_subst_chk_xor_e1
    | rewrite tm_ren_chk_xor_e12 | rewrite tm_subst_chk_xor_e12
    | rewrite tm_ren_w2_len | rewrite tm_subst_w2_len
    | rewrite tm_ren_count_ff_at | rewrite tm_subst_count_ff_at
    | rewrite tm_ren_count_ff | rewrite tm_subst_count_ff
    | rewrite tm_ren_eval_2csp4_at | rewrite tm_subst_eval_2csp4_at
    | rewrite tm_ren_eval_2csp4 | rewrite tm_subst_eval_2csp4
    | rewrite tm_ren_eval_2csp4_dec_at | rewrite tm_subst_eval_2csp4_dec_at
    | rewrite tm_ren_eval_2csp4_dec | rewrite tm_subst_eval_2csp4_dec
    | rewrite tm_ren_alpha_red_at | rewrite tm_subst_alpha_red_at
    | rewrite tm_ren_alpha_red | rewrite tm_subst_alpha_red
    | rewrite tm_ren_wh_consistent | rewrite tm_subst_wh_consistent
    | progress cbn [tm_subst tm_ren scons up_ren] ].

Local Ltac simp_sub_in H :=
  repeat first
    [ progress unfold fm_subst0, tm_subst0, fm_shift in H
    | progress cbn [fm_subst fm_ren] in H
    | rewrite tm_subst_scons_shift in H
    | rewrite tm_subst0_shift in H
    | rewrite tm_subst_shift_scons2 in H
    | rewrite tm_subst_val_scons2 in H
    | rewrite tm_subst_scons1_shift in H
    | rewrite tm_subst_scons_SS_shift in H
    | rewrite tm_ren_up_S_shift in H
    | rewrite up_tm_tm_shift in H
    | rewrite up_ren_tm_shift in H
    | rewrite tm_ren_FF in H | rewrite tm_ren_TT in H | rewrite tm_subst_FF in H | rewrite tm_subst_TT in H
    | rewrite tm_ren_ZeroN1 in H | rewrite tm_subst_ZeroN1 in H
    | rewrite tm_ren_Succ in H | rewrite tm_subst_Succ in H
    | rewrite tm_ren_Nat in H | rewrite tm_subst_Nat in H
    | rewrite tm_ren_iter_succ in H | rewrite tm_subst_iter_succ in H
    | rewrite tm_ren_Nil in H | rewrite tm_subst_Nil in H
    | rewrite tm_ren_Cons in H | rewrite tm_subst_Cons in H
    | rewrite tm_ren_bnot in H | rewrite tm_subst_bnot in H
    | rewrite tm_ren_band in H | rewrite tm_subst_band in H
    | rewrite tm_ren_bor in H | rewrite tm_subst_bor in H
    | rewrite tm_ren_bxor in H | rewrite tm_subst_bxor in H
    | rewrite tm_ren_beq in H | rewrite tm_subst_beq in H
    | rewrite tm_ren_sym4_nth in H | rewrite tm_subst_sym4_nth in H
    | rewrite tm_ren_wh4_nth in H | rewrite tm_subst_wh4_nth in H
    | rewrite tm_ren_wh_encode in H | rewrite tm_subst_wh_encode in H
    | rewrite tm_ren_wh_decode in H | rewrite tm_subst_wh_decode in H
    | rewrite tm_ren_wh_is_linear in H | rewrite tm_subst_wh_is_linear in H
    | rewrite tm_ren_wh4_eq in H | rewrite tm_subst_wh4_eq in H
    | rewrite tm_ren_eval_con2_4_vals in H | rewrite tm_subst_eval_con2_4_vals in H
    | rewrite tm_ren_chk_blr0_i in H | rewrite tm_subst_chk_blr0_i in H
    | rewrite tm_ren_chk_blr1_i in H | rewrite tm_subst_chk_blr1_i in H
    | rewrite tm_ren_chk_blr0_j in H | rewrite tm_subst_chk_blr0_j in H
    | rewrite tm_ren_chk_blr1_j in H | rewrite tm_subst_chk_blr1_j in H
    | rewrite tm_ren_chk_xor_e1 in H | rewrite tm_subst_chk_xor_e1 in H
    | rewrite tm_ren_chk_xor_e12 in H | rewrite tm_subst_chk_xor_e12 in H
    | rewrite tm_ren_w2_len in H | rewrite tm_subst_w2_len in H
    | rewrite tm_ren_count_ff_at in H | rewrite tm_subst_count_ff_at in H
    | rewrite tm_ren_count_ff in H | rewrite tm_subst_count_ff in H
    | rewrite tm_ren_eval_2csp4_at in H | rewrite tm_subst_eval_2csp4_at in H
    | rewrite tm_ren_eval_2csp4 in H | rewrite tm_subst_eval_2csp4 in H
    | rewrite tm_ren_eval_2csp4_dec_at in H | rewrite tm_subst_eval_2csp4_dec_at in H
    | rewrite tm_ren_eval_2csp4_dec in H | rewrite tm_subst_eval_2csp4_dec in H
    | rewrite tm_ren_alpha_red_at in H | rewrite tm_subst_alpha_red_at in H
    | rewrite tm_ren_alpha_red in H | rewrite tm_subst_alpha_red in H
    | rewrite tm_ren_wh_consistent in H | rewrite tm_subst_wh_consistent in H
    | progress cbn [tm_subst tm_ren scons up_ren] in H ].

(* ========================================================================= *)
(* 3. General ND Combinators, Congruences, and List Induction Helpers        *)
(* ========================================================================= *)

Local Lemma ipv_inst4 : forall G Delta s0 s1 s2 s3 a0 a1 a2 a3 phi,
  Forall (wf_fm G) Delta ->
  has_type G a0 s0 -> has_type G a1 s1 -> has_type G a2 s2 -> has_type G a3 s3 ->
  muIPV_prv [s0; s1; s2; s3] phi ->
  muIPV_nd G Delta (fm_subst (scons a0 (scons a1 (scons a2 (scons a3 TmVar)))) phi).
Proof.
  intros G Delta s0 s1 s2 s3 a0 a1 a2 a3 phi HDel H0 H1 H2 H3 Hprv.
  pose proof (has_type_wf_ctx _ _ _ H0) as Hctx.
  apply prv_to_ipv; [exact HDel |].
  apply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) [s0; s1; s2; s3] G
           (scons a0 (scons a1 (scons a2 (scons a3 TmVar)))) phi Hprv Hctx).
  intros [|[|[|[|[|x]]]]] ty Hnth; simpl in Hnth; try discriminate;
    inversion Hnth; subst; assumption.
Qed.

Local Lemma ipv_cut : forall G Delta phi psi,
  muIPV_nd G Delta phi ->
  muIPV_nd G (phi :: Delta) psi ->
  muIPV_nd G Delta psi.
Proof.
  exact (nd_cut Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)).
Qed.

Local Lemma wf_eq_inv : forall {G s a b},
  wf_fm G (FmEq s a b) -> has_type G a s /\ has_type G b s.
Proof. intros G s a b H; inversion H; subst; split; assumption. Qed.

Local Lemma wf_sub_inv : forall {G s1 s2 a b},
  wf_fm G (FmSub s1 s2 a b) -> has_type G a s1 /\ has_type G b s2.
Proof. intros G s1 s2 a b H; inversion H; subst; split; assumption. Qed.

Local Lemma ipv_sub_trans : forall G Delta s1 s2 s3 a b c,
  muIPV_nd G Delta (FmSub s1 s2 a b) ->
  muIPV_nd G Delta (FmSub s2 s3 b c) ->
  muIPV_nd G Delta (FmSub s1 s3 a c).
Proof.
  intros G Delta s1 s2 s3 a b c H12 H23.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H12) as [_ [HDel Hw12]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H23) as [_ [_ Hw23]].
  destruct (wf_sub_inv Hw12) as [Ha Hb]; destruct (wf_sub_inv Hw23) as [_ Hc].
  eapply ND_ImpE;
    [ apply ND_Ax; [exact HDel | apply (Ax_S5_Trans Intuitionistic G s1 s2 s3 a b c Ha Hb Hc)]
    | apply ND_AndI; [exact H12 | exact H23] ].
Qed.

Local Lemma ipv_norm_mono : forall G Delta s1 s2 a b,
  muIPV_nd G Delta (FmSub s1 s2 a b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm a) (TmNorm b)).
Proof.
  intros G Delta s1 s2 a b Hab.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hab) as [_ [HDel Hw]].
  destruct (wf_sub_inv Hw) as [Ha Hb].
  eapply ND_ImpE;
    [ apply ND_Ax; [exact HDel | apply (Ax_S5_NormMono Intuitionistic G s1 s2 a b Ha Hb)]
    | exact Hab ].
Qed.

Local Lemma ipv_pair_cong : forall G Delta s1 s2 a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq s1 a1 a2) ->
  muIPV_nd G Delta (FmEq s2 b1 b2) ->
  muIPV_nd G Delta (FmEq (TyProd s1 s2) (TmPair a1 b1) (TmPair a2 b2)).
Proof.
  intros G Delta s1 s2 a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  destruct (wf_eq_inv Hwa) as [Hta1 Hta2].
  destruct (wf_eq_inv Hwb) as [Htb1 Htb2].
  pose proof (has_type_closed _ _ _ Hta1) as Hs1.
  pose proof (has_type_closed _ _ _ Htb1) as Hs2.
  pose proof (ipv_eq_cong G Delta s1 (TyProd s1 s2) (TmPair (TmVar 0) (tm_shift b1)) a1 a2
                ltac:(solve_ht) Ha) as Hc1.
  pose proof (ipv_eq_cong G Delta s2 (TyProd s1 s2) (TmPair (tm_shift a2) (TmVar 0)) b1 b2
                ltac:(solve_ht) Hb) as Hc2.
  unfold tm_subst0 in Hc1, Hc2; simpl in Hc1, Hc2; rewrite !tm_subst_scons_shift in Hc1, Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma ipv_fst_cong : forall G Delta s1 s2 p1 p2,
  has_type G p1 (TyProd s1 s2) ->
  muIPV_nd G Delta (FmEq (TyProd s1 s2) p1 p2) ->
  muIPV_nd G Delta (FmEq s1 (TmFst p1) (TmFst p2)).
Proof.
  intros G Delta s1 s2 p1 p2 Hp1 Heq.
  pose proof (has_type_wf_ctx _ _ _ Hp1) as Hctx.
  pose proof (has_type_closed _ _ _ Hp1) as HcP.
  exact (ipv_eq_cong G Delta (TyProd s1 s2) s1 (TmFst (TmVar 0)) p1 p2
           (T_Fst _ _ s1 s2 (T_Var _ 0 _ (wf_ctx_cons _ _ HcP Hctx) eq_refl)) Heq).
Qed.

Local Lemma ipv_snd_cong : forall G Delta s1 s2 p1 p2,
  has_type G p1 (TyProd s1 s2) ->
  muIPV_nd G Delta (FmEq (TyProd s1 s2) p1 p2) ->
  muIPV_nd G Delta (FmEq s2 (TmSnd p1) (TmSnd p2)).
Proof.
  intros G Delta s1 s2 p1 p2 Hp1 Heq.
  pose proof (has_type_wf_ctx _ _ _ Hp1) as Hctx.
  pose proof (has_type_closed _ _ _ Hp1) as HcP.
  exact (ipv_eq_cong G Delta (TyProd s1 s2) s2 (TmSnd (TmVar 0)) p1 p2
           (T_Snd _ _ s1 s2 (T_Var _ 0 _ (wf_ctx_cons _ _ HcP Hctx) eq_refl)) Heq).
Qed.

Local Lemma ipv_succ_cong : forall G Delta m n,
  muIPV_nd G Delta (FmEq TyN1 m n) ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc m) (TmSucc n)).
Proof.
  intros G Delta m n Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx _].
  exact (ipv_eq_cong G Delta TyN1 TyN1 (TmSucc (TmVar 0)) m n ltac:(solve_ht) Heq).
Qed.

Local Lemma ipv_iter_succ_cong : forall k G Delta m n,
  muIPV_nd G Delta (FmEq TyN1 m n) ->
  muIPV_nd G Delta (FmEq TyN1 (__iter_succ k m) (__iter_succ k n)).
Proof.
  induction k as [|k' IH]; intros G Delta m n Heq; simpl;
    [exact Heq | apply ipv_succ_cong, IH, Heq].
Qed.

Local Lemma ipv_norm_cong : forall G Delta s a b,
  muIPV_nd G Delta (FmEq s a b) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm a) (TmNorm b)).
Proof.
  intros G Delta s a b Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [_ Hw]].
  destruct (wf_eq_inv Hw) as [Hta _].
  pose proof (has_type_closed _ _ _ Hta) as Hs.
  exact (ipv_eq_cong G Delta s TyN1 (TmNorm (TmVar 0)) a b ltac:(solve_ht) Heq).
Qed.

Local Lemma ipv_add_cong : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyN1 a1 a2) ->
  muIPV_nd G Delta (FmEq TyN1 b1 b2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd a1 b1) (TmAdd a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  destruct (wf_eq_inv Hwa) as [Hta1 Hta2]; destruct (wf_eq_inv Hwb) as [Htb1 Htb2].
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmAdd (TmVar 0) (tm_shift b1)) a1 a2 ltac:(solve_ht) Ha) as Hc1.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmAdd (tm_shift a2) (TmVar 0)) b1 b2 ltac:(solve_ht) Hb) as Hc2.
  unfold tm_subst0 in Hc1, Hc2; simpl in Hc1, Hc2; rewrite !tm_subst_scons_shift in Hc1, Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma ipv_mul_cong : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyN1 a1 a2) ->
  muIPV_nd G Delta (FmEq TyN1 b1 b2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmMul a1 b1) (TmMul a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  destruct (wf_eq_inv Hwa) as [Hta1 Hta2]; destruct (wf_eq_inv Hwb) as [Htb1 Htb2].
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmMul (TmVar 0) (tm_shift b1)) a1 a2 ltac:(solve_ht) Ha) as Hc1.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmMul (tm_shift a2) (TmVar 0)) b1 b2 ltac:(solve_ht) Hb) as Hc2.
  unfold tm_subst0 in Hc1, Hc2; simpl in Hc1, Hc2; rewrite !tm_subst_scons_shift in Hc1, Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma ipv_w2_len_cong : forall G Delta w1 w2,
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyN1 (w2_len w1) (w2_len w2)).
Proof.
  intros G Delta w1 w2 Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx _].
  pose proof (ipv_eq_cong G Delta TyW2 TyN1 (w2_len (TmVar 0)) w1 w2 ltac:(solve_ht) Heq) as Hc.
  unfold tm_subst0 in Hc; rewrite !tm_subst_w2_len in Hc; exact Hc.
Qed.

Local Lemma ipv_count_ff_cong : forall G Delta w1 w2,
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff w1) (count_ff w2)).
Proof.
  intros G Delta w1 w2 Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx _].
  pose proof (ipv_eq_cong G Delta TyW2 TyN1 (count_ff (TmVar 0)) w1 w2 ltac:(solve_ht) Heq) as Hc.
  unfold tm_subst0 in Hc; rewrite !tm_subst_count_ff in Hc; exact Hc.
Qed.

Local Lemma ipv_band_cong : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyTwo a1 a2) ->
  muIPV_nd G Delta (FmEq TyTwo b1 b2) ->
  muIPV_nd G Delta (FmEq TyTwo (__band a1 b1) (__band a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  destruct (wf_eq_inv Hwa) as [Hta1 Hta2]; destruct (wf_eq_inv Hwb) as [Htb1 Htb2].
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo (__band (TmVar 0) (tm_shift b1)) a1 a2 ltac:(solve_ht) Ha) as Hc1.
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo (__band (tm_shift a2) (TmVar 0)) b1 b2 ltac:(solve_ht) Hb) as Hc2.
  unfold tm_subst0 in Hc1, Hc2; rewrite !tm_subst_band in Hc1, Hc2; simpl in Hc1, Hc2;
    rewrite !tm_subst_scons_shift in Hc1, Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma ipv_bxor_cong : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyTwo a1 a2) ->
  muIPV_nd G Delta (FmEq TyTwo b1 b2) ->
  muIPV_nd G Delta (FmEq TyTwo (__bxor a1 b1) (__bxor a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  destruct (wf_eq_inv Hwa) as [Hta1 Hta2]; destruct (wf_eq_inv Hwb) as [Htb1 Htb2].
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo (__bxor (TmVar 0) (tm_shift b1)) a1 a2 ltac:(solve_ht) Ha) as Hc1.
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo (__bxor (tm_shift a2) (TmVar 0)) b1 b2 ltac:(solve_ht) Hb) as Hc2.
  unfold tm_subst0 in Hc1, Hc2; rewrite !tm_subst_bxor in Hc1, Hc2; simpl in Hc1, Hc2;
    rewrite !tm_subst_scons_shift in Hc1, Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma ipv_beq_cong : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyTwo a1 a2) ->
  muIPV_nd G Delta (FmEq TyTwo b1 b2) ->
  muIPV_nd G Delta (FmEq TyTwo (__beq a1 b1) (__beq a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  destruct (wf_eq_inv Hwa) as [Hta1 Hta2]; destruct (wf_eq_inv Hwb) as [Htb1 Htb2].
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo (__beq (TmVar 0) (tm_shift b1)) a1 a2 ltac:(solve_ht) Ha) as Hc1.
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo (__beq (tm_shift a2) (TmVar 0)) b1 b2 ltac:(solve_ht) Hb) as Hc2.
  unfold tm_subst0 in Hc1, Hc2; rewrite !tm_subst_beq in Hc1, Hc2; simpl in Hc1, Hc2;
    rewrite !tm_subst_scons_shift in Hc1, Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma list_ind_on_nd : forall G Delta tau w phi,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G w (TyList tau) ->
  wf_fm (TyList tau :: G) phi ->
  is_Delta0 phi ->
  muIPV_nd G Delta (fm_subst0 (TmNil tau) phi) ->
  muIPV_nd (TyList tau :: tau :: G)
    (fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta))
    (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi) ->
  muIPV_nd G Delta (fm_subst0 w phi).
Proof.
  intros G Delta tau w phi Htau HDel Hw Hphi HD0 Hbase Hstep.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hind : muIPV_nd G Delta (list_ind_fm tau phi))
    by (apply prv_to_ipv; [exact HDel | apply lemma_3_8_b_list_ind; assumption]).
  assert (HwIH : wf_fm (TyList tau :: tau :: G) (fm_ren (up_ren S) phi)).
  { apply (wf_fm_ren (TyList tau :: G) (TyList tau :: tau :: G) (up_ren S) phi Hphi);
      [solve_ctx | intros [|k] a Hk; exact Hk]. }
  assert (Hall : muIPV_nd G Delta (FmForall (TyList tau) phi)).
  { eapply ND_ImpE; [exact Hind |].
    apply ND_AndI; [exact Hbase |].
    unfold list_ind_step_fm.
    apply ND_ForallI; [exact Htau | exact Hctx | exact HDel |].
    apply ND_ForallI; [exact HcL | solve_ctx | solve_del |].
    apply ND_ImpI; [exact HwIH | exact Hstep]. }
  exact (ND_ForallE _ _ _ _ (TyList tau) phi w Hw Hall).
Qed.

(* ========================================================================= *)
(* 4. Constructive TyTwo Exhaustion and Boolean Algebra in [IPV]             *)
(* ========================================================================= *)

Local Lemma two_exhaust_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hexh : muIPV_nd G Delta
    (FmOr (FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0))))
          (FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0))))))
    by (apply ND_Ax; [exact HDel | apply Ax_D3_Exhaust; exact Hb]).
  assert (HwGoal : wf_fm G (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT))) by solve_wf.
  eapply ND_OrE; [exact Hexh | |].
  - set (ExL := FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0)))).
    assert (HwExL : wf_fm G ExL)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hb | apply WF_Eq; [solve_ht | apply T_Inl; [reflexivity | solve_ht]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExL :: Delta) TyOne TyTwo b _ (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)));
      [exact HwGoal | exact Hb | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
    set (G1 := TyOne :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift b)
               :: FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0))
               :: map fm_shift (ExL :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by solve_ht.
    assert (Hb1 : has_type G1 (tm_shift b) TyTwo) by solve_ht.
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [solve_wf | constructor; [apply WF_Eq; [exact Hb1 | apply T_Inl; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    assert (Hu : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply Ax_D1_One; exact Hu0]).
    pose proof (ipv_eq_cong G1 D1 TyOne TyTwo (TmInl TyOne TyOne (TmVar 0)) (TmVar 0) TmUnit
                  ltac:(solve_ht) Hu) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    change (fm_shift (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)))
      with (FmOr (FmEq TyTwo (tm_shift b) TmFF) (FmEq TyTwo (tm_shift b) TmTT)).
    apply ND_OrI1; [solve_wf |].
    eapply ipv_eq_trans; [apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hc].
  - set (ExR := FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hb | apply WF_Eq; [solve_ht | apply T_Inr; [reflexivity | solve_ht]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExR :: Delta) TyOne TyTwo b _ (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)));
      [exact HwGoal | exact Hb | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
    set (G1 := TyOne :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift b)
               :: FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0))
               :: map fm_shift (ExR :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by solve_ht.
    assert (Hb1 : has_type G1 (tm_shift b) TyTwo) by solve_ht.
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [solve_wf | constructor; [apply WF_Eq; [exact Hb1 | apply T_Inr; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    assert (Hu : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply Ax_D1_One; exact Hu0]).
    pose proof (ipv_eq_cong G1 D1 TyOne TyTwo (TmInr TyOne TyOne (TmVar 0)) (TmVar 0) TmUnit
                  ltac:(solve_ht) Hu) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    change (fm_shift (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)))
      with (FmOr (FmEq TyTwo (tm_shift b) TmFF) (FmEq TyTwo (tm_shift b) TmTT)).
    apply ND_OrI2; [solve_wf |].
    eapply ipv_eq_trans; [apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hc].
Qed.

Local Lemma two_cases_eq_nd : forall G Delta b psi,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G (FmEq TyTwo b TmFF :: Delta) psi ->
  muIPV_nd G (FmEq TyTwo b TmTT :: Delta) psi ->
  muIPV_nd G Delta psi.
Proof.
  intros G Delta b psi HDel Hb Hff Htt.
  eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact Hb] | exact Hff | exact Htt].
Qed.

Local Lemma two_ind_nd : forall G Delta P b,
  Forall (wf_fm G) Delta ->
  wf_fm (TyTwo :: G) P ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (fm_subst0 TmFF P) ->
  muIPV_nd G Delta (fm_subst0 TmTT P) ->
  muIPV_nd G Delta (fm_subst0 b P).
Proof.
  intros G Delta P b HDel HP Hb Hff Htt.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  eapply two_cases_eq_nd; [exact HDel | exact Hb | |].
  - eapply ND_EqE; [exact HP | apply ipv_eq_sym, ND_Hyp; [exact Hctx | solve_del | left; reflexivity] |].
    apply ipv_weaken1; [solve_wf | exact Hff].
  - eapply ND_EqE; [exact HP | apply ipv_eq_sym, ND_Hyp; [exact Hctx | solve_del | left; reflexivity] |].
    apply ipv_weaken1; [solve_wf | exact Htt].
Qed.

Local Lemma ff_neq_tt_elim_nd : forall G Delta psi,
  wf_fm G psi ->
  muIPV_nd G Delta (FmEq TyTwo TmFF TmTT) ->
  muIPV_nd G Delta psi.
Proof.
  intros G Delta psi Hpsi Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [HDel _]].
  apply ND_BotE; [exact Hpsi |].
  eapply ND_ImpE;
    [ apply ND_Ax; [exact HDel | apply (Ax_D3_Disj Intuitionistic G TyOne TyOne TmUnit TmUnit (T_Unit G Hctx) (T_Unit G Hctx))]
    | exact Heq ].
Qed.

Local Lemma case_ff_nd : forall G Delta rho u v,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  has_type (TyOne :: G) u rho ->
  has_type (TyOne :: G) v rho ->
  muIPV_nd G Delta (FmEq rho (TmCase TmFF u v) (tm_subst0 TmUnit u)).
Proof.
  intros G Delta rho u v Hctx HDel Hu Hv.
  apply ND_Ax; [exact HDel | apply (Ax_D3_BetaL Intuitionistic G TyOne TyOne rho TmUnit u v eq_refl (T_Unit G Hctx) Hu Hv)].
Qed.

Local Lemma case_tt_nd : forall G Delta rho u v,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  has_type (TyOne :: G) u rho ->
  has_type (TyOne :: G) v rho ->
  muIPV_nd G Delta (FmEq rho (TmCase TmTT u v) (tm_subst0 TmUnit v)).
Proof.
  intros G Delta rho u v Hctx HDel Hu Hv.
  apply ND_Ax; [exact HDel | apply (Ax_D3_BetaR Intuitionistic G TyOne TyOne rho TmUnit u v eq_refl (T_Unit G Hctx) Hu Hv)].
Qed.

Local Transparent __bnot __band __bor __bxor __beq.

Local Lemma bnot_ff_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (__bnot TmFF) TmTT).
Proof.
  intros G Delta Hctx HDel; unfold __bnot.
  exact (case_ff_nd G Delta TyTwo TmTT TmFF Hctx HDel ltac:(solve_ht) ltac:(solve_ht)).
Qed.

Local Lemma bnot_tt_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (__bnot TmTT) TmFF).
Proof.
  intros G Delta Hctx HDel; unfold __bnot.
  exact (case_tt_nd G Delta TyTwo TmTT TmFF Hctx HDel ltac:(solve_ht) ltac:(solve_ht)).
Qed.

Local Lemma band_ff_l_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__band TmFF b) TmFF).
Proof.
  intros G Delta b HDel Hb; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx; unfold __band.
  exact (case_ff_nd G Delta TyTwo TmFF (tm_shift b) Hctx HDel ltac:(solve_ht) ltac:(solve_ht)).
Qed.

Local Lemma band_tt_l_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__band TmTT b) b).
Proof.
  intros G Delta b HDel Hb; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx; unfold __band.
  pose proof (case_tt_nd G Delta TyTwo TmFF (tm_shift b) Hctx HDel ltac:(solve_ht) ltac:(solve_ht)) as Hc.
  rewrite tm_subst0_shift in Hc; exact Hc.
Qed.

Local Lemma bxor_ff_l_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__bxor TmFF b) b).
Proof.
  intros G Delta b HDel Hb; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx; unfold __bxor.
  pose proof (case_ff_nd G Delta TyTwo (tm_shift b) (tm_shift (__bnot b)) Hctx HDel ltac:(solve_ht) ltac:(solve_ht)) as Hc.
  rewrite tm_subst0_shift in Hc; exact Hc.
Qed.

Local Lemma bxor_tt_l_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__bxor TmTT b) (__bnot b)).
Proof.
  intros G Delta b HDel Hb; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx; unfold __bxor.
  pose proof (case_tt_nd G Delta TyTwo (tm_shift b) (tm_shift (__bnot b)) Hctx HDel ltac:(solve_ht) ltac:(solve_ht)) as Hc.
  rewrite tm_subst0_shift in Hc; exact Hc.
Qed.

Local Lemma beq_ff_l_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__beq TmFF b) (__bnot b)).
Proof.
  intros G Delta b HDel Hb; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx; unfold __beq.
  pose proof (case_ff_nd G Delta TyTwo (tm_shift (__bnot b)) (tm_shift b) Hctx HDel ltac:(solve_ht) ltac:(solve_ht)) as Hc.
  rewrite tm_subst0_shift in Hc; exact Hc.
Qed.

Local Lemma beq_tt_l_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__beq TmTT b) b).
Proof.
  intros G Delta b HDel Hb; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx; unfold __beq.
  pose proof (case_tt_nd G Delta TyTwo (tm_shift (__bnot b)) (tm_shift b) Hctx HDel ltac:(solve_ht) ltac:(solve_ht)) as Hc.
  rewrite tm_subst0_shift in Hc; exact Hc.
Qed.

Local Opaque __bnot __band __bor __bxor __beq.

Local Lemma bxor_ff_ff_nd : forall G Delta, wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (__bxor TmFF TmFF) TmFF).
Proof. intros; apply bxor_ff_l_nd; [assumption | solve_ht]. Qed.

Local Lemma bxor_ff_tt_nd : forall G Delta, wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (__bxor TmFF TmTT) TmTT).
Proof. intros; apply bxor_ff_l_nd; [assumption | solve_ht]. Qed.

Local Lemma bxor_tt_ff_nd : forall G Delta, wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (__bxor TmTT TmFF) TmTT).
Proof. intros; eapply ipv_eq_trans; [apply bxor_tt_l_nd; [assumption | solve_ht] | apply bnot_ff_nd; assumption]. Qed.

Local Lemma bxor_tt_tt_nd : forall G Delta, wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (__bxor TmTT TmTT) TmFF).
Proof. intros; eapply ipv_eq_trans; [apply bxor_tt_l_nd; [assumption | solve_ht] | apply bnot_tt_nd; assumption]. Qed.

Local Lemma beq_ff_ff_nd : forall G Delta, wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (__beq TmFF TmFF) TmTT).
Proof. intros; eapply ipv_eq_trans; [apply beq_ff_l_nd; [assumption | solve_ht] | apply bnot_ff_nd; assumption]. Qed.

Local Lemma beq_ff_tt_nd : forall G Delta, wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (__beq TmFF TmTT) TmFF).
Proof. intros; eapply ipv_eq_trans; [apply beq_ff_l_nd; [assumption | solve_ht] | apply bnot_tt_nd; assumption]. Qed.

Local Lemma beq_tt_ff_nd : forall G Delta, wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (__beq TmTT TmFF) TmFF).
Proof. intros; apply beq_tt_l_nd; [assumption | solve_ht]. Qed.

Local Lemma beq_tt_tt_nd : forall G Delta, wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (__beq TmTT TmTT) TmTT).
Proof. intros; apply beq_tt_l_nd; [assumption | solve_ht]. Qed.

Local Ltac eval_ground_two :=
  repeat first
    [ eapply ipv_eq_trans; [apply bxor_ff_ff_nd; [solve_ctx | solve_del] | ]
    | eapply ipv_eq_trans; [apply bxor_ff_tt_nd; [solve_ctx | solve_del] | ]
    | eapply ipv_eq_trans; [apply bxor_tt_ff_nd; [solve_ctx | solve_del] | ]
    | eapply ipv_eq_trans; [apply bxor_tt_tt_nd; [solve_ctx | solve_del] | ]
    | eapply ipv_eq_trans; [apply beq_ff_ff_nd; [solve_ctx | solve_del] | ]
    | eapply ipv_eq_trans; [apply beq_ff_tt_nd; [solve_ctx | solve_del] | ]
    | eapply ipv_eq_trans; [apply beq_tt_ff_nd; [solve_ctx | solve_del] | ]
    | eapply ipv_eq_trans; [apply beq_tt_tt_nd; [solve_ctx | solve_del] | ]
    | eapply ipv_eq_trans; [apply band_ff_l_nd; [solve_del | solve_ht] | ]
    | eapply ipv_eq_trans; [apply band_tt_l_nd; [solve_del | solve_ht] | ]
    | apply ND_EqI; [solve_del | solve_ht] ];
  try (apply ipv_eq_sym; first
    [ apply bxor_ff_ff_nd; [solve_ctx | solve_del]
    | apply bxor_ff_tt_nd; [solve_ctx | solve_del]
    | apply bxor_tt_ff_nd; [solve_ctx | solve_del]
    | apply bxor_tt_tt_nd; [solve_ctx | solve_del] ]).

Local Lemma beq_refl_nd : forall G Delta a,
  Forall (wf_fm G) Delta -> has_type G a TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__beq a a) TmTT).
Proof.
  intros G Delta a HDel Ha; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  replace (FmEq TyTwo (__beq a a) TmTT) with (fm_subst0 a (FmEq TyTwo (__beq (TmVar 0) (TmVar 0)) TmTT))
    by (simp_sub; reflexivity).
  apply two_ind_nd; [exact HDel | solve_wf | exact Ha | simp_sub; apply beq_ff_ff_nd; auto | simp_sub; apply beq_tt_tt_nd; auto].
Qed.

Local Lemma beq_eq_tt_nd : forall G Delta a b,
  Forall (wf_fm G) Delta -> has_type G a TyTwo -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__beq a b) TmTT) ->
  muIPV_nd G Delta (FmEq TyTwo a b).
Proof.
  intros G Delta a b HDel Ha Hb Heq.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  assert (Himp : muIPV_nd G Delta (FmImp (FmEq TyTwo (__beq a b) TmTT) (FmEq TyTwo a b))).
  { replace (FmImp (FmEq TyTwo (__beq a b) TmTT) (FmEq TyTwo a b))
      with (fm_subst0 a (FmImp (FmEq TyTwo (__beq (TmVar 0) (tm_shift b)) TmTT) (FmEq TyTwo (TmVar 0) (tm_shift b))))
      by (simp_sub; reflexivity).
    apply two_ind_nd; [exact HDel | solve_wf | exact Ha | simp_sub | simp_sub].
    - replace (FmImp (FmEq TyTwo (__beq TmFF b) TmTT) (FmEq TyTwo TmFF b))
        with (fm_subst0 b (FmImp (FmEq TyTwo (__beq TmFF (TmVar 0)) TmTT) (FmEq TyTwo TmFF (TmVar 0))))
        by (simp_sub; reflexivity).
      apply two_ind_nd; [exact HDel | solve_wf | exact Hb | simp_sub | simp_sub].
      + apply ND_ImpI; [solve_wf | apply ND_EqI; [solve_del | solve_ht]].
      + apply ND_ImpI; [solve_wf |].
        apply ff_neq_tt_elim_nd; [solve_wf |].
        eapply ipv_eq_trans; [apply ipv_eq_sym, beq_ff_tt_nd; [exact Hctx | solve_del] | apply ND_Hyp; [exact Hctx | solve_del | left; reflexivity]].
    - replace (FmImp (FmEq TyTwo (__beq TmTT b) TmTT) (FmEq TyTwo TmTT b))
        with (fm_subst0 b (FmImp (FmEq TyTwo (__beq TmTT (TmVar 0)) TmTT) (FmEq TyTwo TmTT (TmVar 0))))
        by (simp_sub; reflexivity).
      apply two_ind_nd; [exact HDel | solve_wf | exact Hb | simp_sub | simp_sub].
      + apply ND_ImpI; [solve_wf |].
        apply ff_neq_tt_elim_nd; [solve_wf |].
        eapply ipv_eq_trans; [apply ipv_eq_sym, beq_tt_ff_nd; [exact Hctx | solve_del] | apply ND_Hyp; [exact Hctx | solve_del | left; reflexivity]].
      + apply ND_ImpI; [solve_wf | apply ND_EqI; [solve_del | solve_ht]]. }
  eapply ND_ImpE; [exact Himp | exact Heq].
Qed.

Local Lemma band_tt_intro_nd : forall G Delta a b,
  muIPV_nd G Delta (FmEq TyTwo a TmTT) ->
  muIPV_nd G Delta (FmEq TyTwo b TmTT) ->
  muIPV_nd G Delta (FmEq TyTwo (__band a b) TmTT).
Proof.
  intros G Delta a b Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [HDel _]].
  eapply ipv_eq_trans; [apply ipv_band_cong; [exact Ha | exact Hb] | apply band_tt_l_nd; [exact HDel | solve_ht]].
Qed.

Local Lemma band_eq_tt_1_nd : forall G Delta a b,
  has_type G a TyTwo -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__band a b) TmTT) ->
  muIPV_nd G Delta (FmEq TyTwo a TmTT).
Proof.
  intros G Delta a b Ha Hb Hband.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hband) as [Hctx [HDel _]].
  eapply two_cases_eq_nd with (b := a); [exact HDel | exact Ha | | apply ND_Hyp; [exact Hctx | solve_del | left; reflexivity]].
  set (D1 := FmEq TyTwo a TmFF :: Delta).
  assert (Heq_ff : muIPV_nd G D1 (FmEq TyTwo (__band a b) TmFF)).
  { eapply ipv_eq_trans.
    - apply ipv_band_cong; [apply ND_Hyp; [exact Hctx | solve_del | left; reflexivity] | apply ND_EqI; [solve_del | exact Hb]].
    - apply band_ff_l_nd; [solve_del | exact Hb]. }
  apply ff_neq_tt_elim_nd; [solve_wf |].
  eapply ipv_eq_trans; [apply ipv_eq_sym, Heq_ff | apply ipv_weaken1; [solve_wf | exact Hband]].
Qed.

Local Lemma band_eq_tt_2_nd : forall G Delta a b,
  has_type G a TyTwo -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__band a b) TmTT) ->
  muIPV_nd G Delta (FmEq TyTwo b TmTT).
Proof.
  intros G Delta a b Ha Hb Hband.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hband) as [Hctx [HDel _]].
  pose proof (band_eq_tt_1_nd G Delta a b Ha Hb Hband) as Ha_tt.
  assert (H1 : muIPV_nd G Delta (FmEq TyTwo (__band TmTT b) (__band a b)))
    by (apply ipv_band_cong; [apply ipv_eq_sym, Ha_tt | apply ND_EqI; [exact HDel | exact Hb]]).
  eapply ipv_eq_trans; [apply ipv_eq_sym, band_tt_l_nd; [exact HDel | exact Hb] |].
  eapply ipv_eq_trans; [exact H1 | exact Hband].
Qed.

Local Lemma bxor_comm_prv :
  muIPV_prv [TyTwo; TyTwo] (FmEq TyTwo (__bxor (TmVar 0) (TmVar 1)) (__bxor (TmVar 1) (TmVar 0))).
Proof.
  apply ipv_to_prv.
  replace (FmEq TyTwo (__bxor (TmVar 0) (TmVar 1)) (__bxor (TmVar 1) (TmVar 0)))
    with (fm_subst0 (TmVar 0) (FmEq TyTwo (__bxor (TmVar 0) (TmVar 2)) (__bxor (TmVar 2) (TmVar 0))))
    by (simp_sub; reflexivity).
  apply two_ind_nd; [solve_del | solve_wf | solve_ht | simp_sub | simp_sub];
    [ replace (FmEq TyTwo (__bxor TmFF (TmVar 1)) (__bxor (TmVar 1) TmFF))
        with (fm_subst0 (TmVar 1) (FmEq TyTwo (__bxor TmFF (TmVar 0)) (__bxor (TmVar 0) TmFF)))
        by (simp_sub; reflexivity)
    | replace (FmEq TyTwo (__bxor TmTT (TmVar 1)) (__bxor (TmVar 1) TmTT))
        with (fm_subst0 (TmVar 1) (FmEq TyTwo (__bxor TmTT (TmVar 0)) (__bxor (TmVar 0) TmTT)))
        by (simp_sub; reflexivity) ];
    (apply two_ind_nd; [solve_del | solve_wf | solve_ht | simp_sub; eval_ground_two | simp_sub; eval_ground_two]).
Qed.

Local Lemma bxor_assoc_prv :
  muIPV_prv [TyTwo; TyTwo; TyTwo]
    (FmEq TyTwo (__bxor (__bxor (TmVar 0) (TmVar 1)) (TmVar 2))
                (__bxor (TmVar 0) (__bxor (TmVar 1) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  pose (check_b2 := fun (b0 b1 : tm) =>
    FmEq TyTwo (__bxor (__bxor b0 b1) (TmVar 2)) (__bxor b0 (__bxor b1 (TmVar 2)))).
  assert (Hground : forall b0 b1,
    has_type [TyTwo; TyTwo; TyTwo] b0 TyTwo ->
    has_type [TyTwo; TyTwo; TyTwo] b1 TyTwo ->
    (b0 = TmFF \/ b0 = TmTT) ->
    (b1 = TmFF \/ b1 = TmTT) ->
    muIPV_nd [TyTwo; TyTwo; TyTwo] [] (check_b2 b0 b1)).
  { intros b0 b1 _ _ [-> | ->] [-> | ->]; unfold check_b2;
      [ replace (FmEq TyTwo (__bxor (__bxor TmFF TmFF) (TmVar 2)) (__bxor TmFF (__bxor TmFF (TmVar 2))))
          with (fm_subst0 (TmVar 2) (FmEq TyTwo (__bxor (__bxor TmFF TmFF) (TmVar 0)) (__bxor TmFF (__bxor TmFF (TmVar 0))))) by (simp_sub; reflexivity)
      | replace (FmEq TyTwo (__bxor (__bxor TmFF TmTT) (TmVar 2)) (__bxor TmFF (__bxor TmTT (TmVar 2))))
          with (fm_subst0 (TmVar 2) (FmEq TyTwo (__bxor (__bxor TmFF TmTT) (TmVar 0)) (__bxor TmFF (__bxor TmTT (TmVar 0))))) by (simp_sub; reflexivity)
      | replace (FmEq TyTwo (__bxor (__bxor TmTT TmFF) (TmVar 2)) (__bxor TmTT (__bxor TmFF (TmVar 2))))
          with (fm_subst0 (TmVar 2) (FmEq TyTwo (__bxor (__bxor TmTT TmFF) (TmVar 0)) (__bxor TmTT (__bxor TmFF (TmVar 0))))) by (simp_sub; reflexivity)
      | replace (FmEq TyTwo (__bxor (__bxor TmTT TmTT) (TmVar 2)) (__bxor TmTT (__bxor TmTT (TmVar 2))))
          with (fm_subst0 (TmVar 2) (FmEq TyTwo (__bxor (__bxor TmTT TmTT) (TmVar 0)) (__bxor TmTT (__bxor TmTT (TmVar 0))))) by (simp_sub; reflexivity) ];
      (apply two_ind_nd; [solve_del | solve_wf | solve_ht | simp_sub | simp_sub]);
      (eapply ipv_eq_trans;
        [ apply ipv_bxor_cong; [eval_ground_two | apply ND_EqI; [solve_del | solve_ht]]
        | eapply ipv_eq_trans;
            [ first [ apply bxor_ff_ff_nd | apply bxor_ff_tt_nd | apply bxor_tt_ff_nd | apply bxor_tt_tt_nd ]; [solve_ctx | solve_del]
            | apply ipv_eq_sym;
              eapply ipv_eq_trans;
                [ apply ipv_bxor_cong; [apply ND_EqI; [solve_del | solve_ht] | eval_ground_two]
                | first [ apply bxor_ff_ff_nd | apply bxor_ff_tt_nd | apply bxor_tt_ff_nd | apply bxor_tt_tt_nd ]; [solve_ctx | solve_del] ] ] ]). }
  replace (FmEq TyTwo (__bxor (__bxor (TmVar 0) (TmVar 1)) (TmVar 2)) (__bxor (TmVar 0) (__bxor (TmVar 1) (TmVar 2))))
    with (fm_subst0 (TmVar 0) (FmEq TyTwo (__bxor (__bxor (TmVar 0) (TmVar 2)) (TmVar 3)) (__bxor (TmVar 0) (__bxor (TmVar 2) (TmVar 3)))))
    by (simp_sub; reflexivity).
  apply two_ind_nd; [solve_del | solve_wf | solve_ht | simp_sub | simp_sub].
  - replace (FmEq TyTwo (__bxor (__bxor TmFF (TmVar 1)) (TmVar 2)) (__bxor TmFF (__bxor (TmVar 1) (TmVar 2))))
      with (fm_subst0 (TmVar 1) (FmEq TyTwo (__bxor (__bxor TmFF (TmVar 0)) (TmVar 3)) (__bxor TmFF (__bxor (TmVar 0) (TmVar 3)))))
      by (simp_sub; reflexivity).
    apply two_ind_nd; [solve_del | solve_wf | solve_ht | simp_sub; apply Hground; auto; solve_ht | simp_sub; apply Hground; auto; solve_ht].
  - replace (FmEq TyTwo (__bxor (__bxor TmTT (TmVar 1)) (TmVar 2)) (__bxor TmTT (__bxor (TmVar 1) (TmVar 2))))
      with (fm_subst0 (TmVar 1) (FmEq TyTwo (__bxor (__bxor TmTT (TmVar 0)) (TmVar 3)) (__bxor TmTT (__bxor (TmVar 0) (TmVar 3)))))
      by (simp_sub; reflexivity).
    apply two_ind_nd; [solve_del | solve_wf | solve_ht | simp_sub; apply Hground; auto; solve_ht | simp_sub; apply Hground; auto; solve_ht].
Qed.

Local Lemma bxor_invol_l_prv :
  muIPV_prv [TyTwo; TyTwo]
    (FmEq TyTwo (__bxor (TmVar 0) (__bxor (TmVar 0) (TmVar 1))) (TmVar 1)).
Proof.
  apply ipv_to_prv.
  replace (FmEq TyTwo (__bxor (TmVar 0) (__bxor (TmVar 0) (TmVar 1))) (TmVar 1))
    with (fm_subst0 (TmVar 0) (FmEq TyTwo (__bxor (TmVar 0) (__bxor (TmVar 0) (TmVar 2))) (TmVar 2)))
    by (simp_sub; reflexivity).
  apply two_ind_nd; [solve_del | solve_wf | solve_ht | simp_sub | simp_sub].
  - eapply ipv_eq_trans; [apply bxor_ff_l_nd; [solve_del | solve_ht] | apply bxor_ff_l_nd; [solve_del | solve_ht]].
  - replace (FmEq TyTwo (__bxor TmTT (__bxor TmTT (TmVar 1))) (TmVar 1))
      with (fm_subst0 (TmVar 1) (FmEq TyTwo (__bxor TmTT (__bxor TmTT (TmVar 0))) (TmVar 0)))
      by (simp_sub; reflexivity).
    apply two_ind_nd; [solve_del | solve_wf | solve_ht | simp_sub | simp_sub].
    + eapply ipv_eq_trans; [apply ipv_bxor_cong; [apply ND_EqI; [solve_del | solve_ht] | apply bxor_tt_ff_nd; [solve_ctx | solve_del]] | apply bxor_tt_tt_nd; [solve_ctx | solve_del]].
    + eapply ipv_eq_trans; [apply ipv_bxor_cong; [apply ND_EqI; [solve_del | solve_ht] | apply bxor_tt_tt_nd; [solve_ctx | solve_del]] | apply bxor_tt_ff_nd; [solve_ctx | solve_del]].
Qed.

Local Lemma bxor_cancel_l_nd : forall G Delta u v w,
  has_type G u TyTwo -> has_type G v TyTwo -> has_type G w TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__bxor u v) (__bxor u w)) ->
  muIPV_nd G Delta (FmEq TyTwo v w).
Proof.
  intros G Delta u v w Hu Hv Hw Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [HDel _]].
  pose proof (ipv_inst2 G Delta TyTwo TyTwo u v _ HDel Hu Hv bxor_invol_l_prv) as H1;
    unfold fm_subst in H1; rewrite !tm_subst_bxor in H1; simpl in H1.
  pose proof (ipv_inst2 G Delta TyTwo TyTwo u w _ HDel Hu Hw bxor_invol_l_prv) as H2;
    unfold fm_subst in H2; rewrite !tm_subst_bxor in H2; simpl in H2.
  eapply ipv_eq_trans; [apply ipv_eq_sym, H1 |].
  eapply ipv_eq_trans; [apply ipv_bxor_cong; [apply ND_EqI; [exact HDel | exact Hu] | exact Heq] | exact H2].
Qed.

Local Lemma bxor_4swap_nd : forall G Delta a b c d,
  Forall (wf_fm G) Delta ->
  has_type G a TyTwo -> has_type G b TyTwo -> has_type G c TyTwo -> has_type G d TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__bxor (__bxor a b) (__bxor c d)) (__bxor (__bxor a c) (__bxor b d))).
Proof.
  intros G Delta a b c d HDel Ha Hb Hc Hd.
  pose proof (ipv_inst3 G Delta TyTwo TyTwo TyTwo a b (__bxor c d) _ HDel Ha Hb ltac:(solve_ht) bxor_assoc_prv) as H1;
    unfold fm_subst in H1; rewrite !tm_subst_bxor in H1; simpl in H1.
  pose proof (ipv_inst3 G Delta TyTwo TyTwo TyTwo b c d _ HDel Hb Hc Hd bxor_assoc_prv) as H2;
    unfold fm_subst in H2; rewrite !tm_subst_bxor in H2; simpl in H2.
  pose proof (ipv_inst2 G Delta TyTwo TyTwo b c _ HDel Hb Hc bxor_comm_prv) as H3;
    unfold fm_subst in H3; rewrite !tm_subst_bxor in H3; simpl in H3.
  pose proof (ipv_inst3 G Delta TyTwo TyTwo TyTwo c b d _ HDel Hc Hb Hd bxor_assoc_prv) as H4;
    unfold fm_subst in H4; rewrite !tm_subst_bxor in H4; simpl in H4.
  pose proof (ipv_inst3 G Delta TyTwo TyTwo TyTwo a c (__bxor b d) _ HDel Ha Hc ltac:(solve_ht) bxor_assoc_prv) as H5;
    unfold fm_subst in H5; rewrite !tm_subst_bxor in H5; simpl in H5.
  assert (Hbc : muIPV_nd G Delta (FmEq TyTwo (__bxor b (__bxor c d)) (__bxor c (__bxor b d)))).
  { eapply ipv_eq_trans; [apply ipv_eq_sym, H2 |].
    eapply ipv_eq_trans; [apply ipv_bxor_cong; [exact H3 | apply ND_EqI; [exact HDel | exact Hd]] | exact H4]. }
  eapply ipv_eq_trans; [exact H1 |].
  eapply ipv_eq_trans; [apply ipv_bxor_cong; [apply ND_EqI; [exact HDel | exact Ha] | exact Hbc] |].
  apply ipv_eq_sym; exact H5.
Qed.

(* ========================================================================= *)
(* 5. N1 Semiring Multiplication, Order, and Structural Norm Lower Bounds    *)
(* ========================================================================= *)

Local Lemma zero_sub_n1_nd : forall G Delta n,
  Forall (wf_fm G) Delta -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 TmZeroN1 n).
Proof.
  intros G Delta n HDel Hn; pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 TmZeroN1 n _ HDel (has_type_ZeroN1 G Hctx) Hn le_add_r_prv) as Hle; simpl in Hle.
  eapply ipv_sub_eq_r; [apply ND_Ax; [exact HDel | apply Ax_N1_AddZero; exact Hn] | exact Hle].
Qed.

Local Lemma add_le_mono_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmSub TyN1 TyN1 a1 a2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b1 b2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd a1 b1) (TmAdd a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [_ [HDel Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  destruct (wf_sub_inv Hwa) as [Hta1 Hta2]; destruct (wf_sub_inv Hwb) as [Htb1 Htb2].
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a1 a2 b1 _ HDel Hta1 Hta2 Htb1 add_le_mono_r_prv) as Hr; simpl in Hr.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a2 b1 b2 _ HDel Hta2 Htb1 Htb2 add_le_mono_l_prv) as Hl; simpl in Hl.
  eapply ipv_sub_trans; [eapply ND_ImpE; [exact Hr | exact Ha] | eapply ND_ImpE; [exact Hl | exact Hb]].
Qed.

Local Lemma mul_zero_r_prv :
  muIPV_prv [TyN1] (FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1).
Proof.
  apply (n1_ind_apply [] (FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1));
    [solve_wf | solve_d0 | simp_sub | simp_sub].
  - apply ND_Ax; [solve_del | apply Ax_N1_MulZero; solve_ht].
  - eapply ipv_eq_trans; [apply ND_Ax; [solve_del | apply Ax_N1_MulSucc; solve_ht] |].
    eapply ipv_eq_trans; [apply ND_Ax; [solve_del | apply Ax_N1_AddZero; solve_ht] |].
    apply ND_Hyp; [solve_ctx | solve_del | left; reflexivity].
Qed.

Local Lemma mul_succ_r_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
               (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                      (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))));
    [solve_wf | solve_d0 | simp_sub | simp_sub].
  - eapply ipv_eq_trans; [apply ND_Ax; [solve_del | apply Ax_N1_MulZero; solve_ht] |].
    apply ipv_eq_sym.
    eapply ipv_eq_trans; [apply ND_Ax; [solve_del | apply Ax_N1_AddZero; solve_ht] |].
    apply ND_Ax; [solve_del | apply Ax_N1_MulZero; solve_ht].
  - set (G1 := [TyN1; TyN1]).
    set (D1 := [FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1))) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1))) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
    assert (HL1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                                            (TmSucc (TmAdd (TmVar 1) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))))).
    { eapply ipv_eq_trans; [apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ht] |].
      eapply ipv_eq_trans; [apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ht] | exact HIH] |].
      apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ht]. }
    assert (HR1 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmMul (TmSucc (TmVar 0)) (TmVar 1)))
                                            (TmSucc (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))))))).
    { eapply ipv_eq_trans; [apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ht] | apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ht]] |].
      apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ht]. }
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 1) (TmVar 0) (TmMul (TmVar 0) (TmVar 1)) _ HD1 ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) add_assoc_prv) as Ha1; simpl in Ha1.
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD1 ltac:(solve_ht) ltac:(solve_ht) add_comm_prv) as Hc; simpl in Hc.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 0) (TmVar 1) (TmMul (TmVar 0) (TmVar 1)) _ HD1 ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) add_assoc_prv) as Ha2; simpl in Ha2.
    assert (Hmid : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmVar 1) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))
                                             (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))).
    { eapply ipv_eq_trans; [apply ipv_eq_sym, Ha1 |].
      eapply ipv_eq_trans; [apply ipv_add_cong; [exact Hc | apply ND_EqI; [exact HD1 | solve_ht]] | exact Ha2]. }
    eapply ipv_eq_trans; [exact HL1 |].
    eapply ipv_eq_trans; [apply ipv_succ_cong, Hmid | apply ipv_eq_sym, HR1].
Qed.

Local Lemma mul_comm_prv :
  muIPV_prv [TyN1; TyN1] (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))).
Proof.
  apply (n1_ind_apply [TyN1] (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))));
    [solve_wf | solve_d0 | simp_sub | simp_sub].
  - eapply ipv_eq_trans; [apply ND_Ax; [solve_del | apply Ax_N1_MulZero; solve_ht] |].
    apply ipv_eq_sym.
    pose proof (ipv_inst1 [TyN1] [] TyN1 (TmVar 0) _ ltac:(solve_del) ltac:(solve_ht) mul_zero_r_prv) as H0; simpl in H0; exact H0.
  - set (G1 := [TyN1; TyN1]).
    set (D1 := [FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD1 ltac:(solve_ht) ltac:(solve_ht) mul_succ_r_prv) as Hsr; simpl in Hsr.
    eapply ipv_eq_trans; [apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ht] |].
    eapply ipv_eq_trans;
      [ apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ht] | apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]]
      | apply ipv_eq_sym, Hsr ].
Qed.

Local Lemma mul_add_distr_r_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
               (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                      (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))));
    [solve_wf | solve_d0 | simp_sub | simp_sub].
  - eapply ipv_eq_trans;
      [ apply ipv_mul_cong; [apply ND_Ax; [solve_del | apply Ax_N1_AddZero; solve_ht] | apply ND_EqI; [solve_del | solve_ht]] |].
    apply ipv_eq_sym.
    eapply ipv_eq_trans;
      [ apply ipv_add_cong; [apply ND_Ax; [solve_del | apply Ax_N1_MulZero; solve_ht] | apply ND_EqI; [solve_del | solve_ht]]
      | apply ND_Ax; [solve_del | apply Ax_N1_AddZero; solve_ht] ].
  - set (G1 := [TyN1; TyN1; TyN1]).
    set (D1 := [FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                          (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 2) (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)) _ HD1 ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) add_assoc_prv) as Hassoc; simpl in Hassoc.
    eapply ipv_eq_trans;
      [ apply ipv_mul_cong; [apply ND_Ax; [exact HD1 | apply Ax_N1_AddSucc; solve_ht] | apply ND_EqI; [exact HD1 | solve_ht]] |].
    eapply ipv_eq_trans; [apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ht] |].
    eapply ipv_eq_trans;
      [ apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ht] | apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]] |].
    eapply ipv_eq_trans; [apply ipv_eq_sym, Hassoc |].
    apply ipv_add_cong; [apply ipv_eq_sym, ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ht] | apply ND_EqI; [exact HD1 | solve_ht]].
Qed.

Local Lemma mul_assoc_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
               (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
                      (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2)))));
    [solve_wf | solve_d0 | simp_sub | simp_sub].
  - eapply ipv_eq_trans;
      [ apply ipv_mul_cong; [apply ND_Ax; [solve_del | apply Ax_N1_MulZero; solve_ht] | apply ND_EqI; [solve_del | solve_ht]] |].
    eapply ipv_eq_trans; [apply ND_Ax; [solve_del | apply Ax_N1_MulZero; solve_ht] |].
    apply ipv_eq_sym, ND_Ax; [solve_del | apply Ax_N1_MulZero; solve_ht].
  - set (G1 := [TyN1; TyN1; TyN1]).
    set (D1 := [FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
                          (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2)))]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 1) (TmMul (TmVar 0) (TmVar 1)) (TmVar 2) _ HD1 ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) mul_add_distr_r_prv) as Hdist; simpl in Hdist.
    eapply ipv_eq_trans;
      [ apply ipv_mul_cong; [apply ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ht] | apply ND_EqI; [exact HD1 | solve_ht]] |].
    eapply ipv_eq_trans; [exact Hdist |].
    eapply ipv_eq_trans;
      [ apply ipv_add_cong; [apply ND_EqI; [exact HD1 | solve_ht] | apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]] |].
    apply ipv_eq_sym, ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ht].
Qed.

Local Lemma mul_le_mono_l_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
           (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
                  (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2)))));
    [solve_wf | solve_d0 | simp_sub | simp_sub].
  - apply ND_ImpI; [solve_wf |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym, ND_Ax; [solve_del | apply Ax_N1_MulZero; solve_ht] |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym, ND_Ax; [solve_del | apply Ax_N1_MulZero; solve_ht] |].
    apply sub_refl_nd; [reflexivity | solve_del | solve_ht].
  - set (G1 := [TyN1; TyN1; TyN1]).
    set (IHf := FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
                      (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2)))).
    apply ND_ImpI; [solve_wf |].
    set (D1 := [FmSub TyN1 TyN1 (TmVar 1) (TmVar 2); IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by solve_del.
    assert (H12 : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2)))
      by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
    assert (Hm : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2))))
      by (eapply ND_ImpE; [apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity] | exact H12]).
    eapply ipv_sub_eq_r; [apply ipv_eq_sym, ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ht] |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym, ND_Ax; [exact HD1 | apply Ax_N1_MulSucc; solve_ht] |].
    apply add_le_mono_nd; [exact H12 | exact Hm].
Qed.

Local Lemma n_le_norm_n_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))));
    [solve_wf | solve_d0 | simp_sub | simp_sub].
  - apply zero_sub_n1_nd; [solve_del | solve_ht].
  - set (D1 := [FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))]).
    assert (HD1 : Forall (wf_fm [TyN1]) D1) by solve_del.
    assert (Hs : muIPV_nd [TyN1] D1 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmNorm (TmVar 0))))).
    { eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HD1 | solve_ht | solve_ht] |].
      apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]. }
    assert (Hss : muIPV_nd [TyN1] D1 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmSucc (TmNorm (TmVar 0)))))).
    { eapply ipv_sub_trans; [exact Hs | apply n_sub_succ_n_nd; [exact HD1 | solve_ht]]. }
    eapply ipv_sub_eq_r; [apply ipv_eq_sym, norm_Succ_eq_nd; [exact HD1 | solve_ht] | exact Hss].
Qed.

Local Lemma n_le_norm_n_nd : forall G Delta n,
  Forall (wf_fm G) Delta -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmNorm n)).
Proof.
  intros G Delta n HDel Hn.
  pose proof (ipv_inst1 G Delta TyN1 n _ HDel Hn n_le_norm_n_prv) as H; simpl in H; exact H.
Qed.

Local Lemma add_TmNat_l_nd : forall k G Delta x,
  Forall (wf_fm G) Delta -> has_type G x TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmNat k) x) (__iter_succ k x)).
Proof.
  induction k as [|k' IH]; intros G Delta x HDel Hx; simpl.
  - apply ND_Ax; [exact HDel | apply Ax_N1_AddZero; exact Hx].
  - pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
    eapply ipv_eq_trans; [apply ND_Ax; [exact HDel | apply Ax_N1_AddSucc; [solve_ht | exact Hx]] |].
    apply ipv_succ_cong, IH; assumption.
Qed.

Local Lemma add_iter_succ_l_nd : forall j G Delta x y,
  Forall (wf_fm G) Delta -> has_type G x TyN1 -> has_type G y TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (__iter_succ j x) y) (__iter_succ j (TmAdd x y))).
Proof.
  induction j as [|j' IH]; intros G Delta x y HDel Hx Hy; simpl.
  - apply ND_EqI; [exact HDel | solve_ht].
  - eapply ipv_eq_trans; [apply ND_Ax; [exact HDel | apply Ax_N1_AddSucc; [solve_ht | exact Hy]] |].
    apply ipv_succ_cong, IH; assumption.
Qed.

Local Lemma add_iter_succ_r_nd : forall k G Delta x y,
  Forall (wf_fm G) Delta -> has_type G x TyN1 -> has_type G y TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd x (__iter_succ k y)) (__iter_succ k (TmAdd x y))).
Proof.
  induction k as [|k' IH]; intros G Delta x y HDel Hx Hy; simpl.
  - apply ND_EqI; [exact HDel | solve_ht].
  - pose proof (ipv_inst2 G Delta TyN1 TyN1 x (__iter_succ k' y) _ HDel Hx ltac:(solve_ht) add_succ_r_prv) as Hs; simpl in Hs.
    eapply ipv_eq_trans; [exact Hs | apply ipv_succ_cong, IH; assumption].
Qed.

Local Lemma add_iter_succ_both_nd : forall j k G Delta x y,
  Forall (wf_fm G) Delta -> has_type G x TyN1 -> has_type G y TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (__iter_succ j x) (__iter_succ k y)) (__iter_succ (j + k) (TmAdd x y))).
Proof.
  intros j k G Delta x y HDel Hx Hy.
  eapply ipv_eq_trans; [apply add_iter_succ_l_nd; [exact HDel | exact Hx | solve_ht] |].
  assert (Hcomp : forall a b z, __iter_succ a (__iter_succ b z) = __iter_succ (a + b) z)
    by (induction a; intros; simpl; [reflexivity | rewrite IHa; reflexivity]).
  rewrite <- Hcomp.
  apply ipv_iter_succ_cong, add_iter_succ_r_nd; assumption.
Qed.

Local Lemma iter_succ_mono_nd : forall k G Delta x y,
  muIPV_nd G Delta (FmSub TyN1 TyN1 x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (__iter_succ k x) (__iter_succ k y)).
Proof.
  induction k as [|k' IH]; intros G Delta x y Hxy; simpl; [exact Hxy |].
  pose proof (IH G Delta x y Hxy) as Hk.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hk) as [_ [HDel Hw]].
  destruct (wf_sub_inv Hw) as [Htx Hty].
  eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HDel | exact Htx | exact Hty] | exact Hk].
Qed.

Local Lemma le_iter_succ_nd : forall k G Delta x,
  Forall (wf_fm G) Delta -> has_type G x TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x (__iter_succ k x)).
Proof.
  induction k as [|k' IH]; intros G Delta x HDel Hx; simpl.
  - apply sub_refl_nd; [reflexivity | exact HDel | exact Hx].
  - eapply ipv_sub_trans; [apply IH; assumption | apply n_sub_succ_n_nd; [exact HDel | solve_ht]].
Qed.

Local Lemma iter_succ_le_mono_nd : forall j k G Delta x y,
  j <= k ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (__iter_succ j x) (__iter_succ k y)).
Proof.
  intros j k G Delta x y Hjk Hxy.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hxy) as [_ [HDel Hw]].
  destruct (wf_sub_inv Hw) as [Htx Hty].
  replace k with ((k - j) + j) by lia.
  assert (Hcomp : forall a b z, __iter_succ (a + b) z = __iter_succ a (__iter_succ b z))
    by (induction a; intros; simpl; [reflexivity | rewrite IHa; reflexivity]).
  rewrite Hcomp.
  eapply ipv_sub_trans; [apply iter_succ_mono_nd, Hxy | apply le_iter_succ_nd; [exact HDel | solve_ht]].
Qed.

Local Lemma norm_Two_eq_2_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm b) (TmNat 2)).
Proof.
  intros G Delta b HDel Hb; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hu1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (TmNat 1)))
    by (apply ND_Ax; [exact HDel | apply Ax_N2_Unit; exact Hctx]).
  eapply two_cases_eq_nd with (b := b); [exact HDel | exact Hb | |].
  - eapply ipv_eq_trans; [eapply ipv_norm_cong; apply ND_Hyp; [exact Hctx | solve_del | left; reflexivity] |].
    eapply ipv_eq_trans; [apply ND_Ax; [solve_del | apply (Ax_N2_Inl Intuitionistic G TyOne TyOne TmUnit eq_refl (T_Unit G Hctx))] |].
    apply ipv_succ_cong, ipv_weaken1; [solve_wf | exact Hu1].
  - eapply ipv_eq_trans; [eapply ipv_norm_cong; apply ND_Hyp; [exact Hctx | solve_del | left; reflexivity] |].
    eapply ipv_eq_trans; [apply ND_Ax; [solve_del | apply (Ax_N2_Inr Intuitionistic G TyOne TyOne TmUnit eq_refl (T_Unit G Hctx))] |].
    apply ipv_succ_cong, ipv_weaken1; [solve_wf | exact Hu1].
Qed.

Local Lemma norm_Two_le_TT_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm b) (TmNorm TmTT)).
Proof.
  intros G Delta b HDel Hb; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_Two_eq_2_nd; [exact HDel | exact Hb] |].
  eapply ipv_sub_eq_r; [apply ipv_eq_sym, norm_Two_eq_2_nd; [exact HDel | solve_ht] |].
  apply sub_refl_nd; [reflexivity | exact HDel | solve_ht].
Qed.

Local Lemma norm_ZeroN1_eq_3_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm TmZeroN1) (TmNat 3)).
Proof.
  intros G Delta Hctx HDel.
  eapply ipv_eq_trans;
    [ apply ND_Ax; [exact HDel | apply (Ax_N2_In Intuitionistic G FN1 (TmInl TyOne TyN1 TmUnit) eq_refl (T_Inl G TyOne TyN1 TmUnit eq_refl (T_Unit G Hctx)))] |].
  apply ipv_succ_cong.
  eapply ipv_eq_trans;
    [ apply ND_Ax; [exact HDel | apply (Ax_N2_Inl Intuitionistic G TyOne TyN1 TmUnit eq_refl (T_Unit G Hctx))] |].
  apply ipv_succ_cong, ND_Ax; [exact HDel | apply Ax_N2_Unit; exact Hctx].
Qed.

Local Lemma norm_Nil_eq_3_nd : forall G Delta tau,
  is_closed tau = true -> wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmNil tau)) (TmNat 3)).
Proof.
  intros G Delta tau Htau Hctx HDel.
  eapply ipv_eq_trans; [apply ipv_eq_sym, norm_ZeroN1_eq_Nil_nd; [exact Htau | exact Hctx | exact HDel] |].
  apply norm_ZeroN1_eq_3_nd; assumption.
Qed.

Local Lemma norm_Nil_le_norm_N1_nd : forall G Delta tau cap,
  is_closed tau = true -> Forall (wf_fm G) Delta -> has_type G cap TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil tau)) (TmNorm cap)).
Proof.
  intros G Delta tau cap Htau HDel Hcap; pose proof (has_type_wf_ctx _ _ _ Hcap) as Hctx.
  eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_ZeroN1_eq_Nil_nd; [exact Htau | exact Hctx | exact HDel] |].
  eapply ipv_norm_mono; apply zero_sub_n1_nd; [exact HDel | exact Hcap].
Qed.

Local Lemma norm_N1_ge_3_nd : forall G Delta n,
  Forall (wf_fm G) Delta -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat 3) (TmNorm n)).
Proof.
  intros G Delta n HDel Hn; pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  eapply ipv_sub_eq_l; [apply norm_ZeroN1_eq_3_nd; [exact Hctx | exact HDel] |].
  eapply ipv_norm_mono; apply zero_sub_n1_nd; [exact HDel | exact Hn].
Qed.

Local Lemma norm_Cons_W2_eq_nd : forall G Delta b w,
  Forall (wf_fm G) Delta -> has_type G b TyTwo -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo b w)) (__iter_succ 5 (TmNorm w))).
Proof.
  intros G Delta b w HDel Hb Hw.
  eapply ipv_eq_trans; [apply norm_Cons_eq_nd; [exact HDel | exact Hb | exact Hw] |].
  do 3 apply ipv_succ_cong.
  eapply ipv_eq_trans; [apply ipv_add_cong; [apply norm_Two_eq_2_nd; [exact HDel | exact Hb] | apply ND_EqI; [exact HDel | solve_ht]] |].
  apply add_TmNat_l_nd; [exact HDel | solve_ht].
Qed.

Local Lemma norm_Pair_eq_nd : forall G Delta s1 s2 z,
  Forall (wf_fm G) Delta -> has_type G z (TyProd s1 s2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm z) (TmSucc (TmAdd (TmNorm (TmFst z)) (TmNorm (TmSnd z))))).
Proof.
  intros G Delta s1 s2 z HDel Hz.
  eapply ipv_eq_trans;
    [ eapply ipv_norm_cong; apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G s1 s2 z Hz)]
    | apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G s1 s2 (TmFst z) (TmSnd z) (T_Fst _ _ _ _ Hz) (T_Snd _ _ _ _ Hz))] ].
Qed.

Local Lemma norm_Con2_4_ge_13_nd : forall G Delta c,
  Forall (wf_fm G) Delta -> has_type G c TyCon2_4 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat 13) (TmNorm c)).
Proof.
  intros G Delta c HDel Hc; pose proof (has_type_wf_ctx _ _ _ Hc) as Hctx.
  assert (Hp1 : has_type G (TmFst c) (TyProd TyN1 TyN1)) by solve_ht.
  assert (Hp2 : has_type G (TmSnd c) TySym4) by solve_ht.
  assert (Hge7 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat 7) (TmNorm (TmFst c)))).
  { eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply norm_Pair_eq_nd; [exact HDel | exact Hp1] |].
    change (TmNat 7) with (TmSucc (TmNat 6)).
    eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HDel | solve_ht | solve_ht] |].
    eapply ipv_sub_eq_l; [apply (add_TmNat_l_nd 3 G Delta (TmNat 3) HDel ltac:(solve_ht)) |].
    apply add_le_mono_nd; apply norm_N1_ge_3_nd; [exact HDel | solve_ht | exact HDel | solve_ht]. }
  assert (Hge5 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat 5) (TmNorm (TmSnd c)))).
  { eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply norm_Pair_eq_nd; [exact HDel | exact Hp2] |].
    change (TmNat 5) with (TmSucc (TmNat 4)).
    eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HDel | solve_ht | solve_ht] |].
    eapply ipv_sub_eq_l; [apply (add_TmNat_l_nd 2 G Delta (TmNat 2) HDel ltac:(solve_ht)) |].
    apply add_le_mono_nd.
    - eapply ipv_sub_eq_r; [apply ipv_eq_sym, norm_Two_eq_2_nd; [exact HDel | solve_ht] | apply sub_refl_nd; [reflexivity | exact HDel | solve_ht]].
    - eapply ipv_sub_eq_r; [apply ipv_eq_sym, norm_Two_eq_2_nd; [exact HDel | solve_ht] | apply sub_refl_nd; [reflexivity | exact HDel | solve_ht]]. }
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply norm_Pair_eq_nd; [exact HDel | exact Hc] |].
  change (TmNat 13) with (TmSucc (TmNat 12)).
  eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HDel | solve_ht | solve_ht] |].
  eapply ipv_sub_eq_l; [apply (add_TmNat_l_nd 7 G Delta (TmNat 5) HDel ltac:(solve_ht)) |].
  apply add_le_mono_nd; [exact Hge7 | exact Hge5].
Qed.

Local Lemma norm_Cons_CSP_ge_16_nd : forall G Delta c rest,
  Forall (wf_fm G) Delta -> has_type G c TyCon2_4 -> has_type G rest TyCSP2_4 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (__iter_succ 16 (TmNorm rest)) (TmNorm (TmCons TyCon2_4 c rest))).
Proof.
  intros G Delta c rest HDel Hc Hrest.
  eapply ipv_sub_eq_r; [apply ipv_eq_sym, norm_Cons_eq_nd; [exact HDel | exact Hc | exact Hrest] |].
  change (__iter_succ 16 (TmNorm rest)) with (TmSucc (TmSucc (TmSucc (__iter_succ 13 (TmNorm rest))))).
  apply (iter_succ_mono_nd 3).
  eapply ipv_sub_eq_l; [apply (add_TmNat_l_nd 13 G Delta (TmNorm rest) HDel ltac:(solve_ht)) |].
  apply add_le_mono_nd; [apply norm_Con2_4_ge_13_nd; [exact HDel | exact Hc] | apply sub_refl_nd; [reflexivity | exact HDel | solve_ht]].
Qed.

Local Lemma norm_rest_le_Cons_CSP_nd : forall G Delta c rest,
  Forall (wf_fm G) Delta -> has_type G c TyCon2_4 -> has_type G rest TyCSP2_4 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm rest) (TmNorm (TmCons TyCon2_4 c rest))).
Proof.
  intros G Delta c rest HDel Hc Hrest.
  eapply ipv_norm_mono; apply tl_sub_cons_nd; assumption.
Qed.

(* ========================================================================= *)
(* 6. Closed-Sort Map Identity and Generic List-Iteration Candidate Lemmas   *)
(* ========================================================================= *)

Local Lemma map_TyN1_id_nd : forall G Delta alpha beta br n,
  is_closed alpha = true ->
  is_closed beta = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G [alpha] [beta] [br] ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmMap TyN1 n [br]) n).
Proof.
  intros G Delta alpha beta br n Halp Hbet HDel Hbr Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (Hbr0 : has_type (alpha :: G) br beta) by (inversion Hbr; subst; assumption).
  set (br1 := tm_ren (up_ren S) br).
  assert (Hbr1_0 : has_type (alpha :: TyN1 :: G) br1 beta).
  { unfold br1; apply (has_type_ren (alpha :: G) (alpha :: TyN1 :: G) (up_ren S) br beta Hbr0);
      [solve_ctx | intros [|k] s Hk; exact Hk]. }
  assert (Hbr1 : has_type_branches (TyN1 :: G) [alpha] [beta] [br1])
    by (apply TB_Cons; [exact Hbr1_0 | apply TB_Nil]).
  assert (Hmap_var0 : has_type (TyN1 :: G) (TmMap TyN1 (TmVar 0) [br1]) TyN1).
  { change (has_type (TyN1 :: G) (TmMap TyN1 (TmVar 0) [br1]) (ty_inst [beta] TyN1)).
    apply (T_Map (TyN1 :: G) TyN1 [alpha] [beta] (TmVar 0) [br1] (wf_ctx_cons TyN1 G eq_refl Hctx) eq_refl);
      [simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity | solve_ht | exact Hbr1]. }
  assert (Hprv : muIPV_prv (TyN1 :: G) (FmEq TyN1 (TmMap TyN1 (TmVar 0) [br1]) (TmVar 0))).
  { apply (n1_ind_apply G (FmEq TyN1 (TmMap TyN1 (TmVar 0) [br1]) (TmVar 0))).
    - apply WF_Eq; [exact Hmap_var0 | solve_ht].
    - apply D0_Eq.
    - unfold fm_subst0, br1; cbn [fm_subst tm_subst map scons]; rewrite tm_subst0_up_ren_S.
      set (rec_br := TmMap TyN1 (TmVar 0) [br1]).
      assert (Hbr_two : has_type_branches G [TyN1; alpha] [TyN1; beta] [rec_br; br])
        by (apply TB_Cons; [exact Hmap_var0 | exact Hbr]).
      assert (Hmu : muIPV_nd G [] (FmEq TyN1 (TmMap TyN1 TmZeroN1 [br])
                      (TmIn FN1 (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [rec_br; br])))).
      { apply ND_Ax; [constructor |].
        exact (Ax_D5_Mu Intuitionistic G FN1 [alpha] [beta] [br] (TmInl TyOne TyN1 TmUnit)
                 Hctx eq_refl (ltac:(simpl; rewrite Halp; reflexivity)) (ltac:(simpl; rewrite Hbet; reflexivity)) eq_refl Hbr
                 (T_Inl G TyOne TyN1 TmUnit eq_refl (T_Unit G Hctx))). }
      assert (HsumL : muIPV_nd G [] (FmEq (TySum TyOne TyN1)
                        (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [rec_br; br])
                        (TmInl TyOne TyN1 (TmMap TyOne TmUnit [rec_br; br])))).
      { apply ND_Ax; [constructor |].
        exact (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1; alpha] [TyN1; beta] [rec_br; br] TmUnit
                 Hctx eq_refl eq_refl (ltac:(simpl; rewrite Halp; reflexivity)) (ltac:(simpl; rewrite Hbet; reflexivity)) eq_refl Hbr_two (T_Unit G Hctx)). }
      assert (Hone : muIPV_nd G [] (FmEq TyOne (TmMap TyOne TmUnit [rec_br; br]) TmUnit)).
      { apply ND_Ax; [constructor |].
        exact (Ax_D5_One Intuitionistic G [TyN1; alpha] [TyN1; beta] [rec_br; br]
                 Hctx (ltac:(simpl; rewrite Halp; reflexivity)) (ltac:(simpl; rewrite Hbet; reflexivity)) eq_refl Hbr_two). }
      assert (Hin_cong : forall u1 u2,
        muIPV_nd G [] (FmEq (TySum TyOne TyN1) u1 u2) ->
        muIPV_nd G [] (FmEq TyN1 (TmIn FN1 u1) (TmIn FN1 u2))).
      { intros u1 u2 He; apply (ipv_eq_cong G [] (TySum TyOne TyN1) TyN1 (TmIn FN1 (TmVar 0)) u1 u2); [| exact He].
        apply T_In; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]. }
      assert (Hinl_cong : muIPV_nd G [] (FmEq (TySum TyOne TyN1)
                            (TmInl TyOne TyN1 (TmMap TyOne TmUnit [rec_br; br]))
                            (TmInl TyOne TyN1 TmUnit))).
      { apply (ipv_eq_cong G [] TyOne (TySum TyOne TyN1) (TmInl TyOne TyN1 (TmVar 0)) _ _); [| exact Hone].
        apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]. }
      eapply ipv_eq_trans; [exact Hmu | apply Hin_cong; eapply ipv_eq_trans; [exact HsumL | exact Hinl_cong]].
    - cbn [fm_subst tm_subst map scons].
      assert (Hbr1_sub : tm_subst (up_tm (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i)))) br1 = br1).
      { unfold br1; rewrite tm_subst_ren, tm_ren_as_subst; apply tm_subst_ext; intros [|k]; reflexivity. }
      rewrite Hbr1_sub.
      set (G1 := TyN1 :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
      set (D1 := [FmEq TyN1 (TmMap TyN1 (TmVar 0) [br1]) (TmVar 0)]).
      assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Eq; [exact Hmap_var0 | solve_ht] | constructor]).
      set (br2 := tm_ren (up_ren S) br1).
      assert (Hbr2_0 : has_type (alpha :: TyN1 :: G1) br2 beta).
      { unfold br2; apply (has_type_ren (alpha :: G1) (alpha :: TyN1 :: G1) (up_ren S) br1 beta Hbr1_0);
          [solve_ctx | intros [|k] s Hk; exact Hk]. }
      assert (Hmap_var0_2 : has_type (TyN1 :: G1) (TmMap TyN1 (TmVar 0) [br2]) TyN1).
      { change (has_type (TyN1 :: G1) (TmMap TyN1 (TmVar 0) [br2]) (ty_inst [beta] TyN1)).
        apply (T_Map (TyN1 :: G1) TyN1 [alpha] [beta] (TmVar 0) [br2] (wf_ctx_cons TyN1 G1 eq_refl Hctx1) eq_refl);
          [ simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity | solve_ht
          | apply TB_Cons; [exact Hbr2_0 | apply TB_Nil] ]. }
      set (rec_br1 := TmMap TyN1 (TmVar 0) [br2]).
      assert (Hbr_two1 : has_type_branches G1 [TyN1; alpha] [TyN1; beta] [rec_br1; br1])
        by (apply TB_Cons; [exact Hmap_var0_2 | exact Hbr1]).
      assert (Hmu : muIPV_nd G1 D1 (FmEq TyN1 (TmMap TyN1 (TmSucc (TmVar 0)) [br1])
                      (TmIn FN1 (TmMap FN1 (TmInr TyOne TyN1 (TmVar 0)) [rec_br1; br1])))).
      { apply ND_Ax; [exact HD1 |].
        exact (Ax_D5_Mu Intuitionistic G1 FN1 [alpha] [beta] [br1] (TmInr TyOne TyN1 (TmVar 0))
                 Hctx1 eq_refl (ltac:(simpl; rewrite Halp; reflexivity)) (ltac:(simpl; rewrite Hbet; reflexivity)) eq_refl Hbr1
                 (T_Inr G1 TyOne TyN1 (TmVar 0) eq_refl (T_Var G1 0 TyN1 Hctx1 eq_refl))). }
      assert (HsumR : muIPV_nd G1 D1 (FmEq (TySum TyOne TyN1)
                        (TmMap FN1 (TmInr TyOne TyN1 (TmVar 0)) [rec_br1; br1])
                        (TmInr TyOne TyN1 (TmMap (TyVar 0) (TmVar 0) [rec_br1; br1])))).
      { apply ND_Ax; [exact HD1 |].
        exact (Ax_D5_SumR Intuitionistic G1 TyOne (TyVar 0) [TyN1; alpha] [TyN1; beta] [rec_br1; br1] (TmVar 0)
                 Hctx1 eq_refl eq_refl (ltac:(simpl; rewrite Halp; reflexivity)) (ltac:(simpl; rewrite Hbet; reflexivity)) eq_refl Hbr_two1
                 (T_Var G1 0 TyN1 Hctx1 eq_refl)). }
      assert (Hvar : muIPV_nd G1 D1 (FmEq TyN1 (TmMap (TyVar 0) (TmVar 0) [rec_br1; br1])
                                               (tm_subst0 (TmVar 0) rec_br1))).
      { apply ND_Ax; [exact HD1 |].
        exact (Ax_D5_Var Intuitionistic G1 [TyN1; alpha] [TyN1; beta] [rec_br1; br1] 0 TyN1 TyN1 rec_br1 (TmVar 0)
                 Hctx1 (ltac:(simpl; rewrite Halp; reflexivity)) (ltac:(simpl; rewrite Hbet; reflexivity)) eq_refl Hbr_two1 eq_refl eq_refl eq_refl
                 (T_Var G1 0 TyN1 Hctx1 eq_refl)). }
      assert (Hrec_sub : tm_subst0 (TmVar 0) rec_br1 = TmMap TyN1 (TmVar 0) [br1])
        by (unfold rec_br1, br2, tm_subst0; cbn [tm_subst map]; rewrite tm_subst0_up_ren_S; reflexivity).
      rewrite Hrec_sub in Hvar.
      assert (Htot_var : muIPV_nd G1 D1 (FmEq TyN1 (TmMap (TyVar 0) (TmVar 0) [rec_br1; br1]) (TmVar 0)))
        by (eapply ipv_eq_trans; [exact Hvar | apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]]).
      assert (Hinr_cong : muIPV_nd G1 D1 (FmEq (TySum TyOne TyN1)
                            (TmInr TyOne TyN1 (TmMap (TyVar 0) (TmVar 0) [rec_br1; br1]))
                            (TmInr TyOne TyN1 (TmVar 0)))).
      { apply (ipv_eq_cong G1 D1 TyN1 (TySum TyOne TyN1) (TmInr TyOne TyN1 (TmVar 0)) _ _); [| exact Htot_var].
        apply T_Inr; [reflexivity | solve_ht]. }
      assert (Hin_cong : forall u1 u2,
        muIPV_nd G1 D1 (FmEq (TySum TyOne TyN1) u1 u2) ->
        muIPV_nd G1 D1 (FmEq TyN1 (TmIn FN1 u1) (TmIn FN1 u2))).
      { intros u1 u2 He; apply (ipv_eq_cong G1 D1 (TySum TyOne TyN1) TyN1 (TmIn FN1 (TmVar 0)) u1 u2); [| exact He].
        apply T_In; [reflexivity | solve_ht]. }
      eapply ipv_eq_trans; [exact Hmu | apply Hin_cong; eapply ipv_eq_trans; [exact HsumR | exact Hinr_cong]]. }
  pose proof (nd_subst0 Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)
                G TyN1 [] _ n
                (proj2 (prop_A_2_hilbert_nd_nil Intuitionistic _ (muPV_axiom_wf Intuitionistic) _ _) Hprv) Hn) as Hsub.
  unfold fm_subst0, br1 in Hsub; cbn [fm_subst tm_subst map] in Hsub; rewrite tm_subst0_up_ren_S in Hsub.
  apply (nd_from_nil Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta _ HDel Hsub).
Qed.

Local Lemma map_Prod_id_nd : forall G Delta s1 s2 alpha beta br z,
  is_closed s1 = true -> is_closed s2 = true ->
  is_closed alpha = true -> is_closed beta = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G [alpha] [beta] [br] ->
  has_type G z (TyProd s1 s2) ->
  muIPV_nd G Delta (FmEq s1 (TmMap s1 (TmFst z) [br]) (TmFst z)) ->
  muIPV_nd G Delta (FmEq s2 (TmMap s2 (TmSnd z) [br]) (TmSnd z)) ->
  muIPV_nd G Delta (FmEq (TyProd s1 s2) (TmMap (TyProd s1 s2) z [br]) z).
Proof.
  intros G Delta s1 s2 alpha beta br z Hs1 Hs2 Halp Hbet HDel Hbr Hz H1 H2.
  pose proof (has_type_wf_ctx _ _ _ Hz) as Hctx.
  pose proof (is_closed_Prod s1 s2 Hs1 Hs2) as HcP.
  assert (Hbr0 : has_type (alpha :: G) br beta) by (inversion Hbr; subst; assumption).
  assert (Heta : muIPV_nd G Delta (FmEq (TyProd s1 s2) z (TmPair (TmFst z) (TmSnd z))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G s1 s2 z Hz)]).
  set (br1 := tm_ren (up_ren S) br).
  assert (Hf_m : has_type (TyProd s1 s2 :: G) (TmMap (TyProd s1 s2) (TmVar 0) [br1]) (TyProd s1 s2)).
  { replace (has_type (TyProd s1 s2 :: G) (TmMap (TyProd s1 s2) (TmVar 0) [br1]) (TyProd s1 s2))
      with (has_type (TyProd s1 s2 :: G) (TmMap (TyProd s1 s2) (TmVar 0) [br1]) (ty_inst [beta] (TyProd s1 s2)))
      by (unfold ty_inst; rewrite (ty_subst_closed (TyProd s1 s2) _ HcP); reflexivity).
    apply (T_Map (TyProd s1 s2 :: G) (TyProd s1 s2) [alpha] [beta] (TmVar 0) [br1] (wf_ctx_cons _ _ HcP Hctx));
      [ apply is_closed_wf_ty; exact HcP | simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity
      | unfold ty_inst; rewrite (ty_subst_closed (TyProd s1 s2) _ HcP); solve_ht
      | apply TB_Cons; [| apply TB_Nil]; unfold br1;
        apply (has_type_ren (alpha :: G) (alpha :: TyProd s1 s2 :: G) (up_ren S) br beta Hbr0);
        [solve_ctx | intros [|k] a Hk; exact Hk] ]. }
  pose proof (ipv_eq_cong G Delta (TyProd s1 s2) (TyProd s1 s2) (TmMap (TyProd s1 s2) (TmVar 0) [br1])
                z (TmPair (TmFst z) (TmSnd z)) Hf_m Heta) as Hc1.
  unfold tm_subst0, br1 in Hc1; cbn [tm_subst map] in Hc1; rewrite !tm_subst0_up_ren_S in Hc1.
  assert (HD5 : muIPV_nd G Delta
                  (FmEq (TyProd (ty_inst [beta] s1) (ty_inst [beta] s2))
                    (TmMap (TyProd s1 s2) (TmPair (TmFst z) (TmSnd z)) [br])
                    (TmPair (TmMap s1 (TmFst z) [br]) (TmMap s2 (TmSnd z) [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_Prod Intuitionistic G s1 s2 [alpha] [beta] [br] (TmFst z) (TmSnd z) Hctx);
      [ apply is_closed_wf_ty; exact Hs1 | apply is_closed_wf_ty; exact Hs2
      | simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity | exact Hbr
      | unfold ty_inst; rewrite (ty_subst_closed s1 _ Hs1); solve_ht
      | unfold ty_inst; rewrite (ty_subst_closed s2 _ Hs2); solve_ht ]. }
  unfold ty_inst in HD5; rewrite (ty_subst_closed s1 _ Hs1), (ty_subst_closed s2 _ Hs2) in HD5.
  eapply ipv_eq_trans; [exact Hc1 |].
  eapply ipv_eq_trans; [exact HD5 |].
  eapply ipv_eq_trans; [apply ipv_pair_cong; [exact H1 | exact H2] | apply ipv_eq_sym, Heta].
Qed.

Local Lemma map_TyCon2_4_id_nd : forall G Delta alpha beta br c,
  is_closed alpha = true -> is_closed beta = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G [alpha] [beta] [br] ->
  has_type G c TyCon2_4 ->
  muIPV_nd G Delta (FmEq TyCon2_4 (TmMap TyCon2_4 c [br]) c).
Proof.
  intros G Delta alpha beta br c Halp Hbet HDel Hbr Hc.
  eapply map_Prod_id_nd with (alpha := alpha) (beta := beta); try reflexivity; try assumption.
  - eapply map_Prod_id_nd with (alpha := alpha) (beta := beta); try reflexivity; try assumption; try solve_ht;
      (eapply map_TyN1_id_nd; try eassumption; solve_ht).
  - eapply map_Prod_id_nd with (alpha := alpha) (beta := beta); try reflexivity; try assumption; try solve_ht;
      (eapply map_TyTwo_id_nd; try eassumption; solve_ht).
Qed.

Local Lemma elt_iter_cand_nil_nd : forall G Delta elt sig rho_b nil_res cons_body b,
  is_closed elt = true ->
  is_closed sig = true ->
  Forall (wf_fm G) Delta ->
  has_type (TyOne :: TySum TyOne (TyProd elt sig) :: G) nil_res sig ->
  has_type (TyProd elt sig :: TySum TyOne (TyProd elt sig) :: G) cons_body sig ->
  has_type G b rho_b ->
  (forall u0 u1, tm_subst (scons u0 (scons u1 TmVar)) nil_res = nil_res) ->
  muIPV_nd G Delta
    (FmEq sig
      (iter_step_cand (FList elt) sig
        (TmInl TyOne (TyProd elt (TyList elt)) TmUnit)
        (TmCase (TmVar 0) nil_res cons_body) b)
      nil_res).
Proof.
  intros G Delta elt sig rho_b nil_res cons_body b Helt Hsig HDel Hnil Hcons Hb Hclosed_nil.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (is_closed_TyList elt Helt) as HcL.
  assert (HcPS : is_closed (TyProd elt sig) = true) by (apply is_closed_Prod; auto).
  assert (HcSum : is_closed (TySum TyOne (TyProd elt sig)) = true) by (apply is_closed_Sum; auto).
  assert (Hwf_sh : wf_ty 1 (ty_shift elt) = true)
    by (unfold ty_shift; apply (wf_ty_ren elt 0 1 S Helt); intros; lia).
  assert (Hwf2 : wf_ty 1 (TyProd (ty_shift elt) (TyVar 0)) = true)
    by (simpl; rewrite Hwf_sh; reflexivity).
  set (step := TmCase (TmVar 0) nil_res cons_body).
  assert (Hstep_sum : has_type (TySum TyOne (TyProd elt sig) :: G) step sig)
    by (unfold step; eapply T_Case; [solve_ht | exact Hnil | exact Hcons]).
  assert (Hstep : has_type (ty_subst0 sig (FList elt) :: G) step sig)
    by (rewrite ty_subst0_FList; exact Hstep_sum).
  set (br := TmIter (FList elt) sig (TmVar 0) (tm_ren (up_ren S) step) (tm_shift b)).
  assert (Hbr : has_type_branches G [TyList elt] [sig] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br; eapply T_Iter; [exact Hsig | solve_ht | | solve_ht].
    apply (has_type_ren _ _ (up_ren S) step sig Hstep);
      [rewrite ty_subst0_FList; solve_ctx | intros [|k] a Hk; exact Hk]. }
  assert (HD5 : muIPV_nd G Delta
                  (FmEq (TySum (ty_inst [sig] TyOne) (ty_inst [sig] (TyProd (ty_shift elt) (TyVar 0))))
                    (TmMap (FList elt)
                      (TmInl (ty_inst [TyList elt] TyOne) (ty_inst [TyList elt] (TyProd (ty_shift elt) (TyVar 0))) TmUnit)
                      [br])
                    (TmInl (ty_inst [sig] TyOne) (ty_inst [sig] (TyProd (ty_shift elt) (TyVar 0)))
                      (TmMap TyOne TmUnit [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift elt) (TyVar 0)) [TyList elt] [sig] [br] TmUnit
             Hctx eq_refl Hwf2);
      [simpl; rewrite HcL; reflexivity | simpl; rewrite Hsig; reflexivity | reflexivity | exact Hbr | solve_ht]. }
  rewrite !ty_inst1_FList_R in HD5;
    change (ty_inst [sig] TyOne) with TyOne in HD5;
    change (ty_inst [TyList elt] TyOne) with TyOne in HD5.
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd elt sig)) sig step _ _ Hstep_sum HD5) as Hcong.
  assert (Hm1 : has_type G (TmMap TyOne TmUnit [br]) TyOne).
  { change (has_type G (TmMap TyOne TmUnit [br]) (ty_inst [sig] TyOne)).
    apply (T_Map G TyOne [TyList elt] [sig] TmUnit [br] Hctx eq_refl);
      [simpl; rewrite HcL; reflexivity | simpl; rewrite Hsig; reflexivity | reflexivity | solve_ht | exact Hbr]. }
  set (inl_m1 := TmInl TyOne (TyProd elt sig) (TmMap TyOne TmUnit [br])).
  assert (Hinl_m1 : has_type G inl_m1 (TySum TyOne (TyProd elt sig)))
    by (unfold inl_m1; apply T_Inl; [exact HcPS | exact Hm1]).
  assert (Hbeta : muIPV_nd G Delta
                    (FmEq sig (tm_subst0 inl_m1 step)
                      (tm_subst0 (TmMap TyOne TmUnit [br]) (tm_subst (up_tm (scons inl_m1 TmVar)) nil_res)))).
  { unfold step, tm_subst0; cbn [tm_subst].
    apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd elt sig) sig (TmMap TyOne TmUnit [br]) _ _ HcPS Hm1).
    - apply (has_type_subst (TyOne :: TySum TyOne (TyProd elt sig) :: G) (TyOne :: G) _ nil_res sig Hnil);
        [solve_ctx | intros [|[|x]] a Hnth; simpl in *; [inversion Hnth; subst; solve_ht | inversion Hnth; subst; apply has_type_weaken; [reflexivity | exact Hinl_m1] | apply has_type_weaken; [reflexivity | apply T_Var; [exact Hctx | exact Hnth]]]].
    - apply (has_type_subst (TyProd elt sig :: TySum TyOne (TyProd elt sig) :: G) (TyProd elt sig :: G) _ cons_body sig Hcons);
        [solve_ctx | intros [|[|x]] a Hnth; simpl in *; [inversion Hnth; subst; solve_ht | inversion Hnth; subst; apply has_type_weaken; [exact HcPS | exact Hinl_m1] | apply has_type_weaken; [exact HcPS | apply T_Var; [exact Hctx | exact Hnth]]]]. }
  assert (Hnil_eq : tm_subst0 (TmMap TyOne TmUnit [br]) (tm_subst (up_tm (scons inl_m1 TmVar)) nil_res) = nil_res).
  { unfold tm_subst0; rewrite tm_subst_comp.
    transitivity (tm_subst (scons (TmMap TyOne TmUnit [br]) (scons inl_m1 TmVar)) nil_res);
      [apply tm_subst_ext; intros [|[|i]]; simpl; [reflexivity | apply tm_subst0_shift | reflexivity] | apply Hclosed_nil]. }
  rewrite Hnil_eq in Hbeta.
  unfold iter_step_cand; fold step; fold br.
  eapply ipv_eq_trans; [exact Hcong | exact Hbeta].
Qed.

Local Lemma elt_iter_cand_cons_nd : forall G Delta elt sig rho_b nil_res K c rest b,
  is_closed elt = true ->
  is_closed sig = true ->
  (forall alpha beta br0,
     is_closed alpha = true -> is_closed beta = true ->
     has_type_branches G [alpha] [beta] [br0] ->
     muIPV_nd G Delta (FmEq elt (TmMap elt c [br0]) c)) ->
  Forall (wf_fm G) Delta ->
  has_type (TyOne :: TySum TyOne (TyProd elt sig) :: G) nil_res sig ->
  has_type (elt :: sig :: G) K sig ->
  has_type G c elt ->
  has_type G rest (TyList elt) ->
  has_type G b rho_b ->
  let cons_body := tm_subst (scons (TmFst (TmVar 0)) (scons (TmSnd (TmVar 0)) (fun i => TmVar (S (S i))))) K in
  let step := TmCase (TmVar 0) nil_res cons_body in
  muIPV_nd G Delta
    (FmEq sig
      (iter_step_cand (FList elt) sig
        (TmInr TyOne (TyProd elt (TyList elt)) (TmPair c rest)) step b)
      (tm_subst (scons c (scons (TmIter (FList elt) sig rest step b) TmVar)) K)).
Proof.
  intros G Delta elt sig rho_b nil_res K c rest b Helt Hsig Hmap_elt HDel Hnil HK Hc Hrest Hb cons_body step.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (is_closed_TyList elt Helt) as HcL.
  assert (HcPS : is_closed (TyProd elt sig) = true) by (apply is_closed_Prod; auto).
  assert (HcSum : is_closed (TySum TyOne (TyProd elt sig)) = true) by (apply is_closed_Sum; auto).
  assert (Hwf_sh : wf_ty 1 (ty_shift elt) = true)
    by (unfold ty_shift; apply (wf_ty_ren elt 0 1 S Helt); intros; lia).
  assert (Hwf2 : wf_ty 1 (TyProd (ty_shift elt) (TyVar 0)) = true)
    by (simpl; rewrite Hwf_sh; reflexivity).
  assert (Hcons : has_type (TyProd elt sig :: TySum TyOne (TyProd elt sig) :: G) cons_body sig).
  { unfold cons_body; apply (has_type_subst (elt :: sig :: G) _ _ K sig HK); [solve_ctx |].
    intros [|[|i]] a Hnth; simpl in *.
    - inversion Hnth; subst; eapply T_Fst; apply T_Var; [solve_ctx | reflexivity].
    - inversion Hnth; subst; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity].
    - apply T_Var; [solve_ctx | exact Hnth]. }
  assert (Hstep_sum : has_type (TySum TyOne (TyProd elt sig) :: G) step sig)
    by (unfold step; eapply T_Case; [solve_ht | exact Hnil | exact Hcons]).
  assert (Hstep : has_type (ty_subst0 sig (FList elt) :: G) step sig)
    by (rewrite ty_subst0_FList; exact Hstep_sum).
  set (br := TmIter (FList elt) sig (TmVar 0) (tm_ren (up_ren S) step) (tm_shift b)).
  assert (Hbr : has_type_branches G [TyList elt] [sig] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br; eapply T_Iter; [exact Hsig | solve_ht | | solve_ht].
    apply (has_type_ren _ _ (up_ren S) step sig Hstep);
      [rewrite ty_subst0_FList; solve_ctx | intros [|k] a Hk; exact Hk]. }
  set (rec_res := TmIter (FList elt) sig rest step b).
  assert (Hrec : has_type G rec_res sig)
    by (unfold rec_res; eapply T_Iter; [exact Hsig | exact Hrest | exact Hstep | exact Hb]).
  assert (HD5r : muIPV_nd G Delta
                   (FmEq (TySum (ty_inst [sig] TyOne) (ty_inst [sig] (TyProd (ty_shift elt) (TyVar 0))))
                     (TmMap (FList elt)
                       (TmInr (ty_inst [TyList elt] TyOne) (ty_inst [TyList elt] (TyProd (ty_shift elt) (TyVar 0))) (TmPair c rest))
                       [br])
                     (TmInr (ty_inst [sig] TyOne) (ty_inst [sig] (TyProd (ty_shift elt) (TyVar 0)))
                       (TmMap (TyProd (ty_shift elt) (TyVar 0)) (TmPair c rest) [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift elt) (TyVar 0)) [TyList elt] [sig] [br] (TmPair c rest)
             Hctx eq_refl Hwf2);
      [simpl; rewrite HcL; reflexivity | simpl; rewrite Hsig; reflexivity | reflexivity | exact Hbr | rewrite ty_inst1_FList_R; solve_ht]. }
  rewrite !ty_inst1_FList_R in HD5r;
    change (ty_inst [sig] TyOne) with TyOne in HD5r;
    change (ty_inst [TyList elt] TyOne) with TyOne in HD5r.
  assert (HD5p : muIPV_nd G Delta
                   (FmEq (TyProd (ty_inst [sig] (ty_shift elt)) (ty_inst [sig] (TyVar 0)))
                     (TmMap (TyProd (ty_shift elt) (TyVar 0)) (TmPair c rest) [br])
                     (TmPair (TmMap (ty_shift elt) c [br]) (TmMap (TyVar 0) rest [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_Prod Intuitionistic G (ty_shift elt) (TyVar 0) [TyList elt] [sig] [br] c rest
             Hctx Hwf_sh eq_refl);
      [simpl; rewrite HcL; reflexivity | simpl; rewrite Hsig; reflexivity | reflexivity | exact Hbr | rewrite ty_inst1_shift; exact Hc | exact Hrest]. }
  rewrite !ty_inst1_shift in HD5p;
    replace (TmMap (ty_shift elt) c [br]) with (TmMap elt c [br]) in HD5p
      by (rewrite (ty_shift_closed elt Helt); reflexivity);
    change (ty_inst [sig] (TyVar 0)) with sig in HD5p.
  assert (HD5c : muIPV_nd G Delta (FmEq elt (TmMap elt c [br]) c))
    by (apply (Hmap_elt (TyList elt) sig br HcL Hsig Hbr)).
  assert (HD5v : muIPV_nd G Delta (FmEq sig (TmMap (TyVar 0) rest [br]) rec_res)).
  { assert (Hsub_br : tm_subst0 rest br = rec_res)
      by (unfold br, rec_res, tm_subst0; cbn [tm_subst]; rewrite tm_subst0_up_ren_S, tm_subst_scons_shift; reflexivity).
    rewrite <- Hsub_br.
    apply ND_Ax; [exact HDel |].
    apply (Ax_D5_Var Intuitionistic G [TyList elt] [sig] [br] 0 (TyList elt) sig br rest Hctx);
      [simpl; rewrite HcL; reflexivity | simpl; rewrite Hsig; reflexivity | reflexivity | exact Hbr | reflexivity | reflexivity | reflexivity | exact Hrest]. }
  assert (Hpair_eq : muIPV_nd G Delta
                       (FmEq (TyProd elt sig)
                         (TmMap (TyProd (ty_shift elt) (TyVar 0)) (TmPair c rest) [br])
                         (TmPair c rec_res))).
  { eapply ipv_eq_trans; [exact HD5p | apply ipv_pair_cong; [exact HD5c | exact HD5v]]. }
  pose proof (ipv_eq_cong G Delta (TyProd elt sig) (TySum TyOne (TyProd elt sig))
                (TmInr TyOne (TyProd elt sig) (TmVar 0)) _ _
                ltac:(solve_ht) Hpair_eq) as Hinr_eq.
  unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
  assert (Hmap_tot : muIPV_nd G Delta
                       (FmEq (TySum TyOne (TyProd elt sig))
                         (TmMap (FList elt) (TmInr TyOne (TyProd elt (TyList elt)) (TmPair c rest)) [br])
                         (TmInr TyOne (TyProd elt sig) (TmPair c rec_res))))
    by (eapply ipv_eq_trans; [exact HD5r | exact Hinr_eq]).
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd elt sig)) sig step _ _ Hstep_sum Hmap_tot) as Hcong1.
  set (p_cr := TmPair c rec_res).
  assert (Hp_cr : has_type G p_cr (TyProd elt sig)) by (unfold p_cr; solve_ht).
  set (inr_cr := TmInr TyOne (TyProd elt sig) p_cr).
  assert (Hinr_cr : has_type G inr_cr (TySum TyOne (TyProd elt sig)))
    by (unfold inr_cr; apply T_Inr; [reflexivity | exact Hp_cr]).
  assert (Hbeta : muIPV_nd G Delta
                    (FmEq sig (tm_subst0 inr_cr step)
                      (tm_subst0 p_cr (tm_subst (up_tm (scons inr_cr TmVar)) cons_body)))).
  { unfold step, tm_subst0; cbn [tm_subst].
    apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd elt sig) sig p_cr _ _ eq_refl Hp_cr).
    - apply (has_type_subst (TyOne :: TySum TyOne (TyProd elt sig) :: G) (TyOne :: G) _ nil_res sig Hnil);
        [solve_ctx | intros [|[|x]] a Hnth; simpl in *; [inversion Hnth; subst; solve_ht | inversion Hnth; subst; apply has_type_weaken; [reflexivity | exact Hinr_cr] | apply has_type_weaken; [reflexivity | apply T_Var; [exact Hctx | exact Hnth]]]].
    - apply (has_type_subst (TyProd elt sig :: TySum TyOne (TyProd elt sig) :: G) (TyProd elt sig :: G) _ cons_body sig Hcons);
        [solve_ctx | intros [|[|x]] a Hnth; simpl in *; [inversion Hnth; subst; solve_ht | inversion Hnth; subst; apply has_type_weaken; [exact HcPS | exact Hinr_cr] | apply has_type_weaken; [exact HcPS | apply T_Var; [exact Hctx | exact Hnth]]]]. }
  assert (Hcomp_K :
    tm_subst0 p_cr (tm_subst (up_tm (scons inr_cr TmVar)) cons_body) =
    tm_subst (scons (TmFst p_cr) (scons (TmSnd p_cr) TmVar)) K).
  { unfold cons_body, tm_subst0; rewrite !tm_subst_comp.
    apply tm_subst_ext; intros [|[|i]]; simpl; [reflexivity | reflexivity | reflexivity]. }
  rewrite Hcomp_K in Hbeta.
  set (K1 := tm_subst (scons (TmVar 0) (scons (tm_shift (TmSnd p_cr)) (fun i => TmVar (S i)))) K).
  assert (HK1 : has_type (elt :: G) K1 sig).
  { unfold K1; apply (has_type_subst (elt :: sig :: G) (elt :: G) _ K sig HK); [solve_ctx |].
    intros [|[|i]] a Hnth; simpl in *.
    - inversion Hnth; subst; solve_ht.
    - inversion Hnth; subst; apply has_type_weaken; [exact Helt | solve_ht].
    - apply T_Var; [solve_ctx | exact Hnth]. }
  pose proof (ipv_eq_cong G Delta elt sig K1 (TmFst p_cr) c HK1
                (ND_Ax _ _ G Delta _ HDel (Ax_D2_Fst Intuitionistic G elt sig c rec_res Hc Hrec))) as HFstK.
  assert (HK1_l : tm_subst0 (TmFst p_cr) K1 = tm_subst (scons (TmFst p_cr) (scons (TmSnd p_cr) TmVar)) K)
    by (unfold K1, tm_subst0; rewrite tm_subst_comp; apply tm_subst_ext; intros [|[|i]]; simpl; [reflexivity | apply tm_subst0_shift | reflexivity]).
  assert (HK1_r : tm_subst0 c K1 = tm_subst (scons c (scons (TmSnd p_cr) TmVar)) K)
    by (unfold K1, tm_subst0; rewrite tm_subst_comp; apply tm_subst_ext; intros [|[|i]]; simpl; [reflexivity | apply tm_subst0_shift | reflexivity]).
  rewrite HK1_l, HK1_r in HFstK.
  set (K2 := tm_subst (scons (tm_shift c) (scons (TmVar 0) (fun i => TmVar (S i)))) K).
  assert (HK2 : has_type (sig :: G) K2 sig).
  { unfold K2; apply (has_type_subst (elt :: sig :: G) (sig :: G) _ K sig HK); [solve_ctx |].
    intros [|[|i]] a Hnth; simpl in *.
    - inversion Hnth; subst; apply has_type_weaken; [exact Hsig | exact Hc].
    - inversion Hnth; subst; solve_ht.
    - apply T_Var; [solve_ctx | exact Hnth]. }
  pose proof (ipv_eq_cong G Delta sig sig K2 (TmSnd p_cr) rec_res HK2
                (ND_Ax _ _ G Delta _ HDel (Ax_D2_Snd Intuitionistic G elt sig c rec_res Hc Hrec))) as HSndK.
  assert (HK2_l : tm_subst0 (TmSnd p_cr) K2 = tm_subst (scons c (scons (TmSnd p_cr) TmVar)) K)
    by (unfold K2, tm_subst0; rewrite tm_subst_comp; apply tm_subst_ext; intros [|[|i]]; simpl; [apply tm_subst0_shift | reflexivity | reflexivity]).
  assert (HK2_r : tm_subst0 rec_res K2 = tm_subst (scons c (scons rec_res TmVar)) K)
    by (unfold K2, tm_subst0; rewrite tm_subst_comp; apply tm_subst_ext; intros [|[|i]]; simpl; [apply tm_subst0_shift | reflexivity | reflexivity]).
  rewrite HK2_l, HK2_r in HSndK.
  unfold iter_step_cand; fold br.
  eapply ipv_eq_trans; [exact Hcong1 |].
  eapply ipv_eq_trans; [exact Hbeta |].
  eapply ipv_eq_trans; [exact HFstK | exact HSndK].
Qed.

(* ========================================================================= *)
(* 7. Exported Equations for w2_len, count_ff, and CSP/WH/Alpha Iterators    *)
(* ========================================================================= *)

Local Transparent w2_len.

Theorem w2_len_nil :
  fp_prv __fp_ipv []
    (FmEq TyN1 (w2_len (TmNil TyTwo)) TmZeroN1).
Proof.
  apply ipv_to_prv, list_len_nil_nd; [reflexivity | reflexivity | constructor].
Qed.

Theorem w2_len_cons :
  fp_prv __fp_ipv [TyTwo; TyW2]
    (FmEq TyN1
      (w2_len (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmSucc (w2_len (TmVar 1)))).
Proof.
  apply ipv_to_prv, list_len_cons_nd; [constructor | solve_ht | solve_ht].
Qed.

Local Opaque w2_len.

Local Lemma w2_len_nil_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (w2_len (TmNil TyTwo)) TmZeroN1).
Proof.
  intros G Delta Hctx HDel.
  apply prv_to_ipv; [exact HDel |].
  pose proof (hilbert_weaken_nil Intuitionistic (muPV_axiom Intuitionistic) G _ Hctx w2_len_nil) as Hw.
  simp_sub; simpl in Hw; rewrite tm_ren_w2_len in Hw; exact Hw.
Qed.

Local Lemma w2_len_cons_nd : forall G Delta b w,
  Forall (wf_fm G) Delta -> has_type G b TyTwo -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (w2_len (TmCons TyTwo b w)) (TmSucc (w2_len w))).
Proof.
  intros G Delta b w HDel Hb Hw.
  pose proof (ipv_inst2 G Delta TyTwo TyW2 b w _ HDel Hb Hw w2_len_cons) as H;
    unfold fm_subst in H; rewrite !tm_subst_w2_len in H; simpl in H; exact H.
Qed.

(* --- count_ff unfolding and properties --- *)

Local Transparent __count_ff_at count_ff.

Local Lemma count_ff_cand_nil_nd : forall G Delta rho_b b,
  Forall (wf_fm G) Delta -> has_type G b rho_b ->
  muIPV_nd G Delta
    (FmEq TyN1
      (iter_step_cand (FList TyTwo) TyN1
        (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) __count_ff_step b)
      TmZeroN1).
Proof.
  intros G Delta rho_b b HDel Hb.
  unfold __count_ff_step.
  apply (elt_iter_cand_nil_nd G Delta TyTwo TyN1 rho_b TmZeroN1
           (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))) b);
    [reflexivity | reflexivity | exact HDel | solve_ht | solve_ht | exact Hb | intros; reflexivity].
Qed.

Local Lemma count_ff_cand_cons_nd : forall G Delta rho_b b d rest,
  Forall (wf_fm G) Delta -> has_type G d TyTwo -> has_type G rest TyW2 -> has_type G b rho_b ->
  muIPV_nd G Delta
    (FmEq TyN1
      (iter_step_cand (FList TyTwo) TyN1
        (TmInr TyOne (TyProd TyTwo TyW2) (TmPair d rest)) __count_ff_step b)
      (TmCase d (TmSucc (tm_shift (__count_ff_at b rest))) (tm_shift (__count_ff_at b rest)))).
Proof.
  intros G Delta rho_b b d rest HDel Hd Hrest Hb.
  set (K := TmCase (TmVar 0) (TmSucc (tm_shift (TmVar 1))) (tm_shift (TmVar 1))).
  pose proof (elt_iter_cand_cons_nd G Delta TyTwo TyN1 rho_b TmZeroN1 K d rest b
                eq_refl eq_refl
                (fun alpha beta br0 Halp Hbet Hbr0 => map_TyTwo_id_nd G Delta alpha beta br0 d Halp Hbet HDel Hbr0 Hd)
                HDel ltac:(solve_ht) ltac:(unfold K; solve_ht) Hd Hrest Hb) as Hc.
  unfold K in Hc; cbn [tm_subst scons] in Hc.
  rewrite !up_tm_tm_shift in Hc; cbn [tm_subst scons] in Hc.
  exact Hc.
Qed.

Local Lemma count_ff_case_norm_le_nd : forall G Delta d r rest,
  Forall (wf_fm G) Delta -> has_type G d TyTwo -> has_type G r TyN1 -> has_type G rest TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm rest)) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (TmCase d (TmSucc (tm_shift r)) (tm_shift r)))
      (TmNorm (TmCons TyTwo d rest))).
Proof.
  intros G Delta d r rest HDel Hd Hr Hrest Hle.
  pose proof (has_type_wf_ctx _ _ _ Hd) as Hctx.
  assert (Hcn : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo d rest)) (__iter_succ 5 (TmNorm rest))))
    by (apply norm_Cons_W2_eq_nd; assumption).
  eapply ipv_sub_eq_r; [apply ipv_eq_sym, Hcn |].
  eapply two_cases_eq_nd with (b := d); [exact HDel | exact Hd | |].
  - set (D1 := FmEq TyTwo d TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    pose proof (ipv_eq_cong G D1 TyTwo TyN1
                  (TmCase (TmVar 0) (TmSucc (tm_shift (tm_shift r))) (tm_shift (tm_shift r)))
                  d TmFF ltac:(solve_ht) (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as Hc1.
    unfold tm_subst0 in Hc1; cbn [tm_subst] in Hc1; rewrite !up_tm_tm_shift, !tm_subst_scons_shift in Hc1.
    pose proof (case_ff_nd G D1 TyN1 (TmSucc (tm_shift r)) (tm_shift r) Hctx HD1 ltac:(solve_ht) ltac:(solve_ht)) as Hc2.
    unfold tm_subst0 in Hc2; cbn [tm_subst] in Hc2; rewrite tm_subst_scons_shift in Hc2.
    assert (Heq_sr : muIPV_nd G D1 (FmEq TyN1 (TmCase d (TmSucc (tm_shift r)) (tm_shift r)) (TmSucc r)))
      by (eapply ipv_eq_trans; [exact Hc1 | exact Hc2]).
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [eapply ipv_norm_cong; exact Heq_sr | apply norm_Succ_eq_nd; [exact HD1 | exact Hr]] |].
    apply (iter_succ_le_mono_nd 2 5); [lia | apply ipv_weaken1; [solve_wf | exact Hle]].
  - set (D1 := FmEq TyTwo d TmTT :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    pose proof (ipv_eq_cong G D1 TyTwo TyN1
                  (TmCase (TmVar 0) (TmSucc (tm_shift (tm_shift r))) (tm_shift (tm_shift r)))
                  d TmTT ltac:(solve_ht) (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as Hc1.
    unfold tm_subst0 in Hc1; cbn [tm_subst] in Hc1; rewrite !up_tm_tm_shift, !tm_subst_scons_shift in Hc1.
    pose proof (case_tt_nd G D1 TyN1 (TmSucc (tm_shift r)) (tm_shift r) Hctx HD1 ltac:(solve_ht) ltac:(solve_ht)) as Hc2.
    unfold tm_subst0 in Hc2; rewrite tm_subst0_shift in Hc2.
    assert (Heq_r : muIPV_nd G D1 (FmEq TyN1 (TmCase d (TmSucc (tm_shift r)) (tm_shift r)) r))
      by (eapply ipv_eq_trans; [exact Hc1 | exact Hc2]).
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Heq_r |].
    apply (iter_succ_le_mono_nd 0 5); [lia | apply ipv_weaken1; [solve_wf | exact Hle]].
Qed.

Local Lemma count_ff_at_nil_nd : forall G Delta rho_b b,
  Forall (wf_fm G) Delta -> has_type G b rho_b ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b)) ->
  muIPV_nd G Delta (FmEq TyN1 (__count_ff_at b (TmNil TyTwo)) TmZeroN1).
Proof.
  intros G Delta rho_b b HDel Hb Hle.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (count_ff_cand_nil_nd G Delta rho_b b HDel Hb) as Hcand.
  assert (Hc_le : muIPV_nd G Delta
                    (FmSub TyN1 TyN1
                      (TmNorm (iter_step_cand (FList TyTwo) TyN1 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) __count_ff_step b))
                      (TmNorm b))).
  { eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hcand |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_ZeroN1_eq_Nil_nd; [reflexivity | exact Hctx | exact HDel] | exact Hle]. }
  assert (HI1 : muIPV_nd G Delta
                  (FmEq TyN1 (__count_ff_at b (TmNil TyTwo))
                    (iter_step_cand (FList TyTwo) TyN1 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) __count_ff_step b))).
  { eapply ND_ImpE; [| exact Hc_le].
    apply ND_Ax; [exact HDel |].
    apply (Ax_I1 Intuitionistic G (FList TyTwo) TyN1 rho_b (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) __count_ff_step b
             eq_refl eq_refl (T_Inl G TyOne (TyProd TyTwo TyW2) TmUnit eq_refl (T_Unit G Hctx))
             (ht_count_ff_step G Hctx) Hb). }
  eapply ipv_eq_trans; [exact HI1 | exact Hcand].
Qed.

Local Lemma count_ff_at_norm_le_nd : forall G Delta rho_b b w,
  Forall (wf_fm G) Delta -> has_type G b rho_b -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm b)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (__count_ff_at b w)) (TmNorm w)).
Proof.
  intros G Delta rho_b b w HDel Hb Hw Hwb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (has_type_closed _ _ _ Hb) as Hrhob.
  set (phi := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (tm_shift b)))
                    (FmSub TyN1 TyN1 (TmNorm (__count_ff_at (tm_shift b) (TmVar 0))) (TmNorm (TmVar 0)))).
  assert (Himp : muIPV_nd G Delta (fm_subst0 w phi)).
  { apply (list_ind_on_nd G Delta TyTwo w phi eq_refl HDel Hw ltac:(unfold phi; solve_wf) ltac:(unfold phi; solve_d0)).
    - unfold phi; simp_sub.
      apply ND_ImpI; [solve_wf |].
      set (D0 := FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b) :: Delta).
      pose proof (count_ff_at_nil_nd G D0 rho_b b ltac:(solve_del) Hb (ND_Hyp _ _ _ _ _ Hctx ltac:(solve_del) (or_introl eq_refl))) as He0.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact He0 |].
      eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_ZeroN1_eq_Nil_nd; [reflexivity | exact Hctx | solve_del] |].
      apply sub_refl_nd; [reflexivity | solve_del | solve_ht].
    - unfold phi; simp_sub.
      set (G2 := TyW2 :: TyTwo :: G); assert (Hctx2 : wf_ctx G2 = true) by solve_ctx.
      set (b2 := tm_shift (tm_shift b)).
      assert (Hb2 : has_type G2 b2 rho_b) by (unfold b2; solve_ht).
      apply ND_ImpI; [solve_wf |].
      set (D2 := FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm b2)
                 :: FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm b2))
                          (FmSub TyN1 TyN1 (TmNorm (__count_ff_at b2 (TmVar 0))) (TmNorm (TmVar 0)))
                 :: map fm_shift (map fm_shift Delta)).
      assert (HD2 : Forall (wf_fm G2) D2) by (unfold D2, b2; solve_del).
      assert (Hcons_le : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm b2)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      assert (Hrest_le : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm b2))).
      { eapply ipv_sub_trans; [eapply ipv_norm_mono; apply tl_sub_cons_nd; [exact HD2 | solve_ht | solve_ht] | exact Hcons_le]. }
      assert (HIH_le : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (__count_ff_at b2 (TmVar 0))) (TmNorm (TmVar 0))))
        by (eapply ND_ImpE; [apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity] | exact Hrest_le]).
      pose proof (count_ff_cand_cons_nd G2 D2 rho_b b2 (TmVar 1) (TmVar 0) HD2 ltac:(solve_ht) ltac:(solve_ht) Hb2) as Hcand.
      pose proof (count_ff_case_norm_le_nd G2 D2 (TmVar 1) (__count_ff_at b2 (TmVar 0)) (TmVar 0) HD2 ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) HIH_le) as Hcase_le.
      assert (Hcand_le_cons : muIPV_nd G2 D2
                (FmSub TyN1 TyN1
                  (TmNorm (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) __count_ff_step b2))
                  (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0)))))
        by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hcand | exact Hcase_le]).
      assert (Hcand_le_b : muIPV_nd G2 D2
                (FmSub TyN1 TyN1
                  (TmNorm (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) __count_ff_step b2))
                  (TmNorm b2)))
        by (eapply ipv_sub_trans; [exact Hcand_le_cons | exact Hcons_le]).
      assert (HI1 : muIPV_nd G2 D2
                      (FmEq TyN1 (__count_ff_at b2 (TmCons TyTwo (TmVar 1) (TmVar 0)))
                        (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) __count_ff_step b2))).
      { eapply ND_ImpE; [| exact Hcand_le_b].
        apply ND_Ax; [exact HD2 |].
        apply (Ax_I1 Intuitionistic G2 (FList TyTwo) TyN1 rho_b
                 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) __count_ff_step b2
                 eq_refl eq_refl (T_Inr G2 TyOne (TyProd TyTwo TyW2) _ eq_refl (T_Pair _ _ _ _ _ ltac:(solve_ht) ltac:(solve_ht)))
                 (ht_count_ff_step G2 Hctx2) Hb2). }
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact HI1 | exact Hcand_le_cons]. }
  unfold phi in Himp; simp_sub_in Himp.
  eapply ND_ImpE; [exact Himp | exact Hwb].
Qed.

Local Lemma count_ff_at_cons_nd : forall G Delta rho_b b d rest,
  Forall (wf_fm G) Delta -> has_type G b rho_b -> has_type G d TyTwo -> has_type G rest TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo d rest)) (TmNorm b)) ->
  muIPV_nd G Delta
    (FmEq TyN1 (__count_ff_at b (TmCons TyTwo d rest))
      (TmCase d (TmSucc (tm_shift (__count_ff_at b rest))) (tm_shift (__count_ff_at b rest)))).
Proof.
  intros G Delta rho_b b d rest HDel Hb Hd Hrest Hle.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hrest_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm rest) (TmNorm b)))
    by (eapply ipv_sub_trans; [eapply ipv_norm_mono; apply tl_sub_cons_nd; [exact HDel | exact Hd | exact Hrest] | exact Hle]).
  pose proof (count_ff_at_norm_le_nd G Delta rho_b b rest HDel Hb Hrest Hrest_b) as Hnorm_r.
  pose proof (count_ff_cand_cons_nd G Delta rho_b b d rest HDel Hd Hrest Hb) as Hcand.
  pose proof (count_ff_case_norm_le_nd G Delta d (__count_ff_at b rest) rest HDel Hd ltac:(solve_ht) Hrest Hnorm_r) as Hcase_le.
  assert (Hcand_le_b : muIPV_nd G Delta
            (FmSub TyN1 TyN1
              (TmNorm (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair d rest)) __count_ff_step b))
              (TmNorm b))).
  { eapply ipv_sub_trans; [| exact Hle].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hcand | exact Hcase_le]. }
  assert (HI1 : muIPV_nd G Delta
                  (FmEq TyN1 (__count_ff_at b (TmCons TyTwo d rest))
                    (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair d rest)) __count_ff_step b))).
  { eapply ND_ImpE; [| exact Hcand_le_b].
    apply ND_Ax; [exact HDel |].
    apply (Ax_I1 Intuitionistic G (FList TyTwo) TyN1 rho_b
             (TmInr TyOne (TyProd TyTwo TyW2) (TmPair d rest)) __count_ff_step b
             eq_refl eq_refl (T_Inr G TyOne (TyProd TyTwo TyW2) _ eq_refl (T_Pair _ _ _ _ _ Hd Hrest))
             (ht_count_ff_step G Hctx) Hb). }
  eapply ipv_eq_trans; [exact HI1 | exact Hcand].
Qed.

Local Lemma count_ff_two_bounds_nd : forall G Delta rho1 rho2 b1 b2 w,
  Forall (wf_fm G) Delta ->
  has_type G b1 rho1 -> has_type G b2 rho2 -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm b1)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm b2)) ->
  muIPV_nd G Delta (FmEq TyN1 (__count_ff_at b1 w) (__count_ff_at b2 w)).
Proof.
  intros G Delta rho1 rho2 b1 b2 w HDel Hb1 Hb2 Hw Hle1 Hle2.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  pose proof (has_type_closed _ _ _ Hb1) as Hc1.
  pose proof (has_type_closed _ _ _ Hb2) as Hc2.
  set (phi := FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (tm_shift b1)))
                           (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (tm_shift b2))))
                    (FmEq TyN1 (__count_ff_at (tm_shift b1) (TmVar 0))
                               (__count_ff_at (tm_shift b2) (TmVar 0)))).
  assert (Himp : muIPV_nd G Delta (fm_subst0 w phi)).
  { apply (list_ind_on_nd G Delta TyTwo w phi eq_refl HDel Hw ltac:(unfold phi; solve_wf) ltac:(unfold phi; solve_d0)).
    - unfold phi; simp_sub.
      apply ND_ImpI; [solve_wf |].
      set (D0 := FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b1))
                       (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b2)) :: Delta).
      assert (HA0 : muIPV_nd G D0 (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b1))
                                         (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b2))))
        by (apply ND_Hyp; [exact Hctx | solve_del | left; reflexivity]).
      eapply ipv_eq_trans;
        [ eapply count_ff_at_nil_nd; [solve_del | exact Hb1 | exact (ND_AndE1 _ _ _ _ _ _ HA0)]
        | apply ipv_eq_sym; eapply count_ff_at_nil_nd; [solve_del | exact Hb2 | exact (ND_AndE2 _ _ _ _ _ _ HA0)] ].
    - unfold phi; simp_sub.
      set (G2 := TyW2 :: TyTwo :: G); assert (Hctx2 : wf_ctx G2 = true) by solve_ctx.
      set (b1_2 := tm_shift (tm_shift b1)); assert (Hb1_2 : has_type G2 b1_2 rho1) by (unfold b1_2; solve_ht).
      set (b2_2 := tm_shift (tm_shift b2)); assert (Hb2_2 : has_type G2 b2_2 rho2) by (unfold b2_2; solve_ht).
      apply ND_ImpI; [solve_wf |].
      set (D2 := FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm b1_2))
                       (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm b2_2))
                 :: FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm b1_2))
                                 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm b2_2)))
                          (FmEq TyN1 (__count_ff_at b1_2 (TmVar 0)) (__count_ff_at b2_2 (TmVar 0)))
                 :: map fm_shift (map fm_shift Delta)).
      assert (HD2 : Forall (wf_fm G2) D2) by (unfold D2, b1_2, b2_2; solve_del).
      assert (HAc : muIPV_nd G2 D2 (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm b1_2))
                                          (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm b2_2))))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      assert (Htl : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0)))))
        by (eapply ipv_norm_mono; apply tl_sub_cons_nd; [exact HD2 | solve_ht | solve_ht]).
      assert (HIH_eq : muIPV_nd G2 D2 (FmEq TyN1 (__count_ff_at b1_2 (TmVar 0)) (__count_ff_at b2_2 (TmVar 0)))).
      { eapply ND_ImpE; [apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity] |].
        apply ND_AndI; eapply ipv_sub_trans; [exact Htl | exact (ND_AndE1 _ _ _ _ _ _ HAc) | exact Htl | exact (ND_AndE2 _ _ _ _ _ _ HAc)]. }
      pose proof (count_ff_at_cons_nd G2 D2 rho1 b1_2 (TmVar 1) (TmVar 0) HD2 Hb1_2 ltac:(solve_ht) ltac:(solve_ht) (ND_AndE1 _ _ _ _ _ _ HAc)) as Hu1.
      pose proof (count_ff_at_cons_nd G2 D2 rho2 b2_2 (TmVar 1) (TmVar 0) HD2 Hb2_2 ltac:(solve_ht) ltac:(solve_ht) (ND_AndE2 _ _ _ _ _ _ HAc)) as Hu2.
      pose proof (ipv_eq_cong G2 D2 TyN1 TyN1
                    (TmCase (TmVar 2) (TmSucc (tm_shift (TmVar 0))) (tm_shift (TmVar 0)))
                    (__count_ff_at b1_2 (TmVar 0)) (__count_ff_at b2_2 (TmVar 0)) ltac:(solve_ht) HIH_eq) as Hcase_cong.
      unfold tm_subst0 in Hcase_cong; cbn [tm_subst scons] in Hcase_cong; rewrite !up_tm_tm_shift in Hcase_cong; cbn [tm_subst scons] in Hcase_cong.
      eapply ipv_eq_trans; [exact Hu1 | eapply ipv_eq_trans; [exact Hcase_cong | apply ipv_eq_sym, Hu2]]. }
  unfold phi in Himp; simp_sub_in Himp.
  eapply ND_ImpE; [exact Himp | apply ND_AndI; [exact Hle1 | exact Hle2]].
Qed.

Theorem count_ff_nil :
  fp_prv __fp_ipv []
    (FmEq TyN1 (count_ff (TmNil TyTwo)) TmZeroN1).
Proof.
  apply ipv_to_prv; unfold count_ff.
  eapply count_ff_at_nil_nd; [constructor | solve_ht | apply sub_refl_nd; [reflexivity | constructor | solve_ht]].
Qed.

Theorem count_ff_cons :
  fp_prv __fp_ipv [TyTwo; TyW2]
    (FmEq TyN1
      (count_ff (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCase (TmVar 0)
        (TmSucc (tm_shift (count_ff (TmVar 1))))
        (tm_shift (count_ff (TmVar 1))))).
Proof.
  apply ipv_to_prv; unfold count_ff.
  set (G := [TyTwo; TyW2]).
  pose proof (count_ff_at_cons_nd G [] TyW2 (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 0) (TmVar 1)
                (Forall_nil _) ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht)
                (sub_refl_nd TyN1 G [] _ eq_refl (Forall_nil _) ltac:(solve_ht))) as Hu.
  pose proof (count_ff_two_bounds_nd G [] TyW2 TyW2 (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 1) (TmVar 1)
                (Forall_nil _) ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht)
                (ipv_norm_mono _ _ _ _ _ _ (tl_sub_cons_nd G [] TyTwo (TmVar 0) (TmVar 1) (Forall_nil _) ltac:(solve_ht) ltac:(solve_ht)))
                (sub_refl_nd TyN1 G [] _ eq_refl (Forall_nil _) ltac:(solve_ht))) as Htb.
  pose proof (ipv_eq_cong G [] TyN1 TyN1
                (TmCase (TmVar 1) (TmSucc (tm_shift (TmVar 0))) (tm_shift (TmVar 0)))
                (__count_ff_at (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 1))
                (__count_ff_at (TmVar 1) (TmVar 1)) ltac:(solve_ht) Htb) as Hc.
  unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc; rewrite !up_tm_tm_shift in Hc; cbn [tm_subst scons] in Hc.
  eapply ipv_eq_trans; [exact Hu | exact Hc].
Qed.

Local Opaque __count_ff_at count_ff.

Local Lemma count_ff_nil_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff (TmNil TyTwo)) TmZeroN1).
Proof.
  intros G Delta Hctx HDel.
  apply prv_to_ipv; [exact HDel |].
  pose proof (hilbert_weaken_nil Intuitionistic (muPV_axiom Intuitionistic) G _ Hctx count_ff_nil) as Hw.
  unfold fm_ren in Hw; rewrite tm_ren_count_ff in Hw; simpl in Hw; exact Hw.
Qed.

Local Lemma count_ff_cons_nd : forall G Delta b w,
  Forall (wf_fm G) Delta -> has_type G b TyTwo -> has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyN1 (count_ff (TmCons TyTwo b w))
      (TmCase b (TmSucc (tm_shift (count_ff w))) (tm_shift (count_ff w)))).
Proof.
  intros G Delta b w HDel Hb Hw.
  pose proof (ipv_inst2 G Delta TyTwo TyW2 b w _ HDel Hb Hw count_ff_cons) as H.
  unfold fm_subst in H; rewrite !tm_subst_count_ff in H; cbn [tm_subst scons] in H.
  rewrite !up_tm_tm_shift, !tm_subst_count_ff in H; cbn [tm_subst scons] in H; exact H.
Qed.

Local Lemma count_ff_cons_ff_nd : forall G Delta w,
  Forall (wf_fm G) Delta -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff (TmCons TyTwo TmFF w)) (TmSucc (count_ff w))).
Proof.
  intros G Delta w HDel Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  eapply ipv_eq_trans; [apply count_ff_cons_nd; [exact HDel | solve_ht | exact Hw] |].
  pose proof (case_ff_nd G Delta TyN1 (TmSucc (tm_shift (count_ff w))) (tm_shift (count_ff w)) Hctx HDel ltac:(solve_ht) ltac:(solve_ht)) as Hc.
  unfold tm_subst0 in Hc; cbn [tm_subst] in Hc; rewrite tm_subst_scons_shift in Hc; exact Hc.
Qed.

Local Lemma count_ff_cons_tt_nd : forall G Delta w,
  Forall (wf_fm G) Delta -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff (TmCons TyTwo TmTT w)) (count_ff w)).
Proof.
  intros G Delta w HDel Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  eapply ipv_eq_trans; [apply count_ff_cons_nd; [exact HDel | solve_ht | exact Hw] |].
  pose proof (case_tt_nd G Delta TyN1 (TmSucc (tm_shift (count_ff w))) (tm_shift (count_ff w)) Hctx HDel ltac:(solve_ht) ltac:(solve_ht)) as Hc.
  rewrite tm_subst0_shift in Hc; exact Hc.
Qed.

Local Lemma count_ff_le_cons_nd : forall G Delta b w,
  Forall (wf_fm G) Delta -> has_type G b TyTwo -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff w) (count_ff (TmCons TyTwo b w))).
Proof.
  intros G Delta b w HDel Hb Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  eapply two_cases_eq_nd with (b := b); [exact HDel | exact Hb | |].
  - assert (Hc : muIPV_nd G (FmEq TyTwo b TmFF :: Delta) (FmEq TyN1 (count_ff (TmCons TyTwo b w)) (TmSucc (count_ff w)))).
    { eapply ipv_eq_trans;
        [ apply ipv_count_ff_cong, ipv_cons_cong_nd; [apply ND_Hyp; [exact Hctx | solve_del | left; reflexivity] | apply ND_EqI; [solve_del | exact Hw]]
        | apply count_ff_cons_ff_nd; [solve_del | exact Hw] ]. }
    eapply ipv_sub_eq_r; [apply ipv_eq_sym, Hc | apply n_sub_succ_n_nd; [solve_del | solve_ht]].
  - assert (Hc : muIPV_nd G (FmEq TyTwo b TmTT :: Delta) (FmEq TyN1 (count_ff (TmCons TyTwo b w)) (count_ff w))).
    { eapply ipv_eq_trans;
        [ apply ipv_count_ff_cong, ipv_cons_cong_nd; [apply ND_Hyp; [exact Hctx | solve_del | left; reflexivity] | apply ND_EqI; [solve_del | exact Hw]]
        | apply count_ff_cons_tt_nd; [solve_del | exact Hw] ]. }
    eapply ipv_sub_eq_r; [apply ipv_eq_sym, Hc | apply sub_refl_nd; [reflexivity | solve_del | solve_ht]].
Qed.

Local Lemma count_ff_cons_le_succ_nd : forall G Delta b w,
  Forall (wf_fm G) Delta -> has_type G b TyTwo -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff (TmCons TyTwo b w)) (TmSucc (count_ff w))).
Proof.
  intros G Delta b w HDel Hb Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  eapply two_cases_eq_nd with (b := b); [exact HDel | exact Hb | |].
  - assert (Hc : muIPV_nd G (FmEq TyTwo b TmFF :: Delta) (FmEq TyN1 (count_ff (TmCons TyTwo b w)) (TmSucc (count_ff w)))).
    { eapply ipv_eq_trans;
        [ apply ipv_count_ff_cong, ipv_cons_cong_nd; [apply ND_Hyp; [exact Hctx | solve_del | left; reflexivity] | apply ND_EqI; [solve_del | exact Hw]]
        | apply count_ff_cons_ff_nd; [solve_del | exact Hw] ]. }
    eapply ipv_sub_eq_l; [apply ipv_eq_sym, Hc | apply sub_refl_nd; [reflexivity | solve_del | solve_ht]].
  - assert (Hc : muIPV_nd G (FmEq TyTwo b TmTT :: Delta) (FmEq TyN1 (count_ff (TmCons TyTwo b w)) (count_ff w))).
    { eapply ipv_eq_trans;
        [ apply ipv_count_ff_cong, ipv_cons_cong_nd; [apply ND_Hyp; [exact Hctx | solve_del | left; reflexivity] | apply ND_EqI; [solve_del | exact Hw]]
        | apply count_ff_cons_tt_nd; [solve_del | exact Hw] ]. }
    eapply ipv_sub_eq_l; [apply ipv_eq_sym, Hc | apply n_sub_succ_n_nd; [solve_del | solve_ht]].
Qed.

Local Lemma count_ff_cons_eq_zero_1_nd : forall G Delta b w,
  has_type G b TyTwo -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff (TmCons TyTwo b w)) TmZeroN1) ->
  muIPV_nd G Delta (FmEq TyTwo b TmTT).
Proof.
  intros G Delta b w Hb Hw Hz.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hz) as [Hctx [HDel _]].
  eapply two_cases_eq_nd with (b := b); [exact HDel | exact Hb | | apply ND_Hyp; [exact Hctx | solve_del | left; reflexivity]].
  set (D1 := FmEq TyTwo b TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
  assert (Hc : muIPV_nd G D1 (FmEq TyN1 (TmSucc (count_ff w)) TmZeroN1)).
  { eapply ipv_eq_trans; [apply ipv_eq_sym, count_ff_cons_ff_nd; [exact HD1 | exact Hw] |].
    eapply ipv_eq_trans;
      [ apply ipv_count_ff_cong, ipv_cons_cong_nd; [apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | apply ND_EqI; [exact HD1 | exact Hw]]
      | apply ipv_weaken1; [solve_wf | exact Hz] ]. }
  apply ND_BotE; [solve_wf |].
  eapply ND_ImpE; [apply zero_neq_succ_nd; [exact HD1 | solve_ht] | apply ipv_eq_sym, Hc].
Qed.

Local Lemma count_ff_cons_eq_zero_2_nd : forall G Delta b w,
  has_type G b TyTwo -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff (TmCons TyTwo b w)) TmZeroN1) ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff w) TmZeroN1).
Proof.
  intros G Delta b w Hb Hw Hz.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hz) as [_ [HDel _]].
  pose proof (count_ff_cons_eq_zero_1_nd G Delta b w Hb Hw Hz) as Hb_tt.
  eapply ipv_eq_trans; [apply ipv_eq_sym, count_ff_cons_tt_nd; [exact HDel | exact Hw] |].
  eapply ipv_eq_trans;
    [ apply ipv_count_ff_cong, ipv_cons_cong_nd; [apply ipv_eq_sym, Hb_tt | apply ND_EqI; [exact HDel | exact Hw]]
    | exact Hz ].
Qed.

(* --- wh_consistent_nil and wh_consistent_cons --- *)

Local Transparent wh_consistent.

Theorem wh_consistent_nil :
  fp_prv __fp_ipv [TyAssign4; TyProofWH]
    (FmEq TyTwo
      (wh_consistent (TmVar 0) (TmVar 1) (TmNil TyCon2_4))
      TmTT).
Proof.
  apply ipv_to_prv; unfold wh_consistent.
  set (G := [TyAssign4; TyProofWH]).
  pose proof (elt_iter_cand_nil_nd G [] TyCon2_4 TyTwo TyTwo TmTT
    (__band
      (__band (__wh4_eq (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmFst (TmVar 0)))))
                        (__wh_encode (__sym4_nth (tm_shift (tm_shift (TmVar 0))) (TmFst (TmFst (TmFst (TmVar 0)))))))
              (__wh4_eq (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmFst (TmVar 0)))))
                        (__wh_encode (__sym4_nth (tm_shift (tm_shift (TmVar 0))) (TmSnd (TmFst (TmFst (TmVar 0))))))))
      (TmSnd (TmVar 0)))
    TmTT eq_refl eq_refl (Forall_nil _) ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht)
    (fun _ _ => eq_refl)) as Hcand.
  assert (Hle : muIPV_nd G []
                  (FmSub TyN1 TyN1
                    (TmNorm (iter_step_cand (FList TyCon2_4) TyTwo (TmInl TyOne (TyProd TyCon2_4 TyCSP2_4) TmUnit) _ TmTT))
                    (TmNorm TmTT))).
  { eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hcand | apply sub_refl_nd; [reflexivity | constructor | solve_ht]]. }
  eapply ipv_eq_trans; [| exact Hcand].
  eapply ND_ImpE; [| exact Hle].
  apply ND_Ax; [constructor |].
  apply (Ax_I1 Intuitionistic G (FList TyCon2_4) TyTwo TyTwo (TmInl TyOne (TyProd TyCon2_4 TyCSP2_4) TmUnit) _ TmTT
           eq_refl eq_refl (T_Inl G TyOne (TyProd TyCon2_4 TyCSP2_4) TmUnit eq_refl (T_Unit G eq_refl))
           ltac:(change (ty_subst0 TyTwo (FList TyCon2_4)) with (TySum TyOne (TyProd TyCon2_4 TyTwo)); solve_ht)
           ltac:(solve_ht)).
Qed.

Theorem wh_consistent_cons :
  fp_prv __fp_ipv [TyAssign4; TyProofWH; TyCon2_4; TyCSP2_4]
    (FmEq TyTwo
      (wh_consistent (TmVar 0) (TmVar 1) (TmCons TyCon2_4 (TmVar 2) (TmVar 3)))
      (__band
        (__band (__wh4_eq (__wh4_nth (TmVar 1) (TmFst (TmFst (TmVar 2))))
                          (__wh_encode (__sym4_nth (TmVar 0) (TmFst (TmFst (TmVar 2))))))
                (__wh4_eq (__wh4_nth (TmVar 1) (TmSnd (TmFst (TmVar 2))))
                          (__wh_encode (__sym4_nth (TmVar 0) (TmSnd (TmFst (TmVar 2)))))))
        (wh_consistent (TmVar 0) (TmVar 1) (TmVar 3)))).
Proof.
  apply ipv_to_prv; unfold wh_consistent.
  set (G := [TyAssign4; TyProofWH; TyCon2_4; TyCSP2_4]).
  set (K := __band
              (__band (__wh4_eq (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmVar 0))))
                                (__wh_encode (__sym4_nth (tm_shift (tm_shift (TmVar 0))) (TmFst (TmFst (TmVar 0))))))
                      (__wh4_eq (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmVar 0))))
                                (__wh_encode (__sym4_nth (tm_shift (tm_shift (TmVar 0))) (TmSnd (TmFst (TmVar 0)))))))
              (TmVar 1)).
  pose proof (elt_iter_cand_cons_nd G [] TyCon2_4 TyTwo TyTwo TmTT K (TmVar 2) (TmVar 3) TmTT
                eq_refl eq_refl
                (fun alpha beta br0 Halp Hbet Hbr0 => map_TyCon2_4_id_nd G [] alpha beta br0 (TmVar 2) Halp Hbet (Forall_nil _) Hbr0 ltac:(solve_ht))
                (Forall_nil _) ltac:(solve_ht) ltac:(unfold K; solve_ht) ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht)) as Hcand.
  assert (Heq_cb :
    tm_subst (scons (TmFst (TmVar 0)) (scons (TmSnd (TmVar 0)) (fun i => TmVar (S (S i))))) K =
    __band
      (__band (__wh4_eq (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmFst (TmVar 0)))))
                        (__wh_encode (__sym4_nth (tm_shift (tm_shift (TmVar 0))) (TmFst (TmFst (TmFst (TmVar 0)))))))
              (__wh4_eq (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmFst (TmVar 0)))))
                        (__wh_encode (__sym4_nth (tm_shift (tm_shift (TmVar 0))) (TmSnd (TmFst (TmFst (TmVar 0))))))))
      (TmSnd (TmVar 0)))
    by (unfold K; simp_sub; reflexivity).
  rewrite Heq_cb in Hcand.
  assert (Heq_rhs :
    tm_subst (scons (TmVar 2) (scons
      (TmIter (FList TyCon2_4) TyTwo (TmVar 3)
        (TmCase (TmVar 0) TmTT
          (__band
            (__band (__wh4_eq (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmFst (TmVar 0)))))
                              (__wh_encode (__sym4_nth (tm_shift (tm_shift (TmVar 0))) (TmFst (TmFst (TmFst (TmVar 0)))))))
                    (__wh4_eq (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmFst (TmVar 0)))))
                              (__wh_encode (__sym4_nth (tm_shift (tm_shift (TmVar 0))) (TmSnd (TmFst (TmFst (TmVar 0))))))))
            (TmSnd (TmVar 0)))) TmTT) TmVar)) K =
    __band
      (__band (__wh4_eq (__wh4_nth (TmVar 1) (TmFst (TmFst (TmVar 2))))
                        (__wh_encode (__sym4_nth (TmVar 0) (TmFst (TmFst (TmVar 2))))))
              (__wh4_eq (__wh4_nth (TmVar 1) (TmSnd (TmFst (TmVar 2))))
                        (__wh_encode (__sym4_nth (TmVar 0) (TmSnd (TmFst (TmVar 2)))))))
      (TmIter (FList TyCon2_4) TyTwo (TmVar 3)
        (TmCase (TmVar 0) TmTT
          (__band
            (__band (__wh4_eq (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmFst (TmVar 0)))))
                              (__wh_encode (__sym4_nth (tm_shift (tm_shift (TmVar 0))) (TmFst (TmFst (TmFst (TmVar 0)))))))
                    (__wh4_eq (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmFst (TmVar 0)))))
                              (__wh_encode (__sym4_nth (tm_shift (tm_shift (TmVar 0))) (TmSnd (TmFst (TmFst (TmVar 0))))))))
            (TmSnd (TmVar 0)))) TmTT))
    by (unfold K; simp_sub; reflexivity).
  rewrite Heq_rhs in Hcand.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hcand) as [_ [_ Hwcand]].
  destruct (wf_eq_inv Hwcand) as [Hcand_ty _].
  eapply ipv_eq_trans; [| exact Hcand].
  eapply ND_ImpE; [| apply norm_Two_le_TT_nd; [constructor | exact Hcand_ty]].
  apply ND_Ax; [constructor |].
  apply (Ax_I1 Intuitionistic G (FList TyCon2_4) TyTwo TyTwo
           (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair (TmVar 2) (TmVar 3))) _ TmTT
           eq_refl eq_refl (T_Inr G TyOne (TyProd TyCon2_4 TyCSP2_4) _ eq_refl (T_Pair _ _ _ _ _ ltac:(solve_ht) ltac:(solve_ht)))
           ltac:(change (ty_subst0 TyTwo (FList TyCon2_4)) with (TySum TyOne (TyProd TyCon2_4 TyTwo)); solve_ht)
           ltac:(solve_ht)).
Qed.

Local Opaque wh_consistent.

(* --- Shared 1-bit-per-constraint CSP iterator unfolding (eval_2csp4_at & eval_2csp4_dec_at) --- *)

Local Lemma csp_map1_nil_nd : forall G Delta cap bit_body,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 ->
  has_type (TyCon2_4 :: TyW2 :: G) bit_body TyTwo ->
  let cons_body := tm_subst (scons (TmFst (TmVar 0)) (scons (TmSnd (TmVar 0)) (fun i => TmVar (S (S i)))))
                     (TmCons TyTwo bit_body (TmVar 1)) in
  muIPV_nd G Delta
    (FmEq TyW2
      (TmIter (FList TyCon2_4) TyW2 (TmNil TyCon2_4) (TmCase (TmVar 0) (TmNil TyTwo) cons_body) cap)
      (TmNil TyTwo)).
Proof.
  intros G Delta cap bit_body HDel Hcap Hbit cons_body.
  pose proof (has_type_wf_ctx _ _ _ Hcap) as Hctx.
  assert (Hcons : has_type (TyProd TyCon2_4 TyW2 :: TySum TyOne (TyProd TyCon2_4 TyW2) :: G) cons_body TyW2).
  { unfold cons_body; apply (has_type_subst (TyCon2_4 :: TyW2 :: G) _ _ (TmCons TyTwo bit_body (TmVar 1)) TyW2);
      [apply has_type_Cons; [exact Hbit | solve_ht] | solve_ctx |].
    intros [|[|i]] a Hnth; simpl in *;
      [inversion Hnth; subst; solve_ht | inversion Hnth; subst; solve_ht | apply T_Var; [solve_ctx | exact Hnth]]. }
  pose proof (elt_iter_cand_nil_nd G Delta TyCon2_4 TyW2 TyN1 (TmNil TyTwo) cons_body cap
                eq_refl eq_refl HDel ltac:(solve_ht) Hcons Hcap (fun _ _ => eq_refl)) as Hcand.
  assert (Hle : muIPV_nd G Delta
                  (FmSub TyN1 TyN1
                    (TmNorm (iter_step_cand (FList TyCon2_4) TyW2 (TmInl TyOne (TyProd TyCon2_4 TyCSP2_4) TmUnit)
                      (TmCase (TmVar 0) (TmNil TyTwo) cons_body) cap))
                    (TmNorm cap))).
  { eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hcand |].
    apply norm_Nil_le_norm_N1_nd; [reflexivity | exact HDel | exact Hcap]. }
  eapply ipv_eq_trans; [| exact Hcand].
  eapply ND_ImpE; [| exact Hle].
  apply ND_Ax; [exact HDel |].
  apply (Ax_I1 Intuitionistic G (FList TyCon2_4) TyW2 TyN1
           (TmInl TyOne (TyProd TyCon2_4 TyCSP2_4) TmUnit) (TmCase (TmVar 0) (TmNil TyTwo) cons_body) cap
           eq_refl eq_refl (T_Inl G TyOne (TyProd TyCon2_4 TyCSP2_4) TmUnit eq_refl (T_Unit G Hctx))
           ltac:(change (ty_subst0 TyW2 (FList TyCon2_4)) with (TySum TyOne (TyProd TyCon2_4 TyW2)); solve_ht)
           Hcap).
Qed.

Local Lemma csp_map1_cons_nd : forall G Delta cap bit_body c rest,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 ->
  has_type (TyCon2_4 :: TyW2 :: G) bit_body TyTwo ->
  has_type G c TyCon2_4 ->
  has_type G rest TyCSP2_4 ->
  let K := TmCons TyTwo bit_body (TmVar 1) in
  let cons_body := tm_subst (scons (TmFst (TmVar 0)) (scons (TmSnd (TmVar 0)) (fun i => TmVar (S (S i))))) K in
  let step := TmCase (TmVar 0) (TmNil TyTwo) cons_body in
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 c rest)) cap) ->
  muIPV_nd G Delta
    (FmEq TyW2
      (TmIter (FList TyCon2_4) TyW2 (TmCons TyCon2_4 c rest) step cap)
      (tm_subst (scons c (scons (TmIter (FList TyCon2_4) TyW2 rest step cap) TmVar)) K)).
Proof.
  intros G Delta cap bit_body c rest HDel Hcap Hbit Hc Hrest K cons_body step Hle_cap.
  pose proof (has_type_wf_ctx _ _ _ Hcap) as Hctx.
  assert (HK : has_type (TyCon2_4 :: TyW2 :: G) K TyW2) by (unfold K; solve_ht).
  assert (Hcons : has_type (TyProd TyCon2_4 TyW2 :: TySum TyOne (TyProd TyCon2_4 TyW2) :: G) cons_body TyW2).
  { unfold cons_body; apply (has_type_subst (TyCon2_4 :: TyW2 :: G) _ _ K TyW2 HK); [solve_ctx |].
    intros [|[|i]] a Hnth; simpl in *;
      [inversion Hnth; subst; solve_ht | inversion Hnth; subst; solve_ht | apply T_Var; [solve_ctx | exact Hnth]]. }
  assert (Hstep : has_type (ty_subst0 TyW2 (FList TyCon2_4) :: G) step TyW2)
    by (change (ty_subst0 TyW2 (FList TyCon2_4)) with (TySum TyOne (TyProd TyCon2_4 TyW2)); unfold step; solve_ht).
  (* First prove |iter w| <= |w| for all w with |w| <= cap by list induction *)
  set (step1 := tm_ren (up_ren S) step).
  assert (Hstep1 : has_type (ty_subst0 TyW2 (FList TyCon2_4) :: TyCSP2_4 :: G) step1 TyW2).
  { unfold step1; apply (has_type_ren _ _ (up_ren S) step TyW2 Hstep);
      [change (ty_subst0 TyW2 (FList TyCon2_4)) with (TySum TyOne (TyProd TyCon2_4 TyW2)); solve_ctx | intros [|k] a Hk; exact Hk]. }
  set (phi := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift cap))
                    (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyCon2_4) TyW2 (TmVar 0) step1 (tm_shift cap)))
                                     (TmNorm (TmVar 0)))).
  assert (Hwphi : wf_fm (TyCSP2_4 :: G) phi).
  { unfold phi; apply WF_Imp; [solve_wf |].
    apply WF_Sub; [eapply T_Norm; eapply T_Iter; [reflexivity | solve_ht | exact Hstep1 | solve_ht] | solve_ht]. }
  assert (Hnorm_rest : muIPV_nd G Delta
                         (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyCon2_4) TyW2 rest step cap)) (TmNorm rest))).
  { pose proof (list_ind_on_nd G Delta TyCon2_4 rest phi eq_refl HDel Hrest Hwphi ltac:(unfold phi; solve_d0)) as Hind_ap.
    assert (Hbase : muIPV_nd G Delta (fm_subst0 (TmNil TyCon2_4) phi)).
    { unfold phi, fm_subst0, step1; cbn [fm_subst tm_subst]; rewrite tm_subst0_up_ren_S, tm_subst_scons_shift.
      apply ND_ImpI; [solve_wf |].
      pose proof (csp_map1_nil_nd G (FmSub TyN1 TyN1 (TmNorm (TmNil TyCon2_4)) cap :: Delta) cap bit_body
                    ltac:(solve_del) Hcap Hbit) as Hn0.
      fold K in Hn0; fold cons_body in Hn0; fold step in Hn0.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hn0 |].
      eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_Nil_eq_3_nd; [reflexivity | exact Hctx | solve_del] |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym, norm_Nil_eq_3_nd; [reflexivity | exact Hctx | solve_del] |].
      apply sub_refl_nd; [reflexivity | solve_del | solve_ht]. }
    assert (Hstep_ind : muIPV_nd (TyCSP2_4 :: TyCon2_4 :: G)
                          (fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta))
                          (fm_subst (scons (TmCons TyCon2_4 (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi)).
    { set (G2 := TyCSP2_4 :: TyCon2_4 :: G); assert (Hctx2 : wf_ctx G2 = true) by solve_ctx.
      set (cap2 := tm_shift (tm_shift cap)); assert (Hcap2 : has_type G2 cap2 TyN1) by (unfold cap2; solve_ht).
      set (bit2 := tm_ren (up_ren (up_ren (fun i => S (S i)))) bit_body).
      assert (Hbit2 : has_type (TyCon2_4 :: TyW2 :: G2) bit2 TyTwo).
      { unfold bit2; apply (has_type_ren (TyCon2_4 :: TyW2 :: G) (TyCon2_4 :: TyW2 :: G2) _ bit_body TyTwo Hbit);
          [solve_ctx | intros [|[|k]] a Hk; exact Hk]. }
      set (K2 := TmCons TyTwo bit2 (TmVar 1)).
      set (cb2 := tm_subst (scons (TmFst (TmVar 0)) (scons (TmSnd (TmVar 0)) (fun i => TmVar (S (S i))))) K2).
      set (st2 := TmCase (TmVar 0) (TmNil TyTwo) cb2).
      assert (Hren_phi :
        fm_ren (up_ren S) phi =
        FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) cap2)
              (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyCon2_4) TyW2 (TmVar 0) st2 cap2)) (TmNorm (TmVar 0)))).
      { assert (Hcap_ren : tm_ren (up_ren S) (tm_shift cap) = cap2)
          by (unfold cap2, tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro; reflexivity).
        assert (Hst_ren : tm_ren (up_ren (up_ren S)) step1 = st2).
        { unfold step1, step, cons_body, K, st2, cb2, K2, bit2; cbn [tm_ren tm_subst].
          repeat match goal with
          | |- TmCase _ _ _ = TmCase _ _ _ => f_equal
          | |- TmIn _ _ = TmIn _ _ => f_equal
          | |- TmInr _ _ _ = TmInr _ _ _ => f_equal
          | |- TmPair _ _ = TmPair _ _ => f_equal
          end; try reflexivity.
          rewrite ?tm_ren_comp, ?tm_ren_subst, ?tm_subst_ren.
          apply tm_subst_ext; intros [|[|k]]; reflexivity. }
        unfold phi; cbn [fm_ren tm_ren]; rewrite Hcap_ren, Hst_ren; reflexivity. }
      assert (Hsub_phi :
        fm_subst (scons (TmCons TyCon2_4 (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
        FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) cap2)
              (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyCon2_4) TyW2 (TmCons TyCon2_4 (TmVar 1) (TmVar 0)) st2 cap2))
                               (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))))).
      { assert (Hcap_sub : tm_subst (scons (TmCons TyCon2_4 (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift cap) = cap2)
          by (unfold cap2, tm_shift; rewrite tm_ren_comp, tm_subst_ren, tm_ren_as_subst; apply tm_subst_ext; intro; reflexivity).
        assert (Hst_sub : tm_subst (up_tm (scons (TmCons TyCon2_4 (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i))))) step1 = st2).
        { unfold step1, step, cons_body, K, st2, cb2, K2, bit2; cbn [tm_subst tm_ren].
          repeat match goal with
          | |- TmCase _ _ _ = TmCase _ _ _ => f_equal
          | |- TmIn _ _ = TmIn _ _ => f_equal
          | |- TmInr _ _ _ = TmInr _ _ _ => f_equal
          | |- TmPair _ _ = TmPair _ _ => f_equal
          end; try reflexivity.
          rewrite ?tm_subst_ren, ?tm_ren_subst, ?tm_subst_comp, ?tm_subst_ren.
          apply tm_subst_ext; intros [|[|k]]; reflexivity. }
        unfold phi; cbn [fm_subst]; rewrite ?tm_subst_Cons; cbn [tm_subst scons]; rewrite Hcap_sub, Hst_sub; reflexivity. }
      rewrite Hren_phi, Hsub_phi.
      assert (Hst2 : has_type (ty_subst0 TyW2 (FList TyCon2_4) :: G2) st2 TyW2).
      { change (ty_subst0 TyW2 (FList TyCon2_4)) with (TySum TyOne (TyProd TyCon2_4 TyW2)).
        unfold st2; eapply T_Case; [solve_ht | solve_ht |].
        unfold cb2; apply (has_type_subst (TyCon2_4 :: TyW2 :: G2) _ _ K2 TyW2 (ltac:(unfold K2; solve_ht))); [solve_ctx |].
        intros [|[|i]] a Hnth; simpl in *;
          [inversion Hnth; subst; solve_ht | inversion Hnth; subst; solve_ht | apply T_Var; [solve_ctx | exact Hnth]]. }
      assert (HwIH2 : wf_fm G2 (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) cap2)
                                      (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyCon2_4) TyW2 (TmVar 0) st2 cap2)) (TmNorm (TmVar 0))))).
      { apply WF_Imp; [unfold cap2; solve_wf | apply WF_Sub; [eapply T_Norm; eapply T_Iter; [reflexivity | solve_ht | exact Hst2 | exact Hcap2] | solve_ht]]. }
      apply ND_ImpI; [unfold cap2; solve_wf |].
      set (D2 := FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) cap2
                 :: FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) cap2)
                          (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyCon2_4) TyW2 (TmVar 0) st2 cap2)) (TmNorm (TmVar 0)))
                 :: map fm_shift (map fm_shift Delta)).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (unfold D2; constructor; [unfold cap2; solve_wf | constructor; [exact HwIH2 | solve_del]]).
      assert (Hc_cap : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) cap2))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      assert (Hr_cap : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) cap2))
        by (eapply ipv_sub_trans; [apply norm_rest_le_Cons_CSP_nd; [exact HD2 | solve_ht | solve_ht] | exact Hc_cap]).
      assert (HIH_r : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmIter (FList TyCon2_4) TyW2 (TmVar 0) st2 cap2)) (TmNorm (TmVar 0))))
        by (eapply ND_ImpE; [apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity] | exact Hr_cap]).
      pose proof (elt_iter_cand_cons_nd G2 D2 TyCon2_4 TyW2 TyN1 (TmNil TyTwo) K2 (TmVar 1) (TmVar 0) cap2
                    eq_refl eq_refl
                    (fun alpha beta br0 Halp Hbet Hbr0 => map_TyCon2_4_id_nd G2 D2 alpha beta br0 (TmVar 1) Halp Hbet HD2 Hbr0 ltac:(solve_ht))
                    HD2 ltac:(solve_ht) ltac:(unfold K2; solve_ht) ltac:(solve_ht) ltac:(solve_ht) Hcap2) as Hcand2.
      fold cb2 in Hcand2; fold st2 in Hcand2.
      set (rec2 := TmIter (FList TyCon2_4) TyW2 (TmVar 0) st2 cap2).
      assert (Hrec2 : has_type G2 rec2 TyW2)
        by (unfold rec2; eapply T_Iter; [reflexivity | solve_ht | exact Hst2 | exact Hcap2]).
      set (bval2 := tm_subst (scons (TmVar 1) (scons rec2 TmVar)) bit2).
      assert (Hbval2 : has_type G2 bval2 TyTwo).
      { unfold bval2; apply (has_type_subst (TyCon2_4 :: TyW2 :: G2) G2 _ bit2 TyTwo Hbit2 Hctx2).
        intros [|[|i]] a Hnth; simpl in *;
          [inversion Hnth; subst; solve_ht | inversion Hnth; subst; exact Hrec2 | apply T_Var; [exact Hctx2 | exact Hnth]]. }
      change (tm_subst (scons (TmVar 1) (scons rec2 TmVar)) K2) with (TmCons TyTwo bval2 rec2) in Hcand2.
      assert (Hcand_le_cons : muIPV_nd G2 D2
                (FmSub TyN1 TyN1
                  (TmNorm (iter_step_cand (FList TyCon2_4) TyW2 (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair (TmVar 1) (TmVar 0))) st2 cap2))
                  (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))))).
      { eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [eapply ipv_norm_cong; exact Hcand2 | apply norm_Cons_W2_eq_nd; [exact HD2 | exact Hbval2 | exact Hrec2]] |].
        eapply ipv_sub_trans; [apply (iter_succ_le_mono_nd 5 16); [lia | exact HIH_r] |].
        apply norm_Cons_CSP_ge_16_nd; [exact HD2 | solve_ht | solve_ht]. }
      assert (Hcand_le_ncap : muIPV_nd G2 D2
                (FmSub TyN1 TyN1
                  (TmNorm (iter_step_cand (FList TyCon2_4) TyW2 (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair (TmVar 1) (TmVar 0))) st2 cap2))
                  (TmNorm cap2))).
      { eapply ipv_sub_trans; [exact Hcand_le_cons |].
        eapply ipv_sub_trans; [exact Hc_cap | apply n_le_norm_n_nd; [exact HD2 | exact Hcap2]]. }
      assert (HI1 : muIPV_nd G2 D2
                      (FmEq TyW2 (TmIter (FList TyCon2_4) TyW2 (TmCons TyCon2_4 (TmVar 1) (TmVar 0)) st2 cap2)
                        (iter_step_cand (FList TyCon2_4) TyW2 (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair (TmVar 1) (TmVar 0))) st2 cap2))).
      { eapply ND_ImpE; [| exact Hcand_le_ncap].
        apply ND_Ax; [exact HD2 |].
        apply (Ax_I1 Intuitionistic G2 (FList TyCon2_4) TyW2 TyN1
                 (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair (TmVar 1) (TmVar 0))) st2 cap2
                 eq_refl eq_refl (T_Inr G2 TyOne (TyProd TyCon2_4 TyCSP2_4) _ eq_refl (T_Pair _ _ _ _ _ ltac:(solve_ht) ltac:(solve_ht)))
                 Hst2 Hcap2). }
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact HI1 | exact Hcand_le_cons]. }
    pose proof (Hind_ap Hbase Hstep_ind) as Hinst.
    unfold phi, fm_subst0, step1 in Hinst; cbn [fm_subst tm_subst] in Hinst;
      rewrite tm_subst0_up_ren_S, tm_subst_scons_shift in Hinst.
    eapply ND_ImpE; [exact Hinst |].
    eapply ipv_sub_trans; [apply norm_rest_le_Cons_CSP_nd; [exact HDel | exact Hc | exact Hrest] | exact Hle_cap]. }
  (* Now unfold at cons c rest *)
  pose proof (elt_iter_cand_cons_nd G Delta TyCon2_4 TyW2 TyN1 (TmNil TyTwo) K c rest cap
                eq_refl eq_refl
                (fun alpha beta br0 Halp Hbet Hbr0 => map_TyCon2_4_id_nd G Delta alpha beta br0 c Halp Hbet HDel Hbr0 Hc)
                HDel ltac:(solve_ht) HK Hc Hrest Hcap) as Hcand.
  fold cons_body in Hcand; fold step in Hcand.
  set (rec_r := TmIter (FList TyCon2_4) TyW2 rest step cap).
  assert (Hrec_r : has_type G rec_r TyW2)
    by (unfold rec_r; eapply T_Iter; [reflexivity | exact Hrest | exact Hstep | exact Hcap]).
  set (bval := tm_subst (scons c (scons rec_r TmVar)) bit_body).
  assert (Hbval : has_type G bval TyTwo).
  { unfold bval; apply (has_type_subst (TyCon2_4 :: TyW2 :: G) G _ bit_body TyTwo Hbit Hctx).
    intros [|[|i]] a Hnth; simpl in *;
      [inversion Hnth; subst; exact Hc | inversion Hnth; subst; exact Hrec_r | apply T_Var; [exact Hctx | exact Hnth]]. }
  assert (Hcand_le_ncap : muIPV_nd G Delta
            (FmSub TyN1 TyN1
              (TmNorm (iter_step_cand (FList TyCon2_4) TyW2 (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair c rest)) step cap))
              (TmNorm cap))).
  { eapply ipv_sub_trans; [| eapply ipv_sub_trans; [exact Hle_cap | apply n_le_norm_n_nd; [exact HDel | exact Hcap]]].
    eapply ipv_sub_eq_l;
      [ apply ipv_eq_sym; eapply ipv_eq_trans;
          [ eapply ipv_norm_cong; exact Hcand
          | change (tm_subst (scons c (scons rec_r TmVar)) K) with (TmCons TyTwo bval rec_r);
            apply norm_Cons_W2_eq_nd; [exact HDel | exact Hbval | exact Hrec_r] ]
      | eapply ipv_sub_trans;
          [ apply (iter_succ_le_mono_nd 5 16); [lia | exact Hnorm_rest]
          | apply norm_Cons_CSP_ge_16_nd; [exact HDel | exact Hc | exact Hrest] ] ]. }
  eapply ipv_eq_trans; [| exact Hcand].
  eapply ND_ImpE; [| exact Hcand_le_ncap].
  apply ND_Ax; [exact HDel |].
  apply (Ax_I1 Intuitionistic G (FList TyCon2_4) TyW2 TyN1
           (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair c rest)) step cap
           eq_refl eq_refl (T_Inr G TyOne (TyProd TyCon2_4 TyCSP2_4) _ eq_refl (T_Pair _ _ _ _ _ Hc Hrest))
           Hstep Hcap).
Qed.

Local Transparent eval_2csp4_at eval_2csp4_dec_at.

Theorem eval_2csp4_at_nil :
  fp_prv __fp_ipv [TyN1; TyAssign4]
    (FmEq TyW2
      (eval_2csp4_at (TmVar 0) (TmVar 1) (TmNil TyCon2_4))
      (TmNil TyTwo)).
Proof.
  apply ipv_to_prv; unfold eval_2csp4_at.
  set (G := [TyN1; TyAssign4]).
  set (bit_b := __eval_con2_4_vals
                  (__sym4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmVar 0))))
                  (__sym4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmVar 0))))
                  (TmSnd (TmVar 0))).
  pose proof (csp_map1_nil_nd G [] (TmVar 0) bit_b (Forall_nil _) ltac:(solve_ht) ltac:(unfold bit_b; solve_ht)) as Hn.
  assert (Heq :
    tm_subst (scons (TmFst (TmVar 0)) (scons (TmSnd (TmVar 0)) (fun i => TmVar (S (S i))))) (TmCons TyTwo bit_b (TmVar 1)) =
    TmCons TyTwo
      (__eval_con2_4_vals (__sym4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmFst (TmVar 0)))))
                          (__sym4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmFst (TmVar 0)))))
                          (TmSnd (TmFst (TmVar 0))))
      (TmSnd (TmVar 0)))
    by (unfold bit_b; simp_sub; reflexivity).
  rewrite Heq in Hn; exact Hn.
Qed.

Theorem eval_2csp4_at_cons :
  fp_prv __fp_ipv [TyN1; TyAssign4; TyCon2_4; TyCSP2_4]
    (FmImp
      (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 2) (TmVar 3))) (TmVar 0))
      (FmEq TyW2
        (eval_2csp4_at (TmVar 0) (TmVar 1) (TmCons TyCon2_4 (TmVar 2) (TmVar 3)))
        (TmCons TyTwo
          (__eval_con2_4_vals (__sym4_nth (TmVar 1) (TmFst (TmFst (TmVar 2))))
                              (__sym4_nth (TmVar 1) (TmSnd (TmFst (TmVar 2))))
                              (TmSnd (TmVar 2)))
          (eval_2csp4_at (TmVar 0) (TmVar 1) (TmVar 3))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyAssign4; TyCon2_4; TyCSP2_4]).
  apply ND_ImpI; [solve_wf |].
  unfold eval_2csp4_at.
  set (bit_b := __eval_con2_4_vals
                  (__sym4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmVar 0))))
                  (__sym4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmVar 0))))
                  (TmSnd (TmVar 0))).
  pose proof (csp_map1_cons_nd G [FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 2) (TmVar 3))) (TmVar 0)]
                (TmVar 0) bit_b (TmVar 2) (TmVar 3) ltac:(solve_del) ltac:(solve_ht) ltac:(unfold bit_b; solve_ht)
                ltac:(solve_ht) ltac:(solve_ht) (ND_Hyp _ _ _ _ _ eq_refl ltac:(solve_del) (or_introl eq_refl))) as Hc.
  assert (Heq1 :
    tm_subst (scons (TmFst (TmVar 0)) (scons (TmSnd (TmVar 0)) (fun i => TmVar (S (S i))))) (TmCons TyTwo bit_b (TmVar 1)) =
    TmCons TyTwo
      (__eval_con2_4_vals (__sym4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmFst (TmVar 0)))))
                          (__sym4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmFst (TmVar 0)))))
                          (TmSnd (TmFst (TmVar 0))))
      (TmSnd (TmVar 0)))
    by (unfold bit_b; simp_sub; reflexivity).
  rewrite Heq1 in Hc.
  match type of Hc with
  | muIPV_nd _ _ (FmEq _ _ ?rhs) =>
      replace rhs with
        (TmCons TyTwo
          (__eval_con2_4_vals (__sym4_nth (TmVar 1) (TmFst (TmFst (TmVar 2))))
                              (__sym4_nth (TmVar 1) (TmSnd (TmFst (TmVar 2))))
                              (TmSnd (TmVar 2)))
          (TmIter (FList TyCon2_4) TyW2 (TmVar 3)
            (TmCase (TmVar 0) (TmNil TyTwo)
              (TmCons TyTwo
                (__eval_con2_4_vals (__sym4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmFst (TmVar 0)))))
                                    (__sym4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmFst (TmVar 0)))))
                                    (TmSnd (TmFst (TmVar 0))))
                (TmSnd (TmVar 0))))
            (TmVar 0))) in Hc by (unfold bit_b; simp_sub; reflexivity)
  end.
  exact Hc.
Qed.

Theorem eval_2csp4_dec_at_nil :
  fp_prv __fp_ipv [TyN1; TyProofWH]
    (FmEq TyW2
      (eval_2csp4_dec_at (TmVar 0) (TmVar 1) (TmNil TyCon2_4))
      (TmNil TyTwo)).
Proof.
  apply ipv_to_prv; unfold eval_2csp4_dec_at.
  set (G := [TyN1; TyProofWH]).
  set (bit_b := __eval_con2_4_vals
                  (__wh_decode (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmVar 0)))))
                  (__wh_decode (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmVar 0)))))
                  (TmSnd (TmVar 0))).
  pose proof (csp_map1_nil_nd G [] (TmVar 0) bit_b (Forall_nil _) ltac:(solve_ht) ltac:(unfold bit_b; solve_ht)) as Hn.
  assert (Heq :
    tm_subst (scons (TmFst (TmVar 0)) (scons (TmSnd (TmVar 0)) (fun i => TmVar (S (S i))))) (TmCons TyTwo bit_b (TmVar 1)) =
    TmCons TyTwo
      (__eval_con2_4_vals (__wh_decode (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmFst (TmVar 0))))))
                          (__wh_decode (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmFst (TmVar 0))))))
                          (TmSnd (TmFst (TmVar 0))))
      (TmSnd (TmVar 0)))
    by (unfold bit_b; simp_sub; reflexivity).
  rewrite Heq in Hn; exact Hn.
Qed.

Theorem eval_2csp4_dec_at_cons :
  fp_prv __fp_ipv [TyN1; TyProofWH; TyCon2_4; TyCSP2_4]
    (FmImp
      (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 2) (TmVar 3))) (TmVar 0))
      (FmEq TyW2
        (eval_2csp4_dec_at (TmVar 0) (TmVar 1) (TmCons TyCon2_4 (TmVar 2) (TmVar 3)))
        (TmCons TyTwo
          (__eval_con2_4_vals (__wh_decode (__wh4_nth (TmVar 1) (TmFst (TmFst (TmVar 2)))))
                              (__wh_decode (__wh4_nth (TmVar 1) (TmSnd (TmFst (TmVar 2)))))
                              (TmSnd (TmVar 2)))
          (eval_2csp4_dec_at (TmVar 0) (TmVar 1) (TmVar 3))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyProofWH; TyCon2_4; TyCSP2_4]).
  apply ND_ImpI; [solve_wf |].
  unfold eval_2csp4_dec_at.
  set (bit_b := __eval_con2_4_vals
                  (__wh_decode (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmVar 0)))))
                  (__wh_decode (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmVar 0)))))
                  (TmSnd (TmVar 0))).
  pose proof (csp_map1_cons_nd G [FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 2) (TmVar 3))) (TmVar 0)]
                (TmVar 0) bit_b (TmVar 2) (TmVar 3) ltac:(solve_del) ltac:(solve_ht) ltac:(unfold bit_b; solve_ht)
                ltac:(solve_ht) ltac:(solve_ht) (ND_Hyp _ _ _ _ _ eq_refl ltac:(solve_del) (or_introl eq_refl))) as Hc.
  assert (Heq1 :
    tm_subst (scons (TmFst (TmVar 0)) (scons (TmSnd (TmVar 0)) (fun i => TmVar (S (S i))))) (TmCons TyTwo bit_b (TmVar 1)) =
    TmCons TyTwo
      (__eval_con2_4_vals (__wh_decode (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmFst (TmVar 0))))))
                          (__wh_decode (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmFst (TmVar 0))))))
                          (TmSnd (TmFst (TmVar 0))))
      (TmSnd (TmVar 0)))
    by (unfold bit_b; simp_sub; reflexivity).
  rewrite Heq1 in Hc.
  match type of Hc with
  | muIPV_nd _ _ (FmEq _ _ ?rhs) =>
      replace rhs with
        (TmCons TyTwo
          (__eval_con2_4_vals (__wh_decode (__wh4_nth (TmVar 1) (TmFst (TmFst (TmVar 2)))))
                              (__wh_decode (__wh4_nth (TmVar 1) (TmSnd (TmFst (TmVar 2)))))
                              (TmSnd (TmVar 2)))
          (TmIter (FList TyCon2_4) TyW2 (TmVar 3)
            (TmCase (TmVar 0) (TmNil TyTwo)
              (TmCons TyTwo
                (__eval_con2_4_vals (__wh_decode (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmFst (TmVar 0))))))
                                    (__wh_decode (__wh4_nth (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmFst (TmVar 0))))))
                                    (TmSnd (TmFst (TmVar 0))))
                (TmSnd (TmVar 0))))
            (TmVar 0))) in Hc by (unfold bit_b; simp_sub; reflexivity)
  end.
  exact Hc.
Qed.

Local Opaque eval_2csp4_at eval_2csp4_dec_at.

(* --- alpha_red_at_nil and alpha_red_at_cons --- *)

Local Lemma norm_Cons6_W2_eq_nd : forall G Delta b1 b2 b3 b4 b5 b6 w,
  Forall (wf_fm G) Delta ->
  has_type G b1 TyTwo -> has_type G b2 TyTwo -> has_type G b3 TyTwo ->
  has_type G b4 TyTwo -> has_type G b5 TyTwo -> has_type G b6 TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyN1
      (TmNorm (TmCons TyTwo b1 (TmCons TyTwo b2 (TmCons TyTwo b3 (TmCons TyTwo b4 (TmCons TyTwo b5 (TmCons TyTwo b6 w)))))))
      (__iter_succ 30 (TmNorm w))).
Proof.
  intros G Delta b1 b2 b3 b4 b5 b6 w HDel H1 H2 H3 H4 H5 H6 Hw.
  eapply ipv_eq_trans; [apply norm_Cons_W2_eq_nd; [exact HDel | exact H1 | solve_ht] |].
  change (__iter_succ 30 (TmNorm w)) with (__iter_succ 5 (__iter_succ 25 (TmNorm w))).
  apply ipv_iter_succ_cong.
  eapply ipv_eq_trans; [apply norm_Cons_W2_eq_nd; [exact HDel | exact H2 | solve_ht] |].
  change (__iter_succ 25 (TmNorm w)) with (__iter_succ 5 (__iter_succ 20 (TmNorm w))).
  apply ipv_iter_succ_cong.
  eapply ipv_eq_trans; [apply norm_Cons_W2_eq_nd; [exact HDel | exact H3 | solve_ht] |].
  change (__iter_succ 20 (TmNorm w)) with (__iter_succ 5 (__iter_succ 15 (TmNorm w))).
  apply ipv_iter_succ_cong.
  eapply ipv_eq_trans; [apply norm_Cons_W2_eq_nd; [exact HDel | exact H4 | solve_ht] |].
  change (__iter_succ 15 (TmNorm w)) with (__iter_succ 5 (__iter_succ 10 (TmNorm w))).
  apply ipv_iter_succ_cong.
  eapply ipv_eq_trans; [apply norm_Cons_W2_eq_nd; [exact HDel | exact H5 | solve_ht] |].
  change (__iter_succ 10 (TmNorm w)) with (__iter_succ 5 (__iter_succ 5 (TmNorm w))).
  apply ipv_iter_succ_cong.
  apply norm_Cons_W2_eq_nd; [exact HDel | exact H6 | exact Hw].
Qed.

Local Transparent alpha_red_at.

Local Lemma alpha_red_at_nil_gen_nd : forall G Delta cap p,
  Forall (wf_fm G) Delta -> has_type G cap TyN1 -> has_type G p TyProofWH ->
  muIPV_nd G Delta (FmEq TyW2 (alpha_red_at cap p (TmNil TyCon2_4)) (TmNil TyTwo)).
Proof.
  intros G Delta cap p HDel Hcap Hp; pose proof (has_type_wf_ctx _ _ _ Hcap) as Hctx.
  unfold alpha_red_at.
  pose proof (elt_iter_cand_nil_nd G Delta TyCon2_4 TyW2 TyN1 (TmNil TyTwo)
    (TmCons TyTwo (__chk_blr0_i (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
      (TmCons TyTwo (__chk_blr1_i (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
        (TmCons TyTwo (__chk_blr0_j (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
          (TmCons TyTwo (__chk_blr1_j (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
            (TmCons TyTwo (__chk_xor_e1 (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
              (TmCons TyTwo (__chk_xor_e12 (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
                (TmSnd (TmVar 0))))))))
    cap eq_refl eq_refl HDel ltac:(solve_ht) ltac:(solve_ht) Hcap (fun _ _ => eq_refl)) as Hcand.
  assert (Hle : muIPV_nd G Delta
                  (FmSub TyN1 TyN1
                    (TmNorm (iter_step_cand (FList TyCon2_4) TyW2 (TmInl TyOne (TyProd TyCon2_4 TyCSP2_4) TmUnit) _ cap))
                    (TmNorm cap))).
  { eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hcand |].
    apply norm_Nil_le_norm_N1_nd; [reflexivity | exact HDel | exact Hcap]. }
  eapply ipv_eq_trans; [| exact Hcand].
  eapply ND_ImpE; [| exact Hle].
  apply ND_Ax; [exact HDel |].
  apply (Ax_I1 Intuitionistic G (FList TyCon2_4) TyW2 TyN1
           (TmInl TyOne (TyProd TyCon2_4 TyCSP2_4) TmUnit) _ cap
           eq_refl eq_refl (T_Inl G TyOne (TyProd TyCon2_4 TyCSP2_4) TmUnit eq_refl (T_Unit G Hctx))
           ltac:(change (ty_subst0 TyW2 (FList TyCon2_4)) with (TySum TyOne (TyProd TyCon2_4 TyW2)); solve_ht)
           Hcap).
Qed.

Theorem alpha_red_at_nil :
  fp_prv __fp_ipv [TyN1; TyProofWH]
    (FmEq TyW2
      (alpha_red_at (TmVar 0) (TmVar 1) (TmNil TyCon2_4))
      (TmNil TyTwo)).
Proof.
  apply ipv_to_prv, alpha_red_at_nil_gen_nd; [constructor | solve_ht | solve_ht].
Qed.

Local Lemma alpha_red_cand_cons_gen_nd : forall G Delta cap p c rest,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 -> has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G rest TyCSP2_4 ->
  let step :=
    TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo (__chk_blr0_i (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
        (TmCons TyTwo (__chk_blr1_i (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
          (TmCons TyTwo (__chk_blr0_j (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
            (TmCons TyTwo (__chk_blr1_j (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
              (TmCons TyTwo (__chk_xor_e1 (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
                (TmCons TyTwo (__chk_xor_e12 (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
                  (TmSnd (TmVar 0)))))))) in
  muIPV_nd G Delta
    (FmEq TyW2
      (iter_step_cand (FList TyCon2_4) TyW2 (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair c rest)) step cap)
      (TmCons TyTwo (__chk_blr0_i p c)
        (TmCons TyTwo (__chk_blr1_i p c)
          (TmCons TyTwo (__chk_blr0_j p c)
            (TmCons TyTwo (__chk_blr1_j p c)
              (TmCons TyTwo (__chk_xor_e1 p c)
                (TmCons TyTwo (__chk_xor_e12 p c)
                  (alpha_red_at cap p rest)))))))).
Proof.
  intros G Delta cap p c rest HDel Hcap Hp Hc Hrest step.
  set (K :=
    TmCons TyTwo (__chk_blr0_i (tm_shift (tm_shift p)) (TmVar 0))
      (TmCons TyTwo (__chk_blr1_i (tm_shift (tm_shift p)) (TmVar 0))
        (TmCons TyTwo (__chk_blr0_j (tm_shift (tm_shift p)) (TmVar 0))
          (TmCons TyTwo (__chk_blr1_j (tm_shift (tm_shift p)) (TmVar 0))
            (TmCons TyTwo (__chk_xor_e1 (tm_shift (tm_shift p)) (TmVar 0))
              (TmCons TyTwo (__chk_xor_e12 (tm_shift (tm_shift p)) (TmVar 0))
                (TmVar 1))))))).
  pose proof (elt_iter_cand_cons_nd G Delta TyCon2_4 TyW2 TyN1 (TmNil TyTwo) K c rest cap
                eq_refl eq_refl
                (fun alpha beta br0 Halp Hbet Hbr0 => map_TyCon2_4_id_nd G Delta alpha beta br0 c Halp Hbet HDel Hbr0 Hc)
                HDel ltac:(solve_ht) ltac:(unfold K; solve_ht) Hc Hrest Hcap) as Hcand.
  assert (Hcb :
    TmCase (TmVar 0) (TmNil TyTwo)
      (tm_subst (scons (TmFst (TmVar 0)) (scons (TmSnd (TmVar 0)) (fun i => TmVar (S (S i))))) K) = step)
    by (unfold K, step; simp_sub; reflexivity).
  rewrite Hcb in Hcand.
  change (TmIter (FList TyCon2_4) TyW2 rest step cap) with (alpha_red_at cap p rest) in Hcand.
  assert (Hrhs :
    tm_subst (scons c (scons (alpha_red_at cap p rest) TmVar)) K =
    TmCons TyTwo (__chk_blr0_i p c)
      (TmCons TyTwo (__chk_blr1_i p c)
        (TmCons TyTwo (__chk_blr0_j p c)
          (TmCons TyTwo (__chk_blr1_j p c)
            (TmCons TyTwo (__chk_xor_e1 p c)
              (TmCons TyTwo (__chk_xor_e12 p c)
                (alpha_red_at cap p rest)))))))
    by (unfold K; simp_sub; reflexivity).
  rewrite Hrhs in Hcand; exact Hcand.
Qed.

Local Lemma alpha_red_at_I1_cons_nd : forall G Delta cap p c rest,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 -> has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G rest TyCSP2_4 ->
  let step :=
    TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo (__chk_blr0_i (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
        (TmCons TyTwo (__chk_blr1_i (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
          (TmCons TyTwo (__chk_blr0_j (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
            (TmCons TyTwo (__chk_blr1_j (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
              (TmCons TyTwo (__chk_xor_e1 (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
                (TmCons TyTwo (__chk_xor_e12 (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
                  (TmSnd (TmVar 0)))))))) in
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (iter_step_cand (FList TyCon2_4) TyW2 (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair c rest)) step cap))
      (TmNorm cap)) ->
  muIPV_nd G Delta
    (FmEq TyW2
      (alpha_red_at cap p (TmCons TyCon2_4 c rest))
      (iter_step_cand (FList TyCon2_4) TyW2 (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair c rest)) step cap)).
Proof.
  intros G Delta cap p c rest HDel Hcap Hp Hc Hrest step Hle.
  unfold alpha_red_at; eapply ND_ImpE; [| exact Hle].
  apply ND_Ax; [exact HDel |].
  apply (Ax_I1 Intuitionistic G (FList TyCon2_4) TyW2 TyN1
           (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair c rest)) step cap
           eq_refl eq_refl (T_Inr G TyOne (TyProd TyCon2_4 TyCSP2_4) _ eq_refl (T_Pair _ _ _ _ _ Hc Hrest))
           ltac:(change (ty_subst0 TyW2 (FList TyCon2_4)) with (TySum TyOne (TyProd TyCon2_4 TyW2)); unfold step; solve_ht)
           Hcap).
Qed.

Local Opaque alpha_red_at.

Local Lemma alpha_red_step_norm_le_nd : forall G Delta cap p c rest,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 -> has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G rest TyCSP2_4 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (alpha_red_at cap p rest)) (TmAdd (TmNorm rest) (TmNorm rest))) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm
        (TmCons TyTwo (__chk_blr0_i p c)
          (TmCons TyTwo (__chk_blr1_i p c)
            (TmCons TyTwo (__chk_blr0_j p c)
              (TmCons TyTwo (__chk_blr1_j p c)
                (TmCons TyTwo (__chk_xor_e1 p c)
                  (TmCons TyTwo (__chk_xor_e12 p c)
                    (alpha_red_at cap p rest))))))))
      (TmAdd (TmNorm (TmCons TyCon2_4 c rest)) (TmNorm (TmCons TyCon2_4 c rest)))).
Proof.
  intros G Delta cap p c rest HDel Hcap Hp Hc Hrest HIH.
  eapply ipv_sub_eq_l;
    [ apply ipv_eq_sym, norm_Cons6_W2_eq_nd; [exact HDel | solve_ht | solve_ht | solve_ht | solve_ht | solve_ht | solve_ht | solve_ht] |].
  eapply ipv_sub_trans; [apply (iter_succ_le_mono_nd 30 32); [lia | exact HIH] |].
  eapply ipv_sub_eq_l;
    [ apply ipv_eq_sym, (add_iter_succ_both_nd 16 16 G Delta (TmNorm rest) (TmNorm rest) HDel ltac:(solve_ht) ltac:(solve_ht)) |].
  apply add_le_mono_nd; apply norm_Cons_CSP_ge_16_nd; assumption.
Qed.

Local Lemma alpha_red_at_norm_le_nd : forall G Delta cap p w,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 -> has_type G p TyProofWH -> has_type G w TyCSP2_4 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm w) (TmNorm w)) cap) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (alpha_red_at cap p w)) (TmAdd (TmNorm w) (TmNorm w))).
Proof.
  intros G Delta cap p w HDel Hcap Hp Hw Hle.
  pose proof (has_type_wf_ctx _ _ _ Hcap) as Hctx.
  set (phi := FmImp (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))) (tm_shift cap))
                    (FmSub TyN1 TyN1 (TmNorm (alpha_red_at (tm_shift cap) (tm_shift p) (TmVar 0)))
                                     (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))))).
  assert (Himp : muIPV_nd G Delta (fm_subst0 w phi)).
  { apply (list_ind_on_nd G Delta TyCon2_4 w phi eq_refl HDel Hw ltac:(unfold phi; solve_wf) ltac:(unfold phi; solve_d0)).
    - unfold phi; simp_sub.
      apply ND_ImpI; [solve_wf |].
      set (D0 := FmSub TyN1 TyN1 (TmAdd (TmNorm (TmNil TyCon2_4)) (TmNorm (TmNil TyCon2_4))) cap :: Delta).
      pose proof (alpha_red_at_nil_gen_nd G D0 cap p ltac:(solve_del) Hcap Hp) as Hn0.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hn0 |].
      eapply ipv_sub_eq_l; [apply ipv_eq_sym, norm_Nil_eq_3_nd; [reflexivity | exact Hctx | solve_del] |].
      eapply ipv_sub_trans;
        [ eapply ipv_sub_eq_l; [apply norm_Nil_eq_3_nd; [reflexivity | exact Hctx | solve_del] | apply sub_refl_nd; [reflexivity | solve_del | solve_ht]]
        | pose proof (ipv_inst2 G D0 TyN1 TyN1 (TmNorm (TmNil TyCon2_4)) (TmNorm (TmNil TyCon2_4)) _ ltac:(solve_del) ltac:(solve_ht) ltac:(solve_ht) le_add_r_prv) as Hla; simpl in Hla; exact Hla ].
    - unfold phi; simp_sub.
      set (G2 := TyCSP2_4 :: TyCon2_4 :: G); assert (Hctx2 : wf_ctx G2 = true) by solve_ctx.
      set (cap2 := tm_shift (tm_shift cap)); assert (Hcap2 : has_type G2 cap2 TyN1) by (unfold cap2; solve_ht).
      set (p2 := tm_shift (tm_shift p)); assert (Hp2 : has_type G2 p2 TyProofWH) by (unfold p2; solve_ht).
      apply ND_ImpI; [unfold cap2; solve_wf |].
      set (D2 := FmSub TyN1 TyN1 (TmAdd (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))) cap2
                 :: FmImp (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))) cap2)
                          (FmSub TyN1 TyN1 (TmNorm (alpha_red_at cap2 p2 (TmVar 0))) (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))))
                 :: map fm_shift (map fm_shift Delta)).
      assert (HD2 : Forall (wf_fm G2) D2) by (unfold D2, cap2, p2; solve_del).
      assert (Hc_cap : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))) cap2))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      assert (Hr_c : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))))
        by (apply norm_rest_le_Cons_CSP_nd; [exact HD2 | solve_ht | solve_ht]).
      assert (Hr_cap : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))) cap2))
        by (eapply ipv_sub_trans; [apply add_le_mono_nd; [exact Hr_c | exact Hr_c] | exact Hc_cap]).
      assert (HIH : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (alpha_red_at cap2 p2 (TmVar 0))) (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))
        by (eapply ND_ImpE; [apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity] | exact Hr_cap]).
      pose proof (alpha_red_cand_cons_gen_nd G2 D2 cap2 p2 (TmVar 1) (TmVar 0) HD2 Hcap2 Hp2 ltac:(solve_ht) ltac:(solve_ht)) as Hcand.
      pose proof (alpha_red_step_norm_le_nd G2 D2 cap2 p2 (TmVar 1) (TmVar 0) HD2 Hcap2 Hp2 ltac:(solve_ht) ltac:(solve_ht) HIH) as Hst_le.
      assert (Hcand_le_2c : muIPV_nd G2 D2
                (FmSub TyN1 TyN1
                  (TmNorm (iter_step_cand (FList TyCon2_4) TyW2 (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair (TmVar 1) (TmVar 0))) _ cap2))
                  (TmAdd (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))))))
        by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hcand | exact Hst_le]).
      assert (Hcand_le_ncap : muIPV_nd G2 D2
                (FmSub TyN1 TyN1
                  (TmNorm (iter_step_cand (FList TyCon2_4) TyW2 (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair (TmVar 1) (TmVar 0))) _ cap2))
                  (TmNorm cap2))).
      { eapply ipv_sub_trans; [exact Hcand_le_2c | eapply ipv_sub_trans; [exact Hc_cap | apply n_le_norm_n_nd; [exact HD2 | exact Hcap2]]]. }
      pose proof (alpha_red_at_I1_cons_nd G2 D2 cap2 p2 (TmVar 1) (TmVar 0) HD2 Hcap2 Hp2 ltac:(solve_ht) ltac:(solve_ht) Hcand_le_ncap) as HI1.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact HI1 | exact Hcand_le_2c]. }
  unfold phi in Himp; simp_sub_in Himp.
  eapply ND_ImpE; [exact Himp | exact Hle].
Qed.

Theorem alpha_red_at_cons :
  fp_prv __fp_ipv [TyN1; TyProofWH; TyCon2_4; TyCSP2_4]
    (FmImp
      (FmSub TyN1 TyN1
        (TmAdd (TmNorm (TmCons TyCon2_4 (TmVar 2) (TmVar 3)))
               (TmNorm (TmCons TyCon2_4 (TmVar 2) (TmVar 3))))
        (TmVar 0))
      (FmEq TyW2
        (alpha_red_at (TmVar 0) (TmVar 1) (TmCons TyCon2_4 (TmVar 2) (TmVar 3)))
        (TmCons TyTwo (__chk_blr0_i (TmVar 1) (TmVar 2))
          (TmCons TyTwo (__chk_blr1_i (TmVar 1) (TmVar 2))
            (TmCons TyTwo (__chk_blr0_j (TmVar 1) (TmVar 2))
              (TmCons TyTwo (__chk_blr1_j (TmVar 1) (TmVar 2))
                (TmCons TyTwo (__chk_xor_e1 (TmVar 1) (TmVar 2))
                  (TmCons TyTwo (__chk_xor_e12 (TmVar 1) (TmVar 2))
                    (alpha_red_at (TmVar 0) (TmVar 1) (TmVar 3)))))))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyProofWH; TyCon2_4; TyCSP2_4]).
  apply ND_ImpI; [solve_wf |].
  set (D := [FmSub TyN1 TyN1
               (TmAdd (TmNorm (TmCons TyCon2_4 (TmVar 2) (TmVar 3)))
                      (TmNorm (TmCons TyCon2_4 (TmVar 2) (TmVar 3))))
               (TmVar 0)]).
  assert (HD : Forall (wf_fm G) D) by solve_del.
  assert (Hc_cap : muIPV_nd G D (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmCons TyCon2_4 (TmVar 2) (TmVar 3))) (TmNorm (TmCons TyCon2_4 (TmVar 2) (TmVar 3)))) (TmVar 0)))
    by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
  assert (Hr_c : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 3)) (TmNorm (TmCons TyCon2_4 (TmVar 2) (TmVar 3)))))
    by (apply norm_rest_le_Cons_CSP_nd; [exact HD | solve_ht | solve_ht]).
  assert (Hr_cap : muIPV_nd G D (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 3)) (TmNorm (TmVar 3))) (TmVar 0)))
    by (eapply ipv_sub_trans; [apply add_le_mono_nd; [exact Hr_c | exact Hr_c] | exact Hc_cap]).
  pose proof (alpha_red_at_norm_le_nd G D (TmVar 0) (TmVar 1) (TmVar 3) HD ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) Hr_cap) as Hnorm_r.
  pose proof (alpha_red_cand_cons_gen_nd G D (TmVar 0) (TmVar 1) (TmVar 2) (TmVar 3) HD ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht)) as Hcand.
  pose proof (alpha_red_step_norm_le_nd G D (TmVar 0) (TmVar 1) (TmVar 2) (TmVar 3) HD ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) Hnorm_r) as Hst_le.
  assert (Hcand_le_ncap : muIPV_nd G D
            (FmSub TyN1 TyN1
              (TmNorm (iter_step_cand (FList TyCon2_4) TyW2 (TmInr TyOne (TyProd TyCon2_4 TyCSP2_4) (TmPair (TmVar 2) (TmVar 3))) _ (TmVar 0)))
              (TmNorm (TmVar 0)))).
  { eapply ipv_sub_trans; [| eapply ipv_sub_trans; [exact Hc_cap | apply n_le_norm_n_nd; [exact HD | solve_ht]]].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_norm_cong; exact Hcand | exact Hst_le]. }
  pose proof (alpha_red_at_I1_cons_nd G D (TmVar 0) (TmVar 1) (TmVar 2) (TmVar 3) HD ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) Hcand_le_ncap) as HI1.
  eapply ipv_eq_trans; [exact HI1 | exact Hcand].
Qed.

(* ========================================================================= *)
(* 8. Walsh-Hadamard BLR Characterization and Per-Constraint Gadget Lemmas   *)
(* ========================================================================= *)

Local Lemma wh4_eta_nd : forall G Delta t,
  Forall (wf_fm G) Delta -> has_type G t TyWH4 ->
  muIPV_nd G Delta
    (FmEq TyWH4 t
      (TmPair (TmPair (TmFst (TmFst t)) (TmSnd (TmFst t)))
              (TmPair (TmFst (TmSnd t)) (TmSnd (TmSnd t))))).
Proof.
  intros G Delta t HDel Ht.
  eapply ipv_eq_trans; [apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TySym4 TySym4 t Ht)] |].
  apply ipv_pair_cong;
    [ apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyTwo TyTwo (TmFst t) ltac:(solve_ht))]
    | apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyTwo TyTwo (TmSnd t) ltac:(solve_ht))] ].
Qed.

Local Transparent __wh_encode __wh_decode.

Local Lemma wh4_encode_decode_eq_nd : forall G Delta t,
  Forall (wf_fm G) Delta -> has_type G t TyWH4 ->
  muIPV_nd G Delta
    (FmEq TyWH4 (__wh_encode (__wh_decode t))
      (TmPair (TmPair TmFF (TmSnd (TmFst t)))
              (TmPair (TmFst (TmSnd t)) (__bxor (TmFst (TmSnd t)) (TmSnd (TmFst t)))))).
Proof.
  intros G Delta t HDel Ht; pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  unfold __wh_encode, __wh_decode.
  assert (Hf : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair (TmFst (TmSnd t)) (TmSnd (TmFst t)))) (TmFst (TmSnd t))))
    by (apply ND_Ax; [exact HDel | eapply Ax_D2_Fst; solve_ht]).
  assert (Hs : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmPair (TmFst (TmSnd t)) (TmSnd (TmFst t)))) (TmSnd (TmFst t))))
    by (apply ND_Ax; [exact HDel | eapply Ax_D2_Snd; solve_ht]).
  apply ipv_pair_cong; [apply ipv_pair_cong; [apply ND_EqI; [exact HDel | solve_ht] | exact Hs] |].
  apply ipv_pair_cong; [exact Hf | apply ipv_bxor_cong; [exact Hf | exact Hs]].
Qed.

Local Opaque __wh_encode __wh_decode.

Local Transparent __wh_is_linear.

Theorem wh_blr_iff_codeword :
  fp_prv __fp_ipv [TyWH4]
    (FmAnd
      (FmImp (FmEq TyTwo (__wh_is_linear (TmVar 0)) TmTT)
             (FmEq TyWH4 (TmVar 0) (__wh_encode (__wh_decode (TmVar 0)))))
      (FmImp (FmEq TyWH4 (TmVar 0) (__wh_encode (__wh_decode (TmVar 0))))
             (FmEq TyTwo (__wh_is_linear (TmVar 0)) TmTT))).
Proof.
  apply ipv_to_prv.
  set (G := [TyWH4]); set (t := TmVar 0).
  apply ND_AndI.
  - apply ND_ImpI; [solve_wf |].
    set (D1 := [FmEq TyTwo (__wh_is_linear t) TmTT]); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    assert (Hlin : muIPV_nd G D1 (FmEq TyTwo (__wh_is_linear t) TmTT))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    unfold __wh_is_linear in Hlin.
    pose proof (band_eq_tt_1_nd G D1 _ _ ltac:(solve_ht) ltac:(solve_ht) Hlin) as Hb1.
    pose proof (band_eq_tt_2_nd G D1 _ _ ltac:(solve_ht) ltac:(solve_ht) Hlin) as Hb2.
    pose proof (beq_eq_tt_nd G D1 _ _ HD1 ltac:(solve_ht) ltac:(solve_ht) Hb1) as He00.
    pose proof (beq_eq_tt_nd G D1 _ _ HD1 ltac:(solve_ht) ltac:(solve_ht) Hb2) as He11.
    eapply ipv_eq_trans; [apply wh4_eta_nd; [exact HD1 | solve_ht] |].
    eapply ipv_eq_trans; [| apply ipv_eq_sym, wh4_encode_decode_eq_nd; [exact HD1 | solve_ht]].
    apply ipv_pair_cong.
    + apply ipv_pair_cong; [exact He00 | apply ND_EqI; [exact HD1 | solve_ht]].
    + apply ipv_pair_cong; [apply ND_EqI; [exact HD1 | solve_ht] | apply ipv_eq_sym, He11].
  - apply ND_ImpI; [solve_wf |].
    set (D2 := [FmEq TyWH4 t (__wh_encode (__wh_decode t))]); assert (HD2 : Forall (wf_fm G) D2) by solve_del.
    assert (Hcw : muIPV_nd G D2 (FmEq TyWH4 t
                    (TmPair (TmPair TmFF (TmSnd (TmFst t)))
                            (TmPair (TmFst (TmSnd t)) (__bxor (TmFst (TmSnd t)) (TmSnd (TmFst t))))))).
    { eapply ipv_eq_trans;
        [ apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]
        | apply wh4_encode_decode_eq_nd; [exact HD2 | solve_ht] ]. }
    assert (He00 : muIPV_nd G D2 (FmEq TyTwo (TmFst (TmFst t)) TmFF)).
    { eapply ipv_eq_trans; [apply (ipv_fst_cong G D2 TyTwo TyTwo); [solve_ht | apply (ipv_fst_cong G D2 TySym4 TySym4); [solve_ht | exact Hcw]] |].
      eapply ipv_eq_trans;
        [ apply (ipv_fst_cong G D2 TyTwo TyTwo); [solve_ht | apply ND_Ax; [exact HD2 | eapply Ax_D2_Fst; solve_ht]]
        | apply ND_Ax; [exact HD2 | eapply Ax_D2_Fst; solve_ht] ]. }
    assert (He11 : muIPV_nd G D2 (FmEq TyTwo (TmSnd (TmSnd t)) (__bxor (TmFst (TmSnd t)) (TmSnd (TmFst t))))).
    { eapply ipv_eq_trans; [apply (ipv_snd_cong G D2 TyTwo TyTwo); [solve_ht | apply (ipv_snd_cong G D2 TySym4 TySym4); [solve_ht | exact Hcw]] |].
      eapply ipv_eq_trans;
        [ apply (ipv_snd_cong G D2 TyTwo TyTwo); [solve_ht | apply ND_Ax; [exact HD2 | eapply Ax_D2_Snd; solve_ht]]
        | apply ND_Ax; [exact HD2 | eapply Ax_D2_Snd; solve_ht] ]. }
    unfold __wh_is_linear.
    apply band_tt_intro_nd.
    + eapply ipv_eq_trans; [apply ipv_beq_cong; [exact He00 | apply ND_EqI; [exact HD2 | solve_ht]] | apply beq_refl_nd; [exact HD2 | solve_ht]].
    + eapply ipv_eq_trans; [apply ipv_beq_cong; [apply ND_EqI; [exact HD2 | solve_ht] | exact He11] | apply beq_refl_nd; [exact HD2 | solve_ht]].
Qed.

Local Opaque __wh_is_linear.

Local Transparent __wh4_eq.

Local Lemma wh4_eq_eq_nd : forall G Delta a b,
  has_type G a TyWH4 -> has_type G b TyWH4 ->
  muIPV_nd G Delta (FmEq TyTwo (__wh4_eq a b) TmTT) ->
  muIPV_nd G Delta (FmEq TyWH4 a b).
Proof.
  intros G Delta a b Ha Hb Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [_ [HDel _]].
  unfold __wh4_eq in Heq.
  pose proof (band_eq_tt_1_nd G Delta _ _ ltac:(solve_ht) ltac:(solve_ht) Heq) as HL.
  pose proof (band_eq_tt_2_nd G Delta _ _ ltac:(solve_ht) ltac:(solve_ht) Heq) as HR.
  pose proof (beq_eq_tt_nd G Delta _ _ HDel ltac:(solve_ht) ltac:(solve_ht) (band_eq_tt_1_nd G Delta _ _ ltac:(solve_ht) ltac:(solve_ht) HL)) as H00.
  pose proof (beq_eq_tt_nd G Delta _ _ HDel ltac:(solve_ht) ltac:(solve_ht) (band_eq_tt_2_nd G Delta _ _ ltac:(solve_ht) ltac:(solve_ht) HL)) as H01.
  pose proof (beq_eq_tt_nd G Delta _ _ HDel ltac:(solve_ht) ltac:(solve_ht) (band_eq_tt_1_nd G Delta _ _ ltac:(solve_ht) ltac:(solve_ht) HR)) as H10.
  pose proof (beq_eq_tt_nd G Delta _ _ HDel ltac:(solve_ht) ltac:(solve_ht) (band_eq_tt_2_nd G Delta _ _ ltac:(solve_ht) ltac:(solve_ht) HR)) as H11.
  eapply ipv_eq_trans; [apply wh4_eta_nd; [exact HDel | exact Ha] |].
  eapply ipv_eq_trans; [| apply ipv_eq_sym, wh4_eta_nd; [exact HDel | exact Hb]].
  apply ipv_pair_cong; apply ipv_pair_cong; assumption.
Qed.

Local Opaque __wh4_eq.

Local Transparent __wh_encode.

Local Lemma wh_encode_projs_nd : forall G Delta a,
  Forall (wf_fm G) Delta -> has_type G a TySym4 ->
  muIPV_nd G Delta (FmEq TyTwo (TmFst (TmFst (__wh_encode a))) TmFF) /\
  muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmFst (__wh_encode a))) (TmSnd a)) /\
  muIPV_nd G Delta (FmEq TyTwo (TmFst (TmSnd (__wh_encode a))) (TmFst a)) /\
  muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmSnd (__wh_encode a))) (__bxor (TmFst a) (TmSnd a))).
Proof.
  intros G Delta a HDel Ha; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  unfold __wh_encode.
  assert (HL : muIPV_nd G Delta (FmEq TySym4 (TmFst (TmPair (TmPair TmFF (TmSnd a)) (TmPair (TmFst a) (__bxor (TmFst a) (TmSnd a)))))
                                             (TmPair TmFF (TmSnd a))))
    by (apply ND_Ax; [exact HDel | eapply Ax_D2_Fst; solve_ht]).
  assert (HR : muIPV_nd G Delta (FmEq TySym4 (TmSnd (TmPair (TmPair TmFF (TmSnd a)) (TmPair (TmFst a) (__bxor (TmFst a) (TmSnd a)))))
                                             (TmPair (TmFst a) (__bxor (TmFst a) (TmSnd a)))))
    by (apply ND_Ax; [exact HDel | eapply Ax_D2_Snd; solve_ht]).
  repeat split.
  - eapply ipv_eq_trans; [apply (ipv_fst_cong G Delta TyTwo TyTwo); [solve_ht | exact HL] | apply ND_Ax; [exact HDel | eapply Ax_D2_Fst; solve_ht]].
  - eapply ipv_eq_trans; [apply (ipv_snd_cong G Delta TyTwo TyTwo); [solve_ht | exact HL] | apply ND_Ax; [exact HDel | eapply Ax_D2_Snd; solve_ht]].
  - eapply ipv_eq_trans; [apply (ipv_fst_cong G Delta TyTwo TyTwo); [solve_ht | exact HR] | apply ND_Ax; [exact HDel | eapply Ax_D2_Fst; solve_ht]].
  - eapply ipv_eq_trans; [apply (ipv_snd_cong G Delta TyTwo TyTwo); [solve_ht | exact HR] | apply ND_Ax; [exact HDel | eapply Ax_D2_Snd; solve_ht]].
Qed.

Local Opaque __wh_encode.

Local Transparent __eval_con2_4_vals __chk_blr0_i __chk_blr1_i __chk_blr0_j __chk_blr1_j __chk_xor_e1 __chk_xor_e12.

Local Lemma gadget_complete_6_nd : forall G Delta u p c r,
  Forall (wf_fm G) Delta ->
  has_type G u TyAssign4 -> has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G r TyW2 ->
  muIPV_nd G Delta
    (FmEq TyTwo
      (__eval_con2_4_vals (__sym4_nth u (TmFst (TmFst c))) (__sym4_nth u (TmSnd (TmFst c))) (TmSnd c))
      TmTT) ->
  muIPV_nd G Delta
    (FmEq TyWH4 (__wh4_nth p (TmFst (TmFst c))) (__wh_encode (__sym4_nth u (TmFst (TmFst c))))) ->
  muIPV_nd G Delta
    (FmEq TyWH4 (__wh4_nth p (TmSnd (TmFst c))) (__wh_encode (__sym4_nth u (TmSnd (TmFst c))))) ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff r) TmZeroN1) ->
  muIPV_nd G Delta
    (FmEq TyN1
      (count_ff
        (TmCons TyTwo (__chk_blr0_i p c)
          (TmCons TyTwo (__chk_blr1_i p c)
            (TmCons TyTwo (__chk_blr0_j p c)
              (TmCons TyTwo (__chk_blr1_j p c)
                (TmCons TyTwo (__chk_xor_e1 p c)
                  (TmCons TyTwo (__chk_xor_e12 p c) r)))))))
      TmZeroN1).
Proof.
  intros G Delta u p c r HDel Hu Hp Hc Hr Heval Hti Htj Hr0.
  set (ai := __sym4_nth u (TmFst (TmFst c))).
  set (aj := __sym4_nth u (TmSnd (TmFst c))).
  set (ti := __wh4_nth p (TmFst (TmFst c))).
  set (tj := __wh4_nth p (TmSnd (TmFst c))).
  set (d := TmSnd c).
  destruct (wh_encode_projs_nd G Delta ai HDel ltac:(unfold ai; solve_ht)) as [Hi00 [Hi01 [Hi10 Hi11]]].
  destruct (wh_encode_projs_nd G Delta aj HDel ltac:(unfold aj; solve_ht)) as [Hj00 [Hj01 [Hj10 Hj11]]].
  assert (Hti00 : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmFst ti)) TmFF))
    by (eapply ipv_eq_trans; [apply (ipv_fst_cong _ _ TyTwo TyTwo); [unfold ti; solve_ht | apply (ipv_fst_cong _ _ TySym4 TySym4); [unfold ti; solve_ht | exact Hti]] | exact Hi00]).
  assert (Hti01 : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmFst ti)) (TmSnd ai)))
    by (eapply ipv_eq_trans; [apply (ipv_snd_cong _ _ TyTwo TyTwo); [unfold ti; solve_ht | apply (ipv_fst_cong _ _ TySym4 TySym4); [unfold ti; solve_ht | exact Hti]] | exact Hi01]).
  assert (Hti10 : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmSnd ti)) (TmFst ai)))
    by (eapply ipv_eq_trans; [apply (ipv_fst_cong _ _ TyTwo TyTwo); [unfold ti; solve_ht | apply (ipv_snd_cong _ _ TySym4 TySym4); [unfold ti; solve_ht | exact Hti]] | exact Hi10]).
  assert (Hti11 : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmSnd ti)) (__bxor (TmFst ai) (TmSnd ai))))
    by (eapply ipv_eq_trans; [apply (ipv_snd_cong _ _ TyTwo TyTwo); [unfold ti; solve_ht | apply (ipv_snd_cong _ _ TySym4 TySym4); [unfold ti; solve_ht | exact Hti]] | exact Hi11]).
  assert (Htj00 : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmFst tj)) TmFF))
    by (eapply ipv_eq_trans; [apply (ipv_fst_cong _ _ TyTwo TyTwo); [unfold tj; solve_ht | apply (ipv_fst_cong _ _ TySym4 TySym4); [unfold tj; solve_ht | exact Htj]] | exact Hj00]).
  assert (Htj01 : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmFst tj)) (TmSnd aj)))
    by (eapply ipv_eq_trans; [apply (ipv_snd_cong _ _ TyTwo TyTwo); [unfold tj; solve_ht | apply (ipv_fst_cong _ _ TySym4 TySym4); [unfold tj; solve_ht | exact Htj]] | exact Hj01]).
  assert (Htj10 : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmSnd tj)) (TmFst aj)))
    by (eapply ipv_eq_trans; [apply (ipv_fst_cong _ _ TyTwo TyTwo); [unfold tj; solve_ht | apply (ipv_snd_cong _ _ TySym4 TySym4); [unfold tj; solve_ht | exact Htj]] | exact Hj10]).
  assert (Htj11 : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmSnd tj)) (__bxor (TmFst aj) (TmSnd aj))))
    by (eapply ipv_eq_trans; [apply (ipv_snd_cong _ _ TyTwo TyTwo); [unfold tj; solve_ht | apply (ipv_snd_cong _ _ TySym4 TySym4); [unfold tj; solve_ht | exact Htj]] | exact Hj11]).
  unfold __eval_con2_4_vals in Heval.
  pose proof (band_eq_tt_1_nd G Delta _ _ ltac:(unfold ai, aj, d; solve_ht) ltac:(unfold ai, aj, d; solve_ht) Heval) as Hev1.
  pose proof (band_eq_tt_2_nd G Delta _ _ ltac:(unfold ai, aj, d; solve_ht) ltac:(unfold ai, aj, d; solve_ht) Heval) as Hev2.
  pose proof (beq_eq_tt_nd G Delta _ _ HDel ltac:(unfold ai, aj; solve_ht) ltac:(unfold d; solve_ht) Hev1) as Hxd1.
  pose proof (beq_eq_tt_nd G Delta _ _ HDel ltac:(unfold ai, aj; solve_ht) ltac:(unfold d; solve_ht) Hev2) as Hxd2.
  assert (Hb1 : muIPV_nd G Delta (FmEq TyTwo (__chk_blr0_i p c) TmTT)).
  { unfold __chk_blr0_i; fold ti.
    eapply ipv_eq_trans; [apply ipv_beq_cong; [exact Hti00 | apply ND_EqI; [exact HDel | solve_ht]] | apply beq_refl_nd; [exact HDel | solve_ht]]. }
  assert (Hb2 : muIPV_nd G Delta (FmEq TyTwo (__chk_blr1_i p c) TmTT)).
  { unfold __chk_blr1_i; fold ti.
    eapply ipv_eq_trans; [apply ipv_beq_cong; [apply ipv_bxor_cong; [exact Hti10 | exact Hti01] | exact Hti11] | apply beq_refl_nd; [exact HDel | unfold ai; solve_ht]]. }
  assert (Hb3 : muIPV_nd G Delta (FmEq TyTwo (__chk_blr0_j p c) TmTT)).
  { unfold __chk_blr0_j; fold tj.
    eapply ipv_eq_trans; [apply ipv_beq_cong; [exact Htj00 | apply ND_EqI; [exact HDel | solve_ht]] | apply beq_refl_nd; [exact HDel | solve_ht]]. }
  assert (Hb4 : muIPV_nd G Delta (FmEq TyTwo (__chk_blr1_j p c) TmTT)).
  { unfold __chk_blr1_j; fold tj.
    eapply ipv_eq_trans; [apply ipv_beq_cong; [apply ipv_bxor_cong; [exact Htj10 | exact Htj01] | exact Htj11] | apply beq_refl_nd; [exact HDel | unfold aj; solve_ht]]. }
  assert (Hb5 : muIPV_nd G Delta (FmEq TyTwo (__chk_xor_e1 p c) TmTT)).
  { unfold __chk_xor_e1; fold ti; fold tj; fold d.
    eapply ipv_eq_trans; [apply ipv_beq_cong; [apply ipv_bxor_cong; [exact Hti10 | exact Htj10] | apply ND_EqI; [exact HDel | unfold d; solve_ht]] | exact Hev1]. }
  assert (Hb6 : muIPV_nd G Delta (FmEq TyTwo (__chk_xor_e12 p c) TmTT)).
  { unfold __chk_xor_e12; fold ti; fold tj; fold d.
    assert (Hx12 : muIPV_nd G Delta (FmEq TyTwo (__bxor (TmSnd (TmSnd ti)) (TmSnd (TmSnd tj))) (__bxor (TmFst d) (TmSnd d)))).
    { eapply ipv_eq_trans; [apply ipv_bxor_cong; [exact Hti11 | exact Htj11] |].
      eapply ipv_eq_trans; [apply bxor_4swap_nd; [exact HDel | unfold ai; solve_ht | unfold ai; solve_ht | unfold aj; solve_ht | unfold aj; solve_ht] |].
      apply ipv_bxor_cong; [exact Hxd1 | exact Hxd2]. }
    eapply ipv_eq_trans; [apply ipv_beq_cong; [exact Hx12 | apply ND_EqI; [exact HDel | unfold d; solve_ht]] | apply beq_refl_nd; [exact HDel | unfold d; solve_ht]]. }
  assert (Hstep_tt : forall b w0,
    has_type G w0 TyW2 ->
    muIPV_nd G Delta (FmEq TyTwo b TmTT) ->
    muIPV_nd G Delta (FmEq TyN1 (count_ff w0) TmZeroN1) ->
    muIPV_nd G Delta (FmEq TyN1 (count_ff (TmCons TyTwo b w0)) TmZeroN1)).
  { intros b w0 Hw0 Hb_tt Hw0_z.
    eapply ipv_eq_trans; [apply ipv_count_ff_cong, ipv_cons_cong_nd; [exact Hb_tt | apply ND_EqI; [exact HDel | exact Hw0]] |].
    eapply ipv_eq_trans; [apply count_ff_cons_tt_nd; [exact HDel | exact Hw0] | exact Hw0_z]. }
  apply Hstep_tt; [solve_ht | exact Hb1 |].
  apply Hstep_tt; [solve_ht | exact Hb2 |].
  apply Hstep_tt; [solve_ht | exact Hb3 |].
  apply Hstep_tt; [solve_ht | exact Hb4 |].
  apply Hstep_tt; [solve_ht | exact Hb5 |].
  apply Hstep_tt; [exact Hr | exact Hb6 | exact Hr0].
Qed.

Local Opaque __eval_con2_4_vals __chk_blr0_i __chk_blr1_i __chk_blr0_j __chk_blr1_j __chk_xor_e1 __chk_xor_e12.

Local Lemma count_ff_one_step_unsat_nd : forall G Delta b0 b r0 w,
  has_type G b0 TyTwo -> has_type G b TyTwo -> has_type G r0 TyW2 -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff r0) (count_ff w)) ->
  muIPV_nd G (FmEq TyTwo b TmTT :: Delta) (FmSub TyN1 TyN1 (count_ff (TmCons TyTwo b0 r0)) (count_ff w)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff (TmCons TyTwo b0 r0)) (count_ff (TmCons TyTwo b w))).
Proof.
  intros G Delta b0 b r0 w Hb0 Hb Hr0 Hw Hle Htt.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hle) as [Hctx [HDel _]].
  eapply two_cases_eq_nd with (b := b); [exact HDel | exact Hb | |].
  - set (D1 := FmEq TyTwo b TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    assert (Hc_ff : muIPV_nd G D1 (FmEq TyN1 (count_ff (TmCons TyTwo b w)) (TmSucc (count_ff w)))).
    { eapply ipv_eq_trans;
        [ apply ipv_count_ff_cong, ipv_cons_cong_nd; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | apply ND_EqI; [exact HD1 | exact Hw]]
        | apply count_ff_cons_ff_nd; [exact HD1 | exact Hw] ]. }
    eapply ipv_sub_eq_r; [apply ipv_eq_sym, Hc_ff |].
    eapply ipv_sub_trans; [apply count_ff_cons_le_succ_nd; [exact HD1 | exact Hb0 | exact Hr0] |].
    eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HD1 | solve_ht | solve_ht] | apply ipv_weaken1; [solve_wf | exact Hle]].
  - set (D2 := FmEq TyTwo b TmTT :: Delta); assert (HD2 : Forall (wf_fm G) D2) by solve_del.
    assert (Hc_tt : muIPV_nd G D2 (FmEq TyN1 (count_ff (TmCons TyTwo b w)) (count_ff w))).
    { eapply ipv_eq_trans;
        [ apply ipv_count_ff_cong, ipv_cons_cong_nd; [apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] | apply ND_EqI; [exact HD2 | exact Hw]]
        | apply count_ff_cons_tt_nd; [exact HD2 | exact Hw] ]. }
    eapply ipv_sub_eq_r; [apply ipv_eq_sym, Hc_tt | exact Htt].
Qed.

Local Transparent __wh_decode __eval_con2_4_vals __chk_blr1_i __chk_blr1_j __chk_xor_e1 __chk_xor_e12.

Local Lemma gadget_all_tt_implies_dec_tt_nd : forall G Delta p c,
  Forall (wf_fm G) Delta -> has_type G p TyProofWH -> has_type G c TyCon2_4 ->
  muIPV_nd G Delta (FmEq TyTwo (__chk_blr1_i p c) TmTT) ->
  muIPV_nd G Delta (FmEq TyTwo (__chk_blr1_j p c) TmTT) ->
  muIPV_nd G Delta (FmEq TyTwo (__chk_xor_e1 p c) TmTT) ->
  muIPV_nd G Delta (FmEq TyTwo (__chk_xor_e12 p c) TmTT) ->
  muIPV_nd G Delta
    (FmEq TyTwo
      (__eval_con2_4_vals (__wh_decode (__wh4_nth p (TmFst (TmFst c))))
                          (__wh_decode (__wh4_nth p (TmSnd (TmFst c))))
                          (TmSnd c))
      TmTT).
Proof.
  intros G Delta p c HDel Hp Hc Hblr_i Hblr_j He1 He12.
  set (ti := __wh4_nth p (TmFst (TmFst c))).
  set (tj := __wh4_nth p (TmSnd (TmFst c))).
  set (d := TmSnd c).
  unfold __chk_blr1_i in Hblr_i; fold ti in Hblr_i.
  unfold __chk_blr1_j in Hblr_j; fold tj in Hblr_j.
  unfold __chk_xor_e1 in He1; fold ti in He1; fold tj in He1; fold d in He1.
  unfold __chk_xor_e12 in He12; fold ti in He12; fold tj in He12; fold d in He12.
  pose proof (beq_eq_tt_nd G Delta _ _ HDel ltac:(unfold ti; solve_ht) ltac:(unfold ti; solve_ht) Hblr_i) as Hi11.
  pose proof (beq_eq_tt_nd G Delta _ _ HDel ltac:(unfold tj; solve_ht) ltac:(unfold tj; solve_ht) Hblr_j) as Hj11.
  pose proof (beq_eq_tt_nd G Delta _ _ HDel ltac:(unfold ti, tj; solve_ht) ltac:(unfold d; solve_ht) He1) as Hx1.
  pose proof (beq_eq_tt_nd G Delta _ _ HDel ltac:(unfold ti, tj; solve_ht) ltac:(unfold d; solve_ht) He12) as Hx12.
  (* Derive (ti_01 xor tj_01) = snd d *)
  assert (Hsum_eq : muIPV_nd G Delta
    (FmEq TyTwo
      (__bxor (__bxor (TmFst (TmSnd ti)) (TmFst (TmSnd tj))) (__bxor (TmSnd (TmFst ti)) (TmSnd (TmFst tj))))
      (__bxor (__bxor (TmFst (TmSnd ti)) (TmFst (TmSnd tj))) (TmSnd d)))).
  { eapply ipv_eq_trans;
      [ apply ipv_eq_sym, bxor_4swap_nd; [exact HDel | unfold ti; solve_ht | unfold ti; solve_ht | unfold tj; solve_ht | unfold tj; solve_ht] |].
    eapply ipv_eq_trans; [apply ipv_bxor_cong; [exact Hi11 | exact Hj11] |].
    eapply ipv_eq_trans; [exact Hx12 |].
    apply ipv_bxor_cong; [apply ipv_eq_sym, Hx1 | apply ND_EqI; [exact HDel | unfold d; solve_ht]]. }
  pose proof (bxor_cancel_l_nd G Delta _ _ _ ltac:(unfold ti, tj; solve_ht) ltac:(unfold ti, tj; solve_ht) ltac:(unfold d; solve_ht) Hsum_eq) as Hx2.
  unfold __eval_con2_4_vals, __wh_decode; fold ti; fold tj; fold d.
  assert (Hdf_i1 : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair (TmFst (TmSnd ti)) (TmSnd (TmFst ti)))) (TmFst (TmSnd ti))))
    by (apply ND_Ax; [exact HDel | eapply Ax_D2_Fst; unfold ti; solve_ht]).
  assert (Hdf_j1 : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair (TmFst (TmSnd tj)) (TmSnd (TmFst tj)))) (TmFst (TmSnd tj))))
    by (apply ND_Ax; [exact HDel | eapply Ax_D2_Fst; unfold tj; solve_ht]).
  assert (Hds_i2 : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmPair (TmFst (TmSnd ti)) (TmSnd (TmFst ti)))) (TmSnd (TmFst ti))))
    by (apply ND_Ax; [exact HDel | eapply Ax_D2_Snd; unfold ti; solve_ht]).
  assert (Hds_j2 : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmPair (TmFst (TmSnd tj)) (TmSnd (TmFst tj)))) (TmSnd (TmFst tj))))
    by (apply ND_Ax; [exact HDel | eapply Ax_D2_Snd; unfold tj; solve_ht]).
  apply band_tt_intro_nd.
  - eapply ipv_eq_trans;
      [ apply ipv_beq_cong; [apply ipv_bxor_cong; [exact Hdf_i1 | exact Hdf_j1] | apply ND_EqI; [exact HDel | unfold d; solve_ht]]
      | exact He1 ].
  - eapply ipv_eq_trans;
      [ apply ipv_beq_cong;
          [ eapply ipv_eq_trans; [apply ipv_bxor_cong; [exact Hds_i2 | exact Hds_j2] | exact Hx2]
          | apply ND_EqI; [exact HDel | unfold d; solve_ht] ]
      | apply beq_refl_nd; [exact HDel | unfold d; solve_ht] ].
Qed.

Local Opaque __wh_decode __eval_con2_4_vals __chk_blr1_i __chk_blr1_j __chk_xor_e1 __chk_xor_e12.

Local Lemma gadget_unsat_6_nd : forall G Delta p c r_dec r_red,
  Forall (wf_fm G) Delta ->
  has_type G p TyProofWH -> has_type G c TyCon2_4 ->
  has_type G r_dec TyW2 -> has_type G r_red TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff r_dec) (count_ff r_red)) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (count_ff
        (TmCons TyTwo
          (__eval_con2_4_vals (__wh_decode (__wh4_nth p (TmFst (TmFst c))))
                              (__wh_decode (__wh4_nth p (TmSnd (TmFst c))))
                              (TmSnd c))
          r_dec))
      (count_ff
        (TmCons TyTwo (__chk_blr0_i p c)
          (TmCons TyTwo (__chk_blr1_i p c)
            (TmCons TyTwo (__chk_blr0_j p c)
              (TmCons TyTwo (__chk_blr1_j p c)
                (TmCons TyTwo (__chk_xor_e1 p c)
                  (TmCons TyTwo (__chk_xor_e12 p c) r_red)))))))).
Proof.
  intros G Delta p c r_dec r_red HDel Hp Hc Hr_dec Hr_red Hle6.
  pose proof (has_type_wf_ctx _ _ _ Hp) as Hctx.
  set (b0 := __eval_con2_4_vals (__wh_decode (__wh4_nth p (TmFst (TmFst c))))
                                (__wh_decode (__wh4_nth p (TmSnd (TmFst c))))
                                (TmSnd c)).
  set (b1 := __chk_blr0_i p c).
  set (b2 := __chk_blr1_i p c).
  set (b3 := __chk_blr0_j p c).
  set (b4 := __chk_blr1_j p c).
  set (b5 := __chk_xor_e1 p c).
  set (b6 := __chk_xor_e12 p c).
  assert (Hb0 : has_type G b0 TyTwo) by (unfold b0; solve_ht).
  assert (Hb1 : has_type G b1 TyTwo) by (unfold b1; solve_ht).
  assert (Hb2 : has_type G b2 TyTwo) by (unfold b2; solve_ht).
  assert (Hb3 : has_type G b3 TyTwo) by (unfold b3; solve_ht).
  assert (Hb4 : has_type G b4 TyTwo) by (unfold b4; solve_ht).
  assert (Hb5 : has_type G b5 TyTwo) by (unfold b5; solve_ht).
  assert (Hb6 : has_type G b6 TyTwo) by (unfold b6; solve_ht).
  set (w6 := r_red).
  set (w5 := TmCons TyTwo b6 w6).
  set (w4 := TmCons TyTwo b5 w5).
  set (w3 := TmCons TyTwo b4 w4).
  set (w2 := TmCons TyTwo b3 w3).
  set (w1 := TmCons TyTwo b2 w2).
  assert (Hw5 : has_type G w5 TyW2) by (unfold w5, w6; solve_ht).
  assert (Hw4 : has_type G w4 TyW2) by (unfold w4; solve_ht).
  assert (Hw3 : has_type G w3 TyW2) by (unfold w3; solve_ht).
  assert (Hw2 : has_type G w2 TyW2) by (unfold w2; solve_ht).
  assert (Hw1 : has_type G w1 TyW2) by (unfold w1; solve_ht).
  assert (Hle5 : muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff r_dec) (count_ff w5)))
    by (eapply ipv_sub_trans; [exact Hle6 | apply count_ff_le_cons_nd; [exact HDel | exact Hb6 | exact Hr_red]]).
  assert (Hle4 : muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff r_dec) (count_ff w4)))
    by (eapply ipv_sub_trans; [exact Hle5 | apply count_ff_le_cons_nd; [exact HDel | exact Hb5 | exact Hw5]]).
  assert (Hle3 : muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff r_dec) (count_ff w3)))
    by (eapply ipv_sub_trans; [exact Hle4 | apply count_ff_le_cons_nd; [exact HDel | exact Hb4 | exact Hw4]]).
  assert (Hle2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff r_dec) (count_ff w2)))
    by (eapply ipv_sub_trans; [exact Hle3 | apply count_ff_le_cons_nd; [exact HDel | exact Hb3 | exact Hw3]]).
  assert (Hle1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff r_dec) (count_ff w1)))
    by (eapply ipv_sub_trans; [exact Hle2 | apply count_ff_le_cons_nd; [exact HDel | exact Hb2 | exact Hw2]]).
  apply count_ff_one_step_unsat_nd; [exact Hb0 | exact Hb1 | exact Hr_dec | exact Hw1 | exact Hle1 |].
  apply count_ff_one_step_unsat_nd; [exact Hb0 | exact Hb2 | exact Hr_dec | exact Hw2 | apply ipv_weaken1; [solve_wf | exact Hle2] |].
  apply count_ff_one_step_unsat_nd; [exact Hb0 | exact Hb3 | exact Hr_dec | exact Hw3 | do 2 (apply ipv_weaken1; [solve_wf |]); exact Hle3 |].
  apply count_ff_one_step_unsat_nd; [exact Hb0 | exact Hb4 | exact Hr_dec | exact Hw4 | do 3 (apply ipv_weaken1; [solve_wf |]); exact Hle4 |].
  apply count_ff_one_step_unsat_nd; [exact Hb0 | exact Hb5 | exact Hr_dec | exact Hw5 | do 4 (apply ipv_weaken1; [solve_wf |]); exact Hle5 |].
  apply count_ff_one_step_unsat_nd; [exact Hb0 | exact Hb6 | exact Hr_dec | exact Hr_red | do 5 (apply ipv_weaken1; [solve_wf |]); exact Hle6 |].
  set (D6 := FmEq TyTwo b6 TmTT :: FmEq TyTwo b5 TmTT :: FmEq TyTwo b4 TmTT
             :: FmEq TyTwo b3 TmTT :: FmEq TyTwo b2 TmTT :: FmEq TyTwo b1 TmTT :: Delta).
  assert (HD6 : Forall (wf_fm G) D6)
    by (unfold D6; repeat (constructor; [solve_wf |]); exact HDel).
  assert (Hb0_tt : muIPV_nd G D6 (FmEq TyTwo b0 TmTT)).
  { unfold b0; apply gadget_all_tt_implies_dec_tt_nd; [exact HD6 | exact Hp | exact Hc | | | |].
    - apply ND_Hyp; [exact Hctx | exact HD6 | right; right; right; right; left; reflexivity].
    - apply ND_Hyp; [exact Hctx | exact HD6 | right; right; left; reflexivity].
    - apply ND_Hyp; [exact Hctx | exact HD6 | right; left; reflexivity].
    - apply ND_Hyp; [exact Hctx | exact HD6 | left; reflexivity]. }
  assert (Hcf_b0 : muIPV_nd G D6 (FmEq TyN1 (count_ff (TmCons TyTwo b0 r_dec)) (count_ff r_dec))).
  { eapply ipv_eq_trans;
      [ apply ipv_count_ff_cong, ipv_cons_cong_nd; [exact Hb0_tt | apply ND_EqI; [exact HD6 | exact Hr_dec]]
      | apply count_ff_cons_tt_nd; [exact HD6 | exact Hr_dec] ]. }
  eapply ipv_sub_eq_l; [apply ipv_eq_sym, Hcf_b0 |].
  do 6 (apply ipv_weaken1; [solve_wf |]); exact Hle6.
Qed.

(* ========================================================================= *)
(* 9. Alphabet Reduction Main Theorems: Count, Completeness, Soundness, Gap  *)
(* ========================================================================= *)

Local Lemma eval_2csp4_at_nil_nd : forall G Delta cap u,
  Forall (wf_fm G) Delta -> has_type G cap TyN1 -> has_type G u TyAssign4 ->
  muIPV_nd G Delta (FmEq TyW2 (eval_2csp4_at cap u (TmNil TyCon2_4)) (TmNil TyTwo)).
Proof.
  intros G Delta cap u HDel Hcap Hu.
  pose proof (ipv_inst2 G Delta TyN1 TyAssign4 cap u _ HDel Hcap Hu eval_2csp4_at_nil) as H.
  simp_sub_in H; exact H.
Qed.

Local Lemma eval_2csp4_at_cons_nd : forall G Delta cap u c rest,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 -> has_type G u TyAssign4 -> has_type G c TyCon2_4 -> has_type G rest TyCSP2_4 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 c rest)) cap) ->
  muIPV_nd G Delta
    (FmEq TyW2
      (eval_2csp4_at cap u (TmCons TyCon2_4 c rest))
      (TmCons TyTwo
        (__eval_con2_4_vals (__sym4_nth u (TmFst (TmFst c)))
                            (__sym4_nth u (TmSnd (TmFst c)))
                            (TmSnd c))
        (eval_2csp4_at cap u rest))).
Proof.
  intros G Delta cap u c rest HDel Hcap Hu Hc Hrest Hle.
  pose proof (ipv_inst4 G Delta TyN1 TyAssign4 TyCon2_4 TyCSP2_4 cap u c rest _ HDel Hcap Hu Hc Hrest eval_2csp4_at_cons) as H.
  simp_sub_in H; eapply ND_ImpE; [exact H | exact Hle].
Qed.

Local Lemma eval_2csp4_dec_at_nil_nd : forall G Delta cap p,
  Forall (wf_fm G) Delta -> has_type G cap TyN1 -> has_type G p TyProofWH ->
  muIPV_nd G Delta (FmEq TyW2 (eval_2csp4_dec_at cap p (TmNil TyCon2_4)) (TmNil TyTwo)).
Proof.
  intros G Delta cap p HDel Hcap Hp.
  pose proof (ipv_inst2 G Delta TyN1 TyProofWH cap p _ HDel Hcap Hp eval_2csp4_dec_at_nil) as H.
  simp_sub_in H; exact H.
Qed.

Local Lemma eval_2csp4_dec_at_cons_nd : forall G Delta cap p c rest,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 -> has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G rest TyCSP2_4 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 c rest)) cap) ->
  muIPV_nd G Delta
    (FmEq TyW2
      (eval_2csp4_dec_at cap p (TmCons TyCon2_4 c rest))
      (TmCons TyTwo
        (__eval_con2_4_vals (__wh_decode (__wh4_nth p (TmFst (TmFst c))))
                            (__wh_decode (__wh4_nth p (TmSnd (TmFst c))))
                            (TmSnd c))
        (eval_2csp4_dec_at cap p rest))).
Proof.
  intros G Delta cap p c rest HDel Hcap Hp Hc Hrest Hle.
  pose proof (ipv_inst4 G Delta TyN1 TyProofWH TyCon2_4 TyCSP2_4 cap p c rest _ HDel Hcap Hp Hc Hrest eval_2csp4_dec_at_cons) as H.
  simp_sub_in H; eapply ND_ImpE; [exact H | exact Hle].
Qed.

Local Lemma alpha_red_at_cons_nd : forall G Delta cap p c rest,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 -> has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G rest TyCSP2_4 ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmCons TyCon2_4 c rest)) (TmNorm (TmCons TyCon2_4 c rest))) cap) ->
  muIPV_nd G Delta
    (FmEq TyW2
      (alpha_red_at cap p (TmCons TyCon2_4 c rest))
      (TmCons TyTwo (__chk_blr0_i p c)
        (TmCons TyTwo (__chk_blr1_i p c)
          (TmCons TyTwo (__chk_blr0_j p c)
            (TmCons TyTwo (__chk_blr1_j p c)
              (TmCons TyTwo (__chk_xor_e1 p c)
                (TmCons TyTwo (__chk_xor_e12 p c)
                  (alpha_red_at cap p rest)))))))).
Proof.
  intros G Delta cap p c rest HDel Hcap Hp Hc Hrest Hle.
  pose proof (ipv_inst4 G Delta TyN1 TyProofWH TyCon2_4 TyCSP2_4 cap p c rest _ HDel Hcap Hp Hc Hrest alpha_red_at_cons) as H.
  simp_sub_in H; eapply ND_ImpE; [exact H | exact Hle].
Qed.

Local Lemma wh_consistent_cons_nd : forall G Delta u p c rest,
  Forall (wf_fm G) Delta ->
  has_type G u TyAssign4 -> has_type G p TyProofWH -> has_type G c TyCon2_4 -> has_type G rest TyCSP2_4 ->
  muIPV_nd G Delta
    (FmEq TyTwo
      (wh_consistent u p (TmCons TyCon2_4 c rest))
      (__band
        (__band (__wh4_eq (__wh4_nth p (TmFst (TmFst c)))
                          (__wh_encode (__sym4_nth u (TmFst (TmFst c)))))
                (__wh4_eq (__wh4_nth p (TmSnd (TmFst c)))
                          (__wh_encode (__sym4_nth u (TmSnd (TmFst c))))))
        (wh_consistent u p rest))).
Proof.
  intros G Delta u p c rest HDel Hu Hp Hc Hrest.
  pose proof (ipv_inst4 G Delta TyAssign4 TyProofWH TyCon2_4 TyCSP2_4 u p c rest _ HDel Hu Hp Hc Hrest wh_consistent_cons) as H.
  simp_sub_in H; exact H.
Qed.

Local Lemma w2_len_cons6_nd : forall G Delta b1 b2 b3 b4 b5 b6 w,
  Forall (wf_fm G) Delta ->
  has_type G b1 TyTwo -> has_type G b2 TyTwo -> has_type G b3 TyTwo ->
  has_type G b4 TyTwo -> has_type G b5 TyTwo -> has_type G b6 TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyN1
      (w2_len (TmCons TyTwo b1 (TmCons TyTwo b2 (TmCons TyTwo b3 (TmCons TyTwo b4 (TmCons TyTwo b5 (TmCons TyTwo b6 w)))))))
      (__iter_succ 6 (w2_len w))).
Proof.
  intros G Delta b1 b2 b3 b4 b5 b6 w HDel H1 H2 H3 H4 H5 H6 Hw.
  eapply ipv_eq_trans; [apply w2_len_cons_nd; [exact HDel | exact H1 | solve_ht] |]; apply ipv_succ_cong.
  eapply ipv_eq_trans; [apply w2_len_cons_nd; [exact HDel | exact H2 | solve_ht] |]; apply ipv_succ_cong.
  eapply ipv_eq_trans; [apply w2_len_cons_nd; [exact HDel | exact H3 | solve_ht] |]; apply ipv_succ_cong.
  eapply ipv_eq_trans; [apply w2_len_cons_nd; [exact HDel | exact H4 | solve_ht] |]; apply ipv_succ_cong.
  eapply ipv_eq_trans; [apply w2_len_cons_nd; [exact HDel | exact H5 | solve_ht] |]; apply ipv_succ_cong.
  apply w2_len_cons_nd; [exact HDel | exact H6 | exact Hw].
Qed.

Local Transparent alpha_red eval_2csp4 eval_2csp4_dec.

Theorem alpha_red_count :
  fp_prv __fp_ipv [TyAssign4; TyProofWH; TyCSP2_4]
    (FmEq TyN1
      (w2_len (alpha_red (TmVar 1) (TmVar 2)))
      (TmMul (TmNat 6) (w2_len (eval_2csp4 (TmVar 0) (TmVar 2))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyAssign4; TyProofWH; TyCSP2_4]).
  set (u := TmVar 0); set (p := TmVar 1); set (phi_tm := TmVar 2).
  set (cap_e := TmNorm phi_tm).
  set (cap_a := TmAdd (TmNorm phi_tm) (TmNorm phi_tm)).
  change (alpha_red p phi_tm) with (alpha_red_at cap_a p phi_tm).
  change (eval_2csp4 u phi_tm) with (eval_2csp4_at cap_e u phi_tm).
  set (P := FmImp
              (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift cap_e))
                     (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))) (tm_shift cap_a)))
              (FmEq TyN1
                (w2_len (alpha_red_at (tm_shift cap_a) (tm_shift p) (TmVar 0)))
                (TmMul (TmNat 6) (w2_len (eval_2csp4_at (tm_shift cap_e) (tm_shift u) (TmVar 0)))))).
  assert (Hind : muIPV_nd G [] (fm_subst0 phi_tm P)).
  { apply (list_ind_on_nd G [] TyCon2_4 phi_tm P eq_refl (Forall_nil _)
             ltac:(unfold phi_tm; solve_ht) ltac:(unfold P, cap_a, cap_e, u, p, phi_tm; solve_wf) ltac:(unfold P; solve_d0)).
    - unfold P, cap_a, cap_e, u, p, phi_tm; simp_sub.
      apply ND_ImpI; [solve_wf |].
      set (D0 := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyCon2_4)) (TmNorm (TmVar 2)))
                        (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmNil TyCon2_4)) (TmNorm (TmNil TyCon2_4)))
                               (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 2))))]).
      assert (HD0 : Forall (wf_fm G) D0) by solve_del.
      assert (HL : muIPV_nd G D0 (FmEq TyN1 (w2_len (alpha_red_at (TmAdd (TmNorm (TmVar 2)) (TmNorm (TmVar 2))) (TmVar 1) (TmNil TyCon2_4))) TmZeroN1)).
      { eapply ipv_eq_trans;
          [ apply ipv_w2_len_cong, alpha_red_at_nil_gen_nd; [exact HD0 | solve_ht | solve_ht]
          | apply w2_len_nil_nd; [reflexivity | exact HD0] ]. }
      assert (HR0 : muIPV_nd G D0 (FmEq TyN1 (w2_len (eval_2csp4_at (TmNorm (TmVar 2)) (TmVar 0) (TmNil TyCon2_4))) TmZeroN1)).
      { eapply ipv_eq_trans;
          [ apply ipv_w2_len_cong, eval_2csp4_at_nil_nd; [exact HD0 | solve_ht | solve_ht]
          | apply w2_len_nil_nd; [reflexivity | exact HD0] ]. }
      pose proof (ipv_inst1 G D0 TyN1 (TmNat 6) _ HD0 ltac:(solve_ht) mul_zero_r_prv) as Hmz;
        simp_sub_in Hmz.
      eapply ipv_eq_trans; [exact HL |].
      apply ipv_eq_sym; eapply ipv_eq_trans;
        [ apply ipv_mul_cong; [apply ND_EqI; [exact HD0 | solve_ht] | exact HR0] | exact Hmz ].
    - unfold P, cap_a, cap_e, u, p, phi_tm; simp_sub.
      set (G2 := TyCSP2_4 :: TyCon2_4 :: G); assert (Hctx2 : wf_ctx G2 = true) by reflexivity.
      set (ce2 := TmNorm (TmVar 4)); set (ca2 := TmAdd (TmNorm (TmVar 4)) (TmNorm (TmVar 4))).
      set (u2 := TmVar 2); set (p2 := TmVar 3).
      apply ND_ImpI; [unfold ce2, ca2; solve_wf |].
      set (D2 := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) ce2)
                        (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))
                                                (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))) ca2);
                  FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) ce2)
                               (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))) ca2))
                        (FmEq TyN1 (w2_len (alpha_red_at ca2 p2 (TmVar 0)))
                                   (TmMul (TmNat 6) (w2_len (eval_2csp4_at ce2 u2 (TmVar 0)))))]).
      assert (HD2 : Forall (wf_fm G2) D2) by (unfold D2, ce2, ca2, u2, p2; solve_del).
      assert (Hguard : muIPV_nd G2 D2
                         (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) ce2)
                                (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))
                                                        (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))) ca2)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      assert (Hr_c : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))))
        by (apply norm_rest_le_Cons_CSP_nd; [exact HD2 | solve_ht | solve_ht]).
      assert (HIH : muIPV_nd G2 D2
                      (FmEq TyN1 (w2_len (alpha_red_at ca2 p2 (TmVar 0)))
                                 (TmMul (TmNat 6) (w2_len (eval_2csp4_at ce2 u2 (TmVar 0)))))).
      { eapply ND_ImpE; [apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity] |].
        apply ND_AndI.
        - eapply ipv_sub_trans; [exact Hr_c | exact (ND_AndE1 _ _ _ _ _ _ Hguard)].
        - eapply ipv_sub_trans; [apply add_le_mono_nd; [exact Hr_c | exact Hr_c] | exact (ND_AndE2 _ _ _ _ _ _ Hguard)]. }
      pose proof (alpha_red_at_cons_nd G2 D2 ca2 p2 (TmVar 1) (TmVar 0) HD2
                    ltac:(unfold ca2; solve_ht) ltac:(unfold p2; solve_ht) ltac:(solve_ht) ltac:(solve_ht)
                    (ND_AndE2 _ _ _ _ _ _ Hguard)) as Ha_cons.
      pose proof (eval_2csp4_at_cons_nd G2 D2 ce2 u2 (TmVar 1) (TmVar 0) HD2
                    ltac:(unfold ce2; solve_ht) ltac:(unfold u2; solve_ht) ltac:(solve_ht) ltac:(solve_ht)
                    (ND_AndE1 _ _ _ _ _ _ Hguard)) as He_cons.
      assert (HL : muIPV_nd G2 D2
                     (FmEq TyN1 (w2_len (alpha_red_at ca2 p2 (TmCons TyCon2_4 (TmVar 1) (TmVar 0))))
                                (__iter_succ 6 (TmMul (TmNat 6) (w2_len (eval_2csp4_at ce2 u2 (TmVar 0))))))).
      { eapply ipv_eq_trans; [apply ipv_w2_len_cong, Ha_cons |].
        eapply ipv_eq_trans;
          [ apply w2_len_cons6_nd; [exact HD2 | unfold p2; solve_ht | unfold p2; solve_ht | unfold p2; solve_ht | unfold p2; solve_ht | unfold p2; solve_ht | unfold p2; solve_ht | unfold ca2, p2; solve_ht]
          | apply ipv_iter_succ_cong, HIH ]. }
      set (Lr := w2_len (eval_2csp4_at ce2 u2 (TmVar 0))).
      assert (HLr : has_type G2 Lr TyN1) by (unfold Lr, ce2, u2; solve_ht).
      pose proof (ipv_inst2 G2 D2 TyN1 TyN1 (TmNat 6) Lr _ HD2 ltac:(solve_ht) HLr mul_succ_r_prv) as Hms;
        simp_sub_in Hms.
      assert (HR : muIPV_nd G2 D2
                     (FmEq TyN1 (TmMul (TmNat 6) (w2_len (eval_2csp4_at ce2 u2 (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))))
                                (__iter_succ 6 (TmMul (TmNat 6) Lr)))).
      { eapply ipv_eq_trans;
          [ apply ipv_mul_cong;
              [ apply ND_EqI; [exact HD2 | solve_ht]
              | eapply ipv_eq_trans; [apply ipv_w2_len_cong, He_cons | apply w2_len_cons_nd; [exact HD2 | unfold u2; solve_ht | unfold ce2, u2; solve_ht]] ]
          | eapply ipv_eq_trans; [exact Hms | apply add_TmNat_l_nd; [exact HD2 | solve_ht]] ]. }
      eapply ipv_eq_trans; [exact HL | apply ipv_eq_sym, HR]. }
  unfold P in Hind; simp_sub_in Hind.
  eapply ND_ImpE; [exact Hind |].
  apply ND_AndI; (apply sub_refl_nd; [reflexivity | constructor | unfold cap_e, cap_a, phi_tm; solve_ht]).
Qed.

Theorem alpha_red_complete :
  fp_prv __fp_ipv [TyAssign4; TyProofWH; TyCSP2_4]
    (FmImp (FmEq TyN1 (count_ff (eval_2csp4 (TmVar 0) (TmVar 2))) TmZeroN1)
      (FmImp (FmEq TyTwo (wh_consistent (TmVar 0) (TmVar 1) (TmVar 2)) TmTT)
        (FmEq TyN1 (count_ff (alpha_red (TmVar 1) (TmVar 2))) TmZeroN1))).
Proof.
  apply ipv_to_prv.
  set (G := [TyAssign4; TyProofWH; TyCSP2_4]).
  set (u := TmVar 0); set (p := TmVar 1); set (phi_tm := TmVar 2).
  set (cap_e := TmNorm phi_tm).
  set (cap_a := TmAdd (TmNorm phi_tm) (TmNorm phi_tm)).
  change (alpha_red p phi_tm) with (alpha_red_at cap_a p phi_tm).
  change (eval_2csp4 u phi_tm) with (eval_2csp4_at cap_e u phi_tm).
  set (P := FmImp
              (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift cap_e))
                     (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))) (tm_shift cap_a)))
              (FmImp (FmEq TyN1 (count_ff (eval_2csp4_at (tm_shift cap_e) (tm_shift u) (TmVar 0))) TmZeroN1)
                (FmImp (FmEq TyTwo (wh_consistent (tm_shift u) (tm_shift p) (TmVar 0)) TmTT)
                  (FmEq TyN1 (count_ff (alpha_red_at (tm_shift cap_a) (tm_shift p) (TmVar 0))) TmZeroN1)))).
  assert (Hind : muIPV_nd G [] (fm_subst0 phi_tm P)).
  { apply (list_ind_on_nd G [] TyCon2_4 phi_tm P eq_refl (Forall_nil _)
             ltac:(unfold phi_tm; solve_ht) ltac:(unfold P, cap_a, cap_e, u, p, phi_tm; solve_wf) ltac:(unfold P; solve_d0)).
    - unfold P, cap_a, cap_e, u, p, phi_tm; simp_sub.
      apply ND_ImpI; [solve_wf |]; apply ND_ImpI; [solve_wf |]; apply ND_ImpI; [solve_wf |].
      eapply ipv_eq_trans;
        [ apply ipv_count_ff_cong, alpha_red_at_nil_gen_nd; [solve_del | solve_ht | solve_ht]
        | apply count_ff_nil_nd; [reflexivity | solve_del] ].
    - unfold P, cap_a, cap_e, u, p, phi_tm; simp_sub.
      set (G2 := TyCSP2_4 :: TyCon2_4 :: G); assert (Hctx2 : wf_ctx G2 = true) by reflexivity.
      set (ce2 := TmNorm (TmVar 4)); set (ca2 := TmAdd (TmNorm (TmVar 4)) (TmNorm (TmVar 4))).
      set (u2 := TmVar 2); set (p2 := TmVar 3).
      apply ND_ImpI; [unfold ce2, ca2; solve_wf |].
      apply ND_ImpI; [unfold ce2, u2; solve_wf |].
      apply ND_ImpI; [unfold u2, p2; solve_wf |].
      set (D2 := [FmEq TyTwo (wh_consistent u2 p2 (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) TmTT;
                  FmEq TyN1 (count_ff (eval_2csp4_at ce2 u2 (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))) TmZeroN1;
                  FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) ce2)
                        (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))
                                                (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))) ca2);
                  FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) ce2)
                               (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))) ca2))
                    (FmImp (FmEq TyN1 (count_ff (eval_2csp4_at ce2 u2 (TmVar 0))) TmZeroN1)
                      (FmImp (FmEq TyTwo (wh_consistent u2 p2 (TmVar 0)) TmTT)
                        (FmEq TyN1 (count_ff (alpha_red_at ca2 p2 (TmVar 0))) TmZeroN1)))]).
      assert (HD2 : Forall (wf_fm G2) D2) by (unfold D2, ce2, ca2, u2, p2; solve_del).
      assert (Hwh_c : muIPV_nd G2 D2 (FmEq TyTwo (wh_consistent u2 p2 (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) TmTT))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      assert (Hev_c : muIPV_nd G2 D2 (FmEq TyN1 (count_ff (eval_2csp4_at ce2 u2 (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))) TmZeroN1))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]).
      assert (Hguard : muIPV_nd G2 D2
                         (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) ce2)
                                (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))
                                                        (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))) ca2)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; left; reflexivity]).
      pose proof (eval_2csp4_at_cons_nd G2 D2 ce2 u2 (TmVar 1) (TmVar 0) HD2
                    ltac:(unfold ce2; solve_ht) ltac:(unfold u2; solve_ht) ltac:(solve_ht) ltac:(solve_ht)
                    (ND_AndE1 _ _ _ _ _ _ Hguard)) as He_cons.
      assert (Hev_unfold : muIPV_nd G2 D2
                (FmEq TyN1
                  (count_ff
                    (TmCons TyTwo
                      (__eval_con2_4_vals (__sym4_nth u2 (TmFst (TmFst (TmVar 1))))
                                          (__sym4_nth u2 (TmSnd (TmFst (TmVar 1))))
                                          (TmSnd (TmVar 1)))
                      (eval_2csp4_at ce2 u2 (TmVar 0))))
                  TmZeroN1))
        by (eapply ipv_eq_trans; [apply ipv_eq_sym, ipv_count_ff_cong, He_cons | exact Hev_c]).
      pose proof (count_ff_cons_eq_zero_1_nd G2 D2 _ _ ltac:(unfold u2; solve_ht) ltac:(unfold ce2, u2; solve_ht) Hev_unfold) as Hb_ev.
      pose proof (count_ff_cons_eq_zero_2_nd G2 D2 _ _ ltac:(unfold u2; solve_ht) ltac:(unfold ce2, u2; solve_ht) Hev_unfold) as Hrest_ev0.
      assert (Hwh_unfold : muIPV_nd G2 D2
                (FmEq TyTwo
                  (__band
                    (__band (__wh4_eq (__wh4_nth p2 (TmFst (TmFst (TmVar 1))))
                                      (__wh_encode (__sym4_nth u2 (TmFst (TmFst (TmVar 1))))))
                            (__wh4_eq (__wh4_nth p2 (TmSnd (TmFst (TmVar 1))))
                                      (__wh_encode (__sym4_nth u2 (TmSnd (TmFst (TmVar 1)))))))
                    (wh_consistent u2 p2 (TmVar 0)))
                  TmTT))
        by (eapply ipv_eq_trans;
              [ apply ipv_eq_sym, wh_consistent_cons_nd; [exact HD2 | unfold u2; solve_ht | unfold p2; solve_ht | solve_ht | solve_ht]
              | exact Hwh_c ]).
      pose proof (band_eq_tt_1_nd G2 D2 _ _ ltac:(unfold u2, p2; solve_ht) ltac:(unfold u2, p2; solve_ht) Hwh_unfold) as Hwh_ij.
      pose proof (band_eq_tt_2_nd G2 D2 _ _ ltac:(unfold u2, p2; solve_ht) ltac:(unfold u2, p2; solve_ht) Hwh_unfold) as Hwh_rest.
      pose proof (wh4_eq_eq_nd G2 D2 _ _ ltac:(unfold p2; solve_ht) ltac:(unfold u2; solve_ht)
                    (band_eq_tt_1_nd G2 D2 _ _ ltac:(unfold u2, p2; solve_ht) ltac:(unfold u2, p2; solve_ht) Hwh_ij)) as Hti.
      pose proof (wh4_eq_eq_nd G2 D2 _ _ ltac:(unfold p2; solve_ht) ltac:(unfold u2; solve_ht)
                    (band_eq_tt_2_nd G2 D2 _ _ ltac:(unfold u2, p2; solve_ht) ltac:(unfold u2, p2; solve_ht) Hwh_ij)) as Htj.
      assert (Hr_c : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))))
        by (apply norm_rest_le_Cons_CSP_nd; [exact HD2 | solve_ht | solve_ht]).
      assert (Hr0 : muIPV_nd G2 D2 (FmEq TyN1 (count_ff (alpha_red_at ca2 p2 (TmVar 0))) TmZeroN1)).
      { eapply ND_ImpE; [| exact Hwh_rest].
        eapply ND_ImpE; [| exact Hrest_ev0].
        eapply ND_ImpE; [apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; right; left; reflexivity] |].
        apply ND_AndI.
        - eapply ipv_sub_trans; [exact Hr_c | exact (ND_AndE1 _ _ _ _ _ _ Hguard)].
        - eapply ipv_sub_trans; [apply add_le_mono_nd; [exact Hr_c | exact Hr_c] | exact (ND_AndE2 _ _ _ _ _ _ Hguard)]. }
      pose proof (alpha_red_at_cons_nd G2 D2 ca2 p2 (TmVar 1) (TmVar 0) HD2
                    ltac:(unfold ca2; solve_ht) ltac:(unfold p2; solve_ht) ltac:(solve_ht) ltac:(solve_ht)
                    (ND_AndE2 _ _ _ _ _ _ Hguard)) as Ha_cons.
      eapply ipv_eq_trans; [apply ipv_count_ff_cong, Ha_cons |].
      exact (gadget_complete_6_nd G2 D2 u2 p2 (TmVar 1) (alpha_red_at ca2 p2 (TmVar 0))
               HD2 ltac:(unfold u2; solve_ht) ltac:(unfold p2; solve_ht) ltac:(solve_ht) ltac:(unfold ca2, p2; solve_ht)
               Hb_ev Hti Htj Hr0). }
  unfold P in Hind; simp_sub_in Hind.
  eapply ND_ImpE; [exact Hind |].
  apply ND_AndI; (apply sub_refl_nd; [reflexivity | constructor | unfold cap_e, cap_a, phi_tm; solve_ht]).
Qed.

Theorem alpha_red_unsat_le :
  fp_prv __fp_ipv [TyProofWH; TyCSP2_4]
    (FmSub TyN1 TyN1
      (count_ff (eval_2csp4_dec (TmVar 0) (TmVar 1)))
      (count_ff (alpha_red (TmVar 0) (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyProofWH; TyCSP2_4]).
  set (p := TmVar 0); set (phi_tm := TmVar 1).
  set (cap_e := TmNorm phi_tm).
  set (cap_a := TmAdd (TmNorm phi_tm) (TmNorm phi_tm)).
  change (alpha_red p phi_tm) with (alpha_red_at cap_a p phi_tm).
  change (eval_2csp4_dec p phi_tm) with (eval_2csp4_dec_at cap_e p phi_tm).
  set (P := FmImp
              (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift cap_e))
                     (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))) (tm_shift cap_a)))
              (FmSub TyN1 TyN1
                (count_ff (eval_2csp4_dec_at (tm_shift cap_e) (tm_shift p) (TmVar 0)))
                (count_ff (alpha_red_at (tm_shift cap_a) (tm_shift p) (TmVar 0))))).
  assert (Hind : muIPV_nd G [] (fm_subst0 phi_tm P)).
  { apply (list_ind_on_nd G [] TyCon2_4 phi_tm P eq_refl (Forall_nil _)
             ltac:(unfold phi_tm; solve_ht) ltac:(unfold P, cap_a, cap_e, p, phi_tm; solve_wf) ltac:(unfold P; solve_d0)).
    - unfold P, cap_a, cap_e, p, phi_tm; simp_sub.
      apply ND_ImpI; [solve_wf |].
      eapply ipv_sub_eq_l;
        [ apply ipv_eq_sym, ipv_count_ff_cong, eval_2csp4_dec_at_nil_nd; [solve_del | solve_ht | solve_ht] |].
      eapply ipv_sub_eq_r;
        [ apply ipv_eq_sym, ipv_count_ff_cong, alpha_red_at_nil_gen_nd; [solve_del | solve_ht | solve_ht] |].
      apply sub_refl_nd; [reflexivity | solve_del | solve_ht].
    - unfold P, cap_a, cap_e, p, phi_tm; simp_sub.
      set (G2 := TyCSP2_4 :: TyCon2_4 :: G); assert (Hctx2 : wf_ctx G2 = true) by reflexivity.
      set (ce2 := TmNorm (TmVar 3)); set (ca2 := TmAdd (TmNorm (TmVar 3)) (TmNorm (TmVar 3))).
      set (p2 := TmVar 2).
      apply ND_ImpI; [unfold ce2, ca2; solve_wf |].
      set (D2 := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) ce2)
                        (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))
                                                (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))) ca2);
                  FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) ce2)
                               (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 0))) ca2))
                        (FmSub TyN1 TyN1
                          (count_ff (eval_2csp4_dec_at ce2 p2 (TmVar 0)))
                          (count_ff (alpha_red_at ca2 p2 (TmVar 0))))]).
      assert (HD2 : Forall (wf_fm G2) D2) by (unfold D2, ce2, ca2, p2; solve_del).
      assert (Hguard : muIPV_nd G2 D2
                         (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0))) ce2)
                                (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))
                                                        (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))) ca2)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      assert (Hr_c : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyCon2_4 (TmVar 1) (TmVar 0)))))
        by (apply norm_rest_le_Cons_CSP_nd; [exact HD2 | solve_ht | solve_ht]).
      assert (HIH : muIPV_nd G2 D2
                      (FmSub TyN1 TyN1
                        (count_ff (eval_2csp4_dec_at ce2 p2 (TmVar 0)))
                        (count_ff (alpha_red_at ca2 p2 (TmVar 0))))).
      { eapply ND_ImpE; [apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity] |].
        apply ND_AndI.
        - eapply ipv_sub_trans; [exact Hr_c | exact (ND_AndE1 _ _ _ _ _ _ Hguard)].
        - eapply ipv_sub_trans; [apply add_le_mono_nd; [exact Hr_c | exact Hr_c] | exact (ND_AndE2 _ _ _ _ _ _ Hguard)]. }
      pose proof (eval_2csp4_dec_at_cons_nd G2 D2 ce2 p2 (TmVar 1) (TmVar 0) HD2
                    ltac:(unfold ce2; solve_ht) ltac:(unfold p2; solve_ht) ltac:(solve_ht) ltac:(solve_ht)
                    (ND_AndE1 _ _ _ _ _ _ Hguard)) as Hd_cons.
      pose proof (alpha_red_at_cons_nd G2 D2 ca2 p2 (TmVar 1) (TmVar 0) HD2
                    ltac:(unfold ca2; solve_ht) ltac:(unfold p2; solve_ht) ltac:(solve_ht) ltac:(solve_ht)
                    (ND_AndE2 _ _ _ _ _ _ Hguard)) as Ha_cons.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym, ipv_count_ff_cong, Hd_cons |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym, ipv_count_ff_cong, Ha_cons |].
      apply gadget_unsat_6_nd;
        [exact HD2 | unfold p2; solve_ht | solve_ht | unfold ce2, p2; solve_ht | unfold ca2, p2; solve_ht | exact HIH]. }
  unfold P in Hind; simp_sub_in Hind.
  eapply ND_ImpE; [exact Hind |].
  apply ND_AndI; (apply sub_refl_nd; [reflexivity | constructor | unfold cap_e, cap_a, phi_tm; solve_ht]).
Qed.

Local Opaque alpha_red eval_2csp4 eval_2csp4_dec.

Theorem alpha_red_gap_preserve :
  fp_prv __fp_ipv [TyN1; TyN1; TyAssign4; TyProofWH; TyCSP2_4]
    (FmImp
      (FmSub TyN1 TyN1
        (TmMul (TmVar 0) (w2_len (eval_2csp4 (TmVar 2) (TmVar 4))))
        (TmMul (TmVar 1) (count_ff (eval_2csp4_dec (TmVar 3) (TmVar 4)))))
      (FmSub TyN1 TyN1
        (TmMul (TmVar 0) (w2_len (alpha_red (TmVar 3) (TmVar 4))))
        (TmMul (TmMul (TmNat 6) (TmVar 1)) (count_ff (alpha_red (TmVar 3) (TmVar 4)))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyAssign4; TyProofWH; TyCSP2_4]).
  set (a := TmVar 0); set (b := TmVar 1); set (u := TmVar 2); set (p := TmVar 3); set (phi_tm := TmVar 4).
  set (L0 := w2_len (eval_2csp4 u phi_tm)).
  set (L1 := w2_len (alpha_red p phi_tm)).
  set (F0 := count_ff (eval_2csp4_dec p phi_tm)).
  set (F1 := count_ff (alpha_red p phi_tm)).
  assert (Ha : has_type G a TyN1) by (unfold a; solve_ht).
  assert (Hb : has_type G b TyN1) by (unfold b; solve_ht).
  assert (Hu : has_type G u TyAssign4) by (unfold u; solve_ht).
  assert (Hp : has_type G p TyProofWH) by (unfold p; solve_ht).
  assert (Hphi : has_type G phi_tm TyCSP2_4) by (unfold phi_tm; solve_ht).
  assert (HL0 : has_type G L0 TyN1) by (unfold L0; solve_ht).
  assert (HL1 : has_type G L1 TyN1) by (unfold L1; solve_ht).
  assert (HF0 : has_type G F0 TyN1) by (unfold F0; solve_ht).
  assert (HF1 : has_type G F1 TyN1) by (unfold F1; solve_ht).
  apply ND_ImpI; [unfold a, b, L0, F0; solve_wf |].
  set (D := [FmSub TyN1 TyN1 (TmMul a L0) (TmMul b F0)]).
  assert (HD : Forall (wf_fm G) D) by (unfold D; solve_del).
  assert (Hgap : muIPV_nd G D (FmSub TyN1 TyN1 (TmMul a L0) (TmMul b F0)))
    by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
  pose proof (ipv_inst3 G D TyAssign4 TyProofWH TyCSP2_4 u p phi_tm _ HD Hu Hp Hphi alpha_red_count) as Hcnt;
    simp_sub_in Hcnt; fold L1 in Hcnt; fold L0 in Hcnt.
  pose proof (ipv_inst2 G D TyProofWH TyCSP2_4 p phi_tm _ HD Hp Hphi alpha_red_unsat_le) as Hunsat;
    simp_sub_in Hunsat; fold F0 in Hunsat; fold F1 in Hunsat.
  pose proof (ipv_inst3 G D TyN1 TyN1 TyN1 a (TmNat 6) L0 _ HD Ha ltac:(solve_ht) HL0 mul_assoc_prv) as Ha1;
    simp_sub_in Ha1.
  pose proof (ipv_inst2 G D TyN1 TyN1 a (TmNat 6) _ HD Ha ltac:(solve_ht) mul_comm_prv) as Hmc;
    simp_sub_in Hmc.
  pose proof (ipv_inst3 G D TyN1 TyN1 TyN1 (TmNat 6) a L0 _ HD ltac:(solve_ht) Ha HL0 mul_assoc_prv) as Ha2;
    simp_sub_in Ha2.
  assert (Heq_L : muIPV_nd G D (FmEq TyN1 (TmMul a L1) (TmMul (TmNat 6) (TmMul a L0)))).
  { eapply ipv_eq_trans; [apply ipv_mul_cong; [apply ND_EqI; [exact HD | exact Ha] | exact Hcnt] |].
    eapply ipv_eq_trans; [apply ipv_eq_sym, Ha1 |].
    eapply ipv_eq_trans; [apply ipv_mul_cong; [exact Hmc | apply ND_EqI; [exact HD | exact HL0]] | exact Ha2]. }
  pose proof (ipv_inst3 G D TyN1 TyN1 TyN1 (TmNat 6) (TmMul a L0) (TmMul b F0) _ HD ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) mul_le_mono_l_prv) as Hmono1;
    simp_sub_in Hmono1.
  assert (Hle1 : muIPV_nd G D (FmSub TyN1 TyN1 (TmMul (TmNat 6) (TmMul a L0)) (TmMul (TmNat 6) (TmMul b F0))))
    by (eapply ND_ImpE; [exact Hmono1 | exact Hgap]).
  pose proof (ipv_inst3 G D TyN1 TyN1 TyN1 (TmNat 6) b F0 _ HD ltac:(solve_ht) Hb HF0 mul_assoc_prv) as Ha3;
    simp_sub_in Ha3.
  pose proof (ipv_inst3 G D TyN1 TyN1 TyN1 (TmMul (TmNat 6) b) F0 F1 _ HD ltac:(solve_ht) HF0 HF1 mul_le_mono_l_prv) as Hmono2;
    simp_sub_in Hmono2.
  assert (Hle2 : muIPV_nd G D (FmSub TyN1 TyN1 (TmMul (TmMul (TmNat 6) b) F0) (TmMul (TmMul (TmNat 6) b) F1)))
    by (eapply ND_ImpE; [exact Hmono2 | exact Hunsat]).
  eapply ipv_sub_eq_l; [apply ipv_eq_sym, Heq_L |].
  eapply ipv_sub_trans; [exact Hle1 |].
  eapply ipv_sub_eq_l; [exact Ha3 | exact Hle2].
Qed.

Global Transparent __bnot __band __bor __bxor __beq
                   __list_head __list_tail __list_drop __list_nth __w2_nth
                   __sym4_nth __wh4_nth __wh_encode __wh_decode __wh_is_linear
                   __wh4_eq __eval_con2_4_vals
                   __chk_blr0_i __chk_blr1_i __chk_blr0_j __chk_blr1_j __chk_xor_e1 __chk_xor_e12
                   w2_len __count_ff_at count_ff
                   eval_2csp4_at eval_2csp4 eval_2csp4_dec_at eval_2csp4_dec
                   alpha_red_at alpha_red wh_consistent.
