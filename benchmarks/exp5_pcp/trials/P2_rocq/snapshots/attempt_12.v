From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

(* ========================================================================= *)
(* 1. Fixed Footprints, Helpers, Sorts, and Macros from Specification        *)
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

Definition TyLit : ty := TyProd TyN1 TyTwo.
Definition TyClause3 : ty := TyProd TyLit (TyProd TyLit TyLit).
Definition TyIClause3 : ty := TyProd TyN1 TyClause3.
Definition TyCNF3 : ty := TyList TyIClause3.
Definition TySym8 : ty := TyProd TyTwo (TyProd TyTwo TyTwo).
Definition TySuperAssign : ty := TyList TySym8.

Definition __sym8_nth (y idx : tm) : tm :=
  __list_nth TySym8 (TmPair TmFF (TmPair TmFF TmFF)) y idx.
Definition __sym8_eq (a b : tm) : tm :=
  __band (__beq (TmFst a) (TmFst b))
    (__band (__beq (TmFst (TmSnd a)) (TmFst (TmSnd b)))
            (__beq (TmSnd (TmSnd a)) (TmSnd (TmSnd b)))).
Definition __eval_clause_bits (signs vals : tm) : tm :=
  __bor (__beq (TmFst vals) (TmFst signs))
    (__bor (__beq (TmFst (TmSnd vals)) (TmFst (TmSnd signs)))
           (__beq (TmSnd (TmSnd vals)) (TmSnd (TmSnd signs)))).
Definition __clause_signs (c : tm) : tm :=
  TmPair (TmSnd (TmFst c)) (TmPair (TmSnd (TmFst (TmSnd c))) (TmSnd (TmSnd (TmSnd c)))).
Definition __clause_tuple (u c : tm) : tm :=
  TmPair (__w2_nth u (TmFst (TmFst c)))
    (TmPair (__w2_nth u (TmFst (TmFst (TmSnd c)))) (__w2_nth u (TmFst (TmSnd (TmSnd c))))).
Definition __eval_clause3 (u c : tm) : tm :=
  __eval_clause_bits (__clause_signs c) (__clause_tuple u c).
Definition __eval_con1 (u y ic : tm) : tm :=
  __band (__eval_clause_bits (__clause_signs (TmSnd ic)) (__sym8_nth y (TmFst ic)))
         (__beq (TmFst (__sym8_nth y (TmFst ic))) (__w2_nth u (TmFst (TmFst (TmSnd ic))))).
Definition __eval_con2 (u y ic : tm) : tm :=
  __band (__eval_clause_bits (__clause_signs (TmSnd ic)) (__sym8_nth y (TmFst ic)))
         (__beq (TmFst (TmSnd (__sym8_nth y (TmFst ic)))) (__w2_nth u (TmFst (TmFst (TmSnd (TmSnd ic)))))).
Definition __eval_con3 (u y ic : tm) : tm :=
  __band (__eval_clause_bits (__clause_signs (TmSnd ic)) (__sym8_nth y (TmFst ic)))
         (__beq (TmSnd (TmSnd (__sym8_nth y (TmFst ic)))) (__w2_nth u (TmFst (TmSnd (TmSnd (TmSnd ic)))))).

Definition eval_3cnf_at (cap u phi : tm) : tm :=
  TmIter (FList TyIClause3) TyW2 phi
    (TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo (__eval_clause3 (tm_shift (tm_shift u)) (TmSnd (TmFst (TmVar 0)))) (TmSnd (TmVar 0))))
    cap.
Definition eval_3cnf (u phi : tm) : tm := eval_3cnf_at (TmNorm phi) u phi.

Definition arity_red_at (cap u y phi : tm) : tm :=
  TmIter (FList TyIClause3) TyW2 phi
    (TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo (__eval_con1 (tm_shift (tm_shift u)) (tm_shift (tm_shift y)) (TmFst (TmVar 0)))
        (TmCons TyTwo (__eval_con2 (tm_shift (tm_shift u)) (tm_shift (tm_shift y)) (TmFst (TmVar 0)))
          (TmCons TyTwo (__eval_con3 (tm_shift (tm_shift u)) (tm_shift (tm_shift y)) (TmFst (TmVar 0)))
            (TmSnd (TmVar 0))))))
    cap.
Definition arity_red (u y phi : tm) : tm := arity_red_at (TmNorm phi) u y phi.

Definition super_consistent (u y phi : tm) : tm :=
  TmIter (FList TyIClause3) TyTwo phi
    (TmCase (TmVar 0) TmTT
      (__band (__sym8_eq (__sym8_nth (tm_shift (tm_shift y)) (TmFst (TmFst (TmVar 0))))
                         (__clause_tuple (tm_shift (tm_shift u)) (TmSnd (TmFst (TmVar 0)))))
              (TmSnd (TmVar 0))))
    TmTT.

(* Exported word-length and false-bit counter macros *)

Definition w2_len (w : tm) : tm := TmListLen TyTwo w.

Definition count_ff_K : tm :=
  TmCase (TmVar 0) (TmSucc (TmVar 2)) (TmVar 2).

Definition count_ff_step : tm :=
  TmCase (TmVar 0) TmZeroN1
    (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))).

Definition count_ff_b (b w : tm) : tm :=
  TmIter (FList TyTwo) TyN1 w count_ff_step b.

Definition count_ff (w : tm) : tm :=
  count_ff_b w w.

Local Lemma w2_len_subst_comm : forall sub w,
  tm_subst sub (w2_len w) = w2_len (tm_subst sub w).
Proof. intros; reflexivity. Qed.

Local Lemma count_ff_subst_comm : forall sub w,
  tm_subst sub (count_ff w) = count_ff (tm_subst sub w).
Proof. intros; reflexivity. Qed.

(* ========================================================================= *)
(* 2. Term Typing Lemmas                                                     *)
(* ========================================================================= *)

Local Lemma has_type_FF : forall G,
  wf_ctx G = true -> has_type G TmFF TyTwo.
Proof.
  intros G Hctx; apply T_Inl; [reflexivity | apply T_Unit; exact Hctx].
Qed.

Local Lemma has_type_TT : forall G,
  wf_ctx G = true -> has_type G TmTT TyTwo.
Proof.
  intros G Hctx; apply T_Inr; [reflexivity | apply T_Unit; exact Hctx].
Qed.

Local Lemma has_type_Nat : forall k G,
  wf_ctx G = true -> has_type G (TmNat k) TyN1.
Proof.
  induction k as [|k IH]; intros G Hctx; simpl.
  - apply has_type_ZeroN1; exact Hctx.
  - apply has_type_Succ, IH; exact Hctx.
Qed.

Local Lemma has_type_bnot : forall G x,
  has_type G x TyTwo -> has_type G (__bnot x) TyTwo.
Proof.
  intros G x Hx; pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  unfold __bnot; apply T_Case with (sigma := TyOne) (tau := TyOne);
    [ exact Hx
    | apply has_type_TT, wf_ctx_cons; [reflexivity | exact Hctx]
    | apply has_type_FF, wf_ctx_cons; [reflexivity | exact Hctx] ].
Qed.

Local Lemma has_type_band : forall G a b,
  has_type G a TyTwo -> has_type G b TyTwo -> has_type G (__band a b) TyTwo.
Proof.
  intros G a b Ha Hb; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  unfold __band; apply T_Case with (sigma := TyOne) (tau := TyOne);
    [ exact Ha
    | apply has_type_FF, wf_ctx_cons; [reflexivity | exact Hctx]
    | apply has_type_weaken; [reflexivity | exact Hb] ].
Qed.

Local Lemma has_type_bor : forall G a b,
  has_type G a TyTwo -> has_type G b TyTwo -> has_type G (__bor a b) TyTwo.
Proof.
  intros G a b Ha Hb; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  unfold __bor; apply T_Case with (sigma := TyOne) (tau := TyOne);
    [ exact Ha
    | apply has_type_weaken; [reflexivity | exact Hb]
    | apply has_type_TT, wf_ctx_cons; [reflexivity | exact Hctx] ].
Qed.

Local Lemma has_type_beq : forall G a b,
  has_type G a TyTwo -> has_type G b TyTwo -> has_type G (__beq a b) TyTwo.
Proof.
  intros G a b Ha Hb.
  unfold __beq; apply T_Case with (sigma := TyOne) (tau := TyOne);
    [ exact Ha
    | apply has_type_weaken; [reflexivity | apply has_type_bnot; exact Hb]
    | apply has_type_weaken; [reflexivity | exact Hb] ].
Qed.

Local Lemma has_type_list_head : forall G elt dflt xs,
  has_type G dflt elt ->
  has_type G xs (TyList elt) ->
  has_type G (__list_head elt dflt xs) elt.
Proof.
  intros G elt dflt xs Hd Hxs.
  pose proof (has_type_wf_ctx _ _ _ Hd) as Hctx.
  pose proof (has_type_closed _ _ _ Hd) as Helt.
  pose proof (is_closed_TyList elt Helt) as HcL.
  pose proof (is_closed_Prod elt (TyList elt) Helt HcL) as HcP.
  unfold __list_head; apply T_Case with (sigma := TyOne) (tau := TyProd elt (TyList elt)).
  - rewrite <- unfold_mu_FList; apply T_Out; exact Hxs.
  - apply has_type_weaken; [reflexivity | exact Hd].
  - eapply T_Fst; apply T_Var; [apply wf_ctx_cons; [exact HcP | exact Hctx] | reflexivity].
Qed.

Local Lemma has_type_list_tail : forall G elt xs,
  has_type G xs (TyList elt) ->
  has_type G (__list_tail elt xs) (TyList elt).
Proof.
  intros G elt xs Hxs.
  pose proof (has_type_wf_ctx _ _ _ Hxs) as Hctx.
  pose proof (has_type_closed _ _ _ Hxs) as HcL.
  pose proof (is_closed_of_TyList elt HcL) as Helt.
  pose proof (is_closed_Prod elt (TyList elt) Helt HcL) as HcP.
  unfold __list_tail; apply T_Case with (sigma := TyOne) (tau := TyProd elt (TyList elt)).
  - rewrite <- unfold_mu_FList; apply T_Out; exact Hxs.
  - apply has_type_Nil; [exact Helt | apply wf_ctx_cons; [reflexivity | exact Hctx]].
  - eapply T_Snd; apply T_Var; [apply wf_ctx_cons; [exact HcP | exact Hctx] | reflexivity].
Qed.

Local Lemma has_type_list_drop : forall G elt xs k,
  has_type G xs (TyList elt) ->
  has_type G k TyN1 ->
  has_type G (__list_drop elt xs k) (TyList elt).
Proof.
  intros G elt xs k Hxs Hk.
  pose proof (has_type_wf_ctx _ _ _ Hxs) as Hctx.
  pose proof (has_type_closed _ _ _ Hxs) as HcL.
  pose proof (is_closed_Sum TyOne (TyList elt) eq_refl HcL) as HcS.
  unfold __list_drop; eapply T_Iter; [exact HcL | exact Hk | | exact Hxs].
  change (ty_subst0 (TyList elt) FN1) with (TySum TyOne (TyList elt)).
  apply T_Case with (sigma := TyOne) (tau := TyList elt).
  - apply T_Var; [apply wf_ctx_cons; [exact HcS | exact Hctx] | reflexivity].
  - apply has_type_weaken; [reflexivity | apply has_type_weaken; [exact HcS | exact Hxs]].
  - apply has_type_list_tail, T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
Qed.

Local Lemma has_type_list_nth : forall G elt dflt xs idx,
  has_type G dflt elt ->
  has_type G xs (TyList elt) ->
  has_type G idx TyN1 ->
  has_type G (__list_nth elt dflt xs idx) elt.
Proof.
  intros G elt dflt xs idx Hd Hxs Hidx.
  unfold __list_nth; apply has_type_list_head; [exact Hd | apply has_type_list_drop; auto].
Qed.

Local Lemma has_type_w2_nth : forall G w idx,
  has_type G w TyW2 ->
  has_type G idx TyN1 ->
  has_type G (__w2_nth w idx) TyTwo.
Proof.
  intros G w idx Hw Hidx.
  unfold __w2_nth; apply has_type_list_nth;
    [apply has_type_FF; eapply has_type_wf_ctx; exact Hw | exact Hw | exact Hidx].
Qed.

Local Lemma has_type_sym8_nth : forall G y idx,
  has_type G y TySuperAssign ->
  has_type G idx TyN1 ->
  has_type G (__sym8_nth y idx) TySym8.
Proof.
  intros G y idx Hy Hidx.
  pose proof (has_type_wf_ctx _ _ _ Hy) as Hctx.
  unfold __sym8_nth; apply has_type_list_nth; [| exact Hy | exact Hidx].
  repeat (apply T_Pair || (apply has_type_FF; exact Hctx)).
Qed.

Local Lemma has_type_sym8_eq : forall G a b,
  has_type G a TySym8 ->
  has_type G b TySym8 ->
  has_type G (__sym8_eq a b) TyTwo.
Proof.
  intros G a b Ha Hb.
  unfold __sym8_eq.
  apply has_type_band.
  - apply has_type_beq; [eapply T_Fst; exact Ha | eapply T_Fst; exact Hb].
  - apply has_type_band.
    + apply has_type_beq; [eapply T_Fst, T_Snd; exact Ha | eapply T_Fst, T_Snd; exact Hb].
    + apply has_type_beq; [eapply T_Snd, T_Snd; exact Ha | eapply T_Snd, T_Snd; exact Hb].
Qed.

Local Lemma has_type_eval_clause_bits : forall G signs vals,
  has_type G signs TySym8 ->
  has_type G vals TySym8 ->
  has_type G (__eval_clause_bits signs vals) TyTwo.
Proof.
  intros G signs vals Hs Hv.
  unfold __eval_clause_bits.
  apply has_type_bor.
  - apply has_type_beq; [eapply T_Fst; exact Hv | eapply T_Fst; exact Hs].
  - apply has_type_bor.
    + apply has_type_beq; [eapply T_Fst, T_Snd; exact Hv | eapply T_Fst, T_Snd; exact Hs].
    + apply has_type_beq; [eapply T_Snd, T_Snd; exact Hv | eapply T_Snd, T_Snd; exact Hs].
Qed.

Local Lemma has_type_clause_signs : forall G c,
  has_type G c TyClause3 ->
  has_type G (__clause_signs c) TySym8.
Proof.
  intros G c Hc.
  unfold __clause_signs.
  apply T_Pair; [eapply T_Snd, T_Fst; exact Hc |].
  apply T_Pair; [eapply T_Snd, T_Fst, T_Snd; exact Hc | eapply T_Snd, T_Snd, T_Snd; exact Hc].
Qed.

Local Lemma has_type_clause_tuple : forall G u c,
  has_type G u TyW2 ->
  has_type G c TyClause3 ->
  has_type G (__clause_tuple u c) TySym8.
Proof.
  intros G u c Hu Hc.
  unfold __clause_tuple.
  apply T_Pair; [apply has_type_w2_nth; [exact Hu | eapply T_Fst, T_Fst; exact Hc] |].
  apply T_Pair;
    [ apply has_type_w2_nth; [exact Hu | eapply T_Fst, T_Fst, T_Snd; exact Hc]
    | apply has_type_w2_nth; [exact Hu | eapply T_Fst, T_Snd, T_Snd; exact Hc] ].
Qed.

Local Lemma has_type_eval_clause3 : forall G u c,
  has_type G u TyW2 ->
  has_type G c TyClause3 ->
  has_type G (__eval_clause3 u c) TyTwo.
Proof.
  intros G u c Hu Hc.
  unfold __eval_clause3; apply has_type_eval_clause_bits;
    [apply has_type_clause_signs; exact Hc | apply has_type_clause_tuple; auto].
Qed.

Local Lemma has_type_eval_con1 : forall G u y ic,
  has_type G u TyW2 ->
  has_type G y TySuperAssign ->
  has_type G ic TyIClause3 ->
  has_type G (__eval_con1 u y ic) TyTwo.
Proof.
  intros G u y ic Hu Hy Hic.
  assert (Hidx : has_type G (TmFst ic) TyN1) by (eapply T_Fst; exact Hic).
  assert (Hc : has_type G (TmSnd ic) TyClause3) by (eapply T_Snd; exact Hic).
  assert (Hs : has_type G (__sym8_nth y (TmFst ic)) TySym8) by (apply has_type_sym8_nth; auto).
  unfold __eval_con1; apply has_type_band.
  - apply has_type_eval_clause_bits; [apply has_type_clause_signs; exact Hc | exact Hs].
  - apply has_type_beq; [eapply T_Fst; exact Hs | apply has_type_w2_nth; [exact Hu | eapply T_Fst, T_Fst; exact Hc]].
Qed.

Local Lemma has_type_eval_con2 : forall G u y ic,
  has_type G u TyW2 ->
  has_type G y TySuperAssign ->
  has_type G ic TyIClause3 ->
  has_type G (__eval_con2 u y ic) TyTwo.
Proof.
  intros G u y ic Hu Hy Hic.
  assert (Hidx : has_type G (TmFst ic) TyN1) by (eapply T_Fst; exact Hic).
  assert (Hc : has_type G (TmSnd ic) TyClause3) by (eapply T_Snd; exact Hic).
  assert (Hs : has_type G (__sym8_nth y (TmFst ic)) TySym8) by (apply has_type_sym8_nth; auto).
  unfold __eval_con2; apply has_type_band.
  - apply has_type_eval_clause_bits; [apply has_type_clause_signs; exact Hc | exact Hs].
  - apply has_type_beq; [eapply T_Fst, T_Snd; exact Hs | apply has_type_w2_nth; [exact Hu | eapply T_Fst, T_Fst, T_Snd; exact Hc]].
Qed.

Local Lemma has_type_eval_con3 : forall G u y ic,
  has_type G u TyW2 ->
  has_type G y TySuperAssign ->
  has_type G ic TyIClause3 ->
  has_type G (__eval_con3 u y ic) TyTwo.
Proof.
  intros G u y ic Hu Hy Hic.
  assert (Hidx : has_type G (TmFst ic) TyN1) by (eapply T_Fst; exact Hic).
  assert (Hc : has_type G (TmSnd ic) TyClause3) by (eapply T_Snd; exact Hic).
  assert (Hs : has_type G (__sym8_nth y (TmFst ic)) TySym8) by (apply has_type_sym8_nth; auto).
  unfold __eval_con3; apply has_type_band.
  - apply has_type_eval_clause_bits; [apply has_type_clause_signs; exact Hc | exact Hs].
  - apply has_type_beq; [eapply T_Snd, T_Snd; exact Hs | apply has_type_w2_nth; [exact Hu | eapply T_Fst, T_Snd, T_Snd; exact Hc]].
Qed.

Local Lemma has_type_eval_3cnf_at : forall G rho_b cap u phi,
  has_type G cap rho_b ->
  has_type G u TyW2 ->
  has_type G phi TyCNF3 ->
  has_type G (eval_3cnf_at cap u phi) TyW2.
Proof.
  intros G rho_b cap u phi Hcap Hu Hphi.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold eval_3cnf_at; eapply T_Iter; [reflexivity | exact Hphi | | exact Hcap].
  change (ty_subst0 TyW2 (FList TyIClause3)) with (TySum TyOne (TyProd TyIClause3 TyW2)).
  apply T_Case with (sigma := TyOne) (tau := TyProd TyIClause3 TyW2).
  - apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity].
  - apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx].
  - assert (Hctx2 : wf_ctx (TyProd TyIClause3 TyW2 :: TySum TyOne (TyProd TyIClause3 TyW2) :: G) = true)
      by (repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx).
    assert (Hp : has_type (TyProd TyIClause3 TyW2 :: TySum TyOne (TyProd TyIClause3 TyW2) :: G) (TmVar 0) (TyProd TyIClause3 TyW2))
      by (apply T_Var; [exact Hctx2 | reflexivity]).
    apply has_type_Cons.
    + apply has_type_eval_clause3.
      * apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hu]].
      * eapply T_Snd, T_Fst; exact Hp.
    + eapply T_Snd; exact Hp.
Qed.

Local Lemma has_type_eval_3cnf : forall G u phi,
  has_type G u TyW2 ->
  has_type G phi TyCNF3 ->
  has_type G (eval_3cnf u phi) TyW2.
Proof.
  intros G u phi Hu Hphi; unfold eval_3cnf.
  eapply has_type_eval_3cnf_at; [eapply T_Norm; exact Hphi | exact Hu | exact Hphi].
Qed.

Local Lemma has_type_arity_red_at : forall G rho_b cap u y phi,
  has_type G cap rho_b ->
  has_type G u TyW2 ->
  has_type G y TySuperAssign ->
  has_type G phi TyCNF3 ->
  has_type G (arity_red_at cap u y phi) TyW2.
Proof.
  intros G rho_b cap u y phi Hcap Hu Hy Hphi.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold arity_red_at; eapply T_Iter; [reflexivity | exact Hphi | | exact Hcap].
  change (ty_subst0 TyW2 (FList TyIClause3)) with (TySum TyOne (TyProd TyIClause3 TyW2)).
  apply T_Case with (sigma := TyOne) (tau := TyProd TyIClause3 TyW2).
  - apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity].
  - apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx].
  - set (G2 := TyProd TyIClause3 TyW2 :: TySum TyOne (TyProd TyIClause3 TyW2) :: G).
    assert (Hctx2 : wf_ctx G2 = true)
      by (unfold G2; repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx).
    assert (Hp : has_type G2 (TmVar 0) (TyProd TyIClause3 TyW2))
      by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hic : has_type G2 (TmFst (TmVar 0)) TyIClause3) by (eapply T_Fst; exact Hp).
    assert (Hu2 : has_type G2 (tm_shift (tm_shift u)) TyW2)
      by (apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hu]]).
    assert (Hy2 : has_type G2 (tm_shift (tm_shift y)) TySuperAssign)
      by (apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hy]]).
    apply has_type_Cons; [apply has_type_eval_con1; auto |].
    apply has_type_Cons; [apply has_type_eval_con2; auto |].
    apply has_type_Cons; [apply has_type_eval_con3; auto | eapply T_Snd; exact Hp].
Qed.

Local Lemma has_type_arity_red : forall G u y phi,
  has_type G u TyW2 ->
  has_type G y TySuperAssign ->
  has_type G phi TyCNF3 ->
  has_type G (arity_red u y phi) TyW2.
Proof.
  intros G u y phi Hu Hy Hphi; unfold arity_red.
  eapply has_type_arity_red_at; [eapply T_Norm; exact Hphi | exact Hu | exact Hy | exact Hphi].
Qed.

Local Lemma has_type_super_consistent : forall G u y phi,
  has_type G u TyW2 ->
  has_type G y TySuperAssign ->
  has_type G phi TyCNF3 ->
  has_type G (super_consistent u y phi) TyTwo.
Proof.
  intros G u y phi Hu Hy Hphi.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold super_consistent; eapply T_Iter; [reflexivity | exact Hphi | | apply has_type_TT; exact Hctx].
  change (ty_subst0 TyTwo (FList TyIClause3)) with (TySum TyOne (TyProd TyIClause3 TyTwo)).
  apply T_Case with (sigma := TyOne) (tau := TyProd TyIClause3 TyTwo).
  - apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity].
  - apply has_type_TT; repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx.
  - set (G2 := TyProd TyIClause3 TyTwo :: TySum TyOne (TyProd TyIClause3 TyTwo) :: G).
    assert (Hctx2 : wf_ctx G2 = true)
      by (unfold G2; repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx).
    assert (Hp : has_type G2 (TmVar 0) (TyProd TyIClause3 TyTwo))
      by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hic : has_type G2 (TmFst (TmVar 0)) TyIClause3) by (eapply T_Fst; exact Hp).
    apply has_type_band; [| eapply T_Snd; exact Hp].
    apply has_type_sym8_eq.
    + apply has_type_sym8_nth;
        [ apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hy]]
        | eapply T_Fst; exact Hic ].
    + apply has_type_clause_tuple;
        [ apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hu]]
        | eapply T_Snd; exact Hic ].
Qed.

Local Lemma has_type_w2_len : forall G w,
  has_type G w TyW2 ->
  has_type G (w2_len w) TyN1.
Proof.
  intros G w Hw; unfold w2_len; apply has_type_ListLen; exact Hw.
Qed.

Local Lemma has_type_count_ff_step : forall G,
  wf_ctx G = true ->
  has_type (ty_subst0 TyN1 (FList TyTwo) :: G) count_ff_step TyN1.
Proof.
  intros G Hctx.
  change (ty_subst0 TyN1 (FList TyTwo)) with (TySum TyOne (TyProd TyTwo TyN1)).
  unfold count_ff_step.
  apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyN1).
  - apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity].
  - apply has_type_ZeroN1; repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx.
  - assert (Hctx2 : wf_ctx (TyProd TyTwo TyN1 :: TySum TyOne (TyProd TyTwo TyN1) :: G) = true)
      by (repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx).
    apply T_Case with (sigma := TyOne) (tau := TyOne).
    + eapply T_Fst; apply T_Var; [exact Hctx2 | reflexivity].
    + apply has_type_Succ; eapply T_Snd; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx2] | reflexivity].
    + eapply T_Snd; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx2] | reflexivity].
Qed.

Local Lemma has_type_count_ff_b : forall G rho_b b w,
  has_type G b rho_b ->
  has_type G w TyW2 ->
  has_type G (count_ff_b b w) TyN1.
Proof.
  intros G rho_b b w Hb Hw.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  unfold count_ff_b; eapply T_Iter; [reflexivity | exact Hw | apply has_type_count_ff_step; exact Hctx | exact Hb].
Qed.

Local Lemma has_type_count_ff : forall G w,
  has_type G w TyW2 ->
  has_type G (count_ff w) TyN1.
Proof.
  intros G w Hw; unfold count_ff; eapply has_type_count_ff_b; eauto.
Qed.

(* ========================================================================= *)
(* 3. General ND Combinators, Congruence, and List Induction Wrapper         *)
(* ========================================================================= *)

Local Lemma ipv_inst4 : forall G Delta s0 s1 s2 s3 a0 a1 a2 a3 phi,
  Forall (wf_fm G) Delta ->
  has_type G a0 s0 ->
  has_type G a1 s1 ->
  has_type G a2 s2 ->
  has_type G a3 s3 ->
  muIPV_prv [s0; s1; s2; s3] phi ->
  muIPV_nd G Delta (fm_subst (scons a0 (scons a1 (scons a2 (scons a3 TmVar)))) phi).
Proof.
  intros G Delta s0 s1 s2 s3 a0 a1 a2 a3 phi HDel H0 H1 H2 H3 Hprv.
  pose proof (has_type_wf_ctx _ _ _ H0) as Hctx.
  apply prv_to_ipv; [exact HDel |].
  apply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) [s0; s1; s2; s3] G
           (scons a0 (scons a1 (scons a2 (scons a3 TmVar)))) phi Hprv Hctx).
  intros [| [| [| [| [|x]]]]] ty Hnth; simpl in Hnth; try discriminate;
    inversion Hnth; subst; assumption.
Qed.

Local Lemma ipv_inst5 : forall G Delta s0 s1 s2 s3 s4 a0 a1 a2 a3 a4 phi,
  Forall (wf_fm G) Delta ->
  has_type G a0 s0 ->
  has_type G a1 s1 ->
  has_type G a2 s2 ->
  has_type G a3 s3 ->
  has_type G a4 s4 ->
  muIPV_prv [s0; s1; s2; s3; s4] phi ->
  muIPV_nd G Delta (fm_subst (scons a0 (scons a1 (scons a2 (scons a3 (scons a4 TmVar))))) phi).
Proof.
  intros G Delta s0 s1 s2 s3 s4 a0 a1 a2 a3 a4 phi HDel H0 H1 H2 H3 H4 Hprv.
  pose proof (has_type_wf_ctx _ _ _ H0) as Hctx.
  apply prv_to_ipv; [exact HDel |].
  apply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) [s0; s1; s2; s3; s4] G
           (scons a0 (scons a1 (scons a2 (scons a3 (scons a4 TmVar))))) phi Hprv Hctx).
  intros [| [| [| [| [| [|x]]]]]] ty Hnth; simpl in Hnth; try discriminate;
    inversion Hnth; subst; assumption.
Qed.

Local Lemma list_ind_apply : forall G tau phi,
  is_closed tau = true ->
  wf_fm (TyList tau :: G) phi ->
  is_Delta0 phi ->
  muIPV_nd G [] (fm_subst0 (TmNil tau) phi) ->
  muIPV_nd (TyList tau :: tau :: G) [fm_ren (up_ren S) phi]
    (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi) ->
  muIPV_prv (TyList tau :: G) phi.
Proof.
  intros G tau phi Htau Hphi HD0 Hbase Hstep.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as HctxL.
  unfold wf_ctx in HctxL; simpl in HctxL; apply andb_true_iff in HctxL as [_ Hctx].
  assert (Hind : muIPV_nd G [] (list_ind_fm tau phi))
    by (apply prv_to_ipv; [constructor | apply lemma_3_8_b_list_ind; auto]).
  assert (HwRen : wf_fm (TyList tau :: tau :: G) (fm_ren (up_ren S) phi)).
  { apply (wf_fm_ren (TyList tau :: G) (TyList tau :: tau :: G) (up_ren S) phi Hphi);
      [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]. }
  assert (Hall : muIPV_nd G [] (FmForall (TyList tau) phi)).
  { eapply ND_ImpE; [exact Hind |].
    apply ND_AndI; [exact Hbase |].
    apply ND_ForallI; [exact Htau | exact Hctx | constructor |].
    apply ND_ForallI; [exact HcL | apply wf_ctx_cons; auto | constructor |].
    simpl; apply ND_ImpI; [exact HwRen | exact Hstep]. }
  apply ipv_to_prv.
  assert (Hall1 : muIPV_nd (TyList tau :: G) [] (fm_shift (FmForall (TyList tau) phi)))
    by (apply prv_to_ipv; [constructor | apply H_Weak; [exact HcL | apply ipv_to_prv; exact Hall]]).
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0)
                (T_Var (TyList tau :: G) 0 (TyList tau) (wf_ctx_cons _ _ HcL Hctx) eq_refl)
                Hall1) as Hinst.
  change (muIPV_nd (TyList tau :: G) [] (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi))) in Hinst.
  replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi)) with phi in Hinst; [exact Hinst |].
  symmetry; unfold fm_subst0; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar phi);
    [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id].
Qed.

Local Lemma ipv_sub_trans : forall G Delta s1 s2 s3 a b c,
  muIPV_nd G Delta (FmSub s1 s2 a b) ->
  muIPV_nd G Delta (FmSub s2 s3 b c) ->
  muIPV_nd G Delta (FmSub s1 s3 a c).
Proof.
  intros G Delta s1 s2 s3 a b c H1 H2.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H1) as [_ [HDel Hw1]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H2) as [_ [_ Hw2]].
  inversion Hw1; inversion Hw2; subst.
  eapply ND_ImpE;
    [ apply ND_Ax; [exact HDel | apply (Ax_S5_Trans Intuitionistic G s1 s2 s3 a b c); assumption]
    | apply ND_AndI; [exact H1 | exact H2] ].
Qed.

Local Lemma ipv_norm_mono : forall G Delta s1 s2 a b,
  muIPV_nd G Delta (FmSub s1 s2 a b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm a) (TmNorm b)).
Proof.
  intros G Delta s1 s2 a b Hsub.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsub) as [_ [HDel Hw]].
  inversion Hw; subst.
  eapply ND_ImpE;
    [ apply ND_Ax; [exact HDel | apply (Ax_S5_NormMono Intuitionistic G s1 s2 a b); assumption]
    | exact Hsub ].
Qed.

Local Lemma ipv_succ_le_mono : forall G Delta a b,
  muIPV_nd G Delta (FmSub TyN1 TyN1 a b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc a) (TmSucc b)).
Proof.
  intros G Delta a b Hsub.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsub) as [_ [HDel Hw]].
  inversion Hw; subst.
  eapply ND_ImpE; [apply succ_sub_mono_nd; assumption | exact Hsub].
Qed.

Local Lemma wf_fm_eq_inv : forall G sigma s t,
  wf_fm G (FmEq sigma s t) -> has_type G s sigma /\ has_type G t sigma.
Proof.
  intros G sigma s t H; inversion H; subst; auto.
Qed.

Local Lemma wf_fm_sub_inv : forall G sigma tau s t,
  wf_fm G (FmSub sigma tau s t) -> has_type G s sigma /\ has_type G t tau.
Proof.
  intros G sigma tau s t H; inversion H; subst; auto.
Qed.

Local Lemma ipv_add_le_mono : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmSub TyN1 TyN1 a1 a2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b1 b2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd a1 b1) (TmAdd a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [_ [HDel Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hwa) as [Ha1 Ha2].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hwb) as [Hb1 Hb2].
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a1 a2 b1 _ HDel Ha1 Ha2 Hb1 add_le_mono_r_prv) as H1; simpl in H1.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a2 b1 b2 _ HDel Ha2 Hb1 Hb2 add_le_mono_l_prv) as H2; simpl in H2.
  eapply ipv_sub_trans; [eapply ND_ImpE; [exact H1 | exact Ha] | eapply ND_ImpE; [exact H2 | exact Hb]].
Qed.

Local Lemma ipv_eq_cong2 : forall G Delta s1 s2 tau K x1 x2 y1 y2,
  has_type (s1 :: s2 :: G) K tau ->
  muIPV_nd G Delta (FmEq s1 x1 x2) ->
  muIPV_nd G Delta (FmEq s2 y1 y2) ->
  muIPV_nd G Delta
    (FmEq tau (tm_subst (scons x1 (scons y1 TmVar)) K)
              (tm_subst (scons x2 (scons y2 TmVar)) K)).
Proof.
  intros G Delta s1 s2 tau K x1 x2 y1 y2 HK Hx Hy.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hx) as [Hctx [HDel Hwx]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hy) as [_ [_ Hwy]].
  destruct (wf_fm_eq_inv _ _ _ _ Hwx) as [Hx1 Hx2].
  destruct (wf_fm_eq_inv _ _ _ _ Hwy) as [Hy1 Hy2].
  pose proof (has_type_closed _ _ _ Hx1) as Hs1.
  pose proof (has_type_closed _ _ _ Hy1) as Hs2.
  set (f1 := tm_subst (up_tm (scons y1 TmVar)) K).
  assert (Hf1 : has_type (s1 :: G) f1 tau).
  { unfold f1; apply (has_type_subst (s1 :: s2 :: G) (s1 :: G) (up_tm (scons y1 TmVar)) K tau HK (wf_ctx_cons _ _ Hs1 Hctx)).
    intros [| [|i]] ty Hnth; simpl in *.
    - inversion Hnth; subst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
    - inversion Hnth; subst; apply has_type_weaken; [exact Hs1 | exact Hy1].
    - apply T_Var; [apply wf_ctx_cons; auto | exact Hnth]. }
  pose proof (ipv_eq_cong G Delta s1 tau f1 x1 x2 Hf1 Hx) as Hc1.
  assert (He1 : forall z, tm_subst0 z f1 = tm_subst (scons z (scons y1 TmVar)) K).
  { intro z; unfold f1, tm_subst0; rewrite tm_subst_comp.
    apply tm_subst_ext; intros [| [|i]]; simpl; [reflexivity | apply tm_subst0_shift | reflexivity]. }
  rewrite !He1 in Hc1.
  set (f2 := tm_subst (scons (tm_shift x2) (scons (TmVar 0) (fun i => TmVar (S i)))) K).
  assert (Hf2 : has_type (s2 :: G) f2 tau).
  { unfold f2; apply (has_type_subst (s1 :: s2 :: G) (s2 :: G) _ K tau HK (wf_ctx_cons _ _ Hs2 Hctx)).
    intros [| [|i]] ty Hnth; simpl in *.
    - inversion Hnth; subst; apply has_type_weaken; [exact Hs2 | exact Hx2].
    - inversion Hnth; subst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
    - apply T_Var; [apply wf_ctx_cons; auto | exact Hnth]. }
  pose proof (ipv_eq_cong G Delta s2 tau f2 y1 y2 Hf2 Hy) as Hc2.
  assert (He2 : forall z, tm_subst0 z f2 = tm_subst (scons x2 (scons z TmVar)) K).
  { intro z; unfold f2, tm_subst0; rewrite tm_subst_comp.
    apply tm_subst_ext; intros [| [|i]]; simpl; [apply tm_subst0_shift | reflexivity | reflexivity]. }
  rewrite !He2 in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma ipv_pair_cong_nd : forall G Delta s1 s2 a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq s1 a1 a2) ->
  muIPV_nd G Delta (FmEq s2 b1 b2) ->
  muIPV_nd G Delta (FmEq (TyProd s1 s2) (TmPair a1 b1) (TmPair a2 b2)).
Proof.
  intros G Delta s1 s2 a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  destruct (wf_fm_eq_inv _ _ _ _ Hwa) as [Ha1 _].
  destruct (wf_fm_eq_inv _ _ _ _ Hwb) as [Hb1 _].
  pose proof (has_type_closed _ _ _ Ha1) as Hs1.
  pose proof (has_type_closed _ _ _ Hb1) as Hs2.
  change (TmPair a1 b1) with (tm_subst (scons a1 (scons b1 TmVar)) (TmPair (TmVar 0) (TmVar 1))).
  change (TmPair a2 b2) with (tm_subst (scons a2 (scons b2 TmVar)) (TmPair (TmVar 0) (TmVar 1))).
  apply (ipv_eq_cong2 G Delta s1 s2 (TyProd s1 s2) (TmPair (TmVar 0) (TmVar 1)));
    [apply T_Pair; (apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]) | exact Ha | exact Hb].
Qed.

Local Lemma ipv_succ_cong_nd : forall G Delta a1 a2,
  muIPV_nd G Delta (FmEq TyN1 a1 a2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc a1) (TmSucc a2)).
Proof.
  intros G Delta a1 a2 Ha.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx _].
  change (TmSucc a1) with (tm_subst0 a1 (TmSucc (TmVar 0))).
  change (TmSucc a2) with (tm_subst0 a2 (TmSucc (TmVar 0))).
  apply (ipv_eq_cong G Delta TyN1 TyN1 (TmSucc (TmVar 0)));
    [apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity] | exact Ha].
Qed.

Local Lemma ipv_add_cong_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyN1 a1 a2) ->
  muIPV_nd G Delta (FmEq TyN1 b1 b2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd a1 b1) (TmAdd a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx _].
  change (TmAdd a1 b1) with (tm_subst (scons a1 (scons b1 TmVar)) (TmAdd (TmVar 0) (TmVar 1))).
  change (TmAdd a2 b2) with (tm_subst (scons a2 (scons b2 TmVar)) (TmAdd (TmVar 0) (TmVar 1))).
  apply (ipv_eq_cong2 G Delta TyN1 TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1)));
    [apply T_Add; (apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]) | exact Ha | exact Hb].
Qed.

Local Lemma ipv_mul_cong_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyN1 a1 a2) ->
  muIPV_nd G Delta (FmEq TyN1 b1 b2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmMul a1 b1) (TmMul a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx _].
  change (TmMul a1 b1) with (tm_subst (scons a1 (scons b1 TmVar)) (TmMul (TmVar 0) (TmVar 1))).
  change (TmMul a2 b2) with (tm_subst (scons a2 (scons b2 TmVar)) (TmMul (TmVar 0) (TmVar 1))).
  apply (ipv_eq_cong2 G Delta TyN1 TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)));
    [apply T_Mul; (apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]) | exact Ha | exact Hb].
Qed.

(* ========================================================================= *)
(* 4. Boolean, Bit-Tuple, and Clause Evaluation Lemmas in [IPV]              *)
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
  assert (HwGoal : wf_fm G (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)))
    by (apply WF_Or; apply WF_Eq; [exact Hb | apply has_type_FF; auto | exact Hb | apply has_type_TT; auto]).
  eapply ND_OrE; [exact Hexh | |].
  - set (ExL := FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0)))).
    assert (HwExL : wf_fm G ExL)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hb | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExL :: Delta) TyOne TyTwo b _ (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)));
      [exact HwGoal | exact Hb | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
    set (G1 := TyOne :: G); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift b)
               :: FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0))
               :: map fm_shift (ExL :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hb1 : has_type G1 (tm_shift b) TyTwo) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hb1 | apply T_Inl; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    assert (Hu : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply Ax_D1_One; exact Hu0]).
    assert (Hf : has_type (TyOne :: G1) (TmInl TyOne TyOne (TmVar 0)) TyTwo)
      by (apply T_Inl; [reflexivity | apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 TyOne TyTwo _ _ _ Hf Hu) as Hc; unfold tm_subst0 in Hc; simpl in Hc.
    change (fm_shift (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)))
      with (FmOr (FmEq TyTwo (tm_shift b) TmFF) (FmEq TyTwo (tm_shift b) TmTT)).
    apply ND_OrI1; [apply WF_Eq; [exact Hb1 | apply has_type_TT; exact Hctx1] |].
    eapply ipv_eq_trans; [apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hc].
  - set (ExR := FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hb | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExR :: Delta) TyOne TyTwo b _ (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)));
      [exact HwGoal | exact Hb | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
    set (G1 := TyOne :: G); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift b)
               :: FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0))
               :: map fm_shift (ExR :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hb1 : has_type G1 (tm_shift b) TyTwo) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hb1 | apply T_Inr; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    assert (Hu : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply Ax_D1_One; exact Hu0]).
    assert (Hf : has_type (TyOne :: G1) (TmInr TyOne TyOne (TmVar 0)) TyTwo)
      by (apply T_Inr; [reflexivity | apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 TyOne TyTwo _ _ _ Hf Hu) as Hc; unfold tm_subst0 in Hc; simpl in Hc.
    change (fm_shift (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)))
      with (FmOr (FmEq TyTwo (tm_shift b) TmFF) (FmEq TyTwo (tm_shift b) TmTT)).
    apply ND_OrI2; [apply WF_Eq; [exact Hb1 | apply has_type_FF; exact Hctx1] |].
    eapply ipv_eq_trans; [apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hc].
Qed.

Local Lemma ff_neq_tt_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmNot (FmEq TyTwo TmFF TmTT)).
Proof.
  intros G Delta Hctx HDel.
  apply ND_Ax; [exact HDel | apply (Ax_D3_Disj Intuitionistic G TyOne TyOne TmUnit TmUnit (T_Unit G Hctx) (T_Unit G Hctx))].
Qed.

Local Lemma case_two_ff_nd : forall G Delta rho u v,
  Forall (wf_fm G) Delta ->
  has_type G u rho ->
  has_type G v rho ->
  muIPV_nd G Delta (FmEq rho (TmCase TmFF (tm_shift u) (tm_shift v)) u).
Proof.
  intros G Delta rho u v HDel Hu Hv.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  replace u with (tm_subst0 TmUnit (tm_shift u)) at 2 by (apply tm_subst0_shift).
  apply ND_Ax; [exact HDel |].
  apply (Ax_D3_BetaL Intuitionistic G TyOne TyOne rho TmUnit (tm_shift u) (tm_shift v) eq_refl (T_Unit G Hctx));
    apply has_type_weaken; [reflexivity | exact Hu | reflexivity | exact Hv].
Qed.

Local Lemma case_two_tt_nd : forall G Delta rho u v,
  Forall (wf_fm G) Delta ->
  has_type G u rho ->
  has_type G v rho ->
  muIPV_nd G Delta (FmEq rho (TmCase TmTT (tm_shift u) (tm_shift v)) v).
Proof.
  intros G Delta rho u v HDel Hu Hv.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  replace v with (tm_subst0 TmUnit (tm_shift v)) at 2 by (apply tm_subst0_shift).
  apply ND_Ax; [exact HDel |].
  apply (Ax_D3_BetaR Intuitionistic G TyOne TyOne rho TmUnit (tm_shift u) (tm_shift v) eq_refl (T_Unit G Hctx));
    apply has_type_weaken; [reflexivity | exact Hu | reflexivity | exact Hv].
Qed.

Local Lemma bnot_ff_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (__bnot TmFF) TmTT).
Proof.
  intros G Delta Hctx HDel; unfold __bnot.
  change TmTT with (tm_shift TmTT) at 1; change TmFF with (tm_shift TmFF) at 2.
  apply case_two_ff_nd; [exact HDel | apply has_type_TT; exact Hctx | apply has_type_FF; exact Hctx].
Qed.

Local Lemma bnot_tt_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (__bnot TmTT) TmFF).
Proof.
  intros G Delta Hctx HDel; unfold __bnot.
  change TmTT with (tm_shift TmTT) at 2; change TmFF with (tm_shift TmFF) at 1.
  apply case_two_tt_nd; [exact HDel | apply has_type_TT; exact Hctx | apply has_type_FF; exact Hctx].
Qed.

Local Lemma band_ff_l_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__band TmFF b) TmFF).
Proof.
  intros G Delta b HDel Hb; unfold __band.
  change TmFF with (tm_shift TmFF) at 2.
  apply case_two_ff_nd; [exact HDel | apply has_type_FF; eapply has_type_wf_ctx; exact Hb | exact Hb].
Qed.

Local Lemma band_tt_l_nd : forall G Delta b,
  Forall (wf_fm G) Delta -> has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__band TmTT b) b).
Proof.
  intros G Delta b HDel Hb; unfold __band.
  change TmFF with (tm_shift TmFF) at 1.
  apply case_two_tt_nd; [exact HDel | apply has_type_FF; eapply has_type_wf_ctx; exact Hb | exact Hb].
Qed.

Local Lemma band_cong_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyTwo a1 a2) ->
  muIPV_nd G Delta (FmEq TyTwo b1 b2) ->
  muIPV_nd G Delta (FmEq TyTwo (__band a1 b1) (__band a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx _].
  change (__band a1 b1) with (tm_subst (scons a1 (scons b1 TmVar)) (__band (TmVar 0) (TmVar 1))).
  change (__band a2 b2) with (tm_subst (scons a2 (scons b2 TmVar)) (__band (TmVar 0) (TmVar 1))).
  apply (ipv_eq_cong2 G Delta TyTwo TyTwo TyTwo (__band (TmVar 0) (TmVar 1)));
    [apply has_type_band; (apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]) | exact Ha | exact Hb].
Qed.

Local Lemma beq_cong_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq TyTwo a1 a2) ->
  muIPV_nd G Delta (FmEq TyTwo b1 b2) ->
  muIPV_nd G Delta (FmEq TyTwo (__beq a1 b1) (__beq a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx _].
  change (__beq a1 b1) with (tm_subst (scons a1 (scons b1 TmVar)) (__beq (TmVar 0) (TmVar 1))).
  change (__beq a2 b2) with (tm_subst (scons a2 (scons b2 TmVar)) (__beq (TmVar 0) (TmVar 1))).
  apply (ipv_eq_cong2 G Delta TyTwo TyTwo TyTwo (__beq (TmVar 0) (TmVar 1)));
    [apply has_type_beq; (apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]) | exact Ha | exact Hb].
Qed.

Local Lemma band_eq_tt_nd : forall G Delta a b,
  has_type G a TyTwo ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__band a b) TmTT) ->
  muIPV_nd G Delta (FmEq TyTwo a TmTT) /\ muIPV_nd G Delta (FmEq TyTwo b TmTT).
Proof.
  intros G Delta a b Ha Hb Hband.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hband) as [Hctx [HDel _]].
  assert (Ha_tt : muIPV_nd G Delta (FmEq TyTwo a TmTT)).
  { eapply ND_OrE; [exact (two_exhaust_nd G Delta a HDel Ha) | | apply nd_hyp0; [exact Hctx | apply WF_Eq; [exact Ha | apply has_type_TT; exact Hctx] | exact HDel]].
    set (D1 := FmEq TyTwo a TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Ha | apply has_type_FF; exact Hctx] | exact HDel]).
    pose proof (band_cong_nd G D1 a TmFF b b (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl)) (ND_EqI _ _ _ _ _ _ HD1 Hb)) as Hc.
    pose proof (band_ff_l_nd G D1 b HD1 Hb) as Hff.
    assert (Htt_ff : muIPV_nd G D1 (FmEq TyTwo TmFF TmTT))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc | exact Hff] | apply ipv_weaken1; [apply WF_Eq; [exact Ha | apply has_type_FF; exact Hctx] | exact Hband]]).
    apply ND_BotE; [apply WF_Eq; [exact Ha | apply has_type_TT; exact Hctx] |].
    eapply ND_ImpE; [apply ff_neq_tt_nd; auto | exact Htt_ff]. }
  split; [exact Ha_tt |].
  pose proof (band_cong_nd G Delta a TmTT b b Ha_tt (ND_EqI _ _ _ _ _ _ HDel Hb)) as Hc.
  pose proof (band_tt_l_nd G Delta b HDel Hb) as Htt.
  eapply ipv_eq_trans; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc | exact Htt] | exact Hband].
Qed.

Local Lemma beq_refl_nd : forall G Delta a,
  Forall (wf_fm G) Delta ->
  has_type G a TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__beq a a) TmTT).
Proof.
  intros G Delta a HDel Ha.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  eapply ND_OrE; [exact (two_exhaust_nd G Delta a HDel Ha) | |].
  - set (D1 := FmEq TyTwo a TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Ha | apply has_type_FF; exact Hctx] | exact HDel]).
    assert (Heq := ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hctx HD1 (or_introl eq_refl)).
    pose proof (beq_cong_nd G D1 a TmFF a TmFF Heq Heq) as Hc.
    assert (Hb1 : muIPV_nd G D1 (FmEq TyTwo (__beq TmFF TmFF) (__bnot TmFF)))
      by (unfold __beq; apply case_two_ff_nd; [exact HD1 | apply has_type_bnot, has_type_FF; exact Hctx | apply has_type_FF; exact Hctx]).
    eapply ipv_eq_trans; [exact Hc | eapply ipv_eq_trans; [exact Hb1 | apply bnot_ff_nd; auto]].
  - set (D1 := FmEq TyTwo a TmTT :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Ha | apply has_type_TT; exact Hctx] | exact HDel]).
    assert (Heq := ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hctx HD1 (or_introl eq_refl)).
    pose proof (beq_cong_nd G D1 a TmTT a TmTT Heq Heq) as Hc.
    assert (Hb1 : muIPV_nd G D1 (FmEq TyTwo (__beq TmTT TmTT) TmTT))
      by (unfold __beq; apply case_two_tt_nd; [exact HD1 | apply has_type_bnot, has_type_TT; exact Hctx | apply has_type_TT; exact Hctx]).
    eapply ipv_eq_trans; [exact Hc | exact Hb1].
Qed.

Local Lemma beq_eq_tt_nd : forall G Delta a b,
  has_type G a TyTwo ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (__beq a b) TmTT) ->
  muIPV_nd G Delta (FmEq TyTwo a b).
Proof.
  intros G Delta a b Ha Hb Hbeq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbeq) as [Hctx [HDel _]].
  eapply ND_OrE; [exact (two_exhaust_nd G Delta a HDel Ha) | |].
  - set (D1 := FmEq TyTwo a TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Ha | apply has_type_FF; exact Hctx] | exact HDel]).
    assert (Ha_ff := ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hctx HD1 (or_introl eq_refl)).
    eapply ND_OrE; [exact (two_exhaust_nd G D1 b HD1 Hb) | |].
    + set (D2 := FmEq TyTwo b TmFF :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_FF; exact Hctx] | exact HD1]).
      eapply ipv_eq_trans;
        [ apply ipv_weaken1; [apply WF_Eq; [exact Hb | apply has_type_FF; exact Hctx] | exact Ha_ff]
        | eapply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
    + set (D2 := FmEq TyTwo b TmTT :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_TT; exact Hctx] | exact HD1]).
      assert (Ha2 : muIPV_nd G D2 (FmEq TyTwo a TmFF))
        by (apply ipv_weaken1; [apply WF_Eq; [exact Hb | apply has_type_TT; exact Hctx] | exact Ha_ff]).
      assert (Hb2 := ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D2 _ Hctx HD2 (or_introl eq_refl)).
      pose proof (beq_cong_nd G D2 a TmFF b TmTT Ha2 Hb2) as Hc.
      assert (Hr1 : muIPV_nd G D2 (FmEq TyTwo (__beq TmFF TmTT) (__bnot TmTT)))
        by (unfold __beq; apply case_two_ff_nd; [exact HD2 | apply has_type_bnot, has_type_TT; exact Hctx | apply has_type_TT; exact Hctx]).
      assert (Hr2 : muIPV_nd G D2 (FmEq TyTwo (__bnot TmTT) TmFF)) by (apply bnot_tt_nd; auto).
      assert (Hbeq2 : muIPV_nd G D2 (FmEq TyTwo (__beq a b) TmTT))
        by (apply ipv_weaken1; [apply WF_Eq; [exact Hb | apply has_type_TT; exact Hctx] | apply ipv_weaken1; [apply WF_Eq; [exact Ha | apply has_type_FF; exact Hctx] | exact Hbeq]]).
      assert (Hff_tt : muIPV_nd G D2 (FmEq TyTwo TmFF TmTT))
        by (eapply ipv_eq_trans; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc | eapply ipv_eq_trans; [exact Hr1 | exact Hr2]] | exact Hbeq2]).
      apply ND_BotE; [apply WF_Eq; auto | eapply ND_ImpE; [apply ff_neq_tt_nd; auto | exact Hff_tt]].
  - set (D1 := FmEq TyTwo a TmTT :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Ha | apply has_type_TT; exact Hctx] | exact HDel]).
    assert (Ha_tt := ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hctx HD1 (or_introl eq_refl)).
    eapply ND_OrE; [exact (two_exhaust_nd G D1 b HD1 Hb) | |].
    + set (D2 := FmEq TyTwo b TmFF :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_FF; exact Hctx] | exact HD1]).
      assert (Ha2 : muIPV_nd G D2 (FmEq TyTwo a TmTT))
        by (apply ipv_weaken1; [apply WF_Eq; [exact Hb | apply has_type_FF; exact Hctx] | exact Ha_tt]).
      assert (Hb2 := ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D2 _ Hctx HD2 (or_introl eq_refl)).
      pose proof (beq_cong_nd G D2 a TmTT b TmFF Ha2 Hb2) as Hc.
      assert (Hr1 : muIPV_nd G D2 (FmEq TyTwo (__beq TmTT TmFF) TmFF))
        by (unfold __beq; apply case_two_tt_nd; [exact HD2 | apply has_type_bnot, has_type_FF; exact Hctx | apply has_type_FF; exact Hctx]).
      assert (Hbeq2 : muIPV_nd G D2 (FmEq TyTwo (__beq a b) TmTT))
        by (apply ipv_weaken1; [apply WF_Eq; [exact Hb | apply has_type_FF; exact Hctx] | apply ipv_weaken1; [apply WF_Eq; [exact Ha | apply has_type_TT; exact Hctx] | exact Hbeq]]).
      assert (Hff_tt : muIPV_nd G D2 (FmEq TyTwo TmFF TmTT))
        by (eapply ipv_eq_trans; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc | exact Hr1] | exact Hbeq2]).
      apply ND_BotE; [apply WF_Eq; auto | eapply ND_ImpE; [apply ff_neq_tt_nd; auto | exact Hff_tt]].
    + set (D2 := FmEq TyTwo b TmTT :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_TT; exact Hctx] | exact HD1]).
      eapply ipv_eq_trans;
        [ apply ipv_weaken1; [apply WF_Eq; [exact Hb | apply has_type_TT; exact Hctx] | exact Ha_tt]
        | eapply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
Qed.

Local Lemma sym8_eta_3_nd : forall G Delta s,
  Forall (wf_fm G) Delta ->
  has_type G s TySym8 ->
  muIPV_nd G Delta
    (FmEq TySym8 s (TmPair (TmFst s) (TmPair (TmFst (TmSnd s)) (TmSnd (TmSnd s))))).
Proof.
  intros G Delta s HDel Hs.
  assert (Hs1 : has_type G (TmFst s) TyTwo) by (eapply T_Fst; exact Hs).
  assert (Hsr : has_type G (TmSnd s) (TyProd TyTwo TyTwo)) by (eapply T_Snd; exact Hs).
  assert (He1 : muIPV_nd G Delta (FmEq TySym8 s (TmPair (TmFst s) (TmSnd s))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyTwo (TyProd TyTwo TyTwo) s Hs)]).
  assert (He2 : muIPV_nd G Delta (FmEq (TyProd TyTwo TyTwo) (TmSnd s) (TmPair (TmFst (TmSnd s)) (TmSnd (TmSnd s)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyTwo TyTwo (TmSnd s) Hsr)]).
  eapply ipv_eq_trans; [exact He1 | apply ipv_pair_cong_nd; [apply ND_EqI; auto | exact He2]].
Qed.

Local Lemma sym8_eq_tt_nd : forall G Delta s t,
  has_type G s TySym8 ->
  has_type G t TySym8 ->
  muIPV_nd G Delta (FmEq TyTwo (__sym8_eq s t) TmTT) ->
  muIPV_nd G Delta (FmEq TySym8 s t).
Proof.
  intros G Delta s t Hs Ht Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [_ [HDel _]].
  unfold __sym8_eq in Heq.
  destruct (band_eq_tt_nd G Delta _ _
              (has_type_beq _ _ _ (T_Fst _ _ _ _ Hs) (T_Fst _ _ _ _ Ht))
              (has_type_band _ _ _
                (has_type_beq _ _ _ (T_Fst _ _ _ _ (T_Snd _ _ _ _ Hs)) (T_Fst _ _ _ _ (T_Snd _ _ _ _ Ht)))
                (has_type_beq _ _ _ (T_Snd _ _ _ _ (T_Snd _ _ _ _ Hs)) (T_Snd _ _ _ _ (T_Snd _ _ _ _ Ht))))
              Heq) as [Hb1 Hrest].
  destruct (band_eq_tt_nd G Delta _ _
              (has_type_beq _ _ _ (T_Fst _ _ _ _ (T_Snd _ _ _ _ Hs)) (T_Fst _ _ _ _ (T_Snd _ _ _ _ Ht)))
              (has_type_beq _ _ _ (T_Snd _ _ _ _ (T_Snd _ _ _ _ Hs)) (T_Snd _ _ _ _ (T_Snd _ _ _ _ Ht)))
              Hrest) as [Hb2 Hb3].
  pose proof (beq_eq_tt_nd G Delta _ _ (T_Fst _ _ _ _ Hs) (T_Fst _ _ _ _ Ht) Hb1) as E1.
  pose proof (beq_eq_tt_nd G Delta _ _ (T_Fst _ _ _ _ (T_Snd _ _ _ _ Hs)) (T_Fst _ _ _ _ (T_Snd _ _ _ _ Ht)) Hb2) as E2.
  pose proof (beq_eq_tt_nd G Delta _ _ (T_Snd _ _ _ _ (T_Snd _ _ _ _ Hs)) (T_Snd _ _ _ _ (T_Snd _ _ _ _ Ht)) Hb3) as E3.
  eapply ipv_eq_trans; [apply sym8_eta_3_nd; auto |].
  eapply ipv_eq_trans;
    [ apply ipv_pair_cong_nd; [exact E1 | apply ipv_pair_cong_nd; [exact E2 | exact E3]]
    | eapply ipv_eq_sym, sym8_eta_3_nd; auto ].
Qed.

Local Lemma clause_complete_step_prv :
  muIPV_prv [TyW2; TySuperAssign; TyIClause3]
    (FmImp (FmEq TyTwo (__eval_clause3 (TmVar 0) (TmSnd (TmVar 2))) TmTT)
      (FmImp (FmEq TyTwo (__sym8_eq (__sym8_nth (TmVar 1) (TmFst (TmVar 2)))
                                    (__clause_tuple (TmVar 0) (TmSnd (TmVar 2)))) TmTT)
        (FmAnd (FmEq TyTwo (__eval_con1 (TmVar 0) (TmVar 1) (TmVar 2)) TmTT)
          (FmAnd (FmEq TyTwo (__eval_con2 (TmVar 0) (TmVar 1) (TmVar 2)) TmTT)
                 (FmEq TyTwo (__eval_con3 (TmVar 0) (TmVar 1) (TmVar 2)) TmTT))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TySuperAssign; TyIClause3]).
  assert (Hu : has_type G (TmVar 0) TyW2) by (apply T_Var; reflexivity).
  assert (Hy : has_type G (TmVar 1) TySuperAssign) by (apply T_Var; reflexivity).
  assert (Hic : has_type G (TmVar 2) TyIClause3) by (apply T_Var; reflexivity).
  assert (Hc : has_type G (TmSnd (TmVar 2)) TyClause3) by (eapply T_Snd; exact Hic).
  assert (Hidx : has_type G (TmFst (TmVar 2)) TyN1) by (eapply T_Fst; exact Hic).
  set (s := __sym8_nth (TmVar 1) (TmFst (TmVar 2))).
  set (t := __clause_tuple (TmVar 0) (TmSnd (TmVar 2))).
  set (signs := __clause_signs (TmSnd (TmVar 2))).
  assert (Hs : has_type G s TySym8) by (apply has_type_sym8_nth; auto).
  assert (Ht : has_type G t TySym8) by (apply has_type_clause_tuple; auto).
  assert (Hsigns : has_type G signs TySym8) by (apply has_type_clause_signs; auto).
  assert (Htt : has_type G TmTT TyTwo) by (apply has_type_TT; reflexivity).
  set (A1 := FmEq TyTwo (__eval_clause3 (TmVar 0) (TmSnd (TmVar 2))) TmTT).
  set (A2 := FmEq TyTwo (__sym8_eq s t) TmTT).
  assert (HwA1 : wf_fm G A1) by (apply WF_Eq; [apply has_type_eval_clause3; auto | exact Htt]).
  assert (HwA2 : wf_fm G A2) by (apply WF_Eq; [apply has_type_sym8_eq; auto | exact Htt]).
  apply ND_ImpI; [exact HwA1 |].
  apply ND_ImpI; [exact HwA2 |].
  set (D := [A2; A1]).
  assert (HD : Forall (wf_fm G) D) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
  assert (HA1 : muIPV_nd G D A1) by (apply ND_Hyp; [reflexivity | exact HD | right; left; reflexivity]).
  assert (HA2 : muIPV_nd G D A2) by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
  pose proof (sym8_eq_tt_nd G D s t Hs Ht HA2) as Hst.
  assert (Hf_cb : has_type (TySym8 :: G) (__eval_clause_bits (tm_shift signs) (TmVar 0)) TyTwo)
    by (apply has_type_eval_clause_bits; [apply has_type_weaken; auto | apply T_Var; reflexivity]).
  pose proof (ipv_eq_cong G D TySym8 TyTwo (__eval_clause_bits (tm_shift signs) (TmVar 0)) s t Hf_cb Hst) as Hcb_eq.
  change (tm_subst0 s (__eval_clause_bits (tm_shift signs) (TmVar 0))) with (__eval_clause_bits signs s) in Hcb_eq.
  change (tm_subst0 t (__eval_clause_bits (tm_shift signs) (TmVar 0))) with (__eval_clause3 (TmVar 0) (TmSnd (TmVar 2))) in Hcb_eq.
  assert (Hcb_tt : muIPV_nd G D (FmEq TyTwo (__eval_clause_bits signs s) TmTT))
    by (eapply ipv_eq_trans; [exact Hcb_eq | exact HA1]).
  set (u1 := __w2_nth (TmVar 0) (TmFst (TmFst (TmSnd (TmVar 2))))).
  set (u2 := __w2_nth (TmVar 0) (TmFst (TmFst (TmSnd (TmSnd (TmVar 2)))))).
  set (u3 := __w2_nth (TmVar 0) (TmFst (TmSnd (TmSnd (TmSnd (TmVar 2)))))).
  assert (Hu1 : has_type G u1 TyTwo) by (apply has_type_w2_nth; [exact Hu | eapply T_Fst, T_Fst; exact Hc]).
  assert (Hu2 : has_type G u2 TyTwo) by (apply has_type_w2_nth; [exact Hu | eapply T_Fst, T_Fst, T_Snd; exact Hc]).
  assert (Hu3 : has_type G u3 TyTwo) by (apply has_type_w2_nth; [exact Hu | eapply T_Fst, T_Snd, T_Snd; exact Hc]).
  assert (Hf_fst : has_type (TySym8 :: G) (TmFst (TmVar 0)) TyTwo) by (eapply T_Fst; apply T_Var; reflexivity).
  assert (Hf_fsnd : has_type (TySym8 :: G) (TmFst (TmSnd (TmVar 0))) TyTwo) by (eapply T_Fst, T_Snd; apply T_Var; reflexivity).
  assert (Hf_ssnd : has_type (TySym8 :: G) (TmSnd (TmSnd (TmVar 0))) TyTwo) by (eapply T_Snd, T_Snd; apply T_Var; reflexivity).
  assert (Hs1 : muIPV_nd G D (FmEq TyTwo (TmFst s) u1)).
  { eapply ipv_eq_trans;
      [ exact (ipv_eq_cong G D TySym8 TyTwo (TmFst (TmVar 0)) s t Hf_fst Hst)
      | apply ND_Ax; [exact HD | apply (Ax_D2_Fst Intuitionistic G TyTwo (TyProd TyTwo TyTwo) u1 (TmPair u2 u3) Hu1 (T_Pair _ _ _ _ _ Hu2 Hu3))] ]. }
  assert (Hsnd_t : muIPV_nd G D (FmEq (TyProd TyTwo TyTwo) (TmSnd t) (TmPair u2 u3)))
    by (apply ND_Ax; [exact HD | apply (Ax_D2_Snd Intuitionistic G TyTwo (TyProd TyTwo TyTwo) u1 (TmPair u2 u3) Hu1 (T_Pair _ _ _ _ _ Hu2 Hu3))]).
  assert (Hs2 : muIPV_nd G D (FmEq TyTwo (TmFst (TmSnd s)) u2)).
  { eapply ipv_eq_trans; [exact (ipv_eq_cong G D TySym8 TyTwo (TmFst (TmSnd (TmVar 0))) s t Hf_fsnd Hst) |].
    eapply ipv_eq_trans;
      [ exact (ipv_eq_cong G D (TyProd TyTwo TyTwo) TyTwo (TmFst (TmVar 0)) (TmSnd t) (TmPair u2 u3) (T_Fst _ _ TyTwo TyTwo (T_Var (TyProd TyTwo TyTwo :: G) 0 (TyProd TyTwo TyTwo) eq_refl eq_refl)) Hsnd_t)
      | apply ND_Ax; [exact HD | apply (Ax_D2_Fst Intuitionistic G TyTwo TyTwo u2 u3 Hu2 Hu3)] ]. }
  assert (Hs3 : muIPV_nd G D (FmEq TyTwo (TmSnd (TmSnd s)) u3)).
  { eapply ipv_eq_trans; [exact (ipv_eq_cong G D TySym8 TyTwo (TmSnd (TmSnd (TmVar 0))) s t Hf_ssnd Hst) |].
    eapply ipv_eq_trans;
      [ exact (ipv_eq_cong G D (TyProd TyTwo TyTwo) TyTwo (TmSnd (TmVar 0)) (TmSnd t) (TmPair u2 u3) (T_Snd _ _ TyTwo TyTwo (T_Var (TyProd TyTwo TyTwo :: G) 0 (TyProd TyTwo TyTwo) eq_refl eq_refl)) Hsnd_t)
      | apply ND_Ax; [exact HD | apply (Ax_D2_Snd Intuitionistic G TyTwo TyTwo u2 u3 Hu2 Hu3)] ]. }
  assert (Hband_tt : muIPV_nd G D (FmEq TyTwo (__band TmTT TmTT) TmTT))
    by (apply band_tt_l_nd; [exact HD | exact Htt]).
  apply ND_AndI; [| apply ND_AndI].
  - unfold __eval_con1; fold s signs u1.
    eapply ipv_eq_trans;
      [ apply band_cong_nd;
          [ exact Hcb_tt
          | eapply ipv_eq_trans; [apply beq_cong_nd; [exact Hs1 | apply ND_EqI; [exact HD | exact Hu1]] | apply beq_refl_nd; [exact HD | exact Hu1]] ]
      | exact Hband_tt ].
  - unfold __eval_con2; fold s signs u2.
    eapply ipv_eq_trans;
      [ apply band_cong_nd;
          [ exact Hcb_tt
          | eapply ipv_eq_trans; [apply beq_cong_nd; [exact Hs2 | apply ND_EqI; [exact HD | exact Hu2]] | apply beq_refl_nd; [exact HD | exact Hu2]] ]
      | exact Hband_tt ].
  - unfold __eval_con3; fold s signs u3.
    eapply ipv_eq_trans;
      [ apply band_cong_nd;
          [ exact Hcb_tt
          | eapply ipv_eq_trans; [apply beq_cong_nd; [exact Hs3 | apply ND_EqI; [exact HD | exact Hu3]] | apply beq_refl_nd; [exact HD | exact Hu3]] ]
      | exact Hband_tt ].
Qed.

Local Lemma clause_sound_step_prv :
  muIPV_prv [TyW2; TySuperAssign; TyIClause3]
    (FmImp (FmEq TyTwo (__eval_con1 (TmVar 0) (TmVar 1) (TmVar 2)) TmTT)
      (FmImp (FmEq TyTwo (__eval_con2 (TmVar 0) (TmVar 1) (TmVar 2)) TmTT)
        (FmImp (FmEq TyTwo (__eval_con3 (TmVar 0) (TmVar 1) (TmVar 2)) TmTT)
               (FmEq TyTwo (__eval_clause3 (TmVar 0) (TmSnd (TmVar 2))) TmTT)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TySuperAssign; TyIClause3]).
  assert (Hu : has_type G (TmVar 0) TyW2) by (apply T_Var; reflexivity).
  assert (Hy : has_type G (TmVar 1) TySuperAssign) by (apply T_Var; reflexivity).
  assert (Hic : has_type G (TmVar 2) TyIClause3) by (apply T_Var; reflexivity).
  assert (Hc : has_type G (TmSnd (TmVar 2)) TyClause3) by (eapply T_Snd; exact Hic).
  assert (Hidx : has_type G (TmFst (TmVar 2)) TyN1) by (eapply T_Fst; exact Hic).
  set (s := __sym8_nth (TmVar 1) (TmFst (TmVar 2))).
  set (t := __clause_tuple (TmVar 0) (TmSnd (TmVar 2))).
  set (signs := __clause_signs (TmSnd (TmVar 2))).
  assert (Hs : has_type G s TySym8) by (apply has_type_sym8_nth; auto).
  assert (Ht : has_type G t TySym8) by (apply has_type_clause_tuple; auto).
  assert (Hsigns : has_type G signs TySym8) by (apply has_type_clause_signs; auto).
  assert (Htt : has_type G TmTT TyTwo) by (apply has_type_TT; reflexivity).
  set (C1 := FmEq TyTwo (__eval_con1 (TmVar 0) (TmVar 1) (TmVar 2)) TmTT).
  set (C2 := FmEq TyTwo (__eval_con2 (TmVar 0) (TmVar 1) (TmVar 2)) TmTT).
  set (C3 := FmEq TyTwo (__eval_con3 (TmVar 0) (TmVar 1) (TmVar 2)) TmTT).
  assert (HwC1 : wf_fm G C1) by (apply WF_Eq; [apply has_type_eval_con1; auto | exact Htt]).
  assert (HwC2 : wf_fm G C2) by (apply WF_Eq; [apply has_type_eval_con2; auto | exact Htt]).
  assert (HwC3 : wf_fm G C3) by (apply WF_Eq; [apply has_type_eval_con3; auto | exact Htt]).
  apply ND_ImpI; [exact HwC1 |].
  apply ND_ImpI; [exact HwC2 |].
  apply ND_ImpI; [exact HwC3 |].
  set (D := [C3; C2; C1]).
  assert (HD : Forall (wf_fm G) D) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
  assert (HC1 : muIPV_nd G D C1) by (apply ND_Hyp; [reflexivity | exact HD | right; right; left; reflexivity]).
  assert (HC2 : muIPV_nd G D C2) by (apply ND_Hyp; [reflexivity | exact HD | right; left; reflexivity]).
  assert (HC3 : muIPV_nd G D C3) by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
  set (u1 := __w2_nth (TmVar 0) (TmFst (TmFst (TmSnd (TmVar 2))))).
  set (u2 := __w2_nth (TmVar 0) (TmFst (TmFst (TmSnd (TmSnd (TmVar 2)))))).
  set (u3 := __w2_nth (TmVar 0) (TmFst (TmSnd (TmSnd (TmSnd (TmVar 2)))))).
  assert (Hu1 : has_type G u1 TyTwo) by (apply has_type_w2_nth; [exact Hu | eapply T_Fst, T_Fst; exact Hc]).
  assert (Hu2 : has_type G u2 TyTwo) by (apply has_type_w2_nth; [exact Hu | eapply T_Fst, T_Fst, T_Snd; exact Hc]).
  assert (Hu3 : has_type G u3 TyTwo) by (apply has_type_w2_nth; [exact Hu | eapply T_Fst, T_Snd, T_Snd; exact Hc]).
  assert (Hcb_ty : has_type G (__eval_clause_bits signs s) TyTwo) by (apply has_type_eval_clause_bits; auto).
  destruct (band_eq_tt_nd G D _ _ Hcb_ty (has_type_beq _ _ _ (T_Fst _ _ _ _ Hs) Hu1) HC1) as [Hcb_tt Hbq1].
  destruct (band_eq_tt_nd G D _ _ Hcb_ty (has_type_beq _ _ _ (T_Fst _ _ _ _ (T_Snd _ _ _ _ Hs)) Hu2) HC2) as [_ Hbq2].
  destruct (band_eq_tt_nd G D _ _ Hcb_ty (has_type_beq _ _ _ (T_Snd _ _ _ _ (T_Snd _ _ _ _ Hs)) Hu3) HC3) as [_ Hbq3].
  pose proof (beq_eq_tt_nd G D _ _ (T_Fst _ _ _ _ Hs) Hu1 Hbq1) as E1.
  pose proof (beq_eq_tt_nd G D _ _ (T_Fst _ _ _ _ (T_Snd _ _ _ _ Hs)) Hu2 Hbq2) as E2.
  pose proof (beq_eq_tt_nd G D _ _ (T_Snd _ _ _ _ (T_Snd _ _ _ _ Hs)) Hu3 Hbq3) as E3.
  assert (Hst : muIPV_nd G D (FmEq TySym8 s t)).
  { eapply ipv_eq_trans; [apply sym8_eta_3_nd; auto |].
    apply ipv_pair_cong_nd; [exact E1 | apply ipv_pair_cong_nd; [exact E2 | exact E3]]. }
  assert (Hf_cb : has_type (TySym8 :: G) (__eval_clause_bits (tm_shift signs) (TmVar 0)) TyTwo)
    by (apply has_type_eval_clause_bits; [apply has_type_weaken; auto | apply T_Var; reflexivity]).
  pose proof (ipv_eq_cong G D TySym8 TyTwo (__eval_clause_bits (tm_shift signs) (TmVar 0)) t s Hf_cb (ipv_eq_sym _ _ _ _ _ Hst)) as Hcb_eq.
  change (tm_subst0 t (__eval_clause_bits (tm_shift signs) (TmVar 0))) with (__eval_clause3 (TmVar 0) (TmSnd (TmVar 2))) in Hcb_eq.
  change (tm_subst0 s (__eval_clause_bits (tm_shift signs) (TmVar 0))) with (__eval_clause_bits signs s) in Hcb_eq.
  eapply ipv_eq_trans; [exact Hcb_eq | exact Hcb_tt].
Qed.

(* ========================================================================= *)
(* 5. Structural Norm Bounds and Numeral Helpers in [IPV]                    *)
(* ========================================================================= *)

Local Fixpoint iter_succ (k : nat) (t : tm) : tm :=
  match k with
  | 0 => t
  | S k' => TmSucc (iter_succ k' t)
  end.

Local Lemma has_type_iter_succ : forall k G t,
  has_type G t TyN1 ->
  has_type G (iter_succ k t) TyN1.
Proof.
  induction k as [|k IH]; intros G t Ht; simpl; [exact Ht | apply has_type_Succ, IH; exact Ht].
Qed.

Local Lemma iter_succ_eq_cong_nd : forall k G Delta a b,
  muIPV_nd G Delta (FmEq TyN1 a b) ->
  muIPV_nd G Delta (FmEq TyN1 (iter_succ k a) (iter_succ k b)).
Proof.
  induction k as [|k IH]; intros G Delta a b Hab; simpl; [exact Hab | apply ipv_succ_cong_nd, IH; exact Hab].
Qed.

Local Lemma iter_succ_le_mono_nd : forall k G Delta a b,
  muIPV_nd G Delta (FmSub TyN1 TyN1 a b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (iter_succ k a) (iter_succ k b)).
Proof.
  induction k as [|k IH]; intros G Delta a b Hab; simpl; [exact Hab | apply ipv_succ_le_mono, IH; exact Hab].
Qed.

Local Lemma add_nat_l_eq_iter_succ_nd : forall k G Delta x,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmNat k) x) (iter_succ k x)).
Proof.
  induction k as [|k IH]; intros G Delta x HDel Hx; simpl.
  - apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G x Hx)].
  - pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
    eapply ipv_eq_trans;
      [ apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G (TmNat k) x (has_type_Nat k G Hctx) Hx)]
      | apply ipv_succ_cong_nd, IH; auto ].
Qed.

Local Lemma iter_succ_ZeroN1 : forall k, iter_succ k TmZeroN1 = TmNat k.
Proof.
  induction k as [|k IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma iter_succ_Nat : forall k1 k2, iter_succ k1 (TmNat k2) = TmNat (k1 + k2).
Proof.
  induction k1 as [|k1 IH]; intro k2; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma add_nat_nat_eq_nd : forall k1 k2 G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmNat k1) (TmNat k2)) (TmNat (k1 + k2))).
Proof.
  intros k1 k2 G Delta Hctx HDel.
  rewrite <- (iter_succ_Nat k1 k2).
  apply add_nat_l_eq_iter_succ_nd; [exact HDel | apply has_type_Nat; exact Hctx].
Qed.

Local Lemma nat_le_nat_nd : forall k1 k2 G Delta,
  k1 <= k2 ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat k1) (TmNat k2)).
Proof.
  intros k1 k2 G Delta Hle Hctx HDel.
  induction Hle as [|m Hle IH].
  - apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_Nat; exact Hctx].
  - eapply ipv_sub_trans; [exact IH | apply n_sub_succ_n_nd; [exact HDel | apply has_type_Nat; exact Hctx]].
Qed.

Local Lemma zero_le_n1_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 TmZeroN1 n).
Proof.
  intros G Delta n HDel Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 TmZeroN1 n _ HDel (has_type_ZeroN1 G Hctx) Hn le_add_r_prv) as H1; simpl in H1.
  eapply ipv_sub_eq_r;
    [ apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G n Hn)]
    | exact H1 ].
Qed.

Local Lemma n_le_norm_n_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0)))).
  - apply WF_Sub; [apply T_Var; reflexivity | eapply T_Norm; apply T_Var; reflexivity].
  - apply D0_Sub.
  - unfold fm_subst0; simpl.
    apply zero_le_n1_nd; [constructor | eapply T_Norm; apply has_type_ZeroN1; reflexivity].
  - simpl.
    assert (Hk : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    set (D := [FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))]).
    assert (HD : Forall (wf_fm [TyN1]) D) by (constructor; [apply WF_Sub; [exact Hk | eapply T_Norm; exact Hk] | constructor]).
    assert (HIH : muIPV_nd [TyN1] D (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))))
      by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hs1 : muIPV_nd [TyN1] D (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmNorm (TmVar 0)))))
      by (apply ipv_succ_le_mono; exact HIH).
    assert (Hs2 : muIPV_nd [TyN1] D (FmSub TyN1 TyN1 (TmSucc (TmNorm (TmVar 0))) (TmSucc (TmSucc (TmNorm (TmVar 0))))))
      by (apply n_sub_succ_n_nd; [exact HD | apply has_type_Succ; eapply T_Norm; exact Hk]).
    eapply ipv_sub_eq_r;
      [ eapply ipv_eq_sym, norm_Succ_eq_nd; [exact HD | exact Hk]
      | eapply ipv_sub_trans; [exact Hs1 | exact Hs2] ].
Qed.

Local Lemma n_le_norm_n_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmNorm n)).
Proof.
  intros G Delta n HDel Hn.
  exact (ipv_inst1 G Delta TyN1 n _ HDel Hn n_le_norm_n_prv).
Qed.

Local Lemma norm_ZeroN1_eq_Nat3_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm TmZeroN1) (TmNat 3)).
Proof.
  intros G Delta Hctx HDel.
  assert (Hu : has_type G TmUnit TyOne) by (apply T_Unit; exact Hctx).
  assert (Hinl : has_type G (TmInl TyOne TyN1 TmUnit) (unfold_mu FN1))
    by (apply T_Inl; [reflexivity | exact Hu]).
  assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmZeroN1) (TmSucc (TmNorm (TmInl TyOne TyN1 TmUnit)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_In Intuitionistic G FN1 _ eq_refl Hinl)]).
  assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmInl TyOne TyN1 TmUnit)) (TmSucc (TmNorm TmUnit))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Inl Intuitionistic G TyOne TyN1 TmUnit eq_refl Hu)]).
  assert (H3 : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (TmNat 1)))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Unit Intuitionistic G Hctx)]).
  eapply ipv_eq_trans; [exact H1 | apply ipv_succ_cong_nd; eapply ipv_eq_trans; [exact H2 | apply ipv_succ_cong_nd; exact H3]].
Qed.

Local Lemma nat3_le_norm_n1_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmNat 3) (TmNorm (TmVar 0))).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 (TmNat 3) (TmNorm (TmVar 0)))).
  - apply WF_Sub; [apply has_type_Nat; reflexivity | eapply T_Norm; apply T_Var; reflexivity].
  - apply D0_Sub.
  - unfold fm_subst0; simpl.
    eapply ipv_sub_eq_r;
      [ eapply ipv_eq_sym, norm_ZeroN1_eq_Nat3_nd; [reflexivity | constructor]
      | apply sub_refl_nd; [reflexivity | constructor | apply has_type_Nat; reflexivity] ].
  - simpl.
    assert (Hk : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    set (D := [FmSub TyN1 TyN1 (TmNat 3) (TmNorm (TmVar 0))]).
    assert (HD : Forall (wf_fm [TyN1]) D) by (constructor; [apply WF_Sub; [apply has_type_Nat; reflexivity | eapply T_Norm; exact Hk] | constructor]).
    assert (HIH : muIPV_nd [TyN1] D (FmSub TyN1 TyN1 (TmNat 3) (TmNorm (TmVar 0))))
      by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hs1 : muIPV_nd [TyN1] D (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmSucc (TmNorm (TmVar 0)))))
      by (apply n_sub_succ_n_nd; [exact HD | eapply T_Norm; exact Hk]).
    assert (Hs2 : muIPV_nd [TyN1] D (FmSub TyN1 TyN1 (TmSucc (TmNorm (TmVar 0))) (TmSucc (TmSucc (TmNorm (TmVar 0))))))
      by (apply n_sub_succ_n_nd; [exact HD | apply has_type_Succ; eapply T_Norm; exact Hk]).
    eapply ipv_sub_eq_r;
      [ eapply ipv_eq_sym, norm_Succ_eq_nd; [exact HD | exact Hk]
      | eapply ipv_sub_trans; [exact HIH | eapply ipv_sub_trans; [exact Hs1 | exact Hs2]] ].
Qed.

Local Lemma nat3_le_norm_n1_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat 3) (TmNorm n)).
Proof.
  intros G Delta n HDel Hn.
  exact (ipv_inst1 G Delta TyN1 n _ HDel Hn nat3_le_norm_n1_prv).
Qed.

Local Lemma norm_Two_eq_Nat2_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm b) (TmNat 2)).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hf_n : has_type (TyTwo :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  assert (Hu_n : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (TmNat 1)))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Unit Intuitionistic G Hctx)]).
  eapply ND_OrE; [exact (two_exhaust_nd G Delta b HDel Hb) | |].
  - set (D1 := FmEq TyTwo b TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_FF; exact Hctx] | exact HDel]).
    pose proof (ipv_eq_cong G D1 TyTwo TyN1 (TmNorm (TmVar 0)) b TmFF Hf_n (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as H1; unfold tm_subst0 in H1; simpl in H1.
    assert (H2 : muIPV_nd G D1 (FmEq TyN1 (TmNorm TmFF) (TmSucc (TmNorm TmUnit))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Inl Intuitionistic G TyOne TyOne TmUnit eq_refl (T_Unit G Hctx))]).
    eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | apply ipv_succ_cong_nd, ipv_weaken1; [apply WF_Eq; [exact Hb | apply has_type_FF; exact Hctx] | exact Hu_n]]].
  - set (D1 := FmEq TyTwo b TmTT :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_TT; exact Hctx] | exact HDel]).
    pose proof (ipv_eq_cong G D1 TyTwo TyN1 (TmNorm (TmVar 0)) b TmTT Hf_n (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as H1; unfold tm_subst0 in H1; simpl in H1.
    assert (H2 : muIPV_nd G D1 (FmEq TyN1 (TmNorm TmTT) (TmSucc (TmNorm TmUnit))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Inr Intuitionistic G TyOne TyOne TmUnit eq_refl (T_Unit G Hctx))]).
    eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | apply ipv_succ_cong_nd, ipv_weaken1; [apply WF_Eq; [exact Hb | apply has_type_TT; exact Hctx] | exact Hu_n]]].
Qed.

Local Lemma norm_Two_le_TT_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm b) (TmNorm TmTT)).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (norm_Two_eq_Nat2_nd G Delta b HDel Hb) as E1.
  pose proof (norm_Two_eq_Nat2_nd G Delta TmTT HDel (has_type_TT G Hctx)) as E2.
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact E2 |].
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact E1 | apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_Nat; exact Hctx]].
Qed.

Local Lemma norm_Nil_le_List_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau] (FmSub TyN1 TyN1 (TmNorm (TmNil tau)) (TmNorm (TmVar 0))).
Proof.
  intros tau Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  apply (list_ind_apply [] tau (FmSub TyN1 TyN1 (TmNorm (TmNil tau)) (TmNorm (TmVar 0))) Htau).
  - apply WF_Sub; eapply T_Norm; [apply has_type_Nil; [exact Htau | apply wf_ctx_cons; auto] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]].
  - apply D0_Sub.
  - unfold fm_subst0; simpl.
    apply sub_refl_nd; [reflexivity | constructor | eapply T_Norm; apply has_type_Nil; auto].
  - simpl.
    set (G2 := [TyList tau; tau]).
    assert (Hctx2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
    assert (Hw : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Ha : has_type G2 (TmVar 1) tau) by (apply T_Var; [exact Hctx2 | reflexivity]).
    set (D2 := [FmSub TyN1 TyN1 (TmNorm (TmNil tau)) (TmNorm (TmVar 0))]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Sub; eapply T_Norm; [apply has_type_Nil; auto | exact Hw] | constructor]).
    assert (HIH : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmNil tau)) (TmNorm (TmVar 0))))
      by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
    pose proof (tl_sub_cons_nd G2 D2 tau (TmVar 1) (TmVar 0) HD2 Ha Hw) as Htl.
    eapply ipv_sub_trans; [exact HIH | eapply ipv_norm_mono; exact Htl].
Qed.

Local Lemma norm_Nil_le_List_nd : forall G Delta tau xs,
  Forall (wf_fm G) Delta ->
  has_type G xs (TyList tau) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil tau)) (TmNorm xs)).
Proof.
  intros G Delta tau xs HDel Hxs.
  pose proof (is_closed_of_TyList tau (has_type_closed _ _ _ Hxs)) as Htau.
  exact (ipv_inst1 G Delta (TyList tau) xs _ HDel Hxs (norm_Nil_le_List_prv tau Htau)).
Qed.

Local Lemma norm_Prod_eta_eq_nd : forall G Delta s1 s2 p,
  Forall (wf_fm G) Delta ->
  has_type G p (TyProd s1 s2) ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmNorm p) (TmSucc (TmAdd (TmNorm (TmFst p)) (TmNorm (TmSnd p))))).
Proof.
  intros G Delta s1 s2 p HDel Hp.
  pose proof (has_type_wf_ctx _ _ _ Hp) as Hctx.
  pose proof (has_type_closed _ _ _ Hp) as HcP.
  assert (Heta : muIPV_nd G Delta (FmEq (TyProd s1 s2) p (TmPair (TmFst p) (TmSnd p))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G s1 s2 p Hp)]).
  assert (Hf_n : has_type (TyProd s1 s2 :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (ipv_eq_cong G Delta (TyProd s1 s2) TyN1 (TmNorm (TmVar 0)) p _ Hf_n Heta) as H1; unfold tm_subst0 in H1; simpl in H1.
  assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair (TmFst p) (TmSnd p))) (TmSucc (TmAdd (TmNorm (TmFst p)) (TmNorm (TmSnd p))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G s1 s2 (TmFst p) (TmSnd p) (T_Fst _ _ _ _ Hp) (T_Snd _ _ _ _ Hp))]).
  eapply ipv_eq_trans; [exact H1 | exact H2].
Qed.

Local Lemma prod_norm_lb_nd : forall G Delta s1 s2 p k1 k2,
  Forall (wf_fm G) Delta ->
  has_type G p (TyProd s1 s2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat k1) (TmNorm (TmFst p))) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat k2) (TmNorm (TmSnd p))) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat (S (k1 + k2))) (TmNorm p)).
Proof.
  intros G Delta s1 s2 p k1 k2 HDel Hp H1 H2.
  pose proof (has_type_wf_ctx _ _ _ Hp) as Hctx.
  pose proof (ipv_add_le_mono G Delta _ _ _ _ H1 H2) as Hadd.
  pose proof (ipv_succ_le_mono G Delta _ _ Hadd) as Hsucc.
  pose proof (ipv_succ_cong_nd G Delta _ _ (add_nat_nat_eq_nd k1 k2 G Delta Hctx HDel)) as Hnat.
  simpl in Hnat.
  eapply ipv_sub_eq_r; [eapply ipv_eq_sym, norm_Prod_eta_eq_nd; eauto |].
  eapply ipv_sub_eq_l; [exact Hnat | exact Hsucc].
Qed.

Local Lemma nat6_le_norm_lit_nd : forall G Delta l,
  Forall (wf_fm G) Delta ->
  has_type G l TyLit ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat 6) (TmNorm l)).
Proof.
  intros G Delta l HDel Hl.
  pose proof (has_type_wf_ctx _ _ _ Hl) as Hctx.
  change 6 with (S (3 + 2)).
  eapply prod_norm_lb_nd; [exact HDel | exact Hl | apply nat3_le_norm_n1_nd; [exact HDel | eapply T_Fst; exact Hl] |].
  eapply ipv_sub_eq_r;
    [ eapply ipv_eq_sym, norm_Two_eq_Nat2_nd; [exact HDel | eapply T_Snd; exact Hl]
    | apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_Nat; exact Hctx] ].
Qed.

Local Lemma nat12_le_norm_iclause3_nd : forall G Delta ic,
  Forall (wf_fm G) Delta ->
  has_type G ic TyIClause3 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat 12) (TmNorm ic)).
Proof.
  intros G Delta ic HDel Hic.
  pose proof (has_type_wf_ctx _ _ _ Hic) as Hctx.
  assert (Hc : has_type G (TmSnd ic) TyClause3) by (eapply T_Snd; exact Hic).
  assert (Hp2 : has_type G (TmSnd (TmSnd ic)) (TyProd TyLit TyLit)) by (eapply T_Snd; exact Hc).
  assert (H13 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat 13) (TmNorm (TmSnd (TmSnd ic))))).
  { change 13 with (S (6 + 6)).
    eapply prod_norm_lb_nd; [exact HDel | exact Hp2 | apply nat6_le_norm_lit_nd; [exact HDel | eapply T_Fst; exact Hp2] | apply nat6_le_norm_lit_nd; [exact HDel | eapply T_Snd; exact Hp2]]. }
  assert (H20 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat 20) (TmNorm (TmSnd ic)))).
  { change 20 with (S (6 + 13)).
    eapply prod_norm_lb_nd; [exact HDel | exact Hc | apply nat6_le_norm_lit_nd; [exact HDel | eapply T_Fst; exact Hc] | exact H13]. }
  assert (H24 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNat 24) (TmNorm ic))).
  { change 24 with (S (3 + 20)).
    eapply prod_norm_lb_nd; [exact HDel | exact Hic | apply nat3_le_norm_n1_nd; [exact HDel | eapply T_Fst; exact Hic] | exact H20]. }
  eapply ipv_sub_trans; [apply nat_le_nat_nd with (k2 := 24); [lia | exact Hctx | exact HDel] | exact H24].
Qed.

Local Lemma norm_cons_two_eq_s5_nd : forall G Delta b w,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo b w)) (iter_succ 5 (TmNorm w))).
Proof.
  intros G Delta b w HDel Hb Hw.
  pose proof (norm_Cons_eq_nd G Delta TyTwo b w HDel Hb Hw) as H1.
  pose proof (norm_Two_eq_Nat2_nd G Delta b HDel Hb) as H2.
  pose proof (ipv_add_cong_nd G Delta _ _ _ _ H2 (ND_EqI _ _ _ _ _ _ HDel (T_Norm _ _ _ Hw))) as H3.
  pose proof (add_nat_l_eq_iter_succ_nd 2 G Delta (TmNorm w) HDel (T_Norm _ _ _ Hw)) as H4.
  eapply ipv_eq_trans; [exact H1 |].
  change (iter_succ 5 (TmNorm w)) with (iter_succ 3 (iter_succ 2 (TmNorm w))).
  apply (iter_succ_eq_cong_nd 3); eapply ipv_eq_trans; [exact H3 | exact H4].
Qed.

Local Lemma norm_cons1_two_le_cons_iclause3_nd : forall G Delta b0 r ic rest,
  Forall (wf_fm G) Delta ->
  has_type G b0 TyTwo ->
  has_type G r TyW2 ->
  has_type G ic TyIClause3 ->
  has_type G rest TyCNF3 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm rest)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo b0 r)) (TmNorm (TmCons TyIClause3 ic rest))).
Proof.
  intros G Delta b0 r ic rest HDel Hb0 Hr Hic Hrest Hr_le.
  pose proof (has_type_wf_ctx _ _ _ Hb0) as Hctx.
  assert (Hb_le_ic : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm b0) (TmNorm ic))).
  { eapply ipv_sub_eq_l; [eapply ipv_eq_sym, norm_Two_eq_Nat2_nd; auto |].
    eapply ipv_sub_trans; [apply nat_le_nat_nd with (k2 := 12); [lia | exact Hctx | exact HDel] | apply nat12_le_norm_iclause3_nd; auto]. }
  pose proof (iter_succ_le_mono_nd 3 G Delta _ _ (ipv_add_le_mono G Delta _ _ _ _ Hb_le_ic Hr_le)) as Hle.
  eapply ipv_sub_eq_r; [eapply ipv_eq_sym, norm_Cons_eq_nd; auto |].
  eapply ipv_sub_eq_l; [eapply ipv_eq_sym, norm_Cons_eq_nd; auto | exact Hle].
Qed.

Local Lemma norm_cons3_two_le_cons_iclause3_nd : forall G Delta b1 b2 b3 r ic rest,
  Forall (wf_fm G) Delta ->
  has_type G b1 TyTwo ->
  has_type G b2 TyTwo ->
  has_type G b3 TyTwo ->
  has_type G r TyW2 ->
  has_type G ic TyIClause3 ->
  has_type G rest TyCNF3 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm rest)) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (TmCons TyTwo b1 (TmCons TyTwo b2 (TmCons TyTwo b3 r))))
      (TmNorm (TmCons TyIClause3 ic rest))).
Proof.
  intros G Delta b1 b2 b3 r ic rest HDel Hb1 Hb2 Hb3 Hr Hic Hrest Hr_le.
  assert (Hc3 : has_type G (TmCons TyTwo b3 r) TyW2) by (apply has_type_Cons; auto).
  assert (Hc2 : has_type G (TmCons TyTwo b2 (TmCons TyTwo b3 r)) TyW2) by (apply has_type_Cons; auto).
  pose proof (norm_cons_two_eq_s5_nd G Delta b1 _ HDel Hb1 Hc2) as E1.
  pose proof (norm_cons_two_eq_s5_nd G Delta b2 _ HDel Hb2 Hc3) as E2.
  pose proof (norm_cons_two_eq_s5_nd G Delta b3 _ HDel Hb3 Hr) as E3.
  assert (E15 : muIPV_nd G Delta
                  (FmEq TyN1 (TmNorm (TmCons TyTwo b1 (TmCons TyTwo b2 (TmCons TyTwo b3 r))))
                             (iter_succ 15 (TmNorm r)))).
  { change (iter_succ 15 (TmNorm r)) with (iter_succ 5 (iter_succ 5 (iter_succ 5 (TmNorm r)))).
    eapply ipv_eq_trans; [exact E1 | apply (iter_succ_eq_cong_nd 5); eapply ipv_eq_trans; [exact E2 | apply (iter_succ_eq_cong_nd 5); exact E3]]. }
  pose proof (iter_succ_eq_cong_nd 3 G Delta _ _ (add_nat_l_eq_iter_succ_nd 12 G Delta (TmNorm r) HDel (T_Norm _ _ _ Hr))) as Eadd.
  change (iter_succ 3 (iter_succ 12 (TmNorm r))) with (iter_succ 15 (TmNorm r)) in Eadd.
  pose proof (nat12_le_norm_iclause3_nd G Delta ic HDel Hic) as H12.
  pose proof (iter_succ_le_mono_nd 3 G Delta _ _ (ipv_add_le_mono G Delta _ _ _ _ H12 Hr_le)) as Hle.
  eapply ipv_sub_eq_r; [eapply ipv_eq_sym, norm_Cons_eq_nd; auto |].
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact E15 |].
  eapply ipv_sub_eq_l; [exact Eadd | exact Hle].
Qed.

(* ========================================================================= *)
(* 6. Closed-Sort Map Identity and Generic FList Iteration Unfolding         *)
(* ========================================================================= *)

Inductive simple_closed_ty : ty -> Prop :=
| SCT_Two  : simple_closed_ty TyTwo
| SCT_N1   : simple_closed_ty TyN1
| SCT_Prod : forall a b, simple_closed_ty a -> simple_closed_ty b -> simple_closed_ty (TyProd a b).

Local Lemma sct_closed : forall s, simple_closed_ty s -> is_closed s = true.
Proof.
  induction 1; [reflexivity | reflexivity | apply is_closed_Prod; assumption].
Qed.

Local Lemma sct_wf_ty1 : forall s, simple_closed_ty s -> wf_ty 1 s = true.
Proof.
  intros s Hs; apply is_closed_wf_ty, sct_closed; exact Hs.
Qed.

Local Lemma sct_ty_inst1 : forall s arg, simple_closed_ty s -> ty_inst [arg] s = s.
Proof.
  intros s arg Hs; unfold ty_inst; apply ty_subst_closed, sct_closed; exact Hs.
Qed.

Local Lemma map_TyN1_zero_nd : forall G Delta alpha beta br,
  is_closed alpha = true ->
  is_closed beta = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G [alpha] [beta] [br] ->
  muIPV_nd G Delta (FmEq TyN1 (TmMap TyN1 TmZeroN1 [br]) TmZeroN1).
Proof.
  intros G Delta alpha beta br Halp Hbet HDel Hbr.
  inversion Hbr as [| G0 a0 b0 s0 al0 be0 bs0 Hbr0 Hnil]; subst.
  pose proof (has_type_wf_ctx _ _ _ Hbr0) as Hctx1.
  unfold wf_ctx in Hctx1; simpl in Hctx1; apply andb_true_iff in Hctx1 as [_ Hctx].
  set (rec_br := TmMap TyN1 (TmVar 0) [tm_ren (up_ren S) br]).
  set (bs2 := [rec_br; br]).
  assert (Hbr_ren : has_type_branches (TyN1 :: G) [alpha] [beta] [tm_ren (up_ren S) br]).
  { change [tm_ren (up_ren S) br] with (map (tm_ren (up_ren S)) [br]).
    eapply (proj2 has_type_ren_mut);
      [ exact Hbr
      | apply wf_ctx_cons; [reflexivity | exact Hctx]
      | simpl; rewrite Halp; reflexivity
      | intros x a Hx; simpl; exact Hx ]. }
  assert (Hrec : has_type (TyN1 :: G) rec_br TyN1).
  { unfold rec_br; change TyN1 with (ty_inst [beta] TyN1) at 2.
    apply (T_Map (TyN1 :: G) TyN1 [alpha] [beta] (TmVar 0) [tm_ren (up_ren S) br]);
      [ apply wf_ctx_cons; [reflexivity | exact Hctx]
      | reflexivity
      | simpl; rewrite Halp; reflexivity
      | simpl; rewrite Hbet; reflexivity
      | reflexivity
      | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]
      | exact Hbr_ren ]. }
  assert (Hbr2 : has_type_branches G [TyN1; alpha] [TyN1; beta] bs2)
    by (apply TB_Cons; [exact Hrec | exact Hbr]).
  assert (Hv0 : has_type G (TmInl TyOne TyN1 TmUnit) (unfold_mu FN1))
    by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  assert (Hmu : muIPV_nd G Delta
                  (FmEq TyN1 (TmMap TyN1 TmZeroN1 [br])
                             (TmIn FN1 (TmMap FN1 (TmInl TyOne TyN1 TmUnit) bs2)))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_Mu Intuitionistic G FN1 [alpha] [beta] [br] (TmInl TyOne TyN1 TmUnit)
             Hctx eq_refl
             ltac:(simpl; rewrite Halp; reflexivity)
             ltac:(simpl; rewrite Hbet; reflexivity)
             eq_refl Hbr Hv0). }
  assert (Hsum : muIPV_nd G Delta
                   (FmEq (TySum TyOne TyN1)
                     (TmMap FN1 (TmInl TyOne TyN1 TmUnit) bs2)
                     (TmInl TyOne TyN1 (TmMap TyOne TmUnit bs2)))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1; alpha] [TyN1; beta] bs2 TmUnit
             Hctx eq_refl eq_refl
             ltac:(simpl; rewrite Halp; reflexivity)
             ltac:(simpl; rewrite Hbet; reflexivity)
             eq_refl Hbr2 (T_Unit G Hctx)). }
  assert (Hone : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit bs2) TmUnit)).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_One Intuitionistic G [TyN1; alpha] [TyN1; beta] bs2
             Hctx
             ltac:(simpl; rewrite Halp; reflexivity)
             ltac:(simpl; rewrite Hbet; reflexivity)
             eq_refl Hbr2). }
  assert (Hf_in_inl : has_type (TyOne :: G) (TmIn FN1 (TmInl TyOne TyN1 (TmVar 0))) TyN1)
    by (apply T_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
  assert (Hf_in : has_type (unfold_mu FN1 :: G) (TmIn FN1 (TmVar 0)) TyN1)
    by (apply T_In; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta (unfold_mu FN1) TyN1 (TmIn FN1 (TmVar 0)) _ _ Hf_in Hsum) as Hsum_in; unfold tm_subst0 in Hsum_in; simpl in Hsum_in.
  pose proof (ipv_eq_cong G Delta TyOne TyN1 (TmIn FN1 (TmInl TyOne TyN1 (TmVar 0))) _ _ Hf_in_inl Hone) as Hone_in; unfold tm_subst0 in Hone_in; simpl in Hone_in.
  eapply ipv_eq_trans; [exact Hmu | eapply ipv_eq_trans; [exact Hsum_in | exact Hone_in]].
Qed.

Local Lemma map_TyN1_succ_nd : forall G Delta alpha beta br k,
  is_closed alpha = true ->
  is_closed beta = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G [alpha] [beta] [br] ->
  has_type G k TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmMap TyN1 (TmSucc k) [br]) (TmSucc (TmMap TyN1 k [br]))).
Proof.
  intros G Delta alpha beta br k Halp Hbet HDel Hbr Hk.
  pose proof (has_type_wf_ctx _ _ _ Hk) as Hctx.
  set (rec_br := TmMap TyN1 (TmVar 0) [tm_ren (up_ren S) br]).
  set (bs2 := [rec_br; br]).
  assert (Hbr_ren : has_type_branches (TyN1 :: G) [alpha] [beta] [tm_ren (up_ren S) br]).
  { change [tm_ren (up_ren S) br] with (map (tm_ren (up_ren S)) [br]).
    eapply (proj2 has_type_ren_mut);
      [ exact Hbr
      | apply wf_ctx_cons; [reflexivity | exact Hctx]
      | simpl; rewrite Halp; reflexivity
      | intros x a Hx; simpl; exact Hx ]. }
  assert (Hrec : has_type (TyN1 :: G) rec_br TyN1).
  { unfold rec_br; change TyN1 with (ty_inst [beta] TyN1) at 2.
    apply (T_Map (TyN1 :: G) TyN1 [alpha] [beta] (TmVar 0) [tm_ren (up_ren S) br]);
      [ apply wf_ctx_cons; [reflexivity | exact Hctx]
      | reflexivity
      | simpl; rewrite Halp; reflexivity
      | simpl; rewrite Hbet; reflexivity
      | reflexivity
      | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]
      | exact Hbr_ren ]. }
  assert (Hbr2 : has_type_branches G [TyN1; alpha] [TyN1; beta] bs2)
    by (apply TB_Cons; [exact Hrec | exact Hbr]).
  assert (Hvk : has_type G (TmInr TyOne TyN1 k) (unfold_mu FN1))
    by (apply T_Inr; [reflexivity | exact Hk]).
  assert (Hmu : muIPV_nd G Delta
                  (FmEq TyN1 (TmMap TyN1 (TmSucc k) [br])
                             (TmIn FN1 (TmMap FN1 (TmInr TyOne TyN1 k) bs2)))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_Mu Intuitionistic G FN1 [alpha] [beta] [br] (TmInr TyOne TyN1 k)
             Hctx eq_refl
             ltac:(simpl; rewrite Halp; reflexivity)
             ltac:(simpl; rewrite Hbet; reflexivity)
             eq_refl Hbr Hvk). }
  assert (Hsum : muIPV_nd G Delta
                   (FmEq (TySum TyOne TyN1)
                     (TmMap FN1 (TmInr TyOne TyN1 k) bs2)
                     (TmInr TyOne TyN1 (TmMap (TyVar 0) k bs2)))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumR Intuitionistic G TyOne (TyVar 0) [TyN1; alpha] [TyN1; beta] bs2 k
             Hctx eq_refl eq_refl
             ltac:(simpl; rewrite Halp; reflexivity)
             ltac:(simpl; rewrite Hbet; reflexivity)
             eq_refl Hbr2 Hk). }
  assert (Hvar : muIPV_nd G Delta (FmEq TyN1 (TmMap (TyVar 0) k bs2) (TmMap TyN1 k [br]))).
  { assert (Hsub_rec : tm_subst0 k rec_br = TmMap TyN1 k [br])
      by (unfold rec_br, tm_subst0; simpl; do 2 f_equal; apply tm_subst0_up_ren_S).
    rewrite <- Hsub_rec.
    apply ND_Ax; [exact HDel |].
    exact (Ax_D5_Var Intuitionistic G [TyN1; alpha] [TyN1; beta] bs2 0 TyN1 TyN1 rec_br k
             Hctx
             ltac:(simpl; rewrite Halp; reflexivity)
             ltac:(simpl; rewrite Hbet; reflexivity)
             eq_refl Hbr2 eq_refl eq_refl eq_refl Hk). }
  assert (Hf_in : has_type (unfold_mu FN1 :: G) (TmIn FN1 (TmVar 0)) TyN1)
    by (apply T_In; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta (unfold_mu FN1) TyN1 (TmIn FN1 (TmVar 0)) _ _ Hf_in Hsum) as Hsum_in; unfold tm_subst0 in Hsum_in; simpl in Hsum_in.
  pose proof (ipv_succ_cong_nd G Delta _ _ Hvar) as Hvar_s.
  eapply ipv_eq_trans; [exact Hmu | eapply ipv_eq_trans; [exact Hsum_in | exact Hvar_s]].
Qed.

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
  set (br1 := tm_ren (up_ren S) br).
  assert (Hbr1 : has_type_branches (TyN1 :: G) [alpha] [beta] [br1]).
  { unfold br1; change [tm_ren (up_ren S) br] with (map (tm_ren (up_ren S)) [br]).
    eapply (proj2 has_type_ren_mut);
      [ exact Hbr
      | apply wf_ctx_cons; [reflexivity | exact Hctx]
      | simpl; rewrite Halp; reflexivity
      | intros x a Hx; simpl; exact Hx ]. }
  set (phi := FmEq TyN1 (TmMap TyN1 (TmVar 0) [br1]) (TmVar 0)).
  assert (Hwphi : wf_fm (TyN1 :: G) phi).
  { apply WF_Eq; [| apply T_Var; [apply wf_ctx_cons; auto | reflexivity]].
    change TyN1 with (ty_inst [beta] TyN1) at 2.
    apply (T_Map (TyN1 :: G) TyN1 [alpha] [beta] (TmVar 0) [br1]);
      [ apply wf_ctx_cons; auto | reflexivity
      | simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity
      | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | exact Hbr1 ]. }
  assert (Hind : muIPV_nd G Delta (n1_ind_fm phi))
    by (apply prv_to_ipv; [exact HDel | apply n1_ind_prv; [exact Hwphi | apply D0_Eq]]).
  assert (Hall : muIPV_nd G Delta (FmForall TyN1 phi)).
  { eapply ND_ImpE; [exact Hind |].
    apply ND_AndI.
    - assert (Hb_eq : fm_subst0 TmZeroN1 phi = FmEq TyN1 (TmMap TyN1 TmZeroN1 [br]) TmZeroN1)
        by (unfold phi, br1, fm_subst0; simpl; repeat f_equal; apply tm_subst0_up_ren_S).
      rewrite Hb_eq; apply (map_TyN1_zero_nd G Delta alpha beta br Halp Hbet HDel Hbr).
    - unfold n1_ind_step_fm.
      apply ND_ForallI; [reflexivity | exact Hctx | exact HDel |].
      assert (Hs_eq : fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi =
                      FmEq TyN1 (TmMap TyN1 (TmSucc (TmVar 0)) [br1]) (TmSucc (TmVar 0))).
      { unfold phi, br1; simpl; repeat f_equal.
        rewrite tm_subst_ren, tm_ren_as_subst; apply tm_subst_ext; intros [|i]; reflexivity. }
      rewrite Hs_eq.
      apply ND_ImpI; [exact Hwphi |].
      set (D1 := phi :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm (TyN1 :: G)) D1)
        by (constructor; [exact Hwphi | apply Forall_map_fm_shift; auto]).
      assert (Hx0 : has_type (TyN1 :: G) (TmVar 0) TyN1)
        by (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      eapply ipv_eq_trans;
        [ apply (map_TyN1_succ_nd (TyN1 :: G) D1 alpha beta br1 (TmVar 0) Halp Hbet HD1 Hbr1 Hx0)
        | apply ipv_succ_cong_nd, ND_Hyp; [apply wf_ctx_cons; auto | exact HD1 | left; reflexivity] ]. }
  pose proof (ND_ForallE _ _ _ _ TyN1 phi n Hn Hall) as Hinst.
  assert (Hn_eq : fm_subst0 n phi = FmEq TyN1 (TmMap TyN1 n [br]) n)
    by (unfold phi, br1, fm_subst0; simpl; repeat f_equal; apply tm_subst0_up_ren_S).
  rewrite Hn_eq in Hinst; exact Hinst.
Qed.

Local Lemma map_sct_id_nd : forall s,
  simple_closed_ty s ->
  forall G Delta alpha beta br x,
    is_closed alpha = true ->
    is_closed beta = true ->
    Forall (wf_fm G) Delta ->
    has_type_branches G [alpha] [beta] [br] ->
    has_type G x s ->
    muIPV_nd G Delta (FmEq s (TmMap s x [br]) x).
Proof.
  intros s Hs; induction Hs as [| | s1 s2 Hs1 IH1 Hs2 IH2];
    intros G Delta alpha beta br x Halp Hbet HDel Hbr Hx.
  - apply (map_TyTwo_id_nd G Delta alpha beta br x Halp Hbet HDel Hbr Hx).
  - apply (map_TyN1_id_nd G Delta alpha beta br x Halp Hbet HDel Hbr Hx).
  - pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
    pose proof (sct_closed s1 Hs1) as Hc1.
    pose proof (sct_closed s2 Hs2) as Hc2.
    pose proof (is_closed_Prod s1 s2 Hc1 Hc2) as HcP.
    assert (Hx1 : has_type G (TmFst x) s1) by (eapply T_Fst; exact Hx).
    assert (Hx2 : has_type G (TmSnd x) s2) by (eapply T_Snd; exact Hx).
    assert (Heta : muIPV_nd G Delta (FmEq (TyProd s1 s2) x (TmPair (TmFst x) (TmSnd x))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G s1 s2 x Hx)]).
    set (br1 := tm_ren (up_ren S) br).
    assert (Hbr1 : has_type_branches (TyProd s1 s2 :: G) [alpha] [beta] [br1]).
    { unfold br1; change [tm_ren (up_ren S) br] with (map (tm_ren (up_ren S)) [br]).
      eapply (proj2 has_type_ren_mut);
        [ exact Hbr
        | apply wf_ctx_cons; auto
        | simpl; rewrite Halp; reflexivity
        | intros i ty Hi; simpl; exact Hi ]. }
    assert (Hf_m : has_type (TyProd s1 s2 :: G) (TmMap (TyProd s1 s2) (TmVar 0) [br1]) (TyProd s1 s2)).
    { replace (TyProd s1 s2) with (ty_inst [beta] (TyProd s1 s2)) at 3
        by (apply (sct_ty_inst1 (TyProd s1 s2) beta (SCT_Prod s1 s2 Hs1 Hs2))).
      apply (T_Map (TyProd s1 s2 :: G) (TyProd s1 s2) [alpha] [beta] (TmVar 0) [br1]);
        [ apply wf_ctx_cons; auto
        | apply (sct_wf_ty1 (TyProd s1 s2) (SCT_Prod s1 s2 Hs1 Hs2))
        | simpl; rewrite Halp; reflexivity
        | simpl; rewrite Hbet; reflexivity
        | reflexivity
        | rewrite (sct_ty_inst1 (TyProd s1 s2) alpha (SCT_Prod s1 s2 Hs1 Hs2)); apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
        | exact Hbr1 ]. }
    pose proof (ipv_eq_cong G Delta (TyProd s1 s2) (TyProd s1 s2)
                  (TmMap (TyProd s1 s2) (TmVar 0) [br1]) x (TmPair (TmFst x) (TmSnd x)) Hf_m Heta) as Hc_eta.
    assert (Hsub_m : forall z, tm_subst0 z (TmMap (TyProd s1 s2) (TmVar 0) [br1]) = TmMap (TyProd s1 s2) z [br])
      by (intro z; unfold br1, tm_subst0; simpl; do 2 f_equal; apply tm_subst0_up_ren_S).
    rewrite !Hsub_m in Hc_eta.
    assert (HD5p : muIPV_nd G Delta
                     (FmEq (TyProd (ty_inst [beta] s1) (ty_inst [beta] s2))
                       (TmMap (TyProd s1 s2) (TmPair (TmFst x) (TmSnd x)) [br])
                       (TmPair (TmMap s1 (TmFst x) [br]) (TmMap s2 (TmSnd x) [br])))).
    { apply ND_Ax; [exact HDel |].
      apply (Ax_D5_Prod Intuitionistic G s1 s2 [alpha] [beta] [br] (TmFst x) (TmSnd x)
               Hctx (sct_wf_ty1 s1 Hs1) (sct_wf_ty1 s2 Hs2));
        [ simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity | exact Hbr
        | rewrite (sct_ty_inst1 s1 alpha Hs1); exact Hx1
        | rewrite (sct_ty_inst1 s2 alpha Hs2); exact Hx2 ]. }
    rewrite (sct_ty_inst1 s1 beta Hs1), (sct_ty_inst1 s2 beta Hs2) in HD5p.
    pose proof (IH1 G Delta alpha beta br (TmFst x) Halp Hbet HDel Hbr Hx1) as E1.
    pose proof (IH2 G Delta alpha beta br (TmSnd x) Halp Hbet HDel Hbr Hx2) as E2.
    eapply ipv_eq_trans; [exact Hc_eta |].
    eapply ipv_eq_trans; [exact HD5p |].
    eapply ipv_eq_trans; [apply ipv_pair_cong_nd; [exact E1 | exact E2] | apply ipv_eq_sym; exact Heta].
Qed.

Local Definition proj_sub : nat -> tm :=
  scons (TmFst (TmVar 0)) (scons (TmSnd (TmVar 0)) (fun j => TmVar (S (S j)))).

Local Lemma has_type_proj_sub_K : forall G tau sigma K,
  is_closed tau = true ->
  is_closed sigma = true ->
  has_type (tau :: sigma :: G) K sigma ->
  has_type (TyProd tau sigma :: TySum TyOne (TyProd tau sigma) :: G) (tm_subst proj_sub K) sigma.
Proof.
  intros G tau sigma K Htau Hsig HK.
  pose proof (has_type_wf_ctx _ _ _ HK) as Hctx0.
  unfold wf_ctx in Hctx0; simpl in Hctx0.
  apply andb_true_iff in Hctx0 as [_ Hctx0]; apply andb_true_iff in Hctx0 as [_ Hctx].
  pose proof (is_closed_Prod tau sigma Htau Hsig) as HcP.
  pose proof (is_closed_Sum TyOne (TyProd tau sigma) eq_refl HcP) as HcS.
  set (G2 := TyProd tau sigma :: TySum TyOne (TyProd tau sigma) :: G).
  assert (Hctx2 : wf_ctx G2 = true) by (unfold G2; repeat (apply wf_ctx_cons; auto)).
  apply (has_type_subst (tau :: sigma :: G) G2 proj_sub K sigma HK Hctx2).
  intros [| [|j]] ty Hnth; simpl in *.
  - inversion Hnth; subst; eapply T_Fst; apply T_Var; [exact Hctx2 | reflexivity].
  - inversion Hnth; subst; eapply T_Snd; apply T_Var; [exact Hctx2 | reflexivity].
  - apply T_Var; [exact Hctx2 | exact Hnth].
Qed.

Local Lemma has_type_flist_step : forall G tau sigma nil_res cons_res,
  is_closed tau = true ->
  is_closed sigma = true ->
  has_type G nil_res sigma ->
  (forall xi, tm_ren xi nil_res = nil_res) ->
  has_type (TyProd tau sigma :: TySum TyOne (TyProd tau sigma) :: G) cons_res sigma ->
  has_type (ty_subst0 sigma (FList tau) :: G) (TmCase (TmVar 0) nil_res cons_res) sigma.
Proof.
  intros G tau sigma nil_res cons_res Htau Hsig Hnil Hnil_ren Hcons.
  pose proof (has_type_wf_ctx _ _ _ Hnil) as Hctx.
  pose proof (is_closed_Prod tau sigma Htau Hsig) as HcP.
  pose proof (is_closed_Sum TyOne (TyProd tau sigma) eq_refl HcP) as HcS.
  rewrite ty_subst0_FList.
  apply T_Case with (sigma := TyOne) (tau := TyProd tau sigma).
  - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
  - rewrite <- (Hnil_ren S); apply has_type_weaken; [reflexivity |].
    rewrite <- (Hnil_ren S); apply has_type_weaken; [exact HcS | exact Hnil].
  - exact Hcons.
Qed.

Local Lemma flist_iter_unfold_nil_nd : forall G Delta tau sigma rho_b nil_res cons_res b,
  is_closed tau = true ->
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G nil_res sigma ->
  (forall xi, tm_ren xi nil_res = nil_res) ->
  (forall sub, tm_subst sub nil_res = nil_res) ->
  has_type (TyProd tau sigma :: TySum TyOne (TyProd tau sigma) :: G) cons_res sigma ->
  has_type G b rho_b ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm nil_res) (TmNorm b)) ->
  muIPV_nd G Delta
    (FmEq sigma (TmIter (FList tau) sigma (TmNil tau) (TmCase (TmVar 0) nil_res cons_res) b) nil_res).
Proof.
  intros G Delta tau sigma rho_b nil_res cons_res b Htau Hsig HDel Hnil Hnil_ren Hnil_sub Hcons Hb Hbound.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (is_closed_Prod tau sigma Htau Hsig) as HcPs.
  pose proof (is_closed_Prod tau (TyList tau) Htau HcL) as HcPL.
  set (step := TmCase (TmVar 0) nil_res cons_res).
  assert (Hstep : has_type (ty_subst0 sigma (FList tau) :: G) step sigma)
    by (apply has_type_flist_step; auto).
  set (br := TmIter (FList tau) sigma (TmVar 0) (tm_ren (up_ren S) step) (tm_shift b)).
  assert (Hbr : has_type_branches G [TyList tau] [sigma] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br; eapply T_Iter;
      [ exact Hsig
      | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply (has_type_ren (ty_subst0 sigma (FList tau) :: G) (ty_subst0 sigma (FList tau) :: TyList tau :: G) (up_ren S) step sigma Hstep);
          [apply wf_ctx_cons; [apply is_closed_subst0; auto | apply wf_ctx_cons; auto] | intros [|i] ty Hi; exact Hi]
      | apply has_type_weaken; eauto ]. }
  assert (Hwf_sh : wf_ty 1 (ty_shift tau) = true)
    by (unfold ty_shift; apply (wf_ty_ren tau 0 1 S Htau); intros; lia).
  assert (Hwf2 : wf_ty 1 (TyProd (ty_shift tau) (TyVar 0)) = true)
    by (simpl; rewrite Hwf_sh; reflexivity).
  assert (HD5 : muIPV_nd G Delta
                  (FmEq (TySum (ty_inst [sigma] TyOne) (ty_inst [sigma] (TyProd (ty_shift tau) (TyVar 0))))
                    (TmMap (FList tau)
                      (TmInl (ty_inst [TyList tau] TyOne) (ty_inst [TyList tau] (TyProd (ty_shift tau) (TyVar 0))) TmUnit)
                      [br])
                    (TmInl (ty_inst [sigma] TyOne) (ty_inst [sigma] (TyProd (ty_shift tau) (TyVar 0)))
                      (TmMap TyOne TmUnit [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift tau) (TyVar 0)) [TyList tau] [sigma] [br] TmUnit Hctx eq_refl Hwf2);
      [simpl; rewrite HcL; reflexivity | simpl; rewrite Hsig; reflexivity | reflexivity | exact Hbr | apply T_Unit; exact Hctx]. }
  rewrite !ty_inst1_FList_R in HD5;
    change (ty_inst [sigma] TyOne) with TyOne in HD5;
    change (ty_inst [TyList tau] TyOne) with TyOne in HD5.
  assert (Hm1 : has_type G (TmMap TyOne TmUnit [br]) TyOne).
  { change TyOne with (ty_inst [sigma] TyOne) at 2.
    apply (T_Map G TyOne [TyList tau] [sigma] TmUnit [br] Hctx eq_refl);
      [simpl; rewrite HcL; reflexivity | simpl; rewrite Hsig; reflexivity | reflexivity | apply T_Unit; exact Hctx | exact Hbr]. }
  assert (Hstep' : has_type (TySum TyOne (TyProd tau sigma) :: G) step sigma)
    by (rewrite <- ty_subst0_FList; exact Hstep).
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd tau sigma)) sigma step _ _ Hstep' HD5) as Hcong.
  set (m1 := TmMap TyOne TmUnit [br]) in *.
  set (I := TmInl TyOne (TyProd tau sigma) m1) in *.
  assert (Hsub_step : tm_subst0 I step = TmCase I nil_res (tm_subst (up_tm (scons I TmVar)) cons_res))
    by (unfold step, tm_subst0; cbn [tm_subst scons]; rewrite Hnil_sub; reflexivity).
  assert (Hcons' : has_type (TyProd tau sigma :: G) (tm_subst (up_tm (scons I TmVar)) cons_res) sigma).
  { apply (has_type_subst (TyProd tau sigma :: TySum TyOne (TyProd tau sigma) :: G) (TyProd tau sigma :: G) _ cons_res sigma Hcons (wf_ctx_cons _ _ HcPs Hctx)).
    intros [| [|i]] ty Hnth; cbn [nth_error] in Hnth; cbn [up_tm scons].
    - inversion Hnth; subst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
    - inversion Hnth; subst; apply has_type_weaken; [exact HcPs | apply T_Inl; [exact HcPs | exact Hm1]].
    - simpl; apply T_Var; [apply wf_ctx_cons; auto | exact Hnth]. }
  assert (Hnil1 : has_type (TyOne :: G) nil_res sigma)
    by (rewrite <- (Hnil_ren S); apply has_type_weaken; [reflexivity | exact Hnil]).
  assert (Hbeta : muIPV_nd G Delta (FmEq sigma (tm_subst0 I step) nil_res)).
  { rewrite Hsub_step.
    replace nil_res with (tm_subst0 m1 nil_res) at 2 by (unfold tm_subst0; apply Hnil_sub).
    apply ND_Ax; [exact HDel | apply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd tau sigma) sigma m1 nil_res _ HcPs Hm1 Hnil1 Hcons')]. }
  assert (Hcand_eq : muIPV_nd G Delta
                       (FmEq sigma (iter_step_cand (FList tau) sigma (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) step b) nil_res))
    by (unfold iter_step_cand; eapply ipv_eq_trans; [exact Hcong | exact Hbeta]).
  assert (Hf_n : has_type (sigma :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (ipv_eq_cong G Delta sigma TyN1 (TmNorm (TmVar 0)) _ _ Hf_n Hcand_eq) as Hncand; unfold tm_subst0 in Hncand; simpl in Hncand.
  assert (Hguard : muIPV_nd G Delta
                     (FmSub TyN1 TyN1 (TmNorm (iter_step_cand (FList tau) sigma (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) step b)) (TmNorm b)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hncand | exact Hbound]).
  assert (Hv0 : has_type G (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inl; [exact HcPL | apply T_Unit; exact Hctx]).
  assert (HI1 : muIPV_nd G Delta
                  (FmEq sigma (TmIter (FList tau) sigma (TmNil tau) step b)
                              (iter_step_cand (FList tau) sigma (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) step b))).
  { eapply ND_ImpE;
      [ apply ND_Ax; [exact HDel | exact (Ax_I1 Intuitionistic G (FList tau) sigma rho_b _ step b HcL Hsig Hv0 Hstep Hb)]
      | exact Hguard ]. }
  eapply ipv_eq_trans; [exact HI1 | exact Hcand_eq].
Qed.

Local Lemma flist_iter_unfold_cons_nd : forall G Delta tau sigma rho_b nil_res cons_res K a w b,
  simple_closed_ty tau ->
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G nil_res sigma ->
  (forall xi, tm_ren xi nil_res = nil_res) ->
  (forall sub, tm_subst sub nil_res = nil_res) ->
  has_type (tau :: sigma :: G) K sigma ->
  cons_res = tm_subst proj_sub K ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  has_type G b rho_b ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (tm_subst (scons a (scons (TmIter (FList tau) sigma w (TmCase (TmVar 0) nil_res cons_res) b) TmVar)) K))
      (TmNorm b)) ->
  muIPV_nd G Delta
    (FmEq sigma
      (TmIter (FList tau) sigma (TmCons tau a w) (TmCase (TmVar 0) nil_res cons_res) b)
      (tm_subst (scons a (scons (TmIter (FList tau) sigma w (TmCase (TmVar 0) nil_res cons_res) b) TmVar)) K)).
Proof.
  intros G Delta tau sigma rho_b nil_res cons_res K a w b Hsct Hsig HDel Hnil Hnil_ren Hnil_sub HK Hcons_eq Ha Hw Hb Hbound.
  pose proof (sct_closed tau Hsct) as Htau.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (is_closed_Prod tau sigma Htau Hsig) as HcPs.
  assert (Hcons : has_type (TyProd tau sigma :: TySum TyOne (TyProd tau sigma) :: G) cons_res sigma)
    by (rewrite Hcons_eq; apply has_type_proj_sub_K; auto).
  set (step := TmCase (TmVar 0) nil_res cons_res).
  assert (Hstep : has_type (ty_subst0 sigma (FList tau) :: G) step sigma)
    by (apply has_type_flist_step; auto).
  set (r_w := TmIter (FList tau) sigma w step b).
  assert (Hrw : has_type G r_w sigma) by (unfold r_w; eapply T_Iter; eauto).
  set (br := TmIter (FList tau) sigma (TmVar 0) (tm_ren (up_ren S) step) (tm_shift b)).
  assert (Hbr : has_type_branches G [TyList tau] [sigma] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br; eapply T_Iter;
      [ exact Hsig
      | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply (has_type_ren (ty_subst0 sigma (FList tau) :: G) (ty_subst0 sigma (FList tau) :: TyList tau :: G) (up_ren S) step sigma Hstep);
          [apply wf_ctx_cons; [apply is_closed_subst0; auto | apply wf_ctx_cons; auto] | intros [|i] ty Hi; exact Hi]
      | apply has_type_weaken; eauto ]. }
  assert (Hwf_sh : wf_ty 1 (ty_shift tau) = true)
    by (unfold ty_shift; apply (wf_ty_ren tau 0 1 S Htau); intros; lia).
  assert (Hwf2 : wf_ty 1 (TyProd (ty_shift tau) (TyVar 0)) = true)
    by (simpl; rewrite Hwf_sh; reflexivity).
  assert (Hp_aw : has_type G (TmPair a w) (ty_inst [TyList tau] (TyProd (ty_shift tau) (TyVar 0))))
    by (rewrite ty_inst1_FList_R; apply T_Pair; auto).
  assert (HD5r : muIPV_nd G Delta
                   (FmEq (TySum (ty_inst [sigma] TyOne) (ty_inst [sigma] (TyProd (ty_shift tau) (TyVar 0))))
                     (TmMap (FList tau)
                       (TmInr (ty_inst [TyList tau] TyOne) (ty_inst [TyList tau] (TyProd (ty_shift tau) (TyVar 0))) (TmPair a w))
                       [br])
                     (TmInr (ty_inst [sigma] TyOne) (ty_inst [sigma] (TyProd (ty_shift tau) (TyVar 0)))
                       (TmMap (TyProd (ty_shift tau) (TyVar 0)) (TmPair a w) [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift tau) (TyVar 0)) [TyList tau] [sigma] [br] (TmPair a w) Hctx eq_refl Hwf2);
      [simpl; rewrite HcL; reflexivity | simpl; rewrite Hsig; reflexivity | reflexivity | exact Hbr | exact Hp_aw]. }
  rewrite !ty_inst1_FList_R in HD5r;
    change (ty_inst [sigma] TyOne) with TyOne in HD5r;
    change (ty_inst [TyList tau] TyOne) with TyOne in HD5r.
  assert (HD5p : muIPV_nd G Delta
                   (FmEq (TyProd (ty_inst [sigma] (ty_shift tau)) (ty_inst [sigma] (TyVar 0)))
                     (TmMap (TyProd (ty_shift tau) (TyVar 0)) (TmPair a w) [br])
                     (TmPair (TmMap (ty_shift tau) a [br]) (TmMap (TyVar 0) w [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_Prod Intuitionistic G (ty_shift tau) (TyVar 0) [TyList tau] [sigma] [br] a w Hctx Hwf_sh eq_refl);
      [ simpl; rewrite HcL; reflexivity | simpl; rewrite Hsig; reflexivity | reflexivity | exact Hbr
      | rewrite ty_inst1_shift; exact Ha | exact Hw ]. }
  rewrite !ty_inst1_shift in HD5p; change (ty_inst [sigma] (TyVar 0)) with sigma in HD5p.
  assert (HD5a : muIPV_nd G Delta (FmEq tau (TmMap (ty_shift tau) a [br]) a)).
  { rewrite (ty_shift_closed tau Htau).
    apply (map_sct_id_nd tau Hsct G Delta (TyList tau) sigma br a HcL Hsig HDel Hbr Ha). }
  assert (HD5w : muIPV_nd G Delta (FmEq sigma (TmMap (TyVar 0) w [br]) r_w)).
  { assert (Hsub_br : tm_subst0 w br = r_w)
      by (unfold br, r_w, tm_subst0; cbn [tm_subst scons]; rewrite tm_subst0_up_ren_S;
          change (tm_subst (scons w TmVar) (tm_shift b)) with (tm_subst0 w (tm_shift b));
          rewrite tm_subst0_shift; reflexivity).
    rewrite <- Hsub_br.
    apply ND_Ax; [exact HDel |].
    apply (Ax_D5_Var Intuitionistic G [TyList tau] [sigma] [br] 0 (TyList tau) sigma br w Hctx);
      [simpl; rewrite HcL; reflexivity | simpl; rewrite Hsig; reflexivity | reflexivity | exact Hbr | reflexivity | reflexivity | reflexivity | exact Hw]. }
  assert (Hpair_eq : muIPV_nd G Delta
                       (FmEq (TyProd tau sigma)
                         (TmMap (TyProd (ty_shift tau) (TyVar 0)) (TmPair a w) [br])
                         (TmPair a r_w)))
    by (eapply ipv_eq_trans; [exact HD5p | apply ipv_pair_cong_nd; [exact HD5a | exact HD5w]]).
  assert (Hf_inr : has_type (TyProd tau sigma :: G) (TmInr TyOne (TyProd tau sigma) (TmVar 0)) (TySum TyOne (TyProd tau sigma)))
    by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta (TyProd tau sigma) (TySum TyOne (TyProd tau sigma))
                (TmInr TyOne (TyProd tau sigma) (TmVar 0)) _ _ Hf_inr Hpair_eq) as Hinr_eq; unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
  assert (Hmap_eq : muIPV_nd G Delta
                      (FmEq (TySum TyOne (TyProd tau sigma))
                        (TmMap (FList tau) (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) [br])
                        (TmInr TyOne (TyProd tau sigma) (TmPair a r_w))))
    by (eapply ipv_eq_trans; [exact HD5r | exact Hinr_eq]).
  assert (Hstep' : has_type (TySum TyOne (TyProd tau sigma) :: G) step sigma)
    by (rewrite <- ty_subst0_FList; exact Hstep).
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd tau sigma)) sigma step _ _ Hstep' Hmap_eq) as Hcong1.
  set (P := TmPair a r_w).
  set (I := TmInr TyOne (TyProd tau sigma) P).
  assert (HP : has_type G P (TyProd tau sigma)) by (apply T_Pair; auto).
  assert (Hsub_step : tm_subst0 I step = TmCase I nil_res (tm_subst (up_tm (scons I TmVar)) cons_res))
    by (unfold step, tm_subst0; cbn [tm_subst scons]; rewrite Hnil_sub; reflexivity).
  assert (Hcons' : has_type (TyProd tau sigma :: G) (tm_subst (up_tm (scons I TmVar)) cons_res) sigma).
  { apply (has_type_subst (TyProd tau sigma :: TySum TyOne (TyProd tau sigma) :: G) (TyProd tau sigma :: G) _ cons_res sigma Hcons (wf_ctx_cons _ _ HcPs Hctx)).
    intros [| [|i]] ty Hnth; cbn [nth_error] in Hnth; cbn [up_tm scons].
    - inversion Hnth; subst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
    - inversion Hnth; subst; apply has_type_weaken; [exact HcPs | apply T_Inr; [reflexivity | exact HP]].
    - simpl; apply T_Var; [apply wf_ctx_cons; auto | exact Hnth]. }
  assert (Hnil1 : has_type (TyOne :: G) nil_res sigma)
    by (rewrite <- (Hnil_ren S); apply has_type_weaken; [reflexivity | exact Hnil]).
  assert (Hbeta : muIPV_nd G Delta
                    (FmEq sigma (tm_subst0 I step) (tm_subst0 P (tm_subst (up_tm (scons I TmVar)) cons_res)))).
  { rewrite Hsub_step.
    apply ND_Ax; [exact HDel | apply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd tau sigma) sigma P nil_res _ eq_refl HP Hnil1 Hcons')]. }
  assert (Hcomp_K : tm_subst0 P (tm_subst (up_tm (scons I TmVar)) cons_res) =
                    tm_subst (scons (TmFst P) (scons (TmSnd P) TmVar)) K).
  { rewrite Hcons_eq; unfold tm_subst0; rewrite !tm_subst_comp.
    apply tm_subst_ext; intros [| [|i]]; reflexivity. }
  rewrite Hcomp_K in Hbeta.
  assert (HfstP : muIPV_nd G Delta (FmEq tau (TmFst P) a))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G tau sigma a r_w Ha Hrw)]).
  assert (HsndP : muIPV_nd G Delta (FmEq sigma (TmSnd P) r_w))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G tau sigma a r_w Ha Hrw)]).
  pose proof (ipv_eq_cong2 G Delta tau sigma sigma K _ _ _ _ HK HfstP HsndP) as Hproj_eq.
  assert (Hcand_eq : muIPV_nd G Delta
                       (FmEq sigma (iter_step_cand (FList tau) sigma (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) step b)
                                   (tm_subst (scons a (scons r_w TmVar)) K)))
    by (unfold iter_step_cand; eapply ipv_eq_trans; [exact Hcong1 | eapply ipv_eq_trans; [exact Hbeta | exact Hproj_eq]]).
  assert (Hf_n : has_type (sigma :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (ipv_eq_cong G Delta sigma TyN1 (TmNorm (TmVar 0)) _ _ Hf_n Hcand_eq) as Hncand; unfold tm_subst0 in Hncand; simpl in Hncand.
  assert (Hguard : muIPV_nd G Delta
                     (FmSub TyN1 TyN1 (TmNorm (iter_step_cand (FList tau) sigma (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) step b)) (TmNorm b)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hncand | exact Hbound]).
  assert (Hvr : has_type G (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | apply T_Pair; auto]).
  assert (HI1 : muIPV_nd G Delta
                  (FmEq sigma (TmIter (FList tau) sigma (TmCons tau a w) step b)
                              (iter_step_cand (FList tau) sigma (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) step b))).
  { eapply ND_ImpE;
      [ apply ND_Ax; [exact HDel | exact (Ax_I1 Intuitionistic G (FList tau) sigma rho_b _ step b HcL Hsig Hvr Hstep Hb)]
      | exact Hguard ]. }
  eapply ipv_eq_trans; [exact HI1 | exact Hcand_eq].
Qed.

(* ========================================================================= *)
(* 7. [IPV] Equations for w2_len and count_ff                                *)
(* ========================================================================= *)

Theorem w2_len_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 (w2_len (TmNil TyTwo)) TmZeroN1).
Proof.
  apply ipv_to_prv, list_len_nil_nd; [reflexivity | reflexivity | constructor].
Qed.

Theorem w2_len_cons :
  fp_prv __fp_ipv [TyTwo; TyW2]
    (FmEq TyN1 (w2_len (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmSucc (w2_len (TmVar 1)))).
Proof.
  apply ipv_to_prv, list_len_cons_nd;
    [constructor | apply T_Var; reflexivity | apply T_Var; reflexivity].
Qed.

Local Lemma has_type_count_ff_K : forall G,
  wf_ctx G = true ->
  has_type (TyTwo :: TyN1 :: G) count_ff_K TyN1.
Proof.
  intros G Hctx.
  unfold count_ff_K; apply T_Case with (sigma := TyOne) (tau := TyOne).
  - apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
  - apply has_type_Succ, T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
  - apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
Qed.

Local Lemma count_ff_b_nil_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff_b b (TmNil TyTwo)) TmZeroN1).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  apply (flist_iter_unfold_nil_nd G Delta TyTwo TyN1 TyW2 TmZeroN1
           (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))) b
           eq_refl eq_refl HDel (has_type_ZeroN1 G Hctx) (fun _ => eq_refl) (fun _ => eq_refl)
           (has_type_proj_sub_K G TyTwo TyN1 count_ff_K eq_refl eq_refl (has_type_count_ff_K G Hctx))
           Hb).
  eapply ipv_sub_eq_l;
    [ eapply ipv_eq_sym, norm_ZeroN1_eq_Nil_nd with (tau := TyTwo); [reflexivity | exact Hctx | exact HDel]
    | apply norm_Nil_le_List_nd; [exact HDel | exact Hb] ].
Qed.

Local Lemma count_ff_step_norm_le_nd : forall G Delta d r w,
  Forall (wf_fm G) Delta ->
  has_type G d TyTwo ->
  has_type G r TyN1 ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmNorm w)) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (TmCase d (TmSucc (tm_shift r)) (tm_shift r)))
      (TmNorm (TmCons TyTwo d w))).
Proof.
  intros G Delta d r w HDel Hd Hr Hw Hr_le.
  pose proof (has_type_wf_ctx _ _ _ Hd) as Hctx.
  assert (Hw_le_add : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmAdd (TmNorm d) (TmNorm w))))
    by (exact (ipv_inst2 G Delta TyN1 TyN1 (TmNorm d) (TmNorm w) _ HDel (T_Norm _ _ _ Hd) (T_Norm _ _ _ Hw) le_add_l_prv)).
  assert (Hr_le_add : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (TmAdd (TmNorm d) (TmNorm w))))
    by (eapply ipv_sub_trans; [exact Hr_le | exact Hw_le_add]).
  assert (Hf_case : has_type (TyTwo :: G) (TmCase (TmVar 0) (TmSucc (tm_shift (tm_shift r))) (tm_shift (tm_shift r))) TyN1).
  { apply T_Case with (sigma := TyOne) (tau := TyOne).
    - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
    - apply has_type_Succ, has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hr]].
    - apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hr]]. }
  assert (Hf_sub : forall z, tm_subst0 z (TmCase (TmVar 0) (TmSucc (tm_shift (tm_shift r))) (tm_shift (tm_shift r))) =
                             TmCase z (TmSucc (tm_shift r)) (tm_shift r)).
  { intro z; unfold tm_subst0, TmSucc; cbn [tm_subst scons]; rewrite !up_tm_tm_shift;
    change (tm_subst (scons z TmVar) (tm_shift r)) with (tm_subst0 z (tm_shift r));
    rewrite !tm_subst0_shift; reflexivity. }
  assert (Hf_n : has_type (TyN1 :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (norm_Cons_eq_nd G Delta TyTwo d w HDel Hd Hw) as Hn_cons.
  eapply ND_OrE; [exact (two_exhaust_nd G Delta d HDel Hd) | |].
  - set (D1 := FmEq TyTwo d TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hd | apply has_type_FF; exact Hctx] | exact HDel]).
    pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ d TmFF Hf_case (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as Hc1; rewrite !Hf_sub in Hc1.
    change (TmSucc (tm_shift r)) with (tm_shift (TmSucc r)) in Hc1.
    pose proof (case_two_ff_nd G D1 TyN1 (TmSucc r) r HD1 (has_type_Succ _ _ Hr) Hr) as Hc2.
    assert (Heq : muIPV_nd G D1 (FmEq TyN1 (TmCase d (TmSucc (tm_shift r)) (tm_shift r)) (TmSucc r)))
      by (eapply ipv_eq_trans; [exact Hc1 | exact Hc2]).
    pose proof (ipv_eq_cong G D1 TyN1 TyN1 (TmNorm (TmVar 0)) _ _ Hf_n Heq) as Hneq; unfold tm_subst0 in Hneq; simpl in Hneq.
    pose proof (norm_Succ_eq_nd G D1 r HD1 Hr) as Hns.
    assert (Hss : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm r))) (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm d) (TmNorm w))))))).
    { eapply ipv_sub_trans;
        [ apply (iter_succ_le_mono_nd 2); apply ipv_weaken1; [apply WF_Eq; [exact Hd | apply has_type_FF; exact Hctx] | exact Hr_le_add]
        | apply n_sub_succ_n_nd; [exact HD1 | apply has_type_Succ, has_type_Succ, T_Add; eapply T_Norm; eauto] ]. }
    eapply ipv_sub_eq_r; [eapply ipv_eq_sym, ipv_weaken1; [apply WF_Eq; [exact Hd | apply has_type_FF; exact Hctx] | exact Hn_cons] |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hneq | exact Hns] | exact Hss].
  - set (D1 := FmEq TyTwo d TmTT :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hd | apply has_type_TT; exact Hctx] | exact HDel]).
    pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ d TmTT Hf_case (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as Hc1; rewrite !Hf_sub in Hc1.
    change (TmSucc (tm_shift r)) with (tm_shift (TmSucc r)) in Hc1.
    pose proof (case_two_tt_nd G D1 TyN1 (TmSucc r) r HD1 (has_type_Succ _ _ Hr) Hr) as Hc2.
    assert (Heq : muIPV_nd G D1 (FmEq TyN1 (TmCase d (TmSucc (tm_shift r)) (tm_shift r)) r))
      by (eapply ipv_eq_trans; [exact Hc1 | exact Hc2]).
    pose proof (ipv_eq_cong G D1 TyN1 TyN1 (TmNorm (TmVar 0)) _ _ Hf_n Heq) as Hneq; unfold tm_subst0 in Hneq; simpl in Hneq.
    set (A := TmAdd (TmNorm d) (TmNorm w)).
    assert (HA : has_type G A TyN1) by (apply T_Add; eapply T_Norm; eauto).
    assert (Hsss : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmNorm r) (TmSucc (TmSucc (TmSucc A))))).
    { eapply ipv_sub_trans; [apply ipv_weaken1; [apply WF_Eq; [exact Hd | apply has_type_TT; exact Hctx] | exact Hr_le_add] |].
      eapply ipv_sub_trans; [apply n_sub_succ_n_nd; [exact HD1 | exact HA] |].
      eapply ipv_sub_trans; [apply n_sub_succ_n_nd; [exact HD1 | apply has_type_Succ; exact HA] |].
      apply n_sub_succ_n_nd; [exact HD1 | apply has_type_Succ, has_type_Succ; exact HA]. }
    eapply ipv_sub_eq_r; [eapply ipv_eq_sym, ipv_weaken1; [apply WF_Eq; [exact Hd | apply has_type_TT; exact Hctx] | exact Hn_cons] |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hneq | exact Hsss].
Qed.

Local Lemma count_ff_b_norm_le_prv :
  muIPV_prv [TyW2; TyW2]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
           (FmSub TyN1 TyN1 (TmNorm (count_ff_b (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))).
Proof.
  apply (list_ind_apply [TyW2] TyTwo
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                  (FmSub TyN1 TyN1 (TmNorm (count_ff_b (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0))))
           eq_refl).
  - apply WF_Imp; apply WF_Sub; eapply T_Norm;
      try (apply T_Var; reflexivity);
      eapply has_type_count_ff_b; apply T_Var; reflexivity.
  - apply D0_Imp; apply D0_Sub.
  - unfold fm_subst0; simpl.
    assert (Hb : has_type [TyW2] (TmVar 0) TyW2) by (apply T_Var; reflexivity).
    assert (Hnil : has_type [TyW2] (TmNil TyTwo) TyW2) by (apply has_type_Nil; reflexivity).
    apply ND_ImpI; [apply WF_Sub; eapply T_Norm; eauto |].
    set (D := [FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0))]).
    assert (HD : Forall (wf_fm [TyW2]) D) by (constructor; [apply WF_Sub; eapply T_Norm; eauto | constructor]).
    pose proof (count_ff_b_nil_nd [TyW2] D (TmVar 0) HD Hb) as Heq.
    pose proof (ipv_eq_cong [TyW2] D TyN1 TyN1 (TmNorm (TmVar 0)) _ _ (T_Norm _ _ _ (T_Var [TyN1; TyW2] 0 TyN1 eq_refl eq_refl)) Heq) as Hneq; unfold tm_subst0 in Hneq; simpl in Hneq.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hneq |].
    eapply ipv_sub_eq_l; [eapply ipv_eq_sym, norm_ZeroN1_eq_Nil_nd with (tau := TyTwo); [reflexivity | reflexivity | exact HD] |].
    apply sub_refl_nd; [reflexivity | exact HD | eapply T_Norm; exact Hnil].
  - simpl.
    set (G2 := [TyW2; TyTwo; TyW2]).
    assert (Hw : has_type G2 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
    assert (Hd : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
    assert (Hb : has_type G2 (TmVar 2) TyW2) by (apply T_Var; reflexivity).
    assert (Hcons : has_type G2 (TmCons TyTwo (TmVar 1) (TmVar 0)) TyW2) by (apply has_type_Cons; auto).
    set (IH := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))
                     (FmSub TyN1 TyN1 (TmNorm (count_ff_b (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0)))).
    assert (HwIH : wf_fm G2 IH)
      by (apply WF_Imp; apply WF_Sub; eapply T_Norm; try eassumption; eapply has_type_count_ff_b; eauto).
    set (A := FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmVar 2))).
    apply ND_ImpI; [apply WF_Sub; eapply T_Norm; eauto |].
    set (D2 := [A; IH]).
    assert (HD2 : Forall (wf_fm G2) D2) by (constructor; [apply WF_Sub; eapply T_Norm; eauto | constructor; [exact HwIH | constructor]]).
    assert (HA : muIPV_nd G2 D2 A) by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    assert (Hw_le_b : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
      by (eapply ipv_sub_trans; [| exact HA]; eapply ipv_norm_mono; apply tl_sub_cons_nd; auto).
    assert (Hr_le_w : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (count_ff_b (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0))))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity] | exact Hw_le_b]).
    pose proof (count_ff_step_norm_le_nd G2 D2 (TmVar 1) (count_ff_b (TmVar 2) (TmVar 0)) (TmVar 0)
                  HD2 Hd (has_type_count_ff_b _ _ _ _ Hb Hw) Hw Hr_le_w) as Hstep_le_cons.
    assert (Hstep_le_b : muIPV_nd G2 D2
                           (FmSub TyN1 TyN1
                             (TmNorm (TmCase (TmVar 1) (TmSucc (tm_shift (count_ff_b (TmVar 2) (TmVar 0))))
                                                       (tm_shift (count_ff_b (TmVar 2) (TmVar 0)))))
                             (TmNorm (TmVar 2))))
      by (eapply ipv_sub_trans; [exact Hstep_le_cons | exact HA]).
    pose proof (flist_iter_unfold_cons_nd G2 D2 TyTwo TyN1 TyW2 TmZeroN1
                  (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1)))
                  count_ff_K (TmVar 1) (TmVar 0) (TmVar 2)
                  SCT_Two eq_refl HD2 (has_type_ZeroN1 G2 eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
                  (has_type_count_ff_K G2 eq_refl) eq_refl Hd Hw Hb Hstep_le_b) as Hunf.
    pose proof (ipv_eq_cong G2 D2 TyN1 TyN1 (TmNorm (TmVar 0)) _ _ (T_Norm _ _ _ (T_Var (TyN1 :: G2) 0 TyN1 eq_refl eq_refl)) Hunf) as Hnunf;
      unfold tm_subst0 in Hnunf; simpl in Hnunf.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnunf | exact Hstep_le_cons].
Qed.

Local Lemma count_ff_b_cons_nd : forall G Delta b d w,
  Forall (wf_fm G) Delta ->
  has_type G b TyW2 ->
  has_type G d TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo d w)) (TmNorm b)) ->
  muIPV_nd G Delta
    (FmEq TyN1 (count_ff_b b (TmCons TyTwo d w))
               (TmCase d (TmSucc (tm_shift (count_ff_b b w))) (tm_shift (count_ff_b b w)))).
Proof.
  intros G Delta b d w HDel Hb Hd Hw Hcap.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hw_le_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm b)))
    by (eapply ipv_sub_trans; [| exact Hcap]; eapply ipv_norm_mono; apply tl_sub_cons_nd; auto).
  pose proof (ipv_inst2 G Delta TyW2 TyW2 w b _ HDel Hw Hb count_ff_b_norm_le_prv) as Himp; simpl in Himp.
  pose proof (ND_ImpE _ _ _ _ _ _ Himp Hw_le_b) as Hr_le_w.
  pose proof (count_ff_step_norm_le_nd G Delta d (count_ff_b b w) w HDel Hd (has_type_count_ff_b _ _ _ _ Hb Hw) Hw Hr_le_w) as Hstep_le_cons.
  apply (flist_iter_unfold_cons_nd G Delta TyTwo TyN1 TyW2 TmZeroN1
           (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1)))
           count_ff_K d w b
           SCT_Two eq_refl HDel (has_type_ZeroN1 G Hctx) (fun _ => eq_refl) (fun _ => eq_refl)
           (has_type_count_ff_K G Hctx) eq_refl Hd Hw Hb).
  eapply ipv_sub_trans; [exact Hstep_le_cons | exact Hcap].
Qed.

Local Lemma count_ff_b_two_bounds_prv :
  muIPV_prv [TyW2; TyW2; TyW2]
    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                  (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
           (FmEq TyN1 (count_ff_b (TmVar 1) (TmVar 0)) (count_ff_b (TmVar 2) (TmVar 0)))).
Proof.
  apply (list_ind_apply [TyW2; TyW2] TyTwo
           (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                         (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
                  (FmEq TyN1 (count_ff_b (TmVar 1) (TmVar 0)) (count_ff_b (TmVar 2) (TmVar 0))))
           eq_refl).
  - apply WF_Imp; [apply WF_And; apply WF_Sub; eapply T_Norm; apply T_Var; reflexivity |].
    apply WF_Eq; eapply has_type_count_ff_b; apply T_Var; reflexivity.
  - apply D0_Imp; [apply D0_And; apply D0_Sub | apply D0_Eq].
  - unfold fm_subst0; simpl.
    assert (Hb1 : has_type [TyW2; TyW2] (TmVar 0) TyW2) by (apply T_Var; reflexivity).
    assert (Hb2 : has_type [TyW2; TyW2] (TmVar 1) TyW2) by (apply T_Var; reflexivity).
    assert (Hnil : has_type [TyW2; TyW2] (TmNil TyTwo) TyW2) by (apply has_type_Nil; reflexivity).
    set (A0 := FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0)))
                     (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 1)))).
    assert (HwA0 : wf_fm [TyW2; TyW2] A0) by (apply WF_And; apply WF_Sub; eapply T_Norm; eauto).
    apply ND_ImpI; [exact HwA0 |].
    eapply ipv_eq_trans;
      [ apply count_ff_b_nil_nd; [constructor; [exact HwA0 | constructor] | exact Hb1]
      | eapply ipv_eq_sym, count_ff_b_nil_nd; [constructor; [exact HwA0 | constructor] | exact Hb2] ].
  - simpl.
    set (G2 := [TyW2; TyTwo; TyW2; TyW2]).
    assert (Hw : has_type G2 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
    assert (Hd : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
    assert (Hb1 : has_type G2 (TmVar 2) TyW2) by (apply T_Var; reflexivity).
    assert (Hb2 : has_type G2 (TmVar 3) TyW2) by (apply T_Var; reflexivity).
    assert (Hcons : has_type G2 (TmCons TyTwo (TmVar 1) (TmVar 0)) TyW2) by (apply has_type_Cons; auto).
    set (IH := FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))
                            (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 3))))
                     (FmEq TyN1 (count_ff_b (TmVar 2) (TmVar 0)) (count_ff_b (TmVar 3) (TmVar 0)))).
    set (Ac := FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmVar 2)))
                     (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmNorm (TmVar 3)))).
    assert (HwIH : wf_fm G2 IH)
      by (apply WF_Imp; [apply WF_And; apply WF_Sub; eapply T_Norm; eauto | apply WF_Eq; eapply has_type_count_ff_b; eauto]).
    assert (HwAc : wf_fm G2 Ac) by (apply WF_And; apply WF_Sub; eapply T_Norm; eauto).
    apply ND_ImpI; [exact HwAc |].
    set (D2 := [Ac; IH]).
    assert (HD2 : Forall (wf_fm G2) D2) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
    assert (HAc : muIPV_nd G2 D2 Ac) by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    assert (Hc1 := ND_AndE1 _ _ _ _ _ _ HAc).
    assert (Hc2 := ND_AndE2 _ _ _ _ _ _ HAc).
    assert (Htl : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0)))))
      by (eapply ipv_norm_mono, tl_sub_cons_nd; auto).
    assert (HIH_eq : muIPV_nd G2 D2 (FmEq TyN1 (count_ff_b (TmVar 2) (TmVar 0)) (count_ff_b (TmVar 3) (TmVar 0)))).
    { eapply ND_ImpE;
        [ apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity]
        | apply ND_AndI; [eapply ipv_sub_trans; [exact Htl | exact Hc1] | eapply ipv_sub_trans; [exact Htl | exact Hc2]] ]. }
    pose proof (count_ff_b_cons_nd G2 D2 (TmVar 2) (TmVar 1) (TmVar 0) HD2 Hb1 Hd Hw Hc1) as E1.
    pose proof (count_ff_b_cons_nd G2 D2 (TmVar 3) (TmVar 1) (TmVar 0) HD2 Hb2 Hd Hw Hc2) as E2.
    pose proof (ipv_eq_cong2 G2 D2 TyTwo TyN1 TyN1 count_ff_K
                  (TmVar 1) (TmVar 1) (count_ff_b (TmVar 2) (TmVar 0)) (count_ff_b (TmVar 3) (TmVar 0))
                  (has_type_count_ff_K G2 eq_refl) (ND_EqI _ _ _ _ _ _ HD2 Hd) HIH_eq) as Ec;
      simpl in Ec.
    eapply ipv_eq_trans; [exact E1 | eapply ipv_eq_trans; [exact Ec | apply ipv_eq_sym; exact E2]].
Qed.

Theorem count_ff_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 (count_ff (TmNil TyTwo)) TmZeroN1).
Proof.
  apply ipv_to_prv, count_ff_b_nil_nd; [constructor | apply has_type_Nil; reflexivity].
Qed.

Theorem count_ff_cons :
  fp_prv __fp_ipv [TyTwo; TyW2]
    (FmEq TyN1 (count_ff (TmCons TyTwo (TmVar 0) (TmVar 1)))
               (TmCase (TmVar 0) (TmSucc (tm_shift (count_ff (TmVar 1)))) (tm_shift (count_ff (TmVar 1))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyTwo; TyW2]).
  assert (Hd : has_type G (TmVar 0) TyTwo) by (apply T_Var; reflexivity).
  assert (Hw : has_type G (TmVar 1) TyW2) by (apply T_Var; reflexivity).
  assert (Hcons : has_type G (TmCons TyTwo (TmVar 0) (TmVar 1)) TyW2) by (apply has_type_Cons; auto).
  pose proof (count_ff_b_cons_nd G [] (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 0) (TmVar 1)
                (Forall_nil _) Hcons Hd Hw
                (sub_refl_nd TyN1 G [] (TmNorm (TmCons TyTwo (TmVar 0) (TmVar 1))) eq_refl (Forall_nil _) (T_Norm _ _ _ Hcons))) as E1.
  pose proof (ipv_inst3 G [] TyW2 TyW2 TyW2 (TmVar 1) (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 1)
                _ (Forall_nil _) Hw Hcons Hw count_ff_b_two_bounds_prv) as Himp; simpl in Himp.
  assert (Heq_b : muIPV_nd G [] (FmEq TyN1 (count_ff_b (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 1)) (count_ff (TmVar 1)))).
  { eapply ND_ImpE; [exact Himp |].
    apply ND_AndI;
      [ eapply ipv_norm_mono, tl_sub_cons_nd; [constructor | exact Hd | exact Hw]
      | apply sub_refl_nd; [reflexivity | constructor | eapply T_Norm; exact Hw] ]. }
  pose proof (ipv_eq_cong2 G [] TyTwo TyN1 TyN1 count_ff_K
                (TmVar 0) (TmVar 0) (count_ff_b (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 1)) (count_ff (TmVar 1))
                (has_type_count_ff_K G eq_refl) (ND_EqI _ _ _ _ _ _ (Forall_nil _) Hd) Heq_b) as E2.
  unfold count_ff at 1; eapply ipv_eq_trans; [exact E1 | exact E2].
Qed.

Local Lemma count_ff_cons_ff_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff (TmCons TyTwo TmFF w)) (TmSucc (count_ff w))).
Proof.
  intros G Delta w HDel Hw.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  pose proof (ipv_inst2 G Delta TyTwo TyW2 TmFF w _ HDel (has_type_FF G Hctx) Hw count_ff_cons) as H1.
  change (muIPV_nd G Delta
           (FmEq TyN1 (count_ff (TmCons TyTwo TmFF w))
                      (TmCase TmFF (tm_shift (TmSucc (count_ff w))) (tm_shift (count_ff w))))) in H1.
  eapply ipv_eq_trans; [exact H1 | apply case_two_ff_nd; [exact HDel | apply has_type_Succ, has_type_count_ff; exact Hw | apply has_type_count_ff; exact Hw]].
Qed.

Local Lemma count_ff_cons_tt_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff (TmCons TyTwo TmTT w)) (count_ff w)).
Proof.
  intros G Delta w HDel Hw.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  pose proof (ipv_inst2 G Delta TyTwo TyW2 TmTT w _ HDel (has_type_TT G Hctx) Hw count_ff_cons) as H1.
  change (muIPV_nd G Delta
           (FmEq TyN1 (count_ff (TmCons TyTwo TmTT w))
                      (TmCase TmTT (tm_shift (TmSucc (count_ff w))) (tm_shift (count_ff w))))) in H1.
  eapply ipv_eq_trans; [exact H1 | apply case_two_tt_nd; [exact HDel | apply has_type_Succ, has_type_count_ff; exact Hw | apply has_type_count_ff; exact Hw]].
Qed.

Local Lemma count_ff_cons_cong_nd : forall G Delta b1 b2 w1 w2,
  muIPV_nd G Delta (FmEq TyTwo b1 b2) ->
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff (TmCons TyTwo b1 w1)) (count_ff (TmCons TyTwo b2 w2))).
Proof.
  intros G Delta b1 b2 w1 w2 Hb Hw.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [Hctx _].
  pose proof (ipv_cons_cong_nd G Delta TyTwo b1 b2 w1 w2 Hb Hw) as Hc.
  change (count_ff (TmCons TyTwo b1 w1)) with (tm_subst0 (TmCons TyTwo b1 w1) (count_ff (TmVar 0))).
  change (count_ff (TmCons TyTwo b2 w2)) with (tm_subst0 (TmCons TyTwo b2 w2) (count_ff (TmVar 0))).
  apply (ipv_eq_cong G Delta TyW2 TyN1 (count_ff (TmVar 0)));
    [apply has_type_count_ff, T_Var; [apply wf_ctx_cons; auto | reflexivity] | exact Hc].
Qed.

Local Lemma count_ff_cons_ge_nd : forall G Delta b w,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff w) (count_ff (TmCons TyTwo b w))).
Proof.
  intros G Delta b w HDel Hb Hw.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  eapply ND_OrE; [exact (two_exhaust_nd G Delta b HDel Hb) | |].
  - set (D1 := FmEq TyTwo b TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_FF; exact Hctx] | exact HDel]).
    pose proof (count_ff_cons_cong_nd G D1 b TmFF w w (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl)) (ND_EqI _ _ _ _ _ _ HD1 Hw)) as Ec.
    pose proof (count_ff_cons_ff_nd G D1 w HD1 Hw) as Eff.
    eapply ipv_sub_eq_r;
      [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Ec | exact Eff]
      | apply n_sub_succ_n_nd; [exact HD1 | apply has_type_count_ff; exact Hw] ].
  - set (D1 := FmEq TyTwo b TmTT :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_TT; exact Hctx] | exact HDel]).
    pose proof (count_ff_cons_cong_nd G D1 b TmTT w w (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl)) (ND_EqI _ _ _ _ _ _ HD1 Hw)) as Ec.
    pose proof (count_ff_cons_tt_nd G D1 w HD1 Hw) as Ett.
    eapply ipv_sub_eq_r;
      [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Ec | exact Ett]
      | apply sub_refl_nd; [reflexivity | exact HD1 | apply has_type_count_ff; exact Hw] ].
Qed.

Local Lemma count_ff_cons_eq_zero_nd : forall G Delta b w,
  has_type G b TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff (TmCons TyTwo b w)) TmZeroN1) ->
  muIPV_nd G Delta (FmEq TyTwo b TmTT) /\ muIPV_nd G Delta (FmEq TyN1 (count_ff w) TmZeroN1).
Proof.
  intros G Delta b w Hb Hw Hz.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hz) as [Hctx [HDel _]].
  assert (Hb_tt : muIPV_nd G Delta (FmEq TyTwo b TmTT)).
  { eapply ND_OrE; [exact (two_exhaust_nd G Delta b HDel Hb) | | apply nd_hyp0; [exact Hctx | apply WF_Eq; [exact Hb | apply has_type_TT; exact Hctx] | exact HDel]].
    set (D1 := FmEq TyTwo b TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_FF; exact Hctx] | exact HDel]).
    pose proof (count_ff_cons_cong_nd G D1 b TmFF w w (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl)) (ND_EqI _ _ _ _ _ _ HD1 Hw)) as Ec.
    pose proof (count_ff_cons_ff_nd G D1 w HD1 Hw) as Eff.
    assert (H0_s : muIPV_nd G D1 (FmEq TyN1 TmZeroN1 (TmSucc (count_ff w)))).
    { eapply ipv_eq_trans;
        [ eapply ipv_eq_sym, ipv_weaken1; [apply WF_Eq; [exact Hb | apply has_type_FF; exact Hctx] | exact Hz]
        | eapply ipv_eq_trans; [exact Ec | exact Eff] ]. }
    apply ND_BotE; [apply WF_Eq; [exact Hb | apply has_type_TT; exact Hctx] |].
    eapply ND_ImpE; [apply zero_neq_succ_nd; [exact HD1 | apply has_type_count_ff; exact Hw] | exact H0_s]. }
  split; [exact Hb_tt |].
  pose proof (count_ff_cons_cong_nd G Delta b TmTT w w Hb_tt (ND_EqI _ _ _ _ _ _ HDel Hw)) as Ec.
  pose proof (count_ff_cons_tt_nd G Delta w HDel Hw) as Ett.
  eapply ipv_eq_trans; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Ec | exact Ett] | exact Hz].
Qed.
(* ========================================================================= *)
(* 8. Unfolding Equations for super_consistent, eval_3cnf_at, arity_red_at   *)
(* ========================================================================= *)

Local Lemma sct_TyIClause3 : simple_closed_ty TyIClause3.
Proof.
  repeat constructor.
Qed.

Local Definition K_super (u y : tm) : tm :=
  __band (__sym8_eq (__sym8_nth (tm_shift (tm_shift y)) (TmFst (TmVar 0)))
                    (__clause_tuple (tm_shift (tm_shift u)) (TmSnd (TmVar 0))))
         (TmVar 1).

Local Lemma has_type_K_super : forall G u y,
  has_type G u TyW2 ->
  has_type G y TySuperAssign ->
  has_type (TyIClause3 :: TyTwo :: G) (K_super u y) TyTwo.
Proof.
  intros G u y Hu Hy.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hctx1 : wf_ctx (TyTwo :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hctx2 : wf_ctx (TyIClause3 :: TyTwo :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx1]).
  assert (Hic : has_type (TyIClause3 :: TyTwo :: G) (TmVar 0) TyIClause3) by (apply T_Var; [exact Hctx2 | reflexivity]).
  assert (Hr : has_type (TyIClause3 :: TyTwo :: G) (TmVar 1) TyTwo) by (apply T_Var; [exact Hctx2 | reflexivity]).
  assert (Hu2 : has_type (TyIClause3 :: TyTwo :: G) (tm_shift (tm_shift u)) TyW2)
    by (apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hu]]).
  assert (Hy2 : has_type (TyIClause3 :: TyTwo :: G) (tm_shift (tm_shift y)) TySuperAssign)
    by (apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hy]]).
  unfold K_super; apply has_type_band; [| exact Hr].
  apply has_type_sym8_eq.
  - apply has_type_sym8_nth; [exact Hy2 | eapply T_Fst; exact Hic].
  - apply has_type_clause_tuple; [exact Hu2 | eapply T_Snd; exact Hic].
Qed.

Theorem super_consistent_nil :
  fp_prv __fp_ipv [TyW2; TySuperAssign]
    (FmEq TyTwo (super_consistent (TmVar 0) (TmVar 1) (TmNil TyIClause3)) TmTT).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TySuperAssign]).
  assert (Hu : has_type G (TmVar 0) TyW2) by (apply T_Var; reflexivity).
  assert (Hy : has_type G (TmVar 1) TySuperAssign) by (apply T_Var; reflexivity).
  assert (Htt : has_type G TmTT TyTwo) by (apply has_type_TT; reflexivity).
  apply (flist_iter_unfold_nil_nd G [] TyIClause3 TyTwo TyTwo TmTT
           (__band (__sym8_eq (__sym8_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmVar 0))))
                              (__clause_tuple (tm_shift (tm_shift (TmVar 0))) (TmSnd (TmFst (TmVar 0)))))
                   (TmSnd (TmVar 0)))
           TmTT eq_refl eq_refl (Forall_nil _) Htt (fun _ => eq_refl) (fun _ => eq_refl)
           (has_type_proj_sub_K G TyIClause3 TyTwo (K_super (TmVar 0) (TmVar 1))
              eq_refl eq_refl (has_type_K_super G _ _ Hu Hy))
           Htt).
  apply sub_refl_nd; [reflexivity | constructor | eapply T_Norm; exact Htt].
Qed.

Theorem super_consistent_cons :
  fp_prv __fp_ipv [TyW2; TySuperAssign; TyIClause3; TyCNF3]
    (FmEq TyTwo (super_consistent (TmVar 0) (TmVar 1) (TmCons TyIClause3 (TmVar 2) (TmVar 3)))
      (__band (__sym8_eq (__sym8_nth (TmVar 1) (TmFst (TmVar 2)))
                         (__clause_tuple (TmVar 0) (TmSnd (TmVar 2))))
              (super_consistent (TmVar 0) (TmVar 1) (TmVar 3)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TySuperAssign; TyIClause3; TyCNF3]).
  assert (Hu : has_type G (TmVar 0) TyW2) by (apply T_Var; reflexivity).
  assert (Hy : has_type G (TmVar 1) TySuperAssign) by (apply T_Var; reflexivity).
  assert (Hic : has_type G (TmVar 2) TyIClause3) by (apply T_Var; reflexivity).
  assert (Hrest : has_type G (TmVar 3) TyCNF3) by (apply T_Var; reflexivity).
  assert (Htt : has_type G TmTT TyTwo) by (apply has_type_TT; reflexivity).
  apply (flist_iter_unfold_cons_nd G [] TyIClause3 TyTwo TyTwo TmTT
           (__band (__sym8_eq (__sym8_nth (tm_shift (tm_shift (TmVar 1))) (TmFst (TmFst (TmVar 0))))
                              (__clause_tuple (tm_shift (tm_shift (TmVar 0))) (TmSnd (TmFst (TmVar 0)))))
                   (TmSnd (TmVar 0)))
           (K_super (TmVar 0) (TmVar 1)) (TmVar 2) (TmVar 3) TmTT
           sct_TyIClause3 eq_refl (Forall_nil _) Htt (fun _ => eq_refl) (fun _ => eq_refl)
           (has_type_K_super G _ _ Hu Hy) eq_refl Hic Hrest Htt).
  apply norm_Two_le_TT_nd; [constructor |].
  change (tm_subst (scons (TmVar 2) (scons (super_consistent (TmVar 0) (TmVar 1) (TmVar 3)) TmVar))
                   (K_super (TmVar 0) (TmVar 1)))
    with (__band (__sym8_eq (__sym8_nth (TmVar 1) (TmFst (TmVar 2)))
                            (__clause_tuple (TmVar 0) (TmSnd (TmVar 2))))
                 (super_consistent (TmVar 0) (TmVar 1) (TmVar 3))).
  apply has_type_band; [| apply has_type_super_consistent; auto].
  apply has_type_sym8_eq;
    [ apply has_type_sym8_nth; [exact Hy | eapply T_Fst; exact Hic]
    | apply has_type_clause_tuple; [exact Hu | eapply T_Snd; exact Hic] ].
Qed.

Local Definition K_eval (u : tm) : tm :=
  TmCons TyTwo (__eval_clause3 (tm_shift (tm_shift u)) (TmSnd (TmVar 0))) (TmVar 1).

Local Lemma has_type_K_eval : forall G u,
  has_type G u TyW2 ->
  has_type (TyIClause3 :: TyW2 :: G) (K_eval u) TyW2.
Proof.
  intros G u Hu.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hctx1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hctx2 : wf_ctx (TyIClause3 :: TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx1]).
  unfold K_eval; apply has_type_Cons.
  - apply has_type_eval_clause3.
    + apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hu]].
    + eapply T_Snd; apply T_Var; [exact Hctx2 | reflexivity].
  - apply T_Var; [exact Hctx2 | reflexivity].
Qed.

Theorem eval_3cnf_at_nil :
  fp_prv __fp_ipv [TyN1; TyW2]
    (FmEq TyW2 (eval_3cnf_at (TmVar 0) (TmVar 1) (TmNil TyIClause3)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyW2]).
  assert (Hcap : has_type G (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (Hu : has_type G (TmVar 1) TyW2) by (apply T_Var; reflexivity).
  assert (Hnil2 : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; reflexivity).
  apply (flist_iter_unfold_nil_nd G [] TyIClause3 TyW2 TyN1 (TmNil TyTwo)
           (TmCons TyTwo (__eval_clause3 (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmVar 0)))) (TmSnd (TmVar 0)))
           (TmVar 0) eq_refl eq_refl (Forall_nil _) Hnil2 (fun _ => eq_refl) (fun _ => eq_refl)
           (has_type_proj_sub_K G TyIClause3 TyW2 (K_eval (TmVar 1))
              eq_refl eq_refl (has_type_K_eval G _ Hu))
           Hcap).
  eapply ipv_sub_eq_l;
    [ apply norm_ZeroN1_eq_Nil_nd with (tau := TyTwo); [reflexivity | reflexivity | constructor]
    | eapply ipv_norm_mono, zero_le_n1_nd; [constructor | exact Hcap] ].
Qed.

Local Lemma eval_3cnf_at_norm_le_prv :
  muIPV_prv [TyCNF3; TyN1; TyW2]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
           (FmSub TyN1 TyN1 (TmNorm (eval_3cnf_at (TmVar 1) (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0)))).
Proof.
  apply (list_ind_apply [TyN1; TyW2] TyIClause3
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
                  (FmSub TyN1 TyN1 (TmNorm (eval_3cnf_at (TmVar 1) (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0))))
           eq_refl).
  - apply WF_Imp;
      [ apply WF_Sub; [eapply T_Norm; apply T_Var; reflexivity | apply T_Var; reflexivity]
      | apply WF_Sub; eapply T_Norm; [eapply has_type_eval_3cnf_at; apply T_Var; reflexivity | apply T_Var; reflexivity] ].
  - apply D0_Imp; apply D0_Sub.
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyW2]).
    assert (Hcap : has_type G0 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hu : has_type G0 (TmVar 1) TyW2) by (apply T_Var; reflexivity).
    assert (Hnil3 : has_type G0 (TmNil TyIClause3) TyCNF3) by (apply has_type_Nil; reflexivity).
    set (A0 := FmSub TyN1 TyN1 (TmNorm (TmNil TyIClause3)) (TmVar 0)).
    assert (HwA0 : wf_fm G0 A0) by (apply WF_Sub; [eapply T_Norm; exact Hnil3 | exact Hcap]).
    apply ND_ImpI; [exact HwA0 |].
    set (D0 := [A0]); assert (HD0 : Forall (wf_fm G0) D0) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
    assert (Heq : muIPV_nd G0 D0 (FmEq TyW2 (eval_3cnf_at (TmVar 0) (TmVar 1) (TmNil TyIClause3)) (TmNil TyTwo)))
      by (apply prv_to_ipv; [exact HD0 | exact eval_3cnf_at_nil]).
    pose proof (ipv_eq_cong G0 D0 TyW2 TyN1 (TmNorm (TmVar 0)) _ _
                  (T_Norm _ _ _ (T_Var (TyW2 :: G0) 0 TyW2 eq_refl eq_refl)) Heq) as Hneq;
      unfold tm_subst0 in Hneq; simpl in Hneq.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hneq |].
    eapply ipv_sub_eq_l; [apply norm_ZeroN1_eq_Nil_nd with (tau := TyTwo); [reflexivity | reflexivity | exact HD0] |].
    eapply ipv_sub_eq_r; [apply norm_ZeroN1_eq_Nil_nd with (tau := TyIClause3); [reflexivity | reflexivity | exact HD0] |].
    apply sub_refl_nd; [reflexivity | exact HD0 | eapply T_Norm; apply has_type_ZeroN1; reflexivity].
  - simpl.
    set (G2 := [TyCNF3; TyIClause3; TyN1; TyW2]).
    assert (Hrest : has_type G2 (TmVar 0) TyCNF3) by (apply T_Var; reflexivity).
    assert (Hic : has_type G2 (TmVar 1) TyIClause3) by (apply T_Var; reflexivity).
    assert (Hcap : has_type G2 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    assert (Hu : has_type G2 (TmVar 3) TyW2) by (apply T_Var; reflexivity).
    assert (Hcons : has_type G2 (TmCons TyIClause3 (TmVar 1) (TmVar 0)) TyCNF3) by (apply has_type_Cons; auto).
    set (IH := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))
                     (FmSub TyN1 TyN1 (TmNorm (eval_3cnf_at (TmVar 2) (TmVar 3) (TmVar 0))) (TmNorm (TmVar 0)))).
    set (A := FmSub TyN1 TyN1 (TmNorm (TmCons TyIClause3 (TmVar 1) (TmVar 0))) (TmVar 2)).
    assert (HwIH : wf_fm G2 IH)
      by (apply WF_Imp; [apply WF_Sub; [eapply T_Norm; exact Hrest | exact Hcap] | apply WF_Sub; eapply T_Norm; [eapply has_type_eval_3cnf_at; eauto | exact Hrest]]).
    assert (HwA : wf_fm G2 A) by (apply WF_Sub; [eapply T_Norm; exact Hcons | exact Hcap]).
    apply ND_ImpI; [exact HwA |].
    set (D2 := [A; IH]); assert (HD2 : Forall (wf_fm G2) D2) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
    assert (HA : muIPV_nd G2 D2 A) by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    assert (Hrest_le_cap : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
      by (eapply ipv_sub_trans; [| exact HA]; eapply ipv_norm_mono; apply tl_sub_cons_nd; auto).
    assert (Hr_le_rest : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (eval_3cnf_at (TmVar 2) (TmVar 3) (TmVar 0))) (TmNorm (TmVar 0))))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity] | exact Hrest_le_cap]).
    assert (Hb0 : has_type G2 (__eval_clause3 (TmVar 3) (TmSnd (TmVar 1))) TyTwo)
      by (apply has_type_eval_clause3; [exact Hu | eapply T_Snd; exact Hic]).
    assert (Hr0 : has_type G2 (eval_3cnf_at (TmVar 2) (TmVar 3) (TmVar 0)) TyW2)
      by (eapply has_type_eval_3cnf_at; eauto).
    pose proof (norm_cons1_two_le_cons_iclause3_nd G2 D2 _ _ (TmVar 1) (TmVar 0) HD2 Hb0 Hr0 Hic Hrest Hr_le_rest) as Hstep_le_cons.
    assert (Hguard : muIPV_nd G2 D2
                       (FmSub TyN1 TyN1
                         (TmNorm (TmCons TyTwo (__eval_clause3 (TmVar 3) (TmSnd (TmVar 1)))
                                               (eval_3cnf_at (TmVar 2) (TmVar 3) (TmVar 0))))
                         (TmNorm (TmVar 2))))
      by (eapply ipv_sub_trans; [exact Hstep_le_cons | eapply ipv_sub_trans; [exact HA | apply n_le_norm_n_nd; auto]]).
    pose proof (flist_iter_unfold_cons_nd G2 D2 TyIClause3 TyW2 TyN1 (TmNil TyTwo)
                  (TmCons TyTwo (__eval_clause3 (tm_shift (tm_shift (TmVar 3))) (TmSnd (TmFst (TmVar 0)))) (TmSnd (TmVar 0)))
                  (K_eval (TmVar 3)) (TmVar 1) (TmVar 0) (TmVar 2)
                  sct_TyIClause3 eq_refl HD2 (has_type_Nil G2 TyTwo eq_refl eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
                  (has_type_K_eval G2 _ Hu) eq_refl Hic Hrest Hcap Hguard) as Hunf.
    pose proof (ipv_eq_cong G2 D2 TyW2 TyN1 (TmNorm (TmVar 0)) _ _
                  (T_Norm _ _ _ (T_Var (TyW2 :: G2) 0 TyW2 eq_refl eq_refl)) Hunf) as Hnunf;
      unfold tm_subst0 in Hnunf; simpl in Hnunf.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnunf | exact Hstep_le_cons].
Qed.

Theorem eval_3cnf_at_cons :
  fp_prv __fp_ipv [TyN1; TyW2; TyIClause3; TyCNF3]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyIClause3 (TmVar 2) (TmVar 3))) (TmVar 0))
      (FmEq TyW2 (eval_3cnf_at (TmVar 0) (TmVar 1) (TmCons TyIClause3 (TmVar 2) (TmVar 3)))
        (TmCons TyTwo (__eval_clause3 (TmVar 1) (TmSnd (TmVar 2)))
                      (eval_3cnf_at (TmVar 0) (TmVar 1) (TmVar 3))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyW2; TyIClause3; TyCNF3]).
  assert (Hcap : has_type G (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (Hu : has_type G (TmVar 1) TyW2) by (apply T_Var; reflexivity).
  assert (Hic : has_type G (TmVar 2) TyIClause3) by (apply T_Var; reflexivity).
  assert (Hrest : has_type G (TmVar 3) TyCNF3) by (apply T_Var; reflexivity).
  assert (Hcons : has_type G (TmCons TyIClause3 (TmVar 2) (TmVar 3)) TyCNF3) by (apply has_type_Cons; auto).
  set (A := FmSub TyN1 TyN1 (TmNorm (TmCons TyIClause3 (TmVar 2) (TmVar 3))) (TmVar 0)).
  assert (HwA : wf_fm G A) by (apply WF_Sub; [eapply T_Norm; exact Hcons | exact Hcap]).
  apply ND_ImpI; [exact HwA |].
  set (D := [A]); assert (HD : Forall (wf_fm G) D) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
  assert (HA : muIPV_nd G D A) by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
  assert (Hrest_le_cap : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 3)) (TmVar 0)))
    by (eapply ipv_sub_trans; [| exact HA]; eapply ipv_norm_mono; apply tl_sub_cons_nd; auto).
  pose proof (ipv_inst3 G D TyCNF3 TyN1 TyW2 (TmVar 3) (TmVar 0) (TmVar 1) _ HD Hrest Hcap Hu eval_3cnf_at_norm_le_prv) as Himp.
  change (muIPV_nd G D
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 3)) (TmVar 0))
                  (FmSub TyN1 TyN1 (TmNorm (eval_3cnf_at (TmVar 0) (TmVar 1) (TmVar 3))) (TmNorm (TmVar 3))))) in Himp.
  pose proof (ND_ImpE _ _ _ _ _ _ Himp Hrest_le_cap) as Hr_le_rest.
  assert (Hb0 : has_type G (__eval_clause3 (TmVar 1) (TmSnd (TmVar 2))) TyTwo)
    by (apply has_type_eval_clause3; [exact Hu | eapply T_Snd; exact Hic]).
  assert (Hr0 : has_type G (eval_3cnf_at (TmVar 0) (TmVar 1) (TmVar 3)) TyW2)
    by (eapply has_type_eval_3cnf_at; eauto).
  pose proof (norm_cons1_two_le_cons_iclause3_nd G D _ _ (TmVar 2) (TmVar 3) HD Hb0 Hr0 Hic Hrest Hr_le_rest) as Hstep_le_cons.
  apply (flist_iter_unfold_cons_nd G D TyIClause3 TyW2 TyN1 (TmNil TyTwo)
           (TmCons TyTwo (__eval_clause3 (tm_shift (tm_shift (TmVar 1))) (TmSnd (TmFst (TmVar 0)))) (TmSnd (TmVar 0)))
           (K_eval (TmVar 1)) (TmVar 2) (TmVar 3) (TmVar 0)
           sct_TyIClause3 eq_refl HD (has_type_Nil G TyTwo eq_refl eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
           (has_type_K_eval G _ Hu) eq_refl Hic Hrest Hcap).
  eapply ipv_sub_trans; [exact Hstep_le_cons | eapply ipv_sub_trans; [exact HA | apply n_le_norm_n_nd; auto]].
Qed.

Local Definition K_arity (u y : tm) : tm :=
  TmCons TyTwo (__eval_con1 (tm_shift (tm_shift u)) (tm_shift (tm_shift y)) (TmVar 0))
    (TmCons TyTwo (__eval_con2 (tm_shift (tm_shift u)) (tm_shift (tm_shift y)) (TmVar 0))
      (TmCons TyTwo (__eval_con3 (tm_shift (tm_shift u)) (tm_shift (tm_shift y)) (TmVar 0))
        (TmVar 1))).

Local Lemma has_type_K_arity : forall G u y,
  has_type G u TyW2 ->
  has_type G y TySuperAssign ->
  has_type (TyIClause3 :: TyW2 :: G) (K_arity u y) TyW2.
Proof.
  intros G u y Hu Hy.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hctx1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hctx2 : wf_ctx (TyIClause3 :: TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx1]).
  assert (Hic : has_type (TyIClause3 :: TyW2 :: G) (TmVar 0) TyIClause3) by (apply T_Var; [exact Hctx2 | reflexivity]).
  assert (Hr : has_type (TyIClause3 :: TyW2 :: G) (TmVar 1) TyW2) by (apply T_Var; [exact Hctx2 | reflexivity]).
  assert (Hu2 : has_type (TyIClause3 :: TyW2 :: G) (tm_shift (tm_shift u)) TyW2)
    by (apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hu]]).
  assert (Hy2 : has_type (TyIClause3 :: TyW2 :: G) (tm_shift (tm_shift y)) TySuperAssign)
    by (apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hy]]).
  unfold K_arity.
  apply has_type_Cons; [apply has_type_eval_con1; auto |].
  apply has_type_Cons; [apply has_type_eval_con2; auto |].
  apply has_type_Cons; [apply has_type_eval_con3; auto | exact Hr].
Qed.

Theorem arity_red_at_nil :
  fp_prv __fp_ipv [TyN1; TyW2; TySuperAssign]
    (FmEq TyW2 (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmNil TyIClause3)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyW2; TySuperAssign]).
  assert (Hcap : has_type G (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (Hu : has_type G (TmVar 1) TyW2) by (apply T_Var; reflexivity).
  assert (Hy : has_type G (TmVar 2) TySuperAssign) by (apply T_Var; reflexivity).
  assert (Hnil2 : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; reflexivity).
  apply (flist_iter_unfold_nil_nd G [] TyIClause3 TyW2 TyN1 (TmNil TyTwo)
           (TmCons TyTwo (__eval_con1 (tm_shift (tm_shift (TmVar 1))) (tm_shift (tm_shift (TmVar 2))) (TmFst (TmVar 0)))
             (TmCons TyTwo (__eval_con2 (tm_shift (tm_shift (TmVar 1))) (tm_shift (tm_shift (TmVar 2))) (TmFst (TmVar 0)))
               (TmCons TyTwo (__eval_con3 (tm_shift (tm_shift (TmVar 1))) (tm_shift (tm_shift (TmVar 2))) (TmFst (TmVar 0)))
                 (TmSnd (TmVar 0)))))
           (TmVar 0) eq_refl eq_refl (Forall_nil _) Hnil2 (fun _ => eq_refl) (fun _ => eq_refl)
           (has_type_proj_sub_K G TyIClause3 TyW2 (K_arity (TmVar 1) (TmVar 2))
              eq_refl eq_refl (has_type_K_arity G _ _ Hu Hy))
           Hcap).
  eapply ipv_sub_eq_l;
    [ apply norm_ZeroN1_eq_Nil_nd with (tau := TyTwo); [reflexivity | reflexivity | constructor]
    | eapply ipv_norm_mono, zero_le_n1_nd; [constructor | exact Hcap] ].
Qed.

Local Lemma arity_red_at_norm_le_prv :
  muIPV_prv [TyCNF3; TyN1; TyW2; TySuperAssign]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
           (FmSub TyN1 TyN1 (TmNorm (arity_red_at (TmVar 1) (TmVar 2) (TmVar 3) (TmVar 0))) (TmNorm (TmVar 0)))).
Proof.
  apply (list_ind_apply [TyN1; TyW2; TySuperAssign] TyIClause3
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
                  (FmSub TyN1 TyN1 (TmNorm (arity_red_at (TmVar 1) (TmVar 2) (TmVar 3) (TmVar 0))) (TmNorm (TmVar 0))))
           eq_refl).
  - apply WF_Imp;
      [ apply WF_Sub; [eapply T_Norm; apply T_Var; reflexivity | apply T_Var; reflexivity]
      | apply WF_Sub; eapply T_Norm; [eapply has_type_arity_red_at; apply T_Var; reflexivity | apply T_Var; reflexivity] ].
  - apply D0_Imp; apply D0_Sub.
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyW2; TySuperAssign]).
    assert (Hcap : has_type G0 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hnil3 : has_type G0 (TmNil TyIClause3) TyCNF3) by (apply has_type_Nil; reflexivity).
    set (A0 := FmSub TyN1 TyN1 (TmNorm (TmNil TyIClause3)) (TmVar 0)).
    assert (HwA0 : wf_fm G0 A0) by (apply WF_Sub; [eapply T_Norm; exact Hnil3 | exact Hcap]).
    apply ND_ImpI; [exact HwA0 |].
    set (D0 := [A0]); assert (HD0 : Forall (wf_fm G0) D0) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
    assert (Heq : muIPV_nd G0 D0 (FmEq TyW2 (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmNil TyIClause3)) (TmNil TyTwo)))
      by (apply prv_to_ipv; [exact HD0 | exact arity_red_at_nil]).
    pose proof (ipv_eq_cong G0 D0 TyW2 TyN1 (TmNorm (TmVar 0)) _ _
                  (T_Norm _ _ _ (T_Var (TyW2 :: G0) 0 TyW2 eq_refl eq_refl)) Heq) as Hneq;
      unfold tm_subst0 in Hneq; simpl in Hneq.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hneq |].
    eapply ipv_sub_eq_l; [apply norm_ZeroN1_eq_Nil_nd with (tau := TyTwo); [reflexivity | reflexivity | exact HD0] |].
    eapply ipv_sub_eq_r; [apply norm_ZeroN1_eq_Nil_nd with (tau := TyIClause3); [reflexivity | reflexivity | exact HD0] |].
    apply sub_refl_nd; [reflexivity | exact HD0 | eapply T_Norm; apply has_type_ZeroN1; reflexivity].
  - simpl.
    set (G2 := [TyCNF3; TyIClause3; TyN1; TyW2; TySuperAssign]).
    assert (Hrest : has_type G2 (TmVar 0) TyCNF3) by (apply T_Var; reflexivity).
    assert (Hic : has_type G2 (TmVar 1) TyIClause3) by (apply T_Var; reflexivity).
    assert (Hcap : has_type G2 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    assert (Hu : has_type G2 (TmVar 3) TyW2) by (apply T_Var; reflexivity).
    assert (Hy : has_type G2 (TmVar 4) TySuperAssign) by (apply T_Var; reflexivity).
    assert (Hcons : has_type G2 (TmCons TyIClause3 (TmVar 1) (TmVar 0)) TyCNF3) by (apply has_type_Cons; auto).
    set (IH := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))
                     (FmSub TyN1 TyN1 (TmNorm (arity_red_at (TmVar 2) (TmVar 3) (TmVar 4) (TmVar 0))) (TmNorm (TmVar 0)))).
    set (A := FmSub TyN1 TyN1 (TmNorm (TmCons TyIClause3 (TmVar 1) (TmVar 0))) (TmVar 2)).
    assert (HwIH : wf_fm G2 IH)
      by (apply WF_Imp; [apply WF_Sub; [eapply T_Norm; exact Hrest | exact Hcap] | apply WF_Sub; eapply T_Norm; [eapply has_type_arity_red_at; eauto | exact Hrest]]).
    assert (HwA : wf_fm G2 A) by (apply WF_Sub; [eapply T_Norm; exact Hcons | exact Hcap]).
    apply ND_ImpI; [exact HwA |].
    set (D2 := [A; IH]); assert (HD2 : Forall (wf_fm G2) D2) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
    assert (HA : muIPV_nd G2 D2 A) by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    assert (Hrest_le_cap : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
      by (eapply ipv_sub_trans; [| exact HA]; eapply ipv_norm_mono; apply tl_sub_cons_nd; auto).
    assert (Hr_le_rest : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (arity_red_at (TmVar 2) (TmVar 3) (TmVar 4) (TmVar 0))) (TmNorm (TmVar 0))))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity] | exact Hrest_le_cap]).
    assert (Hb1 : has_type G2 (__eval_con1 (TmVar 3) (TmVar 4) (TmVar 1)) TyTwo) by (apply has_type_eval_con1; auto).
    assert (Hb2 : has_type G2 (__eval_con2 (TmVar 3) (TmVar 4) (TmVar 1)) TyTwo) by (apply has_type_eval_con2; auto).
    assert (Hb3 : has_type G2 (__eval_con3 (TmVar 3) (TmVar 4) (TmVar 1)) TyTwo) by (apply has_type_eval_con3; auto).
    assert (Hr1 : has_type G2 (arity_red_at (TmVar 2) (TmVar 3) (TmVar 4) (TmVar 0)) TyW2) by (eapply has_type_arity_red_at; eauto).
    pose proof (norm_cons3_two_le_cons_iclause3_nd G2 D2 _ _ _ _ (TmVar 1) (TmVar 0) HD2 Hb1 Hb2 Hb3 Hr1 Hic Hrest Hr_le_rest) as Hstep_le_cons.
    assert (Hguard : muIPV_nd G2 D2
                       (FmSub TyN1 TyN1
                         (TmNorm (TmCons TyTwo (__eval_con1 (TmVar 3) (TmVar 4) (TmVar 1))
                                   (TmCons TyTwo (__eval_con2 (TmVar 3) (TmVar 4) (TmVar 1))
                                     (TmCons TyTwo (__eval_con3 (TmVar 3) (TmVar 4) (TmVar 1))
                                       (arity_red_at (TmVar 2) (TmVar 3) (TmVar 4) (TmVar 0))))))
                         (TmNorm (TmVar 2))))
      by (eapply ipv_sub_trans; [exact Hstep_le_cons | eapply ipv_sub_trans; [exact HA | apply n_le_norm_n_nd; auto]]).
    pose proof (flist_iter_unfold_cons_nd G2 D2 TyIClause3 TyW2 TyN1 (TmNil TyTwo)
                  (TmCons TyTwo (__eval_con1 (tm_shift (tm_shift (TmVar 3))) (tm_shift (tm_shift (TmVar 4))) (TmFst (TmVar 0)))
                    (TmCons TyTwo (__eval_con2 (tm_shift (tm_shift (TmVar 3))) (tm_shift (tm_shift (TmVar 4))) (TmFst (TmVar 0)))
                      (TmCons TyTwo (__eval_con3 (tm_shift (tm_shift (TmVar 3))) (tm_shift (tm_shift (TmVar 4))) (TmFst (TmVar 0)))
                        (TmSnd (TmVar 0)))))
                  (K_arity (TmVar 3) (TmVar 4)) (TmVar 1) (TmVar 0) (TmVar 2)
                  sct_TyIClause3 eq_refl HD2 (has_type_Nil G2 TyTwo eq_refl eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
                  (has_type_K_arity G2 _ _ Hu Hy) eq_refl Hic Hrest Hcap Hguard) as Hunf.
    pose proof (ipv_eq_cong G2 D2 TyW2 TyN1 (TmNorm (TmVar 0)) _ _
                  (T_Norm _ _ _ (T_Var (TyW2 :: G2) 0 TyW2 eq_refl eq_refl)) Hunf) as Hnunf;
      unfold tm_subst0 in Hnunf; simpl in Hnunf.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnunf | exact Hstep_le_cons].
Qed.

Theorem arity_red_at_cons :
  fp_prv __fp_ipv [TyN1; TyW2; TySuperAssign; TyIClause3; TyCNF3]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyIClause3 (TmVar 3) (TmVar 4))) (TmVar 0))
      (FmEq TyW2 (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmCons TyIClause3 (TmVar 3) (TmVar 4)))
        (TmCons TyTwo (__eval_con1 (TmVar 1) (TmVar 2) (TmVar 3))
          (TmCons TyTwo (__eval_con2 (TmVar 1) (TmVar 2) (TmVar 3))
            (TmCons TyTwo (__eval_con3 (TmVar 1) (TmVar 2) (TmVar 3))
              (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmVar 4))))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyW2; TySuperAssign; TyIClause3; TyCNF3]).
  assert (Hcap : has_type G (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (Hu : has_type G (TmVar 1) TyW2) by (apply T_Var; reflexivity).
  assert (Hy : has_type G (TmVar 2) TySuperAssign) by (apply T_Var; reflexivity).
  assert (Hic : has_type G (TmVar 3) TyIClause3) by (apply T_Var; reflexivity).
  assert (Hrest : has_type G (TmVar 4) TyCNF3) by (apply T_Var; reflexivity).
  assert (Hcons : has_type G (TmCons TyIClause3 (TmVar 3) (TmVar 4)) TyCNF3) by (apply has_type_Cons; auto).
  set (A := FmSub TyN1 TyN1 (TmNorm (TmCons TyIClause3 (TmVar 3) (TmVar 4))) (TmVar 0)).
  assert (HwA : wf_fm G A) by (apply WF_Sub; [eapply T_Norm; exact Hcons | exact Hcap]).
  apply ND_ImpI; [exact HwA |].
  set (D := [A]); assert (HD : Forall (wf_fm G) D) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
  assert (HA : muIPV_nd G D A) by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
  assert (Hrest_le_cap : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 4)) (TmVar 0)))
    by (eapply ipv_sub_trans; [| exact HA]; eapply ipv_norm_mono; apply tl_sub_cons_nd; auto).
  pose proof (ipv_inst4 G D TyCNF3 TyN1 TyW2 TySuperAssign (TmVar 4) (TmVar 0) (TmVar 1) (TmVar 2)
                _ HD Hrest Hcap Hu Hy arity_red_at_norm_le_prv) as Himp.
  change (muIPV_nd G D
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 4)) (TmVar 0))
                  (FmSub TyN1 TyN1 (TmNorm (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmVar 4))) (TmNorm (TmVar 4))))) in Himp.
  pose proof (ND_ImpE _ _ _ _ _ _ Himp Hrest_le_cap) as Hr_le_rest.
  assert (Hb1 : has_type G (__eval_con1 (TmVar 1) (TmVar 2) (TmVar 3)) TyTwo) by (apply has_type_eval_con1; auto).
  assert (Hb2 : has_type G (__eval_con2 (TmVar 1) (TmVar 2) (TmVar 3)) TyTwo) by (apply has_type_eval_con2; auto).
  assert (Hb3 : has_type G (__eval_con3 (TmVar 1) (TmVar 2) (TmVar 3)) TyTwo) by (apply has_type_eval_con3; auto).
  assert (Hr1 : has_type G (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmVar 4)) TyW2) by (eapply has_type_arity_red_at; eauto).
  pose proof (norm_cons3_two_le_cons_iclause3_nd G D _ _ _ _ (TmVar 3) (TmVar 4) HD Hb1 Hb2 Hb3 Hr1 Hic Hrest Hr_le_rest) as Hstep_le_cons.
  apply (flist_iter_unfold_cons_nd G D TyIClause3 TyW2 TyN1 (TmNil TyTwo)
           (TmCons TyTwo (__eval_con1 (tm_shift (tm_shift (TmVar 1))) (tm_shift (tm_shift (TmVar 2))) (TmFst (TmVar 0)))
             (TmCons TyTwo (__eval_con2 (tm_shift (tm_shift (TmVar 1))) (tm_shift (tm_shift (TmVar 2))) (TmFst (TmVar 0)))
               (TmCons TyTwo (__eval_con3 (tm_shift (tm_shift (TmVar 1))) (tm_shift (tm_shift (TmVar 2))) (TmFst (TmVar 0)))
                 (TmSnd (TmVar 0)))))
           (K_arity (TmVar 1) (TmVar 2)) (TmVar 3) (TmVar 4) (TmVar 0)
           sct_TyIClause3 eq_refl HD (has_type_Nil G TyTwo eq_refl eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
           (has_type_K_arity G _ _ Hu Hy) eq_refl Hic Hrest Hcap).
  eapply ipv_sub_trans; [exact Hstep_le_cons | eapply ipv_sub_trans; [exact HA | apply n_le_norm_n_nd; auto]].
Qed.

(* ========================================================================= *)
(* 9. Tally Multiplication Semiring Laws in [IPV]                            *)
(* ========================================================================= *)

Local Lemma add_swap_l_nd : forall G Delta a b c,
  Forall (wf_fm G) Delta ->
  has_type G a TyN1 ->
  has_type G b TyN1 ->
  has_type G c TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd a (TmAdd b c)) (TmAdd b (TmAdd a c))).
Proof.
  intros G Delta a b c HDel Ha Hb Hc.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a b c _ HDel Ha Hb Hc add_assoc_prv) as E1; simpl in E1.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 a b _ HDel Ha Hb add_comm_prv) as E2; simpl in E2.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 b a c _ HDel Hb Ha Hc add_assoc_prv) as E3; simpl in E3.
  eapply ipv_eq_trans; [apply ipv_eq_sym; exact E1 |].
  eapply ipv_eq_trans; [eapply ipv_add_cong_nd; [exact E2 | apply ND_EqI; auto] | exact E3].
Qed.

Local Lemma mul_zero_r_prv :
  muIPV_prv [TyN1] (FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1).
Proof.
  apply (n1_ind_apply [] (FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1)).
  - apply WF_Eq; [apply T_Mul; [apply T_Var; reflexivity | apply has_type_ZeroN1; reflexivity] | apply has_type_ZeroN1; reflexivity].
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic [] TmZeroN1 (has_type_ZeroN1 [] eq_refl))].
  - simpl.
    assert (Hx : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hz : has_type [TyN1] TmZeroN1 TyN1) by (apply has_type_ZeroN1; reflexivity).
    set (D := [FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1]).
    assert (HD : Forall (wf_fm [TyN1]) D) by (constructor; [apply WF_Eq; [apply T_Mul; auto | exact Hz] | constructor]).
    assert (E1 : muIPV_nd [TyN1] D (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) TmZeroN1) (TmAdd TmZeroN1 (TmMul (TmVar 0) TmZeroN1))))
      by (apply ND_Ax; [exact HD | apply (Ax_N1_MulSucc Intuitionistic [TyN1] (TmVar 0) TmZeroN1 Hx Hz)]).
    assert (E2 : muIPV_nd [TyN1] D (FmEq TyN1 (TmAdd TmZeroN1 (TmMul (TmVar 0) TmZeroN1)) (TmMul (TmVar 0) TmZeroN1)))
      by (apply ND_Ax; [exact HD | apply (Ax_N1_AddZero Intuitionistic [TyN1] _ (T_Mul _ _ _ Hx Hz))]).
    eapply ipv_eq_trans; [exact E1 | eapply ipv_eq_trans; [exact E2 | apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]]].
Qed.

Local Lemma mul_succ_r_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
               (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                      (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))).
  - apply WF_Eq;
      [ apply T_Mul; [apply T_Var; reflexivity | apply has_type_Succ, T_Var; reflexivity]
      | apply T_Add; [apply T_Var; reflexivity | apply T_Mul; apply T_Var; reflexivity] ].
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    assert (Hy : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (H1 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmSucc (TmVar 0))) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic [TyN1] _ (has_type_Succ _ _ Hy))]).
    assert (H2 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmMul TmZeroN1 (TmVar 0))) (TmMul TmZeroN1 (TmVar 0))))
      by (apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic [TyN1] _ (T_Mul _ _ _ (has_type_ZeroN1 [TyN1] eq_refl) Hy))]).
    assert (H3 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic [TyN1] _ Hy)]).
    eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; eapply ipv_eq_trans; [exact H2 | exact H3]].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    assert (Hx : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hy : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hsy : has_type G1 (TmSucc (TmVar 1)) TyN1) by (apply has_type_Succ; exact Hy).
    set (IH := FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1))) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))).
    set (D1 := [IH]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; [apply T_Mul; auto | apply T_Add; [exact Hx | apply T_Mul; auto]] | constructor]).
    assert (HIH : muIPV_nd G1 D1 IH) by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (L1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                                           (TmAdd (TmSucc (TmVar 1)) (TmMul (TmVar 0) (TmSucc (TmVar 1))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hx Hsy)]).
    pose proof (ipv_add_cong_nd G1 D1 _ _ _ _ (ND_EqI _ _ _ _ _ _ HD1 Hsy) HIH) as L2.
    assert (L3 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 1)) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))
                                           (TmSucc (TmAdd (TmVar 1) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hy (T_Add _ _ _ Hx (T_Mul _ _ _ Hx Hy)))]).
    pose proof (ipv_succ_cong_nd G1 D1 _ _ (add_swap_l_nd G1 D1 (TmVar 1) (TmVar 0) (TmMul (TmVar 0) (TmVar 1)) HD1 Hy Hx (T_Mul _ _ _ Hx Hy))) as L4.
    assert (R1 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmMul (TmSucc (TmVar 0)) (TmVar 1)))
                                           (TmSucc (TmAdd (TmVar 0) (TmMul (TmSucc (TmVar 0)) (TmVar 1))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hx (T_Mul _ _ _ (has_type_Succ _ _ Hx) Hy))]).
    assert (R2 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1))
                                           (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hx Hy)]).
    pose proof (ipv_succ_cong_nd G1 D1 _ _ (ipv_add_cong_nd G1 D1 _ _ _ _ (ND_EqI _ _ _ _ _ _ HD1 Hx) R2)) as R3.
    eapply ipv_eq_trans; [exact L1 |].
    eapply ipv_eq_trans; [exact L2 |].
    eapply ipv_eq_trans; [exact L3 |].
    eapply ipv_eq_trans; [exact L4 |].
    apply ipv_eq_sym; eapply ipv_eq_trans; [exact R1 | exact R3].
Qed.

Local Lemma mul_comm_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))).
Proof.
  apply (n1_ind_apply [TyN1] (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0)))).
  - apply WF_Eq; apply T_Mul; apply T_Var; reflexivity.
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    assert (Hy : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (E1 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic [TyN1] _ Hy)]).
    pose proof (ipv_inst1 [TyN1] [] TyN1 (TmVar 0) _ (Forall_nil _) Hy mul_zero_r_prv) as E2; simpl in E2.
    eapply ipv_eq_trans; [exact E1 | apply ipv_eq_sym; exact E2].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    assert (Hx : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hy : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    set (IH := FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))).
    set (D1 := [IH]).
    assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Eq; apply T_Mul; auto | constructor]).
    assert (HIH : muIPV_nd G1 D1 IH) by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (E1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1)) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hx Hy)]).
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD1 Hy Hx mul_succ_r_prv) as E2; simpl in E2.
    eapply ipv_eq_trans; [exact E1 |].
    eapply ipv_eq_trans; [eapply ipv_add_cong_nd; [apply ND_EqI; auto | exact HIH] | apply ipv_eq_sym; exact E2].
Qed.

Local Lemma mul_add_distr_r_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
               (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                      (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2))))).
  - apply WF_Eq;
      [ apply T_Mul; [apply T_Add; apply T_Var; reflexivity | apply T_Var; reflexivity]
      | apply T_Add; apply T_Mul; apply T_Var; reflexivity ].
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    assert (Hy : has_type [TyN1; TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hz : has_type [TyN1; TyN1] (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (E1 : muIPV_nd [TyN1; TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)))
      by (apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic _ _ Hy)]).
    pose proof (ipv_mul_cong_nd [TyN1; TyN1] [] _ _ _ _ E1 (ND_EqI _ _ _ _ _ _ (Forall_nil _) Hz)) as E2.
    assert (E3 : muIPV_nd [TyN1; TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 1)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic _ _ Hz)]).
    pose proof (ipv_add_cong_nd [TyN1; TyN1] [] _ _ _ _ E3 (ND_EqI _ _ _ _ _ _ (Forall_nil _) (T_Mul _ _ _ Hy Hz))) as E4.
    assert (E5 : muIPV_nd [TyN1; TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmMul (TmVar 0) (TmVar 1))) (TmMul (TmVar 0) (TmVar 1))))
      by (apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic _ _ (T_Mul _ _ _ Hy Hz))]).
    eapply ipv_eq_trans; [exact E2 | apply ipv_eq_sym; eapply ipv_eq_trans; [exact E4 | exact E5]].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    assert (Hx : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hy : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hz : has_type G1 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    set (IH := FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                         (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))).
    set (D1 := [IH]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; [apply T_Mul; [apply T_Add; auto | exact Hz] | apply T_Add; apply T_Mul; auto] | constructor]).
    assert (HIH : muIPV_nd G1 D1 IH) by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (A1 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1)) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hx Hy)]).
    pose proof (ipv_mul_cong_nd G1 D1 _ _ _ _ A1 (ND_EqI _ _ _ _ _ _ HD1 Hz)) as E1.
    assert (E2 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmAdd (TmVar 0) (TmVar 1))) (TmVar 2))
                                           (TmAdd (TmVar 2) (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ (T_Add _ _ _ Hx Hy) Hz)]).
    pose proof (ipv_add_cong_nd G1 D1 _ _ _ _ (ND_EqI _ _ _ _ _ _ HD1 Hz) HIH) as E3.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 2) (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2))
                  _ HD1 Hz (T_Mul _ _ _ Hx Hz) (T_Mul _ _ _ Hy Hz) add_assoc_prv) as E4; simpl in E4.
    assert (E5 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 2))
                                           (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hx Hz)]).
    pose proof (ipv_add_cong_nd G1 D1 _ _ _ _ (ipv_eq_sym _ _ _ _ _ E5) (ND_EqI _ _ _ _ _ _ HD1 (T_Mul _ _ _ Hy Hz))) as E6.
    eapply ipv_eq_trans; [exact E1 |].
    eapply ipv_eq_trans; [exact E2 |].
    eapply ipv_eq_trans; [exact E3 |].
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact E4 | exact E6].
Qed.

Local Lemma mul_assoc_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
               (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
                      (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2))))).
  - apply WF_Eq; repeat (apply T_Mul || (apply T_Var; reflexivity)).
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    assert (Hy : has_type [TyN1; TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hz : has_type [TyN1; TyN1] (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (E1 : muIPV_nd [TyN1; TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic _ _ Hy)]).
    pose proof (ipv_mul_cong_nd [TyN1; TyN1] [] _ _ _ _ E1 (ND_EqI _ _ _ _ _ _ (Forall_nil _) Hz)) as E2.
    assert (E3 : muIPV_nd [TyN1; TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 1)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic _ _ Hz)]).
    assert (E4 : muIPV_nd [TyN1; TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmMul (TmVar 0) (TmVar 1))) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic _ _ (T_Mul _ _ _ Hy Hz))]).
    eapply ipv_eq_trans; [exact E2 | eapply ipv_eq_trans; [exact E3 | apply ipv_eq_sym; exact E4]].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    assert (Hx : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hy : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hz : has_type G1 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    set (IH := FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
                         (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2)))).
    set (D1 := [IH]).
    assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Eq; repeat (apply T_Mul || assumption) | constructor]).
    assert (HIH : muIPV_nd G1 D1 IH) by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (M1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1)) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hx Hy)]).
    pose proof (ipv_mul_cong_nd G1 D1 _ _ _ _ M1 (ND_EqI _ _ _ _ _ _ HD1 Hz)) as E1.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 1) (TmMul (TmVar 0) (TmVar 1)) (TmVar 2)
                  _ HD1 Hy (T_Mul _ _ _ Hx Hy) Hz mul_add_distr_r_prv) as E2; simpl in E2.
    pose proof (ipv_add_cong_nd G1 D1 _ _ _ _ (ND_EqI _ _ _ _ _ _ HD1 (T_Mul _ _ _ Hy Hz)) HIH) as E3.
    assert (E4 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmMul (TmVar 1) (TmVar 2)))
                                           (TmAdd (TmMul (TmVar 1) (TmVar 2)) (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hx (T_Mul _ _ _ Hy Hz))]).
    eapply ipv_eq_trans; [exact E1 |].
    eapply ipv_eq_trans; [exact E2 |].
    eapply ipv_eq_trans; [exact E3 | apply ipv_eq_sym; exact E4].
Qed.

Local Lemma mul_swap_l_nd : forall G Delta x y z,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  has_type G y TyN1 ->
  has_type G z TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmMul x (TmMul y z)) (TmMul y (TmMul x z))).
Proof.
  intros G Delta x y z HDel Hx Hy Hz.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 x y z _ HDel Hx Hy Hz mul_assoc_prv) as E1; simpl in E1.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 x y _ HDel Hx Hy mul_comm_prv) as E2; simpl in E2.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 y x z _ HDel Hy Hx Hz mul_assoc_prv) as E3; simpl in E3.
  eapply ipv_eq_trans; [apply ipv_eq_sym; exact E1 |].
  eapply ipv_eq_trans; [eapply ipv_mul_cong_nd; [exact E2 | apply ND_EqI; auto] | exact E3].
Qed.

Local Lemma mul_le_mono_l_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
           (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
                  (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2))))).
  - apply WF_Imp; [apply WF_Sub; apply T_Var; reflexivity | apply WF_Sub; apply T_Mul; apply T_Var; reflexivity].
  - apply D0_Imp; apply D0_Sub.
  - unfold fm_subst0; simpl.
    assert (Hn1 : has_type [TyN1; TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn2 : has_type [TyN1; TyN1] (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D0 := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]).
    assert (HD0 : Forall (wf_fm [TyN1; TyN1]) D0) by (constructor; [apply WF_Sub; auto | constructor]).
    assert (E1 : muIPV_nd [TyN1; TyN1] D0 (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [exact HD0 | apply (Ax_N1_MulZero Intuitionistic _ _ Hn1)]).
    assert (E2 : muIPV_nd [TyN1; TyN1] D0 (FmEq TyN1 (TmMul TmZeroN1 (TmVar 1)) TmZeroN1))
      by (apply ND_Ax; [exact HD0 | apply (Ax_N1_MulZero Intuitionistic _ _ Hn2)]).
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact E1 |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact E2 |].
    apply sub_refl_nd; [reflexivity | exact HD0 | apply has_type_ZeroN1; reflexivity].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn1 : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hn2 : has_type G1 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    set (IH := FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
                     (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2)))).
    assert (HwIH : wf_fm G1 IH) by (apply WF_Imp; [apply WF_Sub | apply WF_Sub; apply T_Mul]; auto).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D1 := [FmSub TyN1 TyN1 (TmVar 1) (TmVar 2); IH]).
    assert (HD1 : Forall (wf_fm G1) D1) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
    assert (Hn_le : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2)))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hm_le : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2))))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity] | exact Hn_le]).
    pose proof (ipv_add_le_mono G1 D1 _ _ _ _ Hn_le Hm_le) as Hadd_le.
    assert (E1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1)) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hm Hn1)]).
    assert (E2 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 2)) (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hm Hn2)]).
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact E1 |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact E2 | exact Hadd_le].
Qed.

Local Lemma ipv_mul_le_mono_l : forall G Delta m n1 n2,
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n1 n2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmMul m n1) (TmMul m n2)).
Proof.
  intros G Delta m n1 n2 Hm Hsub.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsub) as [_ [HDel Hw]].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hw) as [Hn1 Hn2].
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 m n1 n2 _ HDel Hm Hn1 Hn2 mul_le_mono_l_prv) as Himp; simpl in Himp.
  eapply ND_ImpE; [exact Himp | exact Hsub].
Qed.

Local Lemma mul_nat3_succ_nd : forall G Delta x,
  Forall (wf_fm G) Delta ->
  has_type G x TyN1 ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmMul (TmNat 3) (TmSucc x))
               (TmSucc (TmSucc (TmSucc (TmMul (TmNat 3) x))))).
Proof.
  intros G Delta x HDel Hx.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  assert (H3 : has_type G (TmNat 3) TyN1) by (apply has_type_Nat; exact Hctx).
  pose proof (ipv_inst2 G Delta TyN1 TyN1 (TmNat 3) x _ HDel H3 Hx mul_succ_r_prv) as E1; simpl in E1.
  pose proof (add_nat_l_eq_iter_succ_nd 3 G Delta (TmMul (TmNat 3) x) HDel (T_Mul _ _ _ H3 Hx)) as E2; simpl in E2.
  eapply ipv_eq_trans; [exact E1 | exact E2].
Qed.

(* ========================================================================= *)
(* 10. Main Arity Reduction Theorems in [IPV]                                *)
(* ========================================================================= *)

Local Lemma w2_len_cong_nd : forall G Delta w1 w2,
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyN1 (w2_len w1) (w2_len w2)).
Proof.
  intros G Delta w1 w2 Hw.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw) as [Hctx _].
  change (w2_len w1) with (tm_subst0 w1 (w2_len (TmVar 0))).
  change (w2_len w2) with (tm_subst0 w2 (w2_len (TmVar 0))).
  apply (ipv_eq_cong G Delta TyW2 TyN1 (w2_len (TmVar 0)));
    [apply has_type_w2_len, T_Var; [apply wf_ctx_cons; auto | reflexivity] | exact Hw].
Qed.

Local Lemma count_ff_cong_nd : forall G Delta w1 w2,
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff w1) (count_ff w2)).
Proof.
  intros G Delta w1 w2 Hw.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw) as [Hctx _].
  change (count_ff w1) with (tm_subst0 w1 (count_ff (TmVar 0))).
  change (count_ff w2) with (tm_subst0 w2 (count_ff (TmVar 0))).
  apply (ipv_eq_cong G Delta TyW2 TyN1 (count_ff (TmVar 0)));
    [apply has_type_count_ff, T_Var; [apply wf_ctx_cons; auto | reflexivity] | exact Hw].
Qed.

Local Lemma w2_len_cons_nd : forall G Delta b w,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (w2_len (TmCons TyTwo b w)) (TmSucc (w2_len w))).
Proof.
  intros G Delta b w HDel Hb Hw.
  pose proof (ipv_inst2 G Delta TyTwo TyW2 b w _ HDel Hb Hw w2_len_cons) as H.
  change (muIPV_nd G Delta (FmEq TyN1 (w2_len (TmCons TyTwo b w)) (TmSucc (w2_len w)))) in H.
  exact H.
Qed.

Local Lemma count_ff_cons_tt_eq_nd : forall G Delta b w,
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo b TmTT) ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff (TmCons TyTwo b w)) (count_ff w)).
Proof.
  intros G Delta b w Hw Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [HDel _]].
  eapply ipv_eq_trans;
    [ eapply count_ff_cons_cong_nd; [exact Hb | apply ND_EqI; auto]
    | apply count_ff_cons_tt_nd; auto ].
Qed.

Local Lemma count_ff_cons_ff_eq_nd : forall G Delta b w,
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo b TmFF) ->
  muIPV_nd G Delta (FmEq TyN1 (count_ff (TmCons TyTwo b w)) (TmSucc (count_ff w))).
Proof.
  intros G Delta b w Hw Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [HDel _]].
  eapply ipv_eq_trans;
    [ eapply count_ff_cons_cong_nd; [exact Hb | apply ND_EqI; auto]
    | apply count_ff_cons_ff_nd; auto ].
Qed.

Local Lemma arity_red_at_count_prv :
  muIPV_prv [TyCNF3; TyN1; TyW2; TySuperAssign]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
      (FmEq TyN1 (w2_len (arity_red_at (TmVar 1) (TmVar 2) (TmVar 3) (TmVar 0)))
                 (TmMul (TmNat 3) (w2_len (eval_3cnf_at (TmVar 1) (TmVar 2) (TmVar 0)))))).
Proof.
  apply (list_ind_apply [TyN1; TyW2; TySuperAssign] TyIClause3
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
             (FmEq TyN1 (w2_len (arity_red_at (TmVar 1) (TmVar 2) (TmVar 3) (TmVar 0)))
                        (TmMul (TmNat 3) (w2_len (eval_3cnf_at (TmVar 1) (TmVar 2) (TmVar 0))))))
           eq_refl).
  - apply WF_Imp;
      [ apply WF_Sub; [eapply T_Norm; apply T_Var; reflexivity | apply T_Var; reflexivity]
      | apply WF_Eq;
          [ apply has_type_w2_len; eapply has_type_arity_red_at; apply T_Var; reflexivity
          | apply T_Mul; [apply has_type_Nat; reflexivity | apply has_type_w2_len; eapply has_type_eval_3cnf_at; apply T_Var; reflexivity] ] ].
  - apply D0_Imp; [apply D0_Sub | apply D0_Eq].
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyW2; TySuperAssign]).
    assert (Hcap : has_type G0 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hu : has_type G0 (TmVar 1) TyW2) by (apply T_Var; reflexivity).
    assert (Hnil3 : has_type G0 (TmNil TyIClause3) TyCNF3) by (apply has_type_Nil; reflexivity).
    assert (H3 : has_type G0 (TmNat 3) TyN1) by (apply has_type_Nat; reflexivity).
    set (A0 := FmSub TyN1 TyN1 (TmNorm (TmNil TyIClause3)) (TmVar 0)).
    assert (HwA0 : wf_fm G0 A0) by (apply WF_Sub; [eapply T_Norm; exact Hnil3 | exact Hcap]).
    apply ND_ImpI; [exact HwA0 |].
    set (D0 := [A0]); assert (HD0 : Forall (wf_fm G0) D0) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
    assert (Ea : muIPV_nd G0 D0 (FmEq TyW2 (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmNil TyIClause3)) (TmNil TyTwo)))
      by (apply prv_to_ipv; [exact HD0 | exact arity_red_at_nil]).
    pose proof (ipv_inst2 G0 D0 TyN1 TyW2 (TmVar 0) (TmVar 1) _ HD0 Hcap Hu eval_3cnf_at_nil) as Ee.
    change (muIPV_nd G0 D0 (FmEq TyW2 (eval_3cnf_at (TmVar 0) (TmVar 1) (TmNil TyIClause3)) (TmNil TyTwo))) in Ee.
    assert (Elen0 : muIPV_nd G0 D0 (FmEq TyN1 (w2_len (TmNil TyTwo)) TmZeroN1))
      by (apply list_len_nil_nd; [reflexivity | reflexivity | exact HD0]).
    assert (L1 : muIPV_nd G0 D0 (FmEq TyN1 (w2_len (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmNil TyIClause3))) TmZeroN1))
      by (eapply ipv_eq_trans; [eapply w2_len_cong_nd; exact Ea | exact Elen0]).
    assert (L0 : muIPV_nd G0 D0 (FmEq TyN1 (w2_len (eval_3cnf_at (TmVar 0) (TmVar 1) (TmNil TyIClause3))) TmZeroN1))
      by (eapply ipv_eq_trans; [eapply w2_len_cong_nd; exact Ee | exact Elen0]).
    pose proof (ipv_inst1 G0 D0 TyN1 (TmNat 3) _ HD0 H3 mul_zero_r_prv) as Emz; simpl in Emz.
    eapply ipv_eq_trans; [exact L1 |].
    apply ipv_eq_sym; eapply ipv_eq_trans; [eapply ipv_mul_cong_nd; [apply ND_EqI; auto | exact L0] | exact Emz].
  - simpl.
    set (G2 := [TyCNF3; TyIClause3; TyN1; TyW2; TySuperAssign]).
    assert (Hrest : has_type G2 (TmVar 0) TyCNF3) by (apply T_Var; reflexivity).
    assert (Hic : has_type G2 (TmVar 1) TyIClause3) by (apply T_Var; reflexivity).
    assert (Hcap : has_type G2 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    assert (Hu : has_type G2 (TmVar 3) TyW2) by (apply T_Var; reflexivity).
    assert (Hy : has_type G2 (TmVar 4) TySuperAssign) by (apply T_Var; reflexivity).
    assert (Hcons : has_type G2 (TmCons TyIClause3 (TmVar 1) (TmVar 0)) TyCNF3) by (apply has_type_Cons; auto).
    assert (H3 : has_type G2 (TmNat 3) TyN1) by (apply has_type_Nat; reflexivity).
    set (r1 := arity_red_at (TmVar 2) (TmVar 3) (TmVar 4) (TmVar 0)).
    set (r0 := eval_3cnf_at (TmVar 2) (TmVar 3) (TmVar 0)).
    assert (Hr1 : has_type G2 r1 TyW2) by (eapply has_type_arity_red_at; eauto).
    assert (Hr0 : has_type G2 r0 TyW2) by (eapply has_type_eval_3cnf_at; eauto).
    set (IH := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))
                     (FmEq TyN1 (w2_len r1) (TmMul (TmNat 3) (w2_len r0)))).
    set (A := FmSub TyN1 TyN1 (TmNorm (TmCons TyIClause3 (TmVar 1) (TmVar 0))) (TmVar 2)).
    assert (HwIH : wf_fm G2 IH)
      by (apply WF_Imp; [apply WF_Sub; [eapply T_Norm; exact Hrest | exact Hcap] | apply WF_Eq; [apply has_type_w2_len; exact Hr1 | apply T_Mul; [exact H3 | apply has_type_w2_len; exact Hr0]]]).
    assert (HwA : wf_fm G2 A) by (apply WF_Sub; [eapply T_Norm; exact Hcons | exact Hcap]).
    apply ND_ImpI; [exact HwA |].
    set (D2 := [A; IH]); assert (HD2 : Forall (wf_fm G2) D2) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
    assert (HA : muIPV_nd G2 D2 A) by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    assert (Hrest_le_cap : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
      by (eapply ipv_sub_trans; [| exact HA]; eapply ipv_norm_mono; apply tl_sub_cons_nd; auto).
    assert (HIH_eq : muIPV_nd G2 D2 (FmEq TyN1 (w2_len r1) (TmMul (TmNat 3) (w2_len r0))))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity] | exact Hrest_le_cap]).
    set (b1 := __eval_con1 (TmVar 3) (TmVar 4) (TmVar 1)).
    set (b2 := __eval_con2 (TmVar 3) (TmVar 4) (TmVar 1)).
    set (b3 := __eval_con3 (TmVar 3) (TmVar 4) (TmVar 1)).
    set (b0 := __eval_clause3 (TmVar 3) (TmSnd (TmVar 1))).
    assert (Hb1 : has_type G2 b1 TyTwo) by (apply has_type_eval_con1; auto).
    assert (Hb2 : has_type G2 b2 TyTwo) by (apply has_type_eval_con2; auto).
    assert (Hb3 : has_type G2 b3 TyTwo) by (apply has_type_eval_con3; auto).
    assert (Hb0 : has_type G2 b0 TyTwo) by (apply has_type_eval_clause3; [exact Hu | eapply T_Snd; exact Hic]).
    pose proof (ipv_inst5 G2 D2 TyN1 TyW2 TySuperAssign TyIClause3 TyCNF3
                  (TmVar 2) (TmVar 3) (TmVar 4) (TmVar 1) (TmVar 0) _ HD2 Hcap Hu Hy Hic Hrest arity_red_at_cons) as Ha_imp.
    change (muIPV_nd G2 D2
             (FmImp A (FmEq TyW2 (arity_red_at (TmVar 2) (TmVar 3) (TmVar 4) (TmCons TyIClause3 (TmVar 1) (TmVar 0)))
                                 (TmCons TyTwo b1 (TmCons TyTwo b2 (TmCons TyTwo b3 r1)))))) in Ha_imp.
    pose proof (ND_ImpE _ _ _ _ _ _ Ha_imp HA) as Ea.
    pose proof (ipv_inst4 G2 D2 TyN1 TyW2 TyIClause3 TyCNF3
                  (TmVar 2) (TmVar 3) (TmVar 1) (TmVar 0) _ HD2 Hcap Hu Hic Hrest eval_3cnf_at_cons) as He_imp.
    change (muIPV_nd G2 D2
             (FmImp A (FmEq TyW2 (eval_3cnf_at (TmVar 2) (TmVar 3) (TmCons TyIClause3 (TmVar 1) (TmVar 0)))
                                 (TmCons TyTwo b0 r0)))) in He_imp.
    pose proof (ND_ImpE _ _ _ _ _ _ He_imp HA) as Ee.
    assert (Hc3 : has_type G2 (TmCons TyTwo b3 r1) TyW2) by (apply has_type_Cons; auto).
    assert (Hc2 : has_type G2 (TmCons TyTwo b2 (TmCons TyTwo b3 r1)) TyW2) by (apply has_type_Cons; auto).
    assert (El1 : muIPV_nd G2 D2
                    (FmEq TyN1 (w2_len (arity_red_at (TmVar 2) (TmVar 3) (TmVar 4) (TmCons TyIClause3 (TmVar 1) (TmVar 0))))
                               (TmSucc (TmSucc (TmSucc (w2_len r1)))))).
    { eapply ipv_eq_trans; [eapply w2_len_cong_nd; exact Ea |].
      eapply ipv_eq_trans; [apply w2_len_cons_nd; auto |].
      apply ipv_succ_cong_nd; eapply ipv_eq_trans; [apply w2_len_cons_nd; auto |].
      apply ipv_succ_cong_nd, w2_len_cons_nd; auto. }
    assert (El0 : muIPV_nd G2 D2
                    (FmEq TyN1 (w2_len (eval_3cnf_at (TmVar 2) (TmVar 3) (TmCons TyIClause3 (TmVar 1) (TmVar 0))))
                               (TmSucc (w2_len r0))))
      by (eapply ipv_eq_trans; [eapply w2_len_cong_nd; exact Ee | apply w2_len_cons_nd; auto]).
    eapply ipv_eq_trans; [exact El1 |].
    eapply ipv_eq_trans; [eapply (iter_succ_eq_cong_nd 3); exact HIH_eq |].
    apply ipv_eq_sym; eapply ipv_eq_trans;
      [ eapply ipv_mul_cong_nd; [apply ND_EqI; auto | exact El0]
      | apply mul_nat3_succ_nd; [exact HD2 | apply has_type_w2_len; exact Hr0] ].
Qed.

Theorem arity_red_count :
  fp_prv __fp_ipv [TyW2; TySuperAssign; TyCNF3]
    (FmEq TyN1 (w2_len (arity_red (TmVar 0) (TmVar 1) (TmVar 2)))
               (TmMul (TmNat 3) (w2_len (eval_3cnf (TmVar 0) (TmVar 2))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TySuperAssign; TyCNF3]).
  assert (Hu : has_type G (TmVar 0) TyW2) by (apply T_Var; reflexivity).
  assert (Hy : has_type G (TmVar 1) TySuperAssign) by (apply T_Var; reflexivity).
  assert (Hphi : has_type G (TmVar 2) TyCNF3) by (apply T_Var; reflexivity).
  pose proof (ipv_inst4 G [] TyCNF3 TyN1 TyW2 TySuperAssign
                (TmVar 2) (TmNorm (TmVar 2)) (TmVar 0) (TmVar 1)
                _ (Forall_nil _) Hphi (T_Norm _ _ _ Hphi) Hu Hy arity_red_at_count_prv) as Himp.
  change (muIPV_nd G []
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmVar 2)))
                  (FmEq TyN1 (w2_len (arity_red (TmVar 0) (TmVar 1) (TmVar 2)))
                             (TmMul (TmNat 3) (w2_len (eval_3cnf (TmVar 0) (TmVar 2))))))) in Himp.
  eapply ND_ImpE; [exact Himp | apply sub_refl_nd; [reflexivity | constructor | eapply T_Norm; exact Hphi]].
Qed.

Local Lemma arity_red_at_complete_prv :
  muIPV_prv [TyCNF3; TyN1; TyW2; TySuperAssign]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
      (FmImp (FmEq TyN1 (count_ff (eval_3cnf_at (TmVar 1) (TmVar 2) (TmVar 0))) TmZeroN1)
        (FmImp (FmEq TyTwo (super_consistent (TmVar 2) (TmVar 3) (TmVar 0)) TmTT)
          (FmEq TyN1 (count_ff (arity_red_at (TmVar 1) (TmVar 2) (TmVar 3) (TmVar 0))) TmZeroN1)))).
Proof.
  apply (list_ind_apply [TyN1; TyW2; TySuperAssign] TyIClause3
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
             (FmImp (FmEq TyN1 (count_ff (eval_3cnf_at (TmVar 1) (TmVar 2) (TmVar 0))) TmZeroN1)
               (FmImp (FmEq TyTwo (super_consistent (TmVar 2) (TmVar 3) (TmVar 0)) TmTT)
                 (FmEq TyN1 (count_ff (arity_red_at (TmVar 1) (TmVar 2) (TmVar 3) (TmVar 0))) TmZeroN1))))
           eq_refl).
  - apply WF_Imp; [apply WF_Sub; [eapply T_Norm; apply T_Var; reflexivity | apply T_Var; reflexivity] |].
    apply WF_Imp; [apply WF_Eq; [apply has_type_count_ff; eapply has_type_eval_3cnf_at; apply T_Var; reflexivity | apply has_type_ZeroN1; reflexivity] |].
    apply WF_Imp; [apply WF_Eq; [apply has_type_super_consistent; apply T_Var; reflexivity | apply has_type_TT; reflexivity] |].
    apply WF_Eq; [apply has_type_count_ff; eapply has_type_arity_red_at; apply T_Var; reflexivity | apply has_type_ZeroN1; reflexivity].
  - repeat (apply D0_Imp || apply D0_Sub || apply D0_Eq).
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyW2; TySuperAssign]).
    assert (Hcap : has_type G0 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hu : has_type G0 (TmVar 1) TyW2) by (apply T_Var; reflexivity).
    assert (Hy : has_type G0 (TmVar 2) TySuperAssign) by (apply T_Var; reflexivity).
    assert (Hnil3 : has_type G0 (TmNil TyIClause3) TyCNF3) by (apply has_type_Nil; reflexivity).
    set (P1 := FmSub TyN1 TyN1 (TmNorm (TmNil TyIClause3)) (TmVar 0)).
    set (P2 := FmEq TyN1 (count_ff (eval_3cnf_at (TmVar 0) (TmVar 1) (TmNil TyIClause3))) TmZeroN1).
    set (P3 := FmEq TyTwo (super_consistent (TmVar 1) (TmVar 2) (TmNil TyIClause3)) TmTT).
    assert (Hw1 : wf_fm G0 P1) by (apply WF_Sub; [eapply T_Norm; exact Hnil3 | exact Hcap]).
    assert (Hw2 : wf_fm G0 P2) by (apply WF_Eq; [apply has_type_count_ff; eapply has_type_eval_3cnf_at; eauto | apply has_type_ZeroN1; reflexivity]).
    assert (Hw3 : wf_fm G0 P3) by (apply WF_Eq; [apply has_type_super_consistent; auto | apply has_type_TT; reflexivity]).
    apply ND_ImpI; [exact Hw1 | apply ND_ImpI; [exact Hw2 | apply ND_ImpI; [exact Hw3 |]]].
    set (D0 := [P3; P2; P1]); assert (HD0 : Forall (wf_fm G0) D0) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
    assert (Ea : muIPV_nd G0 D0 (FmEq TyW2 (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmNil TyIClause3)) (TmNil TyTwo)))
      by (apply prv_to_ipv; [exact HD0 | exact arity_red_at_nil]).
    eapply ipv_eq_trans;
      [ eapply count_ff_cong_nd; exact Ea
      | apply count_ff_b_nil_nd; [exact HD0 | apply has_type_Nil; reflexivity] ].
  - simpl.
    set (G2 := [TyCNF3; TyIClause3; TyN1; TyW2; TySuperAssign]).
    assert (Hrest : has_type G2 (TmVar 0) TyCNF3) by (apply T_Var; reflexivity).
    assert (Hic : has_type G2 (TmVar 1) TyIClause3) by (apply T_Var; reflexivity).
    assert (Hcap : has_type G2 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    assert (Hu : has_type G2 (TmVar 3) TyW2) by (apply T_Var; reflexivity).
    assert (Hy : has_type G2 (TmVar 4) TySuperAssign) by (apply T_Var; reflexivity).
    assert (Hcons : has_type G2 (TmCons TyIClause3 (TmVar 1) (TmVar 0)) TyCNF3) by (apply has_type_Cons; auto).
    set (r1 := arity_red_at (TmVar 2) (TmVar 3) (TmVar 4) (TmVar 0)).
    set (r0 := eval_3cnf_at (TmVar 2) (TmVar 3) (TmVar 0)).
    assert (Hr1 : has_type G2 r1 TyW2) by (eapply has_type_arity_red_at; eauto).
    assert (Hr0 : has_type G2 r0 TyW2) by (eapply has_type_eval_3cnf_at; eauto).
    set (IH := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))
                 (FmImp (FmEq TyN1 (count_ff r0) TmZeroN1)
                   (FmImp (FmEq TyTwo (super_consistent (TmVar 3) (TmVar 4) (TmVar 0)) TmTT)
                          (FmEq TyN1 (count_ff r1) TmZeroN1)))).
    set (P1 := FmSub TyN1 TyN1 (TmNorm (TmCons TyIClause3 (TmVar 1) (TmVar 0))) (TmVar 2)).
    set (P2 := FmEq TyN1 (count_ff (eval_3cnf_at (TmVar 2) (TmVar 3) (TmCons TyIClause3 (TmVar 1) (TmVar 0)))) TmZeroN1).
    set (P3 := FmEq TyTwo (super_consistent (TmVar 3) (TmVar 4) (TmCons TyIClause3 (TmVar 1) (TmVar 0))) TmTT).
    assert (HwIH : wf_fm G2 IH)
      by (apply WF_Imp; [apply WF_Sub; [eapply T_Norm; exact Hrest | exact Hcap] | apply WF_Imp; [apply WF_Eq; [apply has_type_count_ff; exact Hr0 | apply has_type_ZeroN1; reflexivity] | apply WF_Imp; [apply WF_Eq; [apply has_type_super_consistent; auto | apply has_type_TT; reflexivity] | apply WF_Eq; [apply has_type_count_ff; exact Hr1 | apply has_type_ZeroN1; reflexivity]]]]).
    assert (Hw1 : wf_fm G2 P1) by (apply WF_Sub; [eapply T_Norm; exact Hcons | exact Hcap]).
    assert (Hw2 : wf_fm G2 P2) by (apply WF_Eq; [apply has_type_count_ff; eapply has_type_eval_3cnf_at; eauto | apply has_type_ZeroN1; reflexivity]).
    assert (Hw3 : wf_fm G2 P3) by (apply WF_Eq; [apply has_type_super_consistent; auto | apply has_type_TT; reflexivity]).
    apply ND_ImpI; [exact Hw1 | apply ND_ImpI; [exact Hw2 | apply ND_ImpI; [exact Hw3 |]]].
    set (D2 := [P3; P2; P1; IH]); assert (HD2 : Forall (wf_fm G2) D2) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
    assert (HP1 : muIPV_nd G2 D2 P1) by (apply ND_Hyp; [reflexivity | exact HD2 | right; right; left; reflexivity]).
    assert (HP2 : muIPV_nd G2 D2 P2) by (apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity]).
    assert (HP3 : muIPV_nd G2 D2 P3) by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    assert (HIH : muIPV_nd G2 D2 IH) by (apply ND_Hyp; [reflexivity | exact HD2 | right; right; right; left; reflexivity]).
    set (b0 := __eval_clause3 (TmVar 3) (TmSnd (TmVar 1))).
    set (b1 := __eval_con1 (TmVar 3) (TmVar 4) (TmVar 1)).
    set (b2 := __eval_con2 (TmVar 3) (TmVar 4) (TmVar 1)).
    set (b3 := __eval_con3 (TmVar 3) (TmVar 4) (TmVar 1)).
    assert (Hb0 : has_type G2 b0 TyTwo) by (apply has_type_eval_clause3; [exact Hu | eapply T_Snd; exact Hic]).
    assert (Hb1 : has_type G2 b1 TyTwo) by (apply has_type_eval_con1; auto).
    assert (Hb2 : has_type G2 b2 TyTwo) by (apply has_type_eval_con2; auto).
    assert (Hb3 : has_type G2 b3 TyTwo) by (apply has_type_eval_con3; auto).
    pose proof (ipv_inst4 G2 D2 TyN1 TyW2 TyIClause3 TyCNF3
                  (TmVar 2) (TmVar 3) (TmVar 1) (TmVar 0) _ HD2 Hcap Hu Hic Hrest eval_3cnf_at_cons) as He_imp.
    change (muIPV_nd G2 D2
             (FmImp P1 (FmEq TyW2 (eval_3cnf_at (TmVar 2) (TmVar 3) (TmCons TyIClause3 (TmVar 1) (TmVar 0)))
                                  (TmCons TyTwo b0 r0)))) in He_imp.
    pose proof (ND_ImpE _ _ _ _ _ _ He_imp HP1) as Ee.
    assert (Hc_ev : muIPV_nd G2 D2 (FmEq TyN1 (count_ff (TmCons TyTwo b0 r0)) TmZeroN1))
      by (eapply ipv_eq_trans; [eapply ipv_eq_sym, count_ff_cong_nd; exact Ee | exact HP2]).
    destruct (count_ff_cons_eq_zero_nd G2 D2 b0 r0 Hb0 Hr0 Hc_ev) as [Hb0_tt Hr0_z].
    pose proof (ipv_inst4 G2 D2 TyW2 TySuperAssign TyIClause3 TyCNF3
                  (TmVar 3) (TmVar 4) (TmVar 1) (TmVar 0) _ HD2 Hu Hy Hic Hrest super_consistent_cons) as Esc.
    change (muIPV_nd G2 D2
             (FmEq TyTwo (super_consistent (TmVar 3) (TmVar 4) (TmCons TyIClause3 (TmVar 1) (TmVar 0)))
               (__band (__sym8_eq (__sym8_nth (TmVar 4) (TmFst (TmVar 1)))
                                  (__clause_tuple (TmVar 3) (TmSnd (TmVar 1))))
                       (super_consistent (TmVar 3) (TmVar 4) (TmVar 0))))) in Esc.
    assert (Hband_sc : muIPV_nd G2 D2
                         (FmEq TyTwo
                           (__band (__sym8_eq (__sym8_nth (TmVar 4) (TmFst (TmVar 1)))
                                              (__clause_tuple (TmVar 3) (TmSnd (TmVar 1))))
                                   (super_consistent (TmVar 3) (TmVar 4) (TmVar 0)))
                           TmTT))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Esc | exact HP3]).
    assert (Hsym_ty : has_type G2 (__sym8_eq (__sym8_nth (TmVar 4) (TmFst (TmVar 1)))
                                             (__clause_tuple (TmVar 3) (TmSnd (TmVar 1)))) TyTwo)
      by (apply has_type_sym8_eq; [apply has_type_sym8_nth; [exact Hy | eapply T_Fst; exact Hic] | apply has_type_clause_tuple; [exact Hu | eapply T_Snd; exact Hic]]).
    destruct (band_eq_tt_nd G2 D2 _ _ Hsym_ty (has_type_super_consistent _ _ _ _ Hu Hy Hrest) Hband_sc)
      as [Hsym_tt Hsc_rest].
    assert (Hrest_le_cap : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
      by (eapply ipv_sub_trans; [| exact HP1]; eapply ipv_norm_mono; apply tl_sub_cons_nd; auto).
    assert (Hr1_z : muIPV_nd G2 D2 (FmEq TyN1 (count_ff r1) TmZeroN1))
      by (eapply ND_ImpE; [eapply ND_ImpE; [eapply ND_ImpE; [exact HIH | exact Hrest_le_cap] | exact Hr0_z] | exact Hsc_rest]).
    pose proof (ipv_inst3 G2 D2 TyW2 TySuperAssign TyIClause3
                  (TmVar 3) (TmVar 4) (TmVar 1) _ HD2 Hu Hy Hic clause_complete_step_prv) as Hcc.
    change (muIPV_nd G2 D2
             (FmImp (FmEq TyTwo b0 TmTT)
               (FmImp (FmEq TyTwo (__sym8_eq (__sym8_nth (TmVar 4) (TmFst (TmVar 1)))
                                             (__clause_tuple (TmVar 3) (TmSnd (TmVar 1)))) TmTT)
                 (FmAnd (FmEq TyTwo b1 TmTT) (FmAnd (FmEq TyTwo b2 TmTT) (FmEq TyTwo b3 TmTT)))))) in Hcc.
    pose proof (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hcc Hb0_tt) Hsym_tt) as Hcons_tt.
    pose proof (ND_AndE1 _ _ _ _ _ _ Hcons_tt) as Hb1_tt.
    pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hcons_tt)) as Hb2_tt.
    pose proof (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hcons_tt)) as Hb3_tt.
    pose proof (ipv_inst5 G2 D2 TyN1 TyW2 TySuperAssign TyIClause3 TyCNF3
                  (TmVar 2) (TmVar 3) (TmVar 4) (TmVar 1) (TmVar 0) _ HD2 Hcap Hu Hy Hic Hrest arity_red_at_cons) as Ha_imp.
    change (muIPV_nd G2 D2
             (FmImp P1 (FmEq TyW2 (arity_red_at (TmVar 2) (TmVar 3) (TmVar 4) (TmCons TyIClause3 (TmVar 1) (TmVar 0)))
                                  (TmCons TyTwo b1 (TmCons TyTwo b2 (TmCons TyTwo b3 r1)))))) in Ha_imp.
    pose proof (ND_ImpE _ _ _ _ _ _ Ha_imp HP1) as Ea.
    assert (Hc3 : has_type G2 (TmCons TyTwo b3 r1) TyW2) by (apply has_type_Cons; auto).
    assert (Hc2 : has_type G2 (TmCons TyTwo b2 (TmCons TyTwo b3 r1)) TyW2) by (apply has_type_Cons; auto).
    eapply ipv_eq_trans; [eapply count_ff_cong_nd; exact Ea |].
    eapply ipv_eq_trans; [apply count_ff_cons_tt_eq_nd; [exact Hc2 | exact Hb1_tt] |].
    eapply ipv_eq_trans; [apply count_ff_cons_tt_eq_nd; [exact Hc3 | exact Hb2_tt] |].
    eapply ipv_eq_trans; [apply count_ff_cons_tt_eq_nd; [exact Hr1 | exact Hb3_tt] | exact Hr1_z].
Qed.

Theorem arity_red_complete :
  fp_prv __fp_ipv [TyW2; TySuperAssign; TyCNF3]
    (FmImp (FmEq TyN1 (count_ff (eval_3cnf (TmVar 0) (TmVar 2))) TmZeroN1)
      (FmImp (FmEq TyTwo (super_consistent (TmVar 0) (TmVar 1) (TmVar 2)) TmTT)
        (FmEq TyN1 (count_ff (arity_red (TmVar 0) (TmVar 1) (TmVar 2))) TmZeroN1))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TySuperAssign; TyCNF3]).
  assert (Hu : has_type G (TmVar 0) TyW2) by (apply T_Var; reflexivity).
  assert (Hy : has_type G (TmVar 1) TySuperAssign) by (apply T_Var; reflexivity).
  assert (Hphi : has_type G (TmVar 2) TyCNF3) by (apply T_Var; reflexivity).
  pose proof (ipv_inst4 G [] TyCNF3 TyN1 TyW2 TySuperAssign
                (TmVar 2) (TmNorm (TmVar 2)) (TmVar 0) (TmVar 1)
                _ (Forall_nil _) Hphi (T_Norm _ _ _ Hphi) Hu Hy arity_red_at_complete_prv) as Himp.
  change (muIPV_nd G []
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmVar 2)))
             (FmImp (FmEq TyN1 (count_ff (eval_3cnf (TmVar 0) (TmVar 2))) TmZeroN1)
               (FmImp (FmEq TyTwo (super_consistent (TmVar 0) (TmVar 1) (TmVar 2)) TmTT)
                 (FmEq TyN1 (count_ff (arity_red (TmVar 0) (TmVar 1) (TmVar 2))) TmZeroN1))))) in Himp.
  eapply ND_ImpE; [exact Himp | apply sub_refl_nd; [reflexivity | constructor | eapply T_Norm; exact Hphi]].
Qed.

Local Lemma count_ff_cons_ff_le_nd : forall G Delta c b w,
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo b TmFF) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 c (count_ff w)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc c) (count_ff (TmCons TyTwo b w))).
Proof.
  intros G Delta c b w Hw Hb Hle.
  eapply ipv_sub_eq_r;
    [ eapply ipv_eq_sym, count_ff_cons_ff_eq_nd; [exact Hw | exact Hb]
    | apply ipv_succ_le_mono; exact Hle ].
Qed.

Local Lemma clause_unsat_step_prv :
  muIPV_prv [TyW2; TySuperAssign; TyIClause3; TyW2; TyW2]
    (FmImp (FmSub TyN1 TyN1 (count_ff (TmVar 3)) (count_ff (TmVar 4)))
      (FmSub TyN1 TyN1
        (count_ff (TmCons TyTwo (__eval_clause3 (TmVar 0) (TmSnd (TmVar 2))) (TmVar 3)))
        (count_ff (TmCons TyTwo (__eval_con1 (TmVar 0) (TmVar 1) (TmVar 2))
                    (TmCons TyTwo (__eval_con2 (TmVar 0) (TmVar 1) (TmVar 2))
                      (TmCons TyTwo (__eval_con3 (TmVar 0) (TmVar 1) (TmVar 2)) (TmVar 4))))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TySuperAssign; TyIClause3; TyW2; TyW2]).
  assert (Hu : has_type G (TmVar 0) TyW2) by (apply T_Var; reflexivity).
  assert (Hy : has_type G (TmVar 1) TySuperAssign) by (apply T_Var; reflexivity).
  assert (Hic : has_type G (TmVar 2) TyIClause3) by (apply T_Var; reflexivity).
  assert (Hr0 : has_type G (TmVar 3) TyW2) by (apply T_Var; reflexivity).
  assert (Hr1 : has_type G (TmVar 4) TyW2) by (apply T_Var; reflexivity).
  assert (Hff : has_type G TmFF TyTwo) by (apply has_type_FF; reflexivity).
  assert (Htt : has_type G TmTT TyTwo) by (apply has_type_TT; reflexivity).
  set (b0 := __eval_clause3 (TmVar 0) (TmSnd (TmVar 2))).
  set (b1 := __eval_con1 (TmVar 0) (TmVar 1) (TmVar 2)).
  set (b2 := __eval_con2 (TmVar 0) (TmVar 1) (TmVar 2)).
  set (b3 := __eval_con3 (TmVar 0) (TmVar 1) (TmVar 2)).
  assert (Hb0 : has_type G b0 TyTwo) by (apply has_type_eval_clause3; [exact Hu | eapply T_Snd; exact Hic]).
  assert (Hb1 : has_type G b1 TyTwo) by (apply has_type_eval_con1; auto).
  assert (Hb2 : has_type G b2 TyTwo) by (apply has_type_eval_con2; auto).
  assert (Hb3 : has_type G b3 TyTwo) by (apply has_type_eval_con3; auto).
  set (w3 := TmCons TyTwo b3 (TmVar 4)).
  set (w2 := TmCons TyTwo b2 w3).
  set (w1 := TmCons TyTwo b1 w2).
  assert (Hw3 : has_type G w3 TyW2) by (apply has_type_Cons; auto).
  assert (Hw2 : has_type G w2 TyW2) by (apply has_type_Cons; auto).
  assert (Hw1 : has_type G w1 TyW2) by (apply has_type_Cons; auto).
  set (Prem := FmSub TyN1 TyN1 (count_ff (TmVar 3)) (count_ff (TmVar 4))).
  assert (HwPrem : wf_fm G Prem) by (apply WF_Sub; apply has_type_count_ff; auto).
  apply ND_ImpI; [exact HwPrem |].
  set (D0 := [Prem]); assert (HD0 : Forall (wf_fm G) D0) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
  assert (Hle01 : forall Delta, Forall (wf_fm G) Delta -> In Prem Delta ->
                    muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff (TmVar 3)) (count_ff (TmVar 4))))
    by (intros Delta HDel Hin; apply ND_Hyp; [reflexivity | exact HDel | exact Hin]).
  assert (Hge3 : forall Delta, Forall (wf_fm G) Delta ->
                   muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff (TmVar 4)) (count_ff w3)))
    by (intros Delta HDel; apply count_ff_cons_ge_nd; auto).
  assert (Hge2 : forall Delta, Forall (wf_fm G) Delta ->
                   muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff w3) (count_ff w2)))
    by (intros Delta HDel; apply count_ff_cons_ge_nd; auto).
  assert (Hge1 : forall Delta, Forall (wf_fm G) Delta ->
                   muIPV_nd G Delta (FmSub TyN1 TyN1 (count_ff w2) (count_ff w1)))
    by (intros Delta HDel; apply count_ff_cons_ge_nd; auto).
  eapply ND_OrE; [exact (two_exhaust_nd G D0 b0 HD0 Hb0) | |].
  - (* b0 = TmFF *)
    set (D1 := FmEq TyTwo b0 TmFF :: D0).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HD0]).
    eapply ipv_sub_eq_l;
      [ eapply ipv_eq_sym, count_ff_cons_ff_eq_nd; [exact Hr0 | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]] |].
    eapply ND_OrE; [exact (two_exhaust_nd G D1 b1 HD1 Hb1) | |].
    + (* b1 = TmFF *)
      set (D2 := FmEq TyTwo b1 TmFF :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; auto | exact HD1]).
      apply count_ff_cons_ff_le_nd;
        [ exact Hw2
        | apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]
        | eapply ipv_sub_trans; [apply Hle01; [exact HD2 | right; right; left; reflexivity] | eapply ipv_sub_trans; [apply Hge3; exact HD2 | apply Hge2; exact HD2]] ].
    + (* b1 = TmTT *)
      set (D2 := FmEq TyTwo b1 TmTT :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; auto | exact HD1]).
      eapply ND_OrE; [exact (two_exhaust_nd G D2 b2 HD2 Hb2) | |].
      * (* b2 = TmFF *)
        set (D3 := FmEq TyTwo b2 TmFF :: D2).
        assert (HD3 : Forall (wf_fm G) D3) by (constructor; [apply WF_Eq; auto | exact HD2]).
        eapply ipv_sub_trans; [| apply Hge1; exact HD3].
        apply count_ff_cons_ff_le_nd;
          [ exact Hw3
          | apply ND_Hyp; [reflexivity | exact HD3 | left; reflexivity]
          | eapply ipv_sub_trans; [apply Hle01; [exact HD3 | right; right; right; left; reflexivity] | apply Hge3; exact HD3] ].
      * (* b2 = TmTT *)
        set (D3 := FmEq TyTwo b2 TmTT :: D2).
        assert (HD3 : Forall (wf_fm G) D3) by (constructor; [apply WF_Eq; auto | exact HD2]).
        eapply ND_OrE; [exact (two_exhaust_nd G D3 b3 HD3 Hb3) | |].
        -- (* b3 = TmFF *)
           set (D4 := FmEq TyTwo b3 TmFF :: D3).
           assert (HD4 : Forall (wf_fm G) D4) by (constructor; [apply WF_Eq; auto | exact HD3]).
           eapply ipv_sub_trans; [| apply Hge1; exact HD4].
           eapply ipv_sub_trans; [| apply Hge2; exact HD4].
           apply count_ff_cons_ff_le_nd;
             [ exact Hr1
             | apply ND_Hyp; [reflexivity | exact HD4 | left; reflexivity]
             | apply Hle01; [exact HD4 | right; right; right; right; left; reflexivity] ].
        -- (* b3 = TmTT: contradicts b0 = TmFF by clause_sound_step_prv *)
           set (D4 := FmEq TyTwo b3 TmTT :: D3).
           assert (HD4 : Forall (wf_fm G) D4) by (constructor; [apply WF_Eq; auto | exact HD3]).
           pose proof (ipv_inst3 G D4 TyW2 TySuperAssign TyIClause3
                         (TmVar 0) (TmVar 1) (TmVar 2) _ HD4 Hu Hy Hic clause_sound_step_prv) as Hcs.
           change (muIPV_nd G D4
                    (FmImp (FmEq TyTwo b1 TmTT)
                      (FmImp (FmEq TyTwo b2 TmTT)
                        (FmImp (FmEq TyTwo b3 TmTT) (FmEq TyTwo b0 TmTT))))) in Hcs.
           assert (Hb1_tt : muIPV_nd G D4 (FmEq TyTwo b1 TmTT))
             by (apply ND_Hyp; [reflexivity | exact HD4 | right; right; left; reflexivity]).
           assert (Hb2_tt : muIPV_nd G D4 (FmEq TyTwo b2 TmTT))
             by (apply ND_Hyp; [reflexivity | exact HD4 | right; left; reflexivity]).
           assert (Hb3_tt : muIPV_nd G D4 (FmEq TyTwo b3 TmTT))
             by (apply ND_Hyp; [reflexivity | exact HD4 | left; reflexivity]).
           assert (Hb0_ff : muIPV_nd G D4 (FmEq TyTwo b0 TmFF))
             by (apply ND_Hyp; [reflexivity | exact HD4 | right; right; right; left; reflexivity]).
           pose proof (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hcs Hb1_tt) Hb2_tt) Hb3_tt) as Hb0_tt.
           apply ND_BotE; [apply WF_Sub; [apply has_type_Succ, has_type_count_ff; exact Hr0 | apply has_type_count_ff; exact Hw1] |].
           eapply ND_ImpE;
             [ apply ff_neq_tt_nd; [reflexivity | exact HD4]
             | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hb0_ff | exact Hb0_tt] ].
  - (* b0 = TmTT *)
    set (D1 := FmEq TyTwo b0 TmTT :: D0).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HD0]).
    eapply ipv_sub_eq_l;
      [ eapply ipv_eq_sym, count_ff_cons_tt_eq_nd; [exact Hr0 | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]] |].
    eapply ipv_sub_trans; [apply Hle01; [exact HD1 | right; left; reflexivity] |].
    eapply ipv_sub_trans; [apply Hge3; exact HD1 |].
    eapply ipv_sub_trans; [apply Hge2; exact HD1 | apply Hge1; exact HD1].
Qed.

Local Lemma arity_red_at_unsat_le_prv :
  muIPV_prv [TyCNF3; TyN1; TyW2; TySuperAssign]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
      (FmSub TyN1 TyN1 (count_ff (eval_3cnf_at (TmVar 1) (TmVar 2) (TmVar 0)))
                       (count_ff (arity_red_at (TmVar 1) (TmVar 2) (TmVar 3) (TmVar 0))))).
Proof.
  apply (list_ind_apply [TyN1; TyW2; TySuperAssign] TyIClause3
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
             (FmSub TyN1 TyN1 (count_ff (eval_3cnf_at (TmVar 1) (TmVar 2) (TmVar 0)))
                              (count_ff (arity_red_at (TmVar 1) (TmVar 2) (TmVar 3) (TmVar 0)))))
           eq_refl).
  - apply WF_Imp;
      [ apply WF_Sub; [eapply T_Norm; apply T_Var; reflexivity | apply T_Var; reflexivity]
      | apply WF_Sub; apply has_type_count_ff;
          [eapply has_type_eval_3cnf_at | eapply has_type_arity_red_at]; apply T_Var; reflexivity ].
  - apply D0_Imp; apply D0_Sub.
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyW2; TySuperAssign]).
    assert (Hcap : has_type G0 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hu : has_type G0 (TmVar 1) TyW2) by (apply T_Var; reflexivity).
    assert (Hnil3 : has_type G0 (TmNil TyIClause3) TyCNF3) by (apply has_type_Nil; reflexivity).
    set (A0 := FmSub TyN1 TyN1 (TmNorm (TmNil TyIClause3)) (TmVar 0)).
    assert (HwA0 : wf_fm G0 A0) by (apply WF_Sub; [eapply T_Norm; exact Hnil3 | exact Hcap]).
    apply ND_ImpI; [exact HwA0 |].
    set (D0 := [A0]); assert (HD0 : Forall (wf_fm G0) D0) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
    assert (Ea : muIPV_nd G0 D0 (FmEq TyW2 (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmNil TyIClause3)) (TmNil TyTwo)))
      by (apply prv_to_ipv; [exact HD0 | exact arity_red_at_nil]).
    pose proof (ipv_inst2 G0 D0 TyN1 TyW2 (TmVar 0) (TmVar 1) _ HD0 Hcap Hu eval_3cnf_at_nil) as Ee.
    change (muIPV_nd G0 D0 (FmEq TyW2 (eval_3cnf_at (TmVar 0) (TmVar 1) (TmNil TyIClause3)) (TmNil TyTwo))) in Ee.
    eapply ipv_sub_eq_l; [eapply ipv_eq_sym, count_ff_cong_nd; exact Ee |].
    eapply ipv_sub_eq_r; [eapply ipv_eq_sym, count_ff_cong_nd; exact Ea |].
    apply sub_refl_nd; [reflexivity | exact HD0 | apply has_type_count_ff, has_type_Nil; reflexivity].
  - simpl.
    set (G2 := [TyCNF3; TyIClause3; TyN1; TyW2; TySuperAssign]).
    assert (Hrest : has_type G2 (TmVar 0) TyCNF3) by (apply T_Var; reflexivity).
    assert (Hic : has_type G2 (TmVar 1) TyIClause3) by (apply T_Var; reflexivity).
    assert (Hcap : has_type G2 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    assert (Hu : has_type G2 (TmVar 3) TyW2) by (apply T_Var; reflexivity).
    assert (Hy : has_type G2 (TmVar 4) TySuperAssign) by (apply T_Var; reflexivity).
    assert (Hcons : has_type G2 (TmCons TyIClause3 (TmVar 1) (TmVar 0)) TyCNF3) by (apply has_type_Cons; auto).
    set (r1 := arity_red_at (TmVar 2) (TmVar 3) (TmVar 4) (TmVar 0)).
    set (r0 := eval_3cnf_at (TmVar 2) (TmVar 3) (TmVar 0)).
    assert (Hr1 : has_type G2 r1 TyW2) by (eapply has_type_arity_red_at; eauto).
    assert (Hr0 : has_type G2 r0 TyW2) by (eapply has_type_eval_3cnf_at; eauto).
    set (IH := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))
                     (FmSub TyN1 TyN1 (count_ff r0) (count_ff r1))).
    set (A := FmSub TyN1 TyN1 (TmNorm (TmCons TyIClause3 (TmVar 1) (TmVar 0))) (TmVar 2)).
    assert (HwIH : wf_fm G2 IH)
      by (apply WF_Imp; [apply WF_Sub; [eapply T_Norm; exact Hrest | exact Hcap] | apply WF_Sub; apply has_type_count_ff; auto]).
    assert (HwA : wf_fm G2 A) by (apply WF_Sub; [eapply T_Norm; exact Hcons | exact Hcap]).
    apply ND_ImpI; [exact HwA |].
    set (D2 := [A; IH]); assert (HD2 : Forall (wf_fm G2) D2) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
    assert (HA : muIPV_nd G2 D2 A) by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    assert (Hrest_le_cap : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
      by (eapply ipv_sub_trans; [| exact HA]; eapply ipv_norm_mono; apply tl_sub_cons_nd; auto).
    assert (HIH_le : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (count_ff r0) (count_ff r1)))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity] | exact Hrest_le_cap]).
    pose proof (ipv_inst5 G2 D2 TyW2 TySuperAssign TyIClause3 TyW2 TyW2
                  (TmVar 3) (TmVar 4) (TmVar 1) r0 r1 _ HD2 Hu Hy Hic Hr0 Hr1 clause_unsat_step_prv) as Hstep_imp.
    change (muIPV_nd G2 D2
             (FmImp (FmSub TyN1 TyN1 (count_ff r0) (count_ff r1))
               (FmSub TyN1 TyN1
                 (count_ff (TmCons TyTwo (__eval_clause3 (TmVar 3) (TmSnd (TmVar 1))) r0))
                 (count_ff (TmCons TyTwo (__eval_con1 (TmVar 3) (TmVar 4) (TmVar 1))
                             (TmCons TyTwo (__eval_con2 (TmVar 3) (TmVar 4) (TmVar 1))
                               (TmCons TyTwo (__eval_con3 (TmVar 3) (TmVar 4) (TmVar 1)) r1))))))) in Hstep_imp.
    pose proof (ND_ImpE _ _ _ _ _ _ Hstep_imp HIH_le) as Hstep.
    pose proof (ipv_inst4 G2 D2 TyN1 TyW2 TyIClause3 TyCNF3
                  (TmVar 2) (TmVar 3) (TmVar 1) (TmVar 0) _ HD2 Hcap Hu Hic Hrest eval_3cnf_at_cons) as He_imp.
    change (muIPV_nd G2 D2
             (FmImp A (FmEq TyW2 (eval_3cnf_at (TmVar 2) (TmVar 3) (TmCons TyIClause3 (TmVar 1) (TmVar 0)))
                                 (TmCons TyTwo (__eval_clause3 (TmVar 3) (TmSnd (TmVar 1))) r0)))) in He_imp.
    pose proof (ND_ImpE _ _ _ _ _ _ He_imp HA) as Ee.
    pose proof (ipv_inst5 G2 D2 TyN1 TyW2 TySuperAssign TyIClause3 TyCNF3
                  (TmVar 2) (TmVar 3) (TmVar 4) (TmVar 1) (TmVar 0) _ HD2 Hcap Hu Hy Hic Hrest arity_red_at_cons) as Ha_imp.
    change (muIPV_nd G2 D2
             (FmImp A (FmEq TyW2 (arity_red_at (TmVar 2) (TmVar 3) (TmVar 4) (TmCons TyIClause3 (TmVar 1) (TmVar 0)))
                                 (TmCons TyTwo (__eval_con1 (TmVar 3) (TmVar 4) (TmVar 1))
                                   (TmCons TyTwo (__eval_con2 (TmVar 3) (TmVar 4) (TmVar 1))
                                     (TmCons TyTwo (__eval_con3 (TmVar 3) (TmVar 4) (TmVar 1)) r1)))))) in Ha_imp.
    pose proof (ND_ImpE _ _ _ _ _ _ Ha_imp HA) as Ea.
    eapply ipv_sub_eq_l; [eapply ipv_eq_sym, count_ff_cong_nd; exact Ee |].
    eapply ipv_sub_eq_r; [eapply ipv_eq_sym, count_ff_cong_nd; exact Ea | exact Hstep].
Qed.

Theorem arity_red_unsat_le :
  fp_prv __fp_ipv [TyW2; TySuperAssign; TyCNF3]
    (FmSub TyN1 TyN1 (count_ff (eval_3cnf (TmVar 0) (TmVar 2)))
                     (count_ff (arity_red (TmVar 0) (TmVar 1) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TySuperAssign; TyCNF3]).
  assert (Hu : has_type G (TmVar 0) TyW2) by (apply T_Var; reflexivity).
  assert (Hy : has_type G (TmVar 1) TySuperAssign) by (apply T_Var; reflexivity).
  assert (Hphi : has_type G (TmVar 2) TyCNF3) by (apply T_Var; reflexivity).
  pose proof (ipv_inst4 G [] TyCNF3 TyN1 TyW2 TySuperAssign
                (TmVar 2) (TmNorm (TmVar 2)) (TmVar 0) (TmVar 1)
                _ (Forall_nil _) Hphi (T_Norm _ _ _ Hphi) Hu Hy arity_red_at_unsat_le_prv) as Himp.
  change (muIPV_nd G []
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmNorm (TmVar 2)))
                  (FmSub TyN1 TyN1 (count_ff (eval_3cnf (TmVar 0) (TmVar 2)))
                                   (count_ff (arity_red (TmVar 0) (TmVar 1) (TmVar 2)))))) in Himp.
  eapply ND_ImpE; [exact Himp | apply sub_refl_nd; [reflexivity | constructor | eapply T_Norm; exact Hphi]].
Qed.

Theorem arity_red_gap_preserve :
  fp_prv __fp_ipv [TyN1; TyN1; TyW2; TySuperAssign; TyCNF3]
    (FmImp (FmSub TyN1 TyN1 (TmMul (TmVar 0) (w2_len (eval_3cnf (TmVar 2) (TmVar 4))))
                            (TmMul (TmVar 1) (count_ff (eval_3cnf (TmVar 2) (TmVar 4)))))
           (FmSub TyN1 TyN1 (TmMul (TmVar 0) (w2_len (arity_red (TmVar 2) (TmVar 3) (TmVar 4))))
                            (TmMul (TmMul (TmNat 3) (TmVar 1)) (count_ff (arity_red (TmVar 2) (TmVar 3) (TmVar 4)))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyW2; TySuperAssign; TyCNF3]).
  assert (Ha : has_type G (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (Hb : has_type G (TmVar 1) TyN1) by (apply T_Var; reflexivity).
  assert (Hu : has_type G (TmVar 2) TyW2) by (apply T_Var; reflexivity).
  assert (Hy : has_type G (TmVar 3) TySuperAssign) by (apply T_Var; reflexivity).
  assert (Hphi : has_type G (TmVar 4) TyCNF3) by (apply T_Var; reflexivity).
  assert (H3 : has_type G (TmNat 3) TyN1) by (apply has_type_Nat; reflexivity).
  set (L0 := w2_len (eval_3cnf (TmVar 2) (TmVar 4))).
  set (C0 := count_ff (eval_3cnf (TmVar 2) (TmVar 4))).
  set (L1 := w2_len (arity_red (TmVar 2) (TmVar 3) (TmVar 4))).
  set (C1 := count_ff (arity_red (TmVar 2) (TmVar 3) (TmVar 4))).
  assert (HL0 : has_type G L0 TyN1) by (apply has_type_w2_len, has_type_eval_3cnf; auto).
  assert (HC0 : has_type G C0 TyN1) by (apply has_type_count_ff, has_type_eval_3cnf; auto).
  assert (HL1 : has_type G L1 TyN1) by (apply has_type_w2_len, has_type_arity_red; auto).
  assert (HC1 : has_type G C1 TyN1) by (apply has_type_count_ff, has_type_arity_red; auto).
  set (Prem := FmSub TyN1 TyN1 (TmMul (TmVar 0) L0) (TmMul (TmVar 1) C0)).
  assert (HwPrem : wf_fm G Prem) by (apply WF_Sub; apply T_Mul; auto).
  apply ND_ImpI; [exact HwPrem |].
  set (D := [Prem]); assert (HD : Forall (wf_fm G) D) by (repeat (apply Forall_cons || apply Forall_nil); try assumption; apply WF_Sub; auto).
  assert (HPrem : muIPV_nd G D Prem) by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
  pose proof (ipv_inst3 G D TyW2 TySuperAssign TyCNF3 (TmVar 2) (TmVar 3) (TmVar 4)
                _ HD Hu Hy Hphi arity_red_count) as Hcnt.
  change (muIPV_nd G D (FmEq TyN1 L1 (TmMul (TmNat 3) L0))) in Hcnt.
  pose proof (ipv_inst3 G D TyW2 TySuperAssign TyCNF3 (TmVar 2) (TmVar 3) (TmVar 4)
                _ HD Hu Hy Hphi arity_red_unsat_le) as Hunsat.
  change (muIPV_nd G D (FmSub TyN1 TyN1 C0 C1)) in Hunsat.
  assert (Elhs : muIPV_nd G D (FmEq TyN1 (TmMul (TmVar 0) L1) (TmMul (TmNat 3) (TmMul (TmVar 0) L0))))
    by (eapply ipv_eq_trans; [eapply ipv_mul_cong_nd; [apply ND_EqI; auto | exact Hcnt] | apply mul_swap_l_nd; auto]).
  pose proof (ipv_mul_le_mono_l G D (TmNat 3) _ _ H3 HPrem) as Hle1.
  pose proof (ipv_mul_le_mono_l G D (TmNat 3) _ _ H3 (ipv_mul_le_mono_l G D (TmVar 1) _ _ Hb Hunsat)) as Hle2.
  pose proof (ipv_inst3 G D TyN1 TyN1 TyN1 (TmNat 3) (TmVar 1) C1 _ HD H3 Hb HC1 mul_assoc_prv) as Eassoc.
  change (muIPV_nd G D (FmEq TyN1 (TmMul (TmMul (TmNat 3) (TmVar 1)) C1) (TmMul (TmNat 3) (TmMul (TmVar 1) C1)))) in Eassoc.
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Elhs |].
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Eassoc |].
  eapply ipv_sub_trans; [exact Hle1 | exact Hle2].
Qed.
