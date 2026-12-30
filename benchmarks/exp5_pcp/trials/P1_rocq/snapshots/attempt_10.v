From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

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

Definition TyTbl2 : ty := TyProd (TyProd TyTwo TyTwo) (TyProd TyTwo TyTwo).
Definition TyCoin2 : ty := TyProd (TyProd TyN1 TyN1) TyTbl2.
Definition TyPCPVerifier : ty := TyList TyCoin2.

Definition __eval_tbl2 (tbl b1 b2 : tm) : tm :=
  TmCase b1
    (TmCase (tm_shift b2)
      (TmFst (TmFst (tm_shift (tm_shift tbl))))
      (TmSnd (TmFst (tm_shift (tm_shift tbl)))))
    (TmCase (tm_shift b2)
      (TmFst (TmSnd (tm_shift (tm_shift tbl))))
      (TmSnd (TmSnd (tm_shift (tm_shift tbl))))).

Definition __eval_coin (pi c : tm) : tm :=
  __eval_tbl2 (TmSnd c)
    (__w2_nth pi (TmFst (TmFst c)))
    (__w2_nth pi (TmSnd (TmFst c))).

Definition extract_transcript_at (cap pi v : tm) : tm :=
  TmIter (FList TyCoin2) TyW2 v
    (TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo (__eval_coin (tm_shift (tm_shift pi)) (TmFst (TmVar 0))) (TmSnd (TmVar 0))))
    cap.
Definition extract_transcript (pi v : tm) : tm :=
  extract_transcript_at (TmNorm v) pi v.

Definition coin_count_at (cap v : tm) : tm :=
  TmIter (FList TyCoin2) TyN1 v
    (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
    cap.
Definition coin_count (v : tm) : tm :=
  coin_count_at (TmNorm v) v.

(* ========================================================================= *)
(* Exported object-level macros (commuting with tm_subst by reflexivity)     *)
(* ========================================================================= *)

Definition __check_transcript_step : tm :=
  TmCase (TmVar 0)
    TmTT
    (__band (TmFst (TmVar 0)) (TmSnd (TmVar 0))).

Definition check_transcript (t : tm) : tm :=
  TmIter (FList TyTwo) TyTwo t __check_transcript_step TmTT.

Definition w2_len (t : tm) : tm :=
  TmListLen TyTwo t.

Definition __count_tt_step : tm :=
  TmCase (TmVar 0)
    TmZeroN1
    (TmCase (TmFst (TmVar 0))
      (TmSnd (TmVar 1))
      (TmSucc (TmSnd (TmVar 1)))).

Definition __count_tt_B (b t : tm) : tm :=
  TmIter (FList TyTwo) TyN1 t __count_tt_step b.

Definition count_tt (t : tm) : tm :=
  __count_tt_B t t.

Local Lemma __subst_check_transcript : forall sub t,
  tm_subst sub (check_transcript t) = check_transcript (tm_subst sub t).
Proof. intros; reflexivity. Qed.

Local Lemma __subst_w2_len : forall sub t,
  tm_subst sub (w2_len t) = w2_len (tm_subst sub t).
Proof. intros; reflexivity. Qed.

Local Lemma __subst_count_tt : forall sub t,
  tm_subst sub (count_tt t) = count_tt (tm_subst sub t).
Proof. intros; reflexivity. Qed.

(* ========================================================================= *)
(* Typing, Renaming, and Substitution Helpers                                *)
(* ========================================================================= *)

Local Definition __et_step (pi : tm) : tm :=
  TmCase (TmVar 0) (TmNil TyTwo)
    (TmCons TyTwo (__eval_coin (tm_shift (tm_shift pi)) (TmFst (TmVar 0))) (TmSnd (TmVar 0))).

Local Lemma __has_type_FF : forall G,
  wf_ctx G = true -> has_type G TmFF TyTwo.
Proof.
  intros G Hctx; apply T_Inl; [reflexivity | apply T_Unit; exact Hctx].
Qed.

Local Lemma __has_type_TT : forall G,
  wf_ctx G = true -> has_type G TmTT TyTwo.
Proof.
  intros G Hctx; apply T_Inr; [reflexivity | apply T_Unit; exact Hctx].
Qed.

Local Lemma __has_type_bnot : forall G x,
  has_type G x TyTwo -> has_type G (__bnot x) TyTwo.
Proof.
  intros G x Hx.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  apply T_Case with (sigma := TyOne) (tau := TyOne);
    [exact Hx | apply __has_type_TT, wf_ctx_cons; auto | apply __has_type_FF, wf_ctx_cons; auto].
Qed.

Local Lemma __has_type_band : forall G a b,
  has_type G a TyTwo -> has_type G b TyTwo -> has_type G (__band a b) TyTwo.
Proof.
  intros G a b Ha Hb.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  apply T_Case with (sigma := TyOne) (tau := TyOne);
    [exact Ha | apply __has_type_FF, wf_ctx_cons; auto | apply has_type_weaken; [reflexivity | exact Hb]].
Qed.

Local Lemma __has_type_list_tail_two : forall G xs,
  has_type G xs TyW2 -> has_type G (__list_tail TyTwo xs) TyW2.
Proof.
  intros G xs Hxs.
  pose proof (has_type_wf_ctx _ _ _ Hxs) as Hctx.
  apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
  - exact (T_Out G (FList TyTwo) xs Hxs).
  - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; auto].
  - eapply T_Snd; apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
Qed.

Local Lemma __has_type_list_drop_two : forall G xs k,
  has_type G xs TyW2 -> has_type G k TyN1 -> has_type G (__list_drop TyTwo xs k) TyW2.
Proof.
  intros G xs k Hxs Hk.
  pose proof (has_type_wf_ctx _ _ _ Hxs) as Hctx.
  eapply T_Iter with (tau := TyW2); [reflexivity | exact Hk | | exact Hxs].
  change (ty_subst0 TyW2 FN1) with (TySum TyOne TyW2).
  apply T_Case with (sigma := TyOne) (tau := TyW2).
  - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
  - apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hxs]].
  - apply __has_type_list_tail_two, T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
Qed.

Local Lemma __has_type_w2_nth : forall G w idx,
  has_type G w TyW2 -> has_type G idx TyN1 -> has_type G (__w2_nth w idx) TyTwo.
Proof.
  intros G w idx Hw Hidx.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  pose proof (__has_type_list_drop_two G w idx Hw Hidx) as Hdr.
  unfold __w2_nth, __list_nth, __list_head.
  apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
  - exact (T_Out G (FList TyTwo) _ Hdr).
  - apply __has_type_FF, wf_ctx_cons; auto.
  - eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
Qed.

Local Lemma __has_type_eval_tbl2 : forall G tbl b1 b2,
  has_type G tbl TyTbl2 ->
  has_type G b1 TyTwo ->
  has_type G b2 TyTwo ->
  has_type G (__eval_tbl2 tbl b1 b2) TyTwo.
Proof.
  intros G tbl b1 b2 Htbl Hb1 Hb2.
  assert (Htbl1 : has_type (TyOne :: G) (tm_shift tbl) TyTbl2)
    by (apply has_type_weaken; [reflexivity | exact Htbl]).
  assert (Htbl2 : has_type (TyOne :: TyOne :: G) (tm_shift (tm_shift tbl)) TyTbl2)
    by (apply has_type_weaken; [reflexivity | exact Htbl1]).
  assert (Hb2_1 : has_type (TyOne :: G) (tm_shift b2) TyTwo)
    by (apply has_type_weaken; [reflexivity | exact Hb2]).
  apply T_Case with (sigma := TyOne) (tau := TyOne); [exact Hb1 | |].
  - apply T_Case with (sigma := TyOne) (tau := TyOne); [exact Hb2_1 | |];
      [eapply T_Fst; eapply T_Fst; exact Htbl2 | eapply T_Snd; eapply T_Fst; exact Htbl2].
  - apply T_Case with (sigma := TyOne) (tau := TyOne); [exact Hb2_1 | |];
      [eapply T_Fst; eapply T_Snd; exact Htbl2 | eapply T_Snd; eapply T_Snd; exact Htbl2].
Qed.

Local Lemma __has_type_eval_coin : forall G pi c,
  has_type G pi TyW2 ->
  has_type G c TyCoin2 ->
  has_type G (__eval_coin pi c) TyTwo.
Proof.
  intros G pi c Hpi Hc.
  apply __has_type_eval_tbl2.
  - eapply T_Snd; exact Hc.
  - apply __has_type_w2_nth; [exact Hpi | eapply T_Fst; eapply T_Fst; exact Hc].
  - apply __has_type_w2_nth; [exact Hpi | eapply T_Snd; eapply T_Fst; exact Hc].
Qed.

Local Lemma __has_type_et_step : forall G pi,
  has_type G pi TyW2 ->
  has_type (ty_subst0 TyW2 (FList TyCoin2) :: G) (__et_step pi) TyW2.
Proof.
  intros G pi Hpi.
  pose proof (has_type_wf_ctx _ _ _ Hpi) as Hctx.
  change (ty_subst0 TyW2 (FList TyCoin2)) with (TySum TyOne (TyProd TyCoin2 TyW2)).
  apply T_Case with (sigma := TyOne) (tau := TyProd TyCoin2 TyW2).
  - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
  - apply has_type_Nil; [reflexivity | repeat (apply wf_ctx_cons; auto)].
  - apply has_type_Cons.
    + apply __has_type_eval_coin.
      * apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hpi]].
      * eapply T_Fst; apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
    + eapply T_Snd; apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
Qed.

Local Lemma __has_type_extract_transcript_at : forall G rho_c cap pi v,
  has_type G cap rho_c ->
  has_type G pi TyW2 ->
  has_type G v TyPCPVerifier ->
  has_type G (extract_transcript_at cap pi v) TyW2.
Proof.
  intros G rho_c cap pi v Hcap Hpi Hv.
  eapply T_Iter; [reflexivity | exact Hv | apply __has_type_et_step; exact Hpi | exact Hcap].
Qed.

Local Lemma __has_type_extract_transcript : forall G pi v,
  has_type G pi TyW2 ->
  has_type G v TyPCPVerifier ->
  has_type G (extract_transcript pi v) TyW2.
Proof.
  intros G pi v Hpi Hv.
  eapply __has_type_extract_transcript_at; [eapply T_Norm; exact Hv | exact Hpi | exact Hv].
Qed.

Local Lemma __has_type_coin_count_at : forall G rho_c cap v,
  has_type G cap rho_c ->
  has_type G v TyPCPVerifier ->
  has_type G (coin_count_at cap v) TyN1.
Proof.
  intros G rho_c cap v Hcap Hv.
  exact (has_type_ListLenB G TyCoin2 rho_c cap v Hv Hcap).
Qed.

Local Lemma __has_type_coin_count : forall G v,
  has_type G v TyPCPVerifier ->
  has_type G (coin_count v) TyN1.
Proof.
  intros G v Hv.
  eapply __has_type_coin_count_at; [eapply T_Norm; exact Hv | exact Hv].
Qed.

Local Lemma __has_type_check_step : forall G,
  wf_ctx G = true ->
  has_type (ty_subst0 TyTwo (FList TyTwo) :: G) __check_transcript_step TyTwo.
Proof.
  intros G Hctx.
  change (ty_subst0 TyTwo (FList TyTwo)) with (TySum TyOne (TyProd TyTwo TyTwo)).
  apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyTwo).
  - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
  - apply __has_type_TT; repeat (apply wf_ctx_cons; auto).
  - apply __has_type_band.
    + eapply T_Fst; apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
    + eapply T_Snd; apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
Qed.

Local Lemma __has_type_check_transcript : forall G t,
  has_type G t TyW2 ->
  has_type G (check_transcript t) TyTwo.
Proof.
  intros G t Ht.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  eapply T_Iter; [reflexivity | exact Ht | apply __has_type_check_step; exact Hctx | apply __has_type_TT; exact Hctx].
Qed.

Local Lemma __has_type_w2_len : forall G t,
  has_type G t TyW2 ->
  has_type G (w2_len t) TyN1.
Proof.
  intros G t Ht; exact (has_type_ListLen G TyTwo t Ht).
Qed.

Local Lemma __has_type_count_tt_step : forall G,
  wf_ctx G = true ->
  has_type (ty_subst0 TyN1 (FList TyTwo) :: G) __count_tt_step TyN1.
Proof.
  intros G Hctx.
  change (ty_subst0 TyN1 (FList TyTwo)) with (TySum TyOne (TyProd TyTwo TyN1)).
  apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyN1).
  - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
  - apply has_type_ZeroN1; repeat (apply wf_ctx_cons; auto).
  - apply T_Case with (sigma := TyOne) (tau := TyOne).
    + eapply T_Fst; apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
    + eapply T_Snd; apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
    + apply has_type_Succ; eapply T_Snd; apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
Qed.

Local Lemma __has_type_count_tt_B : forall G rho_b b t,
  has_type G b rho_b ->
  has_type G t TyW2 ->
  has_type G (__count_tt_B b t) TyN1.
Proof.
  intros G rho_b b t Hb Ht.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  eapply T_Iter; [reflexivity | exact Ht | apply __has_type_count_tt_step; exact Hctx | exact Hb].
Qed.

Local Lemma __has_type_count_tt : forall G t,
  has_type G t TyW2 ->
  has_type G (count_tt t) TyN1.
Proof.
  intros G t Ht; eapply __has_type_count_tt_B; [exact Ht | exact Ht].
Qed.

Local Lemma __tm_ren_eval_tbl2 : forall xi tbl b1 b2,
  tm_ren xi (__eval_tbl2 tbl b1 b2) = __eval_tbl2 (tm_ren xi tbl) (tm_ren xi b1) (tm_ren xi b2).
Proof.
  intros xi tbl b1 b2; unfold __eval_tbl2; cbn [tm_ren]; rewrite !up_ren_tm_shift; reflexivity.
Qed.

Local Lemma __tm_subst_eval_tbl2 : forall sub tbl b1 b2,
  tm_subst sub (__eval_tbl2 tbl b1 b2) = __eval_tbl2 (tm_subst sub tbl) (tm_subst sub b1) (tm_subst sub b2).
Proof.
  intros sub tbl b1 b2; unfold __eval_tbl2; cbn [tm_subst]; rewrite !up_tm_tm_shift; reflexivity.
Qed.

Local Lemma __tm_ren_w2_nth : forall xi w idx,
  tm_ren xi (__w2_nth w idx) = __w2_nth (tm_ren xi w) (tm_ren xi idx).
Proof.
  intros xi w idx; unfold __w2_nth, __list_nth, __list_head, __list_drop; cbn [tm_ren tm_shift].
  rewrite !up_ren_tm_shift; reflexivity.
Qed.

Local Lemma __tm_subst_w2_nth : forall sub w idx,
  tm_subst sub (__w2_nth w idx) = __w2_nth (tm_subst sub w) (tm_subst sub idx).
Proof.
  intros sub w idx; unfold __w2_nth, __list_nth, __list_head, __list_drop; cbn [tm_subst tm_shift].
  rewrite !up_tm_tm_shift; reflexivity.
Qed.

Local Lemma __tm_ren_eval_coin : forall xi pi c,
  tm_ren xi (__eval_coin pi c) = __eval_coin (tm_ren xi pi) (tm_ren xi c).
Proof.
  intros xi pi c; unfold __eval_coin.
  rewrite __tm_ren_eval_tbl2, !__tm_ren_w2_nth; reflexivity.
Qed.

Local Lemma __tm_subst_eval_coin : forall sub pi c,
  tm_subst sub (__eval_coin pi c) = __eval_coin (tm_subst sub pi) (tm_subst sub c).
Proof.
  intros sub pi c; unfold __eval_coin.
  rewrite __tm_subst_eval_tbl2, !__tm_subst_w2_nth; reflexivity.
Qed.

Local Lemma __tm_ren_et_step : forall xi pi,
  tm_ren (up_ren xi) (__et_step pi) = __et_step (tm_ren xi pi).
Proof.
  intros xi pi; unfold __et_step; cbn [tm_ren TmCons].
  rewrite __tm_ren_eval_coin, !up_ren_tm_shift; reflexivity.
Qed.

Local Lemma __tm_subst_et_step : forall sub pi,
  tm_subst (up_tm sub) (__et_step pi) = __et_step (tm_subst sub pi).
Proof.
  intros sub pi; unfold __et_step; cbn [tm_subst TmCons].
  rewrite __tm_subst_eval_coin, !up_tm_tm_shift; reflexivity.
Qed.

Local Lemma __tm_ren_extract_transcript_at : forall xi cap pi v,
  tm_ren xi (extract_transcript_at cap pi v) =
  extract_transcript_at (tm_ren xi cap) (tm_ren xi pi) (tm_ren xi v).
Proof.
  intros xi cap pi v.
  change (extract_transcript_at cap pi v) with (TmIter (FList TyCoin2) TyW2 v (__et_step pi) cap).
  cbn [tm_ren]; rewrite __tm_ren_et_step; reflexivity.
Qed.

Local Lemma __tm_subst_extract_transcript_at : forall sub cap pi v,
  tm_subst sub (extract_transcript_at cap pi v) =
  extract_transcript_at (tm_subst sub cap) (tm_subst sub pi) (tm_subst sub v).
Proof.
  intros sub cap pi v.
  change (extract_transcript_at cap pi v) with (TmIter (FList TyCoin2) TyW2 v (__et_step pi) cap).
  cbn [tm_subst]; rewrite __tm_subst_et_step; reflexivity.
Qed.

Local Ltac solve_ctx :=
  first
    [ assumption
    | reflexivity
    | eapply has_type_wf_ctx; eassumption
    | eapply wf_fm_wf_ctx; eassumption
    | apply wf_ctx_cons; [first [reflexivity | assumption] | solve_ctx] ].

Local Ltac solve_ty :=
  first
    [ eassumption
    | apply T_Var; [solve_ctx | reflexivity]
    | apply T_Unit; solve_ctx
    | apply has_type_ZeroN1; solve_ctx
    | apply has_type_Succ; solve_ty
    | apply has_type_Nil; [reflexivity | solve_ctx]
    | apply has_type_Cons; [solve_ty | solve_ty]
    | apply __has_type_FF; solve_ctx
    | apply __has_type_TT; solve_ctx
    | apply __has_type_bnot; solve_ty
    | apply __has_type_band; [solve_ty | solve_ty]
    | apply __has_type_eval_coin; [solve_ty | solve_ty]
    | eapply __has_type_extract_transcript_at; [solve_ty | solve_ty | solve_ty]
    | apply __has_type_extract_transcript; [solve_ty | solve_ty]
    | eapply __has_type_coin_count_at; [solve_ty | solve_ty]
    | apply __has_type_coin_count; solve_ty
    | apply __has_type_check_transcript; solve_ty
    | apply __has_type_w2_len; solve_ty
    | eapply __has_type_count_tt_B; [solve_ty | solve_ty]
    | apply __has_type_count_tt; solve_ty
    | apply T_Add; [solve_ty | solve_ty]
    | apply T_Mul; [solve_ty | solve_ty]
    | eapply T_Norm; solve_ty
    | eapply T_Pair; [solve_ty | solve_ty]
    | eapply T_Fst; solve_ty
    | eapply T_Snd; solve_ty
    | apply T_Inl; [reflexivity | solve_ty]
    | apply T_Inr; [reflexivity | solve_ty]
    | eapply T_Case; [solve_ty | solve_ty | solve_ty]
    | apply has_type_weaken; [first [reflexivity | assumption] | solve_ty] ].

Local Ltac solve_wf :=
  first
    [ eassumption
    | apply WF_Bot; solve_ctx
    | apply WF_Top; solve_ctx
    | apply WF_Eq; [solve_ty | solve_ty]
    | apply WF_Sub; [solve_ty | solve_ty]
    | apply wf_fm_Not; solve_wf
    | apply wf_fm_Iff; [solve_wf | solve_wf]
    | apply WF_And; [solve_wf | solve_wf]
    | apply WF_Or; [solve_wf | solve_wf]
    | apply WF_Imp; [solve_wf | solve_wf]
    | apply WF_Forall; [reflexivity | solve_wf]
    | apply WF_Exists; [reflexivity | solve_wf] ].

Local Ltac solve_del :=
  repeat (constructor; [solve_wf |]); try constructor; try assumption.

Local Ltac solve_d0 :=
  first
    [ apply D0_Bot
    | apply D0_Top
    | apply D0_Eq
    | apply D0_Sub
    | apply is_Delta0_Not; solve_d0
    | apply is_Delta0_Iff; [solve_d0 | solve_d0]
    | apply D0_And; [solve_d0 | solve_d0]
    | apply D0_Or; [solve_d0 | solve_d0]
    | apply D0_Imp; [solve_d0 | solve_d0] ].

(* ========================================================================= *)
(* List Induction Combinator & Instantiation Helpers                         *)
(* ========================================================================= *)

Local Lemma __ipv_inst4 : forall G Delta s0 s1 s2 s3 a b c d phi,
  Forall (wf_fm G) Delta ->
  has_type G a s0 ->
  has_type G b s1 ->
  has_type G c s2 ->
  has_type G d s3 ->
  muIPV_prv [s0; s1; s2; s3] phi ->
  muIPV_nd G Delta (fm_subst (scons a (scons b (scons c (scons d TmVar)))) phi).
Proof.
  intros G Delta s0 s1 s2 s3 a b c d phi HDel Ha Hb Hc Hd Hprv.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  apply prv_to_ipv; [exact HDel |].
  apply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) [s0; s1; s2; s3] G
           (scons a (scons b (scons c (scons d TmVar)))) phi Hprv Hctx).
  intros [| [| [| [| [|x]]]]] ty Hnth; simpl in Hnth; try discriminate;
    inversion Hnth; subst; assumption.
Qed.

Local Lemma __list_ind_apply : forall G tau phi,
  is_closed tau = true ->
  wf_fm (TyList tau :: G) phi ->
  is_Delta0 phi ->
  muIPV_nd G [] (fm_subst0 (TmNil tau) phi) ->
  muIPV_nd (TyList tau :: tau :: G)
    [fm_ren (up_ren S) phi]
    (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi) ->
  muIPV_prv (TyList tau :: G) phi.
Proof.
  intros G tau phi Htau Hphi HD0 Hbase Hstep.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as Hctx1.
  unfold wf_ctx in Hctx1; simpl in Hctx1; apply andb_true_iff in Hctx1 as [_ Hctx].
  apply ipv_to_prv.
  assert (Hind : muIPV_nd G [] (list_ind_fm tau phi))
    by (apply prv_to_ipv; [constructor | apply lemma_3_8_b_list_ind; auto]).
  assert (Hall : muIPV_nd G [] (FmForall (TyList tau) phi)).
  { eapply ND_ImpE; [exact Hind |].
    apply ND_AndI; [exact Hbase |].
    unfold list_ind_step_fm.
    apply ND_ForallI; [exact Htau | exact Hctx | constructor |].
    apply ND_ForallI; [exact HcL | apply wf_ctx_cons; auto | constructor |].
    simpl.
    assert (Hw_ih : wf_fm (TyList tau :: tau :: G) (fm_ren (up_ren S) phi)).
    { apply (wf_fm_ren (TyList tau :: G) (TyList tau :: tau :: G) (up_ren S) phi Hphi);
        [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]. }
    apply ND_ImpI; [exact Hw_ih | exact Hstep]. }
  assert (Hall1 : muIPV_nd (TyList tau :: G) [] (fm_shift (FmForall (TyList tau) phi)))
    by (apply prv_to_ipv; [constructor | apply H_Weak; [exact HcL | apply ipv_to_prv; exact Hall]]).
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0)
                (T_Var (TyList tau :: G) 0 (TyList tau) (wf_fm_wf_ctx _ _ Hphi) eq_refl)
                Hall1) as Hinst.
  change (muIPV_nd (TyList tau :: G) [] (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi))) in Hinst.
  replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi)) with phi in Hinst; [exact Hinst |].
  symmetry; unfold fm_subst0; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar phi);
    [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id].
Qed.

(* ========================================================================= *)
(* Tally Order, Boolean Exhaustion, Norm Bounds, and Map Identity on Coin2   *)
(* ========================================================================= *)

Local Lemma __wf_eq_inv : forall G s a b,
  wf_fm G (FmEq s a b) -> has_type G a s /\ has_type G b s.
Proof.
  intros G s a b H; inversion H; subst; split; assumption.
Qed.

Local Lemma __wf_sub_inv : forall G s1 s2 a b,
  wf_fm G (FmSub s1 s2 a b) -> has_type G a s1 /\ has_type G b s2.
Proof.
  intros G s1 s2 a b H; inversion H; subst; split; assumption.
Qed.

Local Lemma __pair_cong_nd : forall G Delta s1 s2 a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq s1 a1 a2) ->
  muIPV_nd G Delta (FmEq s2 b1 b2) ->
  muIPV_nd G Delta (FmEq (TyProd s1 s2) (TmPair a1 b1) (TmPair a2 b2)).
Proof.
  intros G Delta s1 s2 a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  destruct (__wf_eq_inv _ _ _ _ Hwa) as [Ha1 Ha2].
  destruct (__wf_eq_inv _ _ _ _ Hwb) as [Hb1 Hb2].
  pose proof (has_type_closed _ _ _ Ha1) as Hcs1.
  pose proof (has_type_closed _ _ _ Hb1) as Hcs2.
  assert (Hf1 : has_type (s1 :: G) (TmPair (TmVar 0) (tm_shift b1)) (TyProd s1 s2))
    by (apply T_Pair; [apply T_Var; [apply wf_ctx_cons; [exact Hcs1 | exact Hctx] | reflexivity] | apply has_type_weaken; [exact Hcs1 | exact Hb1]]).
  pose proof (ipv_eq_cong G Delta s1 (TyProd s1 s2) (TmPair (TmVar 0) (tm_shift b1)) a1 a2 Hf1 Ha) as Hc1.
  unfold tm_subst0 in Hc1; simpl in Hc1; rewrite !tm_subst_scons_shift in Hc1.
  assert (Hf2 : has_type (s2 :: G) (TmPair (tm_shift a2) (TmVar 0)) (TyProd s1 s2))
    by (apply T_Pair; [apply has_type_weaken; [exact Hcs2 | exact Ha2] | apply T_Var; [apply wf_ctx_cons; [exact Hcs2 | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta s2 (TyProd s1 s2) (TmPair (tm_shift a2) (TmVar 0)) b1 b2 Hf2 Hb) as Hc2.
  unfold tm_subst0 in Hc2; simpl in Hc2; rewrite !tm_subst_scons_shift in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Local Lemma __sub_trans_nd : forall G Delta s1 s2 s3 x y z,
  muIPV_nd G Delta (FmSub s1 s2 x y) ->
  muIPV_nd G Delta (FmSub s2 s3 y z) ->
  muIPV_nd G Delta (FmSub s1 s3 x z).
Proof.
  intros G Delta s1 s2 s3 x y z H1 H2.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H1) as [_ [HDel Hw1]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H2) as [_ [_ Hw2]].
  destruct (__wf_sub_inv _ _ _ _ _ Hw1) as [Hx Hy].
  destruct (__wf_sub_inv _ _ _ _ _ Hw2) as [_ Hz].
  eapply ND_ImpE;
    [ apply ND_Ax; [exact HDel | exact (Ax_S5_Trans Intuitionistic G s1 s2 s3 x y z Hx Hy Hz)]
    | apply ND_AndI; [exact H1 | exact H2] ].
Qed.

Local Lemma __norm_mono_nd : forall G Delta s1 s2 x y,
  muIPV_nd G Delta (FmSub s1 s2 x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm x) (TmNorm y)).
Proof.
  intros G Delta s1 s2 x y H.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H) as [_ [HDel Hw]].
  destruct (__wf_sub_inv _ _ _ _ _ Hw) as [Hx Hy].
  eapply ND_ImpE;
    [ apply ND_Ax; [exact HDel | exact (Ax_S5_NormMono Intuitionistic G s1 s2 x y Hx Hy)]
    | exact H ].
Qed.

Local Lemma __succ_sub_mono : forall G Delta m n,
  muIPV_nd G Delta (FmSub TyN1 TyN1 m n) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc m) (TmSucc n)).
Proof.
  intros G Delta m n H.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H) as [_ [HDel Hw]].
  destruct (__wf_sub_inv _ _ _ _ _ Hw) as [Hm Hn].
  eapply ND_ImpE; [exact (succ_sub_mono_nd G Delta m n HDel Hm Hn) | exact H].
Qed.

Local Lemma __zero_sub_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0))); [solve_wf | solve_d0 | |].
  - unfold fm_subst0; simpl.
    apply sub_refl_nd; [reflexivity | constructor | solve_ty].
  - simpl.
    eapply __sub_trans_nd.
    + apply ND_Hyp; [reflexivity | solve_del | left; reflexivity].
    + apply n_sub_succ_n_nd; [solve_del | solve_ty].
Qed.

Local Lemma __zero_sub_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 TmZeroN1 n).
Proof.
  intros G Delta n HDel Hn.
  exact (ipv_inst1 G Delta TyN1 n _ HDel Hn __zero_sub_prv).
Qed.

Local Lemma __n_sub_norm_n_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0)))); [solve_wf | solve_d0 | |].
  - unfold fm_subst0; simpl.
    apply __zero_sub_nd; [constructor | solve_ty].
  - simpl.
    set (D1 := [FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))]).
    assert (HD1 : Forall (wf_fm [TyN1]) D1) by solve_del.
    assert (Hv0 : has_type [TyN1] (TmVar 0) TyN1) by solve_ty.
    assert (HIH : muIPV_nd [TyN1] D1 (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hs1 : muIPV_nd [TyN1] D1 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmSucc (TmNorm (TmVar 0)))))).
    { eapply __sub_trans_nd; [apply __succ_sub_mono; exact HIH | apply n_sub_succ_n_nd; [exact HD1 | solve_ty]]. }
    eapply ipv_sub_eq_r; [apply ipv_eq_sym, norm_Succ_eq_nd; [exact HD1 | exact Hv0] | exact Hs1].
Qed.

Local Lemma __n_sub_norm_n_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmNorm n)).
Proof.
  intros G Delta n HDel Hn.
  exact (ipv_inst1 G Delta TyN1 n _ HDel Hn __n_sub_norm_n_prv).
Qed.

Local Lemma __add_le_mono_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmSub TyN1 TyN1 a1 a2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b1 b2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd a1 b1) (TmAdd a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [_ [HDel Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  destruct (__wf_sub_inv _ _ _ _ _ Hwa) as [Ha1 Ha2].
  destruct (__wf_sub_inv _ _ _ _ _ Hwb) as [Hb1 Hb2].
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a1 a2 b1 _ HDel Ha1 Ha2 Hb1 add_le_mono_r_prv) as Hr; simpl in Hr.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a2 b1 b2 _ HDel Ha2 Hb1 Hb2 add_le_mono_l_prv) as Hl; simpl in Hl.
  eapply __sub_trans_nd;
    [eapply ND_ImpE; [exact Hr | exact Ha] | eapply ND_ImpE; [exact Hl | exact Hb]].
Qed.

Local Lemma __le_add_l_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmAdd m n)).
Proof.
  intros G Delta m n HDel Hm Hn.
  exact (ipv_inst2 G Delta TyN1 TyN1 m n _ HDel Hm Hn le_add_l_prv).
Qed.

Local Lemma __two_exhaust_nd : forall G Delta b,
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
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hb | solve_wf]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExL :: Delta) TyOne TyTwo b _ (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)));
      [exact HwGoal | exact Hb | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
    set (G1 := TyOne :: G).
    assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift b)
               :: FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0))
               :: map fm_shift (ExL :: Delta)).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [solve_wf | constructor; [solve_wf | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    assert (Hu : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply Ax_D1_One; solve_ty]).
    assert (Hf : has_type (TyOne :: G1) (TmInl TyOne TyOne (TmVar 0)) TyTwo) by solve_ty.
    pose proof (ipv_eq_cong G1 D1 TyOne TyTwo _ _ _ Hf Hu) as Hc; unfold tm_subst0 in Hc; simpl in Hc.
    change (fm_shift (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)))
      with (FmOr (FmEq TyTwo (tm_shift b) TmFF) (FmEq TyTwo (tm_shift b) TmTT)).
    apply ND_OrI1; [solve_wf |].
    eapply ipv_eq_trans;
      [apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hc].
  - set (ExR := FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hb | solve_wf]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExR :: Delta) TyOne TyTwo b _ (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)));
      [exact HwGoal | exact Hb | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
    set (G1 := TyOne :: G).
    assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift b)
               :: FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0))
               :: map fm_shift (ExR :: Delta)).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [solve_wf | constructor; [solve_wf | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    assert (Hu : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply Ax_D1_One; solve_ty]).
    assert (Hf : has_type (TyOne :: G1) (TmInr TyOne TyOne (TmVar 0)) TyTwo) by solve_ty.
    pose proof (ipv_eq_cong G1 D1 TyOne TyTwo _ _ _ Hf Hu) as Hc; unfold tm_subst0 in Hc; simpl in Hc.
    change (fm_shift (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)))
      with (FmOr (FmEq TyTwo (tm_shift b) TmFF) (FmEq TyTwo (tm_shift b) TmTT)).
    apply ND_OrI2; [solve_wf |].
    eapply ipv_eq_trans;
      [apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hc].
Qed.

Local Lemma __norm_two_eq_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm b) (TmSucc (TmSucc TmZeroN1))).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hnu : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1)))
    by (apply ND_Ax; [exact HDel | apply Ax_N2_Unit; exact Hctx]).
  assert (Hf_s : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hf_s Hnu) as Hnus; unfold tm_subst0 in Hnus; simpl in Hnus.
  assert (Hnff : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmFF) (TmSucc (TmSucc TmZeroN1)))).
  { eapply ipv_eq_trans; [| exact Hnus].
    apply ND_Ax; [exact HDel | apply (Ax_N2_Inl Intuitionistic G TyOne TyOne TmUnit eq_refl); solve_ty]. }
  assert (Hntt : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmTT) (TmSucc (TmSucc TmZeroN1)))).
  { eapply ipv_eq_trans; [| exact Hnus].
    apply ND_Ax; [exact HDel | apply (Ax_N2_Inr Intuitionistic G TyOne TyOne TmUnit eq_refl); solve_ty]. }
  assert (Hf_n : has_type (TyTwo :: G) (TmNorm (TmVar 0)) TyN1) by solve_ty.
  eapply ND_OrE; [exact (__two_exhaust_nd G Delta b HDel Hb) | |].
  - set (D1 := FmEq TyTwo b TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ b TmFF Hf_n (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as Hc;
      unfold tm_subst0 in Hc; simpl in Hc.
    eapply ipv_eq_trans; [exact Hc | apply ipv_weaken1; [solve_wf | exact Hnff]].
  - set (D1 := FmEq TyTwo b TmTT :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ b TmTT Hf_n (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as Hc;
      unfold tm_subst0 in Hc; simpl in Hc.
    eapply ipv_eq_trans; [exact Hc | apply ipv_weaken1; [solve_wf | exact Hntt]].
Qed.

Local Lemma __norm_two_le_TT_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm b) (TmNorm TmTT)).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Heq : muIPV_nd G Delta (FmEq TyN1 (TmNorm b) (TmNorm TmTT))).
  { eapply ipv_eq_trans; [apply __norm_two_eq_nd; auto |].
    apply ipv_eq_sym, __norm_two_eq_nd; [exact HDel | solve_ty]. }
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Heq | apply sub_refl_nd; [reflexivity | exact HDel | solve_ty]].
Qed.

Local Lemma __norm_two_le_coin_nd : forall G Delta b c,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G c TyCoin2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm b) (TmNorm c)).
Proof.
  intros G Delta b c HDel Hb Hc.
  pose proof (has_type_wf_ctx _ _ _ Hc) as Hctx.
  set (p := TmFst c).
  set (tbl := TmSnd c).
  set (i := TmFst p).
  set (j := TmSnd p).
  assert (Hp : has_type G p (TyProd TyN1 TyN1)) by (unfold p; solve_ty).
  assert (Htbl : has_type G tbl TyTbl2) by (unfold tbl; solve_ty).
  assert (Hi : has_type G i TyN1) by (unfold i; solve_ty).
  assert (Hj : has_type G j TyN1) by (unfold j; solve_ty).
  assert (Hc_eta : muIPV_nd G Delta (FmEq TyCoin2 c (TmPair p tbl)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G (TyProd TyN1 TyN1) TyTbl2 c Hc)]).
  assert (Hf_nc : has_type (TyCoin2 :: G) (TmNorm (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyCoin2 TyN1 _ _ _ Hf_nc Hc_eta) as Hnc1; unfold tm_subst0 in Hnc1; simpl in Hnc1.
  assert (Hnc2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair p tbl)) (TmSucc (TmAdd (TmNorm p) (TmNorm tbl)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G _ _ p tbl Hp Htbl)]).
  assert (Hp_eta : muIPV_nd G Delta (FmEq (TyProd TyN1 TyN1) p (TmPair i j)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyN1 TyN1 p Hp)]).
  assert (Hf_np : has_type (TyProd TyN1 TyN1 :: G) (TmNorm (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta (TyProd TyN1 TyN1) TyN1 _ _ _ Hf_np Hp_eta) as Hnp1; unfold tm_subst0 in Hnp1; simpl in Hnp1.
  assert (Hnp2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair i j)) (TmSucc (TmAdd (TmNorm i) (TmNorm j)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G _ _ i j Hi Hj)]).
  assert (Hnp : muIPV_nd G Delta (FmEq TyN1 (TmNorm p) (TmSucc (TmAdd (TmNorm i) (TmNorm j)))))
    by (eapply ipv_eq_trans; [exact Hnp1 | exact Hnp2]).
  assert (Hf_add : has_type (TyN1 :: G) (TmSucc (TmAdd (TmVar 0) (tm_shift (TmNorm tbl)))) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hf_add Hnp) as Hc_add;
    unfold tm_subst0 in Hc_add; simpl in Hc_add; rewrite !tm_subst_scons_shift in Hc_add.
  assert (Hadd_s : muIPV_nd G Delta
    (FmEq TyN1 (TmAdd (TmSucc (TmAdd (TmNorm i) (TmNorm j))) (TmNorm tbl))
               (TmSucc (TmAdd (TmAdd (TmNorm i) (TmNorm j)) (TmNorm tbl)))))
    by (apply ND_Ax; [exact HDel | apply Ax_N1_AddSucc; solve_ty]).
  assert (Hf_s : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hf_s Hadd_s) as Hadd_ss; unfold tm_subst0 in Hadd_ss; simpl in Hadd_ss.
  assert (Hnc_tot : muIPV_nd G Delta
    (FmEq TyN1 (TmNorm c) (TmSucc (TmSucc (TmAdd (TmAdd (TmNorm i) (TmNorm j)) (TmNorm tbl)))))).
  { eapply ipv_eq_trans; [eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hnc1 | exact Hnc2] | exact Hc_add] | exact Hadd_ss]. }
  assert (H2_le : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmSucc (TmSucc TmZeroN1))
                     (TmSucc (TmSucc (TmAdd (TmAdd (TmNorm i) (TmNorm j)) (TmNorm tbl)))))).
  { apply __succ_sub_mono, __succ_sub_mono, __zero_sub_nd; [exact HDel | solve_ty]. }
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hnc_tot |].
  eapply ipv_sub_eq_l; [apply ipv_eq_sym, __norm_two_eq_nd; [exact HDel | exact Hb] | exact H2_le].
Qed.

Local Lemma __map_Prod_id_nd : forall G Delta alpha beta br s1 s2 p,
  is_closed alpha = true ->
  is_closed beta = true ->
  is_closed s1 = true ->
  is_closed s2 = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G [alpha] [beta] [br] ->
  (forall x1, has_type G x1 s1 -> muIPV_nd G Delta (FmEq s1 (TmMap s1 x1 [br]) x1)) ->
  (forall x2, has_type G x2 s2 -> muIPV_nd G Delta (FmEq s2 (TmMap s2 x2 [br]) x2)) ->
  has_type G p (TyProd s1 s2) ->
  muIPV_nd G Delta (FmEq (TyProd s1 s2) (TmMap (TyProd s1 s2) p [br]) p).
Proof.
  intros G Delta alpha beta br s1 s2 p Halp Hbet Hs1 Hs2 HDel Hbr IH1 IH2 Hp.
  pose proof (has_type_wf_ctx _ _ _ Hp) as Hctx.
  pose proof (is_closed_Prod s1 s2 Hs1 Hs2) as Hs12.
  pose proof (is_closed_wf_ty s1 1 Hs1) as Hwf1.
  pose proof (is_closed_wf_ty s2 1 Hs2) as Hwf2.
  assert (Halps : forallb is_closed [alpha] = true) by (simpl; rewrite Halp; reflexivity).
  assert (Hbets : forallb is_closed [beta] = true) by (simpl; rewrite Hbet; reflexivity).
  assert (Hbr0 : has_type (alpha :: G) br beta) by (inversion Hbr; subst; assumption).
  assert (Hfst : has_type G (TmFst p) s1) by (eapply T_Fst; exact Hp).
  assert (Hsnd : has_type G (TmSnd p) s2) by (eapply T_Snd; exact Hp).
  assert (Heta : muIPV_nd G Delta (FmEq (TyProd s1 s2) p (TmPair (TmFst p) (TmSnd p))))
    by (apply ND_Ax; [exact HDel | apply Ax_D2_Eta; exact Hp]).
  assert (Hinst_b12 : ty_inst [beta] (TyProd s1 s2) = TyProd s1 s2)
    by (unfold ty_inst; apply ty_subst_closed; exact Hs12).
  assert (Hinst_a12 : ty_inst [alpha] (TyProd s1 s2) = TyProd s1 s2)
    by (unfold ty_inst; apply ty_subst_closed; exact Hs12).
  assert (Hf_m : has_type (TyProd s1 s2 :: G) (TmMap (TyProd s1 s2) (TmVar 0) [tm_ren (up_ren S) br]) (TyProd s1 s2)).
  { rewrite <- Hinst_b12 at 3.
    apply (T_Map (TyProd s1 s2 :: G) (TyProd s1 s2) [alpha] [beta] (TmVar 0) [tm_ren (up_ren S) br]
             (wf_ctx_cons _ _ Hs12 Hctx));
      [ simpl; rewrite Hwf1, Hwf2; reflexivity | exact Halps | exact Hbets | reflexivity
      | rewrite Hinst_a12; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply TB_Cons; [| apply TB_Nil];
        apply (has_type_ren (alpha :: G) (alpha :: TyProd s1 s2 :: G) (up_ren S) br beta Hbr0);
          [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk] ]. }
  pose proof (ipv_eq_cong G Delta (TyProd s1 s2) (TyProd s1 s2) _ _ _ Hf_m Heta) as Hc1.
  assert (Hsub_m : forall w, tm_subst0 w (TmMap (TyProd s1 s2) (TmVar 0) [tm_ren (up_ren S) br]) =
                             TmMap (TyProd s1 s2) w [br])
    by (intro w; unfold tm_subst0; simpl; do 2 f_equal; apply tm_subst0_up_ren_S).
  rewrite !Hsub_m in Hc1.
  assert (Hinst_a1 : ty_inst [alpha] s1 = s1) by (unfold ty_inst; apply ty_subst_closed; exact Hs1).
  assert (Hinst_a2 : ty_inst [alpha] s2 = s2) by (unfold ty_inst; apply ty_subst_closed; exact Hs2).
  assert (Hinst_b1 : ty_inst [beta] s1 = s1) by (unfold ty_inst; apply ty_subst_closed; exact Hs1).
  assert (Hinst_b2 : ty_inst [beta] s2 = s2) by (unfold ty_inst; apply ty_subst_closed; exact Hs2).
  assert (HD5 : muIPV_nd G Delta
    (FmEq (TyProd (ty_inst [beta] s1) (ty_inst [beta] s2))
          (TmMap (TyProd s1 s2) (TmPair (TmFst p) (TmSnd p)) [br])
          (TmPair (TmMap s1 (TmFst p) [br]) (TmMap s2 (TmSnd p) [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_Prod Intuitionistic G s1 s2 [alpha] [beta] [br] (TmFst p) (TmSnd p)
             Hctx Hwf1 Hwf2 Halps Hbets eq_refl Hbr);
      [rewrite Hinst_a1; exact Hfst | rewrite Hinst_a2; exact Hsnd]. }
  rewrite Hinst_b1, Hinst_b2 in HD5.
  pose proof (__pair_cong_nd G Delta s1 s2 _ _ _ _ (IH1 _ Hfst) (IH2 _ Hsnd)) as Hpair_eq.
  eapply ipv_eq_trans; [eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hc1 | exact HD5] | exact Hpair_eq] | apply ipv_eq_sym; exact Heta].
Qed.

Local Lemma __map_TyN1_id_nd : forall G Delta alpha beta br n,
  is_closed alpha = true ->
  is_closed beta = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G [alpha] [beta] [br] ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmMap TyN1 n [br]) n).
Proof.
  intros G Delta alpha beta br n Halp Hbet HDel Hbr Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (Halps : forallb is_closed [alpha] = true) by (simpl; rewrite Halp; reflexivity).
  assert (Hbets : forallb is_closed [beta] = true) by (simpl; rewrite Hbet; reflexivity).
  assert (Hbr0 : has_type (alpha :: G) br beta) by (inversion Hbr; subst; assumption).
  set (br1 := tm_ren (up_ren S) br).
  assert (Hctx1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; auto).
  assert (Hbr0_1 : has_type (alpha :: TyN1 :: G) br1 beta).
  { unfold br1; apply (has_type_ren (alpha :: G) (alpha :: TyN1 :: G) (up_ren S) br beta Hbr0);
      [repeat (apply wf_ctx_cons; auto) | intros [|k] s Hk; exact Hk]. }
  assert (Hbr1 : has_type_branches (TyN1 :: G) [alpha] [beta] [br1])
    by (apply TB_Cons; [exact Hbr0_1 | apply TB_Nil]).
  assert (Hmap_ty_gen : forall G0 bs0 x0,
    wf_ctx G0 = true ->
    has_type_branches G0 [alpha] [beta] [bs0] ->
    has_type G0 x0 TyN1 ->
    has_type G0 (TmMap TyN1 x0 [bs0]) TyN1).
  { intros G0 bs0 x0 Hc0 Hbs0 Hx0.
    change TyN1 with (ty_inst [beta] TyN1) at 2.
    apply (T_Map G0 TyN1 [alpha] [beta] x0 [bs0] Hc0 eq_refl Halps Hbets eq_refl Hx0 Hbs0). }
  set (phi := FmEq TyN1 (TmMap TyN1 (TmVar 0) [br1]) (TmVar 0)).
  assert (Hwphi : wf_fm (TyN1 :: G) phi)
    by (apply WF_Eq; [apply Hmap_ty_gen; [exact Hctx1 | exact Hbr1 | solve_ty] | solve_ty]).
  assert (Hind : muIPV_nd G Delta (n1_ind_fm phi))
    by (apply prv_to_ipv; [exact HDel | apply n1_ind_prv; [exact Hwphi | apply D0_Eq]]).
  assert (Hbase : muIPV_nd G Delta (fm_subst0 TmZeroN1 phi)).
  { assert (Hb_eq : fm_subst0 TmZeroN1 phi = FmEq TyN1 (TmMap TyN1 TmZeroN1 [br]) TmZeroN1)
      by (unfold phi, br1, fm_subst0; simpl; do 3 f_equal; apply tm_subst0_up_ren_S).
    rewrite Hb_eq.
    set (br_mu := TmMap TyN1 (TmVar 0) [br1]).
    assert (Hbr_mu_ty : has_type (TyN1 :: G) br_mu TyN1)
      by (apply Hmap_ty_gen; [exact Hctx1 | exact Hbr1 | solve_ty]).
    assert (Hbr2 : has_type_branches G [TyN1; alpha] [TyN1; beta] [br_mu; br])
      by (apply TB_Cons; [exact Hbr_mu_ty | exact Hbr]).
    assert (Hmu : muIPV_nd G Delta
      (FmEq TyN1 (TmMap TyN1 TmZeroN1 [br])
                 (TmIn FN1 (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [br_mu; br])))).
    { apply ND_Ax; [exact HDel |].
      apply (Ax_D5_Mu Intuitionistic G FN1 [alpha] [beta] [br] (TmInl TyOne TyN1 TmUnit)
               Hctx eq_refl Halps Hbets eq_refl Hbr); solve_ty. }
    assert (HsumL : muIPV_nd G Delta
      (FmEq (TySum TyOne TyN1)
            (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [br_mu; br])
            (TmInl TyOne TyN1 (TmMap TyOne TmUnit [br_mu; br])))).
    { apply ND_Ax; [exact HDel |].
      apply (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1; alpha] [TyN1; beta] [br_mu; br] TmUnit
               Hctx eq_refl eq_refl Halps Hbets eq_refl Hbr2); solve_ty. }
    assert (Hone : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [br_mu; br]) TmUnit)).
    { apply ND_Ax; [exact HDel |].
      apply (Ax_D5_One Intuitionistic G [TyN1; alpha] [TyN1; beta] [br_mu; br] Hctx Halps Hbets eq_refl Hbr2). }
    assert (Hf_inl : has_type (TyOne :: G) (TmInl TyOne TyN1 (TmVar 0)) (TySum TyOne TyN1)) by solve_ty.
    pose proof (ipv_eq_cong G Delta TyOne (TySum TyOne TyN1) _ _ _ Hf_inl Hone) as Hinl_eq;
      unfold tm_subst0 in Hinl_eq; simpl in Hinl_eq.
    assert (Hfn1_eq : muIPV_nd G Delta
      (FmEq (unfold_mu FN1) (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [br_mu; br]) (TmInl TyOne TyN1 TmUnit)))
      by (eapply ipv_eq_trans; [exact HsumL | exact Hinl_eq]).
    assert (Hf_in : has_type (unfold_mu FN1 :: G) (TmIn FN1 (TmVar 0)) TyN1)
      by (apply T_In; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G Delta (unfold_mu FN1) TyN1 _ _ _ Hf_in Hfn1_eq) as Hin_eq;
      unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
    eapply ipv_eq_trans; [exact Hmu | exact Hin_eq]. }
  assert (Hstep : muIPV_nd G Delta (n1_ind_step_fm phi)).
  { unfold n1_ind_step_fm.
    apply ND_ForallI; [reflexivity | exact Hctx | exact HDel |].
    apply ND_ImpI; [exact Hwphi |].
    set (D1 := phi :: map fm_shift Delta).
    assert (HD1 : Forall (wf_fm (TyN1 :: G)) D1)
      by (constructor; [exact Hwphi | apply Forall_map_fm_shift; [reflexivity | exact HDel]]).
    assert (Hs_eq :
      fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi =
      FmEq TyN1 (TmMap TyN1 (TmSucc (TmVar 0)) [br1]) (TmSucc (TmVar 0))).
    { unfold phi, br1; simpl; do 3 f_equal.
      rewrite tm_subst_ren; transitivity (tm_subst TmVar (tm_ren (up_ren S) br));
        [| apply tm_subst_id].
      rewrite tm_subst_ren; apply tm_subst_ext; intros [|k]; reflexivity. }
    rewrite Hs_eq.
    set (br2 := tm_ren (up_ren S) br1).
    assert (Hbr0_2 : has_type (alpha :: TyN1 :: TyN1 :: G) br2 beta).
    { unfold br2; apply (has_type_ren (alpha :: TyN1 :: G) (alpha :: TyN1 :: TyN1 :: G) (up_ren S) br1 beta Hbr0_1);
        [repeat (apply wf_ctx_cons; auto) | intros [|k] s Hk; exact Hk]. }
    assert (Hbr2_1 : has_type_branches (TyN1 :: TyN1 :: G) [alpha] [beta] [br2])
      by (apply TB_Cons; [exact Hbr0_2 | apply TB_Nil]).
    set (br1_mu := TmMap TyN1 (TmVar 0) [br2]).
    assert (Hbr1_mu_ty : has_type (TyN1 :: TyN1 :: G) br1_mu TyN1)
      by (apply Hmap_ty_gen; [solve_ctx | exact Hbr2_1 | solve_ty]).
    assert (Hbr1_pair : has_type_branches (TyN1 :: G) [TyN1; alpha] [TyN1; beta] [br1_mu; br1])
      by (apply TB_Cons; [exact Hbr1_mu_ty | exact Hbr1]).
    assert (Hmu : muIPV_nd (TyN1 :: G) D1
      (FmEq TyN1 (TmMap TyN1 (TmSucc (TmVar 0)) [br1])
                 (TmIn FN1 (TmMap FN1 (TmInr TyOne TyN1 (TmVar 0)) [br1_mu; br1])))).
    { apply ND_Ax; [exact HD1 |].
      apply (Ax_D5_Mu Intuitionistic (TyN1 :: G) FN1 [alpha] [beta] [br1] (TmInr TyOne TyN1 (TmVar 0))
               Hctx1 eq_refl Halps Hbets eq_refl Hbr1); solve_ty. }
    assert (HsumR : muIPV_nd (TyN1 :: G) D1
      (FmEq (TySum TyOne TyN1)
            (TmMap FN1 (TmInr TyOne TyN1 (TmVar 0)) [br1_mu; br1])
            (TmInr TyOne TyN1 (TmMap (TyVar 0) (TmVar 0) [br1_mu; br1])))).
    { apply ND_Ax; [exact HD1 |].
      apply (Ax_D5_SumR Intuitionistic (TyN1 :: G) TyOne (TyVar 0) [TyN1; alpha] [TyN1; beta] [br1_mu; br1] (TmVar 0)
               Hctx1 eq_refl eq_refl Halps Hbets eq_refl Hbr1_pair); solve_ty. }
    assert (Hvar : muIPV_nd (TyN1 :: G) D1
      (FmEq TyN1 (TmMap (TyVar 0) (TmVar 0) [br1_mu; br1]) (TmMap TyN1 (TmVar 0) [br1]))).
    { assert (Hsub_mu : tm_subst0 (TmVar 0) br1_mu = TmMap TyN1 (TmVar 0) [br1])
        by (unfold br1_mu, br2, tm_subst0; simpl; do 2 f_equal; apply tm_subst0_up_ren_S).
      rewrite <- Hsub_mu.
      apply ND_Ax; [exact HD1 |].
      apply (Ax_D5_Var Intuitionistic (TyN1 :: G) [TyN1; alpha] [TyN1; beta] [br1_mu; br1]
               0 TyN1 TyN1 br1_mu (TmVar 0) Hctx1 Halps Hbets eq_refl Hbr1_pair eq_refl eq_refl eq_refl); solve_ty. }
    assert (HIH : muIPV_nd (TyN1 :: G) D1 (FmEq TyN1 (TmMap TyN1 (TmVar 0) [br1]) (TmVar 0)))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    assert (Hvar_tot : muIPV_nd (TyN1 :: G) D1 (FmEq TyN1 (TmMap (TyVar 0) (TmVar 0) [br1_mu; br1]) (TmVar 0)))
      by (eapply ipv_eq_trans; [exact Hvar | exact HIH]).
    assert (Hf_inr : has_type (TyN1 :: TyN1 :: G) (TmInr TyOne TyN1 (TmVar 0)) (TySum TyOne TyN1)) by solve_ty.
    pose proof (ipv_eq_cong (TyN1 :: G) D1 TyN1 (TySum TyOne TyN1) _ _ _ Hf_inr Hvar_tot) as Hinr_eq;
      unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
    assert (Hfn1_eq : muIPV_nd (TyN1 :: G) D1
      (FmEq (unfold_mu FN1) (TmMap FN1 (TmInr TyOne TyN1 (TmVar 0)) [br1_mu; br1]) (TmInr TyOne TyN1 (TmVar 0))))
      by (eapply ipv_eq_trans; [exact HsumR | exact Hinr_eq]).
    assert (Hf_in : has_type (unfold_mu FN1 :: TyN1 :: G) (TmIn FN1 (TmVar 0)) TyN1)
      by (apply T_In; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong (TyN1 :: G) D1 (unfold_mu FN1) TyN1 _ _ _ Hf_in Hfn1_eq) as Hin_eq;
      unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
    eapply ipv_eq_trans; [exact Hmu | exact Hin_eq]. }
  assert (Hall : muIPV_nd G Delta (FmForall TyN1 phi))
    by (eapply ND_ImpE; [exact Hind | apply ND_AndI; [exact Hbase | exact Hstep]]).
  pose proof (ND_ForallE _ _ _ _ TyN1 phi n Hn Hall) as Hinst.
  replace (fm_subst0 n phi) with (FmEq TyN1 (TmMap TyN1 n [br]) n) in Hinst; [exact Hinst |].
  symmetry; unfold phi, br1, fm_subst0; simpl; do 3 f_equal; apply tm_subst0_up_ren_S.
Qed.

Local Lemma __map_Coin2_id_nd : forall G Delta alpha beta br c,
  is_closed alpha = true ->
  is_closed beta = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G [alpha] [beta] [br] ->
  has_type G c TyCoin2 ->
  muIPV_nd G Delta (FmEq TyCoin2 (TmMap TyCoin2 c [br]) c).
Proof.
  intros G Delta alpha beta br c Halp Hbet HDel Hbr Hc.
  assert (Htwo : forall y, has_type G y TyTwo ->
    muIPV_nd G Delta (FmEq TyTwo (TmMap TyTwo y [br]) y))
    by (intros y Hy; exact (map_TyTwo_id_nd G Delta alpha beta br y Halp Hbet HDel Hbr Hy)).
  assert (Hn1 : forall y, has_type G y TyN1 ->
    muIPV_nd G Delta (FmEq TyN1 (TmMap TyN1 y [br]) y))
    by (intros y Hy; exact (__map_TyN1_id_nd G Delta alpha beta br y Halp Hbet HDel Hbr Hy)).
  assert (H22 : forall x, has_type G x (TyProd TyTwo TyTwo) ->
    muIPV_nd G Delta (FmEq (TyProd TyTwo TyTwo) (TmMap (TyProd TyTwo TyTwo) x [br]) x))
    by (intros x Hx; exact (__map_Prod_id_nd G Delta alpha beta br TyTwo TyTwo x Halp Hbet eq_refl eq_refl HDel Hbr Htwo Htwo Hx)).
  assert (Htbl : forall x, has_type G x TyTbl2 ->
    muIPV_nd G Delta (FmEq TyTbl2 (TmMap TyTbl2 x [br]) x))
    by (intros x Hx; exact (__map_Prod_id_nd G Delta alpha beta br (TyProd TyTwo TyTwo) (TyProd TyTwo TyTwo) x Halp Hbet eq_refl eq_refl HDel Hbr H22 H22 Hx)).
  assert (Hnn : forall x, has_type G x (TyProd TyN1 TyN1) ->
    muIPV_nd G Delta (FmEq (TyProd TyN1 TyN1) (TmMap (TyProd TyN1 TyN1) x [br]) x))
    by (intros x Hx; exact (__map_Prod_id_nd G Delta alpha beta br TyN1 TyN1 x Halp Hbet eq_refl eq_refl HDel Hbr Hn1 Hn1 Hx)).
  exact (__map_Prod_id_nd G Delta alpha beta br (TyProd TyN1 TyN1) TyTbl2 c Halp Hbet eq_refl eq_refl HDel Hbr Hnn Htbl Hc).
Qed.

(* ========================================================================= *)
(* Unfolding coin_count_at and coin_count                                    *)
(* ========================================================================= *)

Theorem coin_count_at_nil :
  fp_prv __fp_ipv [TyN1]
    (FmEq TyN1 (coin_count_at (TmVar 0) (TmNil TyCoin2)) TmZeroN1).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1]).
  assert (Hcap : has_type G (TmVar 0) TyN1) by solve_ty.
  assert (Hv0 : has_type G (TmInl TyOne (TyProd TyCoin2 TyPCPVerifier) TmUnit) (unfold_mu (FList TyCoin2)))
    by solve_ty.
  assert (Hst : has_type (ty_subst0 TyN1 (FList TyCoin2) :: G) list_len_step TyN1)
    by (apply has_type_list_len_step; reflexivity).
  pose proof (list_len_cand_nil_nd G [] TyCoin2 TyN1 (TmVar 0) eq_refl (Forall_nil _) Hcap) as Hcand.
  set (cand := iter_step_cand (FList TyCoin2) TyN1 (TmInl TyOne (TyProd TyCoin2 TyPCPVerifier) TmUnit) list_len_step (TmVar 0)) in *.
  assert (Hf_n : has_type (TyN1 :: G) (TmNorm (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G [] TyN1 TyN1 _ _ _ Hf_n Hcand) as Hncand; unfold tm_subst0 in Hncand; simpl in Hncand.
  assert (H0_le : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm TmZeroN1) (TmNorm (TmVar 0))))
    by (eapply __norm_mono_nd, __zero_sub_nd; [constructor | exact Hcap]).
  assert (Hguard : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 0))))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hncand | exact H0_le]).
  assert (HI1 : muIPV_nd G []
    (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 0)))
           (FmEq TyN1 (coin_count_at (TmVar 0) (TmNil TyCoin2)) cand)))
    by (apply ND_Ax; [constructor | exact (Ax_I1 Intuitionistic G (FList TyCoin2) TyN1 TyN1 _ list_len_step (TmVar 0) eq_refl eq_refl Hv0 Hst Hcap)]).
  eapply ipv_eq_trans; [eapply ND_ImpE; [exact HI1 | exact Hguard] | exact Hcand].
Qed.

Local Lemma __coin_count_cand_le_cons_nd : forall G Delta cap c v,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 ->
  has_type G c TyCoin2 ->
  has_type G v TyPCPVerifier ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (coin_count_at cap v)) (TmNorm v)) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (iter_step_cand (FList TyCoin2) TyN1
        (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair c v)) list_len_step cap))
      (TmNorm (TmCons TyCoin2 c v))).
Proof.
  intros G Delta cap c v HDel Hcap Hc Hv Hih.
  pose proof (list_len_cand_cons_nd G Delta TyCoin2 TyN1 cap c v HDel Hc Hv Hcap) as Hcand.
  set (cand := iter_step_cand (FList TyCoin2) TyN1 (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair c v)) list_len_step cap) in *.
  assert (Hf_n : has_type (TyN1 :: G) (TmNorm (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hf_n Hcand) as Hnc1; unfold tm_subst0 in Hnc1; simpl in Hnc1.
  pose proof (norm_Succ_eq_nd G Delta (coin_count_at cap v) HDel (__has_type_coin_count_at _ _ _ _ Hcap Hv)) as Hnc2.
  assert (Hnc : muIPV_nd G Delta (FmEq TyN1 (TmNorm cand) (TmSucc (TmSucc (TmNorm (coin_count_at cap v))))))
    by (eapply ipv_eq_trans; [exact Hnc1 | exact Hnc2]).
  assert (Hle1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (coin_count_at cap v)) (TmAdd (TmNorm c) (TmNorm v))))
    by (eapply __sub_trans_nd; [exact Hih | apply __le_add_l_nd; [exact HDel | solve_ty | solve_ty]]).
  assert (Hle2 : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (coin_count_at cap v))))
                     (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm c) (TmNorm v))))))).
  { eapply __sub_trans_nd;
      [apply __succ_sub_mono, __succ_sub_mono; exact Hle1 | apply n_sub_succ_n_nd; [exact HDel | solve_ty]]. }
  eapply ipv_sub_eq_r; [apply ipv_eq_sym, norm_Cons_eq_nd; [exact HDel | exact Hc | exact Hv] |].
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc | exact Hle2].
Qed.

Local Lemma __coin_count_at_norm_prv :
  muIPV_prv [TyPCPVerifier; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
           (FmSub TyN1 TyN1 (TmNorm (coin_count_at (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))).
Proof.
  apply (__list_ind_apply [TyN1] TyCoin2
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
           (FmSub TyN1 TyN1 (TmNorm (coin_count_at (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))));
    [reflexivity | solve_wf | solve_d0 | |].
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmSub TyN1 TyN1 (TmNorm (TmNil TyCoin2)) (TmVar 0)]).
    assert (HD0 : Forall (wf_fm [TyN1]) D0) by solve_del.
    pose proof (ipv_inst1 [TyN1] D0 TyN1 (TmVar 0) _ HD0 ltac:(solve_ty) coin_count_at_nil) as Hnil; simpl in Hnil.
    assert (Hf_n : has_type [TyN1; TyN1] (TmNorm (TmVar 0)) TyN1) by solve_ty.
    pose proof (ipv_eq_cong [TyN1] D0 TyN1 TyN1 _ _ _ Hf_n Hnil) as Hn1; unfold tm_subst0 in Hn1; simpl in Hn1.
    pose proof (norm_ZeroN1_eq_Nil_nd [TyN1] D0 TyCoin2 eq_refl eq_refl HD0) as Hn2.
    assert (Hntot : muIPV_nd [TyN1] D0 (FmEq TyN1 (TmNorm (coin_count_at (TmVar 0) (TmNil TyCoin2))) (TmNorm (TmNil TyCoin2))))
      by (eapply ipv_eq_trans; [exact Hn1 | exact Hn2]).
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hntot | apply sub_refl_nd; [reflexivity | exact HD0 | solve_ty]].
  - simpl.
    set (G2 := [TyPCPVerifier; TyCoin2; TyN1]).
    set (IH := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))
                     (FmSub TyN1 TyN1 (TmNorm (coin_count_at (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0)))).
    apply ND_ImpI; [solve_wf |].
    set (D2 := [FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 0))) (TmVar 2); IH]).
    assert (HD2 : Forall (wf_fm G2) D2) by solve_del.
    assert (Hcap : has_type G2 (TmVar 2) TyN1) by solve_ty.
    assert (Hc : has_type G2 (TmVar 1) TyCoin2) by solve_ty.
    assert (Hv : has_type G2 (TmVar 0) TyPCPVerifier) by solve_ty.
    assert (Hle_cons : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 0))) (TmVar 2)))
      by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    assert (Hv_le_cap : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))).
    { eapply __sub_trans_nd; [eapply __norm_mono_nd, tl_sub_cons_nd; [exact HD2 | exact Hc | exact Hv] | exact Hle_cons]. }
    assert (Hih_v : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (coin_count_at (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0))))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity] | exact Hv_le_cap]).
    pose proof (__coin_count_cand_le_cons_nd G2 D2 (TmVar 2) (TmVar 1) (TmVar 0) HD2 Hcap Hc Hv Hih_v) as Hcand_le.
    set (cand := iter_step_cand (FList TyCoin2) TyN1 (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair (TmVar 1) (TmVar 0))) list_len_step (TmVar 2)) in *.
    assert (Hguard : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 2)))).
    { eapply __sub_trans_nd; [eapply __sub_trans_nd; [exact Hcand_le | exact Hle_cons] | apply __n_sub_norm_n_nd; [exact HD2 | exact Hcap]]. }
    assert (Hv0 : has_type G2 (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair (TmVar 1) (TmVar 0))) (unfold_mu (FList TyCoin2)))
      by solve_ty.
    assert (Hst : has_type (ty_subst0 TyN1 (FList TyCoin2) :: G2) list_len_step TyN1)
      by (apply has_type_list_len_step; reflexivity).
    assert (HI1 : muIPV_nd G2 D2
      (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 2)))
             (FmEq TyN1 (coin_count_at (TmVar 2) (TmCons TyCoin2 (TmVar 1) (TmVar 0))) cand)))
      by (apply ND_Ax; [exact HD2 | exact (Ax_I1 Intuitionistic G2 (FList TyCoin2) TyN1 TyN1 _ list_len_step (TmVar 2) eq_refl eq_refl Hv0 Hst Hcap)]).
    pose proof (ND_ImpE _ _ _ _ _ _ HI1 Hguard) as Hunf.
    assert (Hf_n : has_type (TyN1 :: G2) (TmNorm (TmVar 0)) TyN1) by solve_ty.
    pose proof (ipv_eq_cong G2 D2 TyN1 TyN1 _ _ _ Hf_n Hunf) as Hnunf; unfold tm_subst0 in Hnunf; simpl in Hnunf.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnunf | exact Hcand_le].
Qed.

Theorem coin_count_at_cons :
  fp_prv __fp_ipv [TyN1; TyCoin2; TyPCPVerifier]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 2))) (TmVar 0))
           (FmEq TyN1 (coin_count_at (TmVar 0) (TmCons TyCoin2 (TmVar 1) (TmVar 2)))
                      (TmSucc (coin_count_at (TmVar 0) (TmVar 2))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyCoin2; TyPCPVerifier]).
  apply ND_ImpI; [solve_wf |].
  set (D := [FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 2))) (TmVar 0)]).
  assert (HD : Forall (wf_fm G) D) by solve_del.
  assert (Hcap : has_type G (TmVar 0) TyN1) by solve_ty.
  assert (Hc : has_type G (TmVar 1) TyCoin2) by solve_ty.
  assert (Hv : has_type G (TmVar 2) TyPCPVerifier) by solve_ty.
  assert (Hle_cons : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 2))) (TmVar 0)))
    by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
  assert (Hv_le_cap : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmVar 0))).
  { eapply __sub_trans_nd; [eapply __norm_mono_nd, tl_sub_cons_nd; [exact HD | exact Hc | exact Hv] | exact Hle_cons]. }
  pose proof (ipv_inst2 G D TyPCPVerifier TyN1 (TmVar 2) (TmVar 0) _ HD Hv Hcap __coin_count_at_norm_prv) as Hnorm_imp;
    simpl in Hnorm_imp.
  pose proof (ND_ImpE _ _ _ _ _ _ Hnorm_imp Hv_le_cap) as Hih_v.
  pose proof (__coin_count_cand_le_cons_nd G D (TmVar 0) (TmVar 1) (TmVar 2) HD Hcap Hc Hv Hih_v) as Hcand_le.
  set (cand := iter_step_cand (FList TyCoin2) TyN1 (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair (TmVar 1) (TmVar 2))) list_len_step (TmVar 0)) in *.
  assert (Hguard : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 0)))).
  { eapply __sub_trans_nd; [eapply __sub_trans_nd; [exact Hcand_le | exact Hle_cons] | apply __n_sub_norm_n_nd; [exact HD | exact Hcap]]. }
  assert (Hv0 : has_type G (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair (TmVar 1) (TmVar 2))) (unfold_mu (FList TyCoin2)))
    by solve_ty.
  assert (Hst : has_type (ty_subst0 TyN1 (FList TyCoin2) :: G) list_len_step TyN1)
    by (apply has_type_list_len_step; reflexivity).
  assert (HI1 : muIPV_nd G D
    (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 0)))
           (FmEq TyN1 (coin_count_at (TmVar 0) (TmCons TyCoin2 (TmVar 1) (TmVar 2))) cand)))
    by (apply ND_Ax; [exact HD | exact (Ax_I1 Intuitionistic G (FList TyCoin2) TyN1 TyN1 _ list_len_step (TmVar 0) eq_refl eq_refl Hv0 Hst Hcap)]).
  eapply ipv_eq_trans;
    [eapply ND_ImpE; [exact HI1 | exact Hguard] | eapply list_len_cand_cons_nd; eauto].
Qed.

Local Lemma __coin_count_two_caps_prv :
  muIPV_prv [TyPCPVerifier; TyN1; TyN1]
    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
                  (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
           (FmEq TyN1 (coin_count_at (TmVar 1) (TmVar 0)) (coin_count_at (TmVar 2) (TmVar 0)))).
Proof.
  apply (__list_ind_apply [TyN1; TyN1] TyCoin2
    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
                  (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
           (FmEq TyN1 (coin_count_at (TmVar 1) (TmVar 0)) (coin_count_at (TmVar 2) (TmVar 0)))));
    [reflexivity | solve_wf | solve_d0 | |].
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyCoin2)) (TmVar 0))
                      (FmSub TyN1 TyN1 (TmNorm (TmNil TyCoin2)) (TmVar 1))]).
    assert (HD0 : Forall (wf_fm [TyN1; TyN1]) D0) by solve_del.
    pose proof (ipv_inst1 [TyN1; TyN1] D0 TyN1 (TmVar 0) _ HD0 ltac:(solve_ty) coin_count_at_nil) as H1; simpl in H1.
    pose proof (ipv_inst1 [TyN1; TyN1] D0 TyN1 (TmVar 1) _ HD0 ltac:(solve_ty) coin_count_at_nil) as H2; simpl in H2.
    eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; exact H2].
  - simpl.
    set (G2 := [TyPCPVerifier; TyCoin2; TyN1; TyN1]).
    set (IH := FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))
                            (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 3)))
                     (FmEq TyN1 (coin_count_at (TmVar 2) (TmVar 0)) (coin_count_at (TmVar 3) (TmVar 0)))).
    set (Ac := FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 0))) (TmVar 2))
                     (FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 0))) (TmVar 3))).
    apply ND_ImpI; [solve_wf |].
    set (D2 := [Ac; IH]).
    assert (HD2 : Forall (wf_fm G2) D2) by solve_del.
    assert (HAc : muIPV_nd G2 D2 Ac) by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    pose proof (ND_AndE1 _ _ _ _ _ _ HAc) as Hc1.
    pose proof (ND_AndE2 _ _ _ _ _ _ HAc) as Hc2.
    assert (Htl : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 0)))))
      by (eapply __norm_mono_nd, tl_sub_cons_nd; [exact HD2 | solve_ty | solve_ty]).
    assert (Hv1 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
      by (eapply __sub_trans_nd; [exact Htl | exact Hc1]).
    assert (Hv2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 3)))
      by (eapply __sub_trans_nd; [exact Htl | exact Hc2]).
    assert (Heq_v : muIPV_nd G2 D2 (FmEq TyN1 (coin_count_at (TmVar 2) (TmVar 0)) (coin_count_at (TmVar 3) (TmVar 0)))).
    { eapply ND_ImpE;
        [apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity] | apply ND_AndI; [exact Hv1 | exact Hv2]]. }
    pose proof (ipv_inst3 G2 D2 TyN1 TyCoin2 TyPCPVerifier (TmVar 2) (TmVar 1) (TmVar 0) _ HD2 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) coin_count_at_cons) as Hu1; simpl in Hu1.
    pose proof (ipv_inst3 G2 D2 TyN1 TyCoin2 TyPCPVerifier (TmVar 3) (TmVar 1) (TmVar 0) _ HD2 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) coin_count_at_cons) as Hu2; simpl in Hu2.
    assert (Hf_s : has_type (TyN1 :: G2) (TmSucc (TmVar 0)) TyN1) by solve_ty.
    pose proof (ipv_eq_cong G2 D2 TyN1 TyN1 _ _ _ Hf_s Heq_v) as Hs_eq; unfold tm_subst0 in Hs_eq; simpl in Hs_eq.
    eapply ipv_eq_trans;
      [ eapply ipv_eq_trans; [eapply ND_ImpE; [exact Hu1 | exact Hc1] | exact Hs_eq]
      | apply ipv_eq_sym; eapply ND_ImpE; [exact Hu2 | exact Hc2] ].
Qed.

Local Lemma __coin_count_nil_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (coin_count (TmNil TyCoin2)) TmZeroN1).
Proof.
  intros G Delta Hctx HDel.
  exact (ipv_inst1 G Delta TyN1 (TmNorm (TmNil TyCoin2)) _ HDel ltac:(solve_ty) coin_count_at_nil).
Qed.

Local Lemma __coin_count_cons_nd : forall G Delta c v,
  Forall (wf_fm G) Delta ->
  has_type G c TyCoin2 ->
  has_type G v TyPCPVerifier ->
  muIPV_nd G Delta (FmEq TyN1 (coin_count (TmCons TyCoin2 c v)) (TmSucc (coin_count v))).
Proof.
  intros G Delta c v HDel Hc Hv.
  set (cap1 := TmNorm (TmCons TyCoin2 c v)).
  set (cap2 := TmNorm v).
  pose proof (ipv_inst3 G Delta TyN1 TyCoin2 TyPCPVerifier cap1 c v _ HDel ltac:(solve_ty) Hc Hv coin_count_at_cons) as Hu;
    simpl in Hu.
  assert (Hunf : muIPV_nd G Delta (FmEq TyN1 (coin_count (TmCons TyCoin2 c v)) (TmSucc (coin_count_at cap1 v))))
    by (eapply ND_ImpE; [exact Hu | apply sub_refl_nd; [reflexivity | exact HDel | solve_ty]]).
  pose proof (ipv_inst3 G Delta TyPCPVerifier TyN1 TyN1 v cap1 cap2 _ HDel Hv ltac:(solve_ty) ltac:(solve_ty) __coin_count_two_caps_prv) as H2c;
    simpl in H2c.
  assert (Heq_c : muIPV_nd G Delta (FmEq TyN1 (coin_count_at cap1 v) (coin_count v))).
  { eapply ND_ImpE; [exact H2c | apply ND_AndI].
    - eapply __norm_mono_nd, tl_sub_cons_nd; [exact HDel | exact Hc | exact Hv].
    - apply sub_refl_nd; [reflexivity | exact HDel | solve_ty]. }
  assert (Hf_s : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hf_s Heq_c) as Hs_eq; unfold tm_subst0 in Hs_eq; simpl in Hs_eq.
  eapply ipv_eq_trans; [exact Hunf | exact Hs_eq].
Qed.

(* ========================================================================= *)
(* Unfolding extract_transcript_at and extract_transcript                    *)
(* ========================================================================= *)

Local Lemma __et_cand_nil_nd : forall G Delta rho_c cap pi,
  Forall (wf_fm G) Delta ->
  has_type G cap rho_c ->
  has_type G pi TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2
      (iter_step_cand (FList TyCoin2) TyW2
        (TmInl TyOne (TyProd TyCoin2 TyPCPVerifier) TmUnit) (__et_step pi) cap)
      (TmNil TyTwo)).
Proof.
  intros G Delta rho_c cap pi HDel Hcap Hpi.
  pose proof (has_type_wf_ctx _ _ _ Hpi) as Hctx.
  set (br := TmIter (FList TyCoin2) TyW2 (TmVar 0) (tm_ren (up_ren S) (__et_step pi)) (tm_shift cap)).
  assert (Hbr : has_type_branches G [TyPCPVerifier] [TyW2] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br; rewrite __tm_ren_et_step.
    eapply T_Iter; [reflexivity | solve_ty | apply __has_type_et_step; solve_ty | eapply has_type_weaken; eauto]. }
  assert (HD5 : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyCoin2 TyW2))
          (TmMap (FList TyCoin2) (TmInl TyOne (TyProd TyCoin2 TyPCPVerifier) TmUnit) [br])
          (TmInl TyOne (TyProd TyCoin2 TyW2) (TmMap TyOne TmUnit [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift TyCoin2) (TyVar 0))
             [TyPCPVerifier] [TyW2] [br] TmUnit Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr); solve_ty. }
  assert (Hmap1 : has_type G (TmMap TyOne TmUnit [br]) TyOne).
  { change TyOne with (ty_inst [TyW2] TyOne) at 2.
    apply (T_Map G TyOne [TyPCPVerifier] [TyW2] TmUnit [br] Hctx eq_refl eq_refl eq_refl eq_refl (T_Unit G Hctx) Hbr). }
  assert (Hf : has_type (TySum TyOne (TyProd TyCoin2 TyW2) :: G) (__et_step pi) TyW2)
    by (exact (__has_type_et_step G pi Hpi)).
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd TyCoin2 TyW2)) TyW2 (__et_step pi) _ _ Hf HD5) as Hcong.
  set (u_r := TmCons TyTwo (__eval_coin (tm_shift pi) (TmFst (TmVar 0))) (TmSnd (TmVar 0))).
  assert (Hsub_et :
    tm_subst0 (TmInl TyOne (TyProd TyCoin2 TyW2) (TmMap TyOne TmUnit [br])) (__et_step pi) =
    TmCase (TmInl TyOne (TyProd TyCoin2 TyW2) (TmMap TyOne TmUnit [br])) (TmNil TyTwo) u_r).
  { unfold __et_step, u_r, tm_subst0; cbn [tm_subst TmCons].
    rewrite __tm_subst_eval_coin, up_tm_tm_shift.
    change (tm_subst (scons (TmInl TyOne (TyProd TyCoin2 TyW2) (TmMap TyOne TmUnit [br])) TmVar) (tm_shift pi))
      with (tm_subst0 (TmInl TyOne (TyProd TyCoin2 TyW2) (TmMap TyOne TmUnit [br])) (tm_shift pi)).
    rewrite tm_subst0_shift; reflexivity. }
  rewrite Hsub_et in Hcong.
  assert (Hbeta : muIPV_nd G Delta
    (FmEq TyW2 (TmCase (TmInl TyOne (TyProd TyCoin2 TyW2) (TmMap TyOne TmUnit [br])) (TmNil TyTwo) u_r)
               (TmNil TyTwo))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyCoin2 TyW2) TyW2 (TmMap TyOne TmUnit [br])
             (TmNil TyTwo) u_r eq_refl Hmap1); [solve_ty | unfold u_r; solve_ty]. }
  unfold iter_step_cand; fold br.
  eapply ipv_eq_trans; [exact Hcong | exact Hbeta].
Qed.

Local Lemma __et_cand_cons_nd : forall G Delta rho_c cap pi c v,
  Forall (wf_fm G) Delta ->
  has_type G cap rho_c ->
  has_type G pi TyW2 ->
  has_type G c TyCoin2 ->
  has_type G v TyPCPVerifier ->
  muIPV_nd G Delta
    (FmEq TyW2
      (iter_step_cand (FList TyCoin2) TyW2
        (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair c v)) (__et_step pi) cap)
      (TmCons TyTwo (__eval_coin pi c) (extract_transcript_at cap pi v))).
Proof.
  intros G Delta rho_c cap pi c v HDel Hcap Hpi Hc Hv.
  pose proof (has_type_wf_ctx _ _ _ Hpi) as Hctx.
  set (br := TmIter (FList TyCoin2) TyW2 (TmVar 0) (tm_ren (up_ren S) (__et_step pi)) (tm_shift cap)).
  assert (Hbr : has_type_branches G [TyPCPVerifier] [TyW2] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br; rewrite __tm_ren_et_step.
    eapply T_Iter; [reflexivity | solve_ty | apply __has_type_et_step; solve_ty | eapply has_type_weaken; eauto]. }
  assert (HD5r : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyCoin2 TyW2))
          (TmMap (FList TyCoin2) (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair c v)) [br])
          (TmInr TyOne (TyProd TyCoin2 TyW2)
                 (TmMap (TyProd (ty_shift TyCoin2) (TyVar 0)) (TmPair c v) [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift TyCoin2) (TyVar 0))
             [TyPCPVerifier] [TyW2] [br] (TmPair c v) Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr); solve_ty. }
  assert (HD5p : muIPV_nd G Delta
    (FmEq (TyProd TyCoin2 TyW2)
          (TmMap (TyProd (ty_shift TyCoin2) (TyVar 0)) (TmPair c v) [br])
          (TmPair (TmMap TyCoin2 c [br]) (TmMap (TyVar 0) v [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_Prod Intuitionistic G (ty_shift TyCoin2) (TyVar 0)
             [TyPCPVerifier] [TyW2] [br] c v Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr Hc Hv). }
  pose proof (__map_Coin2_id_nd G Delta TyPCPVerifier TyW2 br c eq_refl eq_refl HDel Hbr Hc) as Hmc.
  assert (HD5v : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) v [br]) (extract_transcript_at cap pi v))).
  { assert (Hsub_br : tm_subst0 v br = extract_transcript_at cap pi v).
    { unfold br, tm_subst0; cbn [tm_subst].
      rewrite tm_subst0_up_ren_S, tm_subst_scons_shift; reflexivity. }
    rewrite <- Hsub_br.
    apply ND_Ax; [exact HDel |].
    apply (Ax_D5_Var Intuitionistic G [TyPCPVerifier] [TyW2] [br] 0 TyPCPVerifier TyW2 br v
             Hctx eq_refl eq_refl eq_refl Hbr eq_refl eq_refl eq_refl Hv). }
  set (R := extract_transcript_at cap pi v) in *.
  assert (HR : has_type G R TyW2) by (unfold R; solve_ty).
  pose proof (__pair_cong_nd G Delta TyCoin2 TyW2 _ _ _ _ Hmc HD5v) as Hp_eq.
  assert (Hp_tot : muIPV_nd G Delta
    (FmEq (TyProd TyCoin2 TyW2)
          (TmMap (TyProd (ty_shift TyCoin2) (TyVar 0)) (TmPair c v) [br])
          (TmPair c R)))
    by (eapply ipv_eq_trans; [exact HD5p | exact Hp_eq]).
  assert (Hf_inr : has_type (TyProd TyCoin2 TyW2 :: G) (TmInr TyOne (TyProd TyCoin2 TyW2) (TmVar 0))
                            (TySum TyOne (TyProd TyCoin2 TyW2))) by solve_ty.
  pose proof (ipv_eq_cong G Delta (TyProd TyCoin2 TyW2) (TySum TyOne (TyProd TyCoin2 TyW2)) _ _ _ Hf_inr Hp_tot) as Hinr_eq;
    unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
  assert (HD5_tot : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyCoin2 TyW2))
          (TmMap (FList TyCoin2) (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair c v)) [br])
          (TmInr TyOne (TyProd TyCoin2 TyW2) (TmPair c R))))
    by (eapply ipv_eq_trans; [exact HD5r | exact Hinr_eq]).
  assert (Hf : has_type (TySum TyOne (TyProd TyCoin2 TyW2) :: G) (__et_step pi) TyW2)
    by (exact (__has_type_et_step G pi Hpi)).
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd TyCoin2 TyW2)) TyW2 (__et_step pi) _ _ Hf HD5_tot) as Hcong1.
  set (u_r := TmCons TyTwo (__eval_coin (tm_shift pi) (TmFst (TmVar 0))) (TmSnd (TmVar 0))).
  assert (Hsub_et :
    tm_subst0 (TmInr TyOne (TyProd TyCoin2 TyW2) (TmPair c R)) (__et_step pi) =
    TmCase (TmInr TyOne (TyProd TyCoin2 TyW2) (TmPair c R)) (TmNil TyTwo) u_r).
  { unfold __et_step, u_r, tm_subst0; cbn [tm_subst TmCons].
    rewrite __tm_subst_eval_coin, up_tm_tm_shift.
    change (tm_subst (scons (TmInr TyOne (TyProd TyCoin2 TyW2) (TmPair c R)) TmVar) (tm_shift pi))
      with (tm_subst0 (TmInr TyOne (TyProd TyCoin2 TyW2) (TmPair c R)) (tm_shift pi)).
    rewrite tm_subst0_shift; reflexivity. }
  rewrite Hsub_et in Hcong1.
  assert (Hbeta : muIPV_nd G Delta
    (FmEq TyW2 (TmCase (TmInr TyOne (TyProd TyCoin2 TyW2) (TmPair c R)) (TmNil TyTwo) u_r)
               (tm_subst0 (TmPair c R) u_r))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyCoin2 TyW2) TyW2 (TmPair c R)
             (TmNil TyTwo) u_r eq_refl); [solve_ty | solve_ty | unfold u_r; solve_ty]. }
  assert (Hsub_ur :
    tm_subst0 (TmPair c R) u_r =
    TmCons TyTwo (__eval_coin pi (TmFst (TmPair c R))) (TmSnd (TmPair c R))).
  { unfold u_r, tm_subst0; cbn [tm_subst TmCons].
    rewrite __tm_subst_eval_coin.
    change (tm_subst (scons (TmPair c R) TmVar) (tm_shift pi))
      with (tm_subst0 (TmPair c R) (tm_shift pi)).
    rewrite tm_subst0_shift; reflexivity. }
  rewrite Hsub_ur in Hbeta.
  assert (Hfst_c : muIPV_nd G Delta (FmEq TyCoin2 (TmFst (TmPair c R)) c))
    by (apply ND_Ax; [exact HDel | eapply Ax_D2_Fst; eauto]).
  assert (Hsnd_r : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair c R)) R))
    by (apply ND_Ax; [exact HDel | eapply Ax_D2_Snd; eauto]).
  assert (Hf_ec : has_type (TyCoin2 :: G) (__eval_coin (tm_shift pi) (TmVar 0)) TyTwo) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyCoin2 TyTwo _ _ _ Hf_ec Hfst_c) as Hec_eq.
  assert (Hec_sub : forall w, tm_subst0 w (__eval_coin (tm_shift pi) (TmVar 0)) = __eval_coin pi w).
  { intro w; unfold tm_subst0; rewrite __tm_subst_eval_coin; cbn [tm_subst scons].
    rewrite tm_subst_scons_shift; reflexivity. }
  rewrite !Hec_sub in Hec_eq.
  pose proof (ipv_cons_cong_nd G Delta TyTwo _ _ _ _ Hec_eq Hsnd_r) as Hcons_eq.
  unfold iter_step_cand; fold br.
  eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hcong1 | exact Hbeta] | exact Hcons_eq].
Qed.

Theorem extract_transcript_at_nil :
  fp_prv __fp_ipv [TyN1; TyW2]
    (FmEq TyW2 (extract_transcript_at (TmVar 0) (TmVar 1) (TmNil TyCoin2)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyW2]).
  assert (Hcap : has_type G (TmVar 0) TyN1) by solve_ty.
  assert (Hpi : has_type G (TmVar 1) TyW2) by solve_ty.
  assert (Hv0 : has_type G (TmInl TyOne (TyProd TyCoin2 TyPCPVerifier) TmUnit) (unfold_mu (FList TyCoin2)))
    by solve_ty.
  pose proof (__et_cand_nil_nd G [] TyN1 (TmVar 0) (TmVar 1) (Forall_nil _) Hcap Hpi) as Hcand.
  set (cand := iter_step_cand (FList TyCoin2) TyW2 (TmInl TyOne (TyProd TyCoin2 TyPCPVerifier) TmUnit) (__et_step (TmVar 1)) (TmVar 0)) in *.
  assert (Hf_n : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G [] TyW2 TyN1 _ _ _ Hf_n Hcand) as Hncand; unfold tm_subst0 in Hncand; simpl in Hncand.
  pose proof (norm_ZeroN1_eq_Nil_nd G [] TyTwo eq_refl eq_refl (Forall_nil _)) as H0_nil.
  assert (Hncand_0 : muIPV_nd G [] (FmEq TyN1 (TmNorm cand) (TmNorm TmZeroN1)))
    by (eapply ipv_eq_trans; [exact Hncand | apply ipv_eq_sym; exact H0_nil]).
  assert (H0_le : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm TmZeroN1) (TmNorm (TmVar 0))))
    by (eapply __norm_mono_nd, __zero_sub_nd; [constructor | exact Hcap]).
  assert (Hguard : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 0))))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hncand_0 | exact H0_le]).
  assert (HI1 : muIPV_nd G []
    (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 0)))
           (FmEq TyW2 (extract_transcript_at (TmVar 0) (TmVar 1) (TmNil TyCoin2)) cand)))
    by (apply ND_Ax; [constructor | exact (Ax_I1 Intuitionistic G (FList TyCoin2) TyW2 TyN1 _ (__et_step (TmVar 1)) (TmVar 0) eq_refl eq_refl Hv0 (__has_type_et_step G _ Hpi) Hcap)]).
  eapply ipv_eq_trans; [eapply ND_ImpE; [exact HI1 | exact Hguard] | exact Hcand].
Qed.

Local Lemma __et_cand_le_cons_nd : forall G Delta cap pi c v,
  Forall (wf_fm G) Delta ->
  has_type G cap TyN1 ->
  has_type G pi TyW2 ->
  has_type G c TyCoin2 ->
  has_type G v TyPCPVerifier ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (extract_transcript_at cap pi v)) (TmNorm v)) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (iter_step_cand (FList TyCoin2) TyW2
        (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair c v)) (__et_step pi) cap))
      (TmNorm (TmCons TyCoin2 c v))).
Proof.
  intros G Delta cap pi c v HDel Hcap Hpi Hc Hv Hih.
  pose proof (__et_cand_cons_nd G Delta TyN1 cap pi c v HDel Hcap Hpi Hc Hv) as Hcand.
  set (cand := iter_step_cand (FList TyCoin2) TyW2 (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair c v)) (__et_step pi) cap) in *.
  set (b := __eval_coin pi c) in *.
  set (R := extract_transcript_at cap pi v) in *.
  assert (Hf_n : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyW2 TyN1 _ _ _ Hf_n Hcand) as Hnc1; unfold tm_subst0 in Hnc1; simpl in Hnc1.
  pose proof (norm_Cons_eq_nd G Delta TyTwo b R HDel (__has_type_eval_coin _ _ _ Hpi Hc) (__has_type_extract_transcript_at _ _ _ _ _ Hcap Hpi Hv)) as Hnc2.
  assert (Hnc : muIPV_nd G Delta (FmEq TyN1 (TmNorm cand) (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm b) (TmNorm R)))))))
    by (eapply ipv_eq_trans; [exact Hnc1 | exact Hnc2]).
  assert (Hb_le_c : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm b) (TmNorm c)))
    by (apply __norm_two_le_coin_nd; [exact HDel | unfold b; solve_ty | exact Hc]).
  assert (Hadd_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm b) (TmNorm R)) (TmAdd (TmNorm c) (TmNorm v))))
    by (apply __add_le_mono_nd; [exact Hb_le_c | exact Hih]).
  assert (Hs3_le : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm b) (TmNorm R)))))
                     (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm c) (TmNorm v)))))))
    by (apply __succ_sub_mono, __succ_sub_mono, __succ_sub_mono; exact Hadd_le).
  eapply ipv_sub_eq_r; [apply ipv_eq_sym, norm_Cons_eq_nd; [exact HDel | exact Hc | exact Hv] |].
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc | exact Hs3_le].
Qed.

Local Lemma __et_at_norm_prv :
  muIPV_prv [TyPCPVerifier; TyN1; TyW2]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
           (FmSub TyN1 TyN1 (TmNorm (extract_transcript_at (TmVar 1) (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0)))).
Proof.
  apply (__list_ind_apply [TyN1; TyW2] TyCoin2
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
           (FmSub TyN1 TyN1 (TmNorm (extract_transcript_at (TmVar 1) (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0)))));
    [reflexivity | solve_wf | solve_d0 | |].
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf |].
    set (G0 := [TyN1; TyW2]).
    set (D0 := [FmSub TyN1 TyN1 (TmNorm (TmNil TyCoin2)) (TmVar 0)]).
    assert (HD0 : Forall (wf_fm G0) D0) by solve_del.
    pose proof (ipv_inst2 G0 D0 TyN1 TyW2 (TmVar 0) (TmVar 1) _ HD0 ltac:(solve_ty) ltac:(solve_ty) extract_transcript_at_nil) as Hnil;
      simpl in Hnil.
    assert (Hf_n : has_type (TyW2 :: G0) (TmNorm (TmVar 0)) TyN1) by solve_ty.
    pose proof (ipv_eq_cong G0 D0 TyW2 TyN1 _ _ _ Hf_n Hnil) as Hn1; unfold tm_subst0 in Hn1; simpl in Hn1.
    pose proof (norm_ZeroN1_eq_Nil_nd G0 D0 TyTwo eq_refl eq_refl HD0) as H0_two.
    pose proof (norm_ZeroN1_eq_Nil_nd G0 D0 TyCoin2 eq_refl eq_refl HD0) as H0_coin.
    assert (Hntot : muIPV_nd G0 D0
      (FmEq TyN1 (TmNorm (extract_transcript_at (TmVar 0) (TmVar 1) (TmNil TyCoin2))) (TmNorm (TmNil TyCoin2)))).
    { eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hn1 | apply ipv_eq_sym; exact H0_two] | exact H0_coin]. }
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hntot | apply sub_refl_nd; [reflexivity | exact HD0 | solve_ty]].
  - simpl.
    set (G2 := [TyPCPVerifier; TyCoin2; TyN1; TyW2]).
    set (IH := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))
                     (FmSub TyN1 TyN1 (TmNorm (extract_transcript_at (TmVar 2) (TmVar 3) (TmVar 0))) (TmNorm (TmVar 0)))).
    apply ND_ImpI; [solve_wf |].
    set (D2 := [FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 0))) (TmVar 2); IH]).
    assert (HD2 : Forall (wf_fm G2) D2) by solve_del.
    assert (Hpi : has_type G2 (TmVar 3) TyW2) by solve_ty.
    assert (Hcap : has_type G2 (TmVar 2) TyN1) by solve_ty.
    assert (Hc : has_type G2 (TmVar 1) TyCoin2) by solve_ty.
    assert (Hv : has_type G2 (TmVar 0) TyPCPVerifier) by solve_ty.
    assert (Hle_cons : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 0))) (TmVar 2)))
      by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    assert (Hv_le_cap : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
      by (eapply __sub_trans_nd; [eapply __norm_mono_nd, tl_sub_cons_nd; [exact HD2 | exact Hc | exact Hv] | exact Hle_cons]).
    assert (Hih_v : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (extract_transcript_at (TmVar 2) (TmVar 3) (TmVar 0))) (TmNorm (TmVar 0))))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity] | exact Hv_le_cap]).
    pose proof (__et_cand_le_cons_nd G2 D2 (TmVar 2) (TmVar 3) (TmVar 1) (TmVar 0) HD2 Hcap Hpi Hc Hv Hih_v) as Hcand_le.
    set (cand := iter_step_cand (FList TyCoin2) TyW2 (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair (TmVar 1) (TmVar 0))) (__et_step (TmVar 3)) (TmVar 2)) in *.
    assert (Hguard : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 2)))).
    { eapply __sub_trans_nd; [eapply __sub_trans_nd; [exact Hcand_le | exact Hle_cons] | apply __n_sub_norm_n_nd; [exact HD2 | exact Hcap]]. }
    assert (Hv0 : has_type G2 (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair (TmVar 1) (TmVar 0))) (unfold_mu (FList TyCoin2)))
      by solve_ty.
    assert (HI1 : muIPV_nd G2 D2
      (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 2)))
             (FmEq TyW2 (extract_transcript_at (TmVar 2) (TmVar 3) (TmCons TyCoin2 (TmVar 1) (TmVar 0))) cand)))
      by (apply ND_Ax; [exact HD2 | exact (Ax_I1 Intuitionistic G2 (FList TyCoin2) TyW2 TyN1 _ (__et_step (TmVar 3)) (TmVar 2) eq_refl eq_refl Hv0 (__has_type_et_step G2 _ Hpi) Hcap)]).
    pose proof (ND_ImpE _ _ _ _ _ _ HI1 Hguard) as Hunf.
    assert (Hf_n : has_type (TyW2 :: G2) (TmNorm (TmVar 0)) TyN1) by solve_ty.
    pose proof (ipv_eq_cong G2 D2 TyW2 TyN1 _ _ _ Hf_n Hunf) as Hnunf; unfold tm_subst0 in Hnunf; simpl in Hnunf.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnunf | exact Hcand_le].
Qed.

Theorem extract_transcript_at_cons :
  fp_prv __fp_ipv [TyN1; TyW2; TyCoin2; TyPCPVerifier]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 2) (TmVar 3))) (TmVar 0))
           (FmEq TyW2 (extract_transcript_at (TmVar 0) (TmVar 1) (TmCons TyCoin2 (TmVar 2) (TmVar 3)))
                      (TmCons TyTwo (__eval_coin (TmVar 1) (TmVar 2))
                                    (extract_transcript_at (TmVar 0) (TmVar 1) (TmVar 3))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyW2; TyCoin2; TyPCPVerifier]).
  apply ND_ImpI; [solve_wf |].
  set (D := [FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 2) (TmVar 3))) (TmVar 0)]).
  assert (HD : Forall (wf_fm G) D) by solve_del.
  assert (Hcap : has_type G (TmVar 0) TyN1) by solve_ty.
  assert (Hpi : has_type G (TmVar 1) TyW2) by solve_ty.
  assert (Hc : has_type G (TmVar 2) TyCoin2) by solve_ty.
  assert (Hv : has_type G (TmVar 3) TyPCPVerifier) by solve_ty.
  assert (Hle_cons : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 2) (TmVar 3))) (TmVar 0)))
    by (apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]).
  assert (Hv_le_cap : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 3)) (TmVar 0)))
    by (eapply __sub_trans_nd; [eapply __norm_mono_nd, tl_sub_cons_nd; [exact HD | exact Hc | exact Hv] | exact Hle_cons]).
  pose proof (ipv_inst3 G D TyPCPVerifier TyN1 TyW2 (TmVar 3) (TmVar 0) (TmVar 1) _ HD Hv Hcap Hpi __et_at_norm_prv) as Hnorm_imp;
    simpl in Hnorm_imp.
  pose proof (ND_ImpE _ _ _ _ _ _ Hnorm_imp Hv_le_cap) as Hih_v.
  pose proof (__et_cand_le_cons_nd G D (TmVar 0) (TmVar 1) (TmVar 2) (TmVar 3) HD Hcap Hpi Hc Hv Hih_v) as Hcand_le.
  set (cand := iter_step_cand (FList TyCoin2) TyW2 (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair (TmVar 2) (TmVar 3))) (__et_step (TmVar 1)) (TmVar 0)) in *.
  assert (Hguard : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 0)))).
  { eapply __sub_trans_nd; [eapply __sub_trans_nd; [exact Hcand_le | exact Hle_cons] | apply __n_sub_norm_n_nd; [exact HD | exact Hcap]]. }
  assert (Hv0 : has_type G (TmInr TyOne (TyProd TyCoin2 TyPCPVerifier) (TmPair (TmVar 2) (TmVar 3))) (unfold_mu (FList TyCoin2)))
    by solve_ty.
  assert (HI1 : muIPV_nd G D
    (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 0)))
           (FmEq TyW2 (extract_transcript_at (TmVar 0) (TmVar 1) (TmCons TyCoin2 (TmVar 2) (TmVar 3))) cand)))
    by (apply ND_Ax; [exact HD | exact (Ax_I1 Intuitionistic G (FList TyCoin2) TyW2 TyN1 _ (__et_step (TmVar 1)) (TmVar 0) eq_refl eq_refl Hv0 (__has_type_et_step G _ Hpi) Hcap)]).
  eapply ipv_eq_trans;
    [eapply ND_ImpE; [exact HI1 | exact Hguard] | eapply __et_cand_cons_nd; eauto].
Qed.

Local Lemma __et_two_caps_prv :
  muIPV_prv [TyPCPVerifier; TyN1; TyN1; TyW2]
    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
                  (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
           (FmEq TyW2 (extract_transcript_at (TmVar 1) (TmVar 3) (TmVar 0))
                      (extract_transcript_at (TmVar 2) (TmVar 3) (TmVar 0)))).
Proof.
  apply (__list_ind_apply [TyN1; TyN1; TyW2] TyCoin2
    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
                  (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
           (FmEq TyW2 (extract_transcript_at (TmVar 1) (TmVar 3) (TmVar 0))
                      (extract_transcript_at (TmVar 2) (TmVar 3) (TmVar 0)))));
    [reflexivity | solve_wf | solve_d0 | |].
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf |].
    set (G0 := [TyN1; TyN1; TyW2]).
    set (D0 := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyCoin2)) (TmVar 0))
                      (FmSub TyN1 TyN1 (TmNorm (TmNil TyCoin2)) (TmVar 1))]).
    assert (HD0 : Forall (wf_fm G0) D0) by solve_del.
    pose proof (ipv_inst2 G0 D0 TyN1 TyW2 (TmVar 0) (TmVar 2) _ HD0 ltac:(solve_ty) ltac:(solve_ty) extract_transcript_at_nil) as H1; simpl in H1.
    pose proof (ipv_inst2 G0 D0 TyN1 TyW2 (TmVar 1) (TmVar 2) _ HD0 ltac:(solve_ty) ltac:(solve_ty) extract_transcript_at_nil) as H2; simpl in H2.
    eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; exact H2].
  - simpl.
    set (G2 := [TyPCPVerifier; TyCoin2; TyN1; TyN1; TyW2]).
    set (IH := FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))
                            (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 3)))
                     (FmEq TyW2 (extract_transcript_at (TmVar 2) (TmVar 4) (TmVar 0))
                                (extract_transcript_at (TmVar 3) (TmVar 4) (TmVar 0)))).
    set (Ac := FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 0))) (TmVar 2))
                     (FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 0))) (TmVar 3))).
    apply ND_ImpI; [solve_wf |].
    set (D2 := [Ac; IH]).
    assert (HD2 : Forall (wf_fm G2) D2) by solve_del.
    assert (HAc : muIPV_nd G2 D2 Ac) by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    pose proof (ND_AndE1 _ _ _ _ _ _ HAc) as Hc1.
    pose proof (ND_AndE2 _ _ _ _ _ _ HAc) as Hc2.
    assert (Htl : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 0)))))
      by (eapply __norm_mono_nd, tl_sub_cons_nd; [exact HD2 | solve_ty | solve_ty]).
    assert (Hv1 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
      by (eapply __sub_trans_nd; [exact Htl | exact Hc1]).
    assert (Hv2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 3)))
      by (eapply __sub_trans_nd; [exact Htl | exact Hc2]).
    assert (Heq_v : muIPV_nd G2 D2
      (FmEq TyW2 (extract_transcript_at (TmVar 2) (TmVar 4) (TmVar 0))
                 (extract_transcript_at (TmVar 3) (TmVar 4) (TmVar 0)))).
    { eapply ND_ImpE;
        [apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity] | apply ND_AndI; [exact Hv1 | exact Hv2]]. }
    pose proof (__ipv_inst4 G2 D2 TyN1 TyW2 TyCoin2 TyPCPVerifier (TmVar 2) (TmVar 4) (TmVar 1) (TmVar 0) _ HD2 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) extract_transcript_at_cons) as Hu1; simpl in Hu1.
    pose proof (__ipv_inst4 G2 D2 TyN1 TyW2 TyCoin2 TyPCPVerifier (TmVar 3) (TmVar 4) (TmVar 1) (TmVar 0) _ HD2 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) extract_transcript_at_cons) as Hu2; simpl in Hu2.
    pose proof (ipv_cons_cong_nd G2 D2 TyTwo (__eval_coin (TmVar 4) (TmVar 1)) (__eval_coin (TmVar 4) (TmVar 1)) _ _
                  (ND_EqI _ _ G2 D2 TyTwo (__eval_coin (TmVar 4) (TmVar 1)) HD2 ltac:(solve_ty)) Heq_v) as Hcons_eq.
    eapply ipv_eq_trans;
      [ eapply ipv_eq_trans; [eapply ND_ImpE; [exact Hu1 | exact Hc1] | exact Hcons_eq]
      | apply ipv_eq_sym; eapply ND_ImpE; [exact Hu2 | exact Hc2] ].
Qed.

Local Lemma __extract_transcript_nil_nd : forall G Delta pi,
  Forall (wf_fm G) Delta ->
  has_type G pi TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (extract_transcript pi (TmNil TyCoin2)) (TmNil TyTwo)).
Proof.
  intros G Delta pi HDel Hpi.
  pose proof (ipv_inst2 G Delta TyN1 TyW2 (TmNorm (TmNil TyCoin2)) pi _ HDel ltac:(solve_ty) Hpi extract_transcript_at_nil) as H;
    unfold extract_transcript; cbn [fm_subst] in H.
  rewrite !__tm_subst_extract_transcript_at in H; simpl in H; exact H.
Qed.

Local Lemma __extract_transcript_cons_nd : forall G Delta pi c v,
  Forall (wf_fm G) Delta ->
  has_type G pi TyW2 ->
  has_type G c TyCoin2 ->
  has_type G v TyPCPVerifier ->
  muIPV_nd G Delta
    (FmEq TyW2 (extract_transcript pi (TmCons TyCoin2 c v))
               (TmCons TyTwo (__eval_coin pi c) (extract_transcript pi v))).
Proof.
  intros G Delta pi c v HDel Hpi Hc Hv.
  set (cap1 := TmNorm (TmCons TyCoin2 c v)).
  set (cap2 := TmNorm v).
  assert (Hsub_norm : forall sub x, tm_subst sub (TmNorm x) = TmNorm (tm_subst sub x))
    by (intros; reflexivity).
  assert (Hsub_cons : forall sub s a b, tm_subst sub (TmCons s a b) = TmCons s (tm_subst sub a) (tm_subst sub b))
    by (intros; reflexivity).
  pose proof (__ipv_inst4 G Delta TyN1 TyW2 TyCoin2 TyPCPVerifier cap1 pi c v _ HDel ltac:(solve_ty) Hpi Hc Hv extract_transcript_at_cons) as Hu;
    cbn [fm_subst] in Hu.
  rewrite Hsub_norm, !Hsub_cons, !__tm_subst_extract_transcript_at, !Hsub_cons, !__tm_subst_eval_coin in Hu.
  change (tm_subst (scons cap1 (scons pi (scons c (scons v TmVar)))) (TmVar 0)) with cap1 in Hu.
  change (tm_subst (scons cap1 (scons pi (scons c (scons v TmVar)))) (TmVar 1)) with pi in Hu.
  change (tm_subst (scons cap1 (scons pi (scons c (scons v TmVar)))) (TmVar 2)) with c in Hu.
  change (tm_subst (scons cap1 (scons pi (scons c (scons v TmVar)))) (TmVar 3)) with v in Hu.
  assert (Hunf : muIPV_nd G Delta
    (FmEq TyW2 (extract_transcript pi (TmCons TyCoin2 c v))
               (TmCons TyTwo (__eval_coin pi c) (extract_transcript_at cap1 pi v))))
    by (eapply ND_ImpE; [exact Hu | apply sub_refl_nd; [reflexivity | exact HDel | solve_ty]]).
  pose proof (__ipv_inst4 G Delta TyPCPVerifier TyN1 TyN1 TyW2 v cap1 cap2 pi _ HDel Hv ltac:(solve_ty) ltac:(solve_ty) Hpi __et_two_caps_prv) as H2c;
    cbn [fm_subst] in H2c.
  rewrite !Hsub_norm, !__tm_subst_extract_transcript_at in H2c.
  change (tm_subst (scons v (scons cap1 (scons cap2 (scons pi TmVar)))) (TmVar 0)) with v in H2c.
  change (tm_subst (scons v (scons cap1 (scons cap2 (scons pi TmVar)))) (TmVar 1)) with cap1 in H2c.
  change (tm_subst (scons v (scons cap1 (scons cap2 (scons pi TmVar)))) (TmVar 2)) with cap2 in H2c.
  change (tm_subst (scons v (scons cap1 (scons cap2 (scons pi TmVar)))) (TmVar 3)) with pi in H2c.
  assert (Heq_c : muIPV_nd G Delta (FmEq TyW2 (extract_transcript_at cap1 pi v) (extract_transcript pi v))).
  { eapply ND_ImpE; [exact H2c | apply ND_AndI].
    - eapply __norm_mono_nd, tl_sub_cons_nd; [exact HDel | exact Hc | exact Hv].
    - apply sub_refl_nd; [reflexivity | exact HDel | solve_ty]. }
  pose proof (ipv_cons_cong_nd G Delta TyTwo (__eval_coin pi c) (__eval_coin pi c) _ _
                (ND_EqI _ _ G Delta TyTwo (__eval_coin pi c) HDel ltac:(solve_ty)) Heq_c) as Hcons_eq.
  eapply ipv_eq_trans; [exact Hunf | exact Hcons_eq].
Qed.

(* ========================================================================= *)
(* Unfolding check_transcript, w2_len, and count_tt                          *)
(* ========================================================================= *)

Theorem check_transcript_nil :
  fp_prv __fp_ipv []
    (FmEq TyTwo (check_transcript (TmNil TyTwo)) TmTT).
Proof.
  apply ipv_to_prv.
  set (br := TmIter (FList TyTwo) TyTwo (TmVar 0) __check_transcript_step TmTT).
  assert (Hbr : has_type_branches [] [TyW2] [TyTwo] [br])
    by (apply TB_Cons; [unfold br; eapply T_Iter; [reflexivity | solve_ty | apply __has_type_check_step; reflexivity | solve_ty] | apply TB_Nil]).
  assert (HD5 : muIPV_nd [] []
    (FmEq (TySum TyOne (TyProd TyTwo TyTwo))
          (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [br])
          (TmInl TyOne (TyProd TyTwo TyTwo) (TmMap TyOne TmUnit [br]))))
    by (apply ND_Ax; [constructor | apply (Ax_D5_SumL Intuitionistic [] TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyTwo] [br] TmUnit eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hbr); solve_ty]).
  assert (Hmap1 : has_type [] (TmMap TyOne TmUnit [br]) TyOne)
    by (change TyOne with (ty_inst [TyTwo] TyOne) at 2;
        apply (T_Map [] TyOne [TyW2] [TyTwo] TmUnit [br] eq_refl eq_refl eq_refl eq_refl eq_refl (T_Unit [] eq_refl) Hbr)).
  pose proof (ipv_eq_cong [] [] (TySum TyOne (TyProd TyTwo TyTwo)) TyTwo __check_transcript_step _ _
                (__has_type_check_step [] eq_refl) HD5) as Hcong.
  assert (Hbeta : muIPV_nd [] []
    (FmEq TyTwo (tm_subst0 (TmInl TyOne (TyProd TyTwo TyTwo) (TmMap TyOne TmUnit [br])) __check_transcript_step) TmTT)).
  { apply ND_Ax; [constructor |].
    apply (Ax_D3_BetaL Intuitionistic [] TyOne (TyProd TyTwo TyTwo) TyTwo (TmMap TyOne TmUnit [br])
             TmTT (__band (TmFst (TmVar 0)) (TmSnd (TmVar 0))) eq_refl Hmap1); solve_ty. }
  assert (Hcand : muIPV_nd [] []
    (FmEq TyTwo (iter_step_cand (FList TyTwo) TyTwo (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) __check_transcript_step TmTT) TmTT))
    by (unfold iter_step_cand; fold br; eapply ipv_eq_trans; [exact Hcong | exact Hbeta]).
  set (cand := iter_step_cand (FList TyTwo) TyTwo (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) __check_transcript_step TmTT) in *.
  assert (Hv0 : has_type [] (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) (unfold_mu (FList TyTwo))) by solve_ty.
  assert (Hcand_ty : has_type [] cand TyTwo)
    by (eapply has_type_iter_step_cand; [reflexivity | reflexivity | exact Hv0 | apply __has_type_check_step; reflexivity | solve_ty]).
  assert (HI1 : muIPV_nd [] []
    (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm TmTT))
           (FmEq TyTwo (check_transcript (TmNil TyTwo)) cand)))
    by (apply ND_Ax; [constructor | exact (Ax_I1 Intuitionistic [] (FList TyTwo) TyTwo TyTwo _ __check_transcript_step TmTT eq_refl eq_refl Hv0 (__has_type_check_step [] eq_refl) (__has_type_TT [] eq_refl))]).
  eapply ipv_eq_trans;
    [eapply ND_ImpE; [exact HI1 | apply __norm_two_le_TT_nd; [constructor | exact Hcand_ty]] | exact Hcand].
Qed.

Theorem check_transcript_cons :
  fp_prv __fp_ipv [TyTwo; TyW2]
    (FmEq TyTwo (check_transcript (TmCons TyTwo (TmVar 0) (TmVar 1)))
                (__band (TmVar 0) (check_transcript (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyTwo; TyW2]).
  assert (Hb : has_type G (TmVar 0) TyTwo) by solve_ty.
  assert (Hw : has_type G (TmVar 1) TyW2) by solve_ty.
  set (br := TmIter (FList TyTwo) TyTwo (TmVar 0) __check_transcript_step TmTT).
  assert (Hbr : has_type_branches G [TyW2] [TyTwo] [br])
    by (apply TB_Cons; [unfold br; eapply T_Iter; [reflexivity | solve_ty | apply __has_type_check_step; reflexivity | solve_ty] | apply TB_Nil]).
  assert (HD5r : muIPV_nd G []
    (FmEq (TySum TyOne (TyProd TyTwo TyTwo))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1))) [br])
          (TmInr TyOne (TyProd TyTwo TyTwo)
                 (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [br]))))
    by (apply ND_Ax; [constructor | apply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyTwo] [br] (TmPair (TmVar 0) (TmVar 1)) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hbr); solve_ty]).
  assert (HD5p : muIPV_nd G []
    (FmEq (TyProd TyTwo TyTwo)
          (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [br])
          (TmPair (TmMap TyTwo (TmVar 0) [br]) (TmMap (TyVar 0) (TmVar 1) [br]))))
    by (apply ND_Ax; [constructor | apply (Ax_D5_Prod Intuitionistic G (ty_shift TyTwo) (TyVar 0) [TyW2] [TyTwo] [br] (TmVar 0) (TmVar 1) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hbr Hb Hw)]).
  pose proof (map_TyTwo_id_nd G [] TyW2 TyTwo br (TmVar 0) eq_refl eq_refl (Forall_nil _) Hbr Hb) as Hmb.
  assert (HD5v : muIPV_nd G [] (FmEq TyTwo (TmMap (TyVar 0) (TmVar 1) [br]) (check_transcript (TmVar 1)))).
  { change (check_transcript (TmVar 1)) with (tm_subst0 (TmVar 1) br).
    apply ND_Ax; [constructor | apply (Ax_D5_Var Intuitionistic G [TyW2] [TyTwo] [br] 0 TyW2 TyTwo br (TmVar 1) eq_refl eq_refl eq_refl eq_refl Hbr eq_refl eq_refl eq_refl Hw)]. }
  set (R := check_transcript (TmVar 1)) in *.
  assert (HR : has_type G R TyTwo) by (unfold R; solve_ty).
  pose proof (__pair_cong_nd G [] TyTwo TyTwo _ _ _ _ Hmb HD5v) as Hp_eq.
  assert (Hp_tot : muIPV_nd G []
    (FmEq (TyProd TyTwo TyTwo)
          (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1)) [br])
          (TmPair (TmVar 0) R)))
    by (eapply ipv_eq_trans; [exact HD5p | exact Hp_eq]).
  assert (Hf_inr : has_type (TyProd TyTwo TyTwo :: G) (TmInr TyOne (TyProd TyTwo TyTwo) (TmVar 0))
                            (TySum TyOne (TyProd TyTwo TyTwo))) by solve_ty.
  pose proof (ipv_eq_cong G [] (TyProd TyTwo TyTwo) (TySum TyOne (TyProd TyTwo TyTwo)) _ _ _ Hf_inr Hp_tot) as Hinr_eq;
    unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
  assert (HD5_tot : muIPV_nd G []
    (FmEq (TySum TyOne (TyProd TyTwo TyTwo))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1))) [br])
          (TmInr TyOne (TyProd TyTwo TyTwo) (TmPair (TmVar 0) R))))
    by (eapply ipv_eq_trans; [exact HD5r | exact Hinr_eq]).
  pose proof (ipv_eq_cong G [] (TySum TyOne (TyProd TyTwo TyTwo)) TyTwo __check_transcript_step _ _
                (__has_type_check_step G eq_refl) HD5_tot) as Hcong1.
  assert (Hbeta : muIPV_nd G []
    (FmEq TyTwo (tm_subst0 (TmInr TyOne (TyProd TyTwo TyTwo) (TmPair (TmVar 0) R)) __check_transcript_step)
                (__band (TmFst (TmPair (TmVar 0) R)) (TmSnd (TmPair (TmVar 0) R))))).
  { change (__band (TmFst (TmPair (TmVar 0) R)) (TmSnd (TmPair (TmVar 0) R)))
      with (tm_subst0 (TmPair (TmVar 0) R) (__band (TmFst (TmVar 0)) (TmSnd (TmVar 0)))).
    apply ND_Ax; [constructor |].
    apply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyTwo TyTwo) TyTwo (TmPair (TmVar 0) R)
             TmTT (__band (TmFst (TmVar 0)) (TmSnd (TmVar 0))) eq_refl); solve_ty. }
  assert (Hfst_b : muIPV_nd G [] (FmEq TyTwo (TmFst (TmPair (TmVar 0) R)) (TmVar 0)))
    by (apply ND_Ax; [constructor | eapply Ax_D2_Fst; eauto]).
  assert (Hsnd_r : muIPV_nd G [] (FmEq TyTwo (TmSnd (TmPair (TmVar 0) R)) R))
    by (apply ND_Ax; [constructor | eapply Ax_D2_Snd; eauto]).
  assert (Hf_b1 : has_type (TyTwo :: G) (__band (TmVar 0) (tm_shift (TmSnd (TmPair (TmVar 0) R)))) TyTwo)
    by solve_ty.
  pose proof (ipv_eq_cong G [] TyTwo TyTwo _ _ _ Hf_b1 Hfst_b) as Hb1_eq.
  assert (Hsub_b1 : forall x, tm_subst0 x (__band (TmVar 0) (tm_shift (TmSnd (TmPair (TmVar 0) R)))) =
                              __band x (TmSnd (TmPair (TmVar 0) R))).
  { intro x; unfold __band, tm_subst0; cbn [tm_subst scons].
    rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
  rewrite !Hsub_b1 in Hb1_eq.
  assert (Hf_b2 : has_type (TyTwo :: G) (__band (TmVar 1) (TmVar 0)) TyTwo) by solve_ty.
  pose proof (ipv_eq_cong G [] TyTwo TyTwo _ _ _ Hf_b2 Hsnd_r) as Hb2_eq;
    unfold tm_subst0 in Hb2_eq; simpl in Hb2_eq.
  assert (Hcand : muIPV_nd G []
    (FmEq TyTwo (iter_step_cand (FList TyTwo) TyTwo (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1))) __check_transcript_step TmTT)
                (__band (TmVar 0) R))).
  { unfold iter_step_cand; fold br.
    eapply ipv_eq_trans; [eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hcong1 | exact Hbeta] | exact Hb1_eq] | exact Hb2_eq]. }
  set (cand := iter_step_cand (FList TyTwo) TyTwo (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1))) __check_transcript_step TmTT) in *.
  assert (Hv0 : has_type G (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1))) (unfold_mu (FList TyTwo)))
    by solve_ty.
  assert (Hcand_ty : has_type G cand TyTwo)
    by (eapply has_type_iter_step_cand; [reflexivity | reflexivity | exact Hv0 | apply __has_type_check_step; reflexivity | solve_ty]).
  assert (HI1 : muIPV_nd G []
    (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm TmTT))
           (FmEq TyTwo (check_transcript (TmCons TyTwo (TmVar 0) (TmVar 1))) cand)))
    by (apply ND_Ax; [constructor | exact (Ax_I1 Intuitionistic G (FList TyTwo) TyTwo TyTwo _ __check_transcript_step TmTT eq_refl eq_refl Hv0 (__has_type_check_step G eq_refl) (__has_type_TT G eq_refl))]).
  eapply ipv_eq_trans;
    [eapply ND_ImpE; [exact HI1 | apply __norm_two_le_TT_nd; [constructor | exact Hcand_ty]] | exact Hcand].
Qed.

Theorem w2_len_nil :
  fp_prv __fp_ipv []
    (FmEq TyN1 (w2_len (TmNil TyTwo)) TmZeroN1).
Proof.
  exact (list_len_nil_prv TyTwo eq_refl).
Qed.

Theorem w2_len_cons :
  fp_prv __fp_ipv [TyTwo; TyW2]
    (FmEq TyN1 (w2_len (TmCons TyTwo (TmVar 0) (TmVar 1)))
               (TmSucc (w2_len (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  apply list_len_cons_nd; [constructor | solve_ty | solve_ty].
Qed.

Local Lemma __count_tt_cand_nil_nd : forall G Delta rho_b b,
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  muIPV_nd G Delta
    (FmEq TyN1
      (iter_step_cand (FList TyTwo) TyN1
        (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) __count_tt_step b)
      TmZeroN1).
Proof.
  intros G Delta rho_b b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  set (br := TmIter (FList TyTwo) TyN1 (TmVar 0) __count_tt_step (tm_shift b)).
  assert (Hbr : has_type_branches G [TyW2] [TyN1] [br])
    by (apply TB_Cons; [unfold br; eapply T_Iter; [reflexivity | solve_ty | apply __has_type_count_tt_step; solve_ctx | eapply has_type_weaken; eauto] | apply TB_Nil]).
  assert (HD5 : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyN1))
          (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [br])
          (TmInl TyOne (TyProd TyTwo TyN1) (TmMap TyOne TmUnit [br]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyN1] [br] TmUnit Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr (T_Unit G Hctx))]).
  assert (Hmap1 : has_type G (TmMap TyOne TmUnit [br]) TyOne)
    by (change TyOne with (ty_inst [TyN1] TyOne) at 2;
        apply (T_Map G TyOne [TyW2] [TyN1] TmUnit [br] Hctx eq_refl eq_refl eq_refl eq_refl (T_Unit G Hctx) Hbr)).
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd TyTwo TyN1)) TyN1 __count_tt_step _ _
                (__has_type_count_tt_step G Hctx) HD5) as Hcong.
  assert (Hbeta : muIPV_nd G Delta
    (FmEq TyN1 (tm_subst0 (TmInl TyOne (TyProd TyTwo TyN1) (TmMap TyOne TmUnit [br])) __count_tt_step)
               TmZeroN1)).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyTwo TyN1) TyN1 (TmMap TyOne TmUnit [br])
             TmZeroN1 (TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmSucc (TmSnd (TmVar 1))))
             eq_refl Hmap1); solve_ty. }
  unfold iter_step_cand; change (tm_ren (up_ren S) __count_tt_step) with __count_tt_step; fold br.
  eapply ipv_eq_trans; [exact Hcong | exact Hbeta].
Qed.

Local Lemma __case_two_ff_nd : forall G Delta rho (u v : tm),
  Forall (wf_fm G) Delta ->
  has_type (TyOne :: G) u rho ->
  has_type (TyOne :: G) v rho ->
  muIPV_nd G Delta (FmEq rho (TmCase TmFF u v) (tm_subst0 TmUnit u)).
Proof.
  intros G Delta rho u v HDel Hu Hv.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx1; unfold wf_ctx in Hctx1; simpl in Hctx1.
  apply ND_Ax; [exact HDel | apply (Ax_D3_BetaL Intuitionistic G TyOne TyOne rho TmUnit u v eq_refl (T_Unit G Hctx1) Hu Hv)].
Qed.

Local Lemma __case_two_tt_nd : forall G Delta rho (u v : tm),
  Forall (wf_fm G) Delta ->
  has_type (TyOne :: G) u rho ->
  has_type (TyOne :: G) v rho ->
  muIPV_nd G Delta (FmEq rho (TmCase TmTT u v) (tm_subst0 TmUnit v)).
Proof.
  intros G Delta rho u v HDel Hu Hv.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx1; unfold wf_ctx in Hctx1; simpl in Hctx1.
  apply ND_Ax; [exact HDel | apply (Ax_D3_BetaR Intuitionistic G TyOne TyOne rho TmUnit u v eq_refl (T_Unit G Hctx1) Hu Hv)].
Qed.

Local Lemma __count_tt_cand_cons_nd : forall G Delta rho_b b a w,
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  has_type G a TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyN1
      (iter_step_cand (FList TyTwo) TyN1
        (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) __count_tt_step b)
      (TmCase a (tm_shift (__count_tt_B b w)) (TmSucc (tm_shift (__count_tt_B b w))))).
Proof.
  intros G Delta rho_b b a w HDel Hb Ha Hw.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  set (br := TmIter (FList TyTwo) TyN1 (TmVar 0) __count_tt_step (tm_shift b)).
  assert (Hbr : has_type_branches G [TyW2] [TyN1] [br])
    by (apply TB_Cons; [unfold br; eapply T_Iter; [reflexivity | solve_ty | apply __has_type_count_tt_step; solve_ctx | eapply has_type_weaken; eauto] | apply TB_Nil]).
  assert (HD5r : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyN1))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) [br])
          (TmInr TyOne (TyProd TyTwo TyN1)
                 (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair a w) [br]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyN1] [br] (TmPair a w) Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr); solve_ty]).
  assert (HD5p : muIPV_nd G Delta
    (FmEq (TyProd TyTwo TyN1)
          (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair a w) [br])
          (TmPair (TmMap TyTwo a [br]) (TmMap (TyVar 0) w [br]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_Prod Intuitionistic G (ty_shift TyTwo) (TyVar 0) [TyW2] [TyN1] [br] a w Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr Ha Hw)]).
  pose proof (map_TyTwo_id_nd G Delta TyW2 TyN1 br a eq_refl eq_refl HDel Hbr Ha) as Hma.
  assert (HD5v : muIPV_nd G Delta (FmEq TyN1 (TmMap (TyVar 0) w [br]) (__count_tt_B b w))).
  { assert (Hsub_br : tm_subst0 w br = __count_tt_B b w)
      by (unfold br, __count_tt_B, tm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
    rewrite <- Hsub_br.
    apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G [TyW2] [TyN1] [br] 0 TyW2 TyN1 br w Hctx eq_refl eq_refl eq_refl Hbr eq_refl eq_refl eq_refl Hw)]. }
  set (R := __count_tt_B b w) in *.
  assert (HR : has_type G R TyN1) by (unfold R; eapply __has_type_count_tt_B; eauto).
  pose proof (__pair_cong_nd G Delta TyTwo TyN1 _ _ _ _ Hma HD5v) as Hp_eq.
  assert (Hp_tot : muIPV_nd G Delta
    (FmEq (TyProd TyTwo TyN1)
          (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair a w) [br])
          (TmPair a R)))
    by (eapply ipv_eq_trans; [exact HD5p | exact Hp_eq]).
  assert (Hf_inr : has_type (TyProd TyTwo TyN1 :: G) (TmInr TyOne (TyProd TyTwo TyN1) (TmVar 0))
                            (TySum TyOne (TyProd TyTwo TyN1))) by solve_ty.
  pose proof (ipv_eq_cong G Delta (TyProd TyTwo TyN1) (TySum TyOne (TyProd TyTwo TyN1)) _ _ _ Hf_inr Hp_tot) as Hinr_eq;
    unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
  assert (HD5_tot : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyN1))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) [br])
          (TmInr TyOne (TyProd TyTwo TyN1) (TmPair a R))))
    by (eapply ipv_eq_trans; [exact HD5r | exact Hinr_eq]).
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd TyTwo TyN1)) TyN1 __count_tt_step _ _
                (__has_type_count_tt_step G Hctx) HD5_tot) as Hcong1.
  assert (Hbeta : muIPV_nd G Delta
    (FmEq TyN1 (tm_subst0 (TmInr TyOne (TyProd TyTwo TyN1) (TmPair a R)) __count_tt_step)
               (TmCase (TmFst (TmPair a R))
                 (TmSnd (TmPair (tm_shift a) (tm_shift R)))
                 (TmSucc (TmSnd (TmPair (tm_shift a) (tm_shift R))))))).
  { change (TmCase (TmFst (TmPair a R))
              (TmSnd (TmPair (tm_shift a) (tm_shift R)))
              (TmSucc (TmSnd (TmPair (tm_shift a) (tm_shift R)))))
      with (tm_subst0 (TmPair a R) (TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmSucc (TmSnd (TmVar 1))))).
    apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyTwo TyN1) TyN1 (TmPair a R)
             TmZeroN1 (TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmSucc (TmSnd (TmVar 1))))
             eq_refl); solve_ty. }
  assert (Hfst_a : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair a R)) a))
    by (apply ND_Ax; [exact HDel | eapply Ax_D2_Fst; eauto]).
  assert (Hsnd_r : muIPV_nd G Delta (FmEq TyN1 (TmSnd (TmPair a R)) R))
    by (apply ND_Ax; [exact HDel | eapply Ax_D2_Snd; eauto]).
  set (L_mid := TmCase (TmFst (TmPair a R))
                  (TmSnd (TmPair (tm_shift a) (tm_shift R)))
                  (TmSucc (TmSnd (TmPair (tm_shift a) (tm_shift R))))).
  set (R_goal := TmCase a (tm_shift R) (TmSucc (tm_shift R))).
  assert (Hmid_eq : muIPV_nd G Delta (FmEq TyN1 L_mid R_goal)).
  { assert (Hf_l : has_type (TyTwo :: G)
      (TmCase (TmVar 0)
        (tm_shift (TmSnd (TmPair (tm_shift a) (tm_shift R))))
        (TmSucc (tm_shift (TmSnd (TmPair (tm_shift a) (tm_shift R)))))) TyN1) by solve_ty.
    assert (Hf_r : has_type (TyTwo :: G)
      (TmCase (TmVar 0)
        (tm_shift (tm_shift R))
        (TmSucc (tm_shift (tm_shift R)))) TyN1) by solve_ty.
    assert (Hsub_l : forall x,
      tm_subst0 x (TmCase (TmVar 0)
        (tm_shift (TmSnd (TmPair (tm_shift a) (tm_shift R))))
        (TmSucc (tm_shift (TmSnd (TmPair (tm_shift a) (tm_shift R)))))) =
      TmCase x
        (TmSnd (TmPair (tm_shift a) (tm_shift R)))
        (TmSucc (TmSnd (TmPair (tm_shift a) (tm_shift R))))).
    { intro x; unfold tm_subst0; cbn [tm_subst scons TmSucc].
      rewrite !up_tm_tm_shift; cbn [tm_subst]; rewrite !tm_subst_scons_shift; reflexivity. }
    assert (Hsub_r : forall x,
      tm_subst0 x (TmCase (TmVar 0) (tm_shift (tm_shift R)) (TmSucc (tm_shift (tm_shift R)))) =
      TmCase x (tm_shift R) (TmSucc (tm_shift R))).
    { intro x; unfold tm_subst0; cbn [tm_subst scons TmSucc].
      rewrite !up_tm_tm_shift, !tm_subst_scons_shift; reflexivity. }
    pose proof (ipv_eq_cong G Delta TyTwo TyN1 _ _ _ Hf_l Hfst_a) as Hla; rewrite !Hsub_l in Hla.
    eapply ipv_eq_trans; [exact Hla |].
    eapply ND_OrE; [exact (__two_exhaust_nd G Delta a HDel Ha) | |].
    - set (D1 := FmEq TyTwo a TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
      assert (Heqa : muIPV_nd G D1 (FmEq TyTwo a TmFF))
        by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
      pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ _ _ Hf_l Heqa) as Hl1; rewrite !Hsub_l in Hl1.
      pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ _ _ Hf_r Heqa) as Hr1; rewrite !Hsub_r in Hr1.
      pose proof (__case_two_ff_nd G D1 TyN1
                    (TmSnd (TmPair (tm_shift a) (tm_shift R)))
                    (TmSucc (TmSnd (TmPair (tm_shift a) (tm_shift R))))
                    HD1 ltac:(solve_ty) ltac:(solve_ty)) as Hl2.
      change (tm_subst0 TmUnit (TmSnd (TmPair (tm_shift a) (tm_shift R))))
        with (TmSnd (TmPair (tm_subst0 TmUnit (tm_shift a)) (tm_subst0 TmUnit (tm_shift R)))) in Hl2.
      rewrite !tm_subst0_shift in Hl2.
      pose proof (__case_two_ff_nd G D1 TyN1 (tm_shift R) (TmSucc (tm_shift R))
                    HD1 ltac:(solve_ty) ltac:(solve_ty)) as Hr2.
      rewrite tm_subst0_shift in Hr2.
      eapply ipv_eq_trans;
        [ eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hl1 | exact Hl2] | apply ipv_weaken1; [solve_wf | exact Hsnd_r]]
        | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hr1 | exact Hr2] ].
    - set (D1 := FmEq TyTwo a TmTT :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
      assert (Heqa : muIPV_nd G D1 (FmEq TyTwo a TmTT))
        by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
      pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ _ _ Hf_l Heqa) as Hl1; rewrite !Hsub_l in Hl1.
      pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ _ _ Hf_r Heqa) as Hr1; rewrite !Hsub_r in Hr1.
      pose proof (__case_two_tt_nd G D1 TyN1
                    (TmSnd (TmPair (tm_shift a) (tm_shift R)))
                    (TmSucc (TmSnd (TmPair (tm_shift a) (tm_shift R))))
                    HD1 ltac:(solve_ty) ltac:(solve_ty)) as Hl2.
      change (tm_subst0 TmUnit (TmSucc (TmSnd (TmPair (tm_shift a) (tm_shift R)))))
        with (TmSucc (TmSnd (TmPair (tm_subst0 TmUnit (tm_shift a)) (tm_subst0 TmUnit (tm_shift R))))) in Hl2.
      rewrite !tm_subst0_shift in Hl2.
      pose proof (__case_two_tt_nd G D1 TyN1 (tm_shift R) (TmSucc (tm_shift R))
                    HD1 ltac:(solve_ty) ltac:(solve_ty)) as Hr2.
      change (tm_subst0 TmUnit (TmSucc (tm_shift R)))
        with (TmSucc (tm_subst0 TmUnit (tm_shift R))) in Hr2.
      rewrite tm_subst0_shift in Hr2.
      assert (Hf_s : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1) by solve_ty.
      pose proof (ipv_eq_cong G D1 TyN1 TyN1 _ _ _ Hf_s (ipv_weaken1 G Delta (FmEq TyTwo a TmTT) _ ltac:(solve_wf) Hsnd_r)) as Hsnd_s;
        unfold tm_subst0 in Hsnd_s; simpl in Hsnd_s.
      eapply ipv_eq_trans;
        [ eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hl1 | exact Hl2] | exact Hsnd_s]
        | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hr1 | exact Hr2] ]. }
  unfold iter_step_cand; change (tm_ren (up_ren S) __count_tt_step) with __count_tt_step; fold br.
  eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hcong1 | exact Hbeta] | exact Hmid_eq].
Qed.

Local Lemma __case_two_eval_nd : forall G Delta a R,
  Forall (wf_fm G) Delta ->
  has_type G a TyTwo ->
  has_type G R TyN1 ->
  (muIPV_nd G (FmEq TyTwo a TmFF :: Delta)
     (FmEq TyN1 (TmCase a (tm_shift R) (TmSucc (tm_shift R))) R)) /\
  (muIPV_nd G (FmEq TyTwo a TmTT :: Delta)
     (FmEq TyN1 (TmCase a (tm_shift R) (TmSucc (tm_shift R))) (TmSucc R))).
Proof.
  intros G Delta a R HDel Ha HR.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  assert (Hf_r : has_type (TyTwo :: G)
    (TmCase (TmVar 0) (tm_shift (tm_shift R)) (TmSucc (tm_shift (tm_shift R)))) TyN1) by solve_ty.
  assert (Hsub_r : forall x,
    tm_subst0 x (TmCase (TmVar 0) (tm_shift (tm_shift R)) (TmSucc (tm_shift (tm_shift R)))) =
    TmCase x (tm_shift R) (TmSucc (tm_shift R))).
  { intro x; unfold tm_subst0; cbn [tm_subst scons TmSucc].
    rewrite !up_tm_tm_shift, !tm_subst_scons_shift; reflexivity. }
  split.
  - set (D1 := FmEq TyTwo a TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ _ _ Hf_r (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as H1;
      rewrite !Hsub_r in H1.
    pose proof (__case_two_ff_nd G D1 TyN1 (tm_shift R) (TmSucc (tm_shift R)) HD1 ltac:(solve_ty) ltac:(solve_ty)) as H2.
    rewrite tm_subst0_shift in H2.
    eapply ipv_eq_trans; [exact H1 | exact H2].
  - set (D1 := FmEq TyTwo a TmTT :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ _ _ Hf_r (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as H1;
      rewrite !Hsub_r in H1.
    pose proof (__case_two_tt_nd G D1 TyN1 (tm_shift R) (TmSucc (tm_shift R)) HD1 ltac:(solve_ty) ltac:(solve_ty)) as H2.
    change (tm_subst0 TmUnit (TmSucc (tm_shift R))) with (TmSucc (tm_subst0 TmUnit (tm_shift R))) in H2.
    rewrite tm_subst0_shift in H2.
    eapply ipv_eq_trans; [exact H1 | exact H2].
Qed.

Local Lemma __count_tt_cand_le_cons_nd : forall G Delta rho_b b a w,
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  has_type G a TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (__count_tt_B b w)) (TmNorm w)) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (iter_step_cand (FList TyTwo) TyN1
        (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) __count_tt_step b))
      (TmNorm (TmCons TyTwo a w))).
Proof.
  intros G Delta rho_b b a w HDel Hb Ha Hw Hih.
  pose proof (__count_tt_cand_cons_nd G Delta rho_b b a w HDel Hb Ha Hw) as Hcand.
  set (cand := iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) __count_tt_step b) in *.
  set (R := __count_tt_B b w) in *.
  assert (HR : has_type G R TyN1) by (unfold R; eapply __has_type_count_tt_B; eauto).
  assert (Hf_n : has_type (TyN1 :: G) (TmNorm (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hf_n Hcand) as Hnc1; unfold tm_subst0 in Hnc1; simpl in Hnc1.
  destruct (__case_two_eval_nd G Delta a R HDel Ha HR) as [Hev_ff Hev_tt].
  assert (Hcase_le_ssR : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (TmCase a (tm_shift R) (TmSucc (tm_shift R))))
                     (TmSucc (TmSucc (TmNorm R))))).
  { eapply ND_OrE; [exact (__two_exhaust_nd G Delta a HDel Ha) | |].
    - set (D1 := FmEq TyTwo a TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
      pose proof (ipv_eq_cong G D1 TyN1 TyN1 _ _ _ Hf_n Hev_ff) as Hn_ff; unfold tm_subst0 in Hn_ff; simpl in Hn_ff.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_ff |].
      eapply __sub_trans_nd; [apply n_sub_succ_n_nd; [exact HD1 | solve_ty] | apply n_sub_succ_n_nd; [exact HD1 | solve_ty]].
    - set (D1 := FmEq TyTwo a TmTT :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
      pose proof (ipv_eq_cong G D1 TyN1 TyN1 _ _ _ Hf_n Hev_tt) as Hn_tt; unfold tm_subst0 in Hn_tt; simpl in Hn_tt.
      pose proof (norm_Succ_eq_nd G D1 R HD1 HR) as Hns.
      assert (Hntot : muIPV_nd G D1
        (FmEq TyN1 (TmNorm (TmCase a (tm_shift R) (TmSucc (tm_shift R)))) (TmSucc (TmSucc (TmNorm R)))))
        by (eapply ipv_eq_trans; [exact Hn_tt | exact Hns]).
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hntot | apply sub_refl_nd; [reflexivity | exact HD1 | solve_ty]]. }
  assert (Hcand_le_ssR : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmSucc (TmSucc (TmNorm R)))))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc1 | exact Hcase_le_ssR]).
  assert (Hle_add : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm R) (TmAdd (TmNorm a) (TmNorm w))))
    by (eapply __sub_trans_nd; [exact Hih | apply __le_add_l_nd; [exact HDel | solve_ty | solve_ty]]).
  assert (Hss_le : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm R))) (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm a) (TmNorm w))))))).
  { eapply __sub_trans_nd;
      [apply __succ_sub_mono, __succ_sub_mono; exact Hle_add | apply n_sub_succ_n_nd; [exact HDel | solve_ty]]. }
  eapply ipv_sub_eq_r; [apply ipv_eq_sym, norm_Cons_eq_nd; [exact HDel | exact Ha | exact Hw] |].
  eapply __sub_trans_nd; [exact Hcand_le_ssR | exact Hss_le].
Qed.

Local Lemma __count_tt_B_nil_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 (TmNil TyTwo) b) ->
  muIPV_nd G Delta (FmEq TyN1 (__count_tt_B b (TmNil TyTwo)) TmZeroN1).
Proof.
  intros G Delta b HDel Hb Hsub.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (__count_tt_cand_nil_nd G Delta TyW2 b HDel Hb) as Hcand.
  set (cand := iter_step_cand (FList TyTwo) TyN1 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) __count_tt_step b) in *.
  assert (Hf_n : has_type (TyN1 :: G) (TmNorm (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hf_n Hcand) as Hnc1; unfold tm_subst0 in Hnc1; simpl in Hnc1.
  pose proof (norm_ZeroN1_eq_Nil_nd G Delta TyTwo eq_refl Hctx HDel) as H0_nil.
  assert (Hnc : muIPV_nd G Delta (FmEq TyN1 (TmNorm cand) (TmNorm (TmNil TyTwo))))
    by (eapply ipv_eq_trans; [exact Hnc1 | exact H0_nil]).
  assert (Hguard : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc | eapply __norm_mono_nd; exact Hsub]).
  assert (Hv0 : has_type G (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) (unfold_mu (FList TyTwo))) by solve_ty.
  assert (HI1 : muIPV_nd G Delta
    (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))
           (FmEq TyN1 (__count_tt_B b (TmNil TyTwo)) cand)))
    by (apply ND_Ax; [exact HDel | exact (Ax_I1 Intuitionistic G (FList TyTwo) TyN1 TyW2 _ __count_tt_step b eq_refl eq_refl Hv0 (__has_type_count_tt_step G Hctx) Hb)]).
  eapply ipv_eq_trans; [eapply ND_ImpE; [exact HI1 | exact Hguard] | exact Hcand].
Qed.

Local Lemma __count_tt_B_norm_prv :
  muIPV_prv [TyW2; TyW2]
    (FmImp (FmSub TyW2 TyW2 (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1 (TmNorm (__count_tt_B (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))).
Proof.
  apply (__list_ind_apply [TyW2] TyTwo
    (FmImp (FmSub TyW2 TyW2 (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1 (TmNorm (__count_tt_B (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))));
    [reflexivity | solve_wf | solve_d0 | |].
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf |].
    set (D0 := [FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 0)]).
    assert (HD0 : Forall (wf_fm [TyW2]) D0) by solve_del.
    pose proof (__count_tt_B_nil_nd [TyW2] D0 (TmVar 0) HD0 ltac:(solve_ty)
                  (ND_Hyp _ _ [TyW2] D0 _ eq_refl HD0 (or_introl eq_refl))) as Hnil.
    assert (Hf_n : has_type [TyN1; TyW2] (TmNorm (TmVar 0)) TyN1) by solve_ty.
    pose proof (ipv_eq_cong [TyW2] D0 TyN1 TyN1 _ _ _ Hf_n Hnil) as Hn1; unfold tm_subst0 in Hn1; simpl in Hn1.
    pose proof (norm_ZeroN1_eq_Nil_nd [TyW2] D0 TyTwo eq_refl eq_refl HD0) as H0_nil.
    assert (Hntot : muIPV_nd [TyW2] D0 (FmEq TyN1 (TmNorm (__count_tt_B (TmVar 0) (TmNil TyTwo))) (TmNorm (TmNil TyTwo))))
      by (eapply ipv_eq_trans; [exact Hn1 | exact H0_nil]).
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hntot | apply sub_refl_nd; [reflexivity | exact HD0 | solve_ty]].
  - simpl.
    set (G2 := [TyW2; TyTwo; TyW2]).
    set (IH := FmImp (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2))
                     (FmSub TyN1 TyN1 (TmNorm (__count_tt_B (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0)))).
    apply ND_ImpI; [solve_wf |].
    set (D2 := [FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2); IH]).
    assert (HD2 : Forall (wf_fm G2) D2) by solve_del.
    assert (Hb : has_type G2 (TmVar 2) TyW2) by solve_ty.
    assert (Ha : has_type G2 (TmVar 1) TyTwo) by solve_ty.
    assert (Hw : has_type G2 (TmVar 0) TyW2) by solve_ty.
    assert (Hsub_cons : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2)))
      by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    assert (Hw_sub_b : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)))
      by (eapply __sub_trans_nd; [apply tl_sub_cons_nd; [exact HD2 | exact Ha | exact Hw] | exact Hsub_cons]).
    assert (Hih_w : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (__count_tt_B (TmVar 2) (TmVar 0))) (TmNorm (TmVar 0))))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity] | exact Hw_sub_b]).
    pose proof (__count_tt_cand_le_cons_nd G2 D2 TyW2 (TmVar 2) (TmVar 1) (TmVar 0) HD2 Hb Ha Hw Hih_w) as Hcand_le.
    set (cand := iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) __count_tt_step (TmVar 2)) in *.
    assert (Hguard : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 2))))
      by (eapply __sub_trans_nd; [exact Hcand_le | eapply __norm_mono_nd; exact Hsub_cons]).
    assert (Hv0 : has_type G2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) (unfold_mu (FList TyTwo)))
      by solve_ty.
    assert (HI1 : muIPV_nd G2 D2
      (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmVar 2)))
             (FmEq TyN1 (__count_tt_B (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0))) cand)))
      by (apply ND_Ax; [exact HD2 | exact (Ax_I1 Intuitionistic G2 (FList TyTwo) TyN1 TyW2 _ __count_tt_step (TmVar 2) eq_refl eq_refl Hv0 (__has_type_count_tt_step G2 eq_refl) Hb)]).
    pose proof (ND_ImpE _ _ _ _ _ _ HI1 Hguard) as Hunf.
    assert (Hf_n : has_type (TyN1 :: G2) (TmNorm (TmVar 0)) TyN1) by solve_ty.
    pose proof (ipv_eq_cong G2 D2 TyN1 TyN1 _ _ _ Hf_n Hunf) as Hnunf; unfold tm_subst0 in Hnunf; simpl in Hnunf.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnunf | exact Hcand_le].
Qed.

Local Lemma __count_tt_B_cons_nd : forall G Delta b a w,
  Forall (wf_fm G) Delta ->
  has_type G b TyW2 ->
  has_type G a TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 (TmCons TyTwo a w) b) ->
  muIPV_nd G Delta
    (FmEq TyN1 (__count_tt_B b (TmCons TyTwo a w))
               (TmCase a (tm_shift (__count_tt_B b w)) (TmSucc (tm_shift (__count_tt_B b w))))).
Proof.
  intros G Delta b a w HDel Hb Ha Hw Hsub_cons.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hw_sub_b : muIPV_nd G Delta (FmSub TyW2 TyW2 w b))
    by (eapply __sub_trans_nd; [apply tl_sub_cons_nd; [exact HDel | exact Ha | exact Hw] | exact Hsub_cons]).
  pose proof (ipv_inst2 G Delta TyW2 TyW2 w b _ HDel Hw Hb __count_tt_B_norm_prv) as Hnorm_imp; simpl in Hnorm_imp.
  pose proof (ND_ImpE _ _ _ _ _ _ Hnorm_imp Hw_sub_b) as Hih_w.
  pose proof (__count_tt_cand_le_cons_nd G Delta TyW2 b a w HDel Hb Ha Hw Hih_w) as Hcand_le.
  set (cand := iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) __count_tt_step b) in *.
  assert (Hguard : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b)))
    by (eapply __sub_trans_nd; [exact Hcand_le | eapply __norm_mono_nd; exact Hsub_cons]).
  assert (Hv0 : has_type G (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) (unfold_mu (FList TyTwo))) by solve_ty.
  assert (HI1 : muIPV_nd G Delta
    (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))
           (FmEq TyN1 (__count_tt_B b (TmCons TyTwo a w)) cand)))
    by (apply ND_Ax; [exact HDel | exact (Ax_I1 Intuitionistic G (FList TyTwo) TyN1 TyW2 _ __count_tt_step b eq_refl eq_refl Hv0 (__has_type_count_tt_step G Hctx) Hb)]).
  eapply ipv_eq_trans;
    [eapply ND_ImpE; [exact HI1 | exact Hguard] | eapply __count_tt_cand_cons_nd; eauto].
Qed.

Local Lemma __count_tt_two_bounds_prv :
  muIPV_prv [TyW2; TyW2; TyW2]
    (FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 1))
                  (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)))
           (FmEq TyN1 (__count_tt_B (TmVar 1) (TmVar 0)) (__count_tt_B (TmVar 2) (TmVar 0)))).
Proof.
  apply (__list_ind_apply [TyW2; TyW2] TyTwo
    (FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 1))
                  (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)))
           (FmEq TyN1 (__count_tt_B (TmVar 1) (TmVar 0)) (__count_tt_B (TmVar 2) (TmVar 0)))));
    [reflexivity | solve_wf | solve_d0 | |].
  - unfold fm_subst0; simpl.
    apply ND_ImpI; [solve_wf |].
    set (G0 := [TyW2; TyW2]).
    set (D0 := [FmAnd (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 0))
                      (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 1))]).
    assert (HD0 : Forall (wf_fm G0) D0) by solve_del.
    assert (HA0 : muIPV_nd G0 D0 (FmAnd (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 0)) (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 1))))
      by (apply ND_Hyp; [reflexivity | exact HD0 | left; reflexivity]).
    pose proof (__count_tt_B_nil_nd G0 D0 (TmVar 0) HD0 ltac:(solve_ty) (ND_AndE1 _ _ _ _ _ _ HA0)) as H1.
    pose proof (__count_tt_B_nil_nd G0 D0 (TmVar 1) HD0 ltac:(solve_ty) (ND_AndE2 _ _ _ _ _ _ HA0)) as H2.
    eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; exact H2].
  - simpl.
    set (G2 := [TyW2; TyTwo; TyW2; TyW2]).
    set (IH := FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2))
                            (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))
                     (FmEq TyN1 (__count_tt_B (TmVar 2) (TmVar 0)) (__count_tt_B (TmVar 3) (TmVar 0)))).
    set (Ac := FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                     (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3))).
    apply ND_ImpI; [solve_wf |].
    set (D2 := [Ac; IH]).
    assert (HD2 : Forall (wf_fm G2) D2) by solve_del.
    assert (HAc : muIPV_nd G2 D2 Ac) by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    pose proof (ND_AndE1 _ _ _ _ _ _ HAc) as Hc1.
    pose proof (ND_AndE2 _ _ _ _ _ _ HAc) as Hc2.
    assert (Htl : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) (TmCons TyTwo (TmVar 1) (TmVar 0))))
      by (apply tl_sub_cons_nd; [exact HD2 | solve_ty | solve_ty]).
    assert (Hw1 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)))
      by (eapply __sub_trans_nd; [exact Htl | exact Hc1]).
    assert (Hw2 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))
      by (eapply __sub_trans_nd; [exact Htl | exact Hc2]).
    assert (Heq_w : muIPV_nd G2 D2 (FmEq TyN1 (__count_tt_B (TmVar 2) (TmVar 0)) (__count_tt_B (TmVar 3) (TmVar 0)))).
    { eapply ND_ImpE;
        [apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity] | apply ND_AndI; [exact Hw1 | exact Hw2]]. }
    pose proof (__count_tt_B_cons_nd G2 D2 (TmVar 2) (TmVar 1) (TmVar 0) HD2 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) Hc1) as Hu1.
    pose proof (__count_tt_B_cons_nd G2 D2 (TmVar 3) (TmVar 1) (TmVar 0) HD2 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty) Hc2) as Hu2.
    assert (Hf_case : has_type (TyN1 :: G2)
      (TmCase (TmVar 2) (TmVar 1) (TmSucc (TmVar 1))) TyN1) by solve_ty.
    pose proof (ipv_eq_cong G2 D2 TyN1 TyN1 _ _ _ Hf_case Heq_w) as Hcase_eq;
      unfold tm_subst0 in Hcase_eq; simpl in Hcase_eq.
    eapply ipv_eq_trans;
      [eapply ipv_eq_trans; [exact Hu1 | exact Hcase_eq] | apply ipv_eq_sym; exact Hu2].
Qed.

Theorem count_tt_nil :
  fp_prv __fp_ipv []
    (FmEq TyN1 (count_tt (TmNil TyTwo)) TmZeroN1).
Proof.
  apply ipv_to_prv.
  apply __count_tt_B_nil_nd; [constructor | solve_ty | apply sub_refl_nd; [reflexivity | constructor | solve_ty]].
Qed.

Theorem count_tt_cons :
  fp_prv __fp_ipv [TyTwo; TyW2]
    (FmEq TyN1 (count_tt (TmCons TyTwo (TmVar 0) (TmVar 1)))
               (TmCase (TmVar 0) (tm_shift (count_tt (TmVar 1))) (TmSucc (tm_shift (count_tt (TmVar 1)))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyTwo; TyW2]).
  set (b1 := TmCons TyTwo (TmVar 0) (TmVar 1)).
  pose proof (__count_tt_B_cons_nd G [] b1 (TmVar 0) (TmVar 1) (Forall_nil _)
                ltac:(unfold b1; solve_ty) ltac:(solve_ty) ltac:(solve_ty)
                (sub_refl_nd TyW2 G [] b1 eq_refl (Forall_nil _) ltac:(unfold b1; solve_ty))) as Hunf.
  pose proof (ipv_inst3 G [] TyW2 TyW2 TyW2 (TmVar 1) b1 (TmVar 1) _ (Forall_nil _)
                ltac:(solve_ty) ltac:(unfold b1; solve_ty) ltac:(solve_ty) __count_tt_two_bounds_prv) as H2b;
    simpl in H2b.
  assert (Heq_b : muIPV_nd G [] (FmEq TyN1 (__count_tt_B b1 (TmVar 1)) (count_tt (TmVar 1)))).
  { eapply ND_ImpE; [exact H2b | apply ND_AndI].
    - apply tl_sub_cons_nd; [constructor | solve_ty | solve_ty].
    - apply sub_refl_nd; [reflexivity | constructor | solve_ty]. }
  assert (Hf_case : has_type (TyN1 :: G) (TmCase (TmVar 1) (TmVar 1) (TmSucc (TmVar 1))) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G [] TyN1 TyN1 _ _ _ Hf_case Heq_b) as Hcase_eq;
    unfold tm_subst0 in Hcase_eq; simpl in Hcase_eq.
  eapply ipv_eq_trans; [exact Hunf | exact Hcase_eq].
Qed.

(* ========================================================================= *)
(* Transcript Length, Acceptance Upper Bound, Acceptance Iff, PCP Soundness  *)
(* ========================================================================= *)

Local Lemma __transcript_len_swapped_prv :
  muIPV_prv [TyPCPVerifier; TyW2]
    (FmEq TyN1 (w2_len (extract_transcript (TmVar 1) (TmVar 0))) (coin_count (TmVar 0))).
Proof.
  apply (__list_ind_apply [TyW2] TyCoin2
    (FmEq TyN1 (w2_len (extract_transcript (TmVar 1) (TmVar 0))) (coin_count (TmVar 0))));
    [reflexivity | solve_wf | solve_d0 | |].
  - unfold fm_subst0; simpl.
    pose proof (__extract_transcript_nil_nd [TyW2] [] (TmVar 0) (Forall_nil _) ltac:(solve_ty)) as Het.
    assert (Hf_l : has_type [TyW2; TyW2] (w2_len (TmVar 0)) TyN1) by solve_ty.
    pose proof (ipv_eq_cong [TyW2] [] TyW2 TyN1 _ _ _ Hf_l Het) as Hlen1; unfold tm_subst0 in Hlen1; simpl in Hlen1.
    assert (Hlen2 : muIPV_nd [TyW2] [] (FmEq TyN1 (w2_len (TmNil TyTwo)) TmZeroN1))
      by (apply prv_to_ipv; [constructor | exact (H_Weak Intuitionistic (muPV_axiom Intuitionistic) [] TyW2 _ eq_refl w2_len_nil)]).
    pose proof (__coin_count_nil_nd [TyW2] [] eq_refl (Forall_nil _)) as Hcc.
    eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hlen1 | exact Hlen2] | apply ipv_eq_sym; exact Hcc].
  - simpl.
    set (G2 := [TyPCPVerifier; TyCoin2; TyW2]).
    set (D2 := [FmEq TyN1 (w2_len (extract_transcript (TmVar 2) (TmVar 0))) (coin_count (TmVar 0))]).
    assert (HD2 : Forall (wf_fm G2) D2) by solve_del.
    pose proof (__extract_transcript_cons_nd G2 D2 (TmVar 2) (TmVar 1) (TmVar 0) HD2 ltac:(solve_ty) ltac:(solve_ty) ltac:(solve_ty)) as Het.
    assert (Hf_l : has_type (TyW2 :: G2) (w2_len (TmVar 0)) TyN1) by solve_ty.
    pose proof (ipv_eq_cong G2 D2 TyW2 TyN1 _ _ _ Hf_l Het) as Hlen1; unfold tm_subst0 in Hlen1; simpl in Hlen1.
    pose proof (ipv_inst2 G2 D2 TyTwo TyW2 (__eval_coin (TmVar 2) (TmVar 1)) (extract_transcript (TmVar 2) (TmVar 0)) _
                  HD2 ltac:(solve_ty) ltac:(solve_ty) w2_len_cons) as Hlen2; simpl in Hlen2.
    assert (HIH : muIPV_nd G2 D2 (FmEq TyN1 (w2_len (extract_transcript (TmVar 2) (TmVar 0))) (coin_count (TmVar 0))))
      by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    assert (Hf_s : has_type (TyN1 :: G2) (TmSucc (TmVar 0)) TyN1) by solve_ty.
    pose proof (ipv_eq_cong G2 D2 TyN1 TyN1 _ _ _ Hf_s HIH) as Hs_ih; unfold tm_subst0 in Hs_ih; simpl in Hs_ih.
    pose proof (__coin_count_cons_nd G2 D2 (TmVar 1) (TmVar 0) HD2 ltac:(solve_ty) ltac:(solve_ty)) as Hcc.
    eapply ipv_eq_trans;
      [eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hlen1 | exact Hlen2] | exact Hs_ih] | apply ipv_eq_sym; exact Hcc].
Qed.

Theorem transcript_len :
  fp_prv __fp_ipv [TyW2; TyPCPVerifier]
    (FmEq TyN1 (w2_len (extract_transcript (TmVar 0) (TmVar 1))) (coin_count (TmVar 1))).
Proof.
  apply ipv_to_prv.
  exact (ipv_inst2 [TyW2; TyPCPVerifier] [] TyPCPVerifier TyW2 (TmVar 1) (TmVar 0) _
           (Forall_nil _) ltac:(solve_ty) ltac:(solve_ty) __transcript_len_swapped_prv).
Qed.

Local Lemma __count_tt_le_w2_len_prv :
  muIPV_prv [TyW2]
    (FmSub TyN1 TyN1 (count_tt (TmVar 0)) (w2_len (TmVar 0))).
Proof.
  apply (__list_ind_apply [] TyTwo
    (FmSub TyN1 TyN1 (count_tt (TmVar 0)) (w2_len (TmVar 0))));
    [reflexivity | solve_wf | solve_d0 | |].
  - unfold fm_subst0; simpl.
    assert (Hc0 : muIPV_nd [] [] (FmEq TyN1 (count_tt (TmNil TyTwo)) TmZeroN1))
      by (apply prv_to_ipv; [constructor | exact count_tt_nil]).
    assert (Hw0 : muIPV_nd [] [] (FmEq TyN1 (w2_len (TmNil TyTwo)) TmZeroN1))
      by (apply prv_to_ipv; [constructor | exact w2_len_nil]).
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hw0 |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hc0 | apply sub_refl_nd; [reflexivity | constructor | solve_ty]].
  - simpl.
    set (G2 := [TyW2; TyTwo]).
    set (D2 := [FmSub TyN1 TyN1 (count_tt (TmVar 0)) (w2_len (TmVar 0))]).
    assert (HD2 : Forall (wf_fm G2) D2) by solve_del.
    assert (HIH : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (count_tt (TmVar 0)) (w2_len (TmVar 0))))
      by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    pose proof (ipv_inst2 G2 D2 TyTwo TyW2 (TmVar 1) (TmVar 0) _ HD2 ltac:(solve_ty) ltac:(solve_ty) count_tt_cons) as Hcc;
      simpl in Hcc.
    pose proof (ipv_inst2 G2 D2 TyTwo TyW2 (TmVar 1) (TmVar 0) _ HD2 ltac:(solve_ty) ltac:(solve_ty) w2_len_cons) as Hwl;
      simpl in Hwl.
    destruct (__case_two_eval_nd G2 D2 (TmVar 1) (count_tt (TmVar 0)) HD2 ltac:(solve_ty) ltac:(solve_ty)) as [Hev_ff Hev_tt].
    simpl in Hev_ff, Hev_tt.
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hwl |].
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hcc |].
    eapply ND_OrE; [exact (__two_exhaust_nd G2 D2 (TmVar 1) HD2 ltac:(solve_ty)) | |].
    + set (D3 := FmEq TyTwo (TmVar 1) TmFF :: D2); assert (HD3 : Forall (wf_fm G2) D3) by solve_del.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hev_ff |].
      eapply __sub_trans_nd; [apply ipv_weaken1; [solve_wf | exact HIH] | apply n_sub_succ_n_nd; [exact HD3 | solve_ty]].
    + set (D3 := FmEq TyTwo (TmVar 1) TmTT :: D2); assert (HD3 : Forall (wf_fm G2) D3) by solve_del.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hev_tt |].
      apply __succ_sub_mono, ipv_weaken1; [solve_wf | exact HIH].
Qed.

Theorem accept_le_coins :
  fp_prv __fp_ipv [TyW2; TyPCPVerifier]
    (FmSub TyN1 TyN1
      (count_tt (extract_transcript (TmVar 0) (TmVar 1)))
      (coin_count (TmVar 1))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TyPCPVerifier]).
  pose proof (ipv_inst1 G [] TyW2 (extract_transcript (TmVar 0) (TmVar 1)) _
                (Forall_nil _) ltac:(solve_ty) __count_tt_le_w2_len_prv) as Hle;
    simpl in Hle.
  assert (Hlen : muIPV_nd G [] (FmEq TyN1 (w2_len (extract_transcript (TmVar 0) (TmVar 1))) (coin_count (TmVar 1))))
    by (apply prv_to_ipv; [constructor | exact transcript_len]).
  eapply ipv_sub_eq_r; [exact Hlen | exact Hle].
Qed.

Local Lemma __band_eval_nd : forall G Delta a b,
  Forall (wf_fm G) Delta ->
  has_type G a TyTwo ->
  has_type G b TyTwo ->
  (muIPV_nd G (FmEq TyTwo a TmFF :: Delta) (FmEq TyTwo (__band a b) TmFF)) /\
  (muIPV_nd G (FmEq TyTwo a TmTT :: Delta) (FmEq TyTwo (__band a b) b)).
Proof.
  intros G Delta a b HDel Ha Hb.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  assert (Hf : has_type (TyTwo :: G) (__band (TmVar 0) (tm_shift b)) TyTwo) by solve_ty.
  assert (Hsub : forall x, tm_subst0 x (__band (TmVar 0) (tm_shift b)) = __band x b).
  { intro x; unfold __band, tm_subst0; cbn [tm_subst scons].
    rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
  split.
  - set (D1 := FmEq TyTwo a TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo _ _ _ Hf (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as H1;
      rewrite !Hsub in H1.
    pose proof (__case_two_ff_nd G D1 TyTwo TmFF (tm_shift b) HD1 ltac:(solve_ty) ltac:(solve_ty)) as H2;
      simpl in H2.
    eapply ipv_eq_trans; [exact H1 | exact H2].
  - set (D1 := FmEq TyTwo a TmTT :: Delta); assert (HD1 : Forall (wf_fm G) D1) by solve_del.
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo _ _ _ Hf (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as H1;
      rewrite !Hsub in H1.
    pose proof (__case_two_tt_nd G D1 TyTwo TmFF (tm_shift b) HD1 ltac:(solve_ty) ltac:(solve_ty)) as H2.
    rewrite tm_subst0_shift in H2.
    eapply ipv_eq_trans; [exact H1 | exact H2].
Qed.

Local Lemma __w2_accepts_iff_prv :
  muIPV_prv [TyW2]
    (FmIff (FmEq TyTwo (check_transcript (TmVar 0)) TmTT)
           (FmEq TyN1 (count_tt (TmVar 0)) (w2_len (TmVar 0)))).
Proof.
  apply (__list_ind_apply [] TyTwo
    (FmIff (FmEq TyTwo (check_transcript (TmVar 0)) TmTT)
           (FmEq TyN1 (count_tt (TmVar 0)) (w2_len (TmVar 0)))));
    [reflexivity | solve_wf | solve_d0 | |].
  - unfold fm_subst0; simpl.
    apply (nd_iff_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [solve_wf | solve_wf | |].
    + assert (Hc0 : muIPV_nd [] [FmEq TyTwo (check_transcript (TmNil TyTwo)) TmTT]
                      (FmEq TyN1 (count_tt (TmNil TyTwo)) TmZeroN1))
        by (apply prv_to_ipv; [solve_del | exact count_tt_nil]).
      assert (Hw0 : muIPV_nd [] [FmEq TyTwo (check_transcript (TmNil TyTwo)) TmTT]
                      (FmEq TyN1 (w2_len (TmNil TyTwo)) TmZeroN1))
        by (apply prv_to_ipv; [solve_del | exact w2_len_nil]).
      eapply ipv_eq_trans; [exact Hc0 | apply ipv_eq_sym; exact Hw0].
    + apply prv_to_ipv; [solve_del | exact check_transcript_nil].
  - simpl.
    set (G2 := [TyW2; TyTwo]).
    set (IH := FmIff (FmEq TyTwo (check_transcript (TmVar 0)) TmTT)
                     (FmEq TyN1 (count_tt (TmVar 0)) (w2_len (TmVar 0)))).
    set (D2 := [IH]).
    assert (HD2 : Forall (wf_fm G2) D2) by solve_del.
    assert (HIH : muIPV_nd G2 D2 IH)
      by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    pose proof (ipv_inst2 G2 D2 TyTwo TyW2 (TmVar 1) (TmVar 0) _ HD2 ltac:(solve_ty) ltac:(solve_ty) check_transcript_cons) as Hck;
      simpl in Hck.
    pose proof (ipv_inst2 G2 D2 TyTwo TyW2 (TmVar 1) (TmVar 0) _ HD2 ltac:(solve_ty) ltac:(solve_ty) count_tt_cons) as Hcc;
      simpl in Hcc.
    pose proof (ipv_inst2 G2 D2 TyTwo TyW2 (TmVar 1) (TmVar 0) _ HD2 ltac:(solve_ty) ltac:(solve_ty) w2_len_cons) as Hwl;
      simpl in Hwl.
    destruct (__band_eval_nd G2 D2 (TmVar 1) (check_transcript (TmVar 0)) HD2 ltac:(solve_ty) ltac:(solve_ty)) as [Hb_ff Hb_tt].
    destruct (__case_two_eval_nd G2 D2 (TmVar 1) (count_tt (TmVar 0)) HD2 ltac:(solve_ty) ltac:(solve_ty)) as [Hc_ff Hc_tt].
    simpl in Hc_ff, Hc_tt.
    eapply ND_OrE; [exact (__two_exhaust_nd G2 D2 (TmVar 1) HD2 ltac:(solve_ty)) | |].
    + set (D3 := FmEq TyTwo (TmVar 1) TmFF :: D2); assert (HD3 : Forall (wf_fm G2) D3) by solve_del.
      assert (Hck_ff : muIPV_nd G2 D3 (FmEq TyTwo (check_transcript (TmCons TyTwo (TmVar 1) (TmVar 0))) TmFF))
        by (eapply ipv_eq_trans; [apply ipv_weaken1; [solve_wf | exact Hck] | exact Hb_ff]).
      assert (Hcc_ff : muIPV_nd G2 D3 (FmEq TyN1 (count_tt (TmCons TyTwo (TmVar 1) (TmVar 0))) (count_tt (TmVar 0))))
        by (eapply ipv_eq_trans; [apply ipv_weaken1; [solve_wf | exact Hcc] | exact Hc_ff]).
      apply (nd_iff_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [solve_wf | solve_wf | |].
      * set (D4 := FmEq TyTwo (check_transcript (TmCons TyTwo (TmVar 1) (TmVar 0))) TmTT :: D3);
          assert (HD4 : Forall (wf_fm G2) D4) by solve_del.
        apply ND_BotE; [solve_wf |].
        assert (Hff_tt : muIPV_nd G2 D4 (FmEq TyTwo TmFF TmTT)).
        { eapply ipv_eq_trans;
            [ apply ipv_eq_sym, ipv_weaken1; [solve_wf | exact Hck_ff]
            | apply ND_Hyp; [reflexivity | exact HD4 | left; reflexivity] ]. }
        eapply ND_ImpE;
          [apply ND_Ax; [exact HD4 | apply (Ax_D3_Disj Intuitionistic G2 TyOne TyOne TmUnit TmUnit); solve_ty] | exact Hff_tt].
      * set (D4 := FmEq TyN1 (count_tt (TmCons TyTwo (TmVar 1) (TmVar 0))) (w2_len (TmCons TyTwo (TmVar 1) (TmVar 0))) :: D3);
          assert (HD4 : Forall (wf_fm G2) D4) by solve_del.
        apply ND_BotE; [solve_wf |].
        assert (Hbad_eq : muIPV_nd G2 D4 (FmEq TyN1 (count_tt (TmVar 0)) (TmSucc (w2_len (TmVar 0))))).
        { eapply ipv_eq_trans;
            [ eapply ipv_eq_trans;
                [ apply ipv_eq_sym, ipv_weaken1; [solve_wf | exact Hcc_ff]
                | apply ND_Hyp; [reflexivity | exact HD4 | left; reflexivity] ]
            | apply ipv_weaken1; [solve_wf | apply ipv_weaken1; [solve_wf | exact Hwl]] ]. }
        pose proof (ipv_inst1 G2 D4 TyW2 (TmVar 0) _ HD4 ltac:(solve_ty) __count_tt_le_w2_len_prv) as Hle_w; simpl in Hle_w.
        assert (Hs_le_w : muIPV_nd G2 D4 (FmSub TyN1 TyN1 (TmSucc (w2_len (TmVar 0))) (w2_len (TmVar 0))))
          by (eapply ipv_sub_eq_l; [exact Hbad_eq | exact Hle_w]).
        eapply ND_ImpE; [apply (succ_not_sub_self_nd G2 D4 (w2_len (TmVar 0))); [exact HD4 | solve_ty] | exact Hs_le_w].
    + set (D3 := FmEq TyTwo (TmVar 1) TmTT :: D2); assert (HD3 : Forall (wf_fm G2) D3) by solve_del.
      assert (Hck_tt : muIPV_nd G2 D3 (FmEq TyTwo (check_transcript (TmCons TyTwo (TmVar 1) (TmVar 0))) (check_transcript (TmVar 0))))
        by (eapply ipv_eq_trans; [apply ipv_weaken1; [solve_wf | exact Hck] | exact Hb_tt]).
      assert (Hcc_tt : muIPV_nd G2 D3 (FmEq TyN1 (count_tt (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmSucc (count_tt (TmVar 0)))))
        by (eapply ipv_eq_trans; [apply ipv_weaken1; [solve_wf | exact Hcc] | exact Hc_tt]).
      apply (nd_iff_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [solve_wf | solve_wf | |].
      * set (D4 := FmEq TyTwo (check_transcript (TmCons TyTwo (TmVar 1) (TmVar 0))) TmTT :: D3);
          assert (HD4 : Forall (wf_fm G2) D4) by solve_del.
        assert (Hck0 : muIPV_nd G2 D4 (FmEq TyTwo (check_transcript (TmVar 0)) TmTT)).
        { eapply ipv_eq_trans;
            [ apply ipv_eq_sym, ipv_weaken1; [solve_wf | exact Hck_tt]
            | apply ND_Hyp; [reflexivity | exact HD4 | left; reflexivity] ]. }
        assert (Hcc0 : muIPV_nd G2 D4 (FmEq TyN1 (count_tt (TmVar 0)) (w2_len (TmVar 0)))).
        { eapply (nd_iff_l Intuitionistic);
            [apply ipv_weaken1; [solve_wf | apply ipv_weaken1; [solve_wf | exact HIH]] | exact Hck0]. }
        assert (Hf_s : has_type (TyN1 :: G2) (TmSucc (TmVar 0)) TyN1) by solve_ty.
        pose proof (ipv_eq_cong G2 D4 TyN1 TyN1 _ _ _ Hf_s Hcc0) as Hs_cc0; unfold tm_subst0 in Hs_cc0; simpl in Hs_cc0.
        eapply ipv_eq_trans;
          [ eapply ipv_eq_trans; [apply ipv_weaken1; [solve_wf | exact Hcc_tt] | exact Hs_cc0]
          | apply ipv_eq_sym, ipv_weaken1; [solve_wf | apply ipv_weaken1; [solve_wf | exact Hwl]] ].
      * set (D4 := FmEq TyN1 (count_tt (TmCons TyTwo (TmVar 1) (TmVar 0))) (w2_len (TmCons TyTwo (TmVar 1) (TmVar 0))) :: D3);
          assert (HD4 : Forall (wf_fm G2) D4) by solve_del.
        assert (Hs_eq : muIPV_nd G2 D4 (FmEq TyN1 (TmSucc (count_tt (TmVar 0))) (TmSucc (w2_len (TmVar 0))))).
        { eapply ipv_eq_trans;
            [ eapply ipv_eq_trans;
                [ apply ipv_eq_sym, ipv_weaken1; [solve_wf | exact Hcc_tt]
                | apply ND_Hyp; [reflexivity | exact HD4 | left; reflexivity] ]
            | apply ipv_weaken1; [solve_wf | apply ipv_weaken1; [solve_wf | exact Hwl]] ]. }
        pose proof (succ_inj_nd G2 D4 (count_tt (TmVar 0)) (w2_len (TmVar 0)) HD4 ltac:(solve_ty) ltac:(solve_ty) Hs_eq) as Hcc0.
        assert (Hck0 : muIPV_nd G2 D4 (FmEq TyTwo (check_transcript (TmVar 0)) TmTT)).
        { eapply (nd_iff_r Intuitionistic);
            [apply ipv_weaken1; [solve_wf | apply ipv_weaken1; [solve_wf | exact HIH]] | exact Hcc0]. }
        eapply ipv_eq_trans; [apply ipv_weaken1; [solve_wf | exact Hck_tt] | exact Hck0].
Qed.

Theorem transcript_accepts_iff :
  fp_prv __fp_ipv [TyW2; TyPCPVerifier]
    (FmAnd
      (FmImp (FmEq TyTwo (check_transcript (extract_transcript (TmVar 0) (TmVar 1))) TmTT)
             (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 1))) (coin_count (TmVar 1))))
      (FmImp (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 1))) (coin_count (TmVar 1)))
             (FmEq TyTwo (check_transcript (extract_transcript (TmVar 0) (TmVar 1))) TmTT))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TyPCPVerifier]).
  set (t := extract_transcript (TmVar 0) (TmVar 1)).
  pose proof (ipv_inst1 G [] TyW2 t _ (Forall_nil _) ltac:(unfold t; solve_ty) __w2_accepts_iff_prv) as Hiff;
    simpl in Hiff.
  assert (Hlen : muIPV_nd G [] (FmEq TyN1 (w2_len t) (coin_count (TmVar 1))))
    by (apply prv_to_ipv; [constructor | exact transcript_len]).
  apply (nd_iff_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [unfold t; solve_wf | unfold t; solve_wf | |].
  - set (D1 := [FmEq TyTwo (check_transcript t) TmTT]); assert (HD1 : Forall (wf_fm G) D1) by (unfold D1, t; solve_del).
    assert (Heq1 : muIPV_nd G D1 (FmEq TyN1 (count_tt t) (w2_len t))).
    { eapply (nd_iff_l Intuitionistic);
        [apply ipv_weaken1; [unfold t; solve_wf | exact Hiff] | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]]. }
    eapply ipv_eq_trans; [exact Heq1 | apply ipv_weaken1; [unfold t; solve_wf | exact Hlen]].
  - set (D1 := [FmEq TyN1 (count_tt t) (coin_count (TmVar 1))]); assert (HD1 : Forall (wf_fm G) D1) by (unfold D1, t; solve_del).
    assert (Heq1 : muIPV_nd G D1 (FmEq TyN1 (count_tt t) (w2_len t))).
    { eapply ipv_eq_trans;
        [apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity] | apply ipv_eq_sym, ipv_weaken1; [unfold t; solve_wf | exact Hlen]]. }
    eapply (nd_iff_r Intuitionistic);
      [apply ipv_weaken1; [unfold t; solve_wf | exact Hiff] | exact Heq1].
Qed.

Theorem pcp_soundness_rejects_np :
  fp_prv __fp_ipv [TyW2; TyCoin2; TyPCPVerifier]
    (FmImp
      (FmSub TyN1 TyN1
        (TmAdd (count_tt (extract_transcript (TmVar 0) (TmCons TyCoin2 (TmVar 1) (TmVar 2))))
               (count_tt (extract_transcript (TmVar 0) (TmCons TyCoin2 (TmVar 1) (TmVar 2)))))
        (coin_count (TmCons TyCoin2 (TmVar 1) (TmVar 2))))
      (FmNot (FmEq TyTwo (check_transcript (extract_transcript (TmVar 0) (TmCons TyCoin2 (TmVar 1) (TmVar 2)))) TmTT))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2; TyCoin2; TyPCPVerifier]).
  set (vc := TmCons TyCoin2 (TmVar 1) (TmVar 2)).
  set (t := extract_transcript (TmVar 0) vc).
  apply ND_ImpI; [unfold t, vc; solve_wf |].
  apply ND_ImpI; [unfold t, vc; solve_wf |].
  set (D := [FmEq TyTwo (check_transcript t) TmTT;
             FmSub TyN1 TyN1 (TmAdd (count_tt t) (count_tt t)) (coin_count vc)]).
  assert (HD : Forall (wf_fm G) D) by (unfold D, t, vc; solve_del).
  pose proof (ipv_inst2 G D TyW2 TyPCPVerifier (TmVar 0) vc _ HD ltac:(solve_ty) ltac:(unfold vc; solve_ty) transcript_accepts_iff) as Hiff.
  change (muIPV_nd G D
    (FmAnd
      (FmImp (FmEq TyTwo (check_transcript t) TmTT) (FmEq TyN1 (count_tt t) (coin_count vc)))
      (FmImp (FmEq TyN1 (count_tt t) (coin_count vc)) (FmEq TyTwo (check_transcript t) TmTT)))) in Hiff.
  assert (Heq_cc : muIPV_nd G D (FmEq TyN1 (count_tt t) (coin_count vc)))
    by (eapply ND_ImpE; [eapply ND_AndE1; exact Hiff | apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]]).
  pose proof (__coin_count_cons_nd G D (TmVar 1) (TmVar 2) HD ltac:(solve_ty) ltac:(solve_ty)) as Hvc_s.
  fold vc in Hvc_s.
  set (k := coin_count (TmVar 2)) in *.
  assert (Heq_sk : muIPV_nd G D (FmEq TyN1 (count_tt t) (TmSucc k)))
    by (eapply ipv_eq_trans; [exact Heq_cc | exact Hvc_s]).
  assert (Hf_dbl : has_type (TyN1 :: G) (TmAdd (TmVar 0) (TmVar 0)) TyN1) by solve_ty.
  pose proof (ipv_eq_cong G D TyN1 TyN1 _ _ _ Hf_dbl Heq_sk) as Hdbl_eq;
    unfold tm_subst0 in Hdbl_eq; simpl in Hdbl_eq.
  assert (Hle_orig : muIPV_nd G D (FmSub TyN1 TyN1 (TmAdd (count_tt t) (count_tt t)) (coin_count vc)))
    by (apply ND_Hyp; [reflexivity | exact HD | right; left; reflexivity]).
  assert (Hle_sk : muIPV_nd G D (FmSub TyN1 TyN1 (TmAdd (TmSucc k) (TmSucc k)) (TmSucc k))).
  { eapply ipv_sub_eq_r; [exact Hvc_s | eapply ipv_sub_eq_l; [exact Hdbl_eq | exact Hle_orig]]. }
  assert (Hadd_s : muIPV_nd G D (FmEq TyN1 (TmAdd (TmSucc k) (TmSucc k)) (TmSucc (TmAdd k (TmSucc k)))))
    by (apply ND_Ax; [exact HD | apply Ax_N1_AddSucc; unfold k; solve_ty]).
  assert (Hssk_le : muIPV_nd G D (FmSub TyN1 TyN1 (TmSucc (TmSucc k)) (TmAdd (TmSucc k) (TmSucc k)))).
  { eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hadd_s |].
    apply __succ_sub_mono, __le_add_l_nd; [exact HD | unfold k; solve_ty | unfold k; solve_ty]. }
  assert (Hbad : muIPV_nd G D (FmSub TyN1 TyN1 (TmSucc (TmSucc k)) (TmSucc k)))
    by (eapply __sub_trans_nd; [exact Hssk_le | exact Hle_sk]).
  eapply ND_ImpE; [apply (succ_not_sub_self_nd G D (TmSucc k)); [exact HD | unfold k; solve_ty] | exact Hbad].
Qed.

(* ========================================================================= *)
(* Classical PV KPT Witness Theorem                                          *)
(* ========================================================================= *)

Theorem pcp_np_witness_kpt :
  fp_prv __fp_pv [TyPCPVerifier]
    (FmExists TyW2
      (FmForall TyW2
        (FmImp
          (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 2))) (coin_count (TmVar 2)))
          (FmAnd
            (FmEq TyN1 (w2_len (TmVar 1)) (coin_count (TmVar 2)))
            (FmEq TyTwo (check_transcript (TmVar 1)) TmTT))))).
Proof.
  apply (nd_prv_to_fp_prv __fp_pv).
  simpl kfp_mode; change (fp_axiom __fp_pv) with (muPV_axiom Classical).
  set (G0 := [TyPCPVerifier]).
  set (Goal :=
    FmExists TyW2
      (FmForall TyW2
        (FmImp
          (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 2))) (coin_count (TmVar 2)))
          (FmAnd
            (FmEq TyN1 (w2_len (TmVar 1)) (coin_count (TmVar 2)))
            (FmEq TyTwo (check_transcript (TmVar 1)) TmTT))))).
  set (Psi :=
    FmExists TyW2
      (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 1))) (coin_count (TmVar 1)))).
  assert (HwGoal : wf_fm G0 Goal) by (unfold Goal, G0; solve_wf).
  assert (HwPsi : wf_fm G0 Psi) by (unfold Psi, G0; solve_wf).
  assert (Hlem : muPV_nd G0 [] (FmOr Psi (FmNot Psi)))
    by (apply ND_LEM; [reflexivity | constructor | exact HwPsi]).
  eapply ND_OrE; [exact Hlem | |].
  - (* Case 1: exists pi0, count_tt (extract_transcript pi0 v) = coin_count v *)
    eapply ND_ExistsE;
      [ exact HwGoal
      | apply ND_Hyp; [reflexivity | constructor; [exact HwPsi | constructor] | left; reflexivity]
      |].
    set (G1 := [TyW2; TyPCPVerifier]).
    set (Hacc0 := FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 1))) (coin_count (TmVar 1))).
    set (D1 := [Hacc0; fm_shift Psi]).
    assert (HwPsi1 : wf_fm G1 (fm_shift Psi)) by (apply wf_fm_weaken; [reflexivity | exact HwPsi]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (unfold D1, Hacc0, G1; constructor; [solve_wf | constructor; [exact HwPsi1 | constructor]]).
    set (w0 := extract_transcript (TmVar 0) (TmVar 1)).
    set (Body1_sh :=
      FmForall TyW2
        (FmImp
          (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 3))) (coin_count (TmVar 3)))
          (FmAnd
            (FmEq TyN1 (w2_len (TmVar 1)) (coin_count (TmVar 3)))
            (FmEq TyTwo (check_transcript (TmVar 1)) TmTT)))).
    change (fm_shift Goal) with (FmExists TyW2 Body1_sh).
    apply ND_ExistsI with (t := w0); [unfold Body1_sh, G1; solve_wf | unfold w0, G1; solve_ty |].
    change (fm_subst0 w0 Body1_sh) with
      (FmForall TyW2
        (FmImp
          (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 2))) (coin_count (TmVar 2)))
          (FmAnd
            (FmEq TyN1 (w2_len (extract_transcript (TmVar 1) (TmVar 2))) (coin_count (TmVar 2)))
            (FmEq TyTwo (check_transcript (extract_transcript (TmVar 1) (TmVar 2))) TmTT)))).
    apply ND_ForallI; [reflexivity | reflexivity | exact HD1 |].
    set (G2 := [TyW2; TyW2; TyPCPVerifier]).
    set (Ante2 := FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 2))) (coin_count (TmVar 2))).
    apply ND_ImpI; [unfold Ante2, G2; solve_wf |].
    set (D2 := Ante2 :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (unfold D2; constructor; [unfold Ante2, G2; solve_wf | apply Forall_map_fm_shift; [reflexivity | exact HD1]]).
    assert (Hacc_sh : muPV_nd G2 D2
      (FmEq TyN1 (count_tt (extract_transcript (TmVar 1) (TmVar 2))) (coin_count (TmVar 2))))
      by (apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity]).
    pose proof (nd_fp_mono __fp_ipv __fp_pv G2 D2 _ eq_refl
                  (ipv_inst2 G2 D2 TyW2 TyPCPVerifier (TmVar 1) (TmVar 2) _ HD2
                     ltac:(unfold G2; solve_ty) ltac:(unfold G2; solve_ty) transcript_len)) as Hlen;
      simpl in Hlen.
    pose proof (nd_fp_mono __fp_ipv __fp_pv G2 D2 _ eq_refl
                  (ipv_inst2 G2 D2 TyW2 TyPCPVerifier (TmVar 1) (TmVar 2) _ HD2
                     ltac:(unfold G2; solve_ty) ltac:(unfold G2; solve_ty) transcript_accepts_iff)) as Hiff;
      simpl in Hiff.
    apply ND_AndI.
    + exact Hlen.
    + eapply ND_ImpE; [eapply ND_AndE2; exact Hiff | exact Hacc_sh].
  - (* Case 2: ~ exists pi, count_tt (extract_transcript pi v) = coin_count v *)
    set (D0 := [FmNot Psi]).
    assert (HD0 : Forall (wf_fm G0) D0)
      by (constructor; [apply wf_fm_Not; exact HwPsi | constructor]).
    set (Body1 :=
      FmForall TyW2
        (FmImp
          (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 2))) (coin_count (TmVar 2)))
          (FmAnd
            (FmEq TyN1 (w2_len (TmVar 1)) (coin_count (TmVar 2)))
            (FmEq TyTwo (check_transcript (TmVar 1)) TmTT)))).
    change Goal with (FmExists TyW2 Body1).
    apply ND_ExistsI with (t := TmNil TyTwo); [unfold Body1, G0; solve_wf | unfold G0; solve_ty |].
    change (fm_subst0 (TmNil TyTwo) Body1) with
      (FmForall TyW2
        (FmImp
          (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 1))) (coin_count (TmVar 1)))
          (FmAnd
            (FmEq TyN1 (w2_len (TmNil TyTwo)) (coin_count (TmVar 1)))
            (FmEq TyTwo (check_transcript (TmNil TyTwo)) TmTT)))).
    apply ND_ForallI; [reflexivity | reflexivity | exact HD0 |].
    set (G1 := [TyW2; TyPCPVerifier]).
    set (Ante1 := FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 1))) (coin_count (TmVar 1))).
    apply ND_ImpI; [unfold Ante1, G1; solve_wf |].
    set (D1 := [Ante1; fm_shift (FmNot Psi)]).
    assert (HwNP1 : wf_fm G1 (fm_shift (FmNot Psi)))
      by (apply wf_fm_weaken; [reflexivity | apply wf_fm_Not; exact HwPsi]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (unfold D1; constructor; [unfold Ante1, G1; solve_wf | constructor; [exact HwNP1 | constructor]]).
    apply ND_BotE; [unfold G1; solve_wf |].
    assert (Hnpsi1 : muPV_nd G1 D1 (FmImp (fm_shift Psi) FmBot))
      by (apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity]).
    eapply ND_ImpE; [exact Hnpsi1 |].
    change (fm_shift Psi) with
      (FmExists TyW2
        (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 2))) (coin_count (TmVar 2)))).
    apply ND_ExistsI with (t := TmVar 0);
      [ unfold G1; solve_wf
      | unfold G1; solve_ty
      | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity] ].
Qed.
