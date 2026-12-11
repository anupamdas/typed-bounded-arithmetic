(** * Section 4 (Part III): Boolean Equality, [\mathsf{FP}]-Completeness, and Propositional Reflection

    Mechanises the remainder of Section 4 of the manuscript (100% axiom-free):
    - Constructive boolean word equality [\mathsf{eq}_{\mathsf{W}_2}] and tally comparison
      [\mathsf{le}_{\mathsf{N}_1}] in [\mu\mathsf{IPV}] (with standard-model specs via [\mu\mathsf{IPV}] soundness)
    - Theorem 4.5: [\mathsf{FP}]-Completeness over arbitrary inhabited inductive sorts
      via suffix-memoized dynamic-programming decoders [\mathsf{dec}_\tau] and Cobham's
      function algebra on [\mathsf{W}_2]
    - Example 4.7: Native propositional formulas, Rose-tree Gentzen [\mathsf{PK}] sequent
      derivations, constant-bounded proof checking, and Cook's propositional semantic
      reflection theorem [\mathsf{RFN}] in [\mu\mathsf{IPV}]. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory ExamplesFP SerializationFP.

Ltac solve_ctx ::=
  repeat (reflexivity || assumption ||
          lazymatch goal with
          | H : has_type ?G _ _ |- wf_ctx ?G = true => exact (has_type_wf_ctx _ _ _ H)
          | |- wf_ctx ?G = true =>
              tryif is_evar G then fail else (apply wf_ctx_cons; [solve_closed_ext |])
          end).

(* ========================================================================= *)
(** ** Part 1: Boolean Equality [\mathsf{eq}_{\mathsf{W}_2}] and Tally Comparison [\mathsf{le}_{\mathsf{N}_1}] *)
(* ========================================================================= *)

(** Every boolean term [b : \mathsf{2}] provably has norm [\underline{2}] in [\mu\mathsf{IPV}]. *)
Lemma norm_TyTwo_eq_2_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm b) (nat_tally 2)).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  eapply ND_OrE; [exact (two_exhaust_nd G Delta b HDel Hb) | |].
  - set (D1 := FmEq TyTwo b TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hb | apply has_type_False; exact Hctx] | exact HDel]).
    assert (Hf : has_type (TyTwo :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ _ _ Hf
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    eapply ipv_eq_trans; [exact Hc | apply norm_bit_eq_2_nd; [exact Hctx | exact HD1 | left; reflexivity]].
  - set (D1 := FmEq TyTwo b TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hb | apply has_type_True; exact Hctx] | exact HDel]).
    assert (Hf : has_type (TyTwo :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ _ _ Hf
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    eapply ipv_eq_trans; [exact Hc | apply norm_bit_eq_2_nd; [exact Hctx | exact HD1 | right; reflexivity]].
Qed.

Lemma norm_pair_TyTwo_eq_nd : forall G Delta sigma b y,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G y sigma ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmPair b y)) (TmSucc (TmSucc (TmSucc (TmNorm y))))).
Proof.
  intros G Delta sigma b y Hsig HDel Hb Hy.
  assert (Hp : muIPV_nd G Delta
                 (FmEq TyN1 (TmNorm (TmPair b y)) (TmSucc (TmAdd (TmNorm b) (TmNorm y)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyTwo sigma b y Hb Hy)]).
  pose proof (norm_TyTwo_eq_2_nd G Delta b HDel Hb) as Hnb.
  pose proof (add_nat_tally_l_nd 2 G Delta (TmNorm y) HDel (T_Norm _ _ _ Hy)) as Ha2.
  eapply ipv_eq_trans; [exact Hp |].
  apply ipv_succ_cong_nd.
  eapply ipv_eq_trans;
    [ apply ipv_add_cong_nd; [exact Hnb | apply ND_EqI; [exact HDel | eapply T_Norm; exact Hy]]
    | exact Ha2 ].
Qed.

Lemma norm_pair_TyTwo_mono_nd : forall G Delta sigma b1 b2 y1 y2,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G b1 TyTwo ->
  has_type G b2 TyTwo ->
  has_type G y1 sigma ->
  has_type G y2 sigma ->
  muIPV_nd G Delta (FmSub sigma sigma y1 y2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair b1 y1)) (TmNorm (TmPair b2 y2))).
Proof.
  intros G Delta sigma b1 b2 y1 y2 Hsig HDel Hb1 Hb2 Hy1 Hy2 Hsub.
  eapply ipv_sub_eq_l;
    [ apply ipv_eq_sym; exact (norm_pair_TyTwo_eq_nd G Delta sigma b1 y1 Hsig HDel Hb1 Hy1) |].
  eapply ipv_sub_eq_r;
    [ apply ipv_eq_sym; exact (norm_pair_TyTwo_eq_nd G Delta sigma b2 y2 Hsig HDel Hb2 Hy2) |].
  do 3 apply ipv_succ_mono.
  eapply ipv_norm_mono; exact Hsub.
Qed.

Lemma nil_sub_list_nd : forall G Delta tau u,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u (TyList tau) ->
  muIPV_nd G Delta (FmSub (TyList tau) (TyList tau) (TmNil tau) u).
Proof.
  intros G Delta tau u Htau HDel Hu.
  pose proof (ipv_inst1 G Delta (TyList tau) u _ HDel Hu (nil_sub_list_prv tau Htau)) as H.
  unfold fm_subst0 in H; cbn [fm_subst] in H; rewrite tm_subst_Nil in H; cbn [tm_subst scons] in H.
  exact H.
Qed.

(** *** Emptiness test [\mathsf{is\_nil}_\tau] on lists *)

Definition is_nil_list (tau : ty) (w : tm) : tm :=
  TmCase (TmOut w) TmTrue TmFalse.

Lemma has_type_is_nil_list : forall G tau w,
  is_closed tau = true ->
  has_type G w (TyList tau) ->
  has_type G (is_nil_list tau w) TyTwo.
Proof.
  intros G tau w Htau Hw.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  unfold is_nil_list.
  pose proof (T_Out G (FList tau) w Hw) as Hout.
  rewrite (unfold_mu_FList tau) in Hout.
  eapply T_Case;
    [ exact Hout
    | apply has_type_True; solve_ctx
    | apply has_type_False; solve_ctx ].
Qed.

Lemma tm_ren_is_nil_list : forall xi tau w,
  tm_ren xi (is_nil_list tau w) = is_nil_list tau (tm_ren xi w).
Proof. intros; reflexivity. Qed.

Lemma tm_subst_is_nil_list : forall sig tau w,
  tm_subst sig (is_nil_list tau w) = is_nil_list tau (tm_subst sig w).
Proof. intros; reflexivity. Qed.

Lemma is_nil_list_nil_nd : forall G Delta tau,
  is_closed tau = true ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (is_nil_list tau (TmNil tau)) TmTrue).
Proof.
  intros G Delta tau Htau Hctx HDel.
  assert (HcL : is_closed (TyList tau) = true) by (apply is_closed_TyList; exact Htau).
  assert (Hin : has_type G (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inl; [solve_closed | apply T_Unit; exact Hctx]).
  assert (Hb1 : muIPV_nd G Delta
                  (FmEq (unfold_mu (FList tau)) (TmOut (TmNil tau))
                        (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G (FList tau) _ HcL Hin)]).
  rewrite unfold_mu_FList in Hb1, Hin.
  assert (Hf : has_type (TySum TyOne (TyProd tau (TyList tau)) :: G)
                 (TmCase (TmVar 0) TmTrue TmFalse) TyTwo)
    by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_True; solve_ctx | apply has_type_False; solve_ctx]).
  pose proof (ipv_eq_cong G Delta _ TyTwo _ _ _ Hf Hb1) as Hc; unfold tm_subst0 in Hc; cbn [tm_subst] in Hc.
  assert (Hb2 : muIPV_nd G Delta
                  (FmEq TyTwo (TmCase (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) TmTrue TmFalse) TmTrue)).
  { pose proof (Ax_D3_BetaL Intuitionistic G TyOne (TyProd tau (TyList tau)) TyTwo TmUnit TmTrue TmFalse
                  ltac:(solve_closed) (T_Unit G Hctx)
                  (has_type_True (TyOne :: G) ltac:(solve_ctx))
                  (has_type_False (TyProd tau (TyList tau) :: G) ltac:(solve_ctx))) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  eapply ipv_eq_trans; [exact Hc | exact Hb2].
Qed.

Lemma is_nil_list_cons_nd : forall G Delta tau a w,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  muIPV_nd G Delta (FmEq TyTwo (is_nil_list tau (TmCons tau a w)) TmFalse).
Proof.
  intros G Delta tau a w Htau HDel Ha Hw.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  assert (HcL : is_closed (TyList tau) = true) by (apply is_closed_TyList; exact Htau).
  assert (Hin : has_type G (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | apply T_Pair; auto]).
  assert (Hb1 : muIPV_nd G Delta
                  (FmEq (unfold_mu (FList tau)) (TmOut (TmCons tau a w))
                        (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G (FList tau) _ HcL Hin)]).
  rewrite unfold_mu_FList in Hb1, Hin.
  assert (Hf : has_type (TySum TyOne (TyProd tau (TyList tau)) :: G)
                 (TmCase (TmVar 0) TmTrue TmFalse) TyTwo)
    by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_True; solve_ctx | apply has_type_False; solve_ctx]).
  pose proof (ipv_eq_cong G Delta _ TyTwo _ _ _ Hf Hb1) as Hc; unfold tm_subst0 in Hc; cbn [tm_subst] in Hc.
  assert (Hb2 : muIPV_nd G Delta
                  (FmEq TyTwo (TmCase (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) TmTrue TmFalse) TmFalse)).
  { pose proof (Ax_D3_BetaR Intuitionistic G TyOne (TyProd tau (TyProd tau (TyList tau))) TyTwo TmUnit TmTrue TmFalse) as Hdummy; clear Hdummy.
    pose proof (Ax_D3_BetaR Intuitionistic G TyOne (TyProd tau (TyList tau)) TyTwo (TmPair a w) TmTrue TmFalse
                  eq_refl (T_Pair _ _ _ _ _ Ha Hw)
                  (has_type_True (TyOne :: G) ltac:(solve_ctx))
                  (has_type_False (TyProd tau (TyList tau) :: G) ltac:(solve_ctx))) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst] in Hax; apply ND_Ax; [exact HDel | exact Hax]. }
  eapply ipv_eq_trans; [exact Hc | exact Hb2].
Qed.

Theorem is_nil_list_iff_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau]
    (FmIff (FmEq TyTwo (is_nil_list tau (TmVar 0)) TmTrue)
           (FmEq (TyList tau) (TmVar 0) (TmNil tau))).
Proof.
  intros tau Htau.
  assert (HcL : is_closed (TyList tau) = true) by (apply is_closed_TyList; exact Htau).
  apply (list_ind_apply [] tau
           (FmIff (FmEq TyTwo (is_nil_list tau (TmVar 0)) TmTrue)
                  (FmEq (TyList tau) (TmVar 0) (TmNil tau))) Htau).
  - apply WF_And; apply WF_Imp;
      [ apply WF_Eq; [apply has_type_is_nil_list; [exact Htau | apply T_Var; [solve_ctx | reflexivity]] | apply has_type_True; solve_ctx]
      | apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_Nil; solve_ctx]
      | apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_Nil; solve_ctx]
      | apply WF_Eq; [apply has_type_is_nil_list; [exact Htau | apply T_Var; [solve_ctx | reflexivity]] | apply has_type_True; solve_ctx] ].
  - unfold FmIff; solve_d0.
  - unfold fm_subst0, FmIff; cbn [fm_subst]; rewrite tm_subst_is_nil_list, tm_subst_Nil; cbn [tm_subst scons].
    apply ipv_iff_intro.
    + apply WF_Eq; [apply has_type_is_nil_list; [exact Htau | apply has_type_Nil; auto] | apply has_type_True; reflexivity].
    + apply WF_Eq; [apply has_type_Nil; auto | apply has_type_Nil; auto].
    + apply ND_EqI; [constructor; [apply WF_Eq; [apply has_type_is_nil_list; [exact Htau | apply has_type_Nil; auto] | apply has_type_True; reflexivity] | constructor] | apply has_type_Nil; auto].
    + apply is_nil_list_nil_nd; [exact Htau | reflexivity | constructor; [apply WF_Eq; [apply has_type_Nil; auto | apply has_type_Nil; auto] | constructor]].
  - unfold FmIff; cbn [fm_ren fm_subst]; rewrite !tm_ren_is_nil_list, !tm_subst_is_nil_list, !tm_ren_Nil, !tm_subst_Nil; cbn [tm_ren tm_subst up_ren scons].
    set (G2 := [TyList tau; tau]).
    assert (Hw : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Ha : has_type G2 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hcw : has_type G2 (TmCons tau (TmVar 1) (TmVar 0)) (TyList tau)) by (apply has_type_Cons; auto).
    set (IHf := FmAnd (FmImp (FmEq TyTwo (is_nil_list tau (TmVar 0)) TmTrue) (FmEq (TyList tau) (TmVar 0) (TmNil tau)))
                      (FmImp (FmEq (TyList tau) (TmVar 0) (TmNil tau)) (FmEq TyTwo (is_nil_list tau (TmVar 0)) TmTrue))).
    assert (HD2 : Forall (wf_fm G2) [IHf]).
    { constructor; [| constructor].
      apply WF_And; apply WF_Imp;
        [ apply WF_Eq; [apply has_type_is_nil_list; auto | apply has_type_True; solve_ctx]
        | apply WF_Eq; [exact Hw | apply has_type_Nil; solve_ctx]
        | apply WF_Eq; [exact Hw | apply has_type_Nil; solve_ctx]
        | apply WF_Eq; [apply has_type_is_nil_list; auto | apply has_type_True; solve_ctx] ]. }
    apply ipv_iff_intro.
    + apply WF_Eq; [apply has_type_is_nil_list; auto | apply has_type_True; solve_ctx].
    + apply WF_Eq; [exact Hcw | apply has_type_Nil; solve_ctx].
    + set (D3 := FmEq TyTwo (is_nil_list tau (TmCons tau (TmVar 1) (TmVar 0))) TmTrue :: [IHf]).
      assert (HD3 : Forall (wf_fm G2) D3)
        by (constructor; [apply WF_Eq; [apply has_type_is_nil_list; auto | apply has_type_True; solve_ctx] | exact HD2]).
      apply ND_BotE; [apply WF_Eq; [exact Hcw | apply has_type_Nil; solve_ctx] |].
      eapply nd_not_elim; [apply false_neq_true_nd; [solve_ctx | exact HD3] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, is_nil_list_cons_nd; [exact Htau | exact HD3 | exact Ha | exact Hw]
        | apply ND_Hyp; [solve_ctx | exact HD3 | left; reflexivity] ].
    + set (D3 := FmEq (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (TmNil tau) :: [IHf]).
      assert (HD3 : Forall (wf_fm G2) D3)
        by (constructor; [apply WF_Eq; [exact Hcw | apply has_type_Nil; solve_ctx] | exact HD2]).
      apply ND_BotE; [apply WF_Eq; [apply has_type_is_nil_list; auto | apply has_type_True; solve_ctx] |].
      eapply nil_neq_cons_nd; [exact Htau | apply ipv_eq_sym, ND_Hyp; [solve_ctx | exact HD3 | left; reflexivity]].
Qed.

Lemma is_nil_list_iff_nd : forall G Delta tau w,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G w (TyList tau) ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (is_nil_list tau w) TmTrue)
           (FmEq (TyList tau) w (TmNil tau))).
Proof.
  intros G Delta tau w Htau HDel Hw.
  pose proof (ipv_inst1 G Delta (TyList tau) w _ HDel Hw (is_nil_list_iff_prv tau Htau)) as H.
  unfold fm_subst0, FmIff in H; cbn [fm_subst] in H;
    rewrite !tm_subst_is_nil_list, !tm_subst_Nil in H; cbn [tm_subst scons] in H; exact H.
Qed.

(** *** Zero-Bound-Independence Bit-Peeling [\mathsf{peel\_W2}] and [\mathsf{eq\_W2\_tm}] *)

Definition TyPeelSt : ty := TyProd TyTwo TyW2.

Definition peel_step : tm :=
  TmCase (TmOut (TmSnd (TmSnd (TmVar 0))))
    (TmPair TmFalse (TmNil TyTwo))
    (TmPair
      (TmAndB (TmFst (TmSnd (TmVar 1)))
              (TmEqTwo (TmFst (TmVar 1)) (TmFst (TmVar 0))))
      (TmSnd (TmVar 0))).

Lemma has_type_peel_step : forall G,
  wf_ctx G = true ->
  has_type (TyProd TyTwo TyPeelSt :: G) peel_step TyPeelSt.
Proof.
  intros G Hctx; unfold peel_step, TyPeelSt.
  assert (Hz : has_type (TyProd TyTwo (TyProd TyTwo TyW2) :: G) (TmVar 0) (TyProd TyTwo (TyProd TyTwo TyW2)))
    by (apply T_Var; [solve_ctx | reflexivity]).
  pose proof (T_Out _ (FList TyTwo) _ (T_Snd _ _ _ _ (T_Snd _ _ _ _ Hz))) as Hout.
  rewrite (unfold_mu_FList TyTwo) in Hout.
  eapply T_Case; [exact Hout | |].
  - apply T_Pair; [apply has_type_False; solve_ctx | apply has_type_Nil; solve_ctx].
  - set (G2 := TyProd TyTwo TyW2 :: TyProd TyTwo (TyProd TyTwo TyW2) :: G).
    assert (Hp : has_type G2 (TmVar 0) (TyProd TyTwo TyW2)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hz1 : has_type G2 (TmVar 1) (TyProd TyTwo (TyProd TyTwo TyW2))) by (apply T_Var; [solve_ctx | reflexivity]).
    apply T_Pair.
    + apply has_type_AndB;
        [ eapply T_Fst; eapply T_Snd; exact Hz1
        | apply has_type_EqTwo; [eapply T_Fst; exact Hz1 | eapply T_Fst; exact Hp] ].
    + eapply T_Snd; exact Hp.
Qed.

Lemma peel_step_ren : forall xi,
  tm_ren (up_ren xi) peel_step = peel_step.
Proof.
  intro xi; exact (closed1_ren_up _ _ peel_step xi (has_type_peel_step [] eq_refl)).
Qed.

Lemma peel_step_subst : forall sig,
  tm_subst (up_tm sig) peel_step = peel_step.
Proof.
  intro sig; exact (closed1_subst_up _ _ peel_step sig (has_type_peel_step [] eq_refl)).
Qed.

Definition peel_W2 (u v : tm) : tm :=
  TmListCata TyTwo TyPeelSt u (TmPair TmTrue v) peel_step (TmPair TmTrue v).

Lemma has_type_peel_W2 : forall G u v,
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  has_type G (peel_W2 u v) TyPeelSt.
Proof.
  intros G u v Hu Hv.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold peel_W2; eapply has_type_ListCata with (rho_b := TyPeelSt);
    [ reflexivity | reflexivity | exact Hu
    | apply T_Pair; [apply has_type_True; exact Hctx | exact Hv]
    | apply has_type_peel_step; exact Hctx
    | apply T_Pair; [apply has_type_True; exact Hctx | exact Hv] ].
Qed.

Lemma tm_ren_peel_W2 : forall xi u v,
  tm_ren xi (peel_W2 u v) = peel_W2 (tm_ren xi u) (tm_ren xi v).
Proof.
  intros xi u v; unfold peel_W2.
  rewrite tm_ren_ListCata, peel_step_ren; reflexivity.
Qed.

Lemma tm_subst_peel_W2 : forall sig u v,
  tm_subst sig (peel_W2 u v) = peel_W2 (tm_subst sig u) (tm_subst sig v).
Proof.
  intros sig u v; unfold peel_W2.
  rewrite tm_subst_ListCata, peel_step_subst; reflexivity.
Qed.

Lemma peel_W2_nil_nd : forall G Delta v,
  Forall (wf_fm G) Delta ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmEq TyPeelSt (peel_W2 (TmNil TyTwo) v) (TmPair TmTrue v)).
Proof.
  intros G Delta v HDel Hv.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  assert (Hb : has_type G (TmPair TmTrue v) TyPeelSt)
    by (apply T_Pair; [apply has_type_True; exact Hctx | exact Hv]).
  unfold peel_W2; apply list_cata_beta_nil_nd with (rho_b := TyPeelSt);
    [ reflexivity | reflexivity | exact HDel | exact Hb | apply has_type_peel_step; exact Hctx | exact Hb
    | apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; exact Hb] ].
Qed.

Lemma peel_step_on_nil_nd : forall G Delta b ok,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G ok TyTwo ->
  muIPV_nd G Delta
    (FmEq TyPeelSt
      (tm_subst0 (TmPair b (TmPair ok (TmNil TyTwo))) peel_step)
      (TmPair TmFalse (TmNil TyTwo))).
Proof.
  intros G Delta b ok HDel Hb Hok.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; auto).
  assert (Hst : has_type G (TmPair ok (TmNil TyTwo)) TyPeelSt) by (apply T_Pair; auto).
  assert (Hp : has_type G (TmPair b (TmPair ok (TmNil TyTwo))) (TyProd TyTwo TyPeelSt)) by (apply T_Pair; auto).
  assert (Hsnd1 : muIPV_nd G Delta (FmEq TyPeelSt (TmSnd (TmPair b (TmPair ok (TmNil TyTwo)))) (TmPair ok (TmNil TyTwo))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyPeelSt _ _ Hb Hst)]).
  assert (Hsnd2 : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair ok (TmNil TyTwo))) (TmNil TyTwo)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2 _ _ Hok Hnil)]).
  assert (Hf_s : has_type (TyPeelSt :: G) (TmSnd (TmVar 0)) TyW2)
    by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyPeelSt TyW2 _ _ _ Hf_s Hsnd1) as Hc1; unfold tm_subst0 in Hc1; simpl in Hc1.
  assert (Hsnd12 : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmSnd (TmPair b (TmPair ok (TmNil TyTwo))))) (TmNil TyTwo)))
    by (eapply ipv_eq_trans; [exact Hc1 | exact Hsnd2]).
  assert (Hin : has_type G (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) (unfold_mu (FList TyTwo)))
    by (rewrite unfold_mu_FList; apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  assert (Hout_nil : muIPV_nd G Delta
                       (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmNil TyTwo)) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G (FList TyTwo) _ eq_refl Hin)]).
  rewrite unfold_mu_FList in Hin, Hout_nil.
  assert (Hf_o : has_type (TyW2 :: G) (TmOut (TmVar 0)) (TySum TyOne (TyProd TyTwo TyW2))).
  { pose proof (T_Out (TyW2 :: G) (FList TyTwo) (TmVar 0) (T_Var (TyW2 :: G) 0 TyW2 ltac:(solve_ctx) eq_refl)) as Ho.
    rewrite unfold_mu_FList in Ho; exact Ho. }
  pose proof (ipv_eq_cong G Delta TyW2 _ _ _ _ Hf_o Hsnd12) as Hco; unfold tm_subst0 in Hco; simpl in Hco.
  assert (Hout_eq : muIPV_nd G Delta
                      (FmEq (TySum TyOne (TyProd TyTwo TyW2))
                        (TmOut (TmSnd (TmSnd (TmPair b (TmPair ok (TmNil TyTwo))))))
                        (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)))
    by (eapply ipv_eq_trans; [exact Hco | exact Hout_nil]).
  set (arg := TmPair b (TmPair ok (TmNil TyTwo))).
  set (brR := TmPair (TmAndB (TmFst (TmSnd (tm_shift arg))) (TmEqTwo (TmFst (tm_shift arg)) (TmFst (TmVar 0)))) (TmSnd (TmVar 0))).
  assert (HbrR : has_type (TyProd TyTwo TyW2 :: G) brR TyPeelSt).
  { unfold brR; apply T_Pair.
    - apply has_type_AndB;
        [ eapply T_Fst; eapply T_Snd; apply has_type_weaken; [reflexivity | exact Hp]
        | apply has_type_EqTwo; [eapply T_Fst; apply has_type_weaken; [reflexivity | exact Hp] | eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]] ].
    - eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]. }
  assert (Hf_case : has_type (TySum TyOne (TyProd TyTwo TyW2) :: G)
                      (TmCase (TmVar 0) (TmPair TmFalse (TmNil TyTwo)) (tm_ren (up_ren S) brR)) TyPeelSt).
  { eapply T_Case.
    - apply T_Var; [solve_ctx | reflexivity].
    - apply T_Pair; [apply has_type_False; solve_ctx | apply has_type_Nil; solve_ctx].
    - apply (has_type_ren (TyProd TyTwo TyW2 :: G) (TyProd TyTwo TyW2 :: TySum TyOne (TyProd TyTwo TyW2) :: G)
               (up_ren S) brR TyPeelSt HbrR); [solve_ctx | intros [|k] a Hk; exact Hk]. }
  pose proof (ipv_eq_cong G Delta _ TyPeelSt _ _ _ Hf_case Hout_eq) as Hcc.
  assert (Hsub_brR : forall w,
    tm_subst (up_tm (scons w TmVar)) (tm_ren (up_ren S) brR) = brR)
    by (intro w; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  unfold tm_subst0 in Hcc; cbn [tm_subst] in Hcc; rewrite !Hsub_brR in Hcc.
  change (muIPV_nd G Delta
            (FmEq TyPeelSt (tm_subst0 arg peel_step)
              (TmCase (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) (TmPair TmFalse (TmNil TyTwo)) brR))) in Hcc.
  pose proof (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyTwo TyW2) TyPeelSt TmUnit
                (TmPair TmFalse (TmNil TyTwo)) brR eq_refl (T_Unit G Hctx)
                (T_Pair (TyOne :: G) _ _ _ _ (has_type_False (TyOne :: G) ltac:(solve_ctx)) (has_type_Nil (TyOne :: G) TyTwo eq_refl ltac:(solve_ctx)))
                HbrR) as Hax.
  change (tm_subst0 TmUnit (TmPair TmFalse (TmNil TyTwo))) with (TmPair TmFalse (TmNil TyTwo)) in Hax.
  eapply ipv_eq_trans; [exact Hcc | apply ND_Ax; [exact HDel | exact Hax]].
Qed.

Lemma tm_subst_AndB : forall sig a b,
  tm_subst sig (TmAndB a b) = TmAndB (tm_subst sig a) (tm_subst sig b).
Proof.
  intros sig a b; unfold TmAndB, TmFalse; cbn [tm_subst]; rewrite !up_tm_tm_shift; reflexivity.
Qed.

Lemma tm_subst_EqTwo : forall sig a b,
  tm_subst sig (TmEqTwo a b) = TmEqTwo (tm_subst sig a) (tm_subst sig b).
Proof.
  intros sig a b; unfold TmEqTwo, TmNotB, TmTrue, TmFalse; cbn [tm_subst];
    rewrite !up_tm_tm_shift; cbn [tm_subst]; reflexivity.
Qed.

Lemma peel_step_on_cons_nd : forall G Delta b ok c tl,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G ok TyTwo ->
  has_type G c TyTwo ->
  has_type G tl TyW2 ->
  muIPV_nd G Delta
    (FmEq TyPeelSt
      (tm_subst0 (TmPair b (TmPair ok (TmCons TyTwo c tl))) peel_step)
      (TmPair (TmAndB ok (TmEqTwo b c)) tl)).
Proof.
  intros G Delta b ok c tl HDel Hb Hok Hc Htl.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hcons : has_type G (TmCons TyTwo c tl) TyW2) by (apply has_type_Cons; auto).
  assert (Hst : has_type G (TmPair ok (TmCons TyTwo c tl)) TyPeelSt) by (apply T_Pair; auto).
  set (arg := TmPair b (TmPair ok (TmCons TyTwo c tl))).
  assert (Hp : has_type G arg (TyProd TyTwo TyPeelSt)) by (apply T_Pair; auto).
  assert (Hsnd1 : muIPV_nd G Delta (FmEq TyPeelSt (TmSnd arg) (TmPair ok (TmCons TyTwo c tl))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyPeelSt _ _ Hb Hst)]).
  assert (Hsnd2 : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair ok (TmCons TyTwo c tl))) (TmCons TyTwo c tl)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2 _ _ Hok Hcons)]).
  assert (Hf_s : has_type (TyPeelSt :: G) (TmSnd (TmVar 0)) TyW2)
    by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyPeelSt TyW2 _ _ _ Hf_s Hsnd1) as Hc1; unfold tm_subst0 in Hc1; simpl in Hc1.
  assert (Hsnd12 : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmSnd arg)) (TmCons TyTwo c tl)))
    by (eapply ipv_eq_trans; [exact Hc1 | exact Hsnd2]).
  assert (Hin : has_type G (TmInr TyOne (TyProd TyTwo TyW2) (TmPair c tl)) (unfold_mu (FList TyTwo)))
    by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | apply T_Pair; auto]).
  assert (Hout_c : muIPV_nd G Delta
                     (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmCons TyTwo c tl))
                           (TmInr TyOne (TyProd TyTwo TyW2) (TmPair c tl))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G (FList TyTwo) _ eq_refl Hin)]).
  rewrite unfold_mu_FList in Hin, Hout_c.
  assert (Hf_o : has_type (TyW2 :: G) (TmOut (TmVar 0)) (TySum TyOne (TyProd TyTwo TyW2))).
  { pose proof (T_Out (TyW2 :: G) (FList TyTwo) (TmVar 0) (T_Var (TyW2 :: G) 0 TyW2 ltac:(solve_ctx) eq_refl)) as Ho.
    rewrite unfold_mu_FList in Ho; exact Ho. }
  pose proof (ipv_eq_cong G Delta TyW2 _ _ _ _ Hf_o Hsnd12) as Hco; unfold tm_subst0 in Hco; simpl in Hco.
  assert (Hout_eq : muIPV_nd G Delta
                      (FmEq (TySum TyOne (TyProd TyTwo TyW2))
                        (TmOut (TmSnd (TmSnd arg)))
                        (TmInr TyOne (TyProd TyTwo TyW2) (TmPair c tl))))
    by (eapply ipv_eq_trans; [exact Hco | exact Hout_c]).
  set (brR := TmPair (TmAndB (TmFst (TmSnd (tm_shift arg))) (TmEqTwo (TmFst (tm_shift arg)) (TmFst (TmVar 0)))) (TmSnd (TmVar 0))).
  assert (HbrR : has_type (TyProd TyTwo TyW2 :: G) brR TyPeelSt).
  { unfold brR; apply T_Pair.
    - apply has_type_AndB;
        [ eapply T_Fst; eapply T_Snd; apply has_type_weaken; [reflexivity | exact Hp]
        | apply has_type_EqTwo; [eapply T_Fst; apply has_type_weaken; [reflexivity | exact Hp] | eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]] ].
    - eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]. }
  assert (Hf_case : has_type (TySum TyOne (TyProd TyTwo TyW2) :: G)
                      (TmCase (TmVar 0) (TmPair TmFalse (TmNil TyTwo)) (tm_ren (up_ren S) brR)) TyPeelSt).
  { eapply T_Case.
    - apply T_Var; [solve_ctx | reflexivity].
    - apply T_Pair; [apply has_type_False; solve_ctx | apply has_type_Nil; solve_ctx].
    - apply (has_type_ren (TyProd TyTwo TyW2 :: G) (TyProd TyTwo TyW2 :: TySum TyOne (TyProd TyTwo TyW2) :: G)
               (up_ren S) brR TyPeelSt HbrR); [solve_ctx | intros [|k] a Hk; exact Hk]. }
  pose proof (ipv_eq_cong G Delta _ TyPeelSt _ _ _ Hf_case Hout_eq) as Hcc.
  assert (Hsub_brR : forall w,
    tm_subst (up_tm (scons w TmVar)) (tm_ren (up_ren S) brR) = brR)
    by (intro w; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  unfold tm_subst0 in Hcc; cbn [tm_subst] in Hcc; rewrite !Hsub_brR in Hcc.
  change (muIPV_nd G Delta
            (FmEq TyPeelSt (tm_subst0 arg peel_step)
              (TmCase (TmInr TyOne (TyProd TyTwo TyW2) (TmPair c tl)) (TmPair TmFalse (TmNil TyTwo)) brR))) in Hcc.
  pose proof (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyTwo TyW2) TyPeelSt (TmPair c tl)
                (TmPair TmFalse (TmNil TyTwo)) brR eq_refl (T_Pair _ _ _ _ _ Hc Htl)
                (T_Pair (TyOne :: G) _ _ _ _ (has_type_False (TyOne :: G) ltac:(solve_ctx)) (has_type_Nil (TyOne :: G) TyTwo eq_refl ltac:(solve_ctx)))
                HbrR) as Hax.
  assert (Hsub_rhs : tm_subst0 (TmPair c tl) brR =
    TmPair (TmAndB (TmFst (TmSnd arg)) (TmEqTwo (TmFst arg) (TmFst (TmPair c tl)))) (TmSnd (TmPair c tl))).
  { unfold brR, tm_subst0; cbn [tm_subst]; rewrite tm_subst_AndB, tm_subst_EqTwo;
      cbn [tm_subst scons]; rewrite !tm_subst_scons_shift; reflexivity. }
  rewrite Hsub_rhs in Hax.
  assert (Hok_eq : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmSnd arg)) ok)).
  { assert (Hf1 : has_type (TyPeelSt :: G) (TmFst (TmVar 0)) TyTwo)
      by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta TyPeelSt TyTwo _ _ _ Hf1 Hsnd1) as Hk1; unfold tm_subst0 in Hk1; simpl in Hk1.
    eapply ipv_eq_trans; [exact Hk1 | apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyTwo TyW2 _ _ Hok Hcons)]]. }
  assert (Hb_eq : muIPV_nd G Delta (FmEq TyTwo (TmFst arg) b))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyTwo TyPeelSt _ _ Hb Hst)]).
  assert (Hc_eq : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair c tl)) c))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyTwo TyW2 _ _ Hc Htl)]).
  assert (Htl_eq : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair c tl)) tl))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2 _ _ Hc Htl)]).
  assert (Heqt_eq : muIPV_nd G Delta (FmEq TyTwo (TmEqTwo (TmFst arg) (TmFst (TmPair c tl))) (TmEqTwo b c))).
  { assert (Hfe1 : has_type (TyTwo :: G) (TmEqTwo (TmVar 0) (tm_shift (TmFst (TmPair c tl)))) TyTwo)
      by (apply has_type_EqTwo; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Fst; apply T_Pair; [exact Hc | exact Htl]]]).
    pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hfe1 Hb_eq) as He1;
      unfold tm_subst0 in He1; rewrite !tm_subst_EqTwo in He1; cbn [tm_subst scons] in He1; rewrite !tm_subst_scons_shift in He1.
    assert (Hfe2 : has_type (TyTwo :: G) (TmEqTwo (tm_shift b) (TmVar 0)) TyTwo)
      by (apply has_type_EqTwo; [apply has_type_weaken; [reflexivity | exact Hb] | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hfe2 Hc_eq) as He2;
      unfold tm_subst0 in He2; rewrite !tm_subst_EqTwo in He2; cbn [tm_subst scons] in He2; rewrite !tm_subst_scons_shift in He2.
    eapply ipv_eq_trans; [exact He1 | exact He2]. }
  assert (Hand_eq : muIPV_nd G Delta
                      (FmEq TyTwo (TmAndB (TmFst (TmSnd arg)) (TmEqTwo (TmFst arg) (TmFst (TmPair c tl))))
                                  (TmAndB ok (TmEqTwo b c)))).
  { assert (Hfa1 : has_type (TyTwo :: G) (TmAndB (TmVar 0) (tm_shift (TmEqTwo (TmFst arg) (TmFst (TmPair c tl))))) TyTwo)
      by (apply has_type_AndB; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | apply has_type_EqTwo; [eapply T_Fst; exact Hp | eapply T_Fst; apply T_Pair; [exact Hc | exact Htl]]]]).
    pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hfa1 Hok_eq) as Ha1;
      unfold tm_subst0 in Ha1; rewrite !tm_subst_AndB in Ha1; cbn [tm_subst scons] in Ha1; rewrite !tm_subst_scons_shift in Ha1.
    assert (Hfa2 : has_type (TyTwo :: G) (TmAndB (tm_shift ok) (TmVar 0)) TyTwo)
      by (apply has_type_AndB; [apply has_type_weaken; [reflexivity | exact Hok] | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hfa2 Heqt_eq) as Ha2;
      unfold tm_subst0 in Ha2; rewrite !tm_subst_AndB in Ha2; cbn [tm_subst scons] in Ha2; rewrite !tm_subst_scons_shift in Ha2.
    eapply ipv_eq_trans; [exact Ha1 | exact Ha2]. }
  eapply ipv_eq_trans; [exact Hcc |].
  eapply ipv_eq_trans; [apply ND_Ax; [exact HDel | exact Hax] |].
  apply ipv_pair_cong_nd; [exact Hand_eq | exact Htl_eq].
Qed.

(** By 1-step list induction on [rem : \mathsf{W}_2], whenever [rem \sqsubseteq v],
    [peel_step(b, (ok, rem))] has norm [\sqsubseteq \|(tt, v)\|] and second projection [\sqsubseteq v]. *)
Lemma peel_step_inv_prv :
  muIPV_prv [TyW2; TyTwo; TyTwo; TyW2]
    (FmImp (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3))
      (FmAnd
        (FmSub TyN1 TyN1
          (TmNorm (tm_subst0 (TmPair (TmVar 2) (TmPair (TmVar 1) (TmVar 0))) peel_step))
          (TmNorm (TmPair TmTrue (TmVar 3))))
        (FmSub TyW2 TyW2
          (TmSnd (tm_subst0 (TmPair (TmVar 2) (TmPair (TmVar 1) (TmVar 0))) peel_step))
          (TmVar 3)))).
Proof.
  set (G0 := [TyTwo; TyTwo; TyW2]).
  set (phi :=
    FmImp (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3))
      (FmAnd
        (FmSub TyN1 TyN1
          (TmNorm (tm_subst0 (TmPair (TmVar 2) (TmPair (TmVar 1) (TmVar 0))) peel_step))
          (TmNorm (TmPair TmTrue (TmVar 3))))
        (FmSub TyW2 TyW2
          (TmSnd (tm_subst0 (TmPair (TmVar 2) (TmPair (TmVar 1) (TmVar 0))) peel_step))
          (TmVar 3)))).
  apply (list_ind_apply G0 TyTwo phi eq_refl).
  - assert (Hres : has_type (TyW2 :: G0)
                     (tm_subst0 (TmPair (TmVar 2) (TmPair (TmVar 1) (TmVar 0))) peel_step) TyPeelSt).
    { eapply has_type_subst0_tm;
        [ apply has_type_peel_step; solve_ctx
        | apply T_Pair; [apply T_Var; [solve_ctx | reflexivity] | apply T_Pair; [apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]] ]. }
    apply WF_Imp; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]] |].
    apply WF_And.
    + apply WF_Sub; [eapply T_Norm; exact Hres | eapply T_Norm; apply T_Pair; [apply has_type_True; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]].
    + apply WF_Sub; [eapply T_Snd; exact Hres | apply T_Var; [solve_ctx | reflexivity]].
  - solve_d0.
  - (* Base rem = [] *)
    unfold phi, fm_subst0; cbn [fm_subst]; rewrite tm_subst_Norm.
    rewrite (closed1_subst0_subst _ _ peel_step _ _ (has_type_peel_step [] eq_refl)).
    cbn [tm_subst scons].
    assert (Hok : has_type G0 (TmVar 0) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hb : has_type G0 (TmVar 1) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hv : has_type G0 (TmVar 2) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hnil : has_type G0 (TmNil TyTwo) TyW2) by (apply has_type_Nil; solve_ctx).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D1 := [FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 2)]).
    assert (HD1 : Forall (wf_fm G0) D1) by (constructor; [apply WF_Sub; auto | constructor]).
    pose proof (peel_step_on_nil_nd G0 D1 (TmVar 1) (TmVar 0) HD1 Hb Hok) as Heq.
    assert (Hnil_v : muIPV_nd G0 D1 (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 2)))
      by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
    apply ND_AndI.
    + assert (Hfn : has_type (TyPeelSt :: G0) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G0 D1 TyPeelSt TyN1 _ _ _ Hfn Heq) as Hneq; unfold tm_subst0 in Hneq; simpl in Hneq.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hneq |].
      apply (norm_pair_TyTwo_mono_nd _ _ TyW2); [reflexivity | exact HD1 | apply has_type_False; solve_ctx | apply has_type_True; solve_ctx | exact Hnil | exact Hv | exact Hnil_v].
    + assert (Hfs : has_type (TyPeelSt :: G0) (TmSnd (TmVar 0)) TyW2)
        by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G0 D1 TyPeelSt TyW2 _ _ _ Hfs Heq) as Hseq; unfold tm_subst0 in Hseq; simpl in Hseq.
      assert (Hsnd_p : muIPV_nd G0 D1 (FmEq TyW2 (TmSnd (TmPair TmFalse (TmNil TyTwo))) (TmNil TyTwo)))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D2_Snd Intuitionistic G0 TyTwo TyW2 _ _ (has_type_False G0 ltac:(solve_ctx)) Hnil)]).
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hseq | exact Hsnd_p] | exact Hnil_v].
  - (* Step rem = c :: tl *)
    unfold phi at 2; cbn [fm_subst]; rewrite tm_subst_Norm.
    rewrite (closed1_subst0_subst _ _ peel_step _ _ (has_type_peel_step [] eq_refl)).
    cbn [tm_subst scons].
    set (G2 := TyW2 :: TyTwo :: G0).
    assert (Htl : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hc : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hok : has_type G2 (TmVar 2) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hb : has_type G2 (TmVar 3) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hv : has_type G2 (TmVar 4) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hcw : has_type G2 (TmCons TyTwo (TmVar 1) (TmVar 0)) TyW2) by (apply has_type_Cons; auto).
    assert (HwIH : wf_fm G2 (fm_ren (up_ren S) phi)).
    { apply (wf_fm_ren (TyW2 :: G0) G2 (up_ren S) phi); [| solve_ctx | intros [|k] a Hk; exact Hk].
      assert (Hr0 : has_type (TyW2 :: G0) (tm_subst0 (TmPair (TmVar 2) (TmPair (TmVar 1) (TmVar 0))) peel_step) TyPeelSt)
        by (eapply has_type_subst0_tm; [apply has_type_peel_step; solve_ctx | apply T_Pair; [apply T_Var; [solve_ctx | reflexivity] | apply T_Pair; [apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]]]).
      apply WF_Imp; [apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] |].
      apply WF_And; [apply WF_Sub; [eapply T_Norm; exact Hr0 | eapply T_Norm; apply T_Pair; [apply has_type_True; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]]
                    | apply WF_Sub; [eapply T_Snd; exact Hr0 | apply T_Var; [solve_ctx | reflexivity]]]. }
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D2 := [FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 4); fm_ren (up_ren S) phi]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Sub; auto | constructor; [exact HwIH | constructor]]).
    pose proof (peel_step_on_cons_nd G2 D2 (TmVar 3) (TmVar 2) (TmVar 1) (TmVar 0) HD2 Hb Hok Hc Htl) as Heq.
    assert (Htl_v : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) (TmVar 4))).
    { eapply ipv_sub_trans;
        [ apply tl_sub_cons_nd; [exact HD2 | exact Hc | exact Htl]
        | apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity] ]. }
    assert (Hok' : has_type G2 (TmAndB (TmVar 2) (TmEqTwo (TmVar 3) (TmVar 1))) TyTwo)
      by (apply has_type_AndB; [exact Hok | apply has_type_EqTwo; auto]).
    apply ND_AndI.
    + assert (Hfn : has_type (TyPeelSt :: G2) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G2 D2 TyPeelSt TyN1 _ _ _ Hfn Heq) as Hneq; unfold tm_subst0 in Hneq; simpl in Hneq.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hneq |].
      apply (norm_pair_TyTwo_mono_nd _ _ TyW2); [reflexivity | exact HD2 | exact Hok' | apply has_type_True; solve_ctx | exact Htl | exact Hv | exact Htl_v].
    + assert (Hfs : has_type (TyPeelSt :: G2) (TmSnd (TmVar 0)) TyW2)
        by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G2 D2 TyPeelSt TyW2 _ _ _ Hfs Heq) as Hseq; unfold tm_subst0 in Hseq; simpl in Hseq.
      assert (Hsnd_p : muIPV_nd G2 D2 (FmEq TyW2 (TmSnd (TmPair (TmAndB (TmVar 2) (TmEqTwo (TmVar 3) (TmVar 1))) (TmVar 0))) (TmVar 0)))
        by (apply ND_Ax; [exact HD2 | apply (Ax_D2_Snd Intuitionistic G2 TyTwo TyW2 _ _ Hok' Htl)]).
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hseq | exact Hsnd_p] | exact Htl_v].
Qed.

Lemma peel_step_inv_nd : forall G Delta b rec v,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G rec TyPeelSt ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 (TmSnd rec) v) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair b rec) peel_step)) (TmNorm (TmPair TmTrue v))) /\
  muIPV_nd G Delta
    (FmSub TyW2 TyW2 (TmSnd (tm_subst0 (TmPair b rec) peel_step)) v).
Proof.
  intros G Delta b rec v HDel Hb Hrec Hv Hsub.
  pose proof (ipv_inst4 G Delta TyW2 TyTwo TyTwo TyW2 (TmSnd rec) (TmFst rec) b v _
                HDel (T_Snd _ _ _ _ Hrec) (T_Fst _ _ _ _ Hrec) Hb Hv peel_step_inv_prv) as H0.
  cbn [fm_subst] in H0; rewrite !tm_subst_Norm in H0;
    rewrite !(closed1_subst0_subst _ _ peel_step _ _ (has_type_peel_step [] eq_refl)) in H0;
    cbn [tm_subst scons] in H0.
  pose proof (ND_ImpE _ _ G Delta _ _ H0 Hsub) as H1.
  assert (Heta : muIPV_nd G Delta (FmEq TyPeelSt (TmPair (TmFst rec) (TmSnd rec)) rec))
    by (apply ipv_eq_sym, ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyTwo TyW2 rec Hrec)]).
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hf : has_type (TyPeelSt :: G)
                 (tm_subst0 (TmPair (tm_shift b) (TmVar 0)) peel_step) TyPeelSt)
    by (eapply has_type_subst0_tm; [apply has_type_peel_step; solve_ctx | apply T_Pair; [apply has_type_weaken; [reflexivity | exact Hb] | apply T_Var; [solve_ctx | reflexivity]]]).
  pose proof (ipv_eq_cong G Delta TyPeelSt TyPeelSt _ _ _ Hf Heta) as Hc.
  unfold tm_subst0 in Hc at 1 3;
    rewrite !(closed1_subst0_subst _ _ peel_step _ _ (has_type_peel_step [] eq_refl)) in Hc;
    cbn [tm_subst scons] in Hc; rewrite !tm_subst_scons_shift in Hc.
  split.
  - assert (Hfn : has_type (TyPeelSt :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta TyPeelSt TyN1 _ _ _ Hfn Hc) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
    eapply ipv_sub_eq_l; [exact Hnc | exact (ND_AndE1 _ _ _ _ _ _ H1)].
  - assert (Hfs : has_type (TyPeelSt :: G) (TmSnd (TmVar 0)) TyW2)
      by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta TyPeelSt TyW2 _ _ _ Hfs Hc) as Hsc; unfold tm_subst0 in Hsc; simpl in Hsc.
    eapply ipv_sub_eq_l; [exact Hsc | exact (ND_AndE2 _ _ _ _ _ _ H1)].
Qed.

Lemma tm_ren_Snd : forall xi x, tm_ren xi (TmSnd x) = TmSnd (tm_ren xi x).
Proof. intros; reflexivity. Qed.

Lemma tm_subst_Snd : forall sig x, tm_subst sig (TmSnd x) = TmSnd (tm_subst sig x).
Proof. intros; reflexivity. Qed.

Theorem peel_W2_snd_sub_prv :
  muIPV_prv [TyW2; TyW2]
    (FmSub TyW2 TyW2 (TmSnd (peel_W2 (TmVar 0) (TmVar 1))) (TmVar 1)).
Proof.
  apply (list_ind_apply [TyW2] TyTwo
           (FmSub TyW2 TyW2 (TmSnd (peel_W2 (TmVar 0) (TmVar 1))) (TmVar 1)) eq_refl).
  - apply WF_Sub;
      [ eapply T_Snd; apply has_type_peel_W2; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
      | apply T_Var; [solve_ctx | reflexivity] ].
  - solve_d0.
  - unfold fm_subst0; cbn [fm_subst]; rewrite tm_subst_Snd, tm_subst_peel_W2; cbn [tm_subst scons].
    assert (Hv : has_type [TyW2] (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    pose proof (peel_W2_nil_nd [TyW2] [] (TmVar 0) (Forall_nil _) Hv) as Hnil.
    assert (Hfs : has_type (TyPeelSt :: [TyW2]) (TmSnd (TmVar 0)) TyW2)
      by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong [TyW2] [] TyPeelSt TyW2 _ _ _ Hfs Hnil) as Hc; unfold tm_subst0 in Hc; simpl in Hc.
    assert (Hsnd : muIPV_nd [TyW2] [] (FmEq TyW2 (TmSnd (TmPair TmTrue (TmVar 0))) (TmVar 0)))
      by (apply ND_Ax; [constructor | apply (Ax_D2_Snd Intuitionistic [TyW2] TyTwo TyW2 _ _ (has_type_True [TyW2] eq_refl) Hv)]).
    eapply ipv_sub_eq_l;
      [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc | exact Hsnd]
      | apply sub_refl_nd; [reflexivity | constructor | exact Hv] ].
  - cbn [fm_ren fm_subst]; rewrite tm_ren_Snd, tm_subst_Snd, tm_ren_peel_W2, tm_subst_peel_W2; cbn [tm_ren tm_subst up_ren scons].
    set (G2 := [TyW2; TyTwo; TyW2]).
    assert (Hw : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hb : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hv : has_type G2 (TmVar 2) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    set (D2 := [FmSub TyW2 TyW2 (TmSnd (peel_W2 (TmVar 0) (TmVar 2))) (TmVar 2)]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Sub; [eapply T_Snd; apply has_type_peel_W2; auto | exact Hv] | constructor]).
    assert (HIH : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmSnd (peel_W2 (TmVar 0) (TmVar 2))) (TmVar 2)))
      by (apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]).
    destruct (peel_step_inv_nd G2 D2 (TmVar 1) (peel_W2 (TmVar 0) (TmVar 2)) (TmVar 2)
                HD2 Hb (has_type_peel_W2 _ _ _ Hw Hv) Hv HIH) as [Hnorm Hsub].
    assert (Hbeta : muIPV_nd G2 D2
                      (FmEq TyPeelSt
                        (peel_W2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                        (tm_subst0 (TmPair (TmVar 1) (peel_W2 (TmVar 0) (TmVar 2))) peel_step))).
    { unfold peel_W2; apply list_cata_beta_cons_nd with (rho_b := TyPeelSt);
        [ reflexivity | reflexivity | exact HD2
        | apply T_Pair; [apply has_type_True; solve_ctx | exact Hv]
        | apply has_type_peel_step; solve_ctx
        | apply T_Pair; [apply has_type_True; solve_ctx | exact Hv]
        | exact Hb | exact Hw | exact Hnorm ]. }
    assert (Hfs : has_type (TyPeelSt :: G2) (TmSnd (TmVar 0)) TyW2)
      by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 TyPeelSt TyW2 _ _ _ Hfs Hbeta) as Hsc; unfold tm_subst0 in Hsc at 1 2; simpl in Hsc.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hsc | exact Hsub].
Qed.

Lemma peel_W2_snd_sub_nd : forall G Delta u v,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 (TmSnd (peel_W2 u v)) v).
Proof.
  intros G Delta u v HDel Hu Hv.
  pose proof (ipv_inst2 G Delta TyW2 TyW2 u v _ HDel Hu Hv peel_W2_snd_sub_prv) as H.
  cbn [fm_subst] in H; rewrite tm_subst_Snd, tm_subst_peel_W2 in H; cbn [tm_subst scons] in H; exact H.
Qed.

Lemma peel_W2_cons_nd : forall G Delta b w v,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G w TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta
    (FmEq TyPeelSt
      (peel_W2 (TmCons TyTwo b w) v)
      (tm_subst0 (TmPair b (peel_W2 w v)) peel_step)).
Proof.
  intros G Delta b w v HDel Hb Hw Hv.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (peel_W2_snd_sub_nd G Delta w v HDel Hw Hv) as Hsnd.
  destruct (peel_step_inv_nd G Delta b (peel_W2 w v) v HDel Hb (has_type_peel_W2 _ _ _ Hw Hv) Hv Hsnd) as [Hnorm _].
  unfold peel_W2; apply list_cata_beta_cons_nd with (rho_b := TyPeelSt);
    [ reflexivity | reflexivity | exact HDel
    | apply T_Pair; [apply has_type_True; exact Hctx | exact Hv]
    | apply has_type_peel_step; exact Hctx
    | apply T_Pair; [apply has_type_True; exact Hctx | exact Hv]
    | exact Hb | exact Hw | exact Hnorm ].
Qed.

(** Case-analysis helper on [rem : \mathsf{W}_2]: if [peel_step(b, (ok, rem)) = (tt, r)],
    then [(ok, rem) = (tt, b :: r)]. *)
Lemma peel_step_eq_true_inv_prv :
  muIPV_prv [TyW2; TyW2; TyTwo; TyTwo]
    (FmImp
      (FmEq TyPeelSt
        (tm_subst0 (TmPair (TmVar 3) (TmPair (TmVar 2) (TmVar 0))) peel_step)
        (TmPair TmTrue (TmVar 1)))
      (FmEq TyPeelSt
        (TmPair (TmVar 2) (TmVar 0))
        (TmPair TmTrue (TmCons TyTwo (TmVar 3) (TmVar 1))))).
Proof.
  set (G0 := [TyW2; TyTwo; TyTwo]).
  set (phi :=
    FmImp
      (FmEq TyPeelSt
        (tm_subst0 (TmPair (TmVar 3) (TmPair (TmVar 2) (TmVar 0))) peel_step)
        (TmPair TmTrue (TmVar 1)))
      (FmEq TyPeelSt
        (TmPair (TmVar 2) (TmVar 0))
        (TmPair TmTrue (TmCons TyTwo (TmVar 3) (TmVar 1))))).
  apply (list_ind_apply G0 TyTwo phi eq_refl).
  - apply WF_Imp.
    + apply WF_Eq;
        [ eapply has_type_subst0_tm; [apply has_type_peel_step; solve_ctx | apply T_Pair; [apply T_Var; [solve_ctx | reflexivity] | apply T_Pair; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]]]
        | apply T_Pair; [apply has_type_True; solve_ctx | apply T_Var; [solve_ctx | reflexivity]] ].
    + apply WF_Eq;
        [ apply T_Pair; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
        | apply T_Pair; [apply has_type_True; solve_ctx | apply has_type_Cons; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]] ].
  - solve_d0.
  - (* rem = [] -> peel_step = (ff, []) = (tt, r) -> Bot *)
    unfold phi, fm_subst0; cbn [fm_subst];
      rewrite (closed1_subst0_subst _ _ peel_step _ _ (has_type_peel_step [] eq_refl));
      cbn [tm_subst scons].
    assert (Hr : has_type G0 (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hok : has_type G0 (TmVar 1) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hb : has_type G0 (TmVar 2) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hps : has_type G0 (tm_subst0 (TmPair (TmVar 2) (TmPair (TmVar 1) (TmNil TyTwo))) peel_step) TyPeelSt)
      by (eapply has_type_subst0_tm; [apply has_type_peel_step; solve_ctx | apply T_Pair; [exact Hb | apply T_Pair; [exact Hok | apply has_type_Nil; solve_ctx]]]).
    apply ND_ImpI; [apply WF_Eq; [exact Hps | apply T_Pair; [apply has_type_True; solve_ctx | exact Hr]] |].
    set (D1 := [FmEq TyPeelSt (tm_subst0 (TmPair (TmVar 2) (TmPair (TmVar 1) (TmNil TyTwo))) peel_step) (TmPair TmTrue (TmVar 0))]).
    assert (HD1 : Forall (wf_fm G0) D1)
      by (constructor; [apply WF_Eq; [exact Hps | apply T_Pair; [apply has_type_True; solve_ctx | exact Hr]] | constructor]).
    apply ND_BotE;
      [ apply WF_Eq; [apply T_Pair; [exact Hok | apply has_type_Nil; solve_ctx] | apply T_Pair; [apply has_type_True; solve_ctx | apply has_type_Cons; auto]] |].
    pose proof (peel_step_on_nil_nd G0 D1 (TmVar 2) (TmVar 1) HD1 Hb Hok) as Hnil.
    assert (Hp_eq : muIPV_nd G0 D1 (FmEq TyPeelSt (TmPair TmFalse (TmNil TyTwo)) (TmPair TmTrue (TmVar 0))))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hnil | apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]]).
    eapply nd_not_elim; [apply false_neq_true_nd; [solve_ctx | exact HD1] | exact (proj1 (pair_inj_nd _ _ _ _ _ _ _ _ Hp_eq))].
  - (* rem = c :: tl -> (ok && eqTwo b c, tl) = (tt, r) -> ok = tt, b = c, tl = r *)
    unfold phi at 2; cbn [fm_subst];
      rewrite (closed1_subst0_subst _ _ peel_step _ _ (has_type_peel_step [] eq_refl));
      cbn [tm_subst scons].
    set (G2 := TyW2 :: TyTwo :: G0).
    assert (Htl : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hc : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hr : has_type G2 (TmVar 2) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hok : has_type G2 (TmVar 3) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hb : has_type G2 (TmVar 4) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hps : has_type G2 (tm_subst0 (TmPair (TmVar 4) (TmPair (TmVar 3) (TmCons TyTwo (TmVar 1) (TmVar 0)))) peel_step) TyPeelSt)
      by (eapply has_type_subst0_tm; [apply has_type_peel_step; solve_ctx | apply T_Pair; [exact Hb | apply T_Pair; [exact Hok | apply has_type_Cons; auto]]]).
    assert (HwIH : wf_fm G2 (fm_ren (up_ren S) phi)).
    { apply (wf_fm_ren (TyW2 :: G0) G2 (up_ren S) phi); [| solve_ctx | intros [|k] a Hk; exact Hk].
      apply WF_Imp;
        [ apply WF_Eq; [eapply has_type_subst0_tm; [apply has_type_peel_step; solve_ctx | apply T_Pair; [apply T_Var; [solve_ctx | reflexivity] | apply T_Pair; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]]] | apply T_Pair; [apply has_type_True; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]]
        | apply WF_Eq; [apply T_Pair; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply T_Pair; [apply has_type_True; solve_ctx | apply has_type_Cons; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]]] ]. }
    apply ND_ImpI; [apply WF_Eq; [exact Hps | apply T_Pair; [apply has_type_True; solve_ctx | exact Hr]] |].
    set (D2 := [FmEq TyPeelSt (tm_subst0 (TmPair (TmVar 4) (TmPair (TmVar 3) (TmCons TyTwo (TmVar 1) (TmVar 0)))) peel_step) (TmPair TmTrue (TmVar 2)); fm_ren (up_ren S) phi]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Eq; [exact Hps | apply T_Pair; [apply has_type_True; solve_ctx | exact Hr]] | constructor; [exact HwIH | constructor]]).
    pose proof (peel_step_on_cons_nd G2 D2 (TmVar 4) (TmVar 3) (TmVar 1) (TmVar 0) HD2 Hb Hok Hc Htl) as Hsc.
    assert (Hp_eq : muIPV_nd G2 D2
                      (FmEq TyPeelSt (TmPair (TmAndB (TmVar 3) (TmEqTwo (TmVar 4) (TmVar 1))) (TmVar 0))
                                     (TmPair TmTrue (TmVar 2))))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hsc | apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]]).
    destruct (pair_inj_nd _ _ _ _ _ _ _ _ Hp_eq) as [Hand_t Htl_r].
    pose proof (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G2 D2 (TmVar 3) (TmEqTwo (TmVar 4) (TmVar 1)) HD2 Hok (has_type_EqTwo _ _ _ Hb Hc)) Hand_t) as Hok_eqt.
    pose proof (ND_AndE1 _ _ _ _ _ _ Hok_eqt) as Hok_t.
    pose proof (nd_iff_l _ _ _ _ _ _ (eqTwo_true_iff_nd G2 D2 (TmVar 4) (TmVar 1) HD2 Hb Hc) (ND_AndE2 _ _ _ _ _ _ Hok_eqt)) as Hbc.
    apply ipv_pair_cong_nd; [exact Hok_t | apply ipv_cons_cong_nd; [apply ipv_eq_sym; exact Hbc | exact Htl_r]].
Qed.

Lemma peel_step_eq_true_inv_nd : forall G Delta b rec r,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G rec TyPeelSt ->
  has_type G r TyW2 ->
  muIPV_nd G Delta (FmEq TyPeelSt (tm_subst0 (TmPair b rec) peel_step) (TmPair TmTrue r)) ->
  muIPV_nd G Delta (FmEq TyPeelSt rec (TmPair TmTrue (TmCons TyTwo b r))).
Proof.
  intros G Delta b rec r HDel Hb Hrec Hr Heq.
  pose proof (ipv_inst4 G Delta TyW2 TyW2 TyTwo TyTwo (TmSnd rec) r (TmFst rec) b _
                HDel (T_Snd _ _ _ _ Hrec) Hr (T_Fst _ _ _ _ Hrec) Hb peel_step_eq_true_inv_prv) as H0.
  cbn [fm_subst] in H0;
    rewrite !(closed1_subst0_subst _ _ peel_step _ _ (has_type_peel_step [] eq_refl)) in H0;
    cbn [tm_subst scons] in H0.
  assert (Heta : muIPV_nd G Delta (FmEq TyPeelSt rec (TmPair (TmFst rec) (TmSnd rec))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyTwo TyW2 rec Hrec)]).
  assert (Hf : has_type (TyPeelSt :: G) (tm_subst0 (TmPair (tm_shift b) (TmVar 0)) peel_step) TyPeelSt)
    by (eapply has_type_subst0_tm; [apply has_type_peel_step; solve_ctx | apply T_Pair; [apply has_type_weaken; [reflexivity | exact Hb] | apply T_Var; [solve_ctx | reflexivity]]]).
  pose proof (ipv_eq_cong G Delta TyPeelSt TyPeelSt _ _ _ Hf Heta) as Hc.
  unfold tm_subst0 in Hc at 1 3;
    rewrite !(closed1_subst0_subst _ _ peel_step _ _ (has_type_peel_step [] eq_refl)) in Hc;
    cbn [tm_subst scons] in Hc; rewrite !tm_subst_scons_shift in Hc.
  assert (Heq' : muIPV_nd G Delta
                   (FmEq TyPeelSt (tm_subst0 (TmPair b (TmPair (TmFst rec) (TmSnd rec))) peel_step)
                                  (TmPair TmTrue r)))
    by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | exact Heq]).
  eapply ipv_eq_trans; [exact Heta | eapply ND_ImpE; [exact H0 | exact Heq']].
Qed.

(** Fundamental specification of [\mathsf{peel\_W2}]:
    [\forall r \sqsubseteq v.\; (\mathsf{peel\_W2}(u, v) = (\mathsf{tt}, r) \leftrightarrow v = \mathsf{app}(\mathsf{rev}(u), r))] *)
Theorem peel_W2_spec_prv :
  muIPV_prv [TyW2; TyW2]
    (FmBForallSub TyW2 TyW2 (TmVar 1)
      (FmIff
        (FmEq TyPeelSt (peel_W2 (TmVar 1) (TmVar 2)) (TmPair TmTrue (TmVar 0)))
        (FmEq TyW2 (TmVar 2) (TmApp TyTwo (TmRev TyTwo (TmVar 1)) (TmVar 0))))).
Proof.
  set (phi :=
    FmBForallSub TyW2 TyW2 (TmVar 1)
      (FmIff
        (FmEq TyPeelSt (peel_W2 (TmVar 1) (TmVar 2)) (TmPair TmTrue (TmVar 0)))
        (FmEq TyW2 (TmVar 2) (TmApp TyTwo (TmRev TyTwo (TmVar 1)) (TmVar 0))))).
  apply (list_ind_apply [TyW2] TyTwo phi eq_refl).
  - eapply wf_fm_BForallSub; [reflexivity | apply T_Var; [solve_ctx | reflexivity] |].
    apply WF_And; apply WF_Imp;
      [ apply WF_Eq; [apply has_type_peel_W2; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply T_Pair; [apply has_type_True; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]]
      | apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_App; [reflexivity | apply has_type_Rev; [reflexivity | apply T_Var; [solve_ctx | reflexivity]] | apply T_Var; [solve_ctx | reflexivity]]]
      | apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_App; [reflexivity | apply has_type_Rev; [reflexivity | apply T_Var; [solve_ctx | reflexivity]] | apply T_Var; [solve_ctx | reflexivity]]]
      | apply WF_Eq; [apply has_type_peel_W2; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply T_Pair; [apply has_type_True; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]] ].
  - unfold phi, FmIff; solve_d0.
  - (* Base u = [] *)
    unfold phi, fm_subst0; rewrite fm_subst_BForallSub; unfold FmIff; cbn [fm_subst];
      rewrite !tm_subst_peel_W2, !tm_subst_App, !tm_subst_Rev; cbn [tm_subst scons].
    assert (Hv0 : has_type [TyW2] (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact Hv0 | constructor |].
    set (G1 := [TyW2; TyW2]).
    set (D1 := [FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]).
    assert (Hr : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hv : has_type G1 (TmVar 1) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; auto | constructor]).
    pose proof (peel_W2_nil_nd G1 D1 (TmVar 1) HD1 Hv) as Hpn.
    assert (Hra : muIPV_nd G1 D1 (FmEq TyW2 (TmApp TyTwo (TmRev TyTwo (TmNil TyTwo)) (TmVar 0)) (TmVar 0))).
    { eapply ipv_eq_trans;
        [ apply ipv_app_cong_nd; [reflexivity | apply rev_nil_nd; [reflexivity | solve_ctx | exact HD1] | apply ND_EqI; [exact HD1 | exact Hr]]
        | apply app_nil_nd; [reflexivity | exact HD1 | exact Hr] ]. }
    apply ipv_iff_intro.
    + apply WF_Eq; [apply has_type_peel_W2; [apply has_type_Nil; solve_ctx | exact Hv] | apply T_Pair; [apply has_type_True; solve_ctx | exact Hr]].
    + apply WF_Eq; [exact Hv | apply has_type_App; [reflexivity | apply has_type_Rev; [reflexivity | apply has_type_Nil; solve_ctx] | exact Hr]].
    + set (D2 := FmEq TyPeelSt (peel_W2 (TmNil TyTwo) (TmVar 1)) (TmPair TmTrue (TmVar 0)) :: D1).
      assert (HD2 : Forall (wf_fm G1) D2)
        by (constructor; [apply WF_Eq; [apply has_type_peel_W2; [apply has_type_Nil; solve_ctx | exact Hv] | apply T_Pair; [apply has_type_True; solve_ctx | exact Hr]] | exact HD1]).
      assert (Hpeq : muIPV_nd G1 D2 (FmEq TyPeelSt (TmPair TmTrue (TmVar 1)) (TmPair TmTrue (TmVar 0)))).
      { eapply ipv_eq_trans;
          [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [apply has_type_peel_W2; [apply has_type_Nil; solve_ctx | exact Hv] | apply T_Pair; [apply has_type_True; solve_ctx | exact Hr]] | exact Hpn]
          | apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity] ]. }
      eapply ipv_eq_trans;
        [ exact (proj2 (pair_inj_nd _ _ _ _ _ _ _ _ Hpeq))
        | apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
            [apply WF_Eq; [apply has_type_peel_W2; [apply has_type_Nil; solve_ctx | exact Hv] | apply T_Pair; [apply has_type_True; solve_ctx | exact Hr]] | exact Hra] ].
    + set (D2 := FmEq TyW2 (TmVar 1) (TmApp TyTwo (TmRev TyTwo (TmNil TyTwo)) (TmVar 0)) :: D1).
      assert (HD2 : Forall (wf_fm G1) D2)
        by (constructor; [apply WF_Eq; [exact Hv | apply has_type_App; [reflexivity | apply has_type_Rev; [reflexivity | apply has_type_Nil; solve_ctx] | exact Hr]] | exact HD1]).
      assert (Hvr : muIPV_nd G1 D2 (FmEq TyW2 (TmVar 1) (TmVar 0))).
      { eapply ipv_eq_trans;
          [ apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]
          | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
              [apply WF_Eq; [exact Hv | apply has_type_App; [reflexivity | apply has_type_Rev; [reflexivity | apply has_type_Nil; solve_ctx] | exact Hr]] | exact Hra] ]. }
      eapply ipv_eq_trans;
        [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
            [apply WF_Eq; [exact Hv | apply has_type_App; [reflexivity | apply has_type_Rev; [reflexivity | apply has_type_Nil; solve_ctx] | exact Hr]] | exact Hpn]
        | apply ipv_pair_cong_nd; [apply ND_EqI; [exact HD2 | apply has_type_True; solve_ctx] | exact Hvr] ].
  - (* Step u = b :: w *)
    unfold phi; rewrite fm_ren_BForallSub, fm_subst_BForallSub; unfold FmIff;
      cbn [fm_ren fm_subst]; rewrite !tm_ren_peel_W2, !tm_subst_peel_W2, !tm_ren_App, !tm_subst_App, !tm_ren_Rev, !tm_subst_Rev;
      cbn [tm_ren tm_subst up_ren scons].
    set (G2 := [TyW2; TyTwo; TyW2]).
    assert (Hw2 : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hb2 : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hv2 : has_type G2 (TmVar 2) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    set (IH2 := FmBForallSub TyW2 TyW2 (TmVar 2)
                  (FmAnd (FmImp (FmEq TyPeelSt (peel_W2 (TmVar 1) (TmVar 3)) (TmPair TmTrue (TmVar 0)))
                                (FmEq TyW2 (TmVar 3) (TmApp TyTwo (TmRev TyTwo (TmVar 1)) (TmVar 0))))
                         (FmImp (FmEq TyW2 (TmVar 3) (TmApp TyTwo (TmRev TyTwo (TmVar 1)) (TmVar 0)))
                                (FmEq TyPeelSt (peel_W2 (TmVar 1) (TmVar 3)) (TmPair TmTrue (TmVar 0)))))).
    assert (HwIH2 : wf_fm G2 IH2).
    { eapply wf_fm_BForallSub; [reflexivity | exact Hv2 |].
      apply WF_And; apply WF_Imp;
        [ apply WF_Eq; [apply has_type_peel_W2; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply T_Pair; [apply has_type_True; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]]
        | apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_App; [reflexivity | apply has_type_Rev; [reflexivity | apply T_Var; [solve_ctx | reflexivity]] | apply T_Var; [solve_ctx | reflexivity]]]
        | apply WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_App; [reflexivity | apply has_type_Rev; [reflexivity | apply T_Var; [solve_ctx | reflexivity]] | apply T_Var; [solve_ctx | reflexivity]]]
        | apply WF_Eq; [apply has_type_peel_W2; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply T_Pair; [apply has_type_True; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]] ]. }
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact Hv2 | constructor; [exact HwIH2 | constructor] |].
    cbn [map].
    set (G3 := TyW2 :: G2).
    assert (Hr : has_type G3 (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hw : has_type G3 (TmVar 1) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hb : has_type G3 (TmVar 2) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hv : has_type G3 (TmVar 3) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
    set (D3 := [FmSub TyW2 TyW2 (TmVar 0) (TmVar 3); fm_shift IH2]).
    assert (HD3 : Forall (wf_fm G3) D3)
      by (constructor; [apply WF_Sub; auto | change [fm_shift IH2] with (map fm_shift [IH2]); apply Forall_map_fm_shift; [reflexivity | constructor; [exact HwIH2 | constructor]]]).
    assert (HIH3 : muIPV_nd G3 D3
                     (FmBForallSub TyW2 TyW2 (TmVar 3)
                       (FmAnd (FmImp (FmEq TyPeelSt (peel_W2 (TmVar 2) (TmVar 4)) (TmPair TmTrue (TmVar 0)))
                                     (FmEq TyW2 (TmVar 4) (TmApp TyTwo (TmRev TyTwo (TmVar 2)) (TmVar 0))))
                              (FmImp (FmEq TyW2 (TmVar 4) (TmApp TyTwo (TmRev TyTwo (TmVar 2)) (TmVar 0)))
                                     (FmEq TyPeelSt (peel_W2 (TmVar 2) (TmVar 4)) (TmPair TmTrue (TmVar 0))))))).
    { pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G3 D3 (fm_shift IH2) ltac:(solve_ctx) HD3 (or_intror (or_introl eq_refl))) as Hh.
      unfold IH2, fm_shift in Hh; rewrite fm_ren_BForallSub in Hh; cbn [fm_ren] in Hh;
        rewrite !tm_ren_peel_W2, !tm_ren_App, !tm_ren_Rev in Hh; cbn [tm_ren up_ren] in Hh; exact Hh. }
    (* Key algebraic identity: app (rev (b :: w)) r = app (rev w) (b :: r) *)
    assert (Hrev_app_eq : forall D, Forall (wf_fm G3) D ->
      muIPV_nd G3 D
        (FmEq TyW2 (TmApp TyTwo (TmRev TyTwo (TmCons TyTwo (TmVar 2) (TmVar 1))) (TmVar 0))
                   (TmApp TyTwo (TmRev TyTwo (TmVar 1)) (TmCons TyTwo (TmVar 2) (TmVar 0))))).
    { intros D HD.
      assert (Hr1 : muIPV_nd G3 D
                      (FmEq TyW2 (TmRev TyTwo (TmCons TyTwo (TmVar 2) (TmVar 1)))
                                 (TmApp TyTwo (TmRev TyTwo (TmVar 1)) (TmCons TyTwo (TmVar 2) (TmNil TyTwo)))))
        by (apply rev_cons_nd; [reflexivity | exact HD | exact Hb | exact Hw]).
      pose proof (ipv_app_cong_nd G3 D TyTwo _ _ (TmVar 0) (TmVar 0) eq_refl Hr1 (ND_EqI _ _ _ _ _ _ HD Hr)) as Ha1.
      pose proof (ipv_inst3 G3 D TyW2 TyW2 TyW2 (TmRev TyTwo (TmVar 1)) (TmCons TyTwo (TmVar 2) (TmNil TyTwo)) (TmVar 0) _
                    HD (has_type_Rev _ TyTwo _ eq_refl Hw)
                    (has_type_Cons _ _ _ _ Hb (has_type_Nil G3 TyTwo eq_refl ltac:(solve_ctx))) Hr
                    (app_assoc_prv TyTwo eq_refl)) as Ha2;
        cbn [fm_subst] in Ha2; rewrite !tm_subst_App in Ha2; cbn [tm_subst scons] in Ha2.
      assert (Ha3 : muIPV_nd G3 D
                      (FmEq TyW2 (TmApp TyTwo (TmCons TyTwo (TmVar 2) (TmNil TyTwo)) (TmVar 0))
                                 (TmCons TyTwo (TmVar 2) (TmVar 0)))).
      { eapply ipv_eq_trans;
          [ apply app_cons_nd; [reflexivity | exact HD | exact Hb | apply has_type_Nil; solve_ctx | exact Hr]
          | apply ipv_cons_cong_nd; [apply ND_EqI; [exact HD | exact Hb] | apply app_nil_nd; [reflexivity | exact HD | exact Hr]] ]. }
      eapply ipv_eq_trans; [exact Ha1 | eapply ipv_eq_trans; [exact Ha2 | apply ipv_app_cong_nd; [reflexivity | apply ND_EqI; [exact HD | apply has_type_Rev; auto] | exact Ha3]]]. }
    set (LHS := FmEq TyPeelSt (peel_W2 (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmVar 3)) (TmPair TmTrue (TmVar 0))).
    set (RHS := FmEq TyW2 (TmVar 3) (TmApp TyTwo (TmRev TyTwo (TmCons TyTwo (TmVar 2) (TmVar 1))) (TmVar 0))).
    assert (HwLHS : wf_fm G3 LHS)
      by (apply WF_Eq; [apply has_type_peel_W2; [apply has_type_Cons; auto | exact Hv] | apply T_Pair; [apply has_type_True; solve_ctx | exact Hr]]).
    assert (HwRHS : wf_fm G3 RHS)
      by (apply WF_Eq; [exact Hv | apply has_type_App; [reflexivity | apply has_type_Rev; [reflexivity | apply has_type_Cons; auto] | exact Hr]]).
    apply ipv_iff_intro; [exact HwLHS | exact HwRHS | |].
    + (* Forward: peel_W2 (b :: w) v = (tt, r) -> v = app (rev (b :: w)) r *)
      set (D4 := LHS :: D3).
      assert (HD4 : Forall (wf_fm G3) D4) by (constructor; [exact HwLHS | exact HD3]).
      pose proof (peel_W2_cons_nd G3 D4 (TmVar 2) (TmVar 1) (TmVar 3) HD4 Hb Hw Hv) as Hpc.
      assert (Hstep_t : muIPV_nd G3 D4
                          (FmEq TyPeelSt (tm_subst0 (TmPair (TmVar 2) (peel_W2 (TmVar 1) (TmVar 3))) peel_step)
                                         (TmPair TmTrue (TmVar 0))))
        by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hpc | apply ND_Hyp; [solve_ctx | exact HD4 | left; reflexivity]]).
      pose proof (peel_step_eq_true_inv_nd G3 D4 (TmVar 2) (peel_W2 (TmVar 1) (TmVar 3)) (TmVar 0)
                    HD4 Hb (has_type_peel_W2 _ _ _ Hw Hv) Hr Hstep_t) as Hrec_eq.
      (* Derive b :: r = snd (peel_W2 w v) <= v! *)
      assert (Hbr_sub_v : muIPV_nd G3 D4 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 2) (TmVar 0)) (TmVar 3))).
      { assert (Hfs : has_type (TyPeelSt :: G3) (TmSnd (TmVar 0)) TyW2)
          by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
        pose proof (ipv_eq_cong G3 D4 TyPeelSt TyW2 _ _ _ Hfs Hrec_eq) as Hsc; unfold tm_subst0 in Hsc; simpl in Hsc.
        assert (Hsnd_p : muIPV_nd G3 D4 (FmEq TyW2 (TmSnd (TmPair TmTrue (TmCons TyTwo (TmVar 2) (TmVar 0))))
                                                   (TmCons TyTwo (TmVar 2) (TmVar 0))))
          by (apply ND_Ax; [exact HD4 | apply (Ax_D2_Snd Intuitionistic G3 TyTwo TyW2 _ _ (has_type_True G3 ltac:(solve_ctx)) (has_type_Cons _ _ _ _ Hb Hr))]).
        eapply ipv_sub_eq_l;
          [ eapply ipv_eq_trans; [exact Hsc | exact Hsnd_p]
          | apply peel_W2_snd_sub_nd; [exact HD4 | exact Hw | exact Hv] ]. }
      pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwLHS HIH3) as HIH4.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D4 TyW2 TyW2 (TmCons TyTwo (TmVar 2) (TmVar 0)) (TmVar 3) _
                    (has_type_Cons _ _ _ _ Hb Hr) Hv HIH4 Hbr_sub_v) as Hinst.
      unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
        rewrite !tm_subst_peel_W2, !tm_subst_App, !tm_subst_Rev in Hinst; cbn [tm_subst scons] in Hinst.
      pose proof (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hinst) Hrec_eq) as Hv_eq.
      eapply ipv_eq_trans; [exact Hv_eq | apply ipv_eq_sym, Hrev_app_eq; exact HD4].
    + (* Backward: v = app (rev (b :: w)) r -> peel_W2 (b :: w) v = (tt, r) *)
      set (D4 := RHS :: D3).
      assert (HD4 : Forall (wf_fm G3) D4) by (constructor; [exact HwRHS | exact HD3]).
      assert (Hv_eq : muIPV_nd G3 D4
                        (FmEq TyW2 (TmVar 3) (TmApp TyTwo (TmRev TyTwo (TmVar 1)) (TmCons TyTwo (TmVar 2) (TmVar 0)))))
        by (eapply ipv_eq_trans; [apply ND_Hyp; [solve_ctx | exact HD4 | left; reflexivity] | apply Hrev_app_eq; exact HD4]).
      assert (Hbr_sub_v : muIPV_nd G3 D4 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 2) (TmVar 0)) (TmVar 3))).
      { eapply ipv_sub_eq_r;
          [ apply ipv_eq_sym; exact Hv_eq
          | apply app_sub_r_nd; [reflexivity | exact HD4 | apply has_type_Rev; auto | apply has_type_Cons; auto] ]. }
      pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwRHS HIH3) as HIH4.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D4 TyW2 TyW2 (TmCons TyTwo (TmVar 2) (TmVar 0)) (TmVar 3) _
                    (has_type_Cons _ _ _ _ Hb Hr) Hv HIH4 Hbr_sub_v) as Hinst.
      unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
        rewrite !tm_subst_peel_W2, !tm_subst_App, !tm_subst_Rev in Hinst; cbn [tm_subst scons] in Hinst.
      pose proof (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hinst) Hv_eq) as Hrec_eq.
      pose proof (peel_W2_cons_nd G3 D4 (TmVar 2) (TmVar 1) (TmVar 3) HD4 Hb Hw Hv) as Hpc.
      assert (Hf_ps : has_type (TyPeelSt :: G3)
                        (tm_subst0 (TmPair (TmVar 3) (TmVar 0)) peel_step) TyPeelSt)
        by (eapply has_type_subst0_tm; [apply has_type_peel_step; solve_ctx | apply T_Pair; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G3 D4 TyPeelSt TyPeelSt _ _ _ Hf_ps Hrec_eq) as Hc_ps.
      unfold tm_subst0 in Hc_ps at 1 3;
        rewrite !(closed1_subst0_subst _ _ peel_step _ _ (has_type_peel_step [] eq_refl)) in Hc_ps;
        cbn [tm_subst scons] in Hc_ps.
      pose proof (peel_step_on_cons_nd G3 D4 (TmVar 2) TmTrue (TmVar 2) (TmVar 0)
                    HD4 Hb (has_type_True G3 ltac:(solve_ctx)) Hb Hr) as Hsc.
      assert (Hbb : muIPV_nd G3 D4 (FmEq TyTwo (TmEqTwo (TmVar 2) (TmVar 2)) TmTrue))
        by (exact (nd_iff_r _ _ _ _ _ _ (eqTwo_true_iff_nd G3 D4 (TmVar 2) (TmVar 2) HD4 Hb Hb) (ND_EqI _ _ _ _ _ _ HD4 Hb))).
      assert (Hand_tt : muIPV_nd G3 D4 (FmEq TyTwo (TmAndB TmTrue (TmEqTwo (TmVar 2) (TmVar 2))) TmTrue)).
      { apply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G3 D4 TmTrue (TmEqTwo (TmVar 2) (TmVar 2)) HD4 (has_type_True G3 ltac:(solve_ctx)) (has_type_EqTwo _ _ _ Hb Hb))).
        apply ND_AndI; [apply ND_EqI; [exact HD4 | apply has_type_True; solve_ctx] | exact Hbb]. }
      eapply ipv_eq_trans; [exact Hpc |].
      eapply ipv_eq_trans; [exact Hc_ps |].
      eapply ipv_eq_trans; [exact Hsc |].
      apply ipv_pair_cong_nd; [exact Hand_tt | apply ND_EqI; [exact HD4 | exact Hr]].
Qed.

(** Boolean word equality [\mathsf{eq}_{\mathsf{W}_2}(u, v) : \mathsf{2}] *)
Definition eq_W2_tm (u v : tm) : tm :=
  TmAndB (TmFst (peel_W2 (TmRev TyTwo u) v))
         (is_nil_list TyTwo (TmSnd (peel_W2 (TmRev TyTwo u) v))).

Lemma has_type_eq_W2_tm : forall G u v,
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  has_type G (eq_W2_tm u v) TyTwo.
Proof.
  intros G u v Hu Hv; unfold eq_W2_tm.
  assert (Hp : has_type G (peel_W2 (TmRev TyTwo u) v) TyPeelSt)
    by (apply has_type_peel_W2; [apply has_type_Rev; [reflexivity | exact Hu] | exact Hv]).
  apply has_type_AndB;
    [ eapply T_Fst; exact Hp
    | apply has_type_is_nil_list; [reflexivity | eapply T_Snd; exact Hp] ].
Qed.

Lemma tm_ren_AndB : forall xi a b,
  tm_ren xi (TmAndB a b) = TmAndB (tm_ren xi a) (tm_ren xi b).
Proof.
  intros xi a b; unfold TmAndB, TmFalse; cbn [tm_ren]; rewrite !up_ren_tm_shift; reflexivity.
Qed.

Lemma tm_ren_Fst : forall xi x, tm_ren xi (TmFst x) = TmFst (tm_ren xi x).
Proof. intros; reflexivity. Qed.

Lemma tm_subst_Fst : forall sig x, tm_subst sig (TmFst x) = TmFst (tm_subst sig x).
Proof. intros; reflexivity. Qed.

Lemma tm_ren_eq_W2_tm : forall xi u v,
  tm_ren xi (eq_W2_tm u v) = eq_W2_tm (tm_ren xi u) (tm_ren xi v).
Proof.
  intros xi u v; unfold eq_W2_tm;
    rewrite tm_ren_AndB, tm_ren_Fst, tm_ren_is_nil_list, tm_ren_Snd, !tm_ren_peel_W2, !tm_ren_Rev;
    reflexivity.
Qed.

Lemma tm_subst_eq_W2_tm : forall sig u v,
  tm_subst sig (eq_W2_tm u v) = eq_W2_tm (tm_subst sig u) (tm_subst sig v).
Proof.
  intros sig u v; unfold eq_W2_tm;
    rewrite tm_subst_AndB, tm_subst_Fst, tm_subst_is_nil_list, tm_subst_Snd, !tm_subst_peel_W2, !tm_subst_Rev;
    reflexivity.
Qed.

Lemma eq_W2_tm_iff_nd : forall G Delta u v,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (eq_W2_tm u v) TmTrue)
           (FmEq TyW2 u v)).
Proof.
  intros G Delta u v HDel Hu Hv.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (ru := TmRev TyTwo u).
  assert (Hru : has_type G ru TyW2) by (apply has_type_Rev; [reflexivity | exact Hu]).
  set (st := peel_W2 ru v).
  assert (Hst : has_type G st TyPeelSt) by (apply has_type_peel_W2; auto).
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; auto).
  pose proof (ipv_inst2 G Delta TyW2 TyW2 ru v _ HDel Hru Hv peel_W2_spec_prv) as Hspec0.
  rewrite fm_subst_BForallSub in Hspec0; unfold FmIff in Hspec0; cbn [fm_subst] in Hspec0;
    rewrite !tm_subst_peel_W2, !tm_subst_App, !tm_subst_Rev in Hspec0; cbn [tm_subst up_tm scons] in Hspec0.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyW2 TyW2 (TmNil TyTwo) v _ Hnil Hv Hspec0
                (nil_sub_list_nd G Delta TyTwo v eq_refl HDel Hv)) as Hspec.
  unfold fm_subst0, FmIff in Hspec; cbn [fm_subst] in Hspec;
    rewrite !tm_subst_peel_W2, !tm_subst_App, !tm_subst_Rev in Hspec;
    cbn [tm_subst up_tm scons] in Hspec; rewrite !tm_subst_scons_shift in Hspec;
    fold st in Hspec.
  (* Simplify app (rev (rev u)) [] = u *)
  assert (Hrru : muIPV_nd G Delta (FmEq TyW2 (TmApp TyTwo (TmRev TyTwo ru) (TmNil TyTwo)) u)).
  { pose proof (ipv_inst1 G Delta TyW2 (TmRev TyTwo ru) _ HDel (has_type_Rev _ TyTwo _ eq_refl Hru)
                  (app_nil_r_prv TyTwo eq_refl)) as Ha;
      unfold fm_subst0 in Ha; cbn [fm_subst] in Ha; rewrite tm_subst_App in Ha; cbn [tm_subst scons] in Ha.
    pose proof (ipv_inst1 G Delta TyW2 u _ HDel Hu (rev_involutive_prv TyTwo eq_refl)) as Hri;
      unfold fm_subst0 in Hri; cbn [fm_subst] in Hri; rewrite !tm_subst_Rev in Hri; cbn [tm_subst scons] in Hri; fold ru in Hri.
    eapply ipv_eq_trans; [exact Ha | exact Hri]. }
  apply ipv_iff_intro;
    [ apply WF_Eq; [apply has_type_eq_W2_tm; auto | apply has_type_True; exact Hctx]
    | apply WF_Eq; auto | |].
  - set (D1 := FmEq TyTwo (eq_W2_tm u v) TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [apply has_type_eq_W2_tm; auto | apply has_type_True; exact Hctx] | exact HDel]).
    pose proof (nd_iff_l _ _ _ _ _ _
                  (andB_true_iff_nd G D1 (TmFst st) (is_nil_list TyTwo (TmSnd st))
                     HD1 (T_Fst _ _ _ _ Hst) (has_type_is_nil_list G TyTwo _ eq_refl (T_Snd _ _ _ _ Hst)))
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hctx HD1 (or_introl eq_refl))) as Hand.
    pose proof (nd_iff_l _ _ _ _ _ _
                  (is_nil_list_iff_nd G D1 TyTwo (TmSnd st) eq_refl HD1 (T_Snd _ _ _ _ Hst))
                  (ND_AndE2 _ _ _ _ _ _ Hand)) as Hsnd_nil.
    assert (Hst_eq : muIPV_nd G D1 (FmEq TyPeelSt st (TmPair TmTrue (TmNil TyTwo)))).
    { eapply ipv_eq_trans;
        [ apply ND_Ax; [exact HD1 | apply (Ax_D2_Eta Intuitionistic G TyTwo TyW2 st Hst)]
        | apply ipv_pair_cong_nd; [exact (ND_AndE1 _ _ _ _ _ _ Hand) | exact Hsnd_nil] ]. }
    pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _
                  (WF_Eq G TyTwo (eq_W2_tm u v) TmTrue (has_type_eq_W2_tm _ _ _ Hu Hv) (has_type_True G Hctx)) Hspec) as Hspec1.
    pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _
                  (WF_Eq G TyTwo (eq_W2_tm u v) TmTrue (has_type_eq_W2_tm _ _ _ Hu Hv) (has_type_True G Hctx)) Hrru) as Hrru1.
    apply ipv_eq_sym; eapply ipv_eq_trans;
      [ exact (nd_iff_l _ _ _ _ _ _ Hspec1 Hst_eq) | exact Hrru1 ].
  - set (D1 := FmEq TyW2 u v :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
    pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq G TyW2 u v Hu Hv) Hspec) as Hspec1.
    pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Eq G TyW2 u v Hu Hv) Hrru) as Hrru1.
    assert (Hv_app : muIPV_nd G D1 (FmEq TyW2 v (TmApp TyTwo (TmRev TyTwo ru) (TmNil TyTwo)))).
    { eapply ipv_eq_trans;
        [ apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]
        | apply ipv_eq_sym; exact Hrru1 ]. }
    pose proof (nd_iff_r _ _ _ _ _ _ Hspec1 Hv_app) as Hst_eq.
    assert (Hfst_eq : muIPV_nd G D1 (FmEq TyTwo (TmFst st) TmTrue)).
    { assert (Hf1 : has_type (TyPeelSt :: G) (TmFst (TmVar 0)) TyTwo)
        by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G D1 TyPeelSt TyTwo _ _ _ Hf1 Hst_eq) as Hc1; unfold tm_subst0 in Hc1; simpl in Hc1.
      eapply ipv_eq_trans; [exact Hc1 | apply ND_Ax; [exact HD1 | apply (Ax_D2_Fst Intuitionistic G TyTwo TyW2 _ _ (has_type_True G Hctx) Hnil)]]. }
    assert (Hsnd_eq : muIPV_nd G D1 (FmEq TyW2 (TmSnd st) (TmNil TyTwo))).
    { assert (Hf2 : has_type (TyPeelSt :: G) (TmSnd (TmVar 0)) TyW2)
        by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G D1 TyPeelSt TyW2 _ _ _ Hf2 Hst_eq) as Hc2; unfold tm_subst0 in Hc2; simpl in Hc2.
      eapply ipv_eq_trans; [exact Hc2 | apply ND_Ax; [exact HD1 | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2 _ _ (has_type_True G Hctx) Hnil)]]. }
    pose proof (nd_iff_r _ _ _ _ _ _
                  (is_nil_list_iff_nd G D1 TyTwo (TmSnd st) eq_refl HD1 (T_Snd _ _ _ _ Hst))
                  Hsnd_eq) as Hnil_t.
    apply (nd_iff_r _ _ _ _ _ _
             (andB_true_iff_nd G D1 (TmFst st) (is_nil_list TyTwo (TmSnd st))
                HD1 (T_Fst _ _ _ _ Hst) (has_type_is_nil_list G TyTwo _ eq_refl (T_Snd _ _ _ _ Hst)))).
    apply ND_AndI; [exact Hfst_eq | exact Hnil_t].
Qed.

Theorem eq_W2_tm_iff_prv :
  muIPV_prv [TyW2; TyW2]
    (FmIff (FmEq TyTwo (eq_W2_tm (TmVar 0) (TmVar 1)) TmTrue)
           (FmEq TyW2 (TmVar 0) (TmVar 1))).
Proof.
  apply ipv_to_prv, eq_W2_tm_iff_nd;
    [constructor | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]].
Qed.

(** Free standard-model specification of [\mathsf{eq\_W2\_tm}] via [\mu\mathsf{IPV}] soundness! *)
Corollary eval_eq_W2_tm_spec : forall G u v eta,
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  wf_env G eta ->
  (eval_tm eta (eq_W2_tm u v) = VInr VUnit <-> eval_tm eta u = eval_tm eta v) /\
  (eval_tm eta (eq_W2_tm u v) = VInl VUnit <-> eval_tm eta u <> eval_tm eta v).
Proof.
  intros G u v eta Hu Hv Heta.
  pose proof (muIPV_sound G _ eta (ipv_to_prv _ _ (eq_W2_tm_iff_nd G [] u v (Forall_nil _) Hu Hv)) Heta) as Hiff.
  change ((eval_tm eta (eq_W2_tm u v) = VInr VUnit -> eval_tm eta u = eval_tm eta v) /\
          (eval_tm eta u = eval_tm eta v -> eval_tm eta (eq_W2_tm u v) = VInr VUnit)) in Hiff.
  destruct Hiff as [Hlr Hrl].
  pose proof (eval_tm_wf G (eq_W2_tm u v) TyTwo eta (has_type_eq_W2_tm G u v Hu Hv) Heta) as Hwf.
  split; [split; [exact Hlr | exact Hrl] |].
  destruct (eval_tm eta (eq_W2_tm u v)) as [| [| | | |] | [| | | |] | |] eqn:Ev;
    simpl in Hwf; try discriminate.
  - split; [intros _ Heq; apply Hrl in Heq; discriminate | intros _; reflexivity].
  - split; [discriminate | intros Hneq; exfalso; apply Hneq, Hlr; reflexivity].
Qed.

(* ========================================================================= *)
(** *** Tally Truncated Subtraction [\mathsf{sub\_N1\_tm}] and Comparison [\mathsf{le\_N1\_tm}] *)
(* ========================================================================= *)

Definition is_zero_N1 (n : tm) : tm :=
  TmCase (TmOut n) TmTrue TmFalse.

Lemma has_type_is_zero_N1 : forall G n,
  has_type G n TyN1 ->
  has_type G (is_zero_N1 n) TyTwo.
Proof.
  intros G n Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  unfold is_zero_N1; apply T_Case with (sigma := TyOne) (tau := TyN1);
    [ exact (T_Out G FN1 n Hn)
    | apply has_type_True; solve_ctx
    | apply has_type_False; solve_ctx ].
Qed.

Lemma tm_ren_is_zero_N1 : forall xi n,
  tm_ren xi (is_zero_N1 n) = is_zero_N1 (tm_ren xi n).
Proof. intros; reflexivity. Qed.

Lemma tm_subst_is_zero_N1 : forall sig n,
  tm_subst sig (is_zero_N1 n) = is_zero_N1 (tm_subst sig n).
Proof. intros; reflexivity. Qed.

Lemma is_zero_N1_zero_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyTwo (is_zero_N1 TmZeroN1) TmTrue).
Proof.
  intros G Delta Hctx HDel.
  assert (Hin : has_type G (TmInl TyOne TyN1 TmUnit) (unfold_mu FN1))
    by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  assert (Hb1 : muIPV_nd G Delta (FmEq (unfold_mu FN1) (TmOut TmZeroN1) (TmInl TyOne TyN1 TmUnit)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G FN1 _ eq_refl Hin)]).
  assert (Hf : has_type (unfold_mu FN1 :: G) (TmCase (TmVar 0) TmTrue TmFalse) TyTwo)
    by (apply T_Case with (sigma := TyOne) (tau := TyN1); [apply T_Var; [solve_ctx | reflexivity] | apply has_type_True; solve_ctx | apply has_type_False; solve_ctx]).
  pose proof (ipv_eq_cong G Delta _ TyTwo _ _ _ Hf Hb1) as Hc; unfold tm_subst0 in Hc; cbn [tm_subst] in Hc.
  pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyN1 TyTwo TmUnit TmTrue TmFalse eq_refl (T_Unit G Hctx)
                (has_type_True (TyOne :: G) ltac:(solve_ctx))
                (has_type_False (TyN1 :: G) ltac:(solve_ctx))) as Hax.
  eapply ipv_eq_trans; [exact Hc | apply ND_Ax; [exact HDel | exact Hax]].
Qed.

Lemma is_zero_N1_succ_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyTwo (is_zero_N1 (TmSucc n)) TmFalse).
Proof.
  intros G Delta n HDel Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (Hin : has_type G (TmInr TyOne TyN1 n) (unfold_mu FN1))
    by (apply T_Inr; [reflexivity | exact Hn]).
  assert (Hb1 : muIPV_nd G Delta (FmEq (unfold_mu FN1) (TmOut (TmSucc n)) (TmInr TyOne TyN1 n)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G FN1 _ eq_refl Hin)]).
  assert (Hf : has_type (unfold_mu FN1 :: G) (TmCase (TmVar 0) TmTrue TmFalse) TyTwo)
    by (apply T_Case with (sigma := TyOne) (tau := TyN1); [apply T_Var; [solve_ctx | reflexivity] | apply has_type_True; solve_ctx | apply has_type_False; solve_ctx]).
  pose proof (ipv_eq_cong G Delta _ TyTwo _ _ _ Hf Hb1) as Hc; unfold tm_subst0 in Hc; cbn [tm_subst] in Hc.
  pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyN1 TyTwo n TmTrue TmFalse eq_refl Hn
                (has_type_True (TyOne :: G) ltac:(solve_ctx))
                (has_type_False (TyN1 :: G) ltac:(solve_ctx))) as Hax.
  eapply ipv_eq_trans; [exact Hc | apply ND_Ax; [exact HDel | exact Hax]].
Qed.

Theorem is_zero_N1_iff_prv :
  muIPV_prv [TyN1]
    (FmIff (FmEq TyTwo (is_zero_N1 (TmVar 0)) TmTrue)
           (FmEq TyN1 (TmVar 0) TmZeroN1)).
Proof.
  apply (n1_ind_apply []
           (FmIff (FmEq TyTwo (is_zero_N1 (TmVar 0)) TmTrue)
                  (FmEq TyN1 (TmVar 0) TmZeroN1))).
  - apply WF_And; apply WF_Imp;
      [ apply WF_Eq; [apply has_type_is_zero_N1, T_Var; reflexivity | apply has_type_True; reflexivity]
      | apply WF_Eq; [apply T_Var; reflexivity | apply has_type_ZeroN1; reflexivity]
      | apply WF_Eq; [apply T_Var; reflexivity | apply has_type_ZeroN1; reflexivity]
      | apply WF_Eq; [apply has_type_is_zero_N1, T_Var; reflexivity | apply has_type_True; reflexivity] ].
  - unfold FmIff; solve_d0.
  - unfold fm_subst0, FmIff; cbn [fm_subst]; rewrite tm_subst_is_zero_N1; cbn [tm_subst scons].
    apply ipv_iff_intro;
      [ apply WF_Eq; [apply has_type_is_zero_N1, has_type_ZeroN1; reflexivity | apply has_type_True; reflexivity]
      | apply WF_Eq; [apply has_type_ZeroN1; reflexivity | apply has_type_ZeroN1; reflexivity]
      | apply ND_EqI; [constructor; [apply WF_Eq; [apply has_type_is_zero_N1, has_type_ZeroN1; reflexivity | apply has_type_True; reflexivity] | constructor] | apply has_type_ZeroN1; reflexivity]
      | apply is_zero_N1_zero_nd; [reflexivity | constructor; [apply WF_Eq; [apply has_type_ZeroN1; reflexivity | apply has_type_ZeroN1; reflexivity] | constructor]] ].
  - unfold FmIff; cbn [fm_subst]; rewrite !tm_subst_is_zero_N1; cbn [tm_subst scons].
    set (G1 := [TyN1]).
    assert (Hn : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    set (IHf := FmAnd (FmImp (FmEq TyTwo (is_zero_N1 (TmVar 0)) TmTrue) (FmEq TyN1 (TmVar 0) TmZeroN1))
                      (FmImp (FmEq TyN1 (TmVar 0) TmZeroN1) (FmEq TyTwo (is_zero_N1 (TmVar 0)) TmTrue))).
    assert (HD1 : Forall (wf_fm G1) [IHf]).
    { constructor; [| constructor]; apply WF_And; apply WF_Imp;
        [ apply WF_Eq; [apply has_type_is_zero_N1; exact Hn | apply has_type_True; reflexivity]
        | apply WF_Eq; [exact Hn | apply has_type_ZeroN1; reflexivity]
        | apply WF_Eq; [exact Hn | apply has_type_ZeroN1; reflexivity]
        | apply WF_Eq; [apply has_type_is_zero_N1; exact Hn | apply has_type_True; reflexivity] ]. }
    apply ipv_iff_intro;
      [ apply WF_Eq; [apply has_type_is_zero_N1, has_type_Succ; exact Hn | apply has_type_True; reflexivity]
      | apply WF_Eq; [apply has_type_Succ; exact Hn | apply has_type_ZeroN1; reflexivity] | |].
    + set (D2 := FmEq TyTwo (is_zero_N1 (TmSucc (TmVar 0))) TmTrue :: [IHf]).
      assert (HD2 : Forall (wf_fm G1) D2)
        by (constructor; [apply WF_Eq; [apply has_type_is_zero_N1, has_type_Succ; exact Hn | apply has_type_True; reflexivity] | exact HD1]).
      apply ND_BotE; [apply WF_Eq; [apply has_type_Succ; exact Hn | apply has_type_ZeroN1; reflexivity] |].
      eapply nd_not_elim; [apply false_neq_true_nd; [reflexivity | exact HD2] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, is_zero_N1_succ_nd; [exact HD2 | exact Hn]
        | apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity] ].
    + set (D2 := FmEq TyN1 (TmSucc (TmVar 0)) TmZeroN1 :: [IHf]).
      assert (HD2 : Forall (wf_fm G1) D2)
        by (constructor; [apply WF_Eq; [apply has_type_Succ; exact Hn | apply has_type_ZeroN1; reflexivity] | exact HD1]).
      apply ND_BotE; [apply WF_Eq; [apply has_type_is_zero_N1, has_type_Succ; exact Hn | apply has_type_True; reflexivity] |].
      eapply ND_ImpE;
        [ apply (zero_neq_succ_nd G1 D2 (TmVar 0) HD2 Hn)
        | apply ipv_eq_sym, ND_Hyp; [reflexivity | exact HD2 | left; reflexivity] ].
Qed.

Lemma is_zero_N1_iff_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (is_zero_N1 n) TmTrue)
           (FmEq TyN1 n TmZeroN1)).
Proof.
  intros G Delta n HDel Hn.
  pose proof (ipv_inst1 G Delta TyN1 n _ HDel Hn is_zero_N1_iff_prv) as H.
  unfold fm_subst0, FmIff in H; cbn [fm_subst] in H; rewrite !tm_subst_is_zero_N1 in H; cbn [tm_subst scons] in H; exact H.
Qed.

Lemma pred_zero_eq_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmPredN1 TmZeroN1) TmZeroN1).
Proof.
  intros G Delta Hctx HDel.
  assert (Hin : has_type G (TmInl TyOne TyN1 TmUnit) (unfold_mu FN1))
    by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  assert (Hb1 : muIPV_nd G Delta (FmEq (unfold_mu FN1) (TmOut TmZeroN1) (TmInl TyOne TyN1 TmUnit)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G FN1 _ eq_refl Hin)]).
  assert (Hf : has_type (unfold_mu FN1 :: G) (TmCase (TmVar 0) TmZeroN1 (TmVar 0)) TyN1)
    by (apply T_Case with (sigma := TyOne) (tau := TyN1); [apply T_Var; [solve_ctx | reflexivity] | apply has_type_ZeroN1; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ TyN1 _ _ _ Hf Hb1) as Hc; unfold tm_subst0 in Hc; cbn [tm_subst] in Hc.
  pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyN1 TyN1 TmUnit TmZeroN1 (TmVar 0) eq_refl (T_Unit G Hctx)
                (has_type_ZeroN1 (TyOne :: G) ltac:(solve_ctx))
                (T_Var (TyN1 :: G) 0 TyN1 ltac:(solve_ctx) eq_refl)) as Hax.
  eapply ipv_eq_trans; [exact Hc | apply ND_Ax; [exact HDel | exact Hax]].
Qed.

Theorem pred_sub_self_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmPredN1 (TmVar 0)) (TmVar 0)).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 (TmPredN1 (TmVar 0)) (TmVar 0))).
  - apply WF_Sub; [apply has_type_PredN1, T_Var; reflexivity | apply T_Var; reflexivity].
  - solve_d0.
  - unfold fm_subst0; cbn [fm_subst tm_subst scons].
    eapply ipv_sub_eq_l;
      [ apply ipv_eq_sym, pred_zero_eq_nd; [reflexivity | constructor]
      | apply sub_refl_nd; [reflexivity | constructor | apply has_type_ZeroN1; reflexivity] ].
  - cbn [fm_subst tm_subst scons].
    set (G1 := [TyN1]); set (D1 := [FmSub TyN1 TyN1 (TmPredN1 (TmVar 0)) (TmVar 0)]).
    assert (Hn : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [apply has_type_PredN1; exact Hn | exact Hn] | constructor]).
    eapply ipv_sub_eq_l;
      [ apply ipv_eq_sym, pred_succ_eq_nd; [exact HD1 | exact Hn]
      | apply n_sub_succ_n_nd; [exact HD1 | exact Hn] ].
Qed.

Lemma pred_sub_self_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmPredN1 n) n).
Proof.
  intros G Delta n HDel Hn.
  pose proof (ipv_inst1 G Delta TyN1 n _ HDel Hn pred_sub_self_prv) as H.
  unfold fm_subst0 in H; cbn [fm_subst tm_subst scons] in H; exact H.
Qed.

(** Truncated subtraction [m \dot{-} n] on [\mathsf{N}_1] with parameter-only bound [b := m] *)
Definition sub_N1_step (m : tm) : tm :=
  TmCase (TmVar 0) (tm_shift (tm_shift m)) (TmPredN1 (TmVar 0)).

Definition sub_N1_tm (m n : tm) : tm :=
  TmIter FN1 TyN1 n (sub_N1_step m) m.

Lemma has_type_sub_N1_step : forall G m,
  has_type G m TyN1 ->
  has_type (ty_subst0 TyN1 FN1 :: G) (sub_N1_step m) TyN1.
Proof.
  intros G m Hm; unfold sub_N1_step.
  change (ty_subst0 TyN1 FN1) with (TySum TyOne TyN1).
  apply T_Case with (sigma := TyOne) (tau := TyN1).
  - apply T_Var; [solve_ctx | reflexivity].
  - solve_weaken.
  - apply has_type_PredN1, T_Var; [solve_ctx | reflexivity].
Qed.

Lemma has_type_sub_N1_tm : forall G m n,
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  has_type G (sub_N1_tm m n) TyN1.
Proof.
  intros G m n Hm Hn; unfold sub_N1_tm.
  eapply T_Iter with (tau := TyN1);
    [ reflexivity | exact Hn | apply has_type_sub_N1_step; exact Hm | exact Hm ].
Qed.

Lemma tm_ren_sub_N1_tm : forall xi m n,
  tm_ren xi (sub_N1_tm m n) = sub_N1_tm (tm_ren xi m) (tm_ren xi n).
Proof.
  intros xi m n; unfold sub_N1_tm, sub_N1_step, TmPredN1; cbn [tm_ren];
    rewrite !up_ren_tm_shift; reflexivity.
Qed.

Lemma tm_subst_sub_N1_tm : forall sig m n,
  tm_subst sig (sub_N1_tm m n) = sub_N1_tm (tm_subst sig m) (tm_subst sig n).
Proof.
  intros sig m n; unfold sub_N1_tm, sub_N1_step, TmPredN1; cbn [tm_subst];
    rewrite !up_tm_tm_shift; reflexivity.
Qed.

Lemma tm_subst0_sub_N1_step : forall x m,
  tm_subst0 x (sub_N1_step m) = TmCase x (tm_shift m) (TmPredN1 (TmVar 0)).
Proof.
  intros x m; unfold sub_N1_step, tm_subst0, TmPredN1; cbn [tm_subst scons];
    rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity.
Qed.

Lemma sub_N1_zero_nd : forall G Delta m,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (sub_N1_tm m TmZeroN1) m).
Proof.
  intros G Delta m HDel Hm.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  assert (Hv : has_type G (TmInl TyOne TyN1 TmUnit) (unfold_mu FN1))
    by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  assert (Hg : has_type (TyN1 :: G) (sub_N1_tm (tm_shift m) (TmVar 0)) TyN1)
    by (apply has_type_sub_N1_tm; [solve_weaken | apply T_Var; [solve_ctx | reflexivity]]).
  assert (Hd5a : muIPV_nd G Delta
                   (FmEq (TySum TyOne TyN1)
                     (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [sub_N1_tm (tm_shift m) (TmVar 0)])
                     (TmInl TyOne TyN1 (TmMap TyOne TmUnit [sub_N1_tm (tm_shift m) (TmVar 0)]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1] [TyN1]
                                            [sub_N1_tm (tm_shift m) (TmVar 0)] TmUnit Hctx eq_refl eq_refl eq_refl eq_refl eq_refl
                                            (TB_Cons _ _ _ _ _ _ _ Hg (TB_Nil _)) (T_Unit G Hctx))]).
  assert (Hd5b : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [sub_N1_tm (tm_shift m) (TmVar 0)]) TmUnit))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_One Intuitionistic G [TyN1] [TyN1] [sub_N1_tm (tm_shift m) (TmVar 0)]
                                            Hctx eq_refl eq_refl eq_refl (TB_Cons _ _ _ _ _ _ _ Hg (TB_Nil _)))]).
  assert (Hfi : has_type (TyOne :: G) (TmInl TyOne TyN1 (TmVar 0)) (TySum TyOne TyN1))
    by (apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyOne (TySum TyOne TyN1) _ _ _ Hfi Hd5b) as Hci; unfold tm_subst0 in Hci; simpl in Hci.
  assert (Hmap_eq : muIPV_nd G Delta
                      (FmEq (TySum TyOne TyN1)
                        (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [sub_N1_tm (tm_shift m) (TmVar 0)])
                        (TmInl TyOne TyN1 TmUnit)))
    by (eapply ipv_eq_trans; [exact Hd5a | exact Hci]).
  pose proof (ipv_eq_cong G Delta (TySum TyOne TyN1) TyN1 (sub_N1_step m) _ _ (has_type_sub_N1_step G m Hm) Hmap_eq) as Hcs.
  rewrite (tm_subst0_sub_N1_step (TmInl TyOne TyN1 TmUnit) m) in Hcs.
  pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyN1 TyN1 TmUnit (tm_shift m) (TmPredN1 (TmVar 0))
                eq_refl (T_Unit G Hctx)
                (has_type_weaken G TyOne m TyN1 eq_refl Hm)
                (has_type_PredN1 (TyN1 :: G) (TmVar 0) (T_Var (TyN1 :: G) 0 TyN1 ltac:(solve_ctx) eq_refl))) as Hax.
  unfold tm_subst0 in Hax; cbn [tm_subst] in Hax; rewrite tm_subst_scons_shift in Hax.
  assert (Hcand : muIPV_nd G Delta
                    (FmEq TyN1
                      (iter_step_cand FN1 TyN1 (TmInl TyOne TyN1 TmUnit) (sub_N1_step m) m) m)).
  { unfold iter_step_cand; unfold sub_N1_step at 1; cbn [tm_ren]; rewrite !up_ren_tm_shift.
    change (TmIter FN1 TyN1 (TmVar 0)
              (TmCase (TmVar 0) (tm_shift (tm_shift (tm_shift m))) (TmPredN1 (TmVar 0))) (tm_shift m))
      with (sub_N1_tm (tm_shift m) (TmVar 0)).
    eapply ipv_eq_trans; [exact Hcs | apply ND_Ax; [exact HDel | exact Hax]]. }
  assert (HI1 : muIPV_nd G Delta
                  (FmImp (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyN1 (TmInl TyOne TyN1 TmUnit) (sub_N1_step m) m)) (TmNorm m))
                         (FmEq TyN1 (sub_N1_tm m TmZeroN1)
                                    (iter_step_cand FN1 TyN1 (TmInl TyOne TyN1 TmUnit) (sub_N1_step m) m))))
    by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G FN1 TyN1 TyN1 _ (sub_N1_step m) m eq_refl eq_refl Hv (has_type_sub_N1_step G m Hm) Hm)]).
  assert (Hfn : has_type (TyN1 :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hfn Hcand) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
  eapply ipv_eq_trans;
    [ eapply ND_ImpE; [exact HI1 | eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc | apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; exact Hm]]]
    | exact Hcand ].
Qed.

Lemma sub_N1_cand_succ_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta
    (FmEq TyN1
      (iter_step_cand FN1 TyN1 (TmInr TyOne TyN1 n) (sub_N1_step m) m)
      (TmPredN1 (sub_N1_tm m n))).
Proof.
  intros G Delta m n HDel Hm Hn.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  set (g := sub_N1_tm (tm_shift m) (TmVar 0)).
  assert (Hg : has_type (TyN1 :: G) g TyN1)
    by (apply has_type_sub_N1_tm; [solve_weaken | apply T_Var; [solve_ctx | reflexivity]]).
  assert (Hd5a : muIPV_nd G Delta
                   (FmEq (TySum TyOne TyN1)
                     (TmMap FN1 (TmInr TyOne TyN1 n) [g])
                     (TmInr TyOne TyN1 (TmMap (TyVar 0) n [g]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumR Intuitionistic G TyOne (TyVar 0) [TyN1] [TyN1] [g] n
                                            Hctx eq_refl eq_refl eq_refl eq_refl eq_refl
                                            (TB_Cons _ _ _ _ _ _ _ Hg (TB_Nil _)) Hn)]).
  assert (Hd5b : muIPV_nd G Delta (FmEq TyN1 (TmMap (TyVar 0) n [g]) (tm_subst0 n g)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G [TyN1] [TyN1] [g] 0 TyN1 TyN1 g n
                                            Hctx eq_refl eq_refl eq_refl (TB_Cons _ _ _ _ _ _ _ Hg (TB_Nil _))
                                            eq_refl eq_refl eq_refl Hn)]).
  assert (Hsub_g : tm_subst0 n g = sub_N1_tm m n)
    by (unfold g, tm_subst0; rewrite tm_subst_sub_N1_tm; cbn [tm_subst scons]; rewrite tm_subst_scons_shift; reflexivity).
  rewrite Hsub_g in Hd5b.
  assert (Hfi : has_type (TyN1 :: G) (TmInr TyOne TyN1 (TmVar 0)) (TySum TyOne TyN1))
    by (apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyN1 (TySum TyOne TyN1) _ _ _ Hfi Hd5b) as Hci; unfold tm_subst0 in Hci; simpl in Hci.
  assert (Hmap_eq : muIPV_nd G Delta
                      (FmEq (TySum TyOne TyN1)
                        (TmMap FN1 (TmInr TyOne TyN1 n) [g])
                        (TmInr TyOne TyN1 (sub_N1_tm m n))))
    by (eapply ipv_eq_trans; [exact Hd5a | exact Hci]).
  pose proof (ipv_eq_cong G Delta (TySum TyOne TyN1) TyN1 (sub_N1_step m) _ _ (has_type_sub_N1_step G m Hm) Hmap_eq) as Hcs.
  rewrite (tm_subst0_sub_N1_step (TmInr TyOne TyN1 (sub_N1_tm m n)) m) in Hcs.
  pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyN1 TyN1 (sub_N1_tm m n) (tm_shift m) (TmPredN1 (TmVar 0))
                eq_refl (has_type_sub_N1_tm G m n Hm Hn)
                (has_type_weaken G TyOne m TyN1 eq_refl Hm)
                (has_type_PredN1 (TyN1 :: G) (TmVar 0) (T_Var (TyN1 :: G) 0 TyN1 ltac:(solve_ctx) eq_refl))) as Hax.
  unfold tm_subst0 in Hax; cbn [tm_subst scons] in Hax.
  unfold iter_step_cand; unfold sub_N1_step at 1; cbn [tm_ren]; rewrite !up_ren_tm_shift.
  change (TmIter FN1 TyN1 (TmVar 0)
            (TmCase (TmVar 0) (tm_shift (tm_shift (tm_shift m))) (TmPredN1 (TmVar 0))) (tm_shift m))
    with g.
  eapply ipv_eq_trans; [exact Hcs | apply ND_Ax; [exact HDel | exact Hax]].
Qed.

Theorem sub_N1_le_prv :
  muIPV_prv [TyN1; TyN1] (FmSub TyN1 TyN1 (sub_N1_tm (TmVar 1) (TmVar 0)) (TmVar 1)).
Proof.
  apply (n1_ind_apply [TyN1] (FmSub TyN1 TyN1 (sub_N1_tm (TmVar 1) (TmVar 0)) (TmVar 1))).
  - apply WF_Sub; [apply has_type_sub_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]].
  - solve_d0.
  - unfold fm_subst0; cbn [fm_subst]; rewrite tm_subst_sub_N1_tm; cbn [tm_subst scons].
    assert (Hm : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    eapply ipv_sub_eq_l;
      [ apply ipv_eq_sym, sub_N1_zero_nd; [constructor | exact Hm]
      | apply sub_refl_nd; [reflexivity | constructor | exact Hm] ].
  - cbn [fm_subst]; rewrite tm_subst_sub_N1_tm; cbn [tm_subst scons].
    set (G1 := [TyN1; TyN1]); set (D1 := [FmSub TyN1 TyN1 (sub_N1_tm (TmVar 1) (TmVar 0)) (TmVar 1)]).
    assert (Hn : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hm : has_type G1 (TmVar 1) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [apply has_type_sub_N1_tm; auto | exact Hm] | constructor]).
    assert (Hsub_pred : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmPredN1 (sub_N1_tm (TmVar 1) (TmVar 0))) (TmVar 1))).
    { eapply ipv_sub_trans;
        [ apply pred_sub_self_nd; [exact HD1 | apply has_type_sub_N1_tm; auto]
        | apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity] ]. }
    pose proof (sub_N1_cand_succ_nd G1 D1 (TmVar 1) (TmVar 0) HD1 Hm Hn) as Hcand.
    assert (Hv : has_type G1 (TmInr TyOne TyN1 (TmVar 0)) (unfold_mu FN1))
      by (apply T_Inr; [reflexivity | exact Hn]).
    assert (HI1 : muIPV_nd G1 D1
                    (FmImp (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyN1 (TmInr TyOne TyN1 (TmVar 0)) (sub_N1_step (TmVar 1)) (TmVar 1))) (TmNorm (TmVar 1)))
                           (FmEq TyN1 (sub_N1_tm (TmVar 1) (TmSucc (TmVar 0)))
                                      (iter_step_cand FN1 TyN1 (TmInr TyOne TyN1 (TmVar 0)) (sub_N1_step (TmVar 1)) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_I1 Intuitionistic G1 FN1 TyN1 TyN1 _ (sub_N1_step (TmVar 1)) (TmVar 1) eq_refl eq_refl Hv (has_type_sub_N1_step G1 (TmVar 1) Hm) Hm)]).
    assert (Hfn : has_type (TyN1 :: G1) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G1 D1 TyN1 TyN1 _ _ _ Hfn Hcand) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
    assert (Hle_n : muIPV_nd G1 D1
                      (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyN1 (TmInr TyOne TyN1 (TmVar 0)) (sub_N1_step (TmVar 1)) (TmVar 1))) (TmNorm (TmVar 1))))
      by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc | eapply ipv_norm_mono; exact Hsub_pred]).
    eapply ipv_sub_eq_l;
      [ apply ipv_eq_sym; eapply ipv_eq_trans; [eapply ND_ImpE; [exact HI1 | exact Hle_n] | exact Hcand]
      | exact Hsub_pred ].
Qed.

Lemma sub_N1_le_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (sub_N1_tm m n) m).
Proof.
  intros G Delta m n HDel Hm Hn.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 n m _ HDel Hn Hm sub_N1_le_prv) as H.
  cbn [fm_subst] in H; rewrite tm_subst_sub_N1_tm in H; cbn [tm_subst scons] in H; exact H.
Qed.

Lemma sub_N1_succ_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (sub_N1_tm m (TmSucc n)) (TmPredN1 (sub_N1_tm m n))).
Proof.
  intros G Delta m n HDel Hm Hn.
  assert (Hsub_pred : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmPredN1 (sub_N1_tm m n)) m)).
  { eapply ipv_sub_trans;
      [ apply pred_sub_self_nd; [exact HDel | apply has_type_sub_N1_tm; auto]
      | apply sub_N1_le_nd; auto ]. }
  pose proof (sub_N1_cand_succ_nd G Delta m n HDel Hm Hn) as Hcand.
  assert (Hv : has_type G (TmInr TyOne TyN1 n) (unfold_mu FN1))
    by (apply T_Inr; [reflexivity | exact Hn]).
  assert (HI1 : muIPV_nd G Delta
                  (FmImp (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyN1 (TmInr TyOne TyN1 n) (sub_N1_step m) m)) (TmNorm m))
                         (FmEq TyN1 (sub_N1_tm m (TmSucc n))
                                    (iter_step_cand FN1 TyN1 (TmInr TyOne TyN1 n) (sub_N1_step m) m))))
    by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G FN1 TyN1 TyN1 _ (sub_N1_step m) m eq_refl eq_refl Hv (has_type_sub_N1_step G m Hm) Hm)]).
  assert (Hfn : has_type (TyN1 :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hfn Hcand) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
  eapply ipv_eq_trans;
    [ eapply ND_ImpE; [exact HI1 | eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc | eapply ipv_norm_mono; exact Hsub_pred]]
    | exact Hcand ].
Qed.

Lemma tm_subst_PredN1 : forall sig x,
  tm_subst sig (TmPredN1 x) = TmPredN1 (tm_subst sig x).
Proof. intros; reflexivity. Qed.

Theorem sub_N1_pred_comm_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (sub_N1_tm (TmPredN1 (TmVar 1)) (TmVar 0))
               (TmPredN1 (sub_N1_tm (TmVar 1) (TmVar 0)))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmEq TyN1 (sub_N1_tm (TmPredN1 (TmVar 1)) (TmVar 0))
                      (TmPredN1 (sub_N1_tm (TmVar 1) (TmVar 0))))).
  - apply WF_Eq;
      [ apply has_type_sub_N1_tm; [apply has_type_PredN1, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]
      | apply has_type_PredN1, has_type_sub_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] ].
  - solve_d0.
  - unfold fm_subst0; cbn [fm_subst]; rewrite !tm_subst_PredN1, !tm_subst_sub_N1_tm, !tm_subst_PredN1; cbn [tm_subst scons].
    assert (Hm : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hfp : has_type (TyN1 :: [TyN1]) (TmPredN1 (TmVar 0)) TyN1)
      by (apply has_type_PredN1, T_Var; [solve_ctx | reflexivity]).
    eapply ipv_eq_trans;
      [ apply sub_N1_zero_nd; [constructor | apply has_type_PredN1; exact Hm]
      | apply ipv_eq_sym; exact (ipv_eq_cong [TyN1] [] TyN1 TyN1 _ _ _ Hfp (sub_N1_zero_nd [TyN1] [] (TmVar 0) (Forall_nil _) Hm)) ].
  - cbn [fm_subst]; rewrite !tm_subst_PredN1, !tm_subst_sub_N1_tm, !tm_subst_PredN1; cbn [tm_subst scons].
    set (G1 := [TyN1; TyN1]).
    set (D1 := [FmEq TyN1 (sub_N1_tm (TmPredN1 (TmVar 1)) (TmVar 0)) (TmPredN1 (sub_N1_tm (TmVar 1) (TmVar 0)))]).
    assert (Hn : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hm : has_type G1 (TmVar 1) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; [apply has_type_sub_N1_tm; [apply has_type_PredN1; exact Hm | exact Hn] | apply has_type_PredN1, has_type_sub_N1_tm; auto] | constructor]).
    assert (Hfp : has_type (TyN1 :: G1) (TmPredN1 (TmVar 0)) TyN1)
      by (apply has_type_PredN1, T_Var; [solve_ctx | reflexivity]).
    eapply ipv_eq_trans; [apply sub_N1_succ_nd; [exact HD1 | apply has_type_PredN1; exact Hm | exact Hn] |].
    eapply ipv_eq_trans;
      [ exact (ipv_eq_cong G1 D1 TyN1 TyN1 _ _ _ Hfp (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G1 D1 _ ltac:(solve_ctx) HD1 (or_introl eq_refl)))
      | apply ipv_eq_sym; exact (ipv_eq_cong G1 D1 TyN1 TyN1 _ _ _ Hfp (sub_N1_succ_nd G1 D1 (TmVar 1) (TmVar 0) HD1 Hm Hn)) ].
Qed.

Lemma sub_N1_succ_succ_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (sub_N1_tm (TmSucc m) (TmSucc n)) (sub_N1_tm m n)).
Proof.
  intros G Delta m n HDel Hm Hn.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 n (TmSucc m) _ HDel Hn (has_type_Succ _ _ Hm) sub_N1_pred_comm_prv) as Hc.
  cbn [fm_subst] in Hc; rewrite !tm_subst_PredN1, !tm_subst_sub_N1_tm, !tm_subst_PredN1 in Hc; cbn [tm_subst scons] in Hc.
  assert (Hf : has_type (TyN1 :: G) (sub_N1_tm (TmVar 0) (tm_shift n)) TyN1)
    by (apply has_type_sub_N1_tm; [apply T_Var; [solve_ctx | reflexivity] | solve_weaken]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hf (pred_succ_eq_nd G Delta m HDel Hm)) as Hps.
  unfold tm_subst0 in Hps; rewrite !tm_subst_sub_N1_tm in Hps; cbn [tm_subst scons] in Hps;
    rewrite !tm_subst_scons_shift in Hps.
  eapply ipv_eq_trans; [apply sub_N1_succ_nd; [exact HDel | apply has_type_Succ; exact Hm | exact Hn] |].
  eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | exact Hps].
Qed.

(** Boolean tally comparison [\mathsf{le\_N1\_tm}(m, n) : \mathsf{2}] *)
Definition le_N1_tm (m n : tm) : tm :=
  is_zero_N1 (sub_N1_tm m n).

Lemma has_type_le_N1_tm : forall G m n,
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  has_type G (le_N1_tm m n) TyTwo.
Proof.
  intros G m n Hm Hn; apply has_type_is_zero_N1, has_type_sub_N1_tm; auto.
Qed.

Lemma tm_ren_le_N1_tm : forall xi m n,
  tm_ren xi (le_N1_tm m n) = le_N1_tm (tm_ren xi m) (tm_ren xi n).
Proof.
  intros xi m n; unfold le_N1_tm; rewrite tm_ren_is_zero_N1, tm_ren_sub_N1_tm; reflexivity.
Qed.

Lemma tm_subst_le_N1_tm : forall sig m n,
  tm_subst sig (le_N1_tm m n) = le_N1_tm (tm_subst sig m) (tm_subst sig n).
Proof.
  intros sig m n; unfold le_N1_tm; rewrite tm_subst_is_zero_N1, tm_subst_sub_N1_tm; reflexivity.
Qed.

(** Step helper for [m = S m'] by 1-step induction on [n]:
    [(\forall n' \sqsubseteq n.\; (\mathsf{le\_N1}(m', n') = \mathsf{tt} \leftrightarrow m' \sqsubseteq n')) \to
     (\mathsf{le\_N1}(\mathsf{S} m', n) = \mathsf{tt} \leftrightarrow \mathsf{S} m' \sqsubseteq n)] *)
Lemma fm_subst_Imp : forall sig p q,
  fm_subst sig (FmImp p q) = FmImp (fm_subst sig p) (fm_subst sig q).
Proof. intros; reflexivity. Qed.

Lemma le_N1_succ_l_step_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp
      (FmBForallSub TyN1 TyN1 (TmVar 0)
        (FmIff (FmEq TyTwo (le_N1_tm (TmVar 2) (TmVar 0)) TmTrue)
               (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0))))
      (FmIff (FmEq TyTwo (le_N1_tm (TmSucc (TmVar 1)) (TmVar 0)) TmTrue)
             (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0)))).
Proof.
  set (psi :=
    FmImp
      (FmBForallSub TyN1 TyN1 (TmVar 0)
        (FmIff (FmEq TyTwo (le_N1_tm (TmVar 2) (TmVar 0)) TmTrue)
               (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0))))
      (FmIff (FmEq TyTwo (le_N1_tm (TmSucc (TmVar 1)) (TmVar 0)) TmTrue)
             (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0)))).
  apply (n1_ind_apply [TyN1] psi).
  - apply WF_Imp.
    + eapply wf_fm_BForallSub; [reflexivity | apply T_Var; [solve_ctx | reflexivity] |].
      apply WF_And; apply WF_Imp;
        [ apply WF_Eq; [apply has_type_le_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx]
        | apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
        | apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
        | apply WF_Eq; [apply has_type_le_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] ].
    + apply WF_And; apply WF_Imp;
        [ apply WF_Eq; [apply has_type_le_N1_tm; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]] | apply has_type_True; solve_ctx]
        | apply WF_Sub; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]
        | apply WF_Sub; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]
        | apply WF_Eq; [apply has_type_le_N1_tm; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]] | apply has_type_True; solve_ctx] ].
  - unfold psi, FmIff; solve_d0.
  - (* n = 0 *)
    unfold psi, fm_subst0; rewrite fm_subst_Imp, fm_subst_BForallSub; unfold FmIff; cbn [fm_subst];
      rewrite !tm_subst_le_N1_tm; cbn [tm_subst up_tm scons].
    assert (Hm : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    set (Hyp0 := FmBForallSub TyN1 TyN1 TmZeroN1
                   (FmAnd (FmImp (FmEq TyTwo (le_N1_tm (TmVar 1) (TmVar 0)) TmTrue) (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)))
                          (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)) (FmEq TyTwo (le_N1_tm (TmVar 1) (TmVar 0)) TmTrue)))).
    assert (HwHyp0 : wf_fm [TyN1] Hyp0).
    { eapply wf_fm_BForallSub; [reflexivity | apply has_type_ZeroN1; reflexivity |].
      apply WF_And; apply WF_Imp;
        [ apply WF_Eq; [apply has_type_le_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx]
        | apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
        | apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
        | apply WF_Eq; [apply has_type_le_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] ]. }
    apply ND_ImpI; [exact HwHyp0 |].
    apply ipv_iff_intro;
      [ apply WF_Eq; [apply has_type_le_N1_tm; [apply has_type_Succ; exact Hm | apply has_type_ZeroN1; reflexivity] | apply has_type_True; reflexivity]
      | apply WF_Sub; [apply has_type_Succ; exact Hm | apply has_type_ZeroN1; reflexivity] | |].
    + set (D1 := [FmEq TyTwo (le_N1_tm (TmSucc (TmVar 0)) TmZeroN1) TmTrue; Hyp0]).
      assert (HD1 : Forall (wf_fm [TyN1]) D1)
        by (constructor; [apply WF_Eq; [apply has_type_le_N1_tm; [apply has_type_Succ; exact Hm | apply has_type_ZeroN1; reflexivity] | apply has_type_True; reflexivity] | constructor; [exact HwHyp0 | constructor]]).
      apply ND_BotE; [apply WF_Sub; [apply has_type_Succ; exact Hm | apply has_type_ZeroN1; reflexivity] |].
      pose proof (sub_N1_zero_nd [TyN1] D1 (TmSucc (TmVar 0)) HD1 (has_type_Succ _ _ Hm)) as Hsz.
      assert (Hfz : has_type (TyN1 :: [TyN1]) (is_zero_N1 (TmVar 0)) TyTwo)
        by (apply has_type_is_zero_N1, T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong [TyN1] D1 TyN1 TyTwo _ _ _ Hfz Hsz) as Hcz; unfold tm_subst0 in Hcz; simpl in Hcz.
      assert (Hff : muIPV_nd [TyN1] D1 (FmEq TyTwo (le_N1_tm (TmSucc (TmVar 0)) TmZeroN1) TmFalse))
        by (eapply ipv_eq_trans; [exact Hcz | apply is_zero_N1_succ_nd; [exact HD1 | exact Hm]]).
      eapply nd_not_elim; [apply false_neq_true_nd; [reflexivity | exact HD1] |].
      eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hff | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]].
    + set (D1 := [FmSub TyN1 TyN1 (TmSucc (TmVar 0)) TmZeroN1; Hyp0]).
      assert (HD1 : Forall (wf_fm [TyN1]) D1)
        by (constructor; [apply WF_Sub; [apply has_type_Succ; exact Hm | apply has_type_ZeroN1; reflexivity] | constructor; [exact HwHyp0 | constructor]]).
      apply ND_BotE; [apply WF_Eq; [apply has_type_le_N1_tm; [apply has_type_Succ; exact Hm | apply has_type_ZeroN1; reflexivity] | apply has_type_True; reflexivity] |].
      pose proof (nd_iff_l _ _ _ _ _ _ (sub_zero_n1_nd [TyN1] D1 (TmSucc (TmVar 0)) HD1 (has_type_Succ _ _ Hm))
                    (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) [TyN1] D1 _ eq_refl HD1 (or_introl eq_refl))) as Heqz.
      eapply ND_ImpE; [apply (zero_neq_succ_nd [TyN1] D1 (TmVar 0) HD1 Hm) | apply ipv_eq_sym; exact Heqz].
  - (* n = S n' *)
    unfold psi at 2; rewrite fm_subst_Imp, fm_subst_BForallSub; unfold FmIff; cbn [fm_subst];
      rewrite !tm_subst_le_N1_tm; cbn [tm_subst up_tm scons].
    set (G1 := [TyN1; TyN1]).
    assert (Hn : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hm : has_type G1 (TmVar 1) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (HwPsi : wf_fm G1 psi).
    { apply WF_Imp.
      - eapply wf_fm_BForallSub; [reflexivity | exact Hn |].
        apply WF_And; apply WF_Imp;
          [ apply WF_Eq; [apply has_type_le_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx]
          | apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
          | apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
          | apply WF_Eq; [apply has_type_le_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] ].
      - apply WF_And; apply WF_Imp;
          [ apply WF_Eq; [apply has_type_le_N1_tm; [apply has_type_Succ; exact Hm | exact Hn] | apply has_type_True; solve_ctx]
          | apply WF_Sub; [apply has_type_Succ; exact Hm | exact Hn]
          | apply WF_Sub; [apply has_type_Succ; exact Hm | exact Hn]
          | apply WF_Eq; [apply has_type_le_N1_tm; [apply has_type_Succ; exact Hm | exact Hn] | apply has_type_True; solve_ctx] ]. }
    set (HypS := FmBForallSub TyN1 TyN1 (TmSucc (TmVar 0))
                   (FmAnd (FmImp (FmEq TyTwo (le_N1_tm (TmVar 2) (TmVar 0)) TmTrue) (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0)))
                          (FmImp (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0)) (FmEq TyTwo (le_N1_tm (TmVar 2) (TmVar 0)) TmTrue)))).
    assert (HwHypS : wf_fm G1 HypS).
    { eapply wf_fm_BForallSub; [reflexivity | apply has_type_Succ; exact Hn |].
      apply WF_And; apply WF_Imp;
        [ apply WF_Eq; [apply has_type_le_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx]
        | apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
        | apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
        | apply WF_Eq; [apply has_type_le_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] ]. }
    apply ND_ImpI; [exact HwHypS |].
    set (D1 := [HypS; psi]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [exact HwHypS | constructor; [exact HwPsi | constructor]]).
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G1 D1 TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0)) _
                  Hn (has_type_Succ _ _ Hn)
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G1 D1 HypS ltac:(solve_ctx) HD1 (or_introl eq_refl))
                  (n_sub_succ_n_nd G1 D1 (TmVar 0) HD1 Hn)) as Hinst.
    unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst; rewrite !tm_subst_le_N1_tm in Hinst; cbn [tm_subst TmTrue scons] in Hinst.
    assert (Hle_eq : muIPV_nd G1 D1
                       (FmEq TyTwo (le_N1_tm (TmSucc (TmVar 1)) (TmSucc (TmVar 0)))
                                   (le_N1_tm (TmVar 1) (TmVar 0)))).
    { assert (Hfz : has_type (TyN1 :: G1) (is_zero_N1 (TmVar 0)) TyTwo)
        by (apply has_type_is_zero_N1, T_Var; [solve_ctx | reflexivity]).
      exact (ipv_eq_cong G1 D1 TyN1 TyTwo _ _ _ Hfz (sub_N1_succ_succ_nd G1 D1 (TmVar 1) (TmVar 0) HD1 Hm Hn)). }
    set (L := FmEq TyTwo (le_N1_tm (TmSucc (TmVar 1)) (TmSucc (TmVar 0))) TmTrue).
    set (R := FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0))).
    assert (HwL : wf_fm G1 L)
      by (apply WF_Eq; [apply has_type_le_N1_tm; [apply has_type_Succ; exact Hm | apply has_type_Succ; exact Hn] | apply has_type_True; solve_ctx]).
    assert (HwR : wf_fm G1 R)
      by (apply WF_Sub; [apply has_type_Succ; exact Hm | apply has_type_Succ; exact Hn]).
    apply ipv_iff_intro; [exact HwL | exact HwR | |].
    + set (D2 := L :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [exact HwL | exact HD1]).
      assert (Hle_mn : muIPV_nd G1 D2 (FmEq TyTwo (le_N1_tm (TmVar 1) (TmVar 0)) TmTrue)).
      { eapply ipv_eq_trans;
          [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwL | exact Hle_eq]
          | apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity] ]. }
      pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwL (ND_AndE1 _ _ _ _ _ _ Hinst)) as Hfw.
      apply ipv_succ_mono; eapply ND_ImpE; [exact Hfw | exact Hle_mn].
    + set (D2 := R :: D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [exact HwR | exact HD1]).
      pose proof (nd_iff_l _ _ _ _ _ _ (succ_cancel_nd G1 D2 (TmVar 1) (TmVar 0) HD2 Hm Hn)
                    (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G1 D2 R ltac:(solve_ctx) HD2 (or_introl eq_refl))) as Hmn.
      pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwR (ND_AndE2 _ _ _ _ _ _ Hinst)) as Hbw.
      eapply ipv_eq_trans;
        [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwR | exact Hle_eq]
        | eapply ND_ImpE; [exact Hbw | exact Hmn] ].
Qed.

Theorem le_N1_spec_prv :
  muIPV_prv [TyN1; TyN1]
    (FmBForallSub TyN1 TyN1 (TmVar 1)
      (FmIff (FmEq TyTwo (le_N1_tm (TmVar 1) (TmVar 0)) TmTrue)
             (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)))).
Proof.
  set (phi :=
    FmBForallSub TyN1 TyN1 (TmVar 1)
      (FmIff (FmEq TyTwo (le_N1_tm (TmVar 1) (TmVar 0)) TmTrue)
             (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)))).
  apply (n1_ind_apply [TyN1] phi).
  - eapply wf_fm_BForallSub; [reflexivity | apply T_Var; [solve_ctx | reflexivity] |].
    apply WF_And; apply WF_Imp;
      [ apply WF_Eq; [apply has_type_le_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx]
      | apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
      | apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
      | apply WF_Eq; [apply has_type_le_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] ].
  - unfold phi, FmIff; solve_d0.
  - (* Base m = 0 *)
    unfold phi, fm_subst0; rewrite fm_subst_BForallSub; unfold FmIff; cbn [fm_subst];
      rewrite !tm_subst_le_N1_tm; cbn [tm_subst scons].
    assert (Hn0 : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact Hn0 | constructor |].
    set (G1 := [TyN1; TyN1]); set (D1 := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]).
    assert (Hn : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [exact Hn | apply T_Var; [solve_ctx | reflexivity]] | constructor]).
    apply ipv_iff_intro;
      [ apply WF_Eq; [apply has_type_le_N1_tm; [apply has_type_ZeroN1; solve_ctx | exact Hn] | apply has_type_True; solve_ctx]
      | apply WF_Sub; [apply has_type_ZeroN1; solve_ctx | exact Hn] | |].
    + apply ipv_zero_le_nd;
        [ constructor; [apply WF_Eq; [apply has_type_le_N1_tm; [apply has_type_ZeroN1; solve_ctx | exact Hn] | apply has_type_True; solve_ctx] | exact HD1]
        | exact Hn ].
    + set (D2 := FmSub TyN1 TyN1 TmZeroN1 (TmVar 0) :: D1).
      assert (HD2 : Forall (wf_fm G1) D2)
        by (constructor; [apply WF_Sub; [apply has_type_ZeroN1; solve_ctx | exact Hn] | exact HD1]).
      pose proof (sub_N1_le_nd G1 D2 TmZeroN1 (TmVar 0) HD2 (has_type_ZeroN1 G1 ltac:(solve_ctx)) Hn) as Hle0.
      pose proof (nd_iff_l _ _ _ _ _ _ (sub_zero_n1_nd G1 D2 _ HD2 (has_type_sub_N1_tm _ _ _ (has_type_ZeroN1 G1 ltac:(solve_ctx)) Hn)) Hle0) as Heq0.
      exact (nd_iff_r _ _ _ _ _ _
               (is_zero_N1_iff_nd G1 D2 (sub_N1_tm TmZeroN1 (TmVar 0)) HD2 (has_type_sub_N1_tm _ _ _ (has_type_ZeroN1 G1 ltac:(solve_ctx)) Hn))
               Heq0).
  - (* Step m = S m' *)
    unfold phi at 2; rewrite fm_subst_BForallSub; unfold FmIff; cbn [fm_subst];
      rewrite !tm_subst_le_N1_tm; cbn [tm_subst scons].
    set (G1 := [TyN1; TyN1]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hn0 : has_type G1 (TmVar 1) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (HwPhi : wf_fm G1 phi).
    { eapply wf_fm_BForallSub; [reflexivity | exact Hn0 |].
      apply WF_And; apply WF_Imp;
        [ apply WF_Eq; [apply has_type_le_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx]
        | apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
        | apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
        | apply WF_Eq; [apply has_type_le_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] ]. }
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact Hn0 | constructor; [exact HwPhi | constructor] |].
    cbn [map].
    set (G2 := TyN1 :: G1).
    assert (Hn : has_type G2 (TmVar 0) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hm2 : has_type G2 (TmVar 1) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hn0_2 : has_type G2 (TmVar 2) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    set (D2 := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 2); fm_shift phi]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Sub; auto | change [fm_shift phi] with (map fm_shift [phi]); apply Forall_map_fm_shift; [reflexivity | constructor; [exact HwPhi | constructor]]]).
    assert (HIH_n0 : muIPV_nd G2 D2
                       (FmBForallSub TyN1 TyN1 (TmVar 2)
                         (FmIff (FmEq TyTwo (le_N1_tm (TmVar 2) (TmVar 0)) TmTrue)
                                (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0))))).
    { pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D2 (fm_shift phi) ltac:(solve_ctx) HD2 (or_intror (or_introl eq_refl))) as Hh.
      unfold phi, fm_shift in Hh; rewrite fm_ren_BForallSub in Hh; unfold FmIff in Hh; cbn [fm_ren] in Hh;
        rewrite !tm_ren_le_N1_tm in Hh; cbn [tm_ren up_ren] in Hh; exact Hh. }
    (* Narrow bound from n0 (TmVar 2) to n (TmVar 0) using n <= n0! *)
    assert (HIH_n : muIPV_nd G2 D2
                      (FmBForallSub TyN1 TyN1 (TmVar 0)
                        (FmIff (FmEq TyTwo (le_N1_tm (TmVar 2) (TmVar 0)) TmTrue)
                               (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0))))).
    { apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [reflexivity | exact Hn | exact HD2 |].
      unfold FmIff.
      set (G3 := TyN1 :: G2).
      set (D3 := FmSub TyN1 TyN1 (TmVar 0) (TmVar 1) :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G3) D3)
        by (constructor; [apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply Forall_map_fm_shift; [reflexivity | exact HD2]]).
      assert (HIH3 : muIPV_nd G3 D3
                       (FmBForallSub TyN1 TyN1 (TmVar 3)
                         (FmIff (FmEq TyTwo (le_N1_tm (TmVar 3) (TmVar 0)) TmTrue)
                                (FmSub TyN1 TyN1 (TmVar 3) (TmVar 0))))).
      { pose proof (ND_Weak Intuitionistic (muPV_axiom Intuitionistic) G2 D2 TyN1 _ eq_refl HIH_n0) as Hw0.
        unfold fm_shift in Hw0 at 2; rewrite fm_ren_BForallSub in Hw0; unfold FmIff in Hw0; cbn [fm_ren TmTrue] in Hw0;
          rewrite !tm_ren_le_N1_tm in Hw0; cbn [tm_ren up_ren] in Hw0.
        exact (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _
                 (WF_Sub G3 TyN1 TyN1 (TmVar 0) (TmVar 1) (T_Var G3 0 TyN1 ltac:(solve_ctx) eq_refl) (T_Var G3 1 TyN1 ltac:(solve_ctx) eq_refl)) Hw0). }
      assert (Hx_n0 : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 3))).
      { eapply ipv_sub_trans;
          [ apply ND_Hyp; [solve_ctx | exact HD3 | left; reflexivity]
          | apply ND_Hyp; [solve_ctx | exact HD3 | right; left; reflexivity] ]. }
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 TyN1 TyN1 (TmVar 0) (TmVar 3) _
                    (T_Var G3 0 TyN1 ltac:(solve_ctx) eq_refl) (T_Var G3 3 TyN1 ltac:(solve_ctx) eq_refl)
                    HIH3 Hx_n0) as He0.
      unfold fm_subst0, FmIff in He0; cbn [fm_subst] in He0; rewrite !tm_subst_le_N1_tm in He0; cbn [tm_subst scons] in He0; exact He0. }
    pose proof (ipv_inst2 G2 D2 TyN1 TyN1 (TmVar 0) (TmVar 1) _ HD2 Hn Hm2 le_N1_succ_l_step_prv) as Hstep.
    rewrite fm_subst_Imp, fm_subst_BForallSub in Hstep; unfold FmIff in Hstep; cbn [fm_subst] in Hstep;
      rewrite !tm_subst_le_N1_tm in Hstep; cbn [tm_subst up_tm scons] in Hstep.
    eapply ND_ImpE; [exact Hstep | exact HIH_n].
Qed.

Lemma le_N1_tm_iff_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (le_N1_tm m n) TmTrue)
           (FmSub TyN1 TyN1 m n)).
Proof.
  intros G Delta m n HDel Hm Hn.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 m n _ HDel Hm Hn le_N1_spec_prv) as H0.
  rewrite fm_subst_BForallSub in H0; unfold FmIff in H0; cbn [fm_subst] in H0;
    rewrite !tm_subst_le_N1_tm in H0; cbn [tm_subst up_tm scons] in H0.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 n n _ Hn Hn H0 (sub_refl_nd TyN1 G Delta n eq_refl HDel Hn)) as H1.
  unfold fm_subst0, FmIff in H1; cbn [fm_subst] in H1;
    rewrite !tm_subst_le_N1_tm in H1; cbn [tm_subst up_tm scons] in H1;
    rewrite !tm_subst_scons_shift in H1; exact H1.
Qed.

Theorem le_N1_tm_iff_prv :
  muIPV_prv [TyN1; TyN1]
    (FmIff (FmEq TyTwo (le_N1_tm (TmVar 0) (TmVar 1)) TmTrue)
           (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))).
Proof.
  apply ipv_to_prv, le_N1_tm_iff_nd;
    [constructor | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]].
Qed.

(** Free standard-model specification of [\mathsf{le\_N1\_tm}] via [\mu\mathsf{IPV}] soundness! *)
Corollary eval_le_N1_tm_spec : forall G m n eta,
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  wf_env G eta ->
  (eval_tm eta (le_N1_tm m n) = VInr VUnit <-> val_size (eval_tm eta m) <= val_size (eval_tm eta n)) /\
  (eval_tm eta (le_N1_tm m n) = VInl VUnit <-> ~ (val_size (eval_tm eta m) <= val_size (eval_tm eta n))).
Proof.
  intros G m n eta Hm Hn Heta.
  pose proof (muIPV_sound G _ eta (ipv_to_prv _ _ (le_N1_tm_iff_nd G [] m n (Forall_nil _) Hm Hn)) Heta) as Hiff.
  change ((eval_tm eta (le_N1_tm m n) = VInr VUnit -> sem_sub TyN1 (eval_tm eta m) TyN1 (eval_tm eta n) = true) /\
          (sem_sub TyN1 (eval_tm eta m) TyN1 (eval_tm eta n) = true -> eval_tm eta (le_N1_tm m n) = VInr VUnit)) in Hiff.
  destruct Hiff as [Hlr Hrl].
  pose proof (eval_tm_wf G (le_N1_tm m n) TyTwo eta (has_type_le_N1_tm G m n Hm Hn) Heta) as Hwf.
  pose proof (eval_tm_wf G m TyN1 eta Hm Heta) as Hwfm.
  pose proof (eval_tm_wf G n TyN1 eta Hn Heta) as Hwfn.
  assert (Hsub_sz : sem_sub TyN1 (eval_tm eta m) TyN1 (eval_tm eta n) = true <->
                    val_size (eval_tm eta m) <= val_size (eval_tm eta n)).
  { rewrite <- (nat_to_tally_of_wf (eval_tm eta m) Hwfm), <- (nat_to_tally_of_wf (eval_tm eta n) Hwfn).
    rewrite sem_sub_tally_iff_le, !val_size_nat_to_tally; lia. }
  rewrite Hsub_sz in Hlr, Hrl.
  split; [split; [exact Hlr | exact Hrl] |].
  destruct (eval_tm eta (le_N1_tm m n)) as [| [| | | |] | [| | | |] | |] eqn:Ev;
    simpl in Hwf; try discriminate.
  - split; [intros _ Hle; apply Hrl in Hle; discriminate | intros _; reflexivity].
  - split; [discriminate | intros Hnle; exfalso; apply Hnle, Hlr; reflexivity].
Qed.

(* ========================================================================= *)
(** ** Part 2: Theorem 4.5 — [\mathsf{FP}]-Completeness over Arbitrary Inductive Sorts *)
(* ========================================================================= *)

(** *** Semantic Encoding [\mathsf{sem\_penc\_W}] and Standard-Model Equations for [\mathsf{enc}_\tau] *)

Definition val_nil : val := VFold (VInl VUnit).
Definition val_cons (x xs : val) : val := VFold (VInr (VPair x xs)).

Fixpoint val_app (u v : val) : val :=
  match u with
  | VFold (VInr (VPair x xs)) => val_cons x (val_app xs v)
  | _ => v
  end.

Lemma wf_val_nil : forall tau,
  is_closed tau = true ->
  wf_val val_nil (TyList tau) = true.
Proof.
  intros tau _; change (wf_val val_nil (TyList tau)) with (wf_val (VInl VUnit) (unfold_mu (FList tau))).
  rewrite unfold_mu_FList; reflexivity.
Qed.

Lemma wf_val_cons : forall tau x xs,
  is_closed tau = true ->
  wf_val x tau = true ->
  wf_val xs (TyList tau) = true ->
  wf_val (val_cons x xs) (TyList tau) = true.
Proof.
  intros tau x xs _ Hx Hxs.
  change (wf_val (val_cons x xs) (TyList tau)) with (wf_val (VInr (VPair x xs)) (unfold_mu (FList tau))).
  rewrite unfold_mu_FList; simpl; rewrite Hx; exact Hxs.
Qed.

Lemma wf_val_TyList_inv : forall tau w,
  is_closed tau = true ->
  wf_val w (TyList tau) = true ->
  w = val_nil \/ exists x xs, w = val_cons x xs /\ wf_val x tau = true /\ wf_val xs (TyList tau) = true.
Proof.
  intros tau w _ Hw.
  destruct w as [| | | | z]; try (simpl in Hw; discriminate).
  change (wf_val (VFold z) (TyList tau) = true) with (wf_val z (unfold_mu (FList tau)) = true) in Hw.
  rewrite unfold_mu_FList in Hw.
  destruct z as [| u | p | |]; simpl in Hw; try discriminate.
  - destruct u; simpl in Hw; try discriminate; left; reflexivity.
  - destruct p as [| | | x xs |]; simpl in Hw; try discriminate.
    apply andb_true_iff in Hw as [Hx Hxs].
    right; exists x, xs; split; [reflexivity | split; assumption].
Qed.

Lemma wf_val_app : forall tau u v,
  is_closed tau = true ->
  wf_val u (TyList tau) = true ->
  wf_val v (TyList tau) = true ->
  wf_val (val_app u v) (TyList tau) = true.
Proof.
  intros tau u v Htau.
  assert (Hgen : forall n u, val_depth u <= n ->
    wf_val u (TyList tau) = true -> wf_val v (TyList tau) = true ->
    wf_val (val_app u v) (TyList tau) = true).
  { induction n as [|n IH]; intros u0 Hn Hu0 Hv0.
    - destruct u0; simpl in Hn; try lia; simpl; exact Hv0.
    - destruct (wf_val_TyList_inv tau u0 Htau Hu0) as [-> | [x [xs [-> [Hx Hxs]]]]].
      + simpl; exact Hv0.
      + simpl; apply wf_val_cons; [exact Htau | exact Hx | apply IH; [simpl in Hn; lia | exact Hxs | exact Hv0]]. }
  intros Hu Hv; exact (Hgen (val_depth u) u (Nat.le_refl _) Hu Hv).
Qed.

Lemma val_list_len_app : forall u v,
  val_list_len (val_app u v) = val_list_len u + val_list_len v.
Proof.
  assert (Hgen : forall n u v, val_depth u <= n ->
    val_list_len (val_app u v) = val_list_len u + val_list_len v).
  { induction n as [|n IH]; intros u v Hn.
    - destruct u; simpl in Hn; try lia; reflexivity.
    - destruct u as [| | | | [| | [| | | x xs |] | |]]; try reflexivity.
      cbn [val_app val_cons val_list_len Nat.add]; f_equal; apply IH; simpl in Hn; lia. }
  intros u v; exact (Hgen (val_depth u) u v (Nat.le_refl _)).
Qed.

Lemma val_app_nil_l : forall v, val_app val_nil v = v.
Proof. reflexivity. Qed.

Lemma val_app_nil_r : forall tau u,
  is_closed tau = true ->
  wf_val u (TyList tau) = true ->
  val_app u val_nil = u.
Proof.
  intros tau u Htau.
  assert (Hgen : forall n u, val_depth u <= n -> wf_val u (TyList tau) = true -> val_app u val_nil = u).
  { induction n as [|n IH]; intros u0 Hn Hu0.
    - destruct u0; simpl in Hn; try lia; destruct (wf_val_TyList_inv tau _ Htau Hu0) as [H | [? [? [H _]]]]; discriminate.
    - destruct (wf_val_TyList_inv tau u0 Htau Hu0) as [-> | [x [xs [-> [Hx Hxs]]]]]; [reflexivity |].
      cbn [val_app val_cons]; do 3 f_equal; apply IH; [simpl in Hn; lia | exact Hxs]. }
  intro Hu; exact (Hgen (val_depth u) u (Nat.le_refl _) Hu).
Qed.

Lemma val_app_assoc : forall u v w,
  val_app (val_app u v) w = val_app u (val_app v w).
Proof.
  assert (Hgen : forall n u v w, val_depth u <= n ->
    val_app (val_app u v) w = val_app u (val_app v w)).
  { induction n as [|n IH]; intros u v w Hn.
    - destruct u; simpl in Hn; try lia; reflexivity.
    - destruct u as [| | | | [| | [| | | x xs |] | |]]; try reflexivity.
      change (val_app (val_app (VFold (VInr (VPair x xs))) v) w)
        with (val_cons x (val_app (val_app xs v) w)).
      change (val_app (VFold (VInr (VPair x xs))) (val_app v w))
        with (val_cons x (val_app xs (val_app v w))).
      f_equal; apply IH; simpl in Hn; lia. }
  intros u v w; exact (Hgen (val_depth u) u v w (Nat.le_refl _)).
Qed.

Lemma eval_App_ext_vals : forall tau u1 v1 eta1 u2 v2 eta2,
  eval_tm eta1 u1 = eval_tm eta2 u2 ->
  eval_tm eta1 v1 = eval_tm eta2 v2 ->
  eval_tm eta1 (TmApp tau u1 v1) = eval_tm eta2 (TmApp tau u2 v2).
Proof.
  intros tau u1 v1 eta1 u2 v2 eta2 Hu Hv.
  unfold TmApp, TmAppB, TmListCata; cbn [eval_tm]; rewrite Hu, Hv.
  apply eval_iter_ext; intro z.
  unfold list_cata_step, app_cons_body, tm_shift.
  destruct z as [| a | [| | | b1 b2 |] | |]; simpl; try reflexivity.
  rewrite !eval_tm_ren; simpl; exact Hv.
Qed.

Lemma eval_App_val_app : forall tau G u v eta,
  is_closed tau = true ->
  has_type G u (TyList tau) ->
  has_type G v (TyList tau) ->
  wf_env G eta ->
  eval_tm eta (TmApp tau u v) = val_app (eval_tm eta u) (eval_tm eta v).
Proof.
  intros tau G u v eta Htau Hu Hv Heta.
  pose proof (eval_tm_wf G u (TyList tau) eta Hu Heta) as Hwu.
  pose proof (eval_tm_wf G v (TyList tau) eta Hv Heta) as Hwv.
  set (vu := eval_tm eta u) in *; set (vv := eval_tm eta v) in *.
  rewrite (eval_App_ext_vals tau u v eta (TmVar 1) (TmVar 0) (scons vv (scons vu (fun _ => VUnit))));
    [| reflexivity | reflexivity].
  clearbody vu vv; clear u v eta Hu Hv Heta.
  assert (Hgen : forall n vu, val_depth vu <= n -> wf_val vu (TyList tau) = true ->
    eval_tm (scons vv (scons vu (fun _ => VUnit))) (TmApp tau (TmVar 1) (TmVar 0)) = val_app vu vv).
  { induction n as [|n IH]; intros u0 Hn Hu0.
    - destruct u0; simpl in Hn; try lia.
      destruct (wf_val_TyList_inv tau _ Htau Hu0) as [H | [? [? [H _]]]]; discriminate.
    - destruct (wf_val_TyList_inv tau u0 Htau Hu0) as [-> | [x [xs [-> [Hx Hxs]]]]].
      + pose proof (muIPV_sound [TyList tau] _ (scons vv (fun _ => VUnit)) (app_nil_prv tau Htau)
                      ltac:(intros [| [|i]] a Ha; simpl in *; [inversion Ha; subst; exact Hwv | discriminate | discriminate])) as Hnil.
        change (eval_tm (scons vv (fun _ => VUnit)) (TmApp tau (TmNil tau) (TmVar 0)) = vv) in Hnil.
        rewrite <- Hnil at 2; apply eval_App_ext_vals; reflexivity.
      + pose proof (muIPV_sound [TyList tau; TyList tau; tau] _
                      (scons vv (scons xs (scons x (fun _ => VUnit)))) (app_cons_prv tau Htau)
                      ltac:(intros [| [| [| [|i]]]] a Ha; simpl in *;
                            try (inversion Ha; subst; assumption); discriminate)) as Hcons.
        change (eval_tm (scons vv (scons xs (scons x (fun _ => VUnit))))
                  (TmApp tau (TmCons tau (TmVar 2) (TmVar 1)) (TmVar 0)) =
                val_cons x (eval_tm (scons vv (scons xs (scons x (fun _ => VUnit))))
                              (TmApp tau (TmVar 1) (TmVar 0)))) in Hcons.
        transitivity (eval_tm (scons vv (scons xs (scons x (fun _ => VUnit))))
                        (TmApp tau (TmCons tau (TmVar 2) (TmVar 1)) (TmVar 0))).
        * apply eval_App_ext_vals; reflexivity.
        * rewrite Hcons; cbn [val_app val_cons]; do 3 f_equal.
          transitivity (eval_tm (scons vv (scons xs (fun _ => VUnit))) (TmApp tau (TmVar 1) (TmVar 0))).
          -- apply eval_App_ext_vals; reflexivity.
          -- apply IH; [simpl in Hn; lia | exact Hxs]. }
  exact (Hgen (val_depth vu) vu (Nat.le_refl _) Hwu).
Qed.

(** Pure structural semantic prefix encoder on values. *)
Fixpoint sem_penc_W (v : val) (s : ty) {struct v} : val :=
  match s with
  | TyVar _ => v
  | TyOne => val_cons (VInl VUnit) val_nil
  | TySum s1 s2 =>
      match v with
      | VInl v1 => val_cons (VInl VUnit) (sem_penc_W v1 s1)
      | VInr v2 => val_cons (VInr VUnit) (sem_penc_W v2 s2)
      | _ => val_nil
      end
  | TyProd s1 s2 =>
      match v with
      | VPair v1 v2 => val_cons (VInl VUnit) (val_app (sem_penc_W v1 s1) (sem_penc_W v2 s2))
      | _ => val_nil
      end
  | TyMu H =>
      match v with
      | VFold w0 => val_cons (VInr VUnit) (sem_penc_W w0 (unfold_mu H))
      | _ => val_nil
      end
  | _ => val_nil
  end.

Definition sem_enc (v : val) (tau : ty) : val := sem_penc_W v tau.

Lemma sem_penc_W_TyVar : forall v i,
  sem_penc_W v (TyVar i) = v.
Proof.
  intros [| ? | ? | ? ? | ?] i; reflexivity.
Qed.

Lemma unfold_mu_ty_subst : forall sigma K,
  ty_subst sigma (unfold_mu K) = unfold_mu (ty_subst (up_ty sigma) K).
Proof.
  intros sigma K; unfold unfold_mu, ty_subst0; rewrite !ty_subst_comp.
  apply ty_subst_ext; intros [|i]; simpl; [reflexivity |].
  unfold ty_shift; rewrite ty_subst_ren; simpl; symmetry; apply ty_subst_id.
Qed.

Lemma sem_penc_W_eval_map : forall v K alphas (g : nat -> val -> val) (tau_sub : nat -> ty),
  wf_ty (length alphas) K = true ->
  wf_val v (ty_inst alphas K) = true ->
  (forall i u, i < length alphas -> val_depth u <= val_depth v ->
     wf_val u (nth i alphas TyZero) = true ->
     g i u = sem_penc_W u (tau_sub i)) ->
  sem_penc_W (eval_map g v K) K = sem_penc_W v (ty_subst tau_sub K).
Proof.
  assert (Hgen : forall n v K alphas (g : nat -> val -> val) (tau_sub : nat -> ty),
    val_depth v <= n ->
    wf_ty (length alphas) K = true ->
    wf_val v (ty_inst alphas K) = true ->
    (forall i u, i < length alphas -> val_depth u <= val_depth v ->
       wf_val u (nth i alphas TyZero) = true ->
       g i u = sem_penc_W u (tau_sub i)) ->
    sem_penc_W (eval_map g v K) K = sem_penc_W v (ty_subst tau_sub K)).
  { induction n as [|n IH]; intros v K alphas g tau_sub Hn Hwf Hwv Hg.
    - destruct v; simpl in Hn; try lia.
      destruct K as [| | i | | |]; simpl; try reflexivity.
      simpl in Hwf; apply Nat.ltb_lt in Hwf.
      unfold ty_inst, list_ty_subst in Hwv; simpl in Hwv.
      destruct (nth_error alphas i) as [ai|] eqn:Eai; [| apply nth_error_None in Eai; lia].
      apply (nth_error_nth alphas i TyZero) in Eai; subst ai.
      rewrite sem_penc_W_TyVar; apply Hg; [exact Hwf | lia | exact Hwv].
    - destruct K as [| | i | K1 K2 | K1 K2 | K0].
      + destruct v; reflexivity.
      + destruct v; reflexivity.
      + simpl in Hwf; apply Nat.ltb_lt in Hwf.
        unfold ty_inst, list_ty_subst in Hwv; simpl in Hwv.
        destruct (nth_error alphas i) as [ai|] eqn:Eai; [| apply nth_error_None in Eai; lia].
        apply (nth_error_nth alphas i TyZero) in Eai; subst ai.
        rewrite eval_map_var, sem_penc_W_TyVar; apply Hg; [exact Hwf | lia | exact Hwv].
      + simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
        unfold ty_inst in Hwv; simpl in Hwv.
        destruct v as [| v1 | v2 | |]; simpl in Hwv; try discriminate.
        * cbn [eval_map sem_penc_W ty_subst]; apply f_equal.
          eapply IH; [simpl in Hn; lia | exact H1 | exact Hwv |].
          intros i u Hi Hu Hwu; apply Hg; [exact Hi | simpl; lia | exact Hwu].
        * cbn [eval_map sem_penc_W ty_subst]; apply f_equal.
          eapply IH; [simpl in Hn; lia | exact H2 | exact Hwv |].
          intros i u Hi Hu Hwu; apply Hg; [exact Hi | simpl; lia | exact Hwu].
      + simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
        unfold ty_inst in Hwv; simpl in Hwv.
        destruct v as [| | | v1 v2 |]; simpl in Hwv; try discriminate.
        apply andb_true_iff in Hwv as [Hw1 Hw2].
        cbn [eval_map sem_penc_W ty_subst]; apply f_equal; f_equal.
        * eapply IH; [simpl in Hn; lia | exact H1 | exact Hw1 |].
          intros i u Hi Hu Hwu; apply Hg; [exact Hi | simpl; lia | exact Hwu].
        * eapply IH; [simpl in Hn; lia | exact H2 | exact Hw2 |].
          intros i u Hi Hu Hwu; apply Hg; [exact Hi | simpl; lia | exact Hwu].
      + unfold ty_inst in Hwv; simpl in Hwv.
        destruct v as [| | | | v0]; simpl in Hwv; try discriminate.
        cbn [eval_map sem_penc_W ty_subst]; apply f_equal.
        rewrite <- unfold_mu_ty_subst in Hwv.
        rewrite (IH v0 (unfold_mu K0) alphas g tau_sub ltac:(simpl in Hn; lia)
                   (wf_ty_unfold_mu_k _ _ Hwf) Hwv
                   ltac:(intros i u Hi Hu Hwu; apply Hg; [exact Hi | simpl; lia | exact Hwu])).
        rewrite unfold_mu_ty_subst; reflexivity. }
  intros v K alphas g tau_sub; exact (Hgen (val_depth v) v K alphas g tau_sub (Nat.le_refl _)).
Qed.

Lemma eval_map_ext_wf_val : forall v K alphas fs1 fs2,
  wf_ty (length alphas) K = true ->
  wf_val v (ty_inst alphas K) = true ->
  (forall i a, i < length alphas -> val_depth a <= val_depth v ->
     wf_val a (nth i alphas TyZero) = true -> fs1 i a = fs2 i a) ->
  eval_map fs1 v K = eval_map fs2 v K.
Proof.
  assert (Hgen : forall n v K alphas fs1 fs2,
    val_depth v <= n ->
    wf_ty (length alphas) K = true ->
    wf_val v (ty_inst alphas K) = true ->
    (forall i a, i < length alphas -> val_depth a <= val_depth v ->
       wf_val a (nth i alphas TyZero) = true -> fs1 i a = fs2 i a) ->
    eval_map fs1 v K = eval_map fs2 v K).
  { induction n as [|n IH]; intros v K alphas fs1 fs2 Hn Hwf Hwv Hext.
    - destruct v; simpl in Hn; try lia.
      destruct K as [| | i | | |]; simpl; try reflexivity.
      simpl in Hwf; apply Nat.ltb_lt in Hwf.
      unfold ty_inst, list_ty_subst in Hwv; simpl in Hwv.
      destruct (nth_error alphas i) as [ai|] eqn:Eai; [| apply nth_error_None in Eai; lia].
      apply (nth_error_nth alphas i TyZero) in Eai; subst ai.
      apply Hext; [exact Hwf | lia | exact Hwv].
    - destruct K as [| | i | K1 K2 | K1 K2 | K0].
      + destruct v; reflexivity.
      + destruct v; reflexivity.
      + simpl in Hwf; apply Nat.ltb_lt in Hwf.
        rewrite !eval_map_var.
        unfold ty_inst, list_ty_subst in Hwv; simpl in Hwv.
        destruct (nth_error alphas i) as [ai|] eqn:Eai; [| apply nth_error_None in Eai; lia].
        apply (nth_error_nth alphas i TyZero) in Eai; subst ai.
        apply Hext; [exact Hwf | lia | exact Hwv].
      + simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
        unfold ty_inst in Hwv; simpl in Hwv.
        destruct v as [| v1 | v2 | |]; simpl in Hwv; try discriminate.
        * simpl; f_equal; eapply IH; [simpl in Hn; lia | exact H1 | exact Hwv |].
          intros i a Hi Ha Hwa; apply Hext; [exact Hi | simpl; lia | exact Hwa].
        * simpl; f_equal; eapply IH; [simpl in Hn; lia | exact H2 | exact Hwv |].
          intros i a Hi Ha Hwa; apply Hext; [exact Hi | simpl; lia | exact Hwa].
      + simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
        unfold ty_inst in Hwv; simpl in Hwv.
        destruct v as [| | | v1 v2 |]; simpl in Hwv; try discriminate.
        apply andb_true_iff in Hwv as [Hw1 Hw2]; simpl; f_equal.
        * eapply IH; [simpl in Hn; lia | exact H1 | exact Hw1 |].
          intros i a Hi Ha Hwa; apply Hext; [exact Hi | simpl; lia | exact Hwa].
        * eapply IH; [simpl in Hn; lia | exact H2 | exact Hw2 |].
          intros i a Hi Ha Hwa; apply Hext; [exact Hi | simpl; lia | exact Hwa].
      + unfold ty_inst in Hwv; simpl in Hwv.
        destruct v as [| | | | v0]; simpl in Hwv; try discriminate; simpl; f_equal.
        rewrite <- unfold_mu_ty_subst in Hwv.
        eapply IH;
          [ simpl in Hn; lia
          | apply wf_ty_unfold_mu_k; exact Hwf
          | exact Hwv
          | intros i a Hi Ha Hwa; apply Hext; [exact Hi | simpl; lia | exact Hwa] ]. }
  intros v K alphas fs1 fs2; exact (Hgen (val_depth v) v K alphas fs1 fs2 (Nat.le_refl _)).
Qed.

Lemma eval_tm_ext_on_ctx : forall G t s eta1 eta2,
  has_type G t s ->
  (forall i a, nth_error G i = Some a -> eta1 i = eta2 i) ->
  eval_tm eta1 t = eval_tm eta2 t.
Proof.
  intros G t s eta1 eta2 Ht Hext.
  set (sig := fun i => if Nat.ltb i (length G) then TmVar i else TmUnit).
  assert (Hsub : tm_subst sig t = t).
  { transitivity (tm_subst TmVar t); [| apply tm_subst_id].
    eapply has_type_subst_ext_on_ctx; [exact Ht |].
    intros i a Ha; unfold sig.
    assert (Hi : i < length G) by (apply nth_error_Some; congruence).
    apply Nat.ltb_lt in Hi; rewrite Hi; reflexivity. }
  rewrite <- Hsub, !eval_tm_subst.
  apply eval_tm_ext; intro i; unfold sig.
  destruct (Nat.ltb i (length G)) eqn:Ei; [| reflexivity].
  apply Nat.ltb_lt in Ei.
  destruct (nth_error G i) as [a|] eqn:Ea;
    [cbn [eval_tm]; eapply Hext; exact Ea | apply nth_error_None in Ea; lia].
Qed.

Lemma eval_penc_k_ext_env : forall s k v eta1 eta2,
  wf_ty k s = true ->
  eval_tm (scons v eta1) (penc_k k s) = eval_tm (scons v eta2) (penc_k k s).
Proof.
  intros s k v eta1 eta2 Hwf.
  eapply eval_tm_ext_on_ctx; [apply has_type_penc_k; exact Hwf |].
  intros [| [|x]] a Ha; simpl in *; [reflexivity | discriminate | discriminate].
Qed.

Lemma ty_subst0_up_repeat_cons : forall A k body,
  is_closed A = true ->
  ty_subst0 A (ty_subst (up_ty (list_ty_subst (repeat TyW2 k))) body) =
  ty_inst (A :: repeat TyW2 k) body.
Proof.
  intros A k body HA; unfold ty_subst0, ty_inst; rewrite ty_subst_comp.
  apply ty_subst_ext; intros [|i]; simpl; [reflexivity |].
  unfold list_ty_subst; simpl; rewrite repeat_length.
  destruct (Nat.lt_ge_cases i k) as [Hlt | Hge].
  - rewrite (nth_error_repeat_W2 k i Hlt); reflexivity.
  - rewrite (proj2 (nth_error_None (repeat TyW2 k) i) ltac:(rewrite repeat_length; lia)).
    unfold ty_shift; simpl; f_equal; lia.
Qed.

Theorem eval_penc_k_eq : forall s k v eta,
  wf_ty k s = true ->
  wf_val v (ty_inst (repeat TyW2 k) s) = true ->
  eval_tm (scons v eta) (penc_k k s) = sem_penc_W v s.
Proof.
  induction s as [| | i | s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | H IHH].
  - intros k v eta _ Hwv; destruct v; simpl in Hwv; discriminate.
  - intros k v eta _ Hwv; destruct v; simpl in Hwv; try discriminate; reflexivity.
  - intros k v eta Hwf _; simpl in Hwf; rewrite sem_penc_W_TyVar; reflexivity.
  - intros k v eta Hwf Hwv.
    simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
    destruct v as [| v1 | v2 | |]; simpl in Hwv; try discriminate.
    + cbn [penc_k eval_tm scons sem_penc_W TmCons TmFalse]; unfold val_cons; do 3 f_equal.
      rewrite (eval_penc_k_ext_env s1 k v1 _ eta H1); apply IH1; assumption.
    + cbn [penc_k eval_tm scons sem_penc_W TmCons TmTrue]; unfold val_cons; do 3 f_equal.
      rewrite (eval_penc_k_ext_env s2 k v2 _ eta H2); apply IH2; assumption.
  - intros k v eta Hwf Hwv.
    simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
    destruct v as [| | | v1 v2 |]; simpl in Hwv; try discriminate.
    apply andb_true_iff in Hwv as [Hw1 Hw2].
    set (A1 := ty_inst (repeat TyW2 k) s1); set (A2 := ty_inst (repeat TyW2 k) s2).
    assert (HA1 : is_closed A1 = true) by (apply is_closed_inst_repeat_W2; exact H1).
    assert (HA2 : is_closed A2 = true) by (apply is_closed_inst_repeat_W2; exact H2).
    assert (Henv : wf_env [TyProd A1 A2] (scons (VPair v1 v2) eta)).
    { intros [| [|x]] a Ha; simpl in *; [inversion Ha; subst; unfold A1, A2, ty_inst; simpl; rewrite Hw1; exact Hw2 | discriminate | discriminate]. }
    assert (Ht1 : has_type [TyProd A1 A2] (tm_subst0 (TmFst (TmVar 0)) (penc_k k s1)) TyW2).
    { eapply has_type_subst0_tm;
        [ apply closed1_weaken_ctx; [exact HA1 | solve_ctx | apply has_type_penc_k; exact H1]
        | eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] ]. }
    assert (Ht2 : has_type [TyProd A1 A2] (tm_subst0 (TmSnd (TmVar 0)) (penc_k k s2)) TyW2).
    { eapply has_type_subst0_tm;
        [ apply closed1_weaken_ctx; [exact HA2 | solve_ctx | apply has_type_penc_k; exact H2]
        | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ]. }
    cbn [penc_k sem_penc_W].
    change (eval_tm (scons (VPair v1 v2) eta)
              (TmCons TyTwo TmFalse
                (TmApp TyTwo (tm_subst0 (TmFst (TmVar 0)) (penc_k k s1))
                             (tm_subst0 (TmSnd (TmVar 0)) (penc_k k s2)))))
      with (val_cons (VInl VUnit)
              (eval_tm (scons (VPair v1 v2) eta)
                (TmApp TyTwo (tm_subst0 (TmFst (TmVar 0)) (penc_k k s1))
                             (tm_subst0 (TmSnd (TmVar 0)) (penc_k k s2))))).
    rewrite (eval_App_val_app TyTwo [TyProd A1 A2] _ _ _ eq_refl Ht1 Ht2 Henv).
    rewrite !eval_tm_subst0; cbn [eval_tm scons].
    rewrite (eval_penc_k_ext_env s1 k v1 _ eta H1), (eval_penc_k_ext_env s2 k v2 _ eta H2).
    rewrite (IH1 k v1 eta H1 Hw1), (IH2 k v2 eta H2 Hw2); reflexivity.
  - intros k v eta Hwf Hwv.
    simpl in Hwf.
    assert (Hgen : forall n v0 eta0,
      val_depth v0 <= n ->
      wf_val v0 (ty_inst (repeat TyW2 k) (TyMu H)) = true ->
      eval_tm (scons v0 eta0) (penc_k k (TyMu H)) = sem_penc_W v0 (TyMu H)).
    { induction n as [|n IHn]; intros v0 eta0 Hn Hwv0.
      - destruct v0; simpl in Hn; try lia; simpl in Hwv0; discriminate.
      - destruct v0 as [| | | | w0]; simpl in Hwv0; try discriminate.
        set (F_W := ty_subst (up_ty (list_ty_subst (repeat TyW2 k))) H).
        assert (HcMuW : is_closed (TyMu F_W) = true)
          by (exact (is_closed_inst_repeat_W2 k (TyMu H) Hwf)).
        assert (HcUnf : is_closed (unfold_mu F_W) = true)
          by (apply is_closed_unfold_mu; exact HcMuW).
        change (wf_val w0 (unfold_mu F_W) = true) in Hwv0.
        pose proof (penc_k_mu_beta_nd H k [unfold_mu F_W] [] (TmVar 0) Hwf (Forall_nil _)
                      (T_Var [unfold_mu F_W] 0 (unfold_mu F_W) ltac:(solve_ctx) eq_refl)) as Hbeta.
        pose proof (muIPV_sound [unfold_mu F_W] _ (scons w0 eta0) (ipv_to_prv _ _ Hbeta)
                      ltac:(intros [| [|x]] a Ha; simpl in *; [inversion Ha; subst; exact Hwv0 | discriminate | discriminate])) as Heq.
        change (eval_tm (scons w0 eta0) (tm_subst0 (TmIn F_W (TmVar 0)) (penc_k k (TyMu H))) =
                val_cons (VInr VUnit)
                  (eval_tm (scons w0 eta0)
                    (tm_subst0 (TmMap F_W (TmVar 0) [penc_k k (TyMu H)]) (penc_k (S k) H)))) in Heq.
        rewrite !eval_tm_subst0, eval_tm_map_eq in Heq; cbn [eval_tm scons] in Heq.
        rewrite (eval_penc_k_ext_env (TyMu H) k (VFold w0) (scons w0 eta0) eta0 Hwf) in Heq.
        rewrite Heq; cbn [sem_penc_W]; unfold val_cons; do 3 f_equal.
        set (w0' := eval_map (eval_branch_list (scons w0 eta0) [penc_k k (TyMu H)]) w0 F_W).
        assert (Hw0'_wf : wf_val w0' (ty_inst (repeat TyW2 (S k)) H) = true).
        { unfold w0'; rewrite <- ty_subst0_W2_up_repeat; fold F_W.
          assert (Hmap_t : has_type [unfold_mu F_W] (TmMap F_W (TmVar 0) [penc_k k (TyMu H)])
                             (ty_inst [TyW2] F_W)).
          { apply (T_Map [unfold_mu F_W] F_W [TyMu F_W] [TyW2] (TmVar 0) [penc_k k (TyMu H)]
                     ltac:(solve_ctx) HcMuW
                     ltac:(simpl; rewrite HcMuW; reflexivity) eq_refl eq_refl
                     ltac:(rewrite <- (ty_subst0_eq_ty_inst1 (TyMu F_W) F_W);
                           apply T_Var; [solve_ctx | reflexivity])).
            apply TB_Cons; [| apply TB_Nil].
            apply closed1_weaken_ctx; [exact HcMuW | solve_ctx | exact (has_type_penc_k (TyMu H) k Hwf)]. }
          rewrite <- (ty_subst0_eq_ty_inst1 TyW2 F_W) in Hmap_t.
          pose proof (eval_tm_wf [unfold_mu F_W] _ _ (scons w0 eta0) Hmap_t
                        ltac:(intros [| [|x]] a Ha; simpl in *; [inversion Ha; subst; exact Hwv0 | discriminate | discriminate])) as Hwf_m.
          rewrite eval_tm_map_eq in Hwf_m; exact Hwf_m. }
        rewrite (eval_penc_k_ext_env H (S k) w0' (scons w0 eta0) eta0 Hwf).
        rewrite (IHH (S k) w0' eta0 Hwf Hw0'_wf).
        unfold w0'.
        assert (Hext_m :
          eval_map (eval_branch_list (scons w0 eta0) [penc_k k (TyMu H)]) w0 F_W =
          eval_map (scons (fun u => sem_penc_W u (TyMu H)) (fun _ x => x)) w0 F_W).
        { apply (eval_map_ext_wf_val w0 F_W [TyMu F_W]);
            [ exact HcMuW
            | rewrite <- (ty_subst0_eq_ty_inst1 (TyMu F_W) F_W); exact Hwv0
            | intros [|i] a Hi Ha Hwa; [| simpl in Hi; lia];
              unfold eval_branch_list; simpl;
              apply IHn; [simpl in Hn; lia | exact Hwa] ]. }
        rewrite Hext_m; clear Hext_m Hw0'_wf w0'; unfold F_W at 1.
        rewrite eval_map_subst.
        set (g := fun (i : nat) (u : val) =>
                    eval_map (scons (fun u0 : val => sem_penc_W u0 (TyMu H)) (fun (_ : nat) (x : val) => x)) u
                      (up_ty (list_ty_subst (repeat TyW2 k)) i)).
        replace (unfold_mu H) with (ty_subst (scons (TyMu H) TyVar) H) by reflexivity.
        assert (Hw0_inst : wf_val w0 (ty_inst (TyMu F_W :: repeat TyW2 k) H) = true).
        { unfold unfold_mu in Hwv0; unfold F_W in Hwv0 at 2.
          rewrite (ty_subst0_up_repeat_cons (TyMu F_W) k H HcMuW) in Hwv0; exact Hwv0. }
        apply (sem_penc_W_eval_map w0 H (TyMu F_W :: repeat TyW2 k) g (scons (TyMu H) TyVar));
          [ simpl; rewrite repeat_length; exact Hwf | exact Hw0_inst |].
        intros [|i] u Hi _ Hwu; unfold g; simpl.
        + rewrite eval_map_var; reflexivity.
        + simpl in Hi; rewrite repeat_length in Hi.
          assert (Hik : i < k) by lia.
          unfold list_ty_subst; simpl; rewrite repeat_length.
          rewrite (nth_error_repeat_W2 k i Hik); unfold ty_shift; simpl.
          assert (Hwu_W2 : wf_val u TyW2 = true).
          { simpl in Hwu; pose proof (nth_In (repeat TyW2 k) TyZero ltac:(rewrite repeat_length; exact Hik)) as Hin.
            apply repeat_spec in Hin; rewrite Hin in Hwu; exact Hwu. }
          rewrite (eval_map_closed_id TyW2 _ u eq_refl Hwu_W2), sem_penc_W_TyVar; reflexivity. }
    exact (Hgen (val_depth v) v eta (Nat.le_refl _) Hwv).
Qed.

Corollary eval_enc_tm_eq : forall tau v eta,
  is_closed tau = true ->
  wf_val v tau = true ->
  eval_tm (scons v eta) (enc_tm tau) = sem_enc v tau.
Proof.
  intros tau v eta Htau Hwv; unfold enc_tm, sem_enc.
  apply eval_penc_k_eq; [exact Htau | unfold ty_inst; rewrite (ty_subst_closed tau _ Htau); exact Hwv].
Qed.

Corollary eval_enc_ap_eq : forall G tau t eta,
  is_closed tau = true ->
  has_type G t tau ->
  wf_env G eta ->
  eval_tm eta (enc_ap tau t) = sem_enc (eval_tm eta t) tau.
Proof.
  intros G tau t eta Htau Ht Heta.
  unfold enc_ap; rewrite eval_tm_subst0.
  apply eval_enc_tm_eq; [exact Htau | eapply eval_tm_wf; eauto].
Qed.

Lemma wf_val_sem_enc : forall tau v,
  is_closed tau = true ->
  wf_val v tau = true ->
  wf_val (sem_enc v tau) TyW2 = true.
Proof.
  intros tau v Htau Hwv.
  rewrite <- (eval_enc_tm_eq tau v (fun _ => VUnit) Htau Hwv).
  eapply eval_tm_wf;
    [ apply has_type_enc_tm; exact Htau
    | intros [| [|i]] a Ha; simpl in *; [inversion Ha; subst; exact Hwv | discriminate | discriminate] ].
Qed.

Lemma val_list_len_sem_enc_pos : forall tau v,
  is_closed tau = true ->
  wf_val v tau = true ->
  1 <= val_list_len (sem_enc v tau).
Proof.
  intros [| | i | s1 s2 | s1 s2 | F] v Htau Hwv;
    try (simpl in Htau; discriminate).
  - destruct v; simpl in Hwv; discriminate.
  - destruct v; simpl in Hwv; try discriminate; cbn; lia.
  - destruct v; simpl in Hwv; try discriminate; cbn; lia.
  - destruct v; simpl in Hwv; try discriminate; cbn; lia.
  - destruct v; simpl in Hwv; try discriminate; cbn; lia.
Qed.

Lemma val_size_le_sem_enc : forall tau v,
  is_closed tau = true ->
  wf_val v tau = true ->
  val_size v <= val_size (sem_enc v tau).
Proof.
  assert (Hgen : forall n tau v,
    val_depth v <= n ->
    is_closed tau = true ->
    wf_val v tau = true ->
    val_size v <= val_size (sem_enc v tau)).
  { induction n as [|n IH]; intros tau v Hn Htau Hwv.
    - destruct v; simpl in Hn; try lia.
      destruct tau; simpl in *; try discriminate; lia.
    - destruct tau as [| | i | s1 s2 | s1 s2 | F]; try (simpl in Htau; discriminate).
      + destruct v; simpl in Hwv; discriminate.
      + destruct v; simpl in Hwv; try discriminate; cbn; lia.
      + unfold is_closed in Htau; cbn [wf_ty] in Htau; apply andb_true_iff in Htau as [Hs1 Hs2].
        destruct v as [| v1 | v2 | |]; simpl in Hwv; try discriminate.
        * pose proof (IH s1 v1 ltac:(simpl in Hn; lia) Hs1 Hwv); unfold sem_enc in *; cbn [sem_penc_W val_cons val_size]; lia.
        * pose proof (IH s2 v2 ltac:(simpl in Hn; lia) Hs2 Hwv); unfold sem_enc in *; cbn [sem_penc_W val_cons val_size]; lia.
      + unfold is_closed in Htau; cbn [wf_ty] in Htau; apply andb_true_iff in Htau as [Hs1 Hs2].
        destruct v as [| | | v1 v2 |]; simpl in Hwv; try discriminate.
        apply andb_true_iff in Hwv as [Hw1 Hw2].
        pose proof (IH s1 v1 ltac:(simpl in Hn; lia) Hs1 Hw1) as Hle1.
        pose proof (IH s2 v2 ltac:(simpl in Hn; lia) Hs2 Hw2) as Hle2.
        pose proof (wf_val_sem_enc s1 v1 Hs1 Hw1) as Hwe1.
        pose proof (wf_val_sem_enc s2 v2 Hs2 Hw2) as Hwe2.
        pose proof (wf_val_app TyTwo _ _ eq_refl Hwe1 Hwe2) as Hwapp.
        pose proof (val_size_TyW2_eq _ Hwe1) as Hsz1.
        pose proof (val_size_TyW2_eq _ Hwe2) as Hsz2.
        pose proof (val_size_TyW2_eq _ Hwapp) as Hsz_app.
        rewrite val_list_len_app in Hsz_app.
        unfold sem_enc in *; cbn [sem_penc_W val_cons val_size] in *; lia.
      + pose proof (is_closed_unfold_mu F Htau) as Hunf.
        destruct v as [| | | | v0]; simpl in Hwv; try discriminate.
        pose proof (IH (unfold_mu F) v0 ltac:(simpl in Hn; lia) Hunf Hwv).
        unfold sem_enc in *; cbn [sem_penc_W val_cons val_size]; lia. }
  intros tau v; exact (Hgen (val_depth v) tau v (Nat.le_refl _)).
Qed.

Lemma sem_enc_prefix_inj : forall sigma x y r1 r2,
  is_closed sigma = true ->
  wf_val x sigma = true ->
  wf_val y sigma = true ->
  wf_val r1 TyW2 = true ->
  wf_val r2 TyW2 = true ->
  val_app (sem_enc x sigma) r1 = val_app (sem_enc y sigma) r2 ->
  x = y /\ r1 = r2.
Proof.
  intros sigma x y r1 r2 Hsig Hwx Hwy Hwr1 Hwr2 Happ.
  set (G := [TyW2; TyW2; sigma; sigma]).
  assert (Hx : has_type G (TmVar 3) sigma) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (Hy : has_type G (TmVar 2) sigma) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (Hr1 : has_type G (TmVar 1) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (Hr2 : has_type G (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
  set (eq_hyp := FmEq TyW2 (TmApp TyTwo (enc_ap sigma (TmVar 3)) (TmVar 1))
                           (TmApp TyTwo (enc_ap sigma (TmVar 2)) (TmVar 0))).
  assert (Hweq : wf_fm G eq_hyp)
    by (apply WF_Eq; apply has_type_App; try reflexivity; try apply has_type_enc_ap; auto).
  pose proof (ND_ImpI Intuitionistic (muPV_axiom Intuitionistic) G [] eq_hyp _ Hweq
                (enc_prefix_readability_nd sigma G [eq_hyp] (TmVar 3) (TmVar 2) (TmVar 1) (TmVar 0)
                   Hsig (Forall_cons _ Hweq (Forall_nil _)) Hx Hy Hr1 Hr2
                   (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G [eq_hyp] eq_hyp ltac:(solve_ctx)
                      (Forall_cons _ Hweq (Forall_nil _)) (or_introl eq_refl)))) as Hprv.
  set (eta := scons r2 (scons r1 (scons y (scons x (fun _ => VUnit))))).
  assert (Heta : wf_env G eta).
  { intros [| [| [| [| [|i]]]]] a Ha; simpl in *;
      try (inversion Ha; subst; assumption); discriminate. }
  pose proof (muIPV_sound G _ eta (ipv_to_prv _ _ Hprv) Heta) as Hsem.
  change (eval_tm eta (TmApp TyTwo (enc_ap sigma (TmVar 3)) (TmVar 1)) =
          eval_tm eta (TmApp TyTwo (enc_ap sigma (TmVar 2)) (TmVar 0)) ->
          x = y /\ r1 = r2) in Hsem.
  apply Hsem.
  rewrite (eval_App_val_app TyTwo G _ _ eta eq_refl (has_type_enc_ap G sigma _ Hsig Hx) Hr1 Heta).
  rewrite (eval_App_val_app TyTwo G _ _ eta eq_refl (has_type_enc_ap G sigma _ Hsig Hy) Hr2 Heta).
  rewrite (eval_enc_ap_eq G sigma (TmVar 3) eta Hsig Hx Heta).
  rewrite (eval_enc_ap_eq G sigma (TmVar 2) eta Hsig Hy Heta).
  exact Happ.
Qed.

(* ========================================================================= *)
(** *** Option-Returning Open Prefix Parser [\mathsf{popt\_dec}] & Suffix-DP Decoder [\mathsf{dec}_\tau] *)
(* ========================================================================= *)

Definition opt_ty (A : ty) : ty := TySum TyOne A.
Definition parse_res_ty (A : ty) : ty := TyProd (opt_ty A) TyW2.
Definition entry_ty (mu : ty) : ty := TyProd TyW2 (parse_res_ty mu).
Definition table_ty (mu : ty) : ty := TyList (entry_ty mu).
Definition dp_state_ty (mu : ty) : ty := TyProd TyW2 (table_ty mu).

Definition TmNone (A : ty) : tm := TmInl TyOne A TmUnit.
Definition TmSome (A : ty) (v : tm) : tm := TmInr TyOne A v.

Lemma is_closed_opt_ty : forall A, is_closed A = true -> is_closed (opt_ty A) = true.
Proof. intros A HA; exact HA. Qed.

Lemma is_closed_parse_res_ty : forall A, is_closed A = true -> is_closed (parse_res_ty A) = true.
Proof. intros A HA; unfold parse_res_ty, is_closed in *; simpl; rewrite HA; reflexivity. Qed.

Lemma is_closed_entry_ty : forall mu, is_closed mu = true -> is_closed (entry_ty mu) = true.
Proof. intros mu Hmu; unfold entry_ty, is_closed in *; simpl; rewrite Hmu; reflexivity. Qed.

Lemma is_closed_table_ty : forall mu, is_closed mu = true -> is_closed (table_ty mu) = true.
Proof. intros mu Hmu; apply is_closed_TyList, is_closed_entry_ty; exact Hmu. Qed.

Lemma is_closed_dp_state_ty : forall mu, is_closed mu = true -> is_closed (dp_state_ty mu) = true.
Proof.
  intros mu Hmu; pose proof (is_closed_table_ty mu Hmu) as Hct.
  unfold dp_state_ty, is_closed in *; cbn [wf_ty]; rewrite Hct; reflexivity.
Qed.

Lemma has_type_None : forall G A,
  wf_ctx G = true -> is_closed A = true -> has_type G (TmNone A) (opt_ty A).
Proof.
  intros G A Hctx HA; unfold TmNone, opt_ty; apply T_Inl; [exact HA | apply T_Unit; exact Hctx].
Qed.

Lemma has_type_Some : forall G A v,
  is_closed A = true -> has_type G v A -> has_type G (TmSome A v) (opt_ty A).
Proof.
  intros G A v HA Hv; unfold TmSome, opt_ty; apply T_Inr; [reflexivity | exact Hv].
Qed.

(** Semantic helper for evaluating [TmListCata] directly via [eval_iter_FList_nil/cons]. *)
Lemma eval_ListCata_nil_eq : forall tau sigma u g_nil g_cons b eta,
  eval_tm eta u = val_nil ->
  val_size (eval_tm eta g_nil) <= val_size (eval_tm eta b) ->
  eval_tm eta (TmListCata tau sigma u g_nil g_cons b) = eval_tm eta g_nil.
Proof.
  intros tau sigma u g_nil g_cons b eta Hu Hle.
  unfold TmListCata; cbn [eval_tm]; rewrite Hu; unfold val_nil; rewrite eval_iter_FList_nil.
  unfold list_cata_step; cbn [eval_tm scons].
  unfold tm_shift; rewrite !eval_tm_ren; simpl scons; change (fun x : nat => eta x) with eta.
  replace (Nat.leb (val_size (eval_tm eta g_nil)) (val_size (eval_tm eta b))) with true
    by (symmetry; apply Nat.leb_le; exact Hle); reflexivity.
Qed.

Lemma eval_ListCata_cons_eq : forall tau sigma u a w g_nil g_cons b eta,
  is_closed tau = true ->
  eval_tm eta u = val_cons a w ->
  wf_val a tau = true ->
  let rw := eval_iter (FList tau) (val_size (eval_tm eta b)) (default_val sigma)
              (fun z => eval_tm (scons z eta) (list_cata_step g_nil g_cons)) w in
  val_size (eval_tm (scons (VPair a rw) eta) g_cons) <= val_size (eval_tm eta b) ->
  eval_tm eta (TmListCata tau sigma u g_nil g_cons b) =
  eval_tm (scons (VPair a rw) eta) g_cons.
Proof.
  intros tau sigma u a w g_nil g_cons b eta Htau Hu Ha rw Hle.
  unfold TmListCata; cbn [eval_tm]; rewrite Hu; unfold val_cons.
  rewrite (eval_iter_FList_cons tau _ _ _ a w Htau Ha).
  fold rw.
  assert (Hstep : eval_tm (scons (VInr (VPair a rw)) eta) (list_cata_step g_nil g_cons) =
                  eval_tm (scons (VPair a rw) eta) g_cons).
  { unfold list_cata_step; cbn [eval_tm scons]; rewrite eval_tm_ren;
      apply eval_tm_ext; intros [|i]; reflexivity. }
  cbv zeta; rewrite Hstep.
  replace (Nat.leb (val_size (eval_tm (scons (VPair a rw) eta) g_cons)) (val_size (eval_tm eta b)))
    with true by (symmetry; apply Nat.leb_le; exact Hle); reflexivity.
Qed.

(** Association-table lookup [\mathsf{lookup\_table}_\mu(T, q) : \mathsf{parse\_res\_ty}(\mu)] *)
Definition lookup_table (mu : ty) (T q : tm) : tm :=
  TmListCata (entry_ty mu) (parse_res_ty mu) T
    (TmPair (TmNone mu) q)
    (TmCase (eq_W2_tm (TmFst (TmFst (TmVar 0))) (tm_shift q))
      (TmSnd (TmVar 1))
      (TmSnd (TmFst (TmVar 1))))
    (TmAdd (TmAdd (TmNorm T) (TmNorm q)) (nat_tally 4)).

Lemma has_type_lookup_table : forall G mu T q,
  is_closed mu = true ->
  has_type G T (table_ty mu) ->
  has_type G q TyW2 ->
  has_type G (lookup_table mu T q) (parse_res_ty mu).
Proof.
  intros G mu T q Hmu HT Hq.
  pose proof (is_closed_entry_ty mu Hmu) as Hce.
  pose proof (is_closed_parse_res_ty mu Hmu) as Hcr.
  unfold lookup_table.
  eapply has_type_ListCata with (rho_b := TyN1);
    [ exact Hce | exact Hcr | exact HT | | |].
  - apply T_Pair; [apply has_type_None; [solve_ctx | exact Hmu] | exact Hq].
  - set (G1 := TyProd (entry_ty mu) (parse_res_ty mu) :: G).
    assert (Hp : has_type G1 (TmVar 0) (TyProd (entry_ty mu) (parse_res_ty mu)))
      by (apply T_Var; [solve_ctx | reflexivity]).
    apply T_Case with (sigma := TyOne) (tau := TyOne).
    + apply has_type_eq_W2_tm;
        [ eapply T_Fst; eapply T_Fst; exact Hp
        | apply has_type_weaken; [solve_closed_ext | exact Hq] ].
    + eapply T_Snd; apply T_Var; [solve_ctx | reflexivity].
    + eapply T_Snd; eapply T_Fst; apply T_Var; [solve_ctx | reflexivity].
  - apply T_Add;
      [ apply T_Add; [eapply T_Norm; exact HT | eapply T_Norm; exact Hq]
      | apply has_type_nat_tally; solve_ctx ].
Qed.

Fixpoint sem_assoc_lookup (T : val) (q def_res : val) : val :=
  match T with
  | VFold (VInr (VPair (VPair k v) tl)) =>
      if val_eqb k q then v else sem_assoc_lookup tl q def_res
  | _ => def_res
  end.

Lemma sem_assoc_lookup_size_le : forall mu T q def_res,
  is_closed mu = true ->
  wf_val T (table_ty mu) = true ->
  val_size (sem_assoc_lookup T q def_res) <= val_size T + val_size def_res.
Proof.
  intros mu T q def_res Hmu.
  pose proof (is_closed_entry_ty mu Hmu) as Hce.
  assert (Hgen : forall n T, val_depth T <= n -> wf_val T (table_ty mu) = true ->
    val_size (sem_assoc_lookup T q def_res) <= val_size T + val_size def_res).
  { induction n as [|n IH]; intros T0 Hn HT0.
    - destruct T0; simpl in Hn; try lia; simpl; lia.
    - destruct (wf_val_TyList_inv (entry_ty mu) T0 Hce HT0) as [-> | [e [tl [-> [He Htl]]]]].
      + simpl; lia.
      + assert (Hdtl : val_depth tl <= n) by (unfold val_cons in Hn; cbn [val_depth] in Hn; lia).
        destruct e as [| | | k v |]; simpl in He; try discriminate.
        cbn [sem_assoc_lookup val_cons].
        destruct (val_eqb k q).
        * unfold val_cons; cbn [val_size]; lia.
        * pose proof (IH tl Hdtl Htl); unfold val_cons; cbn [val_size]; lia. }
  intro HT; exact (Hgen (val_depth T) T (Nat.le_refl _) HT).
Qed.

Lemma wf_val_sem_assoc_lookup : forall mu T q def_res,
  is_closed mu = true ->
  wf_val T (table_ty mu) = true ->
  wf_val def_res (parse_res_ty mu) = true ->
  wf_val (sem_assoc_lookup T q def_res) (parse_res_ty mu) = true.
Proof.
  intros mu T q def_res Hmu.
  pose proof (is_closed_entry_ty mu Hmu) as Hce.
  assert (Hgen : forall n T, val_depth T <= n ->
    wf_val T (table_ty mu) = true -> wf_val def_res (parse_res_ty mu) = true ->
    wf_val (sem_assoc_lookup T q def_res) (parse_res_ty mu) = true).
  { induction n as [|n IH]; intros T0 Hn HT0 Hdef.
    - destruct T0; simpl in Hn; try lia; simpl; exact Hdef.
    - destruct (wf_val_TyList_inv (entry_ty mu) T0 Hce HT0) as [-> | [e [tl [-> [He Htl]]]]].
      + simpl; exact Hdef.
      + assert (Hdtl : val_depth tl <= n) by (unfold val_cons in Hn; cbn [val_depth] in Hn; lia).
        destruct e as [| | | k v |]; simpl in He; try discriminate.
        apply andb_true_iff in He as [_ Hv].
        cbn [sem_assoc_lookup val_cons]; destruct (val_eqb k q); [exact Hv |].
        apply IH; [exact Hdtl | exact Htl | exact Hdef]. }
  intros HT Hdef; exact (Hgen (val_depth T) T (Nat.le_refl _) HT Hdef).
Qed.

Lemma eval_lookup_table_spec : forall G mu T q eta,
  is_closed mu = true ->
  has_type G T (table_ty mu) ->
  has_type G q TyW2 ->
  wf_env G eta ->
  eval_tm eta (lookup_table mu T q) =
  sem_assoc_lookup (eval_tm eta T) (eval_tm eta q) (VPair (VInl VUnit) (eval_tm eta q)).
Proof.
  intros G mu T q eta Hmu HT Hq Heta.
  pose proof (is_closed_entry_ty mu Hmu) as Hce.
  pose proof (eval_tm_wf G T (table_ty mu) eta HT Heta) as HwT.
  pose proof (eval_tm_wf G q TyW2 eta Hq Heta) as Hwq.
  set (vT := eval_tm eta T) in *; set (vq := eval_tm eta q) in *.
  set (B := val_size (eval_tm eta (TmAdd (TmAdd (TmNorm T) (TmNorm q)) (nat_tally 4)))).
  assert (HB_ge : val_size vT + val_size vq + 4 <= B).
  { unfold B; cbn [eval_tm]; change (tally_to_nat (eval_tm eta (nat_tally 4))) with 4;
      rewrite !tally_to_nat_of_nat, val_size_nat_to_tally; fold vT vq; lia. }
  unfold lookup_table; cbn [eval_tm]; fold vT B.
  set (g_nil := TmPair (TmNone mu) q).
  set (g_cons := TmCase (eq_W2_tm (TmFst (TmFst (TmVar 0))) (tm_shift q))
                   (TmSnd (TmVar 1)) (TmSnd (TmFst (TmVar 1)))).
  assert (Hgen : forall n T0, val_depth T0 <= n -> wf_val T0 (table_ty mu) = true ->
    val_size T0 <= val_size vT ->
    eval_iter (FList (entry_ty mu)) B (default_val (parse_res_ty mu))
      (fun z => eval_tm (scons z eta) (list_cata_step g_nil g_cons)) T0 =
    sem_assoc_lookup T0 vq (VPair (VInl VUnit) vq)).
  { induction n as [|n IH]; intros T0 Hn HT0 HszT0.
    - destruct T0; simpl in Hn; try lia.
      destruct (wf_val_TyList_inv (entry_ty mu) _ Hce HT0) as [? | [? [? [? _]]]]; discriminate.
    - destruct (wf_val_TyList_inv (entry_ty mu) T0 Hce HT0) as [-> | [e [tl [-> [He Htl]]]]].
      + unfold val_nil; rewrite eval_iter_FList_nil.
        unfold list_cata_step; cbn [eval_tm scons]; unfold tm_shift; rewrite !eval_tm_ren; simpl scons;
          change (fun x : nat => eta x) with eta.
        unfold g_nil, TmNone; cbn [eval_tm]; fold vq.
        replace (Nat.leb (val_size (VPair (VInl VUnit) vq)) B) with true
          by (symmetry; apply Nat.leb_le; simpl val_size; lia); reflexivity.
      + unfold val_cons in HszT0 |- *; rewrite (eval_iter_FList_cons (entry_ty mu) _ _ _ e tl Hce He).
        assert (Hsz_tl : val_size tl <= val_size vT) by (simpl val_size in HszT0; lia).
        rewrite (IH tl ltac:(simpl in Hn; lia) Htl Hsz_tl).
        set (rtl := sem_assoc_lookup tl vq (VPair (VInl VUnit) vq)).
        assert (Hstep : eval_tm (scons (VInr (VPair e rtl)) eta) (list_cata_step g_nil g_cons) =
                        eval_tm (scons (VPair e rtl) eta) g_cons).
        { unfold list_cata_step; cbn [eval_tm scons]; rewrite eval_tm_ren;
            apply eval_tm_ext; intros [|i]; reflexivity. }
        cbv zeta; rewrite Hstep; clear Hstep.
        destruct e as [| | | vk vres |]; simpl in He; try discriminate.
        apply andb_true_iff in He as [Hwk Hwres].
        assert (Hsz_res : val_size vres <= val_size vT) by (simpl val_size in HszT0; lia).
        pose proof (sem_assoc_lookup_size_le mu tl vq (VPair (VInl VUnit) vq) Hmu Htl) as Hsz_rtl.
        fold rtl in Hsz_rtl; simpl val_size in Hsz_rtl.
        assert (Hwf_rtl : wf_val rtl (parse_res_ty mu) = true)
          by (apply wf_val_sem_assoc_lookup; [exact Hmu | exact Htl | simpl; rewrite Hwq; reflexivity]).
        set (G1 := TyProd (entry_ty mu) (parse_res_ty mu) :: G).
        set (eta1 := scons (VPair (VPair vk vres) rtl) eta).
        assert (Heta1 : wf_env G1 eta1).
        { intros [|i] a Ha; simpl in *;
            [ inversion Ha; subst; simpl; rewrite Hwk, Hwres; exact Hwf_rtl
            | exact (Heta i a Ha) ]. }
        assert (Hk_t : has_type G1 (TmFst (TmFst (TmVar 0))) TyW2)
          by (eapply T_Fst; eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
        assert (Hq_t : has_type G1 (tm_shift q) TyW2)
          by (apply has_type_weaken; [solve_closed_ext | exact Hq]).
        pose proof (eval_eq_W2_tm_spec G1 _ _ eta1 Hk_t Hq_t Heta1) as [[Htt1 Htt2] [Hff1 Hff2]].
        assert (Hev_k : eval_tm eta1 (TmFst (TmFst (TmVar 0))) = vk) by reflexivity.
        assert (Hev_q : eval_tm eta1 (tm_shift q) = vq)
          by (unfold tm_shift, eta1; rewrite eval_tm_ren; reflexivity).
        rewrite Hev_k, Hev_q in Htt1, Htt2, Hff1, Hff2.
        unfold g_cons; fold eta1; cbn [sem_assoc_lookup val_cons]; fold rtl.
        destruct (val_eqb vk vq) eqn:Evkq.
        * apply val_eqb_eq in Evkq.
          cbn [eval_tm]; rewrite (Htt2 Evkq); unfold eta1; cbn [eval_tm scons].
          replace (Nat.leb (val_size vres) B) with true
            by (symmetry; apply Nat.leb_le; lia); reflexivity.
        * apply val_eqb_neq in Evkq.
          cbn [eval_tm]; rewrite (Hff2 Evkq); unfold eta1; cbn [eval_tm scons].
          replace (Nat.leb (val_size rtl) B) with true
            by (symmetry; apply Nat.leb_le; lia); reflexivity. }
  exact (Hgen (val_depth vT) vT (Nat.le_refl _) HwT (Nat.le_refl _)).
Qed.

(** *** Parser Context-Lifting Combinators [\mathsf{lift\_parser}] and [\mathsf{call\_parser}] *)

Definition lift_parser (d : nat) (p : tm) : tm :=
  tm_ren (up_ren (fun n => d + n)) p.

Definition call_parser (d : nat) (p arg : tm) : tm :=
  tm_subst0 arg (lift_parser d p).

Lemma has_type_lift_parser : forall G G_pre p R,
  wf_ctx (G_pre ++ G) = true ->
  has_type (TyW2 :: G) p R ->
  has_type (TyW2 :: G_pre ++ G) (lift_parser (length G_pre) p) R.
Proof.
  intros G G_pre p R Hctx Hp; unfold lift_parser.
  eapply has_type_ren; [exact Hp | apply wf_ctx_cons; [reflexivity | exact Hctx] |].
  intros [|i] a Ha; simpl in *; [exact Ha |].
  rewrite nth_error_app2 by lia.
  replace (length G_pre + i - length G_pre) with i by lia; exact Ha.
Qed.

Lemma has_type_call_parser : forall G G_pre p arg R,
  has_type (TyW2 :: G) p R ->
  has_type (G_pre ++ G) arg TyW2 ->
  has_type (G_pre ++ G) (call_parser (length G_pre) p arg) R.
Proof.
  intros G G_pre p arg R Hp Harg; unfold call_parser.
  eapply has_type_subst0_tm;
    [ apply has_type_lift_parser; [eapply has_type_wf_ctx; exact Harg | exact Hp]
    | exact Harg ].
Qed.

Lemma eval_lift_parser : forall d p vq eta_ext,
  eval_tm (scons vq eta_ext) (lift_parser d p) =
  eval_tm (scons vq (fun n => eta_ext (d + n))) p.
Proof.
  intros d p vq eta_ext; unfold lift_parser; rewrite eval_tm_ren.
  apply eval_tm_ext; intros [|i]; reflexivity.
Qed.

Lemma eval_call_parser : forall d p arg eta_ext,
  eval_tm eta_ext (call_parser d p arg) =
  eval_tm (scons (eval_tm eta_ext arg) (fun n => eta_ext (d + n))) p.
Proof.
  intros d p arg eta_ext; unfold call_parser; rewrite eval_tm_subst0, eval_lift_parser; reflexivity.
Qed.

Lemma eval_lift_parser_2 : forall p vq x0 x1 eta,
  eval_tm (scons vq (scons x0 (scons x1 eta))) (lift_parser 2 p) =
  eval_tm (scons vq eta) p.
Proof.
  intros; rewrite eval_lift_parser; apply eval_tm_ext; intros [|i]; reflexivity.
Qed.

Lemma eval_call_parser_1 : forall p arg x0 eta,
  eval_tm (scons x0 eta) (call_parser 1 p arg) =
  eval_tm (scons (eval_tm (scons x0 eta) arg) eta) p.
Proof.
  intros; rewrite eval_call_parser; apply eval_tm_ext; intros [|i]; reflexivity.
Qed.

Lemma eval_call_parser_3 : forall p arg x0 x1 x2 eta,
  eval_tm (scons x0 (scons x1 (scons x2 eta))) (call_parser 3 p arg) =
  eval_tm (scons (eval_tm (scons x0 (scons x1 (scons x2 eta))) arg) eta) p.
Proof.
  intros; rewrite eval_call_parser; apply eval_tm_ext; intros [|i]; reflexivity.
Qed.

Lemma eval_call_parser_4 : forall p arg x0 x1 x2 x3 eta,
  eval_tm (scons x0 (scons x1 (scons x2 (scons x3 eta)))) (call_parser 4 p arg) =
  eval_tm (scons (eval_tm (scons x0 (scons x1 (scons x2 (scons x3 eta)))) arg) eta) p.
Proof.
  intros; rewrite eval_call_parser; apply eval_tm_ext; intros [|i]; reflexivity.
Qed.

Lemma ty_inst_cons_eq_subst0_up : forall A alphas body,
  ty_inst (A :: alphas) body =
  ty_subst0 A (ty_subst (up_ty (list_ty_subst alphas)) body).
Proof.
  intros A alphas body; unfold ty_inst, ty_subst0; rewrite ty_subst_comp.
  apply ty_subst_ext; intros [|i]; simpl; [reflexivity |].
  unfold ty_shift; rewrite ty_subst_ren; simpl; symmetry; apply ty_subst_id.
Qed.

Lemma is_closed_ty_inst : forall alphas s,
  wf_ty (length alphas) s = true ->
  forallb is_closed alphas = true ->
  is_closed (ty_inst alphas s) = true.
Proof.
  intros alphas s; revert alphas; induction s as [| | i | s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | body IHb];
    intros alphas Hwf Halp.
  - reflexivity.
  - reflexivity.
  - simpl in Hwf; apply Nat.ltb_lt in Hwf.
    unfold ty_inst, list_ty_subst; simpl.
    destruct (nth_error alphas i) as [ai|] eqn:Eai; [| apply nth_error_None in Eai; lia].
    rewrite forallb_forall in Halp; apply Halp; eapply nth_error_In; exact Eai.
  - simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
    pose proof (IH1 alphas H1 Halp) as Hc1; pose proof (IH2 alphas H2 Halp) as Hc2.
    unfold ty_inst, is_closed in *; cbn [ty_subst wf_ty]; rewrite Hc1, Hc2; reflexivity.
  - simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
    pose proof (IH1 alphas H1 Halp) as Hc1; pose proof (IH2 alphas H2 Halp) as Hc2.
    unfold ty_inst, is_closed in *; cbn [ty_subst wf_ty]; rewrite Hc1, Hc2; reflexivity.
  - simpl in Hwf.
    set (F := ty_subst (up_ty (list_ty_subst alphas)) body).
    change (is_closed (ty_inst alphas (TyMu body)) = true) with (wf_ty 1 F = true).
    assert (Hsub : forall j, j < S (length alphas) -> wf_ty 1 (up_ty (list_ty_subst alphas) j) = true).
    { intros [|j] Hj; simpl; [reflexivity |].
      assert (Hjl : j < length alphas) by lia.
      unfold list_ty_subst.
      destruct (nth_error alphas j) as [aj|] eqn:Eaj; [| apply nth_error_None in Eaj; lia].
      assert (Hcaj : is_closed aj = true)
        by (rewrite forallb_forall in Halp; apply Halp; eapply nth_error_In; exact Eaj).
      unfold ty_shift; rewrite (ty_ren_closed aj S Hcaj).
      apply is_closed_wf_ty; exact Hcaj. }
    exact (wf_ty_subst body (S (length alphas)) 1 (up_ty (list_ty_subst alphas)) Hwf Hsub).
Qed.

(** *** Structural Open Prefix Parser [\mathsf{popt\_dec}] *)

Definition popt_default_tm : tm := TmPair (TmNone TyZero) (TmVar 0).

Definition dp_mu_cons (F : ty) (body_parser : tm) : tm :=
  let mu := TyMu F in
  let bit := TmFst (TmVar 0) in
  let cur := TmFst (TmSnd (TmVar 0)) in
  let T_prev := TmSnd (TmSnd (TmVar 0)) in
  let new_cur := TmCons TyTwo bit cur in
  let rb := call_parser 1 body_parser (tm_shift cur) in
  let v_mu := TmIn F (TmVar 0) in
  let rem := TmSnd (tm_shift rb) in
  let nc2 := tm_shift (tm_shift new_cur) in
  let res_new_cur :=
    TmCase bit
      (* bit = ff -> invalid mu tag *)
      (TmPair (TmNone mu) (tm_shift new_cur))
      (* bit = tt -> parse body on cur *)
      (TmCase (TmFst rb)
        (* body parse failed *)
        (TmPair (TmNone mu) nc2)
        (* body parse succeeded with v0 = TmVar 0 : unfold_mu F; clamp against w0 = TmVar 3 *)
        (TmCase (le_N1_tm (TmNorm v_mu) (TmNorm (TmVar 3)))
          (TmPair (TmNone mu) (tm_shift nc2))
          (TmCase (le_N1_tm (TmNorm (tm_shift rem)) (TmNorm (TmVar 4)))
            (TmPair (TmNone mu) (tm_shift (tm_shift nc2)))
            (TmPair (TmSome mu (tm_shift (tm_shift v_mu))) (tm_shift (tm_shift rem))))))
  in
  TmPair new_cur (TmCons (entry_ty mu) (TmPair new_cur res_new_cur) T_prev).

Fixpoint popt_dec (s : ty) (alphas : list ty) (ps : list tm) {struct s} : tm :=
  match s with
  | TyZero => TmPair (TmNone TyZero) (TmVar 0)
  | TyOne =>
      TmCase (TmOut (TmVar 0))
        (TmPair (TmNone TyOne) (TmVar 1))
        (TmCase (TmFst (TmVar 0))
          (TmPair (TmSome TyOne TmUnit) (TmSnd (TmVar 1)))
          (TmPair (TmNone TyOne) (TmVar 2)))
  | TyVar i => nth i ps popt_default_tm
  | TySum s1 s2 =>
      let A1 := ty_inst alphas s1 in
      let A2 := ty_inst alphas s2 in
      let A := TySum A1 A2 in
      let p1 := popt_dec s1 alphas ps in
      let p2 := popt_dec s2 alphas ps in
      let r1 := call_parser 3 p1 (TmSnd (TmVar 1)) in
      let r2 := call_parser 3 p2 (TmSnd (TmVar 1)) in
      TmCase (TmOut (TmVar 0))
        (TmPair (TmNone A) (TmVar 1))
        (TmCase (TmFst (TmVar 0))
          (TmCase (TmFst r1)
            (TmPair (TmNone A) (TmVar 3))
            (TmPair (TmSome A (TmInl A1 A2 (TmVar 0))) (TmSnd (tm_shift r1))))
          (TmCase (TmFst r2)
            (TmPair (TmNone A) (TmVar 3))
            (TmPair (TmSome A (TmInr A1 A2 (TmVar 0))) (TmSnd (tm_shift r2)))))
  | TyProd s1 s2 =>
      let A1 := ty_inst alphas s1 in
      let A2 := ty_inst alphas s2 in
      let A := TyProd A1 A2 in
      let p1 := popt_dec s1 alphas ps in
      let p2 := popt_dec s2 alphas ps in
      let r1 := call_parser 3 p1 (TmSnd (TmVar 1)) in
      let r2 := call_parser 4 p2 (TmSnd (tm_shift r1)) in
      TmCase (TmOut (TmVar 0))
        (TmPair (TmNone A) (TmVar 1))
        (TmCase (TmFst (TmVar 0))
          (TmCase (TmFst r1)
            (TmPair (TmNone A) (TmVar 3))
            (TmCase (TmFst r2)
              (TmPair (TmNone A) (TmVar 4))
              (TmPair (TmSome A (TmPair (TmVar 1) (TmVar 0))) (TmSnd (tm_shift r2)))))
          (TmPair (TmNone A) (TmVar 2)))
  | TyMu body =>
      let F := ty_subst (up_ty (list_ty_subst alphas)) body in
      let mu := TyMu F in
      let p_lookup := lookup_table mu (TmSnd (TmSnd (TmVar 1))) (TmVar 0) in
      let body_parser := popt_dec body (mu :: alphas) (p_lookup :: map (lift_parser 2) ps) in
      let dp_nil := TmPair (TmNil TyTwo) (TmNil (entry_ty mu)) in
      let dp_bound := TmMul (nat_tally 12) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0))) in
      let dp_final := TmListCata TyTwo (dp_state_ty mu) (TmVar 0) dp_nil (dp_mu_cons F body_parser) dp_bound in
      lookup_table mu (TmSnd dp_final) (TmVar 0)
  end.

Lemma has_type_popt_dec : forall s G alphas ps,
  wf_ctx G = true ->
  wf_ty (length alphas) s = true ->
  forallb is_closed alphas = true ->
  length ps = length alphas ->
  (forall i, i < length alphas ->
     has_type (TyW2 :: G) (nth i ps popt_default_tm) (parse_res_ty (nth i alphas TyZero))) ->
  has_type (TyW2 :: G) (popt_dec s alphas ps) (parse_res_ty (ty_inst alphas s)).
Proof.
  induction s as [| | i | s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | body IHb];
    intros G alphas ps Hctx Hwf Halp Hlen Hps.
  - change (ty_inst alphas TyZero) with TyZero; simpl.
    apply T_Pair; [apply has_type_None; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]].
  - change (ty_inst alphas TyOne) with TyOne; simpl.
    assert (Hout : has_type (TyW2 :: G) (TmOut (TmVar 0)) (TySum TyOne (TyProd TyTwo TyW2)))
      by (change (TySum TyOne (TyProd TyTwo TyW2)) with (unfold_mu (FList TyTwo));
          apply T_Out, T_Var; [solve_ctx | reflexivity]).
    apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2); [exact Hout | |].
    + apply T_Pair; [apply has_type_None; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]].
    + apply T_Case with (sigma := TyOne) (tau := TyOne).
      * eapply T_Fst; apply T_Var; [solve_ctx | reflexivity].
      * apply T_Pair;
          [ apply has_type_Some; [reflexivity | apply T_Unit; solve_ctx]
          | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
      * apply T_Pair; [apply has_type_None; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]].
  - simpl in Hwf; apply Nat.ltb_lt in Hwf.
    unfold ty_inst, list_ty_subst; simpl.
    destruct (nth_error alphas i) as [ai|] eqn:Eai; [| apply nth_error_None in Eai; lia].
    pose proof (nth_error_nth alphas i TyZero Eai) as Heq; rewrite <- Heq.
    apply Hps; exact Hwf.
  - simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
    set (A1 := ty_inst alphas s1); set (A2 := ty_inst alphas s2); set (A := TySum A1 A2).
    assert (HA1 : is_closed A1 = true) by (apply is_closed_ty_inst; assumption).
    assert (HA2 : is_closed A2 = true) by (apply is_closed_ty_inst; assumption).
    assert (HA : is_closed A = true) by (unfold A, is_closed in *; simpl; rewrite HA1, HA2; reflexivity).
    pose proof (IH1 G alphas ps Hctx H1 Halp Hlen Hps) as Hp1; fold A1 in Hp1.
    pose proof (IH2 G alphas ps Hctx H2 Halp Hlen Hps) as Hp2; fold A2 in Hp2.
    change (ty_inst alphas (TySum s1 s2)) with A; cbn [popt_dec]; fold A1 A2 A.
    assert (Hout : has_type (TyW2 :: G) (TmOut (TmVar 0)) (TySum TyOne (TyProd TyTwo TyW2)))
      by (change (TySum TyOne (TyProd TyTwo TyW2)) with (unfold_mu (FList TyTwo));
          apply T_Out, T_Var; [solve_ctx | reflexivity]).
    apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2); [exact Hout | |].
    + apply T_Pair; [apply has_type_None; [solve_ctx | exact HA] | apply T_Var; [solve_ctx | reflexivity]].
    + apply T_Case with (sigma := TyOne) (tau := TyOne).
      * eapply T_Fst; apply T_Var; [solve_ctx | reflexivity].
      * set (G3 := [TyOne; TyProd TyTwo TyW2; TyW2] ++ G).
        assert (Hr1 : has_type G3 (call_parser 3 (popt_dec s1 alphas ps) (TmSnd (TmVar 1))) (parse_res_ty A1)).
        { apply (has_type_call_parser G [TyOne; TyProd TyTwo TyW2; TyW2]);
            [exact Hp1 | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]]. }
        apply T_Case with (sigma := TyOne) (tau := A1); [eapply T_Fst; exact Hr1 | |].
        -- apply T_Pair; [apply has_type_None; [solve_ctx | exact HA] | apply T_Var; [solve_ctx | reflexivity]].
        -- apply T_Pair;
             [ apply has_type_Some; [exact HA | apply T_Inl; [exact HA2 | apply T_Var; [solve_ctx | reflexivity]]]
             | eapply T_Snd; apply has_type_weaken; [exact HA1 | exact Hr1] ].
      * set (G3 := [TyOne; TyProd TyTwo TyW2; TyW2] ++ G).
        assert (Hr2 : has_type G3 (call_parser 3 (popt_dec s2 alphas ps) (TmSnd (TmVar 1))) (parse_res_ty A2)).
        { apply (has_type_call_parser G [TyOne; TyProd TyTwo TyW2; TyW2]);
            [exact Hp2 | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]]. }
        apply T_Case with (sigma := TyOne) (tau := A2); [eapply T_Fst; exact Hr2 | |].
        -- apply T_Pair; [apply has_type_None; [solve_ctx | exact HA] | apply T_Var; [solve_ctx | reflexivity]].
        -- apply T_Pair;
             [ apply has_type_Some; [exact HA | apply T_Inr; [exact HA1 | apply T_Var; [solve_ctx | reflexivity]]]
             | eapply T_Snd; apply has_type_weaken; [exact HA2 | exact Hr2] ].
  - simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
    set (A1 := ty_inst alphas s1); set (A2 := ty_inst alphas s2); set (A := TyProd A1 A2).
    assert (HA1 : is_closed A1 = true) by (apply is_closed_ty_inst; assumption).
    assert (HA2 : is_closed A2 = true) by (apply is_closed_ty_inst; assumption).
    assert (HA : is_closed A = true) by (unfold A, is_closed in *; simpl; rewrite HA1, HA2; reflexivity).
    pose proof (IH1 G alphas ps Hctx H1 Halp Hlen Hps) as Hp1; fold A1 in Hp1.
    pose proof (IH2 G alphas ps Hctx H2 Halp Hlen Hps) as Hp2; fold A2 in Hp2.
    change (ty_inst alphas (TyProd s1 s2)) with A; cbn [popt_dec]; fold A1 A2 A.
    assert (Hout : has_type (TyW2 :: G) (TmOut (TmVar 0)) (TySum TyOne (TyProd TyTwo TyW2)))
      by (change (TySum TyOne (TyProd TyTwo TyW2)) with (unfold_mu (FList TyTwo));
          apply T_Out, T_Var; [solve_ctx | reflexivity]).
    apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2); [exact Hout | |].
    + apply T_Pair; [apply has_type_None; [solve_ctx | exact HA] | apply T_Var; [solve_ctx | reflexivity]].
    + apply T_Case with (sigma := TyOne) (tau := TyOne).
      * eapply T_Fst; apply T_Var; [solve_ctx | reflexivity].
      * set (G3 := [TyOne; TyProd TyTwo TyW2; TyW2] ++ G).
        assert (Hr1 : has_type G3 (call_parser 3 (popt_dec s1 alphas ps) (TmSnd (TmVar 1))) (parse_res_ty A1)).
        { apply (has_type_call_parser G [TyOne; TyProd TyTwo TyW2; TyW2]);
            [exact Hp1 | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]]. }
        apply T_Case with (sigma := TyOne) (tau := A1); [eapply T_Fst; exact Hr1 | |].
        -- apply T_Pair; [apply has_type_None; [solve_ctx | exact HA] | apply T_Var; [solve_ctx | reflexivity]].
        -- set (G4 := [A1; TyOne; TyProd TyTwo TyW2; TyW2] ++ G).
           assert (Hr1_sh : has_type G4 (tm_shift (call_parser 3 (popt_dec s1 alphas ps) (TmSnd (TmVar 1)))) (parse_res_ty A1))
             by (apply has_type_weaken; [exact HA1 | exact Hr1]).
           assert (Hr2 : has_type G4 (call_parser 4 (popt_dec s2 alphas ps) (TmSnd (tm_shift (call_parser 3 (popt_dec s1 alphas ps) (TmSnd (TmVar 1)))))) (parse_res_ty A2)).
           { apply (has_type_call_parser G [A1; TyOne; TyProd TyTwo TyW2; TyW2]);
               [exact Hp2 | eapply T_Snd; exact Hr1_sh]. }
           apply T_Case with (sigma := TyOne) (tau := A2); [eapply T_Fst; exact Hr2 | |].
           ++ apply T_Pair; [apply has_type_None; [solve_ctx | exact HA] | apply T_Var; [solve_ctx | reflexivity]].
           ++ apply T_Pair;
                [ apply has_type_Some; [exact HA | apply T_Pair; [apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]]
                | eapply T_Snd; apply has_type_weaken; [exact HA2 | exact Hr2] ].
      * apply T_Pair; [apply has_type_None; [solve_ctx | exact HA] | apply T_Var; [solve_ctx | reflexivity]].
  - simpl in Hwf.
    set (F := ty_subst (up_ty (list_ty_subst alphas)) body).
    set (mu := TyMu F).
    assert (Hmu : is_closed mu = true)
      by (exact (is_closed_ty_inst alphas (TyMu body) Hwf Halp)).
    assert (Hunf : is_closed (unfold_mu F) = true)
      by (apply is_closed_unfold_mu; exact Hmu).
    pose proof (is_closed_entry_ty mu Hmu) as Hce.
    pose proof (is_closed_table_ty mu Hmu) as Hct.
    pose proof (is_closed_dp_state_ty mu Hmu) as Hcdp.
    change (ty_inst alphas (TyMu body)) with mu; cbn [popt_dec]; fold F mu.
    set (G_step := TyProd TyTwo (dp_state_ty mu) :: TyW2 :: G).
    assert (Hctx_step : wf_ctx G_step = true)
      by (unfold G_step; apply wf_ctx_cons; [unfold is_closed in *; cbn [wf_ty]; rewrite Hcdp; reflexivity | solve_ctx]).
    set (p_lookup := lookup_table mu (TmSnd (TmSnd (TmVar 1))) (TmVar 0)).
    assert (Hp_lookup : has_type (TyW2 :: G_step) p_lookup (parse_res_ty mu)).
    { unfold p_lookup; apply has_type_lookup_table;
        [ exact Hmu
        | eapply T_Snd; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]
        | apply T_Var; [solve_ctx | reflexivity] ]. }
    assert (Hbody_p : has_type (TyW2 :: G_step)
                        (popt_dec body (mu :: alphas) (p_lookup :: map (lift_parser 2) ps))
                        (parse_res_ty (unfold_mu F))).
    { replace (unfold_mu F) with (ty_inst (mu :: alphas) body)
        by (exact (ty_inst_cons_eq_subst0_up mu alphas body)).
      apply IHb;
        [ exact Hctx_step
        | simpl; exact Hwf
        | simpl; rewrite Hmu; exact Halp
        | simpl; rewrite map_length; f_equal; exact Hlen |].
      intros [|j] Hj; simpl in *.
      - exact Hp_lookup.
      - assert (Hjl : j < length alphas) by lia.
        replace (nth j (map (lift_parser 2) ps) popt_default_tm)
          with (lift_parser 2 (nth j ps popt_default_tm)).
        + exact (has_type_lift_parser G [TyProd TyTwo (dp_state_ty mu); TyW2] _ _ Hctx_step (Hps j Hjl)).
        + symmetry; assert (Hjps : j < length ps) by lia.
          clear -Hjps; revert j Hjps; induction ps as [|p0 ps' IHps]; intros [|j] Hj; simpl in *; try lia;
            [reflexivity | apply IHps; lia]. }
    set (bp := popt_dec body (mu :: alphas) (p_lookup :: map (lift_parser 2) ps)) in *.
    assert (Hdp : has_type (TyW2 :: G)
                    (TmListCata TyTwo (dp_state_ty mu) (TmVar 0)
                      (TmPair (TmNil TyTwo) (TmNil (entry_ty mu)))
                      (dp_mu_cons F bp)
                      (TmMul (nat_tally 12) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))
                    (dp_state_ty mu)).
    { eapply has_type_ListCata with (rho_b := TyN1);
        [ reflexivity | exact Hcdp | apply T_Var; [solve_ctx | reflexivity] | | |].
      - apply T_Pair; [apply has_type_Nil; solve_ctx | apply has_type_Nil; [exact Hce | solve_ctx]].
      - fold G_step; unfold dp_mu_cons; fold mu.
        assert (Hbit : has_type G_step (TmFst (TmVar 0)) TyTwo)
          by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
        assert (Hcur : has_type G_step (TmFst (TmSnd (TmVar 0))) TyW2)
          by (eapply T_Fst; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
        assert (HTp : has_type G_step (TmSnd (TmSnd (TmVar 0))) (table_ty mu))
          by (eapply T_Snd; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
        assert (Hnc : has_type G_step (TmCons TyTwo (TmFst (TmVar 0)) (TmFst (TmSnd (TmVar 0)))) TyW2)
          by (apply has_type_Cons; auto).
        apply T_Pair; [exact Hnc |].
        apply has_type_Cons; [| exact HTp].
        apply T_Pair; [exact Hnc |].
        apply T_Case with (sigma := TyOne) (tau := TyOne); [exact Hbit | |].
        + apply T_Pair;
            [ apply has_type_None; [solve_ctx | exact Hmu]
            | apply has_type_weaken; [reflexivity | exact Hnc] ].
        + assert (Hrb : has_type ([TyOne] ++ G_step) (call_parser 1 bp (tm_shift (TmFst (TmSnd (TmVar 0)))))
                          (parse_res_ty (unfold_mu F))).
          { apply (has_type_call_parser G_step [TyOne]);
              [exact Hbody_p | apply has_type_weaken; [reflexivity | exact Hcur]]. }
          simpl app in Hrb.
          assert (Hnc1 : has_type (TyOne :: G_step) (tm_shift (TmCons TyTwo (TmFst (TmVar 0)) (TmFst (TmSnd (TmVar 0))))) TyW2)
            by (apply has_type_weaken; [reflexivity | exact Hnc]).
          apply T_Case with (sigma := TyOne) (tau := unfold_mu F); [eapply T_Fst; exact Hrb | |].
          * apply T_Pair;
              [ apply has_type_None; [solve_ctx | exact Hmu]
              | apply has_type_weaken; [reflexivity | exact Hnc1] ].
          * set (Gv := unfold_mu F :: TyOne :: G_step).
            assert (Hctx_v : wf_ctx Gv = true) by (unfold Gv; apply wf_ctx_cons; auto; solve_ctx).
            assert (Hvmu : has_type Gv (TmIn F (TmVar 0)) mu)
              by (apply T_In; [exact Hmu | apply T_Var; [exact Hctx_v | reflexivity]]).
            assert (Hrem : has_type Gv (TmSnd (tm_shift (call_parser 1 bp (tm_shift (TmFst (TmSnd (TmVar 0))))))) TyW2)
              by (eapply T_Snd; apply has_type_weaken; [exact Hunf | exact Hrb]).
            assert (Hnc2 : has_type Gv (tm_shift (tm_shift (TmCons TyTwo (TmFst (TmVar 0)) (TmFst (TmSnd (TmVar 0)))))) TyW2)
              by (apply has_type_weaken; [exact Hunf | exact Hnc1]).
            assert (Hw0_3 : has_type Gv (TmVar 3) TyW2)
              by (apply T_Var; [exact Hctx_v | reflexivity]).
            apply T_Case with (sigma := TyOne) (tau := TyOne).
            -- apply has_type_le_N1_tm; [eapply T_Norm; exact Hvmu | eapply T_Norm; exact Hw0_3].
            -- apply T_Pair;
                 [ apply has_type_None; [apply wf_ctx_cons; [reflexivity | exact Hctx_v] | exact Hmu]
                 | apply has_type_weaken; [reflexivity | exact Hnc2] ].
            -- apply T_Case with (sigma := TyOne) (tau := TyOne).
               ++ apply has_type_le_N1_tm;
                    [ eapply T_Norm; apply has_type_weaken; [reflexivity | exact Hrem]
                    | eapply T_Norm; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx_v] | reflexivity] ].
               ++ apply T_Pair;
                    [ apply has_type_None; [do 2 (apply wf_ctx_cons; [reflexivity |]); exact Hctx_v | exact Hmu]
                    | apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hnc2]] ].
               ++ apply T_Pair;
                    [ apply has_type_Some;
                        [ exact Hmu
                        | apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hvmu]] ]
                    | apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hrem]] ].
      - apply T_Mul;
          [ apply has_type_nat_tally; solve_ctx
          | apply T_Mul; eapply T_Norm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] ]. }
    apply has_type_lookup_table;
      [ exact Hmu | eapply T_Snd; exact Hdp | apply T_Var; [solve_ctx | reflexivity] ].
Qed.

(** *** Suffix Relation [\mathsf{is\_suffix}] and Exact Round-Trip Proof of [\mathsf{popt\_dec}] *)

Definition is_suffix (q w_anchor : val) : Prop :=
  exists pref, wf_val pref TyW2 = true /\ val_app pref q = w_anchor.

Lemma is_suffix_refl : forall w,
  is_suffix w w.
Proof.
  intro w; exists val_nil; split; [apply wf_val_nil; reflexivity | reflexivity].
Qed.

Lemma is_suffix_cons : forall b q w_anchor,
  wf_val b TyTwo = true ->
  is_suffix (val_cons b q) w_anchor ->
  is_suffix q w_anchor.
Proof.
  intros b q w_anchor Hb [pref [Hwp Heq]].
  exists (val_app pref (val_cons b val_nil)); split.
  - apply wf_val_app; [reflexivity | exact Hwp | apply wf_val_cons; [reflexivity | exact Hb | apply wf_val_nil; reflexivity]].
  - rewrite val_app_assoc; simpl; exact Heq.
Qed.

Lemma is_suffix_app_r : forall u q w_anchor,
  wf_val u TyW2 = true ->
  is_suffix (val_app u q) w_anchor ->
  is_suffix q w_anchor.
Proof.
  intros u q w_anchor Hu [pref [Hwp Heq]].
  exists (val_app pref u); split;
    [apply wf_val_app; [reflexivity | exact Hwp | exact Hu] | rewrite val_app_assoc; exact Heq].
Qed.

Lemma is_suffix_trans : forall q1 q2 q3,
  is_suffix q1 q2 ->
  is_suffix q2 q3 ->
  is_suffix q1 q3.
Proof.
  intros q1 q2 q3 [p1 [Hp1 <-]] [p2 [Hp2 <-]].
  exists (val_app p2 p1); split;
    [apply wf_val_app; [reflexivity | exact Hp2 | exact Hp1] | apply val_app_assoc].
Qed.

Lemma is_suffix_len_le : forall q w_anchor,
  is_suffix q w_anchor ->
  val_list_len q <= val_list_len w_anchor.
Proof.
  intros q w_anchor [pref [_ <-]]; rewrite val_list_len_app; lia.
Qed.

Lemma is_suffix_cons_inv : forall b cur q,
  wf_val cur TyW2 = true ->
  is_suffix q (val_cons b cur) ->
  q = val_cons b cur \/ is_suffix q cur.
Proof.
  intros b cur q Hcur [pref [Hwp Heq]].
  destruct (wf_val_TyList_inv TyTwo pref eq_refl Hwp) as [-> | [x [xs [-> [_ Hxs]]]]].
  - left; exact Heq.
  - right; unfold val_cons in Heq; simpl in Heq.
    inversion Heq; subst; exists xs; split; [exact Hxs | reflexivity].
Qed.

Lemma map_nth_lt_local : forall (A B : Type) (f : A -> B) (l : list A) (dA : A) (dB : B) (i : nat),
  i < length l ->
  nth i (map f l) dB = f (nth i l dA).
Proof.
  intros A B f l dA dB; induction l as [|x xs IH]; intros [|i] Hi; simpl in *; try lia;
    [reflexivity | apply IH; lia].
Qed.

Theorem eval_popt_dec_spec : forall s G alphas ps eta w_anchor,
  wf_ctx G = true ->
  wf_ty (length alphas) s = true ->
  forallb is_closed alphas = true ->
  length ps = length alphas ->
  (forall i, i < length alphas ->
     has_type (TyW2 :: G) (nth i ps popt_default_tm) (parse_res_ty (nth i alphas TyZero))) ->
  wf_env G eta ->
  wf_val w_anchor TyW2 = true ->
  (forall i vi rem,
     i < length alphas ->
     wf_val vi (nth i alphas TyZero) = true ->
     wf_val rem TyW2 = true ->
     is_suffix (val_app (sem_enc vi (nth i alphas TyZero)) rem) w_anchor ->
     eval_tm (scons (val_app (sem_enc vi (nth i alphas TyZero)) rem) eta)
       (nth i ps popt_default_tm) =
     VPair (VInr vi) rem) ->
  forall v rem,
    wf_val v (ty_inst alphas s) = true ->
    wf_val rem TyW2 = true ->
    is_suffix (val_app (sem_enc v (ty_inst alphas s)) rem) w_anchor ->
    eval_tm (scons (val_app (sem_enc v (ty_inst alphas s)) rem) eta)
      (popt_dec s alphas ps) =
    VPair (VInr v) rem.
Proof.
  induction s as [| | i | s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | body IHb];
    intros G alphas ps eta w_anchor Hctx Hwf Halp Hlen Hps Heta Hw_anc Hps_spec v rem Hwv Hwrem Hsuf.
  - destruct v; simpl in Hwv; discriminate.
  - destruct v; simpl in Hwv; try discriminate.
    reflexivity.
  - simpl in Hwf; apply Nat.ltb_lt in Hwf.
    unfold ty_inst, list_ty_subst in Hwv, Hsuf |- *; simpl in *.
    destruct (nth_error alphas i) as [ai|] eqn:Eai; [| apply nth_error_None in Eai; lia].
    pose proof (nth_error_nth alphas i TyZero Eai) as Heq; subst ai.
    apply Hps_spec; assumption.
  - simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
    set (A1 := ty_inst alphas s1); set (A2 := ty_inst alphas s2).
    unfold ty_inst in Hwv; simpl in Hwv; fold ty_inst A1 A2 in Hwv.
    destruct v as [| v1 | v2 | |]; simpl in Hwv; try discriminate.
    + change (val_app (sem_enc (VInl v1) (ty_inst alphas (TySum s1 s2))) rem)
        with (val_cons (VInl VUnit) (val_app (sem_enc v1 A1) rem)) in Hsuf |- *.
      pose proof (is_suffix_cons (VInl VUnit) _ _ eq_refl Hsuf) as Hsuf1.
      pose proof (IH1 G alphas ps eta w_anchor Hctx H1 Halp Hlen Hps Heta Hw_anc Hps_spec v1 rem Hwv Hwrem Hsuf1) as Er1;
        fold A1 in Er1.
      cbn [popt_dec eval_tm scons val_cons].
      rewrite eval_call_parser_3; cbn [eval_tm scons]; rewrite Er1.
      cbn [eval_tm scons]; unfold tm_shift; rewrite eval_tm_ren; simpl scons.
      rewrite eval_call_parser_3; cbn [eval_tm scons]; rewrite Er1; reflexivity.
    + change (val_app (sem_enc (VInr v2) (ty_inst alphas (TySum s1 s2))) rem)
        with (val_cons (VInr VUnit) (val_app (sem_enc v2 A2) rem)) in Hsuf |- *.
      pose proof (is_suffix_cons (VInr VUnit) _ _ eq_refl Hsuf) as Hsuf2.
      pose proof (IH2 G alphas ps eta w_anchor Hctx H2 Halp Hlen Hps Heta Hw_anc Hps_spec v2 rem Hwv Hwrem Hsuf2) as Er2;
        fold A2 in Er2.
      cbn [popt_dec eval_tm scons val_cons].
      rewrite eval_call_parser_3; cbn [eval_tm scons]; rewrite Er2.
      cbn [eval_tm scons]; unfold tm_shift; rewrite eval_tm_ren; simpl scons.
      rewrite eval_call_parser_3; cbn [eval_tm scons]; rewrite Er2; reflexivity.
  - simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
    set (A1 := ty_inst alphas s1); set (A2 := ty_inst alphas s2).
    assert (HA1 : is_closed A1 = true) by (apply is_closed_ty_inst; assumption).
    assert (HA2 : is_closed A2 = true) by (apply is_closed_ty_inst; assumption).
    unfold ty_inst in Hwv; simpl in Hwv; fold ty_inst A1 A2 in Hwv.
    destruct v as [| | | v1 v2 |]; simpl in Hwv; try discriminate.
    apply andb_true_iff in Hwv as [Hw1 Hw2].
    change (val_app (sem_enc (VPair v1 v2) (ty_inst alphas (TyProd s1 s2))) rem)
      with (val_cons (VInl VUnit) (val_app (val_app (sem_enc v1 A1) (sem_enc v2 A2)) rem)) in Hsuf |- *.
    rewrite val_app_assoc in Hsuf |- *.
    set (rem1 := val_app (sem_enc v2 A2) rem).
    assert (Hwrem1 : wf_val rem1 TyW2 = true)
      by (apply wf_val_app; [reflexivity | apply wf_val_sem_enc; assumption | exact Hwrem]).
    pose proof (is_suffix_cons (VInl VUnit) _ _ eq_refl Hsuf) as Hsuf1.
    pose proof (is_suffix_app_r (sem_enc v1 A1) rem1 w_anchor (wf_val_sem_enc A1 v1 HA1 Hw1) Hsuf1) as Hsuf2.
    pose proof (IH1 G alphas ps eta w_anchor Hctx H1 Halp Hlen Hps Heta Hw_anc Hps_spec v1 rem1 Hw1 Hwrem1 Hsuf1) as Er1;
      fold A1 in Er1; unfold rem1 in Er1.
    pose proof (IH2 G alphas ps eta w_anchor Hctx H2 Halp Hlen Hps Heta Hw_anc Hps_spec v2 rem Hw2 Hwrem Hsuf2) as Er2;
      fold A2 in Er2.
    unfold rem1; cbn [popt_dec eval_tm scons val_cons].
    rewrite eval_call_parser_3; cbn [eval_tm scons]; rewrite Er1; cbn [eval_tm scons].
    rewrite eval_call_parser_4; cbn [eval_tm scons]; unfold tm_shift; rewrite eval_tm_ren; simpl scons.
    rewrite eval_call_parser_3; cbn [eval_tm scons]; rewrite Er1; cbn [eval_tm scons].
    rewrite Er2; cbn [eval_tm scons].
    rewrite eval_tm_ren; simpl scons; rewrite eval_call_parser_4; cbn [eval_tm scons].
    rewrite eval_tm_ren; simpl scons; rewrite eval_call_parser_3; cbn [eval_tm scons].
    rewrite Er1; cbn [eval_tm scons]; rewrite Er2; reflexivity.
  - simpl in Hwf.
    set (F := ty_subst (up_ty (list_ty_subst alphas)) body).
    set (mu := TyMu F).
    assert (Hmu : is_closed mu = true)
      by (exact (is_closed_ty_inst alphas (TyMu body) Hwf Halp)).
    assert (Hunf : is_closed (unfold_mu F) = true)
      by (apply is_closed_unfold_mu; exact Hmu).
    pose proof (is_closed_entry_ty mu Hmu) as Hce.
    pose proof (is_closed_table_ty mu Hmu) as Hct.
    pose proof (is_closed_dp_state_ty mu Hmu) as Hcdp.
    change (ty_inst alphas (TyMu body)) with mu in Hwv, Hsuf |- *.
    set (w0 := val_app (sem_enc v mu) rem) in *.
    assert (Hww0 : wf_val w0 TyW2 = true)
      by (apply wf_val_app; [reflexivity | apply wf_val_sem_enc; assumption | exact Hwrem]).
    set (S0 := val_size w0); set (L0 := val_list_len w0).
    assert (HS0_eq : S0 = 5 * L0 + 3) by (apply val_size_TyW2_eq; exact Hww0).
    set (G_step := TyProd TyTwo (dp_state_ty mu) :: TyW2 :: G).
    assert (Hctx_step : wf_ctx G_step = true)
      by (unfold G_step; apply wf_ctx_cons; [unfold is_closed in *; cbn [wf_ty]; rewrite Hcdp; reflexivity | solve_ctx]).
    set (p_lookup := lookup_table mu (TmSnd (TmSnd (TmVar 1))) (TmVar 0)).
    set (bp := popt_dec body (mu :: alphas) (p_lookup :: map (lift_parser 2) ps)).
    assert (Hp_lookup : has_type (TyW2 :: G_step) p_lookup (parse_res_ty mu)).
    { unfold p_lookup; apply has_type_lookup_table;
        [ exact Hmu
        | eapply T_Snd; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]
        | apply T_Var; [solve_ctx | reflexivity] ]. }
    assert (Hps_step : forall j, j < S (length alphas) ->
              has_type (TyW2 :: G_step)
                (nth j (p_lookup :: map (lift_parser 2) ps) popt_default_tm)
                (parse_res_ty (nth j (mu :: alphas) TyZero))).
    { intros [|j] Hj; simpl in *; [exact Hp_lookup |].
      assert (Hjl : j < length alphas) by lia.
      rewrite (map_nth_lt_local _ _ (lift_parser 2) ps popt_default_tm popt_default_tm j ltac:(lia)).
      exact (has_type_lift_parser G [TyProd TyTwo (dp_state_ty mu); TyW2] _ _ Hctx_step (Hps j Hjl)). }
    assert (Hbp : has_type (TyW2 :: G_step) bp (parse_res_ty (unfold_mu F))).
    { unfold bp; replace (unfold_mu F) with (ty_inst (mu :: alphas) body)
        by (exact (ty_inst_cons_eq_subst0_up mu alphas body)).
      apply has_type_popt_dec;
        [ exact Hctx_step
        | simpl; exact Hwf
        | simpl; rewrite Hmu; exact Halp
        | simpl; rewrite map_length; f_equal; exact Hlen
        | exact Hps_step ]. }
    set (dp_nil := TmPair (TmNil TyTwo) (TmNil (entry_ty mu))).
    set (dp_cons := dp_mu_cons F bp).
    set (dp_bound := TmMul (nat_tally 12) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))).
    set (eta0 := scons w0 eta).
    assert (Heta0 : wf_env (TyW2 :: G) eta0)
      by (intros [|x] a Ha; simpl in *; [inversion Ha; subst; exact Hww0 | exact (Heta x a Ha)]).
    set (B := val_size (eval_tm eta0 dp_bound)).
    assert (HB_ge : 12 * S0 * S0 <= B).
    { unfold B, dp_bound; cbn [eval_tm scons];
        change (tally_to_nat (eval_tm eta0 (nat_tally 12))) with 12;
        rewrite !tally_to_nat_of_nat, val_size_nat_to_tally; unfold eta0; simpl scons; fold S0; lia. }
    set (dp_iter := eval_iter (FList TyTwo) B (default_val (dp_state_ty mu))
                      (fun z => eval_tm (scons z eta0) (list_cata_step dp_nil dp_cons))).
    set (res_tm :=
      let bit_t := TmFst (TmVar 0) in
      let cur_t := TmFst (TmSnd (TmVar 0)) in
      let nc_t := TmCons TyTwo bit_t cur_t in
      let rb_t := call_parser 1 bp (tm_shift cur_t) in
      let v_mu_t := TmIn F (TmVar 0) in
      let rem_t := TmSnd (tm_shift rb_t) in
      let nc2_t := tm_shift (tm_shift nc_t) in
      TmCase bit_t
        (TmPair (TmNone mu) (tm_shift nc_t))
        (TmCase (TmFst rb_t)
          (TmPair (TmNone mu) nc2_t)
          (TmCase (le_N1_tm (TmNorm v_mu_t) (TmNorm (TmVar 3)))
            (TmPair (TmNone mu) (tm_shift nc2_t))
            (TmCase (le_N1_tm (TmNorm (tm_shift rem_t)) (TmNorm (TmVar 4)))
              (TmPair (TmNone mu) (tm_shift (tm_shift nc2_t)))
              (TmPair (TmSome mu (tm_shift (tm_shift v_mu_t))) (tm_shift (tm_shift rem_t))))))).
    assert (Hres_t : has_type G_step res_tm (parse_res_ty mu)).
    { assert (Hbit_t : has_type G_step (TmFst (TmVar 0)) TyTwo)
        by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
      assert (Hcur_t : has_type G_step (TmFst (TmSnd (TmVar 0))) TyW2)
        by (eapply T_Fst; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
      assert (Hnc_t : has_type G_step (TmCons TyTwo (TmFst (TmVar 0)) (TmFst (TmSnd (TmVar 0)))) TyW2)
        by (apply has_type_Cons; auto).
      unfold res_tm; apply T_Case with (sigma := TyOne) (tau := TyOne); [exact Hbit_t | |].
      - apply T_Pair; [apply has_type_None; [solve_ctx | exact Hmu] | apply has_type_weaken; [reflexivity | exact Hnc_t]].
      - assert (Hrb_t : has_type ([TyOne] ++ G_step) (call_parser 1 bp (tm_shift (TmFst (TmSnd (TmVar 0))))) (parse_res_ty (unfold_mu F)))
          by (apply (has_type_call_parser G_step [TyOne]); [exact Hbp | apply has_type_weaken; [reflexivity | exact Hcur_t]]).
        simpl app in Hrb_t.
        assert (Hnc1 : has_type (TyOne :: G_step) (tm_shift (TmCons TyTwo (TmFst (TmVar 0)) (TmFst (TmSnd (TmVar 0))))) TyW2)
          by (apply has_type_weaken; [reflexivity | exact Hnc_t]).
        apply T_Case with (sigma := TyOne) (tau := unfold_mu F); [eapply T_Fst; exact Hrb_t | |].
        + apply T_Pair; [apply has_type_None; [solve_ctx | exact Hmu] | apply has_type_weaken; [reflexivity | exact Hnc1]].
        + set (Gv := unfold_mu F :: TyOne :: G_step).
          assert (Hctx_v : wf_ctx Gv = true) by (unfold Gv; apply wf_ctx_cons; auto; solve_ctx).
          assert (Hvmu : has_type Gv (TmIn F (TmVar 0)) mu)
            by (apply T_In; [exact Hmu | apply T_Var; [exact Hctx_v | reflexivity]]).
          assert (Hrem : has_type Gv (TmSnd (tm_shift (call_parser 1 bp (tm_shift (TmFst (TmSnd (TmVar 0))))))) TyW2)
            by (eapply T_Snd; apply has_type_weaken; [exact Hunf | exact Hrb_t]).
          assert (Hnc2 : has_type Gv (tm_shift (tm_shift (TmCons TyTwo (TmFst (TmVar 0)) (TmFst (TmSnd (TmVar 0)))))) TyW2)
            by (apply has_type_weaken; [exact Hunf | exact Hnc1]).
          apply T_Case with (sigma := TyOne) (tau := TyOne).
          * apply has_type_le_N1_tm; [eapply T_Norm; exact Hvmu | eapply T_Norm; apply T_Var; [exact Hctx_v | reflexivity]].
          * apply T_Pair; [apply has_type_None; [apply wf_ctx_cons; [reflexivity | exact Hctx_v] | exact Hmu] | apply has_type_weaken; [reflexivity | exact Hnc2]].
          * apply T_Case with (sigma := TyOne) (tau := TyOne).
            -- apply has_type_le_N1_tm;
                 [ eapply T_Norm; apply has_type_weaken; [reflexivity | exact Hrem]
                 | eapply T_Norm; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx_v] | reflexivity] ].
            -- apply T_Pair;
                 [ apply has_type_None; [do 2 (apply wf_ctx_cons; [reflexivity |]); exact Hctx_v | exact Hmu]
                 | apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hnc2]] ].
            -- apply T_Pair;
                 [ apply has_type_Some; [exact Hmu | apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hvmu]]]
                 | apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hrem]] ]. }
    (* Inductive DP invariant over every suffix [suf] of [w0] *)
    assert (Hdp_inv : forall n suf,
      val_depth suf <= n ->
      wf_val suf TyW2 = true ->
      is_suffix suf w0 ->
      exists T,
        dp_iter suf = VPair suf T /\
        wf_val T (table_ty mu) = true /\
        val_size T <= 3 + val_list_len suf * (3 * S0 + 7) /\
        (forall u_mu r,
           wf_val u_mu mu = true ->
           wf_val r TyW2 = true ->
           is_suffix (val_app (sem_enc u_mu mu) r) suf ->
           sem_assoc_lookup T (val_app (sem_enc u_mu mu) r)
             (VPair (VInl VUnit) (val_app (sem_enc u_mu mu) r)) =
           VPair (VInr u_mu) r)).
    { induction n as [|n IHn]; intros suf Hn Hwsuf Hsuf_w0.
      - destruct suf; simpl in Hn; try lia.
        destruct (wf_val_TyList_inv TyTwo _ eq_refl Hwsuf) as [? | [? [? [? _]]]]; discriminate.
      - destruct (wf_val_TyList_inv TyTwo suf eq_refl Hwsuf) as [-> | [bit [cur [-> [Hbit Hcur]]]]].
        + exists val_nil; split; [| split; [| split]].
          * unfold dp_iter, val_nil; rewrite eval_iter_FList_nil.
            unfold list_cata_step; cbn [eval_tm scons]; unfold tm_shift; rewrite !eval_tm_ren; simpl scons.
            change (fun x : nat => eta0 x) with eta0.
            unfold dp_nil; cbn [eval_tm TmNil]; unfold val_nil.
            assert (Hsz_nil : val_size (VPair (VFold (VInl VUnit)) (VFold (VInl VUnit))) <= B)
              by (simpl val_size; lia).
            replace (Nat.leb (val_size (VPair (VFold (VInl VUnit)) (VFold (VInl VUnit)))) B) with true
              by (symmetry; apply Nat.leb_le; exact Hsz_nil); reflexivity.
          * apply wf_val_nil; exact Hce.
          * simpl; lia.
          * intros u_mu r Hu_mu _ Hbad.
            pose proof (is_suffix_len_le _ _ Hbad) as Hlen0.
            rewrite val_list_len_app in Hlen0; simpl in Hlen0.
            pose proof (val_list_len_sem_enc_pos mu u_mu Hmu Hu_mu); lia.
        + change (wf_val cur TyW2 = true) in Hcur.
          assert (Hdcur : val_depth cur <= n) by (unfold val_cons in Hn; cbn [val_depth] in Hn; lia).
          pose proof (is_suffix_cons bit cur w0 Hbit Hsuf_w0) as Hcur_w0.
          destruct (IHn cur Hdcur Hcur Hcur_w0) as [T_prev [Edp_cur [HwTp [HszTp HTp_spec]]]].
          set (new_cur := val_cons bit cur).
          assert (Hlen_nc : val_list_len new_cur <= L0)
            by (unfold L0; apply is_suffix_len_le; exact Hsuf_w0).
          assert (Hsz_nc : val_size new_cur <= S0)
            by (rewrite (val_size_TyW2_eq new_cur Hwsuf); lia).
          set (eta_step := scons (VPair bit (VPair cur T_prev)) eta0).
          assert (Heta_step : wf_env G_step eta_step).
          { intros [|x] a Ha; simpl in *;
              [ inversion Ha; subst; cbn [wf_val dp_state_ty]; rewrite Hbit, Hcur; exact HwTp
              | exact (Heta0 x a Ha) ]. }
          (* Verify that [bp] parses every valid prefix of [cur] using [T_prev] and [ps]! *)
          assert (Hbp_cur : forall v0 r0,
            wf_val v0 (unfold_mu F) = true ->
            wf_val r0 TyW2 = true ->
            is_suffix (val_app (sem_enc v0 (unfold_mu F)) r0) cur ->
            eval_tm (scons (val_app (sem_enc v0 (unfold_mu F)) r0) eta_step) bp =
            VPair (VInr v0) r0).
          { intros v0 r0 Hwv0 Hwr0 Hsuf0.
            unfold bp.
            assert (Heq_unf : unfold_mu F = ty_inst (mu :: alphas) body)
              by (symmetry; unfold F; apply ty_inst_cons_eq_subst0_up).
            rewrite Heq_unf in Hwv0, Hsuf0 |- *.
            apply (IHb G_step (mu :: alphas) (p_lookup :: map (lift_parser 2) ps) eta_step cur
                     Hctx_step Hwf
                     ltac:(simpl; rewrite Hmu; exact Halp)
                     ltac:(simpl; rewrite map_length; f_equal; exact Hlen)
                     Hps_step Heta_step Hcur); [| exact Hwv0 | exact Hwr0 | exact Hsuf0].
            intros [|j] vj rj Hj Hwvj Hwrj Hsufrj; cbn [nth length] in Hj, Hwvj, Hsufrj |- *.
            - (* Slot 0: p_lookup in T_prev! *)
              unfold p_lookup.
              set (qj := val_app (sem_enc vj mu) rj) in *.
              assert (Hwqj : wf_val qj TyW2 = true)
                by (unfold qj; apply wf_val_app; [reflexivity | apply wf_val_sem_enc; assumption | exact Hwrj]).
              assert (Henv_q : wf_env (TyW2 :: G_step) (scons qj eta_step))
                by (intros [|x] a Ha; simpl in *; [inversion Ha; subst; exact Hwqj | exact (Heta_step x a Ha)]).
              rewrite (eval_lookup_table_spec (TyW2 :: G_step) mu
                         (TmSnd (TmSnd (TmVar 1))) (TmVar 0) (scons qj eta_step) Hmu
                         ltac:(eapply T_Snd; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity])
                         ltac:(apply T_Var; [solve_ctx | reflexivity]) Henv_q).
              cbn [eval_tm scons]; unfold qj; apply HTp_spec; assumption.
            - (* Slot S j: lifted outer parser p_j! *)
              assert (Hjl : j < length alphas) by lia.
              rewrite (map_nth_lt_local _ _ (lift_parser 2) ps popt_default_tm popt_default_tm j ltac:(lia)).
              unfold eta_step, eta0; rewrite eval_lift_parser_2.
              apply Hps_spec; [exact Hjl | exact Hwvj | exact Hwrj |].
              eapply is_suffix_trans; [exact Hsufrj | eapply is_suffix_trans; [exact Hcur_w0 | exact Hsuf]]. }
          (* Now evaluate [res_new_cur] inside [dp_cons] at [eta_step]! *)
          set (vres := eval_tm eta_step res_tm).
          assert (Hwvres : wf_val vres (parse_res_ty mu) = true)
            by (eapply eval_tm_wf; [exact Hres_t | exact Heta_step]).
          (* Clamped size bound on [vres]: ALWAYS [<= 2 * S0 + 3]! *)
          assert (Ecase_bit : forall tL tR,
            eval_tm eta_step (TmCase (TmFst (TmVar 0)) tL tR) =
            match bit with
            | VInl a => eval_tm (scons a eta_step) tL
            | VInr b => eval_tm (scons b eta_step) tR
            | _ => VUnit
            end) by reflexivity.
          assert (Hsz_vres : val_size vres <= 2 * S0 + 3).
          { unfold vres, res_tm; cbv zeta; rewrite Ecase_bit.
            destruct bit as [| [| | | |] | [| | | |] | |]; simpl in Hbit; try discriminate.
            - cbn [eval_tm scons TmNone TmCons tm_shift tm_ren]; unfold eta_step; cbn [scons].
              unfold new_cur in Hsz_nc; unfold val_cons in Hsz_nc; simpl val_size in *; lia.
            - set (vrb := eval_tm (scons cur eta_step) bp).
              assert (Hwrb : wf_val vrb (parse_res_ty (unfold_mu F)) = true).
              { eapply eval_tm_wf; [exact Hbp |].
                intros [|x] a Ha; simpl in *; [inversion Ha; subst; exact Hcur | exact (Heta_step x a Ha)]. }
              assert (Erb : eval_tm (scons VUnit eta_step) (call_parser 1 bp (tm_shift (TmFst (TmSnd (TmVar 0))))) = vrb)
                by (rewrite eval_call_parser_1; reflexivity).
              cbn [eval_tm scons]; rewrite Erb.
              destruct vrb as [| | | vopt vrem |]; simpl in Hwrb; try discriminate.
              apply andb_true_iff in Hwrb as [Hwopt Hwvrem].
              destruct vopt as [| vu | vv0 | |]; simpl in Hwopt; try discriminate.
              + cbn [eval_tm scons TmNone TmCons tm_shift tm_ren]; unfold eta_step; cbn [scons].
                unfold new_cur in Hsz_nc; unfold val_cons in Hsz_nc; simpl val_size in *; lia.
              + cbn [eval_tm scons].
                set (Gv := unfold_mu F :: TyOne :: G_step).
                set (etav := scons vv0 (scons VUnit eta_step)).
                assert (Hetav : wf_env Gv etav).
                { intros [| [|x]] a Ha; simpl in *;
                    [ inversion Ha; subst; exact Hwopt
                    | inversion Ha; subst; reflexivity
                    | exact (Heta_step x a Ha) ]. }
                assert (Hctx_v : wf_ctx Gv = true) by (unfold Gv; apply wf_ctx_cons; auto; solve_ctx).
                assert (Hn1 : has_type Gv (TmNorm (TmIn F (TmVar 0))) TyN1)
                  by (eapply T_Norm, T_In; [exact Hmu | apply T_Var; [exact Hctx_v | reflexivity]]).
                assert (Hn2 : has_type Gv (TmNorm (TmVar 3)) TyN1)
                  by (eapply T_Norm, T_Var; [exact Hctx_v | reflexivity]).
                pose proof (eval_le_N1_tm_spec Gv _ _ etav Hn1 Hn2 Hetav) as [[Hc1_t _] _].
                pose proof (eval_tm_wf Gv _ _ etav (has_type_le_N1_tm Gv _ _ Hn1 Hn2) Hetav) as Hwc1.
                fold etav.
                destruct (eval_tm etav (le_N1_tm (TmNorm (TmIn F (TmVar 0))) (TmNorm (TmVar 3))))
                  as [| [| | | |] | [| | | |] | |] eqn:Ec1; simpl in Hwc1; try discriminate.
                * unfold etav; cbn [eval_tm scons TmNone TmCons tm_shift tm_ren]; unfold eta_step; cbn [scons].
                  unfold new_cur in Hsz_nc; unfold val_cons in Hsz_nc; simpl val_size in *; lia.
                * pose proof (Hc1_t eq_refl) as Hle1.
                  unfold etav, eta_step, eta0 in Hle1; cbn [eval_tm scons] in Hle1; rewrite !val_size_nat_to_tally in Hle1.
                  assert (Hsz_vmu : val_size (VFold vv0) <= S0) by (unfold S0; lia).
                  set (Gv2 := TyOne :: Gv); set (etav2 := scons VUnit etav).
                  assert (Hctx_v2 : wf_ctx Gv2 = true) by (unfold Gv2; apply wf_ctx_cons; [reflexivity | exact Hctx_v]).
                  assert (Hetav2 : wf_env Gv2 etav2)
                    by (intros [|x] a Ha; simpl in *; [inversion Ha; subst; reflexivity | exact (Hetav x a Ha)]).
                  set (rem_t := TmSnd (tm_shift (call_parser 1 bp (tm_shift (TmFst (TmSnd (TmVar 0))))))).
                  assert (Hrem_t : has_type Gv rem_t TyW2).
                  { unfold rem_t; eapply T_Snd; apply has_type_weaken; [exact Hunf |].
                    apply (has_type_call_parser G_step [TyOne]); [exact Hbp |].
                    apply has_type_weaken; [reflexivity | eapply T_Fst; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]]. }
                  assert (Hn3 : has_type Gv2 (TmNorm (tm_shift rem_t)) TyN1)
                    by (eapply T_Norm; apply has_type_weaken; [reflexivity | exact Hrem_t]).
                  assert (Hn4 : has_type Gv2 (TmNorm (TmVar 4)) TyN1)
                    by (eapply T_Norm, T_Var; [exact Hctx_v2 | reflexivity]).
                  pose proof (eval_le_N1_tm_spec Gv2 _ _ etav2 Hn3 Hn4 Hetav2) as [[Hc2_t _] _].
                  pose proof (eval_tm_wf Gv2 _ _ etav2 (has_type_le_N1_tm Gv2 _ _ Hn3 Hn4) Hetav2) as Hwc2.
                  fold rem_t etav2.
                  destruct (eval_tm etav2 (le_N1_tm (TmNorm (tm_shift rem_t)) (TmNorm (TmVar 4))))
                    as [| [| | | |] | [| | | |] | |] eqn:Ec2; simpl in Hwc2; try discriminate.
                  -- unfold etav2, etav, eta_step; cbn [eval_tm scons TmNone TmCons tm_shift tm_ren];
                       unfold new_cur in Hsz_nc; unfold val_cons in Hsz_nc; simpl val_size in *; lia.
                  -- pose proof (Hc2_t eq_refl) as Hle2.
                     assert (Hsh_ev : forall t0 x0 eta1, eval_tm (scons x0 eta1) (tm_shift t0) = eval_tm eta1 t0)
                       by (intros; unfold tm_shift; rewrite eval_tm_ren; apply eval_tm_ext; intro; reflexivity).
                     assert (Erem2 : eval_tm etav2 (tm_shift rem_t) = vrem)
                       by (unfold etav2, etav, rem_t; rewrite Hsh_ev; cbn [eval_tm]; rewrite Hsh_ev, Erb; reflexivity).
                     cbn [eval_tm] in Hle2; rewrite Erem2 in Hle2;
                       unfold etav2, etav, eta_step, eta0 in Hle2; cbn [eval_tm scons] in Hle2;
                       rewrite !val_size_nat_to_tally in Hle2.
                     assert (Hsz_vrem : val_size vrem <= S0) by (unfold S0; lia).
                     assert (Erem3 : eval_tm (scons VUnit etav2) (tm_shift (tm_shift rem_t)) = vrem)
                       by (unfold etav2; rewrite !Hsh_ev; unfold etav, rem_t; cbn [eval_tm]; rewrite Hsh_ev, Erb; reflexivity).
                     cbn [eval_tm]; rewrite Erem3;
                       unfold etav2, etav; cbn [eval_tm scons TmSome tm_shift tm_ren];
                       simpl val_size in *; lia. }
          (* Furthermore, if [new_cur = val_app (sem_enc u_mu mu) r], [vres = VPair (VInr u_mu) r]! *)
          assert (Hvres_exact : forall u_mu r,
            wf_val u_mu mu = true ->
            wf_val r TyW2 = true ->
            new_cur = val_app (sem_enc u_mu mu) r ->
            vres = VPair (VInr u_mu) r).
          { intros u_mu r Hu_mu Hr Hnc_eq.
            assert (Hsh_ev : forall t0 x0 eta1, eval_tm (scons x0 eta1) (tm_shift t0) = eval_tm eta1 t0)
              by (intros; unfold tm_shift; rewrite eval_tm_ren; apply eval_tm_ext; intro; reflexivity).
            destruct u_mu as [| | | | u0]; simpl in Hu_mu; try discriminate.
            change (wf_val u0 (unfold_mu F) = true) in Hu_mu.
            change (val_cons bit cur = val_cons (VInr VUnit) (val_app (sem_enc u0 (unfold_mu F)) r)) in Hnc_eq.
            unfold val_cons in Hnc_eq; inversion Hnc_eq; subst bit cur.
            unfold vres, res_tm; cbv zeta; rewrite Ecase_bit; cbn [eval_tm scons].
            assert (Erb : eval_tm (scons VUnit eta_step)
                            (call_parser 1 bp (tm_shift (TmFst (TmSnd (TmVar 0))))) =
                          VPair (VInr u0) r).
            { rewrite eval_call_parser_1; unfold eta_step; cbn [eval_tm scons].
              apply Hbp_cur; [exact Hu_mu | exact Hr | apply is_suffix_refl]. }
            rewrite Erb; cbn [eval_tm scons].
            set (Gv := unfold_mu F :: TyOne :: G_step).
            set (etav := scons u0 (scons VUnit eta_step)).
            assert (Hctx_v : wf_ctx Gv = true) by (unfold Gv; apply wf_ctx_cons; auto; solve_ctx).
            assert (Hetav : wf_env Gv etav).
            { intros [| [|x]] a Ha; simpl in *;
                [ inversion Ha; subst; exact Hu_mu
                | inversion Ha; subst; reflexivity
                | exact (Heta_step x a Ha) ]. }
            assert (Hn1 : has_type Gv (TmNorm (TmIn F (TmVar 0))) TyN1)
              by (eapply T_Norm, T_In; [exact Hmu | apply T_Var; [exact Hctx_v | reflexivity]]).
            assert (Hn2 : has_type Gv (TmNorm (TmVar 3)) TyN1)
              by (eapply T_Norm, T_Var; [exact Hctx_v | reflexivity]).
            pose proof (eval_le_N1_tm_spec Gv _ _ etav Hn1 Hn2 Hetav) as [[_ Hc1_r] _].
            assert (Hsz_u : val_size (VFold u0) <= S0).
            { pose proof (val_size_le_sem_enc mu (VFold u0) Hmu Hu_mu) as Hle_enc.
              pose proof (wf_val_sem_enc mu (VFold u0) Hmu Hu_mu) as Hwe.
              pose proof (val_size_TyW2_eq _ Hwe) as Hsz_e.
              assert (Hlen_e : val_list_len (sem_enc (VFold u0) mu) <= L0).
              { pose proof (val_list_len_app (sem_enc (VFold u0) mu) r) as Hla.
                change (val_app (sem_enc (VFold u0) mu) r)
                  with (val_cons (VInr VUnit) (val_app (sem_enc u0 (unfold_mu F)) r)) in Hla.
                fold new_cur in Hla; lia. }
              lia. }
            assert (Ec1 : eval_tm etav (le_N1_tm (TmNorm (TmIn F (TmVar 0))) (TmNorm (TmVar 3))) = VInr VUnit).
            { apply Hc1_r; unfold etav, eta_step, eta0; cbn [eval_tm scons]; rewrite !val_size_nat_to_tally; unfold S0 in Hsz_u; lia. }
            fold etav; rewrite Ec1; cbn [eval_tm scons].
            set (Gv2 := TyOne :: Gv); set (etav2 := scons VUnit etav).
            assert (Hctx_v2 : wf_ctx Gv2 = true) by (unfold Gv2; apply wf_ctx_cons; [reflexivity | exact Hctx_v]).
            assert (Hetav2 : wf_env Gv2 etav2)
              by (intros [|x] a Ha; simpl in *; [inversion Ha; subst; reflexivity | exact (Hetav x a Ha)]).
            set (rem_t := TmSnd (tm_shift (call_parser 1 bp (tm_shift (TmFst (TmSnd (TmVar 0))))))).
            assert (Hrem_t : has_type Gv rem_t TyW2).
            { unfold rem_t; eapply T_Snd; apply has_type_weaken; [exact Hunf |].
              apply (has_type_call_parser G_step [TyOne]); [exact Hbp |].
              apply has_type_weaken; [reflexivity | eapply T_Fst; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]]. }
            assert (Hn3 : has_type Gv2 (TmNorm (tm_shift rem_t)) TyN1)
              by (eapply T_Norm; apply has_type_weaken; [reflexivity | exact Hrem_t]).
            assert (Hn4 : has_type Gv2 (TmNorm (TmVar 4)) TyN1)
              by (eapply T_Norm, T_Var; [exact Hctx_v2 | reflexivity]).
            pose proof (eval_le_N1_tm_spec Gv2 _ _ etav2 Hn3 Hn4 Hetav2) as [[_ Hc2_r] _].
            assert (Erem2 : eval_tm etav2 (tm_shift rem_t) = r)
              by (unfold etav2, etav, rem_t; rewrite Hsh_ev; cbn [eval_tm]; rewrite Hsh_ev, Erb; reflexivity).
            assert (Hsz_r : val_size r <= S0).
            { pose proof (val_size_TyW2_eq r Hr) as Hszr.
              assert (Hlen_r : val_list_len r <= L0).
              { pose proof (val_list_len_app (sem_enc (VFold u0) mu) r) as Hla.
                change (val_app (sem_enc (VFold u0) mu) r)
                  with (val_cons (VInr VUnit) (val_app (sem_enc u0 (unfold_mu F)) r)) in Hla.
                fold new_cur in Hla; lia. }
              lia. }
            assert (Ec2 : eval_tm etav2 (le_N1_tm (TmNorm (tm_shift rem_t)) (TmNorm (TmVar 4))) = VInr VUnit).
            { apply Hc2_r; cbn [eval_tm]; rewrite Erem2; unfold etav2, etav, eta_step, eta0; cbn [eval_tm scons];
                rewrite !val_size_nat_to_tally; unfold S0 in Hsz_r; lia. }
            fold rem_t etav2; rewrite Ec2.
            assert (Erem3 : eval_tm (scons VUnit etav2) (tm_shift (tm_shift rem_t)) = r)
              by (unfold etav2; rewrite !Hsh_ev; unfold etav, rem_t; cbn [eval_tm]; rewrite Hsh_ev, Erb; reflexivity).
            cbn [eval_tm]; rewrite Erem3; unfold etav2, etav; cbn [eval_tm scons TmSome tm_shift tm_ren]; reflexivity. }
          (* Assemble [T_new := val_cons (VPair new_cur vres) T_prev] and close the DP step! *)
          set (T_new := val_cons (VPair new_cur vres) T_prev).
          assert (Hsz_Tnew : val_size T_new <= 3 + val_list_len new_cur * (3 * S0 + 7)).
          { unfold T_new, val_cons; cbn [val_size];
              change (val_list_len new_cur) with (S (val_list_len cur)); lia. }
          assert (Hsz_pair : val_size (VPair new_cur T_new) <= B).
          { cbn [val_size].
            assert (HS0_ge3 : 3 <= S0) by lia.
            assert (HL0_le : L0 <= S0) by lia.
            assert (Hm1 : val_list_len new_cur * (3 * S0 + 7) <= L0 * (3 * S0 + 7))
              by (apply Nat.mul_le_mono_nonneg_r; lia).
            assert (Hm2 : L0 * (3 * S0 + 7) <= S0 * (3 * S0 + 7))
              by (apply Nat.mul_le_mono_nonneg_r; lia).
            assert (Hm3 : S0 * (3 * S0 + 7) = 3 * S0 * S0 + 7 * S0)
              by (rewrite Nat.mul_add_distr_l, Nat.mul_assoc; lia).
            assert (Hm4 : 8 * S0 + 4 <= 9 * S0 * S0)
              by (replace (9 * S0 * S0) with (S0 * (9 * S0)) by lia;
                  transitivity (3 * (9 * S0)); [lia | apply Nat.mul_le_mono_nonneg_r; lia]).
            lia. }
          exists T_new; split; [| split; [| split]].
          * unfold dp_iter, val_cons; rewrite (eval_iter_FList_cons TyTwo _ _ _ bit cur eq_refl Hbit).
            fold dp_iter; rewrite Edp_cur; cbv zeta.
            assert (Hstep : eval_tm (scons (VInr (VPair bit (VPair cur T_prev))) eta0) (list_cata_step dp_nil dp_cons) =
                            eval_tm eta_step dp_cons).
            { unfold list_cata_step; cbn [eval_tm scons]; rewrite eval_tm_ren;
                apply eval_tm_ext; intros [|i]; reflexivity. }
            rewrite Hstep.
            assert (Edp_cons : eval_tm eta_step dp_cons = VPair new_cur T_new) by reflexivity.
            rewrite Edp_cons.
            replace (Nat.leb (val_size (VPair new_cur T_new)) B) with true
              by (symmetry; apply Nat.leb_le; exact Hsz_pair); reflexivity.
          * apply wf_val_cons; [exact Hce | cbn [wf_val entry_ty]; fold new_cur in Hwsuf; rewrite Hwsuf; exact Hwvres | exact HwTp].
          * exact Hsz_Tnew.
          * intros u_mu r Hu_mu Hr Hsuf_nc.
            set (qr := val_app (sem_enc u_mu mu) r).
            unfold T_new; cbn [sem_assoc_lookup val_cons].
            destruct (val_eqb new_cur qr) eqn:Eqr.
            -- apply val_eqb_eq in Eqr; apply Hvres_exact; [exact Hu_mu | exact Hr | exact Eqr].
            -- apply val_eqb_neq in Eqr.
               destruct (is_suffix_cons_inv bit cur qr Hcur Hsuf_nc) as [Heq_bad | Hsuf_cur].
               ++ exfalso; apply Eqr; symmetry; exact Heq_bad.
               ++ apply HTp_spec; assumption. }
    (* Apply [Hdp_inv] to [suf := w0] and perform the final [lookup_table] on [w0]! *)
    destruct (Hdp_inv (val_depth w0) w0 (Nat.le_refl _) Hww0 (is_suffix_refl w0))
      as [T_full [Edp_full [HwTf [_ HTf_spec]]]].
    cbn [popt_dec]; fold F mu p_lookup bp dp_nil dp_bound; fold dp_cons.
    set (dp_final := TmListCata TyTwo (dp_state_ty mu) (TmVar 0) dp_nil dp_cons dp_bound).
    assert (Hdp_t : has_type (TyW2 :: G) dp_final (dp_state_ty mu)).
    { unfold dp_final; eapply has_type_ListCata with (rho_b := TyN1);
        [ reflexivity | exact Hcdp | apply T_Var; [solve_ctx | reflexivity]
        | apply T_Pair; [apply has_type_Nil; solve_ctx | apply has_type_Nil; [exact Hce | solve_ctx]]
        | unfold dp_cons, dp_mu_cons; fold mu res_tm;
          apply T_Pair; [apply has_type_Cons; [eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] | eapply T_Fst; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]] |];
          apply has_type_Cons;
            [ apply T_Pair; [apply has_type_Cons; [eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] | eapply T_Fst; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]] | exact Hres_t]
            | eapply T_Snd; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ]
        | apply T_Mul; [apply has_type_nat_tally; solve_ctx | apply T_Mul; eapply T_Norm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]] ]. }
    fold eta0; rewrite (eval_lookup_table_spec (TyW2 :: G) mu (TmSnd dp_final) (TmVar 0) eta0
                          Hmu (T_Snd _ _ _ _ Hdp_t) (T_Var (TyW2 :: G) 0 TyW2 ltac:(solve_ctx) eq_refl) Heta0).
    assert (Esnd : eval_tm eta0 (TmSnd dp_final) = T_full).
    { unfold dp_final, TmListCata; cbn [eval_tm scons]; change (eta0 0) with w0; fold B dp_iter; rewrite Edp_full; reflexivity. }
    rewrite Esnd; change (eta0 0) with w0; cbn [eval_tm scons]; apply HTf_spec; [exact Hwv | exact Hwrem | apply is_suffix_refl].
Qed.

(** *** Top-Level Typed Decoder [\mathsf{dec}_\tau : \mathsf{W}_2 \to \tau] *)

Definition dec_tm (tau : ty) : tm :=
  TmCase (TmFst (popt_dec tau [] []))
    (def_tm tau)
    (TmVar 0).

Definition dec_ap (tau : ty) (w : tm) : tm :=
  tm_subst0 w (dec_tm tau).

Theorem has_type_dec_tm : forall tau,
  is_closed tau = true ->
  is_inhabited tau = true ->
  has_type [TyW2] (dec_tm tau) tau.
Proof.
  intros tau Htau Hinh; unfold dec_tm.
  pose proof (has_type_popt_dec tau [] [] [] eq_refl Htau eq_refl eq_refl
                ltac:(intros i Hi; simpl in Hi; lia)) as Hp.
  unfold ty_inst in Hp; rewrite (ty_subst_closed tau _ Htau) in Hp.
  apply T_Case with (sigma := TyOne) (tau := tau).
  - eapply T_Fst; exact Hp.
  - destruct (def_tm_typed tau Htau Hinh) as [Hdef _].
    rewrite <- (has_type_ren_id_on_ctx [] (def_tm tau) tau Hdef S ltac:(intros [|x] a Ha; discriminate)).
    eapply has_type_ren; [exact Hdef | reflexivity | intros [|x] a Ha; discriminate].
  - apply T_Var; [apply wf_ctx_cons; [exact Htau | reflexivity] | reflexivity].
Qed.

Lemma has_type_dec_ap : forall G tau w,
  is_closed tau = true ->
  is_inhabited tau = true ->
  has_type G w TyW2 ->
  has_type G (dec_ap tau w) tau.
Proof.
  intros G tau w Htau Hinh Hw; unfold dec_ap.
  eapply has_type_subst0_tm;
    [ apply (closed1_weaken_ctx TyW2 tau (dec_tm tau) G eq_refl (has_type_wf_ctx _ _ _ Hw) (has_type_dec_tm tau Htau Hinh))
    | exact Hw ].
Qed.

Theorem eval_dec_enc_id : forall tau v eta,
  is_closed tau = true ->
  is_inhabited tau = true ->
  wf_val v tau = true ->
  eval_tm (scons (eval_tm (scons v eta) (enc_tm tau)) eta) (dec_tm tau) = v.
Proof.
  intros tau v eta Htau _ Hwv.
  rewrite (eval_enc_tm_eq tau v eta Htau Hwv).
  pose proof (wf_val_sem_enc tau v Htau Hwv) as Hwe.
  rewrite <- (val_app_nil_r TyTwo (sem_enc v tau) eq_refl Hwe).
  unfold dec_tm; cbn [eval_tm].
  pose proof (eval_popt_dec_spec tau [] [] [] eta (val_app (sem_enc v tau) val_nil)
                eq_refl Htau eq_refl eq_refl
                ltac:(intros i Hi; simpl in Hi; lia)
                ltac:(intros [|x] a Ha; discriminate)
                (wf_val_app TyTwo _ _ eq_refl Hwe (wf_val_nil TyTwo eq_refl))
                ltac:(intros i vi rem Hi; simpl in Hi; lia)
                v val_nil) as Ep.
  unfold ty_inst in Ep; rewrite (ty_subst_closed tau _ Htau) in Ep.
  rewrite (Ep Hwv (wf_val_nil TyTwo eq_refl) (is_suffix_refl _)); cbn [eval_tm scons]; reflexivity.
Qed.

(* ========================================================================= *)
(** *** Cobham's Function Algebra on [\mathsf{W}_2] and Theorem 4.5 ([\mathsf{FP}]-Completeness) *)
(* ========================================================================= *)

Fixpoint bits_to_val (bs : list bool) : val :=
  match bs with
  | [] => val_nil
  | false :: bs' => val_cons (VInl VUnit) (bits_to_val bs')
  | true  :: bs' => val_cons (VInr VUnit) (bits_to_val bs')
  end.

Fixpoint val_to_bits (w : val) : list bool :=
  match w with
  | VFold (VInr (VPair (VInl _) tl)) => false :: val_to_bits tl
  | VFold (VInr (VPair (VInr _) tl)) => true  :: val_to_bits tl
  | _ => []
  end.

Lemma wf_val_bits_to_val : forall bs,
  wf_val (bits_to_val bs) TyW2 = true.
Proof.
  induction bs as [|[|] bs IH]; cbn [bits_to_val];
    [ apply (wf_val_nil TyTwo); reflexivity
    | apply (wf_val_cons TyTwo); [reflexivity | reflexivity | exact IH]
    | apply (wf_val_cons TyTwo); [reflexivity | reflexivity | exact IH] ].
Qed.

Lemma val_list_len_bits_to_val : forall bs,
  val_list_len (bits_to_val bs) = length bs.
Proof.
  induction bs as [|[|] bs IH]; simpl; [reflexivity | f_equal; exact IH | f_equal; exact IH].
Qed.

Lemma val_to_bits_of_bits : forall bs,
  val_to_bits (bits_to_val bs) = bs.
Proof.
  induction bs as [|[|] bs IH]; simpl; [reflexivity | f_equal; exact IH | f_equal; exact IH].
Qed.

Lemma bits_to_val_of_wf : forall w,
  wf_val w TyW2 = true ->
  bits_to_val (val_to_bits w) = w.
Proof.
  assert (Hgen : forall n w, val_depth w <= n -> wf_val w TyW2 = true -> bits_to_val (val_to_bits w) = w).
  { induction n as [|n IH]; intros w Hn Hw.
    - destruct w; simpl in Hn; try lia; destruct (wf_val_TyList_inv TyTwo _ eq_refl Hw) as [? | [? [? [? _]]]]; discriminate.
    - destruct (wf_val_TyList_inv TyTwo w eq_refl Hw) as [-> | [d [tl [-> [Hd Htl]]]]]; [reflexivity |].
      assert (Hdtl : val_depth tl <= n) by (unfold val_cons in Hn; cbn [val_depth] in Hn; lia).
      destruct d as [| [| | | |] | [| | | |] | |]; simpl in Hd; try discriminate;
        cbn [val_to_bits val_cons bits_to_val]; f_equal; apply IH; assumption. }
  intros w Hw; exact (Hgen (val_depth w) w (Nat.le_refl _) Hw).
Qed.

Lemma val_app_bits_to_val : forall xs ys,
  val_app (bits_to_val xs) (bits_to_val ys) = bits_to_val (xs ++ ys).
Proof.
  induction xs as [|[|] xs IH]; intro ys; simpl; [reflexivity | f_equal; apply IH | f_equal; apply IH].
Qed.

Lemma eval_Smash_ext_vals : forall u1 v1 eta1 u2 v2 eta2,
  eval_tm eta1 u1 = eval_tm eta2 u2 ->
  eval_tm eta1 v1 = eval_tm eta2 v2 ->
  eval_tm eta1 (TmSmash u1 v1) = eval_tm eta2 (TmSmash u2 v2).
Proof.
  intros u1 v1 eta1 u2 v2 eta2 Hu Hv.
  assert (Hzp : forall w1 e1 w2 e2,
    eval_tm e1 w1 = eval_tm e2 w2 ->
    eval_tm e1 (TmZeroPad w1) = eval_tm e2 (TmZeroPad w2)).
  { intros w1 e1 w2 e2 Hw; unfold TmZeroPad, TmListCata; cbn [eval_tm]; rewrite Hw.
    apply eval_iter_ext; intro z; unfold list_cata_step; destruct z as [| a | [| | | b1 b2 |] | |]; reflexivity. }
  unfold TmSmash, TmListCata; cbn [eval_tm TmCons TmFalse]; rewrite Hu, Hv.
  do 3 f_equal; apply eval_iter_ext; intro z.
  unfold list_cata_step; destruct z as [| a | b | |]; cbn [eval_tm scons]; try reflexivity.
  rewrite !eval_tm_ren; apply eval_App_ext_vals; [| reflexivity].
  apply Hzp; unfold tm_shift; rewrite !eval_tm_ren; exact Hv.
Qed.

Lemma eval_Smash_gen_len : forall G t1 t2 eta,
  has_type G t1 TyW2 ->
  has_type G t2 TyW2 ->
  wf_env G eta ->
  val_list_len (eval_tm eta (TmSmash t1 t2)) =
  S (val_list_len (eval_tm eta t1) * val_list_len (eval_tm eta t2)).
Proof.
  intros G t1 t2 eta Ht1 Ht2 Heta.
  pose proof (eval_tm_wf G t1 TyW2 eta Ht1 Heta) as Hw1.
  pose proof (eval_tm_wf G t2 TyW2 eta Ht2 Heta) as Hw2.
  rewrite (eval_Smash_ext_vals t1 t2 eta (TmVar 1) (TmVar 0) (scons (eval_tm eta t2) (scons (eval_tm eta t1) eta)));
    [apply eval_Smash_len; assumption | reflexivity | reflexivity].
Qed.

Lemma eval_Smash_bits : forall b0 b1 eta,
  eval_tm (scons (bits_to_val b1) (scons (bits_to_val b0) eta)) (TmSmash (TmVar 1) (TmVar 0)) =
  bits_to_val (repeat false (S (length b0 * length b1))).
Proof.
  intros b0 b1 eta.
  assert (Hall_false : forall n w,
    val_depth w <= n ->
    wf_val w TyW2 = true ->
    (forall d, In d (val_to_bits w) -> d = false) ->
    w = bits_to_val (repeat false (val_list_len w))).
  { induction n as [|n IH]; intros w Hn Hw Hall.
    - destruct w; simpl in Hn; try lia; destruct (wf_val_TyList_inv TyTwo _ eq_refl Hw) as [? | [? [? [? _]]]]; discriminate.
    - destruct (wf_val_TyList_inv TyTwo w eq_refl Hw) as [-> | [d [tl [-> [Hd Htl]]]]]; [reflexivity |].
      assert (Hdtl : val_depth tl <= n) by (unfold val_cons in Hn; cbn [val_depth] in Hn; lia).
      destruct d as [| [| | | |] | [| | | |] | |]; simpl in Hd; try discriminate.
      + cbn [val_list_len val_cons repeat bits_to_val]; f_equal.
        apply (IH tl Hdtl Htl); intros d0 Hd0; apply Hall; right; exact Hd0.
      + exfalso; pose proof (Hall true (or_introl eq_refl)); discriminate. }
  assert (Hzp_false : forall bs eta',
    eval_tm (scons (bits_to_val bs) eta') (TmZeroPad (TmVar 0)) =
    bits_to_val (repeat false (length bs))).
  { intros bs eta'.
    pose proof (wf_val_bits_to_val bs) as Hwbs.
    destruct (eval_ZeroPad_wf_len (bits_to_val bs) eta' Hwbs) as [Hwzp Hlenzp].
    rewrite val_list_len_bits_to_val in Hlenzp; rewrite <- Hlenzp.
    apply (Hall_false (val_depth (eval_tm (scons (bits_to_val bs) eta') (TmZeroPad (TmVar 0)))) _ (Nat.le_refl _) Hwzp).
    unfold TmZeroPad, TmListCata; cbn [eval_tm scons].
    set (B := val_size (bits_to_val bs)).
    assert (Hbtv_cons : forall y ys,
      bits_to_val (y :: ys) = val_cons (if y then VInr VUnit else VInl VUnit) (bits_to_val ys))
      by (intros [|] ?; reflexivity).
    assert (Hg : forall ys, length ys <= length bs ->
      forall d, In d (val_to_bits (eval_iter (FList TyTwo) B (default_val TyW2)
                        (fun z => eval_tm (scons z (scons (bits_to_val bs) eta'))
                          (list_cata_step (TmNil TyTwo) (TmCons TyTwo TmFalse (TmSnd (TmVar 0)))))
                        (bits_to_val ys))) -> d = false).
    { induction ys as [|y ys IH]; intros Hlys d Hd.
      - cbn [bits_to_val] in Hd; unfold val_nil in Hd; rewrite eval_iter_FList_nil in Hd; cbv zeta in Hd;
          cbn [eval_tm list_cata_step tm_shift tm_ren up_ren scons TmNil] in Hd.
        destruct (Nat.leb _ B); simpl in Hd; contradiction.
      - rewrite Hbtv_cons in Hd; unfold val_cons in Hd.
        rewrite (eval_iter_FList_cons TyTwo _ _ _ (if y then VInr VUnit else VInl VUnit) (bits_to_val ys) eq_refl
                   ltac:(destruct y; reflexivity)) in Hd; cbv zeta in Hd.
        cbn [eval_tm list_cata_step tm_shift tm_ren up_ren scons TmCons TmFalse] in Hd.
        destruct (Nat.leb _ B); [| simpl in Hd; contradiction].
        simpl in Hd; destruct Hd as [<- | Hd]; [reflexivity | apply IH; [simpl in Hlys; lia | exact Hd]]. }
    apply Hg; lia. }
  assert (Hbtv_cons : forall y ys,
    bits_to_val (y :: ys) = val_cons (if y then VInr VUnit else VInl VUnit) (bits_to_val ys))
    by (intros [|] ?; reflexivity).
  pose proof (wf_val_bits_to_val b0) as Hwb0.
  pose proof (wf_val_bits_to_val b1) as Hwb1.
  set (eta2 := scons (bits_to_val b1) (scons (bits_to_val b0) eta)).
  assert (Heta2 : wf_env [TyW2; TyW2] eta2)
    by (intros [| [| [|i]]] a Ha; simpl in *; try (inversion Ha; subst; assumption); discriminate).
  pose proof (eval_tm_wf [TyW2; TyW2] _ _ eta2
                (has_type_Smash [TyW2; TyW2] (TmVar 1) (TmVar 0)
                   (T_Var [TyW2; TyW2] 1 TyW2 eq_refl eq_refl)
                   (T_Var [TyW2; TyW2] 0 TyW2 eq_refl eq_refl)) Heta2) as Hw_sm.
  pose proof (eval_Smash_len (bits_to_val b0) (bits_to_val b1) eta Hwb0 Hwb1) as Hlen_sm.
  rewrite !val_list_len_bits_to_val in Hlen_sm.
  fold eta2 in Hlen_sm; rewrite <- Hlen_sm.
  apply (Hall_false (val_depth (eval_tm eta2 (TmSmash (TmVar 1) (TmVar 0)))) _ (Nat.le_refl _) Hw_sm).
  unfold TmSmash, TmListCata; cbn [eval_tm scons TmCons TmFalse].
  intros d [<- | Hd]; [reflexivity |].
  set (B := val_size (nat_to_tally (tally_to_nat (nat_to_tally (val_size (eta2 1))) *
                                    tally_to_nat (nat_to_tally (val_size (eta2 0)))))).
  assert (Hbits_app : forall u v d0,
    wf_val u TyW2 = true -> wf_val v TyW2 = true ->
    In d0 (val_to_bits (val_app u v)) -> In d0 (val_to_bits u) \/ In d0 (val_to_bits v)).
  { intros u v d0 Hu Hv.
    rewrite <- (bits_to_val_of_wf u Hu), <- (bits_to_val_of_wf v Hv), val_app_bits_to_val, !val_to_bits_of_bits.
    apply in_app_or. }
  assert (Hg_wf : forall ys,
    wf_val (eval_iter (FList TyTwo) B (default_val TyW2)
              (fun z => eval_tm (scons z eta2)
                (list_cata_step (TmNil TyTwo)
                  (TmApp TyTwo (TmZeroPad (tm_shift (TmVar 0))) (TmSnd (TmVar 0)))))
              (bits_to_val ys)) TyW2 = true).
  { induction ys as [|y0 ys0 IH0].
    - cbn [bits_to_val]; unfold val_nil; rewrite eval_iter_FList_nil; cbv zeta;
        cbn [eval_tm list_cata_step tm_shift tm_ren up_ren scons TmNil];
        destruct (Nat.leb _ B); reflexivity.
    - rewrite Hbtv_cons; unfold val_cons;
        rewrite (eval_iter_FList_cons TyTwo _ _ _ (if y0 then VInr VUnit else VInl VUnit) (bits_to_val ys0) eq_refl
                   ltac:(destruct y0; reflexivity)); cbv zeta.
      destruct (Nat.leb _ B); [| reflexivity].
      assert (Hstep_t : has_type (TySum TyOne (TyProd TyTwo TyW2) :: [TyW2; TyW2])
                          (list_cata_step (TmNil TyTwo)
                            (TmApp TyTwo (TmZeroPad (tm_shift (TmVar 0))) (TmSnd (TmVar 0)))) TyW2).
      { apply (has_type_list_cata_step [TyW2; TyW2] TyTwo TyW2);
          [ reflexivity | reflexivity | apply has_type_Nil; reflexivity
          | apply has_type_App;
              [ reflexivity
              | apply has_type_ZeroPad; apply T_Var; [solve_ctx | reflexivity]
              | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ] ]. }
      eapply eval_tm_wf; [exact Hstep_t |].
      intros [|x] a Ha; cbn [nth_error] in Ha;
        [ inversion Ha; subst; cbn [scons wf_val]; destruct y0; exact IH0
        | exact (Heta2 x a Ha) ]. }
  assert (Hg : forall ys,
    forall d0, In d0 (val_to_bits (eval_iter (FList TyTwo) B (default_val TyW2)
                        (fun z => eval_tm (scons z eta2)
                          (list_cata_step (TmNil TyTwo)
                            (TmApp TyTwo (TmZeroPad (tm_shift (TmVar 0))) (TmSnd (TmVar 0)))))
                        (bits_to_val ys))) -> d0 = false).
  { induction ys as [|y ys IH]; intros d0 Hd0.
    - cbn [bits_to_val] in Hd0; unfold val_nil in Hd0; rewrite eval_iter_FList_nil in Hd0; cbv zeta in Hd0;
        cbn [eval_tm list_cata_step tm_shift tm_ren up_ren scons TmNil] in Hd0.
      destruct (Nat.leb _ B); simpl in Hd0; contradiction.
    - rewrite Hbtv_cons in Hd0; unfold val_cons in Hd0.
      rewrite (eval_iter_FList_cons TyTwo _ _ _ (if y then VInr VUnit else VInl VUnit) (bits_to_val ys) eq_refl
                 ltac:(destruct y; reflexivity)) in Hd0; cbv zeta in Hd0.
      pose proof (Hg_wf ys) as Hwrt.
      set (rt := eval_iter (FList TyTwo) B (default_val TyW2)
                   (fun z => eval_tm (scons z eta2)
                     (list_cata_step (TmNil TyTwo)
                       (TmApp TyTwo (TmZeroPad (tm_shift (TmVar 0))) (TmSnd (TmVar 0)))))
                   (bits_to_val ys)) in *.
      assert (Hstep : eval_tm (scons (VInr (VPair (if y then VInr VUnit else VInl VUnit) rt)) eta2)
                        (list_cata_step (TmNil TyTwo) (TmApp TyTwo (TmZeroPad (tm_shift (TmVar 0))) (TmSnd (TmVar 0)))) =
                      val_app (bits_to_val (repeat false (length b1))) rt).
      { unfold list_cata_step; cbn [eval_tm scons]; rewrite eval_tm_ren;
          set (eta3 := scons (VPair (if y then VInr VUnit else VInl VUnit) rt) eta2).
        transitivity (eval_tm eta3 (TmApp TyTwo (TmZeroPad (TmVar 1)) (TmSnd (TmVar 0)))).
        - apply eval_tm_ext; intros [|i]; reflexivity.
        - assert (Heta3 : wf_env (TyProd TyTwo TyW2 :: [TyW2; TyW2]) eta3)
            by (intros [|x] a Ha; cbn [nth_error] in Ha;
                  [inversion Ha; subst; cbn [eta3 scons wf_val]; destruct y; exact Hwrt | exact (Heta2 x a Ha)]).
          rewrite (eval_App_val_app TyTwo (TyProd TyTwo TyW2 :: [TyW2; TyW2]) _ _ eta3 eq_refl
                     (has_type_ZeroPad _ _ (T_Var (TyProd TyTwo TyW2 :: [TyW2; TyW2]) 1 TyW2 eq_refl eq_refl))
                     (T_Snd _ _ TyTwo TyW2 (T_Var (TyProd TyTwo TyW2 :: [TyW2; TyW2]) 0 _ eq_refl eq_refl)) Heta3).
          cbn [eval_tm scons]; f_equal.
          transitivity (eval_tm (scons (bits_to_val b1) eta2) (TmZeroPad (TmVar 0))).
          + unfold TmZeroPad, TmListCata; cbn [eval_tm eta3 eta2 scons].
            apply eval_iter_ext; intro z; unfold list_cata_step; destruct z as [| ? | [| | | ? ? |] | |]; reflexivity.
          + apply Hzp_false. }
      rewrite Hstep in Hd0.
      destruct (Nat.leb _ B); [| simpl in Hd0; contradiction].
      destruct (Hbits_app _ _ d0 (wf_val_bits_to_val _) Hwrt Hd0) as [Hl | Hr].
      + rewrite val_to_bits_of_bits in Hl; apply repeat_spec in Hl; exact Hl.
      + apply IH; exact Hr. }
  exact (Hg b0 d Hd).
Qed.

(** Syntax of Cobham's function algebra on binary words [(list bool)^k -> list bool]. *)
Inductive cobham_fn : Type :=
| CB_Nil   : cobham_fn
| CB_Cons  : bool -> cobham_fn
| CB_Proj  : nat -> cobham_fn
| CB_Smash : cobham_fn
| CB_Comp  : cobham_fn -> list cobham_fn -> cobham_fn
| CB_LRN   : cobham_fn -> cobham_fn -> cobham_fn -> cobham_fn -> cobham_fn.

Lemma cobham_fn_ind_full :
  forall (P : cobham_fn -> Prop),
    P CB_Nil ->
    (forall b, P (CB_Cons b)) ->
    (forall i, P (CB_Proj i)) ->
    P CB_Smash ->
    (forall h gs, P h -> Forall P gs -> P (CB_Comp h gs)) ->
    (forall g h0 h1 b, P g -> P h0 -> P h1 -> P b -> P (CB_LRN g h0 h1 b)) ->
    forall c, P c.
Proof.
  intros P Hnil Hcons Hproj Hsmash Hcomp Hlrn.
  fix IH 1.
  intro c; destruct c as [| b | i | | h gs | g h0 h1 b].
  - exact Hnil.
  - apply Hcons.
  - apply Hproj.
  - exact Hsmash.
  - apply Hcomp; [apply IH |].
    induction gs as [|g0 gs' IHgs]; constructor; [apply IH | exact IHgs].
  - apply Hlrn; apply IH.
Qed.

Fixpoint eval_cobham (c : cobham_fn) (xs : list (list bool)) {struct c} : list bool :=
  match c with
  | CB_Nil => []
  | CB_Cons b => b :: nth 0 xs []
  | CB_Proj i => nth i xs []
  | CB_Smash => repeat false (S (length (nth 0 xs []) * length (nth 1 xs [])))
  | CB_Comp h gs =>
      let fix eval_list (l : list cobham_fn) : list (list bool) :=
        match l with
        | [] => []
        | g :: l' => eval_cobham g xs :: eval_list l'
        end
      in
      eval_cobham h (eval_list gs)
  | CB_LRN g h0 h1 _ =>
      let fix eval_lrn (w : list bool) (ys : list (list bool)) {struct w} : list bool :=
        match w with
        | [] => eval_cobham g ys
        | false :: w' => eval_cobham h0 (w' :: eval_lrn w' ys :: ys)
        | true  :: w' => eval_cobham h1 (w' :: eval_lrn w' ys :: ys)
        end
      in
      eval_lrn (nth 0 xs []) (tl xs)
  end.

Lemma eval_cobham_Comp : forall h gs xs,
  eval_cobham (CB_Comp h gs) xs = eval_cobham h (map (fun g => eval_cobham g xs) gs).
Proof. reflexivity. Qed.

Lemma eval_cobham_LRN_nil : forall g h0 h1 b ys,
  eval_cobham (CB_LRN g h0 h1 b) ([] :: ys) = eval_cobham g ys.
Proof. reflexivity. Qed.

Lemma eval_cobham_LRN_false : forall g h0 h1 b w ys,
  eval_cobham (CB_LRN g h0 h1 b) ((false :: w) :: ys) =
  eval_cobham h0 (w :: eval_cobham (CB_LRN g h0 h1 b) (w :: ys) :: ys).
Proof. reflexivity. Qed.

Lemma eval_cobham_LRN_true : forall g h0 h1 b w ys,
  eval_cobham (CB_LRN g h0 h1 b) ((true :: w) :: ys) =
  eval_cobham h1 (w :: eval_cobham (CB_LRN g h0 h1 b) (w :: ys) :: ys).
Proof. reflexivity. Qed.

(** Arity and Cobham pointwise LRN length-bound validity. *)
Inductive cobham_valid : nat -> cobham_fn -> Prop :=
| CV_Nil : cobham_valid 0 CB_Nil
| CV_Cons : forall b, cobham_valid 1 (CB_Cons b)
| CV_Proj : forall k i, i < k -> cobham_valid k (CB_Proj i)
| CV_Smash : cobham_valid 2 CB_Smash
| CV_Comp : forall m k h gs,
    cobham_valid m h ->
    length gs = m ->
    Forall (cobham_valid k) gs ->
    cobham_valid k (CB_Comp h gs)
| CV_LRN : forall k g h0 h1 b,
    cobham_valid k g ->
    cobham_valid (S (S k)) h0 ->
    cobham_valid (S (S k)) h1 ->
    cobham_valid (S k) b ->
    (forall w ys, length ys = k ->
       length (eval_cobham (CB_LRN g h0 h1 b) (w :: ys)) <=
       length (eval_cobham b (w :: ys))) ->
    cobham_valid (S k) (CB_LRN g h0 h1 b).

Lemma cobham_valid_ind_full :
  forall (P : nat -> cobham_fn -> Prop),
    P 0 CB_Nil ->
    (forall b, P 1 (CB_Cons b)) ->
    (forall k i, i < k -> P k (CB_Proj i)) ->
    P 2 CB_Smash ->
    (forall m k h gs,
       cobham_valid m h -> P m h ->
       length gs = m ->
       Forall (cobham_valid k) gs ->
       Forall (P k) gs ->
       P k (CB_Comp h gs)) ->
    (forall k g h0 h1 b,
       cobham_valid k g -> P k g ->
       cobham_valid (S (S k)) h0 -> P (S (S k)) h0 ->
       cobham_valid (S (S k)) h1 -> P (S (S k)) h1 ->
       cobham_valid (S k) b -> P (S k) b ->
       (forall w ys, length ys = k ->
          length (eval_cobham (CB_LRN g h0 h1 b) (w :: ys)) <=
          length (eval_cobham b (w :: ys))) ->
       P (S k) (CB_LRN g h0 h1 b)) ->
    forall k c, cobham_valid k c -> P k c.
Proof.
  intros P Hnil Hcons Hproj Hsmash Hcomp Hlrn.
  assert (Hgen : forall c k, cobham_valid k c -> P k c).
  { intro c; pattern c; apply cobham_fn_ind_full.
    - intros k H; inversion H; subst; exact Hnil.
    - intros b k H; inversion H; subst; apply Hcons.
    - intros i k H; inversion H; subst; apply Hproj; assumption.
    - intros k H; inversion H; subst; exact Hsmash.
    - intros h gs IHh IHgs k H; inversion H; subst.
      eapply Hcomp; [eassumption | apply IHh; eassumption | reflexivity | eassumption |].
      rewrite Forall_forall in *; intros g0 Hg0; apply (IHgs g0 Hg0); auto.
    - intros g h0 h1 b IHg IH0 IH1 IHb k H; inversion H; subst.
      apply Hlrn; auto. }
  intros k c H; exact (Hgen c k H).
Qed.

Definition list_tm_subst (ts : list tm) (i : nat) : tm :=
  nth i ts (TmNil TyTwo).

(** Syntactic length-monotone majorant [\mathsf{cobham\_maj}] for Cobham's pointwise LRN bound. *)
Fixpoint cobham_maj (c : cobham_fn) : tm :=
  match c with
  | CB_Nil => TmNil TyTwo
  | CB_Cons _ => TmCons TyTwo TmFalse (TmVar 0)
  | CB_Proj i => TmVar i
  | CB_Smash => TmSmash (TmVar 0) (TmVar 1)
  | CB_Comp h gs => tm_subst (list_tm_subst (map cobham_maj gs)) (cobham_maj h)
  | CB_LRN _ _ _ b => cobham_maj b
  end.

Lemma wf_ctx_repeat_W2 : forall k,
  wf_ctx (repeat TyW2 k) = true.
Proof.
  induction k as [|k IH]; simpl; [reflexivity | exact IH].
Qed.

Lemma has_type_cobham_maj : forall k c,
  cobham_valid k c ->
  has_type (repeat TyW2 k) (cobham_maj c) TyW2.
Proof.
  apply cobham_valid_ind_full.
  - cbn [cobham_maj]; apply has_type_Nil; reflexivity.
  - intro b; cbn [cobham_maj repeat]; apply has_type_Cons;
      [apply has_type_False; reflexivity | apply T_Var; reflexivity].
  - intros k i Hi; cbn [cobham_maj]; apply T_Var;
      [apply wf_ctx_repeat_W2 | apply nth_error_repeat_W2; exact Hi].
  - cbn [cobham_maj repeat]; apply has_type_Smash; apply T_Var; reflexivity.
  - intros m k h gs _ IHh Hlen _ IHgs; cbn [cobham_maj].
    eapply has_type_subst; [exact IHh | apply wf_ctx_repeat_W2 |].
    intros i a Ha.
    assert (Him : i < m) by (rewrite <- (repeat_length TyW2 m); apply nth_error_Some; congruence).
    rewrite (nth_error_repeat_W2 m i Him) in Ha; inversion Ha; subst a.
    unfold list_tm_subst.
    rewrite <- Hlen in Him.
    rewrite (map_nth_lt_local _ _ cobham_maj gs CB_Nil (TmNil TyTwo) i Him).
    rewrite Forall_forall in IHgs; apply IHgs, nth_In; exact Him.
  - intros k g h0 h1 b _ _ _ _ _ _ _ IHb _; cbn [cobham_maj]; exact IHb.
Qed.

Definition bits_env (xs : list (list bool)) (i : nat) : val :=
  bits_to_val (nth i xs []).

Lemma wf_env_bits_env : forall k xs,
  wf_env (repeat TyW2 k) (bits_env xs).
Proof.
  intros k xs i a Ha.
  assert (Hik : i < k) by (rewrite <- (repeat_length TyW2 k); apply nth_error_Some; congruence).
  rewrite (nth_error_repeat_W2 k i Hik) in Ha; inversion Ha; subst a.
  apply wf_val_bits_to_val.
Qed.

Lemma cobham_maj_mono : forall k c,
  cobham_valid k c ->
  forall eta1 eta2,
    wf_env (repeat TyW2 k) eta1 ->
    wf_env (repeat TyW2 k) eta2 ->
    (forall i, i < k -> val_list_len (eta1 i) <= val_list_len (eta2 i)) ->
    val_list_len (eval_tm eta1 (cobham_maj c)) <= val_list_len (eval_tm eta2 (cobham_maj c)).
Proof.
  intros k c Hvc; pattern k, c; revert k c Hvc; apply cobham_valid_ind_full.
  - intros; cbn [cobham_maj eval_tm TmNil val_list_len]; lia.
  - intros b eta1 eta2 _ _ Hle; cbn [cobham_maj eval_tm TmCons TmFalse val_list_len];
      pose proof (Hle 0 ltac:(lia)); lia.
  - intros k i Hi eta1 eta2 _ _ Hle; cbn [cobham_maj eval_tm]; apply Hle; exact Hi.
  - intros eta1 eta2 He1 He2 Hle; cbn [cobham_maj].
    rewrite (eval_Smash_gen_len (repeat TyW2 2) (TmVar 0) (TmVar 1) eta1
               (T_Var [TyW2; TyW2] 0 TyW2 eq_refl eq_refl) (T_Var [TyW2; TyW2] 1 TyW2 eq_refl eq_refl) He1).
    rewrite (eval_Smash_gen_len (repeat TyW2 2) (TmVar 0) (TmVar 1) eta2
               (T_Var [TyW2; TyW2] 0 TyW2 eq_refl eq_refl) (T_Var [TyW2; TyW2] 1 TyW2 eq_refl eq_refl) He2).
    cbn [eval_tm]; pose proof (Hle 0 ltac:(lia)); pose proof (Hle 1 ltac:(lia)).
    apply le_n_S, Nat.mul_le_mono; assumption.
  - intros m k h gs Hvh IHh Hlen Hvgs IHgs eta1 eta2 He1 He2 Hle; cbn [cobham_maj].
    rewrite !eval_tm_subst.
    apply IHh.
    + intros j a Ha.
      assert (Hjm : j < m) by (rewrite <- (repeat_length TyW2 m); apply nth_error_Some; congruence).
      rewrite (nth_error_repeat_W2 m j Hjm) in Ha; inversion Ha; subst a.
      unfold list_tm_subst; rewrite <- Hlen in Hjm.
      rewrite (map_nth_lt_local _ _ cobham_maj gs CB_Nil (TmNil TyTwo) j Hjm).
      eapply eval_tm_wf; [apply has_type_cobham_maj; rewrite Forall_forall in Hvgs; apply Hvgs, nth_In; exact Hjm | exact He1].
    + intros j a Ha.
      assert (Hjm : j < m) by (rewrite <- (repeat_length TyW2 m); apply nth_error_Some; congruence).
      rewrite (nth_error_repeat_W2 m j Hjm) in Ha; inversion Ha; subst a.
      unfold list_tm_subst; rewrite <- Hlen in Hjm.
      rewrite (map_nth_lt_local _ _ cobham_maj gs CB_Nil (TmNil TyTwo) j Hjm).
      eapply eval_tm_wf; [apply has_type_cobham_maj; rewrite Forall_forall in Hvgs; apply Hvgs, nth_In; exact Hjm | exact He2].
    + intros j Hjm; unfold list_tm_subst; rewrite <- Hlen in Hjm.
      rewrite (map_nth_lt_local _ _ cobham_maj gs CB_Nil (TmNil TyTwo) j Hjm).
      rewrite Forall_forall in IHgs; apply (IHgs (nth j gs CB_Nil) (nth_In gs CB_Nil Hjm)); assumption.
  - intros k g h0 h1 b _ _ _ _ _ _ _ IHb _; cbn [cobham_maj]; exact IHb.
Qed.

Lemma cobham_maj_ge : forall k c,
  cobham_valid k c ->
  forall xs, length xs = k ->
    length (eval_cobham c xs) <= val_list_len (eval_tm (bits_env xs) (cobham_maj c)).
Proof.
  intros k c Hvc; pattern k, c; revert k c Hvc; apply cobham_valid_ind_full.
  - intros; cbn [eval_cobham length]; lia.
  - intros b xs Hxs; cbn [eval_cobham cobham_maj eval_tm TmCons TmFalse val_list_len length];
      unfold bits_env; rewrite val_list_len_bits_to_val; lia.
  - intros k i Hi xs Hxs; cbn [eval_cobham cobham_maj eval_tm];
      unfold bits_env; rewrite val_list_len_bits_to_val; lia.
  - intros xs Hxs; cbn [eval_cobham cobham_maj].
    rewrite repeat_length.
    rewrite (eval_Smash_gen_len (repeat TyW2 2) (TmVar 0) (TmVar 1) (bits_env xs)
               (T_Var [TyW2; TyW2] 0 TyW2 eq_refl eq_refl) (T_Var [TyW2; TyW2] 1 TyW2 eq_refl eq_refl)
               (wf_env_bits_env 2 xs)).
    cbn [eval_tm]; unfold bits_env; rewrite !val_list_len_bits_to_val; lia.
  - intros m k h gs Hvh IHh Hlen Hvgs IHgs xs Hxs.
    rewrite eval_cobham_Comp; cbn [cobham_maj]; rewrite eval_tm_subst.
    set (ys := map (fun g => eval_cobham g xs) gs).
    assert (Hlys : length ys = m) by (unfold ys; rewrite map_length; exact Hlen).
    etransitivity; [apply (IHh ys Hlys) |].
    apply (cobham_maj_mono m h Hvh (bits_env ys) _ (wf_env_bits_env m ys)).
    + intros j a Ha.
      assert (Hjm : j < m) by (rewrite <- (repeat_length TyW2 m); apply nth_error_Some; congruence).
      rewrite (nth_error_repeat_W2 m j Hjm) in Ha; inversion Ha; subst a.
      unfold list_tm_subst; rewrite <- Hlen in Hjm.
      rewrite (map_nth_lt_local _ _ cobham_maj gs CB_Nil (TmNil TyTwo) j Hjm).
      eapply eval_tm_wf;
        [ apply has_type_cobham_maj; rewrite Forall_forall in Hvgs; apply Hvgs, nth_In; exact Hjm
        | apply wf_env_bits_env ].
    + intros j Hjm; unfold bits_env at 1; rewrite val_list_len_bits_to_val.
      unfold ys, list_tm_subst; rewrite <- Hlen in Hjm.
      rewrite (map_nth_lt_local _ _ (fun g => eval_cobham g xs) gs CB_Nil [] j Hjm).
      rewrite (map_nth_lt_local _ _ cobham_maj gs CB_Nil (TmNil TyTwo) j Hjm).
      rewrite Forall_forall in IHgs; apply (IHgs (nth j gs CB_Nil) (nth_In gs CB_Nil Hjm) xs Hxs).
  - intros k g h0 h1 b _ _ _ _ _ _ _ IHb Hbound [|w ys] Hxs; [simpl in Hxs; discriminate |].
    simpl in Hxs; assert (Hlys : length ys = k) by lia.
    cbn [cobham_maj]; etransitivity; [apply (Hbound w ys Hlys) | apply (IHb (w :: ys) ltac:(simpl; lia))].
Qed.

(** Compiler [\mathsf{cobham\_to\_tm}] from Cobham's algebra into [\mu\mathsf{PV}]-terms over [\mathsf{W}_2]. *)
Fixpoint cobham_to_tm (c : cobham_fn) : tm :=
  match c with
  | CB_Nil => TmNil TyTwo
  | CB_Cons false => TmCons TyTwo TmFalse (TmVar 0)
  | CB_Cons true  => TmCons TyTwo TmTrue  (TmVar 0)
  | CB_Proj i => TmVar i
  | CB_Smash => TmSmash (TmVar 0) (TmVar 1)
  | CB_Comp h gs => tm_subst (list_tm_subst (map cobham_to_tm gs)) (cobham_to_tm h)
  | CB_LRN g h0 h1 b =>
      let t_g := tm_ren S (cobham_to_tm g) in
      let sub_lrn :=
        scons (TmFst (TmSnd (TmVar 1)))
          (scons (TmSnd (TmSnd (TmVar 1)))
            (fun j => TmVar (3 + j)))
      in
      let t_h0 := tm_subst sub_lrn (cobham_to_tm h0) in
      let t_h1 := tm_subst sub_lrn (cobham_to_tm h1) in
      let lrn_nil := TmPair (TmNil TyTwo) t_g in
      let lrn_cons :=
        TmPair
          (TmCons TyTwo (TmFst (TmVar 0)) (TmFst (TmSnd (TmVar 0))))
          (TmCase (TmFst (TmVar 0)) t_h0 t_h1)
      in
      let lrn_bound := TmPair (TmVar 0) (cobham_maj b) in
      TmSnd (TmListCata TyTwo (TyProd TyW2 TyW2) (TmVar 0) lrn_nil lrn_cons lrn_bound)
  end.

Theorem cobham_to_tm_typed : forall k c,
  cobham_valid k c ->
  has_type (repeat TyW2 k) (cobham_to_tm c) TyW2.
Proof.
  apply cobham_valid_ind_full.
  - cbn [cobham_to_tm]; apply has_type_Nil; reflexivity.
  - intros [|]; cbn [cobham_to_tm repeat];
      [ apply has_type_Cons; [apply has_type_True; reflexivity | apply T_Var; reflexivity]
      | apply has_type_Cons; [apply has_type_False; reflexivity | apply T_Var; reflexivity] ].
  - intros k i Hi; cbn [cobham_to_tm]; apply T_Var;
      [apply wf_ctx_repeat_W2 | apply nth_error_repeat_W2; exact Hi].
  - cbn [cobham_to_tm repeat]; apply has_type_Smash; apply T_Var; reflexivity.
  - intros m k h gs _ IHh Hlen _ IHgs; cbn [cobham_to_tm].
    eapply has_type_subst; [exact IHh | apply wf_ctx_repeat_W2 |].
    intros i a Ha.
    assert (Him : i < m) by (rewrite <- (repeat_length TyW2 m); apply nth_error_Some; congruence).
    rewrite (nth_error_repeat_W2 m i Him) in Ha; inversion Ha; subst a.
    unfold list_tm_subst; rewrite <- Hlen in Him.
    rewrite (map_nth_lt_local _ _ cobham_to_tm gs CB_Nil (TmNil TyTwo) i Him).
    rewrite Forall_forall in IHgs; apply IHgs, nth_In; exact Him.
  - intros k g h0 h1 b _ IHg _ IH0 _ IH1 Hvb _ _; cbn [cobham_to_tm]; cbv zeta.
    set (G := repeat TyW2 (S k)).
    assert (Hctx : wf_ctx G = true) by apply wf_ctx_repeat_W2.
    eapply T_Snd.
    eapply has_type_ListCata with (rho_b := TyProd TyW2 TyW2);
      [ reflexivity | reflexivity | apply T_Var; [exact Hctx | reflexivity] | | |].
    + apply T_Pair;
        [ apply has_type_Nil; [reflexivity | exact Hctx]
        | eapply has_type_ren; [exact IHg | exact Hctx | intros j a Ha; exact Ha] ].
    + set (G1 := TyProd TyTwo (TyProd TyW2 TyW2) :: G).
      assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      apply T_Pair.
      * apply has_type_Cons;
          [ eapply T_Fst; apply T_Var; [exact Hctx1 | reflexivity]
          | eapply T_Fst; eapply T_Snd; apply T_Var; [exact Hctx1 | reflexivity] ].
      * set (G2 := TyOne :: G1).
        assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx1]).
        assert (Hsub : forall j a,
          nth_error (repeat TyW2 (S (S k))) j = Some a ->
          has_type G2
            (scons (TmFst (TmSnd (TmVar 1)))
              (scons (TmSnd (TmSnd (TmVar 1))) (fun m => TmVar (3 + m))) j) a).
        { intros [| [|j]] a Ha; cbn [nth_error repeat scons] in *.
          - inversion Ha; subst; eapply T_Fst; eapply T_Snd; apply T_Var; [exact Hctx2 | reflexivity].
          - inversion Ha; subst; eapply T_Snd; eapply T_Snd; apply T_Var; [exact Hctx2 | reflexivity].
          - assert (Hjk : j < k) by (rewrite <- (repeat_length TyW2 k); apply nth_error_Some; congruence).
            rewrite (nth_error_repeat_W2 k j Hjk) in Ha; inversion Ha; subst a.
            apply T_Var; [exact Hctx2 | cbn [G2 G1 G nth_error repeat]; apply nth_error_repeat_W2; exact Hjk]. }
        apply T_Case with (sigma := TyOne) (tau := TyOne).
        -- eapply T_Fst; apply T_Var; [exact Hctx1 | reflexivity].
        -- eapply has_type_subst; [exact IH0 | exact Hctx2 | exact Hsub].
        -- eapply has_type_subst; [exact IH1 | exact Hctx2 | exact Hsub].
    + apply T_Pair; [apply T_Var; [exact Hctx | reflexivity] | apply has_type_cobham_maj; exact Hvb].
Qed.

Theorem cobham_to_tm_correct : forall k c,
  cobham_valid k c ->
  forall xs eta,
    length xs = k ->
    (forall i, i < k -> eta i = bits_to_val (nth i xs [])) ->
    eval_tm eta (cobham_to_tm c) = bits_to_val (eval_cobham c xs).
Proof.
  intros k c Hvc; pattern k, c; revert k c Hvc; apply cobham_valid_ind_full.
  - intros xs eta _ _; reflexivity.
  - intros [|] xs eta Hxs Heta;
      cbn [cobham_to_tm eval_cobham eval_tm TmCons TmTrue TmFalse bits_to_val];
      rewrite (Heta 0 ltac:(lia)); reflexivity.
  - intros k i Hi xs eta _ Heta; cbn [cobham_to_tm eval_cobham eval_tm]; apply Heta; exact Hi.
  - intros xs eta Hxs Heta; cbn [cobham_to_tm eval_cobham].
    rewrite (eval_Smash_ext_vals (TmVar 0) (TmVar 1) eta (TmVar 1) (TmVar 0)
               (scons (bits_to_val (nth 1 xs [])) (scons (bits_to_val (nth 0 xs [])) eta)));
      [ apply eval_Smash_bits
      | cbn [eval_tm scons]; apply Heta; lia
      | cbn [eval_tm scons]; apply Heta; lia ].
  - intros m k h gs _ IHh Hlen _ IHgs xs eta Hxs Heta.
    rewrite eval_cobham_Comp; cbn [cobham_to_tm]; rewrite eval_tm_subst.
    apply IHh; [rewrite map_length; exact Hlen |].
    intros j Hjm; unfold list_tm_subst; rewrite <- Hlen in Hjm.
    rewrite (map_nth_lt_local _ _ cobham_to_tm gs CB_Nil (TmNil TyTwo) j Hjm).
    rewrite (map_nth_lt_local _ _ (fun g => eval_cobham g xs) gs CB_Nil [] j Hjm).
    rewrite Forall_forall in IHgs; apply (IHgs (nth j gs CB_Nil) (nth_In gs CB_Nil Hjm) xs eta Hxs Heta).
  - intros k g h0 h1 b Hvg IHg Hv0 IH0 Hv1 IH1 Hvb _ Hbound [|w0 ys] eta Hxs Heta;
      [simpl in Hxs; discriminate |].
    simpl in Hxs; assert (Hlys : length ys = k) by lia.
    cbn [cobham_to_tm]; cbv zeta.
    set (t_g := tm_ren S (cobham_to_tm g)).
    set (sub_lrn := scons (TmFst (TmSnd (TmVar 1)))
                      (scons (TmSnd (TmSnd (TmVar 1))) (fun j => TmVar (3 + j)))).
    set (t_h0 := tm_subst sub_lrn (cobham_to_tm h0)).
    set (t_h1 := tm_subst sub_lrn (cobham_to_tm h1)).
    set (lrn_nil := TmPair (TmNil TyTwo) t_g).
    set (lrn_cons := TmPair (TmCons TyTwo (TmFst (TmVar 0)) (TmFst (TmSnd (TmVar 0))))
                            (TmCase (TmFst (TmVar 0)) t_h0 t_h1)).
    set (lrn_bound := TmPair (TmVar 0) (cobham_maj b)).
    assert (Heta_eq_bits : eval_tm eta (cobham_maj b) = eval_tm (bits_env (w0 :: ys)) (cobham_maj b)).
    { eapply eval_tm_ext_on_ctx; [apply has_type_cobham_maj; exact Hvb |].
      intros i a Ha.
      assert (Hi : i < S k) by (rewrite <- (repeat_length TyW2 (S k)); apply nth_error_Some; congruence).
      apply Heta; exact Hi. }
    set (B := val_size (eval_tm eta lrn_bound)).
    assert (HB_eq : B = 1 + val_size (bits_to_val w0) + val_size (eval_tm (bits_env (w0 :: ys)) (cobham_maj b))).
    { unfold B, lrn_bound; cbn [eval_tm]; rewrite (Heta 0 ltac:(lia)), Heta_eq_bits; cbn [nth val_size]; lia. }
    pose proof (eval_tm_wf (repeat TyW2 (S k)) (cobham_maj b) TyW2 (bits_env (w0 :: ys))
                  (has_type_cobham_maj (S k) b Hvb) (wf_env_bits_env (S k) (w0 :: ys))) as Hwmaj0.
    assert (Hlrn_step : forall w,
      length w <= length w0 ->
      eval_iter (FList TyTwo) B (default_val (TyProd TyW2 TyW2))
        (fun z => eval_tm (scons z eta) (list_cata_step lrn_nil lrn_cons)) (bits_to_val w) =
      VPair (bits_to_val w) (bits_to_val (eval_cobham (CB_LRN g h0 h1 b) (w :: ys)))).
    { induction w as [|[|] w' IHw]; intro Hlw.
      - cbn [bits_to_val]; unfold val_nil; rewrite eval_iter_FList_nil; cbv zeta.
        unfold list_cata_step; cbn [eval_tm scons]; unfold tm_shift; rewrite !eval_tm_ren; cbn [scons].
        change (fun x : nat => eta x) with eta.
        unfold lrn_nil, t_g; cbn [eval_tm TmNil]; rewrite eval_tm_ren.
        rewrite (IHg ys (fun x => eta (S x)) Hlys
                   ltac:(intros i Hi; apply (Heta (S i) ltac:(lia)))).
        fold val_nil.
        assert (Hlen_r : length (eval_cobham g ys) <= val_list_len (eval_tm (bits_env (w0 :: ys)) (cobham_maj b))).
        { change (eval_cobham g ys) with (eval_cobham (CB_LRN g h0 h1 b) ([] :: ys)).
          etransitivity; [apply (Hbound [] ys Hlys) |].
          etransitivity; [apply (cobham_maj_ge (S k) b Hvb ([] :: ys) ltac:(simpl; lia)) |].
          apply (cobham_maj_mono (S k) b Hvb _ _ (wf_env_bits_env _ _) (wf_env_bits_env _ _)).
          intros [|i] Hi; unfold bits_env; rewrite !val_list_len_bits_to_val; simpl; lia. }
        assert (Hsz : val_size (VPair val_nil (bits_to_val (eval_cobham g ys))) <= B).
        { rewrite HB_eq; cbn [val_size]; rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val (eval_cobham g ys))),
            (val_size_TyW2_eq _ (wf_val_bits_to_val w0)), (val_size_TyW2_eq _ Hwmaj0),
            !val_list_len_bits_to_val; unfold val_nil; cbn [val_size]; lia. }
        unfold val_nil in Hsz; replace (Nat.leb _ B) with true
          by (symmetry; apply Nat.leb_le; exact Hsz); reflexivity.
      - (* bit = true *)
        cbn [bits_to_val]; unfold val_cons.
        rewrite (eval_iter_FList_cons TyTwo _ _ _ (VInr VUnit) (bits_to_val w') eq_refl eq_refl).
        rewrite (IHw ltac:(simpl in Hlw; lia)); cbv zeta.
        set (r_prev := eval_cobham (CB_LRN g h0 h1 b) (w' :: ys)).
        assert (Hstep : eval_tm (scons (VInr (VPair (VInr VUnit) (VPair (bits_to_val w') (bits_to_val r_prev)))) eta)
                          (list_cata_step lrn_nil lrn_cons) =
                        eval_tm (scons (VPair (VInr VUnit) (VPair (bits_to_val w') (bits_to_val r_prev))) eta) lrn_cons).
        { unfold list_cata_step; cbn [eval_tm scons]; rewrite eval_tm_ren;
            apply eval_tm_ext; intros [|i]; reflexivity. }
        rewrite Hstep; unfold lrn_cons; cbn [eval_tm scons TmCons].
        unfold t_h1; rewrite eval_tm_subst.
        rewrite (IH1 (w' :: r_prev :: ys) _ ltac:(simpl; lia)).
        + rewrite eval_cobham_LRN_true; fold r_prev.
          set (r_cur := eval_cobham h1 (w' :: r_prev :: ys)).
          assert (Hlen_r : length r_cur <= val_list_len (eval_tm (bits_env (w0 :: ys)) (cobham_maj b))).
          { unfold r_cur, r_prev; rewrite <- eval_cobham_LRN_true.
            etransitivity; [apply (Hbound (true :: w') ys Hlys) |].
            etransitivity; [apply (cobham_maj_ge (S k) b Hvb ((true :: w') :: ys) ltac:(simpl; lia)) |].
            apply (cobham_maj_mono (S k) b Hvb _ _ (wf_env_bits_env _ _) (wf_env_bits_env _ _)).
            intros [|i] Hi; unfold bits_env; rewrite !val_list_len_bits_to_val; simpl in *; lia. }
          assert (Hsz : val_size (VPair (val_cons (VInr VUnit) (bits_to_val w')) (bits_to_val r_cur)) <= B).
          { rewrite HB_eq; cbn [val_size];
              change (val_cons (VInr VUnit) (bits_to_val w')) with (bits_to_val (true :: w'));
              rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val (true :: w'))),
                      (val_size_TyW2_eq _ (wf_val_bits_to_val r_cur)),
                      (val_size_TyW2_eq _ (wf_val_bits_to_val w0)),
                      (val_size_TyW2_eq _ Hwmaj0), !val_list_len_bits_to_val; cbn [length] in Hlw |- *; lia. }
          unfold val_cons in Hsz; replace (Nat.leb _ B) with true
            by (symmetry; apply Nat.leb_le; exact Hsz); reflexivity.
        + intros [| [|j]] Hj; unfold sub_lrn; cbn [eval_tm scons nth];
            [ reflexivity | reflexivity | apply (Heta (S j) ltac:(lia)) ].
      - (* bit = false *)
        cbn [bits_to_val]; unfold val_cons.
        rewrite (eval_iter_FList_cons TyTwo _ _ _ (VInl VUnit) (bits_to_val w') eq_refl eq_refl).
        rewrite (IHw ltac:(simpl in Hlw; lia)); cbv zeta.
        set (r_prev := eval_cobham (CB_LRN g h0 h1 b) (w' :: ys)).
        assert (Hstep : eval_tm (scons (VInr (VPair (VInl VUnit) (VPair (bits_to_val w') (bits_to_val r_prev)))) eta)
                          (list_cata_step lrn_nil lrn_cons) =
                        eval_tm (scons (VPair (VInl VUnit) (VPair (bits_to_val w') (bits_to_val r_prev))) eta) lrn_cons).
        { unfold list_cata_step; cbn [eval_tm scons]; rewrite eval_tm_ren;
            apply eval_tm_ext; intros [|i]; reflexivity. }
        rewrite Hstep; unfold lrn_cons; cbn [eval_tm scons TmCons].
        unfold t_h0; rewrite eval_tm_subst.
        rewrite (IH0 (w' :: r_prev :: ys) _ ltac:(simpl; lia)).
        + rewrite eval_cobham_LRN_false; fold r_prev.
          set (r_cur := eval_cobham h0 (w' :: r_prev :: ys)).
          assert (Hlen_r : length r_cur <= val_list_len (eval_tm (bits_env (w0 :: ys)) (cobham_maj b))).
          { unfold r_cur, r_prev; rewrite <- eval_cobham_LRN_false.
            etransitivity; [apply (Hbound (false :: w') ys Hlys) |].
            etransitivity; [apply (cobham_maj_ge (S k) b Hvb ((false :: w') :: ys) ltac:(simpl; lia)) |].
            apply (cobham_maj_mono (S k) b Hvb _ _ (wf_env_bits_env _ _) (wf_env_bits_env _ _)).
            intros [|i] Hi; unfold bits_env; rewrite !val_list_len_bits_to_val; simpl in *; lia. }
          assert (Hsz : val_size (VPair (val_cons (VInl VUnit) (bits_to_val w')) (bits_to_val r_cur)) <= B).
          { rewrite HB_eq; cbn [val_size];
              change (val_cons (VInl VUnit) (bits_to_val w')) with (bits_to_val (false :: w'));
              rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val (false :: w'))),
                      (val_size_TyW2_eq _ (wf_val_bits_to_val r_cur)),
                      (val_size_TyW2_eq _ (wf_val_bits_to_val w0)),
                      (val_size_TyW2_eq _ Hwmaj0), !val_list_len_bits_to_val; cbn [length] in Hlw |- *; lia. }
          unfold val_cons in Hsz; replace (Nat.leb _ B) with true
            by (symmetry; apply Nat.leb_le; exact Hsz); reflexivity.
        + intros [| [|j]] Hj; unfold sub_lrn; cbn [eval_tm scons nth];
            [ reflexivity | reflexivity | apply (Heta (S j) ltac:(lia)) ]. }
    unfold TmListCata; cbn [eval_tm]; fold B; rewrite (Heta 0 ltac:(lia)); cbn [nth].
    rewrite (Hlrn_step w0 (Nat.le_refl _)); reflexivity.
Qed.

(** *** Theorem 4.5 ([\mathsf{thm:fp-completeness}]): Multi-Sorted [\mathsf{FP}]-Completeness *)

(** String-level polynomial-time function representation via Cobham's characterization of [\mathsf{FP}]. *)
Definition in_Cobham_FP (k : nat) (F_str : list (list bool) -> list bool) : Prop :=
  exists c : cobham_fn,
    cobham_valid k c /\
    forall ws, length ws = k -> F_str ws = eval_cobham c ws.

(** Induced string encoding of an environment [\eta] over signature [\vec{\sigma}]. *)
Definition encode_env_bits (sigmas : list ty) (eta : nat -> val) : list (list bool) :=
  map (fun i => val_to_bits (sem_enc (eta i) (nth i sigmas TyOne))) (seq 0 (length sigmas)).

(** Induced decoded environment from binary strings [\vec{w}] over signature [\vec{\sigma}]. *)
Definition decode_bits_env (sigmas : list ty) (ws : list (list bool)) (i : nat) : val :=
  eval_tm (scons (bits_to_val (nth i ws [])) (fun _ => VUnit)) (dec_tm (nth i sigmas TyOne)).

(** A typed function [f : \prod_i [\sigma_i] \to [\tau]] is [\mathsf{FP}]-computable (via Cobham's [\mathsf{FP}]
    on string encodings) when its induced string function
    [\hat{f}(\vec{w}) := \mathsf{enc}_\tau(f(\mathsf{dec}_{\sigma_0}(w_0),\dots,\mathsf{dec}_{\sigma_{k-1}}(w_{k-1})))]
    lies in [\mathsf{in\_Cobham\_FP}\;k]. *)
Definition multi_sorted_in_FP (sigmas : list ty) (tau : ty) (f : (nat -> val) -> val) : Prop :=
  in_Cobham_FP (length sigmas)
    (fun ws => val_to_bits (sem_enc (f (decode_bits_env sigmas ws)) tau)).

Lemma length_encode_env_bits : forall sigmas eta,
  length (encode_env_bits sigmas eta) = length sigmas.
Proof.
  intros sigmas eta; unfold encode_env_bits; rewrite map_length, seq_length; reflexivity.
Qed.

Lemma nth_seq_0 : forall len i d,
  i < len -> nth i (seq 0 len) d = i.
Proof.
  intros len i d Hi.
  assert (Hgen : forall l start j, j < l -> nth j (seq start l) d = start + j).
  { induction l as [|l IH]; intros start [|j] Hj; simpl in *; try lia.
    rewrite (IH (S start) j ltac:(lia)); lia. }
  apply (Hgen len 0 i Hi).
Qed.

Lemma decode_encode_env_agree : forall sigmas eta i,
  forallb is_closed sigmas = true ->
  forallb is_inhabited sigmas = true ->
  wf_env sigmas eta ->
  i < length sigmas ->
  decode_bits_env sigmas (encode_env_bits sigmas eta) i = eta i.
Proof.
  intros sigmas eta i Hcl Hinh Heta Hi.
  set (si := nth i sigmas TyOne).
  assert (Hsi_in : In si sigmas) by (apply nth_In; exact Hi).
  assert (Hcsi : is_closed si = true) by (rewrite forallb_forall in Hcl; apply Hcl; exact Hsi_in).
  assert (Hisi : is_inhabited si = true) by (rewrite forallb_forall in Hinh; apply Hinh; exact Hsi_in).
  assert (Heta_i : wf_val (eta i) si = true).
  { destruct (nth_error sigmas i) as [s'|] eqn:Es'; [| apply nth_error_None in Es'; lia].
    pose proof (nth_error_nth sigmas i TyOne Es') as Heqs; unfold si; rewrite Heqs.
    exact (Heta i s' Es'). }
  unfold decode_bits_env, encode_env_bits.
  rewrite (map_nth_lt_local _ _ (fun j => val_to_bits (sem_enc (eta j) (nth j sigmas TyOne)))
             (seq 0 (length sigmas)) 0 [] i ltac:(rewrite seq_length; exact Hi)).
  rewrite (nth_seq_0 (length sigmas) i 0 Hi); fold si.
  rewrite (bits_to_val_of_wf (sem_enc (eta i) si) (wf_val_sem_enc si (eta i) Hcsi Heta_i)).
  rewrite <- (eval_enc_tm_eq si (eta i) (fun _ => VUnit) Hcsi Heta_i).
  exact (eval_dec_enc_id si (eta i) (fun _ => VUnit) Hcsi Hisi Heta_i).
Qed.

(** Constructive synthesis of [\mu\mathsf{PV}]-term [t_f] from a Cobham representation of [\hat{f}]. *)
Definition synth_fp_tm (sigmas : list ty) (tau : ty) (c : cobham_fn) : tm :=
  let enc_inputs :=
    map (fun i => enc_ap (nth i sigmas TyOne) (TmVar i)) (seq 0 (length sigmas))
  in
  dec_ap tau (tm_subst (list_tm_subst enc_inputs) (cobham_to_tm c)).

Theorem thm_4_5_fp_completeness : forall (sigmas : list ty) (tau : ty) (f : (nat -> val) -> val),
  forallb is_closed sigmas = true ->
  forallb is_inhabited sigmas = true ->
  is_closed tau = true ->
  is_inhabited tau = true ->
  (forall eta, wf_env sigmas eta -> wf_val (f eta) tau = true) ->
  (forall eta1 eta2,
     (forall i, i < length sigmas -> eta1 i = eta2 i) ->
     f eta1 = f eta2) ->
  (* (1) Completeness: every multi-sorted FP function (via Cobham on string encodings)
         is denoted by a well-typed [\mu\mathsf{PV}]-term [sigmas |- t_f : tau] *)
  (multi_sorted_in_FP sigmas tau f ->
   exists t_f : tm,
     has_type sigmas t_f tau /\
     forall eta, wf_env sigmas eta -> eval_tm eta t_f = f eta) /\
  (* (2) Soundness: every well-typed [\mu\mathsf{PV}]-term [sigmas |- t_f : tau] evaluates
         in polynomial time and polynomial output size (both natively on constructor trees
         and on induced string encodings) *)
  (forall t_f : tm,
     has_type sigmas t_f tau ->
     (forall eta,
        eval_cost eta t_f <=
        eval_mpoly (fun x => val_size (eta x)) (cost_poly t_f) /\
        val_size (eval_tm eta t_f) <=
        eval_mpoly (fun x => val_size (eta x)) (size_poly t_f)) /\
     (exists t_str : tm,
        has_type (repeat TyW2 (length sigmas)) t_str TyW2 /\
        (forall ws, length ws = length sigmas ->
           eval_tm (bits_env ws) t_str =
           bits_to_val (val_to_bits (sem_enc (eval_tm (decode_bits_env sigmas ws) t_f) tau)) /\
           eval_cost (bits_env ws) t_str <=
           eval_mpoly (fun i => 5 * length (nth i ws []) + 3) (cost_poly t_str)))).
Proof.
  intros sigmas tau f Hcl Hinh Htau Hitau Hf_wf Hf_ext.
  assert (Hctx : wf_ctx sigmas = true).
  { clear -Hcl; induction sigmas as [|s ss IH]; simpl in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hs Hss]; unfold wf_ctx in *; simpl; rewrite Hs; apply IH; exact Hss. }
  split.
  - (* Completeness (=>) *)
    intros [c [Hvc Hc_eq]].
    exists (synth_fp_tm sigmas tau c).
    set (k := length sigmas).
    set (enc_inputs := map (fun i => enc_ap (nth i sigmas TyOne) (TmVar i)) (seq 0 k)).
    assert (Ht_hat : has_type sigmas (tm_subst (list_tm_subst enc_inputs) (cobham_to_tm c)) TyW2).
    { eapply has_type_subst; [apply cobham_to_tm_typed; exact Hvc | exact Hctx |].
      intros i a Ha; fold k in Ha.
      assert (Hik : i < k) by (rewrite <- (repeat_length TyW2 k); apply nth_error_Some; congruence).
      rewrite (nth_error_repeat_W2 k i Hik) in Ha; inversion Ha; subst a.
      unfold list_tm_subst, enc_inputs.
      rewrite (map_nth_lt_local _ _ (fun j => enc_ap (nth j sigmas TyOne) (TmVar j)) (seq 0 k) 0 (TmNil TyTwo) i
                 ltac:(rewrite seq_length; exact Hik)).
      rewrite (nth_seq_0 k i 0 Hik).
      assert (Hcsi : is_closed (nth i sigmas TyOne) = true)
        by (rewrite forallb_forall in Hcl; apply Hcl, nth_In; exact Hik).
      apply has_type_enc_ap; [exact Hcsi |].
      apply T_Var; [exact Hctx |].
      destruct (nth_error sigmas i) as [s'|] eqn:Es'; [| apply nth_error_None in Es'; lia].
      rewrite (nth_error_nth sigmas i TyOne Es'); reflexivity. }
    split.
    + unfold synth_fp_tm; fold k enc_inputs.
      apply has_type_dec_ap; [exact Htau | exact Hitau | exact Ht_hat].
    + intros eta Heta.
      unfold synth_fp_tm, dec_ap; fold k enc_inputs.
      rewrite !eval_tm_subst0, eval_tm_subst.
      rewrite (cobham_to_tm_correct k c Hvc (encode_env_bits sigmas eta) _
                 (length_encode_env_bits sigmas eta)).
      * rewrite <- (Hc_eq (encode_env_bits sigmas eta) (length_encode_env_bits sigmas eta)).
        assert (Hf_eq : f (decode_bits_env sigmas (encode_env_bits sigmas eta)) = f eta).
        { apply Hf_ext; intros i Hi; apply decode_encode_env_agree; assumption. }
        rewrite Hf_eq.
        pose proof (Hf_wf eta Heta) as Hwf_fe.
        rewrite (bits_to_val_of_wf (sem_enc (f eta) tau) (wf_val_sem_enc tau (f eta) Htau Hwf_fe)).
        rewrite <- (eval_enc_tm_eq tau (f eta) eta Htau Hwf_fe).
        exact (eval_dec_enc_id tau (f eta) eta Htau Hitau Hwf_fe).
      * intros i Hik.
        unfold list_tm_subst, enc_inputs, encode_env_bits; fold k.
        rewrite (map_nth_lt_local _ _ (fun j => enc_ap (nth j sigmas TyOne) (TmVar j)) (seq 0 k) 0 (TmNil TyTwo) i
                   ltac:(rewrite seq_length; exact Hik)).
        rewrite (map_nth_lt_local _ _ (fun j => val_to_bits (sem_enc (eta j) (nth j sigmas TyOne))) (seq 0 k) 0 [] i
                   ltac:(rewrite seq_length; exact Hik)).
        rewrite (nth_seq_0 k i 0 Hik).
        set (si := nth i sigmas TyOne).
        assert (Hcsi : is_closed si = true) by (rewrite forallb_forall in Hcl; apply Hcl, nth_In; exact Hik).
        assert (Hvi : has_type sigmas (TmVar i) si).
        { apply T_Var; [exact Hctx |].
          destruct (nth_error sigmas i) as [s'|] eqn:Es'; [| apply nth_error_None in Es'; lia].
          unfold si; rewrite (nth_error_nth sigmas i TyOne Es'); reflexivity. }
        rewrite (eval_enc_ap_eq sigmas si (TmVar i) eta Hcsi Hvi Heta); cbn [eval_tm].
        symmetry; apply bits_to_val_of_wf, wf_val_sem_enc; [exact Hcsi | exact (eval_tm_wf sigmas (TmVar i) si eta Hvi Heta)].
  - (* Soundness (<=) *)
    intros t_f Htf; split.
    + intro eta; split; [apply poly_time_soundness | apply poly_size_soundness].
    + set (k := length sigmas).
      set (dec_inputs := map (fun i => dec_ap (nth i sigmas TyOne) (TmVar i)) (seq 0 k)).
      set (t_str := enc_ap tau (tm_subst (list_tm_subst dec_inputs) t_f)).
      assert (Hsub_dec : forall i a,
        nth_error sigmas i = Some a ->
        has_type (repeat TyW2 k) (list_tm_subst dec_inputs i) a).
      { intros i a Ha.
        assert (Hik : i < k) by (unfold k; apply nth_error_Some; congruence).
        pose proof (nth_error_nth sigmas i TyOne Ha) as Heqa; subst a.
        unfold list_tm_subst, dec_inputs.
        rewrite (map_nth_lt_local _ _ (fun j => dec_ap (nth j sigmas TyOne) (TmVar j)) (seq 0 k) 0 (TmNil TyTwo) i
                   ltac:(rewrite seq_length; exact Hik)).
        rewrite (nth_seq_0 k i 0 Hik).
        apply has_type_dec_ap;
          [ rewrite forallb_forall in Hcl; apply Hcl, nth_In; exact Hik
          | rewrite forallb_forall in Hinh; apply Hinh, nth_In; exact Hik
          | apply T_Var; [apply wf_ctx_repeat_W2 | apply nth_error_repeat_W2; exact Hik] ]. }
      assert (Ht_str : has_type (repeat TyW2 k) t_str TyW2).
      { unfold t_str; apply has_type_enc_ap; [exact Htau |].
        eapply has_type_subst; [exact Htf | apply wf_ctx_repeat_W2 | exact Hsub_dec]. }
      exists t_str; split; [exact Ht_str |].
      intros ws Hws; split.
      * unfold t_str.
        rewrite (eval_enc_ap_eq (repeat TyW2 k) tau _ (bits_env ws) Htau
                   (has_type_subst sigmas (repeat TyW2 k) _ t_f tau Htf (wf_ctx_repeat_W2 k) Hsub_dec)
                   (wf_env_bits_env k ws)).
        assert (Hev_eq : eval_tm (bits_env ws) (tm_subst (list_tm_subst dec_inputs) t_f) =
                         eval_tm (decode_bits_env sigmas ws) t_f).
        { rewrite eval_tm_subst; eapply eval_tm_ext_on_ctx; [exact Htf |].
          intros i a Ha.
          assert (Hik : i < k) by (unfold k; apply nth_error_Some; congruence).
          unfold list_tm_subst, dec_inputs, decode_bits_env, dec_ap.
          rewrite (map_nth_lt_local _ _ (fun j => tm_subst0 (TmVar j) (dec_tm (nth j sigmas TyOne))) (seq 0 k) 0 (TmNil TyTwo) i
                     ltac:(rewrite seq_length; exact Hik)).
          rewrite (nth_seq_0 k i 0 Hik), eval_tm_subst0; cbn [eval_tm]; unfold bits_env.
          eapply eval_tm_ext_on_ctx;
            [ apply has_type_dec_tm;
                [ rewrite forallb_forall in Hcl; apply Hcl, nth_In; exact Hik
                | rewrite forallb_forall in Hinh; apply Hinh, nth_In; exact Hik ]
            | intros [| [|x]] b Hb; simpl in *; [reflexivity | discriminate | discriminate] ]. }
        rewrite Hev_eq.
        assert (Hwf_out : wf_val (eval_tm (decode_bits_env sigmas ws) t_f) tau = true).
        { rewrite <- Hev_eq; eapply eval_tm_wf;
            [ eapply has_type_subst; [exact Htf | apply wf_ctx_repeat_W2 | exact Hsub_dec]
            | apply wf_env_bits_env ]. }
        symmetry; apply bits_to_val_of_wf, wf_val_sem_enc; [exact Htau | exact Hwf_out].
      * etransitivity; [apply poly_time_soundness |].
        apply eval_mpoly_mono; intro i; unfold bits_env.
        rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val (nth i ws []))), val_list_len_bits_to_val; lia.
Qed.
