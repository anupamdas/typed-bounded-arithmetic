(** * Section 4.3 (Example 4.7): Native Propositional Formulas, Gentzen [\mathsf{PK}] Proofs, and Cook's [\mathsf{RFN}] Theorem

    Mechanises Section 4.3 (Example 4.7, [ex:proof-reflection]) of the manuscript (100% axiom-free):
    - Generic constructive boolean conditional [\mathsf{TmIfB}] and serialization-based equality
      [\mathsf{eq\_sort\_tm}_\sigma] in [\mu\mathsf{IPV}] (also providing Lemma 5.1(a)).
    - Native propositional formula sort
      [\mathsf{Fm} := \mu X.\, \mathsf{W}_2 + X + (X \times X) + (X \times X)],
      constructors [\mathsf{Atom}], [\mathsf{Neg}], [\mathsf{Conj}], [\mathsf{Disj}],
      truth-assignment lookup [\mathsf{lookup}(p, \nu)], and constant-[\mathsf{tt}]-bounded
      formula evaluation [\mathsf{eval}(\alpha, \nu) : \mathsf{2}] with unconditional
      [\mu\mathsf{IPV}]-provable Tarski truth clauses.
    - Sequents [\mathsf{Seq} := \mathsf{Fm}^* \times \mathsf{Fm}^*], cedent evaluation
      [\mathsf{eval\_ant}], [\mathsf{eval\_suc}], [\mathsf{eval\_seq}], membership [\mathsf{mem\_fm}],
      and structural sub-cedent inclusion [\mathsf{sub\_ced}].
    - Propositional Gentzen sequent calculus [\mathsf{PK}] (initial sequents, structural
      weakening/exchange/contraction, Cut, [\neg L], [\neg R], [\land L], [\land R], [\lor L], [\lor R]),
      Rose-tree derivations [\mathsf{Prf} := \mathsf{Rose}(\mathsf{Rule}_{\mathsf{PK}} \times \mathsf{Seq})],
      proof checker [\mathsf{valid}_{\mathsf{PK}}(\pi) : \mathsf{2}], and Cook's semantic reflection
      theorem [\mathsf{RFN}_{\mathsf{PK}}] proved directly in [\mu\mathsf{IPV}] via Rose-tree [\Delta^{\sqsubset}_0-\mathsf{IND}]. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory ExamplesFP SerializationFP FPCompleteness.

Ltac solve_ctx ::=
  repeat (reflexivity || assumption ||
          lazymatch goal with
          | H : has_type ?G _ _ |- wf_ctx ?G = true => exact (has_type_wf_ctx _ _ _ H)
          | |- wf_ctx ?G = true =>
              tryif is_evar G then fail else (apply wf_ctx_cons; [solve_closed_ext |])
          end).

(* ========================================================================= *)
(** ** Part 1: Boolean Conditional, Constructive Equality Across All Sorts, and Propositional Formulas *)
(* ========================================================================= *)

(** Non-binding boolean conditional [\mathsf{if}\;c\;\mathsf{then}\;t_1\;\mathsf{else}\;t_0]. *)
Definition TmIfB (c t_then t_else : tm) : tm :=
  TmCase c (tm_shift t_else) (tm_shift t_then).

Lemma has_type_IfB : forall G sigma c t_then t_else,
  has_type G c TyTwo ->
  has_type G t_then sigma ->
  has_type G t_else sigma ->
  has_type G (TmIfB c t_then t_else) sigma.
Proof.
  intros G sigma c t1 t0 Hc H1 H0.
  eapply T_Case with (sigma := TyOne) (tau := TyOne);
    [ exact Hc
    | apply has_type_weaken; [reflexivity | exact H0]
    | apply has_type_weaken; [reflexivity | exact H1] ].
Qed.

Lemma tm_ren_IfB : forall xi c t1 t0,
  tm_ren xi (TmIfB c t1 t0) = TmIfB (tm_ren xi c) (tm_ren xi t1) (tm_ren xi t0).
Proof.
  intros xi c t1 t0; unfold TmIfB, tm_shift; cbn [tm_ren]; rewrite !tm_ren_comp.
  f_equal; apply tm_ren_ext; intro i; reflexivity.
Qed.

Lemma tm_subst_IfB : forall sig c t1 t0,
  tm_subst sig (TmIfB c t1 t0) = TmIfB (tm_subst sig c) (tm_subst sig t1) (tm_subst sig t0).
Proof.
  intros sig c t1 t0; unfold TmIfB; cbn [tm_subst]; rewrite !up_tm_tm_shift; reflexivity.
Qed.

Lemma tm_ren_NotB : forall xi b,
  tm_ren xi (TmNotB b) = TmNotB (tm_ren xi b).
Proof. intros xi b; reflexivity. Qed.

Lemma tm_subst_NotB : forall sig b,
  tm_subst sig (TmNotB b) = TmNotB (tm_subst sig b).
Proof. intros sig b; reflexivity. Qed.

Lemma tm_ren_OrB : forall xi b1 b2,
  tm_ren xi (TmOrB b1 b2) = TmOrB (tm_ren xi b1) (tm_ren xi b2).
Proof.
  intros xi b1 b2; unfold TmOrB, tm_shift; cbn [tm_ren]; rewrite !tm_ren_comp.
  f_equal; apply tm_ren_ext; intro i; reflexivity.
Qed.

Lemma tm_subst_OrB : forall sig b1 b2,
  tm_subst sig (TmOrB b1 b2) = TmOrB (tm_subst sig b1) (tm_subst sig b2).
Proof.
  intros sig b1 b2; unfold TmOrB; cbn [tm_subst]; rewrite !up_tm_tm_shift; reflexivity.
Qed.

Lemma tm_ren_ImpB : forall xi b1 b2,
  tm_ren xi (TmImpB b1 b2) = TmImpB (tm_ren xi b1) (tm_ren xi b2).
Proof.
  intros xi b1 b2; unfold TmImpB, tm_shift; cbn [tm_ren]; rewrite !tm_ren_comp.
  f_equal; apply tm_ren_ext; intro i; reflexivity.
Qed.

Lemma tm_subst_ImpB : forall sig b1 b2,
  tm_subst sig (TmImpB b1 b2) = TmImpB (tm_subst sig b1) (tm_subst sig b2).
Proof.
  intros sig b1 b2; unfold TmImpB; cbn [tm_subst]; rewrite !up_tm_tm_shift; reflexivity.
Qed.

Lemma ifB_false_nd : forall G Delta sigma t1 t0,
  Forall (wf_fm G) Delta ->
  has_type G t1 sigma ->
  has_type G t0 sigma ->
  muIPV_nd G Delta (FmEq sigma (TmIfB TmFalse t1 t0) t0).
Proof.
  intros G Delta sigma t1 t0 HDel H1 H0.
  pose proof (case_false_nd G Delta sigma (tm_shift t0) (tm_shift t1) HDel
                (has_type_weaken G TyOne _ _ eq_refl H0)
                (has_type_weaken G TyOne _ _ eq_refl H1)) as Hbeta.
  unfold tm_subst0 in Hbeta; rewrite tm_subst_scons_shift in Hbeta; exact Hbeta.
Qed.

Lemma ifB_true_nd : forall G Delta sigma t1 t0,
  Forall (wf_fm G) Delta ->
  has_type G t1 sigma ->
  has_type G t0 sigma ->
  muIPV_nd G Delta (FmEq sigma (TmIfB TmTrue t1 t0) t1).
Proof.
  intros G Delta sigma t1 t0 HDel H1 H0.
  pose proof (case_true_nd G Delta sigma (tm_shift t0) (tm_shift t1) HDel
                (has_type_weaken G TyOne _ _ eq_refl H0)
                (has_type_weaken G TyOne _ _ eq_refl H1)) as Hbeta.
  unfold tm_subst0 in Hbeta; rewrite tm_subst_scons_shift in Hbeta; exact Hbeta.
Qed.

Lemma ipv_ifB_cong_nd : forall G Delta sigma c1 c2 t1 t2 e1 e2,
  has_type G c1 TyTwo ->
  has_type G c2 TyTwo ->
  has_type G t1 sigma ->
  has_type G t2 sigma ->
  has_type G e1 sigma ->
  has_type G e2 sigma ->
  muIPV_nd G Delta (FmEq TyTwo c1 c2) ->
  muIPV_nd G Delta (FmEq sigma t1 t2) ->
  muIPV_nd G Delta (FmEq sigma e1 e2) ->
  muIPV_nd G Delta (FmEq sigma (TmIfB c1 t1 e1) (TmIfB c2 t2 e2)).
Proof.
  intros G Delta sigma c1 c2 t1 t2 e1 e2 Hc1 Hc2 Ht1 Ht2 He1 He2 Ec Et Ee.
  assert (Hf1 : has_type (TyTwo :: G) (TmIfB (TmVar 0) (tm_shift t1) (tm_shift e1)) sigma)
    by (apply has_type_IfB; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto | apply has_type_weaken; auto]).
  pose proof (ipv_eq_cong G Delta TyTwo sigma _ _ _ Hf1 Ec) as H1.
  unfold tm_subst0 in H1; rewrite !tm_subst_IfB in H1; cbn [tm_subst scons] in H1;
    rewrite !tm_subst_scons_shift in H1.
  assert (Hf2 : has_type (sigma :: G) (TmIfB (tm_shift c2) (TmVar 0) (tm_shift e1)) sigma)
    by (pose proof (has_type_closed _ _ _ Ht1); apply has_type_IfB;
          [apply has_type_weaken; auto | apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
  pose proof (ipv_eq_cong G Delta sigma sigma _ _ _ Hf2 Et) as H2.
  unfold tm_subst0 in H2; rewrite !tm_subst_IfB in H2; cbn [tm_subst scons] in H2;
    rewrite !tm_subst_scons_shift in H2.
  assert (Hf3 : has_type (sigma :: G) (TmIfB (tm_shift c2) (tm_shift t2) (TmVar 0)) sigma)
    by (pose proof (has_type_closed _ _ _ Ht1); apply has_type_IfB;
          [apply has_type_weaken; auto | apply has_type_weaken; auto | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta sigma sigma _ _ _ Hf3 Ee) as H3.
  unfold tm_subst0 in H3; rewrite !tm_subst_IfB in H3; cbn [tm_subst scons] in H3;
    rewrite !tm_subst_scons_shift in H3.
  eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | exact H3]].
Qed.

(** Generic serialization-based boolean equality [\mathsf{eq}_\sigma(x, y) := \mathsf{eq}_{\mathsf{W}_2}(\mathsf{enc}_\sigma(x), \mathsf{enc}_\sigma(y))]
    across ALL closed sorts [\sigma \in \mathcal{S}]. *)
Definition eq_sort_tm (sigma : ty) (x y : tm) : tm :=
  eq_W2_tm (enc_ap sigma x) (enc_ap sigma y).

Lemma has_type_eq_sort_tm : forall sigma G x y,
  is_closed sigma = true ->
  has_type G x sigma ->
  has_type G y sigma ->
  has_type G (eq_sort_tm sigma x y) TyTwo.
Proof.
  intros sigma G x y Hs Hx Hy.
  apply has_type_eq_W2_tm; apply has_type_enc_ap; assumption.
Qed.

Lemma enc_ap_ren : forall sigma xi x,
  is_closed sigma = true ->
  tm_ren xi (enc_ap sigma x) = enc_ap sigma (tm_ren xi x).
Proof.
  intros sigma xi x Hs; unfold enc_ap.
  exact (closed1_subst0_ren sigma TyW2 (enc_tm sigma) x xi (has_type_enc_tm sigma Hs)).
Qed.

Lemma enc_ap_subst : forall sigma sig x,
  is_closed sigma = true ->
  tm_subst sig (enc_ap sigma x) = enc_ap sigma (tm_subst sig x).
Proof.
  intros sigma sig x Hs; unfold enc_ap.
  exact (closed1_subst0_subst sigma TyW2 (enc_tm sigma) x sig (has_type_enc_tm sigma Hs)).
Qed.

Lemma tm_ren_eq_sort_tm : forall sigma xi x y,
  is_closed sigma = true ->
  tm_ren xi (eq_sort_tm sigma x y) = eq_sort_tm sigma (tm_ren xi x) (tm_ren xi y).
Proof.
  intros sigma xi x y Hs; unfold eq_sort_tm.
  rewrite tm_ren_eq_W2_tm, !(enc_ap_ren sigma _ _ Hs); reflexivity.
Qed.

Lemma tm_subst_eq_sort_tm : forall sigma sig x y,
  is_closed sigma = true ->
  tm_subst sig (eq_sort_tm sigma x y) = eq_sort_tm sigma (tm_subst sig x) (tm_subst sig y).
Proof.
  intros sigma sig x y Hs; unfold eq_sort_tm.
  rewrite tm_subst_eq_W2_tm, !(enc_ap_subst sigma _ _ Hs); reflexivity.
Qed.

Theorem eq_sort_tm_iff_nd : forall sigma G Delta x y,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G y sigma ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (eq_sort_tm sigma x y) TmTrue)
           (FmEq sigma x y)).
Proof.
  intros sigma G Delta x y Hs HDel Hx Hy.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  assert (Hex : has_type G (enc_ap sigma x) TyW2) by (apply has_type_enc_ap; auto).
  assert (Hey : has_type G (enc_ap sigma y) TyW2) by (apply has_type_enc_ap; auto).
  pose proof (eq_W2_tm_iff_nd G Delta (enc_ap sigma x) (enc_ap sigma y) HDel Hex Hey) as Heqw.
  pose proof (ipv_inst2 G Delta sigma sigma x y _ HDel Hx Hy
                (lemma_4_4_enc_injective_prv sigma Hs)) as Hinj.
  cbn [fm_subst] in Hinj; rewrite !(enc_ap_subst sigma _ _ Hs) in Hinj; cbn [tm_subst scons] in Hinj.
  apply ipv_iff_intro;
    [ apply WF_Eq; [apply has_type_eq_sort_tm; auto | apply has_type_True; exact Hctx]
    | apply WF_Eq; auto | |].
  - set (HwL := WF_Eq G TyTwo (eq_sort_tm sigma x y) TmTrue (has_type_eq_sort_tm sigma G x y Hs Hx Hy) (has_type_True G Hctx)).
    pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwL Heqw) as Heqw1.
    pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwL Hinj) as Hinj1.
    eapply ND_ImpE; [exact Hinj1 |].
    eapply (nd_iff_l _ _ _ _ _ _ Heqw1).
    apply ND_Hyp; [exact Hctx | constructor; [exact HwL | exact HDel] | left; reflexivity].
  - set (HwR := WF_Eq G sigma x y Hx Hy).
    pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwR Heqw) as Heqw1.
    assert (Hf_enc : has_type (sigma :: G) (enc_ap sigma (TmVar 0)) TyW2)
      by (apply has_type_enc_ap; [exact Hs | apply T_Var; [solve_ctx | reflexivity]]).
    assert (Hxy : muIPV_nd G (FmEq sigma x y :: Delta) (FmEq sigma x y))
      by (apply ND_Hyp; [exact Hctx | constructor; [exact HwR | exact HDel] | left; reflexivity]).
    pose proof (ipv_eq_cong G (FmEq sigma x y :: Delta) sigma TyW2 _ _ _ Hf_enc Hxy) as Henc_eq.
    unfold tm_subst0 in Henc_eq at 1 2; rewrite !(enc_ap_subst sigma _ _ Hs) in Henc_eq; cbn [tm_subst scons] in Henc_eq.
    eapply (nd_iff_r _ _ _ _ _ _ Heqw1); exact Henc_eq.
Qed.

Theorem eq_sort_tm_iff_prv : forall sigma,
  is_closed sigma = true ->
  muIPV_prv [sigma; sigma]
    (FmIff (FmEq TyTwo (eq_sort_tm sigma (TmVar 0) (TmVar 1)) TmTrue)
           (FmEq sigma (TmVar 0) (TmVar 1))).
Proof.
  intros sigma Hs; apply ipv_to_prv, eq_sort_tm_iff_nd;
    [ exact Hs | constructor
    | apply T_Var; [solve_ctx | reflexivity]
    | apply T_Var; [solve_ctx | reflexivity] ].
Qed.

Local Opaque eq_sort_tm.
Arguments eq_sort_tm : simpl never.

(** *** Native Propositional Formulas [\mathsf{Fm}] and Constant-Bounded Truth Evaluation *)

Definition FPropFm : ty :=
  TySum (TySum TyW2 (TyVar 0))
        (TySum (TyProd (TyVar 0) (TyVar 0))
               (TyProd (TyVar 0) (TyVar 0))).

Definition TyPropFm : ty := TyMu FPropFm.

Definition TyPropL : ty := TySum TyW2 TyPropFm.
Definition TyPropPair : ty := TyProd TyPropFm TyPropFm.
Definition TyPropR : ty := TySum TyPropPair TyPropPair.

Definition TmPropAtom (p : tm) : tm :=
  TmIn FPropFm (TmInl TyPropL TyPropR (TmInl TyW2 TyPropFm p)).

Definition TmPropNeg (a : tm) : tm :=
  TmIn FPropFm (TmInl TyPropL TyPropR (TmInr TyW2 TyPropFm a)).

Definition TmPropConj (a b : tm) : tm :=
  TmIn FPropFm (TmInr TyPropL TyPropR (TmInl TyPropPair TyPropPair (TmPair a b))).

Definition TmPropDisj (a b : tm) : tm :=
  TmIn FPropFm (TmInr TyPropL TyPropR (TmInr TyPropPair TyPropPair (TmPair a b))).

Lemma has_type_PropAtom : forall G p,
  has_type G p TyW2 ->
  has_type G (TmPropAtom p) TyPropFm.
Proof.
  intros G p Hp; apply T_In; [reflexivity |].
  change (unfold_mu FPropFm) with (TySum TyPropL TyPropR).
  apply T_Inl; [reflexivity | apply T_Inl; [reflexivity | exact Hp]].
Qed.

Lemma has_type_PropNeg : forall G a,
  has_type G a TyPropFm ->
  has_type G (TmPropNeg a) TyPropFm.
Proof.
  intros G a Ha; apply T_In; [reflexivity |].
  change (unfold_mu FPropFm) with (TySum TyPropL TyPropR).
  apply T_Inl; [reflexivity | apply T_Inr; [reflexivity | exact Ha]].
Qed.

Lemma has_type_PropConj : forall G a b,
  has_type G a TyPropFm ->
  has_type G b TyPropFm ->
  has_type G (TmPropConj a b) TyPropFm.
Proof.
  intros G a b Ha Hb; apply T_In; [reflexivity |].
  change (unfold_mu FPropFm) with (TySum TyPropL TyPropR).
  apply T_Inr; [reflexivity | apply T_Inl; [reflexivity | apply T_Pair; [exact Ha | exact Hb]]].
Qed.

Lemma has_type_PropDisj : forall G a b,
  has_type G a TyPropFm ->
  has_type G b TyPropFm ->
  has_type G (TmPropDisj a b) TyPropFm.
Proof.
  intros G a b Ha Hb; apply T_In; [reflexivity |].
  change (unfold_mu FPropFm) with (TySum TyPropL TyPropR).
  apply T_Inr; [reflexivity | apply T_Inr; [reflexivity | apply T_Pair; [exact Ha | exact Hb]]].
Qed.

(** Truth assignment sort [\mathsf{Val} := (\mathsf{W}_2 \times \mathsf{2})^*] and lookup [\mathsf{lookup}(p, \nu) : \mathsf{2}]. *)
Definition TyValEntry : ty := TyProd TyW2 TyTwo.
Definition TyVal : ty := TyList TyValEntry.

Definition TmLookupVal (p nu : tm) : tm :=
  TmListCata TyValEntry TyTwo nu
    TmFalse
    (TmIfB (eq_W2_tm (tm_shift p) (TmFst (TmFst (TmVar 0))))
           (TmSnd (TmFst (TmVar 0)))
           (TmSnd (TmVar 0)))
    (mu_free_bound TyTwo).

Lemma has_type_LookupVal : forall G p nu,
  has_type G p TyW2 ->
  has_type G nu TyVal ->
  has_type G (TmLookupVal p nu) TyTwo.
Proof.
  intros G p nu Hp Hnu; pose proof (has_type_wf_ctx _ _ _ Hp) as Hctx.
  unfold TmLookupVal; eapply has_type_ListCata with (rho_b := TyN1);
    [ reflexivity | reflexivity | exact Hnu | apply has_type_False; exact Hctx | | apply has_type_mu_free_bound; exact Hctx ].
  apply has_type_IfB.
  - apply has_type_eq_W2_tm;
      [ apply has_type_weaken; [reflexivity | exact Hp]
      | eapply T_Fst; eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] ].
  - eapply T_Snd; eapply T_Fst; apply T_Var; [solve_ctx | reflexivity].
  - eapply T_Snd; apply T_Var; [solve_ctx | reflexivity].
Qed.

Lemma tm_ren_LookupVal : forall xi p nu,
  tm_ren xi (TmLookupVal p nu) = TmLookupVal (tm_ren xi p) (tm_ren xi nu).
Proof.
  intros xi p nu; unfold TmLookupVal; rewrite tm_ren_ListCata; f_equal.
  rewrite tm_ren_IfB, tm_ren_eq_W2_tm; cbn [tm_ren up_ren]; f_equal; f_equal.
  unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity.
Qed.

Lemma tm_subst_LookupVal : forall sig p nu,
  tm_subst sig (TmLookupVal p nu) = TmLookupVal (tm_subst sig p) (tm_subst sig nu).
Proof.
  intros sig p nu; unfold TmLookupVal; rewrite tm_subst_ListCata; f_equal.
  rewrite tm_subst_IfB, tm_subst_eq_W2_tm; cbn [tm_subst up_tm]; f_equal; f_equal.
  apply up_tm_tm_shift.
Qed.

(** Constant-[\mathsf{tt}]-bounded formula evaluation [\mathsf{eval}(\alpha, \nu) : \mathsf{2}]
    (Example 4.7(2), literally using bound [b := \mathsf{tt}]). *)
Definition TyEvalL : ty := TySum TyW2 TyTwo.
Definition TyEvalPair : ty := TyProd TyTwo TyTwo.
Definition TyEvalR : ty := TySum TyEvalPair TyEvalPair.

Definition eval_prop_step (nu : tm) : tm :=
  TmCase (TmVar 0)
    (TmCase (TmVar 0)
      (TmLookupVal (TmVar 0) (tm_shift (tm_shift (tm_shift nu))))
      (TmNotB (TmVar 0)))
    (TmCase (TmVar 0)
      (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))
      (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))).

Definition TmEvalProp (alpha nu : tm) : tm :=
  TmIter FPropFm TyTwo alpha (eval_prop_step nu) TmTrue.

Lemma has_type_eval_prop_step : forall G nu,
  has_type G nu TyVal ->
  has_type (ty_subst0 TyTwo FPropFm :: G) (eval_prop_step nu) TyTwo.
Proof.
  intros G nu Hnu.
  change (ty_subst0 TyTwo FPropFm) with (TySum TyEvalL TyEvalR).
  unfold eval_prop_step.
  eapply T_Case with (sigma := TyEvalL) (tau := TyEvalR).
  - apply T_Var; [solve_ctx | reflexivity].
  - eapply T_Case with (sigma := TyW2) (tau := TyTwo).
    + apply T_Var; [solve_ctx | reflexivity].
    + apply has_type_LookupVal;
        [ apply T_Var; [solve_ctx | reflexivity]
        | repeat (apply has_type_weaken; [reflexivity |]); exact Hnu ].
    + apply has_type_NotB, T_Var; [solve_ctx | reflexivity].
  - eapply T_Case with (sigma := TyEvalPair) (tau := TyEvalPair).
    + apply T_Var; [solve_ctx | reflexivity].
    + apply has_type_AndB;
        [ eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]
        | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
    + apply has_type_OrB;
        [ eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]
        | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
Qed.

Lemma has_type_EvalProp : forall G alpha nu,
  has_type G alpha TyPropFm ->
  has_type G nu TyVal ->
  has_type G (TmEvalProp alpha nu) TyTwo.
Proof.
  intros G alpha nu Ha Hnu.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  unfold TmEvalProp.
  eapply T_Iter with (tau := TyTwo);
    [ reflexivity | exact Ha | apply has_type_eval_prop_step; exact Hnu | apply has_type_True; exact Hctx ].
Qed.

Lemma tm_ren_eval_prop_step : forall xi nu,
  tm_ren (up_ren xi) (eval_prop_step nu) = eval_prop_step (tm_ren xi nu).
Proof.
  intros xi nu; unfold eval_prop_step.
  cbn [tm_ren]; f_equal; f_equal.
  rewrite tm_ren_LookupVal; cbn [tm_ren up_ren]; f_equal.
  unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity.
Qed.

Lemma tm_ren_EvalProp : forall xi alpha nu,
  tm_ren xi (TmEvalProp alpha nu) = TmEvalProp (tm_ren xi alpha) (tm_ren xi nu).
Proof.
  intros xi alpha nu; unfold TmEvalProp; cbn [tm_ren].
  rewrite tm_ren_eval_prop_step; reflexivity.
Qed.

Lemma tm_subst_eval_prop_step : forall sig nu,
  tm_subst (up_tm sig) (eval_prop_step nu) = eval_prop_step (tm_subst sig nu).
Proof.
  intros sig nu; unfold eval_prop_step.
  cbn [tm_subst]; f_equal; f_equal.
  rewrite tm_subst_LookupVal; cbn [tm_subst up_tm]; f_equal.
  rewrite !up_tm_tm_shift; reflexivity.
Qed.

Lemma tm_subst_EvalProp : forall sig alpha nu,
  tm_subst sig (TmEvalProp alpha nu) = TmEvalProp (tm_subst sig alpha) (tm_subst sig nu).
Proof.
  intros sig alpha nu; unfold TmEvalProp; cbn [tm_subst].
  rewrite tm_subst_eval_prop_step; reflexivity.
Qed.

(** Unconditional one-step [\beta]-unfolding of [\mathsf{TmEvalProp}] on [\mathsf{in}(v)]
    with constant bound [\mathsf{tt}], proved via [\norm{r}_{\mathsf{2}} = \underline{2} = \norm{\mathsf{tt}}_{\mathsf{2}}]. *)
Lemma eval_prop_in_beta_nd : forall G Delta v nu,
  Forall (wf_fm G) Delta ->
  has_type G v (unfold_mu FPropFm) ->
  has_type G nu TyVal ->
  muIPV_nd G Delta
    (FmEq TyTwo
      (TmEvalProp (TmIn FPropFm v) nu)
      (tm_subst0 (TmMap FPropFm v [TmEvalProp (TmVar 0) (tm_shift nu)]) (eval_prop_step nu))).
Proof.
  intros G Delta v nu HDel Hv Hnu.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  assert (Hst : has_type (ty_subst0 TyTwo FPropFm :: G) (eval_prop_step nu) TyTwo)
    by (apply has_type_eval_prop_step; exact Hnu).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hcand_t : has_type G (iter_step_cand FPropFm TyTwo v (eval_prop_step nu) TmTrue) TyTwo)
    by (eapply has_type_iter_step_cand; eauto).
  assert (HI1 : muIPV_nd G Delta
                  (FmImp (FmSub TyN1 TyN1
                            (TmNorm (iter_step_cand FPropFm TyTwo v (eval_prop_step nu) TmTrue))
                            (TmNorm TmTrue))
                         (FmEq TyTwo
                            (TmEvalProp (TmIn FPropFm v) nu)
                            (iter_step_cand FPropFm TyTwo v (eval_prop_step nu) TmTrue))))
    by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G FPropFm TyTwo TyTwo v (eval_prop_step nu) TmTrue eq_refl eq_refl Hv Hst Htt)]).
  assert (Hle : muIPV_nd G Delta
                  (FmSub TyN1 TyN1
                    (TmNorm (iter_step_cand FPropFm TyTwo v (eval_prop_step nu) TmTrue))
                    (TmNorm TmTrue))).
  { eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact (norm_TyTwo_eq_2_nd G Delta _ HDel Hcand_t) |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact (norm_TyTwo_eq_2_nd G Delta _ HDel Htt) |].
    apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_nat_tally; exact Hctx]. }
  pose proof (ND_ImpE _ _ _ _ _ _ HI1 Hle) as Heq.
  replace (iter_step_cand FPropFm TyTwo v (eval_prop_step nu) TmTrue)
    with (tm_subst0 (TmMap FPropFm v [TmEvalProp (TmVar 0) (tm_shift nu)]) (eval_prop_step nu)) in Heq;
    [exact Heq |].
  unfold iter_step_cand, TmEvalProp; rewrite tm_ren_eval_prop_step; reflexivity.
Qed.

(** Unconditional Tarski truth equations for [\mathsf{eval}(\alpha, \nu)] in [\mu\mathsf{IPV}]: *)

Lemma eval_prop_atom_nd : forall G Delta p nu,
  Forall (wf_fm G) Delta ->
  has_type G p TyW2 ->
  has_type G nu TyVal ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmEvalProp (TmPropAtom p) nu) (TmLookupVal p nu)).
Proof.
  intros G Delta p nu HDel Hp Hnu.
  pose proof (has_type_wf_ctx _ _ _ Hp) as Hctx.
  set (ebr := TmEvalProp (TmVar 0) (tm_shift nu)).
  assert (Hebr : has_type_branches G [TyPropFm] [TyTwo] [ebr]).
  { apply TB_Cons; [| apply TB_Nil].
    apply has_type_EvalProp;
      [ apply T_Var; [solve_ctx | reflexivity]
      | apply has_type_weaken; [reflexivity | exact Hnu] ]. }
  assert (Hv : has_type G (TmInl TyPropL TyPropR (TmInl TyW2 TyPropFm p)) (unfold_mu FPropFm))
    by (change (unfold_mu FPropFm) with (TySum TyPropL TyPropR);
        apply T_Inl; [reflexivity | apply T_Inl; [reflexivity | exact Hp]]).
  pose proof (eval_prop_in_beta_nd G Delta _ nu HDel Hv Hnu) as Hbeta; fold ebr in Hbeta.
  assert (Hm1 : muIPV_nd G Delta
    (FmEq (TySum TyEvalL TyEvalR)
      (TmMap FPropFm (TmInl TyPropL TyPropR (TmInl TyW2 TyPropFm p)) [ebr])
      (TmInl TyEvalL TyEvalR (TmMap (TySum TyW2 (TyVar 0)) (TmInl TyW2 TyPropFm p) [ebr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumL Intuitionistic G (TySum TyW2 (TyVar 0))
             (TySum (TyProd (TyVar 0) (TyVar 0)) (TyProd (TyVar 0) (TyVar 0)))
             [TyPropFm] [TyTwo] [ebr] (TmInl TyW2 TyPropFm p)
             Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hebr
             (T_Inl G TyW2 TyPropFm p eq_refl Hp)). }
  assert (Hm2 : muIPV_nd G Delta
    (FmEq TyEvalL
      (TmMap (TySum TyW2 (TyVar 0)) (TmInl TyW2 TyPropFm p) [ebr])
      (TmInl TyW2 TyTwo (TmMap TyW2 p [ebr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumL Intuitionistic G TyW2 (TyVar 0)
             [TyPropFm] [TyTwo] [ebr] p
             Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hebr Hp). }
  assert (Hm3 : muIPV_nd G Delta (FmEq TyW2 (TmMap TyW2 p [ebr]) p))
    by (apply (map_closed_id_nd TyW2 G Delta [TyPropFm] [TyTwo] [ebr] p eq_refl eq_refl eq_refl eq_refl HDel Hebr Hp)).
  assert (Hf_in1 : has_type (TyW2 :: G) (TmInl TyEvalL TyEvalR (TmInl TyW2 TyTwo (TmVar 0))) (TySum TyEvalL TyEvalR))
    by (apply T_Inl; [reflexivity | apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]).
  assert (Hf_in2 : has_type (TyEvalL :: G) (TmInl TyEvalL TyEvalR (TmVar 0)) (TySum TyEvalL TyEvalR))
    by (apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyEvalL _ _ _ _ Hf_in2 Hm2) as Hc2; unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2.
  pose proof (ipv_eq_cong G Delta TyW2 _ _ _ _ Hf_in1 Hm3) as Hc3; unfold tm_subst0 in Hc3; cbn [tm_subst scons] in Hc3.
  assert (Hmap_eq : muIPV_nd G Delta
    (FmEq (TySum TyEvalL TyEvalR)
      (TmMap FPropFm (TmInl TyPropL TyPropR (TmInl TyW2 TyPropFm p)) [ebr])
      (TmInl TyEvalL TyEvalR (TmInl TyW2 TyTwo p))))
    by (eapply ipv_eq_trans; [exact Hm1 | eapply ipv_eq_trans; [exact Hc2 | exact Hc3]]).
  pose proof (ipv_eq_cong G Delta (TySum TyEvalL TyEvalR) TyTwo (eval_prop_step nu) _ _
                (has_type_eval_prop_step G nu Hnu) Hmap_eq) as Hstep_eq.
  eapply ipv_eq_trans; [exact Hbeta | eapply ipv_eq_trans; [exact Hstep_eq |]].
  unfold eval_prop_step, tm_subst0; cbn [tm_subst scons]; rewrite tm_subst_LookupVal;
    cbn [tm_subst up_tm scons]; rewrite !up_tm_tm_shift, tm_subst_scons_shift.
  assert (Hb1 : muIPV_nd G Delta
    (FmEq TyTwo
      (TmCase (TmInl TyEvalL TyEvalR (TmInl TyW2 TyTwo p))
        (TmCase (TmVar 0) (TmLookupVal (TmVar 0) (tm_shift (tm_shift nu))) (TmNotB (TmVar 0)))
        (TmCase (TmVar 0) (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
      (TmCase (TmInl TyW2 TyTwo p) (TmLookupVal (TmVar 0) (tm_shift nu)) (TmNotB (TmVar 0))))).
  { pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
      (Ax_D3_BetaL Intuitionistic G TyEvalL TyEvalR TyTwo (TmInl TyW2 TyTwo p)
        (TmCase (TmVar 0) (TmLookupVal (TmVar 0) (tm_shift (tm_shift nu))) (TmNotB (TmVar 0)))
        (TmCase (TmVar 0) (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
        eq_refl (T_Inl G TyW2 TyTwo p eq_refl Hp)
        (T_Case (TyEvalL :: G) (TmVar 0) _ _ TyW2 TyTwo TyTwo
           (T_Var (TyEvalL :: G) 0 TyEvalL ltac:(solve_ctx) eq_refl)
           (has_type_LookupVal (TyW2 :: TyEvalL :: G) (TmVar 0) _
              (T_Var (TyW2 :: TyEvalL :: G) 0 TyW2 ltac:(solve_ctx) eq_refl)
              (has_type_weaken _ TyW2 _ _ eq_refl (has_type_weaken _ TyEvalL _ _ eq_refl Hnu)))
           (has_type_NotB (TyTwo :: TyEvalL :: G) (TmVar 0)
              (T_Var (TyTwo :: TyEvalL :: G) 0 TyTwo ltac:(solve_ctx) eq_refl)))
        (T_Case (TyEvalR :: G) (TmVar 0) _ _ TyEvalPair TyEvalPair TyTwo
           (T_Var (TyEvalR :: G) 0 TyEvalR ltac:(solve_ctx) eq_refl)
           (has_type_AndB (TyEvalPair :: TyEvalR :: G) _ _
              (T_Fst _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))
              (T_Snd _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl)))
           (has_type_OrB (TyEvalPair :: TyEvalR :: G) _ _
              (T_Fst _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))
              (T_Snd _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl)))))) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst scons] in Hax; rewrite tm_subst_LookupVal in Hax;
      cbn [tm_subst up_tm scons] in Hax; rewrite up_tm_tm_shift, tm_subst_scons_shift in Hax; exact Hax. }
  eapply ipv_eq_trans; [exact Hb1 |].
  pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
    (Ax_D3_BetaL Intuitionistic G TyW2 TyTwo TyTwo p
      (TmLookupVal (TmVar 0) (tm_shift nu)) (TmNotB (TmVar 0))
      eq_refl Hp
      (has_type_LookupVal (TyW2 :: G) (TmVar 0) (tm_shift nu)
         (T_Var (TyW2 :: G) 0 TyW2 ltac:(solve_ctx) eq_refl)
         (has_type_weaken G TyW2 nu TyVal eq_refl Hnu))
      (has_type_NotB (TyTwo :: G) (TmVar 0)
         (T_Var (TyTwo :: G) 0 TyTwo ltac:(solve_ctx) eq_refl)))) as Hb2.
  unfold tm_subst0 in Hb2; rewrite tm_subst_LookupVal in Hb2; cbn [tm_subst scons] in Hb2;
    rewrite tm_subst_scons_shift in Hb2; exact Hb2.
Qed.

Lemma eval_prop_neg_nd : forall G Delta a nu,
  Forall (wf_fm G) Delta ->
  has_type G a TyPropFm ->
  has_type G nu TyVal ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmEvalProp (TmPropNeg a) nu) (TmNotB (TmEvalProp a nu))).
Proof.
  intros G Delta a nu HDel Ha Hnu.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  set (ebr := TmEvalProp (TmVar 0) (tm_shift nu)).
  assert (Hebr : has_type_branches G [TyPropFm] [TyTwo] [ebr]).
  { apply TB_Cons; [| apply TB_Nil].
    apply has_type_EvalProp;
      [ apply T_Var; [solve_ctx | reflexivity]
      | apply has_type_weaken; [reflexivity | exact Hnu] ]. }
  assert (Hv : has_type G (TmInl TyPropL TyPropR (TmInr TyW2 TyPropFm a)) (unfold_mu FPropFm))
    by (change (unfold_mu FPropFm) with (TySum TyPropL TyPropR);
        apply T_Inl; [reflexivity | apply T_Inr; [reflexivity | exact Ha]]).
  pose proof (eval_prop_in_beta_nd G Delta _ nu HDel Hv Hnu) as Hbeta; fold ebr in Hbeta.
  assert (Hm1 : muIPV_nd G Delta
    (FmEq (TySum TyEvalL TyEvalR)
      (TmMap FPropFm (TmInl TyPropL TyPropR (TmInr TyW2 TyPropFm a)) [ebr])
      (TmInl TyEvalL TyEvalR (TmMap (TySum TyW2 (TyVar 0)) (TmInr TyW2 TyPropFm a) [ebr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumL Intuitionistic G (TySum TyW2 (TyVar 0))
             (TySum (TyProd (TyVar 0) (TyVar 0)) (TyProd (TyVar 0) (TyVar 0)))
             [TyPropFm] [TyTwo] [ebr] (TmInr TyW2 TyPropFm a)
             Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hebr
             (T_Inr G TyW2 TyPropFm a eq_refl Ha)). }
  assert (Hm2 : muIPV_nd G Delta
    (FmEq TyEvalL
      (TmMap (TySum TyW2 (TyVar 0)) (TmInr TyW2 TyPropFm a) [ebr])
      (TmInr TyW2 TyTwo (TmMap (TyVar 0) a [ebr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumR Intuitionistic G TyW2 (TyVar 0)
             [TyPropFm] [TyTwo] [ebr] a
             Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hebr Ha). }
  assert (Hm3 : muIPV_nd G Delta (FmEq TyTwo (TmMap (TyVar 0) a [ebr]) (TmEvalProp a nu))).
  { pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
      (Ax_D5_Var Intuitionistic G [TyPropFm] [TyTwo] [ebr] 0 TyPropFm TyTwo ebr a
         Hctx eq_refl eq_refl eq_refl Hebr eq_refl eq_refl eq_refl Ha)) as Hv0.
    unfold ebr, tm_subst0 in Hv0; rewrite tm_subst_EvalProp in Hv0; cbn [tm_subst scons] in Hv0;
      rewrite tm_subst_scons_shift in Hv0; exact Hv0. }
  assert (Hf_in1 : has_type (TyTwo :: G) (TmInl TyEvalL TyEvalR (TmInr TyW2 TyTwo (TmVar 0))) (TySum TyEvalL TyEvalR))
    by (apply T_Inl; [reflexivity | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]).
  assert (Hf_in2 : has_type (TyEvalL :: G) (TmInl TyEvalL TyEvalR (TmVar 0)) (TySum TyEvalL TyEvalR))
    by (apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyEvalL _ _ _ _ Hf_in2 Hm2) as Hc2; unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2.
  pose proof (ipv_eq_cong G Delta TyTwo _ _ _ _ Hf_in1 Hm3) as Hc3; unfold tm_subst0 in Hc3; cbn [tm_subst scons] in Hc3.
  assert (Hmap_eq : muIPV_nd G Delta
    (FmEq (TySum TyEvalL TyEvalR)
      (TmMap FPropFm (TmInl TyPropL TyPropR (TmInr TyW2 TyPropFm a)) [ebr])
      (TmInl TyEvalL TyEvalR (TmInr TyW2 TyTwo (TmEvalProp a nu)))))
    by (eapply ipv_eq_trans; [exact Hm1 | eapply ipv_eq_trans; [exact Hc2 | exact Hc3]]).
  pose proof (ipv_eq_cong G Delta (TySum TyEvalL TyEvalR) TyTwo (eval_prop_step nu) _ _
                (has_type_eval_prop_step G nu Hnu) Hmap_eq) as Hstep_eq.
  eapply ipv_eq_trans; [exact Hbeta | eapply ipv_eq_trans; [exact Hstep_eq |]].
  set (ea := TmEvalProp a nu).
  assert (Hea : has_type G ea TyTwo) by (apply has_type_EvalProp; auto).
  unfold eval_prop_step, tm_subst0; cbn [tm_subst scons]; rewrite tm_subst_LookupVal;
    cbn [tm_subst up_tm scons]; rewrite !up_tm_tm_shift, tm_subst_scons_shift.
  assert (Hb1 : muIPV_nd G Delta
    (FmEq TyTwo
      (TmCase (TmInl TyEvalL TyEvalR (TmInr TyW2 TyTwo ea))
        (TmCase (TmVar 0) (TmLookupVal (TmVar 0) (tm_shift (tm_shift nu))) (TmNotB (TmVar 0)))
        (TmCase (TmVar 0) (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
      (TmCase (TmInr TyW2 TyTwo ea) (TmLookupVal (TmVar 0) (tm_shift nu)) (TmNotB (TmVar 0))))).
  { pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
      (Ax_D3_BetaL Intuitionistic G TyEvalL TyEvalR TyTwo (TmInr TyW2 TyTwo ea)
        (TmCase (TmVar 0) (TmLookupVal (TmVar 0) (tm_shift (tm_shift nu))) (TmNotB (TmVar 0)))
        (TmCase (TmVar 0) (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
        eq_refl (T_Inr G TyW2 TyTwo ea eq_refl Hea)
        (T_Case (TyEvalL :: G) (TmVar 0) _ _ TyW2 TyTwo TyTwo
           (T_Var (TyEvalL :: G) 0 TyEvalL ltac:(solve_ctx) eq_refl)
           (has_type_LookupVal (TyW2 :: TyEvalL :: G) (TmVar 0) _
              (T_Var (TyW2 :: TyEvalL :: G) 0 TyW2 ltac:(solve_ctx) eq_refl)
              (has_type_weaken _ TyW2 _ _ eq_refl (has_type_weaken _ TyEvalL _ _ eq_refl Hnu)))
           (has_type_NotB (TyTwo :: TyEvalL :: G) (TmVar 0)
              (T_Var (TyTwo :: TyEvalL :: G) 0 TyTwo ltac:(solve_ctx) eq_refl)))
        (T_Case (TyEvalR :: G) (TmVar 0) _ _ TyEvalPair TyEvalPair TyTwo
           (T_Var (TyEvalR :: G) 0 TyEvalR ltac:(solve_ctx) eq_refl)
           (has_type_AndB (TyEvalPair :: TyEvalR :: G) _ _
              (T_Fst _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))
              (T_Snd _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl)))
           (has_type_OrB (TyEvalPair :: TyEvalR :: G) _ _
              (T_Fst _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))
              (T_Snd _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl)))))) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst scons] in Hax; rewrite tm_subst_LookupVal in Hax;
      cbn [tm_subst up_tm scons] in Hax; rewrite up_tm_tm_shift, tm_subst_scons_shift in Hax; exact Hax. }
  eapply ipv_eq_trans; [exact Hb1 |].
  pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
    (Ax_D3_BetaR Intuitionistic G TyW2 TyTwo TyTwo ea
      (TmLookupVal (TmVar 0) (tm_shift nu)) (TmNotB (TmVar 0))
      eq_refl Hea
      (has_type_LookupVal (TyW2 :: G) (TmVar 0) (tm_shift nu)
         (T_Var (TyW2 :: G) 0 TyW2 ltac:(solve_ctx) eq_refl)
         (has_type_weaken G TyW2 nu TyVal eq_refl Hnu))
      (has_type_NotB (TyTwo :: G) (TmVar 0)
         (T_Var (TyTwo :: G) 0 TyTwo ltac:(solve_ctx) eq_refl)))) as Hb2.
  unfold tm_subst0 in Hb2; cbn [tm_subst scons TmNotB TmTrue TmFalse] in Hb2; exact Hb2.
Qed.

Lemma eval_prop_conj_nd : forall G Delta a b nu,
  Forall (wf_fm G) Delta ->
  has_type G a TyPropFm ->
  has_type G b TyPropFm ->
  has_type G nu TyVal ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmEvalProp (TmPropConj a b) nu)
                (TmAndB (TmEvalProp a nu) (TmEvalProp b nu))).
Proof.
  intros G Delta a b nu HDel Ha Hb Hnu.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  set (ebr := TmEvalProp (TmVar 0) (tm_shift nu)).
  assert (Hebr : has_type_branches G [TyPropFm] [TyTwo] [ebr]).
  { apply TB_Cons; [| apply TB_Nil].
    apply has_type_EvalProp;
      [ apply T_Var; [solve_ctx | reflexivity]
      | apply has_type_weaken; [reflexivity | exact Hnu] ]. }
  assert (Hv : has_type G (TmInr TyPropL TyPropR (TmInl TyPropPair TyPropPair (TmPair a b))) (unfold_mu FPropFm))
    by (change (unfold_mu FPropFm) with (TySum TyPropL TyPropR);
        apply T_Inr; [reflexivity | apply T_Inl; [reflexivity | apply T_Pair; auto]]).
  pose proof (eval_prop_in_beta_nd G Delta _ nu HDel Hv Hnu) as Hbeta; fold ebr in Hbeta.
  assert (Hm1 : muIPV_nd G Delta
    (FmEq (TySum TyEvalL TyEvalR)
      (TmMap FPropFm (TmInr TyPropL TyPropR (TmInl TyPropPair TyPropPair (TmPair a b))) [ebr])
      (TmInr TyEvalL TyEvalR
        (TmMap (TySum (TyProd (TyVar 0) (TyVar 0)) (TyProd (TyVar 0) (TyVar 0)))
          (TmInl TyPropPair TyPropPair (TmPair a b)) [ebr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumR Intuitionistic G (TySum TyW2 (TyVar 0))
             (TySum (TyProd (TyVar 0) (TyVar 0)) (TyProd (TyVar 0) (TyVar 0)))
             [TyPropFm] [TyTwo] [ebr] (TmInl TyPropPair TyPropPair (TmPair a b))
             Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hebr
             (T_Inl G TyPropPair TyPropPair (TmPair a b) eq_refl (T_Pair G a b TyPropFm TyPropFm Ha Hb))). }
  assert (Hm2 : muIPV_nd G Delta
    (FmEq TyEvalR
      (TmMap (TySum (TyProd (TyVar 0) (TyVar 0)) (TyProd (TyVar 0) (TyVar 0)))
        (TmInl TyPropPair TyPropPair (TmPair a b)) [ebr])
      (TmInl TyEvalPair TyEvalPair (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair a b) [ebr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumL Intuitionistic G (TyProd (TyVar 0) (TyVar 0)) (TyProd (TyVar 0) (TyVar 0))
             [TyPropFm] [TyTwo] [ebr] (TmPair a b)
             Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hebr
             (T_Pair G a b TyPropFm TyPropFm Ha Hb)). }
  assert (Hm3 : muIPV_nd G Delta
    (FmEq TyEvalPair
      (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair a b) [ebr])
      (TmPair (TmEvalProp a nu) (TmEvalProp b nu)))).
  { assert (Hmp : muIPV_nd G Delta
      (FmEq TyEvalPair
        (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair a b) [ebr])
        (TmPair (TmMap (TyVar 0) a [ebr]) (TmMap (TyVar 0) b [ebr]))))
      by (apply ND_Ax; [exact HDel | exact (Ax_D5_Prod Intuitionistic G (TyVar 0) (TyVar 0) [TyPropFm] [TyTwo] [ebr] a b Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hebr Ha Hb)]).
    pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
      (Ax_D5_Var Intuitionistic G [TyPropFm] [TyTwo] [ebr] 0 TyPropFm TyTwo ebr a Hctx eq_refl eq_refl eq_refl Hebr eq_refl eq_refl eq_refl Ha)) as Hva.
    pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
      (Ax_D5_Var Intuitionistic G [TyPropFm] [TyTwo] [ebr] 0 TyPropFm TyTwo ebr b Hctx eq_refl eq_refl eq_refl Hebr eq_refl eq_refl eq_refl Hb)) as Hvb.
    unfold ebr, tm_subst0 in Hva, Hvb; rewrite tm_subst_EvalProp in Hva, Hvb;
      cbn [tm_subst scons] in Hva, Hvb; rewrite tm_subst_scons_shift in Hva, Hvb.
    eapply ipv_eq_trans; [exact Hmp | apply ipv_pair_cong_nd; [exact Hva | exact Hvb]]. }
  assert (Hf_in1 : has_type (TyEvalPair :: G) (TmInr TyEvalL TyEvalR (TmInl TyEvalPair TyEvalPair (TmVar 0))) (TySum TyEvalL TyEvalR))
    by (apply T_Inr; [reflexivity | apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]).
  assert (Hf_in2 : has_type (TyEvalR :: G) (TmInr TyEvalL TyEvalR (TmVar 0)) (TySum TyEvalL TyEvalR))
    by (apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyEvalR _ _ _ _ Hf_in2 Hm2) as Hc2; unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2.
  pose proof (ipv_eq_cong G Delta TyEvalPair _ _ _ _ Hf_in1 Hm3) as Hc3; unfold tm_subst0 in Hc3; cbn [tm_subst scons] in Hc3.
  assert (Hmap_eq : muIPV_nd G Delta
    (FmEq (TySum TyEvalL TyEvalR)
      (TmMap FPropFm (TmInr TyPropL TyPropR (TmInl TyPropPair TyPropPair (TmPair a b))) [ebr])
      (TmInr TyEvalL TyEvalR (TmInl TyEvalPair TyEvalPair (TmPair (TmEvalProp a nu) (TmEvalProp b nu))))))
    by (eapply ipv_eq_trans; [exact Hm1 | eapply ipv_eq_trans; [exact Hc2 | exact Hc3]]).
  pose proof (ipv_eq_cong G Delta (TySum TyEvalL TyEvalR) TyTwo (eval_prop_step nu) _ _
                (has_type_eval_prop_step G nu Hnu) Hmap_eq) as Hstep_eq.
  eapply ipv_eq_trans; [exact Hbeta | eapply ipv_eq_trans; [exact Hstep_eq |]].
  set (ea := TmEvalProp a nu); set (eb := TmEvalProp b nu).
  assert (Hea : has_type G ea TyTwo) by (apply has_type_EvalProp; auto).
  assert (Heb : has_type G eb TyTwo) by (apply has_type_EvalProp; auto).
  assert (Hpab : has_type G (TmPair ea eb) TyEvalPair) by (apply T_Pair; auto).
  unfold eval_prop_step, tm_subst0; cbn [tm_subst scons]; rewrite tm_subst_LookupVal;
    cbn [tm_subst up_tm scons]; rewrite !up_tm_tm_shift, tm_subst_scons_shift.
  assert (Hb1 : muIPV_nd G Delta
    (FmEq TyTwo
      (TmCase (TmInr TyEvalL TyEvalR (TmInl TyEvalPair TyEvalPair (TmPair ea eb)))
        (TmCase (TmVar 0) (TmLookupVal (TmVar 0) (tm_shift (tm_shift nu))) (TmNotB (TmVar 0)))
        (TmCase (TmVar 0) (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
      (TmCase (TmInl TyEvalPair TyEvalPair (TmPair ea eb))
        (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))
        (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))).
  { pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
      (Ax_D3_BetaR Intuitionistic G TyEvalL TyEvalR TyTwo (TmInl TyEvalPair TyEvalPair (TmPair ea eb))
        (TmCase (TmVar 0) (TmLookupVal (TmVar 0) (tm_shift (tm_shift nu))) (TmNotB (TmVar 0)))
        (TmCase (TmVar 0) (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
        eq_refl (T_Inl G TyEvalPair TyEvalPair (TmPair ea eb) eq_refl Hpab)
        (T_Case (TyEvalL :: G) (TmVar 0) _ _ TyW2 TyTwo TyTwo
           (T_Var (TyEvalL :: G) 0 TyEvalL ltac:(solve_ctx) eq_refl)
           (has_type_LookupVal (TyW2 :: TyEvalL :: G) (TmVar 0) _
              (T_Var (TyW2 :: TyEvalL :: G) 0 TyW2 ltac:(solve_ctx) eq_refl)
              (has_type_weaken _ TyW2 _ _ eq_refl (has_type_weaken _ TyEvalL _ _ eq_refl Hnu)))
           (has_type_NotB (TyTwo :: TyEvalL :: G) (TmVar 0)
              (T_Var (TyTwo :: TyEvalL :: G) 0 TyTwo ltac:(solve_ctx) eq_refl)))
        (T_Case (TyEvalR :: G) (TmVar 0) _ _ TyEvalPair TyEvalPair TyTwo
           (T_Var (TyEvalR :: G) 0 TyEvalR ltac:(solve_ctx) eq_refl)
           (has_type_AndB (TyEvalPair :: TyEvalR :: G) _ _
              (T_Fst _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))
              (T_Snd _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl)))
           (has_type_OrB (TyEvalPair :: TyEvalR :: G) _ _
              (T_Fst _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))
              (T_Snd _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl)))))) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst scons] in Hax; exact Hax. }
  eapply ipv_eq_trans; [exact Hb1 |].
  pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
    (Ax_D3_BetaL Intuitionistic G TyEvalPair TyEvalPair TyTwo (TmPair ea eb)
      (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))
      (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))
      eq_refl Hpab
      (has_type_AndB (TyEvalPair :: G) _ _
         (T_Fst _ _ _ _ (T_Var (TyEvalPair :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))
         (T_Snd _ _ _ _ (T_Var (TyEvalPair :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl)))
      (has_type_OrB (TyEvalPair :: G) _ _
         (T_Fst _ _ _ _ (T_Var (TyEvalPair :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))
         (T_Snd _ _ _ _ (T_Var (TyEvalPair :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))))) as Hb2.
  unfold tm_subst0, TmAndB in Hb2; cbn [tm_subst up_tm scons TmFalse] in Hb2.
  eapply ipv_eq_trans; [exact Hb2 |].
  assert (Hfst : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair ea eb)) ea))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyTwo TyTwo ea eb Hea Heb)]).
  assert (Hsnd : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmPair ea eb)) eb))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyTwo ea eb Hea Heb)]).
  assert (Hf_a1 : has_type (TyTwo :: G) (TmAndB (TmVar 0) (tm_shift (TmSnd (TmPair ea eb)))) TyTwo)
    by (apply has_type_AndB; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Snd; exact Hpab]]).
  assert (Hf_a2 : has_type (TyTwo :: G) (TmAndB (tm_shift ea) (TmVar 0)) TyTwo)
    by (apply has_type_AndB; [apply has_type_weaken; [reflexivity | exact Hea] | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf_a1 Hfst) as Ha1.
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf_a2 Hsnd) as Ha2.
  unfold tm_subst0, TmAndB in Ha1, Ha2; cbn [tm_subst up_tm scons TmFalse] in Ha1, Ha2;
    rewrite !up_tm_tm_shift, !tm_subst_scons_shift in Ha1, Ha2.
  eapply ipv_eq_trans; [exact Ha1 | exact Ha2].
Qed.

Lemma eval_prop_disj_nd : forall G Delta a b nu,
  Forall (wf_fm G) Delta ->
  has_type G a TyPropFm ->
  has_type G b TyPropFm ->
  has_type G nu TyVal ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmEvalProp (TmPropDisj a b) nu)
                (TmOrB (TmEvalProp a nu) (TmEvalProp b nu))).
Proof.
  intros G Delta a b nu HDel Ha Hb Hnu.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  set (ebr := TmEvalProp (TmVar 0) (tm_shift nu)).
  assert (Hebr : has_type_branches G [TyPropFm] [TyTwo] [ebr]).
  { apply TB_Cons; [| apply TB_Nil].
    apply has_type_EvalProp;
      [ apply T_Var; [solve_ctx | reflexivity]
      | apply has_type_weaken; [reflexivity | exact Hnu] ]. }
  assert (Hv : has_type G (TmInr TyPropL TyPropR (TmInr TyPropPair TyPropPair (TmPair a b))) (unfold_mu FPropFm))
    by (change (unfold_mu FPropFm) with (TySum TyPropL TyPropR);
        apply T_Inr; [reflexivity | apply T_Inr; [reflexivity | apply T_Pair; auto]]).
  pose proof (eval_prop_in_beta_nd G Delta _ nu HDel Hv Hnu) as Hbeta; fold ebr in Hbeta.
  assert (Hm1 : muIPV_nd G Delta
    (FmEq (TySum TyEvalL TyEvalR)
      (TmMap FPropFm (TmInr TyPropL TyPropR (TmInr TyPropPair TyPropPair (TmPair a b))) [ebr])
      (TmInr TyEvalL TyEvalR
        (TmMap (TySum (TyProd (TyVar 0) (TyVar 0)) (TyProd (TyVar 0) (TyVar 0)))
          (TmInr TyPropPair TyPropPair (TmPair a b)) [ebr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumR Intuitionistic G (TySum TyW2 (TyVar 0))
             (TySum (TyProd (TyVar 0) (TyVar 0)) (TyProd (TyVar 0) (TyVar 0)))
             [TyPropFm] [TyTwo] [ebr] (TmInr TyPropPair TyPropPair (TmPair a b))
             Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hebr
             (T_Inr G TyPropPair TyPropPair (TmPair a b) eq_refl (T_Pair G a b TyPropFm TyPropFm Ha Hb))). }
  assert (Hm2 : muIPV_nd G Delta
    (FmEq TyEvalR
      (TmMap (TySum (TyProd (TyVar 0) (TyVar 0)) (TyProd (TyVar 0) (TyVar 0)))
        (TmInr TyPropPair TyPropPair (TmPair a b)) [ebr])
      (TmInr TyEvalPair TyEvalPair (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair a b) [ebr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumR Intuitionistic G (TyProd (TyVar 0) (TyVar 0)) (TyProd (TyVar 0) (TyVar 0))
             [TyPropFm] [TyTwo] [ebr] (TmPair a b)
             Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hebr
             (T_Pair G a b TyPropFm TyPropFm Ha Hb)). }
  assert (Hm3 : muIPV_nd G Delta
    (FmEq TyEvalPair
      (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair a b) [ebr])
      (TmPair (TmEvalProp a nu) (TmEvalProp b nu)))).
  { assert (Hmp : muIPV_nd G Delta
      (FmEq TyEvalPair
        (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair a b) [ebr])
        (TmPair (TmMap (TyVar 0) a [ebr]) (TmMap (TyVar 0) b [ebr]))))
      by (apply ND_Ax; [exact HDel | exact (Ax_D5_Prod Intuitionistic G (TyVar 0) (TyVar 0) [TyPropFm] [TyTwo] [ebr] a b Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hebr Ha Hb)]).
    pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
      (Ax_D5_Var Intuitionistic G [TyPropFm] [TyTwo] [ebr] 0 TyPropFm TyTwo ebr a Hctx eq_refl eq_refl eq_refl Hebr eq_refl eq_refl eq_refl Ha)) as Hva.
    pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
      (Ax_D5_Var Intuitionistic G [TyPropFm] [TyTwo] [ebr] 0 TyPropFm TyTwo ebr b Hctx eq_refl eq_refl eq_refl Hebr eq_refl eq_refl eq_refl Hb)) as Hvb.
    unfold ebr, tm_subst0 in Hva, Hvb; rewrite tm_subst_EvalProp in Hva, Hvb;
      cbn [tm_subst scons] in Hva, Hvb; rewrite tm_subst_scons_shift in Hva, Hvb.
    eapply ipv_eq_trans; [exact Hmp | apply ipv_pair_cong_nd; [exact Hva | exact Hvb]]. }
  assert (Hf_in1 : has_type (TyEvalPair :: G) (TmInr TyEvalL TyEvalR (TmInr TyEvalPair TyEvalPair (TmVar 0))) (TySum TyEvalL TyEvalR))
    by (apply T_Inr; [reflexivity | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]).
  assert (Hf_in2 : has_type (TyEvalR :: G) (TmInr TyEvalL TyEvalR (TmVar 0)) (TySum TyEvalL TyEvalR))
    by (apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyEvalR _ _ _ _ Hf_in2 Hm2) as Hc2; unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2.
  pose proof (ipv_eq_cong G Delta TyEvalPair _ _ _ _ Hf_in1 Hm3) as Hc3; unfold tm_subst0 in Hc3; cbn [tm_subst scons] in Hc3.
  assert (Hmap_eq : muIPV_nd G Delta
    (FmEq (TySum TyEvalL TyEvalR)
      (TmMap FPropFm (TmInr TyPropL TyPropR (TmInr TyPropPair TyPropPair (TmPair a b))) [ebr])
      (TmInr TyEvalL TyEvalR (TmInr TyEvalPair TyEvalPair (TmPair (TmEvalProp a nu) (TmEvalProp b nu))))))
    by (eapply ipv_eq_trans; [exact Hm1 | eapply ipv_eq_trans; [exact Hc2 | exact Hc3]]).
  pose proof (ipv_eq_cong G Delta (TySum TyEvalL TyEvalR) TyTwo (eval_prop_step nu) _ _
                (has_type_eval_prop_step G nu Hnu) Hmap_eq) as Hstep_eq.
  eapply ipv_eq_trans; [exact Hbeta | eapply ipv_eq_trans; [exact Hstep_eq |]].
  set (ea := TmEvalProp a nu); set (eb := TmEvalProp b nu).
  assert (Hea : has_type G ea TyTwo) by (apply has_type_EvalProp; auto).
  assert (Heb : has_type G eb TyTwo) by (apply has_type_EvalProp; auto).
  assert (Hpab : has_type G (TmPair ea eb) TyEvalPair) by (apply T_Pair; auto).
  unfold eval_prop_step, tm_subst0; cbn [tm_subst scons]; rewrite tm_subst_LookupVal;
    cbn [tm_subst up_tm scons]; rewrite !up_tm_tm_shift, tm_subst_scons_shift.
  assert (Hb1 : muIPV_nd G Delta
    (FmEq TyTwo
      (TmCase (TmInr TyEvalL TyEvalR (TmInr TyEvalPair TyEvalPair (TmPair ea eb)))
        (TmCase (TmVar 0) (TmLookupVal (TmVar 0) (tm_shift (tm_shift nu))) (TmNotB (TmVar 0)))
        (TmCase (TmVar 0) (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
      (TmCase (TmInr TyEvalPair TyEvalPair (TmPair ea eb))
        (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))
        (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))).
  { pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
      (Ax_D3_BetaR Intuitionistic G TyEvalL TyEvalR TyTwo (TmInr TyEvalPair TyEvalPair (TmPair ea eb))
        (TmCase (TmVar 0) (TmLookupVal (TmVar 0) (tm_shift (tm_shift nu))) (TmNotB (TmVar 0)))
        (TmCase (TmVar 0) (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
        eq_refl (T_Inr G TyEvalPair TyEvalPair (TmPair ea eb) eq_refl Hpab)
        (T_Case (TyEvalL :: G) (TmVar 0) _ _ TyW2 TyTwo TyTwo
           (T_Var (TyEvalL :: G) 0 TyEvalL ltac:(solve_ctx) eq_refl)
           (has_type_LookupVal (TyW2 :: TyEvalL :: G) (TmVar 0) _
              (T_Var (TyW2 :: TyEvalL :: G) 0 TyW2 ltac:(solve_ctx) eq_refl)
              (has_type_weaken _ TyW2 _ _ eq_refl (has_type_weaken _ TyEvalL _ _ eq_refl Hnu)))
           (has_type_NotB (TyTwo :: TyEvalL :: G) (TmVar 0)
              (T_Var (TyTwo :: TyEvalL :: G) 0 TyTwo ltac:(solve_ctx) eq_refl)))
        (T_Case (TyEvalR :: G) (TmVar 0) _ _ TyEvalPair TyEvalPair TyTwo
           (T_Var (TyEvalR :: G) 0 TyEvalR ltac:(solve_ctx) eq_refl)
           (has_type_AndB (TyEvalPair :: TyEvalR :: G) _ _
              (T_Fst _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))
              (T_Snd _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl)))
           (has_type_OrB (TyEvalPair :: TyEvalR :: G) _ _
              (T_Fst _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))
              (T_Snd _ _ _ _ (T_Var (TyEvalPair :: TyEvalR :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl)))))) as Hax.
    unfold tm_subst0 in Hax; cbn [tm_subst scons] in Hax; exact Hax. }
  eapply ipv_eq_trans; [exact Hb1 |].
  pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
    (Ax_D3_BetaR Intuitionistic G TyEvalPair TyEvalPair TyTwo (TmPair ea eb)
      (TmAndB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))
      (TmOrB (TmFst (TmVar 0)) (TmSnd (TmVar 0)))
      eq_refl Hpab
      (has_type_AndB (TyEvalPair :: G) _ _
         (T_Fst _ _ _ _ (T_Var (TyEvalPair :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))
         (T_Snd _ _ _ _ (T_Var (TyEvalPair :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl)))
      (has_type_OrB (TyEvalPair :: G) _ _
         (T_Fst _ _ _ _ (T_Var (TyEvalPair :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))
         (T_Snd _ _ _ _ (T_Var (TyEvalPair :: G) 0 TyEvalPair ltac:(solve_ctx) eq_refl))))) as Hb2.
  unfold tm_subst0, TmOrB in Hb2; cbn [tm_subst up_tm scons TmTrue] in Hb2.
  eapply ipv_eq_trans; [exact Hb2 |].
  assert (Hfst : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair ea eb)) ea))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyTwo TyTwo ea eb Hea Heb)]).
  assert (Hsnd : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmPair ea eb)) eb))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyTwo ea eb Hea Heb)]).
  assert (Hf_o1 : has_type (TyTwo :: G) (TmOrB (TmVar 0) (tm_shift (TmSnd (TmPair ea eb)))) TyTwo)
    by (apply has_type_OrB; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Snd; exact Hpab]]).
  assert (Hf_o2 : has_type (TyTwo :: G) (TmOrB (tm_shift ea) (TmVar 0)) TyTwo)
    by (apply has_type_OrB; [apply has_type_weaken; [reflexivity | exact Hea] | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf_o1 Hfst) as Ho1.
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf_o2 Hsnd) as Ho2.
  unfold tm_subst0, TmOrB in Ho1, Ho2; cbn [tm_subst up_tm scons TmTrue] in Ho1, Ho2;
    rewrite !up_tm_tm_shift, !tm_subst_scons_shift in Ho1, Ho2.
  eapply ipv_eq_trans; [exact Ho1 | exact Ho2].
Qed.

(* ========================================================================= *)
(** ** Part 2: Reusable List/Rose Induction & Case-Split Combinators, Sequents, and Structural Soundness *)
(* ========================================================================= *)

Lemma ipv_list_ind_nd : forall G Delta tau u phi,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u (TyList tau) ->
  wf_fm (TyList tau :: G) phi ->
  is_Delta0 phi ->
  muIPV_nd G Delta (fm_subst0 (TmNil tau) phi) ->
  muIPV_nd (TyList tau :: tau :: G)
    (fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta))
    (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi) ->
  muIPV_nd G Delta (fm_subst0 u phi).
Proof.
  intros G Delta tau u phi Htau HDel Hu Hphi HD0 Hbase Hstep.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hind : muIPV_nd G Delta (list_ind_fm tau phi))
    by (apply prv_to_ipv; [exact HDel | exact (lemma_3_8_b_list_ind G tau phi Htau Hphi HD0)]).
  assert (HwIH : wf_fm (TyList tau :: tau :: G) (fm_ren (up_ren S) phi)).
  { apply (wf_fm_ren (TyList tau :: G) (TyList tau :: tau :: G) (up_ren S) phi Hphi);
      [solve_ctx | intros [|k] a Hk; exact Hk]. }
  assert (Hstep_fm : muIPV_nd G Delta (list_ind_step_fm tau phi)).
  { unfold list_ind_step_fm.
    apply ND_ForallI; [exact Htau | exact Hctx | exact HDel |].
    apply ND_ForallI; [exact HcL | solve_ctx | apply Forall_map_fm_shift; [exact Htau | exact HDel] |].
    apply ND_ImpI; [exact HwIH | exact Hstep]. }
  pose proof (ND_ImpE _ _ _ _ _ _ Hind (ND_AndI _ _ _ _ _ _ Hbase Hstep_fm)) as Hall.
  exact (ND_ForallE _ _ _ _ _ _ u Hu Hall).
Qed.

Lemma ipv_rose_ind_nd : forall G Delta alpha u phi,
  is_closed alpha = true ->
  Forall (wf_fm G) Delta ->
  has_type G u (TyRose alpha) ->
  wf_fm (TyRose alpha :: G) phi ->
  is_Delta0 phi ->
  muIPV_nd (TyList (TyRose alpha) :: alpha :: G)
    (FmBForallSub (TyRose alpha) (TyList (TyRose alpha)) (TmVar 0)
       (fm_ren (up_ren (fun i => S (S i))) phi)
     :: map fm_shift (map fm_shift Delta))
    (fm_subst (scons (TmRoseNode alpha (TmVar 1) (TmVar 0))
                     (fun i => TmVar (S (S i)))) phi) ->
  muIPV_nd G Delta (fm_subst0 u phi).
Proof.
  intros G Delta alpha u phi Halp HDel Hu Hphi HD0 Hstep.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (R := TyRose alpha).
  pose proof (is_closed_TyRose alpha Halp) as HcR.
  pose proof (is_closed_TyList R HcR) as HcLR.
  assert (Hind : muIPV_nd G Delta (rose_ind_fm alpha phi))
    by (apply prv_to_ipv; [exact HDel | exact (lemma_3_8_d_rose_ind G alpha phi Halp Hphi HD0)]).
  assert (HwIH : wf_fm (TyList R :: alpha :: G)
                   (FmBForallSub R (TyList R) (TmVar 0) (fm_ren (up_ren (fun i => S (S i))) phi))).
  { eapply wf_fm_BForallSub; [exact HcR | apply T_Var; [solve_ctx | reflexivity] |].
    apply (wf_fm_ren (R :: G) (R :: TyList R :: alpha :: G) _ phi Hphi);
      [solve_ctx | intros [|k] a Hk; exact Hk]. }
  assert (Hprem : muIPV_nd G Delta
    (FmForall alpha
      (FmForall (TyList R)
        (FmImp (FmBForallSub R (TyList R) (TmVar 0) (fm_ren (up_ren (fun i => S (S i))) phi))
               (fm_subst (scons (TmRoseNode alpha (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi))))).
  { apply ND_ForallI; [exact Halp | exact Hctx | exact HDel |].
    apply ND_ForallI; [exact HcLR | solve_ctx | apply Forall_map_fm_shift; [exact Halp | exact HDel] |].
    apply ND_ImpI; [exact HwIH | exact Hstep]. }
  pose proof (ND_ImpE _ _ _ _ _ _ Hind Hprem) as Hall.
  exact (ND_ForallE _ _ _ _ _ _ u Hu Hall).
Qed.

(** Constructive head/tail substructure & list decomposition in [\mu\mathsf{IPV}]. *)
Lemma cons_head_sub_nd : forall G Delta tau a ell,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G ell (TyList tau) ->
  muIPV_nd G Delta (FmSub tau (TyList tau) a (TmCons tau a ell)).
Proof.
  intros G Delta tau a ell _ HDel Ha Hell.
  exact (hd_sub_cons_nd G Delta tau a ell HDel Ha Hell).
Qed.

Lemma cons_tail_sub_nd : forall G Delta tau a ell,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G ell (TyList tau) ->
  muIPV_nd G Delta (FmSub (TyList tau) (TyList tau) ell (TmCons tau a ell)).
Proof.
  intros G Delta tau a ell _ HDel Ha Hell.
  exact (tl_sub_cons_nd G Delta tau a ell HDel Ha Hell).
Qed.

Lemma ipv_list_exhaust_nd : forall G Delta tau u chi,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u (TyList tau) ->
  wf_fm G chi ->
  muIPV_nd G (FmEq (TyList tau) u (TmNil tau) :: Delta) chi ->
  muIPV_nd (TyList tau :: tau :: G)
    (FmEq (TyList tau) (tm_shift (tm_shift u)) (TmCons tau (TmVar 1) (TmVar 0))
     :: FmSub tau (TyList tau) (TmVar 1) (tm_shift (tm_shift u))
     :: FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift (tm_shift u))
     :: map fm_shift (map fm_shift Delta))
    (fm_shift (fm_shift chi)) ->
  muIPV_nd G Delta chi.
Proof.
  intros G Delta tau u chi Htau HDel Hu Hchi Hnil Hcons.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (HcP : is_closed (TyProd tau (TyList tau)) = true) by (apply is_closed_Prod; auto).
  assert (Hout : has_type G (TmOut u) (TySum TyOne (TyProd tau (TyList tau))))
    by (rewrite <- unfold_mu_FList; apply T_Out; exact Hu).
  assert (Heta_u : muIPV_nd G Delta (FmEq (TyList tau) (TmIn (FList tau) (TmOut u)) u))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Eta Intuitionistic G (FList tau) u Hu)]).
  assert (Hexh : muIPV_nd G Delta
    (FmOr (FmBExistsSub TyOne (TySum TyOne (TyProd tau (TyList tau))) (TmOut u)
            (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut u))
                  (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))))
          (FmBExistsSub (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau))) (TmOut u)
            (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut u))
                  (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G TyOne (TyProd tau (TyList tau)) (TmOut u) Hout)]).
  eapply ND_OrE; [exact Hexh | |].
  - (* Nil branch *)
    set (ExL := FmBExistsSub TyOne (TySum TyOne (TyProd tau (TyList tau))) (TmOut u)
                  (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut u))
                        (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0)))).
    assert (HwExL : wf_fm G ExL)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact HcP | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExL :: Delta) TyOne (TySum TyOne (TyProd tau (TyList tau))) (TmOut u)
              (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut u))
                    (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))) chi);
      [exact Hchi | exact Hout | apply nd_hyp0; auto |].
    set (G1 := TyOne :: G).
    set (D1 := FmSub TyOne (TySum TyOne (TyProd tau (TyList tau))) (TmVar 0) (tm_shift (TmOut u))
               :: FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut u))
                       (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))
               :: map fm_shift (ExL :: Delta)).
    assert (Hx0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hu1 : has_type G1 (tm_shift u) (TyList tau)) by (apply has_type_weaken; auto).
    assert (Hout1 : has_type G1 (tm_shift (TmOut u)) (TySum TyOne (TyProd tau (TyList tau))))
      by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1).
    { unfold D1; constructor; [apply WF_Sub; auto |].
      constructor; [apply WF_Eq; [exact Hout1 | apply T_Inl; [exact HcP | exact Hx0]] |].
      apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
    assert (Heq_out : muIPV_nd G1 D1
      (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut u))
            (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))))
      by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
    assert (Hunit : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D1_One Intuitionistic G1 (TmVar 0) Hx0)]).
    assert (Hf_inl : has_type (TyOne :: G1)
      (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0)) (TySum TyOne (TyProd tau (TyList tau))))
      by (apply T_Inl; [exact HcP | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 TyOne _ _ _ _ Hf_inl Hunit) as Hc_u; unfold tm_subst0 in Hc_u; cbn [tm_subst scons] in Hc_u.
    assert (Heq_out_u : muIPV_nd G1 D1
      (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut u))
            (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)))
      by (eapply ipv_eq_trans; [exact Heq_out | exact Hc_u]).
    assert (Hf_in : has_type (TySum TyOne (TyProd tau (TyList tau)) :: G1) (TmIn (FList tau) (TmVar 0)) (TyList tau))
      by (apply T_In; [exact HcL | rewrite unfold_mu_FList; apply T_Var; [apply wf_ctx_cons; [apply is_closed_Sum; auto | solve_ctx] | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 _ (TyList tau) _ _ _ Hf_in Heq_out_u) as Hin_eq;
      unfold tm_subst0 in Hin_eq; cbn [tm_subst scons] in Hin_eq.
    pose proof (ND_Weak _ _ G Delta TyOne _ eq_refl Heta_u) as Heta1.
    assert (Heta1_w : muIPV_nd G1 D1 (FmEq (TyList tau) (TmIn (FList tau) (tm_shift (TmOut u))) (tm_shift u)))
      by (eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heta1);
          [exact HD1 | intros p Hp; right; right; right; exact Hp]).
    assert (Hu_nil : muIPV_nd G1 D1 (FmEq (TyList tau) (tm_shift u) (TmNil tau)))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Heta1_w | exact Hin_eq]).
    pose proof (ND_Weak _ _ G _ TyOne chi eq_refl Hnil) as Hnil1.
    cbn [map] in Hnil1.
    assert (Hnil_imp : muIPV_nd G1 (map fm_shift Delta)
                         (FmImp (FmEq (TyList tau) (tm_shift u) (TmNil tau)) (fm_shift chi))).
    { apply ND_ImpI; [apply WF_Eq; [exact Hu1 | apply has_type_Nil; [exact Htau | solve_ctx]] |].
      replace (fm_shift (FmEq (TyList tau) u (TmNil tau)))
        with (FmEq (TyList tau) (tm_shift u) (TmNil tau)) in Hnil1; [exact Hnil1 |].
      unfold fm_shift, TmNil; reflexivity. }
    assert (Hnil_imp_w : muIPV_nd G1 D1
                           (FmImp (FmEq (TyList tau) (tm_shift u) (TmNil tau)) (fm_shift chi)))
      by (eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hnil_imp);
          [exact HD1 | intros p Hp; right; right; right; exact Hp]).
    eapply ND_ImpE; [exact Hnil_imp_w | exact Hu_nil].
  - (* Cons branch *)
    set (ExR := FmBExistsSub (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau))) (TmOut u)
                  (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut u))
                        (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (eapply wf_fm_BExistsSub; [exact HcP | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExR :: Delta) (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau))) (TmOut u)
              (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut u))
                    (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))) chi);
      [exact Hchi | exact Hout | apply nd_hyp0; auto |].
    set (G1 := TyProd tau (TyList tau) :: G).
    set (D1 := FmSub (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau))) (TmVar 0) (tm_shift (TmOut u))
               :: FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut u))
                       (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))
               :: map fm_shift (ExR :: Delta)).
    assert (Hp : has_type G1 (TmVar 0) (TyProd tau (TyList tau))) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Ha1 : has_type G1 (TmFst (TmVar 0)) tau) by (eapply T_Fst; exact Hp).
    assert (Hl1 : has_type G1 (TmSnd (TmVar 0)) (TyList tau)) by (eapply T_Snd; exact Hp).
    assert (Hu1 : has_type G1 (tm_shift u) (TyList tau)) by (apply has_type_weaken; auto).
    assert (Hout1 : has_type G1 (tm_shift (TmOut u)) (TySum TyOne (TyProd tau (TyList tau))))
      by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1).
    { unfold D1; constructor; [apply WF_Sub; auto |].
      constructor; [apply WF_Eq; [exact Hout1 | apply T_Inr; [reflexivity | exact Hp]] |].
      apply Forall_map_fm_shift; [exact HcP | constructor; auto]. }
    assert (Heq_out : muIPV_nd G1 D1
      (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut u))
            (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))))
      by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
    assert (Hp_eta : muIPV_nd G1 D1
      (FmEq (TyProd tau (TyList tau)) (TmVar 0) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D2_Eta Intuitionistic G1 tau (TyList tau) (TmVar 0) Hp)]).
    assert (Hf_inr : has_type (TyProd tau (TyList tau) :: G1)
      (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0)) (TySum TyOne (TyProd tau (TyList tau))))
      by (apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hf_inr Hp_eta) as Hc_p; unfold tm_subst0 in Hc_p; cbn [tm_subst scons] in Hc_p.
    assert (Heq_out_p : muIPV_nd G1 D1
      (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut u))
            (TmInr TyOne (TyProd tau (TyList tau)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))))
      by (eapply ipv_eq_trans; [exact Heq_out | exact Hc_p]).
    assert (Hf_in : has_type (TySum TyOne (TyProd tau (TyList tau)) :: G1) (TmIn (FList tau) (TmVar 0)) (TyList tau))
      by (apply T_In; [exact HcL | rewrite unfold_mu_FList; apply T_Var; [apply wf_ctx_cons; [apply is_closed_Sum; auto | solve_ctx] | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 _ (TyList tau) _ _ _ Hf_in Heq_out_p) as Hin_eq;
      unfold tm_subst0 in Hin_eq; cbn [tm_subst scons] in Hin_eq.
    pose proof (ND_Weak _ _ G Delta (TyProd tau (TyList tau)) _ HcP Heta_u) as Heta1.
    assert (Heta1_w : muIPV_nd G1 D1 (FmEq (TyList tau) (TmIn (FList tau) (tm_shift (TmOut u))) (tm_shift u)))
      by (eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heta1);
          [exact HD1 | intros p Hp0; right; right; right; exact Hp0]).
    assert (Hu_cons : muIPV_nd G1 D1
      (FmEq (TyList tau) (tm_shift u) (TmCons tau (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Heta1_w | exact Hin_eq]).
    assert (Ha_sub : muIPV_nd G1 D1 (FmSub tau (TyList tau) (TmFst (TmVar 0)) (tm_shift u)))
      by (eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hu_cons | apply cons_head_sub_nd; auto]).
    assert (Hl_sub : muIPV_nd G1 D1 (FmSub (TyList tau) (TyList tau) (TmSnd (TmVar 0)) (tm_shift u)))
      by (eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hu_cons | apply cons_tail_sub_nd; auto]).
    set (G2 := TyList tau :: tau :: G).
    assert (Hw1 : wf_fm G2 (FmEq (TyList tau) (tm_shift (tm_shift u)) (TmCons tau (TmVar 1) (TmVar 0))))
      by (apply WF_Eq; [repeat (apply has_type_weaken; auto) | apply has_type_Cons; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]]).
    assert (Hw2 : wf_fm G2 (FmSub tau (TyList tau) (TmVar 1) (tm_shift (tm_shift u))))
      by (apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | repeat (apply has_type_weaken; auto)]).
    assert (Hw3 : wf_fm G2 (FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift (tm_shift u))))
      by (apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | repeat (apply has_type_weaken; auto)]).
    assert (Himp3 : muIPV_nd G2 (map fm_shift (map fm_shift Delta))
      (FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift (tm_shift u)))
        (FmImp (FmSub tau (TyList tau) (TmVar 1) (tm_shift (tm_shift u)))
          (FmImp (FmEq (TyList tau) (tm_shift (tm_shift u)) (TmCons tau (TmVar 1) (TmVar 0)))
                 (fm_shift (fm_shift chi)))))).
    { apply ND_ImpI; [exact Hw3 |].
      apply ND_ImpI; [exact Hw2 |].
      apply ND_ImpI; [exact Hw1 | exact Hcons]. }
    assert (Hall_cons : muIPV_nd G Delta
      (FmForall tau
        (FmForall (TyList tau)
          (FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift (tm_shift u)))
            (FmImp (FmSub tau (TyList tau) (TmVar 1) (tm_shift (tm_shift u)))
              (FmImp (FmEq (TyList tau) (tm_shift (tm_shift u)) (TmCons tau (TmVar 1) (TmVar 0)))
                     (fm_shift (fm_shift chi)))))))).
    { apply ND_ForallI; [exact Htau | exact Hctx | exact HDel |].
      apply ND_ForallI; [exact HcL | solve_ctx | apply Forall_map_fm_shift; [exact Htau | exact HDel] | exact Himp3]. }
    pose proof (ND_Weak _ _ G Delta (TyProd tau (TyList tau)) _ HcP Hall_cons) as Hall1.
    assert (Hall1_w : muIPV_nd G1 D1 (fm_shift
      (FmForall tau
        (FmForall (TyList tau)
          (FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift (tm_shift u)))
            (FmImp (FmSub tau (TyList tau) (TmVar 1) (tm_shift (tm_shift u)))
              (FmImp (FmEq (TyList tau) (tm_shift (tm_shift u)) (TmCons tau (TmVar 1) (TmVar 0)))
                     (fm_shift (fm_shift chi)))))))))
      by (eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hall1);
          [exact HD1 | intros p Hp0; right; right; right; exact Hp0]).
    unfold fm_shift in Hall1_w at 2; cbn [fm_ren] in Hall1_w.
    pose proof (ND_ForallE _ _ _ _ _ _ (TmFst (TmVar 0)) Ha1 Hall1_w) as Hi1.
    unfold fm_subst0 in Hi1; cbn [fm_subst] in Hi1.
    pose proof (ND_ForallE _ _ _ _ _ _ (TmSnd (TmVar 0)) Hl1 Hi1) as Hi2.
    assert (Heq_inst :
      fm_subst0 (TmSnd (TmVar 0))
        (fm_subst (up_tm (scons (TmFst (TmVar 0)) TmVar))
          (fm_ren (up_ren (up_ren S))
            (FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift (tm_shift u)))
              (FmImp (FmSub tau (TyList tau) (TmVar 1) (tm_shift (tm_shift u)))
                (FmImp (FmEq (TyList tau) (tm_shift (tm_shift u)) (TmCons tau (TmVar 1) (TmVar 0)))
                       (fm_shift (fm_shift chi))))))) =
      FmImp (FmSub (TyList tau) (TyList tau) (TmSnd (TmVar 0)) (tm_shift u))
        (FmImp (FmSub tau (TyList tau) (TmFst (TmVar 0)) (tm_shift u))
          (FmImp (FmEq (TyList tau) (tm_shift u) (TmCons tau (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
                 (fm_shift chi)))).
    { unfold fm_subst0, fm_shift, tm_shift; cbn [fm_ren tm_ren up_ren];
      rewrite !fm_subst_comp; cbn [fm_subst tm_subst up_tm up_ren scons].
      assert (Hu_sub : forall sub0,
        (forall k, sub0 (S (S (S k))) = TmVar (S k)) ->
        tm_subst sub0 (tm_ren (up_ren (up_ren S)) (tm_ren S (tm_ren S u))) = tm_ren S u)
        by (intros sub0 Hsub0;
            rewrite !tm_ren_comp, tm_subst_ren, <- (tm_subst_id (tm_ren S u)), tm_subst_ren;
            apply tm_subst_ext; intro k; apply Hsub0).
      assert (Hc_sub : forall sub0,
        (forall k, sub0 (S (S (S k))) = TmVar (S k)) ->
        fm_subst sub0 (fm_ren (up_ren (up_ren S)) (fm_ren S (fm_ren S chi))) = fm_ren S chi)
        by (intros sub0 Hsub0;
            rewrite !fm_ren_comp, fm_subst_ren, <- (fm_subst_id (fm_ren S chi)), fm_subst_ren;
            apply fm_subst_ext; intro k; apply Hsub0).
      rewrite !Hu_sub by (intro k; reflexivity).
      rewrite !Hc_sub by (intro k; reflexivity).
      reflexivity. }
    change (muIPV_nd G1 D1
      (fm_subst0 (TmSnd (TmVar 0))
        (fm_subst (up_tm (scons (TmFst (TmVar 0)) TmVar))
          (fm_ren (up_ren (up_ren S))
            (FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift (tm_shift u)))
              (FmImp (FmSub tau (TyList tau) (TmVar 1) (tm_shift (tm_shift u)))
                (FmImp (FmEq (TyList tau) (tm_shift (tm_shift u)) (TmCons tau (TmVar 1) (TmVar 0)))
                       (fm_shift (fm_shift chi))))))))) in Hi2.
    rewrite Heq_inst in Hi2.
    eapply ND_ImpE; [eapply ND_ImpE; [eapply ND_ImpE; [exact Hi2 | exact Hl_sub] | exact Ha_sub] | exact Hu_cons].
Qed.

(** *** Sequents, Cedent Evaluation, Membership, and Structural Inclusion *)

Definition TyCedent : ty := TyList TyPropFm.
Definition TyPropSeq : ty := TyProd TyCedent TyCedent.

Definition TmEqPropFm (a b : tm) : tm := eq_sort_tm TyPropFm a b.
Definition TmEqCedent (c1 c2 : tm) : tm := eq_sort_tm TyCedent c1 c2.
Definition TmEqPropSeq (s1 s2 : tm) : tm := eq_sort_tm TyPropSeq s1 s2.

(** Antecedent evaluation (conjunction of formulas in [\Gamma]) with constant bound [\mu\_free\_bound\;\mathsf{2}]. *)
Definition TmEvalAnt (ced nu : tm) : tm :=
  TmListCata TyPropFm TyTwo ced
    TmTrue
    (TmAndB (TmEvalProp (TmFst (TmVar 0)) (tm_shift nu)) (TmSnd (TmVar 0)))
    (mu_free_bound TyTwo).

(** Succedent evaluation (disjunction of formulas in [\Delta]) with constant bound [\mu\_free\_bound\;\mathsf{2}]. *)
Definition TmEvalSuc (ced nu : tm) : tm :=
  TmListCata TyPropFm TyTwo ced
    TmFalse
    (TmOrB (TmEvalProp (TmFst (TmVar 0)) (tm_shift nu)) (TmSnd (TmVar 0)))
    (mu_free_bound TyTwo).

(** Sequent truth evaluation [\mathsf{eval\_seq}(\Gamma \Rightarrow \Delta, \nu) := \mathsf{eval\_ant}(\Gamma, \nu) \to_{\mathsf{2}} \mathsf{eval\_suc}(\Delta, \nu)]. *)
Definition TmEvalSeq (seq nu : tm) : tm :=
  TmImpB (TmEvalAnt (TmFst seq) nu) (TmEvalSuc (TmSnd seq) nu).

Lemma has_type_EvalAnt : forall G ced nu,
  has_type G ced TyCedent ->
  has_type G nu TyVal ->
  has_type G (TmEvalAnt ced nu) TyTwo.
Proof.
  intros G ced nu Hc Hnu; pose proof (has_type_wf_ctx _ _ _ Hc) as Hctx.
  unfold TmEvalAnt; eapply has_type_ListCata with (rho_b := TyN1);
    [ reflexivity | reflexivity | exact Hc | apply has_type_True; exact Hctx | | apply has_type_mu_free_bound; exact Hctx ].
  apply has_type_AndB;
    [ apply has_type_EvalProp;
        [ eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]
        | apply has_type_weaken; [reflexivity | exact Hnu] ]
    | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
Qed.

Lemma has_type_EvalSuc : forall G ced nu,
  has_type G ced TyCedent ->
  has_type G nu TyVal ->
  has_type G (TmEvalSuc ced nu) TyTwo.
Proof.
  intros G ced nu Hc Hnu; pose proof (has_type_wf_ctx _ _ _ Hc) as Hctx.
  unfold TmEvalSuc; eapply has_type_ListCata with (rho_b := TyN1);
    [ reflexivity | reflexivity | exact Hc | apply has_type_False; exact Hctx | | apply has_type_mu_free_bound; exact Hctx ].
  apply has_type_OrB;
    [ apply has_type_EvalProp;
        [ eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]
        | apply has_type_weaken; [reflexivity | exact Hnu] ]
    | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
Qed.

Lemma has_type_EvalSeq : forall G seq nu,
  has_type G seq TyPropSeq ->
  has_type G nu TyVal ->
  has_type G (TmEvalSeq seq nu) TyTwo.
Proof.
  intros G seq nu Hs Hnu.
  apply has_type_ImpB;
    [ apply has_type_EvalAnt; [eapply T_Fst; exact Hs | exact Hnu]
    | apply has_type_EvalSuc; [eapply T_Snd; exact Hs | exact Hnu] ].
Qed.

Lemma tm_ren_EvalAnt : forall xi ced nu,
  tm_ren xi (TmEvalAnt ced nu) = TmEvalAnt (tm_ren xi ced) (tm_ren xi nu).
Proof.
  intros xi ced nu; unfold TmEvalAnt; rewrite tm_ren_ListCata; f_equal.
  rewrite tm_ren_AndB, tm_ren_EvalProp; cbn [tm_ren up_ren]; f_equal; f_equal.
  unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity.
Qed.

Lemma tm_subst_EvalAnt : forall sig ced nu,
  tm_subst sig (TmEvalAnt ced nu) = TmEvalAnt (tm_subst sig ced) (tm_subst sig nu).
Proof.
  intros sig ced nu; unfold TmEvalAnt; rewrite tm_subst_ListCata; f_equal.
  rewrite tm_subst_AndB, tm_subst_EvalProp; cbn [tm_subst up_tm scons]; f_equal; f_equal.
  exact (up_tm_tm_shift sig nu).
Qed.

Lemma tm_ren_EvalSuc : forall xi ced nu,
  tm_ren xi (TmEvalSuc ced nu) = TmEvalSuc (tm_ren xi ced) (tm_ren xi nu).
Proof.
  intros xi ced nu; unfold TmEvalSuc; rewrite tm_ren_ListCata; f_equal.
  rewrite tm_ren_OrB, tm_ren_EvalProp; cbn [tm_ren up_ren]; f_equal; f_equal.
  unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity.
Qed.

Lemma tm_subst_EvalSuc : forall sig ced nu,
  tm_subst sig (TmEvalSuc ced nu) = TmEvalSuc (tm_subst sig ced) (tm_subst sig nu).
Proof.
  intros sig ced nu; unfold TmEvalSuc; rewrite tm_subst_ListCata; f_equal.
  rewrite tm_subst_OrB, tm_subst_EvalProp; cbn [tm_subst up_tm scons]; f_equal; f_equal.
  exact (up_tm_tm_shift sig nu).
Qed.

Lemma tm_ren_EvalSeq : forall xi seq nu,
  tm_ren xi (TmEvalSeq seq nu) = TmEvalSeq (tm_ren xi seq) (tm_ren xi nu).
Proof.
  intros xi seq nu; unfold TmEvalSeq.
  rewrite tm_ren_ImpB, tm_ren_EvalAnt, tm_ren_EvalSuc; reflexivity.
Qed.

Lemma tm_subst_EvalSeq : forall sig seq nu,
  tm_subst sig (TmEvalSeq seq nu) = TmEvalSeq (tm_subst sig seq) (tm_subst sig nu).
Proof.
  intros sig seq nu; unfold TmEvalSeq.
  rewrite tm_subst_ImpB, tm_subst_EvalAnt, tm_subst_EvalSuc; reflexivity.
Qed.

Lemma evalAnt_nil_nd : forall G Delta nu,
  Forall (wf_fm G) Delta ->
  has_type G nu TyVal ->
  muIPV_nd G Delta (FmEq TyTwo (TmEvalAnt (TmNil TyPropFm) nu) TmTrue).
Proof.
  intros G Delta nu HDel Hnu; pose proof (has_type_wf_ctx _ _ _ Hnu) as Hctx.
  unfold TmEvalAnt; apply list_cata_mu_free_nil_nd;
    [ reflexivity | reflexivity | reflexivity | exact HDel | apply has_type_True; exact Hctx |].
  apply has_type_AndB;
    [ apply has_type_EvalProp;
        [ eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]
        | apply has_type_weaken; [reflexivity | exact Hnu] ]
    | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
Qed.

Lemma evalAnt_cons_nd : forall G Delta a l nu,
  Forall (wf_fm G) Delta ->
  has_type G a TyPropFm ->
  has_type G l TyCedent ->
  has_type G nu TyVal ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmEvalAnt (TmCons TyPropFm a l) nu)
                (TmAndB (TmEvalProp a nu) (TmEvalAnt l nu))).
Proof.
  intros G Delta a l nu HDel Ha Hl Hnu; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (list_cata_mu_free_cons_nd G Delta TyPropFm TyTwo TmTrue
    (TmAndB (TmEvalProp (TmFst (TmVar 0)) (tm_shift nu)) (TmSnd (TmVar 0))) a l
    eq_refl eq_refl eq_refl HDel (has_type_True G Hctx)
    ltac:(apply has_type_AndB;
            [ apply has_type_EvalProp; [eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu]]
            | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ])
    Ha Hl) as Hbeta.
  fold (TmEvalAnt (TmCons TyPropFm a l) nu) (TmEvalAnt l nu) in Hbeta.
  unfold tm_subst0 in Hbeta; rewrite tm_subst_AndB, tm_subst_EvalProp, !tm_subst_scons_shift in Hbeta;
    cbn [tm_subst scons] in Hbeta.
  eapply ipv_eq_trans; [exact Hbeta |].
  set (rl := TmEvalAnt l nu).
  assert (Hrl : has_type G rl TyTwo) by (apply has_type_EvalAnt; auto).
  assert (Hfst : muIPV_nd G Delta (FmEq TyPropFm (TmFst (TmPair a rl)) a))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyPropFm TyTwo a rl Ha Hrl)]).
  assert (Hsnd : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmPair a rl)) rl))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyPropFm TyTwo a rl Ha Hrl)]).
  assert (Hf1 : has_type (TyPropFm :: G)
    (TmAndB (TmEvalProp (TmVar 0) (tm_shift nu)) (tm_shift (TmSnd (TmPair a rl)))) TyTwo)
    by (apply has_type_AndB;
          [ apply has_type_EvalProp; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu]]
          | apply has_type_weaken; [reflexivity | eapply T_Snd; apply T_Pair; eauto] ]).
  assert (Hf2 : has_type (TyTwo :: G) (TmAndB (tm_shift (TmEvalProp a nu)) (TmVar 0)) TyTwo)
    by (apply has_type_AndB; [apply has_type_weaken; [reflexivity | apply has_type_EvalProp; auto] | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyPropFm TyTwo _ _ _ Hf1 Hfst) as H1.
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf2 Hsnd) as H2.
  unfold tm_subst0 in H1, H2; rewrite !tm_subst_AndB in H1, H2;
    rewrite !tm_subst_EvalProp in H1; repeat rewrite tm_subst_scons_shift in H1; repeat rewrite tm_subst_scons_shift in H2;
    cbn [tm_subst scons] in H1, H2.
  eapply ipv_eq_trans; [exact H1 | exact H2].
Qed.

Lemma evalSuc_nil_nd : forall G Delta nu,
  Forall (wf_fm G) Delta ->
  has_type G nu TyVal ->
  muIPV_nd G Delta (FmEq TyTwo (TmEvalSuc (TmNil TyPropFm) nu) TmFalse).
Proof.
  intros G Delta nu HDel Hnu; pose proof (has_type_wf_ctx _ _ _ Hnu) as Hctx.
  unfold TmEvalSuc; apply list_cata_mu_free_nil_nd;
    [ reflexivity | reflexivity | reflexivity | exact HDel | apply has_type_False; exact Hctx |].
  apply has_type_OrB;
    [ apply has_type_EvalProp;
        [ eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]
        | apply has_type_weaken; [reflexivity | exact Hnu] ]
    | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
Qed.

Lemma evalSuc_cons_nd : forall G Delta a l nu,
  Forall (wf_fm G) Delta ->
  has_type G a TyPropFm ->
  has_type G l TyCedent ->
  has_type G nu TyVal ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmEvalSuc (TmCons TyPropFm a l) nu)
                (TmOrB (TmEvalProp a nu) (TmEvalSuc l nu))).
Proof.
  intros G Delta a l nu HDel Ha Hl Hnu; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (list_cata_mu_free_cons_nd G Delta TyPropFm TyTwo TmFalse
    (TmOrB (TmEvalProp (TmFst (TmVar 0)) (tm_shift nu)) (TmSnd (TmVar 0))) a l
    eq_refl eq_refl eq_refl HDel (has_type_False G Hctx)
    ltac:(apply has_type_OrB;
            [ apply has_type_EvalProp; [eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu]]
            | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ])
    Ha Hl) as Hbeta.
  fold (TmEvalSuc (TmCons TyPropFm a l) nu) (TmEvalSuc l nu) in Hbeta.
  unfold tm_subst0 in Hbeta; rewrite tm_subst_OrB, tm_subst_EvalProp, !tm_subst_scons_shift in Hbeta;
    cbn [tm_subst scons] in Hbeta.
  eapply ipv_eq_trans; [exact Hbeta |].
  set (rl := TmEvalSuc l nu).
  assert (Hrl : has_type G rl TyTwo) by (apply has_type_EvalSuc; auto).
  assert (Hfst : muIPV_nd G Delta (FmEq TyPropFm (TmFst (TmPair a rl)) a))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyPropFm TyTwo a rl Ha Hrl)]).
  assert (Hsnd : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmPair a rl)) rl))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyPropFm TyTwo a rl Ha Hrl)]).
  assert (Hf1 : has_type (TyPropFm :: G)
    (TmOrB (TmEvalProp (TmVar 0) (tm_shift nu)) (tm_shift (TmSnd (TmPair a rl)))) TyTwo)
    by (apply has_type_OrB;
          [ apply has_type_EvalProp; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu]]
          | apply has_type_weaken; [reflexivity | eapply T_Snd; apply T_Pair; eauto] ]).
  assert (Hf2 : has_type (TyTwo :: G) (TmOrB (tm_shift (TmEvalProp a nu)) (TmVar 0)) TyTwo)
    by (apply has_type_OrB; [apply has_type_weaken; [reflexivity | apply has_type_EvalProp; auto] | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyPropFm TyTwo _ _ _ Hf1 Hfst) as H1.
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf2 Hsnd) as H2.
  unfold tm_subst0 in H1, H2; rewrite !tm_subst_OrB in H1, H2;
    rewrite !tm_subst_EvalProp in H1; repeat rewrite tm_subst_scons_shift in H1; repeat rewrite tm_subst_scons_shift in H2;
    cbn [tm_subst scons] in H1, H2.
  eapply ipv_eq_trans; [exact H1 | exact H2].
Qed.

(** Cedent membership [\mathsf{mem\_fm}(a, \Gamma) : \mathsf{2}] and structural sub-cedent inclusion [\mathsf{sub\_ced}(\Gamma_1, \Gamma_2) : \mathsf{2}]. *)
Definition TmMemFm (a ced : tm) : tm :=
  TmListCata TyPropFm TyTwo ced
    TmFalse
    (TmOrB (TmEqPropFm (tm_shift a) (TmFst (TmVar 0))) (TmSnd (TmVar 0)))
    (mu_free_bound TyTwo).

Definition TmSubCed (ced1 ced2 : tm) : tm :=
  TmListCata TyPropFm TyTwo ced1
    TmTrue
    (TmAndB (TmMemFm (TmFst (TmVar 0)) (tm_shift ced2)) (TmSnd (TmVar 0)))
    (mu_free_bound TyTwo).

Lemma has_type_MemFm : forall G a ced,
  has_type G a TyPropFm ->
  has_type G ced TyCedent ->
  has_type G (TmMemFm a ced) TyTwo.
Proof.
  intros G a ced Ha Hc; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  unfold TmMemFm; eapply has_type_ListCata with (rho_b := TyN1);
    [ reflexivity | reflexivity | exact Hc | apply has_type_False; exact Hctx | | apply has_type_mu_free_bound; exact Hctx ].
  apply has_type_OrB;
    [ apply has_type_eq_sort_tm;
        [ reflexivity | apply has_type_weaken; [reflexivity | exact Ha] | eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] ]
    | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
Qed.

Lemma has_type_SubCed : forall G ced1 ced2,
  has_type G ced1 TyCedent ->
  has_type G ced2 TyCedent ->
  has_type G (TmSubCed ced1 ced2) TyTwo.
Proof.
  intros G c1 c2 H1 H2; pose proof (has_type_wf_ctx _ _ _ H1) as Hctx.
  unfold TmSubCed; eapply has_type_ListCata with (rho_b := TyN1);
    [ reflexivity | reflexivity | exact H1 | apply has_type_True; exact Hctx | | apply has_type_mu_free_bound; exact Hctx ].
  apply has_type_AndB;
    [ apply has_type_MemFm;
        [ eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact H2] ]
    | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
Qed.

Lemma tm_ren_MemFm : forall xi a ced,
  tm_ren xi (TmMemFm a ced) = TmMemFm (tm_ren xi a) (tm_ren xi ced).
Proof.
  intros xi a ced; unfold TmMemFm; rewrite tm_ren_ListCata; f_equal.
  rewrite tm_ren_OrB; unfold TmEqPropFm; rewrite (tm_ren_eq_sort_tm TyPropFm _ _ _ eq_refl);
    cbn [tm_ren up_ren]; f_equal; f_equal.
  unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity.
Qed.

Lemma tm_subst_MemFm : forall sig a ced,
  tm_subst sig (TmMemFm a ced) = TmMemFm (tm_subst sig a) (tm_subst sig ced).
Proof.
  intros sig a ced; unfold TmMemFm; rewrite tm_subst_ListCata; f_equal.
  rewrite tm_subst_OrB; unfold TmEqPropFm; rewrite (tm_subst_eq_sort_tm TyPropFm _ _ _ eq_refl);
    cbn [tm_subst up_tm scons]; f_equal; f_equal.
  exact (up_tm_tm_shift sig a).
Qed.

Lemma tm_ren_SubCed : forall xi c1 c2,
  tm_ren xi (TmSubCed c1 c2) = TmSubCed (tm_ren xi c1) (tm_ren xi c2).
Proof.
  intros xi c1 c2; unfold TmSubCed; rewrite tm_ren_ListCata; f_equal.
  rewrite tm_ren_AndB, tm_ren_MemFm; cbn [tm_ren up_ren]; f_equal; f_equal.
  unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity.
Qed.

Lemma tm_subst_SubCed : forall sig c1 c2,
  tm_subst sig (TmSubCed c1 c2) = TmSubCed (tm_subst sig c1) (tm_subst sig c2).
Proof.
  intros sig c1 c2; unfold TmSubCed; rewrite tm_subst_ListCata; f_equal.
  rewrite tm_subst_AndB, tm_subst_MemFm; cbn [tm_subst up_tm scons]; f_equal; f_equal.
  exact (up_tm_tm_shift sig c2).
Qed.

Lemma memFm_nil_nd : forall G Delta a,
  Forall (wf_fm G) Delta ->
  has_type G a TyPropFm ->
  muIPV_nd G Delta (FmEq TyTwo (TmMemFm a (TmNil TyPropFm)) TmFalse).
Proof.
  intros G Delta a HDel Ha; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  unfold TmMemFm; apply list_cata_mu_free_nil_nd;
    [ reflexivity | reflexivity | reflexivity | exact HDel | apply has_type_False; exact Hctx |].
  apply has_type_OrB;
    [ apply has_type_eq_sort_tm;
        [ reflexivity | apply has_type_weaken; [reflexivity | exact Ha] | eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] ]
    | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
Qed.

Lemma memFm_cons_nd : forall G Delta a x l,
  Forall (wf_fm G) Delta ->
  has_type G a TyPropFm ->
  has_type G x TyPropFm ->
  has_type G l TyCedent ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmMemFm a (TmCons TyPropFm x l))
                (TmOrB (TmEqPropFm a x) (TmMemFm a l))).
Proof.
  intros G Delta a x l HDel Ha Hx Hl; pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (list_cata_mu_free_cons_nd G Delta TyPropFm TyTwo TmFalse
    (TmOrB (TmEqPropFm (tm_shift a) (TmFst (TmVar 0))) (TmSnd (TmVar 0))) x l
    eq_refl eq_refl eq_refl HDel (has_type_False G Hctx)
    ltac:(apply has_type_OrB;
            [ apply has_type_eq_sort_tm; [reflexivity | apply has_type_weaken; [reflexivity | exact Ha] | eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]]
            | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ])
    Hx Hl) as Hbeta.
  fold (TmMemFm a (TmCons TyPropFm x l)) (TmMemFm a l) in Hbeta.
  unfold tm_subst0 in Hbeta; rewrite tm_subst_OrB in Hbeta;
    unfold TmEqPropFm in Hbeta; rewrite (tm_subst_eq_sort_tm TyPropFm _ _ _ eq_refl), !tm_subst_scons_shift in Hbeta;
    cbn [tm_subst scons] in Hbeta.
  eapply ipv_eq_trans; [exact Hbeta |].
  set (rl := TmMemFm a l).
  assert (Hrl : has_type G rl TyTwo) by (apply has_type_MemFm; auto).
  assert (Hfst : muIPV_nd G Delta (FmEq TyPropFm (TmFst (TmPair x rl)) x))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyPropFm TyTwo x rl Hx Hrl)]).
  assert (Hsnd : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmPair x rl)) rl))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyPropFm TyTwo x rl Hx Hrl)]).
  assert (Hf1 : has_type (TyPropFm :: G)
    (TmOrB (TmEqPropFm (tm_shift a) (TmVar 0)) (tm_shift (TmSnd (TmPair x rl)))) TyTwo)
    by (apply has_type_OrB;
          [ apply has_type_eq_sort_tm; [reflexivity | apply has_type_weaken; [reflexivity | exact Ha] | apply T_Var; [solve_ctx | reflexivity]]
          | apply has_type_weaken; [reflexivity | eapply T_Snd; apply T_Pair; eauto] ]).
  assert (Hf2 : has_type (TyTwo :: G) (TmOrB (tm_shift (TmEqPropFm a x)) (TmVar 0)) TyTwo)
    by (apply has_type_OrB; [apply has_type_weaken; [reflexivity | apply has_type_eq_sort_tm; auto] | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyPropFm TyTwo _ _ _ Hf1 Hfst) as H1.
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf2 Hsnd) as H2.
  unfold tm_subst0 in H1, H2; rewrite !tm_subst_OrB in H1, H2;
    unfold TmEqPropFm in H1; rewrite !(tm_subst_eq_sort_tm TyPropFm _ _ _ eq_refl) in H1;
    repeat rewrite tm_subst_scons_shift in H1; repeat rewrite tm_subst_scons_shift in H2; cbn [tm_subst scons] in H1, H2.
  eapply ipv_eq_trans; [exact H1 | exact H2].
Qed.

Lemma subCed_nil_nd : forall G Delta c2,
  Forall (wf_fm G) Delta ->
  has_type G c2 TyCedent ->
  muIPV_nd G Delta (FmEq TyTwo (TmSubCed (TmNil TyPropFm) c2) TmTrue).
Proof.
  intros G Delta c2 HDel H2; pose proof (has_type_wf_ctx _ _ _ H2) as Hctx.
  unfold TmSubCed; apply list_cata_mu_free_nil_nd;
    [ reflexivity | reflexivity | reflexivity | exact HDel | apply has_type_True; exact Hctx |].
  apply has_type_AndB;
    [ apply has_type_MemFm; [eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact H2]]
    | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
Qed.

Lemma subCed_cons_nd : forall G Delta x l c2,
  Forall (wf_fm G) Delta ->
  has_type G x TyPropFm ->
  has_type G l TyCedent ->
  has_type G c2 TyCedent ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmSubCed (TmCons TyPropFm x l) c2)
                (TmAndB (TmMemFm x c2) (TmSubCed l c2))).
Proof.
  intros G Delta x l c2 HDel Hx Hl Hc2; pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  pose proof (list_cata_mu_free_cons_nd G Delta TyPropFm TyTwo TmTrue
    (TmAndB (TmMemFm (TmFst (TmVar 0)) (tm_shift c2)) (TmSnd (TmVar 0))) x l
    eq_refl eq_refl eq_refl HDel (has_type_True G Hctx)
    ltac:(apply has_type_AndB;
            [ apply has_type_MemFm; [eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hc2]]
            | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ])
    Hx Hl) as Hbeta.
  fold (TmSubCed (TmCons TyPropFm x l) c2) (TmSubCed l c2) in Hbeta.
  unfold tm_subst0 in Hbeta; rewrite tm_subst_AndB, tm_subst_MemFm, !tm_subst_scons_shift in Hbeta;
    cbn [tm_subst scons] in Hbeta.
  eapply ipv_eq_trans; [exact Hbeta |].
  set (rl := TmSubCed l c2).
  assert (Hrl : has_type G rl TyTwo) by (apply has_type_SubCed; auto).
  assert (Hfst : muIPV_nd G Delta (FmEq TyPropFm (TmFst (TmPair x rl)) x))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyPropFm TyTwo x rl Hx Hrl)]).
  assert (Hsnd : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmPair x rl)) rl))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyPropFm TyTwo x rl Hx Hrl)]).
  assert (Hf1 : has_type (TyPropFm :: G)
    (TmAndB (TmMemFm (TmVar 0) (tm_shift c2)) (tm_shift (TmSnd (TmPair x rl)))) TyTwo)
    by (apply has_type_AndB;
          [ apply has_type_MemFm; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hc2]]
          | apply has_type_weaken; [reflexivity | eapply T_Snd; apply T_Pair; eauto] ]).
  assert (Hf2 : has_type (TyTwo :: G) (TmAndB (tm_shift (TmMemFm x c2)) (TmVar 0)) TyTwo)
    by (apply has_type_AndB; [apply has_type_weaken; [reflexivity | apply has_type_MemFm; auto] | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyPropFm TyTwo _ _ _ Hf1 Hfst) as H1.
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf2 Hsnd) as H2.
  unfold tm_subst0 in H1, H2; rewrite !tm_subst_AndB in H1, H2;
    rewrite !tm_subst_MemFm in H1; repeat rewrite tm_subst_scons_shift in H1; repeat rewrite tm_subst_scons_shift in H2;
    cbn [tm_subst scons] in H1, H2.
  eapply ipv_eq_trans; [exact H1 | exact H2].
Qed.

(** Soundness of [\mathsf{mem\_fm}] and [\mathsf{sub\_ced}] with respect to [\mathsf{eval\_ant}] and [\mathsf{eval\_suc}]: *)

Lemma memFm_evalAnt_prv :
  muIPV_prv [TyCedent; TyPropFm; TyVal]
    (FmImp (FmEq TyTwo (TmMemFm (TmVar 1) (TmVar 0)) TmTrue)
           (FmImp (FmEq TyTwo (TmEvalAnt (TmVar 0) (TmVar 2)) TmTrue)
                  (FmEq TyTwo (TmEvalProp (TmVar 1) (TmVar 2)) TmTrue))).
Proof.
  apply ipv_to_prv.
  set (G := [TyPropFm; TyVal]).
  set (phi :=
    FmImp (FmEq TyTwo (TmMemFm (TmVar 1) (TmVar 0)) TmTrue)
          (FmImp (FmEq TyTwo (TmEvalAnt (TmVar 0) (TmVar 2)) TmTrue)
                 (FmEq TyTwo (TmEvalProp (TmVar 1) (TmVar 2)) TmTrue))).
  assert (HwPhi : wf_fm (TyCedent :: G) phi).
  { apply WF_Imp; [apply WF_Eq; [apply has_type_MemFm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] |].
    apply WF_Imp; [apply WF_Eq; [apply has_type_EvalAnt; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] |].
    apply WF_Eq; [apply has_type_EvalProp; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx]. }
  pose proof (ipv_list_ind_nd (TyCedent :: G) [] TyPropFm (TmVar 0) (fm_ren (up_ren S) phi)) as _.
  (* Prove directly via ipv_list_ind_nd in context [TyCedent; TyPropFm; TyVal] with u := TmVar 0 *)
  change (TyCedent :: G) with [TyCedent; TyPropFm; TyVal].
  assert (Hall : muIPV_nd G [] (FmForall TyCedent phi)).
  { eapply ND_ImpE;
      [ apply prv_to_ipv; [constructor | exact (lemma_3_8_b_list_ind G TyPropFm phi eq_refl HwPhi (D0_Imp _ _ (D0_Eq _ _ _) (D0_Imp _ _ (D0_Eq _ _ _) (D0_Eq _ _ _))))] |].
    apply ND_AndI.
    - (* Base: ced = nil *)
      unfold phi, fm_subst0; cbn [fm_subst]; rewrite tm_subst_MemFm, tm_subst_EvalAnt, tm_subst_EvalProp;
        cbn [tm_subst scons TmNil TmTrue].
      assert (Ha : has_type G (TmVar 0) TyPropFm) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hnu : has_type G (TmVar 1) TyVal) by (apply T_Var; [solve_ctx | reflexivity]).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_MemFm; [exact Ha | apply has_type_Nil; [reflexivity | solve_ctx]] | apply has_type_True; solve_ctx] |].
      set (D1 := [FmEq TyTwo (TmMemFm (TmVar 0) (TmNil TyPropFm)) TmTrue]).
      assert (HD1 : Forall (wf_fm G) D1)
        by (constructor; [apply WF_Eq; [apply has_type_MemFm; [exact Ha | apply has_type_Nil; [reflexivity | solve_ctx]] | apply has_type_True; solve_ctx] | constructor]).
      apply ND_BotE.
      + apply WF_Imp; [apply WF_Eq; [apply has_type_EvalAnt; [apply has_type_Nil; [reflexivity | solve_ctx] | exact Hnu] | apply has_type_True; solve_ctx] | apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; solve_ctx]].
      + eapply nd_not_elim; [apply false_neq_true_nd; [solve_ctx | exact HD1] |].
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, memFm_nil_nd; [exact HD1 | exact Ha]
          | apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity] ].
    - (* Step: ced = x :: l *)
      unfold list_ind_step_fm; apply ND_ForallI; [reflexivity | solve_ctx | constructor |].
      apply ND_ForallI; [reflexivity | solve_ctx | constructor |].
      unfold phi; cbn [fm_ren fm_subst]; rewrite !tm_ren_MemFm, !tm_ren_EvalAnt, !tm_ren_EvalProp,
        !tm_subst_MemFm, !tm_subst_EvalAnt, !tm_subst_EvalProp; cbn [tm_ren tm_subst up_ren scons TmCons TmTrue].
      set (G2 := [TyCedent; TyPropFm; TyPropFm; TyVal]).
      assert (Hl : has_type G2 (TmVar 0) TyCedent) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hx : has_type G2 (TmVar 1) TyPropFm) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Ha : has_type G2 (TmVar 2) TyPropFm) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hnu : has_type G2 (TmVar 3) TyVal) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hxl : has_type G2 (TmCons TyPropFm (TmVar 1) (TmVar 0)) TyCedent) by (apply has_type_Cons; auto).
      set (IH := FmImp (FmEq TyTwo (TmMemFm (TmVar 2) (TmVar 0)) TmTrue)
                       (FmImp (FmEq TyTwo (TmEvalAnt (TmVar 0) (TmVar 3)) TmTrue)
                              (FmEq TyTwo (TmEvalProp (TmVar 2) (TmVar 3)) TmTrue))).
      assert (HwIH : wf_fm G2 IH)
        by (apply WF_Imp; [apply WF_Eq; [apply has_type_MemFm; auto | apply has_type_True; solve_ctx] | apply WF_Imp; [apply WF_Eq; [apply has_type_EvalAnt; auto | apply has_type_True; solve_ctx] | apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; solve_ctx]]]).
      assert (HwM : wf_fm G2 (FmEq TyTwo (TmMemFm (TmVar 2) (TmCons TyPropFm (TmVar 1) (TmVar 0))) TmTrue))
        by (apply WF_Eq; [apply has_type_MemFm; auto | apply has_type_True; solve_ctx]).
      assert (HwA : wf_fm G2 (FmEq TyTwo (TmEvalAnt (TmCons TyPropFm (TmVar 1) (TmVar 0)) (TmVar 3)) TmTrue))
        by (apply WF_Eq; [apply has_type_EvalAnt; auto | apply has_type_True; solve_ctx]).
      apply ND_ImpI; [exact HwIH | apply ND_ImpI; [exact HwM | apply ND_ImpI; [exact HwA |]]].
      set (D := [FmEq TyTwo (TmEvalAnt (TmCons TyPropFm (TmVar 1) (TmVar 0)) (TmVar 3)) TmTrue;
                 FmEq TyTwo (TmMemFm (TmVar 2) (TmCons TyPropFm (TmVar 1) (TmVar 0))) TmTrue;
                 IH]).
      assert (HD : Forall (wf_fm G2) D)
        by (constructor; [exact HwA | constructor; [exact HwM | constructor; [exact HwIH | constructor]]]).
      assert (Hmem_or : muIPV_nd G2 D
        (FmOr (FmEq TyTwo (TmEqPropFm (TmVar 2) (TmVar 1)) TmTrue)
              (FmEq TyTwo (TmMemFm (TmVar 2) (TmVar 0)) TmTrue))).
      { eapply (nd_iff_l _ _ _ _ _ _ (orB_true_iff_nd G2 D _ _ HD (has_type_eq_sort_tm TyPropFm G2 _ _ eq_refl Ha Hx) (has_type_MemFm _ _ _ Ha Hl))).
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, memFm_cons_nd; [exact HD | exact Ha | exact Hx | exact Hl]
          | apply ND_Hyp; [solve_ctx | exact HD | right; left; reflexivity] ]. }
      assert (Hant_and : muIPV_nd G2 D
        (FmAnd (FmEq TyTwo (TmEvalProp (TmVar 1) (TmVar 3)) TmTrue)
               (FmEq TyTwo (TmEvalAnt (TmVar 0) (TmVar 3)) TmTrue))).
      { eapply (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G2 D _ _ HD (has_type_EvalProp _ _ _ Hx Hnu) (has_type_EvalAnt _ _ _ Hl Hnu))).
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, evalAnt_cons_nd; [exact HD | exact Hx | exact Hl | exact Hnu]
          | apply ND_Hyp; [solve_ctx | exact HD | left; reflexivity] ]. }
      eapply ND_OrE; [exact Hmem_or | |].
      + (* a = x *)
        set (Heq_b := FmEq TyTwo (TmEqPropFm (TmVar 2) (TmVar 1)) TmTrue).
        assert (HwEqB : wf_fm G2 Heq_b) by (apply WF_Eq; [apply has_type_eq_sort_tm; auto | apply has_type_True; solve_ctx]).
        assert (HDa : Forall (wf_fm G2) (Heq_b :: D)) by (constructor; auto).
        pose proof (nd_iff_l _ _ _ _ _ _
                      (eq_sort_tm_iff_nd TyPropFm G2 (Heq_b :: D) (TmVar 2) (TmVar 1) eq_refl HDa Ha Hx)
                      (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 (Heq_b :: D) _ ltac:(solve_ctx) HDa (or_introl eq_refl))) as Hax_eq.
        assert (Hf_ev : has_type (TyPropFm :: G2) (TmEvalProp (TmVar 0) (TmVar 4)) TyTwo)
          by (apply has_type_EvalProp; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]).
        pose proof (ipv_eq_cong G2 (Heq_b :: D) TyPropFm TyTwo _ _ _ Hf_ev Hax_eq) as Hev_eq.
        unfold tm_subst0 in Hev_eq; rewrite !tm_subst_EvalProp in Hev_eq; cbn [tm_subst scons] in Hev_eq.
        eapply ipv_eq_trans;
          [ exact Hev_eq
          | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwEqB | exact (ND_AndE1 _ _ _ _ _ _ Hant_and)] ].
      + (* mem a l = tt *)
        set (Hm_l := FmEq TyTwo (TmMemFm (TmVar 2) (TmVar 0)) TmTrue).
        assert (HwMl : wf_fm G2 Hm_l) by (apply WF_Eq; [apply has_type_MemFm; auto | apply has_type_True; solve_ctx]).
        assert (HDl : Forall (wf_fm G2) (Hm_l :: D)) by (constructor; auto).
        eapply ND_ImpE;
          [ eapply ND_ImpE;
              [ apply ND_Hyp; [solve_ctx | exact HDl | right; right; right; left; reflexivity]
              | apply ND_Hyp; [solve_ctx | exact HDl | left; reflexivity] ]
          | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwMl | exact (ND_AndE2 _ _ _ _ _ _ Hant_and)] ]. }
  pose proof (ND_Weak _ _ G [] TyCedent _ eq_refl Hall) as Hall1.
  change (fm_shift (FmForall TyCedent phi)) with (FmForall TyCedent (fm_ren (up_ren S) phi)) in Hall1.
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) (T_Var (TyCedent :: G) 0 TyCedent ltac:(solve_ctx) eq_refl) Hall1) as Hinst.
  rewrite fm_subst0_Var0_up_ren_S in Hinst; exact Hinst.
Qed.

Lemma memFm_evalAnt_nd : forall G Delta a ced nu,
  Forall (wf_fm G) Delta ->
  has_type G a TyPropFm ->
  has_type G ced TyCedent ->
  has_type G nu TyVal ->
  muIPV_nd G Delta (FmEq TyTwo (TmMemFm a ced) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmEvalAnt ced nu) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmEvalProp a nu) TmTrue).
Proof.
  intros G Delta a ced nu HDel Ha Hc Hnu Hm Hant.
  pose proof (ipv_inst3 G Delta TyCedent TyPropFm TyVal ced a nu _ HDel Hc Ha Hnu memFm_evalAnt_prv) as H.
  cbn [fm_subst] in H; rewrite tm_subst_MemFm, tm_subst_EvalAnt, tm_subst_EvalProp in H;
    cbn [tm_subst scons TmTrue] in H.
  eapply ND_ImpE; [eapply ND_ImpE; [exact H | exact Hm] | exact Hant].
Qed.

Lemma memFm_evalSuc_prv :
  muIPV_prv [TyCedent; TyPropFm; TyVal]
    (FmImp (FmEq TyTwo (TmMemFm (TmVar 1) (TmVar 0)) TmTrue)
           (FmImp (FmEq TyTwo (TmEvalProp (TmVar 1) (TmVar 2)) TmTrue)
                  (FmEq TyTwo (TmEvalSuc (TmVar 0) (TmVar 2)) TmTrue))).
Proof.
  apply ipv_to_prv.
  set (G := [TyPropFm; TyVal]).
  set (phi :=
    FmImp (FmEq TyTwo (TmMemFm (TmVar 1) (TmVar 0)) TmTrue)
          (FmImp (FmEq TyTwo (TmEvalProp (TmVar 1) (TmVar 2)) TmTrue)
                 (FmEq TyTwo (TmEvalSuc (TmVar 0) (TmVar 2)) TmTrue))).
  assert (HwPhi : wf_fm (TyCedent :: G) phi).
  { apply WF_Imp; [apply WF_Eq; [apply has_type_MemFm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] |].
    apply WF_Imp; [apply WF_Eq; [apply has_type_EvalProp; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] |].
    apply WF_Eq; [apply has_type_EvalSuc; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx]. }
  assert (Hall : muIPV_nd G [] (FmForall TyCedent phi)).
  { eapply ND_ImpE;
      [ apply prv_to_ipv; [constructor | exact (lemma_3_8_b_list_ind G TyPropFm phi eq_refl HwPhi (D0_Imp _ _ (D0_Eq _ _ _) (D0_Imp _ _ (D0_Eq _ _ _) (D0_Eq _ _ _))))] |].
    apply ND_AndI.
    - unfold phi, fm_subst0; cbn [fm_subst]; rewrite tm_subst_MemFm, tm_subst_EvalSuc, tm_subst_EvalProp;
        cbn [tm_subst scons TmNil TmTrue].
      assert (Ha : has_type G (TmVar 0) TyPropFm) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hnu : has_type G (TmVar 1) TyVal) by (apply T_Var; [solve_ctx | reflexivity]).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_MemFm; [exact Ha | apply has_type_Nil; [reflexivity | solve_ctx]] | apply has_type_True; solve_ctx] |].
      set (D1 := [FmEq TyTwo (TmMemFm (TmVar 0) (TmNil TyPropFm)) TmTrue]).
      assert (HD1 : Forall (wf_fm G) D1)
        by (constructor; [apply WF_Eq; [apply has_type_MemFm; [exact Ha | apply has_type_Nil; [reflexivity | solve_ctx]] | apply has_type_True; solve_ctx] | constructor]).
      apply ND_BotE.
      + apply WF_Imp; [apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; solve_ctx] | apply WF_Eq; [apply has_type_EvalSuc; [apply has_type_Nil; [reflexivity | solve_ctx] | exact Hnu] | apply has_type_True; solve_ctx]].
      + eapply nd_not_elim; [apply false_neq_true_nd; [solve_ctx | exact HD1] |].
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, memFm_nil_nd; [exact HD1 | exact Ha]
          | apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity] ].
    - unfold list_ind_step_fm; apply ND_ForallI; [reflexivity | solve_ctx | constructor |].
      apply ND_ForallI; [reflexivity | solve_ctx | constructor |].
      unfold phi; cbn [fm_ren fm_subst]; rewrite !tm_ren_MemFm, !tm_ren_EvalSuc, !tm_ren_EvalProp,
        !tm_subst_MemFm, !tm_subst_EvalSuc, !tm_subst_EvalProp; cbn [tm_ren tm_subst up_ren scons TmCons TmTrue].
      set (G2 := [TyCedent; TyPropFm; TyPropFm; TyVal]).
      assert (Hl : has_type G2 (TmVar 0) TyCedent) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hx : has_type G2 (TmVar 1) TyPropFm) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Ha : has_type G2 (TmVar 2) TyPropFm) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hnu : has_type G2 (TmVar 3) TyVal) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hxl : has_type G2 (TmCons TyPropFm (TmVar 1) (TmVar 0)) TyCedent) by (apply has_type_Cons; auto).
      set (IH := FmImp (FmEq TyTwo (TmMemFm (TmVar 2) (TmVar 0)) TmTrue)
                       (FmImp (FmEq TyTwo (TmEvalProp (TmVar 2) (TmVar 3)) TmTrue)
                              (FmEq TyTwo (TmEvalSuc (TmVar 0) (TmVar 3)) TmTrue))).
      assert (HwIH : wf_fm G2 IH)
        by (apply WF_Imp; [apply WF_Eq; [apply has_type_MemFm; auto | apply has_type_True; solve_ctx] | apply WF_Imp; [apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; solve_ctx] | apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; solve_ctx]]]).
      assert (HwM : wf_fm G2 (FmEq TyTwo (TmMemFm (TmVar 2) (TmCons TyPropFm (TmVar 1) (TmVar 0))) TmTrue))
        by (apply WF_Eq; [apply has_type_MemFm; auto | apply has_type_True; solve_ctx]).
      assert (HwE : wf_fm G2 (FmEq TyTwo (TmEvalProp (TmVar 2) (TmVar 3)) TmTrue))
        by (apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; solve_ctx]).
      apply ND_ImpI; [exact HwIH | apply ND_ImpI; [exact HwM | apply ND_ImpI; [exact HwE |]]].
      set (D := [FmEq TyTwo (TmEvalProp (TmVar 2) (TmVar 3)) TmTrue;
                 FmEq TyTwo (TmMemFm (TmVar 2) (TmCons TyPropFm (TmVar 1) (TmVar 0))) TmTrue;
                 IH]).
      assert (HD : Forall (wf_fm G2) D)
        by (constructor; [exact HwE | constructor; [exact HwM | constructor; [exact HwIH | constructor]]]).
      assert (Hmem_or : muIPV_nd G2 D
        (FmOr (FmEq TyTwo (TmEqPropFm (TmVar 2) (TmVar 1)) TmTrue)
              (FmEq TyTwo (TmMemFm (TmVar 2) (TmVar 0)) TmTrue))).
      { eapply (nd_iff_l _ _ _ _ _ _ (orB_true_iff_nd G2 D _ _ HD (has_type_eq_sort_tm TyPropFm G2 _ _ eq_refl Ha Hx) (has_type_MemFm _ _ _ Ha Hl))).
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, memFm_cons_nd; [exact HD | exact Ha | exact Hx | exact Hl]
          | apply ND_Hyp; [solve_ctx | exact HD | right; left; reflexivity] ]. }
      assert (Hsuc_or : muIPV_nd G2 D
        (FmOr (FmEq TyTwo (TmEvalProp (TmVar 1) (TmVar 3)) TmTrue)
              (FmEq TyTwo (TmEvalSuc (TmVar 0) (TmVar 3)) TmTrue))).
      { eapply ND_OrE; [exact Hmem_or | |].
        - set (Heq_b := FmEq TyTwo (TmEqPropFm (TmVar 2) (TmVar 1)) TmTrue).
          assert (HwEqB : wf_fm G2 Heq_b) by (apply WF_Eq; [apply has_type_eq_sort_tm; auto | apply has_type_True; solve_ctx]).
          assert (HDa : Forall (wf_fm G2) (Heq_b :: D)) by (constructor; auto).
          pose proof (nd_iff_l _ _ _ _ _ _
                        (eq_sort_tm_iff_nd TyPropFm G2 (Heq_b :: D) (TmVar 2) (TmVar 1) eq_refl HDa Ha Hx)
                        (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 (Heq_b :: D) _ ltac:(solve_ctx) HDa (or_introl eq_refl))) as Hax_eq.
          assert (Hf_ev : has_type (TyPropFm :: G2) (TmEvalProp (TmVar 0) (TmVar 4)) TyTwo)
            by (apply has_type_EvalProp; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]).
          pose proof (ipv_eq_cong G2 (Heq_b :: D) TyPropFm TyTwo _ _ _ Hf_ev Hax_eq) as Hev_eq.
          unfold tm_subst0 in Hev_eq; rewrite !tm_subst_EvalProp in Hev_eq; cbn [tm_subst scons] in Hev_eq.
          apply ND_OrI1; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; solve_ctx] |].
          eapply ipv_eq_trans;
            [ apply ipv_eq_sym; exact Hev_eq
            | apply ND_Hyp; [solve_ctx | exact HDa | right; left; reflexivity] ].
        - set (Hm_l := FmEq TyTwo (TmMemFm (TmVar 2) (TmVar 0)) TmTrue).
          assert (HwMl : wf_fm G2 Hm_l) by (apply WF_Eq; [apply has_type_MemFm; auto | apply has_type_True; solve_ctx]).
          assert (HDl : Forall (wf_fm G2) (Hm_l :: D)) by (constructor; auto).
          apply ND_OrI2; [apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; solve_ctx] |].
          eapply ND_ImpE;
            [ eapply ND_ImpE;
                [ apply ND_Hyp; [solve_ctx | exact HDl | right; right; right; left; reflexivity]
                | apply ND_Hyp; [solve_ctx | exact HDl | left; reflexivity] ]
            | apply ND_Hyp; [solve_ctx | exact HDl | right; left; reflexivity] ]. }
      eapply ipv_eq_trans;
        [ apply evalSuc_cons_nd; [exact HD | exact Hx | exact Hl | exact Hnu]
        | eapply (nd_iff_r _ _ _ _ _ _ (orB_true_iff_nd G2 D _ _ HD (has_type_EvalProp _ _ _ Hx Hnu) (has_type_EvalSuc _ _ _ Hl Hnu)));
          exact Hsuc_or ]. }
  pose proof (ND_Weak _ _ G [] TyCedent _ eq_refl Hall) as Hall1.
  change (fm_shift (FmForall TyCedent phi)) with (FmForall TyCedent (fm_ren (up_ren S) phi)) in Hall1.
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) (T_Var (TyCedent :: G) 0 TyCedent ltac:(solve_ctx) eq_refl) Hall1) as Hinst.
  rewrite fm_subst0_Var0_up_ren_S in Hinst; exact Hinst.
Qed.

Lemma memFm_evalSuc_nd : forall G Delta a ced nu,
  Forall (wf_fm G) Delta ->
  has_type G a TyPropFm ->
  has_type G ced TyCedent ->
  has_type G nu TyVal ->
  muIPV_nd G Delta (FmEq TyTwo (TmMemFm a ced) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmEvalProp a nu) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmEvalSuc ced nu) TmTrue).
Proof.
  intros G Delta a ced nu HDel Ha Hc Hnu Hm Hev.
  pose proof (ipv_inst3 G Delta TyCedent TyPropFm TyVal ced a nu _ HDel Hc Ha Hnu memFm_evalSuc_prv) as H.
  cbn [fm_subst] in H; rewrite tm_subst_MemFm, tm_subst_EvalSuc, tm_subst_EvalProp in H;
    cbn [tm_subst scons TmTrue] in H.
  eapply ND_ImpE; [eapply ND_ImpE; [exact H | exact Hm] | exact Hev].
Qed.

Lemma subCed_evalAnt_prv :
  muIPV_prv [TyCedent; TyCedent; TyVal]
    (FmImp (FmEq TyTwo (TmSubCed (TmVar 0) (TmVar 1)) TmTrue)
           (FmImp (FmEq TyTwo (TmEvalAnt (TmVar 1) (TmVar 2)) TmTrue)
                  (FmEq TyTwo (TmEvalAnt (TmVar 0) (TmVar 2)) TmTrue))).
Proof.
  apply ipv_to_prv.
  set (G := [TyCedent; TyVal]).
  set (phi :=
    FmImp (FmEq TyTwo (TmSubCed (TmVar 0) (TmVar 1)) TmTrue)
          (FmImp (FmEq TyTwo (TmEvalAnt (TmVar 1) (TmVar 2)) TmTrue)
                 (FmEq TyTwo (TmEvalAnt (TmVar 0) (TmVar 2)) TmTrue))).
  assert (HwPhi : wf_fm (TyCedent :: G) phi).
  { apply WF_Imp; [apply WF_Eq; [apply has_type_SubCed; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] |].
    apply WF_Imp; [apply WF_Eq; [apply has_type_EvalAnt; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] |].
    apply WF_Eq; [apply has_type_EvalAnt; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx]. }
  assert (Hall : muIPV_nd G [] (FmForall TyCedent phi)).
  { eapply ND_ImpE;
      [ apply prv_to_ipv; [constructor | exact (lemma_3_8_b_list_ind G TyPropFm phi eq_refl HwPhi (D0_Imp _ _ (D0_Eq _ _ _) (D0_Imp _ _ (D0_Eq _ _ _) (D0_Eq _ _ _))))] |].
    apply ND_AndI.
    - unfold phi, fm_subst0; cbn [fm_subst]; rewrite tm_subst_SubCed, !tm_subst_EvalAnt;
        cbn [tm_subst scons TmNil TmTrue].
      assert (Hc2 : has_type G (TmVar 0) TyCedent) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hnu : has_type G (TmVar 1) TyVal) by (apply T_Var; [solve_ctx | reflexivity]).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_SubCed; [apply has_type_Nil; [reflexivity | solve_ctx] | exact Hc2] | apply has_type_True; solve_ctx] |].
      apply ND_ImpI; [apply WF_Eq; [apply has_type_EvalAnt; auto | apply has_type_True; solve_ctx] |].
      apply evalAnt_nil_nd;
        [ constructor; [apply WF_Eq; [apply has_type_EvalAnt; auto | apply has_type_True; solve_ctx] | constructor; [apply WF_Eq; [apply has_type_SubCed; [apply has_type_Nil; [reflexivity | solve_ctx] | exact Hc2] | apply has_type_True; solve_ctx] | constructor]]
        | exact Hnu ].
    - unfold list_ind_step_fm; apply ND_ForallI; [reflexivity | solve_ctx | constructor |].
      apply ND_ForallI; [reflexivity | solve_ctx | constructor |].
      unfold phi; cbn [fm_ren fm_subst]; rewrite !tm_ren_SubCed, !tm_ren_EvalAnt,
        !tm_subst_SubCed, !tm_subst_EvalAnt; cbn [tm_ren tm_subst up_ren scons TmCons TmTrue].
      set (G2 := [TyCedent; TyPropFm; TyCedent; TyVal]).
      assert (Hl : has_type G2 (TmVar 0) TyCedent) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hx : has_type G2 (TmVar 1) TyPropFm) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hc2 : has_type G2 (TmVar 2) TyCedent) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hnu : has_type G2 (TmVar 3) TyVal) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hxl : has_type G2 (TmCons TyPropFm (TmVar 1) (TmVar 0)) TyCedent) by (apply has_type_Cons; auto).
      set (IH := FmImp (FmEq TyTwo (TmSubCed (TmVar 0) (TmVar 2)) TmTrue)
                       (FmImp (FmEq TyTwo (TmEvalAnt (TmVar 2) (TmVar 3)) TmTrue)
                              (FmEq TyTwo (TmEvalAnt (TmVar 0) (TmVar 3)) TmTrue))).
      assert (HwIH : wf_fm G2 IH)
        by (apply WF_Imp; [apply WF_Eq; [apply has_type_SubCed; auto | apply has_type_True; solve_ctx] | apply WF_Imp; [apply WF_Eq; [apply has_type_EvalAnt; auto | apply has_type_True; solve_ctx] | apply WF_Eq; [apply has_type_EvalAnt; auto | apply has_type_True; solve_ctx]]]).
      assert (HwS : wf_fm G2 (FmEq TyTwo (TmSubCed (TmCons TyPropFm (TmVar 1) (TmVar 0)) (TmVar 2)) TmTrue))
        by (apply WF_Eq; [apply has_type_SubCed; auto | apply has_type_True; solve_ctx]).
      assert (HwA : wf_fm G2 (FmEq TyTwo (TmEvalAnt (TmVar 2) (TmVar 3)) TmTrue))
        by (apply WF_Eq; [apply has_type_EvalAnt; auto | apply has_type_True; solve_ctx]).
      apply ND_ImpI; [exact HwIH | apply ND_ImpI; [exact HwS | apply ND_ImpI; [exact HwA |]]].
      set (D := [FmEq TyTwo (TmEvalAnt (TmVar 2) (TmVar 3)) TmTrue;
                 FmEq TyTwo (TmSubCed (TmCons TyPropFm (TmVar 1) (TmVar 0)) (TmVar 2)) TmTrue;
                 IH]).
      assert (HD : Forall (wf_fm G2) D)
        by (constructor; [exact HwA | constructor; [exact HwS | constructor; [exact HwIH | constructor]]]).
      assert (Hsub_and : muIPV_nd G2 D
        (FmAnd (FmEq TyTwo (TmMemFm (TmVar 1) (TmVar 2)) TmTrue)
               (FmEq TyTwo (TmSubCed (TmVar 0) (TmVar 2)) TmTrue))).
      { eapply (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G2 D _ _ HD (has_type_MemFm _ _ _ Hx Hc2) (has_type_SubCed _ _ _ Hl Hc2))).
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, subCed_cons_nd; [exact HD | exact Hx | exact Hl | exact Hc2]
          | apply ND_Hyp; [solve_ctx | exact HD | right; left; reflexivity] ]. }
      assert (Hx_ev : muIPV_nd G2 D (FmEq TyTwo (TmEvalProp (TmVar 1) (TmVar 3)) TmTrue)).
      { apply (memFm_evalAnt_nd G2 D (TmVar 1) (TmVar 2) (TmVar 3) HD Hx Hc2 Hnu
                 (ND_AndE1 _ _ _ _ _ _ Hsub_and)
                 (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D _ ltac:(solve_ctx) HD (or_introl eq_refl))). }
      assert (Hl_ev : muIPV_nd G2 D (FmEq TyTwo (TmEvalAnt (TmVar 0) (TmVar 3)) TmTrue)).
      { eapply ND_ImpE;
          [ eapply ND_ImpE;
              [ apply ND_Hyp; [solve_ctx | exact HD | right; right; left; reflexivity]
              | exact (ND_AndE2 _ _ _ _ _ _ Hsub_and) ]
          | apply ND_Hyp; [solve_ctx | exact HD | left; reflexivity] ]. }
      eapply ipv_eq_trans;
        [ apply evalAnt_cons_nd; [exact HD | exact Hx | exact Hl | exact Hnu]
        | eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G2 D _ _ HD (has_type_EvalProp _ _ _ Hx Hnu) (has_type_EvalAnt _ _ _ Hl Hnu)));
          apply ND_AndI; [exact Hx_ev | exact Hl_ev] ]. }
  pose proof (ND_Weak _ _ G [] TyCedent _ eq_refl Hall) as Hall1.
  change (fm_shift (FmForall TyCedent phi)) with (FmForall TyCedent (fm_ren (up_ren S) phi)) in Hall1.
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) (T_Var (TyCedent :: G) 0 TyCedent ltac:(solve_ctx) eq_refl) Hall1) as Hinst.
  rewrite fm_subst0_Var0_up_ren_S in Hinst; exact Hinst.
Qed.

Lemma subCed_evalAnt_nd : forall G Delta c1 c2 nu,
  Forall (wf_fm G) Delta ->
  has_type G c1 TyCedent ->
  has_type G c2 TyCedent ->
  has_type G nu TyVal ->
  muIPV_nd G Delta (FmEq TyTwo (TmSubCed c1 c2) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmEvalAnt c2 nu) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmEvalAnt c1 nu) TmTrue).
Proof.
  intros G Delta c1 c2 nu HDel H1 H2 Hnu Hs Ha2.
  pose proof (ipv_inst3 G Delta TyCedent TyCedent TyVal c1 c2 nu _ HDel H1 H2 Hnu subCed_evalAnt_prv) as H.
  cbn [fm_subst] in H; rewrite tm_subst_SubCed, !tm_subst_EvalAnt in H; cbn [tm_subst scons TmTrue] in H.
  eapply ND_ImpE; [eapply ND_ImpE; [exact H | exact Hs] | exact Ha2].
Qed.

Lemma subCed_evalSuc_prv :
  muIPV_prv [TyCedent; TyCedent; TyVal]
    (FmImp (FmEq TyTwo (TmSubCed (TmVar 0) (TmVar 1)) TmTrue)
           (FmImp (FmEq TyTwo (TmEvalSuc (TmVar 0) (TmVar 2)) TmTrue)
                  (FmEq TyTwo (TmEvalSuc (TmVar 1) (TmVar 2)) TmTrue))).
Proof.
  apply ipv_to_prv.
  set (G := [TyCedent; TyVal]).
  set (phi :=
    FmImp (FmEq TyTwo (TmSubCed (TmVar 0) (TmVar 1)) TmTrue)
          (FmImp (FmEq TyTwo (TmEvalSuc (TmVar 0) (TmVar 2)) TmTrue)
                 (FmEq TyTwo (TmEvalSuc (TmVar 1) (TmVar 2)) TmTrue))).
  assert (HwPhi : wf_fm (TyCedent :: G) phi).
  { apply WF_Imp; [apply WF_Eq; [apply has_type_SubCed; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] |].
    apply WF_Imp; [apply WF_Eq; [apply has_type_EvalSuc; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx] |].
    apply WF_Eq; [apply has_type_EvalSuc; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] | apply has_type_True; solve_ctx]. }
  assert (Hall : muIPV_nd G [] (FmForall TyCedent phi)).
  { eapply ND_ImpE;
      [ apply prv_to_ipv; [constructor | exact (lemma_3_8_b_list_ind G TyPropFm phi eq_refl HwPhi (D0_Imp _ _ (D0_Eq _ _ _) (D0_Imp _ _ (D0_Eq _ _ _) (D0_Eq _ _ _))))] |].
    apply ND_AndI.
    - unfold phi, fm_subst0; cbn [fm_subst]; rewrite tm_subst_SubCed, !tm_subst_EvalSuc;
        cbn [tm_subst scons TmNil TmTrue].
      assert (Hc2 : has_type G (TmVar 0) TyCedent) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hnu : has_type G (TmVar 1) TyVal) by (apply T_Var; [solve_ctx | reflexivity]).
      apply ND_ImpI; [apply WF_Eq; [apply has_type_SubCed; [apply has_type_Nil; [reflexivity | solve_ctx] | exact Hc2] | apply has_type_True; solve_ctx] |].
      apply ND_ImpI; [apply WF_Eq; [apply has_type_EvalSuc; [apply has_type_Nil; [reflexivity | solve_ctx] | exact Hnu] | apply has_type_True; solve_ctx] |].
      set (D1 := [FmEq TyTwo (TmEvalSuc (TmNil TyPropFm) (TmVar 1)) TmTrue;
                  FmEq TyTwo (TmSubCed (TmNil TyPropFm) (TmVar 0)) TmTrue]).
      assert (HD1 : Forall (wf_fm G) D1)
        by (constructor; [apply WF_Eq; [apply has_type_EvalSuc; [apply has_type_Nil; [reflexivity | solve_ctx] | exact Hnu] | apply has_type_True; solve_ctx] | constructor; [apply WF_Eq; [apply has_type_SubCed; [apply has_type_Nil; [reflexivity | solve_ctx] | exact Hc2] | apply has_type_True; solve_ctx] | constructor]]).
      apply ND_BotE; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; solve_ctx] |].
      eapply nd_not_elim; [apply false_neq_true_nd; [solve_ctx | exact HD1] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, evalSuc_nil_nd; [exact HD1 | exact Hnu]
        | apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity] ].
    - unfold list_ind_step_fm; apply ND_ForallI; [reflexivity | solve_ctx | constructor |].
      apply ND_ForallI; [reflexivity | solve_ctx | constructor |].
      unfold phi; cbn [fm_ren fm_subst]; rewrite !tm_ren_SubCed, !tm_ren_EvalSuc,
        !tm_subst_SubCed, !tm_subst_EvalSuc; cbn [tm_ren tm_subst up_ren scons TmCons TmTrue].
      set (G2 := [TyCedent; TyPropFm; TyCedent; TyVal]).
      assert (Hl : has_type G2 (TmVar 0) TyCedent) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hx : has_type G2 (TmVar 1) TyPropFm) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hc2 : has_type G2 (TmVar 2) TyCedent) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hnu : has_type G2 (TmVar 3) TyVal) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hxl : has_type G2 (TmCons TyPropFm (TmVar 1) (TmVar 0)) TyCedent) by (apply has_type_Cons; auto).
      set (IH := FmImp (FmEq TyTwo (TmSubCed (TmVar 0) (TmVar 2)) TmTrue)
                       (FmImp (FmEq TyTwo (TmEvalSuc (TmVar 0) (TmVar 3)) TmTrue)
                              (FmEq TyTwo (TmEvalSuc (TmVar 2) (TmVar 3)) TmTrue))).
      assert (HwIH : wf_fm G2 IH)
        by (apply WF_Imp; [apply WF_Eq; [apply has_type_SubCed; auto | apply has_type_True; solve_ctx] | apply WF_Imp; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; solve_ctx] | apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; solve_ctx]]]).
      assert (HwS : wf_fm G2 (FmEq TyTwo (TmSubCed (TmCons TyPropFm (TmVar 1) (TmVar 0)) (TmVar 2)) TmTrue))
        by (apply WF_Eq; [apply has_type_SubCed; auto | apply has_type_True; solve_ctx]).
      assert (HwE : wf_fm G2 (FmEq TyTwo (TmEvalSuc (TmCons TyPropFm (TmVar 1) (TmVar 0)) (TmVar 3)) TmTrue))
        by (apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; solve_ctx]).
      apply ND_ImpI; [exact HwIH | apply ND_ImpI; [exact HwS | apply ND_ImpI; [exact HwE |]]].
      set (D := [FmEq TyTwo (TmEvalSuc (TmCons TyPropFm (TmVar 1) (TmVar 0)) (TmVar 3)) TmTrue;
                 FmEq TyTwo (TmSubCed (TmCons TyPropFm (TmVar 1) (TmVar 0)) (TmVar 2)) TmTrue;
                 IH]).
      assert (HD : Forall (wf_fm G2) D)
        by (constructor; [exact HwE | constructor; [exact HwS | constructor; [exact HwIH | constructor]]]).
      assert (Hsub_and : muIPV_nd G2 D
        (FmAnd (FmEq TyTwo (TmMemFm (TmVar 1) (TmVar 2)) TmTrue)
               (FmEq TyTwo (TmSubCed (TmVar 0) (TmVar 2)) TmTrue))).
      { eapply (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G2 D _ _ HD (has_type_MemFm _ _ _ Hx Hc2) (has_type_SubCed _ _ _ Hl Hc2))).
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, subCed_cons_nd; [exact HD | exact Hx | exact Hl | exact Hc2]
          | apply ND_Hyp; [solve_ctx | exact HD | right; left; reflexivity] ]. }
      assert (Hsuc_or : muIPV_nd G2 D
        (FmOr (FmEq TyTwo (TmEvalProp (TmVar 1) (TmVar 3)) TmTrue)
              (FmEq TyTwo (TmEvalSuc (TmVar 0) (TmVar 3)) TmTrue))).
      { eapply (nd_iff_l _ _ _ _ _ _ (orB_true_iff_nd G2 D _ _ HD (has_type_EvalProp _ _ _ Hx Hnu) (has_type_EvalSuc _ _ _ Hl Hnu))).
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, evalSuc_cons_nd; [exact HD | exact Hx | exact Hl | exact Hnu]
          | apply ND_Hyp; [solve_ctx | exact HD | left; reflexivity] ]. }
      eapply ND_OrE; [exact Hsuc_or | |].
      + set (Hx_t := FmEq TyTwo (TmEvalProp (TmVar 1) (TmVar 3)) TmTrue).
        assert (HwXt : wf_fm G2 Hx_t) by (apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; solve_ctx]).
        assert (HDx : Forall (wf_fm G2) (Hx_t :: D)) by (constructor; auto).
        apply (memFm_evalSuc_nd G2 (Hx_t :: D) (TmVar 1) (TmVar 2) (TmVar 3) HDx Hx Hc2 Hnu).
        * apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwXt | exact (ND_AndE1 _ _ _ _ _ _ Hsub_and)].
        * apply ND_Hyp; [solve_ctx | exact HDx | left; reflexivity].
      + set (Hl_t := FmEq TyTwo (TmEvalSuc (TmVar 0) (TmVar 3)) TmTrue).
        assert (HwLt : wf_fm G2 Hl_t) by (apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; solve_ctx]).
        assert (HDl : Forall (wf_fm G2) (Hl_t :: D)) by (constructor; auto).
        eapply ND_ImpE;
          [ eapply ND_ImpE;
              [ apply ND_Hyp; [solve_ctx | exact HDl | right; right; right; left; reflexivity]
              | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwLt | exact (ND_AndE2 _ _ _ _ _ _ Hsub_and)] ]
          | apply ND_Hyp; [solve_ctx | exact HDl | left; reflexivity] ]. }
  pose proof (ND_Weak _ _ G [] TyCedent _ eq_refl Hall) as Hall1.
  change (fm_shift (FmForall TyCedent phi)) with (FmForall TyCedent (fm_ren (up_ren S) phi)) in Hall1.
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) (T_Var (TyCedent :: G) 0 TyCedent ltac:(solve_ctx) eq_refl) Hall1) as Hinst.
  rewrite fm_subst0_Var0_up_ren_S in Hinst; exact Hinst.
Qed.

Lemma subCed_evalSuc_nd : forall G Delta c1 c2 nu,
  Forall (wf_fm G) Delta ->
  has_type G c1 TyCedent ->
  has_type G c2 TyCedent ->
  has_type G nu TyVal ->
  muIPV_nd G Delta (FmEq TyTwo (TmSubCed c1 c2) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmEvalSuc c1 nu) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmEvalSuc c2 nu) TmTrue).
Proof.
  intros G Delta c1 c2 nu HDel H1 H2 Hnu Hs Hs1.
  pose proof (ipv_inst3 G Delta TyCedent TyCedent TyVal c1 c2 nu _ HDel H1 H2 Hnu subCed_evalSuc_prv) as H.
  cbn [fm_subst] in H; rewrite tm_subst_SubCed, !tm_subst_EvalSuc in H; cbn [tm_subst scons TmTrue] in H.
  eapply ND_ImpE; [eapply ND_ImpE; [exact H | exact Hs] | exact Hs1].
Qed.

(* ========================================================================= *)
(** ** Part 3: Propositional Gentzen [\mathsf{PK}] Proofs as Rose Trees and Cook's [\mathsf{RFN}] Theorem *)
(* ========================================================================= *)

(** Exact 9-tag finite sort [\mathsf{Rule}_{\mathsf{PK}} := ((\mathsf{2} + \mathsf{2}) + (\mathsf{2} + \mathsf{2})) + 1]
    for Gentzen's propositional sequent calculus [\mathsf{PK}]. *)
Definition TyRule4 : ty := TySum TyTwo TyTwo.
Definition TyRule8 : ty := TySum TyRule4 TyRule4.
Definition TyRulePK : ty := TySum TyRule8 TyOne.

Definition TmPK_Id     : tm := TmInl TyRule8 TyOne (TmInl TyRule4 TyRule4 (TmInl TyTwo TyTwo TmFalse)).
Definition TmPK_Struct : tm := TmInl TyRule8 TyOne (TmInl TyRule4 TyRule4 (TmInl TyTwo TyTwo TmTrue)).
Definition TmPK_Cut    : tm := TmInl TyRule8 TyOne (TmInl TyRule4 TyRule4 (TmInr TyTwo TyTwo TmFalse)).
Definition TmPK_NegL   : tm := TmInl TyRule8 TyOne (TmInl TyRule4 TyRule4 (TmInr TyTwo TyTwo TmTrue)).
Definition TmPK_NegR   : tm := TmInl TyRule8 TyOne (TmInr TyRule4 TyRule4 (TmInl TyTwo TyTwo TmFalse)).
Definition TmPK_ConjL  : tm := TmInl TyRule8 TyOne (TmInr TyRule4 TyRule4 (TmInl TyTwo TyTwo TmTrue)).
Definition TmPK_ConjR  : tm := TmInl TyRule8 TyOne (TmInr TyRule4 TyRule4 (TmInr TyTwo TyTwo TmFalse)).
Definition TmPK_DisjL  : tm := TmInl TyRule8 TyOne (TmInr TyRule4 TyRule4 (TmInr TyTwo TyTwo TmTrue)).
Definition TmPK_DisjR  : tm := TmInr TyRule8 TyOne TmUnit.

Lemma has_type_PK_Id : forall G, wf_ctx G = true -> has_type G TmPK_Id TyRulePK.
Proof. intros G H; repeat (apply T_Inl || apply T_Inr || apply has_type_False || apply has_type_True || apply T_Unit || reflexivity || exact H). Qed.
Lemma has_type_PK_Struct : forall G, wf_ctx G = true -> has_type G TmPK_Struct TyRulePK.
Proof. intros G H; repeat (apply T_Inl || apply T_Inr || apply has_type_False || apply has_type_True || apply T_Unit || reflexivity || exact H). Qed.
Lemma has_type_PK_Cut : forall G, wf_ctx G = true -> has_type G TmPK_Cut TyRulePK.
Proof. intros G H; repeat (apply T_Inl || apply T_Inr || apply has_type_False || apply has_type_True || apply T_Unit || reflexivity || exact H). Qed.
Lemma has_type_PK_NegL : forall G, wf_ctx G = true -> has_type G TmPK_NegL TyRulePK.
Proof. intros G H; repeat (apply T_Inl || apply T_Inr || apply has_type_False || apply has_type_True || apply T_Unit || reflexivity || exact H). Qed.
Lemma has_type_PK_NegR : forall G, wf_ctx G = true -> has_type G TmPK_NegR TyRulePK.
Proof. intros G H; repeat (apply T_Inl || apply T_Inr || apply has_type_False || apply has_type_True || apply T_Unit || reflexivity || exact H). Qed.
Lemma has_type_PK_ConjL : forall G, wf_ctx G = true -> has_type G TmPK_ConjL TyRulePK.
Proof. intros G H; repeat (apply T_Inl || apply T_Inr || apply has_type_False || apply has_type_True || apply T_Unit || reflexivity || exact H). Qed.
Lemma has_type_PK_ConjR : forall G, wf_ctx G = true -> has_type G TmPK_ConjR TyRulePK.
Proof. intros G H; repeat (apply T_Inl || apply T_Inr || apply has_type_False || apply has_type_True || apply T_Unit || reflexivity || exact H). Qed.
Lemma has_type_PK_DisjL : forall G, wf_ctx G = true -> has_type G TmPK_DisjL TyRulePK.
Proof. intros G H; repeat (apply T_Inl || apply T_Inr || apply has_type_False || apply has_type_True || apply T_Unit || reflexivity || exact H). Qed.
Lemma has_type_PK_DisjR : forall G, wf_ctx G = true -> has_type G TmPK_DisjR TyRulePK.
Proof. intros G H; repeat (apply T_Inl || apply T_Inr || apply has_type_False || apply has_type_True || apply T_Unit || reflexivity || exact H). Qed.

(** Non-recursive list head/tail accessors via [\mathsf{out}]. *)
Definition TmHeadList (d l : tm) : tm :=
  TmCase (TmOut l) (tm_shift d) (TmFst (TmVar 0)).

Definition TmTailList (tau : ty) (l : tm) : tm :=
  TmCase (TmOut l) (TmNil tau) (TmSnd (TmVar 0)).

Lemma has_type_HeadList : forall G tau d l,
  is_closed tau = true ->
  has_type G d tau ->
  has_type G l (TyList tau) ->
  has_type G (TmHeadList d l) tau.
Proof.
  intros G tau d l Htau Hd Hl.
  assert (Hout : has_type G (TmOut l) (TySum TyOne (TyProd tau (TyList tau))))
    by (rewrite <- unfold_mu_FList; apply T_Out; exact Hl).
  eapply T_Case with (sigma := TyOne) (tau := TyProd tau (TyList tau));
    [ exact Hout
    | apply has_type_weaken; [reflexivity | exact Hd]
    | eapply T_Fst; apply T_Var; [apply wf_ctx_cons; [apply is_closed_Prod; [exact Htau | apply is_closed_TyList; exact Htau] | solve_ctx] | reflexivity] ].
Qed.

Lemma has_type_TailList : forall G tau l,
  is_closed tau = true ->
  has_type G l (TyList tau) ->
  has_type G (TmTailList tau l) (TyList tau).
Proof.
  intros G tau l Htau Hl.
  assert (Hout : has_type G (TmOut l) (TySum TyOne (TyProd tau (TyList tau))))
    by (rewrite <- unfold_mu_FList; apply T_Out; exact Hl).
  eapply T_Case with (sigma := TyOne) (tau := TyProd tau (TyList tau));
    [ exact Hout
    | apply has_type_Nil; [exact Htau | solve_ctx]
    | eapply T_Snd; apply T_Var; [apply wf_ctx_cons; [apply is_closed_Prod; [exact Htau | apply is_closed_TyList; exact Htau] | solve_ctx] | reflexivity] ].
Qed.

Lemma tm_subst_HeadList : forall sig d l,
  tm_subst sig (TmHeadList d l) = TmHeadList (tm_subst sig d) (tm_subst sig l).
Proof.
  intros sig d l; unfold TmHeadList; cbn [tm_subst]; rewrite up_tm_tm_shift; reflexivity.
Qed.

Lemma tm_subst_TailList : forall sig tau l,
  tm_subst sig (TmTailList tau l) = TmTailList tau (tm_subst sig l).
Proof.
  intros sig tau l; unfold TmTailList, TmNil; reflexivity.
Qed.

Definition def_PropFm : tm := TmPropAtom (TmNil TyTwo).
Definition def_PropSeq : tm := TmPair (TmNil TyPropFm) (TmNil TyPropFm).
Definition TyCheckRes : ty := TyProd TyTwo TyPropSeq.
Definition def_CheckRes : tm := TmPair TmFalse def_PropSeq.

Lemma has_type_def_PropFm : forall G, wf_ctx G = true -> has_type G def_PropFm TyPropFm.
Proof. intros G H; apply has_type_PropAtom, has_type_Nil; [reflexivity | exact H]. Qed.

Lemma has_type_def_PropSeq : forall G, wf_ctx G = true -> has_type G def_PropSeq TyPropSeq.
Proof. intros G H; apply T_Pair; (apply has_type_Nil; [reflexivity | exact H]). Qed.

Lemma has_type_def_CheckRes : forall G, wf_ctx G = true -> has_type G def_CheckRes TyCheckRes.
Proof. intros G H; apply T_Pair; [apply has_type_False; exact H | apply has_type_def_PropSeq; exact H]. Qed.

Definition TmHeadFm (ced : tm) : tm := TmHeadList def_PropFm ced.
Definition TmTailCed (ced : tm) : tm := TmTailList TyPropFm ced.

Lemma has_type_HeadFm : forall G ced,
  has_type G ced TyCedent ->
  has_type G (TmHeadFm ced) TyPropFm.
Proof.
  intros G ced Hc; apply has_type_HeadList; [reflexivity | apply has_type_def_PropFm; solve_ctx | exact Hc].
Qed.

Lemma has_type_TailCed : forall G ced,
  has_type G ced TyCedent ->
  has_type G (TmTailCed ced) TyCedent.
Proof.
  intros G ced Hc; apply has_type_TailList; [reflexivity | exact Hc].
Qed.

(** Local rule-checking predicates for each of the 9 Gentzen [\mathsf{PK}] inference rules: *)

Definition check_PK_Id (concl ch : tm) : tm :=
  let A  := TmHeadFm (TmFst concl) in
  let G0 := TmTailCed (TmFst concl) in
  let D0 := TmTailCed (TmSnd concl) in
  TmAndB (eq_sort_tm (TyList TyCheckRes) ch (TmNil TyCheckRes))
         (TmEqPropSeq concl (TmPair (TmCons TyPropFm A G0) (TmCons TyPropFm A D0))).

Definition check_1ch (ch : tm) (body1 : tm -> tm) : tm :=
  let p1 := TmHeadList def_CheckRes ch in
  TmAndB (eq_sort_tm (TyList TyCheckRes) ch (TmCons TyCheckRes p1 (TmNil TyCheckRes)))
         (TmAndB (TmFst p1) (body1 (TmSnd p1))).

Definition check_2ch (ch : tm) (body2 : tm -> tm -> tm) : tm :=
  let p1 := TmHeadList def_CheckRes ch in
  let p2 := TmHeadList def_CheckRes (TmTailList TyCheckRes ch) in
  TmAndB (eq_sort_tm (TyList TyCheckRes) ch
           (TmCons TyCheckRes p1 (TmCons TyCheckRes p2 (TmNil TyCheckRes))))
         (TmAndB (TmAndB (TmFst p1) (TmFst p2)) (body2 (TmSnd p1) (TmSnd p2))).

Definition check_PK_Struct (concl ch : tm) : tm :=
  check_1ch ch (fun s1 =>
    TmAndB (TmSubCed (TmFst s1) (TmFst concl))
           (TmSubCed (TmSnd s1) (TmSnd concl))).

Definition check_PK_Cut (concl ch : tm) : tm :=
  check_2ch ch (fun s1 s2 =>
    let A  := TmHeadFm (TmSnd s1) in
    let G0 := TmFst concl in
    let D0 := TmSnd concl in
    TmAndB (TmEqPropSeq s1 (TmPair G0 (TmCons TyPropFm A D0)))
           (TmEqPropSeq s2 (TmPair (TmCons TyPropFm A G0) D0))).

Definition check_PK_NegL (concl ch : tm) : tm :=
  check_1ch ch (fun s1 =>
    let A  := TmHeadFm (TmSnd s1) in
    let G0 := TmTailCed (TmFst concl) in
    let D0 := TmSnd concl in
    TmAndB (TmEqPropSeq s1 (TmPair G0 (TmCons TyPropFm A D0)))
           (TmEqPropSeq concl (TmPair (TmCons TyPropFm (TmPropNeg A) G0) D0))).

Definition check_PK_NegR (concl ch : tm) : tm :=
  check_1ch ch (fun s1 =>
    let A  := TmHeadFm (TmFst s1) in
    let G0 := TmFst concl in
    let D0 := TmTailCed (TmSnd concl) in
    TmAndB (TmEqPropSeq s1 (TmPair (TmCons TyPropFm A G0) D0))
           (TmEqPropSeq concl (TmPair G0 (TmCons TyPropFm (TmPropNeg A) D0)))).

Definition check_PK_ConjL (concl ch : tm) : tm :=
  check_1ch ch (fun s1 =>
    let A  := TmHeadFm (TmFst s1) in
    let B  := TmHeadFm (TmTailCed (TmFst s1)) in
    let G0 := TmTailCed (TmFst concl) in
    let D0 := TmSnd concl in
    TmAndB (TmEqPropSeq s1 (TmPair (TmCons TyPropFm A (TmCons TyPropFm B G0)) D0))
           (TmEqPropSeq concl (TmPair (TmCons TyPropFm (TmPropConj A B) G0) D0))).

Definition check_PK_ConjR (concl ch : tm) : tm :=
  check_2ch ch (fun s1 s2 =>
    let A  := TmHeadFm (TmSnd s1) in
    let B  := TmHeadFm (TmSnd s2) in
    let G0 := TmFst concl in
    let D0 := TmTailCed (TmSnd concl) in
    TmAndB (TmAndB (TmEqPropSeq s1 (TmPair G0 (TmCons TyPropFm A D0)))
                   (TmEqPropSeq s2 (TmPair G0 (TmCons TyPropFm B D0))))
           (TmEqPropSeq concl (TmPair G0 (TmCons TyPropFm (TmPropConj A B) D0)))).

Definition check_PK_DisjL (concl ch : tm) : tm :=
  check_2ch ch (fun s1 s2 =>
    let A  := TmHeadFm (TmFst s1) in
    let B  := TmHeadFm (TmFst s2) in
    let G0 := TmTailCed (TmFst concl) in
    let D0 := TmSnd concl in
    TmAndB (TmAndB (TmEqPropSeq s1 (TmPair (TmCons TyPropFm A G0) D0))
                   (TmEqPropSeq s2 (TmPair (TmCons TyPropFm B G0) D0)))
           (TmEqPropSeq concl (TmPair (TmCons TyPropFm (TmPropDisj A B) G0) D0))).

Definition check_PK_DisjR (concl ch : tm) : tm :=
  check_1ch ch (fun s1 =>
    let A  := TmHeadFm (TmSnd s1) in
    let B  := TmHeadFm (TmTailCed (TmSnd s1)) in
    let G0 := TmFst concl in
    let D0 := TmTailCed (TmSnd concl) in
    TmAndB (TmEqPropSeq s1 (TmPair G0 (TmCons TyPropFm A (TmCons TyPropFm B D0))))
           (TmEqPropSeq concl (TmPair G0 (TmCons TyPropFm (TmPropDisj A B) D0)))).

Definition check_rule_ok (rule concl ch : tm) : tm :=
  TmIfB (eq_sort_tm TyRulePK rule TmPK_Id)     (check_PK_Id concl ch)
  (TmIfB (eq_sort_tm TyRulePK rule TmPK_Struct) (check_PK_Struct concl ch)
  (TmIfB (eq_sort_tm TyRulePK rule TmPK_Cut)    (check_PK_Cut concl ch)
  (TmIfB (eq_sort_tm TyRulePK rule TmPK_NegL)   (check_PK_NegL concl ch)
  (TmIfB (eq_sort_tm TyRulePK rule TmPK_NegR)   (check_PK_NegR concl ch)
  (TmIfB (eq_sort_tm TyRulePK rule TmPK_ConjL)  (check_PK_ConjL concl ch)
  (TmIfB (eq_sort_tm TyRulePK rule TmPK_ConjR)  (check_PK_ConjR concl ch)
  (TmIfB (eq_sort_tm TyRulePK rule TmPK_DisjL)  (check_PK_DisjL concl ch)
  (TmIfB (eq_sort_tm TyRulePK rule TmPK_DisjR)  (check_PK_DisjR concl ch)
         TmFalse)))))))).

Lemma has_type_check_1ch : forall G ch body1,
  has_type G ch (TyList TyCheckRes) ->
  (forall s1, has_type G s1 TyPropSeq -> has_type G (body1 s1) TyTwo) ->
  has_type G (check_1ch ch body1) TyTwo.
Proof.
  intros G ch body1 Hch Hb.
  assert (Hp1 : has_type G (TmHeadList def_CheckRes ch) TyCheckRes)
    by (apply has_type_HeadList; [reflexivity | apply has_type_def_CheckRes; solve_ctx | exact Hch]).
  apply has_type_AndB;
    [ apply has_type_eq_sort_tm; [reflexivity | exact Hch | apply has_type_Cons; [exact Hp1 | apply has_type_Nil; [reflexivity | solve_ctx]]]
    | apply has_type_AndB; [eapply T_Fst; exact Hp1 | apply Hb; eapply T_Snd; exact Hp1] ].
Qed.

Lemma has_type_check_2ch : forall G ch body2,
  has_type G ch (TyList TyCheckRes) ->
  (forall s1 s2, has_type G s1 TyPropSeq -> has_type G s2 TyPropSeq -> has_type G (body2 s1 s2) TyTwo) ->
  has_type G (check_2ch ch body2) TyTwo.
Proof.
  intros G ch body2 Hch Hb.
  assert (Hp1 : has_type G (TmHeadList def_CheckRes ch) TyCheckRes)
    by (apply has_type_HeadList; [reflexivity | apply has_type_def_CheckRes; solve_ctx | exact Hch]).
  assert (Hp2 : has_type G (TmHeadList def_CheckRes (TmTailList TyCheckRes ch)) TyCheckRes)
    by (apply has_type_HeadList; [reflexivity | apply has_type_def_CheckRes; solve_ctx | apply has_type_TailList; [reflexivity | exact Hch]]).
  apply has_type_AndB;
    [ apply has_type_eq_sort_tm;
        [ reflexivity | exact Hch
        | apply has_type_Cons; [exact Hp1 | apply has_type_Cons; [exact Hp2 | apply has_type_Nil; [reflexivity | solve_ctx]]] ]
    | apply has_type_AndB;
        [ apply has_type_AndB; [eapply T_Fst; exact Hp1 | eapply T_Fst; exact Hp2]
        | apply Hb; [eapply T_Snd; exact Hp1 | eapply T_Snd; exact Hp2] ] ].
Qed.

Ltac solve_pk_check_typed :=
  cbv beta zeta;
  repeat match goal with
  | |- has_type _ (TmIfB _ _ _) _ => apply has_type_IfB
  | |- has_type _ (TmAndB _ _) _ => apply has_type_AndB
  | |- has_type _ (check_1ch _ _) _ => apply has_type_check_1ch; [assumption | intros ? ?]
  | |- has_type _ (check_2ch _ _) _ => apply has_type_check_2ch; [assumption | intros ? ? ? ?]
  | |- has_type _ (TmEqPropSeq _ _) _ => apply (has_type_eq_sort_tm TyPropSeq); [reflexivity | | ]
  | |- has_type _ (eq_sort_tm ?s _ _) _ => apply (has_type_eq_sort_tm s); [reflexivity | | ]
  | |- has_type _ (TmSubCed _ _) _ => apply has_type_SubCed
  | |- has_type _ (TmPair _ _) _ => apply T_Pair
  | |- has_type _ (TmCons TyPropFm _ _) _ => apply has_type_Cons
  | |- has_type _ (TmNil TyCheckRes) _ => apply has_type_Nil; [reflexivity | solve_ctx]
  | |- has_type _ (TmPropNeg _) _ => apply has_type_PropNeg
  | |- has_type _ (TmPropConj _ _) _ => apply has_type_PropConj
  | |- has_type _ (TmPropDisj _ _) _ => apply has_type_PropDisj
  | |- has_type _ (TmHeadFm _) _ => apply has_type_HeadFm
  | |- has_type _ (TmTailCed _) _ => apply has_type_TailCed
  | |- has_type _ (TmFst _) _ => eapply T_Fst
  | |- has_type _ (TmSnd _) _ => eapply T_Snd
  | |- has_type _ TmFalse _ => apply has_type_False; solve_ctx
  | |- has_type _ TmPK_Id _ => apply has_type_PK_Id; solve_ctx
  | |- has_type _ TmPK_Struct _ => apply has_type_PK_Struct; solve_ctx
  | |- has_type _ TmPK_Cut _ => apply has_type_PK_Cut; solve_ctx
  | |- has_type _ TmPK_NegL _ => apply has_type_PK_NegL; solve_ctx
  | |- has_type _ TmPK_NegR _ => apply has_type_PK_NegR; solve_ctx
  | |- has_type _ TmPK_ConjL _ => apply has_type_PK_ConjL; solve_ctx
  | |- has_type _ TmPK_ConjR _ => apply has_type_PK_ConjR; solve_ctx
  | |- has_type _ TmPK_DisjL _ => apply has_type_PK_DisjL; solve_ctx
  | |- has_type _ TmPK_DisjR _ => apply has_type_PK_DisjR; solve_ctx
  | |- has_type _ _ _ => eassumption
  end.

Lemma has_type_check_PK_Id : forall G concl ch,
  has_type G concl TyPropSeq -> has_type G ch (TyList TyCheckRes) -> has_type G (check_PK_Id concl ch) TyTwo.
Proof. intros; unfold check_PK_Id; solve_pk_check_typed. Qed.
Lemma has_type_check_PK_Struct : forall G concl ch,
  has_type G concl TyPropSeq -> has_type G ch (TyList TyCheckRes) -> has_type G (check_PK_Struct concl ch) TyTwo.
Proof. intros; unfold check_PK_Struct; solve_pk_check_typed. Qed.
Lemma has_type_check_PK_Cut : forall G concl ch,
  has_type G concl TyPropSeq -> has_type G ch (TyList TyCheckRes) -> has_type G (check_PK_Cut concl ch) TyTwo.
Proof. intros; unfold check_PK_Cut; solve_pk_check_typed. Qed.
Lemma has_type_check_PK_NegL : forall G concl ch,
  has_type G concl TyPropSeq -> has_type G ch (TyList TyCheckRes) -> has_type G (check_PK_NegL concl ch) TyTwo.
Proof. intros; unfold check_PK_NegL; solve_pk_check_typed. Qed.
Lemma has_type_check_PK_NegR : forall G concl ch,
  has_type G concl TyPropSeq -> has_type G ch (TyList TyCheckRes) -> has_type G (check_PK_NegR concl ch) TyTwo.
Proof. intros; unfold check_PK_NegR; solve_pk_check_typed. Qed.
Lemma has_type_check_PK_ConjL : forall G concl ch,
  has_type G concl TyPropSeq -> has_type G ch (TyList TyCheckRes) -> has_type G (check_PK_ConjL concl ch) TyTwo.
Proof. intros; unfold check_PK_ConjL; solve_pk_check_typed. Qed.
Lemma has_type_check_PK_ConjR : forall G concl ch,
  has_type G concl TyPropSeq -> has_type G ch (TyList TyCheckRes) -> has_type G (check_PK_ConjR concl ch) TyTwo.
Proof. intros; unfold check_PK_ConjR; solve_pk_check_typed. Qed.
Lemma has_type_check_PK_DisjL : forall G concl ch,
  has_type G concl TyPropSeq -> has_type G ch (TyList TyCheckRes) -> has_type G (check_PK_DisjL concl ch) TyTwo.
Proof. intros; unfold check_PK_DisjL; solve_pk_check_typed. Qed.
Lemma has_type_check_PK_DisjR : forall G concl ch,
  has_type G concl TyPropSeq -> has_type G ch (TyList TyCheckRes) -> has_type G (check_PK_DisjR concl ch) TyTwo.
Proof. intros; unfold check_PK_DisjR; solve_pk_check_typed. Qed.

Lemma has_type_check_rule_ok : forall G rule concl ch,
  has_type G rule TyRulePK ->
  has_type G concl TyPropSeq ->
  has_type G ch (TyList TyCheckRes) ->
  has_type G (check_rule_ok rule concl ch) TyTwo.
Proof.
  intros G rule concl ch Hr Hc Hch; unfold check_rule_ok.
  pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
  apply has_type_IfB; [apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hr | apply has_type_PK_Id; exact Hctx] | apply has_type_check_PK_Id; assumption |].
  apply has_type_IfB; [apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hr | apply has_type_PK_Struct; exact Hctx] | apply has_type_check_PK_Struct; assumption |].
  apply has_type_IfB; [apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hr | apply has_type_PK_Cut; exact Hctx] | apply has_type_check_PK_Cut; assumption |].
  apply has_type_IfB; [apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hr | apply has_type_PK_NegL; exact Hctx] | apply has_type_check_PK_NegL; assumption |].
  apply has_type_IfB; [apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hr | apply has_type_PK_NegR; exact Hctx] | apply has_type_check_PK_NegR; assumption |].
  apply has_type_IfB; [apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hr | apply has_type_PK_ConjL; exact Hctx] | apply has_type_check_PK_ConjL; assumption |].
  apply has_type_IfB; [apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hr | apply has_type_PK_ConjR; exact Hctx] | apply has_type_check_PK_ConjR; assumption |].
  apply has_type_IfB; [apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hr | apply has_type_PK_DisjL; exact Hctx] | apply has_type_check_PK_DisjL; assumption |].
  apply has_type_IfB; [apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hr | apply has_type_PK_DisjR; exact Hctx] | apply has_type_check_PK_DisjR; assumption |].
  apply has_type_False; exact Hctx.
Qed.

Lemma tm_subst_HeadFm : forall sig ced,
  tm_subst sig (TmHeadFm ced) = TmHeadFm (tm_subst sig ced).
Proof.
  intros sig ced; unfold TmHeadFm; rewrite tm_subst_HeadList; reflexivity.
Qed.

Lemma tm_subst_TailCed : forall sig ced,
  tm_subst sig (TmTailCed ced) = TmTailCed (tm_subst sig ced).
Proof.
  intros sig ced; unfold TmTailCed; rewrite tm_subst_TailList; reflexivity.
Qed.

Lemma tm_subst_check_1ch : forall sig ch body1 body1',
  (forall s1, tm_subst sig (body1 s1) = body1' (tm_subst sig s1)) ->
  tm_subst sig (check_1ch ch body1) = check_1ch (tm_subst sig ch) body1'.
Proof.
  intros sig ch body1 body1' Hb; unfold check_1ch; cbv zeta.
  rewrite !tm_subst_AndB, (tm_subst_eq_sort_tm (TyList TyCheckRes) _ _ _ eq_refl).
  rewrite Hb; cbn [tm_subst TmCons TmNil]; rewrite !tm_subst_HeadList.
  reflexivity.
Qed.

Lemma tm_subst_check_2ch : forall sig ch body2 body2',
  (forall s1 s2, tm_subst sig (body2 s1 s2) = body2' (tm_subst sig s1) (tm_subst sig s2)) ->
  tm_subst sig (check_2ch ch body2) = check_2ch (tm_subst sig ch) body2'.
Proof.
  intros sig ch body2 body2' Hb; unfold check_2ch; cbv zeta.
  rewrite !tm_subst_AndB, (tm_subst_eq_sort_tm (TyList TyCheckRes) _ _ _ eq_refl).
  rewrite Hb; cbn [tm_subst TmCons TmNil]; rewrite !tm_subst_HeadList, !tm_subst_TailList.
  reflexivity.
Qed.

Ltac solve_tm_subst_pk_body :=
  unfold TmEqPropSeq; cbv zeta;
  repeat rewrite tm_subst_AndB;
  repeat rewrite (tm_subst_eq_sort_tm (TyList TyCheckRes) _ _ _ eq_refl);
  repeat rewrite (tm_subst_eq_sort_tm TyPropSeq _ _ _ eq_refl);
  repeat rewrite tm_subst_SubCed;
  cbn [tm_subst TmPropNeg TmPropConj TmPropDisj TmCons TmNil];
  repeat rewrite tm_subst_HeadFm;
  repeat rewrite tm_subst_TailCed;
  cbn [tm_subst]; reflexivity.

Lemma tm_subst_check_PK_Id : forall sig concl ch,
  tm_subst sig (check_PK_Id concl ch) = check_PK_Id (tm_subst sig concl) (tm_subst sig ch).
Proof. intros; unfold check_PK_Id; solve_tm_subst_pk_body. Qed.

Lemma tm_subst_check_PK_Struct : forall sig concl ch,
  tm_subst sig (check_PK_Struct concl ch) = check_PK_Struct (tm_subst sig concl) (tm_subst sig ch).
Proof. intros; unfold check_PK_Struct; apply tm_subst_check_1ch; intro s1; solve_tm_subst_pk_body. Qed.

Lemma tm_subst_check_PK_Cut : forall sig concl ch,
  tm_subst sig (check_PK_Cut concl ch) = check_PK_Cut (tm_subst sig concl) (tm_subst sig ch).
Proof. intros; unfold check_PK_Cut; apply tm_subst_check_2ch; intros s1 s2; solve_tm_subst_pk_body. Qed.

Lemma tm_subst_check_PK_NegL : forall sig concl ch,
  tm_subst sig (check_PK_NegL concl ch) = check_PK_NegL (tm_subst sig concl) (tm_subst sig ch).
Proof. intros; unfold check_PK_NegL; apply tm_subst_check_1ch; intro s1; solve_tm_subst_pk_body. Qed.

Lemma tm_subst_check_PK_NegR : forall sig concl ch,
  tm_subst sig (check_PK_NegR concl ch) = check_PK_NegR (tm_subst sig concl) (tm_subst sig ch).
Proof. intros; unfold check_PK_NegR; apply tm_subst_check_1ch; intro s1; solve_tm_subst_pk_body. Qed.

Lemma tm_subst_check_PK_ConjL : forall sig concl ch,
  tm_subst sig (check_PK_ConjL concl ch) = check_PK_ConjL (tm_subst sig concl) (tm_subst sig ch).
Proof. intros; unfold check_PK_ConjL; apply tm_subst_check_1ch; intro s1; solve_tm_subst_pk_body. Qed.

Lemma tm_subst_check_PK_ConjR : forall sig concl ch,
  tm_subst sig (check_PK_ConjR concl ch) = check_PK_ConjR (tm_subst sig concl) (tm_subst sig ch).
Proof. intros; unfold check_PK_ConjR; apply tm_subst_check_2ch; intros s1 s2; solve_tm_subst_pk_body. Qed.

Lemma tm_subst_check_PK_DisjL : forall sig concl ch,
  tm_subst sig (check_PK_DisjL concl ch) = check_PK_DisjL (tm_subst sig concl) (tm_subst sig ch).
Proof. intros; unfold check_PK_DisjL; apply tm_subst_check_2ch; intros s1 s2; solve_tm_subst_pk_body. Qed.

Lemma tm_subst_check_PK_DisjR : forall sig concl ch,
  tm_subst sig (check_PK_DisjR concl ch) = check_PK_DisjR (tm_subst sig concl) (tm_subst sig ch).
Proof. intros; unfold check_PK_DisjR; apply tm_subst_check_1ch; intro s1; solve_tm_subst_pk_body. Qed.

Lemma tm_subst_check_rule_ok : forall sig rule concl ch,
  tm_subst sig (check_rule_ok rule concl ch) =
  check_rule_ok (tm_subst sig rule) (tm_subst sig concl) (tm_subst sig ch).
Proof.
  intros sig rule concl ch; unfold check_rule_ok.
  repeat rewrite tm_subst_IfB.
  repeat rewrite (tm_subst_eq_sort_tm TyRulePK _ _ _ eq_refl).
  rewrite tm_subst_check_PK_Id, tm_subst_check_PK_Struct, tm_subst_check_PK_Cut,
    tm_subst_check_PK_NegL, tm_subst_check_PK_NegR, tm_subst_check_PK_ConjL,
    tm_subst_check_PK_ConjR, tm_subst_check_PK_DisjL, tm_subst_check_PK_DisjR.
  reflexivity.
Qed.

(** *** Rose-Tree Proof Sort [\mathsf{Prf} := \mathsf{Rose}(\mathsf{Rule}_{\mathsf{PK}} \times \mathsf{Seq})] and Proof Checker *)

Definition TyPrfLbl : ty := TyProd TyRulePK TyPropSeq.
Definition TyPropPrf : ty := TyRose TyPrfLbl.

Definition prf_check_step : tm :=
  let lbl   := TmFst (TmVar 0) in
  let rule  := TmFst lbl in
  let concl := TmSnd lbl in
  let ch    := TmSnd (TmVar 0) in
  TmPair (check_rule_ok rule concl ch) concl.

Definition prf_check_bound : tm :=
  TmNorm (TmVar 0).

(** Combined Rose-tree proof catamorphism [\mathsf{check\_pair}(\pi) : \mathsf{2} \times \mathsf{Seq}],
    self-bounded by [\norm{\pi}_{\mathsf{Prf}}]. *)
Definition TmCheckPrfPair (pi : tm) : tm :=
  TmIter (FRose TyPrfLbl) TyCheckRes pi prf_check_step (TmNorm pi).

Definition TmValidPrf (pi : tm) : tm :=
  TmFst (TmCheckPrfPair pi).

Definition TmConclPrf (pi : tm) : tm :=
  TmSnd (TmFst (TmOut pi)).

Lemma has_type_prf_check_step :
  has_type [ty_subst0 TyCheckRes (FRose TyPrfLbl)] prf_check_step TyCheckRes.
Proof.
  change (ty_subst0 TyCheckRes (FRose TyPrfLbl)) with (TyProd TyPrfLbl (TyList TyCheckRes)).
  assert (Hz : has_type [TyProd TyPrfLbl (TyList TyCheckRes)] (TmVar 0) (TyProd TyPrfLbl (TyList TyCheckRes)))
    by (apply T_Var; reflexivity).
  unfold prf_check_step; apply T_Pair.
  - apply has_type_check_rule_ok;
      [ eapply T_Fst; eapply T_Fst; exact Hz
      | eapply T_Snd; eapply T_Fst; exact Hz
      | eapply T_Snd; exact Hz ].
  - eapply T_Snd; eapply T_Fst; exact Hz.
Qed.

Lemma has_type_CheckPrfPair : forall G pi,
  has_type G pi TyPropPrf ->
  has_type G (TmCheckPrfPair pi) TyCheckRes.
Proof.
  intros G pi Hpi; pose proof (has_type_wf_ctx _ _ _ Hpi) as Hctx.
  unfold TmCheckPrfPair.
  eapply T_Iter with (tau := TyN1);
    [ reflexivity
    | exact Hpi
    | apply (closed1_weaken_ctx (ty_subst0 TyCheckRes (FRose TyPrfLbl)) TyCheckRes prf_check_step G eq_refl Hctx has_type_prf_check_step)
    | eapply T_Norm; exact Hpi ].
Qed.

Lemma has_type_ValidPrf : forall G pi,
  has_type G pi TyPropPrf ->
  has_type G (TmValidPrf pi) TyTwo.
Proof.
  intros G pi Hpi; eapply T_Fst; apply has_type_CheckPrfPair; exact Hpi.
Qed.

Lemma has_type_ConclPrf : forall G pi,
  has_type G pi TyPropPrf ->
  has_type G (TmConclPrf pi) TyPropSeq.
Proof.
  intros G pi Hpi; unfold TmConclPrf.
  assert (Hout : has_type G (TmOut pi) (TyProd TyPrfLbl (TyList TyPropPrf)))
    by (change (TyProd TyPrfLbl (TyList TyPropPrf)) with (unfold_mu (FRose TyPrfLbl)); apply T_Out; exact Hpi).
  eapply T_Snd; eapply T_Fst; exact Hout.
Qed.

Lemma tm_ren_CheckPrfPair : forall xi pi,
  tm_ren xi (TmCheckPrfPair pi) = TmCheckPrfPair (tm_ren xi pi).
Proof.
  intros xi pi; unfold TmCheckPrfPair; cbn [tm_ren].
  rewrite (closed1_ren_up _ _ prf_check_step xi has_type_prf_check_step); reflexivity.
Qed.

Lemma tm_subst_CheckPrfPair : forall sig pi,
  tm_subst sig (TmCheckPrfPair pi) = TmCheckPrfPair (tm_subst sig pi).
Proof.
  intros sig pi; unfold TmCheckPrfPair; cbn [tm_subst].
  rewrite (closed1_subst_up _ _ prf_check_step sig has_type_prf_check_step); reflexivity.
Qed.

Lemma tm_ren_ValidPrf : forall xi pi,
  tm_ren xi (TmValidPrf pi) = TmValidPrf (tm_ren xi pi).
Proof. intros xi pi; unfold TmValidPrf; cbn [tm_ren]; rewrite tm_ren_CheckPrfPair; reflexivity. Qed.

Lemma tm_subst_ValidPrf : forall sig pi,
  tm_subst sig (TmValidPrf pi) = TmValidPrf (tm_subst sig pi).
Proof. intros sig pi; unfold TmValidPrf; cbn [tm_subst]; rewrite tm_subst_CheckPrfPair; reflexivity. Qed.

Lemma tm_ren_ConclPrf : forall xi pi,
  tm_ren xi (TmConclPrf pi) = TmConclPrf (tm_ren xi pi).
Proof. reflexivity. Qed.

Lemma tm_subst_ConclPrf : forall sig pi,
  tm_subst sig (TmConclPrf pi) = TmConclPrf (tm_subst sig pi).
Proof. reflexivity. Qed.

(** Functorial action of [\mathsf{TmMap}\;(\mathsf{FRose}\;\mathsf{TyPrfLbl})] on [v : \mathsf{TyPrfLbl} \times \mathsf{Prf}^*]. *)
Lemma map_FRose_fst_nd : forall G Delta v g,
  Forall (wf_fm G) Delta ->
  has_type G v (unfold_mu (FRose TyPrfLbl)) ->
  has_type (TyPropPrf :: G) g TyCheckRes ->
  muIPV_nd G Delta
    (FmEq TyPrfLbl (TmFst (TmMap (FRose TyPrfLbl) v [g])) (TmFst v)).
Proof.
  intros G Delta v g HDel Hv Hg.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  change (unfold_mu (FRose TyPrfLbl)) with (TyProd TyPrfLbl (TyList TyPropPrf)) in Hv.
  assert (Hl : has_type G (TmFst v) TyPrfLbl) by (eapply T_Fst; exact Hv).
  assert (Hr : has_type G (TmSnd v) (TyList TyPropPrf)) by (eapply T_Snd; exact Hv).
  assert (Hbs : has_type_branches G [TyPropPrf] [TyCheckRes] [g])
    by (apply TB_Cons; [exact Hg | apply TB_Nil]).
  assert (Heta : muIPV_nd G Delta (FmEq (TyProd TyPrfLbl (TyList TyPropPrf)) v (TmPair (TmFst v) (TmSnd v))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyPrfLbl (TyList TyPropPrf) v Hv)]).
  assert (Hf_m : has_type (TyProd TyPrfLbl (TyList TyPropPrf) :: G)
                   (TmFst (TmMap (FRose TyPrfLbl) (TmVar 0) [tm_ren (up_ren S) g])) TyPrfLbl).
  { eapply T_Fst.
    change (TyProd TyPrfLbl (TyList TyCheckRes)) with (ty_inst [TyCheckRes] (FRose TyPrfLbl)).
    apply (T_Map (TyProd TyPrfLbl (TyList TyPropPrf) :: G) (FRose TyPrfLbl) [TyPropPrf] [TyCheckRes] (TmVar 0) _
             ltac:(solve_ctx) eq_refl eq_refl eq_refl eq_refl
             (T_Var (TyProd TyPrfLbl (TyList TyPropPrf) :: G) 0 _ ltac:(solve_ctx) eq_refl)).
    change [tm_ren (up_ren S) g] with (map (tm_ren (up_ren S)) [g]).
    apply has_type_branches_weaken; [exact Hctx | reflexivity | reflexivity | exact Hbs]. }
  pose proof (ipv_eq_cong G Delta _ TyPrfLbl _ _ _ Hf_m Heta) as Hc1.
  unfold tm_subst0 in Hc1; cbn [tm_subst scons map] in Hc1.
  assert (Hsub_g : forall w, tm_subst (up_tm (scons w TmVar)) (tm_ren (up_ren S) g) = g)
    by (intro w; rewrite tm_subst_ren; transitivity (tm_subst TmVar g); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]).
  rewrite !Hsub_g in Hc1.
  assert (Hd5 : muIPV_nd G Delta
    (FmEq (TyProd TyPrfLbl (TyList TyCheckRes))
      (TmMap (FRose TyPrfLbl) (TmPair (TmFst v) (TmSnd v)) [g])
      (TmPair (TmMap TyPrfLbl (TmFst v) [g]) (TmMap (TyList (TyVar 0)) (TmSnd v) [g]))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D5_Prod Intuitionistic G TyPrfLbl (TyList (TyVar 0)) [TyPropPrf] [TyCheckRes] [g] (TmFst v) (TmSnd v) Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbs Hl Hr)]).
  assert (Hf_f : has_type (TyProd TyPrfLbl (TyList TyCheckRes) :: G) (TmFst (TmVar 0)) TyPrfLbl)
    by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ TyPrfLbl _ _ _ Hf_f Hd5) as Hc2; unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2.
  assert (Htm_l : has_type G (TmMap TyPrfLbl (TmFst v) [g]) TyPrfLbl)
    by (change TyPrfLbl with (ty_inst [TyCheckRes] TyPrfLbl) at 2;
        apply (T_Map G TyPrfLbl [TyPropPrf] [TyCheckRes] (TmFst v) [g] Hctx eq_refl eq_refl eq_refl eq_refl Hl Hbs)).
  assert (Htm_r : has_type G (TmMap (TyList (TyVar 0)) (TmSnd v) [g]) (TyList TyCheckRes))
    by (change (TyList TyCheckRes) with (ty_inst [TyCheckRes] (TyList (TyVar 0)));
        apply (T_Map G (TyList (TyVar 0)) [TyPropPrf] [TyCheckRes] (TmSnd v) [g] Hctx eq_refl eq_refl eq_refl eq_refl Hr Hbs)).
  assert (Hb1 : muIPV_nd G Delta
    (FmEq TyPrfLbl (TmFst (TmPair (TmMap TyPrfLbl (TmFst v) [g]) (TmMap (TyList (TyVar 0)) (TmSnd v) [g])))
                   (TmMap TyPrfLbl (TmFst v) [g])))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyPrfLbl (TyList TyCheckRes) _ _ Htm_l Htm_r)]).
  assert (Hmid : muIPV_nd G Delta (FmEq TyPrfLbl (TmMap TyPrfLbl (TmFst v) [g]) (TmFst v)))
    by (apply (map_closed_id_nd TyPrfLbl G Delta [TyPropPrf] [TyCheckRes] [g] (TmFst v) eq_refl eq_refl eq_refl eq_refl HDel Hbs Hl)).
  eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hc2 | eapply ipv_eq_trans; [exact Hb1 | exact Hmid]]].
Qed.

(** Self-bound verification: [\norm{\mathsf{prf\_check\_step}(\mathsf{map}(v, g))} = \underline{3} \oplus \norm{\mathsf{concl}} \sqsubseteq \norm{\mathsf{in}(v)}_{\mathsf{Prf}}]. *)
Lemma prf_check_step_bound_nd : forall G Delta v g,
  Forall (wf_fm G) Delta ->
  has_type G v (unfold_mu (FRose TyPrfLbl)) ->
  has_type (TyPropPrf :: G) g TyCheckRes ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (tm_subst0 (TmMap (FRose TyPrfLbl) v [g]) prf_check_step))
      (tm_subst0 (TmIn (FRose TyPrfLbl) v) prf_check_bound)).
Proof.
  intros G Delta v g HDel Hv Hg.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  assert (Hbs : has_type_branches G [TyPropPrf] [TyCheckRes] [g])
    by (apply TB_Cons; [exact Hg | apply TB_Nil]).
  set (mv := TmMap (FRose TyPrfLbl) v [g]).
  assert (Hmv : has_type G mv (TyProd TyPrfLbl (TyList TyCheckRes)))
    by (change (TyProd TyPrfLbl (TyList TyCheckRes)) with (ty_inst [TyCheckRes] (FRose TyPrfLbl));
        apply (T_Map G (FRose TyPrfLbl) [TyPropPrf] [TyCheckRes] v [g] Hctx eq_refl eq_refl eq_refl eq_refl Hv Hbs)).
  assert (Hsub_step :
    tm_subst0 mv prf_check_step =
    TmPair (check_rule_ok (TmFst (TmFst mv)) (TmSnd (TmFst mv)) (TmSnd mv)) (TmSnd (TmFst mv))).
  { unfold prf_check_step, tm_subst0; cbn [tm_subst]; rewrite tm_subst_check_rule_ok; reflexivity. }
  rewrite Hsub_step; unfold prf_check_bound, tm_subst0; cbn [tm_subst scons].
  set (ok_t := check_rule_ok (TmFst (TmFst mv)) (TmSnd (TmFst mv)) (TmSnd mv)).
  assert (Hok : has_type G ok_t TyTwo)
    by (apply has_type_check_rule_ok; [eapply T_Fst; eapply T_Fst; exact Hmv | eapply T_Snd; eapply T_Fst; exact Hmv | eapply T_Snd; exact Hmv]).
  pose proof (map_FRose_fst_nd G Delta v g HDel Hv Hg) as Hfst_eq; fold mv in Hfst_eq.
  change (unfold_mu (FRose TyPrfLbl)) with (TyProd TyPrfLbl (TyList TyPropPrf)) in Hv.
  assert (Hf_snd : has_type (TyPrfLbl :: G) (TmSnd (TmVar 0)) TyPropSeq)
    by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyPrfLbl TyPropSeq _ _ _ Hf_snd Hfst_eq) as Hconcl_eq;
    unfold tm_subst0 in Hconcl_eq; cbn [tm_subst scons] in Hconcl_eq.
  assert (Hf_p : has_type (TyPropSeq :: G) (TmNorm (TmPair (tm_shift ok_t) (TmVar 0))) TyN1)
    by (eapply T_Norm; apply T_Pair; [apply has_type_weaken; [reflexivity | exact Hok] | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyPropSeq TyN1 _ _ _ Hf_p Hconcl_eq) as Hnp_eq;
    unfold tm_subst0 in Hnp_eq; cbn [tm_subst scons] in Hnp_eq; rewrite !tm_subst_scons_shift in Hnp_eq.
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnp_eq |].
  set (lbl := TmFst v); set (ell := TmSnd v).
  assert (Hlbl : has_type G lbl TyPrfLbl) by (eapply T_Fst; exact Hv).
  assert (Hell : has_type G ell (TyList TyPropPrf)) by (eapply T_Snd; exact Hv).
  set (rule := TmFst lbl); set (concl := TmSnd lbl).
  assert (Hrule : has_type G rule TyRulePK) by (eapply T_Fst; exact Hlbl).
  assert (Hconcl : has_type G concl TyPropSeq) by (eapply T_Snd; exact Hlbl).
  eapply ipv_sub_eq_l;
    [ apply ipv_eq_sym; exact (norm_pair_TyTwo_eq_nd G Delta TyPropSeq ok_t concl eq_refl HDel Hok Hconcl) |].
  (* Show 3 + ||concl|| <= ||in(v)|| *)
  assert (Hn_in : muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmIn (FRose TyPrfLbl) v)) (TmSucc (TmNorm v))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_In Intuitionistic G (FRose TyPrfLbl) v eq_refl Hv)]).
  assert (Hv_eta : muIPV_nd G Delta (FmEq (TyProd TyPrfLbl (TyList TyPropPrf)) v (TmPair lbl ell)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyPrfLbl (TyList TyPropPrf) v Hv)]).
  assert (Hf_nv : has_type (TyProd TyPrfLbl (TyList TyPropPrf) :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ TyN1 _ _ _ Hf_nv Hv_eta) as Hnv1; unfold tm_subst0 in Hnv1; cbn [tm_subst scons] in Hnv1.
  assert (Hnv2 : muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmPair lbl ell)) (TmSucc (TmAdd (TmNorm lbl) (TmNorm ell)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyPrfLbl (TyList TyPropPrf) lbl ell Hlbl Hell)]).
  assert (Hl_eta : muIPV_nd G Delta (FmEq TyPrfLbl lbl (TmPair rule concl)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyRulePK TyPropSeq lbl Hlbl)]).
  assert (Hf_nl : has_type (TyPrfLbl :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ TyN1 _ _ _ Hf_nl Hl_eta) as Hnl1; unfold tm_subst0 in Hnl1; cbn [tm_subst scons] in Hnl1.
  assert (Hnl2 : muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmPair rule concl)) (TmSucc (TmAdd (TmNorm rule) (TmNorm concl)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyRulePK TyPropSeq rule concl Hrule Hconcl)]).
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hn_in |].
  apply ipv_succ_mono.
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hnv1 | exact Hnv2] |].
  apply ipv_succ_mono.
  (* Need S ||concl|| <= ||lbl|| + ||ell|| *)
  assert (Hle_add1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm lbl) (TmAdd (TmNorm lbl) (TmNorm ell)))).
  { pose proof (ipv_inst2 G Delta TyN1 TyN1 (TmNorm lbl) (TmNorm ell) _ HDel
                  (T_Norm _ _ _ Hlbl) (T_Norm _ _ _ Hell) le_add_r_prv) as H.
    cbn [fm_subst tm_subst scons] in H; exact H. }
  eapply ipv_sub_trans; [| exact Hle_add1].
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hnl1 | exact Hnl2] |].
  apply ipv_succ_mono.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 (TmNorm rule) (TmNorm concl) _ HDel
                (T_Norm _ _ _ Hrule) (T_Norm _ _ _ Hconcl) le_add_l_prv) as H2.
  cbn [fm_subst tm_subst scons] in H2; exact H2.
Qed.

(** Unobstructed [\beta]-unfolding of [\mathsf{TmCheckPrfPair}] via [iter_monotone_beta_nd]! *)
Theorem checkPrfPair_in_beta_nd : forall G Delta v,
  Forall (wf_fm G) Delta ->
  has_type G v (unfold_mu (FRose TyPrfLbl)) ->
  muIPV_nd G Delta
    (FmEq TyCheckRes
      (TmCheckPrfPair (TmIn (FRose TyPrfLbl) v))
      (tm_subst0
        (TmMap (FRose TyPrfLbl) v [TmCheckPrfPair (TmVar 0)])
        prf_check_step)).
Proof.
  intros G Delta v HDel Hv.
  pose proof (iter_monotone_beta_nd (FRose TyPrfLbl) TyCheckRes prf_check_step prf_check_bound
                eq_refl eq_refl has_type_prf_check_step
                (T_Norm [TyPropPrf] (TmVar 0) TyPropPrf (T_Var [TyPropPrf] 0 TyPropPrf eq_refl eq_refl))
                (fun G0 D0 w1 w2 _ _ _ Hsub => ipv_norm_mono G0 D0 TyPropPrf TyPropPrf w1 w2 Hsub)
                (fun G0 D0 v0 g0 HD0 Hv0 Hg0 _ => prf_check_step_bound_nd G0 D0 v0 g0 HD0 Hv0 Hg0)
                G Delta v HDel Hv) as Hbeta.
  exact Hbeta.
Qed.

Local Opaque TmCheckPrfPair.
Arguments TmCheckPrfPair : simpl never.
Arguments check_rule_ok : simpl never.

(** For every proof tree [\pi : \mathsf{Prf}], [\pir(\mathsf{check\_pair}(\pi)) = \mathsf{concl}(\pi)] unconditionally in [\mu\mathsf{IPV}]. *)
Lemma checkPrfPair_snd_eq_concl_nd : forall G Delta pi,
  Forall (wf_fm G) Delta ->
  has_type G pi TyPropPrf ->
  muIPV_nd G Delta (FmEq TyPropSeq (TmSnd (TmCheckPrfPair pi)) (TmConclPrf pi)).
Proof.
  intros G Delta pi HDel Hpi.
  assert (Hout : has_type G (TmOut pi) (unfold_mu (FRose TyPrfLbl))) by (apply T_Out; exact Hpi).
  assert (Heta : muIPV_nd G Delta (FmEq TyPropPrf (TmIn (FRose TyPrfLbl) (TmOut pi)) pi))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Eta Intuitionistic G (FRose TyPrfLbl) pi Hpi)]).
  assert (Hf_cp : has_type (TyPropPrf :: G) (TmSnd (TmCheckPrfPair (TmVar 0))) TyPropSeq)
    by (eapply T_Snd; apply has_type_CheckPrfPair; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyPropPrf TyPropSeq _ _ _ Hf_cp (ipv_eq_sym _ _ _ _ _ Heta)) as Hc1;
    unfold tm_subst0 in Hc1; cbn [tm_subst] in Hc1; rewrite !tm_subst_CheckPrfPair in Hc1; cbn [tm_subst scons] in Hc1.
  pose proof (checkPrfPair_in_beta_nd G Delta (TmOut pi) HDel Hout) as Hbeta.
  assert (Hf_s : has_type (TyCheckRes :: G) (TmSnd (TmVar 0)) TyPropSeq)
    by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyCheckRes TyPropSeq _ _ _ Hf_s Hbeta) as Hc2;
    unfold tm_subst0 in Hc2 at 1 2; cbn [tm_subst scons] in Hc2.
  set (cbr := TmCheckPrfPair (TmVar 0)).
  assert (Hcbr : has_type (TyPropPrf :: G) cbr TyCheckRes)
    by (apply has_type_CheckPrfPair; apply T_Var; [solve_ctx | reflexivity]).
  set (mv := TmMap (FRose TyPrfLbl) (TmOut pi) [cbr]).
  assert (Hmv : has_type G mv (TyProd TyPrfLbl (TyList TyCheckRes)))
    by (change (TyProd TyPrfLbl (TyList TyCheckRes)) with (ty_inst [TyCheckRes] (FRose TyPrfLbl));
        apply (T_Map G (FRose TyPrfLbl) [TyPropPrf] [TyCheckRes] (TmOut pi) [cbr]
                 ltac:(solve_ctx) eq_refl eq_refl eq_refl eq_refl Hout
                 (TB_Cons _ _ _ _ _ _ _ Hcbr (TB_Nil _)))).
  assert (Hsub_step :
    tm_subst0 mv prf_check_step =
    TmPair (check_rule_ok (TmFst (TmFst mv)) (TmSnd (TmFst mv)) (TmSnd mv)) (TmSnd (TmFst mv)))
    by (unfold prf_check_step, tm_subst0; cbn [tm_subst]; rewrite tm_subst_check_rule_ok; reflexivity).
  fold cbr mv in Hc2; rewrite Hsub_step in Hc2.
  assert (Hb2 : muIPV_nd G Delta
    (FmEq TyPropSeq
      (TmSnd (TmPair (check_rule_ok (TmFst (TmFst mv)) (TmSnd (TmFst mv)) (TmSnd mv)) (TmSnd (TmFst mv))))
      (TmSnd (TmFst mv)))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D2_Snd Intuitionistic G TyTwo TyPropSeq _ (TmSnd (TmFst mv)));
      [ apply has_type_check_rule_ok; [eapply T_Fst; eapply T_Fst; exact Hmv | eapply T_Snd; eapply T_Fst; exact Hmv | eapply T_Snd; exact Hmv]
      | eapply T_Snd; eapply T_Fst; exact Hmv ]. }
  pose proof (map_FRose_fst_nd G Delta (TmOut pi) cbr HDel Hout Hcbr) as Hfst; fold mv in Hfst.
  assert (Hf_s2 : has_type (TyPrfLbl :: G) (TmSnd (TmVar 0)) TyPropSeq)
    by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyPrfLbl TyPropSeq _ _ _ Hf_s2 Hfst) as Hconcl;
    unfold tm_subst0 in Hconcl; cbn [tm_subst scons] in Hconcl.
  eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hc2 | eapply ipv_eq_trans; [exact Hb2 | exact Hconcl]]].
Qed.

(** Action of [\mathsf{TmMap}\;(\mathsf{TyList}\;(\mathsf{TyVar}\;0))] on [\varepsilon_{\mathsf{Prf}}] and [r :: \ell]. *)
Definition map_check_list (ell : tm) : tm :=
  TmMap (TyList (TyVar 0)) ell [TmCheckPrfPair (TmVar 0)].

Lemma has_type_map_check_list : forall G ell,
  has_type G ell (TyList TyPropPrf) ->
  has_type G (map_check_list ell) (TyList TyCheckRes).
Proof.
  intros G ell Hell.
  change (TyList TyCheckRes) with (ty_inst [TyCheckRes] (TyList (TyVar 0))).
  apply (T_Map G (TyList (TyVar 0)) [TyPropPrf] [TyCheckRes] ell _
           ltac:(solve_ctx) eq_refl eq_refl eq_refl eq_refl Hell).
  apply TB_Cons; [apply has_type_CheckPrfPair, T_Var; [solve_ctx | reflexivity] | apply TB_Nil].
Qed.

Lemma map_check_list_nil_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq (TyList TyCheckRes) (map_check_list (TmNil TyPropPrf)) (TmNil TyCheckRes)).
Proof.
  intros G Delta Hctx HDel.
  set (cbr := TmCheckPrfPair (TmVar 0)).
  assert (Hbs : has_type_branches G [TyPropPrf] [TyCheckRes] [cbr])
    by (apply TB_Cons; [apply has_type_CheckPrfPair, T_Var; [solve_ctx | reflexivity] | apply TB_Nil]).
  set (F_open := TySum TyOne (TyProd (TyVar 1) (TyVar 0))).
  set (b0 := TmMap (TyMu F_open) (TmVar 0) [tm_ren (up_ren S) cbr]).
  assert (Hbs2 : has_type_branches G [TyList TyPropPrf; TyPropPrf] [TyList TyCheckRes; TyCheckRes] [b0; cbr]).
  { apply TB_Cons.
    - change (TyList TyCheckRes) with (ty_inst [TyCheckRes] (TyMu F_open)).
      apply (T_Map (TyList TyPropPrf :: G) (TyMu F_open) [TyPropPrf] [TyCheckRes] (TmVar 0) _
               ltac:(solve_ctx) eq_refl eq_refl eq_refl eq_refl
               (T_Var (TyList TyPropPrf :: G) 0 (TyList TyPropPrf) ltac:(solve_ctx) eq_refl)).
      change [tm_ren (up_ren S) cbr] with (map (tm_ren (up_ren S)) [cbr]).
      apply has_type_branches_weaken; [exact Hctx | reflexivity | reflexivity | exact Hbs].
    - exact Hbs. }
  assert (Hv : has_type G (TmInl TyOne (TyProd TyPropPrf (TyList TyPropPrf)) TmUnit)
                 (unfold_mu (ty_subst (up_ty (list_ty_subst [TyPropPrf])) F_open)))
    by (change (unfold_mu (ty_subst (up_ty (list_ty_subst [TyPropPrf])) F_open)) with (TySum TyOne (TyProd TyPropPrf (TyList TyPropPrf)));
        apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  assert (Hm_mu : muIPV_nd G Delta
    (FmEq (TyList TyCheckRes)
      (map_check_list (TmNil TyPropPrf))
      (TmIn (FList TyCheckRes)
        (TmMap F_open (TmInl TyOne (TyProd TyPropPrf (TyList TyPropPrf)) TmUnit) [b0; cbr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_Mu Intuitionistic G F_open [TyPropPrf] [TyCheckRes] [cbr]
             (TmInl TyOne (TyProd TyPropPrf (TyList TyPropPrf)) TmUnit)
             Hctx eq_refl eq_refl eq_refl eq_refl Hbs Hv). }
  assert (Hm_sl : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyCheckRes (TyList TyCheckRes)))
      (TmMap F_open (TmInl TyOne (TyProd TyPropPrf (TyList TyPropPrf)) TmUnit) [b0; cbr])
      (TmInl TyOne (TyProd TyCheckRes (TyList TyCheckRes)) (TmMap TyOne TmUnit [b0; cbr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumL Intuitionistic G TyOne (TyProd (TyVar 1) (TyVar 0))
             [TyList TyPropPrf; TyPropPrf] [TyList TyCheckRes; TyCheckRes] [b0; cbr] TmUnit
             Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbs2 (T_Unit G Hctx)). }
  assert (Hm_one : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [b0; cbr]) TmUnit))
    by (apply ND_Ax; [exact HDel | exact (Ax_D5_One Intuitionistic G [TyList TyPropPrf; TyPropPrf] [TyList TyCheckRes; TyCheckRes] [b0; cbr] Hctx eq_refl eq_refl eq_refl Hbs2)]).
  assert (Hf1 : has_type (TyOne :: G)
    (TmIn (FList TyCheckRes) (TmInl TyOne (TyProd TyCheckRes (TyList TyCheckRes)) (TmVar 0))) (TyList TyCheckRes))
    by (apply T_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]).
  assert (Hf2 : has_type (TySum TyOne (TyProd TyCheckRes (TyList TyCheckRes)) :: G)
    (TmIn (FList TyCheckRes) (TmVar 0)) (TyList TyCheckRes))
    by (apply T_In; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Hm_sl) as Hc2; unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 Hm_one) as Hc1; unfold tm_subst0 in Hc1; cbn [tm_subst scons] in Hc1.
  eapply ipv_eq_trans; [exact Hm_mu | eapply ipv_eq_trans; [exact Hc2 | exact Hc1]].
Qed.

Lemma map_check_list_cons_nd : forall G Delta r ell,
  Forall (wf_fm G) Delta ->
  has_type G r TyPropPrf ->
  has_type G ell (TyList TyPropPrf) ->
  muIPV_nd G Delta
    (FmEq (TyList TyCheckRes)
      (map_check_list (TmCons TyPropPrf r ell))
      (TmCons TyCheckRes (TmCheckPrfPair r) (map_check_list ell))).
Proof.
  intros G Delta r ell HDel Hr Hell.
  pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
  set (cbr := TmCheckPrfPair (TmVar 0)).
  assert (Hbs : has_type_branches G [TyPropPrf] [TyCheckRes] [cbr])
    by (apply TB_Cons; [apply has_type_CheckPrfPair, T_Var; [solve_ctx | reflexivity] | apply TB_Nil]).
  set (F_open := TySum TyOne (TyProd (TyVar 1) (TyVar 0))).
  set (b0 := TmMap (TyMu F_open) (TmVar 0) [tm_ren (up_ren S) cbr]).
  assert (Hbs2 : has_type_branches G [TyList TyPropPrf; TyPropPrf] [TyList TyCheckRes; TyCheckRes] [b0; cbr]).
  { apply TB_Cons.
    - change (TyList TyCheckRes) with (ty_inst [TyCheckRes] (TyMu F_open)).
      apply (T_Map (TyList TyPropPrf :: G) (TyMu F_open) [TyPropPrf] [TyCheckRes] (TmVar 0) _
               ltac:(solve_ctx) eq_refl eq_refl eq_refl eq_refl
               (T_Var (TyList TyPropPrf :: G) 0 (TyList TyPropPrf) ltac:(solve_ctx) eq_refl)).
      change [tm_ren (up_ren S) cbr] with (map (tm_ren (up_ren S)) [cbr]).
      apply has_type_branches_weaken; [exact Hctx | reflexivity | reflexivity | exact Hbs].
    - exact Hbs. }
  assert (Hv : has_type G (TmInr TyOne (TyProd TyPropPrf (TyList TyPropPrf)) (TmPair r ell))
                 (unfold_mu (ty_subst (up_ty (list_ty_subst [TyPropPrf])) F_open)))
    by (change (unfold_mu (ty_subst (up_ty (list_ty_subst [TyPropPrf])) F_open)) with (TySum TyOne (TyProd TyPropPrf (TyList TyPropPrf)));
        apply T_Inr; [reflexivity | apply T_Pair; auto]).
  assert (Hm_mu : muIPV_nd G Delta
    (FmEq (TyList TyCheckRes)
      (map_check_list (TmCons TyPropPrf r ell))
      (TmIn (FList TyCheckRes)
        (TmMap F_open (TmInr TyOne (TyProd TyPropPrf (TyList TyPropPrf)) (TmPair r ell)) [b0; cbr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_Mu Intuitionistic G F_open [TyPropPrf] [TyCheckRes] [cbr]
             (TmInr TyOne (TyProd TyPropPrf (TyList TyPropPrf)) (TmPair r ell))
             Hctx eq_refl eq_refl eq_refl eq_refl Hbs Hv). }
  assert (Hm_sr : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyCheckRes (TyList TyCheckRes)))
      (TmMap F_open (TmInr TyOne (TyProd TyPropPrf (TyList TyPropPrf)) (TmPair r ell)) [b0; cbr])
      (TmInr TyOne (TyProd TyCheckRes (TyList TyCheckRes))
        (TmMap (TyProd (TyVar 1) (TyVar 0)) (TmPair r ell) [b0; cbr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_SumR Intuitionistic G TyOne (TyProd (TyVar 1) (TyVar 0))
             [TyList TyPropPrf; TyPropPrf] [TyList TyCheckRes; TyCheckRes] [b0; cbr] (TmPair r ell)
             Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbs2 (T_Pair G r ell _ _ Hr Hell)). }
  assert (Hm_p : muIPV_nd G Delta
    (FmEq (TyProd TyCheckRes (TyList TyCheckRes))
      (TmMap (TyProd (TyVar 1) (TyVar 0)) (TmPair r ell) [b0; cbr])
      (TmPair (TmMap (TyVar 1) r [b0; cbr]) (TmMap (TyVar 0) ell [b0; cbr])))).
  { apply ND_Ax; [exact HDel |].
    exact (Ax_D5_Prod Intuitionistic G (TyVar 1) (TyVar 0)
             [TyList TyPropPrf; TyPropPrf] [TyList TyCheckRes; TyCheckRes] [b0; cbr] r ell
             Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbs2 Hr Hell). }
  assert (Hv1 : muIPV_nd G Delta (FmEq TyCheckRes (TmMap (TyVar 1) r [b0; cbr]) (TmCheckPrfPair r))).
  { pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
      (Ax_D5_Var Intuitionistic G [TyList TyPropPrf; TyPropPrf] [TyList TyCheckRes; TyCheckRes] [b0; cbr]
         1 TyPropPrf TyCheckRes cbr r Hctx eq_refl eq_refl eq_refl Hbs2 eq_refl eq_refl eq_refl Hr)) as H1.
    unfold cbr, tm_subst0 in H1; rewrite tm_subst_CheckPrfPair in H1; cbn [tm_subst scons] in H1; exact H1. }
  assert (Hv0 : muIPV_nd G Delta (FmEq (TyList TyCheckRes) (TmMap (TyVar 0) ell [b0; cbr]) (map_check_list ell))).
  { pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta _ HDel
      (Ax_D5_Var Intuitionistic G [TyList TyPropPrf; TyPropPrf] [TyList TyCheckRes; TyCheckRes] [b0; cbr]
         0 (TyList TyPropPrf) (TyList TyCheckRes) b0 ell Hctx eq_refl eq_refl eq_refl Hbs2 eq_refl eq_refl eq_refl Hell)) as H0.
    assert (Hb0_eq : b0 = TmMap (TyMu F_open) (TmVar 0) [cbr])
      by (unfold b0, cbr; rewrite tm_ren_CheckPrfPair; reflexivity).
    assert (Hsub_b0 : tm_subst0 ell b0 = map_check_list ell)
      by (rewrite Hb0_eq; unfold map_check_list, cbr, tm_subst0; cbn [tm_subst map scons];
          rewrite tm_subst_CheckPrfPair; cbn [tm_subst up_tm scons]; reflexivity).
    rewrite Hsub_b0 in H0; exact H0. }
  assert (Hmp_eq : muIPV_nd G Delta
    (FmEq (TyProd TyCheckRes (TyList TyCheckRes))
      (TmMap (TyProd (TyVar 1) (TyVar 0)) (TmPair r ell) [b0; cbr])
      (TmPair (TmCheckPrfPair r) (map_check_list ell))))
    by (eapply ipv_eq_trans; [exact Hm_p | apply ipv_pair_cong_nd; [exact Hv1 | exact Hv0]]).
  assert (Hf1 : has_type (TyProd TyCheckRes (TyList TyCheckRes) :: G)
    (TmIn (FList TyCheckRes) (TmInr TyOne (TyProd TyCheckRes (TyList TyCheckRes)) (TmVar 0))) (TyList TyCheckRes))
    by (apply T_In; [reflexivity | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]).
  assert (Hf2 : has_type (TySum TyOne (TyProd TyCheckRes (TyList TyCheckRes)) :: G)
    (TmIn (FList TyCheckRes) (TmVar 0)) (TyList TyCheckRes))
    by (apply T_In; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf2 Hm_sr) as Hc2; unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2.
  pose proof (ipv_eq_cong G Delta _ _ _ _ _ Hf1 Hmp_eq) as Hc1; unfold tm_subst0 in Hc1; cbn [tm_subst scons] in Hc1.
  eapply ipv_eq_trans; [exact Hm_mu | eapply ipv_eq_trans; [exact Hc2 | exact Hc1]].
Qed.

(** [\beta]-unfolding of [\mathsf{TmValidPrf}] and [\mathsf{TmConclPrf}] on [\mathsf{TmRoseNode}]: *)
Lemma conclPrf_rose_nd : forall G Delta lbl ell,
  Forall (wf_fm G) Delta ->
  has_type G lbl TyPrfLbl ->
  has_type G ell (TyList TyPropPrf) ->
  muIPV_nd G Delta (FmEq TyPropSeq (TmConclPrf (TmRoseNode TyPrfLbl lbl ell)) (TmSnd lbl)).
Proof.
  intros G Delta lbl ell HDel Hlbl Hell.
  assert (Hv : has_type G (TmPair lbl ell) (unfold_mu (FRose TyPrfLbl)))
    by (change (unfold_mu (FRose TyPrfLbl)) with (TyProd TyPrfLbl (TyList TyPropPrf)); apply T_Pair; auto).
  assert (Hb_out : muIPV_nd G Delta (FmEq (TyProd TyPrfLbl (TyList TyPropPrf)) (TmOut (TmRoseNode TyPrfLbl lbl ell)) (TmPair lbl ell)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G (FRose TyPrfLbl) (TmPair lbl ell) eq_refl Hv)]).
  assert (Hf : has_type (TyProd TyPrfLbl (TyList TyPropPrf) :: G) (TmSnd (TmFst (TmVar 0))) TyPropSeq)
    by (eapply T_Snd; eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta _ TyPropSeq _ _ _ Hf Hb_out) as Hc1; unfold tm_subst0 in Hc1; cbn [tm_subst scons] in Hc1.
  assert (Hb1 : muIPV_nd G Delta (FmEq TyPrfLbl (TmFst (TmPair lbl ell)) lbl))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyPrfLbl (TyList TyPropPrf) lbl ell Hlbl Hell)]).
  assert (Hf2 : has_type (TyPrfLbl :: G) (TmSnd (TmVar 0)) TyPropSeq)
    by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyPrfLbl TyPropSeq _ _ _ Hf2 Hb1) as Hc2; unfold tm_subst0 in Hc2; cbn [tm_subst scons] in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Lemma validPrf_rose_nd : forall G Delta lbl ell,
  Forall (wf_fm G) Delta ->
  has_type G lbl TyPrfLbl ->
  has_type G ell (TyList TyPropPrf) ->
  muIPV_nd G Delta
    (FmEq TyTwo
      (TmValidPrf (TmRoseNode TyPrfLbl lbl ell))
      (check_rule_ok (TmFst lbl) (TmSnd lbl) (map_check_list ell))).
Proof.
  intros G Delta lbl ell HDel Hlbl Hell.
  pose proof (has_type_wf_ctx _ _ _ Hlbl) as Hctx.
  assert (Hv : has_type G (TmPair lbl ell) (unfold_mu (FRose TyPrfLbl)))
    by (change (unfold_mu (FRose TyPrfLbl)) with (TyProd TyPrfLbl (TyList TyPropPrf)); apply T_Pair; auto).
  pose proof (checkPrfPair_in_beta_nd G Delta (TmPair lbl ell) HDel Hv) as Hbeta.
  assert (Hf_f : has_type (TyCheckRes :: G) (TmFst (TmVar 0)) TyTwo)
    by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyCheckRes TyTwo _ _ _ Hf_f Hbeta) as Hc1;
    unfold tm_subst0 in Hc1 at 1 2; cbn [tm_subst scons] in Hc1.
  set (cbr := TmCheckPrfPair (TmVar 0)).
  assert (Hbs : has_type_branches G [TyPropPrf] [TyCheckRes] [cbr])
    by (apply TB_Cons; [apply has_type_CheckPrfPair, T_Var; [solve_ctx | reflexivity] | apply TB_Nil]).
  assert (Hd5 : muIPV_nd G Delta
    (FmEq (TyProd TyPrfLbl (TyList TyCheckRes))
      (TmMap (FRose TyPrfLbl) (TmPair lbl ell) [cbr])
      (TmPair (TmMap TyPrfLbl lbl [cbr]) (map_check_list ell))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D5_Prod Intuitionistic G TyPrfLbl (TyList (TyVar 0)) [TyPropPrf] [TyCheckRes] [cbr] lbl ell Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbs Hlbl Hell)]).
  assert (Hmid : muIPV_nd G Delta (FmEq TyPrfLbl (TmMap TyPrfLbl lbl [cbr]) lbl))
    by (apply (map_closed_id_nd TyPrfLbl G Delta [TyPropPrf] [TyCheckRes] [cbr] lbl eq_refl eq_refl eq_refl eq_refl HDel Hbs Hlbl)).
  assert (Hmap_eq : muIPV_nd G Delta
    (FmEq (TyProd TyPrfLbl (TyList TyCheckRes))
      (TmMap (FRose TyPrfLbl) (TmPair lbl ell) [cbr])
      (TmPair lbl (map_check_list ell)))).
  { eapply ipv_eq_trans; [exact Hd5 |].
    apply ipv_pair_cong_nd; [exact Hmid | apply ND_EqI; [exact HDel | apply has_type_map_check_list; exact Hell]]. }
  assert (Hf_st : has_type (TyProd TyPrfLbl (TyList TyCheckRes) :: G) (TmFst prf_check_step) TyTwo)
    by (eapply T_Fst; apply (closed1_weaken_ctx (ty_subst0 TyCheckRes (FRose TyPrfLbl)) TyCheckRes prf_check_step G eq_refl Hctx has_type_prf_check_step)).
  pose proof (ipv_eq_cong G Delta _ TyTwo _ _ _ Hf_st Hmap_eq) as Hc2.
  assert (Hsub_fst : forall w, tm_subst0 w (TmFst prf_check_step) = TmFst (tm_subst0 w prf_check_step))
    by reflexivity.
  rewrite !Hsub_fst in Hc2; fold cbr in Hc1.
  eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hc2 |]].
  set (mch := map_check_list ell).
  assert (Hmch : has_type G mch (TyList TyCheckRes)) by (apply has_type_map_check_list; exact Hell).
  unfold prf_check_step, tm_subst0; cbn [tm_subst]; rewrite tm_subst_check_rule_ok; cbn [tm_subst scons].
  set (pl := TmPair lbl mch).
  assert (Hpl : has_type G pl (TyProd TyPrfLbl (TyList TyCheckRes))) by (apply T_Pair; auto).
  assert (Hb_p1 : muIPV_nd G Delta
    (FmEq TyTwo
      (TmFst (TmPair (check_rule_ok (TmFst (TmFst pl)) (TmSnd (TmFst pl)) (TmSnd pl)) (TmSnd (TmFst pl))))
      (check_rule_ok (TmFst (TmFst pl)) (TmSnd (TmFst pl)) (TmSnd pl)))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D2_Fst Intuitionistic G TyTwo TyPropSeq);
      [ apply has_type_check_rule_ok; [eapply T_Fst; eapply T_Fst; exact Hpl | eapply T_Snd; eapply T_Fst; exact Hpl | eapply T_Snd; exact Hpl]
      | eapply T_Snd; eapply T_Fst; exact Hpl ]. }
  eapply ipv_eq_trans; [exact Hb_p1 |].
  assert (Hfl : muIPV_nd G Delta (FmEq TyPrfLbl (TmFst pl) lbl))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyPrfLbl (TyList TyCheckRes) lbl mch Hlbl Hmch)]).
  assert (Hsl : muIPV_nd G Delta (FmEq (TyList TyCheckRes) (TmSnd pl) mch))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyPrfLbl (TyList TyCheckRes) lbl mch Hlbl Hmch)]).
  assert (Hf_c1 : has_type (TyPrfLbl :: G) (check_rule_ok (TmFst (TmVar 0)) (TmSnd (TmVar 0)) (tm_shift (TmSnd pl))) TyTwo)
    by (apply has_type_check_rule_ok; [eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Snd; exact Hpl]]).
  assert (Hf_c2 : has_type (TyList TyCheckRes :: G) (check_rule_ok (tm_shift (TmFst lbl)) (tm_shift (TmSnd lbl)) (TmVar 0)) TyTwo)
    by (apply has_type_check_rule_ok; [apply has_type_weaken; [reflexivity | eapply T_Fst; exact Hlbl] | apply has_type_weaken; [reflexivity | eapply T_Snd; exact Hlbl] | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyPrfLbl TyTwo _ _ _ Hf_c1 Hfl) as Hk1.
  pose proof (ipv_eq_cong G Delta (TyList TyCheckRes) TyTwo _ _ _ Hf_c2 Hsl) as Hk2.
  unfold tm_subst0 in Hk1, Hk2;
    repeat rewrite tm_subst_check_rule_ok in Hk1; repeat rewrite tm_subst_check_rule_ok in Hk2;
    repeat rewrite tm_subst_scons_shift in Hk1; repeat rewrite tm_subst_scons_shift in Hk2;
    cbn [tm_subst scons] in Hk1, Hk2.
  eapply ipv_eq_trans; [exact Hk1 | exact Hk2].
Qed.

(** *** Premise-Extraction and Per-Rule Soundness Lemmas in [\mu\mathsf{IPV}] *)

Lemma ifB_true_or_nd : forall G Delta c t1 t0,
  Forall (wf_fm G) Delta ->
  has_type G c TyTwo ->
  has_type G t1 TyTwo ->
  has_type G t0 TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (TmIfB c t1 t0) TmTrue) ->
  muIPV_nd G Delta (FmOr (FmEq TyTwo t1 TmTrue) (FmEq TyTwo t0 TmTrue)).
Proof.
  intros G Delta c t1 t0 HDel Hc H1 H0 Hif.
  pose proof (has_type_wf_ctx _ _ _ Hc) as Hctx.
  assert (HwT1 : wf_fm G (FmEq TyTwo t1 TmTrue)) by (apply WF_Eq; [exact H1 | apply has_type_True; exact Hctx]).
  assert (HwT0 : wf_fm G (FmEq TyTwo t0 TmTrue)) by (apply WF_Eq; [exact H0 | apply has_type_True; exact Hctx]).
  eapply ND_OrE; [exact (two_exhaust_nd G Delta c HDel Hc) | |].
  - set (D1 := FmEq TyTwo c TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hc | apply has_type_False; exact Hctx] | exact HDel]).
    pose proof (ipv_ifB_cong_nd G D1 TyTwo c TmFalse t1 t1 t0 t0 Hc (has_type_False G Hctx) H1 H1 H0 H0
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hctx HD1 (or_introl eq_refl))
                  (ND_EqI Intuitionistic (muPV_axiom Intuitionistic) _ _ _ _ HD1 H1) (ND_EqI Intuitionistic (muPV_axiom Intuitionistic) _ _ _ _ HD1 H0)) as Hcg.
    pose proof (ifB_false_nd G D1 TyTwo t1 t0 HD1 H1 H0) as Hbf.
    apply ND_OrI2; [exact HwT1 |].
    eapply ipv_eq_trans;
      [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hcg | exact Hbf]
      | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hc | apply has_type_False; exact Hctx] | exact Hif] ].
  - set (D1 := FmEq TyTwo c TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hc | apply has_type_True; exact Hctx] | exact HDel]).
    pose proof (ipv_ifB_cong_nd G D1 TyTwo c TmTrue t1 t1 t0 t0 Hc (has_type_True G Hctx) H1 H1 H0 H0
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hctx HD1 (or_introl eq_refl))
                  (ND_EqI Intuitionistic (muPV_axiom Intuitionistic) _ _ _ _ HD1 H1) (ND_EqI Intuitionistic (muPV_axiom Intuitionistic) _ _ _ _ HD1 H0)) as Hcg.
    pose proof (ifB_true_nd G D1 TyTwo t1 t0 HD1 H1 H0) as Hbt.
    apply ND_OrI1; [exact HwT0 |].
    eapply ipv_eq_trans;
      [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hcg | exact Hbt]
      | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hc | apply has_type_True; exact Hctx] | exact Hif] ].
Qed.

(** Generic extraction of 1-premise IH from [map_check_list ell = p1 :: nil] and [fst p1 = tt]. *)
Lemma extract_1ch_ih_nd : forall G Delta ell p1 nu,
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList TyPropPrf) ->
  has_type G p1 TyCheckRes ->
  has_type G nu TyVal ->
  muIPV_nd G Delta
    (FmBForallSub TyPropPrf (TyList TyPropPrf) ell
      (FmImp (FmEq TyTwo (TmValidPrf (TmVar 0)) TmTrue)
             (FmEq TyTwo (TmEvalSeq (TmConclPrf (TmVar 0)) (tm_shift nu)) TmTrue))) ->
  muIPV_nd G Delta (FmEq (TyList TyCheckRes) (map_check_list ell) (TmCons TyCheckRes p1 (TmNil TyCheckRes))) ->
  muIPV_nd G Delta (FmEq TyTwo (TmFst p1) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmEvalSeq (TmSnd p1) nu) TmTrue).
Proof.
  intros G Delta ell p1 nu HDel Hell Hp1 Hnu HIH Hmeq Hfp1.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  assert (HwGoal : wf_fm G (FmEq TyTwo (TmEvalSeq (TmSnd p1) nu) TmTrue))
    by (apply WF_Eq; [apply has_type_EvalSeq; [eapply T_Snd; exact Hp1 | exact Hnu] | apply has_type_True; exact Hctx]).
  apply (ipv_list_exhaust_nd G Delta TyPropPrf ell _ eq_refl HDel Hell HwGoal).
  - (* ell = nil -> contradiction *)
    set (D1 := FmEq (TyList TyPropPrf) ell (TmNil TyPropPrf) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hell | apply has_type_Nil; [reflexivity | exact Hctx]] | exact HDel]).
    assert (Hf_m : has_type (TyList TyPropPrf :: G) (map_check_list (TmVar 0)) (TyList TyCheckRes))
      by (apply has_type_map_check_list, T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf_m (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc.
    unfold tm_subst0, map_check_list in Hc; cbn [tm_subst map scons] in Hc;
      repeat rewrite tm_subst_CheckPrfPair in Hc; cbn [tm_ren tm_subst up_ren up_tm scons] in Hc.
    pose proof (map_check_list_nil_nd G D1 Hctx HD1) as Hmn.
    pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _
                  (WF_Eq G _ ell (TmNil TyPropPrf) Hell (has_type_Nil G TyPropPrf eq_refl Hctx)) Hmeq) as Hmeq1.
    apply ND_BotE; [exact HwGoal |].
    apply (nil_neq_cons_nd G D1 TyCheckRes p1 (TmNil TyCheckRes) eq_refl).
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hmn | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | exact Hmeq1]].
  - (* ell = r1 :: ell1 *)
    set (G2 := TyList TyPropPrf :: TyPropPrf :: G).
    set (D2 := FmEq (TyList TyPropPrf) (tm_shift (tm_shift ell)) (TmCons TyPropPrf (TmVar 1) (TmVar 0))
               :: FmSub TyPropPrf (TyList TyPropPrf) (TmVar 1) (tm_shift (tm_shift ell))
               :: FmSub (TyList TyPropPrf) (TyList TyPropPrf) (TmVar 0) (tm_shift (tm_shift ell))
               :: map fm_shift (map fm_shift Delta)).
    assert (Hl1 : has_type G2 (TmVar 0) (TyList TyPropPrf)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hr1 : has_type G2 (TmVar 1) TyPropPrf) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hell2 : has_type G2 (tm_shift (tm_shift ell)) (TyList TyPropPrf)) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hell).
    assert (Hp1_2 : has_type G2 (tm_shift (tm_shift p1)) TyCheckRes) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hp1).
    assert (Hnu2 : has_type G2 (tm_shift (tm_shift nu)) TyVal) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hnu).
    assert (HD2 : Forall (wf_fm G2) D2).
    { unfold D2; constructor; [apply WF_Eq; [exact Hell2 | apply has_type_Cons; auto] |].
      constructor; [apply WF_Sub; auto | constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]]]. }
    assert (Hsh_map : forall t, tm_shift (map_check_list t) = map_check_list (tm_shift t)).
    { intro t; unfold map_check_list, tm_shift; cbn [tm_ren map]; rewrite tm_ren_CheckPrfPair; reflexivity. }
    pose proof (ND_Weak _ _ _ _ (TyList TyPropPrf) _ eq_refl (ND_Weak _ _ G Delta TyPropPrf _ eq_refl Hmeq)) as Hmeq_w0.
    assert (Hmeq2 : muIPV_nd G2 D2
      (FmEq (TyList TyCheckRes) (map_check_list (tm_shift (tm_shift ell)))
            (TmCons TyCheckRes (tm_shift (tm_shift p1)) (TmNil TyCheckRes)))).
    { pose proof (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hmeq_w0 D2 HD2
                    (fun p Hp => or_intror (or_intror (or_intror Hp)))) as Hw.
      unfold fm_shift in Hw; cbn [fm_ren] in Hw; fold (tm_shift (map_check_list ell)) (tm_shift p1) in Hw;
        rewrite Hsh_map in Hw; fold (tm_shift (map_check_list (tm_shift ell))) (tm_shift (tm_shift p1)) in Hw;
        rewrite Hsh_map in Hw; exact Hw. }
    assert (Hf_m : has_type (TyList TyPropPrf :: G2) (map_check_list (TmVar 0)) (TyList TyCheckRes))
      by (apply has_type_map_check_list, T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_m (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))) as Hc.
    unfold tm_subst0, map_check_list in Hc; cbn [tm_subst map scons] in Hc;
      repeat rewrite tm_subst_CheckPrfPair in Hc; cbn [tm_ren tm_subst up_ren up_tm scons] in Hc.
    pose proof (map_check_list_cons_nd G2 D2 (TmVar 1) (TmVar 0) HD2 Hr1 Hl1) as Hmc.
    assert (Hcons_eq : muIPV_nd G2 D2
      (FmEq (TyList TyCheckRes)
        (TmCons TyCheckRes (TmCheckPrfPair (TmVar 1)) (map_check_list (TmVar 0)))
        (TmCons TyCheckRes (tm_shift (tm_shift p1)) (TmNil TyCheckRes))))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hmc | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | exact Hmeq2]]).
    destruct (cons_inj_nd G2 D2 TyCheckRes _ _ _ _ eq_refl Hcons_eq) as [Hcp_eq _].
    (* Lift HIH and Hfp1 to G2, D2 *)
    pose proof (ND_Weak _ _ _ _ (TyList TyPropPrf) _ eq_refl (ND_Weak _ _ G Delta TyPropPrf _ eq_refl HIH)) as HIH_w0.
    pose proof (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) HIH_w0 D2 HD2
                  (fun p Hp => or_intror (or_intror (or_intror Hp)))) as HIH2.
    unfold fm_shift in HIH2; rewrite !fm_ren_BForallSub in HIH2; cbn [fm_ren] in HIH2;
      rewrite !tm_ren_ValidPrf, !tm_ren_EvalSeq, !tm_ren_ConclPrf in HIH2; cbn [tm_ren up_ren] in HIH2.
    replace (tm_ren (up_ren S) (tm_ren (up_ren S) (tm_shift nu)))
      with (tm_shift (tm_shift (tm_shift nu))) in HIH2
      by (unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G2 D2 TyPropPrf (TyList TyPropPrf) (TmVar 1) (tm_shift (tm_shift ell)) _
                  Hr1 Hell2 HIH2
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D2 _ ltac:(solve_ctx) HD2 (or_intror (or_introl eq_refl)))) as Hinst.
    unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
      rewrite tm_subst_ValidPrf, tm_subst_EvalSeq, tm_subst_ConclPrf in Hinst;
      cbn [tm_subst scons TmTrue] in Hinst; rewrite tm_subst_scons_shift in Hinst.
    (* ValidPrf r1 = fst (CheckPrfPair r1) = fst p1 = tt *)
    pose proof (ND_Weak _ _ _ _ (TyList TyPropPrf) _ eq_refl (ND_Weak _ _ G Delta TyPropPrf _ eq_refl Hfp1)) as Hfp_w0.
    pose proof (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hfp_w0 D2 HD2
                  (fun p Hp => or_intror (or_intror (or_intror Hp)))) as Hfp2.
    unfold fm_shift in Hfp2; cbn [fm_ren TmTrue] in Hfp2.
    assert (Hf_fst : has_type (TyCheckRes :: G2) (TmFst (TmVar 0)) TyTwo)
      by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 TyCheckRes TyTwo _ _ _ Hf_fst Hcp_eq) as Hfeq;
      unfold tm_subst0 in Hfeq; cbn [tm_subst scons] in Hfeq.
    assert (Hval_r1 : muIPV_nd G2 D2 (FmEq TyTwo (TmValidPrf (TmVar 1)) TmTrue))
      by (eapply ipv_eq_trans; [exact Hfeq | exact Hfp2]).
    pose proof (ND_ImpE _ _ _ _ _ _ Hinst Hval_r1) as Hev_r1.
    (* ConclPrf r1 = snd (CheckPrfPair r1) = snd p1 *)
    pose proof (checkPrfPair_snd_eq_concl_nd G2 D2 (TmVar 1) HD2 Hr1) as Hsc1.
    assert (Hf_snd : has_type (TyCheckRes :: G2) (TmSnd (TmVar 0)) TyPropSeq)
      by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 TyCheckRes TyPropSeq _ _ _ Hf_snd Hcp_eq) as Hseq;
      unfold tm_subst0 in Hseq; cbn [tm_subst scons] in Hseq.
    assert (Hc_eq : muIPV_nd G2 D2 (FmEq TyPropSeq (TmConclPrf (TmVar 1)) (TmSnd (tm_shift (tm_shift p1)))))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hsc1 | exact Hseq]).
    assert (Hf_ev : has_type (TyPropSeq :: G2) (TmEvalSeq (TmVar 0) (tm_shift (tm_shift (tm_shift nu)))) TyTwo)
      by (apply has_type_EvalSeq; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu2]]).
    pose proof (ipv_eq_cong G2 D2 TyPropSeq TyTwo _ _ _ Hf_ev Hc_eq) as Hev_eq;
      unfold tm_subst0 in Hev_eq; rewrite !tm_subst_EvalSeq in Hev_eq; cbn [tm_subst scons] in Hev_eq;
      rewrite !tm_subst_scons_shift in Hev_eq.
    unfold fm_shift; cbn [fm_ren TmTrue]; rewrite !tm_ren_EvalSeq; cbn [tm_ren];
      fold (tm_shift p1) (tm_shift nu); fold (tm_shift (tm_shift p1)) (tm_shift (tm_shift nu)).
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hev_eq | exact Hev_r1].
Qed.

(** Generic extraction of 2-premise IHs from [map_check_list ell = p1 :: p2 :: nil] and [fst p1 = tt = fst p2]. *)
Lemma extract_2ch_ih_nd : forall G Delta ell p1 p2 nu,
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList TyPropPrf) ->
  has_type G p1 TyCheckRes ->
  has_type G p2 TyCheckRes ->
  has_type G nu TyVal ->
  muIPV_nd G Delta
    (FmBForallSub TyPropPrf (TyList TyPropPrf) ell
      (FmImp (FmEq TyTwo (TmValidPrf (TmVar 0)) TmTrue)
             (FmEq TyTwo (TmEvalSeq (TmConclPrf (TmVar 0)) (tm_shift nu)) TmTrue))) ->
  muIPV_nd G Delta
    (FmEq (TyList TyCheckRes) (map_check_list ell)
          (TmCons TyCheckRes p1 (TmCons TyCheckRes p2 (TmNil TyCheckRes)))) ->
  muIPV_nd G Delta (FmEq TyTwo (TmFst p1) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmFst p2) TmTrue) ->
  muIPV_nd G Delta
    (FmAnd (FmEq TyTwo (TmEvalSeq (TmSnd p1) nu) TmTrue)
           (FmEq TyTwo (TmEvalSeq (TmSnd p2) nu) TmTrue)).
Proof.
  intros G Delta ell p1 p2 nu HDel Hell Hp1 Hp2 Hnu HIH Hmeq Hfp1 Hfp2.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  assert (HwGoal : wf_fm G
    (FmAnd (FmEq TyTwo (TmEvalSeq (TmSnd p1) nu) TmTrue)
           (FmEq TyTwo (TmEvalSeq (TmSnd p2) nu) TmTrue)))
    by (apply WF_And; (apply WF_Eq; [apply has_type_EvalSeq; [eapply T_Snd; eassumption | exact Hnu] | apply has_type_True; exact Hctx])).
  apply (ipv_list_exhaust_nd G Delta TyPropPrf ell _ eq_refl HDel Hell HwGoal).
  - (* ell = nil -> contradiction *)
    set (D1 := FmEq (TyList TyPropPrf) ell (TmNil TyPropPrf) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hell | apply has_type_Nil; [reflexivity | exact Hctx]] | exact HDel]).
    assert (Hf_m : has_type (TyList TyPropPrf :: G) (map_check_list (TmVar 0)) (TyList TyCheckRes))
      by (apply has_type_map_check_list, T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G D1 _ _ _ _ _ Hf_m (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc.
    unfold tm_subst0, map_check_list in Hc; cbn [tm_subst map scons] in Hc;
      repeat rewrite tm_subst_CheckPrfPair in Hc; cbn [tm_ren tm_subst up_ren up_tm scons] in Hc.
    pose proof (map_check_list_nil_nd G D1 Hctx HD1) as Hmn.
    pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _
                  (WF_Eq G _ ell (TmNil TyPropPrf) Hell (has_type_Nil G TyPropPrf eq_refl Hctx)) Hmeq) as Hmeq1.
    apply ND_BotE; [exact HwGoal |].
    apply (nil_neq_cons_nd G D1 TyCheckRes p1 (TmCons TyCheckRes p2 (TmNil TyCheckRes)) eq_refl).
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hmn | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | exact Hmeq1]].
  - (* ell = r1 :: ell1 *)
    set (G2 := TyList TyPropPrf :: TyPropPrf :: G).
    set (D2 := FmEq (TyList TyPropPrf) (tm_shift (tm_shift ell)) (TmCons TyPropPrf (TmVar 1) (TmVar 0))
               :: FmSub TyPropPrf (TyList TyPropPrf) (TmVar 1) (tm_shift (tm_shift ell))
               :: FmSub (TyList TyPropPrf) (TyList TyPropPrf) (TmVar 0) (tm_shift (tm_shift ell))
               :: map fm_shift (map fm_shift Delta)).
    assert (Hl1 : has_type G2 (TmVar 0) (TyList TyPropPrf)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hr1 : has_type G2 (TmVar 1) TyPropPrf) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hell2 : has_type G2 (tm_shift (tm_shift ell)) (TyList TyPropPrf)) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hell).
    assert (Hp1_2 : has_type G2 (tm_shift (tm_shift p1)) TyCheckRes) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hp1).
    assert (Hp2_2 : has_type G2 (tm_shift (tm_shift p2)) TyCheckRes) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hp2).
    assert (Hnu2 : has_type G2 (tm_shift (tm_shift nu)) TyVal) by (repeat (apply has_type_weaken; [reflexivity |]); exact Hnu).
    assert (HD2 : Forall (wf_fm G2) D2).
    { unfold D2; constructor; [apply WF_Eq; [exact Hell2 | apply has_type_Cons; auto] |].
      constructor; [apply WF_Sub; auto | constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]]]. }
    assert (Hsh_map : forall t, tm_shift (map_check_list t) = map_check_list (tm_shift t)).
    { intro t; unfold map_check_list, tm_shift; cbn [tm_ren map]; rewrite tm_ren_CheckPrfPair; reflexivity. }
    pose proof (ND_Weak _ _ _ _ (TyList TyPropPrf) _ eq_refl (ND_Weak _ _ G Delta TyPropPrf _ eq_refl Hmeq)) as Hmeq_w0.
    assert (Hmeq2 : muIPV_nd G2 D2
      (FmEq (TyList TyCheckRes) (map_check_list (tm_shift (tm_shift ell)))
            (TmCons TyCheckRes (tm_shift (tm_shift p1))
              (TmCons TyCheckRes (tm_shift (tm_shift p2)) (TmNil TyCheckRes))))).
    { pose proof (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hmeq_w0 D2 HD2
                    (fun p Hp => or_intror (or_intror (or_intror Hp)))) as Hw.
      unfold fm_shift in Hw; cbn [fm_ren] in Hw;
        fold (tm_shift (map_check_list ell)) (tm_shift p1) (tm_shift p2) in Hw;
        rewrite Hsh_map in Hw;
        fold (tm_shift (map_check_list (tm_shift ell))) (tm_shift (tm_shift p1)) (tm_shift (tm_shift p2)) in Hw;
        rewrite Hsh_map in Hw; cbn [tm_ren TmNil] in Hw; exact Hw. }
    assert (Hf_m : has_type (TyList TyPropPrf :: G2) (map_check_list (TmVar 0)) (TyList TyCheckRes))
      by (apply has_type_map_check_list, T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hf_m (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))) as Hc.
    unfold tm_subst0, map_check_list in Hc; cbn [tm_subst map scons] in Hc;
      repeat rewrite tm_subst_CheckPrfPair in Hc; cbn [tm_ren tm_subst up_ren up_tm scons] in Hc.
    pose proof (map_check_list_cons_nd G2 D2 (TmVar 1) (TmVar 0) HD2 Hr1 Hl1) as Hmc.
    assert (Hcons_eq : muIPV_nd G2 D2
      (FmEq (TyList TyCheckRes)
        (TmCons TyCheckRes (TmCheckPrfPair (TmVar 1)) (map_check_list (TmVar 0)))
        (TmCons TyCheckRes (tm_shift (tm_shift p1))
          (TmCons TyCheckRes (tm_shift (tm_shift p2)) (TmNil TyCheckRes)))))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hmc | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc | exact Hmeq2]]).
    destruct (cons_inj_nd G2 D2 TyCheckRes _ _ _ _ eq_refl Hcons_eq) as [Hcp1_eq Htl_eq].
    (* Lift HIH, Hfp1, Hfp2 to G2, D2 *)
    pose proof (ND_Weak _ _ _ _ (TyList TyPropPrf) _ eq_refl (ND_Weak _ _ G Delta TyPropPrf _ eq_refl HIH)) as HIH_w0.
    pose proof (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) HIH_w0 D2 HD2
                  (fun p Hp => or_intror (or_intror (or_intror Hp)))) as HIH2.
    unfold fm_shift in HIH2; rewrite !fm_ren_BForallSub in HIH2; cbn [fm_ren] in HIH2;
      rewrite !tm_ren_ValidPrf, !tm_ren_EvalSeq, !tm_ren_ConclPrf in HIH2; cbn [tm_ren up_ren] in HIH2.
    replace (tm_ren (up_ren S) (tm_ren (up_ren S) (tm_shift nu)))
      with (tm_shift (tm_shift (tm_shift nu))) in HIH2
      by (unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
    pose proof (ND_Weak _ _ _ _ (TyList TyPropPrf) _ eq_refl (ND_Weak _ _ G Delta TyPropPrf _ eq_refl Hfp1)) as Hfp1_w0.
    pose proof (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hfp1_w0 D2 HD2
                  (fun p Hp => or_intror (or_intror (or_intror Hp)))) as Hfp1_2.
    unfold fm_shift in Hfp1_2; cbn [fm_ren TmTrue] in Hfp1_2.
    pose proof (ND_Weak _ _ _ _ (TyList TyPropPrf) _ eq_refl (ND_Weak _ _ G Delta TyPropPrf _ eq_refl Hfp2)) as Hfp2_w0.
    pose proof (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hfp2_w0 D2 HD2
                  (fun p Hp => or_intror (or_intror (or_intror Hp)))) as Hfp2_2.
    unfold fm_shift in Hfp2_2; cbn [fm_ren TmTrue] in Hfp2_2.
    (* First conjunct: s1 via Hcp1_eq and r1 <= ell *)
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G2 D2 TyPropPrf (TyList TyPropPrf) (TmVar 1) (tm_shift (tm_shift ell)) _
                  Hr1 Hell2 HIH2
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D2 _ ltac:(solve_ctx) HD2 (or_intror (or_introl eq_refl)))) as Hinst1.
    unfold fm_subst0 in Hinst1; cbn [fm_subst] in Hinst1;
      rewrite tm_subst_ValidPrf, tm_subst_EvalSeq, tm_subst_ConclPrf in Hinst1;
      cbn [tm_subst scons TmTrue] in Hinst1; rewrite tm_subst_scons_shift in Hinst1.
    assert (Hf_fst : has_type (TyCheckRes :: G2) (TmFst (TmVar 0)) TyTwo)
      by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 TyCheckRes TyTwo _ _ _ Hf_fst Hcp1_eq) as Hfeq1;
      unfold tm_subst0 in Hfeq1; cbn [tm_subst scons] in Hfeq1.
    pose proof (ND_ImpE _ _ _ _ _ _ Hinst1 (ipv_eq_trans _ _ _ _ _ _ Hfeq1 Hfp1_2)) as Hev_r1.
    pose proof (checkPrfPair_snd_eq_concl_nd G2 D2 (TmVar 1) HD2 Hr1) as Hsc1.
    assert (Hf_snd : has_type (TyCheckRes :: G2) (TmSnd (TmVar 0)) TyPropSeq)
      by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 TyCheckRes TyPropSeq _ _ _ Hf_snd Hcp1_eq) as Hseq1;
      unfold tm_subst0 in Hseq1; cbn [tm_subst scons] in Hseq1.
    assert (Hc1_eq : muIPV_nd G2 D2 (FmEq TyPropSeq (TmConclPrf (TmVar 1)) (TmSnd (tm_shift (tm_shift p1)))))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hsc1 | exact Hseq1]).
    assert (Hf_ev : has_type (TyPropSeq :: G2) (TmEvalSeq (TmVar 0) (tm_shift (tm_shift (tm_shift nu)))) TyTwo)
      by (apply has_type_EvalSeq; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu2]]).
    pose proof (ipv_eq_cong G2 D2 TyPropSeq TyTwo _ _ _ Hf_ev Hc1_eq) as Hev1_eq;
      unfold tm_subst0 in Hev1_eq; rewrite !tm_subst_EvalSeq in Hev1_eq; cbn [tm_subst scons] in Hev1_eq;
      rewrite !tm_subst_scons_shift in Hev1_eq.
    assert (Hres1 : muIPV_nd G2 D2 (FmEq TyTwo (TmEvalSeq (TmSnd (tm_shift (tm_shift p1))) (tm_shift (tm_shift nu))) TmTrue))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hev1_eq | exact Hev_r1]).
    (* Second conjunct: restrict HIH2 to ell1 <= ell, then apply extract_1ch_ih_nd to ell1! *)
    assert (HIH_ell1 : muIPV_nd G2 D2
      (FmBForallSub TyPropPrf (TyList TyPropPrf) (TmVar 0)
        (FmImp (FmEq TyTwo (TmValidPrf (TmVar 0)) TmTrue)
               (FmEq TyTwo (TmEvalSeq (TmConclPrf (TmVar 0)) (tm_shift (tm_shift (tm_shift nu)))) TmTrue)))).
    { apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [reflexivity | exact Hl1 | exact HD2 |].
      set (G3 := TyPropPrf :: G2).
      set (D3 := FmSub TyPropPrf (TyList TyPropPrf) (TmVar 0) (TmVar 1) :: map fm_shift D2).
      assert (Hr0 : has_type G3 (TmVar 0) TyPropPrf) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hl1_3 : has_type G3 (TmVar 1) (TyList TyPropPrf)) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hell3 : has_type G3 (tm_shift (tm_shift (tm_shift ell))) (TyList TyPropPrf))
        by (apply has_type_weaken; [reflexivity | exact Hell2]).
      assert (HD3 : Forall (wf_fm G3) D3)
        by (constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; [reflexivity | exact HD2]]).
      assert (Hl1_sub_ell3 : muIPV_nd G3 D3 (FmSub (TyList TyPropPrf) (TyList TyPropPrf) (TmVar 1) (tm_shift (tm_shift (tm_shift ell)))))
        by (apply ND_Hyp; [solve_ctx | exact HD3 | right; right; right; left; reflexivity]).
      assert (Hr0_sub_ell3 : muIPV_nd G3 D3 (FmSub TyPropPrf (TyList TyPropPrf) (TmVar 0) (tm_shift (tm_shift (tm_shift ell)))))
        by (eapply ipv_sub_trans; [apply ND_Hyp; [solve_ctx | exact HD3 | left; reflexivity] | exact Hl1_sub_ell3]).
      pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _
                    (WF_Sub G3 TyPropPrf (TyList TyPropPrf) (TmVar 0) (TmVar 1) Hr0 Hl1_3)
                    (ND_Weak _ _ G2 D2 TyPropPrf _ eq_refl HIH2)) as HIH3.
      assert (Hnu_ren : tm_ren (up_ren S) (tm_shift (tm_shift (tm_shift nu))) =
                        tm_shift (tm_shift (tm_shift (tm_shift nu))))
        by (unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
      unfold fm_shift in HIH3 at 2; rewrite fm_ren_BForallSub in HIH3; cbn [fm_ren] in HIH3;
        rewrite !tm_ren_ValidPrf, !tm_ren_EvalSeq, !tm_ren_ConclPrf, Hnu_ren in HIH3;
        cbn [tm_ren up_ren] in HIH3.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 TyPropPrf (TyList TyPropPrf) (TmVar 0) (tm_shift (tm_shift (tm_shift ell))) _
                    Hr0 Hell3 HIH3 Hr0_sub_ell3) as Hinst3.
      unfold fm_subst0 in Hinst3; cbn [fm_subst] in Hinst3;
        rewrite tm_subst_ValidPrf, tm_subst_EvalSeq, tm_subst_ConclPrf, tm_subst_scons_shift in Hinst3;
        cbn [tm_subst scons TmTrue] in Hinst3.
      exact Hinst3. }
    pose proof (extract_1ch_ih_nd G2 D2 (TmVar 0) (tm_shift (tm_shift p2)) (tm_shift (tm_shift nu))
                  HD2 Hl1 Hp2_2 Hnu2 HIH_ell1 Htl_eq Hfp2_2) as Hres2.
    unfold fm_shift; cbn [fm_ren TmTrue]; rewrite !tm_ren_EvalSeq; cbn [tm_ren];
      fold (tm_shift p1) (tm_shift p2) (tm_shift nu);
      fold (tm_shift (tm_shift p1)) (tm_shift (tm_shift p2)) (tm_shift (tm_shift nu)).
    apply ND_AndI; [exact Hres1 | exact Hres2].
Qed.

(** Helper: rewrite [\mathsf{eval\_seq}(s, \nu)] when [s = \langle \Gamma_0, \Delta_0\rangle]. *)
Lemma evalSeq_pair_eq_nd : forall G Delta s g0 d0 nu,
  Forall (wf_fm G) Delta ->
  has_type G s TyPropSeq ->
  has_type G g0 TyCedent ->
  has_type G d0 TyCedent ->
  has_type G nu TyVal ->
  muIPV_nd G Delta (FmEq TyPropSeq s (TmPair g0 d0)) ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmEvalSeq s nu) TmTrue)
           (FmImp (FmEq TyTwo (TmEvalAnt g0 nu) TmTrue)
                  (FmEq TyTwo (TmEvalSuc d0 nu) TmTrue))).
Proof.
  intros G Delta s g0 d0 nu HDel Hs Hg0 Hd0 Hnu Heq.
  assert (Hf : has_type (TyPropSeq :: G) (TmEvalSeq (TmVar 0) (tm_shift nu)) TyTwo)
    by (apply has_type_EvalSeq; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu]]).
  pose proof (ipv_eq_cong G Delta TyPropSeq TyTwo _ _ _ Hf Heq) as Hc;
    unfold tm_subst0 in Hc; rewrite !tm_subst_EvalSeq in Hc; cbn [tm_subst scons] in Hc;
    rewrite !tm_subst_scons_shift in Hc.
  assert (Hb1 : muIPV_nd G Delta (FmEq TyCedent (TmFst (TmPair g0 d0)) g0))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyCedent TyCedent g0 d0 Hg0 Hd0)]).
  assert (Hb2 : muIPV_nd G Delta (FmEq TyCedent (TmSnd (TmPair g0 d0)) d0))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyCedent TyCedent g0 d0 Hg0 Hd0)]).
  assert (Hfa : has_type (TyCedent :: G) (TmEvalAnt (TmVar 0) (tm_shift nu)) TyTwo)
    by (apply has_type_EvalAnt; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu]]).
  assert (Hfs : has_type (TyCedent :: G) (TmEvalSuc (TmVar 0) (tm_shift nu)) TyTwo)
    by (apply has_type_EvalSuc; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu]]).
  pose proof (ipv_eq_cong G Delta TyCedent TyTwo _ _ _ Hfa Hb1) as Ha_eq;
    unfold tm_subst0 in Ha_eq; rewrite !tm_subst_EvalAnt in Ha_eq; cbn [tm_subst scons] in Ha_eq;
    rewrite !tm_subst_scons_shift in Ha_eq.
  pose proof (ipv_eq_cong G Delta TyCedent TyTwo _ _ _ Hfs Hb2) as Hs_eq;
    unfold tm_subst0 in Hs_eq; rewrite !tm_subst_EvalSuc in Hs_eq; cbn [tm_subst scons] in Hs_eq;
    rewrite !tm_subst_scons_shift in Hs_eq.
  assert (Hf_i1 : has_type (TyTwo :: G) (TmImpB (TmVar 0) (tm_shift (TmEvalSuc (TmSnd (TmPair g0 d0)) nu))) TyTwo)
    by (apply has_type_ImpB; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | apply has_type_EvalSuc; [eapply T_Snd; apply T_Pair; eauto | exact Hnu]]]).
  assert (Hf_i2 : has_type (TyTwo :: G) (TmImpB (tm_shift (TmEvalAnt g0 nu)) (TmVar 0)) TyTwo)
    by (apply has_type_ImpB; [apply has_type_weaken; [reflexivity | apply has_type_EvalAnt; auto] | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf_i1 Ha_eq) as Hi1;
    pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf_i2 Hs_eq) as Hi2.
  unfold tm_subst0 in Hi1, Hi2;
    repeat rewrite tm_subst_ImpB in Hi1; repeat rewrite tm_subst_ImpB in Hi2;
    repeat rewrite tm_subst_scons_shift in Hi1; repeat rewrite tm_subst_scons_shift in Hi2;
    cbn [tm_subst scons] in Hi1, Hi2.
  assert (Hev_eq : muIPV_nd G Delta
    (FmEq TyTwo (TmEvalSeq s nu) (TmImpB (TmEvalAnt g0 nu) (TmEvalSuc d0 nu))))
    by (eapply ipv_eq_trans; [exact Hc | eapply ipv_eq_trans; [exact Hi1 | exact Hi2]]).
  pose proof (impB_true_iff_nd G Delta (TmEvalAnt g0 nu) (TmEvalSuc d0 nu) HDel
                (has_type_EvalAnt _ _ _ Hg0 Hnu) (has_type_EvalSuc _ _ _ Hd0 Hnu)) as Himp.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  assert (HwL : wf_fm G (FmEq TyTwo (TmEvalSeq s nu) TmTrue))
    by (apply WF_Eq; [apply has_type_EvalSeq; auto | apply has_type_True; exact Hctx]).
  assert (HwR : wf_fm G (FmImp (FmEq TyTwo (TmEvalAnt g0 nu) TmTrue) (FmEq TyTwo (TmEvalSuc d0 nu) TmTrue)))
    by (apply WF_Imp; [apply WF_Eq; [apply has_type_EvalAnt; auto | apply has_type_True; exact Hctx] | apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; exact Hctx]]).
  apply ipv_iff_intro; [exact HwL | exact HwR | |].
  - pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwL Himp) as Himp1.
    pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwL Hev_eq) as Hev1.
    eapply (nd_iff_l _ _ _ _ _ _ Himp1).
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hev1 | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]].
  - pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwR Himp) as Himp1.
    pose proof (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwR Hev_eq) as Hev1.
    eapply ipv_eq_trans;
      [ exact Hev1
      | eapply (nd_iff_r _ _ _ _ _ _ Himp1); apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] ].
Qed.

(** Soundness of all 9 local Gentzen [\mathsf{PK}] rule checks under the Rose-tree induction hypothesis: *)
Lemma check_rule_ok_sound_nd : forall G Delta rule concl ell nu,
  Forall (wf_fm G) Delta ->
  has_type G rule TyRulePK ->
  has_type G concl TyPropSeq ->
  has_type G ell (TyList TyPropPrf) ->
  has_type G nu TyVal ->
  muIPV_nd G Delta
    (FmBForallSub TyPropPrf (TyList TyPropPrf) ell
      (FmImp (FmEq TyTwo (TmValidPrf (TmVar 0)) TmTrue)
             (FmEq TyTwo (TmEvalSeq (TmConclPrf (TmVar 0)) (tm_shift nu)) TmTrue))) ->
  muIPV_nd G Delta (FmEq TyTwo (check_rule_ok rule concl (map_check_list ell)) TmTrue) ->
  muIPV_nd G Delta (FmEq TyTwo (TmEvalSeq concl nu) TmTrue).
Proof.
  intros G Delta rule concl ell nu HDel Hrule Hconcl Hell Hnu HIH Hchk.
  pose proof (has_type_wf_ctx _ _ _ Hrule) as Hctx.
  set (ch := map_check_list ell) in *.
  assert (Hch : has_type G ch (TyList TyCheckRes)) by (apply has_type_map_check_list; exact Hell).
  assert (HwGoal : wf_fm G (FmEq TyTwo (TmEvalSeq concl nu) TmTrue))
    by (apply WF_Eq; [apply has_type_EvalSeq; auto | apply has_type_True; exact Hctx]).
  (* Helper to split check_1ch and check_2ch *)
  assert (H1ch : forall (body1 : tm -> tm) D0,
    Forall (wf_fm G) D0 ->
    (forall p, In p Delta -> In p D0) ->
    muIPV_nd G D0 (FmEq TyTwo (check_1ch ch body1) TmTrue) ->
    (forall s1, has_type G s1 TyPropSeq -> has_type G (body1 s1) TyTwo) ->
    let p1 := TmHeadList def_CheckRes ch in
    has_type G (TmSnd p1) TyPropSeq /\
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq (TmSnd p1) nu) TmTrue) /\
    muIPV_nd G D0 (FmEq TyTwo (body1 (TmSnd p1)) TmTrue)).
  { intros body1 D0 HD0 Hinc Hc1 Hb; cbv zeta.
    set (p1 := TmHeadList def_CheckRes ch).
    assert (Hp1 : has_type G p1 TyCheckRes)
      by (apply has_type_HeadList; [reflexivity | apply has_type_def_CheckRes; exact Hctx | exact Hch]).
    assert (Hs1 : has_type G (TmSnd p1) TyPropSeq) by (eapply T_Snd; exact Hp1).
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_eq_sort_tm (TyList TyCheckRes) G ch _ eq_refl Hch (has_type_Cons _ _ _ _ Hp1 (has_type_Nil G TyCheckRes eq_refl Hctx)))
        (has_type_AndB _ _ _ (T_Fst _ _ _ _ Hp1) (Hb _ Hs1))) Hc1) as Ha1.
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0 (T_Fst _ _ _ _ Hp1) (Hb _ Hs1))
      (ND_AndE2 _ _ _ _ _ _ Ha1)) as Ha2.
    pose proof (nd_iff_l _ _ _ _ _ _
      (eq_sort_tm_iff_nd (TyList TyCheckRes) G D0 ch _ eq_refl HD0 Hch (has_type_Cons _ _ _ _ Hp1 (has_type_Nil G TyCheckRes eq_refl Hctx)))
      (ND_AndE1 _ _ _ _ _ _ Ha1)) as Hmeq.
    pose proof (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) HIH D0 HD0 Hinc) as HIH0.
    split; [exact Hs1 | split;
      [ exact (extract_1ch_ih_nd G D0 ell p1 nu HD0 Hell Hp1 Hnu HIH0 Hmeq (ND_AndE1 _ _ _ _ _ _ Ha2))
      | exact (ND_AndE2 _ _ _ _ _ _ Ha2) ]]. }
  assert (H2ch : forall (body2 : tm -> tm -> tm) D0,
    Forall (wf_fm G) D0 ->
    (forall p, In p Delta -> In p D0) ->
    muIPV_nd G D0 (FmEq TyTwo (check_2ch ch body2) TmTrue) ->
    (forall s1 s2, has_type G s1 TyPropSeq -> has_type G s2 TyPropSeq -> has_type G (body2 s1 s2) TyTwo) ->
    let p1 := TmHeadList def_CheckRes ch in
    let p2 := TmHeadList def_CheckRes (TmTailList TyCheckRes ch) in
    has_type G (TmSnd p1) TyPropSeq /\ has_type G (TmSnd p2) TyPropSeq /\
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq (TmSnd p1) nu) TmTrue) /\
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq (TmSnd p2) nu) TmTrue) /\
    muIPV_nd G D0 (FmEq TyTwo (body2 (TmSnd p1) (TmSnd p2)) TmTrue)).
  { intros body2 D0 HD0 Hinc Hc2 Hb; cbv zeta.
    set (p1 := TmHeadList def_CheckRes ch).
    set (p2 := TmHeadList def_CheckRes (TmTailList TyCheckRes ch)).
    assert (Hp1 : has_type G p1 TyCheckRes)
      by (apply has_type_HeadList; [reflexivity | apply has_type_def_CheckRes; exact Hctx | exact Hch]).
    assert (Hp2 : has_type G p2 TyCheckRes)
      by (apply has_type_HeadList; [reflexivity | apply has_type_def_CheckRes; exact Hctx | apply has_type_TailList; [reflexivity | exact Hch]]).
    assert (Hs1 : has_type G (TmSnd p1) TyPropSeq) by (eapply T_Snd; exact Hp1).
    assert (Hs2 : has_type G (TmSnd p2) TyPropSeq) by (eapply T_Snd; exact Hp2).
    assert (Hc12 : has_type G (TmCons TyCheckRes p1 (TmCons TyCheckRes p2 (TmNil TyCheckRes))) (TyList TyCheckRes))
      by (apply has_type_Cons; [exact Hp1 | apply has_type_Cons; [exact Hp2 | apply has_type_Nil; [reflexivity | exact Hctx]]]).
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_eq_sort_tm (TyList TyCheckRes) G ch _ eq_refl Hch Hc12)
        (has_type_AndB _ _ _ (has_type_AndB _ _ _ (T_Fst _ _ _ _ Hp1) (T_Fst _ _ _ _ Hp2)) (Hb _ _ Hs1 Hs2))) Hc2) as Ha1.
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0 (has_type_AndB _ _ _ (T_Fst _ _ _ _ Hp1) (T_Fst _ _ _ _ Hp2)) (Hb _ _ Hs1 Hs2))
      (ND_AndE2 _ _ _ _ _ _ Ha1)) as Ha2.
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0 (T_Fst _ _ _ _ Hp1) (T_Fst _ _ _ _ Hp2))
      (ND_AndE1 _ _ _ _ _ _ Ha2)) as Ha3.
    pose proof (nd_iff_l _ _ _ _ _ _
      (eq_sort_tm_iff_nd (TyList TyCheckRes) G D0 ch _ eq_refl HD0 Hch Hc12)
      (ND_AndE1 _ _ _ _ _ _ Ha1)) as Hmeq.
    pose proof (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) HIH D0 HD0 Hinc) as HIH0.
    pose proof (extract_2ch_ih_nd G D0 ell p1 p2 nu HD0 Hell Hp1 Hp2 Hnu HIH0 Hmeq
                  (ND_AndE1 _ _ _ _ _ _ Ha3) (ND_AndE2 _ _ _ _ _ _ Ha3)) as Hex2.
    exact (conj Hs1 (conj Hs2 (conj (ND_AndE1 _ _ _ _ _ _ Hex2) (conj (ND_AndE2 _ _ _ _ _ _ Hex2) (ND_AndE2 _ _ _ _ _ _ Ha2))))). }

  (* Now prove each of the 9 Gentzen PK rules independently in Delta! *)
  assert (HR_Id : forall D0, Forall (wf_fm G) D0 ->
    muIPV_nd G D0 (FmEq TyTwo (check_PK_Id concl ch) TmTrue) ->
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq concl nu) TmTrue)).
  { intros D0 HD0 Hk; unfold check_PK_Id in Hk.
    set (A := TmHeadFm (TmFst concl)) in *; set (G0 := TmTailCed (TmFst concl)) in *; set (D1 := TmTailCed (TmSnd concl)) in *.
    assert (HA : has_type G A TyPropFm) by (apply has_type_HeadFm; eapply T_Fst; exact Hconcl).
    assert (HG0 : has_type G G0 TyCedent) by (apply has_type_TailCed; eapply T_Fst; exact Hconcl).
    assert (HD1 : has_type G D1 TyCedent) by (apply has_type_TailCed; eapply T_Snd; exact Hconcl).
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_eq_sort_tm (TyList TyCheckRes) G ch _ eq_refl Hch (has_type_Nil G TyCheckRes eq_refl Hctx))
        (has_type_eq_sort_tm TyPropSeq G concl _ eq_refl Hconcl (T_Pair _ _ _ _ _ (has_type_Cons _ _ _ _ HA HG0) (has_type_Cons _ _ _ _ HA HD1)))) Hk) as Ha.
    pose proof (nd_iff_l _ _ _ _ _ _
      (eq_sort_tm_iff_nd TyPropSeq G D0 concl _ eq_refl HD0 Hconcl
        (T_Pair _ _ _ _ _ (has_type_Cons _ _ _ _ HA HG0) (has_type_Cons _ _ _ _ HA HD1)))
      (ND_AndE2 _ _ _ _ _ _ Ha)) as Hceq.
    eapply (nd_iff_r _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 concl (TmCons TyPropFm A G0) (TmCons TyPropFm A D1) nu HD0 Hconcl (has_type_Cons _ _ _ _ HA HG0) (has_type_Cons _ _ _ _ HA HD1) Hnu Hceq)).
    assert (HwAnt : wf_fm G (FmEq TyTwo (TmEvalAnt (TmCons TyPropFm A G0) nu) TmTrue))
      by (apply WF_Eq; [apply has_type_EvalAnt; [apply has_type_Cons; auto | exact Hnu] | apply has_type_True; exact Hctx]).
    apply ND_ImpI; [exact HwAnt |].
    assert (HDa : Forall (wf_fm G) (FmEq TyTwo (TmEvalAnt (TmCons TyPropFm A G0) nu) TmTrue :: D0)) by (constructor; auto).
    assert (HA_t : muIPV_nd G (FmEq TyTwo (TmEvalAnt (TmCons TyPropFm A G0) nu) TmTrue :: D0) (FmEq TyTwo (TmEvalProp A nu) TmTrue)).
    { eapply ND_AndE1, (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G _ _ _ HDa (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalAnt _ _ _ HG0 Hnu))).
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, evalAnt_cons_nd; [exact HDa | exact HA | exact HG0 | exact Hnu]
        | apply ND_Hyp; [exact Hctx | exact HDa | left; reflexivity] ]. }
    eapply ipv_eq_trans;
      [ apply evalSuc_cons_nd; [exact HDa | exact HA | exact HD1 | exact Hnu]
      | eapply (nd_iff_r _ _ _ _ _ _ (orB_true_iff_nd G _ _ _ HDa (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalSuc _ _ _ HD1 Hnu)));
        apply ND_OrI1; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; exact Hctx] | exact HA_t] ]. }

  assert (HR_Struct : forall D0, Forall (wf_fm G) D0 -> (forall p, In p Delta -> In p D0) ->
    muIPV_nd G D0 (FmEq TyTwo (check_PK_Struct concl ch) TmTrue) ->
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq concl nu) TmTrue)).
  { intros D0 HD0 Hinc Hk.
    destruct (H1ch _ D0 HD0 Hinc Hk ltac:(intros s1 Hs1; solve_pk_check_typed)) as [Hs1 [Hev1 Hb1]].
    set (s1 := TmSnd (TmHeadList def_CheckRes ch)) in *.
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_SubCed _ _ _ (T_Fst _ _ _ _ Hs1) (T_Fst _ _ _ _ Hconcl))
        (has_type_SubCed _ _ _ (T_Snd _ _ _ _ Hs1) (T_Snd _ _ _ _ Hconcl))) Hb1) as Hsc.
    pose proof (nd_iff_l _ _ _ _ _ _
      (impB_true_iff_nd G D0 _ _ HD0 (has_type_EvalAnt _ _ _ (T_Fst _ _ _ _ Hs1) Hnu) (has_type_EvalSuc _ _ _ (T_Snd _ _ _ _ Hs1) Hnu)) Hev1) as Himp1.
    eapply (nd_iff_r _ _ _ _ _ _
      (impB_true_iff_nd G D0 _ _ HD0 (has_type_EvalAnt _ _ _ (T_Fst _ _ _ _ Hconcl) Hnu) (has_type_EvalSuc _ _ _ (T_Snd _ _ _ _ Hconcl) Hnu))).
    assert (HwA : wf_fm G (FmEq TyTwo (TmEvalAnt (TmFst concl) nu) TmTrue))
      by (apply WF_Eq; [apply has_type_EvalAnt; [eapply T_Fst; exact Hconcl | exact Hnu] | apply has_type_True; exact Hctx]).
    apply ND_ImpI; [exact HwA |].
    assert (HDa : Forall (wf_fm G) (FmEq TyTwo (TmEvalAnt (TmFst concl) nu) TmTrue :: D0)) by (constructor; auto).
    assert (Ha1 : muIPV_nd G (FmEq TyTwo (TmEvalAnt (TmFst concl) nu) TmTrue :: D0) (FmEq TyTwo (TmEvalAnt (TmFst s1) nu) TmTrue)).
    { apply (subCed_evalAnt_nd G _ (TmFst s1) (TmFst concl) nu HDa (T_Fst _ _ _ _ Hs1) (T_Fst _ _ _ _ Hconcl) Hnu);
        [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwA | exact (ND_AndE1 _ _ _ _ _ _ Hsc)]
        | apply ND_Hyp; [exact Hctx | exact HDa | left; reflexivity] ]. }
    apply (subCed_evalSuc_nd G _ (TmSnd s1) (TmSnd concl) nu HDa (T_Snd _ _ _ _ Hs1) (T_Snd _ _ _ _ Hconcl) Hnu);
      [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwA | exact (ND_AndE2 _ _ _ _ _ _ Hsc)]
      | eapply ND_ImpE; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwA | exact Himp1] | exact Ha1] ]. }

  assert (HR_Cut : forall D0, Forall (wf_fm G) D0 -> (forall p, In p Delta -> In p D0) ->
    muIPV_nd G D0 (FmEq TyTwo (check_PK_Cut concl ch) TmTrue) ->
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq concl nu) TmTrue)).
  { intros D0 HD0 Hinc Hk.
    destruct (H2ch _ D0 HD0 Hinc Hk ltac:(intros s1 s2 Hs1 Hs2; cbv zeta; solve_pk_check_typed))
      as [Hs1 [Hs2 [Hev1 [Hev2 Hb2]]]].
    set (s1 := TmSnd (TmHeadList def_CheckRes ch)) in *;
    set (s2 := TmSnd (TmHeadList def_CheckRes (TmTailList TyCheckRes ch))) in *.
    cbv zeta in Hb2.
    set (A := TmHeadFm (TmSnd s1)) in *; set (G0 := TmFst concl) in *; set (D1 := TmSnd concl) in *.
    assert (HA : has_type G A TyPropFm) by (apply has_type_HeadFm; eapply T_Snd; exact Hs1).
    assert (HG0 : has_type G G0 TyCedent) by (eapply T_Fst; exact Hconcl).
    assert (HD1 : has_type G D1 TyCedent) by (eapply T_Snd; exact Hconcl).
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_eq_sort_tm TyPropSeq G s1 _ eq_refl Hs1 (T_Pair _ _ _ _ _ HG0 (has_type_Cons _ _ _ _ HA HD1)))
        (has_type_eq_sort_tm TyPropSeq G s2 _ eq_refl Hs2 (T_Pair _ _ _ _ _ (has_type_Cons _ _ _ _ HA HG0) HD1))) Hb2) as Heqs.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 s1 _ eq_refl HD0 Hs1 (T_Pair _ _ _ _ _ HG0 (has_type_Cons _ _ _ _ HA HD1))) (ND_AndE1 _ _ _ _ _ _ Heqs)) as Hs1_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 s2 _ eq_refl HD0 Hs2 (T_Pair _ _ _ _ _ (has_type_Cons _ _ _ _ HA HG0) HD1)) (ND_AndE2 _ _ _ _ _ _ Heqs)) as Hs2_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 s1 G0 (TmCons TyPropFm A D1) nu HD0 Hs1 HG0 (has_type_Cons _ _ _ _ HA HD1) Hnu Hs1_eq) Hev1) as Himp1.
    pose proof (nd_iff_l _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 s2 (TmCons TyPropFm A G0) D1 nu HD0 Hs2 (has_type_Cons _ _ _ _ HA HG0) HD1 Hnu Hs2_eq) Hev2) as Himp2.
    eapply (nd_iff_r _ _ _ _ _ _ (impB_true_iff_nd G D0 _ _ HD0 (has_type_EvalAnt _ _ _ HG0 Hnu) (has_type_EvalSuc _ _ _ HD1 Hnu))).
    assert (HwA : wf_fm G (FmEq TyTwo (TmEvalAnt G0 nu) TmTrue)) by (apply WF_Eq; [apply has_type_EvalAnt; auto | apply has_type_True; exact Hctx]).
    apply ND_ImpI; [exact HwA |].
    set (Da := FmEq TyTwo (TmEvalAnt G0 nu) TmTrue :: D0).
    assert (HDa : Forall (wf_fm G) Da) by (constructor; auto).
    pose proof (ND_ImpE _ _ _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwA Himp1)
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G Da _ Hctx HDa (or_introl eq_refl))) as Hsuc1.
    assert (Hor1 : muIPV_nd G Da (FmOr (FmEq TyTwo (TmEvalProp A nu) TmTrue) (FmEq TyTwo (TmEvalSuc D1 nu) TmTrue))).
    { eapply (nd_iff_l _ _ _ _ _ _ (orB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalSuc _ _ _ HD1 Hnu))).
      eapply ipv_eq_trans; [apply ipv_eq_sym, evalSuc_cons_nd; [exact HDa | exact HA | exact HD1 | exact Hnu] | exact Hsuc1]. }
    eapply ND_OrE; [exact Hor1 | |].
    - set (HwAt := WF_Eq G TyTwo (TmEvalProp A nu) TmTrue (has_type_EvalProp _ _ _ HA Hnu) (has_type_True G Hctx)).
      set (Db := FmEq TyTwo (TmEvalProp A nu) TmTrue :: Da).
      assert (HDb : Forall (wf_fm G) Db) by (constructor; auto).
      assert (Hant2 : muIPV_nd G Db (FmEq TyTwo (TmEvalAnt (TmCons TyPropFm A G0) nu) TmTrue)).
      { eapply ipv_eq_trans;
          [ apply evalAnt_cons_nd; [exact HDb | exact HA | exact HG0 | exact Hnu]
          | eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G Db _ _ HDb (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalAnt _ _ _ HG0 Hnu)));
            apply ND_AndI; [apply ND_Hyp; [exact Hctx | exact HDb | left; reflexivity] | apply ND_Hyp; [exact Hctx | exact HDb | right; left; reflexivity]] ]. }
      eapply ND_ImpE;
        [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwAt | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwA | exact Himp2]]
        | exact Hant2 ].
    - apply ND_Hyp; [exact Hctx | constructor; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; exact Hctx] | exact HDa] | left; reflexivity]. }

  assert (HR_NegL : forall D0, Forall (wf_fm G) D0 -> (forall p, In p Delta -> In p D0) ->
    muIPV_nd G D0 (FmEq TyTwo (check_PK_NegL concl ch) TmTrue) ->
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq concl nu) TmTrue)).
  { intros D0 HD0 Hinc Hk.
    destruct (H1ch _ D0 HD0 Hinc Hk ltac:(intros s1 Hs1; cbv zeta; solve_pk_check_typed)) as [Hs1 [Hev1 Hb1]].
    set (s1 := TmSnd (TmHeadList def_CheckRes ch)) in *; cbv zeta in Hb1.
    set (A := TmHeadFm (TmSnd s1)) in *; set (G0 := TmTailCed (TmFst concl)) in *; set (D1 := TmSnd concl) in *.
    assert (HA : has_type G A TyPropFm) by (apply has_type_HeadFm; eapply T_Snd; exact Hs1).
    assert (HG0 : has_type G G0 TyCedent) by (apply has_type_TailCed; eapply T_Fst; exact Hconcl).
    assert (HD1 : has_type G D1 TyCedent) by (eapply T_Snd; exact Hconcl).
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_eq_sort_tm TyPropSeq G s1 _ eq_refl Hs1 (T_Pair _ _ _ _ _ HG0 (has_type_Cons _ _ _ _ HA HD1)))
        (has_type_eq_sort_tm TyPropSeq G concl _ eq_refl Hconcl (T_Pair _ _ _ _ _ (has_type_Cons _ _ _ _ (has_type_PropNeg _ _ HA) HG0) HD1))) Hb1) as Heqs.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 s1 _ eq_refl HD0 Hs1 (T_Pair _ _ _ _ _ HG0 (has_type_Cons _ _ _ _ HA HD1))) (ND_AndE1 _ _ _ _ _ _ Heqs)) as Hs1_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 concl _ eq_refl HD0 Hconcl (T_Pair _ _ _ _ _ (has_type_Cons _ _ _ _ (has_type_PropNeg _ _ HA) HG0) HD1)) (ND_AndE2 _ _ _ _ _ _ Heqs)) as Hc_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 s1 G0 (TmCons TyPropFm A D1) nu HD0 Hs1 HG0 (has_type_Cons _ _ _ _ HA HD1) Hnu Hs1_eq) Hev1) as Himp1.
    eapply (nd_iff_r _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 concl (TmCons TyPropFm (TmPropNeg A) G0) D1 nu HD0 Hconcl (has_type_Cons _ _ _ _ (has_type_PropNeg _ _ HA) HG0) HD1 Hnu Hc_eq)).
    set (HwA := WF_Eq G TyTwo (TmEvalAnt (TmCons TyPropFm (TmPropNeg A) G0) nu) TmTrue
                  (has_type_EvalAnt _ _ _ (has_type_Cons _ _ _ _ (has_type_PropNeg _ _ HA) HG0) Hnu) (has_type_True G Hctx)).
    apply ND_ImpI; [exact HwA |].
    set (Da := FmEq TyTwo (TmEvalAnt (TmCons TyPropFm (TmPropNeg A) G0) nu) TmTrue :: D0).
    assert (HDa : Forall (wf_fm G) Da) by (constructor; auto).
    assert (Hand : muIPV_nd G Da
      (FmAnd (FmEq TyTwo (TmEvalProp (TmPropNeg A) nu) TmTrue) (FmEq TyTwo (TmEvalAnt G0 nu) TmTrue))).
    { eapply (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ (has_type_PropNeg _ _ HA) Hnu) (has_type_EvalAnt _ _ _ HG0 Hnu))).
      eapply ipv_eq_trans; [apply ipv_eq_sym, evalAnt_cons_nd; [exact HDa | apply has_type_PropNeg; exact HA | exact HG0 | exact Hnu] | apply ND_Hyp; [exact Hctx | exact HDa | left; reflexivity]]. }
    assert (HA_f : muIPV_nd G Da (FmEq TyTwo (TmEvalProp A nu) TmFalse)).
    { eapply (nd_iff_l _ _ _ _ _ _ (notB_true_iff_nd G Da (TmEvalProp A nu) HDa (has_type_EvalProp _ _ _ HA Hnu))).
      eapply ipv_eq_trans; [apply ipv_eq_sym, eval_prop_neg_nd; [exact HDa | exact HA | exact Hnu] | exact (ND_AndE1 _ _ _ _ _ _ Hand)]. }
    pose proof (ND_ImpE _ _ _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwA Himp1) (ND_AndE2 _ _ _ _ _ _ Hand)) as Hsuc1.
    assert (Hor1 : muIPV_nd G Da (FmOr (FmEq TyTwo (TmEvalProp A nu) TmTrue) (FmEq TyTwo (TmEvalSuc D1 nu) TmTrue))).
    { eapply (nd_iff_l _ _ _ _ _ _ (orB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalSuc _ _ _ HD1 Hnu))).
      eapply ipv_eq_trans; [apply ipv_eq_sym, evalSuc_cons_nd; [exact HDa | exact HA | exact HD1 | exact Hnu] | exact Hsuc1]. }
    eapply ND_OrE; [exact Hor1 | |].
    - set (Db := FmEq TyTwo (TmEvalProp A nu) TmTrue :: Da).
      assert (HDb : Forall (wf_fm G) Db)
        by (constructor; [apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; exact Hctx] | exact HDa]).
      apply ND_BotE; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; exact Hctx] |].
      eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HDb] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
            [apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; exact Hctx] | exact HA_f]
        | apply ND_Hyp; [exact Hctx | exact HDb | left; reflexivity] ].
    - apply ND_Hyp; [exact Hctx | constructor; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; exact Hctx] | exact HDa] | left; reflexivity]. }

  assert (HR_NegR : forall D0, Forall (wf_fm G) D0 -> (forall p, In p Delta -> In p D0) ->
    muIPV_nd G D0 (FmEq TyTwo (check_PK_NegR concl ch) TmTrue) ->
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq concl nu) TmTrue)).
  { intros D0 HD0 Hinc Hk.
    destruct (H1ch _ D0 HD0 Hinc Hk ltac:(intros s1 Hs1; cbv zeta; solve_pk_check_typed)) as [Hs1 [Hev1 Hb1]].
    set (s1 := TmSnd (TmHeadList def_CheckRes ch)) in *; cbv zeta in Hb1.
    set (A := TmHeadFm (TmFst s1)) in *; set (G0 := TmFst concl) in *; set (D1 := TmTailCed (TmSnd concl)) in *.
    assert (HA : has_type G A TyPropFm) by (apply has_type_HeadFm; eapply T_Fst; exact Hs1).
    assert (HG0 : has_type G G0 TyCedent) by (eapply T_Fst; exact Hconcl).
    assert (HD1 : has_type G D1 TyCedent) by (apply has_type_TailCed; eapply T_Snd; exact Hconcl).
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_eq_sort_tm TyPropSeq G s1 _ eq_refl Hs1 (T_Pair _ _ _ _ _ (has_type_Cons _ _ _ _ HA HG0) HD1))
        (has_type_eq_sort_tm TyPropSeq G concl _ eq_refl Hconcl (T_Pair _ _ _ _ _ HG0 (has_type_Cons _ _ _ _ (has_type_PropNeg _ _ HA) HD1)))) Hb1) as Heqs.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 s1 _ eq_refl HD0 Hs1 (T_Pair _ _ _ _ _ (has_type_Cons _ _ _ _ HA HG0) HD1)) (ND_AndE1 _ _ _ _ _ _ Heqs)) as Hs1_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 concl _ eq_refl HD0 Hconcl (T_Pair _ _ _ _ _ HG0 (has_type_Cons _ _ _ _ (has_type_PropNeg _ _ HA) HD1))) (ND_AndE2 _ _ _ _ _ _ Heqs)) as Hc_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 s1 (TmCons TyPropFm A G0) D1 nu HD0 Hs1 (has_type_Cons _ _ _ _ HA HG0) HD1 Hnu Hs1_eq) Hev1) as Himp1.
    eapply (nd_iff_r _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 concl G0 (TmCons TyPropFm (TmPropNeg A) D1) nu HD0 Hconcl HG0 (has_type_Cons _ _ _ _ (has_type_PropNeg _ _ HA) HD1) Hnu Hc_eq)).
    set (HwA := WF_Eq G TyTwo (TmEvalAnt G0 nu) TmTrue (has_type_EvalAnt _ _ _ HG0 Hnu) (has_type_True G Hctx)).
    apply ND_ImpI; [exact HwA |].
    set (Da := FmEq TyTwo (TmEvalAnt G0 nu) TmTrue :: D0).
    assert (HDa : Forall (wf_fm G) Da) by (constructor; auto).
    assert (Hor_res : muIPV_nd G Da
      (FmOr (FmEq TyTwo (TmEvalProp (TmPropNeg A) nu) TmTrue) (FmEq TyTwo (TmEvalSuc D1 nu) TmTrue))).
    { eapply ND_OrE; [exact (two_exhaust_nd G Da (TmEvalProp A nu) HDa (has_type_EvalProp _ _ _ HA Hnu)) | |].
      - set (Db := FmEq TyTwo (TmEvalProp A nu) TmFalse :: Da).
        assert (HDb : Forall (wf_fm G) Db) by (constructor; [apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_False; exact Hctx] | exact HDa]).
        apply ND_OrI1; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; exact Hctx] |].
        eapply ipv_eq_trans;
          [ apply eval_prop_neg_nd; [exact HDb | exact HA | exact Hnu]
          | eapply (nd_iff_r _ _ _ _ _ _ (notB_true_iff_nd G Db _ HDb (has_type_EvalProp _ _ _ HA Hnu)));
            apply ND_Hyp; [exact Hctx | exact HDb | left; reflexivity] ].
      - set (HwAt := WF_Eq G TyTwo (TmEvalProp A nu) TmTrue (has_type_EvalProp _ _ _ HA Hnu) (has_type_True G Hctx)).
        set (Db := FmEq TyTwo (TmEvalProp A nu) TmTrue :: Da).
        assert (HDb : Forall (wf_fm G) Db) by (constructor; auto).
        apply ND_OrI2; [apply WF_Eq; [apply has_type_EvalProp; [apply has_type_PropNeg; exact HA | exact Hnu] | apply has_type_True; exact Hctx] |].
        assert (Hant1 : muIPV_nd G Db (FmEq TyTwo (TmEvalAnt (TmCons TyPropFm A G0) nu) TmTrue)).
        { eapply ipv_eq_trans;
            [ apply evalAnt_cons_nd; [exact HDb | exact HA | exact HG0 | exact Hnu]
            | eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G Db _ _ HDb (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalAnt _ _ _ HG0 Hnu)));
              apply ND_AndI; [apply ND_Hyp; [exact Hctx | exact HDb | left; reflexivity] | apply ND_Hyp; [exact Hctx | exact HDb | right; left; reflexivity]] ]. }
        eapply ND_ImpE;
          [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwAt | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwA | exact Himp1]]
          | exact Hant1 ]. }
    eapply ipv_eq_trans;
      [ apply evalSuc_cons_nd; [exact HDa | apply has_type_PropNeg; exact HA | exact HD1 | exact Hnu]
      | eapply (nd_iff_r _ _ _ _ _ _ (orB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ (has_type_PropNeg _ _ HA) Hnu) (has_type_EvalSuc _ _ _ HD1 Hnu)));
        exact Hor_res ]. }

  assert (HR_ConjL : forall D0, Forall (wf_fm G) D0 -> (forall p, In p Delta -> In p D0) ->
    muIPV_nd G D0 (FmEq TyTwo (check_PK_ConjL concl ch) TmTrue) ->
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq concl nu) TmTrue)).
  { intros D0 HD0 Hinc Hk.
    destruct (H1ch _ D0 HD0 Hinc Hk ltac:(intros s1 Hs1; cbv zeta; solve_pk_check_typed)) as [Hs1 [Hev1 Hb1]].
    set (s1 := TmSnd (TmHeadList def_CheckRes ch)) in *; cbv zeta in Hb1.
    set (A := TmHeadFm (TmFst s1)) in *; set (B := TmHeadFm (TmTailCed (TmFst s1))) in *;
    set (G0 := TmTailCed (TmFst concl)) in *; set (D1 := TmSnd concl) in *.
    assert (HA : has_type G A TyPropFm) by (apply has_type_HeadFm; eapply T_Fst; exact Hs1).
    assert (HB : has_type G B TyPropFm) by (apply has_type_HeadFm, has_type_TailCed; eapply T_Fst; exact Hs1).
    assert (HG0 : has_type G G0 TyCedent) by (apply has_type_TailCed; eapply T_Fst; exact Hconcl).
    assert (HD1 : has_type G D1 TyCedent) by (eapply T_Snd; exact Hconcl).
    assert (HABG : has_type G (TmCons TyPropFm A (TmCons TyPropFm B G0)) TyCedent) by (repeat apply has_type_Cons; auto).
    assert (HCG : has_type G (TmCons TyPropFm (TmPropConj A B) G0) TyCedent) by (apply has_type_Cons; [apply has_type_PropConj; auto | exact HG0]).
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_eq_sort_tm TyPropSeq G s1 _ eq_refl Hs1 (T_Pair _ _ _ _ _ HABG HD1))
        (has_type_eq_sort_tm TyPropSeq G concl _ eq_refl Hconcl (T_Pair _ _ _ _ _ HCG HD1))) Hb1) as Heqs.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 s1 _ eq_refl HD0 Hs1 (T_Pair _ _ _ _ _ HABG HD1)) (ND_AndE1 _ _ _ _ _ _ Heqs)) as Hs1_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 concl _ eq_refl HD0 Hconcl (T_Pair _ _ _ _ _ HCG HD1)) (ND_AndE2 _ _ _ _ _ _ Heqs)) as Hc_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 s1 _ D1 nu HD0 Hs1 HABG HD1 Hnu Hs1_eq) Hev1) as Himp1.
    eapply (nd_iff_r _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 concl _ D1 nu HD0 Hconcl HCG HD1 Hnu Hc_eq)).
    set (HwA := WF_Eq G TyTwo (TmEvalAnt (TmCons TyPropFm (TmPropConj A B) G0) nu) TmTrue (has_type_EvalAnt _ _ _ HCG Hnu) (has_type_True G Hctx)).
    apply ND_ImpI; [exact HwA |].
    set (Da := FmEq TyTwo (TmEvalAnt (TmCons TyPropFm (TmPropConj A B) G0) nu) TmTrue :: D0).
    assert (HDa : Forall (wf_fm G) Da) by (constructor; auto).
    assert (Hand1 : muIPV_nd G Da
      (FmAnd (FmEq TyTwo (TmEvalProp (TmPropConj A B) nu) TmTrue) (FmEq TyTwo (TmEvalAnt G0 nu) TmTrue))).
    { eapply (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ (has_type_PropConj _ _ _ HA HB) Hnu) (has_type_EvalAnt _ _ _ HG0 Hnu))).
      eapply ipv_eq_trans; [apply ipv_eq_sym, evalAnt_cons_nd; [exact HDa | apply has_type_PropConj; auto | exact HG0 | exact Hnu] | apply ND_Hyp; [exact Hctx | exact HDa | left; reflexivity]]. }
    assert (HandAB : muIPV_nd G Da
      (FmAnd (FmEq TyTwo (TmEvalProp A nu) TmTrue) (FmEq TyTwo (TmEvalProp B nu) TmTrue))).
    { eapply (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalProp _ _ _ HB Hnu))).
      eapply ipv_eq_trans; [apply ipv_eq_sym, eval_prop_conj_nd; [exact HDa | exact HA | exact HB | exact Hnu] | exact (ND_AndE1 _ _ _ _ _ _ Hand1)]. }
    assert (HantBG : muIPV_nd G Da (FmEq TyTwo (TmEvalAnt (TmCons TyPropFm B G0) nu) TmTrue)).
    { eapply ipv_eq_trans;
        [ apply evalAnt_cons_nd; [exact HDa | exact HB | exact HG0 | exact Hnu]
        | eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ HB Hnu) (has_type_EvalAnt _ _ _ HG0 Hnu)));
          apply ND_AndI; [exact (ND_AndE2 _ _ _ _ _ _ HandAB) | exact (ND_AndE2 _ _ _ _ _ _ Hand1)] ]. }
    assert (HantABG : muIPV_nd G Da (FmEq TyTwo (TmEvalAnt (TmCons TyPropFm A (TmCons TyPropFm B G0)) nu) TmTrue)).
    { eapply ipv_eq_trans;
        [ apply evalAnt_cons_nd; [exact HDa | exact HA | apply has_type_Cons; auto | exact Hnu]
        | eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalAnt _ _ _ (has_type_Cons _ _ _ _ HB HG0) Hnu)));
          apply ND_AndI; [exact (ND_AndE1 _ _ _ _ _ _ HandAB) | exact HantBG] ]. }
    eapply ND_ImpE; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwA | exact Himp1] | exact HantABG]. }

  assert (HR_ConjR : forall D0, Forall (wf_fm G) D0 -> (forall p, In p Delta -> In p D0) ->
    muIPV_nd G D0 (FmEq TyTwo (check_PK_ConjR concl ch) TmTrue) ->
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq concl nu) TmTrue)).
  { intros D0 HD0 Hinc Hk.
    destruct (H2ch _ D0 HD0 Hinc Hk ltac:(intros s1 s2 Hs1 Hs2; cbv zeta; solve_pk_check_typed))
      as [Hs1 [Hs2 [Hev1 [Hev2 Hb2]]]].
    set (s1 := TmSnd (TmHeadList def_CheckRes ch)) in *;
    set (s2 := TmSnd (TmHeadList def_CheckRes (TmTailList TyCheckRes ch))) in *; cbv zeta in Hb2.
    set (A := TmHeadFm (TmSnd s1)) in *; set (B := TmHeadFm (TmSnd s2)) in *;
    set (G0 := TmFst concl) in *; set (D1 := TmTailCed (TmSnd concl)) in *.
    assert (HA : has_type G A TyPropFm) by (apply has_type_HeadFm; eapply T_Snd; exact Hs1).
    assert (HB : has_type G B TyPropFm) by (apply has_type_HeadFm; eapply T_Snd; exact Hs2).
    assert (HG0 : has_type G G0 TyCedent) by (eapply T_Fst; exact Hconcl).
    assert (HD1 : has_type G D1 TyCedent) by (apply has_type_TailCed; eapply T_Snd; exact Hconcl).
    assert (HAD : has_type G (TmCons TyPropFm A D1) TyCedent) by (apply has_type_Cons; auto).
    assert (HBD : has_type G (TmCons TyPropFm B D1) TyCedent) by (apply has_type_Cons; auto).
    assert (HCD : has_type G (TmCons TyPropFm (TmPropConj A B) D1) TyCedent) by (apply has_type_Cons; [apply has_type_PropConj; auto | exact HD1]).
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_AndB _ _ _ (has_type_eq_sort_tm TyPropSeq G s1 _ eq_refl Hs1 (T_Pair _ _ _ _ _ HG0 HAD)) (has_type_eq_sort_tm TyPropSeq G s2 _ eq_refl Hs2 (T_Pair _ _ _ _ _ HG0 HBD)))
        (has_type_eq_sort_tm TyPropSeq G concl _ eq_refl Hconcl (T_Pair _ _ _ _ _ HG0 HCD))) Hb2) as Heqs0.
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_eq_sort_tm TyPropSeq G s1 _ eq_refl Hs1 (T_Pair _ _ _ _ _ HG0 HAD))
        (has_type_eq_sort_tm TyPropSeq G s2 _ eq_refl Hs2 (T_Pair _ _ _ _ _ HG0 HBD)))
      (ND_AndE1 _ _ _ _ _ _ Heqs0)) as Heqs12.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 s1 _ eq_refl HD0 Hs1 (T_Pair _ _ _ _ _ HG0 HAD)) (ND_AndE1 _ _ _ _ _ _ Heqs12)) as Hs1_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 s2 _ eq_refl HD0 Hs2 (T_Pair _ _ _ _ _ HG0 HBD)) (ND_AndE2 _ _ _ _ _ _ Heqs12)) as Hs2_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 concl _ eq_refl HD0 Hconcl (T_Pair _ _ _ _ _ HG0 HCD)) (ND_AndE2 _ _ _ _ _ _ Heqs0)) as Hc_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 s1 G0 _ nu HD0 Hs1 HG0 HAD Hnu Hs1_eq) Hev1) as Himp1.
    pose proof (nd_iff_l _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 s2 G0 _ nu HD0 Hs2 HG0 HBD Hnu Hs2_eq) Hev2) as Himp2.
    eapply (nd_iff_r _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 concl G0 _ nu HD0 Hconcl HG0 HCD Hnu Hc_eq)).
    set (HwA := WF_Eq G TyTwo (TmEvalAnt G0 nu) TmTrue (has_type_EvalAnt _ _ _ HG0 Hnu) (has_type_True G Hctx)).
    apply ND_ImpI; [exact HwA |].
    set (Da := FmEq TyTwo (TmEvalAnt G0 nu) TmTrue :: D0).
    assert (HDa : Forall (wf_fm G) Da) by (constructor; auto).
    pose proof (ND_ImpE _ _ _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwA Himp1) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G Da _ Hctx HDa (or_introl eq_refl))) as Hsuc1.
    pose proof (ND_ImpE _ _ _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwA Himp2) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G Da _ Hctx HDa (or_introl eq_refl))) as Hsuc2.
    assert (Hor1 : muIPV_nd G Da (FmOr (FmEq TyTwo (TmEvalProp A nu) TmTrue) (FmEq TyTwo (TmEvalSuc D1 nu) TmTrue))).
    { eapply (nd_iff_l _ _ _ _ _ _ (orB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalSuc _ _ _ HD1 Hnu))).
      eapply ipv_eq_trans; [apply ipv_eq_sym, evalSuc_cons_nd; [exact HDa | exact HA | exact HD1 | exact Hnu] | exact Hsuc1]. }
    assert (Hor2 : muIPV_nd G Da (FmOr (FmEq TyTwo (TmEvalProp B nu) TmTrue) (FmEq TyTwo (TmEvalSuc D1 nu) TmTrue))).
    { eapply (nd_iff_l _ _ _ _ _ _ (orB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ HB Hnu) (has_type_EvalSuc _ _ _ HD1 Hnu))).
      eapply ipv_eq_trans; [apply ipv_eq_sym, evalSuc_cons_nd; [exact HDa | exact HB | exact HD1 | exact Hnu] | exact Hsuc2]. }
    assert (Hor_res : muIPV_nd G Da
      (FmOr (FmEq TyTwo (TmEvalProp (TmPropConj A B) nu) TmTrue) (FmEq TyTwo (TmEvalSuc D1 nu) TmTrue))).
    { eapply ND_OrE; [exact Hor1 | |].
      - set (HwAt := WF_Eq G TyTwo (TmEvalProp A nu) TmTrue (has_type_EvalProp _ _ _ HA Hnu) (has_type_True G Hctx)).
        set (Db := FmEq TyTwo (TmEvalProp A nu) TmTrue :: Da).
        assert (HDb : Forall (wf_fm G) Db) by (constructor; auto).
        eapply ND_OrE; [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwAt | exact Hor2] | |].
        + set (HwBt := WF_Eq G TyTwo (TmEvalProp B nu) TmTrue (has_type_EvalProp _ _ _ HB Hnu) (has_type_True G Hctx)).
          set (Dc := FmEq TyTwo (TmEvalProp B nu) TmTrue :: Db).
          assert (HDc : Forall (wf_fm G) Dc) by (constructor; auto).
          apply ND_OrI1; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; exact Hctx] |].
          eapply ipv_eq_trans;
            [ apply eval_prop_conj_nd; [exact HDc | exact HA | exact HB | exact Hnu]
            | eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G Dc _ _ HDc (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalProp _ _ _ HB Hnu)));
              apply ND_AndI; [apply ND_Hyp; [exact Hctx | exact HDc | right; left; reflexivity] | apply ND_Hyp; [exact Hctx | exact HDc | left; reflexivity]] ].
        + apply ND_OrI2; [apply WF_Eq; [apply has_type_EvalProp; [apply has_type_PropConj; auto | exact Hnu] | apply has_type_True; exact Hctx] |].
          apply ND_Hyp; [exact Hctx | constructor; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; exact Hctx] | exact HDb] | left; reflexivity].
      - apply ND_OrI2; [apply WF_Eq; [apply has_type_EvalProp; [apply has_type_PropConj; auto | exact Hnu] | apply has_type_True; exact Hctx] |].
        apply ND_Hyp; [exact Hctx | constructor; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; exact Hctx] | exact HDa] | left; reflexivity]. }
    eapply ipv_eq_trans;
      [ apply evalSuc_cons_nd; [exact HDa | apply has_type_PropConj; auto | exact HD1 | exact Hnu]
      | eapply (nd_iff_r _ _ _ _ _ _ (orB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ (has_type_PropConj _ _ _ HA HB) Hnu) (has_type_EvalSuc _ _ _ HD1 Hnu)));
        exact Hor_res ]. }

  assert (HR_DisjL : forall D0, Forall (wf_fm G) D0 -> (forall p, In p Delta -> In p D0) ->
    muIPV_nd G D0 (FmEq TyTwo (check_PK_DisjL concl ch) TmTrue) ->
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq concl nu) TmTrue)).
  { intros D0 HD0 Hinc Hk.
    destruct (H2ch _ D0 HD0 Hinc Hk ltac:(intros s1 s2 Hs1 Hs2; cbv zeta; solve_pk_check_typed))
      as [Hs1 [Hs2 [Hev1 [Hev2 Hb2]]]].
    set (s1 := TmSnd (TmHeadList def_CheckRes ch)) in *;
    set (s2 := TmSnd (TmHeadList def_CheckRes (TmTailList TyCheckRes ch))) in *; cbv zeta in Hb2.
    set (A := TmHeadFm (TmFst s1)) in *; set (B := TmHeadFm (TmFst s2)) in *;
    set (G0 := TmTailCed (TmFst concl)) in *; set (D1 := TmSnd concl) in *.
    assert (HA : has_type G A TyPropFm) by (apply has_type_HeadFm; eapply T_Fst; exact Hs1).
    assert (HB : has_type G B TyPropFm) by (apply has_type_HeadFm; eapply T_Fst; exact Hs2).
    assert (HG0 : has_type G G0 TyCedent) by (apply has_type_TailCed; eapply T_Fst; exact Hconcl).
    assert (HD1 : has_type G D1 TyCedent) by (eapply T_Snd; exact Hconcl).
    assert (HAG : has_type G (TmCons TyPropFm A G0) TyCedent) by (apply has_type_Cons; auto).
    assert (HBG : has_type G (TmCons TyPropFm B G0) TyCedent) by (apply has_type_Cons; auto).
    assert (HDG : has_type G (TmCons TyPropFm (TmPropDisj A B) G0) TyCedent) by (apply has_type_Cons; [apply has_type_PropDisj; auto | exact HG0]).
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_AndB _ _ _ (has_type_eq_sort_tm TyPropSeq G s1 _ eq_refl Hs1 (T_Pair _ _ _ _ _ HAG HD1)) (has_type_eq_sort_tm TyPropSeq G s2 _ eq_refl Hs2 (T_Pair _ _ _ _ _ HBG HD1)))
        (has_type_eq_sort_tm TyPropSeq G concl _ eq_refl Hconcl (T_Pair _ _ _ _ _ HDG HD1))) Hb2) as Heqs0.
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_eq_sort_tm TyPropSeq G s1 _ eq_refl Hs1 (T_Pair _ _ _ _ _ HAG HD1))
        (has_type_eq_sort_tm TyPropSeq G s2 _ eq_refl Hs2 (T_Pair _ _ _ _ _ HBG HD1)))
      (ND_AndE1 _ _ _ _ _ _ Heqs0)) as Heqs12.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 s1 _ eq_refl HD0 Hs1 (T_Pair _ _ _ _ _ HAG HD1)) (ND_AndE1 _ _ _ _ _ _ Heqs12)) as Hs1_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 s2 _ eq_refl HD0 Hs2 (T_Pair _ _ _ _ _ HBG HD1)) (ND_AndE2 _ _ _ _ _ _ Heqs12)) as Hs2_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 concl _ eq_refl HD0 Hconcl (T_Pair _ _ _ _ _ HDG HD1)) (ND_AndE2 _ _ _ _ _ _ Heqs0)) as Hc_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 s1 _ D1 nu HD0 Hs1 HAG HD1 Hnu Hs1_eq) Hev1) as Himp1.
    pose proof (nd_iff_l _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 s2 _ D1 nu HD0 Hs2 HBG HD1 Hnu Hs2_eq) Hev2) as Himp2.
    eapply (nd_iff_r _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 concl _ D1 nu HD0 Hconcl HDG HD1 Hnu Hc_eq)).
    set (HwA := WF_Eq G TyTwo (TmEvalAnt (TmCons TyPropFm (TmPropDisj A B) G0) nu) TmTrue (has_type_EvalAnt _ _ _ HDG Hnu) (has_type_True G Hctx)).
    apply ND_ImpI; [exact HwA |].
    set (Da := FmEq TyTwo (TmEvalAnt (TmCons TyPropFm (TmPropDisj A B) G0) nu) TmTrue :: D0).
    assert (HDa : Forall (wf_fm G) Da) by (constructor; auto).
    assert (Hand1 : muIPV_nd G Da
      (FmAnd (FmEq TyTwo (TmEvalProp (TmPropDisj A B) nu) TmTrue) (FmEq TyTwo (TmEvalAnt G0 nu) TmTrue))).
    { eapply (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ (has_type_PropDisj _ _ _ HA HB) Hnu) (has_type_EvalAnt _ _ _ HG0 Hnu))).
      eapply ipv_eq_trans; [apply ipv_eq_sym, evalAnt_cons_nd; [exact HDa | apply has_type_PropDisj; auto | exact HG0 | exact Hnu] | apply ND_Hyp; [exact Hctx | exact HDa | left; reflexivity]]. }
    assert (HorAB : muIPV_nd G Da
      (FmOr (FmEq TyTwo (TmEvalProp A nu) TmTrue) (FmEq TyTwo (TmEvalProp B nu) TmTrue))).
    { eapply (nd_iff_l _ _ _ _ _ _ (orB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalProp _ _ _ HB Hnu))).
      eapply ipv_eq_trans; [apply ipv_eq_sym, eval_prop_disj_nd; [exact HDa | exact HA | exact HB | exact Hnu] | exact (ND_AndE1 _ _ _ _ _ _ Hand1)]. }
    eapply ND_OrE; [exact HorAB | |].
    - set (HwAt := WF_Eq G TyTwo (TmEvalProp A nu) TmTrue (has_type_EvalProp _ _ _ HA Hnu) (has_type_True G Hctx)).
      set (Db := FmEq TyTwo (TmEvalProp A nu) TmTrue :: Da).
      assert (HDb : Forall (wf_fm G) Db) by (constructor; auto).
      assert (HantA : muIPV_nd G Db (FmEq TyTwo (TmEvalAnt (TmCons TyPropFm A G0) nu) TmTrue)).
      { eapply ipv_eq_trans;
          [ apply evalAnt_cons_nd; [exact HDb | exact HA | exact HG0 | exact Hnu]
          | eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G Db _ _ HDb (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalAnt _ _ _ HG0 Hnu)));
            apply ND_AndI;
              [ apply ND_Hyp; [exact Hctx | exact HDb | left; reflexivity]
              | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwAt | exact (ND_AndE2 _ _ _ _ _ _ Hand1)] ] ]. }
      eapply ND_ImpE;
        [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwAt | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwA | exact Himp1]]
        | exact HantA ].
    - set (HwBt := WF_Eq G TyTwo (TmEvalProp B nu) TmTrue (has_type_EvalProp _ _ _ HB Hnu) (has_type_True G Hctx)).
      set (Db := FmEq TyTwo (TmEvalProp B nu) TmTrue :: Da).
      assert (HDb : Forall (wf_fm G) Db) by (constructor; auto).
      assert (HantB : muIPV_nd G Db (FmEq TyTwo (TmEvalAnt (TmCons TyPropFm B G0) nu) TmTrue)).
      { eapply ipv_eq_trans;
          [ apply evalAnt_cons_nd; [exact HDb | exact HB | exact HG0 | exact Hnu]
          | eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G Db _ _ HDb (has_type_EvalProp _ _ _ HB Hnu) (has_type_EvalAnt _ _ _ HG0 Hnu)));
            apply ND_AndI;
              [ apply ND_Hyp; [exact Hctx | exact HDb | left; reflexivity]
              | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwBt | exact (ND_AndE2 _ _ _ _ _ _ Hand1)] ] ]. }
      eapply ND_ImpE;
        [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwBt | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwA | exact Himp2]]
        | exact HantB ]. }

  assert (HR_DisjR : forall D0, Forall (wf_fm G) D0 -> (forall p, In p Delta -> In p D0) ->
    muIPV_nd G D0 (FmEq TyTwo (check_PK_DisjR concl ch) TmTrue) ->
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq concl nu) TmTrue)).
  { intros D0 HD0 Hinc Hk.
    destruct (H1ch _ D0 HD0 Hinc Hk ltac:(intros s1 Hs1; cbv zeta; solve_pk_check_typed)) as [Hs1 [Hev1 Hb1]].
    set (s1 := TmSnd (TmHeadList def_CheckRes ch)) in *; cbv zeta in Hb1.
    set (A := TmHeadFm (TmSnd s1)) in *; set (B := TmHeadFm (TmTailCed (TmSnd s1))) in *;
    set (G0 := TmFst concl) in *; set (D1 := TmTailCed (TmSnd concl)) in *.
    assert (HA : has_type G A TyPropFm) by (apply has_type_HeadFm; eapply T_Snd; exact Hs1).
    assert (HB : has_type G B TyPropFm) by (apply has_type_HeadFm, has_type_TailCed; eapply T_Snd; exact Hs1).
    assert (HG0 : has_type G G0 TyCedent) by (eapply T_Fst; exact Hconcl).
    assert (HD1 : has_type G D1 TyCedent) by (apply has_type_TailCed; eapply T_Snd; exact Hconcl).
    assert (HABD : has_type G (TmCons TyPropFm A (TmCons TyPropFm B D1)) TyCedent) by (repeat apply has_type_Cons; auto).
    assert (HDD : has_type G (TmCons TyPropFm (TmPropDisj A B) D1) TyCedent) by (apply has_type_Cons; [apply has_type_PropDisj; auto | exact HD1]).
    pose proof (nd_iff_l _ _ _ _ _ _
      (andB_true_iff_nd G D0 _ _ HD0
        (has_type_eq_sort_tm TyPropSeq G s1 _ eq_refl Hs1 (T_Pair _ _ _ _ _ HG0 HABD))
        (has_type_eq_sort_tm TyPropSeq G concl _ eq_refl Hconcl (T_Pair _ _ _ _ _ HG0 HDD))) Hb1) as Heqs.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 s1 _ eq_refl HD0 Hs1 (T_Pair _ _ _ _ _ HG0 HABD)) (ND_AndE1 _ _ _ _ _ _ Heqs)) as Hs1_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (eq_sort_tm_iff_nd TyPropSeq G D0 concl _ eq_refl HD0 Hconcl (T_Pair _ _ _ _ _ HG0 HDD)) (ND_AndE2 _ _ _ _ _ _ Heqs)) as Hc_eq.
    pose proof (nd_iff_l _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 s1 G0 _ nu HD0 Hs1 HG0 HABD Hnu Hs1_eq) Hev1) as Himp1.
    eapply (nd_iff_r _ _ _ _ _ _ (evalSeq_pair_eq_nd G D0 concl G0 _ nu HD0 Hconcl HG0 HDD Hnu Hc_eq)).
    set (HwA := WF_Eq G TyTwo (TmEvalAnt G0 nu) TmTrue (has_type_EvalAnt _ _ _ HG0 Hnu) (has_type_True G Hctx)).
    apply ND_ImpI; [exact HwA |].
    set (Da := FmEq TyTwo (TmEvalAnt G0 nu) TmTrue :: D0).
    assert (HDa : Forall (wf_fm G) Da) by (constructor; auto).
    pose proof (ND_ImpE _ _ _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwA Himp1) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G Da _ Hctx HDa (or_introl eq_refl))) as Hsuc1.
    assert (Hor1 : muIPV_nd G Da (FmOr (FmEq TyTwo (TmEvalProp A nu) TmTrue) (FmEq TyTwo (TmEvalSuc (TmCons TyPropFm B D1) nu) TmTrue))).
    { eapply (nd_iff_l _ _ _ _ _ _ (orB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalSuc _ _ _ (has_type_Cons _ _ _ _ HB HD1) Hnu))).
      eapply ipv_eq_trans; [apply ipv_eq_sym, evalSuc_cons_nd; [exact HDa | exact HA | apply has_type_Cons; auto | exact Hnu] | exact Hsuc1]. }
    assert (Hor_res : muIPV_nd G Da
      (FmOr (FmEq TyTwo (TmEvalProp (TmPropDisj A B) nu) TmTrue) (FmEq TyTwo (TmEvalSuc D1 nu) TmTrue))).
    { eapply ND_OrE; [exact Hor1 | |].
      - set (Db := FmEq TyTwo (TmEvalProp A nu) TmTrue :: Da).
        assert (HDb : Forall (wf_fm G) Db) by (constructor; [apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; exact Hctx] | exact HDa]).
        apply ND_OrI1; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; exact Hctx] |].
        eapply ipv_eq_trans;
          [ apply eval_prop_disj_nd; [exact HDb | exact HA | exact HB | exact Hnu]
          | eapply (nd_iff_r _ _ _ _ _ _ (orB_true_iff_nd G Db _ _ HDb (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalProp _ _ _ HB Hnu)));
            apply ND_OrI1; [apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; exact Hctx] | apply ND_Hyp; [exact Hctx | exact HDb | left; reflexivity]] ].
      - set (Db := FmEq TyTwo (TmEvalSuc (TmCons TyPropFm B D1) nu) TmTrue :: Da).
        assert (HDb : Forall (wf_fm G) Db) by (constructor; [apply WF_Eq; [apply has_type_EvalSuc; [apply has_type_Cons; auto | exact Hnu] | apply has_type_True; exact Hctx] | exact HDa]).
        assert (Hor2 : muIPV_nd G Db (FmOr (FmEq TyTwo (TmEvalProp B nu) TmTrue) (FmEq TyTwo (TmEvalSuc D1 nu) TmTrue))).
        { eapply (nd_iff_l _ _ _ _ _ _ (orB_true_iff_nd G Db _ _ HDb (has_type_EvalProp _ _ _ HB Hnu) (has_type_EvalSuc _ _ _ HD1 Hnu))).
          eapply ipv_eq_trans; [apply ipv_eq_sym, evalSuc_cons_nd; [exact HDb | exact HB | exact HD1 | exact Hnu] | apply ND_Hyp; [exact Hctx | exact HDb | left; reflexivity]]. }
        eapply ND_OrE; [exact Hor2 | |].
        + set (Dc := FmEq TyTwo (TmEvalProp B nu) TmTrue :: Db).
          assert (HDc : Forall (wf_fm G) Dc) by (constructor; [apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; exact Hctx] | exact HDb]).
          apply ND_OrI1; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; exact Hctx] |].
          eapply ipv_eq_trans;
            [ apply eval_prop_disj_nd; [exact HDc | exact HA | exact HB | exact Hnu]
            | eapply (nd_iff_r _ _ _ _ _ _ (orB_true_iff_nd G Dc _ _ HDc (has_type_EvalProp _ _ _ HA Hnu) (has_type_EvalProp _ _ _ HB Hnu)));
              apply ND_OrI2; [apply WF_Eq; [apply has_type_EvalProp; auto | apply has_type_True; exact Hctx] | apply ND_Hyp; [exact Hctx | exact HDc | left; reflexivity]] ].
        + apply ND_OrI2; [apply WF_Eq; [apply has_type_EvalProp; [apply has_type_PropDisj; auto | exact Hnu] | apply has_type_True; exact Hctx] |].
          apply ND_Hyp; [exact Hctx | constructor; [apply WF_Eq; [apply has_type_EvalSuc; auto | apply has_type_True; exact Hctx] | exact HDb] | left; reflexivity]. }
    eapply ipv_eq_trans;
      [ apply evalSuc_cons_nd; [exact HDa | apply has_type_PropDisj; auto | exact HD1 | exact Hnu]
      | eapply (nd_iff_r _ _ _ _ _ _ (orB_true_iff_nd G Da _ _ HDa (has_type_EvalProp _ _ _ (has_type_PropDisj _ _ _ HA HB) Hnu) (has_type_EvalSuc _ _ _ HD1 Hnu)));
        exact Hor_res ]. }

  (* Peel off the 9 cascaded TmIfB branches of check_rule_ok *)
  unfold check_rule_ok in Hchk.
  assert (Ht1 : has_type G (check_PK_Id concl ch) TyTwo) by (apply has_type_check_PK_Id; auto).
  assert (Ht2 : has_type G (check_PK_Struct concl ch) TyTwo) by (apply has_type_check_PK_Struct; auto).
  assert (Ht3 : has_type G (check_PK_Cut concl ch) TyTwo) by (apply has_type_check_PK_Cut; auto).
  assert (Ht4 : has_type G (check_PK_NegL concl ch) TyTwo) by (apply has_type_check_PK_NegL; auto).
  assert (Ht5 : has_type G (check_PK_NegR concl ch) TyTwo) by (apply has_type_check_PK_NegR; auto).
  assert (Ht6 : has_type G (check_PK_ConjL concl ch) TyTwo) by (apply has_type_check_PK_ConjL; auto).
  assert (Ht7 : has_type G (check_PK_ConjR concl ch) TyTwo) by (apply has_type_check_PK_ConjR; auto).
  assert (Ht8 : has_type G (check_PK_DisjL concl ch) TyTwo) by (apply has_type_check_PK_DisjL; auto).
  assert (Ht9 : has_type G (check_PK_DisjR concl ch) TyTwo) by (apply has_type_check_PK_DisjR; auto).
  assert (Hc1 : has_type G (eq_sort_tm TyRulePK rule TmPK_Id) TyTwo) by (apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hrule | apply has_type_PK_Id; exact Hctx]).
  assert (Hc2 : has_type G (eq_sort_tm TyRulePK rule TmPK_Struct) TyTwo) by (apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hrule | apply has_type_PK_Struct; exact Hctx]).
  assert (Hc3 : has_type G (eq_sort_tm TyRulePK rule TmPK_Cut) TyTwo) by (apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hrule | apply has_type_PK_Cut; exact Hctx]).
  assert (Hc4 : has_type G (eq_sort_tm TyRulePK rule TmPK_NegL) TyTwo) by (apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hrule | apply has_type_PK_NegL; exact Hctx]).
  assert (Hc5 : has_type G (eq_sort_tm TyRulePK rule TmPK_NegR) TyTwo) by (apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hrule | apply has_type_PK_NegR; exact Hctx]).
  assert (Hc6 : has_type G (eq_sort_tm TyRulePK rule TmPK_ConjL) TyTwo) by (apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hrule | apply has_type_PK_ConjL; exact Hctx]).
  assert (Hc7 : has_type G (eq_sort_tm TyRulePK rule TmPK_ConjR) TyTwo) by (apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hrule | apply has_type_PK_ConjR; exact Hctx]).
  assert (Hc8 : has_type G (eq_sort_tm TyRulePK rule TmPK_DisjL) TyTwo) by (apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hrule | apply has_type_PK_DisjL; exact Hctx]).
  assert (Hc9 : has_type G (eq_sort_tm TyRulePK rule TmPK_DisjR) TyTwo) by (apply (has_type_eq_sort_tm TyRulePK); [reflexivity | exact Hrule | apply has_type_PK_DisjR; exact Hctx]).
  assert (Hpeel : forall c tk rk D0,
    Forall (wf_fm G) D0 ->
    has_type G c TyTwo -> has_type G tk TyTwo -> has_type G rk TyTwo ->
    muIPV_nd G D0 (FmEq TyTwo (TmIfB c tk rk) TmTrue) ->
    (forall Da, Forall (wf_fm G) Da -> (forall p, In p D0 -> In p Da) -> muIPV_nd G Da (FmEq TyTwo tk TmTrue) -> muIPV_nd G Da (FmEq TyTwo (TmEvalSeq concl nu) TmTrue)) ->
    (forall Db, Forall (wf_fm G) Db -> (forall p, In p D0 -> In p Db) -> muIPV_nd G Db (FmEq TyTwo rk TmTrue) -> muIPV_nd G Db (FmEq TyTwo (TmEvalSeq concl nu) TmTrue)) ->
    muIPV_nd G D0 (FmEq TyTwo (TmEvalSeq concl nu) TmTrue)).
  { intros c tk rk D0 HD0 Hc Htk Hrk Hif Hleft Hright.
    eapply ND_OrE; [exact (ifB_true_or_nd G D0 c tk rk HD0 Hc Htk Hrk Hif) | |].
    - assert (HDa : Forall (wf_fm G) (FmEq TyTwo tk TmTrue :: D0)) by (constructor; [apply WF_Eq; [exact Htk | apply has_type_True; exact Hctx] | exact HD0]).
      apply (Hleft _ HDa (fun p Hp => or_intror Hp)); apply ND_Hyp; [exact Hctx | exact HDa | left; reflexivity].
    - assert (HDb : Forall (wf_fm G) (FmEq TyTwo rk TmTrue :: D0)) by (constructor; [apply WF_Eq; [exact Hrk | apply has_type_True; exact Hctx] | exact HD0]).
      apply (Hright _ HDb (fun p Hp => or_intror Hp)); apply ND_Hyp; [exact Hctx | exact HDb | left; reflexivity]. }
  set (Hr9 := has_type_False G Hctx).
  set (Hr8 := has_type_IfB G _ _ _ _ Hc9 Ht9 Hr9).
  set (Hr7 := has_type_IfB G _ _ _ _ Hc8 Ht8 Hr8).
  set (Hr6 := has_type_IfB G _ _ _ _ Hc7 Ht7 Hr7).
  set (Hr5 := has_type_IfB G _ _ _ _ Hc6 Ht6 Hr6).
  set (Hr4 := has_type_IfB G _ _ _ _ Hc5 Ht5 Hr5).
  set (Hr3 := has_type_IfB G _ _ _ _ Hc4 Ht4 Hr4).
  set (Hr2 := has_type_IfB G _ _ _ _ Hc3 Ht3 Hr3).
  set (Hr1 := has_type_IfB G _ _ _ _ Hc2 Ht2 Hr2).
  eapply (Hpeel _ _ _ Delta HDel Hc1 Ht1 Hr1 Hchk);
    [intros Da HDa _ Hk; exact (HR_Id Da HDa Hk) | intros D1 HD1 Inc1 Hk1].
  eapply (Hpeel _ _ _ D1 HD1 Hc2 Ht2 Hr2 Hk1);
    [intros Da HDa Inca Hk; exact (HR_Struct Da HDa (fun p Hp => Inca _ (Inc1 _ Hp)) Hk) | intros D2 HD2 Inc2 Hk2].
  eapply (Hpeel _ _ _ D2 HD2 Hc3 Ht3 Hr3 Hk2);
    [intros Da HDa Inca Hk; exact (HR_Cut Da HDa (fun p Hp => Inca _ (Inc2 _ (Inc1 _ Hp))) Hk) | intros D3 HD3 Inc3 Hk3].
  eapply (Hpeel _ _ _ D3 HD3 Hc4 Ht4 Hr4 Hk3);
    [intros Da HDa Inca Hk; exact (HR_NegL Da HDa (fun p Hp => Inca _ (Inc3 _ (Inc2 _ (Inc1 _ Hp)))) Hk) | intros D4 HD4 Inc4 Hk4].
  eapply (Hpeel _ _ _ D4 HD4 Hc5 Ht5 Hr5 Hk4);
    [intros Da HDa Inca Hk; exact (HR_NegR Da HDa (fun p Hp => Inca _ (Inc4 _ (Inc3 _ (Inc2 _ (Inc1 _ Hp))))) Hk) | intros D5 HD5 Inc5 Hk5].
  eapply (Hpeel _ _ _ D5 HD5 Hc6 Ht6 Hr6 Hk5);
    [intros Da HDa Inca Hk; exact (HR_ConjL Da HDa (fun p Hp => Inca _ (Inc5 _ (Inc4 _ (Inc3 _ (Inc2 _ (Inc1 _ Hp)))))) Hk) | intros D6 HD6 Inc6 Hk6].
  eapply (Hpeel _ _ _ D6 HD6 Hc7 Ht7 Hr7 Hk6);
    [intros Da HDa Inca Hk; exact (HR_ConjR Da HDa (fun p Hp => Inca _ (Inc6 _ (Inc5 _ (Inc4 _ (Inc3 _ (Inc2 _ (Inc1 _ Hp))))))) Hk) | intros D7 HD7 Inc7 Hk7].
  eapply (Hpeel _ _ _ D7 HD7 Hc8 Ht8 Hr8 Hk7);
    [intros Da HDa Inca Hk; exact (HR_DisjL Da HDa (fun p Hp => Inca _ (Inc7 _ (Inc6 _ (Inc5 _ (Inc4 _ (Inc3 _ (Inc2 _ (Inc1 _ Hp)))))))) Hk) | intros D8 HD8 Inc8 Hk8].
  eapply (Hpeel _ _ _ D8 HD8 Hc9 Ht9 Hr9 Hk8);
    [intros Da HDa Inca Hk; exact (HR_DisjR Da HDa (fun p Hp => Inca _ (Inc8 _ (Inc7 _ (Inc6 _ (Inc5 _ (Inc4 _ (Inc3 _ (Inc2 _ (Inc1 _ Hp))))))))) Hk) | intros D9 HD9 _ Hk9].
  apply ND_BotE; [exact HwGoal | eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD9] | exact Hk9]].
Qed.

(** *** Example 4.7 ([ex:proof-reflection]): Cook's Propositional Reflection Theorem [\mathsf{RFN}_{\mathsf{PK}}] in [\mu\mathsf{IPV}] *)

Theorem example_4_7_propositional_rfn_nd : forall G Delta pi nu,
  Forall (wf_fm G) Delta ->
  has_type G pi TyPropPrf ->
  has_type G nu TyVal ->
  muIPV_nd G Delta
    (FmImp (FmEq TyTwo (TmValidPrf pi) TmTrue)
           (FmEq TyTwo (TmEvalSeq (TmConclPrf pi) nu) TmTrue)).
Proof.
  intros G Delta pi nu HDel Hpi Hnu.
  set (phi :=
    FmImp (FmEq TyTwo (TmValidPrf (TmVar 0)) TmTrue)
          (FmEq TyTwo (TmEvalSeq (TmConclPrf (TmVar 0)) (tm_shift nu)) TmTrue)).
  assert (HwPhi : wf_fm (TyPropPrf :: G) phi).
  { apply WF_Imp;
      [ apply WF_Eq; [apply has_type_ValidPrf, T_Var; [solve_ctx | reflexivity] | apply has_type_True; solve_ctx]
      | apply WF_Eq; [apply has_type_EvalSeq; [apply has_type_ConclPrf, T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu]] | apply has_type_True; solve_ctx] ]. }
  pose proof (ipv_rose_ind_nd G Delta TyPrfLbl pi phi eq_refl HDel Hpi HwPhi
                (D0_Imp _ _ (D0_Eq _ _ _) (D0_Eq _ _ _))) as Hrose.
  assert (Hsub_goal :
    fm_subst0 pi phi =
    FmImp (FmEq TyTwo (TmValidPrf pi) TmTrue)
          (FmEq TyTwo (TmEvalSeq (TmConclPrf pi) nu) TmTrue)).
  { unfold phi, fm_subst0; cbn [fm_subst]; rewrite tm_subst_ValidPrf, tm_subst_EvalSeq, tm_subst_ConclPrf;
      cbn [tm_subst scons TmTrue]; rewrite tm_subst_scons_shift; reflexivity. }
  rewrite <- Hsub_goal; apply Hrose.
  (* Rose-tree induction step: pi = TmRoseNode TyPrfLbl lbl ell *)
  set (G2 := TyList TyPropPrf :: TyPrfLbl :: G).
  assert (Hell : has_type G2 (TmVar 0) (TyList TyPropPrf)) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (Hlbl : has_type G2 (TmVar 1) TyPrfLbl) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (Hnu2 : has_type G2 (tm_shift (tm_shift nu)) TyVal)
    by (repeat (apply has_type_weaken; [reflexivity |]); exact Hnu).
  assert (Hnu_r : tm_ren (up_ren (fun i : nat => S (S i))) (tm_shift nu) =
                  tm_shift (tm_shift (tm_shift nu)))
    by (unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity).
  assert (Hnu_s : tm_subst (scons (TmRoseNode TyPrfLbl (TmVar 1) (TmVar 0)) (fun i : nat => TmVar (S (S i)))) (tm_shift nu) =
                  tm_shift (tm_shift nu))
    by (unfold tm_shift; rewrite tm_subst_ren, <- (tm_subst_id (tm_ren S (tm_ren S nu))), tm_ren_comp, tm_subst_ren;
        apply tm_subst_ext; intro i; reflexivity).
  unfold phi; cbn [fm_ren fm_subst];
    rewrite !tm_ren_ValidPrf, !tm_ren_EvalSeq, !tm_ren_ConclPrf,
            !tm_subst_ValidPrf, !tm_subst_EvalSeq, !tm_subst_ConclPrf, Hnu_r, Hnu_s;
    cbn [tm_ren tm_subst up_ren scons TmTrue].
  set (IH := FmBForallSub TyPropPrf (TyList TyPropPrf) (TmVar 0)
               (FmImp (FmEq TyTwo (TmValidPrf (TmVar 0)) TmTrue)
                      (FmEq TyTwo (TmEvalSeq (TmConclPrf (TmVar 0)) (tm_shift (tm_shift (tm_shift nu)))) TmTrue))).
  assert (HwIH : wf_fm G2 IH).
  { eapply wf_fm_BForallSub; [reflexivity | exact Hell |].
    apply WF_Imp;
      [ apply WF_Eq; [apply has_type_ValidPrf, T_Var; [solve_ctx | reflexivity] | apply has_type_True; solve_ctx]
      | apply WF_Eq; [apply has_type_EvalSeq; [apply has_type_ConclPrf, T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu2]] | apply has_type_True; solve_ctx] ]. }
  set (Hrn := has_type_RoseNode G2 TyPrfLbl (TmVar 1) (TmVar 0) Hlbl Hell).
  set (HwV := WF_Eq G2 TyTwo (TmValidPrf (TmRoseNode TyPrfLbl (TmVar 1) (TmVar 0))) TmTrue
                (has_type_ValidPrf _ _ Hrn) (has_type_True G2 ltac:(solve_ctx))).
  apply ND_ImpI; [exact HwV |].
  set (D2 := FmEq TyTwo (TmValidPrf (TmRoseNode TyPrfLbl (TmVar 1) (TmVar 0))) TmTrue
             :: IH :: map fm_shift (map fm_shift Delta)).
  assert (HD2 : Forall (wf_fm G2) D2)
    by (constructor; [exact HwV | constructor; [exact HwIH | apply Forall_map_fm_shift; [reflexivity | apply Forall_map_fm_shift; [reflexivity | exact HDel]]]]).
  assert (Hchk : muIPV_nd G2 D2
    (FmEq TyTwo (check_rule_ok (TmFst (TmVar 1)) (TmSnd (TmVar 1)) (map_check_list (TmVar 0))) TmTrue)).
  { eapply ipv_eq_trans;
      [ apply ipv_eq_sym, validPrf_rose_nd; [exact HD2 | exact Hlbl | exact Hell]
      | apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity] ]. }
  pose proof (check_rule_ok_sound_nd G2 D2 (TmFst (TmVar 1)) (TmSnd (TmVar 1)) (TmVar 0) (tm_shift (tm_shift nu))
                HD2 (T_Fst _ _ _ _ Hlbl) (T_Snd _ _ _ _ Hlbl) Hell Hnu2
                (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D2 _ ltac:(solve_ctx) HD2 (or_intror (or_introl eq_refl)))
                Hchk) as Hev_snd.
  pose proof (conclPrf_rose_nd G2 D2 (TmVar 1) (TmVar 0) HD2 Hlbl Hell) as Hconcl_eq.
  assert (Hf_ev : has_type (TyPropSeq :: G2) (TmEvalSeq (TmVar 0) (tm_shift (tm_shift (tm_shift nu)))) TyTwo)
    by (apply has_type_EvalSeq; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu2]]).
  pose proof (ipv_eq_cong G2 D2 TyPropSeq TyTwo _ _ _ Hf_ev Hconcl_eq) as Hcev;
    unfold tm_subst0 in Hcev; rewrite !tm_subst_EvalSeq in Hcev; cbn [tm_subst scons] in Hcev;
    rewrite !tm_subst_scons_shift in Hcev.
  eapply ipv_eq_trans; [exact Hcev | exact Hev_snd].
Qed.

Theorem example_4_7_propositional_rfn_prv :
  muIPV_prv []
    (FmForall TyPropPrf
      (FmForall TyVal
        (FmImp (FmEq TyTwo (TmValidPrf (TmVar 1)) TmTrue)
               (FmEq TyTwo (TmEvalSeq (TmConclPrf (TmVar 1)) (TmVar 0)) TmTrue)))).
Proof.
  apply ipv_to_prv.
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  apply ND_ForallI; [reflexivity | solve_ctx | constructor |].
  apply example_4_7_propositional_rfn_nd;
    [ constructor
    | apply T_Var; [solve_ctx | reflexivity]
    | apply T_Var; [solve_ctx | reflexivity] ].
Qed.
