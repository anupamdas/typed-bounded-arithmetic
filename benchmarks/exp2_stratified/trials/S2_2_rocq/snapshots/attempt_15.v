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

Definition prune_right_step : tm :=
  TmCase (TmVar 0) TmLeaf (TmNode (TmFst (TmVar 0)) TmLeaf).

Definition prune_right_b (t b : tm) : tm :=
  TmIter FPureTree TyPureTree t prune_right_step b.

Definition prune_right (t : tm) : tm :=
  prune_right_b t t.

Definition left_depth_step : tm :=
  TmCase (TmVar 0) TmZeroN1 (TmSucc (TmFst (TmVar 0))).

Definition left_depth_b (t b : tm) : tm :=
  TmIter FPureTree TyN1 t left_depth_step b.

Definition left_depth (t : tm) : tm :=
  left_depth_b t t.

Definition ipv_ax_wf : forall G0 psi, muPV_axiom Intuitionistic G0 psi -> wf_fm G0 psi :=
  muPV_axiom_wf Intuitionistic.

Ltac prove_ty :=
  repeat match goal with
  | |- wf_ctx _ = true => reflexivity
  | |- is_closed _ = true => reflexivity
  | |- wf_ty _ _ = true => reflexivity
  | |- forallb _ _ = true => reflexivity
  | |- nth_error _ _ = Some _ => reflexivity
  | |- is_Delta0 _ => constructor
  | |- Forall (wf_fm _) [] => constructor
  | |- Forall (wf_fm _) (_ :: _) => constructor
  | |- Forall (wf_fm _) _ => assumption
  | |- Forall _ [] => constructor
  | |- Forall _ (_ :: _) => constructor
  | |- Forall2 _ [] [] => constructor
  | |- Forall2 _ (_ :: _) (_ :: _) => constructor
  | |- wf_fm _ (FmEq _ _ _) => apply WF_Eq
  | |- wf_fm _ (FmSub _ _ _ _) => apply WF_Sub
  | |- wf_fm _ (FmAnd _ _) => apply WF_And
  | |- wf_fm _ (FmOr _ _) => apply WF_Or
  | |- wf_fm _ (FmImp _ _) => apply WF_Imp
  | |- wf_fm _ (FmForall _ _) => apply WF_Forall; [reflexivity |]
  | |- wf_fm _ _ => assumption
  | |- has_type _ (TmVar _) _ => eapply T_Var; [reflexivity | reflexivity]
  | |- has_type _ TmUnit _ => apply T_Unit; reflexivity
  | |- has_type _ (TmPair _ _) _ => eapply T_Pair
  | |- has_type _ (TmFst _) _ => eapply T_Fst
  | |- has_type _ (TmSnd _) _ => eapply T_Snd
  | |- has_type _ (TmInl _ _ _) _ => eapply T_Inl; [reflexivity |]
  | |- has_type _ (TmInr _ _ _) _ => eapply T_Inr; [reflexivity |]
  | |- has_type _ (TmCase _ _ _) _ => eapply T_Case
  | |- has_type _ (TmIn _ _) _ => eapply T_In; [reflexivity |]
  | |- has_type _ (TmOut _) _ => eapply T_Out
  | |- has_type _ (TmMap ?G0 _ [TmIter ?F ?sig _ _ _]) _ =>
      eapply (T_Map _ G0 [TyMu F] [sig]);
      [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | ..]
  | |- has_type _ (TmNorm _) _ => eapply T_Norm
  | |- has_type _ (TmAdd _ _) _ => eapply T_Add
  | |- has_type _ (TmMul _ _) _ => eapply T_Mul
  | |- has_type _ (TmIter _ _ _ _ _) _ => eapply T_Iter; [reflexivity | ..]
  | |- has_type_branches _ [] [] [] => apply TB_Nil
  | |- has_type_branches _ (_ :: _) (_ :: _) (_ :: _) => apply TB_Cons
  | |- has_type _ _ _ => assumption
  | |- forall k : nat, _ =>
      let n := fresh "n" in
      intro n; destruct n as [|n]; simpl;
      [ repeat (intro; try discriminate;
                try match goal with
                | H : Some _ = Some _ |- _ => injection H; clear H; intros; subst
                end)
      | repeat (intro; try discriminate);
        try (destruct n; discriminate);
        try match goal with
            | H : S _ < 1 |- _ => inversion H; match goal with H1 : _ <= 0 |- _ => inversion H1 end
            | H : _ < 0 |- _ => inversion H
            end ]
  | x := _ |- _ => progress (unfold x)
  | |- _ => progress (
      try unfold TmLeaf; try unfold TmNode; try unfold TmZeroN1; try unfold TmSucc;
      try unfold FPureTree; try unfold FN1; try unfold TyPureTree; try unfold TyN1;
      try unfold unfold_mu; try unfold ty_inst; try unfold iter_step_cand;
      try unfold prune_right; try unfold prune_right_b; try unfold prune_right_step;
      try unfold left_depth; try unfold left_depth_b; try unfold left_depth_step;
      simpl)
  end.

(* Basic ND / instantiation / congruence / arithmetic combinators *)

Lemma nd_inst (G1 G2 : ctx) (Delta : list fm) (sub : nat -> tm) (phi : fm) :
  Forall (wf_fm G2) Delta ->
  wf_ctx G2 = true ->
  (forall (x : nat) (a : ty), nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
  muIPV_prv G1 phi ->
  muIPV_nd G2 Delta (fm_subst sub phi).
Proof.
  intros Hwf Hctx Hsub Hprv.
  eapply (nd_from_nil Intuitionistic _ ipv_ax_wf G2 Delta); [exact Hwf |].
  change [] with (map (fm_subst sub) []).
  eapply (nd_subst Intuitionistic _ ipv_ax_wf G1 G2 sub [] phi); [| exact Hctx | exact Hsub].
  apply prv_to_ipv; [constructor | exact Hprv].
Qed.

Lemma nd_inst1 (sigma : ty) (G : ctx) (Delta : list fm) (a0 : tm) (phi : fm) :
  Forall (wf_fm G) Delta ->
  wf_ctx G = true ->
  has_type G a0 sigma ->
  muIPV_prv [sigma] phi ->
  muIPV_nd G Delta (fm_subst0 a0 phi).
Proof.
  intros Hwf Hctx Ha0 Hprv.
  unfold fm_subst0.
  eapply nd_inst; [exact Hwf | exact Hctx | | exact Hprv].
  intros [|x] a Hnth; simpl in Hnth; [inversion Hnth; subst; exact Ha0 | destruct x; discriminate].
Qed.

Lemma nd_inst2 (s0 s1 : ty) (G : ctx) (Delta : list fm) (a0 a1 : tm) (phi : fm) :
  Forall (wf_fm G) Delta ->
  wf_ctx G = true ->
  has_type G a0 s0 ->
  has_type G a1 s1 ->
  muIPV_prv [s0; s1] phi ->
  muIPV_nd G Delta (fm_subst (scons a0 (scons a1 TmVar)) phi).
Proof.
  intros Hwf Hctx Ha0 Ha1 Hprv.
  eapply nd_inst; [exact Hwf | exact Hctx | | exact Hprv].
  intros [|[|x]] a Hnth; simpl in Hnth; [inversion Hnth; subst; exact Ha0 | inversion Hnth; subst; exact Ha1 | destruct x; discriminate].
Qed.

Lemma nd_inst3 (s0 s1 s2 : ty) (G : ctx) (Delta : list fm) (a0 a1 a2 : tm) (phi : fm) :
  Forall (wf_fm G) Delta ->
  wf_ctx G = true ->
  has_type G a0 s0 ->
  has_type G a1 s1 ->
  has_type G a2 s2 ->
  muIPV_prv [s0; s1; s2] phi ->
  muIPV_nd G Delta (fm_subst (scons a0 (scons a1 (scons a2 TmVar))) phi).
Proof.
  intros Hwf Hctx Ha0 Ha1 Ha2 Hprv.
  eapply nd_inst; [exact Hwf | exact Hctx | | exact Hprv].
  intros [|[|[|x]]] a Hnth; simpl in Hnth;
    [inversion Hnth; subst; exact Ha0 | inversion Hnth; subst; exact Ha1 | inversion Hnth; subst; exact Ha2 | destruct x; discriminate].
Qed.

Lemma nd_sym G Delta sigma s t :
  has_type G s sigma -> has_type G t sigma ->
  muIPV_nd G Delta (FmEq sigma s t) ->
  muIPV_nd G Delta (FmEq sigma t s).
Proof.
  apply (nd_eq_sym Intuitionistic _ ipv_ax_wf).
Qed.

Lemma nd_sub_trans G Delta sigma rho tau x y z :
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmSub sigma rho x y) ->
  muIPV_nd G Delta (FmSub rho tau y z) ->
  has_type G x sigma -> has_type G y rho -> has_type G z tau ->
  muIPV_nd G Delta (FmSub sigma tau x z).
Proof.
  intros Hwf H1 H2 Hx Hy Hz.
  eapply ND_ImpE.
  - apply ND_Ax; [exact Hwf |]. exact (Ax_S5_Trans Intuitionistic G sigma rho tau x y z Hx Hy Hz).
  - apply ND_AndI; assumption.
Qed.

Lemma nd_sub_norm_mono G Delta sigma tau x y :
  Forall (wf_fm G) Delta ->
  has_type G x sigma -> has_type G y tau ->
  muIPV_nd G Delta (FmSub sigma tau x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm x) (TmNorm y)).
Proof.
  intros Hwf Hx Hy H1.
  eapply ND_ImpE; [| exact H1].
  apply ND_Ax; [exact Hwf |]. exact (Ax_S5_NormMono Intuitionistic G sigma tau x y Hx Hy).
Qed.

Lemma has_type_wf_ctx G t s :
  has_type G t s -> wf_ctx G = true.
Proof.
  intro H; induction H; assumption.
Qed.

Lemma n1_sub_rewrite_l_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1))
           (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2))
                  (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [prove_ty |].
  apply ND_ImpI; [prove_ty |].
  eapply (ND_EqE Intuitionistic _ [TyN1; TyN1; TyN1] _ TyN1 (TmVar 0) (TmVar 1)
            (FmSub TyN1 TyN1 (TmVar 0) (TmVar 3))).
  - prove_ty.
  - apply ND_Hyp; [reflexivity | prove_ty | right; left; reflexivity].
  - apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity].
Qed.

Lemma n1_sub_rewrite_r_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 1) (TmVar 2))
           (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
                  (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [prove_ty |].
  apply ND_ImpI; [prove_ty |].
  eapply (ND_EqE Intuitionistic _ [TyN1; TyN1; TyN1] _ TyN1 (TmVar 1) (TmVar 2)
            (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))).
  - prove_ty.
  - apply ND_Hyp; [reflexivity | prove_ty | right; left; reflexivity].
  - apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity].
Qed.

Lemma n1_sub_rewrite_l G Delta x x' y :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  muIPV_nd G Delta (FmEq TyN1 x x') ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x y) ->
  has_type G x TyN1 -> has_type G x' TyN1 -> has_type G y TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x' y).
Proof.
  intros Hwf Hctx Heq Hsub Hx Hx' Hy.
  pose proof (nd_inst3 TyN1 TyN1 TyN1 G Delta x x' y _ Hwf Hctx Hx Hx' Hy n1_sub_rewrite_l_prv) as Himp.
  simpl in Himp.
  eapply ND_ImpE; [eapply ND_ImpE; [exact Himp | exact Heq] | exact Hsub].
Qed.

Lemma n1_sub_rewrite_r G Delta x y y' :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  muIPV_nd G Delta (FmEq TyN1 y y') ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x y) ->
  has_type G x TyN1 -> has_type G y TyN1 -> has_type G y' TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x y').
Proof.
  intros Hwf Hctx Heq Hsub Hx Hy Hy'.
  pose proof (nd_inst3 TyN1 TyN1 TyN1 G Delta x y y' _ Hwf Hctx Hx Hy Hy' n1_sub_rewrite_r_prv) as Himp.
  simpl in Himp.
  eapply ND_ImpE; [eapply ND_ImpE; [exact Himp | exact Heq] | exact Hsub].
Qed.

(* Congruence helpers *)

Lemma cong_Succ_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1))
           (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [prove_ty |].
  eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf _ _ TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0) (TmVar 1));
    [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]].
Qed.

Lemma nd_cong_Succ G Delta a b :
  Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 a b) ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc a) (TmSucc b)).
Proof.
  intros Hwf Ha Hb Heq.
  pose proof (nd_inst2 TyN1 TyN1 G Delta a b _ Hwf (has_type_wf_ctx _ _ _ Ha) Ha Hb cong_Succ_prv) as Himp.
  simpl in Himp. eapply ND_ImpE; [exact Himp | exact Heq].
Qed.

Lemma cong_Norm_tree_prv :
  muIPV_prv [TyPureTree; TyPureTree]
    (FmImp (FmEq TyPureTree (TmVar 0) (TmVar 1))
           (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [prove_ty |].
  eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf _ _ TyPureTree TyN1 (TmNorm (TmVar 0)) (TmVar 0) (TmVar 1));
    [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]].
Qed.

Lemma nd_cong_Norm_tree G Delta a b :
  Forall (wf_fm G) Delta ->
  has_type G a TyPureTree -> has_type G b TyPureTree ->
  muIPV_nd G Delta (FmEq TyPureTree a b) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm a) (TmNorm b)).
Proof.
  intros Hwf Ha Hb Heq.
  pose proof (nd_inst2 TyPureTree TyPureTree G Delta a b _ Hwf (has_type_wf_ctx _ _ _ Ha) Ha Hb cong_Norm_tree_prv) as Himp.
  simpl in Himp. eapply ND_ImpE; [exact Himp | exact Heq].
Qed.

Lemma cong_Norm_n1_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1))
           (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [prove_ty |].
  eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf _ _ TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 0) (TmVar 1));
    [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]].
Qed.

Lemma nd_cong_Norm_n1 G Delta a b :
  Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 a b) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm a) (TmNorm b)).
Proof.
  intros Hwf Ha Hb Heq.
  pose proof (nd_inst2 TyN1 TyN1 G Delta a b _ Hwf (has_type_wf_ctx _ _ _ Ha) Ha Hb cong_Norm_n1_prv) as Himp.
  simpl in Himp. eapply ND_ImpE; [exact Himp | exact Heq].
Qed.

Lemma cong_Inl_tree_prv :
  muIPV_prv [TyOne; TyOne]
    (FmImp (FmEq TyOne (TmVar 0) (TmVar 1))
           (FmEq (TySum TyOne (TyProd TyPureTree TyPureTree))
                 (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))
                 (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 1)))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [prove_ty |].
  eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf _ _ TyOne (TySum TyOne (TyProd TyPureTree TyPureTree))
            (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0)) (TmVar 0) (TmVar 1));
    [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]].
Qed.

Lemma nd_cong_Inl_tree G Delta a b :
  Forall (wf_fm G) Delta ->
  has_type G a TyOne -> has_type G b TyOne ->
  muIPV_nd G Delta (FmEq TyOne a b) ->
  muIPV_nd G Delta (FmEq (TySum TyOne (TyProd TyPureTree TyPureTree))
                         (TmInl TyOne (TyProd TyPureTree TyPureTree) a)
                         (TmInl TyOne (TyProd TyPureTree TyPureTree) b)).
Proof.
  intros Hwf Ha Hb Heq.
  pose proof (nd_inst2 TyOne TyOne G Delta a b _ Hwf (has_type_wf_ctx _ _ _ Ha) Ha Hb cong_Inl_tree_prv) as Himp.
  simpl in Himp. eapply ND_ImpE; [exact Himp | exact Heq].
Qed.

Lemma cong_Inl_n1_prv :
  muIPV_prv [TyOne; TyOne]
    (FmImp (FmEq TyOne (TmVar 0) (TmVar 1))
           (FmEq (TySum TyOne (TyProd TyN1 TyN1))
                 (TmInl TyOne (TyProd TyN1 TyN1) (TmVar 0))
                 (TmInl TyOne (TyProd TyN1 TyN1) (TmVar 1)))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [prove_ty |].
  eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf _ _ TyOne (TySum TyOne (TyProd TyN1 TyN1))
            (TmInl TyOne (TyProd TyN1 TyN1) (TmVar 0)) (TmVar 0) (TmVar 1));
    [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]].
Qed.

Lemma nd_cong_Inl_n1 G Delta a b :
  Forall (wf_fm G) Delta ->
  has_type G a TyOne -> has_type G b TyOne ->
  muIPV_nd G Delta (FmEq TyOne a b) ->
  muIPV_nd G Delta (FmEq (TySum TyOne (TyProd TyN1 TyN1))
                         (TmInl TyOne (TyProd TyN1 TyN1) a)
                         (TmInl TyOne (TyProd TyN1 TyN1) b)).
Proof.
  intros Hwf Ha Hb Heq.
  pose proof (nd_inst2 TyOne TyOne G Delta a b _ Hwf (has_type_wf_ctx _ _ _ Ha) Ha Hb cong_Inl_n1_prv) as Himp.
  simpl in Himp. eapply ND_ImpE; [exact Himp | exact Heq].
Qed.

Lemma cong_Inr_tree_prv :
  muIPV_prv [TyProd TyPureTree TyPureTree; TyProd TyPureTree TyPureTree]
    (FmImp (FmEq (TyProd TyPureTree TyPureTree) (TmVar 0) (TmVar 1))
           (FmEq (TySum TyOne (TyProd TyPureTree TyPureTree))
                 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))
                 (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 1)))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [prove_ty |].
  eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf _ _ (TyProd TyPureTree TyPureTree) (TySum TyOne (TyProd TyPureTree TyPureTree))
            (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 0)) (TmVar 0) (TmVar 1));
    [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]].
Qed.

Lemma nd_cong_Inr_tree G Delta a b :
  Forall (wf_fm G) Delta ->
  has_type G a (TyProd TyPureTree TyPureTree) -> has_type G b (TyProd TyPureTree TyPureTree) ->
  muIPV_nd G Delta (FmEq (TyProd TyPureTree TyPureTree) a b) ->
  muIPV_nd G Delta (FmEq (TySum TyOne (TyProd TyPureTree TyPureTree))
                         (TmInr TyOne (TyProd TyPureTree TyPureTree) a)
                         (TmInr TyOne (TyProd TyPureTree TyPureTree) b)).
Proof.
  intros Hwf Ha Hb Heq.
  pose proof (nd_inst2 (TyProd TyPureTree TyPureTree) (TyProd TyPureTree TyPureTree) G Delta a b _ Hwf (has_type_wf_ctx _ _ _ Ha) Ha Hb cong_Inr_tree_prv) as Himp.
  simpl in Himp. eapply ND_ImpE; [exact Himp | exact Heq].
Qed.

Lemma cong_Inr_n1_prv :
  muIPV_prv [TyProd TyN1 TyN1; TyProd TyN1 TyN1]
    (FmImp (FmEq (TyProd TyN1 TyN1) (TmVar 0) (TmVar 1))
           (FmEq (TySum TyOne (TyProd TyN1 TyN1))
                 (TmInr TyOne (TyProd TyN1 TyN1) (TmVar 0))
                 (TmInr TyOne (TyProd TyN1 TyN1) (TmVar 1)))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [prove_ty |].
  eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf _ _ (TyProd TyN1 TyN1) (TySum TyOne (TyProd TyN1 TyN1))
            (TmInr TyOne (TyProd TyN1 TyN1) (TmVar 0)) (TmVar 0) (TmVar 1));
    [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]].
Qed.

Lemma nd_cong_Inr_n1 G Delta a b :
  Forall (wf_fm G) Delta ->
  has_type G a (TyProd TyN1 TyN1) -> has_type G b (TyProd TyN1 TyN1) ->
  muIPV_nd G Delta (FmEq (TyProd TyN1 TyN1) a b) ->
  muIPV_nd G Delta (FmEq (TySum TyOne (TyProd TyN1 TyN1))
                         (TmInr TyOne (TyProd TyN1 TyN1) a)
                         (TmInr TyOne (TyProd TyN1 TyN1) b)).
Proof.
  intros Hwf Ha Hb Heq.
  pose proof (nd_inst2 (TyProd TyN1 TyN1) (TyProd TyN1 TyN1) G Delta a b _ Hwf (has_type_wf_ctx _ _ _ Ha) Ha Hb cong_Inr_n1_prv) as Himp.
  simpl in Himp. eapply ND_ImpE; [exact Himp | exact Heq].
Qed.

Lemma cong_Pair_tree_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree; TyPureTree]
    (FmImp (FmEq TyPureTree (TmVar 0) (TmVar 1))
           (FmImp (FmEq TyPureTree (TmVar 2) (TmVar 3))
                  (FmEq (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 2)) (TmPair (TmVar 1) (TmVar 3))))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [prove_ty |].
  apply ND_ImpI; [prove_ty |].
  eapply ipv_eq_trans.
  - eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf [TyPureTree; TyPureTree; TyPureTree; TyPureTree] _ TyPureTree (TyProd TyPureTree TyPureTree)
              (TmPair (TmVar 0) (TmVar 3)) (TmVar 0) (TmVar 1));
      [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | right; left; reflexivity]].
  - eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf [TyPureTree; TyPureTree; TyPureTree; TyPureTree] _ TyPureTree (TyProd TyPureTree TyPureTree)
              (TmPair (TmVar 2) (TmVar 0)) (TmVar 2) (TmVar 3));
      [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]].
Qed.

Lemma nd_cong_Pair_tree G Delta a a' b b' :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  has_type G a TyPureTree -> has_type G a' TyPureTree ->
  has_type G b TyPureTree -> has_type G b' TyPureTree ->
  muIPV_nd G Delta (FmEq TyPureTree a a') ->
  muIPV_nd G Delta (FmEq TyPureTree b b') ->
  muIPV_nd G Delta (FmEq (TyProd TyPureTree TyPureTree) (TmPair a b) (TmPair a' b')).
Proof.
  intros Hwf Hctx Ha Ha' Hb Hb' Heqa Heqb.
  assert (Hprv : muIPV_nd G Delta
    (fm_subst (scons a (scons a' (scons b (scons b' TmVar))))
      (FmImp (FmEq TyPureTree (TmVar 0) (TmVar 1))
             (FmImp (FmEq TyPureTree (TmVar 2) (TmVar 3))
                    (FmEq (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 2)) (TmPair (TmVar 1) (TmVar 3))))))).
  { eapply nd_inst; [exact Hwf | exact Hctx | | exact cong_Pair_tree_prv].
    intros [|[|[|[|x]]]] ty0 Hnth; simpl in Hnth;
      [inversion Hnth; subst; exact Ha | inversion Hnth; subst; exact Ha' |
       inversion Hnth; subst; exact Hb | inversion Hnth; subst; exact Hb' | destruct x; discriminate]. }
  simpl in Hprv.
  eapply ND_ImpE; [eapply ND_ImpE; [exact Hprv | exact Heqa] | exact Heqb].
Qed.

Lemma cong_Pair_n1_prv :
  muIPV_prv [TyN1; TyN1; TyN1; TyN1]
    (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1))
           (FmImp (FmEq TyN1 (TmVar 2) (TmVar 3))
                  (FmEq (TyProd TyN1 TyN1) (TmPair (TmVar 0) (TmVar 2)) (TmPair (TmVar 1) (TmVar 3))))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [prove_ty |].
  apply ND_ImpI; [prove_ty |].
  eapply ipv_eq_trans.
  - eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf [TyN1; TyN1; TyN1; TyN1] _ TyN1 (TyProd TyN1 TyN1)
              (TmPair (TmVar 0) (TmVar 3)) (TmVar 0) (TmVar 1));
      [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | right; left; reflexivity]].
  - eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf [TyN1; TyN1; TyN1; TyN1] _ TyN1 (TyProd TyN1 TyN1)
              (TmPair (TmVar 2) (TmVar 0)) (TmVar 2) (TmVar 3));
      [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]].
Qed.

Lemma nd_cong_Pair_n1 G Delta a a' b b' :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  has_type G a TyN1 -> has_type G a' TyN1 ->
  has_type G b TyN1 -> has_type G b' TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 a a') ->
  muIPV_nd G Delta (FmEq TyN1 b b') ->
  muIPV_nd G Delta (FmEq (TyProd TyN1 TyN1) (TmPair a b) (TmPair a' b')).
Proof.
  intros Hwf Hctx Ha Ha' Hb Hb' Heqa Heqb.
  assert (Hprv : muIPV_nd G Delta
    (fm_subst (scons a (scons a' (scons b (scons b' TmVar))))
      (FmImp (FmEq TyN1 (TmVar 0) (TmVar 1))
             (FmImp (FmEq TyN1 (TmVar 2) (TmVar 3))
                    (FmEq (TyProd TyN1 TyN1) (TmPair (TmVar 0) (TmVar 2)) (TmPair (TmVar 1) (TmVar 3))))))).
  { eapply nd_inst; [exact Hwf | exact Hctx | | exact cong_Pair_n1_prv].
    intros [|[|[|[|x]]]] ty0 Hnth; simpl in Hnth;
      [inversion Hnth; subst; exact Ha | inversion Hnth; subst; exact Ha' |
       inversion Hnth; subst; exact Hb | inversion Hnth; subst; exact Hb' | destruct x; discriminate]. }
  simpl in Hprv.
  eapply ND_ImpE; [eapply ND_ImpE; [exact Hprv | exact Heqa] | exact Heqb].
Qed.

Lemma cong_Node_l_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree]
    (FmImp (FmEq TyPureTree (TmVar 0) (TmVar 1))
           (FmEq TyPureTree (TmNode (TmVar 0) (TmVar 2)) (TmNode (TmVar 1) (TmVar 2)))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [prove_ty |].
  eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf _ _ TyPureTree TyPureTree
            (TmNode (TmVar 0) (TmVar 3)) (TmVar 0) (TmVar 1));
    [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]].
Qed.

Lemma nd_cong_Node_l G Delta l l' r :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  has_type G l TyPureTree -> has_type G l' TyPureTree -> has_type G r TyPureTree ->
  muIPV_nd G Delta (FmEq TyPureTree l l') ->
  muIPV_nd G Delta (FmEq TyPureTree (TmNode l r) (TmNode l' r)).
Proof.
  intros Hwf Hctx Hl Hl' Hr Heq.
  pose proof (nd_inst3 TyPureTree TyPureTree TyPureTree G Delta l l' r _ Hwf Hctx Hl Hl' Hr cong_Node_l_prv) as Himp.
  simpl in Himp. eapply ND_ImpE; [exact Himp | exact Heq].
Qed.

Lemma cong_prune_right_prv :
  muIPV_prv [TyPureTree; TyPureTree]
    (FmImp (FmEq TyPureTree (TmVar 0) (TmVar 1))
           (FmEq TyPureTree (prune_right (TmVar 0)) (prune_right (TmVar 1)))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [prove_ty |].
  eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf _ _ TyPureTree TyPureTree (prune_right (TmVar 0)) (TmVar 0) (TmVar 1));
    [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]].
Qed.

Lemma nd_cong_prune_right G Delta a b :
  Forall (wf_fm G) Delta ->
  has_type G a TyPureTree -> has_type G b TyPureTree ->
  muIPV_nd G Delta (FmEq TyPureTree a b) ->
  muIPV_nd G Delta (FmEq TyPureTree (prune_right a) (prune_right b)).
Proof.
  intros Hwf Ha Hb Heq.
  pose proof (nd_inst2 TyPureTree TyPureTree G Delta a b _ Hwf (has_type_wf_ctx _ _ _ Ha) Ha Hb cong_prune_right_prv) as Himp.
  simpl in Himp. eapply ND_ImpE; [exact Himp | exact Heq].
Qed.

Lemma cong_left_depth_prv :
  muIPV_prv [TyPureTree; TyPureTree]
    (FmImp (FmEq TyPureTree (TmVar 0) (TmVar 1))
           (FmEq TyN1 (left_depth (TmVar 0)) (left_depth (TmVar 1)))).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [prove_ty |].
  eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf _ _ TyPureTree TyN1 (left_depth (TmVar 0)) (TmVar 0) (TmVar 1));
    [prove_ty | prove_ty | prove_ty | apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]].
Qed.

Lemma nd_cong_left_depth G Delta a b :
  Forall (wf_fm G) Delta ->
  has_type G a TyPureTree -> has_type G b TyPureTree ->
  muIPV_nd G Delta (FmEq TyPureTree a b) ->
  muIPV_nd G Delta (FmEq TyN1 (left_depth a) (left_depth b)).
Proof.
  intros Hwf Ha Hb Heq.
  pose proof (nd_inst2 TyPureTree TyPureTree G Delta a b _ Hwf (has_type_wf_ctx _ _ _ Ha) Ha Hb cong_left_depth_prv) as Himp.
  simpl in Himp. eapply ND_ImpE; [exact Himp | exact Heq].
Qed.

(* N1 arithmetic helpers *)

Lemma nd_le_add_r G Delta a b :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  has_type G a TyN1 -> has_type G b TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a (TmAdd a b)).
Proof.
  intros Hwf Hctx Ha Hb.
  pose proof (nd_inst2 TyN1 TyN1 G Delta a b _ Hwf Hctx Ha Hb le_add_r_prv) as H.
  simpl in H. exact H.
Qed.

Lemma nd_add_le_mono_l G Delta c a b :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  has_type G c TyN1 -> has_type G a TyN1 -> has_type G b TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd c a) (TmAdd c b)).
Proof.
  intros Hwf Hctx Hc Ha Hb Hle.
  pose proof (nd_inst3 TyN1 TyN1 TyN1 G Delta c a b _ Hwf Hctx Hc Ha Hb add_le_mono_l_prv) as Himp.
  simpl in Himp. eapply ND_ImpE; [exact Himp | exact Hle].
Qed.

Lemma nd_add_le_mono_r G Delta a b c :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  has_type G a TyN1 -> has_type G b TyN1 -> has_type G c TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd a c) (TmAdd b c)).
Proof.
  intros Hwf Hctx Ha Hb Hc Hle.
  pose proof (nd_inst3 TyN1 TyN1 TyN1 G Delta a b c _ Hwf Hctx Ha Hb Hc add_le_mono_r_prv) as Himp.
  simpl in Himp. eapply ND_ImpE; [exact Himp | exact Hle].
Qed.

Lemma nd_add_le_mono G Delta a1 b1 a2 b2 :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  has_type G a1 TyN1 -> has_type G b1 TyN1 ->
  has_type G a2 TyN1 -> has_type G b2 TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a1 b1) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a2 b2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd a1 a2) (TmAdd b1 b2)).
Proof.
  intros Hwf Hctx Ha1 Hb1 Ha2 Hb2 H1 H2.
  eapply nd_sub_trans;
    [ exact Hwf
    | exact (nd_add_le_mono_r G Delta a1 b1 a2 Hwf Hctx Ha1 Hb1 Ha2 H1)
    | exact (nd_add_le_mono_l G Delta b1 a2 b2 Hwf Hctx Hb1 Ha2 Hb2 H2)
    | prove_ty | prove_ty | prove_ty ].
Qed.

Lemma nd_succ_le_mono G Delta a b :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  has_type G a TyN1 -> has_type G b TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc a) (TmSucc b)).
Proof.
  intros Hwf Hctx Ha Hb Hle.
  assert (Hadd_le : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmAdd (TmSucc TmZeroN1) a) (TmAdd (TmSucc TmZeroN1) b))).
  { eapply nd_add_le_mono_l; [exact Hwf | exact Hctx | prove_ty | exact Ha | exact Hb | exact Hle]. }
  assert (Heq_a : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) a) (TmSucc a))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact Hwf |]. apply Ax_N1_AddSucc; [prove_ty | exact Ha].
    - apply nd_cong_Succ; [exact Hwf | prove_ty | exact Ha |].
      apply ND_Ax; [exact Hwf |]. apply Ax_N1_AddZero; exact Ha. }
  assert (Heq_b : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) b) (TmSucc b))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact Hwf |]. apply Ax_N1_AddSucc; [prove_ty | exact Hb].
    - apply nd_cong_Succ; [exact Hwf | prove_ty | exact Hb |].
      apply ND_Ax; [exact Hwf |]. apply Ax_N1_AddZero; exact Hb. }
  eapply n1_sub_rewrite_l;
    [ exact Hwf
    | exact Hctx
    | exact Heq_a
    | eapply n1_sub_rewrite_r; [exact Hwf | exact Hctx | exact Heq_b | exact Hadd_le | prove_ty | prove_ty | prove_ty]
    | prove_ty
    | prove_ty
    | prove_ty ].
Qed.

(* Norm equations and PureTree substructure facts *)

Lemma norm_leaf_eq G Delta :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm TmLeaf) (TmSucc (TmSucc (TmSucc TmZeroN1)))).
Proof.
  intros Hwf Hctx.
  eapply ipv_eq_trans.
  - apply ND_Ax; [exact Hwf |]. apply Ax_N2_In; [reflexivity | prove_ty].
  - apply nd_cong_Succ; [exact Hwf | prove_ty | prove_ty |].
    eapply ipv_eq_trans.
    + apply ND_Ax; [exact Hwf |]. apply Ax_N2_Inl; [reflexivity | prove_ty].
    + apply nd_cong_Succ; [exact Hwf | prove_ty | prove_ty |].
      apply ND_Ax; [exact Hwf |]. apply Ax_N2_Unit; exact Hctx.
Qed.

Lemma norm_zeron1_eq G Delta :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm TmZeroN1) (TmSucc (TmSucc (TmSucc TmZeroN1)))).
Proof.
  intros Hwf Hctx.
  eapply ipv_eq_trans.
  - apply ND_Ax; [exact Hwf |]. apply Ax_N2_In; [reflexivity | prove_ty].
  - apply nd_cong_Succ; [exact Hwf | prove_ty | prove_ty |].
    eapply ipv_eq_trans.
    + apply ND_Ax; [exact Hwf |]. apply Ax_N2_Inl; [reflexivity | prove_ty].
    + apply nd_cong_Succ; [exact Hwf | prove_ty | prove_ty |].
      apply ND_Ax; [exact Hwf |]. apply Ax_N2_Unit; exact Hctx.
Qed.

Lemma norm_succ_eq G Delta x :
  Forall (wf_fm G) Delta -> has_type G x TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmSucc x)) (TmSucc (TmSucc (TmNorm x)))).
Proof.
  intros Hwf Hx.
  assert (Hctx : wf_ctx G = true) by (eapply has_type_wf_ctx; exact Hx).
  eapply ipv_eq_trans.
  - apply ND_Ax; [exact Hwf |]. apply Ax_N2_In; [reflexivity | prove_ty].
  - apply nd_cong_Succ; [exact Hwf | prove_ty | prove_ty |].
    apply ND_Ax; [exact Hwf |]. apply Ax_N2_Inr; [reflexivity | exact Hx].
Qed.

Lemma norm_node_eq G Delta l r :
  Forall (wf_fm G) Delta -> has_type G l TyPureTree -> has_type G r TyPureTree ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmNode l r)) (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm l) (TmNorm r)))))).
Proof.
  intros Hwf Hl Hr.
  assert (Hctx : wf_ctx G = true) by (eapply has_type_wf_ctx; exact Hl).
  eapply ipv_eq_trans.
  - apply ND_Ax; [exact Hwf |]. apply Ax_N2_In; [reflexivity | prove_ty].
  - apply nd_cong_Succ; [exact Hwf | prove_ty | prove_ty |].
    eapply ipv_eq_trans.
    + apply ND_Ax; [exact Hwf |]. apply Ax_N2_Inr; [reflexivity | prove_ty].
    + apply nd_cong_Succ; [exact Hwf | prove_ty | prove_ty |].
      apply ND_Ax; [exact Hwf |]. apply Ax_N2_Pair; assumption.
Qed.

Lemma tree_sub_node_l G Delta l r :
  Forall (wf_fm G) Delta -> has_type G l TyPureTree -> has_type G r TyPureTree ->
  muIPV_nd G Delta (FmSub TyPureTree TyPureTree l (TmNode l r)).
Proof.
  intros Hwf Hl Hr.
  assert (Hctx : wf_ctx G = true) by (eapply has_type_wf_ctx; exact Hl).
  eapply nd_iff_r.
  - apply ND_Ax; [exact Hwf |]. apply Ax_S4; [reflexivity | exact Hl | prove_ty].
  - apply ND_OrI2; [prove_ty |].
    eapply nd_iff_r.
    + apply ND_Ax; [exact Hwf |]. apply Ax_S3_R; [reflexivity | exact Hl | prove_ty].
    + apply ND_OrI2; [prove_ty |].
      eapply nd_iff_r.
      * apply ND_Ax; [exact Hwf |]. apply Ax_S2; [exact Hl | exact Hl | exact Hr].
      * apply ND_OrI1; [prove_ty |].
        apply ND_OrI2; [prove_ty |].
        apply sub_refl_nd; [reflexivity | exact Hwf | exact Hl].
Qed.

Lemma leaf_sub_tree_prv :
  muIPV_prv [TyPureTree] (FmSub TyPureTree TyPureTree TmLeaf (TmVar 0)).
Proof.
  apply ipv_to_prv.
  pose proof (lemma_3_8_c_tree_ind [] (FmSub TyPureTree TyPureTree TmLeaf (TmVar 0))) as Hind.
  assert (Hforall : muIPV_nd [] [] (FmForall TyPureTree (FmSub TyPureTree TyPureTree TmLeaf (TmVar 0)))).
  { eapply ND_ImpE.
    - apply prv_to_ipv; [constructor |]. apply Hind; prove_ty.
    - apply ND_AndI.
      + simpl. apply sub_refl_nd; [reflexivity | constructor | prove_ty].
      + unfold tree_ind_step_fm; simpl.
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ImpI; [prove_ty |].
        eapply nd_sub_trans; [prove_ty | (eapply ND_AndE1; apply ND_Hyp; [reflexivity | prove_ty | left; reflexivity]) | (apply tree_sub_node_l; prove_ty) | prove_ty | prove_ty | prove_ty]. }
  assert (Hforall1 : muIPV_nd [TyPureTree] [] (FmForall TyPureTree (FmSub TyPureTree TyPureTree TmLeaf (TmVar 0)))).
  { change [] with (map (fm_subst TmVar) []).
    eapply (nd_subst Intuitionistic _ ipv_ax_wf [] [TyPureTree] TmVar [] _ Hforall);
      [reflexivity | intros [|x] a Hnth; simpl in Hnth; [discriminate | destruct x; discriminate]]. }
  change (muIPV_nd [TyPureTree] [] (fm_subst0 (TmVar 0) (FmSub TyPureTree TyPureTree TmLeaf (TmVar 0)))).
  eapply ND_ForallE; [prove_ty | exact Hforall1].
Qed.

Lemma forall_tree_to_ctx (G : ctx) (phi body psi : fm) :
  wf_ctx (TyPureTree :: G) = true ->
  muIPV_nd G [] (FmForall TyPureTree phi) ->
  fm_subst (fun n => TmVar (S n)) (FmForall TyPureTree phi) = FmForall TyPureTree body ->
  fm_subst0 (TmVar 0) body = psi ->
  muIPV_nd (TyPureTree :: G) [] psi.
Proof.
  intros Hctx Hfor Heq1 Heq2.
  assert (Hshifted : muIPV_nd (TyPureTree :: G) [] (fm_subst (fun n => TmVar (S n)) (FmForall TyPureTree phi))).
  { change [] with (map (fm_subst (fun n => TmVar (S n))) []).
    eapply (nd_subst Intuitionistic _ ipv_ax_wf G (TyPureTree :: G) (fun n => TmVar (S n)) [] _ Hfor);
      [exact Hctx | intros x a Hnth; eapply T_Var; [exact Hctx | exact Hnth]]. }
  rewrite Heq1 in Hshifted.
  subst psi.
  eapply ND_ForallE; [prove_ty | exact Hshifted].
Qed.

(* ========================================================= *)
(* Part 1: prune_right_b and prune_right_leaf / node         *)
(* ========================================================= *)

Lemma prune_right_b_leaf_prv :
  muIPV_prv [TyPureTree]
    (FmImp (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0)))
           (FmEq TyPureTree (prune_right_b TmLeaf (TmVar 0)) TmLeaf)).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [prove_ty |].
  set (B := TmVar 0).
  set (Delta := [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B)]).
  set (vleaf := TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit).
  set (cand := iter_step_cand FPureTree TyPureTree vleaf prune_right_step B).
  set (iter_br := TmIter FPureTree TyPureTree (TmVar 0) (tm_ren (up_ren S) prune_right_step) (tm_shift B)).
  assert (Hwf : Forall (wf_fm [TyPureTree]) Delta) by prove_ty.
  assert (Hmap1 : muIPV_nd [TyPureTree] Delta (FmEq TyOne (TmMap TyOne TmUnit [iter_br]) TmUnit)).
  { apply ND_Ax; [exact Hwf |].
    eapply (Ax_D5_One Intuitionistic [TyPureTree] [TyPureTree] [TyPureTree] [iter_br]); prove_ty. }
  assert (Hmap2 : muIPV_nd [TyPureTree] Delta (FmEq (unfold_mu FPureTree) (TmMap FPureTree vleaf [iter_br]) vleaf)).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact Hwf |].
      eapply (Ax_D5_SumL Intuitionistic [TyPureTree] TyOne (TyProd (TyVar 0) (TyVar 0))
                [TyPureTree] [TyPureTree] [iter_br] TmUnit); prove_ty.
    - apply nd_cong_Inl_tree; [exact Hwf | prove_ty | prove_ty | exact Hmap1]. }
  assert (Hcand : muIPV_nd [TyPureTree] Delta (FmEq TyPureTree cand TmLeaf)).
  { eapply ipv_eq_trans.
    - eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf [TyPureTree] Delta (unfold_mu FPureTree) TyPureTree
                prune_right_step (TmMap FPureTree vleaf [iter_br]) vleaf);
        [prove_ty | prove_ty | prove_ty | exact Hmap2].
    - unfold prune_right_step; simpl.
      apply ND_Ax; [exact Hwf |].
      eapply (Ax_D3_BetaL Intuitionistic [TyPureTree] TyOne (TyProd TyPureTree TyPureTree) TyPureTree TmUnit
                TmLeaf (TmNode (TmFst (TmVar 0)) TmLeaf)); prove_ty. }
  assert (Hguard : muIPV_nd [TyPureTree] Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm B))).
  { eapply n1_sub_rewrite_l;
      [ exact Hwf
      | reflexivity
      | (apply nd_cong_Norm_tree; [exact Hwf | | | apply nd_sym; [ | | exact Hcand]; prove_ty]; prove_ty)
      | (apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity])
      | prove_ty
      | prove_ty
      | prove_ty ]. }
  eapply ipv_eq_trans; [| exact Hcand].
  eapply ND_ImpE; [| exact Hguard].
  apply ND_Ax; [exact Hwf |].
  eapply (Ax_I1 Intuitionistic [TyPureTree] FPureTree TyPureTree TyPureTree vleaf prune_right_step B); prove_ty.
Qed.

Lemma prune_right_b_node_cand_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree]
    (FmEq TyPureTree
       (iter_step_cand FPureTree TyPureTree
          (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1)))
          prune_right_step (TmVar 2))
       (TmNode (prune_right_b (TmVar 0) (TmVar 2)) TmLeaf)).
Proof.
  apply ipv_to_prv.
  set (G := [TyPureTree; TyPureTree; TyPureTree]).
  set (l := TmVar 0). set (r := TmVar 1). set (B := TmVar 2).
  set (v := TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair l r)).
  set (iter_br := TmIter FPureTree TyPureTree (TmVar 0) (tm_ren (up_ren S) prune_right_step) (tm_shift B)).
  assert (Hwf : Forall (wf_fm G) []) by constructor.
  assert (Hvar_l : muIPV_nd G [] (FmEq TyPureTree (TmMap (TyVar 0) l [iter_br]) (prune_right_b l B))).
  { assert (Heq_def : tm_subst0 l iter_br = prune_right_b l B).
    { unfold iter_br, prune_right_b, prune_right_step, l, B. simpl. reflexivity. }
    rewrite <- Heq_def.
    apply ND_Ax; [exact Hwf |].
    eapply (Ax_D5_Var Intuitionistic G [TyPureTree] [TyPureTree] [iter_br] 0 TyPureTree TyPureTree iter_br l); prove_ty. }
  assert (Hvar_r : muIPV_nd G [] (FmEq TyPureTree (TmMap (TyVar 0) r [iter_br]) (prune_right_b r B))).
  { assert (Heq_def : tm_subst0 r iter_br = prune_right_b r B).
    { unfold iter_br, prune_right_b, prune_right_step, r, B. simpl. reflexivity. }
    rewrite <- Heq_def.
    apply ND_Ax; [exact Hwf |].
    eapply (Ax_D5_Var Intuitionistic G [TyPureTree] [TyPureTree] [iter_br] 0 TyPureTree TyPureTree iter_br r); prove_ty. }
  assert (Hprod : muIPV_nd G [] (FmEq (TyProd TyPureTree TyPureTree)
                    (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair l r) [iter_br])
                    (TmPair (prune_right_b l B) (prune_right_b r B)))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact Hwf |].
      eapply (Ax_D5_Prod Intuitionistic G (TyVar 0) (TyVar 0) [TyPureTree] [TyPureTree] [iter_br] l r); prove_ty.
    - apply nd_cong_Pair_tree; [exact Hwf | reflexivity | prove_ty | prove_ty | prove_ty | prove_ty | exact Hvar_l | exact Hvar_r]. }
  assert (Hmap : muIPV_nd G [] (FmEq (unfold_mu FPureTree)
                   (TmMap FPureTree v [iter_br])
                   (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (prune_right_b l B) (prune_right_b r B))))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact Hwf |].
      eapply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (TyVar 0) (TyVar 0)) [TyPureTree] [TyPureTree] [iter_br] (TmPair l r)); prove_ty.
    - apply nd_cong_Inr_tree; [exact Hwf | prove_ty | prove_ty | exact Hprod]. }
  unfold iter_step_cand.
  eapply ipv_eq_trans.
  - eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf G [] (unfold_mu FPureTree) TyPureTree prune_right_step
              (TmMap FPureTree v [iter_br])
              (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (prune_right_b l B) (prune_right_b r B))));
      [prove_ty | prove_ty | prove_ty | exact Hmap].
  - eapply ipv_eq_trans.
    + unfold prune_right_step; simpl.
      apply ND_Ax; [exact Hwf |].
      eapply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyPureTree TyPureTree) TyPureTree
                (TmPair (prune_right_b l B) (prune_right_b r B))
                TmLeaf (TmNode (TmFst (TmVar 0)) TmLeaf)); prove_ty.
    + simpl. apply nd_cong_Node_l; [exact Hwf | reflexivity | prove_ty | prove_ty | prove_ty |].
      apply ND_Ax; [exact Hwf |].
      apply Ax_D2_Fst; prove_ty.
Qed.

Lemma prune_node_norm_le G Delta l r rec_l :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  has_type G l TyPureTree -> has_type G r TyPureTree -> has_type G rec_l TyPureTree ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm rec_l) (TmNorm l)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNode rec_l TmLeaf)) (TmNorm (TmNode l r))).
Proof.
  intros Hwf Hctx Hl Hr Hrec Hle.
  assert (Hleaf_r : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm r))).
  { apply nd_sub_norm_mono; [exact Hwf | prove_ty | exact Hr |].
    pose proof (nd_inst1 TyPureTree G Delta r _ Hwf Hctx Hr leaf_sub_tree_prv) as Hs.
    simpl in Hs. exact Hs. }
  assert (Hadd : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm rec_l) (TmNorm TmLeaf)) (TmAdd (TmNorm l) (TmNorm r)))).
  { apply nd_add_le_mono; [exact Hwf | exact Hctx | prove_ty | prove_ty | prove_ty | prove_ty | exact Hle | exact Hleaf_r]. }
  assert (Hs3 : muIPV_nd G Delta
    (FmSub TyN1 TyN1
       (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm rec_l) (TmNorm TmLeaf)))))
       (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm l) (TmNorm r))))))).
  { apply nd_succ_le_mono; [exact Hwf | exact Hctx | prove_ty | prove_ty |].
    apply nd_succ_le_mono; [exact Hwf | exact Hctx | prove_ty | prove_ty |].
    apply nd_succ_le_mono; [exact Hwf | exact Hctx | prove_ty | prove_ty | exact Hadd]. }
  eapply n1_sub_rewrite_l;
    [ exact Hwf
    | exact Hctx
    | (apply nd_sym; [ | | apply norm_node_eq; [exact Hwf | exact Hrec | prove_ty]]; prove_ty)
    | (eapply n1_sub_rewrite_r;
         [ exact Hwf
         | exact Hctx
         | (apply nd_sym; [ | | apply norm_node_eq; [exact Hwf | exact Hl | exact Hr]]; prove_ty)
         | exact Hs3
         | prove_ty
         | prove_ty
         | prove_ty ])
    | prove_ty
    | prove_ty
    | prove_ty ].
Qed.

Lemma prune_right_b_node_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (prune_right_b (TmVar 0) (TmVar 2))) (TmNorm (TmVar 0)))
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmNode (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))
                  (FmEq TyPureTree
                     (prune_right_b (TmNode (TmVar 0) (TmVar 1)) (TmVar 2))
                     (TmNode (prune_right_b (TmVar 0) (TmVar 2)) TmLeaf)))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [prove_ty |].
  apply ND_ImpI; [prove_ty |].
  set (G := [TyPureTree; TyPureTree; TyPureTree]).
  set (l := TmVar 0). set (r := TmVar 1). set (B := TmVar 2).
  set (Delta := [FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B);
                 FmSub TyN1 TyN1 (TmNorm (prune_right_b l B)) (TmNorm l)]).
  assert (Hwf : Forall (wf_fm G) Delta) by prove_ty.
  set (v := TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair l r)).
  set (cand := iter_step_cand FPureTree TyPureTree v prune_right_step B).
  assert (Hcand : muIPV_nd G Delta (FmEq TyPureTree cand (TmNode (prune_right_b l B) TmLeaf))).
  { eapply (nd_from_nil Intuitionistic _ ipv_ax_wf G Delta); [exact Hwf |].
    apply prv_to_ipv; [constructor | exact prune_right_b_node_cand_prv]. }
  assert (Hrec_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (prune_right_b l B)) (TmNorm l))).
  { apply ND_Hyp; [reflexivity | exact Hwf | right; left; reflexivity]. }
  assert (Hnode_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNode (prune_right_b l B) TmLeaf)) (TmNorm (TmNode l r)))).
  { apply prune_node_norm_le; [exact Hwf | reflexivity | prove_ty | prove_ty | prove_ty | exact Hrec_le]. }
  assert (HB_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNode (prune_right_b l B) TmLeaf)) (TmNorm B))).
  { eapply nd_sub_trans; [exact Hwf | exact Hnode_le | (apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity]) | prove_ty | prove_ty | prove_ty]. }
  assert (Hguard : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm B))).
  { eapply n1_sub_rewrite_l;
      [ exact Hwf
      | reflexivity
      | (apply nd_cong_Norm_tree; [exact Hwf | | | apply nd_sym; [ | | exact Hcand]; prove_ty]; prove_ty)
      | exact HB_le
      | prove_ty
      | prove_ty
      | prove_ty ]. }
  eapply ipv_eq_trans; [| exact Hcand].
  eapply ND_ImpE; [| exact Hguard].
  apply ND_Ax; [exact Hwf |].
  eapply (Ax_I1 Intuitionistic G FPureTree TyPureTree TyPureTree v prune_right_step B); prove_ty.
Qed.

Lemma prune_right_b_norm_le_prv :
  muIPV_prv [TyPureTree; TyPureTree]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
           (FmSub TyN1 TyN1 (TmNorm (prune_right_b (TmVar 0) (TmVar 1))) (TmNorm (TmVar 0)))).
Proof.
  apply ipv_to_prv.
  set (phi := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                    (FmSub TyN1 TyN1 (TmNorm (prune_right_b (TmVar 0) (TmVar 1))) (TmNorm (TmVar 0)))).
  pose proof (lemma_3_8_c_tree_ind [TyPureTree] phi) as Hind.
  assert (Hfor : muIPV_nd [TyPureTree] [] (FmForall TyPureTree phi)).
  { eapply ND_ImpE.
    - apply prv_to_ipv; [constructor |]. apply Hind; prove_ty.
    - apply ND_AndI.
      + unfold phi; simpl. apply ND_ImpI; [prove_ty |].
        set (Delta0 := [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]).
        assert (Hwf0 : Forall (wf_fm [TyPureTree]) Delta0) by prove_ty.
        assert (Hleaf_eq : muIPV_nd [TyPureTree] Delta0 (FmEq TyPureTree (prune_right_b TmLeaf (TmVar 0)) TmLeaf)).
        { eapply ND_ImpE.
          - eapply (nd_from_nil Intuitionistic _ ipv_ax_wf [TyPureTree] Delta0); [exact Hwf0 |].
            apply prv_to_ipv; [constructor | exact prune_right_b_leaf_prv].
          - apply ND_Hyp; [reflexivity | exact Hwf0 | left; reflexivity]. }
        eapply n1_sub_rewrite_l;
          [ exact Hwf0
          | reflexivity
          | (apply nd_cong_Norm_tree; [exact Hwf0 | | | apply nd_sym; [ | | exact Hleaf_eq]; prove_ty]; prove_ty)
          | (apply sub_refl_nd; [reflexivity | exact Hwf0 | prove_ty])
          | prove_ty
          | prove_ty
          | prove_ty ].
      + unfold tree_ind_step_fm, phi; simpl.
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ImpI; [prove_ty |].
        apply ND_ImpI; [prove_ty |].
        set (G := [TyPureTree; TyPureTree; TyPureTree]).
        set (r := TmVar 0). set (l := TmVar 1). set (B := TmVar 2).
        set (IH_pair := FmAnd
          (FmImp (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B))
                 (FmSub TyN1 TyN1 (TmNorm (prune_right_b l B)) (TmNorm l)))
          (FmImp (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B))
                 (FmSub TyN1 TyN1 (TmNorm (prune_right_b r B)) (TmNorm r)))).
        set (Delta := [FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B); IH_pair]).
        assert (Hwf : Forall (wf_fm G) Delta) by prove_ty.
        assert (Hl_sub_node : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm l) (TmNorm (TmNode l r)))).
        { apply nd_sub_norm_mono; [exact Hwf | prove_ty | prove_ty |].
          apply tree_sub_node_l; prove_ty. }
        assert (Hl_le_B : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B))).
        { eapply nd_sub_trans; [exact Hwf | exact Hl_sub_node | (apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity]) | prove_ty | prove_ty | prove_ty]. }
        assert (Hrec_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (prune_right_b l B)) (TmNorm l))).
        { eapply ND_ImpE; [| exact Hl_le_B].
          eapply ND_AndE1. apply ND_Hyp; [reflexivity | exact Hwf | right; left; reflexivity]. }
        assert (Hstep_eq : muIPV_nd G Delta (FmEq TyPureTree (prune_right_b (TmNode l r) B) (TmNode (prune_right_b l B) TmLeaf))).
        { pose proof (nd_inst3 TyPureTree TyPureTree TyPureTree G Delta l r B _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) ltac:(prove_ty) prune_right_b_node_prv) as Hinst.
          simpl in Hinst.
          eapply ND_ImpE; [eapply ND_ImpE; [exact Hinst | exact Hrec_le] |].
          apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity]. }
        eapply n1_sub_rewrite_l;
          [ exact Hwf
          | reflexivity
          | (apply nd_cong_Norm_tree; [exact Hwf | | | apply nd_sym; [ | | exact Hstep_eq]; prove_ty]; prove_ty)
          | (apply prune_node_norm_le; [exact Hwf | reflexivity | prove_ty | prove_ty | prove_ty | exact Hrec_le])
          | prove_ty
          | prove_ty
          | prove_ty ]. }
  eapply forall_tree_to_ctx; [reflexivity | exact Hfor | reflexivity | reflexivity].
Qed.

Lemma prune_right_b_indep_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))
                  (FmEq TyPureTree (prune_right_b (TmVar 0) (TmVar 1)) (prune_right_b (TmVar 0) (TmVar 2))))).
Proof.
  apply ipv_to_prv.
  set (phi := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))
                           (FmEq TyPureTree (prune_right_b (TmVar 0) (TmVar 1)) (prune_right_b (TmVar 0) (TmVar 2))))).
  pose proof (lemma_3_8_c_tree_ind [TyPureTree; TyPureTree] phi) as Hind.
  assert (Hfor : muIPV_nd [TyPureTree; TyPureTree] [] (FmForall TyPureTree phi)).
  { eapply ND_ImpE.
    - apply prv_to_ipv; [constructor |]. apply Hind; prove_ty.
    - apply ND_AndI.
      + unfold phi; simpl.
        apply ND_ImpI; [prove_ty |]. apply ND_ImpI; [prove_ty |].
        set (G0 := [TyPureTree; TyPureTree]).
        set (B1 := TmVar 0). set (B2 := TmVar 1).
        set (Delta0 := [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B2);
                        FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B1)]).
        assert (Hwf0 : Forall (wf_fm G0) Delta0) by prove_ty.
        assert (H1 : muIPV_nd G0 Delta0 (FmEq TyPureTree (prune_right_b TmLeaf B1) TmLeaf)).
        { pose proof (nd_inst1 TyPureTree G0 Delta0 B1 _ Hwf0 reflexivity ltac:(prove_ty) prune_right_b_leaf_prv) as Hinst.
          simpl in Hinst. eapply ND_ImpE; [exact Hinst |].
          apply ND_Hyp; [reflexivity | exact Hwf0 | right; left; reflexivity]. }
        assert (H2 : muIPV_nd G0 Delta0 (FmEq TyPureTree (prune_right_b TmLeaf B2) TmLeaf)).
        { pose proof (nd_inst1 TyPureTree G0 Delta0 B2 _ Hwf0 reflexivity ltac:(prove_ty) prune_right_b_leaf_prv) as Hinst.
          simpl in Hinst. eapply ND_ImpE; [exact Hinst |].
          apply ND_Hyp; [reflexivity | exact Hwf0 | left; reflexivity]. }
        eapply ipv_eq_trans; [exact H1 |]. apply nd_sym; [prove_ty | prove_ty | exact H2].
      + unfold tree_ind_step_fm, phi; simpl.
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ImpI; [prove_ty |]. apply ND_ImpI; [prove_ty |]. apply ND_ImpI; [prove_ty |].
        set (G := [TyPureTree; TyPureTree; TyPureTree; TyPureTree]).
        set (r := TmVar 0). set (l := TmVar 1). set (B1 := TmVar 2). set (B2 := TmVar 3).
        set (IH_l := FmImp (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B1))
                           (FmImp (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B2))
                                  (FmEq TyPureTree (prune_right_b l B1) (prune_right_b l B2)))).
        set (IH_r := FmImp (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B1))
                           (FmImp (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B2))
                                  (FmEq TyPureTree (prune_right_b r B1) (prune_right_b r B2)))).
        set (Delta := [FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B2);
                       FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B1);
                       FmAnd IH_l IH_r]).
        assert (Hwf : Forall (wf_fm G) Delta) by prove_ty.
        assert (Hl_node : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm l) (TmNorm (TmNode l r)))).
        { apply nd_sub_norm_mono; [exact Hwf | prove_ty | prove_ty |]. apply tree_sub_node_l; prove_ty. }
        assert (Hl_B1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B1))).
        { eapply nd_sub_trans; [exact Hwf | exact Hl_node | (apply ND_Hyp; [reflexivity | exact Hwf | right; left; reflexivity]) | prove_ty | prove_ty | prove_ty]. }
        assert (Hl_B2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B2))).
        { eapply nd_sub_trans; [exact Hwf | exact Hl_node | (apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity]) | prove_ty | prove_ty | prove_ty]. }
        assert (Hih_l : muIPV_nd G Delta (FmEq TyPureTree (prune_right_b l B1) (prune_right_b l B2))).
        { eapply ND_ImpE; [eapply ND_ImpE; [| exact Hl_B1] | exact Hl_B2].
          eapply ND_AndE1. apply ND_Hyp; [reflexivity | exact Hwf | right; right; left; reflexivity]. }
        assert (Hn1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (prune_right_b l B1)) (TmNorm l))).
        { pose proof (nd_inst2 TyPureTree TyPureTree G Delta l B1 _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) prune_right_b_norm_le_prv) as Hi.
          simpl in Hi. eapply ND_ImpE; [exact Hi | exact Hl_B1]. }
        assert (Hn2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (prune_right_b l B2)) (TmNorm l))).
        { pose proof (nd_inst2 TyPureTree TyPureTree G Delta l B2 _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) prune_right_b_norm_le_prv) as Hi.
          simpl in Hi. eapply ND_ImpE; [exact Hi | exact Hl_B2]. }
        assert (Hu1 : muIPV_nd G Delta (FmEq TyPureTree (prune_right_b (TmNode l r) B1) (TmNode (prune_right_b l B1) TmLeaf))).
        { pose proof (nd_inst3 TyPureTree TyPureTree TyPureTree G Delta l r B1 _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) ltac:(prove_ty) prune_right_b_node_prv) as Hi.
          simpl in Hi. eapply ND_ImpE; [eapply ND_ImpE; [exact Hi | exact Hn1] |].
          apply ND_Hyp; [reflexivity | exact Hwf | right; left; reflexivity]. }
        assert (Hu2 : muIPV_nd G Delta (FmEq TyPureTree (prune_right_b (TmNode l r) B2) (TmNode (prune_right_b l B2) TmLeaf))).
        { pose proof (nd_inst3 TyPureTree TyPureTree TyPureTree G Delta l r B2 _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) ltac:(prove_ty) prune_right_b_node_prv) as Hi.
          simpl in Hi. eapply ND_ImpE; [eapply ND_ImpE; [exact Hi | exact Hn2] |].
          apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity]. }
        eapply ipv_eq_trans; [exact Hu1 |].
        eapply ipv_eq_trans.
        - apply nd_cong_Node_l; [exact Hwf | reflexivity | prove_ty | prove_ty | prove_ty | exact Hih_l].
        - apply nd_sym; [prove_ty | prove_ty | exact Hu2]. }
  eapply forall_tree_to_ctx; [reflexivity | exact Hfor | reflexivity | reflexivity].
Qed.

Lemma prune_right_leaf :
  fp_prv __fp_ipv [] (FmEq TyPureTree (prune_right TmLeaf) TmLeaf).
Proof.
  simpl. apply ipv_to_prv.
  unfold prune_right.
  pose proof (nd_inst1 TyPureTree [] [] TmLeaf _ ltac:(constructor) reflexivity ltac:(prove_ty) prune_right_b_leaf_prv) as H.
  simpl in H.
  eapply ND_ImpE; [exact H |].
  apply sub_refl_nd; [reflexivity | constructor | prove_ty].
Qed.

Lemma prune_right_node :
  fp_prv __fp_ipv [TyPureTree; TyPureTree]
    (FmEq TyPureTree (prune_right (TmNode (TmVar 0) (TmVar 1))) (TmNode (prune_right (TmVar 0)) TmLeaf)).
Proof.
  simpl. apply ipv_to_prv.
  set (G := [TyPureTree; TyPureTree]).
  set (l := TmVar 0). set (r := TmVar 1).
  assert (Hwf : Forall (wf_fm G) []) by constructor.
  assert (Hl_node : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm l) (TmNorm (TmNode l r)))).
  { apply nd_sub_norm_mono; [exact Hwf | prove_ty | prove_ty |]. apply tree_sub_node_l; prove_ty. }
  assert (Hrec_le : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm (prune_right_b l (TmNode l r))) (TmNorm l))).
  { pose proof (nd_inst2 TyPureTree TyPureTree G [] l (TmNode l r) _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) prune_right_b_norm_le_prv) as Hi.
    simpl in Hi. eapply ND_ImpE; [exact Hi | exact Hl_node]. }
  assert (Hunf : muIPV_nd G [] (FmEq TyPureTree (prune_right (TmNode l r)) (TmNode (prune_right_b l (TmNode l r)) TmLeaf))).
  { unfold prune_right.
    pose proof (nd_inst3 TyPureTree TyPureTree TyPureTree G [] l r (TmNode l r) _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) ltac:(prove_ty) prune_right_b_node_prv) as Hi.
    simpl in Hi. eapply ND_ImpE; [eapply ND_ImpE; [exact Hi | exact Hrec_le] |].
    apply sub_refl_nd; [reflexivity | exact Hwf | prove_ty]. }
  assert (Hindep : muIPV_nd G [] (FmEq TyPureTree (prune_right_b l (TmNode l r)) (prune_right l))).
  { unfold prune_right.
    pose proof (nd_inst3 TyPureTree TyPureTree TyPureTree G [] l (TmNode l r) l _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) ltac:(prove_ty) prune_right_b_indep_prv) as Hi.
    simpl in Hi. eapply ND_ImpE; [eapply ND_ImpE; [exact Hi | exact Hl_node] |].
    apply sub_refl_nd; [reflexivity | exact Hwf | prove_ty]. }
  eapply ipv_eq_trans; [exact Hunf |].
  apply nd_cong_Node_l; [exact Hwf | reflexivity | prove_ty | prove_ty | prove_ty | exact Hindep].
Qed.

(* ========================================================= *)
(* Part 2: left_depth_b and left_depth_leaf / node           *)
(* ========================================================= *)

Lemma left_depth_b_leaf_prv :
  muIPV_prv [TyPureTree]
    (FmImp (FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0)))
           (FmEq TyN1 (left_depth_b TmLeaf (TmVar 0)) TmZeroN1)).
Proof.
  apply ipv_to_prv. apply ND_ImpI; [prove_ty |].
  set (B := TmVar 0).
  set (Delta := [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B)]).
  set (vleaf := TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit).
  set (cand := iter_step_cand FPureTree TyN1 vleaf left_depth_step B).
  set (iter_br := TmIter FPureTree TyN1 (TmVar 0) (tm_ren (up_ren S) left_depth_step) (tm_shift B)).
  assert (Hwf : Forall (wf_fm [TyPureTree]) Delta) by prove_ty.
  assert (Hmap1 : muIPV_nd [TyPureTree] Delta (FmEq TyOne (TmMap TyOne TmUnit [iter_br]) TmUnit)).
  { apply ND_Ax; [exact Hwf |].
    eapply (Ax_D5_One Intuitionistic [TyPureTree] [TyPureTree] [TyN1] [iter_br]); prove_ty. }
  assert (Hmap2 : muIPV_nd [TyPureTree] Delta (FmEq (ty_subst0 TyN1 FPureTree) (TmMap FPureTree vleaf [iter_br]) (TmInl TyOne (TyProd TyN1 TyN1) TmUnit))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact Hwf |].
      eapply (Ax_D5_SumL Intuitionistic [TyPureTree] TyOne (TyProd (TyVar 0) (TyVar 0))
                [TyPureTree] [TyN1] [iter_br] TmUnit); prove_ty.
    - apply nd_cong_Inl_n1; [exact Hwf | prove_ty | prove_ty | exact Hmap1]. }
  assert (Hcand : muIPV_nd [TyPureTree] Delta (FmEq TyN1 cand TmZeroN1)).
  { eapply ipv_eq_trans.
    - eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf [TyPureTree] Delta (ty_subst0 TyN1 FPureTree) TyN1
                left_depth_step (TmMap FPureTree vleaf [iter_br]) (TmInl TyOne (TyProd TyN1 TyN1) TmUnit));
        [prove_ty | prove_ty | prove_ty | exact Hmap2].
    - unfold left_depth_step; simpl.
      apply ND_Ax; [exact Hwf |].
      eapply (Ax_D3_BetaL Intuitionistic [TyPureTree] TyOne (TyProd TyN1 TyN1) TyN1 TmUnit
                TmZeroN1 (TmSucc (TmFst (TmVar 0)))); prove_ty. }
  assert (Hnorm_eq : muIPV_nd [TyPureTree] Delta (FmEq TyN1 (TmNorm TmZeroN1) (TmNorm TmLeaf))).
  { eapply ipv_eq_trans; [apply norm_zeron1_eq; [exact Hwf | reflexivity] |].
    apply nd_sym; [prove_ty | prove_ty | apply norm_leaf_eq; [exact Hwf | reflexivity]]. }
  assert (Hguard : muIPV_nd [TyPureTree] Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm B))).
  { eapply n1_sub_rewrite_l.
    - exact Hwf.
    - reflexivity.
    - eapply ipv_eq_trans.
      + apply nd_sym; [ | | exact Hnorm_eq]; prove_ty.
      + apply nd_cong_Norm_n1; [exact Hwf | | | apply nd_sym; [ | | exact Hcand]; prove_ty]; prove_ty.
    - apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity].
    - prove_ty.
    - prove_ty.
    - prove_ty. }
  eapply ipv_eq_trans; [| exact Hcand].
  eapply ND_ImpE; [| exact Hguard].
  apply ND_Ax; [exact Hwf |].
  eapply (Ax_I1 Intuitionistic [TyPureTree] FPureTree TyN1 TyPureTree vleaf left_depth_step B); prove_ty.
Qed.

Lemma left_depth_b_node_cand_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree]
    (FmEq TyN1
       (iter_step_cand FPureTree TyN1
          (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair (TmVar 0) (TmVar 1)))
          left_depth_step (TmVar 2))
       (TmSucc (left_depth_b (TmVar 0) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyPureTree; TyPureTree; TyPureTree]).
  set (l := TmVar 0). set (r := TmVar 1). set (B := TmVar 2).
  set (v := TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair l r)).
  set (iter_br := TmIter FPureTree TyN1 (TmVar 0) (tm_ren (up_ren S) left_depth_step) (tm_shift B)).
  assert (Hwf : Forall (wf_fm G) []) by constructor.
  assert (Hvar_l : muIPV_nd G [] (FmEq TyN1 (TmMap (TyVar 0) l [iter_br]) (left_depth_b l B))).
  { assert (Heq_def : tm_subst0 l iter_br = left_depth_b l B).
    { unfold iter_br, left_depth_b, left_depth_step, l, B. simpl. reflexivity. }
    rewrite <- Heq_def.
    apply ND_Ax; [exact Hwf |].
    eapply (Ax_D5_Var Intuitionistic G [TyPureTree] [TyN1] [iter_br] 0 TyPureTree TyN1 iter_br l); prove_ty. }
  assert (Hvar_r : muIPV_nd G [] (FmEq TyN1 (TmMap (TyVar 0) r [iter_br]) (left_depth_b r B))).
  { assert (Heq_def : tm_subst0 r iter_br = left_depth_b r B).
    { unfold iter_br, left_depth_b, left_depth_step, r, B. simpl. reflexivity. }
    rewrite <- Heq_def.
    apply ND_Ax; [exact Hwf |].
    eapply (Ax_D5_Var Intuitionistic G [TyPureTree] [TyN1] [iter_br] 0 TyPureTree TyN1 iter_br r); prove_ty. }
  assert (Hprod : muIPV_nd G [] (FmEq (TyProd TyN1 TyN1)
                    (TmMap (TyProd (TyVar 0) (TyVar 0)) (TmPair l r) [iter_br])
                    (TmPair (left_depth_b l B) (left_depth_b r B)))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact Hwf |].
      eapply (Ax_D5_Prod Intuitionistic G (TyVar 0) (TyVar 0) [TyPureTree] [TyN1] [iter_br] l r); prove_ty.
    - apply nd_cong_Pair_n1; [exact Hwf | reflexivity | prove_ty | prove_ty | prove_ty | prove_ty | exact Hvar_l | exact Hvar_r]. }
  assert (Hmap : muIPV_nd G [] (FmEq (ty_subst0 TyN1 FPureTree)
                   (TmMap FPureTree v [iter_br])
                   (TmInr TyOne (TyProd TyN1 TyN1) (TmPair (left_depth_b l B) (left_depth_b r B))))).
  { eapply ipv_eq_trans.
    - apply ND_Ax; [exact Hwf |].
      eapply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (TyVar 0) (TyVar 0)) [TyPureTree] [TyN1] [iter_br] (TmPair l r)); prove_ty.
    - apply nd_cong_Inr_n1; [exact Hwf | prove_ty | prove_ty | exact Hprod]. }
  unfold iter_step_cand.
  eapply ipv_eq_trans.
  - eapply (nd_eq_cong Intuitionistic _ ipv_ax_wf G [] (ty_subst0 TyN1 FPureTree) TyN1 left_depth_step
              (TmMap FPureTree v [iter_br])
              (TmInr TyOne (TyProd TyN1 TyN1) (TmPair (left_depth_b l B) (left_depth_b r B))));
      [prove_ty | prove_ty | prove_ty | exact Hmap].
  - eapply ipv_eq_trans.
    + unfold left_depth_step; simpl.
      apply ND_Ax; [exact Hwf |].
      eapply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyN1 TyN1) TyN1
                (TmPair (left_depth_b l B) (left_depth_b r B))
                TmZeroN1 (TmSucc (TmFst (TmVar 0)))); prove_ty.
    + simpl. apply nd_cong_Succ; [exact Hwf | prove_ty | prove_ty |].
      apply ND_Ax; [exact Hwf |].
      apply Ax_D2_Fst; prove_ty.
Qed.

Lemma left_depth_node_norm_le G Delta l r d_l :
  Forall (wf_fm G) Delta -> wf_ctx G = true ->
  has_type G l TyPureTree -> has_type G r TyPureTree -> has_type G d_l TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm d_l) (TmNorm l)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmSucc d_l)) (TmNorm (TmNode l r))).
Proof.
  intros Hwf Hctx Hl Hr Hdl Hle.
  assert (Hadd_r : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm l) (TmAdd (TmNorm l) (TmNorm r)))).
  { apply nd_le_add_r; [exact Hwf | exact Hctx | prove_ty | prove_ty]. }
  assert (Hle_add : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm d_l) (TmAdd (TmNorm l) (TmNorm r)))).
  { eapply nd_sub_trans; [exact Hwf | exact Hle | exact Hadd_r | prove_ty | prove_ty | prove_ty]. }
  assert (Hs2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm d_l))) (TmSucc (TmSucc (TmAdd (TmNorm l) (TmNorm r)))))).
  { apply nd_succ_le_mono; [exact Hwf | exact Hctx | prove_ty | prove_ty |].
    apply nd_succ_le_mono; [exact Hwf | exact Hctx | prove_ty | prove_ty | exact Hle_add]. }
  assert (Hs3 : muIPV_nd G Delta
    (FmSub TyN1 TyN1
       (TmSucc (TmSucc (TmAdd (TmNorm l) (TmNorm r))))
       (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm l) (TmNorm r))))))).
  { apply n_sub_succ_n_nd; [exact Hwf | prove_ty]. }
  assert (Hcomb : muIPV_nd G Delta
    (FmSub TyN1 TyN1
       (TmSucc (TmSucc (TmNorm d_l)))
       (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm l) (TmNorm r))))))).
  { eapply nd_sub_trans; [exact Hwf | exact Hs2 | exact Hs3 | prove_ty | prove_ty | prove_ty]. }
  eapply n1_sub_rewrite_l.
  - exact Hwf.
  - exact Hctx.
  - apply nd_sym; [ | | apply norm_succ_eq; [exact Hwf | exact Hdl]]; prove_ty.
  - eapply n1_sub_rewrite_r.
    + exact Hwf.
    + exact Hctx.
    + apply nd_sym; [ | | apply norm_node_eq; [exact Hwf | exact Hl | exact Hr]]; prove_ty.
    + exact Hcomb.
    + prove_ty.
    + prove_ty.
    + prove_ty.
  - prove_ty.
  - prove_ty.
  - prove_ty.
Qed.

Lemma left_depth_b_node_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (left_depth_b (TmVar 0) (TmVar 2))) (TmNorm (TmVar 0)))
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmNode (TmVar 0) (TmVar 1))) (TmNorm (TmVar 2)))
                  (FmEq TyN1
                     (left_depth_b (TmNode (TmVar 0) (TmVar 1)) (TmVar 2))
                     (TmSucc (left_depth_b (TmVar 0) (TmVar 2)))))).
Proof.
  apply ipv_to_prv.
  apply ND_ImpI; [prove_ty |].
  apply ND_ImpI; [prove_ty |].
  set (G := [TyPureTree; TyPureTree; TyPureTree]).
  set (l := TmVar 0). set (r := TmVar 1). set (B := TmVar 2).
  set (Delta := [FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B);
                 FmSub TyN1 TyN1 (TmNorm (left_depth_b l B)) (TmNorm l)]).
  assert (Hwf : Forall (wf_fm G) Delta) by prove_ty.
  set (v := TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair l r)).
  set (cand := iter_step_cand FPureTree TyN1 v left_depth_step B).
  assert (Hcand : muIPV_nd G Delta (FmEq TyN1 cand (TmSucc (left_depth_b l B)))).
  { eapply (nd_from_nil Intuitionistic _ ipv_ax_wf G Delta); [exact Hwf |].
    apply prv_to_ipv; [constructor | exact left_depth_b_node_cand_prv]. }
  assert (Hrec_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (left_depth_b l B)) (TmNorm l))).
  { apply ND_Hyp; [reflexivity | exact Hwf | right; left; reflexivity]. }
  assert (Hnode_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmSucc (left_depth_b l B))) (TmNorm (TmNode l r)))).
  { apply left_depth_node_norm_le; [exact Hwf | reflexivity | prove_ty | prove_ty | prove_ty | exact Hrec_le]. }
  assert (HB_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmSucc (left_depth_b l B))) (TmNorm B))).
  { eapply nd_sub_trans; [exact Hwf | exact Hnode_le | apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity] | prove_ty | prove_ty | prove_ty]. }
  assert (Hguard : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm B))).
  { eapply n1_sub_rewrite_l.
    - exact Hwf.
    - reflexivity.
    - apply nd_cong_Norm_n1; [exact Hwf | | | apply nd_sym; [ | | exact Hcand]; prove_ty]; prove_ty.
    - exact HB_le.
    - prove_ty.
    - prove_ty.
    - prove_ty. }
  eapply ipv_eq_trans; [| exact Hcand].
  eapply ND_ImpE; [| exact Hguard].
  apply ND_Ax; [exact Hwf |].
  eapply (Ax_I1 Intuitionistic G FPureTree TyN1 TyPureTree v left_depth_step B); prove_ty.
Qed.

Lemma left_depth_b_norm_le_prv :
  muIPV_prv [TyPureTree; TyPureTree]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
           (FmSub TyN1 TyN1 (TmNorm (left_depth_b (TmVar 0) (TmVar 1))) (TmNorm (TmVar 0)))).
Proof.
  apply ipv_to_prv.
  set (phi := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                    (FmSub TyN1 TyN1 (TmNorm (left_depth_b (TmVar 0) (TmVar 1))) (TmNorm (TmVar 0)))).
  pose proof (lemma_3_8_c_tree_ind [TyPureTree] phi) as Hind.
  assert (Hfor : muIPV_nd [TyPureTree] [] (FmForall TyPureTree phi)).
  { eapply ND_ImpE.
    - apply prv_to_ipv; [constructor |]. apply Hind; prove_ty.
    - apply ND_AndI.
      + unfold phi; simpl. apply ND_ImpI; [prove_ty |].
        set (Delta0 := [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm (TmVar 0))]).
        assert (Hwf0 : Forall (wf_fm [TyPureTree]) Delta0) by prove_ty.
        assert (Hleaf_eq : muIPV_nd [TyPureTree] Delta0 (FmEq TyN1 (left_depth_b TmLeaf (TmVar 0)) TmZeroN1)).
        { eapply ND_ImpE.
          - eapply (nd_from_nil Intuitionistic _ ipv_ax_wf [TyPureTree] Delta0); [exact Hwf0 |].
            apply prv_to_ipv; [constructor | exact left_depth_b_leaf_prv].
          - apply ND_Hyp; [reflexivity | exact Hwf0 | left; reflexivity]. }
        assert (Hz_leaf : muIPV_nd [TyPureTree] Delta0 (FmEq TyN1 (TmNorm TmZeroN1) (TmNorm TmLeaf))).
        { eapply ipv_eq_trans; [apply norm_zeron1_eq; [exact Hwf0 | reflexivity] |].
          apply nd_sym; [prove_ty | prove_ty | apply norm_leaf_eq; [exact Hwf0 | reflexivity]]. }
        eapply n1_sub_rewrite_l.
        * exact Hwf0.
        * reflexivity.
        * eapply ipv_eq_trans.
          -- apply nd_sym; [ | | exact Hz_leaf]; prove_ty.
          -- apply nd_cong_Norm_n1; [exact Hwf0 | | | apply nd_sym; [ | | exact Hleaf_eq]; prove_ty]; prove_ty.
        * apply sub_refl_nd; [reflexivity | exact Hwf0 | prove_ty].
        * prove_ty.
        * prove_ty.
        * prove_ty.
      + unfold tree_ind_step_fm, phi; simpl.
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ImpI; [prove_ty |]. apply ND_ImpI; [prove_ty |].
        set (G := [TyPureTree; TyPureTree; TyPureTree]).
        set (r := TmVar 0). set (l := TmVar 1). set (B := TmVar 2).
        set (IH_pair := FmAnd
          (FmImp (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B))
                 (FmSub TyN1 TyN1 (TmNorm (left_depth_b l B)) (TmNorm l)))
          (FmImp (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B))
                 (FmSub TyN1 TyN1 (TmNorm (left_depth_b r B)) (TmNorm r)))).
        set (Delta := [FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B); IH_pair]).
        assert (Hwf : Forall (wf_fm G) Delta) by prove_ty.
        assert (Hl_sub_node : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm l) (TmNorm (TmNode l r)))).
        { apply nd_sub_norm_mono; [exact Hwf | prove_ty | prove_ty |]. apply tree_sub_node_l; prove_ty. }
        assert (Hl_le_B : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B))).
        { eapply nd_sub_trans; [exact Hwf | exact Hl_sub_node | apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity] | prove_ty | prove_ty | prove_ty]. }
        assert (Hrec_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (left_depth_b l B)) (TmNorm l))).
        { eapply ND_ImpE; [| exact Hl_le_B].
          eapply ND_AndE1. apply ND_Hyp; [reflexivity | exact Hwf | right; left; reflexivity]. }
        assert (Hstep_eq : muIPV_nd G Delta (FmEq TyN1 (left_depth_b (TmNode l r) B) (TmSucc (left_depth_b l B)))).
        { pose proof (nd_inst3 TyPureTree TyPureTree TyPureTree G Delta l r B _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) ltac:(prove_ty) left_depth_b_node_prv) as Hinst.
          simpl in Hinst.
          eapply ND_ImpE; [eapply ND_ImpE; [exact Hinst | exact Hrec_le] |].
          apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity]. }
        eapply n1_sub_rewrite_l.
        * exact Hwf.
        * reflexivity.
        * apply nd_cong_Norm_n1; [exact Hwf | | | apply nd_sym; [ | | exact Hstep_eq]; prove_ty]; prove_ty.
        * apply left_depth_node_norm_le; [exact Hwf | reflexivity | prove_ty | prove_ty | prove_ty | exact Hrec_le].
        * prove_ty.
        * prove_ty.
        * prove_ty. }
  eapply forall_tree_to_ctx; [reflexivity | exact Hfor | reflexivity | reflexivity].
Qed.

Lemma left_depth_b_indep_prv :
  muIPV_prv [TyPureTree; TyPureTree; TyPureTree]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
           (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))
                  (FmEq TyN1 (left_depth_b (TmVar 0) (TmVar 1)) (left_depth_b (TmVar 0) (TmVar 2))))).
Proof.
  apply ipv_to_prv.
  set (phi := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))
                           (FmEq TyN1 (left_depth_b (TmVar 0) (TmVar 1)) (left_depth_b (TmVar 0) (TmVar 2))))).
  pose proof (lemma_3_8_c_tree_ind [TyPureTree; TyPureTree] phi) as Hind.
  assert (Hfor : muIPV_nd [TyPureTree; TyPureTree] [] (FmForall TyPureTree phi)).
  { eapply ND_ImpE.
    - apply prv_to_ipv; [constructor |]. apply Hind; prove_ty.
    - apply ND_AndI.
      + unfold phi; simpl.
        apply ND_ImpI; [prove_ty |]. apply ND_ImpI; [prove_ty |].
        set (G0 := [TyPureTree; TyPureTree]).
        set (B1 := TmVar 0). set (B2 := TmVar 1).
        set (Delta0 := [FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B2);
                        FmSub TyN1 TyN1 (TmNorm TmLeaf) (TmNorm B1)]).
        assert (Hwf0 : Forall (wf_fm G0) Delta0) by prove_ty.
        assert (H1 : muIPV_nd G0 Delta0 (FmEq TyN1 (left_depth_b TmLeaf B1) TmZeroN1)).
        { pose proof (nd_inst1 TyPureTree G0 Delta0 B1 _ Hwf0 reflexivity ltac:(prove_ty) left_depth_b_leaf_prv) as Hinst.
          simpl in Hinst. eapply ND_ImpE; [exact Hinst |].
          apply ND_Hyp; [reflexivity | exact Hwf0 | right; left; reflexivity]. }
        assert (H2 : muIPV_nd G0 Delta0 (FmEq TyN1 (left_depth_b TmLeaf B2) TmZeroN1)).
        { pose proof (nd_inst1 TyPureTree G0 Delta0 B2 _ Hwf0 reflexivity ltac:(prove_ty) left_depth_b_leaf_prv) as Hinst.
          simpl in Hinst. eapply ND_ImpE; [exact Hinst |].
          apply ND_Hyp; [reflexivity | exact Hwf0 | left; reflexivity]. }
        eapply ipv_eq_trans; [exact H1 |]. apply nd_sym; [prove_ty | prove_ty | exact H2].
      + unfold tree_ind_step_fm, phi; simpl.
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ImpI; [prove_ty |]. apply ND_ImpI; [prove_ty |]. apply ND_ImpI; [prove_ty |].
        set (G := [TyPureTree; TyPureTree; TyPureTree; TyPureTree]).
        set (r := TmVar 0). set (l := TmVar 1). set (B1 := TmVar 2). set (B2 := TmVar 3).
        set (IH_l := FmImp (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B1))
                           (FmImp (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B2))
                                  (FmEq TyN1 (left_depth_b l B1) (left_depth_b l B2)))).
        set (IH_r := FmImp (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B1))
                           (FmImp (FmSub TyN1 TyN1 (TmNorm r) (TmNorm B2))
                                  (FmEq TyN1 (left_depth_b r B1) (left_depth_b r B2)))).
        set (Delta := [FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B2);
                       FmSub TyN1 TyN1 (TmNorm (TmNode l r)) (TmNorm B1);
                       FmAnd IH_l IH_r]).
        assert (Hwf : Forall (wf_fm G) Delta) by prove_ty.
        assert (Hl_node : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm l) (TmNorm (TmNode l r)))).
        { apply nd_sub_norm_mono; [exact Hwf | prove_ty | prove_ty |]. apply tree_sub_node_l; prove_ty. }
        assert (Hl_B1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B1))).
        { eapply nd_sub_trans; [exact Hwf | exact Hl_node | apply ND_Hyp; [reflexivity | exact Hwf | right; left; reflexivity] | prove_ty | prove_ty | prove_ty]. }
        assert (Hl_B2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm l) (TmNorm B2))).
        { eapply nd_sub_trans; [exact Hwf | exact Hl_node | apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity] | prove_ty | prove_ty | prove_ty]. }
        assert (Hih_l : muIPV_nd G Delta (FmEq TyN1 (left_depth_b l B1) (left_depth_b l B2))).
        { eapply ND_ImpE; [eapply ND_ImpE; [| exact Hl_B1] | exact Hl_B2].
          eapply ND_AndE1. apply ND_Hyp; [reflexivity | exact Hwf | right; right; left; reflexivity]. }
        assert (Hn1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (left_depth_b l B1)) (TmNorm l))).
        { pose proof (nd_inst2 TyPureTree TyPureTree G Delta l B1 _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) left_depth_b_norm_le_prv) as Hi.
          simpl in Hi. eapply ND_ImpE; [exact Hi | exact Hl_B1]. }
        assert (Hn2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (left_depth_b l B2)) (TmNorm l))).
        { pose proof (nd_inst2 TyPureTree TyPureTree G Delta l B2 _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) left_depth_b_norm_le_prv) as Hi.
          simpl in Hi. eapply ND_ImpE; [exact Hi | exact Hl_B2]. }
        assert (Hu1 : muIPV_nd G Delta (FmEq TyN1 (left_depth_b (TmNode l r) B1) (TmSucc (left_depth_b l B1)))).
        { pose proof (nd_inst3 TyPureTree TyPureTree TyPureTree G Delta l r B1 _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) ltac:(prove_ty) left_depth_b_node_prv) as Hi.
          simpl in Hi. eapply ND_ImpE; [eapply ND_ImpE; [exact Hi | exact Hn1] |].
          apply ND_Hyp; [reflexivity | exact Hwf | right; left; reflexivity]. }
        assert (Hu2 : muIPV_nd G Delta (FmEq TyN1 (left_depth_b (TmNode l r) B2) (TmSucc (left_depth_b l B2)))).
        { pose proof (nd_inst3 TyPureTree TyPureTree TyPureTree G Delta l r B2 _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) ltac:(prove_ty) left_depth_b_node_prv) as Hi.
          simpl in Hi. eapply ND_ImpE; [eapply ND_ImpE; [exact Hi | exact Hn2] |].
          apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity]. }
        eapply ipv_eq_trans; [exact Hu1 |].
        eapply ipv_eq_trans.
        - apply nd_cong_Succ; [exact Hwf | prove_ty | prove_ty | exact Hih_l].
        - apply nd_sym; [prove_ty | prove_ty | exact Hu2]. }
  eapply forall_tree_to_ctx; [reflexivity | exact Hfor | reflexivity | reflexivity].
Qed.

Lemma left_depth_leaf :
  fp_prv __fp_ipv [] (FmEq TyN1 (left_depth TmLeaf) TmZeroN1).
Proof.
  simpl. apply ipv_to_prv.
  unfold left_depth.
  pose proof (nd_inst1 TyPureTree [] [] TmLeaf _ ltac:(constructor) reflexivity ltac:(prove_ty) left_depth_b_leaf_prv) as H.
  simpl in H.
  eapply ND_ImpE; [exact H |].
  apply sub_refl_nd; [reflexivity | constructor | prove_ty].
Qed.

Lemma left_depth_node :
  fp_prv __fp_ipv [TyPureTree; TyPureTree]
    (FmEq TyN1 (left_depth (TmNode (TmVar 0) (TmVar 1))) (TmSucc (left_depth (TmVar 0)))).
Proof.
  simpl. apply ipv_to_prv.
  set (G := [TyPureTree; TyPureTree]).
  set (l := TmVar 0). set (r := TmVar 1).
  assert (Hwf : Forall (wf_fm G) []) by constructor.
  assert (Hl_node : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm l) (TmNorm (TmNode l r)))).
  { apply nd_sub_norm_mono; [exact Hwf | prove_ty | prove_ty |]. apply tree_sub_node_l; prove_ty. }
  assert (Hrec_le : muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm (left_depth_b l (TmNode l r))) (TmNorm l))).
  { pose proof (nd_inst2 TyPureTree TyPureTree G [] l (TmNode l r) _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) left_depth_b_norm_le_prv) as Hi.
    simpl in Hi. eapply ND_ImpE; [exact Hi | exact Hl_node]. }
  assert (Hunf : muIPV_nd G [] (FmEq TyN1 (left_depth (TmNode l r)) (TmSucc (left_depth_b l (TmNode l r))))).
  { unfold left_depth.
    pose proof (nd_inst3 TyPureTree TyPureTree TyPureTree G [] l r (TmNode l r) _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) ltac:(prove_ty) left_depth_b_node_prv) as Hi.
    simpl in Hi. eapply ND_ImpE; [eapply ND_ImpE; [exact Hi | exact Hrec_le] |].
    apply sub_refl_nd; [reflexivity | exact Hwf | prove_ty]. }
  assert (Hindep : muIPV_nd G [] (FmEq TyN1 (left_depth_b l (TmNode l r)) (left_depth l))).
  { unfold left_depth.
    pose proof (nd_inst3 TyPureTree TyPureTree TyPureTree G [] l (TmNode l r) l _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) ltac:(prove_ty) left_depth_b_indep_prv) as Hi.
    simpl in Hi. eapply ND_ImpE; [eapply ND_ImpE; [exact Hi | exact Hl_node] |].
    apply sub_refl_nd; [reflexivity | exact Hwf | prove_ty]. }
  eapply ipv_eq_trans; [exact Hunf |].
  apply nd_cong_Succ; [exact Hwf | prove_ty | prove_ty | exact Hindep].
Qed.

(* ========================================================= *)
(* Part 3: prune_right_idem and left_depth_prune             *)
(* ========================================================= *)

Lemma prune_right_idem :
  fp_prv __fp_ipv [TyPureTree]
    (FmEq TyPureTree (prune_right (prune_right (TmVar 0))) (prune_right (TmVar 0))).
Proof.
  simpl. apply ipv_to_prv.
  set (phi := FmEq TyPureTree (prune_right (prune_right (TmVar 0))) (prune_right (TmVar 0))).
  pose proof (lemma_3_8_c_tree_ind [] phi) as Hind.
  assert (Hfor : muIPV_nd [] [] (FmForall TyPureTree phi)).
  { eapply ND_ImpE.
    - apply prv_to_ipv; [constructor |]. apply Hind; prove_ty.
    - apply ND_AndI.
      + unfold phi; simpl.
        apply nd_cong_prune_right; [constructor | prove_ty | prove_ty |].
        apply prv_to_ipv; [constructor | exact prune_right_leaf].
      + unfold tree_ind_step_fm, phi; simpl.
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ImpI; [prove_ty |].
        set (G := [TyPureTree; TyPureTree]).
        set (r := TmVar 0). set (l := TmVar 1).
        set (Delta := [FmAnd (FmEq TyPureTree (prune_right (prune_right l)) (prune_right l))
                             (FmEq TyPureTree (prune_right (prune_right r)) (prune_right r))]).
        assert (Hwf : Forall (wf_fm G) Delta) by prove_ty.
        assert (Hnode_lr : muIPV_nd G Delta (FmEq TyPureTree (prune_right (TmNode l r)) (TmNode (prune_right l) TmLeaf))).
        { pose proof (nd_inst2 TyPureTree TyPureTree G Delta l r _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) prune_right_node) as Hn.
          simpl in Hn. exact Hn. }
        assert (Hnode_pr : muIPV_nd G Delta (FmEq TyPureTree (prune_right (TmNode (prune_right l) TmLeaf)) (TmNode (prune_right (prune_right l)) TmLeaf))).
        { pose proof (nd_inst2 TyPureTree TyPureTree G Delta (prune_right l) TmLeaf _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) prune_right_node) as Hn.
          simpl in Hn. exact Hn. }
        assert (Hih_l : muIPV_nd G Delta (FmEq TyPureTree (prune_right (prune_right l)) (prune_right l))).
        { eapply ND_AndE1. apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity]. }
        eapply ipv_eq_trans; [apply nd_cong_prune_right; [exact Hwf | prove_ty | prove_ty | exact Hnode_lr] |].
        eapply ipv_eq_trans; [exact Hnode_pr |].
        eapply ipv_eq_trans; [apply nd_cong_Node_l; [exact Hwf | reflexivity | prove_ty | prove_ty | prove_ty | exact Hih_l] |].
        apply nd_sym; [prove_ty | prove_ty | exact Hnode_lr]. }
  eapply forall_tree_to_ctx; [reflexivity | exact Hfor | reflexivity | reflexivity].
Qed.

Lemma left_depth_prune :
  fp_prv __fp_ipv [TyPureTree]
    (FmEq TyN1 (left_depth (prune_right (TmVar 0))) (left_depth (TmVar 0))).
Proof.
  simpl. apply ipv_to_prv.
  set (phi := FmEq TyN1 (left_depth (prune_right (TmVar 0))) (left_depth (TmVar 0))).
  pose proof (lemma_3_8_c_tree_ind [] phi) as Hind.
  assert (Hfor : muIPV_nd [] [] (FmForall TyPureTree phi)).
  { eapply ND_ImpE.
    - apply prv_to_ipv; [constructor |]. apply Hind; prove_ty.
    - apply ND_AndI.
      + unfold phi; simpl.
        apply nd_cong_left_depth; [constructor | prove_ty | prove_ty |].
        apply prv_to_ipv; [constructor | exact prune_right_leaf].
      + unfold tree_ind_step_fm, phi; simpl.
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ImpI; [prove_ty |].
        set (G := [TyPureTree; TyPureTree]).
        set (r := TmVar 0). set (l := TmVar 1).
        set (Delta := [FmAnd (FmEq TyN1 (left_depth (prune_right l)) (left_depth l))
                             (FmEq TyN1 (left_depth (prune_right r)) (left_depth r))]).
        assert (Hwf : Forall (wf_fm G) Delta) by prove_ty.
        assert (Hp_lr : muIPV_nd G Delta (FmEq TyPureTree (prune_right (TmNode l r)) (TmNode (prune_right l) TmLeaf))).
        { pose proof (nd_inst2 TyPureTree TyPureTree G Delta l r _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) prune_right_node) as Hn.
          simpl in Hn. exact Hn. }
        assert (Hld_pr : muIPV_nd G Delta (FmEq TyN1 (left_depth (TmNode (prune_right l) TmLeaf)) (TmSucc (left_depth (prune_right l))))).
        { pose proof (nd_inst2 TyPureTree TyPureTree G Delta (prune_right l) TmLeaf _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) left_depth_node) as Hn.
          simpl in Hn. exact Hn. }
        assert (Hld_lr : muIPV_nd G Delta (FmEq TyN1 (left_depth (TmNode l r)) (TmSucc (left_depth l)))).
        { pose proof (nd_inst2 TyPureTree TyPureTree G Delta l r _ Hwf reflexivity ltac:(prove_ty) ltac:(prove_ty) left_depth_node) as Hn.
          simpl in Hn. exact Hn. }
        assert (Hih_l : muIPV_nd G Delta (FmEq TyN1 (left_depth (prune_right l)) (left_depth l))).
        { eapply ND_AndE1. apply ND_Hyp; [reflexivity | exact Hwf | left; reflexivity]. }
        eapply ipv_eq_trans; [apply nd_cong_left_depth; [exact Hwf | prove_ty | prove_ty | exact Hp_lr] |].
        eapply ipv_eq_trans; [exact Hld_pr |].
        eapply ipv_eq_trans; [apply nd_cong_Succ; [exact Hwf | prove_ty | prove_ty | exact Hih_l] |].
        apply nd_sym; [prove_ty | prove_ty | exact Hld_lr]. }
  eapply forall_tree_to_ctx; [reflexivity | exact Hfor | reflexivity | reflexivity].
Qed.
