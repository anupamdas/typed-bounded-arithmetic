From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition rep_add_step (c : tm) : tm :=
  TmCase (TmVar 0) TmZeroN1 (TmAdd (TmVar 0) (tm_shift (tm_shift c))).

Definition rep_add (c n : tm) : tm :=
  TmIter FN1 TyN1 n (rep_add_step c) (TmMul n c).

Lemma ipv_ax (G : ctx) (Delta : list fm) (phi : fm) :
  Forall (wf_fm G) Delta ->
  muPV_axiom Intuitionistic G phi ->
  muIPV_nd G Delta phi.
Proof.
  intros HD Hax.
  exact (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta phi HD Hax).
Qed.

Lemma ipv_subst (G1 G2 : ctx) (sub : nat -> tm) (Delta : list fm) (phi : fm) :
  muIPV_nd G1 Delta phi ->
  wf_ctx G2 = true ->
  (forall (x : nat) (a : ty), nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
  muIPV_nd G2 (map (fm_subst sub) Delta) (fm_subst sub phi).
Proof.
  intros Hprv Hwf Hsub.
  exact (nd_subst Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) G1 G2 sub Delta phi Hprv Hwf Hsub).
Qed.

Lemma ipv_subst_nil (G1 G2 : ctx) (sub : nat -> tm) (phi : fm) :
  muIPV_prv G1 phi ->
  wf_ctx G2 = true ->
  (forall (x : nat) (a : ty), nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
  muIPV_nd G2 [] (fm_subst sub phi).
Proof.
  intros Hprv Hwf Hsub.
  pose proof (prv_to_ipv G1 [] phi (Forall_nil _) Hprv) as Hnd.
  exact (ipv_subst G1 G2 sub [] phi Hnd Hwf Hsub).
Qed.

Lemma ipv_subst_weak (G1 G2 : ctx) (sub : nat -> tm) (Delta : list fm) (phi : fm) :
  muIPV_prv G1 phi ->
  wf_ctx G2 = true ->
  Forall (wf_fm G2) Delta ->
  (forall (x : nat) (a : ty), nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
  muIPV_nd G2 Delta (fm_subst sub phi).
Proof.
  intros Hprv Hwf HD Hsub.
  eapply nd_from_nil.
  - exact (muPV_axiom_wf Intuitionistic).
  - exact HD.
  - exact (ipv_subst_nil G1 G2 sub phi Hprv Hwf Hsub).
Qed.

Lemma ipv_hyp (G : ctx) (Delta : list fm) (phi : fm) :
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  In phi Delta ->
  muIPV_nd G Delta phi.
Proof.
  exact (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G Delta phi).
Qed.

Lemma ipv_imp_i (G : ctx) (Delta : list fm) (phi psi : fm) :
  wf_fm G phi ->
  muIPV_nd G (phi :: Delta) psi ->
  muIPV_nd G Delta (FmImp phi psi).
Proof.
  exact (ND_ImpI Intuitionistic (muPV_axiom Intuitionistic) G Delta phi psi).
Qed.

Lemma ipv_imp_e (G : ctx) (Delta : list fm) (phi psi : fm) :
  muIPV_nd G Delta (FmImp phi psi) ->
  muIPV_nd G Delta phi ->
  muIPV_nd G Delta psi.
Proof.
  exact (ND_ImpE Intuitionistic (muPV_axiom Intuitionistic) G Delta phi psi).
Qed.

Lemma ipv_and_i (G : ctx) (Delta : list fm) (phi psi : fm) :
  muIPV_nd G Delta phi ->
  muIPV_nd G Delta psi ->
  muIPV_nd G Delta (FmAnd phi psi).
Proof.
  exact (ND_AndI Intuitionistic (muPV_axiom Intuitionistic) G Delta phi psi).
Qed.

Lemma ipv_eq_e (G : ctx) (Delta : list fm) (sigma : ty) (s t : tm) (phi : fm) :
  wf_fm (sigma :: G) phi ->
  muIPV_nd G Delta (FmEq sigma s t) ->
  muIPV_nd G Delta (fm_subst0 s phi) ->
  muIPV_nd G Delta (fm_subst0 t phi).
Proof.
  exact (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) G Delta sigma s t phi).
Qed.

Ltac solve_ht_core :=
  repeat (cbn; match goal with
  | |- has_type _ (TmVar _) _ => apply T_Var; reflexivity
  | |- has_type _ TmUnit _ => apply T_Unit; reflexivity
  | |- has_type _ TmZeroN1 _ => apply has_type_ZeroN1; reflexivity
  | |- has_type _ (TmSucc _) _ => apply has_type_Succ
  | |- has_type _ (TmInl _ _ _) _ => apply T_Inl; [reflexivity |]
  | |- has_type _ (TmInr _ _ _) _ => apply T_Inr; [reflexivity |]
  | |- has_type _ (TmIn _ _) _ => apply T_In; [reflexivity |]
  | |- has_type _ (TmAdd _ _) _ => apply T_Add
  | |- has_type _ (TmMul _ _) _ => apply T_Mul
  | |- has_type _ (TmNorm _) _ => eapply T_Norm
  | |- has_type _ (TmCase _ _ _) _ => eapply T_Case
  | |- has_type _ (TmIter _ _ _ _ _) _ => eapply T_Iter; [reflexivity | | | ]
  | |- has_type _ (TmMap _ _ _) _ => eapply T_Map; try reflexivity
  end).

Ltac solve_ht :=
  solve [solve_ht_core] ||
  (solve_ht_core;
   match goal with |- ?G => idtac "LEFTOVER:" G end;
   fail 2 "solve_ht leftover").

Ltac solve_wf :=
  repeat match goal with
  | |- wf_fm _ (FmEq _ _ _) => apply WF_Eq; solve_ht
  | |- wf_fm _ (FmSub _ _ _ _) => apply WF_Sub; solve_ht
  | |- wf_fm _ (FmImp _ _) => apply WF_Imp
  | |- wf_fm _ (FmAnd _ _) => apply WF_And
  | |- Forall (wf_fm _) [] => apply Forall_nil
  | |- Forall (wf_fm _) (_ :: _) => apply Forall_cons; [solve_wf | ]
  end.

Definition rep_add_bound_phi : fm :=
  FmImp
    (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
    (FmEq TyN1 (TmIter FN1 TyN1 (TmVar 0) (rep_add_step (TmVar 1)) (TmVar 2))
               (TmMul (TmVar 0) (TmVar 1))).

Lemma rep_add_bound_gen :
  muIPV_prv [TyN1; TyN1; TyN1] rep_add_bound_phi.
Proof.
  apply (n1_ind_apply [TyN1; TyN1] rep_add_bound_phi).
  - unfold rep_add_bound_phi, rep_add_step. solve_wf.
  - unfold rep_add_bound_phi, rep_add_step. repeat constructor.
  - (* Base case: n = TmZeroN1 in G = [TyN1; TyN1] (0 = c, 1 = B) *)
    cbn [fm_subst0 fm_subst tm_subst up_tm rep_add_bound_phi rep_add_step tm_shift tm_ren].
    change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1.
    apply ipv_imp_i; [solve_wf |].
    set (G0 := [TyN1; TyN1]).
    set (c := TmVar 0).
    set (B := TmVar 1).
    set (step0 := TmCase (TmVar 0) TmZeroN1 (TmAdd (TmVar 0) (TmVar 2))).
    set (D0 := [FmSub TyN1 TyN1 (TmMul TmZeroN1 c) B]).
    assert (HD0 : Forall (wf_fm G0) D0) by (unfold D0, c, B, G0; solve_wf).
    (* Hmul0 : TmMul TmZeroN1 c = TmZeroN1 *)
    assert (Hmul0 : muIPV_nd G0 D0 (FmEq TyN1 (TmMul TmZeroN1 c) TmZeroN1)).
    { apply ipv_ax; [exact HD0 |]. apply Ax_N1_MulZero. unfold c, G0. solve_ht. }
    (* Hle0 : FmSub TyN1 TyN1 TmZeroN1 B *)
    assert (Hle0 : muIPV_nd G0 D0 (FmSub TyN1 TyN1 TmZeroN1 B)).
    { apply (ipv_eq_e G0 D0 TyN1 (TmMul TmZeroN1 c) TmZeroN1
               (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2))).
      - unfold G0. solve_wf.
      - exact Hmul0.
      - cbn. apply ipv_hyp; [reflexivity | exact HD0 | simpl; left; reflexivity].
    }
    (* Reduce cand0 = iter_step_cand FN1 TyN1 (TmInl TyOne TyN1 TmUnit) step0 B *)
    set (v0 := TmInl TyOne TyN1 TmUnit).
    set (cand0 := iter_step_cand FN1 TyN1 v0 step0 B).
    set (iter_br0 := TmIter FN1 TyN1 (TmVar 0) (tm_ren (up_ren S) step0) (tm_shift B)).
    assert (Hbr0 : has_type (TyN1 :: G0) iter_br0 TyN1).
    { unfold iter_br0, step0, B, G0. solve_ht. }
    assert (Htb0 : has_type_branches G0 [TyN1] [TyN1] [iter_br0]).
    { apply TB_Cons; [exact Hbr0 | apply TB_Nil]. }
    assert (Hmap0_sum : muIPV_nd G0 D0
      (FmEq (TySum TyOne TyN1)
            (TmMap FN1 v0 [iter_br0])
            (TmInl TyOne TyN1 (TmMap TyOne TmUnit [iter_br0])))).
    { apply ipv_ax; [exact HD0 |].
      pose proof (Ax_D5_SumL Intuitionistic G0 TyOne (TyVar 0) [TyN1] [TyN1] [iter_br0] TmUnit
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Htb0) as Hax.
      cbn in Hax. apply Hax. unfold G0. solve_ht. }
    assert (Hmap0_one : muIPV_nd G0 D0
      (FmEq TyOne (TmMap TyOne TmUnit [iter_br0]) TmUnit)).
    { apply ipv_ax; [exact HD0 |].
      exact (Ax_D5_One Intuitionistic G0 [TyN1] [TyN1] [iter_br0]
               eq_refl eq_refl eq_refl eq_refl Htb0). }
    assert (Hmap0 : muIPV_nd G0 D0 (FmEq (TySum TyOne TyN1) (TmMap FN1 v0 [iter_br0]) v0)).
    { eapply ipv_eq_trans; [exact Hmap0_sum |].
      eapply (ipv_eq_cong G0 D0 TyOne (TySum TyOne TyN1) (TmInl TyOne TyN1 (TmVar 0))
                (TmMap TyOne TmUnit [iter_br0]) TmUnit).
      - unfold G0. solve_ht.
      - exact Hmap0_one. }
    assert (Hcand0_a : muIPV_nd G0 D0 (FmEq TyN1 cand0 (tm_subst0 v0 step0))).
    { unfold cand0, iter_step_cand. fold iter_br0.
      apply (ipv_eq_cong G0 D0 (TySum TyOne TyN1) TyN1 step0
               (TmMap FN1 v0 [iter_br0]) v0).
      - unfold step0, G0. solve_ht.
      - exact Hmap0. }
    assert (Hcand0_b : muIPV_nd G0 D0 (FmEq TyN1 (tm_subst0 v0 step0) TmZeroN1)).
    { unfold v0, step0. cbn [tm_subst0 tm_subst up_tm tm_shift tm_ren].
      change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1.
      apply ipv_ax; [exact HD0 |].
      pose proof (Ax_D3_BetaL Intuitionistic G0 TyOne TyN1 TyN1 TmUnit
                    TmZeroN1 (TmAdd (TmVar 0) (TmVar 1)) eq_refl) as Hax.
      cbn [tm_subst0 tm_subst up_tm tm_shift tm_ren] in Hax.
      change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1 in Hax.
      apply Hax; unfold G0; solve_ht. }
    assert (Hcand0 : muIPV_nd G0 D0 (FmEq TyN1 cand0 TmZeroN1))
      by (eapply ipv_eq_trans; [exact Hcand0_a | exact Hcand0_b]).
    (* Norm guard for I1 *)
    assert (Hnorm_le0 : muIPV_nd G0 D0 (FmSub TyN1 TyN1 (TmNorm TmZeroN1) (TmNorm B))).
    { eapply ipv_imp_e.
      - apply ipv_ax; [exact HD0 |].
        apply (Ax_S5_NormMono Intuitionistic G0 TyN1 TyN1 TmZeroN1 B); unfold B, G0; solve_ht.
      - exact Hle0. }
    assert (Hguard0 : muIPV_nd G0 D0 (FmSub TyN1 TyN1 (TmNorm cand0) (TmNorm B))).
    { apply (ipv_eq_e G0 D0 TyN1 TmZeroN1 cand0
               (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))).
      - unfold G0. solve_wf.
      - apply ipv_eq_sym. exact Hcand0.
      - exact Hnorm_le0. }
    (* Apply I1 *)
    assert (Hi1_0 : muIPV_nd G0 D0 (FmEq TyN1 (TmIter FN1 TyN1 TmZeroN1 step0 B) cand0)).
    { eapply ipv_imp_e.
      - apply ipv_ax; [exact HD0 |].
        change TmZeroN1 with (TmIn FN1 v0).
        apply (Ax_I1 Intuitionistic G0 FN1 TyN1 TyN1 v0 step0 B);
          try reflexivity.
        + unfold v0, unfold_mu, G0. cbn. solve_ht.
        + unfold step0, G0. cbn. solve_ht.
        + unfold B, G0. solve_ht.
      - exact Hguard0. }
    eapply ipv_eq_trans; [exact Hi1_0 |].
    eapply ipv_eq_trans; [exact Hcand0 |].
    apply ipv_eq_sym. exact Hmul0.
  - (* Inductive step: n = TmSucc (TmVar 0) in G1 = [TyN1; TyN1; TyN1] (0 = n, 1 = c, 2 = B) *)
    cbn [fm_subst up_tm rep_add_bound_phi rep_add_step tm_subst tm_shift tm_ren].
    change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1.
    change (TmIn FN1 (TmInr TyOne TyN1 (TmVar 0))) with (TmSucc (TmVar 0)).
    apply ipv_imp_i; [solve_wf |].
    set (G1 := [TyN1; TyN1; TyN1]).
    set (n := TmVar 0).
    set (c := TmVar 1).
    set (B := TmVar 2).
    set (step1 := TmCase (TmVar 0) TmZeroN1 (TmAdd (TmVar 0) (TmVar 3))).
    set (ih_fm := FmImp (FmSub TyN1 TyN1 (TmMul n c) B)
                        (FmEq TyN1 (TmIter FN1 TyN1 n step1 B) (TmMul n c))).
    set (D1 := [FmSub TyN1 TyN1 (TmMul (TmSucc n) c) B; ih_fm]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, ih_fm, step1, n, c, B, G1; solve_wf).
    (* Hmul_succ : TmMul (TmSucc n) c = TmAdd c (TmMul n c) *)
    assert (Hmul_succ : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc n) c) (TmAdd c (TmMul n c)))).
    { apply ipv_ax; [exact HD1 |]. apply Ax_N1_MulSucc; unfold n, c, G1; solve_ht. }
    (* Hle_succ : FmSub TyN1 TyN1 (TmAdd c (TmMul n c)) B *)
    assert (Hle_succ : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmAdd c (TmMul n c)) B)).
    { apply (ipv_eq_e G1 D1 TyN1 (TmMul (TmSucc n) c) (TmAdd c (TmMul n c))
               (FmSub TyN1 TyN1 (TmVar 0) (TmVar 3))).
      - unfold G1. solve_wf.
      - exact Hmul_succ.
      - apply ipv_hyp; [reflexivity | exact HD1 | simpl; left; reflexivity]. }
    (* Hle_add_l : FmSub TyN1 TyN1 (TmMul n c) (TmAdd c (TmMul n c)) *)
    assert (Hle_add_l : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul n c) (TmAdd c (TmMul n c)))).
    { pose proof (ipv_subst_weak [TyN1; TyN1] G1
                    (scons c (scons (TmMul n c) TmVar)) D1
                    (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1)))
                    le_add_l_prv eq_refl HD1) as Hsub.
      cbn [fm_subst tm_subst up_tm] in Hsub. apply Hsub.
      intros x a Hx. destruct x as [| [| x]]; [| | destruct x; discriminate];
        simpl in Hx; inversion Hx; subst; unfold n, c, G1; solve_ht. }
    (* Hle_n : FmSub TyN1 TyN1 (TmMul n c) B *)
    assert (Hle_n : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul n c) B)).
    { eapply ipv_imp_e.
      - apply ipv_ax; [exact HD1 |].
        apply (Ax_S5_Trans Intuitionistic G1 TyN1 TyN1 TyN1 (TmMul n c) (TmAdd c (TmMul n c)) B);
          unfold n, c, B, G1; solve_ht.
      - apply ipv_and_i; [exact Hle_add_l | exact Hle_succ]. }
    (* Apply IH *)
    assert (Hih : muIPV_nd G1 D1 (FmEq TyN1 (TmIter FN1 TyN1 n step1 B) (TmMul n c))).
    { eapply ipv_imp_e.
      - apply ipv_hyp; [reflexivity | exact HD1 | simpl; right; left; reflexivity].
      - exact Hle_n. }
    (* Evaluate cand1 = iter_step_cand FN1 TyN1 (TmInr TyOne TyN1 n) step1 B *)
    set (v1 := TmInr TyOne TyN1 n).
    set (cand1 := iter_step_cand FN1 TyN1 v1 step1 B).
    set (iter_br1 := TmIter FN1 TyN1 (TmVar 0) (tm_ren (up_ren S) step1) (tm_shift B)).
    assert (Hbr1 : has_type (TyN1 :: G1) iter_br1 TyN1).
    { unfold iter_br1, step1, B, G1. solve_ht. }
    assert (Htb1 : has_type_branches G1 [TyN1] [TyN1] [iter_br1]).
    { apply TB_Cons; [exact Hbr1 | apply TB_Nil]. }
    assert (Hmap1_sum : muIPV_nd G1 D1
      (FmEq (TySum TyOne TyN1)
            (TmMap FN1 v1 [iter_br1])
            (TmInr TyOne TyN1 (TmMap (TyVar 0) n [iter_br1])))).
    { apply ipv_ax; [exact HD1 |].
      pose proof (Ax_D5_SumR Intuitionistic G1 TyOne (TyVar 0) [TyN1] [TyN1] [iter_br1] n
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Htb1) as Hax.
      cbn in Hax. apply Hax. unfold n, G1. solve_ht. }
    assert (Hmap1_var : muIPV_nd G1 D1
      (FmEq TyN1 (TmMap (TyVar 0) n [iter_br1]) (TmIter FN1 TyN1 n step1 B))).
    { apply ipv_ax; [exact HD1 |].
      pose proof (Ax_D5_Var Intuitionistic G1 [TyN1] [TyN1] [iter_br1] 0 TyN1 TyN1 iter_br1 n
                    eq_refl eq_refl eq_refl eq_refl Htb1 eq_refl eq_refl eq_refl) as Hax.
      cbn [tm_subst0 tm_subst up_tm tm_shift tm_ren up_ren] in Hax.
      change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1 in Hax.
      apply Hax. unfold n, G1. solve_ht. }
    assert (Hmap1 : muIPV_nd G1 D1
      (FmEq (TySum TyOne TyN1)
            (TmMap FN1 v1 [iter_br1])
            (TmInr TyOne TyN1 (TmIter FN1 TyN1 n step1 B)))).
    { eapply ipv_eq_trans; [exact Hmap1_sum |].
      eapply (ipv_eq_cong G1 D1 TyN1 (TySum TyOne TyN1) (TmInr TyOne TyN1 (TmVar 0))
                (TmMap (TyVar 0) n [iter_br1]) (TmIter FN1 TyN1 n step1 B)).
      - unfold G1. solve_ht.
      - exact Hmap1_var. }
    set (rec1 := TmIter FN1 TyN1 n step1 B).
    assert (Hcand1_a : muIPV_nd G1 D1 (FmEq TyN1 cand1 (tm_subst0 (TmInr TyOne TyN1 rec1) step1))).
    { unfold cand1, iter_step_cand. fold iter_br1.
      apply (ipv_eq_cong G1 D1 (TySum TyOne TyN1) TyN1 step1
               (TmMap FN1 v1 [iter_br1]) (TmInr TyOne TyN1 rec1)).
      - unfold step1, G1. solve_ht.
      - exact Hmap1. }
    assert (Hcand1_b : muIPV_nd G1 D1 (FmEq TyN1 (tm_subst0 (TmInr TyOne TyN1 rec1) step1) (TmAdd rec1 c))).
    { unfold step1. cbn [tm_subst0 tm_subst up_tm tm_shift tm_ren].
      change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1.
      apply ipv_ax; [exact HD1 |].
      pose proof (Ax_D3_BetaR Intuitionistic G1 TyOne TyN1 TyN1 rec1
                    TmZeroN1 (TmAdd (TmVar 0) (TmVar 2)) eq_refl) as Hax.
      cbn [tm_subst0 tm_subst up_tm tm_shift tm_ren] in Hax.
      apply Hax; unfold rec1, n, c, B, step1, G1; solve_ht. }
    assert (Hcand1_c : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd rec1 c) (TmAdd (TmMul n c) c))).
    { apply (ipv_eq_cong G1 D1 TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 2)) rec1 (TmMul n c)).
      - unfold G1. solve_ht.
      - exact Hih. }
    assert (Hadd_comm1 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmMul n c) c) (TmAdd c (TmMul n c)))).
    { pose proof (ipv_subst_weak [TyN1; TyN1] G1
                    (scons (TmMul n c) (scons c TmVar)) D1
                    (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))
                    add_comm_prv eq_refl HD1) as Hsub.
      cbn [fm_subst tm_subst up_tm] in Hsub. apply Hsub.
      intros x a Hx. destruct x as [| [| x]]; [| | destruct x; discriminate];
        simpl in Hx; inversion Hx; subst; unfold n, c, G1; solve_ht. }
    assert (Hcand1 : muIPV_nd G1 D1 (FmEq TyN1 cand1 (TmMul (TmSucc n) c))).
    { eapply ipv_eq_trans; [exact Hcand1_a |].
      eapply ipv_eq_trans; [exact Hcand1_b |].
      eapply ipv_eq_trans; [exact Hcand1_c |].
      eapply ipv_eq_trans; [exact Hadd_comm1 |].
      apply ipv_eq_sym. exact Hmul_succ. }
    (* Norm guard for I1 *)
    assert (Hnorm_le1 : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm (TmMul (TmSucc n) c)) (TmNorm B))).
    { eapply ipv_imp_e.
      - apply ipv_ax; [exact HD1 |].
        apply (Ax_S5_NormMono Intuitionistic G1 TyN1 TyN1 (TmMul (TmSucc n) c) B);
          unfold n, c, B, G1; solve_ht.
      - apply ipv_hyp; [reflexivity | exact HD1 | simpl; left; reflexivity]. }
    assert (Hguard1 : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm cand1) (TmNorm B))).
    { apply (ipv_eq_e G1 D1 TyN1 (TmMul (TmSucc n) c) cand1
               (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 3)))).
      - unfold G1. solve_wf.
      - apply ipv_eq_sym. exact Hcand1.
      - exact Hnorm_le1. }
    (* Apply I1 *)
    assert (Hi1_1 : muIPV_nd G1 D1 (FmEq TyN1 (TmIter FN1 TyN1 (TmSucc n) step1 B) cand1)).
    { eapply ipv_imp_e.
      - apply ipv_ax; [exact HD1 |].
        change (TmSucc n) with (TmIn FN1 v1).
        apply (Ax_I1 Intuitionistic G1 FN1 TyN1 TyN1 v1 step1 B);
          try reflexivity.
        + unfold v1, unfold_mu, n, G1. cbn. solve_ht.
        + unfold step1, G1. cbn. solve_ht.
        + unfold B, G1. solve_ht.
      - exact Hguard1. }
    eapply ipv_eq_trans; [exact Hi1_1 | exact Hcand1].
Qed.

Theorem rep_add_eq_mul :
  fp_prv __fp_ipv [TyN1; TyN1] (FmEq TyN1 (rep_add (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1]).
  pose proof (ipv_subst_nil [TyN1; TyN1; TyN1] G
                (scons (TmVar 1) (scons (TmVar 0) (scons (TmMul (TmVar 1) (TmVar 0)) TmVar)))
                rep_add_bound_phi rep_add_bound_gen eq_refl) as Hsub.
  cbn [fm_subst tm_subst up_tm rep_add_bound_phi rep_add_step tm_shift tm_ren] in Hsub.
  change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1 in Hsub.
  eapply ipv_imp_e.
  - apply Hsub.
    intros x a Hx. destruct x as [| [| [| x]]]; [| | | destruct x; discriminate];
      simpl in Hx; inversion Hx; subst; unfold G; solve_ht.
  - apply sub_refl_nd; [reflexivity | apply Forall_nil | unfold G; solve_ht].
Qed.

Theorem rep_add_zero :
  fp_prv __fp_ipv [TyN1] (FmEq TyN1 (rep_add (TmVar 0) TmZeroN1) TmZeroN1).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1]).
  pose proof (ipv_subst_nil [TyN1; TyN1] G
                (scons (TmVar 0) (scons TmZeroN1 TmVar))
                (FmEq TyN1 (rep_add (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0)))
                rep_add_eq_mul eq_refl) as H1.
  cbn [fm_subst tm_subst up_tm rep_add rep_add_step tm_shift tm_ren] in H1.
  change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1 in H1.
  eapply ipv_eq_trans.
  - apply H1.
    intros x a Hx. destruct x as [| [| x]]; [| | destruct x; discriminate];
      simpl in Hx; inversion Hx; subst; unfold G; solve_ht.
  - apply ipv_ax; [apply Forall_nil |].
    apply Ax_N1_MulZero. unfold G. solve_ht.
Qed.

Theorem rep_add_succ :
  fp_prv __fp_ipv [TyN1; TyN1]
    (FmEq TyN1 (rep_add (TmVar 0) (TmSucc (TmVar 1))) (TmAdd (rep_add (TmVar 0) (TmVar 1)) (TmVar 0))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1]).
  pose proof (ipv_subst_nil [TyN1; TyN1] G
                (scons (TmVar 0) (scons (TmSucc (TmVar 1)) TmVar))
                (FmEq TyN1 (rep_add (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0)))
                rep_add_eq_mul eq_refl) as H1.
  cbn [fm_subst tm_subst up_tm rep_add rep_add_step tm_shift tm_ren] in H1.
  change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1 in H1.
  change (TmIn FN1 (TmInr TyOne TyN1 (TmVar 1))) with (TmSucc (TmVar 1)) in H1.
  assert (Hstep1 : muIPV_nd G [] (FmEq TyN1 (rep_add (TmVar 0) (TmSucc (TmVar 1)))
                                            (TmMul (TmSucc (TmVar 1)) (TmVar 0)))).
  { apply H1.
    intros x a Hx. destruct x as [| [| x]]; [| | destruct x; discriminate];
      simpl in Hx; inversion Hx; subst; unfold G; solve_ht. }
  assert (Hstep2 : muIPV_nd G [] (FmEq TyN1 (TmMul (TmSucc (TmVar 1)) (TmVar 0))
                                            (TmAdd (TmVar 0) (TmMul (TmVar 1) (TmVar 0))))).
  { apply ipv_ax; [apply Forall_nil |]. apply Ax_N1_MulSucc; unfold G; solve_ht. }
  assert (Hstep3 : muIPV_nd G [] (FmEq TyN1 (TmAdd (TmVar 0) (TmMul (TmVar 1) (TmVar 0)))
                                            (TmAdd (TmMul (TmVar 1) (TmVar 0)) (TmVar 0)))).
  { pose proof (ipv_subst_nil [TyN1; TyN1] G
                  (scons (TmVar 0) (scons (TmMul (TmVar 1) (TmVar 0)) TmVar))
                  (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))
                  add_comm_prv eq_refl) as Hc.
    cbn [fm_subst tm_subst up_tm] in Hc. apply Hc.
    intros x a Hx. destruct x as [| [| x]]; [| | destruct x; discriminate];
      simpl in Hx; inversion Hx; subst; unfold G; solve_ht. }
  assert (Hstep4 : muIPV_nd G [] (FmEq TyN1 (TmAdd (TmMul (TmVar 1) (TmVar 0)) (TmVar 0))
                                            (TmAdd (rep_add (TmVar 0) (TmVar 1)) (TmVar 0)))).
  { apply (ipv_eq_cong G [] TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1))
             (TmMul (TmVar 1) (TmVar 0)) (rep_add (TmVar 0) (TmVar 1))).
    - unfold G. solve_ht.
    - apply ipv_eq_sym. exact (prv_to_ipv G [] _ (Forall_nil _) rep_add_eq_mul). }
  eapply ipv_eq_trans; [exact Hstep1 |].
  eapply ipv_eq_trans; [exact Hstep2 |].
  eapply ipv_eq_trans; [exact Hstep3 | exact Hstep4].
Qed.

Definition rep_add_hom_phi : fm :=
  FmEq TyN1
    (rep_add (TmVar 1) (TmAdd (TmVar 2) (TmVar 0)))
    (TmAdd (rep_add (TmVar 1) (TmVar 2)) (rep_add (TmVar 1) (TmVar 0))).

Lemma rep_add_hom_ind :
  muIPV_prv [TyN1; TyN1; TyN1] rep_add_hom_phi.
Proof.
  apply (n1_ind_apply [TyN1; TyN1] rep_add_hom_phi).
  - unfold rep_add_hom_phi, rep_add, rep_add_step. solve_wf.
  - unfold rep_add_hom_phi, rep_add, rep_add_step. repeat constructor.
  - (* Base case: b = TmZeroN1 in G0 = [TyN1; TyN1] (0 = c, 1 = a) *)
    cbn [fm_subst0 fm_subst tm_subst up_tm rep_add_hom_phi rep_add rep_add_step tm_shift tm_ren].
    change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1.
    set (G0 := [TyN1; TyN1]).
    set (c := TmVar 0).
    set (a := TmVar 1).
    assert (Hadd0_a : muIPV_nd G0 [] (FmEq TyN1 (TmAdd a TmZeroN1) a)).
    { pose proof (ipv_subst_nil [TyN1] G0 (scons a TmVar)
                    (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0))
                    add_zero_r_prv eq_refl) as Hsub.
      cbn [fm_subst tm_subst up_tm] in Hsub.
      change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1 in Hsub.
      apply Hsub.
      intros x ty Hx. destruct x; [| destruct x; discriminate];
        simpl in Hx; inversion Hx; subst; unfold a, G0; solve_ht. }
    assert (Hlhs : muIPV_nd G0 [] (FmEq TyN1 (rep_add c (TmAdd a TmZeroN1)) (rep_add c a))).
    { apply (ipv_eq_cong G0 [] TyN1 TyN1 (rep_add (TmVar 1) (TmVar 0)) (TmAdd a TmZeroN1) a).
      - unfold rep_add, rep_add_step, G0. solve_ht.
      - exact Hadd0_a. }
    assert (Hrep0 : muIPV_nd G0 [] (FmEq TyN1 (rep_add c TmZeroN1) TmZeroN1)).
    { pose proof (ipv_subst_nil [TyN1] G0 (scons c TmVar)
                    (FmEq TyN1 (rep_add (TmVar 0) TmZeroN1) TmZeroN1)
                    rep_add_zero eq_refl) as Hsub.
      cbn [fm_subst tm_subst up_tm rep_add rep_add_step tm_shift tm_ren] in Hsub.
      change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1 in Hsub.
      apply Hsub.
      intros x ty Hx. destruct x; [| destruct x; discriminate];
        simpl in Hx; inversion Hx; subst; unfold c, G0; solve_ht. }
    assert (Hrhs1 : muIPV_nd G0 [] (FmEq TyN1 (TmAdd (rep_add c a) (rep_add c TmZeroN1))
                                              (TmAdd (rep_add c a) TmZeroN1))).
    { apply (ipv_eq_cong G0 [] TyN1 TyN1 (TmAdd (rep_add (TmVar 1) (TmVar 2)) (TmVar 0))
               (rep_add c TmZeroN1) TmZeroN1).
      - unfold rep_add, rep_add_step, G0. solve_ht.
      - exact Hrep0. }
    assert (Hrhs2 : muIPV_nd G0 [] (FmEq TyN1 (TmAdd (rep_add c a) TmZeroN1) (rep_add c a))).
    { pose proof (ipv_subst_nil [TyN1] G0 (scons (rep_add c a) TmVar)
                    (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0))
                    add_zero_r_prv eq_refl) as Hsub.
      cbn [fm_subst tm_subst up_tm] in Hsub.
      change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1 in Hsub.
      apply Hsub.
      intros x ty Hx. destruct x; [| destruct x; discriminate];
        simpl in Hx; inversion Hx; subst; unfold rep_add, rep_add_step, c, a, G0; solve_ht. }
    eapply ipv_eq_trans; [exact Hlhs |].
    apply ipv_eq_sym.
    eapply ipv_eq_trans; [exact Hrhs1 | exact Hrhs2].
  - (* Inductive step: b = TmSucc (TmVar 0) in G1 = [TyN1; TyN1; TyN1] (0 = b, 1 = c, 2 = a) *)
    cbn [fm_subst up_tm rep_add_hom_phi rep_add rep_add_step tm_subst tm_shift tm_ren].
    change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1.
    change (TmIn FN1 (TmInr TyOne TyN1 (TmVar 0))) with (TmSucc (TmVar 0)).
    set (G1 := [TyN1; TyN1; TyN1]).
    set (b := TmVar 0).
    set (c := TmVar 1).
    set (a := TmVar 2).
    set (ih := FmEq TyN1 (rep_add c (TmAdd a b)) (TmAdd (rep_add c a) (rep_add c b))).
    set (D1 := [ih]).
    assert (HD1 : Forall (wf_fm G1) D1) by (unfold D1, ih, rep_add, rep_add_step, a, b, c, G1; solve_wf).
    assert (Hih : muIPV_nd G1 D1 ih) by (apply ipv_hyp; [reflexivity | exact HD1 | simpl; left; reflexivity]).
    (* LHS step 1: a + S b = S (a + b) *)
    assert (Hadd_s : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd a (TmSucc b)) (TmSucc (TmAdd a b)))).
    { pose proof (ipv_subst_weak [TyN1; TyN1] G1 (scons a (scons b TmVar)) D1
                    (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1)))
                               (TmSucc (TmAdd (TmVar 0) (TmVar 1))))
                    add_succ_r_prv eq_refl HD1) as Hsub.
      cbn [fm_subst tm_subst up_tm] in Hsub.
      change (TmIn FN1 (TmInr TyOne TyN1 (TmVar 0))) with (TmSucc (TmVar 0)) in Hsub.
      change (TmIn FN1 (TmInr TyOne TyN1 (TmAdd (TmVar 2) (TmVar 0)))) with (TmSucc (TmAdd (TmVar 2) (TmVar 0))) in Hsub.
      apply Hsub.
      intros x ty Hx. destruct x as [| [| x]]; [| | destruct x; discriminate];
        simpl in Hx; inversion Hx; subst; unfold a, b, G1; solve_ht. }
    assert (Hlhs1 : muIPV_nd G1 D1 (FmEq TyN1 (rep_add c (TmAdd a (TmSucc b)))
                                              (rep_add c (TmSucc (TmAdd a b))))).
    { apply (ipv_eq_cong G1 D1 TyN1 TyN1 (rep_add (TmVar 2) (TmVar 0))
               (TmAdd a (TmSucc b)) (TmSucc (TmAdd a b))).
      - unfold rep_add, rep_add_step, G1. solve_ht.
      - exact Hadd_s. }
    (* LHS step 2: rep_add c (S (a + b)) = rep_add c (a + b) + c *)
    assert (Hlhs2 : muIPV_nd G1 D1 (FmEq TyN1 (rep_add c (TmSucc (TmAdd a b)))
                                              (TmAdd (rep_add c (TmAdd a b)) c))).
    { pose proof (ipv_subst_weak [TyN1; TyN1] G1 (scons c (scons (TmAdd a b) TmVar)) D1
                    (FmEq TyN1 (rep_add (TmVar 0) (TmSucc (TmVar 1)))
                               (TmAdd (rep_add (TmVar 0) (TmVar 1)) (TmVar 0)))
                    rep_add_succ eq_refl HD1) as Hsub.
      cbn [fm_subst tm_subst up_tm rep_add rep_add_step tm_shift tm_ren] in Hsub.
      change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1 in Hsub.
      change (TmIn FN1 (TmInr TyOne TyN1 (TmAdd (TmVar 2) (TmVar 0)))) with (TmSucc (TmAdd (TmVar 2) (TmVar 0))) in Hsub.
      apply Hsub.
      intros x ty Hx. destruct x as [| [| x]]; [| | destruct x; discriminate];
        simpl in Hx; inversion Hx; subst; unfold a, b, c, G1; solve_ht. }
    (* LHS step 3: (rep_add c (a + b)) + c = (rep_add c a + rep_add c b) + c *)
    assert (Hlhs3 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (rep_add c (TmAdd a b)) c)
                                              (TmAdd (TmAdd (rep_add c a) (rep_add c b)) c))).
    { apply (ipv_eq_cong G1 D1 TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 2))
               (rep_add c (TmAdd a b)) (TmAdd (rep_add c a) (rep_add c b))).
      - unfold G1. solve_ht.
      - exact Hih. }
    (* LHS step 4: (X + Y) + c = X + (Y + c) *)
    assert (Hlhs4 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmAdd (rep_add c a) (rep_add c b)) c)
                                              (TmAdd (rep_add c a) (TmAdd (rep_add c b) c)))).
    { pose proof (ipv_subst_weak [TyN1; TyN1; TyN1] G1
                    (scons (rep_add c a) (scons (rep_add c b) (scons c TmVar))) D1
                    (FmEq TyN1 (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                               (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2))))
                    add_assoc_prv eq_refl HD1) as Hsub.
      cbn [fm_subst tm_subst up_tm] in Hsub. apply Hsub.
      intros x ty Hx. destruct x as [| [| [| x]]]; [| | | destruct x; discriminate];
        simpl in Hx; inversion Hx; subst;
        unfold rep_add, rep_add_step, a, b, c, G1; solve_ht. }
    (* RHS step: rep_add c a + rep_add c (S b) = rep_add c a + (rep_add c b + c) *)
    assert (Hrep_sb : muIPV_nd G1 D1 (FmEq TyN1 (rep_add c (TmSucc b))
                                                (TmAdd (rep_add c b) c))).
    { pose proof (ipv_subst_weak [TyN1; TyN1] G1 (scons c (scons b TmVar)) D1
                    (FmEq TyN1 (rep_add (TmVar 0) (TmSucc (TmVar 1)))
                               (TmAdd (rep_add (TmVar 0) (TmVar 1)) (TmVar 0)))
                    rep_add_succ eq_refl HD1) as Hsub.
      cbn [fm_subst tm_subst up_tm rep_add rep_add_step tm_shift tm_ren] in Hsub.
      change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1 in Hsub.
      change (TmIn FN1 (TmInr TyOne TyN1 (TmVar 0))) with (TmSucc (TmVar 0)) in Hsub.
      apply Hsub.
      intros x ty Hx. destruct x as [| [| x]]; [| | destruct x; discriminate];
        simpl in Hx; inversion Hx; subst; unfold b, c, G1; solve_ht. }
    assert (Hrhs : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (rep_add c a) (rep_add c (TmSucc b)))
                                             (TmAdd (rep_add c a) (TmAdd (rep_add c b) c)))).
    { apply (ipv_eq_cong G1 D1 TyN1 TyN1 (TmAdd (rep_add (TmVar 2) (TmVar 3)) (TmVar 0))
               (rep_add c (TmSucc b)) (TmAdd (rep_add c b) c)).
      - unfold rep_add, rep_add_step, G1. solve_ht.
      - exact Hrep_sb. }
    eapply ipv_eq_trans; [exact Hlhs1 |].
    eapply ipv_eq_trans; [exact Hlhs2 |].
    eapply ipv_eq_trans; [exact Hlhs3 |].
    eapply ipv_eq_trans; [exact Hlhs4 |].
    apply ipv_eq_sym. exact Hrhs.
Qed.

Theorem rep_add_hom :
  fp_prv __fp_ipv [TyN1; TyN1; TyN1]
    (FmEq TyN1 (rep_add (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))
               (TmAdd (rep_add (TmVar 0) (TmVar 1)) (rep_add (TmVar 0) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  pose proof (ipv_subst_nil [TyN1; TyN1; TyN1] G
                (scons (TmVar 2) (scons (TmVar 0) (scons (TmVar 1) TmVar)))
                rep_add_hom_phi rep_add_hom_ind eq_refl) as Hsub.
  cbn [fm_subst tm_subst up_tm rep_add_hom_phi rep_add rep_add_step tm_shift tm_ren] in Hsub.
  change (TmIn FN1 (TmInl TyOne TyN1 TmUnit)) with TmZeroN1 in Hsub.
  apply Hsub.
  intros x a Hx. destruct x as [| [| [| x]]]; [| | | destruct x; discriminate];
    simpl in Hx; inversion Hx; subst; unfold G; solve_ht.
Qed.
