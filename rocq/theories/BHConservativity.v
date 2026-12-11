(** * BHConservativity: Section 7.4: Theorem 7.10(a), conservativity of [\mu S^i_2], [\mu T^i_2] over [S^i_2(\mathsf{PV})], [T^i_2(\mathsf{PV})]. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory
  ExamplesFP SerializationFP FPCompleteness PropReflection Delta0Decidability
  Witnessing ConservativityPV.
From MuPV Require Export BHCircTranslation.

(* ========================================================================= *)
(** *** Theorem 7.10(a), Direction [\mu\mathcal{T} \Rightarrow \mathcal{T}(\mathsf{PV})]:
        Unbounded Induction in [S^i_2(\mathsf{PV})] and [T^i_2(\mathsf{PV})]              *)
(* ========================================================================= *)

Lemma pv1_subst0_var0_ren_up : forall X,
  pv1_fm_subst0 (PVVar 0) (pv1_fm_ren (up_ren S) X) = X.
Proof.
  intros X; unfold pv1_fm_subst0; rewrite pv1_fm_subst_ren.
  transitivity (pv1_fm_subst PVVar X); [apply pv1_fm_subst_ext; intros [|j]; reflexivity | apply pv1_fm_subst_id].
Qed.

Lemma pv1_ren_up_subst_cons : forall b P,
  pv1_fm_ren (up_ren S) (pv1_fm_subst (scons (PVCons b (PVVar 0)) (fun j => PVVar (S j))) P) =
  pv1_fm_subst (scons (PVCons b (PVVar 0)) (fun j => PVVar (S j))) (pv1_fm_ren (up_ren S) P).
Proof.
  intros b P; rewrite pv1_fm_ren_subst, pv1_fm_subst_ren; apply pv1_fm_subst_ext; intros [|j]; reflexivity.
Qed.

Lemma pv1_ren_up_subst_succ : forall P,
  pv1_fm_ren (up_ren S) (pv1_fm_subst (scons (pv_dyadic_succ (PVVar 0)) (fun j => PVVar (S j))) P) =
  pv1_fm_subst (scons (pv_dyadic_succ (PVVar 0)) (fun j => PVVar (S j))) (pv1_fm_ren (up_ren S) P).
Proof.
  intros P; rewrite pv1_fm_ren_subst, pv1_fm_subst_ren; apply pv1_fm_subst_ext; intros [|j]; reflexivity.
Qed.

Lemma pv1_ren_up_subst0_nil : forall P,
  pv1_fm_ren S (pv1_fm_subst0 PVNil P) = pv1_fm_subst0 PVNil (pv1_fm_ren (up_ren S) P).
Proof.
  intros P; unfold pv1_fm_subst0; rewrite pv1_fm_ren_subst, pv1_fm_subst_ren;
    apply pv1_fm_subst_ext; intros [|j]; reflexivity.
Qed.

Lemma pv1_fm_subst_id_ext : forall f A, (forall j, f j = PVVar j) -> pv1_fm_subst f A = A.
Proof.
  intros f A Hf; transitivity (pv1_fm_subst PVVar A); [apply pv1_fm_subst_ext; exact Hf | apply pv1_fm_subst_id].
Qed.

Lemma pv1_fm_subst_shift_ext : forall f A, (forall j, f j = PVVar (S j)) -> pv1_fm_subst f A = pv1_fm_shift A.
Proof.
  intros f A Hf; unfold pv1_fm_shift; rewrite pv1_fm_ren_as_subst; apply pv1_fm_subst_ext; exact Hf.
Qed.

Lemma Forall_map_pv1_shift : forall m D,
  Forall (wf_pv1_fm m) D -> Forall (wf_pv1_fm (S m)) (map pv1_fm_shift D).
Proof.
  intros m D H; induction H as [| A D HA HD IH]; constructor; [| exact IH].
  unfold pv1_fm_shift; eapply wf_pv1_fm_ren; [exact HA | intros; lia].
Qed.

Lemma wf_pv1_ren_up_S : forall m P,
  wf_pv1_fm (S m) P -> wf_pv1_fm (S (S m)) (pv1_fm_ren (up_ren S) P).
Proof.
  intros m P HP; eapply wf_pv1_fm_ren; [exact HP |]; intros [|j] Hj; cbn; lia.
Qed.

Lemma is_pv_Sigma_b_ren : forall i xi P,
  is_pv_Sigma_b i P -> is_pv_Sigma_b i (pv1_fm_ren xi P).
Proof.
  intros i xi P HP; rewrite pv1_fm_ren_as_subst; exact (proj1 is_pv_PH_b_subst i P HP _).
Qed.

Lemma wf_pv_subst_cons_var0 : forall m b j,
  j < S m -> wf_pv_tm (S m) (scons (PVCons b (PVVar 0)) (fun k => PVVar (S k)) j).
Proof. intros m b [|j] Hj; cbn [scons]; [apply WF_PVCons, WF_PVVar; lia | apply WF_PVVar; lia]. Qed.

Lemma wf_pv_subst_succ_var0 : forall m j,
  j < S m -> wf_pv_tm (S m) (scons (pv_dyadic_succ (PVVar 0)) (fun k => PVVar (S k)) j).
Proof. intros m [|j] Hj; cbn [scons]; [apply wf_pv_dyadic_succ, WF_PVVar; lia | apply WF_PVVar; lia]. Qed.

Lemma wf_pv_subst_nil : forall m j,
  j < S m -> wf_pv_tm m (scons PVNil PVVar j).
Proof. intros m [|j] Hj; cbn [scons]; [apply WF_PVNil | apply WF_PVVar; lia]. Qed.

(** Unbounded [\Sigma^b_i\text{-}\mathsf{PIND}] holds in [S^i_2(\mathsf{PV})]. *)
Lemma si2_unbounded_pind : forall i m Delta P,
  Forall (wf_pv1_fm m) Delta ->
  wf_pv1_fm (S m) P ->
  is_pv_Sigma_b i P ->
  si2_pv_nd i m Delta
    (PVImp
      (PVAnd (pv1_fm_subst0 PVNil P)
             (PVForall (PVImp P
                (PVAnd (pv1_fm_subst (scons (PVCons false (PVVar 0)) (fun j => PVVar (S j))) P)
                       (pv1_fm_subst (scons (PVCons true (PVVar 0)) (fun j => PVVar (S j))) P)))))
      (PVForall P)).
Proof.
  intros i m Delta P HD HwP HsP.
  match goal with |- si2_pv_nd _ _ _ (PVImp ?A _) => set (Prem := A) end.
  assert (HwPrem : wf_pv1_fm m Prem).
  { apply WF_PVAnd; [eapply wf_pv1_fm_subst; [exact HwP | apply wf_pv_subst_nil] |].
    apply WF_PVForall, WF_PVImp; [exact HwP |].
    apply WF_PVAnd; (eapply wf_pv1_fm_subst; [exact HwP | apply wf_pv_subst_cons_var0]). }
  apply SI2_ImpI; [exact HwPrem |].
  set (D1 := Prem :: Delta).
  assert (HD1 : Forall (wf_pv1_fm m) D1) by (constructor; [exact HwPrem | exact HD]).
  pose proof (Forall_map_pv1_shift m D1 HD1) as HD1s.
  apply SI2_ForallI; [exact HD1 |].
  pose proof (SI2_PIND i (S m) (map pv1_fm_shift D1) (pv1_fm_ren (up_ren S) P) (PVVar 0) HD1s
                (wf_pv1_ren_up_S m P HwP) (is_pv_Sigma_b_ren i (up_ren S) P HsP)
                (WF_PVVar (S m) 0 ltac:(lia))) as Hind.
  rewrite pv1_subst0_var0_ren_up in Hind.
  eapply SI2_ImpE; [exact Hind |].
  assert (Hprem_sh : si2_pv_nd i (S m) (map pv1_fm_shift D1) (pv1_fm_shift Prem))
    by (apply SI2_Hyp; [exact HD1s | left; reflexivity]).
  unfold Prem, pv1_fm_shift at 2 in Hprem_sh; cbn [pv1_fm_ren] in Hprem_sh.
  rewrite pv1_ren_up_subst0_nil, !pv1_ren_up_subst_cons in Hprem_sh.
  exact Hprem_sh.
Qed.

(** Unbounded [\Sigma^b_i\text{-}\mathsf{IND}] (dyadic successor) holds in [T^i_2(\mathsf{PV})]. *)
Lemma ti2_unbounded_ind : forall i m Delta P,
  Forall (wf_pv1_fm m) Delta ->
  wf_pv1_fm (S m) P ->
  is_pv_Sigma_b i P ->
  ti2_pv_nd i m Delta
    (PVImp
      (PVAnd (pv1_fm_subst0 PVNil P)
             (PVForall (PVImp P (pv1_fm_subst (scons (pv_dyadic_succ (PVVar 0)) (fun j => PVVar (S j))) P))))
      (PVForall P)).
Proof.
  intros i m Delta P HD HwP HsP.
  match goal with |- ti2_pv_nd _ _ _ (PVImp ?A _) => set (Prem := A) end.
  assert (HwPrem : wf_pv1_fm m Prem).
  { apply WF_PVAnd; [eapply wf_pv1_fm_subst; [exact HwP | apply wf_pv_subst_nil] |].
    apply WF_PVForall, WF_PVImp; [exact HwP |].
    eapply wf_pv1_fm_subst; [exact HwP | apply wf_pv_subst_succ_var0]. }
  apply TI2_ImpI; [exact HwPrem |].
  set (D1 := Prem :: Delta).
  assert (HD1 : Forall (wf_pv1_fm m) D1) by (constructor; [exact HwPrem | exact HD]).
  pose proof (Forall_map_pv1_shift m D1 HD1) as HD1s.
  pose proof (Forall_map_pv1_shift (S m) _ HD1s) as HD1ss.
  apply TI2_ForallI; [exact HD1 |].
  pose proof (TI2_IND i (S m) (map pv1_fm_shift D1) (pv1_fm_ren (up_ren S) P) (PVVar 0) HD1s
                (wf_pv1_ren_up_S m P HwP) (is_pv_Sigma_b_ren i (up_ren S) P HsP)
                (WF_PVVar (S m) 0 ltac:(lia))) as Hind.
  rewrite pv1_subst0_var0_ren_up in Hind.
  eapply TI2_ImpE; [exact Hind |].
  assert (Hprem_sh : ti2_pv_nd i (S m) (map pv1_fm_shift D1) (pv1_fm_shift Prem))
    by (apply TI2_Hyp; [exact HD1s | left; reflexivity]).
  unfold Prem, pv1_fm_shift at 2 in Hprem_sh; cbn [pv1_fm_ren] in Hprem_sh.
  rewrite pv1_ren_up_subst0_nil, pv1_ren_up_subst_succ in Hprem_sh.
  apply TI2_AndI; [exact (TI2_AndEL _ _ _ _ _ Hprem_sh) |].
  apply TI2_ForallI; [exact HD1s |].
  pose proof (ti2_pv_nd_ren i (S m) (S (S m)) S _ _ (TI2_AndER _ _ _ _ _ Hprem_sh) (fun j Hj => ltac:(lia))) as Hsh2.
  pose proof (TI2_ForallE i (S (S m)) _ (PVVar 0)
                (pv1_fm_ren (up_ren S)
                   (PVImp (pv1_fm_ren (up_ren S) P)
                          (pv1_fm_subst (scons (pv_dyadic_succ (PVVar 0)) (fun j => PVVar (S j)))
                                        (pv1_fm_ren (up_ren S) P))))
                (WF_PVVar (S (S m)) 0 ltac:(lia)) Hsh2) as Hst.
  rewrite pv1_subst0_var0_ren_up in Hst.
  apply TI2_ImpI; [apply wf_pv1_PVLt_var0_shift, WF_PVVar; lia |].
  apply TI2_WeakHyp with (Delta1 := map (pv1_fm_ren S) (map pv1_fm_shift D1));
    [ constructor; [apply wf_pv1_PVLt_var0_shift, WF_PVVar; lia | exact HD1ss]
    | intros X HX; right; exact HX
    | exact Hst ].
Qed.

(** *** Translation of instances of an unbounded induction formula *)

Lemma pv1_cut_hyps : forall m D Hyps X,
  Forall (wf_pv1_fm m) D ->
  Forall (wf_pv1_fm m) Hyps ->
  (forall A, In A Hyps -> pv1_nd m D A) ->
  pv1_nd m Hyps X ->
  pv1_nd m D X.
Proof.
  intros m D Hyps; induction Hyps as [|A rest IH]; intros X HD Hwf Hpr Hnd.
  - apply PV1_WeakHyp with (Delta1 := []); [exact HD | intros _ [] | exact Hnd].
  - inversion Hwf as [| ? ? HwA Hwrest]; subst.
    apply PV1_ImpE with (Phi := A).
    + apply IH; [exact HD | exact Hwrest | intros B HB; apply Hpr; right; exact HB |].
      exact (PV1_ImpI m rest A X HwA Hnd).
    + apply Hpr; left; reflexivity.
Qed.

Lemma pv1_tr_W2_term_eq : forall G Delta s t,
  forallb is_inhabited G = true ->
  wf_pv_tm (length G) s ->
  tm_subst (dec_ctx_subst G) t = pv_tm_to_tm s ->
  Forall (wf_pv1_fm (length G)) Delta ->
  pv1_nd (length G) Delta (PVEq s (tr_tm_pv G TyW2 t)).
Proof.
  intros G Delta s t Einh Hs Heq HD.
  unfold tr_tm_pv; rewrite Einh, tilde_enc_ap_W2, Heq.
  apply PV1_Eq; [exact HD | exact (pveq_collapse_to_wordop _ s Hs)].
Qed.

Lemma pv1_tr_subst_iff : forall G G2 psi P sub_tm sub_pv,
  wf_ctx G = true ->
  forallb is_inhabited G = true ->
  forallb is_inhabited G2 = true ->
  wf_ctx G2 = true ->
  wf_fm (TyW2 :: G) psi ->
  pv1_nd (S (length G)) (pv_dom_ctx (TyW2 :: G)) (PVIff (tr_fm_pv (TyW2 :: G) psi) P) ->
  (forall x a, nth_error (TyW2 :: G) x = Some a -> has_type G2 (sub_tm x) a) ->
  (forall j, j < S (length G) -> wf_pv_tm (length G2) (sub_pv j)) ->
  (forall j, j < S (length G) ->
     pv1_nd (length G2) (pv_dom_ctx G2) (PVEq (sub_pv j) (tr_pv_sub (TyW2 :: G) G2 sub_tm j))) ->
  (forall A, In A (pv_dom_ctx G) ->
     pv1_nd (length G2) (pv_dom_ctx G2) (pv1_fm_subst (fun j => sub_pv (S j)) A)) ->
  pv1_nd (length G2) (pv_dom_ctx G2)
    (PVIff (tr_fm_pv G2 (fm_subst sub_tm psi)) (pv1_fm_subst sub_pv P)).
Proof.
  intros G G2 psi P sub_tm sub_pv Hctx Einh Einh2 Hctx2 Hwpsi HiffP Hsub Hsubwf Heqs Hdom.
  assert (HcW : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (EinhW : forallb is_inhabited (TyW2 :: G) = true) by (simpl; exact Einh).
  pose proof (wf_pv_dom_ctx G2 Hctx2) as HD2.
  pose proof (wf_pv_dom_ctx (TyW2 :: G) HcW) as HDW; cbn [length] in HDW.
  pose proof (pv1_nd_subst (S (length G)) (length G2) sub_pv _ _ HiffP Hsubwf) as H1.
  assert (H1' : pv1_nd (length G2) (pv_dom_ctx G2)
                  (PVIff (pv1_fm_subst sub_pv (tr_fm_pv (TyW2 :: G) psi)) (pv1_fm_subst sub_pv P))).
  { apply (pv1_cut_hyps (length G2) (pv_dom_ctx G2) (map (pv1_fm_subst sub_pv) (pv_dom_ctx (TyW2 :: G))));
      [exact HD2 | | | exact H1].
    - apply Forall_forall; intros A HA; apply in_map_iff in HA as [B [<- HB]].
      eapply wf_pv1_fm_subst; [exact (proj1 (Forall_forall _ _) HDW B HB) | exact Hsubwf].
    - intros A HA; cbn [pv_dom_ctx map In] in HA; destruct HA as [<- | HA].
      + rewrite pv1_fm_subst_pv_dom; unfold pv_dom; simpl.
        apply PV1_EqI; [exact HD2 | apply Hsubwf; lia].
      + apply in_map_iff in HA as [B [<- HB]]; apply in_map_iff in HB as [C [<- HC]].
        unfold pv1_fm_shift; rewrite pv1_fm_subst_ren; exact (Hdom C HC). }
  pose proof (pv1_tr_fm_subst_all (TyW2 :: G) G2 sub_tm psi EinhW Einh2 Hctx2 Hwpsi Hsub) as H2.
  assert (Hcong : pv1_nd (length G2) (pv_dom_ctx G2)
                    (PVIff (pv1_fm_subst sub_pv (tr_fm_pv (TyW2 :: G) psi))
                           (pv1_fm_subst (tr_pv_sub (TyW2 :: G) G2 sub_tm) (tr_fm_pv (TyW2 :: G) psi)))).
  { apply (pv1_fm_subst_eq_cong (S (length G)) (length G2) (pv_dom_ctx G2));
      [ exact HD2 | exact (wf_tr_fm_pv (TyW2 :: G) psi Hwpsi)
      | intros j Hj; split; [exact (Hsubwf j Hj) | exact (wf_tr_pv_sub (TyW2 :: G) G2 sub_tm j Hsub Hj)]
      | exact Heqs ]. }
  exact (pv1_iff_trans _ _ _ _ _ (pv1_iff_sym _ _ _ _ H2)
           (pv1_iff_trans _ _ _ _ _ (pv1_iff_sym _ _ _ _ Hcong) H1')).
Qed.

Lemma pv1_tr_inst_nil_iff : forall G psi P,
  wf_ctx G = true -> forallb is_inhabited G = true ->
  wf_fm (TyW2 :: G) psi ->
  pv1_nd (S (length G)) (pv_dom_ctx (TyW2 :: G)) (PVIff (tr_fm_pv (TyW2 :: G) psi) P) ->
  pv1_nd (length G) (pv_dom_ctx G)
    (PVIff (tr_fm_pv G (fm_subst0 (TmNil TyTwo) psi)) (pv1_fm_subst0 PVNil P)).
Proof.
  intros G psi P Hctx Einh Hwpsi HiffP.
  pose proof (wf_pv_dom_ctx G Hctx) as HD.
  unfold fm_subst0, pv1_fm_subst0.
  apply (pv1_tr_subst_iff G G psi P); try assumption.
  - intros [|x] a Hx; cbn [nth_error scons] in Hx |- *.
    + inversion Hx; subst a; apply has_type_Nil; [reflexivity | exact Hctx].
    + apply T_Var; [exact Hctx | exact Hx].
  - apply wf_pv_subst_nil.
  - intros [|j] Hj; unfold tr_pv_sub; cbn [nth_error scons].
    + apply pv1_tr_W2_term_eq; [exact Einh | apply WF_PVNil | reflexivity | exact HD].
    + destruct (nth_error G j) as [aj|] eqn:Ej; [| exfalso; apply nth_error_None in Ej; lia].
      exact (pv1_tr_var_eq G j aj Hctx Einh Ej).
  - intros A HA; erewrite pv1_fm_subst_id_ext; [| intro j; reflexivity].
    apply PV1_Hyp; [exact HD | exact HA].
Qed.

Lemma pv1_tr_inst_cons_iff : forall G psi P (b : bool),
  wf_ctx G = true -> forallb is_inhabited G = true ->
  wf_fm (TyW2 :: G) psi ->
  pv1_nd (S (length G)) (pv_dom_ctx (TyW2 :: G)) (PVIff (tr_fm_pv (TyW2 :: G) psi) P) ->
  pv1_nd (S (length G)) (pv_dom_ctx (TyW2 :: G))
    (PVIff (tr_fm_pv (TyW2 :: G)
              (fm_subst (scons (TmCons TyTwo (if b then TmTrue else TmFalse) (TmVar 0)) (fun k => TmVar (S k))) psi))
           (pv1_fm_subst (scons (PVCons b (PVVar 0)) (fun j => PVVar (S j))) P)).
Proof.
  intros G psi P b Hctx Einh Hwpsi HiffP.
  assert (HcW : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (EinhW : forallb is_inhabited (TyW2 :: G) = true) by (simpl; exact Einh).
  pose proof (wf_pv_dom_ctx (TyW2 :: G) HcW) as HDW.
  apply (pv1_tr_subst_iff G (TyW2 :: G) psi P); try assumption.
  - intros [|x] a Hx; cbn [nth_error scons] in Hx |- *.
    + inversion Hx; subst a; apply has_type_Cons;
        [destruct b; [apply has_type_True | apply has_type_False]; exact HcW | apply T_Var; [exact HcW | reflexivity]].
    + apply T_Var; [exact HcW | exact Hx].
  - intros j Hj; exact (wf_pv_subst_cons_var0 (length G) b j Hj).
  - intros [|j] Hj; unfold tr_pv_sub; cbn [nth_error scons].
    + apply pv1_tr_W2_term_eq; [exact EinhW | apply WF_PVCons, WF_PVVar; cbn [length]; lia | | exact HDW].
      destruct b; cbn [tm_subst]; unfold dec_ctx_subst; cbn [nth_error]; try rewrite tilde_dec_ap_W2; reflexivity.
    + destruct (nth_error G j) as [aj|] eqn:Ej; [| exfalso; apply nth_error_None in Ej; lia].
      exact (pv1_tr_var_eq (TyW2 :: G) (S j) aj HcW EinhW Ej).
  - intros A HA; erewrite pv1_fm_subst_shift_ext; [| intro j; reflexivity].
    apply PV1_Hyp; [exact HDW | cbn [pv_dom_ctx]; right; apply in_map; exact HA].
Qed.

Lemma pv1_tr_inst_succ_iff : forall G psi P,
  wf_ctx G = true -> forallb is_inhabited G = true ->
  wf_fm (TyW2 :: G) psi ->
  pv1_nd (S (length G)) (pv_dom_ctx (TyW2 :: G)) (PVIff (tr_fm_pv (TyW2 :: G) psi) P) ->
  pv1_nd (S (length G)) (pv_dom_ctx (TyW2 :: G))
    (PVIff (tr_fm_pv (TyW2 :: G) (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi))
           (pv1_fm_subst (scons (pv_dyadic_succ (PVVar 0)) (fun j => PVVar (S j))) P)).
Proof.
  intros G psi P Hctx Einh Hwpsi HiffP.
  assert (HcW : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (EinhW : forallb is_inhabited (TyW2 :: G) = true) by (simpl; exact Einh).
  pose proof (wf_pv_dom_ctx (TyW2 :: G) HcW) as HDW.
  apply (pv1_tr_subst_iff G (TyW2 :: G) psi P); try assumption.
  - intros [|x] a Hx; cbn [nth_error scons] in Hx |- *.
    + inversion Hx; subst a; apply has_type_DyadicSucc, T_Var; [exact HcW | reflexivity].
    + apply T_Var; [exact HcW | exact Hx].
  - intros j Hj; exact (wf_pv_subst_succ_var0 (length G) j Hj).
  - intros [|j] Hj; unfold tr_pv_sub; cbn [nth_error scons].
    + apply pv1_tr_W2_term_eq; [exact EinhW | apply wf_pv_dyadic_succ, WF_PVVar; cbn [length]; lia | | exact HDW].
      rewrite tm_subst_DyadicSucc; unfold dec_ctx_subst; cbn [nth_error tm_subst]; try rewrite tilde_dec_ap_W2.
      unfold pv_dyadic_succ; cbn [pv_tm_to_tm map]; rewrite tm_subst_DyadicSucc; reflexivity.
    + destruct (nth_error G j) as [aj|] eqn:Ej; [| exfalso; apply nth_error_None in Ej; lia].
      exact (pv1_tr_var_eq (TyW2 :: G) (S j) aj HcW EinhW Ej).
  - intros A HA; erewrite pv1_fm_subst_shift_ext; [| intro j; reflexivity].
    apply PV1_Hyp; [exact HDW | cbn [pv_dom_ctx]; right; apply in_map; exact HA].
Qed.

(** *** Unbounded (guarded) induction schemes on the multi-sorted side *)

Definition UPIND_fm (psi : fm) : fm :=
  FmImp
    (FmAnd (fm_subst0 (TmNil TyTwo) psi)
      (FmForall TyW2
        (FmImp psi
          (FmAnd (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) psi)
                 (fm_subst (scons (TmCons TyTwo TmTrue  (TmVar 0)) (fun k => TmVar (S k))) psi)))))
    (FmForall TyW2 psi).

Definition UDInd_fm (psi : fm) : fm :=
  FmImp
    (FmAnd (fm_subst0 (TmNil TyTwo) psi)
      (FmForall TyW2 (FmImp psi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi))))
    (FmForall TyW2 psi).

Lemma wf_fm_UPIND_fm : forall G psi,
  wf_ctx G = true -> wf_fm (TyW2 :: G) psi -> wf_fm G (UPIND_fm psi).
Proof.
  intros G psi Hctx Hw.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  unfold UPIND_fm; apply WF_Imp.
  - apply WF_And.
    + eapply wf_fm_subst0; [exact Hw | apply has_type_Nil; [reflexivity | exact Hctx]].
    + apply WF_Forall; [reflexivity |]; apply WF_Imp; [exact Hw |].
      apply WF_And.
      * apply wf_fm_subst_cons_var0; [apply has_type_False; exact Hc1 | exact Hw].
      * apply wf_fm_subst_cons_var0; [apply has_type_True; exact Hc1 | exact Hw].
  - apply WF_Forall; [reflexivity | exact Hw].
Qed.

Lemma wf_fm_UDInd_fm : forall G psi,
  wf_ctx G = true -> wf_fm (TyW2 :: G) psi -> wf_fm G (UDInd_fm psi).
Proof.
  intros G psi Hctx Hw.
  unfold UDInd_fm; apply WF_Imp.
  - apply WF_And.
    + eapply wf_fm_subst0; [exact Hw | apply has_type_Nil; [reflexivity | exact Hctx]].
    + apply WF_Forall; [reflexivity |]; apply WF_Imp; [exact Hw |].
      apply wf_fm_subst_succ_var0; [exact Hctx | exact Hw].
  - apply WF_Forall; [reflexivity | exact Hw].
Qed.

Lemma fm_subst0_sub_imp : forall t u X,
  fm_subst0 t (FmImp (FmSub TyW2 TyW2 (TmVar 0) (tm_shift u)) X) =
  FmImp (FmSub TyW2 TyW2 t u) (fm_subst0 t X).
Proof. intros t u X; unfold fm_subst0; cbn [fm_subst]; rewrite tm_subst_scons_shift; reflexivity. Qed.

Lemma fm_subst_up_sub_imp : forall s u X,
  fm_subst (scons s (fun k => TmVar (S k))) (FmImp (FmSub TyW2 TyW2 (TmVar 0) (tm_shift u)) X) =
  FmImp (FmSub TyW2 TyW2 s (tm_shift u)) (fm_subst (scons s (fun k => TmVar (S k))) X).
Proof. intros s u X; cbn [fm_subst]; rewrite tm_subst_up_shift; reflexivity. Qed.

(** Unbounded [\mathsf{PIND}] for the guarded formula [x \sqsubseteq w \to \varphi] yields
    bounded [\mathsf{PIND}] for [\varphi] up to [w], intuitionistically. *)
Lemma upind_imp_pind_nd : forall G w phi,
  has_type G w TyW2 ->
  wf_fm (TyW2 :: G) phi ->
  muIPV_nd G []
    (FmImp (UPIND_fm (FmImp (FmSub TyW2 TyW2 (TmVar 0) (tm_shift w)) phi)) (PIND_fm phi w)).
Proof.
  intros G w phi Hw Hwphi.
  unfold muIPV_nd.
  pose proof (muPV_axiom_wf Intuitionistic) as HAx_wf.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  assert (Hw1 : has_type (TyW2 :: G) (tm_shift w) TyW2) by (apply has_type_weaken; [reflexivity | exact Hw]).
  assert (HNil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  assert (Hc0t : has_type (TyW2 :: G) (TmCons TyTwo TmFalse (TmVar 0)) TyW2)
    by (apply has_type_Cons; [apply has_type_False; exact Hc1 | exact Hv0]).
  assert (Hc1t : has_type (TyW2 :: G) (TmCons TyTwo TmTrue (TmVar 0)) TyW2)
    by (apply has_type_Cons; [apply has_type_True; exact Hc1 | exact Hv0]).
  assert (HwphiF : wf_fm (TyW2 :: G) (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) phi))
    by (apply wf_fm_subst_cons_var0; [apply has_type_False; exact Hc1 | exact Hwphi]).
  assert (HwphiT : wf_fm (TyW2 :: G) (fm_subst (scons (TmCons TyTwo TmTrue (TmVar 0)) (fun k => TmVar (S k))) phi))
    by (apply wf_fm_subst_cons_var0; [apply has_type_True; exact Hc1 | exact Hwphi]).
  assert (HwSub : wf_fm (TyW2 :: G) (FmSub TyW2 TyW2 (TmVar 0) (tm_shift w))) by (apply WF_Sub; assumption).
  set (B := FmImp (FmSub TyW2 TyW2 (TmVar 0) (tm_shift w)) phi).
  assert (HwB : wf_fm (TyW2 :: G) B) by (apply WF_Imp; assumption).
  assert (HwU : wf_fm G (UPIND_fm B)) by (apply wf_fm_UPIND_fm; assumption).
  unfold PIND_fm.
  apply ND_ImpI; [exact HwU |].
  match goal with |- nd_prv _ _ _ _ (FmImp ?A _) => set (Prem := A) end.
  assert (HwPrem : wf_fm G Prem).
  { apply WF_And; [eapply wf_fm_subst0; [exact Hwphi | exact HNil] |].
    unfold FmBForallSub; apply WF_Forall; [reflexivity |]; apply WF_Imp; [exact HwSub |].
    apply WF_And; apply WF_Imp; assumption. }
  apply ND_ImpI; [exact HwPrem |].
  set (D1 := [Prem; UPIND_fm B]).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwPrem | constructor; [exact HwU | constructor]]).
  assert (HPrem : nd_prv Intuitionistic (muPV_axiom Intuitionistic) G D1 Prem)
    by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
  assert (HU : nd_prv Intuitionistic (muPV_axiom Intuitionistic) G D1 (UPIND_fm B))
    by (apply ND_Hyp; [exact Hctx | exact HD1 | right; left; reflexivity]).
  (* Base case: B[nil]. *)
  assert (Hbase : nd_prv Intuitionistic (muPV_axiom Intuitionistic) G D1 (fm_subst0 (TmNil TyTwo) B)).
  { unfold B; rewrite fm_subst0_sub_imp.
    apply ND_ImpI; [apply WF_Sub; assumption |].
    apply (nd_weaken1 _ _ HAx_wf); [apply WF_Sub; assumption |].
    exact (ND_AndE1 _ _ _ _ _ _ HPrem). }
  (* Step case. *)
  assert (Hstep : nd_prv Intuitionistic (muPV_axiom Intuitionistic) G D1
            (FmForall TyW2 (FmImp B
              (FmAnd (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) B)
                     (fm_subst (scons (TmCons TyTwo TmTrue (TmVar 0)) (fun k => TmVar (S k))) B))))).
  { apply ND_ForallI; [reflexivity | exact Hctx | exact HD1 |].
    set (D2 := map fm_shift D1).
    assert (HD2 : Forall (wf_fm (TyW2 :: G)) D2) by (apply Forall_map_fm_shift; [reflexivity | exact HD1]).
    apply ND_ImpI; [exact HwB |].
    set (D3 := B :: D2).
    assert (HD3 : Forall (wf_fm (TyW2 :: G)) D3) by (constructor; [exact HwB | exact HD2]).
    assert (HPs : nd_prv Intuitionistic (muPV_axiom Intuitionistic) (TyW2 :: G) D3
                    (FmForall TyW2 (fm_ren (up_ren S)
                      (FmImp (FmSub TyW2 TyW2 (TmVar 0) (tm_shift w))
                        (FmAnd (FmImp phi (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) phi))
                               (FmImp phi (fm_subst (scons (TmCons TyTwo TmTrue (TmVar 0)) (fun k => TmVar (S k))) phi))))))).
    { apply ND_WeakHyp with (Delta1 := D2); [exact HD3 | intros f Hf; right; exact Hf |].
      exact (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_AndE2 _ _ _ _ _ _ HPrem)). }
    pose proof (ND_ForallE _ _ (TyW2 :: G) D3 TyW2 _ (TmVar 0) Hv0 HPs) as HPs0.
    rewrite fm_subst0_var0_ren_up in HPs0.
    assert (HB3 : nd_prv Intuitionistic (muPV_axiom Intuitionistic) (TyW2 :: G) D3 B)
      by (apply ND_Hyp; [exact Hc1 | exact HD3 | left; reflexivity]).
    unfold B; rewrite !fm_subst_up_sub_imp.
    apply ND_AndI.
    - assert (HwS : wf_fm (TyW2 :: G) (FmSub TyW2 TyW2 (TmCons TyTwo TmFalse (TmVar 0)) (tm_shift w)))
        by (apply WF_Sub; assumption).
      apply ND_ImpI; [exact HwS |].
      set (D4 := FmSub TyW2 TyW2 (TmCons TyTwo TmFalse (TmVar 0)) (tm_shift w) :: D3).
      assert (HD4 : Forall (wf_fm (TyW2 :: G)) D4) by (constructor; [exact HwS | exact HD3]).
      assert (Hx : nd_prv Intuitionistic (muPV_axiom Intuitionistic) (TyW2 :: G) D4
                     (FmSub TyW2 TyW2 (TmVar 0) (tm_shift w))).
      { eapply ipv_sub_trans;
          [ exact (tl_sub_cons_nd (TyW2 :: G) D4 TyTwo TmFalse (TmVar 0) HD4 (has_type_False _ Hc1) Hv0)
          | apply ND_Hyp; [exact Hc1 | exact HD4 | left; reflexivity] ]. }
      pose proof (ND_ImpE _ _ _ _ _ _ (nd_weaken1 _ _ HAx_wf _ _ _ _ HwS HB3) Hx) as Hphi.
      pose proof (ND_ImpE _ _ _ _ _ _ (nd_weaken1 _ _ HAx_wf _ _ _ _ HwS HPs0) Hx) as Hand.
      exact (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hand) Hphi).
    - assert (HwS : wf_fm (TyW2 :: G) (FmSub TyW2 TyW2 (TmCons TyTwo TmTrue (TmVar 0)) (tm_shift w)))
        by (apply WF_Sub; assumption).
      apply ND_ImpI; [exact HwS |].
      set (D4 := FmSub TyW2 TyW2 (TmCons TyTwo TmTrue (TmVar 0)) (tm_shift w) :: D3).
      assert (HD4 : Forall (wf_fm (TyW2 :: G)) D4) by (constructor; [exact HwS | exact HD3]).
      assert (Hx : nd_prv Intuitionistic (muPV_axiom Intuitionistic) (TyW2 :: G) D4
                     (FmSub TyW2 TyW2 (TmVar 0) (tm_shift w))).
      { eapply ipv_sub_trans;
          [ exact (tl_sub_cons_nd (TyW2 :: G) D4 TyTwo TmTrue (TmVar 0) HD4 (has_type_True _ Hc1) Hv0)
          | apply ND_Hyp; [exact Hc1 | exact HD4 | left; reflexivity] ]. }
      pose proof (ND_ImpE _ _ _ _ _ _ (nd_weaken1 _ _ HAx_wf _ _ _ _ HwS HB3) Hx) as Hphi.
      pose proof (ND_ImpE _ _ _ _ _ _ (nd_weaken1 _ _ HAx_wf _ _ _ _ HwS HPs0) Hx) as Hand.
      exact (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hand) Hphi). }
  unfold UPIND_fm in HU.
  pose proof (ND_ImpE _ _ _ _ _ _ HU (ND_AndI _ _ _ _ _ _ Hbase Hstep)) as HallB.
  pose proof (ND_ForallE _ _ G D1 TyW2 B w Hw HallB) as HBw.
  unfold B in HBw; rewrite fm_subst0_sub_imp in HBw.
  exact (ND_ImpE _ _ _ _ _ _ HBw (sub_refl_nd TyW2 G D1 w eq_refl HD1 Hw)).
Qed.

(** Unbounded dyadic-successor induction for the guarded formula [x \le w \to \varphi]
    yields the bounded dyadic induction axiom of [\mu T^i_2] for [\varphi], intuitionistically. *)
Lemma udind_imp_dind_nd : forall G w phi,
  has_type G w TyW2 ->
  wf_fm (TyW2 :: G) phi ->
  muIPV_nd G []
    (FmImp (UDInd_fm (FmImp (FmDyadicLe (TmVar 0) (tm_shift w)) phi)) (DyadicInd_fm phi w)).
Proof.
  intros G w phi Hw Hwphi.
  unfold muIPV_nd.
  pose proof (muPV_axiom_wf Intuitionistic) as HAx_wf.
  assert (HAx_base : forall G0 psi, muPV_axiom Intuitionistic G0 psi -> muPV_axiom Intuitionistic G0 psi)
    by (intros; assumption).
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hv0 : has_type (TyW2 :: G) (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  assert (Hw1 : has_type (TyW2 :: G) (tm_shift w) TyW2) by (apply has_type_weaken; [reflexivity | exact Hw]).
  assert (Hsv0 : has_type (TyW2 :: G) (TmDyadicSucc (TmVar 0)) TyW2) by (apply has_type_DyadicSucc; exact Hv0).
  assert (HNil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  assert (HwLe : wf_fm (TyW2 :: G) (FmDyadicLe (TmVar 0) (tm_shift w))) by (apply wf_fm_DyadicLe; assumption).
  assert (Hwsphi : wf_fm (TyW2 :: G) (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi))
    by (apply wf_fm_subst_succ_var0; [exact Hctx | exact Hwphi]).
  set (B := FmImp (FmDyadicLe (TmVar 0) (tm_shift w)) phi).
  assert (HwB : wf_fm (TyW2 :: G) B) by (apply WF_Imp; assumption).
  assert (HwU : wf_fm G (UDInd_fm B)) by (apply wf_fm_UDInd_fm; assumption).
  unfold DyadicInd_fm.
  apply ND_ImpI; [exact HwU |].
  match goal with |- nd_prv _ _ _ _ (FmImp ?A _) => set (Prem := A) end.
  assert (HwPrem : wf_fm G Prem).
  { apply WF_And; [eapply wf_fm_subst0; [exact Hwphi | exact HNil] |].
    apply wf_fm_BForallDyadicLe; [exact Hw | apply WF_Imp; assumption]. }
  apply ND_ImpI; [exact HwPrem |].
  set (D1 := [Prem; UDInd_fm B]).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwPrem | constructor; [exact HwU | constructor]]).
  assert (HPrem : nd_prv Intuitionistic (muPV_axiom Intuitionistic) G D1 Prem)
    by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
  assert (HU : nd_prv Intuitionistic (muPV_axiom Intuitionistic) G D1 (UDInd_fm B))
    by (apply ND_Hyp; [exact Hctx | exact HD1 | right; left; reflexivity]).
  assert (Hbase : nd_prv Intuitionistic (muPV_axiom Intuitionistic) G D1 (fm_subst0 (TmNil TyTwo) B)).
  { unfold B; rewrite fm_subst0_le_imp.
    apply ND_ImpI; [apply wf_fm_DyadicLe; assumption |].
    apply (nd_weaken1 _ _ HAx_wf); [apply wf_fm_DyadicLe; assumption |].
    exact (ND_AndE1 _ _ _ _ _ _ HPrem). }
  assert (Hstep : nd_prv Intuitionistic (muPV_axiom Intuitionistic) G D1
            (FmForall TyW2 (FmImp B (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) B)))).
  { apply ND_ForallI; [reflexivity | exact Hctx | exact HD1 |].
    set (D2 := map fm_shift D1).
    assert (HD2 : Forall (wf_fm (TyW2 :: G)) D2) by (apply Forall_map_fm_shift; [reflexivity | exact HD1]).
    apply ND_ImpI; [exact HwB |].
    set (D3 := B :: D2).
    assert (HD3 : Forall (wf_fm (TyW2 :: G)) D3) by (constructor; [exact HwB | exact HD2]).
    assert (HPs : nd_prv Intuitionistic (muPV_axiom Intuitionistic) (TyW2 :: G) D3
                    (FmBForallDyadicLe (tm_ren S w)
                      (fm_ren (up_ren S) (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi))))).
    { apply ND_WeakHyp with (Delta1 := D2); [exact HD3 | intros f Hf; right; exact Hf |].
      rewrite <- fm_ren_BForallDyadicLe.
      exact (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_AndE2 _ _ _ _ _ _ HPrem)). }
    assert (HB3 : nd_prv Intuitionistic (muPV_axiom Intuitionistic) (TyW2 :: G) D3 B)
      by (apply ND_Hyp; [exact Hc1 | exact HD3 | left; reflexivity]).
    unfold B; rewrite fm_subst_succ_le_imp.
    assert (HwS : wf_fm (TyW2 :: G) (FmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift w)))
      by (apply wf_fm_DyadicLe; assumption).
    apply ND_ImpI; [exact HwS |].
    set (D4 := FmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift w) :: D3).
    assert (HD4 : Forall (wf_fm (TyW2 :: G)) D4) by (constructor; [exact HwS | exact HD3]).
    assert (Hx : nd_prv Intuitionistic (muPV_axiom Intuitionistic) (TyW2 :: G) D4
                   (FmDyadicLe (TmVar 0) (tm_shift w))).
    { exact (dyadic_le_trans_nd (TyW2 :: G) D4 (TmVar 0) (TmDyadicSucc (TmVar 0)) (tm_shift w) HD4 Hv0 Hsv0 Hw1
               (dyadic_le_self_succ_nd (TyW2 :: G) D4 (TmVar 0) HD4 Hv0)
               (ND_Hyp _ _ (TyW2 :: G) D4 _ Hc1 HD4 (or_introl eq_refl))). }
    pose proof (ND_ImpE _ _ _ _ _ _ (nd_weaken1 _ _ HAx_wf _ _ _ _ HwS HB3) Hx) as Hphi.
    pose proof (nd_bforall_dyadic_le_elim Intuitionistic (muPV_axiom Intuitionistic) HAx_wf HAx_base
                  (TyW2 :: G) D4 (TmVar 0) (tm_ren S w) _ HD4 Hv0 Hw1
                  (nd_weaken1 _ _ HAx_wf _ _ _ _ HwS HPs) Hx) as Hst.
    rewrite fm_subst0_var0_ren_up in Hst.
    exact (ND_ImpE _ _ _ _ _ _ Hst Hphi). }
  unfold UDInd_fm in HU.
  pose proof (ND_ImpE _ _ _ _ _ _ HU (ND_AndI _ _ _ _ _ _ Hbase Hstep)) as HallB.
  apply (nd_bforall_dyadic_le_intro Intuitionistic (muPV_axiom Intuitionistic) G D1 w phi HD1 Hw).
  set (D5 := FmDyadicLe (TmVar 0) (tm_shift w) :: FmPrec (TmVar 0) (tm_shift w) :: map fm_shift D1).
  assert (HD5 : Forall (wf_fm (TyW2 :: G)) D5).
  { constructor; [exact HwLe |]; constructor; [apply (wf_fm_Prec _ TyW2 TyW2); assumption |].
    apply Forall_map_fm_shift; [reflexivity | exact HD1]. }
  assert (HallB5 : nd_prv Intuitionistic (muPV_axiom Intuitionistic) (TyW2 :: G) D5
                     (FmForall TyW2 (fm_ren (up_ren S) B))).
  { apply ND_WeakHyp with (Delta1 := map fm_shift D1); [exact HD5 | intros f Hf; right; right; exact Hf |].
    exact (ND_Weak _ _ _ _ TyW2 _ eq_refl HallB). }
  pose proof (ND_ForallE _ _ (TyW2 :: G) D5 TyW2 _ (TmVar 0) Hv0 HallB5) as HB5.
  rewrite fm_subst0_var0_ren_up in HB5.
  exact (ND_ImpE _ _ _ _ _ _ HB5 (ND_Hyp _ _ (TyW2 :: G) D5 _ Hc1 HD5 (or_introl eq_refl))).
Qed.

(** Unbounded-induction axiomatisations [\mu S^i_2 = \mu\mathsf{PV} + \Sigma^\prec_i\text{-}\mathsf{UPIND}]
    and [\mu T^i_2 = \mu\mathsf{PV} + \Sigma^\prec_i\text{-}\mathsf{UIND}], auxiliary to the proof. *)
Inductive muSi2_UPIND_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_UPIND_Base : forall G phi,
    muPV_axiom Classical G phi -> muSi2_UPIND_axiom i G phi
| Ax_UPIND_Ind : forall G psi,
    wf_ctx G = true -> wf_fm (TyW2 :: G) psi -> is_SigmaPrec i psi ->
    muSi2_UPIND_axiom i G (UPIND_fm psi).

Definition muSi2_UPIND_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Classical (muSi2_UPIND_axiom i).

Lemma muSi2_UPIND_axiom_wf : forall i G phi, muSi2_UPIND_axiom i G phi -> wf_fm G phi.
Proof.
  intros i G phi [G0 psi Hbase | G0 psi Hctx Hw _].
  - apply muPV_axiom_wf with (m := Classical); exact Hbase.
  - apply wf_fm_UPIND_fm; assumption.
Qed.

Inductive muTi2_UDInd_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_UDInd_Base : forall G phi,
    muPV_axiom Classical G phi -> muTi2_UDInd_axiom i G phi
| Ax_UDInd_Ind : forall G psi,
    wf_ctx G = true -> wf_fm (TyW2 :: G) psi -> is_SigmaPrec i psi ->
    muTi2_UDInd_axiom i G (UDInd_fm psi).

Definition muTi2_UDInd_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Classical (muTi2_UDInd_axiom i).

Lemma muTi2_UDInd_axiom_wf : forall i G phi, muTi2_UDInd_axiom i G phi -> wf_fm G phi.
Proof.
  intros i G phi [G0 psi Hbase | G0 psi Hctx Hw _].
  - apply muPV_axiom_wf with (m := Classical); exact Hbase.
  - apply wf_fm_UDInd_fm; assumption.
Qed.

Lemma is_SigmaPrec_guard_imp : forall i g phi,
  is_Delta0 g -> is_SigmaPrec i phi -> is_SigmaPrec i (FmImp g phi).
Proof.
  intros [|i] g phi Hg Hs.
  - apply SP_Zero, D0_Imp; [exact Hg | inversion Hs; assumption].
  - apply SP_Imp; [exact (proj2 (is_Delta0_in_PH (S i) g Hg)) | exact Hs].
Qed.

Lemma ipv_to_hilbert_cl : forall (Ax : ctx -> fm -> Prop),
  (forall G0 psi, muPV_axiom Classical G0 psi -> Ax G0 psi) ->
  forall G phi, muIPV_nd G [] phi -> hilbert_prv Classical Ax G phi.
Proof.
  intros Ax Hbase G phi H.
  apply (hilbert_ax_mono Classical (muPV_axiom Classical) Ax G phi Hbase).
  exact (muIPV_to_muPV G phi (ipv_to_prv G phi H)).
Qed.

Lemma muSi2_PIND_to_UPIND : forall i G chi,
  muSi2_PIND_prv i G chi -> muSi2_UPIND_prv i G chi.
Proof.
  intros i; unfold muSi2_PIND_prv, muSi2_UPIND_prv; apply cl_hilbert_transfer.
  intros G0 psi [G1 phi Hbase | G1 w phi Hw Hwphi Hsig].
  - apply H_Ax, Ax_UPIND_Base; exact Hbase.
  - pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    assert (Hc1 : wf_ctx (TyW2 :: G1) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (HwB : wf_fm (TyW2 :: G1) (FmImp (FmSub TyW2 TyW2 (TmVar 0) (tm_shift w)) phi)).
    { apply WF_Imp; [| exact Hwphi].
      apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; [reflexivity | exact Hw]]. }
    apply (H_MP _ _ _ (UPIND_fm (FmImp (FmSub TyW2 TyW2 (TmVar 0) (tm_shift w)) phi))).
    + apply H_Ax, Ax_UPIND_Ind; [exact Hctx | exact HwB | apply is_SigmaPrec_guard_imp; [apply D0_Sub | exact Hsig]].
    + apply ipv_to_hilbert_cl; [intros G2 p Hp; apply Ax_UPIND_Base; exact Hp |].
      apply upind_imp_pind_nd; assumption.
Qed.

Lemma muTi2_to_UDInd : forall i G chi,
  muTi2_prv i G chi -> muTi2_UDInd_prv i G chi.
Proof.
  intros i; unfold muTi2_prv, muTi2_UDInd_prv; apply cl_hilbert_transfer.
  intros G0 psi [G1 phi Hbase | G1 w phi Hw Hwphi Hsig].
  - apply H_Ax, Ax_UDInd_Base; exact Hbase.
  - pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    assert (Hc1 : wf_ctx (TyW2 :: G1) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (HwB : wf_fm (TyW2 :: G1) (FmImp (FmDyadicLe (TmVar 0) (tm_shift w)) phi)).
    { apply WF_Imp; [| exact Hwphi].
      apply wf_fm_DyadicLe; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; [reflexivity | exact Hw]]. }
    apply (H_MP _ _ _ (UDInd_fm (FmImp (FmDyadicLe (TmVar 0) (tm_shift w)) phi))).
    + apply H_Ax, Ax_UDInd_Ind; [exact Hctx | exact HwB |].
      apply is_SigmaPrec_guard_imp; [unfold FmDyadicLe; apply D0_Eq | exact Hsig].
    + apply ipv_to_hilbert_cl; [intros G2 p Hp; apply Ax_UDInd_Base; exact Hp |].
      apply udind_imp_dind_nd; assumption.
Qed.

(** *** The [(-)^*]-translation of unbounded induction axioms *)

Lemma wf_pv1_imp_inv : forall m A B, wf_pv1_fm m (PVImp A B) -> wf_pv1_fm m A /\ wf_pv1_fm m B.
Proof. intros m A B H; inversion H; subst; split; assumption. Qed.

Lemma pv1_from_domW : forall m D Dx X,
  Forall (wf_pv1_fm (S m)) Dx ->
  (forall A, In A (map pv1_fm_shift D) -> In A Dx) ->
  pv1_nd (S m) (pv_dom TyW2 (PVVar 0) :: map pv1_fm_shift D) X ->
  pv1_nd (S m) Dx X.
Proof.
  intros m D Dx X HDx Hincl H.
  apply PV1_ImpE with (Phi := pv_dom TyW2 (PVVar 0)).
  - apply PV1_WeakHyp with (Delta1 := map pv1_fm_shift D); [exact HDx | exact Hincl |].
    apply PV1_ImpI; [apply wf_pv_dom; [reflexivity | apply WF_PVVar; lia] | exact H].
  - unfold pv_dom; simpl; apply PV1_EqI; [exact HDx | apply WF_PVVar; lia].
Qed.

Lemma si2_iff_el : forall i m D A B, si2_pv_nd i m D (PVIff A B) -> si2_pv_nd i m D A -> si2_pv_nd i m D B.
Proof. intros i m D A B H Ha; eapply SI2_ImpE; [eapply SI2_AndEL; exact H | exact Ha]. Qed.

Lemma si2_iff_er : forall i m D A B, si2_pv_nd i m D (PVIff A B) -> si2_pv_nd i m D B -> si2_pv_nd i m D A.
Proof. intros i m D A B H Hb; eapply SI2_ImpE; [eapply SI2_AndER; exact H | exact Hb]. Qed.

Lemma ti2_iff_el : forall i m D A B, ti2_pv_nd i m D (PVIff A B) -> ti2_pv_nd i m D A -> ti2_pv_nd i m D B.
Proof. intros i m D A B H Ha; eapply TI2_ImpE; [eapply TI2_AndEL; exact H | exact Ha]. Qed.

Lemma ti2_iff_er : forall i m D A B, ti2_pv_nd i m D (PVIff A B) -> ti2_pv_nd i m D B -> ti2_pv_nd i m D A.
Proof. intros i m D A B H Hb; eapply TI2_ImpE; [eapply TI2_AndER; exact H | exact Hb]. Qed.

Lemma si2_tr_UPIND : forall i G psi,
  wf_ctx G = true -> wf_fm (TyW2 :: G) psi -> is_SigmaPrec i psi ->
  si2_pv_nd i (length G) (pv_dom_ctx G) (tr_fm_pv G (UPIND_fm psi)).
Proof.
  intros i G psi Hctx Hwpsi Hsig.
  pose proof (wf_pv_dom_ctx G Hctx) as HDG.
  pose proof (wf_tr_fm_pv G _ (wf_fm_UPIND_fm G psi Hctx Hwpsi)) as HwT.
  destruct (forallb is_inhabited G) eqn:Einh.
  2: { apply SI2_BotE; [exact HwT | apply pv1_nd_to_si2_pv, uninhabited_ctx_pv_dom_bot; assumption]. }
  destruct (proj1 PH_Prec_to_pv_PH_b i psi Hsig (TyW2 :: G) Hwpsi) as [P [HsP [HwP HiffP]]].
  cbn [length] in HwP, HiffP.
  pose proof (pv1_tr_inst_nil_iff G psi P Hctx Einh Hwpsi HiffP) as F0.
  pose proof (pv1_tr_inst_cons_iff G psi P false Hctx Einh Hwpsi HiffP) as FF.
  pose proof (pv1_tr_inst_cons_iff G psi P true Hctx Einh Hwpsi HiffP) as FT.
  pose proof (si2_unbounded_pind i (length G) (pv_dom_ctx G) P HDG HwP HsP) as HU.
  assert (Hv0 : wf_pv_tm (S (length G)) (PVVar 0)) by (apply WF_PVVar; lia).
  unfold UPIND_fm in HwT |- *; cbn [tr_fm_pv] in HwT |- *.
  destruct (wf_pv1_imp_inv _ _ _ HwT) as [HwPremT _].
  match goal with |- si2_pv_nd _ _ _ (PVImp ?A _) => set (PremT := A) in * end.
  apply SI2_ImpI; [exact HwPremT |].
  set (D1 := PremT :: pv_dom_ctx G).
  assert (HD1 : Forall (wf_pv1_fm (length G)) D1) by (constructor; [exact HwPremT | exact HDG]).
  pose proof (Forall_map_pv1_shift _ _ HD1) as HD1s.
  assert (HPremT : si2_pv_nd i (length G) D1 PremT) by (apply SI2_Hyp; [exact HD1 | left; reflexivity]).
  assert (HallP : si2_pv_nd i (length G) D1 (PVForall P)).
  { eapply SI2_ImpE;
      [ apply SI2_WeakHyp with (Delta1 := pv_dom_ctx G); [exact HD1 | intros X HX; right; exact HX | exact HU] |].
    apply SI2_AndI.
    - eapply si2_iff_el;
        [ apply pv1_nd_to_si2_pv; apply PV1_WeakHyp with (Delta1 := pv_dom_ctx G);
            [exact HD1 | intros X HX; right; exact HX | exact F0]
        | exact (SI2_AndEL _ _ _ _ _ HPremT) ].
    - apply SI2_ForallI; [exact HD1 |].
      apply SI2_ImpI; [exact HwP |].
      set (D3 := P :: map pv1_fm_shift D1).
      assert (HD3 : Forall (wf_pv1_fm (S (length G))) D3) by (constructor; [exact HwP | exact HD1s]).
      assert (Hincl : forall A, In A (map pv1_fm_shift (pv_dom_ctx G)) -> In A D3)
        by (intros A HA; right; right; exact HA).
      pose proof (pv1_nd_to_si2_pv i _ _ _ (pv1_from_domW _ (pv_dom_ctx G) D3 _ HD3 Hincl HiffP)) as HiffP3.
      pose proof (si2_iff_er _ _ _ _ _ HiffP3 (SI2_Hyp i _ D3 P HD3 (or_introl eq_refl))) as HT.
      assert (HPs : si2_pv_nd i (S (length G)) D3 (pv1_fm_shift PremT))
        by (apply SI2_Hyp; [exact HD3 | right; left; reflexivity]).
      pose proof (SI2_ForallE i (S (length G)) D3 (PVVar 0)
                    (pv1_fm_ren (up_ren S)
                      (PVImp (pv_dom TyW2 (PVVar 0))
                        (PVImp (tr_fm_pv (TyW2 :: G) psi)
                          (PVAnd (tr_fm_pv (TyW2 :: G)
                                    (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) psi))
                                 (tr_fm_pv (TyW2 :: G)
                                    (fm_subst (scons (TmCons TyTwo TmTrue (TmVar 0)) (fun k => TmVar (S k))) psi))))))
                    Hv0 (SI2_AndER _ _ _ _ _ HPs)) as HZ.
      rewrite pv1_subst0_var0_ren_up in HZ.
      assert (Hdom3 : si2_pv_nd i (S (length G)) D3 (pv_dom TyW2 (PVVar 0)))
        by (unfold pv_dom; simpl; apply SI2_EqI; [exact HD3 | exact Hv0]).
      pose proof (SI2_ImpE _ _ _ _ _ (SI2_ImpE _ _ _ _ _ HZ Hdom3) HT) as Hboth.
      apply SI2_AndI.
      + eapply si2_iff_el;
          [ exact (pv1_nd_to_si2_pv i _ _ _ (pv1_from_domW _ (pv_dom_ctx G) D3 _ HD3 Hincl FF))
          | exact (SI2_AndEL _ _ _ _ _ Hboth) ].
      + eapply si2_iff_el;
          [ exact (pv1_nd_to_si2_pv i _ _ _ (pv1_from_domW _ (pv_dom_ctx G) D3 _ HD3 Hincl FT))
          | exact (SI2_AndER _ _ _ _ _ Hboth) ]. }
  apply SI2_ForallI; [exact HD1 |].
  assert (Hwdom : wf_pv1_fm (S (length G)) (pv_dom TyW2 (PVVar 0))) by (apply wf_pv_dom; [reflexivity | exact Hv0]).
  apply SI2_ImpI; [exact Hwdom |].
  set (D4 := pv_dom TyW2 (PVVar 0) :: map pv1_fm_shift D1).
  assert (HD4 : Forall (wf_pv1_fm (S (length G))) D4) by (constructor; [exact Hwdom | exact HD1s]).
  assert (Hincl4 : forall A, In A (map pv1_fm_shift (pv_dom_ctx G)) -> In A D4)
    by (intros A HA; right; right; exact HA).
  pose proof (si2_pv_nd_ren i (length G) (S (length G)) S _ _ HallP (fun j Hj => ltac:(lia))) as HallP1.
  pose proof (SI2_ForallE i (S (length G)) _ (PVVar 0) (pv1_fm_ren (up_ren S) P) Hv0 HallP1) as HP1.
  rewrite pv1_subst0_var0_ren_up in HP1.
  eapply si2_iff_er; [exact (pv1_nd_to_si2_pv i _ _ _ (pv1_from_domW _ (pv_dom_ctx G) D4 _ HD4 Hincl4 HiffP)) |].
  apply SI2_WeakHyp with (Delta1 := map (pv1_fm_ren S) D1); [exact HD4 | intros X HX; right; exact HX | exact HP1].
Qed.

Lemma ti2_tr_UDInd : forall i G psi,
  wf_ctx G = true -> wf_fm (TyW2 :: G) psi -> is_SigmaPrec i psi ->
  ti2_pv_nd i (length G) (pv_dom_ctx G) (tr_fm_pv G (UDInd_fm psi)).
Proof.
  intros i G psi Hctx Hwpsi Hsig.
  pose proof (wf_pv_dom_ctx G Hctx) as HDG.
  pose proof (wf_tr_fm_pv G _ (wf_fm_UDInd_fm G psi Hctx Hwpsi)) as HwT.
  destruct (forallb is_inhabited G) eqn:Einh.
  2: { apply TI2_BotE; [exact HwT | apply pv1_nd_to_ti2_pv, uninhabited_ctx_pv_dom_bot; assumption]. }
  destruct (proj1 PH_Prec_to_pv_PH_b i psi Hsig (TyW2 :: G) Hwpsi) as [P [HsP [HwP HiffP]]].
  cbn [length] in HwP, HiffP.
  pose proof (pv1_tr_inst_nil_iff G psi P Hctx Einh Hwpsi HiffP) as F0.
  pose proof (pv1_tr_inst_succ_iff G psi P Hctx Einh Hwpsi HiffP) as FS.
  pose proof (ti2_unbounded_ind i (length G) (pv_dom_ctx G) P HDG HwP HsP) as HU.
  assert (Hv0 : wf_pv_tm (S (length G)) (PVVar 0)) by (apply WF_PVVar; lia).
  unfold UDInd_fm in HwT |- *; cbn [tr_fm_pv] in HwT |- *.
  destruct (wf_pv1_imp_inv _ _ _ HwT) as [HwPremT _].
  match goal with |- ti2_pv_nd _ _ _ (PVImp ?A _) => set (PremT := A) in * end.
  apply TI2_ImpI; [exact HwPremT |].
  set (D1 := PremT :: pv_dom_ctx G).
  assert (HD1 : Forall (wf_pv1_fm (length G)) D1) by (constructor; [exact HwPremT | exact HDG]).
  pose proof (Forall_map_pv1_shift _ _ HD1) as HD1s.
  assert (HPremT : ti2_pv_nd i (length G) D1 PremT) by (apply TI2_Hyp; [exact HD1 | left; reflexivity]).
  assert (HallP : ti2_pv_nd i (length G) D1 (PVForall P)).
  { eapply TI2_ImpE;
      [ apply TI2_WeakHyp with (Delta1 := pv_dom_ctx G); [exact HD1 | intros X HX; right; exact HX | exact HU] |].
    apply TI2_AndI.
    - eapply ti2_iff_el;
        [ apply pv1_nd_to_ti2_pv; apply PV1_WeakHyp with (Delta1 := pv_dom_ctx G);
            [exact HD1 | intros X HX; right; exact HX | exact F0]
        | exact (TI2_AndEL _ _ _ _ _ HPremT) ].
    - apply TI2_ForallI; [exact HD1 |].
      apply TI2_ImpI; [exact HwP |].
      set (D3 := P :: map pv1_fm_shift D1).
      assert (HD3 : Forall (wf_pv1_fm (S (length G))) D3) by (constructor; [exact HwP | exact HD1s]).
      assert (Hincl : forall A, In A (map pv1_fm_shift (pv_dom_ctx G)) -> In A D3)
        by (intros A HA; right; right; exact HA).
      pose proof (pv1_nd_to_ti2_pv i _ _ _ (pv1_from_domW _ (pv_dom_ctx G) D3 _ HD3 Hincl HiffP)) as HiffP3.
      pose proof (ti2_iff_er _ _ _ _ _ HiffP3 (TI2_Hyp i _ D3 P HD3 (or_introl eq_refl))) as HT.
      assert (HPs : ti2_pv_nd i (S (length G)) D3 (pv1_fm_shift PremT))
        by (apply TI2_Hyp; [exact HD3 | right; left; reflexivity]).
      pose proof (TI2_ForallE i (S (length G)) D3 (PVVar 0)
                    (pv1_fm_ren (up_ren S)
                      (PVImp (pv_dom TyW2 (PVVar 0))
                        (PVImp (tr_fm_pv (TyW2 :: G) psi)
                          (tr_fm_pv (TyW2 :: G)
                             (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) psi)))))
                    Hv0 (TI2_AndER _ _ _ _ _ HPs)) as HZ.
      rewrite pv1_subst0_var0_ren_up in HZ.
      assert (Hdom3 : ti2_pv_nd i (S (length G)) D3 (pv_dom TyW2 (PVVar 0)))
        by (unfold pv_dom; simpl; apply TI2_EqI; [exact HD3 | exact Hv0]).
      pose proof (TI2_ImpE _ _ _ _ _ (TI2_ImpE _ _ _ _ _ HZ Hdom3) HT) as HTs.
      eapply ti2_iff_el;
        [ exact (pv1_nd_to_ti2_pv i _ _ _ (pv1_from_domW _ (pv_dom_ctx G) D3 _ HD3 Hincl FS))
        | exact HTs ]. }
  apply TI2_ForallI; [exact HD1 |].
  assert (Hwdom : wf_pv1_fm (S (length G)) (pv_dom TyW2 (PVVar 0))) by (apply wf_pv_dom; [reflexivity | exact Hv0]).
  apply TI2_ImpI; [exact Hwdom |].
  set (D4 := pv_dom TyW2 (PVVar 0) :: map pv1_fm_shift D1).
  assert (HD4 : Forall (wf_pv1_fm (S (length G))) D4) by (constructor; [exact Hwdom | exact HD1s]).
  assert (Hincl4 : forall A, In A (map pv1_fm_shift (pv_dom_ctx G)) -> In A D4)
    by (intros A HA; right; right; exact HA).
  pose proof (ti2_pv_nd_ren i (length G) (S (length G)) S _ _ HallP (fun j Hj => ltac:(lia))) as HallP1.
  pose proof (TI2_ForallE i (S (length G)) _ (PVVar 0) (pv1_fm_ren (up_ren S) P) Hv0 HallP1) as HP1.
  rewrite pv1_subst0_var0_ren_up in HP1.
  eapply ti2_iff_er; [exact (pv1_nd_to_ti2_pv i _ _ _ (pv1_from_domW _ (pv_dom_ctx G) D4 _ HD4 Hincl4 HiffP)) |].
  apply TI2_WeakHyp with (Delta1 := map (pv1_fm_ren S) D1); [exact HD4 | intros X HX; right; exact HX | exact HP1].
Qed.

Lemma muSi2_UPIND_to_si2_pv : forall i G psi,
  muSi2_UPIND_prv i G psi -> si2_pv_nd i (length G) (pv_dom_ctx G) (tr_fm_pv G psi).
Proof.
  intros i; unfold muSi2_UPIND_prv.
  apply (hilbert_star_to_Tgt (si2_pv_nd i) (pv1_nd_to_si2_pv i) (SI2_Hyp i) (SI2_WeakHyp i)
           (SI2_ImpI i) (SI2_ImpE i) (SI2_AndEL i) (SI2_AndER i) (SI2_ForallI i) (SI2_ExistsE i)
           (fun m D P Hp => si2_pv_nd_ren i m (S m) S D P Hp (fun j Hj => ltac:(lia)))
           (muSi2_UPIND_axiom i) (muSi2_UPIND_axiom_wf i)).
  intros G0 psi0 [G1 phi Hbase | G1 psi1 Hctx Hw Hsig].
  - apply pv1_nd_to_si2_pv, muPV_axiom_to_pv1; exact Hbase.
  - apply si2_tr_UPIND; assumption.
Qed.

Lemma muTi2_UDInd_to_ti2_pv : forall i G psi,
  muTi2_UDInd_prv i G psi -> ti2_pv_nd i (length G) (pv_dom_ctx G) (tr_fm_pv G psi).
Proof.
  intros i; unfold muTi2_UDInd_prv.
  apply (hilbert_star_to_Tgt (ti2_pv_nd i) (pv1_nd_to_ti2_pv i) (TI2_Hyp i) (TI2_WeakHyp i)
           (TI2_ImpI i) (TI2_ImpE i) (TI2_AndEL i) (TI2_AndER i) (TI2_ForallI i) (TI2_ExistsE i)
           (fun m D P Hp => ti2_pv_nd_ren i m (S m) S D P Hp (fun j Hj => ltac:(lia)))
           (muTi2_UDInd_axiom i) (muTi2_UDInd_axiom_wf i)).
  intros G0 psi0 [G1 phi Hbase | G1 psi1 Hctx Hw Hsig].
  - apply pv1_nd_to_ti2_pv, muPV_axiom_to_pv1; exact Hbase.
  - apply ti2_tr_UDInd; assumption.
Qed.

(** Theorem 7.10(a), Direction [\mu\mathcal{T} \Rightarrow \mathcal{T}(\mathsf{PV})] at the level of
    the [(-)^*]-translation. *)
Theorem muSi2_to_si2_pv : forall i G psi,
  muSi2_prv (S i) G psi -> si2_pv_nd (S i) (length G) (pv_dom_ctx G) (tr_fm_pv G psi).
Proof.
  intros i G psi H.
  destruct (thm_7_6_muSi2_equivalences i G psi) as [_ [_ [_ [HP _]]]].
  apply muSi2_UPIND_to_si2_pv, muSi2_PIND_to_UPIND, (proj1 HP), H.
Qed.

Theorem muTi2_to_ti2_pv : forall i G psi,
  muTi2_prv i G psi -> ti2_pv_nd i (length G) (pv_dom_ctx G) (tr_fm_pv G psi).
Proof.
  intros i G psi H; apply muTi2_UDInd_to_ti2_pv, muTi2_to_UDInd, H.
Qed.

Lemma si2_discharge_hyps : forall i m Hyps Phi,
  Forall (wf_pv1_fm m) Hyps ->
  (forall A, In A Hyps -> pv1_nd m [] A) ->
  si2_pv_nd i m Hyps Phi ->
  si2_pv_nd i m [] Phi.
Proof.
  intros i m Hyps; induction Hyps as [|A rest IH]; intros Phi Hwf Hpr Hnd; [exact Hnd |].
  inversion Hwf as [| ? ? HwA Hwrest]; subst.
  apply IH; [exact Hwrest | intros B HB; apply Hpr; right; exact HB |].
  apply SI2_ImpE with (Phi := A);
    [ exact (SI2_ImpI i m rest A Phi HwA Hnd)
    | apply SI2_WeakHyp with (Delta1 := []);
        [exact Hwrest | intros _ [] | apply pv1_nd_to_si2_pv, Hpr; left; reflexivity] ].
Qed.

Lemma ti2_discharge_hyps : forall i m Hyps Phi,
  Forall (wf_pv1_fm m) Hyps ->
  (forall A, In A Hyps -> pv1_nd m [] A) ->
  ti2_pv_nd i m Hyps Phi ->
  ti2_pv_nd i m [] Phi.
Proof.
  intros i m Hyps; induction Hyps as [|A rest IH]; intros Phi Hwf Hpr Hnd; [exact Hnd |].
  inversion Hwf as [| ? ? HwA Hwrest]; subst.
  apply IH; [exact Hwrest | intros B HB; apply Hpr; right; exact HB |].
  apply TI2_ImpE with (Phi := A);
    [ exact (TI2_ImpI i m rest A Phi HwA Hnd)
    | apply TI2_WeakHyp with (Delta1 := []);
        [exact Hwrest | intros _ [] | apply pv1_nd_to_ti2_pv, Hpr; left; reflexivity] ].
Qed.

(** ** Theorem 7.10(a): [\mu S^i_2] is conservative over [S^i_2(\mathsf{PV})] and [\mu T^i_2] is
       conservative over [T^i_2(\mathsf{PV})] (under the [(-)^\circ] embedding). *)

Theorem thm_7_10_a_si2_conservativity : forall i m Phi,
  wf_pv1_fm m Phi ->
  (si2_pv_prv (S i) m Phi <-> muSi2_prv (S i) (repeat TyW2 m) (pv1_fm_to_fm Phi)).
Proof.
  intros i m Phi Hwf; split.
  - intro H.
    pose proof (si2_pv_nd_to_muSi2_PIND_nd (S i) m [] Phi H) as Hnd; cbn [map] in Hnd.
    destruct (thm_7_6_muSi2_equivalences i (repeat TyW2 m) (pv1_fm_to_fm Phi)) as [_ [_ [_ [HP _]]]].
    apply (proj2 HP); unfold muSi2_PIND_prv.
    exact (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_PIND_axiom (S i)) (muSi2_PIND_axiom_wf (S i)) _ _) Hnd).
  - intro Hmu.
    pose proof (muSi2_to_si2_pv i _ _ Hmu) as Htr; rewrite repeat_length in Htr.
    assert (Htr0 : si2_pv_nd (S i) m [] (tr_fm_pv (repeat TyW2 m) (pv1_fm_to_fm Phi))).
    { apply (si2_discharge_hyps (S i) m (pv_dom_ctx (repeat TyW2 m))); [| apply pv1_repeat_W2_dom_provable | exact Htr].
      rewrite <- (repeat_length TyW2 m) at 1; apply wf_pv_dom_ctx, wf_ctx_repeat_W2. }
    exact (si2_iff_el _ _ _ _ _ (pv1_nd_to_si2_pv _ _ _ _ (pv1_circ_star_iff m [] Phi (Forall_nil _) Hwf)) Htr0).
Qed.

Theorem thm_7_10_a_ti2_conservativity : forall i m Phi,
  wf_pv1_fm m Phi ->
  (ti2_pv_prv i m Phi <-> muTi2_prv i (repeat TyW2 m) (pv1_fm_to_fm Phi)).
Proof.
  intros i m Phi Hwf; split.
  - intro H.
    pose proof (ti2_pv_nd_to_muTi2_nd i m [] Phi H) as Hnd; cbn [map] in Hnd.
    unfold muTi2_prv.
    exact (proj1 (prop_A_2_hilbert_nd_nil Classical (muTi2_axiom i) (muTi2_axiom_wf i) _ _) Hnd).
  - intro Hmu.
    pose proof (muTi2_to_ti2_pv i _ _ Hmu) as Htr; rewrite repeat_length in Htr.
    assert (Htr0 : ti2_pv_nd i m [] (tr_fm_pv (repeat TyW2 m) (pv1_fm_to_fm Phi))).
    { apply (ti2_discharge_hyps i m (pv_dom_ctx (repeat TyW2 m))); [| apply pv1_repeat_W2_dom_provable | exact Htr].
      rewrite <- (repeat_length TyW2 m) at 1; apply wf_pv_dom_ctx, wf_ctx_repeat_W2. }
    exact (ti2_iff_el _ _ _ _ _ (pv1_nd_to_ti2_pv _ _ _ _ (pv1_circ_star_iff m [] Phi (Forall_nil _) Hwf)) Htr0).
Qed.

Theorem thm_7_10_a_si2_ti2_conservativity : forall i m Phi,
  wf_pv1_fm m Phi ->
  (si2_pv_prv (S i) m Phi <-> muSi2_prv (S i) (repeat TyW2 m) (pv1_fm_to_fm Phi)) /\
  (ti2_pv_prv (S i) m Phi <-> muTi2_prv (S i) (repeat TyW2 m) (pv1_fm_to_fm Phi)).
Proof.
  intros i m Phi Hwf; split;
    [exact (thm_7_10_a_si2_conservativity i m Phi Hwf) | exact (thm_7_10_a_ti2_conservativity (S i) m Phi Hwf)].
Qed.

Corollary thm_7_10_a_sentence_conservativity : forall i Phi,
  wf_pv1_fm 0 Phi ->
  (si2_pv_prv (S i) 0 Phi <-> muSi2_prv (S i) [] (pv1_fm_to_fm Phi)) /\
  (ti2_pv_prv (S i) 0 Phi <-> muTi2_prv (S i) [] (pv1_fm_to_fm Phi)).
Proof.
  intros i Phi Hwf; exact (thm_7_10_a_si2_ti2_conservativity i 0 Phi Hwf).
Qed.
