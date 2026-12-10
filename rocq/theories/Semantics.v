(** * Section 2.3: Standard Initial-Algebra Model and Polynomial-Time Soundness

    Mechanises Definition 2.10 (the standard initial-algebra model [M],
    constructor size [|v|_sigma], tally isomorphism [[N_1] ~= nat], semantic
    substructure [sem_sub] with polynomial substructure count [<= |v|], and
    Cobham-cutoff evaluation [eval_tm]), completes Lemma 2.4(a)-(d) connecting
    syntactic and semantic sort inhabitation, proves typing and substitution
    soundness of [eval_tm], and proves Theorem 2.11 (explicit multivariate
    polynomial bounds on both output constructor size and evaluation cost). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms.

(** ** Finite Constructor Trees and Constructor Size (Definition 2.10) *)

Inductive val : Type :=
| VUnit : val
| VInl  : val -> val
| VInr  : val -> val
| VPair : val -> val -> val
| VFold : val -> val.

Lemma val_eq_dec : forall u v : val, {u = v} + {u <> v}.
Proof.
  decide equality.
Defined.

Fixpoint val_eqb (u v : val) : bool :=
  match u, v with
  | VUnit, VUnit => true
  | VInl u0, VInl v0 => val_eqb u0 v0
  | VInr u0, VInr v0 => val_eqb u0 v0
  | VPair u1 u2, VPair v1 v2 => val_eqb u1 v1 && val_eqb u2 v2
  | VFold u0, VFold v0 => val_eqb u0 v0
  | _, _ => false
  end.

Lemma val_eqb_refl : forall v : val, val_eqb v v = true.
Proof.
  induction v; simpl; auto.
  rewrite IHv1, IHv2; reflexivity.
Qed.

Lemma val_eqb_eq : forall u v : val, val_eqb u v = true <-> u = v.
Proof.
  induction u; destruct v; simpl; split; intro H; try discriminate; try congruence.
  - apply IHu in H; subst; reflexivity.
  - inversion H; apply val_eqb_refl.
  - apply IHu in H; subst; reflexivity.
  - inversion H; apply val_eqb_refl.
  - apply andb_true_iff in H as [H1 H2].
    apply IHu1 in H1; apply IHu2 in H2; subst; reflexivity.
  - inversion H; subst; rewrite !val_eqb_refl; reflexivity.
  - apply IHu in H; subst; reflexivity.
  - inversion H; apply val_eqb_refl.
Qed.

Lemma val_eqb_neq : forall u v : val, val_eqb u v = false <-> u <> v.
Proof.
  intros u v. destruct (val_eqb u v) eqn:E.
  - apply val_eqb_eq in E; split; [discriminate | intro H; contradiction].
  - split; [intros _ Heq; apply val_eqb_eq in Heq; congruence | reflexivity].
Qed.

(** Constructor size [|v| in N \ {0}], matching equations (372)-(375) *)
Fixpoint val_size (v : val) : nat :=
  match v with
  | VUnit => 1
  | VInl u => 1 + val_size u
  | VInr u => 1 + val_size u
  | VPair u1 u2 => 1 + val_size u1 + val_size u2
  | VFold w => 1 + val_size w
  end.

Lemma val_size_pos : forall v : val, 1 <= val_size v.
Proof.
  destruct v; simpl; lia.
Qed.

Fixpoint val_depth (v : val) : nat :=
  match v with
  | VUnit => 0
  | VInl u => S (val_depth u)
  | VInr u => S (val_depth u)
  | VPair u1 u2 => S (Nat.max (val_depth u1) (val_depth u2))
  | VFold w => S (val_depth w)
  end.

(** ** Well-Typed Values in the Initial-Algebra Model [M] *)

Fixpoint wf_val (v : val) (s : ty) {struct v} : bool :=
  match s with
  | TyZero => false
  | TyOne => match v with VUnit => true | _ => false end
  | TyVar _ => false
  | TySum s1 s2 =>
      match v with
      | VInl u => wf_val u s1
      | VInr u => wf_val u s2
      | _ => false
      end
  | TyProd s1 s2 =>
      match v with
      | VPair u1 u2 => wf_val u1 s1 && wf_val u2 s2
      | _ => false
      end
  | TyMu body =>
      match v with
      | VFold w => wf_val w (unfold_mu body)
      | _ => false
      end
  end.

Definition wf_env (G : ctx) (eta : nat -> val) : Prop :=
  forall x s, nth_error G x = Some s -> wf_val (eta x) s = true.

Lemma wf_env_cons : forall G eta v s,
  wf_val v s = true ->
  wf_env G eta ->
  wf_env (s :: G) (scons v eta).
Proof.
  intros G eta v s Hv Heta [|x] a Hnth; simpl in *.
  - inversion Hnth; subst; exact Hv.
  - apply Heta; exact Hnth.
Qed.

(** Tally bijection [[N_1] ~= nat] *)

Fixpoint nat_to_tally (k : nat) : val :=
  match k with
  | 0 => VFold (VInl VUnit)
  | S k' => VFold (VInr (nat_to_tally k'))
  end.

Fixpoint tally_to_nat (v : val) : nat :=
  match v with
  | VFold (VInr u) => S (tally_to_nat u)
  | _ => 0
  end.

Lemma wf_val_nat_to_tally : forall k : nat,
  wf_val (nat_to_tally k) TyN1 = true.
Proof.
  induction k; simpl; auto.
Qed.

Lemma tally_to_nat_of_nat : forall k : nat,
  tally_to_nat (nat_to_tally k) = k.
Proof.
  induction k; simpl; auto.
Qed.

Lemma nat_to_tally_of_wf : forall v : val,
  wf_val v TyN1 = true ->
  nat_to_tally (tally_to_nat v) = v.
Proof.
  assert (Hgen : forall n v,
    val_depth v <= n ->
    wf_val v TyN1 = true ->
    nat_to_tally (tally_to_nat v) = v).
  { induction n as [|n IH]; intros v Hn Hwf;
      destruct v as [| | | | w]; simpl in Hn, Hwf; try discriminate; try lia.
    destruct w as [| u | u | |]; simpl in Hn, Hwf; try discriminate; try lia.
    - destruct u; simpl in Hwf; try discriminate. reflexivity.
    - simpl. rewrite (IH u ltac:(lia) Hwf). reflexivity. }
  intros v Hwf. apply (Hgen (val_depth v) v (Nat.le_refl _) Hwf).
Qed.

Lemma val_size_nat_to_tally : forall k : nat,
  val_size (nat_to_tally k) = 2 * k + 3.
Proof.
  induction k; simpl; lia.
Qed.

Lemma tally_to_nat_twice_lt_size : forall v : val,
  2 * tally_to_nat v < val_size v.
Proof.
  assert (Hgen : forall n v, val_depth v <= n -> 2 * tally_to_nat v < val_size v).
  { induction n as [|n IH]; intros v Hn;
      destruct v as [| u | u | u1 u2 | w];
      try (pose proof (val_size_pos u); simpl in *; lia);
      try (pose proof (val_size_pos u1); pose proof (val_size_pos u2); simpl in *; lia);
      simpl in *; try lia.
    destruct w as [| u | u | u1 u2 | u]; simpl in *;
      try (pose proof (val_size_pos u); lia);
      try (pose proof (val_size_pos u1); pose proof (val_size_pos u2); lia);
      try lia.
    pose proof (IH u ltac:(lia)); lia. }
  intro v; apply (Hgen (val_depth v) v (Nat.le_refl _)).
Qed.

(** ** Open Value Semantics and Exact Inhabitation Characterization (Lemma 2.4) *)

Fixpoint wf_val_open (P : nat -> val -> Prop) (v : val) (G : ty) {struct v} : Prop :=
  match G with
  | TyZero => False
  | TyOne => v = VUnit
  | TyVar i => P i v
  | TySum G1 G2 =>
      match v with
      | VInl u => wf_val_open P u G1
      | VInr u => wf_val_open P u G2
      | _ => False
      end
  | TyProd G1 G2 =>
      match v with
      | VPair u1 u2 => wf_val_open P u1 G1 /\ wf_val_open P u2 G2
      | _ => False
      end
  | TyMu H =>
      match v with
      | VFold w => wf_val_open P w (unfold_mu H)
      | _ => False
      end
  end.

Lemma wf_val_iff_open : forall v s,
  wf_val v s = true <-> wf_val_open (fun _ _ => False) v s.
Proof.
  induction v; intro s; destruct s; simpl;
    try (split; [discriminate | contradiction]);
    try (split; auto; congruence).
  - apply IHv.
  - apply IHv.
  - rewrite andb_true_iff, IHv1, IHv2; tauto.
  - apply IHv.
Qed.

Lemma wf_val_open_implies_inhab : forall v G P env,
  (forall i u, P i u -> env i = true) ->
  wf_val_open P v G ->
  inhab_ty env G = true.
Proof.
  induction v; intros G P env HP Hwf; destruct G; simpl in *;
    try contradiction; auto.
  - eapply HP; exact Hwf.
  - eapply HP; exact Hwf.
  - apply orb_true_iff; left; eapply IHv; eauto.
  - eapply HP; exact Hwf.
  - apply orb_true_iff; right; eapply IHv; eauto.
  - eapply HP; exact Hwf.
  - destruct Hwf as [H1 H2]. apply andb_true_iff; split;
      [eapply IHv1 | eapply IHv2]; eauto.
  - eapply HP; exact Hwf.
  - change (inhab_ty (scons false env) G) with (inhab_ty env (TyMu G)).
    rewrite <- inhab_ty_unfold_mu_open.
    eapply IHv; eauto.
Qed.

Lemma wf_val_implies_inhabited : forall v s,
  wf_val v s = true ->
  is_inhabited s = true.
Proof.
  intros v s Hwf.
  apply wf_val_iff_open in Hwf.
  unfold is_inhabited.
  apply (wf_val_open_implies_inhab v s (fun _ _ => False));
    [intros _ _ H; contradiction | exact Hwf].
Qed.

(** Evaluating pure constructor terms (such as [def_tm s]) *)

Fixpoint eval_ctor (t : tm) : val :=
  match t with
  | TmUnit => VUnit
  | TmPair s1 t1 => VPair (eval_ctor s1) (eval_ctor t1)
  | TmInl _ _ s0 => VInl (eval_ctor s0)
  | TmInr _ _ t0 => VInr (eval_ctor t0)
  | TmIn _ t0 => VFold (eval_ctor t0)
  | _ => VUnit
  end.

Definition default_val (s : ty) : val :=
  eval_ctor (def_tm s).

Lemma eval_ctor_wf : forall G t s,
  has_type G t s ->
  is_constructor_tm t = true ->
  wf_val (eval_ctor t) s = true.
Proof.
  intros G t s Ht.
  induction Ht; intro Hc; simpl in *; try discriminate; auto.
  - apply andb_true_iff in Hc as [Hc1 Hc2].
    rewrite (IHHt1 Hc1), (IHHt2 Hc2); reflexivity.
Qed.

Lemma default_val_wf : forall s : ty,
  is_closed s = true ->
  is_inhabited s = true ->
  wf_val (default_val s) s = true.
Proof.
  intros s Hc Hinh.
  destruct (def_tm_typed s Hc Hinh) as [Ht Hctor].
  unfold default_val.
  eapply eval_ctor_wf; eauto.
Qed.

(** Lemma 2.4(a)-(c) semantic equivalence: [is_inhabited s = true] iff
    the semantic carrier [[s]] in [M] is non-empty. *)
Theorem inhabited_iff_sem_nonempty : forall s : ty,
  is_closed s = true ->
  (is_inhabited s = true <-> exists v : val, wf_val v s = true).
Proof.
  intros s Hc; split.
  - intro Hinh. exists (default_val s). apply default_val_wf; auto.
  - intros [v Hv]. eapply wf_val_implies_inhabited; exact Hv.
Qed.

(** Lemma 2.4(d): If [mu X. F(X)] is inhabited and [[F(sigma)] -> [sigma]]
    exists in [M], then [sigma] is inhabited. *)
Theorem lemma_2_4_d : forall F sigma : ty,
  is_closed (TyMu F) = true ->
  is_closed sigma = true ->
  is_inhabited (TyMu F) = true ->
  ((exists v, wf_val v (ty_subst0 sigma F) = true) ->
   (exists u, wf_val u sigma = true)) ->
  is_inhabited sigma = true.
Proof.
  intros F sigma HcMu Hcsig HinhMu Hstep.
  destruct (is_inhabited sigma) eqn:Esig; [reflexivity |].
  assert (Hno_sig : ~ exists u, wf_val u sigma = true).
  { intros [u Hu]. apply wf_val_implies_inhabited in Hu. congruence. }
  assert (Hno_F : ~ exists v, wf_val v (ty_subst0 sigma F) = true)
    by (intro Hex; apply Hno_sig, Hstep, Hex).
  assert (HcF : is_closed (ty_subst0 sigma F) = true)
    by (apply is_closed_subst0; [exact Hcsig | exact HcMu]).
  assert (HinhF : is_inhabited (ty_subst0 sigma F) = false).
  { destruct (is_inhabited (ty_subst0 sigma F)) eqn:EF; [| reflexivity].
    exfalso; apply Hno_F.
    exists (default_val (ty_subst0 sigma F)).
    apply default_val_wf; auto. }
  unfold is_inhabited, ty_subst0 in HinhF.
  rewrite inhab_ty_subst in HinhF.
  assert (Heq : inhab_ty (fun i => inhab_ty (fun _ => false) (scons sigma TyVar i)) F =
                is_inhabited (TyMu F)).
  { unfold is_inhabited; simpl. apply inhab_ty_ext.
    intros [|i]; simpl; [rewrite inhab_ty_closed; [exact Esig | exact Hcsig] | reflexivity]. }
  congruence.
Qed.

(** ** Semantic Substructure Relation [sem_sub] and Polynomial Substructure Count *)

Fixpoint sem_sub (sigma : ty) (x : val) (tau : ty) (y : val) {struct y} : bool :=
  (ty_eqb sigma tau && val_eqb x y) ||
  match tau, y with
  | TyProd t1 t2, VPair y1 y2 =>
      sem_sub sigma x t1 y1 || sem_sub sigma x t2 y2
  | TySum t1 _, VInl y1 =>
      sem_sub sigma x t1 y1
  | TySum _ t2, VInr y2 =>
      sem_sub sigma x t2 y2
  | TyMu body, VFold z =>
      sem_sub sigma x (unfold_mu body) z
  | _, _ => false
  end.

Lemma sem_sub_refl : forall sigma x,
  sem_sub sigma x sigma x = true.
Proof.
  intros sigma x; destruct x; simpl;
    rewrite ty_eqb_refl; try rewrite !val_eqb_refl; reflexivity.
Qed.

Lemma sem_sub_size_le : forall y sigma x tau,
  sem_sub sigma x tau y = true ->
  val_size x <= val_size y.
Proof.
  induction y; intros sigma x tau Hsub; simpl in Hsub.
  - apply orb_true_iff in Hsub as [Heq | Hrest].
    + apply andb_true_iff in Heq as [_ Hveq]; apply val_eqb_eq in Hveq; subst; lia.
    + destruct tau; discriminate.
  - apply orb_true_iff in Hsub as [Heq | Hrest].
    + apply andb_true_iff in Heq as [_ Hveq]; apply val_eqb_eq in Hveq; subst; lia.
    + destruct tau; try discriminate.
      pose proof (IHy _ _ _ Hrest); simpl; lia.
  - apply orb_true_iff in Hsub as [Heq | Hrest].
    + apply andb_true_iff in Heq as [_ Hveq]; apply val_eqb_eq in Hveq; subst; lia.
    + destruct tau; try discriminate.
      pose proof (IHy _ _ _ Hrest); simpl; lia.
  - apply orb_true_iff in Hsub as [Heq | Hrest].
    + apply andb_true_iff in Heq as [_ Hveq]; apply val_eqb_eq in Hveq; subst; lia.
    + destruct tau; try discriminate.
      apply orb_true_iff in Hrest as [H1 | H2].
      * pose proof (IHy1 _ _ _ H1); simpl; lia.
      * pose proof (IHy2 _ _ _ H2); simpl; lia.
  - apply orb_true_iff in Hsub as [Heq | Hrest].
    + apply andb_true_iff in Heq as [_ Hveq]; apply val_eqb_eq in Hveq; subst; lia.
    + destruct tau; try discriminate.
      pose proof (IHy _ _ _ Hrest); simpl; lia.
Qed.

Lemma sem_sub_trans : forall z sigma x rho y tau,
  sem_sub sigma x rho y = true ->
  sem_sub rho y tau z = true ->
  sem_sub sigma x tau z = true.
Proof.
  induction z; intros sigma x rho y tau Hxy Hyz; simpl in Hyz.
  - apply orb_true_iff in Hyz as [Heq | Hrest]; [| destruct tau; discriminate].
    apply andb_true_iff in Heq as [Hteq Hveq].
    apply ty_eqb_eq in Hteq; apply val_eqb_eq in Hveq; subst; exact Hxy.
  - apply orb_true_iff in Hyz as [Heq | Hrest].
    + apply andb_true_iff in Heq as [Hteq Hveq].
      apply ty_eqb_eq in Hteq; apply val_eqb_eq in Hveq; subst; exact Hxy.
    + destruct tau; try discriminate.
      simpl; apply orb_true_iff; right; eapply IHz; eauto.
  - apply orb_true_iff in Hyz as [Heq | Hrest].
    + apply andb_true_iff in Heq as [Hteq Hveq].
      apply ty_eqb_eq in Hteq; apply val_eqb_eq in Hveq; subst; exact Hxy.
    + destruct tau; try discriminate.
      simpl; apply orb_true_iff; right; eapply IHz; eauto.
  - apply orb_true_iff in Hyz as [Heq | Hrest].
    + apply andb_true_iff in Heq as [Hteq Hveq].
      apply ty_eqb_eq in Hteq; apply val_eqb_eq in Hveq; subst; exact Hxy.
    + destruct tau; try discriminate.
      simpl; apply orb_true_iff; right; apply orb_true_iff.
      apply orb_true_iff in Hrest as [H1 | H2];
        [left; eapply IHz1 | right; eapply IHz2]; eauto.
  - apply orb_true_iff in Hyz as [Heq | Hrest].
    + apply andb_true_iff in Heq as [Hteq Hveq].
      apply ty_eqb_eq in Hteq; apply val_eqb_eq in Hveq; subst; exact Hxy.
    + destruct tau; try discriminate.
      simpl; apply orb_true_iff; right; eapply IHz; eauto.
Qed.

Lemma sem_sub_tally_iff_le : forall m n : nat,
  sem_sub TyN1 (nat_to_tally m) TyN1 (nat_to_tally n) = true <-> m <= n.
Proof.
  intros m n; revert m; induction n as [|n IH]; intro m.
  - split; intro H.
    + simpl in H.
      apply orb_true_iff in H as [Heq | Hrest].
      * apply val_eqb_eq in Heq.
        destruct m; [lia | simpl in Heq; discriminate].
      * simpl in Hrest. discriminate.
    + assert (m = 0) by lia; subst. apply sem_sub_refl.
  - split; intro H.
    + change (nat_to_tally (S n)) with (VFold (VInr (nat_to_tally n))) in H.
      simpl in H.
      apply orb_true_iff in H as [Heq | Hrest].
      * apply val_eqb_eq in Heq.
        apply (f_equal tally_to_nat) in Heq; simpl in Heq.
        rewrite !tally_to_nat_of_nat in Heq; lia.
      * apply IH in Hrest; lia.
    + assert (m = S n \/ m <= n) as [-> | Hle] by lia.
      * apply sem_sub_refl.
      * change (nat_to_tally (S n)) with (VFold (VInr (nat_to_tally n))).
        simpl. apply orb_true_iff; right. apply IH; exact Hle.
Qed.

(** Substructure enumeration: a value [y] of constructor size [S] has at most
    [S] substructures of any sort [sigma] (Section 1(2) & Section 7.1). *)
Fixpoint enum_subs (sigma : ty) (tau : ty) (y : val) {struct y} : list val :=
  let root := if ty_eqb sigma tau then [y] else [] in
  let children :=
    match tau, y with
    | TyProd t1 t2, VPair y1 y2 =>
        enum_subs sigma t1 y1 ++ enum_subs sigma t2 y2
    | TySum t1 _, VInl y1 =>
        enum_subs sigma t1 y1
    | TySum _ t2, VInr y2 =>
        enum_subs sigma t2 y2
    | TyMu body, VFold z =>
        enum_subs sigma (unfold_mu body) z
    | _, _ => []
    end
  in root ++ children.

Theorem enum_subs_spec : forall y sigma tau x,
  In x (enum_subs sigma tau y) <-> sem_sub sigma x tau y = true.
Proof.
  induction y; intros sigma tau x; simpl;
    rewrite in_app_iff, orb_true_iff.
  - split; intros [H | H].
    + left; destruct (ty_eqb sigma tau) eqn:Et; simpl in H; [| contradiction].
      destruct H as [-> | []]; rewrite val_eqb_refl; reflexivity.
    + destruct tau; simpl in H; contradiction.
    + left; apply andb_true_iff in H as [Et Ev].
      apply val_eqb_eq in Ev; subst; rewrite Et; left; reflexivity.
    + destruct tau; discriminate.
  - split; intros [H | H].
    + left; destruct (ty_eqb sigma tau) eqn:Et; simpl in H; [| contradiction].
      destruct H as [-> | []]; rewrite val_eqb_refl; reflexivity.
    + right; destruct tau; simpl in H; try contradiction. apply IHy; exact H.
    + left; apply andb_true_iff in H as [Et Ev].
      apply val_eqb_eq in Ev; subst; rewrite Et; left; reflexivity.
    + right; destruct tau; try discriminate. apply IHy; exact H.
  - split; intros [H | H].
    + left; destruct (ty_eqb sigma tau) eqn:Et; simpl in H; [| contradiction].
      destruct H as [-> | []]; rewrite val_eqb_refl; reflexivity.
    + right; destruct tau; simpl in H; try contradiction. apply IHy; exact H.
    + left; apply andb_true_iff in H as [Et Ev].
      apply val_eqb_eq in Ev; subst; rewrite Et; left; reflexivity.
    + right; destruct tau; try discriminate. apply IHy; exact H.
  - split; intros [H | H].
    + left; destruct (ty_eqb sigma tau) eqn:Et; simpl in H; [| contradiction].
      destruct H as [-> | []]; rewrite val_eqb_refl; reflexivity.
    + right; destruct tau; simpl in H; try contradiction.
      apply in_app_iff in H as [H | H]; apply orb_true_iff;
        [left; apply IHy1 | right; apply IHy2]; exact H.
    + left; apply andb_true_iff in H as [Et Ev].
      apply val_eqb_eq in Ev; subst; rewrite Et; left; reflexivity.
    + right; destruct tau; try discriminate.
      apply in_app_iff; apply orb_true_iff in H as [H | H];
        [left; apply IHy1 | right; apply IHy2]; exact H.
  - split; intros [H | H].
    + left; destruct (ty_eqb sigma tau) eqn:Et; simpl in H; [| contradiction].
      destruct H as [-> | []]; rewrite val_eqb_refl; reflexivity.
    + right; destruct tau; simpl in H; try contradiction. apply IHy; exact H.
    + left; apply andb_true_iff in H as [Et Ev].
      apply val_eqb_eq in Ev; subst; rewrite Et; left; reflexivity.
    + right; destruct tau; try discriminate. apply IHy; exact H.
Qed.

Theorem enum_subs_length_le_size : forall y sigma tau,
  length (enum_subs sigma tau y) <= val_size y.
Proof.
  induction y; intros sigma tau; simpl; rewrite app_length.
  - assert (Hr : length (if ty_eqb sigma tau then [VUnit] else []) <= 1)
      by (destruct (ty_eqb sigma tau); simpl; lia).
    destruct tau; simpl; lia.
  - assert (Hr : length (if ty_eqb sigma tau then [VInl y] else []) <= 1)
      by (destruct (ty_eqb sigma tau); simpl; lia).
    destruct tau; simpl; try pose proof (IHy sigma tau1); lia.
  - assert (Hr : length (if ty_eqb sigma tau then [VInr y] else []) <= 1)
      by (destruct (ty_eqb sigma tau); simpl; lia).
    destruct tau; simpl; try pose proof (IHy sigma tau2); lia.
  - assert (Hr : length (if ty_eqb sigma tau then [VPair y1 y2] else []) <= 1)
      by (destruct (ty_eqb sigma tau); simpl; lia).
    destruct tau; simpl; try rewrite app_length;
      try pose proof (IHy1 sigma tau1); try pose proof (IHy2 sigma tau2); lia.
  - assert (Hr : length (if ty_eqb sigma tau then [VFold y] else []) <= 1)
      by (destruct (ty_eqb sigma tau); simpl; lia).
    destruct tau; simpl; try pose proof (IHy sigma (unfold_mu tau)); lia.
Qed.

(** ** Term Evaluation in the Standard Model [M] (Definition 2.10) *)

Fixpoint eval_map (fs : nat -> val -> val) (v : val) (G : ty) {struct v} : val :=
  match G with
  | TyVar i => fs i v
  | TyZero | TyOne => VUnit
  | TySum G1 G2 =>
      match v with
      | VInl u => VInl (eval_map fs u G1)
      | VInr u => VInr (eval_map fs u G2)
      | _ => VUnit
      end
  | TyProd G1 G2 =>
      match v with
      | VPair u1 u2 => VPair (eval_map fs u1 G1) (eval_map fs u2 G2)
      | _ => VUnit
      end
  | TyMu H =>
      match v with
      | VFold w => VFold (eval_map fs w (unfold_mu H))
      | _ => VUnit
      end
  end.

Lemma eval_map_var : forall fs v i,
  eval_map fs v (TyVar i) = fs i v.
Proof.
  intros fs v i; destruct v; reflexivity.
Qed.

Fixpoint eval_iter_fuel (fuel : nat) (F : ty) (B : nat) (d0 : val)
                        (step : val -> val) (u : val) : val :=
  match fuel, u with
  | S fuel', VFold v =>
      let rec_fn := eval_iter_fuel fuel' F B d0 step in
      let r := step (eval_map (scons rec_fn (fun _ x => x)) v F) in
      if Nat.leb (val_size r) B then r else d0
  | _, _ => d0
  end.

Definition eval_iter (F : ty) (B : nat) (d0 : val) (step : val -> val) (u : val) : val :=
  eval_iter_fuel (val_depth u) F B d0 step u.

Fixpoint eval_tm (eta : nat -> val) (t : tm) : val :=
  let fix eval_branches (bs : list tm) (i : nat) (a : val) : val :=
    match bs, i with
    | b :: _, 0 => eval_tm (scons a eta) b
    | _ :: bs', S i' => eval_branches bs' i' a
    | [], _ => VUnit
    end
  in
  match t with
  | TmVar x => eta x
  | TmAbsurd _ _ => VUnit
  | TmUnit => VUnit
  | TmPair s1 t1 => VPair (eval_tm eta s1) (eval_tm eta t1)
  | TmFst r => match eval_tm eta r with VPair a _ => a | _ => VUnit end
  | TmSnd r => match eval_tm eta r with VPair _ b => b | _ => VUnit end
  | TmInl _ _ s0 => VInl (eval_tm eta s0)
  | TmInr _ _ t0 => VInr (eval_tm eta t0)
  | TmCase r u v =>
      match eval_tm eta r with
      | VInl a => eval_tm (scons a eta) u
      | VInr b => eval_tm (scons b eta) v
      | _ => VUnit
      end
  | TmIn _ t0 => VFold (eval_tm eta t0)
  | TmOut u => match eval_tm eta u with VFold w => w | _ => VUnit end
  | TmMap G v bs =>
      eval_map (eval_branches bs) (eval_tm eta v) G
  | TmNorm t0 => nat_to_tally (val_size (eval_tm eta t0))
  | TmAdd m n =>
      nat_to_tally (tally_to_nat (eval_tm eta m) + tally_to_nat (eval_tm eta n))
  | TmMul m n =>
      nat_to_tally (tally_to_nat (eval_tm eta m) * tally_to_nat (eval_tm eta n))
  | TmIter F sigma u t0 b =>
      let B := val_size (eval_tm eta b) in
      let d0 := default_val sigma in
      eval_iter F B d0 (fun z => eval_tm (scons z eta) t0) (eval_tm eta u)
  end.

Definition eval_branch_list (eta : nat -> val) (bs : list tm) (i : nat) (a : val) : val :=
  match nth_error bs i with
  | Some b => eval_tm (scons a eta) b
  | None => VUnit
  end.

Lemma eval_map_ext : forall v G fs1 fs2,
  (forall i a, fs1 i a = fs2 i a) ->
  eval_map fs1 v G = eval_map fs2 v G.
Proof.
  induction v; intros G fs1 fs2 H; destruct G; simpl; auto;
    try rewrite H; try reflexivity;
    try (f_equal; apply IHv; exact H).
  f_equal; [apply IHv1 | apply IHv2]; exact H.
Qed.

Lemma eval_tm_map_eq : forall eta G v bs,
  eval_tm eta (TmMap G v bs) =
  eval_map (eval_branch_list eta bs) (eval_tm eta v) G.
Proof.
  intros eta G v bs. simpl.
  apply eval_map_ext. intros i a.
  revert i; induction bs as [|b bs' IH]; intros [|i]; unfold eval_branch_list in *; simpl; auto.
Qed.

Lemma eval_tm_ctor_eq : forall eta t,
  is_constructor_tm t = true ->
  eval_tm eta t = eval_ctor t.
Proof.
  intros eta t.
  pattern t; apply tm_ind_full; intros; simpl in *; try discriminate; auto.
  - apply andb_true_iff in H1 as [Hc1 Hc2].
    rewrite (H Hc1), (H0 Hc2); reflexivity.
  - rewrite (H H0); reflexivity.
  - rewrite (H H0); reflexivity.
  - rewrite (H H0); reflexivity.
Qed.

(** *** Properties of [eval_map] and [eval_iter] *)

Lemma eval_map_ext_depth : forall v G fs1 fs2,
  (forall i w, val_depth w <= val_depth v -> fs1 i w = fs2 i w) ->
  eval_map fs1 v G = eval_map fs2 v G.
Proof.
  induction v; intros G fs1 fs2 Hext; destruct G; simpl; auto;
    try (apply Hext; lia).
  - f_equal; apply IHv; intros i w Hw; apply Hext; simpl; lia.
  - f_equal; apply IHv; intros i w Hw; apply Hext; simpl; lia.
  - f_equal; [apply IHv1 | apply IHv2]; intros i w Hw; apply Hext; simpl; lia.
  - f_equal; apply IHv; intros i w Hw; apply Hext; simpl; lia.
Qed.

Lemma eval_map_ren : forall v G xi fs,
  eval_map fs v (ty_ren xi G) = eval_map (fun i => fs (xi i)) v G.
Proof.
  induction v; intros G xi fs; destruct G; simpl; auto.
  - f_equal; apply IHv.
  - f_equal; apply IHv.
  - f_equal; [apply IHv1 | apply IHv2].
  - f_equal.
    assert (Hunf : unfold_mu (ty_ren (up_ren xi) G) = ty_ren xi (unfold_mu G)).
    { unfold unfold_mu, ty_subst0.
      rewrite ty_ren_subst, ty_subst_ren.
      apply ty_subst_ext. intros [|i]; reflexivity. }
    rewrite Hunf. apply IHv.
Qed.

Lemma eval_map_subst : forall v G sigma fs,
  eval_map fs v (ty_subst sigma G) =
  eval_map (fun i u => eval_map fs u (sigma i)) v G.
Proof.
  assert (Hgen : forall n v G sigma fs,
    val_depth v <= n ->
    eval_map fs v (ty_subst sigma G) =
    eval_map (fun i u => eval_map fs u (sigma i)) v G).
  { induction n as [|n IH]; intros v G sigma fs Hn;
      destruct v; destruct G; simpl in *; auto;
      try rewrite eval_map_var; try reflexivity; try lia.
    - f_equal; apply IH; lia.
    - f_equal; apply IH; lia.
    - f_equal; [apply IH; lia | apply IH; lia].
    - f_equal.
      unfold unfold_mu, ty_subst0.
      rewrite !ty_subst_comp.
      rewrite (IH v G _ fs ltac:(lia)), (IH v G _ _ ltac:(lia)).
      apply eval_map_ext_depth.
      intros [|i] w Hw; simpl.
      + change (TyMu (ty_subst (up_ty sigma) G)) with (ty_subst sigma (TyMu G)).
        apply IH; lia.
      + rewrite ty_subst_ren; simpl; rewrite ty_subst_id, eval_map_var. reflexivity. }
  intros v G sigma fs. apply (Hgen (val_depth v)); lia.
Qed.

Lemma eval_iter_fuel_irrel : forall n u fuel1 fuel2 F B d0 step,
  val_depth u <= n ->
  val_depth u <= fuel1 ->
  val_depth u <= fuel2 ->
  eval_iter_fuel fuel1 F B d0 step u = eval_iter_fuel fuel2 F B d0 step u.
Proof.
  induction n as [|n IH]; intros u [|f1] [|f2] F B d0 step Hn H1 H2;
    destruct u; simpl in *; try lia; auto.
  assert (Hmap :
    eval_map (scons (eval_iter_fuel f1 F B d0 step) (fun _ x => x)) u F =
    eval_map (scons (eval_iter_fuel f2 F B d0 step) (fun _ x => x)) u F).
  { apply eval_map_ext_depth.
    intros [|i] w Hw; simpl; [| reflexivity].
    apply IH; lia. }
  rewrite Hmap; reflexivity.
Qed.

Lemma eval_iter_unfold : forall F B d0 step v,
  eval_iter F B d0 step (VFold v) =
  let r := step (eval_map (scons (eval_iter F B d0 step) (fun _ x => x)) v F) in
  if Nat.leb (val_size r) B then r else d0.
Proof.
  intros F B d0 step v. unfold eval_iter at 1; simpl.
  assert (Hmap :
    eval_map (scons (eval_iter_fuel (val_depth v) F B d0 step) (fun _ x => x)) v F =
    eval_map (scons (eval_iter F B d0 step) (fun _ x => x)) v F).
  { apply eval_map_ext_depth.
    intros [|i] w Hw; simpl; [| reflexivity].
    unfold eval_iter. apply (eval_iter_fuel_irrel (val_depth v)); lia. }
  rewrite Hmap; reflexivity.
Qed.

Lemma eval_iter_ext : forall u F B d0 step1 step2,
  (forall z, step1 z = step2 z) ->
  eval_iter F B d0 step1 u = eval_iter F B d0 step2 u.
Proof.
  intros u F B d0 step1 step2 Hext.
  unfold eval_iter.
  set (fuel := val_depth u).
  clearbody fuel.
  revert u; induction fuel as [|fuel IH]; intro u; destruct u; simpl; auto.
  rewrite Hext.
  assert (Hmap :
    eval_map (scons (eval_iter_fuel fuel F B d0 step1) (fun _ x => x)) u F =
    eval_map (scons (eval_iter_fuel fuel F B d0 step2) (fun _ x => x)) u F).
  { apply eval_map_ext_depth. intros [|i] w _; simpl; [apply IH | reflexivity]. }
  rewrite Hmap; reflexivity.
Qed.

Lemma eval_iter_size_bound : forall u F B d0 step,
  val_size (eval_iter F B d0 step u) <= Nat.max B (val_size d0).
Proof.
  intros [| u | u | u1 u2 | v] F B d0 step.
  - unfold eval_iter; simpl; lia.
  - unfold eval_iter; simpl; lia.
  - unfold eval_iter; simpl; lia.
  - unfold eval_iter; simpl; lia.
  - rewrite eval_iter_unfold; simpl.
    set (r := step (eval_map (scons (eval_iter F B d0 step) (fun _ x => x)) v F)).
    destruct (Nat.leb (val_size r) B) eqn:Eb.
    + apply Nat.leb_le in Eb; lia.
    + lia.
Qed.

(** *** Type Preservation and Substitution Soundness of [eval_tm] *)

Lemma unfold_mu_ty_inst : forall args H,
  wf_ty (S (length args)) H = true ->
  forallb is_closed args = true ->
  unfold_mu (ty_subst (up_ty (list_ty_subst args)) H) =
  ty_inst args (unfold_mu H).
Proof.
  intros args H Hwf Hclosed.
  unfold unfold_mu, ty_inst, ty_subst0.
  rewrite !ty_subst_comp.
  apply (ty_subst_ext_wf H (S (length args)) _ _ Hwf).
  intros [|i] Hi; simpl; [reflexivity |].
  unfold list_ty_subst.
  destruct (nth_error args i) as [a|] eqn:Enth.
  - rewrite ty_subst_ren; simpl; apply ty_subst_closed.
    rewrite forallb_forall in Hclosed.
    apply Hclosed, nth_error_In with (n := i); exact Enth.
  - apply nth_error_None in Enth; lia.
Qed.

Lemma eval_map_wf : forall v G alphas betas fs,
  wf_ty (length alphas) G = true ->
  forallb is_closed alphas = true ->
  forallb is_closed betas = true ->
  length alphas = length betas ->
  wf_val v (ty_inst alphas G) = true ->
  (forall i a b u,
     nth_error alphas i = Some a ->
     nth_error betas i = Some b ->
     val_depth u <= val_depth v ->
     wf_val u a = true ->
     wf_val (fs i u) b = true) ->
  wf_val (eval_map fs v G) (ty_inst betas G) = true.
Proof.
  induction v; intros G alphas betas fs HwfG Hca Hcb Hlen Hv Hfs;
    destruct G; simpl in *;
    try (exfalso; unfold ty_inst in Hv; simpl in Hv; discriminate);
    auto.
  - (* VUnit, TyVar *)
    apply Nat.ltb_lt in HwfG.
    unfold ty_inst, list_ty_subst in *; simpl in *.
    destruct (nth_error alphas n) as [a|] eqn:Ea; [| apply nth_error_None in Ea; lia].
    destruct (nth_error betas n) as [b|] eqn:Eb; [| apply nth_error_None in Eb; lia].
    eapply Hfs; eauto; lia.
  - (* VInl, TyVar *)
    apply Nat.ltb_lt in HwfG.
    unfold ty_inst, list_ty_subst in *; simpl in *.
    destruct (nth_error alphas n) as [a|] eqn:Ea; [| apply nth_error_None in Ea; lia].
    destruct (nth_error betas n) as [b|] eqn:Eb; [| apply nth_error_None in Eb; lia].
    eapply Hfs; eauto; lia.
  - (* VInl, TySum *)
    apply andb_true_iff in HwfG as [Hwf1 _].
    unfold ty_inst in Hv |- *; simpl in Hv |- *.
    eapply IHv; eauto.
  - (* VInr, TyVar *)
    apply Nat.ltb_lt in HwfG.
    unfold ty_inst, list_ty_subst in *; simpl in *.
    destruct (nth_error alphas n) as [a|] eqn:Ea; [| apply nth_error_None in Ea; lia].
    destruct (nth_error betas n) as [b|] eqn:Eb; [| apply nth_error_None in Eb; lia].
    eapply Hfs; eauto; lia.
  - (* VInr, TySum *)
    apply andb_true_iff in HwfG as [_ Hwf2].
    unfold ty_inst in Hv |- *; simpl in Hv |- *.
    eapply IHv; eauto.
  - (* VPair, TyVar *)
    apply Nat.ltb_lt in HwfG.
    unfold ty_inst, list_ty_subst in *; simpl in *.
    destruct (nth_error alphas n) as [a|] eqn:Ea; [| apply nth_error_None in Ea; lia].
    destruct (nth_error betas n) as [b|] eqn:Eb; [| apply nth_error_None in Eb; lia].
    eapply Hfs; eauto; lia.
  - (* VPair, TyProd *)
    apply andb_true_iff in HwfG as [Hwf1 Hwf2].
    unfold ty_inst in Hv |- *; simpl in Hv |- *.
    apply andb_true_iff in Hv as [Hv1 Hv2].
    apply andb_true_iff; split;
      [eapply IHv1 | eapply IHv2]; eauto;
      intros i a b u Ha Hb Hdu Hu; eapply Hfs; eauto; lia.
  - (* VFold, TyVar *)
    apply Nat.ltb_lt in HwfG.
    unfold ty_inst, list_ty_subst in *; simpl in *.
    destruct (nth_error alphas n) as [a|] eqn:Ea; [| apply nth_error_None in Ea; lia].
    destruct (nth_error betas n) as [b|] eqn:Eb; [| apply nth_error_None in Eb; lia].
    eapply Hfs; eauto; lia.
  - (* VFold, TyMu *)
    unfold ty_inst in Hv |- *; simpl in Hv |- *.
    rewrite (unfold_mu_ty_inst alphas G HwfG Hca) in Hv.
    rewrite (unfold_mu_ty_inst betas G ltac:(rewrite <- Hlen; exact HwfG) Hcb).
    assert (Hwf_unf : wf_ty (length alphas) (unfold_mu G) = true).
    { unfold unfold_mu, ty_subst0.
      apply (wf_ty_subst G (S (length alphas)) (length alphas) _ HwfG).
      intros [|i] Hi; simpl; [exact HwfG | apply Nat.ltb_lt; lia]. }
    eapply IHv; eauto.
Qed.

Lemma eval_iter_wf : forall n u F sigma B d0 step,
  val_depth u <= n ->
  is_closed (TyMu F) = true ->
  is_closed sigma = true ->
  wf_val d0 sigma = true ->
  (forall z, wf_val z (ty_subst0 sigma F) = true -> wf_val (step z) sigma = true) ->
  wf_val u (TyMu F) = true ->
  wf_val (eval_iter F B d0 step u) sigma = true.
Proof.
  induction n as [|n IH]; intros u F sigma B d0 step Hn HcMu Hcsig Hd0 Hstep Hu;
    destruct u; simpl in Hn, Hu; try discriminate; try lia.
  rewrite eval_iter_unfold; simpl.
  set (z := eval_map (scons (eval_iter F B d0 step) (fun _ x => x)) u F).
  destruct (Nat.leb (val_size (step z)) B); [| exact Hd0].
  apply Hstep.
  unfold z.
  rewrite <- ty_inst_singleton.
  replace (unfold_mu F) with (ty_inst [TyMu F] F) in Hu
    by (rewrite ty_inst_singleton; reflexivity).
  eapply (eval_map_wf u F [TyMu F] [sigma]); eauto.
  - simpl; rewrite HcMu; reflexivity.
  - simpl; rewrite Hcsig; reflexivity.
  - intros [|i] a b w Ha Hb Hdw Hw; simpl in *; [| destruct i; discriminate].
    inversion Ha; inversion Hb; subst.
    eapply IH; eauto; lia.
Qed.

Lemma eval_tm_wf_mut :
  (forall G t s,
    has_type G t s ->
    forall eta,
      wf_env G eta ->
      wf_val (eval_tm eta t) s = true) /\
  (forall G alphas betas bs,
    has_type_branches G alphas betas bs ->
    forall eta,
      wf_env G eta ->
      forall i a b u,
        nth_error alphas i = Some a ->
        nth_error betas i = Some b ->
        wf_val u a = true ->
        wf_val (eval_branch_list eta bs i u) b = true).
Proof.
  apply has_type_comb.
  - intros G x s _ Hnth eta Heta; simpl. apply Heta; exact Hnth.
  - intros G s r _ _ IHr eta Heta.
    pose proof (IHr eta Heta) as Hzero.
    destruct (eval_tm eta r); simpl in Hzero; discriminate.
  - intros G _ eta _; reflexivity.
  - intros G s t sigma tau _ IHs _ IHt eta Heta; simpl.
    rewrite (IHs eta Heta), (IHt eta Heta); reflexivity.
  - intros G r sigma tau _ IHr eta Heta; simpl.
    pose proof (IHr eta Heta) as Hpr.
    destruct (eval_tm eta r); simpl in Hpr; try discriminate.
    apply andb_true_iff in Hpr as [H1 _]; exact H1.
  - intros G r sigma tau _ IHr eta Heta; simpl.
    pose proof (IHr eta Heta) as Hpr.
    destruct (eval_tm eta r); simpl in Hpr; try discriminate.
    apply andb_true_iff in Hpr as [_ H2]; exact H2.
  - intros G sigma tau s _ _ IHs eta Heta; simpl.
    apply IHs; exact Heta.
  - intros G sigma tau t _ _ IHt eta Heta; simpl.
    apply IHt; exact Heta.
  - intros G r u v sigma tau rho _ IHr _ IHu _ IHv eta Heta; simpl.
    pose proof (IHr eta Heta) as Hsum.
    destruct (eval_tm eta r) as [| a | b | |]; simpl in Hsum; try discriminate.
    + apply IHu, wf_env_cons; auto.
    + apply IHv, wf_env_cons; auto.
  - intros G F t _ _ IHt eta Heta; simpl.
    apply IHt; exact Heta.
  - intros G F u _ IHu eta Heta; simpl.
    pose proof (IHu eta Heta) as Hmu.
    destruct (eval_tm eta u); simpl in Hmu; try discriminate; exact Hmu.
  - intros G F alphas betas v bs _ HwfF Hca Hcb Hlen _ IHv _ IHbs eta Heta.
    rewrite eval_tm_map_eq.
    eapply eval_map_wf; eauto.
  - intros G t sigma _ _ eta _; simpl.
    apply wf_val_nat_to_tally.
  - intros G m n _ _ _ _ eta _; simpl.
    apply wf_val_nat_to_tally.
  - intros G m n _ _ _ _ eta _; simpl.
    apply wf_val_nat_to_tally.
  - intros G F sigma tau u t b Hcsig Hu IHu _ IHt _ _ eta Heta; simpl.
    pose proof (has_type_closed _ _ _ Hu) as HcMu.
    pose proof (IHu eta Heta) as Hval_u.
    pose proof (wf_val_implies_inhabited _ _ Hval_u) as HinhMu.
    assert (Hinh_sig : is_inhabited sigma = true).
    { apply (lemma_2_4_d F sigma HcMu Hcsig HinhMu).
      intros [z Hz]. exists (eval_tm (scons z eta) t).
      apply IHt, wf_env_cons; auto. }
    eapply (eval_iter_wf (val_depth (eval_tm eta u))); eauto.
    + apply default_val_wf; auto.
    + intros z Hz. apply IHt, wf_env_cons; auto.
  - intros G eta _ [|i] a b u Ha _ _; simpl in Ha; discriminate.
  - intros G a b s alphas betas bs _ IHs _ IHbs eta Heta [|i] a0 b0 u Ha Hb Hu;
      unfold eval_branch_list in *; simpl in *.
    + inversion Ha; inversion Hb; subst.
      apply IHs, wf_env_cons; auto.
    + eapply IHbs; eauto.
Qed.

Theorem eval_tm_wf : forall G t s eta,
  has_type G t s ->
  wf_env G eta ->
  wf_val (eval_tm eta t) s = true.
Proof.
  intros G t s eta Ht Heta.
  eapply (proj1 eval_tm_wf_mut); eauto.
Qed.

(** Environment extensionality, renaming, and substitution soundness *)

Lemma eval_tm_ext : forall t eta1 eta2,
  (forall x, eta1 x = eta2 x) ->
  eval_tm eta1 t = eval_tm eta2 t.
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; auto.
  - rewrite (H eta1 eta2 H1), (H0 eta1 eta2 H1); reflexivity.
  - rewrite (H eta1 eta2 H0); reflexivity.
  - rewrite (H eta1 eta2 H0); reflexivity.
  - rewrite (H eta1 eta2 H0); reflexivity.
  - rewrite (H eta1 eta2 H0); reflexivity.
  - rewrite (H eta1 eta2 H2).
    destruct (eval_tm eta2 r); auto;
      [apply H0 | apply H1]; intros [|x]; simpl; auto.
  - rewrite (H eta1 eta2 H0); reflexivity.
  - rewrite (H eta1 eta2 H0); reflexivity.
  - change (eval_map _ (eval_tm eta1 v) G) with (eval_tm eta1 (TmMap G v bs)).
    change (eval_map _ (eval_tm eta2 v) G) with (eval_tm eta2 (TmMap G v bs)).
    rewrite !eval_tm_map_eq, (H eta1 eta2 H1).
    apply eval_map_ext. intros i a.
    unfold eval_branch_list.
    destruct (nth_error bs i) as [bi|] eqn:Ebi; [| reflexivity].
    rewrite Forall_forall in H0.
    apply nth_error_In in Ebi.
    apply (H0 bi Ebi). intros [|x]; simpl; auto.
  - rewrite (H eta1 eta2 H0); reflexivity.
  - rewrite (H eta1 eta2 H1), (H0 eta1 eta2 H1); reflexivity.
  - rewrite (H eta1 eta2 H1), (H0 eta1 eta2 H1); reflexivity.
  - rewrite (H eta1 eta2 H2), (H1 eta1 eta2 H2).
    apply eval_iter_ext. intro z.
    apply H0. intros [|x]; simpl; auto.
Qed.

Lemma eval_tm_ren : forall t eta xi,
  eval_tm eta (tm_ren xi t) = eval_tm (fun x => eta (xi x)) t.
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; auto.
  - rewrite H, H0; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H. destruct (eval_tm (fun x => eta (xi x)) r); auto.
    + rewrite H0. apply eval_tm_ext; intros [|x]; reflexivity.
    + rewrite H1. apply eval_tm_ext; intros [|x]; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - change (eval_map _ (eval_tm eta (tm_ren xi v)) G)
      with (eval_tm eta (TmMap G (tm_ren xi v) (map (tm_ren (up_ren xi)) bs))).
    change (eval_map _ (eval_tm (fun x => eta (xi x)) v) G)
      with (eval_tm (fun x => eta (xi x)) (TmMap G v bs)).
    rewrite !eval_tm_map_eq, H.
    apply eval_map_ext. intros i a.
    unfold eval_branch_list.
    rewrite nth_error_map.
    destruct (nth_error bs i) as [bi|] eqn:Ebi; simpl; [| reflexivity].
    rewrite Forall_forall in H0.
    pose proof (H0 bi (nth_error_In _ _ Ebi) (scons a eta) (up_ren xi)) as Hbi.
    rewrite Hbi. apply eval_tm_ext; intros [|x]; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H1.
    apply eval_iter_ext. intro z.
    rewrite H0. apply eval_tm_ext; intros [|x]; reflexivity.
Qed.

Lemma eval_tm_subst : forall t eta sub,
  eval_tm eta (tm_subst sub t) = eval_tm (fun x => eval_tm eta (sub x)) t.
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; auto.
  - rewrite H, H0; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H. destruct (eval_tm (fun x => eval_tm eta (sub x)) r); auto.
    + rewrite H0. apply eval_tm_ext; intros [|x]; simpl; [reflexivity | rewrite eval_tm_ren; reflexivity].
    + rewrite H1. apply eval_tm_ext; intros [|x]; simpl; [reflexivity | rewrite eval_tm_ren; reflexivity].
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - change (eval_map _ (eval_tm eta (tm_subst sub v)) G)
      with (eval_tm eta (TmMap G (tm_subst sub v) (map (tm_subst (up_tm sub)) bs))).
    change (eval_map _ (eval_tm (fun x => eval_tm eta (sub x)) v) G)
      with (eval_tm (fun x => eval_tm eta (sub x)) (TmMap G v bs)).
    rewrite !eval_tm_map_eq, H.
    apply eval_map_ext. intros i a.
    unfold eval_branch_list.
    rewrite nth_error_map.
    destruct (nth_error bs i) as [bi|] eqn:Ebi; simpl; [| reflexivity].
    rewrite Forall_forall in H0.
    pose proof (H0 bi (nth_error_In _ _ Ebi) (scons a eta) (up_tm sub)) as Hbi.
    rewrite Hbi. apply eval_tm_ext; intros [|x]; simpl; [reflexivity | rewrite eval_tm_ren; reflexivity].
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H1.
    apply eval_iter_ext. intro z.
    rewrite H0. apply eval_tm_ext; intros [|x]; simpl; [reflexivity | rewrite eval_tm_ren; reflexivity].
Qed.

Lemma eval_tm_subst0 : forall body arg eta,
  eval_tm eta (tm_subst0 arg body) = eval_tm (scons (eval_tm eta arg) eta) body.
Proof.
  intros body arg eta. unfold tm_subst0.
  rewrite eval_tm_subst.
  apply eval_tm_ext. intros [|x]; reflexivity.
Qed.

(** ** Theorem 2.11: Polynomial Size and Evaluation-Cost Soundness *)

Inductive mpoly : Type :=
| MPConst : nat -> mpoly
| MPVar   : nat -> mpoly
| MPAdd   : mpoly -> mpoly -> mpoly
| MPMul   : mpoly -> mpoly -> mpoly.

Fixpoint eval_mpoly (xs : nat -> nat) (p : mpoly) : nat :=
  match p with
  | MPConst c => c
  | MPVar i => xs i
  | MPAdd p1 p2 => eval_mpoly xs p1 + eval_mpoly xs p2
  | MPMul p1 p2 => eval_mpoly xs p1 * eval_mpoly xs p2
  end.

Lemma eval_mpoly_mono : forall p xs1 xs2,
  (forall i, xs1 i <= xs2 i) ->
  eval_mpoly xs1 p <= eval_mpoly xs2 p.
Proof.
  induction p; intros xs1 xs2 Hle; simpl; auto.
  - specialize (IHp1 xs1 xs2 Hle); specialize (IHp2 xs1 xs2 Hle); lia.
  - apply Nat.mul_le_mono; [apply IHp1 | apply IHp2]; exact Hle.
Qed.

Fixpoint mpoly_bind0 (q : mpoly) (p : mpoly) : mpoly :=
  match p with
  | MPConst c => MPConst c
  | MPVar 0 => q
  | MPVar (S i) => MPVar i
  | MPAdd p1 p2 => MPAdd (mpoly_bind0 q p1) (mpoly_bind0 q p2)
  | MPMul p1 p2 => MPMul (mpoly_bind0 q p1) (mpoly_bind0 q p2)
  end.

Lemma eval_mpoly_bind0 : forall p q xs,
  eval_mpoly xs (mpoly_bind0 q p) =
  eval_mpoly (scons (eval_mpoly xs q) xs) p.
Proof.
  induction p; intros q xs; simpl; auto.
  destruct n; reflexivity.
Qed.

(** *** Part (a): Multivariate Polynomial Constructor-Size Bound *)

Fixpoint size_poly (t : tm) : mpoly :=
  let fix sum_branches (pv : mpoly) (bs : list tm) : mpoly :=
    match bs with
    | [] => MPConst 1
    | b :: bs' => MPAdd (mpoly_bind0 pv (size_poly b)) (sum_branches pv bs')
    end
  in
  match t with
  | TmVar x => MPVar x
  | TmAbsurd _ _ => MPConst 1
  | TmUnit => MPConst 1
  | TmPair s1 t1 => MPAdd (MPConst 1) (MPAdd (size_poly s1) (size_poly t1))
  | TmFst r | TmSnd r | TmOut r => size_poly r
  | TmInl _ _ s0 | TmInr _ _ s0 | TmIn _ s0 => MPAdd (MPConst 1) (size_poly s0)
  | TmCase r u v =>
      let pr := size_poly r in
      MPAdd (MPConst 1)
            (MPAdd (mpoly_bind0 pr (size_poly u))
                   (mpoly_bind0 pr (size_poly v)))
  | TmMap _ v bs =>
      let pv := size_poly v in
      MPMul pv (sum_branches pv bs)
  | TmNorm t0 =>
      MPAdd (MPMul (MPConst 2) (size_poly t0)) (MPConst 3)
  | TmAdd m n =>
      MPAdd (MPAdd (size_poly m) (size_poly n)) (MPConst 3)
  | TmMul m n =>
      MPAdd (MPMul (size_poly m) (size_poly n)) (MPConst 3)
  | TmIter _ sigma _ _ b =>
      MPAdd (size_poly b) (MPConst (val_size (default_val sigma)))
  end.

Lemma eval_map_size_bound : forall v G fs K,
  1 <= K ->
  (forall i a, val_size a <= val_size v -> val_size (fs i a) <= K) ->
  val_size (eval_map fs v G) <= val_size v * K.
Proof.
  induction v as [| v IHv | v IHv | v1 IHv1 v2 IHv2 | v IHv];
    intros G fs K HK Hfs; destruct G; simpl; try lia;
    try (pose proof (val_size_pos v); nia);
    try (pose proof (val_size_pos v1); pose proof (val_size_pos v2); nia);
    try (transitivity K; [apply Hfs; simpl; lia | nia]).
  - assert (Hu : val_size (eval_map fs v G1) <= val_size v * K)
      by (apply IHv; [exact HK | intros i a Ha; apply Hfs; simpl; lia]).
    nia.
  - assert (Hu : val_size (eval_map fs v G2) <= val_size v * K)
      by (apply IHv; [exact HK | intros i a Ha; apply Hfs; simpl; lia]).
    nia.
  - assert (Hu1 : val_size (eval_map fs v1 G1) <= val_size v1 * K)
      by (apply IHv1; [exact HK | intros i a Ha; apply Hfs; simpl; lia]).
    assert (Hu2 : val_size (eval_map fs v2 G2) <= val_size v2 * K)
      by (apply IHv2; [exact HK | intros i a Ha; apply Hfs; simpl; lia]).
    nia.
  - assert (Hw : val_size (eval_map fs v (unfold_mu G)) <= val_size v * K)
      by (apply IHv; [exact HK | intros i a Ha; apply Hfs; simpl; lia]).
    nia.
Qed.

(** Theorem 2.11(a): Output constructor size of every term [t] is bounded by
    an explicit multivariate polynomial [size_poly t] in input sizes. *)
Theorem poly_size_soundness : forall (t : tm) (eta : nat -> val),
  val_size (eval_tm eta t) <= eval_mpoly (fun x => val_size (eta x)) (size_poly t).
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; try lia.
  - specialize (H eta); specialize (H0 eta); lia.
  - specialize (H eta). pose proof (val_size_pos (eval_tm eta r)).
    destruct (eval_tm eta r); simpl in *; lia.
  - specialize (H eta). pose proof (val_size_pos (eval_tm eta r)).
    destruct (eval_tm eta r); simpl in *; lia.
  - specialize (H eta); lia.
  - specialize (H eta); lia.
  - specialize (H eta).
    rewrite !eval_mpoly_bind0.
    destruct (eval_tm eta r) as [| a | b | |] eqn:Er; simpl in *; try lia.
    + specialize (H0 (scons a eta)).
      assert (Hmono : eval_mpoly (fun x => val_size (scons a eta x)) (size_poly u) <=
                      eval_mpoly (scons (eval_mpoly (fun x => val_size (eta x)) (size_poly r))
                                        (fun x => val_size (eta x))) (size_poly u))
        by (apply eval_mpoly_mono; intros [|x]; simpl; lia).
      lia.
    + specialize (H1 (scons b eta)).
      assert (Hmono : eval_mpoly (fun x => val_size (scons b eta x)) (size_poly v) <=
                      eval_mpoly (scons (eval_mpoly (fun x => val_size (eta x)) (size_poly r))
                                        (fun x => val_size (eta x))) (size_poly v))
        by (apply eval_mpoly_mono; intros [|x]; simpl; lia).
      lia.
  - specialize (H eta); lia.
  - specialize (H eta). pose proof (val_size_pos (eval_tm eta u)).
    destruct (eval_tm eta u); simpl in *; lia.
  - change (val_size (eval_map _ (eval_tm eta v) G))
      with (val_size (eval_tm eta (TmMap G v bs))).
    rewrite eval_tm_map_eq.
    specialize (H eta).
    set (xs := fun x => val_size (eta x)) in *.
    set (pv := size_poly v) in *.
    set (sum_b := (fix sum_branches (pv0 : mpoly) (bs0 : list tm) {struct bs0} : mpoly :=
                     match bs0 with
                     | [] => MPConst 1
                     | b :: bs' => MPAdd (mpoly_bind0 pv0 (size_poly b)) (sum_branches pv0 bs')
                     end) pv bs).
    assert (HK1 : 1 <= eval_mpoly xs sum_b).
    { unfold sum_b; clear sum_b H0. induction bs as [|b bs' IHbs]; simpl; lia. }
    assert (Hbranch : forall i a,
      val_size a <= val_size (eval_tm eta v) ->
      val_size (eval_branch_list eta bs i a) <= eval_mpoly xs sum_b).
    { unfold sum_b; clear sum_b HK1.
      induction H0 as [| bi bs' Hbi Hbs' IHbs]; intros [|i] a Ha;
        unfold eval_branch_list; simpl; try lia.
      - rewrite eval_mpoly_bind0.
        pose proof (Hbi (scons a eta)) as Hsz.
        assert (Hmono : eval_mpoly (fun x => val_size (scons a eta x)) (size_poly bi) <=
                        eval_mpoly (scons (eval_mpoly xs pv) xs) (size_poly bi))
          by (apply eval_mpoly_mono; intros [|x]; simpl; unfold xs in *; lia).
        lia.
      - specialize (IHbs i a Ha); unfold eval_branch_list in IHbs; lia. }
    pose proof (eval_map_size_bound (eval_tm eta v) G (eval_branch_list eta bs)
                  (eval_mpoly xs sum_b) HK1 Hbranch) as Hmap.
    nia.
  - specialize (H eta). rewrite val_size_nat_to_tally; lia.
  - specialize (H eta); specialize (H0 eta).
    rewrite val_size_nat_to_tally.
    pose proof (tally_to_nat_twice_lt_size (eval_tm eta m)).
    pose proof (tally_to_nat_twice_lt_size (eval_tm eta n)).
    lia.
  - specialize (H eta); specialize (H0 eta).
    rewrite val_size_nat_to_tally.
    pose proof (tally_to_nat_twice_lt_size (eval_tm eta m)).
    pose proof (tally_to_nat_twice_lt_size (eval_tm eta n)).
    nia.
  - specialize (H1 eta).
    pose proof (eval_iter_size_bound
                  (eval_tm eta u) F (val_size (eval_tm eta b))
                  (default_val s) (fun z => eval_tm (scons z eta) t0)) as Hit.
    lia.
Qed.

(** *** Part (b): Multivariate Polynomial Evaluation Step-Cost Bound *)

Fixpoint map_work (cs : nat -> val -> nat) (v : val) (G : ty) {struct v} : nat :=
  match G with
  | TyVar i => 1 + cs i v
  | TyZero | TyOne => 1
  | TySum G1 G2 =>
      match v with
      | VInl u => 1 + map_work cs u G1
      | VInr u => 1 + map_work cs u G2
      | _ => 1
      end
  | TyProd G1 G2 =>
      match v with
      | VPair u1 u2 => 1 + map_work cs u1 G1 + map_work cs u2 G2
      | _ => 1
      end
  | TyMu H =>
      match v with
      | VFold w => 1 + map_work cs w (unfold_mu H)
      | _ => 1
      end
  end.

Fixpoint iter_work_fuel (fuel : nat) (F : ty) (B : nat) (d0 : val)
                        (step : val -> val) (step_cost : val -> nat) (u : val) : nat :=
  match fuel, u with
  | S fuel', VFold v =>
      let rec_w := iter_work_fuel fuel' F B d0 step step_cost in
      let sub_w := map_work (scons rec_w (fun _ _ => 0)) v F in
      let z := eval_map (scons (eval_iter F B d0 step) (fun _ x => x)) v F in
      let r := step z in
      1 + sub_w + step_cost z + val_size r
  | _, _ => 1
  end.

Definition iter_work (F : ty) (B : nat) (d0 : val)
                     (step : val -> val) (step_cost : val -> nat) (u : val) : nat :=
  iter_work_fuel (val_depth u) F B d0 step step_cost u.

Fixpoint eval_cost (eta : nat -> val) (t : tm) : nat :=
  let fix branch_costs (bs : list tm) (i : nat) (a : val) : nat :=
    match bs, i with
    | b :: _, 0 => eval_cost (scons a eta) b
    | _ :: bs', S i' => branch_costs bs' i' a
    | [], _ => 0
    end
  in
  match t with
  | TmVar _ | TmUnit | TmAbsurd _ _ => 1
  | TmPair s1 t1 => 1 + eval_cost eta s1 + eval_cost eta t1
  | TmFst r | TmSnd r | TmInl _ _ r | TmInr _ _ r | TmIn _ r | TmOut r =>
      1 + eval_cost eta r
  | TmCase r u v =>
      1 + eval_cost eta r +
      match eval_tm eta r with
      | VInl a => eval_cost (scons a eta) u
      | VInr b => eval_cost (scons b eta) v
      | _ => 0
      end
  | TmMap G v bs =>
      1 + eval_cost eta v + map_work (branch_costs bs) (eval_tm eta v) G
  | TmNorm t0 =>
      1 + eval_cost eta t0 + val_size (eval_tm eta t0)
  | TmAdd m n =>
      1 + eval_cost eta m + eval_cost eta n +
      val_size (eval_tm eta m) + val_size (eval_tm eta n)
  | TmMul m n =>
      1 + eval_cost eta m + eval_cost eta n +
      val_size (eval_tm eta m) * val_size (eval_tm eta n)
  | TmIter F sigma u t0 b =>
      let B := val_size (eval_tm eta b) in
      let d0 := default_val sigma in
      1 + eval_cost eta u + eval_cost eta b +
      iter_work F B d0
        (fun z => eval_tm (scons z eta) t0)
        (fun z => eval_cost (scons z eta) t0)
        (eval_tm eta u)
  end.

Fixpoint cost_poly (t : tm) : mpoly :=
  let fix sum_branch_costs (pv : mpoly) (bs : list tm) : mpoly :=
    match bs with
    | [] => MPConst 1
    | b :: bs' => MPAdd (mpoly_bind0 pv (cost_poly b)) (sum_branch_costs pv bs')
    end
  in
  match t with
  | TmVar _ | TmUnit | TmAbsurd _ _ => MPConst 1
  | TmPair s1 t1 => MPAdd (MPConst 1) (MPAdd (cost_poly s1) (cost_poly t1))
  | TmFst r | TmSnd r | TmInl _ _ r | TmInr _ _ r | TmIn _ r | TmOut r =>
      MPAdd (MPConst 1) (cost_poly r)
  | TmCase r u v =>
      let pr := size_poly r in
      MPAdd (MPConst 1)
            (MPAdd (cost_poly r)
                   (MPAdd (mpoly_bind0 pr (cost_poly u))
                          (mpoly_bind0 pr (cost_poly v))))
  | TmMap _ v bs =>
      let pv := size_poly v in
      MPAdd (MPConst 1)
            (MPAdd (cost_poly v)
                   (MPMul pv (MPAdd (MPConst 1) (sum_branch_costs pv bs))))
  | TmNorm t0 =>
      MPAdd (MPConst 1) (MPAdd (cost_poly t0) (size_poly t0))
  | TmAdd m n =>
      MPAdd (MPConst 1)
            (MPAdd (MPAdd (cost_poly m) (cost_poly n))
                   (MPAdd (size_poly m) (size_poly n)))
  | TmMul m n =>
      MPAdd (MPConst 1)
            (MPAdd (MPAdd (cost_poly m) (cost_poly n))
                   (MPMul (size_poly m) (size_poly n)))
  | TmIter _ sigma u t0 b =>
      let pu := size_poly u in
      let c0 := MPAdd (size_poly b) (MPConst (val_size (default_val sigma))) in
      let pz := MPMul pu (MPAdd (MPConst 1) (MPAdd pu c0)) in
      let step_k := MPAdd (mpoly_bind0 pz (cost_poly t0))
                          (mpoly_bind0 pz (size_poly t0)) in
      MPAdd (MPConst 1)
            (MPAdd (MPAdd (cost_poly u) (cost_poly b))
                   (MPMul pu (MPAdd (MPConst 3) step_k)))
  end.

Lemma map_work_bound : forall v G cs D,
  1 <= D ->
  (forall i a, val_depth a <= val_depth v -> val_size a <= val_size v ->
               1 + cs i a <= D) ->
  map_work cs v G <= val_size v * D.
Proof.
  induction v; intros G cs D HD Hcs; destruct G; simpl; try lia;
    try (pose proof (val_size_pos v); nia);
    try (pose proof (val_size_pos v1); pose proof (val_size_pos v2); nia);
    try (transitivity D; [apply Hcs; simpl; lia | nia]).
  - assert (Hu : map_work cs v G1 <= val_size v * D)
      by (apply IHv; [exact HD | intros i a Hda Hsa; apply Hcs; simpl; lia]).
    nia.
  - assert (Hu : map_work cs v G2 <= val_size v * D)
      by (apply IHv; [exact HD | intros i a Hda Hsa; apply Hcs; simpl; lia]).
    nia.
  - assert (Hu1 : map_work cs v1 G1 <= val_size v1 * D)
      by (apply IHv1; [exact HD | intros i a Hda Hsa; apply Hcs; simpl; lia]).
    assert (Hu2 : map_work cs v2 G2 <= val_size v2 * D)
      by (apply IHv2; [exact HD | intros i a Hda Hsa; apply Hcs; simpl; lia]).
    nia.
  - assert (Hw : map_work cs v (unfold_mu G) <= val_size v * D)
      by (apply IHv; [exact HD | intros i a Hda Hsa; apply Hcs; simpl; lia]).
    nia.
Qed.

Lemma map_work_telescoping : forall v G cs D,
  1 <= D ->
  (forall i a, val_depth a <= val_depth v -> val_size a <= val_size v ->
               1 + cs i a <= val_size a * D) ->
  map_work cs v G <= val_size v * D.
Proof.
  induction v; intros G cs D HD Hcs; destruct G; simpl; try lia;
    try (pose proof (val_size_pos v); nia);
    try (pose proof (val_size_pos v1); pose proof (val_size_pos v2); nia);
    try (apply Hcs; simpl; lia).
  - assert (Hu : map_work cs v G1 <= val_size v * D)
      by (apply IHv; [exact HD | intros i a Hda Hsa; apply Hcs; simpl; lia]).
    nia.
  - assert (Hu : map_work cs v G2 <= val_size v * D)
      by (apply IHv; [exact HD | intros i a Hda Hsa; apply Hcs; simpl; lia]).
    nia.
  - assert (Hu1 : map_work cs v1 G1 <= val_size v1 * D)
      by (apply IHv1; [exact HD | intros i a Hda Hsa; apply Hcs; simpl; lia]).
    assert (Hu2 : map_work cs v2 G2 <= val_size v2 * D)
      by (apply IHv2; [exact HD | intros i a Hda Hsa; apply Hcs; simpl; lia]).
    nia.
  - assert (Hw : map_work cs v (unfold_mu G) <= val_size v * D)
      by (apply IHv; [exact HD | intros i a Hda Hsa; apply Hcs; simpl; lia]).
    nia.
Qed.

Lemma iter_work_fuel_bound : forall fuel u F B d0 step step_cost U K,
  val_size u <= U ->
  (forall z, val_size z <= U * (1 + U + B + val_size d0) ->
             step_cost z + val_size (step z) <= K) ->
  1 + iter_work_fuel fuel F B d0 step step_cost u <= val_size u * (3 + K).
Proof.
  induction fuel as [|fuel IH]; intros u F B d0 step step_cost U K Hu HK;
    destruct u; simpl in *; try lia;
    try (pose proof (val_size_pos u); nia);
    try (pose proof (val_size_pos u1); pose proof (val_size_pos u2); nia).
  set (D := 3 + K).
  assert (HD : 1 <= D) by (unfold D; lia).
  assert (Hsub : map_work (scons (iter_work_fuel fuel F B d0 step step_cost) (fun _ _ => 0)) u F
                 <= val_size u * D).
  { apply map_work_telescoping; [exact HD |].
    intros [|i] a Hda Hsa; simpl.
    - apply (IH a F B d0 step step_cost U K ltac:(lia) HK).
    - pose proof (val_size_pos a); unfold D; nia. }
  set (z := eval_map (scons (eval_iter F B d0 step) (fun _ x => x)) u F).
  assert (Hz : val_size z <= U * (1 + U + B + val_size d0)).
  { unfold z.
    transitivity (val_size u * (1 + U + B + val_size d0)).
    - apply eval_map_size_bound; [lia |].
      intros [|i] a Ha; simpl.
      + pose proof (eval_iter_size_bound a F B d0 step); lia.
      + lia.
    - apply Nat.mul_le_mono_r; lia. }
  specialize (HK z Hz).
  unfold D in *; nia.
Qed.

(** Theorem 2.11(b): Total evaluation cost of every term [t] is bounded by
    an explicit multivariate polynomial [cost_poly t] in input sizes. *)
Theorem poly_time_soundness : forall (t : tm) (eta : nat -> val),
  eval_cost eta t <= eval_mpoly (fun x => val_size (eta x)) (cost_poly t).
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; try lia.
  - specialize (H eta); specialize (H0 eta); lia.
  - specialize (H eta); lia.
  - specialize (H eta); lia.
  - specialize (H eta); lia.
  - specialize (H eta); lia.
  - specialize (H eta).
    pose proof (poly_size_soundness r eta) as Hsz_r.
    rewrite !eval_mpoly_bind0.
    destruct (eval_tm eta r) as [| a | b | |] eqn:Er; simpl in *; try lia.
    + specialize (H0 (scons a eta)).
      assert (Hmono : eval_mpoly (fun x => val_size (scons a eta x)) (cost_poly u) <=
                      eval_mpoly (scons (eval_mpoly (fun x => val_size (eta x)) (size_poly r))
                                        (fun x => val_size (eta x))) (cost_poly u))
        by (apply eval_mpoly_mono; intros [|x]; simpl; lia).
      lia.
    + specialize (H1 (scons b eta)).
      assert (Hmono : eval_mpoly (fun x => val_size (scons b eta x)) (cost_poly v) <=
                      eval_mpoly (scons (eval_mpoly (fun x => val_size (eta x)) (size_poly r))
                                        (fun x => val_size (eta x))) (cost_poly v))
        by (apply eval_mpoly_mono; intros [|x]; simpl; lia).
      lia.
  - specialize (H eta); lia.
  - specialize (H eta); lia.
  - specialize (H eta).
    pose proof (poly_size_soundness v eta) as Hsz_v.
    set (xs := fun x => val_size (eta x)) in *.
    set (pv := size_poly v) in *.
    set (sum_c := (fix sum_branch_costs (pv0 : mpoly) (bs0 : list tm) {struct bs0} : mpoly :=
                     match bs0 with
                     | [] => MPConst 1
                     | b :: bs' => MPAdd (mpoly_bind0 pv0 (cost_poly b)) (sum_branch_costs pv0 bs')
                     end) pv bs).
    set (bcosts := (fix branch_costs (bs0 : list tm) (i : nat) (a : val) {struct bs0} : nat :=
                      match bs0, i with
                      | b :: _, 0 => eval_cost (scons a eta) b
                      | _ :: bs', S i' => branch_costs bs' i' a
                      | [], _ => 0
                      end) bs).
    assert (HD : 1 <= 1 + eval_mpoly xs sum_c) by lia.
    assert (Hb : forall i a,
      val_depth a <= val_depth (eval_tm eta v) ->
      val_size a <= val_size (eval_tm eta v) ->
      1 + bcosts i a <= 1 + eval_mpoly xs sum_c).
    { unfold bcosts, sum_c; clear bcosts sum_c HD.
      induction H0 as [| bi bs' Hbi Hbs' IHbs]; intros [|i] a Hda Ha; simpl; try lia.
      - rewrite eval_mpoly_bind0.
        pose proof (Hbi (scons a eta)) as Hci.
        assert (Hmono : eval_mpoly (fun x => val_size (scons a eta x)) (cost_poly bi) <=
                        eval_mpoly (scons (eval_mpoly xs pv) xs) (cost_poly bi))
          by (apply eval_mpoly_mono; intros [|x]; simpl; unfold xs in *; lia).
        lia.
      - specialize (IHbs i a Hda Ha); lia. }
    pose proof (map_work_bound (eval_tm eta v) G bcosts (1 + eval_mpoly xs sum_c) HD Hb).
    nia.
  - specialize (H eta); pose proof (poly_size_soundness t0 eta); lia.
  - specialize (H eta); specialize (H0 eta).
    pose proof (poly_size_soundness m eta); pose proof (poly_size_soundness n eta); lia.
  - specialize (H eta); specialize (H0 eta).
    pose proof (poly_size_soundness m eta); pose proof (poly_size_soundness n eta); nia.
  - change (iter_work F _ _ _ _ (eval_tm eta u))
      with (iter_work F (val_size (eval_tm eta b)) (default_val s)
              (fun z => eval_tm (scons z eta) t0)
              (fun z => eval_cost (scons z eta) t0)
              (eval_tm eta u)).
    specialize (H eta); specialize (H1 eta).
    pose proof (poly_size_soundness u eta) as Hsz_u.
    pose proof (poly_size_soundness b eta) as Hsz_b.
    set (xs := fun x => val_size (eta x)) in *.
    set (U := eval_mpoly xs (size_poly u)) in *.
    set (B := val_size (eval_tm eta b)) in *.
    set (d0 := default_val s) in *.
    set (pz := MPMul (size_poly u)
                 (MPAdd (MPConst 1)
                   (MPAdd (size_poly u)
                     (MPAdd (size_poly b) (MPConst (val_size d0)))))).
    rewrite !eval_mpoly_bind0.
    set (PZ := eval_mpoly xs pz).
    set (K := eval_mpoly (scons PZ xs) (cost_poly t0) +
              eval_mpoly (scons PZ xs) (size_poly t0)).
    assert (Hit : 1 + iter_work F B d0
                    (fun z => eval_tm (scons z eta) t0)
                    (fun z => eval_cost (scons z eta) t0)
                    (eval_tm eta u) <= val_size (eval_tm eta u) * (3 + K)).
    { unfold iter_work.
      apply (iter_work_fuel_bound _ _ _ _ _ _ _ U K Hsz_u).
      intros z Hz.
      assert (Hz' : val_size z <= PZ) by (unfold PZ, pz; simpl; fold U; nia).
      pose proof (H0 (scons z eta)) as Hct.
      pose proof (poly_size_soundness t0 (scons z eta)) as Hst.
      assert (Hm1 : eval_mpoly (fun x => val_size (scons z eta x)) (cost_poly t0) <=
                    eval_mpoly (scons PZ xs) (cost_poly t0))
        by (apply eval_mpoly_mono; intros [|x]; simpl; unfold xs in *; lia).
      assert (Hm2 : eval_mpoly (fun x => val_size (scons z eta x)) (size_poly t0) <=
                    eval_mpoly (scons PZ xs) (size_poly t0))
        by (apply eval_mpoly_mono; intros [|x]; simpl; unfold xs in *; lia).
      unfold K; lia. }
    unfold K in *; nia.
Qed.
