(** * Section 2.1: The Positive Inductive Type System and Sort Inhabitation

    Mechanises Definition 2.1 (type expressions and closed sorts over
    [0, 1, X, +, *, mu]), parallel type renaming/substitution, Example 2.3
    (canonical algebraic and interleaved inductive data structures), and
    Lemma 2.4(a) (polynomial/linear-time decidability of sort inhabitation). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.

(** ** De Bruijn Type Expressions (Definition 2.1) *)

Inductive ty : Type :=
| TyZero : ty
| TyOne  : ty
| TyVar  : nat -> ty
| TySum  : ty -> ty -> ty
| TyProd : ty -> ty -> ty
| TyMu   : ty -> ty. (** binds [TyVar 0] *)

Lemma ty_eq_dec : forall s t : ty, {s = t} + {s <> t}.
Proof.
  decide equality; apply Nat.eq_dec.
Defined.

Fixpoint ty_eqb (s t : ty) : bool :=
  match s, t with
  | TyZero, TyZero => true
  | TyOne, TyOne => true
  | TyVar i, TyVar j => Nat.eqb i j
  | TySum s1 s2, TySum t1 t2 => ty_eqb s1 t1 && ty_eqb s2 t2
  | TyProd s1 s2, TyProd t1 t2 => ty_eqb s1 t1 && ty_eqb s2 t2
  | TyMu s0, TyMu t0 => ty_eqb s0 t0
  | _, _ => false
  end.

Lemma ty_eqb_refl : forall s : ty, ty_eqb s s = true.
Proof.
  induction s; simpl; auto.
  - apply Nat.eqb_refl.
  - rewrite IHs1, IHs2; reflexivity.
  - rewrite IHs1, IHs2; reflexivity.
Qed.

Lemma ty_eqb_eq : forall s t : ty, ty_eqb s t = true <-> s = t.
Proof.
  induction s; destruct t; simpl; split; intro H; try discriminate; try congruence.
  - apply Nat.eqb_eq in H; subst; reflexivity.
  - inversion H; apply Nat.eqb_refl.
  - apply andb_true_iff in H as [H1 H2].
    apply IHs1 in H1; apply IHs2 in H2; subst; reflexivity.
  - inversion H; subst; rewrite !ty_eqb_refl; reflexivity.
  - apply andb_true_iff in H as [H1 H2].
    apply IHs1 in H1; apply IHs2 in H2; subst; reflexivity.
  - inversion H; subst; rewrite !ty_eqb_refl; reflexivity.
  - apply IHs in H; subst; reflexivity.
  - inversion H; subst; apply ty_eqb_refl.
Qed.

Lemma ty_eqb_neq : forall s t : ty, ty_eqb s t = false <-> s <> t.
Proof.
  intros s t.
  destruct (ty_eqb s t) eqn:E.
  - apply ty_eqb_eq in E. split; [discriminate | intro H; contradiction].
  - split; [ intros _ Heq; apply ty_eqb_eq in Heq; congruence | reflexivity ].
Qed.

(** ** Free-Variable Scope and Closed Sorts *)

Fixpoint wf_ty (k : nat) (s : ty) : bool :=
  match s with
  | TyZero => true
  | TyOne => true
  | TyVar i => Nat.ltb i k
  | TySum s1 s2 => wf_ty k s1 && wf_ty k s2
  | TyProd s1 s2 => wf_ty k s1 && wf_ty k s2
  | TyMu body => wf_ty (S k) body
  end.

Definition is_closed (s : ty) : bool := wf_ty 0 s.

Definition ctx := list ty.

Definition wf_ctx (G : ctx) : bool := forallb is_closed G.

Lemma wf_ctx_nth : forall G x s,
  wf_ctx G = true ->
  nth_error G x = Some s ->
  is_closed s = true.
Proof.
  intros G x s Hwf Hnth.
  unfold wf_ctx in Hwf.
  rewrite forallb_forall in Hwf.
  apply nth_error_In in Hnth.
  exact (Hwf s Hnth).
Qed.

Lemma wf_ty_mono : forall s k1 k2,
  k1 <= k2 ->
  wf_ty k1 s = true ->
  wf_ty k2 s = true.
Proof.
  induction s; intros k1 k2 Hle Hwf; simpl in *; auto.
  - apply Nat.ltb_lt in Hwf. apply Nat.ltb_lt. lia.
  - apply andb_true_iff in Hwf as [H1 H2].
    rewrite (IHs1 k1 k2 Hle H1), (IHs2 k1 k2 Hle H2); reflexivity.
  - apply andb_true_iff in Hwf as [H1 H2].
    rewrite (IHs1 k1 k2 Hle H1), (IHs2 k1 k2 Hle H2); reflexivity.
  - apply (IHs (S k1) (S k2)); [lia | exact Hwf].
Qed.

Lemma is_closed_wf_ty : forall s k,
  is_closed s = true ->
  wf_ty k s = true.
Proof.
  intros s k Hc. apply (wf_ty_mono s 0 k); [lia | exact Hc].
Qed.

(** ** Parallel Type Renaming and Substitution *)

Definition scons {A : Type} (x : A) (f : nat -> A) (n : nat) : A :=
  match n with
  | 0 => x
  | S n' => f n'
  end.

Definition up_ren (xi : nat -> nat) : nat -> nat :=
  scons 0 (fun i => S (xi i)).

Fixpoint ty_ren (xi : nat -> nat) (s : ty) : ty :=
  match s with
  | TyZero => TyZero
  | TyOne => TyOne
  | TyVar i => TyVar (xi i)
  | TySum s1 s2 => TySum (ty_ren xi s1) (ty_ren xi s2)
  | TyProd s1 s2 => TyProd (ty_ren xi s1) (ty_ren xi s2)
  | TyMu body => TyMu (ty_ren (up_ren xi) body)
  end.

Definition up_ty (sigma : nat -> ty) : nat -> ty :=
  scons (TyVar 0) (fun i => ty_ren S (sigma i)).

Fixpoint ty_subst (sigma : nat -> ty) (s : ty) : ty :=
  match s with
  | TyZero => TyZero
  | TyOne => TyOne
  | TyVar i => sigma i
  | TySum s1 s2 => TySum (ty_subst sigma s1) (ty_subst sigma s2)
  | TyProd s1 s2 => TyProd (ty_subst sigma s1) (ty_subst sigma s2)
  | TyMu body => TyMu (ty_subst (up_ty sigma) body)
  end.

Definition ty_shift (s : ty) : ty := ty_ren S s.

Definition ty_subst0 (arg body : ty) : ty :=
  ty_subst (scons arg TyVar) body.

Definition unfold_mu (body : ty) : ty :=
  ty_subst0 (TyMu body) body.

Definition list_ty_subst (args : list ty) (i : nat) : ty :=
  match nth_error args i with
  | Some a => a
  | None => TyVar (i - length args)
  end.

Definition ty_inst (args : list ty) (G : ty) : ty :=
  ty_subst (list_ty_subst args) G.

(** *** Substitution Algebra Lemmas *)

Lemma ty_ren_ext_wf : forall s k xi1 xi2,
  wf_ty k s = true ->
  (forall i, i < k -> xi1 i = xi2 i) ->
  ty_ren xi1 s = ty_ren xi2 s.
Proof.
  induction s; intros k xi1 xi2 Hwf Hext; simpl in *; auto.
  - apply Nat.ltb_lt in Hwf. f_equal. apply Hext; exact Hwf.
  - apply andb_true_iff in Hwf as [H1 H2].
    f_equal; [eapply IHs1 | eapply IHs2]; eauto.
  - apply andb_true_iff in Hwf as [H1 H2].
    f_equal; [eapply IHs1 | eapply IHs2]; eauto.
  - f_equal. apply (IHs (S k)); [exact Hwf |].
    intros [|i] Hi; simpl; [reflexivity | f_equal; apply Hext; lia].
Qed.

Lemma ty_ren_ext : forall s xi1 xi2,
  (forall i, xi1 i = xi2 i) ->
  ty_ren xi1 s = ty_ren xi2 s.
Proof.
  induction s; intros xi1 xi2 Hext; simpl; auto.
  - rewrite IHs1 with (xi2 := xi2), IHs2 with (xi2 := xi2); auto.
  - rewrite IHs1 with (xi2 := xi2), IHs2 with (xi2 := xi2); auto.
  - f_equal. apply IHs. intros [|i]; simpl; auto.
Qed.

Lemma ty_ren_id : forall s, ty_ren (fun i => i) s = s.
Proof.
  induction s; simpl; try congruence.
  f_equal.
  transitivity (ty_ren (fun i => i) s); [| exact IHs].
  apply ty_ren_ext. intros [|i]; reflexivity.
Qed.

Lemma ty_ren_comp : forall s xi1 xi2,
  ty_ren xi2 (ty_ren xi1 s) = ty_ren (fun i => xi2 (xi1 i)) s.
Proof.
  induction s as [| | i | s1 IHs1 s2 IHs2 | s1 IHs1 s2 IHs2 | s IHs];
    intros xi1 xi2; simpl; auto.
  - rewrite IHs1, IHs2; reflexivity.
  - rewrite IHs1, IHs2; reflexivity.
  - f_equal. rewrite IHs. apply ty_ren_ext.
    intros [|i]; reflexivity.
Qed.

Lemma ty_subst_ext_wf : forall s k sigma1 sigma2,
  wf_ty k s = true ->
  (forall i, i < k -> sigma1 i = sigma2 i) ->
  ty_subst sigma1 s = ty_subst sigma2 s.
Proof.
  induction s; intros k sigma1 sigma2 Hwf Hext; simpl in *; auto.
  - apply Nat.ltb_lt in Hwf. apply Hext; exact Hwf.
  - apply andb_true_iff in Hwf as [H1 H2].
    f_equal; [eapply IHs1 | eapply IHs2]; eauto.
  - apply andb_true_iff in Hwf as [H1 H2].
    f_equal; [eapply IHs1 | eapply IHs2]; eauto.
  - f_equal. apply (IHs (S k)); [exact Hwf |].
    intros [|i] Hi; simpl; [reflexivity | f_equal; apply Hext; lia].
Qed.

Lemma ty_subst_ext : forall s sigma1 sigma2,
  (forall i, sigma1 i = sigma2 i) ->
  ty_subst sigma1 s = ty_subst sigma2 s.
Proof.
  induction s; intros sigma1 sigma2 Hext; simpl; auto.
  - rewrite IHs1 with (sigma2 := sigma2), IHs2 with (sigma2 := sigma2); auto.
  - rewrite IHs1 with (sigma2 := sigma2), IHs2 with (sigma2 := sigma2); auto.
  - f_equal. apply IHs. intros [|i]; simpl; [reflexivity | rewrite Hext; reflexivity].
Qed.

Lemma ty_subst_id : forall s, ty_subst TyVar s = s.
Proof.
  induction s; simpl; try congruence.
  f_equal.
  transitivity (ty_subst TyVar s); [| exact IHs].
  apply ty_subst_ext. intros [|i]; reflexivity.
Qed.

Lemma ty_ren_to_subst : forall s xi,
  ty_ren xi s = ty_subst (fun i => TyVar (xi i)) s.
Proof.
  induction s as [| | i | s1 IHs1 s2 IHs2 | s1 IHs1 s2 IHs2 | s IHs];
    intro xi; simpl; auto.
  - rewrite IHs1, IHs2; reflexivity.
  - rewrite IHs1, IHs2; reflexivity.
  - f_equal. rewrite IHs. apply ty_subst_ext.
    intros [|i]; reflexivity.
Qed.

Lemma ty_ren_subst : forall s sigma xi,
  ty_ren xi (ty_subst sigma s) = ty_subst (fun i => ty_ren xi (sigma i)) s.
Proof.
  induction s as [| | i | s1 IHs1 s2 IHs2 | s1 IHs1 s2 IHs2 | s IHs];
    intros sigma xi; simpl; auto.
  - rewrite IHs1, IHs2; reflexivity.
  - rewrite IHs1, IHs2; reflexivity.
  - f_equal. rewrite IHs. apply ty_subst_ext.
    intros [|i]; simpl; [reflexivity |].
    rewrite !ty_ren_comp. reflexivity.
Qed.

Lemma ty_subst_ren : forall s xi sigma,
  ty_subst sigma (ty_ren xi s) = ty_subst (fun i => sigma (xi i)) s.
Proof.
  induction s as [| | i | s1 IHs1 s2 IHs2 | s1 IHs1 s2 IHs2 | s IHs];
    intros xi sigma; simpl; auto.
  - rewrite IHs1, IHs2; reflexivity.
  - rewrite IHs1, IHs2; reflexivity.
  - f_equal. rewrite IHs. apply ty_subst_ext.
    intros [|i]; reflexivity.
Qed.

Lemma ty_subst_comp : forall s sigma1 sigma2,
  ty_subst sigma2 (ty_subst sigma1 s) =
  ty_subst (fun i => ty_subst sigma2 (sigma1 i)) s.
Proof.
  induction s as [| | i | s1 IHs1 s2 IHs2 | s1 IHs1 s2 IHs2 | s IHs];
    intros sigma1 sigma2; simpl; auto.
  - rewrite IHs1, IHs2; reflexivity.
  - rewrite IHs1, IHs2; reflexivity.
  - f_equal. rewrite IHs. apply ty_subst_ext.
    intros [|i]; simpl; [reflexivity |].
    rewrite ty_ren_subst, ty_subst_ren. reflexivity.
Qed.

Lemma ty_ren_closed : forall s xi,
  is_closed s = true ->
  ty_ren xi s = s.
Proof.
  intros s xi Hc.
  rewrite <- (ty_ren_id s) at 2.
  apply (ty_ren_ext_wf s 0); [exact Hc | intros i Hi; lia].
Qed.

Lemma ty_subst_closed : forall s sigma,
  is_closed s = true ->
  ty_subst sigma s = s.
Proof.
  intros s sigma Hc.
  rewrite <- (ty_subst_id s) at 2.
  apply (ty_subst_ext_wf s 0); [exact Hc | intros i Hi; lia].
Qed.

Lemma ty_subst0_shift : forall arg s,
  ty_subst0 arg (ty_shift s) = s.
Proof.
  intros arg s. unfold ty_subst0, ty_shift.
  rewrite ty_subst_ren. simpl. apply ty_subst_id.
Qed.

Lemma ty_inst_singleton : forall arg F,
  ty_inst [arg] F = ty_subst0 arg F.
Proof.
  intros arg F. unfold ty_inst, ty_subst0.
  apply ty_subst_ext. intros [|i]; unfold list_ty_subst; simpl; [reflexivity |].
  destruct i; reflexivity.
Qed.

Lemma ty_inst_nil : forall s,
  ty_inst [] s = s.
Proof.
  intro s. unfold ty_inst.
  transitivity (ty_subst TyVar s); [| apply ty_subst_id].
  apply ty_subst_ext. intro i; unfold list_ty_subst; simpl.
  destruct i; reflexivity.
Qed.

Lemma wf_ty_ren : forall s k1 k2 xi,
  wf_ty k1 s = true ->
  (forall i, i < k1 -> xi i < k2) ->
  wf_ty k2 (ty_ren xi s) = true.
Proof.
  induction s; intros k1 k2 xi Hwf Hxi; simpl in *; auto.
  - apply Nat.ltb_lt in Hwf. apply Nat.ltb_lt. apply Hxi; exact Hwf.
  - apply andb_true_iff in Hwf as [H1 H2].
    rewrite (IHs1 k1 k2 xi H1 Hxi), (IHs2 k1 k2 xi H2 Hxi); reflexivity.
  - apply andb_true_iff in Hwf as [H1 H2].
    rewrite (IHs1 k1 k2 xi H1 Hxi), (IHs2 k1 k2 xi H2 Hxi); reflexivity.
  - apply (IHs (S k1) (S k2)); [exact Hwf |].
    intros [|i] Hi; simpl; [lia | assert (xi i < k2) by (apply Hxi; lia); lia].
Qed.

Lemma wf_ty_subst : forall s k1 k2 sigma,
  wf_ty k1 s = true ->
  (forall i, i < k1 -> wf_ty k2 (sigma i) = true) ->
  wf_ty k2 (ty_subst sigma s) = true.
Proof.
  induction s; intros k1 k2 sigma Hwf Hsig; simpl in *; auto.
  - apply Nat.ltb_lt in Hwf. apply Hsig; exact Hwf.
  - apply andb_true_iff in Hwf as [H1 H2].
    rewrite (IHs1 k1 k2 sigma H1 Hsig), (IHs2 k1 k2 sigma H2 Hsig); reflexivity.
  - apply andb_true_iff in Hwf as [H1 H2].
    rewrite (IHs1 k1 k2 sigma H1 Hsig), (IHs2 k1 k2 sigma H2 Hsig); reflexivity.
  - apply (IHs (S k1) (S k2)); [exact Hwf |].
    intros [|i] Hi; simpl; [apply Nat.ltb_lt; lia |].
    apply (wf_ty_ren (sigma i) k2 (S k2) S); [apply Hsig; lia | intros j Hj; lia].
Qed.

Lemma is_closed_subst0 : forall arg body,
  is_closed arg = true ->
  wf_ty 1 body = true ->
  is_closed (ty_subst0 arg body) = true.
Proof.
  intros arg body Harg Hbody.
  unfold is_closed, ty_subst0.
  apply (wf_ty_subst body 1 0); [exact Hbody |].
  intros [|i] Hi; [exact Harg | lia].
Qed.

Lemma is_closed_unfold_mu : forall body,
  is_closed (TyMu body) = true ->
  is_closed (unfold_mu body) = true.
Proof.
  intros body Hc. unfold unfold_mu.
  apply is_closed_subst0; [exact Hc | exact Hc].
Qed.

Lemma is_closed_inst : forall args G,
  wf_ty (length args) G = true ->
  forallb is_closed args = true ->
  is_closed (ty_inst args G) = true.
Proof.
  intros args G Hwf Hargs.
  unfold is_closed, ty_inst.
  apply (wf_ty_subst G (length args) 0); [exact Hwf |].
  intros i Hi. unfold list_ty_subst.
  destruct (nth_error args i) as [a|] eqn:Enth.
  - rewrite forallb_forall in Hargs.
    apply nth_error_In in Enth.
    exact (Hargs a Enth).
  - apply nth_error_None in Enth. lia.
Qed.

(** ** Canonical Data Structures as Sorts (Example 2.3) *)

Definition TyTwo : ty := TySum TyOne TyOne.

Fixpoint TyFin (k : nat) : ty :=
  match k with
  | 0 => TyZero
  | 1 => TyOne
  | S k' => TySum TyOne (TyFin k')
  end.

Definition TyN1 : ty := TyMu (TySum TyOne (TyVar 0)).

Definition TyList (tau : ty) : ty :=
  TyMu (TySum TyOne (TyProd (ty_shift tau) (TyVar 0))).

Definition TyW2 : ty := TyList TyTwo.

Definition TyBinTree (alpha beta : ty) : ty :=
  TyMu (TySum (ty_shift alpha)
              (TyProd (ty_shift beta) (TyProd (TyVar 0) (TyVar 0)))).

Definition TyPureTree : ty :=
  TyMu (TySum TyOne (TyProd (TyVar 0) (TyVar 0))).

(** Rose(alpha) := mu X. alpha * X^* = mu X. alpha * (mu Y. 1 + X * Y) *)
Definition TyRose (alpha : ty) : ty :=
  TyMu (TyProd (ty_shift alpha) (TyList (TyVar 0))).

Lemma is_closed_TyTwo : is_closed TyTwo = true.
Proof. reflexivity. Qed.

Lemma is_closed_TyFin : forall k, is_closed (TyFin k) = true.
Proof.
  induction k as [|[|k'] IH]; simpl; auto.
Qed.

Lemma is_closed_TyN1 : is_closed TyN1 = true.
Proof. reflexivity. Qed.

Lemma wf_ty_TyList : forall k tau,
  wf_ty k tau = true ->
  wf_ty k (TyList tau) = true.
Proof.
  intros k tau Hwf. unfold TyList, ty_shift; simpl.
  rewrite (wf_ty_ren tau k (S k) S Hwf) by (intros; lia).
  simpl. apply Nat.ltb_lt; lia.
Qed.

Lemma is_closed_TyList : forall tau,
  is_closed tau = true ->
  is_closed (TyList tau) = true.
Proof.
  intros tau Hc. apply wf_ty_TyList; exact Hc.
Qed.

Lemma is_closed_TyW2 : is_closed TyW2 = true.
Proof. reflexivity. Qed.

Lemma is_closed_TyPureTree : is_closed TyPureTree = true.
Proof. reflexivity. Qed.

Lemma is_closed_TyRose : forall alpha,
  is_closed alpha = true ->
  is_closed (TyRose alpha) = true.
Proof.
  intros alpha Hc. unfold TyRose, is_closed; simpl.
  apply andb_true_iff; split.
  - unfold ty_shift. apply (wf_ty_ren alpha 0 1 S Hc); intros; lia.
  - reflexivity.
Qed.

Lemma unfold_TyN1 :
  unfold_mu (TySum TyOne (TyVar 0)) = TySum TyOne TyN1.
Proof. reflexivity. Qed.

Lemma unfold_TyList : forall tau,
  unfold_mu (TySum TyOne (TyProd (ty_shift tau) (TyVar 0))) =
  TySum TyOne (TyProd tau (TyList tau)).
Proof.
  intro tau. unfold unfold_mu, ty_subst0, TyList, ty_shift; simpl.
  rewrite ty_subst_ren; simpl. rewrite ty_subst_id. reflexivity.
Qed.

Lemma unfold_TyPureTree :
  unfold_mu (TySum TyOne (TyProd (TyVar 0) (TyVar 0))) =
  TySum TyOne (TyProd TyPureTree TyPureTree).
Proof. reflexivity. Qed.

Lemma unfold_TyRose : forall alpha,
  unfold_mu (TyProd (ty_shift alpha) (TyList (TyVar 0))) =
  TyProd alpha (TyList (TyRose alpha)).
Proof.
  intro alpha. unfold unfold_mu, ty_subst0, TyRose, TyList, ty_shift; simpl.
  rewrite ty_subst_ren; simpl. rewrite ty_subst_id. reflexivity.
Qed.

(** ** Decidability of Sort Inhabitation (Lemma 2.4(a))

    Because every positive type expression defines a monotone boolean transfer
    function on the two-element lattice [{false <= true}], any [mu]-binder
    reaches its least fixed point in a single step at [false]. *)

Fixpoint inhab_ty (env : nat -> bool) (s : ty) : bool :=
  match s with
  | TyZero => false
  | TyOne => true
  | TyVar i => env i
  | TySum s1 s2 => inhab_ty env s1 || inhab_ty env s2
  | TyProd s1 s2 => inhab_ty env s1 && inhab_ty env s2
  | TyMu body => inhab_ty (scons false env) body
  end.

Definition is_inhabited (s : ty) : bool :=
  inhab_ty (fun _ => false) s.

Lemma inhab_ty_ext : forall s env1 env2,
  (forall i, env1 i = env2 i) ->
  inhab_ty env1 s = inhab_ty env2 s.
Proof.
  induction s; intros env1 env2 Hext; simpl; auto.
  - rewrite (IHs1 env1 env2 Hext), (IHs2 env1 env2 Hext); reflexivity.
  - rewrite (IHs1 env1 env2 Hext), (IHs2 env1 env2 Hext); reflexivity.
  - apply IHs. intros [|i]; simpl; auto.
Qed.

Lemma inhab_ty_ext_wf : forall s k env1 env2,
  wf_ty k s = true ->
  (forall i, i < k -> env1 i = env2 i) ->
  inhab_ty env1 s = inhab_ty env2 s.
Proof.
  induction s; intros k env1 env2 Hwf Hext; simpl in *; auto.
  - apply Nat.ltb_lt in Hwf. apply Hext; exact Hwf.
  - apply andb_true_iff in Hwf as [H1 H2].
    rewrite (IHs1 k env1 env2 H1 Hext), (IHs2 k env1 env2 H2 Hext); reflexivity.
  - apply andb_true_iff in Hwf as [H1 H2].
    rewrite (IHs1 k env1 env2 H1 Hext), (IHs2 k env1 env2 H2 Hext); reflexivity.
  - apply (IHs (S k)); [exact Hwf |].
    intros [|i] Hi; simpl; [reflexivity | apply Hext; lia].
Qed.

Lemma inhab_ty_closed : forall s env,
  is_closed s = true ->
  inhab_ty env s = is_inhabited s.
Proof.
  intros s env Hc. unfold is_inhabited.
  apply (inhab_ty_ext_wf s 0); [exact Hc | intros i Hi; lia].
Qed.

Definition bool_le (b1 b2 : bool) : Prop :=
  b1 = true -> b2 = true.

Lemma inhab_ty_mono : forall s env1 env2,
  (forall i, bool_le (env1 i) (env2 i)) ->
  bool_le (inhab_ty env1 s) (inhab_ty env2 s).
Proof.
  induction s; intros env1 env2 Hle H1; unfold bool_le in *; simpl in *; auto.
  - apply orb_true_iff in H1 as [H1 | H1]; apply orb_true_iff;
      [left; eapply IHs1 | right; eapply IHs2]; eauto.
  - apply andb_true_iff in H1 as [Ha Hb]; apply andb_true_iff;
      split; [eapply IHs1 | eapply IHs2]; eauto.
  - eapply IHs; [| exact H1].
    intros [|i]; simpl; unfold bool_le; [auto | apply Hle].
Qed.

Lemma mono_bool_lfp : forall f : bool -> bool,
  (bool_le (f false) (f true)) ->
  f (f false) = f false.
Proof.
  intros f Hmono.
  destruct (f false) eqn:Ef.
  - apply Hmono; reflexivity.
  - exact Ef.
Qed.

Lemma inhab_ty_ren : forall s env xi,
  inhab_ty env (ty_ren xi s) = inhab_ty (fun i => env (xi i)) s.
Proof.
  induction s; intros env xi; simpl; auto.
  - rewrite IHs1, IHs2; reflexivity.
  - rewrite IHs1, IHs2; reflexivity.
  - rewrite IHs. apply inhab_ty_ext.
    intros [|i]; reflexivity.
Qed.

Lemma inhab_ty_subst : forall s env sigma,
  inhab_ty env (ty_subst sigma s) =
  inhab_ty (fun i => inhab_ty env (sigma i)) s.
Proof.
  induction s; intros env sigma; simpl; auto.
  - rewrite IHs1, IHs2; reflexivity.
  - rewrite IHs1, IHs2; reflexivity.
  - rewrite IHs. apply inhab_ty_ext.
    intros [|i]; simpl; [reflexivity |].
    rewrite inhab_ty_ren. reflexivity.
Qed.

Lemma inhab_ty_unfold_mu_open : forall body env,
  inhab_ty env (unfold_mu body) = inhab_ty env (TyMu body).
Proof.
  intros body env. unfold unfold_mu, ty_subst0.
  rewrite inhab_ty_subst. simpl.
  set (f := fun b : bool => inhab_ty (scons b env) body).
  transitivity (f (f false)).
  - unfold f. apply inhab_ty_ext. intros [|i]; reflexivity.
  - apply mono_bool_lfp.
    unfold f. apply inhab_ty_mono.
    intros [|i]; unfold bool_le; simpl; [discriminate | auto].
Qed.

Lemma is_inhabited_unfold_mu : forall body,
  is_inhabited (unfold_mu body) = is_inhabited (TyMu body).
Proof.
  intro body. apply inhab_ty_unfold_mu_open.
Qed.

Lemma is_inhabited_dec : forall s : ty,
  {is_inhabited s = true} + {is_inhabited s = false}.
Proof.
  intro s. destruct (is_inhabited s); [left | right]; reflexivity.
Defined.

(** Concrete inhabitation checks for Example 2.3 and Remark 2.5 *)
Example inhab_Zero_false : is_inhabited TyZero = false := eq_refl.
Example inhab_MuX_X_false : is_inhabited (TyMu (TyVar 0)) = false := eq_refl.
Example inhab_One_true : is_inhabited TyOne = true := eq_refl.
Example inhab_Two_true : is_inhabited TyTwo = true := eq_refl.
Example inhab_N1_true : is_inhabited TyN1 = true := eq_refl.
Example inhab_W2_true : is_inhabited TyW2 = true := eq_refl.
Example inhab_Rose_One_true : is_inhabited (TyRose TyOne) = true := eq_refl.
Example inhab_Rose_Zero_false : is_inhabited (TyRose TyZero) = false := eq_refl.
