# typed-bounded-arithmetic

A development and **100% axiom-free Rocq mechanisation** of Cook's $\mathsf{PV}$ (and logical extensions) in multi-sorted first-order logic over algebraic and positive inductive datatypes.

## Repository Layout

- `paper/main.tex` — Standalone LaTeX manuscript (*Polynomially Bounded Arithmetic over Positive Inductive Types: Substructure Induction, Conservativity, and Feasible Constructivity*) developing:
  - Multi-sorted theories $\mu\mathsf{PV}$ and intuitionistic $\mu\mathsf{IPV}$ over closed positive inductive sorts ($0, 1, +, \times, \mu$) with non-dependent conditional Cobham $\beta$-unfolding and $\Delta^{\sqsubset}_0$ substructure induction;
  - The multi-sorted Polynomial Hierarchy ($\Sigma^{\prec}_i, \Pi^{\prec}_i$) and counterparts $\mu\mathsf{S}^i_2$ and $\mu\mathsf{T}^i_2$ of Buss's bounded arithmetic theories $\mathsf{S}^i_2$ and $\mathsf{T}^i_2$;
  - Coding-free metamathematical case studies and an architectural blueprint for a proof assistant;
  - Equivalent context-indexed multi-sorted Hilbert and Natural Deduction calculi.
- `paper/references.bib` — Companion BibTeX database of cited references (`paper/main.tex` also includes a self-contained `thebibliography` block so it compiles directly with `pdflatex`).
- `rocq/` — Constructive, axiom-free Rocq/Coq deep embedding and metatheory of $\mu\mathsf{IPV}$, $\mu\mathsf{PV}$, and $\mu\mathsf{S}^i_2$ (`-Q theories MuPV`):
  - `rocq/theories/Types.v` — Positive inductive type syntax (`ty`), parallel renaming/substitution (`ty_ren`, `ty_subst`, `unfold_mu`, `ty_inst`), canonical sorts (Example 2.3), and polynomial-time sort inhabitation decision procedure (`inhab_ty`, `is_inhabited`, Lemma 2.4(a)).
  - `rocq/theories/Terms.v` — First-order Cobham-bounded term syntax (`tm`), mutual typing (`has_type`, `has_type_branches`, Definition 2.6), renaming/substitution typing preservation, constructive default witnesses and emptiness destructors (`def_tm_typed`, `emp_tm_typed`, Lemma 2.4(b)–(c)), and unrestricted-`iter` exponential/tetration/tree blowup (Proposition 2.7(a)–(b)).
  - `rocq/theories/Semantics.v` — Standard initial-algebra model $\mathfrak{M}$ (`val`, `val_size`, `wf_val`, tally isomorphism, semantic inhabitation Lemma 2.4(d)), semantic substructure relation (`sem_sub`) with polynomial substructure enumeration (`enum_subs_length_le_size`), Cobham-cutoff evaluation (`eval_tm`, `eval_tm_wf`), and explicit multivariate polynomial output-size and evaluation-cost bounds (`poly_size_soundness`, `poly_time_soundness`, Theorem 2.11(a)–(b)).
  - `rocq/theories/Formulas.v` — Multi-sorted first-order formulas (`fm`), $\Delta^{\sqsubset}_0$ bounded quantifiers, linear-time boolean $\Delta^{\sqsubset}_0$ recognizer (`is_Delta0_b_iff`, Definition 3.1), and bounded Polynomial Hierarchy classes $\Sigma^{\prec}_i, \Pi^{\prec}_i, \hat{\Sigma}^{\prec}_i, \hat{\Pi}^{\prec}_i$ (Definition 7.1).
  - `rocq/theories/ProofSystems.v` — Context-indexed multi-sorted Hilbert (`hilbert_prv`, Definition 3.2) and Natural Deduction (`nd_prv`, Definition A.1) calculi, Hilbert $\leftrightarrow$ Natural Deduction equivalence (`prop_A_2_hilbert_nd_equiv`, Proposition A.2), non-logical axioms of $\mu\mathsf{IPV}$, $\mu\mathsf{PV}$, and $\mu\mathsf{S}^i_2$ (Definitions 3.5 & 7.3), constructive $\Delta^{\sqsubset}_0$ semantic decidability (`Delta0_sat_dec`), and standard-model soundness and consistency (`muIPV_sound`, `muPV_sound_Delta0`, `muSi2_sound_Delta0`, `muIPV_consistent`, `muPV_consistent`, `muSi2_consistent`).
  - `rocq/theories/BasicTheory.v` — Object-level theorems proved inside intuitionistic $\mu\mathsf{IPV}$: Remark 2.5, Proposition 3.7(a)(1)–(5), Proposition 3.7(b), Proposition 3.7(c) (conditional Cobham $\beta$-unfolding from invariant obligations), Lemma 3.8(a)–(d) (derived structural induction for general $\mu F$, lists $\tau^*$, binary trees $\mathsf{T}_2$, and nested rose trees $\mathsf{Rose}_\alpha$), Example 4.1 ($\mathsf{N}_1$ Peano induction and tally addition commutativity/associativity/monotonicity), Example 4.2(1) (parametric list length and Cobham binary word concatenation $\mathsf{app}_{\mathsf{W}_2}$), and Proposition 3.9 (sharpness of the $\Delta^{\sqsubset}_0$ restriction on substructure induction).
  - `rocq/theories/Summary.v` — Manuscript-numbered theorem index and `Print Assumptions` audit confirming `Closed under the global context` across all results.
- `Makefile` — Root build targets for compiling and cleaning both the manuscript and the Rocq development.

## Building

### Building Everything (Manuscript + Rocq)

```bash
make
```

### Building Only the Rocq Mechanisation

Compatible with both **Rocq 9.x** (`rocq makefile`) and **Coq $\ge$ 8.18** (`coq_makefile`), using only portable standard-library modules (`Bool`, `Arith`, `Lia`, `List`):

```bash
make rocq
# or directly:
make -C rocq
```

Every theorem in `rocq/theories/` is 100% constructive and axiom-free (**zero** `Axiom`/`Parameter`, **zero** `Admitted`, **zero** `Abort`), audited via `Print Assumptions` at the end of `rocq/theories/Summary.v`.

### Building Only the Manuscript

```bash
make paper
```

This produces `paper/main.pdf` using `latexmk` (or three passes of `pdflatex`). Use `make clean` to remove LaTeX auxiliary files, or `make distclean` to clean all generated LaTeX and Rocq build artifacts.

## Manuscript-to-Rocq Correspondence (Phase 1)

| Manuscript Item | Description | Rocq Module & Symbol |
| :--- | :--- | :--- |
| Definition 2.1 & Example 2.3 | Positive inductive types $\sigma, \tau$, canonical sorts $\mathsf{2}, \mathsf{N}_1, \tau^*, \mathsf{W}_2, \mathsf{T}_2, \mathsf{Rose}_\alpha$ | `Types.ty`, `Types.TyTwo`, `Types.TyN1`, `Types.TyList`, `Types.TyW2`, `Types.TyBinTree`, `Types.TyRose` |
| Lemma 2.4(a) | Decidable sort inhabitation & least fixed point $I(\mu X.F) = I(F[\mu X.F/X])$ | `Types.is_inhabited_dec`, `Types.is_inhabited_unfold_mu` |
| Lemma 2.4(b)–(c) | Closed default witness $\mathsf{def}_\sigma : \sigma$ and emptiness destructor $\mathsf{emp}_\sigma(t) : 0$ | `Terms.def_tm_typed`, `Terms.emp_tm_typed` |
| Lemma 2.4(d) | Syntactic inhabitation iff $\llbracket \sigma \rrbracket_{\mathfrak{M}} \neq \emptyset$ | `Semantics.inhabited_iff_sem_nonempty`, `Semantics.lemma_2_4_d` |
| Remark 2.5 | Object-level refutation of $x : \mu X.X$ and canonical empty-sort isomorphism $0 \cong \mu X.X$ in $\mu\mathsf{IPV}$ | `BasicTheory.remark_2_5_empty_mu_bot`, `BasicTheory.remark_2_5_iso_zero`, `BasicTheory.remark_2_5_iso_empty_mu` |
| Definition 2.6 | First-order Cobham-bounded term calculus & multi-hole functorial `map` typing | `Terms.tm`, `Terms.has_type`, `Terms.has_type_branches` |
| Proposition 2.7(a)–(b) | Unrestricted `iter` yields $2^{|w|}$, $2 \uparrow\uparrow |w|$ on $\mathsf{N}_1$ and size $2^{|w|+1}-1$ trees on $\mathsf{T}_2$ | `Terms.prop_2_7_a_exp`, `Terms.prop_2_7_a_tower`, `Terms.prop_2_7_b_full_tree` |
| Definition 2.10 | Initial-algebra model $\mathfrak{M}$, constructor size, polynomial substructure enumeration, Cobham evaluation | `Semantics.val`, `Semantics.val_size`, `Semantics.enum_subs_spec`, `Semantics.enum_subs_length_le_size`, `Semantics.eval_tm_wf` |
| Theorem 2.11(a)–(b) | Explicit multivariate polynomial bounds on output size and evaluation step-cost | `Semantics.poly_size_soundness`, `Semantics.poly_time_soundness` |
| Definition 3.1 | Multi-sorted formulas, $\Delta^{\sqsubset}_0$ hierarchy, and linear-time boolean $\Delta^{\sqsubset}_0$ checker | `Formulas.fm`, `Formulas.is_Delta0`, `Formulas.is_Delta0_b_iff` |
| Definition 3.2 & Appendix A | Context-indexed Hilbert & Natural Deduction calculi ($\Gamma$-guarded quantifiers) and equivalence | `ProofSystems.hilbert_prv`, `ProofSystems.nd_prv`, `ProofSystems.prop_A_2_hilbert_nd_equiv` |
| Definitions 3.5, 7.1 & 7.3 | Axioms of $\mu\mathsf{IPV}$, $\mu\mathsf{PV}$, and $\mu\mathsf{S}^i_2$ ($\mu\mathsf{S}^0_2 \equiv \mu\mathsf{PV}$) | `ProofSystems.muPV_axiom`, `Formulas.is_SigmaPrec`, `ProofSystems.muSi2_prv`, `ProofSystems.muSi2_zero_iff_muPV` |
| Section 3.2 Soundness | Constructive $\Delta^{\sqsubset}_0$ decidability, standard-model soundness, consistency, empty-sort guard check | `ProofSystems.Delta0_sat_dec`, `ProofSystems.muIPV_sound`, `ProofSystems.muPV_sound_Delta0`, `ProofSystems.muSi2_sound_Delta0`, `ProofSystems.muIPV_consistent`, `ProofSystems.muPV_consistent`, `ProofSystems.muSi2_consistent`, `ProofSystems.empty_sort_forall_bot_provable` |
| Proposition 3.7(a)(1)–(5) | Reflexivity of $\sqsubseteq$, tally $0 \sqsubseteq m$, $\mathsf{S}(m) \sqsubseteq \mathsf{S}(n) \leftrightarrow m \sqsubseteq n$, strict irreflexivity, cancellation | `BasicTheory.prop_3_7_a_refl`, `BasicTheory.prop_3_7_a_zero`, `BasicTheory.prop_3_7_a_succ_iff`, `BasicTheory.prop_3_7_a_irrefl`, `BasicTheory.prop_3_7_a_succ_cancel` |
| Proposition 3.7(b) | Strict substructure step $y \sqsubseteq \mathsf{out}(v) \to y \sqsubset v$ for recursive sorts $\mu X.F$ | `BasicTheory.prop_3_7_b_strict_sub_mu` |
| Proposition 3.7(c) | Conditional Cobham $\beta$-unfolding from invariant step obligations in $\mu\mathsf{IPV}$ | `BasicTheory.prop_3_7_c_cobham_invariant`, `BasicTheory.prop_3_7_c_cobham_unfold` |
| Lemma 3.8(a)–(d) | Derived $\Delta^{\sqsubset}_0$ structural induction for general $\mu X.F$, lists $\tau^*$, binary trees $\mathsf{T}_2$, and rose trees $\mathsf{Rose}_\alpha$ | `BasicTheory.lemma_3_8_a_unbounded_ind`, `BasicTheory.lemma_3_8_b_list_ind`, `BasicTheory.lemma_3_8_c_tree_ind`, `BasicTheory.lemma_3_8_d_rose_ind` |
| Proposition 3.9 | $\mu\mathsf{IPV} + \Sigma_1(\Delta^{\sqsubset}_0)\text{-}\mathsf{IND} \vdash \forall w^{\mathsf{W}_2}.\,\Theta(w)$, semantic $2^{|w|}$ blowup, non-witnessability in $\mu\mathsf{IPV}/\mu\mathsf{PV}/\mu\mathsf{S}^i_2$ | `BasicTheory.prop_3_9_provable_totality`, `BasicTheory.prop_3_9_semantic_exp`, `BasicTheory.prop_3_9_no_muPV_witness`, `BasicTheory.prop_3_9_unprovable_witness_in_muPV`, `BasicTheory.prop_3_9_unprovable_witness_in_muSi2` |
| Examples 4.1 & 4.2(1) | $\mathsf{N}_1$ Peano induction & commutative monoid laws; parametric list length; Cobham concatenation $\mathsf{app}_{\mathsf{W}_2}$ | `BasicTheory.n1_ind_prv`, `BasicTheory.add_comm_prv`, `BasicTheory.add_assoc_prv`, `BasicTheory.list_len_cons_prv`, `BasicTheory.app_W2_nil_prv`, `BasicTheory.app_W2_cons_prv` |

## Roadmap for Phases 2–4

- **Phase 2 (Sections 4–5 — Expressive Power & Conservativity over Cook's $\mathsf{PV}$):**
  - Full programming library over $\mathsf{W}_2$, $\tau^*$, and $\mathsf{T}_2$ (`rev`, `take`/`drop`, binary tally-to-dyadic bridge, tree traversal, polynomial-time TM step simulation).
  - Theorem 4.4 ($\mathsf{FP}$-completeness of closed $\mu\mathsf{PV}$-terms over $\mathsf{W}_2$).
  - Section 5 bit-string serialization/parsing bijections $(\mathsf{enc}_\sigma, \mathsf{dec}_\sigma)$ and Theorem 5.6 (conservativity of $\mu\mathsf{PV}$ over single-sorted $\mathsf{PV}$ on $\mathsf{W}_2$).
- **Phase 3 (Section 6 — Feasible Constructivity of $\mu\mathsf{IPV}$):**
  - Functional/Dialectica witnessing interpretation extracting $\mu\mathsf{PV}$-terms from $\mu\mathsf{IPV}$ proofs of $\forall x^\sigma\,\exists y^\tau.\,\varphi(x, y)$ ($\varphi \in \Delta^{\sqsubset}_0$, Theorem 6.3 / Corollary 6.5).
- **Phase 4 (Sections 7–8 — Bounded Arithmetic Hierarchy $\mu\mathsf{S}^i_2, \mu\mathsf{T}^i_2$ & Coding-Free Case Studies):**
  - Complete theories $\mu\mathsf{T}^i_2$, $\Sigma^{\prec}_i$-$\mathsf{LMIN}$ / replacement principles, and conservativity over Buss's $\mathsf{S}^i_2$ and $\mathsf{T}^i_2$ (Section 7).
  - Coding-free metamathematical case studies over inductive ASTs (propositional proof verification / reflection principles, Section 8).
