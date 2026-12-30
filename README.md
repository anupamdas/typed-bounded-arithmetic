# Bounded Arithmetic with Types

> [!WARNING]
> **Experimental Prerelease Software (Pre-Alpha / Alpha — Polly `v0.1` / `0.1.0-alpha`)**
> Polly is research prototype software at the **pre-alpha / alpha stage**. APIs, CLI flags, surface syntax, LSP extensions, and code emitters may change without notice. Its Layer 1 trusted checking kernel (`rocq/theories/KernelChecker.v` and zero-dependency `prover/src/kernel/`) remains frozen at **Version 0 (`v0`)**.

A research monograph, axiom-free Rocq mechanisation, **Polly**, a **standalone zero-dependency Rust proof assistant & program extractor (`polly`)**, and a **client-side WebAssembly browser workbench** for Cook's $\mathsf{PV}$ and its bounded-arithmetic hierarchy in multi-sorted first-order logic over positive inductive datatypes ($\mu\mathsf{IPV}$, $\mu\mathsf{PV}$, $\mu\mathsf{IS}^i_2$, $\mu\mathsf{S}^i_2$, $\mu\mathsf{IT}^i_2$, $\mu\mathsf{T}^i_2$).

## Versioning: Polly `v0` vs. Polly `v0.1` (`0.1.0-alpha`)

- **Polly Version 0 (`v0` — unmodified baseline):** The original unmodified prototype over the Rocq-verified Layer 1 kernel. **All 65 controlled automechanisation trials, demos, and comparisons archived under [`benchmarks/`](benchmarks/)** (`Experiments 1–4` vs. Direct Lean 4 and Direct Rocq) evaluated **Polly `v0` with zero ergonomic, UI, CLI, tactic, pretty-printing, Rocq-export, or extraction improvements made at all to the basic implementation** (and zero `import`s allowed).
- **Polly Version 0.1 (`v0.1` / `0.1.0-alpha` — current pre-alpha/alpha prerelease):** Implements `IMP-01`–`IMP-10` and interactive IDE/Studio upgrades (DAG `let`-shared Rocq export, token-lean `inspect`/`check` flags, `simp [...]` & auto-`refl`, `(D1)` unit normalization, `if`/`then`/`else` & term `match`, `leaf`/`node`, `_` wildcard unification, `rec def` collision hints, footprint tightening hints, fast `by_cases` Dialectica extraction, live LSP infoview/completion/definition/codeActions, and Web Studio Auto-Check/scaffolds) **with zero changes to the frozen `v0` Layer 1 kernel** (`rocq/theories/` and `prover/src/kernel/`).

## Live Browser Workbench & Case Studies Studio

Try the proof assistant (`v0.1-alpha`, pre-alpha prerelease) directly in your browser—no installation required:

> **[Launch the Polly Browser Proof Assistant & Case Studies Studio →](https://anupamdas.github.io/typed-bounded-arithmetic/)**

Powered by a standalone `wasm32-unknown-unknown` build of the zero-dependency Rust kernel running inside a client-side Web Worker, the workbench lets you:

- **Write & Kernel-Verify `.polly` Proofs Live:** Full Layer 2 syntax highlighting, jump-to-line diagnostics, cursor **LSP hover tooltips**, and interactive `?` / `?label` goal-hole sequents ($\Gamma; \Delta \vdash \varphi$).
- **Evaluate Terms & Complexity Bounds:** Execute closed multi-sorted terms in the standard initial-algebra model $\mathfrak{M}$ with exact step counts and saturating **Theorem 2.11** multivariate output-size and evaluation-cost bounding polynomials.
- **Extract Certified Polynomial-Time Programs (Layer 4):** Run compositional Gödel–Gentzen $\neg\neg$-translation (post-checked via `check_cproof_entry`), Gödel Dialectica $\Pi_2$ witnessing, and constant-round **KPT Student–Teacher** protocol extraction (with commutative-conversion IR optimization `simplify_htm`) targeting **Higher-Order IR**, **OCaml**, **Haskell**, **Common Lisp (LISP)**, **Rust**, and **Python 3**.
- **Export Sliced Rocq Certificates (Layer 1):** Slice any individual theorem's transitive `KProof::Lemma` closure (`slice_module_by_names`) to a standalone `.v` certificate verified against axiom-free [`rocq/theories/KernelChecker.v`](rocq/theories/KernelChecker.v) (`Closed under the global context`) or export Layer 1 S-expressions (`.sexpr`).
- **Resize Every Frame:** Drag the splitters between the module sidebar, source editor, LSP hover panel, and the Proofs & Goals / Eval / Extraction / Rocq workbench (also keyboard-accessible via arrow keys; double-click a splitter or use **Reset Layout** to restore defaults). Pane sizes persist across reloads.

Quick-launch presets directly in the hosted workbench:
- [Interactive Goal-Hole Tutorial](https://anupamdas.github.io/typed-bounded-arithmetic/?example=tutorial_holes) (`?base` / `?step` holes $\to$ verified $\Pi_2$ extraction)
- [§8.1 Cook–Levin & Tseitin Compilation](https://anupamdas.github.io/typed-bounded-arithmetic/?example=cook_levin_tseitin) (`[IPV]`)
- [§8.2 Karp–Lipton & KPT SAT Self-Reducibility](https://anupamdas.github.io/typed-bounded-arithmetic/?example=karp_lipton_kpt) (`[IPV]`, `[PV]` 2-round KPT)
- [§8.3 Propositional PK-to-Frege p-Simulation](https://anupamdas.github.io/typed-bounded-arithmetic/?example=p_simulation_pk_frege) (`[IPV]`)
- [§8.4 Weighted Graph Local Max-Cut](https://anupamdas.github.io/typed-bounded-arithmetic/?example=local_max_cut) (`[IPV]`, `[IS12]` PLS search)
- [§8.5 Dyadic Binary-Weighted Local Search](https://anupamdas.github.io/typed-bounded-arithmetic/?example=dyadic_local_search) (`[IPV]`, `[IS22]`, `[S22]`, Theorem 5.2 `delta0_lem`)
- [Multi-Tier Program Extraction Showcase](https://anupamdas.github.io/typed-bounded-arithmetic/?example=extraction_showcase) (`[IPV]`, `[IS12]`, `[PV]`, `[S12]`)

## Project Scope & Contributions

1. **Theoretical Development (`paper/main.tex`):**
   - Multi-sorted bounded arithmetic theories $\mu\mathsf{IPV}$ (intuitionistic) and $\mu\mathsf{PV}$ (classical) over arbitrary closed positive inductive types ($0, 1, +, \times, \mu$) with non-dependent conditional Cobham $\beta$-unfolding and $\Delta^{\sqsubset}_0$ substructure induction.
   - Multi-sorted Bounded Polynomial Hierarchy classes ($\Sigma^{\prec}_i, \Pi^{\prec}_i$), intuitionistic variants $\mu\mathsf{IS}^i_2, \mu\mathsf{IT}^i_2$, classical $\mu\mathsf{S}^i_2, \mu\mathsf{T}^i_2$, $\mathsf{FP}$/$\mathsf{PH}$ characterizations, and conservativity/interpretability results against single-sorted $\mathsf{PV}, \mathsf{PV}_1, S^i_2(\mathsf{PV}), T^i_2(\mathsf{PV})$.
   - Equivalent context-indexed Hilbert and Natural Deduction calculi, $\Pi^{\sqsubset}_2$-conservativity & witnessing, coding-free complexity-theoretic case studies (Section 8), and the 4-layer proof-assistant blueprint.
2. **100% Axiom-Free Rocq Metatheory & Certified Checking Kernel (`rocq/theories/`):**
   - Complete constructive mechanisation of Sections 2–7 and Appendix A (`Print Assumptions` confirmed `Closed under the global context` across all theorems in [`rocq/theories/Summary.v`](rocq/theories/Summary.v)).
   - Verified executable Natural Deduction proof-certificate checker [`rocq/theories/KernelChecker.v`](rocq/theories/KernelChecker.v) (`check_module`, `check_module_sound`) across $\mu\mathsf{IPV}$, $\mu\mathsf{PV}$, $\mu\mathsf{IS}^i_2$, and $\mu\mathsf{S}^i_2$.
3. **Zero-Dependency 4-Layer Rust Proof Assistant (`prover/`):**
   - **Layer 1 — Trusted Kernel, Semantics & Rocq Bridge:** Standalone zero-crate TCB (`prover/Cargo.toml` keeps `[dependencies]` empty) matching `KernelChecker.v`, paired with standard-model `Val` evaluation, saturating Theorem 2.11 complexity bounds, `.sexpr` interchange, transitive-closure slicing, and live `coqc` verification.
   - **Layer 2 — `.polly` Surface Language, Elaborator & Interactive IDE Support:** Span-tracked lexer/parser with prefix theorem/lemma theory tags (`theorem [IPV] ...`, `theorem [PV] ...`, `theorem [S12] ...`, `theorem [S2] ...`), DAG multi-file `import` linker (`std.*`, `-I`, `as`), `rec def` structural recursion (Remark 4.6 finite-sort auto-bounds & `bounded_by` equation compiler), `cases` destructuring, interactive `?`/`?label` goal-hole diagnostics, bidirectional de Bruijn elaborator, CLI (`polly check`, `inspect`, `elaborate`, `export-rocq --theorem`, `eval`, `bounds`, `extract`), zero-dependency LSP 3.17 stdio server (`polly lsp`), and VS Code extension ([`prover/editors/vscode/`](prover/editors/vscode/)).
   - **Layer 3 — Proof-Producing Tactics, Standard Library & Case Studies:** Constructive substructure reflexivity & `sub_auto`, `contradiction`/`discriminate`, ground `decide`, Theorem 5.2 open $\Delta^{\sqsubset}_0$ Excluded Middle (`delta0_lem`/`by_cases` without `KProof::Lem`), `simp`/`simp_eq`, `rw`, `cong`, `unfold_iter`, `n1_ring`, `n1_linarith`, derived structural induction (`n1_ind`, `list_ind`, `tree_ind`, `sub_ind`), a 7-module pure `[IPV]` standard library ([`prover/stdlib/`](prover/stdlib/)), and concrete formalizations of all five Section 8 / 8.5 complexity case studies ([`prover/examples/`](prover/examples/)).
   - **Layer 4 — Certified Program Extraction (`polly extract`):** Self-checked Gödel–Gentzen $\neg\neg$-translation to `Lem`-free `CProof`, Gödel Dialectica / bounded DP $\Pi_2$ polynomial-time witness extraction (`tier <= 1`), constant-round KPT Student–Teacher unfolding (`Delta0` tier), commutative-conversion & dead-counterexample IR optimizer (`simplify_htm`), and standalone emitters for **OCaml** (`ocamlc`), **Common Lisp / LISP** (`sbcl`), **Haskell** (`ghc -Werror`), **Rust** (`rustc --edition 2021 -D warnings`), **Python 3**, and **Higher-Order IR**.
4. **Client-Side WebAssembly Browser Studio (`web/`):**
   - Zero-import `wasm32-unknown-unknown` C-ABI JSON bridge ([`web/wasm/`](web/wasm/)) with embedded `std.*` fallback (`embedded_stdlib_source`) and Vanilla ES-module Web Worker studio ([`web/static/`](web/static/)) bundling all 16 verified modules, verified automatically via Node 22 ([`web/test_wasm.mjs`](web/test_wasm.mjs)) and hosted live on GitHub Pages.

## Repository Layout

- `paper/main.tex` — Standalone LaTeX manuscript (*Polynomially Bounded Arithmetic over Positive Inductive Types: Substructure Induction, Conservativity, and Feasible Constructivity*).
- `paper/main.pdf` — Pre-compiled PDF of the manuscript (regenerate with `make paper`).
- `paper/references.bib` — Companion BibTeX database (`paper/main.tex` also embeds a self-contained `thebibliography` block for direct `pdflatex` compilation).
- `rocq/` — Constructive, axiom-free Rocq/Coq deep embedding and metatheory of Sections 2–7, Appendix A, and the executable certificate checker (`-Q theories MuPV`):
  - `rocq/theories/Types.v` — Positive inductive type syntax (`ty`), parallel renaming/substitution (`ty_ren`, `ty_subst`, `unfold_mu`, `ty_inst`), canonical sorts (Example 2.3), and polynomial-time sort inhabitation decision procedure (`inhab_ty`, `is_inhabited`, Lemma 2.4(a)).
  - `rocq/theories/Terms.v` — First-order Cobham-bounded term syntax (`tm`), mutual typing (`has_type`, `has_type_branches`, Definition 2.6), renaming/substitution typing preservation, constructive default witnesses and emptiness destructors (`def_tm_typed`, `emp_tm_typed`, Lemma 2.4(b)–(c)), and unrestricted-`iter` exponential/tetration/tree blowup (Proposition 2.7(a)–(b)).
  - `rocq/theories/Semantics.v` — Standard initial-algebra model $\mathfrak{M}$ (`val`, `val_size`, `wf_val`, tally isomorphism, semantic inhabitation Lemma 2.4(d)), semantic substructure relation (`sem_sub`) with polynomial substructure enumeration (`enum_subs_length_le_size`), Cobham-cutoff evaluation (`eval_tm`, `eval_tm_wf`), and explicit multivariate polynomial output-size and evaluation-cost bounds (`poly_size_soundness`, `poly_time_soundness`, Theorem 2.11(a)–(b)).
  - `rocq/theories/Formulas.v` — Multi-sorted first-order formulas (`fm`), $\Delta^{\sqsubset}_0$ bounded quantifiers, linear-time boolean $\Delta^{\sqsubset}_0$ recognizer (`is_Delta0_b_iff`, Definition 3.1), and bounded Polynomial Hierarchy classes $\Sigma^{\prec}_i, \Pi^{\prec}_i, \hat{\Sigma}^{\prec}_i, \hat{\Pi}^{\prec}_i$ (Definition 7.1).
  - `rocq/theories/ProofSystems.v` — Context-indexed multi-sorted Hilbert (`hilbert_prv`, Definition 3.2) and Natural Deduction (`nd_prv`, Definition A.1) calculi, Hilbert $\leftrightarrow$ Natural Deduction equivalence (`prop_A_2_hilbert_nd_equiv`, Proposition A.2), non-logical axioms of $\mu\mathsf{IPV}$, $\mu\mathsf{PV}$, and $\mu\mathsf{S}^i_2$ (Definitions 3.5 & 7.4), constructive $\Delta^{\sqsubset}_0$ semantic decidability (`Delta0_sat_dec`), and standard-model soundness and consistency (`muIPV_sound`, `muPV_sound_Delta0`, `muSi2_sound_Delta0`, `muIPV_consistent`, `muPV_consistent`, `muSi2_consistent`).
  - `rocq/theories/BasicTheory.v` — Object-level theorems proved inside intuitionistic $\mu\mathsf{IPV}$: Remark 2.5, Proposition 3.7(a)(1)–(5), Proposition 3.7(b), Proposition 3.7(c) (conditional Cobham $\beta$-unfolding from invariant obligations), Lemma 3.8(a)–(d) (derived structural induction for general $\mu F$, lists $\tau^*$, binary trees $\mathsf{T}_2$, and nested rose trees $\mathsf{Rose}_\alpha$), Example 4.1 ($\mathsf{N}_1$ Peano induction and tally addition commutativity/associativity/monotonicity), Example 4.2(1) (parametric list length and Cobham binary word concatenation $\mathsf{app}_{\mathsf{W}_2}$), and Proposition 3.9 (sharpness of the $\Delta^{\sqsubset}_0$ restriction on substructure induction).
  - `rocq/theories/ExamplesFP.v` — Section 4: Example 4.1 (ordered commutative semiring on $\mathsf{N}_1$, trichotomy), Example 4.2 (list concatenation and involutive reversal), Example 4.3 (dyadic primitives), Remark 4.6, and combinator engines.
  - `rocq/theories/SerializationFP.v`, `rocq/theories/FPCompleteness.v` — Lemma 4.4 (uniform prefix serialization $\mathsf{enc}_\sigma$) and Theorem 4.5 ($\mathsf{FP}$-completeness over arbitrary inhabited inductive sorts).
  - `rocq/theories/PropReflection.v` — Example 4.7 (native propositional formulas, Gentzen $\mathsf{PK}$ proofs, Cook's $\mathsf{RFN}$ in $\mu\mathsf{IPV}$).
  - `rocq/theories/Delta0Decidability.v` — Lemma 5.1 and Theorem 5.2 (characteristic terms and constructive decidability of $\Delta^{\sqsubset}_0$ in $\mu\mathsf{IPV}$).
  - `rocq/theories/Witnessing.v` — Theorem 5.3 ($\Pi^{\sqsubset}_2$-conservativity of $\mu\mathsf{PV}$ over $\mu\mathsf{IPV}$ and polynomial-time witnessing).
  - `rocq/theories/ConservativityPV.v` — Section 6: single-sorted $\mathsf{PV}$, $\mathsf{PV}_1$, $S^i_2(\mathsf{PV})$, $T^i_2(\mathsf{PV})$; Theorem 6.1, Remark 6.2, Corollary 6.3.
  - `rocq/theories/BH*.v`, `rocq/theories/BoundedHierarchy.v` — Section 7 (see the module index in `BoundedHierarchy.v`): Example 7.2, Theorem 7.3, Proposition 7.5, Theorem 7.6, Definition 7.7, Theorem 7.8, Theorem 7.10, Corollary 7.11 (transfer form), Remark 7.12 (partial).
  - `rocq/theories/Summary.v` — Manuscript-numbered theorem index and `Print Assumptions` audit confirming `Closed under the global context` across all results.
  - `rocq/theories/KernelChecker.v` — Executable, 100% axiom-free Natural Deduction proof-certificate checker (`check_module`, `check_module_sound`) across $\mu\mathsf{IPV}$, $\mu\mathsf{PV}$, $\mu\mathsf{IS}^i_2$, and $\mu\mathsf{S}^i_2$, backing the standalone Rust prover's Rocq verification bridge.
- `prover/` — Standalone zero-dependency Rust proof assistant (`polly-prover` / `polly` CLI), surface syntax, tactics, standard library, Section 8 case studies, LSP server, VS Code extension, and Layer 4 program extraction (`prover/README.md`, `AGENTS.md`).
- `web/` — Zero-dependency `wasm32-unknown-unknown` bridge (`web/wasm/`), corpus generator (`web/gen_corpus.py`), Node WASM verification harness (`web/test_wasm.mjs`), and static Browser Proof Assistant & Case Studies Studio (`web/static/`), deployed live at [https://anupamdas.github.io/typed-bounded-arithmetic/](https://anupamdas.github.io/typed-bounded-arithmetic/).
- `benchmarks/` — Blinded LLM automechanisation benchmark suite (`65` trials across Polly, Direct Lean 4, and Direct Rocq), axiom-free Lean 4 kernel port (`benchmarks/lean_env/`), Layer 4 extracted programs, raw JSON telemetry, and experimental survey ([`benchmarks/README.md`](benchmarks/README.md)).
- `Makefile` — Root build targets for the manuscript (`paper`), Rocq development (`rocq`, `rocq-kernel`), Rust prover (`prover`, `test-prover`), WebAssembly Browser Studio (`web`), and cleanup (`clean`, `distclean`).

## Building & Verification

Compatible with both **Rocq 9.x** / **Coq $\ge$ 8.18** (`Bool`, `Arith`, `Lia`, `List` only) and standard **Rust (2021 edition)** with zero external crates in `prover/` and `web/wasm/`.

```bash
# Build everything (manuscript, Rocq mechanisation, and polly CLI)
make

# Build only the 100% axiom-free Rocq mechanisation (or just KernelChecker.vo)
make rocq
make rocq-kernel

# Build and run the full Rust prover test suite (rebuilds KernelChecker.vo, runs live coqc/rustc/python3/ocamlc/sbcl/ghc checks)
make prover
RUSTFLAGS="-D warnings" make test-prover

# Build and verify the zero-dependency WebAssembly Browser Studio locally (requires rustup target wasm32-unknown-unknown)
make web
node web/test_wasm.mjs

# Build only the LaTeX manuscript (paper/main.pdf)
make paper
```


## Manuscript-to-Rocq Correspondence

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
| Definitions 3.5, 7.1 & 7.4 | Axioms of $\mu\mathsf{IPV}$, $\mu\mathsf{PV}$, and $\mu\mathsf{S}^i_2$ ($\mu\mathsf{S}^0_2 \equiv \mu\mathsf{PV}$) | `ProofSystems.muPV_axiom`, `Formulas.is_SigmaPrec`, `ProofSystems.muSi2_prv`, `ProofSystems.muSi2_zero_iff_muPV` |
| Section 3.2 Soundness | Constructive $\Delta^{\sqsubset}_0$ decidability, standard-model soundness, consistency, empty-sort guard check | `ProofSystems.Delta0_sat_dec`, `ProofSystems.muIPV_sound`, `ProofSystems.muPV_sound_Delta0`, `ProofSystems.muSi2_sound_Delta0`, `ProofSystems.muIPV_consistent`, `ProofSystems.muPV_consistent`, `ProofSystems.muSi2_consistent`, `ProofSystems.empty_sort_forall_bot_provable` |
| Proposition 3.7(a)(1)–(5) | Reflexivity of $\sqsubseteq$, tally $0 \sqsubseteq m$, $\mathsf{S}(m) \sqsubseteq \mathsf{S}(n) \leftrightarrow m \sqsubseteq n$, strict irreflexivity, cancellation | `BasicTheory.prop_3_7_a_refl`, `BasicTheory.prop_3_7_a_zero`, `BasicTheory.prop_3_7_a_succ_iff`, `BasicTheory.prop_3_7_a_irrefl`, `BasicTheory.prop_3_7_a_succ_cancel` |
| Proposition 3.7(b) | Strict substructure step $y \sqsubseteq \mathsf{out}(v) \to y \sqsubset v$ for recursive sorts $\mu X.F$ | `BasicTheory.prop_3_7_b_strict_sub_mu` |
| Proposition 3.7(c) | Conditional Cobham $\beta$-unfolding from invariant step obligations in $\mu\mathsf{IPV}$ | `BasicTheory.prop_3_7_c_cobham_invariant`, `BasicTheory.prop_3_7_c_cobham_unfold` |
| Lemma 3.8(a)–(d) | Derived $\Delta^{\sqsubset}_0$ structural induction for general $\mu X.F$, lists $\tau^*$, binary trees $\mathsf{T}_2$, and rose trees $\mathsf{Rose}_\alpha$ | `BasicTheory.lemma_3_8_a_unbounded_ind`, `BasicTheory.lemma_3_8_b_list_ind`, `BasicTheory.lemma_3_8_c_tree_ind`, `BasicTheory.lemma_3_8_d_rose_ind` |
| Proposition 3.9 | $\mu\mathsf{IPV} + \Sigma_1(\Delta^{\sqsubset}_0)\text{-}\mathsf{IND} \vdash \forall w^{\mathsf{W}_2}.\,\Theta(w)$, semantic $2^{|w|}$ blowup, non-witnessability in $\mu\mathsf{IPV}/\mu\mathsf{PV}/\mu\mathsf{S}^i_2$ | `BasicTheory.prop_3_9_provable_totality`, `BasicTheory.prop_3_9_semantic_exp`, `BasicTheory.prop_3_9_no_muPV_witness`, `BasicTheory.prop_3_9_unprovable_witness_in_muPV`, `BasicTheory.prop_3_9_unprovable_witness_in_muSi2` |
| Examples 4.1 & 4.2(1) | $\mathsf{N}_1$ Peano induction & commutative monoid laws; parametric list length; Cobham concatenation $\mathsf{app}_{\mathsf{W}_2}$ | `BasicTheory.n1_ind_prv`, `BasicTheory.add_comm_prv`, `BasicTheory.add_assoc_prv`, `BasicTheory.list_len_cons_prv`, `BasicTheory.app_W2_nil_prv`, `BasicTheory.app_W2_cons_prv` |
| Examples 4.1–4.3 | Tally semiring laws and trichotomy; list concatenation/reversal; dyadic successor | `ExamplesFP.mul_comm_prv`, `ExamplesFP.mul_assoc_prv`, `ExamplesFP.mul_distrib_l_prv`, `ExamplesFP.tally_trichotomy_prv`, `ExamplesFP.app_assoc_prv`, `ExamplesFP.rev_involutive_prv`, `ExamplesFP.eval_DyadicSucc_spec` |
| Lemma 4.4 | Uniform prefix serialization: linear norm bound and injectivity | `SerializationFP.lemma_4_4_enc_norm_bound_prv`, `SerializationFP.lemma_4_4_enc_injective_prv` |
| Theorem 4.5 | $\mathsf{FP}$-completeness over arbitrary inhabited inductive sorts | `FPCompleteness.thm_4_5_fp_completeness` |
| Remark 4.6 | Unconditional $\beta$-unfolding for $\mu$-free return sorts | `ExamplesFP.remark_4_6_unconditional_beta_nd` |
| Example 4.7 | Propositional formulas, $\mathsf{PK}$ proofs, Cook's $\mathsf{RFN}$ in $\mu\mathsf{IPV}$ | `PropReflection.example_4_7_propositional_rfn_prv` |
| Lemma 5.1 | Constructive equality, substructure testing, bounded witness search | `Delta0Decidability.lemma_5_1_a_eq_iff_prv`, `Delta0Decidability.lemma_5_1_b_sub_iff_prv` |
| Theorem 5.2 | Characteristic terms, $\Delta^{\sqsubset}_0$-LEM, $\mu\mathsf{PV} \equiv \mu\mathsf{IPV}$ on $\Delta^{\sqsubset}_0$ | `Delta0Decidability.thm_5_2_char_iff`, `Delta0Decidability.thm_5_2_lem_Delta0`, `Delta0Decidability.thm_5_2_muPV_iff_muIPV_Delta0` |
| Theorem 5.3(a)–(b) | $\Pi^{\sqsubset}_2$-conservativity of $\mu\mathsf{PV}$ over $\mu\mathsf{IPV}$; polynomial-time witnessing | `Witnessing.thm_5_3_a_pi2_conservativity`, `Witnessing.thm_5_3_b_polytime_witnessing` |
| Theorem 6.1(a)–(b) | Conservativity of $\mu\mathsf{PV}$ over $\mathsf{PV}_1$ and $\mathsf{PV}$; mutual interpretability | `ConservativityPV.thm_6_1_a_pv1_conservativity`, `ConservativityPV.thm_6_1_a_pv_eq_conservativity_muPV`, `ConservativityPV.thm_6_1_a_pv_eq_conservativity_muIPV`, `ConservativityPV.thm_6_1_b_mutual_interpretability` |
| Remark 6.2 | Strict bi-interpretability in the cutoff variant | `ConservativityPV.rem_6_2_cutoff_bi_interpretability`, `ConservativityPV.rem_6_2_cutoff_conservativity` |
| Corollary 6.3 | Soundness of $\mu\mathsf{PV}$ in $S^1_2$ | `ConservativityPV.cor_6_3_s12_soundness` |
| Example 7.2 | Coding-free $\mathsf{PH}$ predicates on data structures | `BHPolyHierarchy.example_7_2_ph_predicates` |
| Theorem 7.3 | Exact descriptive characterization of $\mathsf{PH}$ | `BHPolyHierarchy.thm_7_3_ph_characterization`, `BHPolyHierarchy.thm_7_3_cobham_completeness` |
| Proposition 7.5 | Coding-free $\Sigma^{\prec}_i$-bounded collection; strict prenex normal form; $\Delta^{\prec}_i$ closure | `BHSi2.prop_7_5_a_bounded_collection`, `BHSi2.prop_7_5_b_strict_prenex_nf`, `BHSi2.prop_7_5_b_delta_closure` |
| Theorem 7.6 | Equivalent characterizations of $\mu\mathsf{S}^i_2$ | `BHSi2.thm_7_6_muSi2_equivalences`, `BHSi2.muHatSi2_iff_muSi2` |
| Definition 7.7 | The theories $\mu\mathsf{T}^i_2$ (soundness, consistency) | `BHTi2.muTi2_prv`, `BHTi2.muTi2_consistent` |
| Theorem 7.8(a) | $\mu\mathsf{T}^0_2 = \mu\mathsf{PV}$, $\mu\mathsf{S}^i_2 \subseteq \mu\mathsf{T}^i_2$, strict prenex form | `BHTi2Bisection.thm_7_8_a_muTi2_zero_iff_muPV`, `BHTi2Bridge.muSi2_to_muTi2`, `BHTi2Bridge.muHatTi2_iff_muTi2` |
| Theorem 7.8(b) | Equivalent axiomatizations of $\mu\mathsf{T}^i_2$, lexicographic minimality | `BHTi2Equivalences.thm_7_8_b_muTi2_equivalences` |
| Theorem 7.8(c) | Buss's interleaving $\mu\mathsf{S}^i_2 \subseteq \mu\mathsf{T}^i_2 \subseteq \mu\mathsf{S}^{i+1}_2$ | `BHBussInterleaving.thm_7_8_c_buss_interleaving` |
| Theorem 7.10(a) | Conservativity of $\mu\mathsf{S}^i_2$, $\mu\mathsf{T}^i_2$ over $S^i_2(\mathsf{PV})$, $T^i_2(\mathsf{PV})$ along $(-)^\circ$ | `BHConservativity.thm_7_10_a_si2_conservativity`, `BHConservativity.thm_7_10_a_ti2_conservativity`, `BHConservativity.thm_7_10_a_si2_ti2_conservativity`, `BHConservativity.thm_7_10_a_sentence_conservativity` |
| Theorem 7.10(b) | $(-)^\circ$ / $(-)^*$ preserve $\Sigma^b_i, \Pi^b_i$ / $\Sigma^{\prec}_i, \Pi^{\prec}_i$ | `BHHierarchyTranslation.thm_7_10_b_hierarchy_translation` |
| Corollary 7.11 (transfer form) | Hierarchy chain; transfer of single-sorted conservativity / collapse statements to the multi-sorted theories | `BHCorollaries.cor_7_11_c_hierarchy_chain`, `BHCorollaries.cor_7_11_a_conservativity_transfer`, `BHCorollaries.cor_7_11_b_conservativity_transfer`, `BHCorollaries.cor_7_11_c_collapse_transfer` |
| Remark 7.12 (partial) | Intuitionistic $\mu\mathsf{IS}^i_2$, $\mu\mathsf{IT}^i_2$ and inclusions | `BHCorollaries.rem_7_12_muISi2_in_muSi2`, `BHCorollaries.rem_7_12_muITi2_in_muTi2`, `BHCorollaries.rem_7_12_muIPV_in_muISi2_muITi2` |
| Proof Assistant Blueprint (Layer 1) | Executable axiom-free Natural Deduction certificate checker & soundness across $\mu\mathsf{IPV}, \mu\mathsf{PV}, \mu\mathsf{IS}^i_2, \mu\mathsf{S}^i_2$ | `KernelChecker.check_module`, `KernelChecker.check_module_sound` |

## Proof Assistant Case Studies, Showcases & Standard Library

Every module below passes full Layer 1 kernel verification inside the standalone `polly` CLI, live `coqc` against [`rocq/theories/KernelChecker.v`](rocq/theories/KernelChecker.v), and the client-side WebAssembly workbench:

| Category / Section | Module | Theories | Description & Source | Interactive Workbench |
| :--- | :--- | :--- | :--- | :--- |
| Tutorial | `tutorial_holes` | `IPV` | Interactive `?base` and `?step` goal holes for `N1` predecessor decomposition and $\Pi_2$ extraction | [Open in Workbench →](https://anupamdas.github.io/typed-bounded-arithmetic/?example=tutorial_holes) |
| **§8.1** Case Study I | `cook_levin_tseitin` | `IPV` | `PureTree` NAND circuits (`rec def`), `tree_ind`, `sub_auto`, `decide`, Tseitin 3-CNF soundness, $\Pi_2$ clause witness ([source](prover/examples/cook_levin_tseitin.polly)) | [Open in Workbench →](https://anupamdas.github.io/typed-bounded-arithmetic/?example=cook_levin_tseitin) |
| **§8.2** Case Study II | `karp_lipton_kpt` | `IPV`, `PV` | Cook–Krajíček local SAT self-reducibility discrepancy + 2-round KPT Student–Teacher SAT-advice protocol ([source](prover/examples/karp_lipton_kpt.polly)) | [Open in Workbench →](https://anupamdas.github.io/typed-bounded-arithmetic/?example=karp_lipton_kpt) |
| **§8.3** Case Study III | `p_simulation_pk_frege` | `IPV` | Verified tree-like `PK` & DAG `PKDag` $\to$ `FregeDag` compiler (`rec def ... bounded_by`, `list_ind`, $\Pi_2$ witness) ([source](prover/examples/p_simulation_pk_frege.polly)) | [Open in Workbench →](https://anupamdas.github.io/typed-bounded-arithmetic/?example=p_simulation_pk_frege) |
| **§8.4** Case Study IV | `local_max_cut` | `IPV`, `IS12` | Weighted graph Local Max-Cut hill-climbing via positive $\Sigma^{\prec,+}_1$ induction (`n1_ind`) to a 1-flip optimum ([source](prover/examples/local_max_cut.polly)) | [Open in Workbench →](https://anupamdas.github.io/typed-bounded-arithmetic/?example=local_max_cut) |
| **§8.5** Case Study V | `dyadic_local_search` | `IPV`, `IS22`, `S22` | Dyadic binary-weighted graph local search using `std.dyadic`, Theorem 5.2 `delta0_lem`/`by_cases`, and Tier-2 optimality ([source](prover/examples/dyadic_local_search.polly)) | [Open in Workbench →](https://anupamdas.github.io/typed-bounded-arithmetic/?example=dyadic_local_search) |
| Extraction Showcase | `extraction_showcase` | `IPV`, `IS12`, `PV`, `S12` | Multi-tier $\neg\neg$ + Dialectica $\Pi_2$ witnesses (`bnot_inverse`, `pred_decomp`, `double_norm_witness`, `n / 2`) & 2-round Drinker KPT ([source](prover/examples/extraction_showcase.polly)) | [Open in Workbench →](https://anupamdas.github.io/typed-bounded-arithmetic/?example=extraction_showcase) |
| Core Sorts & $\mathsf{N}_1$ | `inductive_and_ph`, `tally_arith` | `IPV`, `IS12`, `PV` | Empty inductive sort refutation, functorial `map`, tally semiring laws, and PH induction ([inductive](prover/examples/inductive_and_ph.polly), [tally](prover/examples/tally_arith.polly)) | [Inductive](https://anupamdas.github.io/typed-bounded-arithmetic/?example=inductive_and_ph) · [Tally](https://anupamdas.github.io/typed-bounded-arithmetic/?example=tally_arith) |
| `[IPV]` Standard Library | `std.{bool,tally,list,tree,delta0,prop,dyadic}` | `IPV` | Pure intuitionistic libraries for `Two`, `N1` arithmetic/monus, `W2` lists, `PureTree`, $\Delta^{\sqsubset}_0$ witness search, 3-CNF/Tseitin, & dyadic numerals ([stdlib](prover/stdlib/)) | [std.prop](https://anupamdas.github.io/typed-bounded-arithmetic/?example=std_prop) · [std.dyadic](https://anupamdas.github.io/typed-bounded-arithmetic/?example=std_dyadic) · [std.tree](https://anupamdas.github.io/typed-bounded-arithmetic/?example=std_tree) |

*Theory tags in `.polly`:* Each `theorem` or `lemma` may declare an ambient theory immediately after the keyword, e.g. `theorem [PV] ...` or `lemma [S12] ...` (`[IPV]`, `[PV]`, `[IS12]`, `[S12]`, `[IS22]`, `[S22]`, ..., plus the union theories `[IS2]` and `[S2]` where $\mathsf{S}_2 = \bigcup_i \mathsf{S}^i_2$ and $\mathsf{IS}_2 = \bigcup_i \mathsf{IS}^i_2$). By the mechanised conservativity results over positive inductive datatypes, surface syntax omits the $\mu$ prefix from $\mu\mathsf{IPV}, \mu\mathsf{PV}, \mu\mathsf{IS}^i_2, \mu\mathsf{S}^i_2$; omitting `[...]` lets the kernel infer the tightest theory automatically.

## Automechanisation & Token Efficiency (Polly vs. Lean 4 vs. Rocq)

Because `.polly` lets users and LLMs work **shallowly** inside the native multi-sorted bounded-arithmetic theories (`[IPV]`, `[PV]`, `[IS12]`, `[S12]`) instead of constructing deep-embedded object syntax terms, de Bruijn shifts, and explicit well-formedness proofs inside a general-purpose dependent type theory, automechanisation spends roughly **one to two orders of magnitude fewer tokens** while auditing every certificate end-to-end against [`rocq/theories/KernelChecker.v`](rocq/theories/KernelChecker.v). Across 63 matched blinded automechanisation trials (`21` zero-import tasks spanning `[IPV]` finite algebra, `[IPV]` multi-sorted Cobham recursion, `[PV]` KPT Student–Teacher protocols, `[IS12]`/`[S12]` bounded $\Sigma^{\prec}_1$ witnessing, and `d = 1..5` composition-depth scaling), **Polly** solved **`21/21` (`100%`)**—every single one on verification attempt 1—using **`10,150` static stripped `o200k_base` tokens** and **`115,161` dynamic interaction tokens** (`207,200` including fixed prompt and reference reads). By comparison, **Direct Lean 4** (via reflected kernel checking against an axiom-free Lean 4 port of `KernelChecker`) solved `18/21` (`85.7%`, `1/21` first-shot, `202` total attempts), requiring `152,061` static tokens on the 18 matched tasks (**`20.68×`** Polly) and `1,280,670` interaction tokens (**`11.12×`** Polly across all 21 tasks; `6.55×` with prompts), while **Direct Rocq** (working directly against `rocq/theories/`) solved only `6/21` (`28.6%`, `0/21` first-shot, `283` total attempts), spending **`12.34×`** more static tokens (`35,999`) even on the 6 simplest tasks it completed and `2,953,626` interaction tokens (**`25.65×`** Polly censored across 21 tasks; `14.62×` with prompts).

This token efficiency gap widens sharply with structural and proof-theoretic complexity. On flat, induction-free finite-sort circuits, Lean 4's reflected checker trails Polly by `1.8×`–`5.3×` statically (and outperformed Polly dynamically on one flat full-adder circuit, `5,085` vs. `9,751`, because `polly inspect` reprints the entire module on each `?`-hole query). As soon as tasks introduce multi-sorted Cobham recursion (`W2`, `PureTree`), `[PV]` KPT protocols, `[IS12]`/`[S12]` bounded witnessing, or chained definitions (`d = 1..5`), deep embeddings must repeatedly spell out object-level ASTs, explicit de Bruijn shifts, Cobham norm obligations, and multi-attempt repairs: Polly scales linearly in composition depth ($O(d)$, exponent `0.970`) and maintains `25.9×`–`35.6×` static (`13.6×`–`22.7×` dynamic) token savings over Lean 4 across the recursive, KPT, and witnessing tiers, whereas Lean 4 grows superlinearly ($d^{2.77}$, hitting kernel recursion limits past `d = 2`) and Rocq's tactic and de Bruijn plumbing balloons to `49.7×` on solved recursion and `58.8×` across censored final drafts.

Importantly, **these measurements reflect the initial, unoptimised prototype of Polly, with essentially no automechanisation-targeted interface, tactic, or code-generation improvements implemented yet** (and evaluated under a strict zero-`import` baseline without [`prover/stdlib/`](prover/stdlib/)). For example, `polly inspect` still dumps the entire elaborated module on every `?`-hole query instead of returning targeted hole contexts, several error paths still emit raw de Bruijn S-expressions rather than surface syntax, `simp`/`rw` do not yet perform automatic `(D1)` unit normalisation, selective `rec def` equation unfolding, or `_` wildcard argument inference, and DAG `let`-sharing in `export-rocq` as well as direct boolean lowering of `by_cases` in Layer-4 Dialectica remain unimplemented. In other words, the `10×`–`25×+` token reduction measured so far comes purely from shallow object-theory design before any dedicated ergonomic or automechanisation tuning.

For the full survey of all four experimental protocols, blinding and equality controls, all 21 case-study tasks, raw `65`-trial artefacts, and the unimplemented improvement backlog, see [`benchmarks/README.md`](benchmarks/README.md), [`benchmarks/reports/`](benchmarks/reports/), and [`benchmarks/reports/polly_improvements_backlog.md`](benchmarks/reports/polly_improvements_backlog.md). For the follow-up **Experiment 5** academic case-study paper and 15-trial artefacts on Ján Pich's PCP-in-`PV` formalisation (bringing the suite to `80` controlled trials), see [`benchmarks/exp5_pcp/`](benchmarks/exp5_pcp/) ([PDF](benchmarks/exp5_pcp/paper/main.pdf)).

## Mechanisation Boundaries and External Hypotheses

- **Meta-theory in `rocq/theories/`:** Sections 2–7, Appendix A, and `KernelChecker.v` are **100% axiom-free** in Rocq (`Closed under the global context` verified by `Print Assumptions` in [`rocq/theories/Summary.v`](rocq/theories/Summary.v) and [`rocq/theories/KernelChecker.v`](rocq/theories/KernelChecker.v)).
- **Section 8 (Proof-Assistant Architecture & Case Studies):** The 4-layer proof assistant blueprint, executable $\neg\neg$ + Dialectica / KPT extraction pipelines, `[IPV]` standard library, client-side WebAssembly workbench, and concrete object-level instances of the Section 8.1–8.5 case studies are fully implemented and verified inside `prover/` and `web/` (checked down to `KernelChecker.v`); general prose meta-theorems in Section 8 over arbitrary external circuit/proof families are realized through these object-level case studies rather than meta-theorems inside `rocq/theories/`.
- **Corollary 7.11:** External single-sorted results (Buss's witnessing theorems, the Buss–Krajíček $\mathsf{PLS}$ characterisation, Krajíček–Pudlák–Takeuti) appear as explicit hypotheses for the mechanised multi-sorted transfer theorems in `rocq/theories/BHCorollaries.v` (never axioms); executable object-level $\Pi_2$ Dialectica and KPT extraction is implemented and oracle-tested in [`prover/src/extract/`](prover/src/extract/mod.rs).
- **Remark 7.12:** Positive prenex classes, $\mu\mathsf{IS}^i_2$, $\mu\mathsf{IT}^i_2$, and their inclusions are mechanised in `rocq/theories/BHCorollaries.v`; the interpretability claims relying on Cook–Urquhart and Harnik are not mechanised.

