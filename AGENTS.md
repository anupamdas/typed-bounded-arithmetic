# Contributor & Agent Guide (Polly Proof Assistant, `typed-bounded-arithmetic`)

> **Version & Status:** Current codebase is **Polly Version 0.1 (`0.1.0-alpha` — experimental pre-alpha/alpha prerelease)** built over the **frozen Version 0 (`v0`) Layer 1 kernel** (`rocq/theories/KernelChecker.v` and `prover/src/kernel/`). Archived automechanisation trials under `benchmarks/exp{1,2,3}_*` evaluated **unmodified Polly `v0`** with no ergonomic, CLI, tactic, export, or extraction improvements made at all to the basic implementation; do not mutate those archived trial snapshots or logs.

This repository contains the paper manuscript (`paper/`), the Coq/Rocq formalization of multi-sorted bounded arithmetic (`rocq/`), the standalone Rust proof checker & Rocq bridge (`prover/`), and the client-side WebAssembly Browser Proof Assistant & Case Studies Studio (`web/`, hosted on GitHub Pages and built via `make web`).

## 4-Layer Architecture

1. **Layer 1 — Trusted Kernel & Rocq Bridge** *(implemented)*:
   - Reference specification: `rocq/theories/KernelChecker.v` (verified axiom-free against `Types.v`, `Terms.v`, `Semantics.v`, `Formulas.v`, `ProofSystems.v`, `BasicTheory.v`).
   - Standalone checker: `prover/src/kernel/` (`polly_prover`), companion standard-model evaluator & saturating Theorem 2.11 bounds (`format_mpoly_named`) in `prover/src/semantics/`, S-expression format in `prover/src/format/`, and linear per-theorem `Local Definition` + transitive closure slicing (`slice_module_closure`, `slice_module_by_names`) + live `coqc` exporter in `prover/src/rocq_bridge/`.
2. **Layer 2 — Surface Language, Elaborator & Interactive LSP** *(implemented)*:
   - `prover/src/surface/` & `prover/src/lsp/`: Span-tracked `.polly` lexer/parser, term/formula pretty-printer (`lexer.rs`, `ast.rs`, `parser.rs`, `pretty.rs`, `elab.rs`), multi-file `import` resolution (`std.*`, `as` aliasing, `-I <dir>`, DAG deduplication), `?`/`?label` interactive goal-hole diagnostics (strictly rejected prior to kernel emission), module inspection (`inspect_polly_str`/`inspect_polly_file`) & module-scoped expression elaboration (`parse_and_elaborate_expr_in_file`), `rec def` structural recursion (Remark 4.6 finite-sort auto-bounds and `bounded_by` equation compilation), `cases` algebraic pattern destructuring, named variable/hypothesis/type-definition resolution into de Bruijn indices (`0` = head), macro/definition expansion, compilation down to Layer 1 `KThmEntry` / `KProof`, zero-dependency JSON & LSP 3.17 stdio server (`polly lsp`), and companion VS Code extension (`prover/editors/vscode/`), exposed via `polly inspect`, `elaborate`, `check`, `export-rocq --theorem`, `eval`, `bounds`, and `lsp`.
3. **Layer 3 — Tactics & Decision Procedures & Standard Library** *(implemented)*:
   - `prover/src/tactics/` & `prover/stdlib/`: Proof-producing tactics (`sub_refl.rs`, `simplify.rs`, `induct.rs`, `cases.rs`, `n1_arith.rs`, `rec_def.rs`, `sub_auto.rs`, `decide.rs`, `delta0_lem.rs`) implementing automatic substructure reflexivity and `sub_auto`, constructive refutation (`contradiction` / `discriminate`), ground `\Delta^sub_0` decision (`decide`), constructive `[muIPV]` open `\Delta^sub_0` Excluded Middle (`delta0_lem` / `by_cases`, Theorem 5.2 without `KProof::Lem`), balanced `D2`-`D5`/`N1`/`N2` equational normalization, closed `map` identity normalization, rewriting/congruence, `unfold_iter` (`KAxiom::I1`), `n1_ring` & `n1_linarith` (with module-level `BOOTSTRAP_N1_POLLY` deduplication via `finalize_bootstrap_module`), algebraic `cases` splitting, `[muIPV]` `rec def` equation compilation (`<name>_norm_le` & constructor unfolding lemmas), and derived structural induction (`n1_ind`, `list_ind`, `tree_ind` / `prove_pure_tree_ind`, `sub_ind`) emitting explicit Layer 1 `KProof` terms checked by the kernel, backing the pure `[muIPV]` bundled standard library (`bool.polly`, `tally.polly`, `list.polly`, `tree.polly`, `delta0.polly`, `prop.polly`, `dyadic.polly`) and Section 8 / 8.5 case studies (`prover/examples/{cook_levin_tseitin,karp_lipton_kpt,p_simulation_pk_frege,local_max_cut,dyadic_local_search}.polly`).
4. **Layer 4 — Program Extraction (`\neg\neg` + Dialectica / Realizability & KPT Unfolding)** *(implemented)*:
   - `prover/src/extract/`: Higher-order polynomial-time IR with commutative-conversion & dead-counterexample optimizer (`simplify_htm`) and `Arc`-env interpreter (`hterm.rs`), compositional Gödel–Gentzen `\neg\neg`-translation to constructive `CProof` with self-checker (`neg_trans.rs`), Gödel Dialectica / DP-witness extraction (`Unit`-witness short-circuit post-`check_cproof_entry`) and bounded KPT Student–Teacher unfolding (`dialectica.rs`), self-contained OCaml / Common Lisp / Haskell / Rust / Python 3 / IR emitters (`codegen.rs`), and CLI driver `polly extract` (`mod.rs`).

## Non-Negotiable Kernel Invariants

- **Frozen Kernel Rule**: Subsequent elaborator, tactic, or program-extraction layers MUST compile down to `prover/src/kernel/` and `rocq/theories/KernelChecker.v` without weakening or bypassing kernel rules, boundedness guards (`is_delta0`, `is_sigma_prec`, `is_sigma_prec_pos`), Cobham's `(I1)` guard, or the `Footprint` budget lattice. Never modify existing `rocq/theories/*.v` files silently to accept invalid certificates; any kernel extension requires full axiom-free soundness proofs in `KernelChecker.v`.
- **Zero External Crates in Layer 1**: `prover/Cargo.toml` must keep `[dependencies]` empty (`std` only) so the trusted computing base stays minimal and dependency-free.
- **De Bruijn Indexing Convention**:
  - Index `0` is ALWAYS the head (`slice[0]`) of both the typing context `ctx : Ctx` (`G`) and the hypothesis context `delta : Vec<KFm>` (`Delta`).
  - Whenever entering a term/type binder (`Case`, `Map` branch, `Iter.step`, `ForallI`, `ExistsE`), index `0` holds the newly introduced variable and outer variables shift up by `+1`.
- **No Unsound Classical/Induction Leaks**:
  - `KProof::Lem` elevates the footprint to `Classical`.
  - `KAxiom::Si2Ind(i, ...)` elevates to `(Classical, Si2(i))` and requires `is_sigma_prec(i, phi)`.
  - `KAxiom::ISi2Ind(i, ...)` elevates to `(Intuitionistic, Si2(i))` and requires positive prenex `is_sigma_prec_pos(i, phi)` (no `Imp` outside `Delta^sub_0`).
  - Every module-level `max_footprint` budget must dominate both the actual footprint of its proof and the declared footprints of any referenced `KP_Lemma`s.
- **Layer 4 Extraction Invariants**:
  - Intermediate `CProof` certificates must be free of `Lem` and pass `check_cproof_entry` against the translated goal before Dialectica interpretation.
  - `\Pi_2` polynomial-time witness extraction (`extract_pi2_witness`) is gated to `tier <= 1` (`muIPV`, `muPV`, `muIS^1_2`, `muS^1_2`) and `\Delta^sub_0` matrices after the existential witness block.
  - Constant-round KPT Student–Teacher protocol extraction (`extract_kpt_protocol`) is gated to `Delta0` induction tier (`muIPV` / `muPV`) and `exists y, forall z, M` (`\Delta^sub_0`) goals.

## Practical Playbook

1. **Frozen Rocq-Certified Kernel**: All surface features, tactics, and extractors treat `rocq/theories/KernelChecker.v` and zero-dependency `prover/src/kernel/` as an immutable TCB.
2. **Self-Checking Intermediate Translations**: Lowering passes emit explicit proof objects checked independently before extraction (`check_module` on lowered `KProof`; `check_cproof_entry` on `\neg\neg`-translated `CProof`).
3. **Standard-Model Semantic Oracle Testing**: Extracted `\Pi_2` witnesses and KPT protocols are executed via `eval_htm` / `eval_kpt_tree` against `eval_delta0_fm` over concrete initial-algebra inputs and adversarial counting KPT Teachers.
4. **Live External Toolchain Verification**: Generated outputs are continuously verified end-to-end against live `coqc` (confirming `"Closed under the global context"`), `rustc --edition 2021 -D warnings`, `python3`, `ocamlc`, `sbcl --script`, and `ghc -Werror`.
5. **Adversarial Negative Testing**: Integration suites assert hard rejections on tier violations (`Si2Ind(2)`, `ISi2Ind(2)`, `muS2(1)`/`muIS2(1)` for KPT), invalid goal shapes, leaked classical rules under constructive budgets, and tampered `KProof` certificates.

## Verification Workflow

Before completing any change touching `rocq/theories/KernelChecker.v` or `prover/`:

```bash
make rocq-kernel   # Must exit 0 with 0 warnings and 4x "Closed under the global context"
make test-prover   # Rebuilds KernelChecker.vo and runs positive, negative, and live coqc roundtrip tests
```
