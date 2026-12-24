# Polly (`polly-prover`, `prover/`) — `v0.1` (`0.1.0-alpha`)

> [!WARNING]
> **Experimental Prerelease Software (Pre-Alpha / Alpha Stage)**
> Polly `v0.1` (`0.1.0-alpha`) is experimental prerelease software at the **pre-alpha / alpha stage**. All Layer 2–4 ergonomic, CLI, Rocq-export, extraction, and LSP upgrades in `v0.1` compile down to the **frozen `v0` Layer 1 kernel** (`src/kernel/` and [`rocq/theories/KernelChecker.v`](../rocq/theories/KernelChecker.v)). All archived automechanisation benchmark trials under [`../benchmarks/`](../benchmarks/) evaluated **unmodified Polly `v0`** with no improvements made at all to the basic implementation.

Trust-minimized proof checker, standard-model evaluator, Cobham polynomial complexity analyzer, certified Rocq exporter, and polynomial-time program extractor for multi-sorted bounded arithmetic ($\mu\mathsf{IPV}$, $\mu\mathsf{PV}$, $\mu\mathsf{IS}^i_2$, $\mu\mathsf{S}^i_2$).

## `v0.1` (`0.1.0-alpha`) Additions over Frozen `v0`

- **CLI (`IMP-02`):** `polly --version`, `polly inspect --holes-only | --errors-only | --theorem <name> | --hole <label> | --raw-sexpr`, `polly check --compact | --raw-sexpr`, `synthesized_theorems`, `footprint_hint`, `warnings`, and hole `scaffolds`.
- **Surface & Tactics (`IMP-03`–`IMP-08`, `IMP-10`):** `if c then t else e`, non-recursive `match`, `leaf`/`node(l, r)` sugar and pretty-printing with definition folding, `simp [eqs...]` with bare `rec def` expansion and terminal auto-`refl`, `(D1)` unit normalization in `simp` and `cases_sum`, first-order `_` / omitted-arg unification in `rw`/`apply`/`exact`, `rec def` duplicate collision diagnostics, and constructive footprint tightening hints.
- **Rocq Export & Layer 4 (`IMP-01`, `IMP-09`):** Bottom-up DAG `let`-sharing (`RocqDag`) in `export.rs` (shrinking large `D3`–`D5` exports dramatically) and post-`check_cproof_entry` closed-`delta` `(Unit, Unit)` and `by_cases` `HTm::If` fast paths in `dialectica.rs`.
- **LSP & VS Code:** `polly/goalsAtPosition`, local/imported/synthesized hover, `completion`, `definition`, and `?hole` scaffold `codeAction`s.

## Architecture

`prover/` implements **Layer 1** (trusted checking kernel + standard-model evaluation & bounds + Rocq certificate bridge), **Layer 2** (`.polly` surface syntax & bidirectional elaborator), **Layer 3** (proof-producing tactics & normalization), and **Layer 4** ($\neg\neg$-translation + Gödel Dialectica / KPT extraction & codegen), compiling all surface modules down to Layer 1 [`rocq/theories/KernelChecker.v`](../rocq/theories/KernelChecker.v) certificates:

- `src/kernel/`:
  - `types.rs`: Strict positive inductive sorts (`0`, `1`, `X_i`, `+`, `*`, `mu X. F(X)`), closedness checks, decidable inhabitation (`is_inhabited`), standard sorts (`2`, `N1`, `List(A)`, `W2`, `PureTree`, `Rose(A)`).
  - `terms.rs`: Annotated kernel terms (`KTm`), deterministic type inference (`infer_ktype`), `def_ktm` / `emp_ktm`, and `iter_step_cand`.
  - `formulas.rs`: Formulas (`KFm`), `check_kfm`, bounded formula hierarchy checkers (`is_delta0`, `is_sigma_prec`, `is_pi_prec`, `is_sigma_prec_pos`, `is_pi_prec_pos`), and induction schemas (`sub_ind_fm`).
  - `footprint.rs`: Theory footprint lattice tracking reasoning mode (`Intuitionistic` vs `Classical`) and induction tier (`Delta0`, `Si2(i)`).
  - `proof.rs`: All 37 kernel axioms (`KAxiom`), 20 core Natural Deduction rules + 3 lowering macros (`EqSym`, `EqTrans`, `SumCases`), and `check_module`.
- `src/surface/`:
  - `lexer.rs`, `ast.rs`, `parser.rs`, `pretty.rs`, `elab.rs`: Human-readable `.polly` parser (`module`, `import ... as ...`, `type`, `def`, `rec def ... [bounded_by ...]`, `theorem`, `lemma`), multi-file DAG linker with diamond deduplication and ambiguity detection, readable term/formula pretty-printer, `?`/`?label` goal-hole diagnostics (rejected before certificate emission), non-fatal structured module inspection (`inspect_polly_str`/`inspect_polly_file`), module-scoped expression elaboration (`parse_and_elaborate_expr_in_file`), `cases ... as ...` destructuring, and bidirectional elaborator compiling named binders into de Bruijn indices (`0` = head) and verified `KThmEntry` certificates.
- `src/lsp/` & `editors/vscode/`:
  - `json.rs`, `server.rs`, `mod.rs`: Zero-dependency RFC 8259 JSON parser/serializer and LSP 3.17 stdio server (`polly lsp`) publishing live error and goal-hole diagnostics, Markdown hover tooltips (Theorem 2.11 size/cost polynomials, footprints, extractability, hole states), and document symbols, paired with the companion VS Code extension under `editors/vscode/`.
- `stdlib/`:
  - `bool.polly`, `tally.polly`, `list.polly`, `tree.polly`, `delta0.polly`, `prop.polly`, `dyadic.polly`: Core intuitionistic `[IPV]` standard library (`std.bool`, `std.tally`, `std.list`, `std.tree`, `std.delta0`, `std.prop`, `std.dyadic`) covering `Two` booleans, `N1` semiring/substructure/monus arithmetic, `W2` list operations, `PureTree` structural induction (`mirror`/`node_count`/`leaf_count`), constructive $\Delta^{\sqsubset}_0$ witness decision (`w2_find_tt_witness`), propositional 3-CNF evaluation & Tseitin gadgets (`cnf3_unsat_clause_witness`), and carry-ripple MSB-first dyadic arithmetic & single-pass shortlex comparison (`dyadic_inc_step`, `dyadic_succ`, `dyadic_lt`, `n1_le_total`, `dyadic_zero_or_pos_witness`).
- `src/tactics/`:
  - `sub_refl.rs`: Proof-producing substructure reflexivity (`t <= t`) across all closed sorts.
  - `sub_auto.rs`: Constructive `[IPV]` substructure prover (`sub_auto`) and refutation tactics (`contradiction` / `discriminate`) for empty sorts, disjoint sum/recursive constructors, impossible substructures, and inconsistent `N1` bounds.
  - `decide.rs`: Constructive `[IPV]` ground $\Delta^{\sqsubset}_0$ decision procedure (`decide`) covering equalities, substructures, Boolean connectives, bounded `Iter` unfolding, and bounded quantifiers.
  - `delta0_lem.rs`: Constructive `[IPV]` proof-producing open $\Delta^{\sqsubset}_0$ Excluded Middle (`prove_delta0_lem`, Theorem 5.2 without `KProof::Lem`) backing `delta0_lem` and `by_cases` across products, sums, `Zero`, `One`, `Mu`, and cross-sort strict/non-strict bounded quantifiers.
  - `simplify.rs`: Term/formula abstraction, congruence (`prove_cong`), directed rewriting (`build_rw_step`), closed `map` identity normalization (`prove_closed_func_map_id`), and balanced `D2`-`D5`/`N1`/`N2` equational normalization (`reduce_term_eq`).
  - `induct.rs`: Derived structural induction tactics (`n1_ind`, `list_ind`, `tree_ind` / `prove_pure_tree_ind`, general `sub_ind`) selecting the tightest sound induction axiom (`SubInd`, `ISi2Ind`, `Si2Ind`) permitted by the theorem's theory budget.
  - `cases.rs`: Algebraic `cases` tactic across `Two`, `N1`, `List`, `PureTree`, products, sums, and general `Mu` sorts.
  - `n1_arith.rs`: Proof-producing `N1` commutative semiring solver (`n1_ring`), linear/polynomial norm inequality solver (`n1_linarith`), Remark 4.6 automatic `mu`-free norm upper-bound synthesizer, and module-level `BOOTSTRAP_N1_POLLY` arithmetic lemma deduplication (`finalize_bootstrap_module`).
  - `rec_def.rs`: Equation compiler for `rec def` synthesizing `[IPV]` `<name>_norm_le` and constructor unfolding lemmas (`zero`/`succ`, `nil`/`cons`, `leaf`/`node`, `unfold`).
- `src/extract/`:
  - `hterm.rs`: Higher-order polynomial-time functional IR (`HTy`, `HTm`, `HVal`), capture-avoiding $\alpha$-equivalence (`htm_alpha_eq`), commutative-conversion & dead-counterexample IR optimizer (`simplify_htm`), and `Arc`-env interpreter (`eval_htm`).
  - `neg_trans.rs`: Compositional Gödel–Gentzen `\neg\neg`-translation from `CheckedThm` to `Lem`-free `CProof` (`translate_module_for_extraction`, `translate_single_thm`) with standalone `CProof` self-checker (`check_cproof_entry`).
  - `dialectica.rs`: Gödel Dialectica / bounded DP witness extraction (`extract_pi2_witness`, with `Unit`-witness short-circuit after `check_cproof_entry`) for $\Pi_2$ goals (`IPV`, `PV`, `IS12`, `S12`) and constant-round KPT Student–Teacher tree unfolding (`extract_kpt_protocol`) for `exists y, forall z, M` (`IPV`, `PV`).
  - `codegen.rs`: Self-contained emitters targeting higher-order IR, OCaml (`ocamlc`, `Stdlib`-only), Common Lisp (`sbcl --script`), Haskell (`ghc -Werror`, `Prelude`-only), Rust (`--edition 2021 -D warnings`), and Python 3 (`emit_target`), wired via `extract_module_code` / `extract_program_code` (`mod.rs`).
- `src/semantics/`:
  - `eval.rs`: Standard-model `Val` evaluator with Cobham iteration cutoff (`default_val`), step cost (`eval_cost`), and bounded $\Delta^{\sqsubset}_0$ truth checker (`eval_delta0_fm`).
  - `bounds.rs`: Theorem 2.11 multivariate bounding polynomials (`size_poly`, `cost_poly`), overflow-safe monomial expansion, and parameter-named formatter (`format_mpoly_named`).
- `src/rocq_bridge/`:
  - `export.rs`: Transitive theorem-closure slicing (`slice_module_closure`, `slice_module_by_names`), linear per-theorem `Local Definition exported_thm_<i>` Rocq certificate emitter (`export_module_to_rocq`), and live `coqc` verifier (`verify_with_coqc`).
- `src/format/`:
  - `sexpr.rs`: S-expression parser/printer (`parse_module`, `print_module`) for `.sexpr` modules and JSON report emitter.

De Bruijn index `0` is ALWAYS the head of the term context `G` and hypothesis list `Delta`.

## Building & Testing

Zero external Rust crate dependencies (`std` only). From the repository root:

```bash
make rocq-kernel     # Build KernelChecker.vo (0 warnings, axiom-free)
make prover          # Build polly CLI binary
make test-prover     # Build KernelChecker.vo + run all Rust/live-compiler tests (coqc/rustc/python3/ocamlc/sbcl/ghc)
make web             # Build zero-dependency wasm32-unknown-unknown Browser Studio in web/dist/
node web/test_wasm.mjs # End-to-end WebAssembly verification across all 16 corpus modules
```

See [`../web/`](../web/) and the [live GitHub Pages studio](https://anupamdas.github.io/typed-bounded-arithmetic/) for the zero-dependency client-side WebAssembly Proof Assistant featuring an interactive goal-hole tutorial, all five Section 8 / 8.5 complexity case studies, standard-model evaluator & Cobham Theorem 2.11 bound table, Layer 4 program extraction, and Rocq certificate export.

## CLI & LSP Usage

`check`, `export-rocq`, `extract`, `eval`, and `bounds` auto-detect `.polly` and `.sexpr` files; `inspect`, `eval <file.polly> --expr`, and `bounds <file.polly> --def` expose AST bounds, holes, and footprints; `lsp` launches the stdio Language Server.

```bash
# Check / inspect a human-readable .polly module (with optional -I include search paths)
./prover/target/debug/polly check prover/examples/tally_arith.polly --report-json
./prover/target/debug/polly inspect prover/examples/dyadic_local_search.polly --json
./prover/target/debug/polly check prover/stdlib/dyadic.polly
./prover/target/debug/polly check prover/stdlib/delta0.polly
./prover/target/debug/polly check prover/stdlib/prop.polly
./prover/target/debug/polly check my_app.polly -I ./my_libs

# Elaborate a .polly library into a standalone Layer 1 .sexpr certificate module
./prover/target/debug/polly elaborate prover/examples/tally_arith.polly -o /tmp/tally_arith.sexpr

# Export full modules or targeted theorem slices directly to Rocq and check live via coqc
./prover/target/debug/polly export-rocq prover/examples/inductive_and_ph.polly --verify
./prover/target/debug/polly export-rocq prover/examples/karp_lipton_kpt.polly --theorem karp_lipton_sat_kpt --verify
./prover/target/debug/polly export-rocq prover/examples/local_max_cut.polly --theorem local_max_cut_climb --verify
./prover/target/debug/polly export-rocq prover/examples/dyadic_local_search.polly --theorem dyadic_local_opt_or_dominating_cut_s22 --verify

# Extract Pi_2 witnesses and KPT Student-Teacher protocols to IR, OCaml, Lisp, Haskell, Rust, or Python 3
./prover/target/debug/polly extract prover/examples/extraction_showcase.polly --target ir
./prover/target/debug/polly extract prover/examples/extraction_showcase.polly --target ocaml -o /tmp/showcase.ml
./prover/target/debug/polly extract prover/examples/extraction_showcase.polly --target lisp -o /tmp/showcase.lisp
./prover/target/debug/polly extract prover/examples/extraction_showcase.polly --target haskell -o /tmp/PollyExtract.hs
./prover/target/debug/polly extract prover/examples/extraction_showcase.polly --target rust -o /tmp/showcase.rs
./prover/target/debug/polly extract prover/examples/extraction_showcase.polly --target python -o /tmp/showcase.py
./prover/target/debug/polly extract prover/examples/extraction_showcase.polly --theorem kpt_drinker_w2 --mode kpt --target ir
./prover/target/debug/polly extract prover/examples/extraction_showcase.polly --theorem double_norm_witness --mode witness --force-neg-trans --target rust
./prover/target/debug/polly extract prover/stdlib/delta0.polly --theorem w2_find_tt_witness --target rust -o /tmp/w2_find_tt.rs
./prover/target/debug/polly extract prover/stdlib/prop.polly --theorem cnf3_unsat_clause_witness --target rust -o /tmp/cnf3_witness.rs
./prover/target/debug/polly check prover/examples/cook_levin_tseitin.polly
./prover/target/debug/polly check prover/examples/p_simulation_pk_frege.polly
./prover/target/debug/polly extract prover/examples/karp_lipton_kpt.polly --theorem karp_lipton_sat_kpt --mode kpt --target rust
./prover/target/debug/polly extract prover/examples/local_max_cut.polly --theorem local_max_cut_search --mode witness --target rust
./prover/target/debug/polly extract prover/examples/dyadic_local_search.polly --theorem dyadic_improving_step_witness --mode witness --target rust

# Check/export a raw S-expression certificate module
./prover/target/debug/polly check prover/examples/kernel_demo.sexpr --report-json
./prover/target/debug/polly export-rocq prover/examples/kernel_demo.sexpr --verify

# Evaluate terms (including in a .polly module scope) and inspect Theorem 2.11 bounds
./prover/target/debug/polly eval --expr "(2 + 3) * 4"
./prover/target/debug/polly eval prover/examples/local_max_cut.polly --expr "edge_count(cons((0, 1), cons((1, 2), nil[Edge])))"
./prover/target/debug/polly bounds prover/examples/p_simulation_pk_frege.polly --def compile_pk_to_frege --json
./prover/target/debug/polly bounds --ctx "(n1 n1)" --expr "(mul (var 0) (var 1))"

# Launch the zero-dependency LSP 3.17 stdio server (used by editors/vscode/)
./prover/target/debug/polly lsp
```

## Surface Language (`.polly`), Imports & Tactics

The core `[IPV]` standard library lives under `stdlib/` (`bool.polly`, `tally.polly`, `list.polly`, `tree.polly`, `delta0.polly`, `prop.polly`, `dyadic.polly`); showcase libraries and Section 8 / 8.5 case studies live in [`examples/tally_arith.polly`](examples/tally_arith.polly), [`examples/inductive_and_ph.polly`](examples/inductive_and_ph.polly), [`examples/extraction_showcase.polly`](examples/extraction_showcase.polly), [`examples/cook_levin_tseitin.polly`](examples/cook_levin_tseitin.polly), [`examples/karp_lipton_kpt.polly`](examples/karp_lipton_kpt.polly), [`examples/p_simulation_pk_frege.polly`](examples/p_simulation_pk_frege.polly), [`examples/local_max_cut.polly`](examples/local_max_cut.polly), and [`examples/dyadic_local_search.polly`](examples/dyadic_local_search.polly):

```rust
module tally_arith

def pred (n : N1) : N1 :=
  case out(n) {
    inl u => 0
  | inr m => m
  }

theorem [IPV] add_n_zero (n : N1) : n + 0 = n := by {
  n1_ind n {
    zero => simp_eq
  | succ k ih =>
      simp
      rw ih
      refl
  }
}
```

- **Imports & Qualification**: Top-level `import std.tally`, `import foo.bar`, and `import foo.bar as fb` resolve against sibling directories, `-I <dir>` search paths, and bundled `stdlib/`; local definitions shadow imports, while conflicting unqualified imports require `alias.name` or `module_name.name`.
- **Recursive Definitions (`rec def`)**: Supports Remark 4.6 automatic finite-sort (`mu`-free) bounds and `bounded_by` structural recursion over `N1`, `List`, `PureTree`, and general `Mu` functors, automatically proving `<name>_norm_le` and constructor unfolding equations in `[IPV]`.
- **Interactive Goal Holes**: `?` and `?label` report the theorem, footprint budget vs. used footprint, typed variable context, hypothesis names/formulas, and pretty-printed goal at the hole span (and always cause elaboration/checking to fail before emitting any certificate).
- **Theory Tags (`theorem [T]` / `lemma [T]`)**: An optional theory budget sits immediately after `theorem` or `lemma` (`[IPV]`, `[PV]`, `[IS12]`, `[S12]`, `[IS22]`, `[S22]`, ..., plus `[IS2]` and `[S2]`). Omitting `[...]` lets the kernel infer the tightest theory required by the proof.
  - **Conservativity convention**: In our Rocq metatheory, $\mu\mathsf{IPV}$, $\mu\mathsf{PV}$, $\mu\mathsf{IS}^i_2$, and $\mu\mathsf{S}^i_2$ are conservative over single-sorted $\mathsf{IPV}$, $\mathsf{PV}$, $\mathsf{IS}^i_2(\mathsf{PV})$, and $\mathsf{S}^i_2(\mathsf{PV})$ (`ConservativityPV.v`, `BHConservativity.v`), so surface `.polly` syntax omits the $\mu$ prefix (`IPV`, `PV`, `IS12`, `S12`, ...; `mu`-prefixed aliases like `muIPV`/`muS12` remain accepted on input).
  - **Union theories (`IS2` / `S2`)**: `[S12]`, `[S22]`, ... denote specific finite levels $\mathsf{S}^1_2, \mathsf{S}^2_2, \dots$ (with `[IS12]`, `[IS22]`, ... for positive intuitionistic levels; multi-digit tiers can also be written `[S10_2]`). `[S2]` and `[IS2]` denote the union theories $\mathsf{S}_2 = \bigcup_i \mathsf{S}^i_2$ and $\mathsf{IS}_2 = \bigcup_i \mathsf{IS}^i_2$, permitting any finite tier of bounded substructure induction while still checking reasoning mode (`IS2` rejects classical `by_lem`, and finite-tier theorems cannot call union-tagged lemmas).
- **Bounded quantifiers**: `forall (x : T <= u), phi`, `exists (x : T < u), phi`, `exists (x : T <=_norm u), phi`.
- **Tactics (`by { ... }`)**: `intro`, `bintro`, `have`, `rw` / `rw <-`, `simp`, `simp_eq`, `n1_ring`, `n1_linarith`, `unfold_iter`, `sub_auto`, `contradiction`, `discriminate`, `decide`, `delta0_lem`, `by_cases`, `sym`, `refl`, `cong`, `trans`, `trans_sub`, `split`, `left`, `right`, `exfalso`, `exists`, `bexists`, `apply`, `exact`, `assumption`, `trivial`, `cases`, `cases_sum`, `cases_and`, `cases_or`, `cases_exists`, `bcases_exists`, `by_lem`, `n1_ind`, `list_ind`, `tree_ind`, `sub_ind`, plus `?` / `?label`.

## S-Expression Module Format (`.sexpr`)

```lisp
(module my_mod
  (theorem remark_2_5
    :ctx ((mu X0))
    :goal bot
    :max-footprint IPV
    :proof (ax (d1-zero (emp (mu X0)))))

  (theorem add_zero_n
    :ctx (n1)
    :goal (eq n1 (add zero-n1 (var 0)) (var 0))
    :max-footprint IPV
    :proof (ax (n1-add-zero (var 0)))))
```

Supported `:max-footprint` values: `IPV`, `PV`, `IS12`, `S12`, `IS22`, `S22`, ..., `(IS2 i)`, `(S2 i)` (legacy `mu`-prefixed tokens remain accepted).
Supported macros lowered cleanly before export: `(eq-sym p)`, `(eq-trans p1 p2)`, `(sum-cases scrut motive left right)`.

## Automechanisation & Token Efficiency Perspectives

Across 63 matched blinded automechanisation trials (`21` zero-import tasks spanning finite algebra, multi-sorted Cobham recursion, KPT protocols, bounded $\Sigma^{\prec}_1$ witnessing, and `d = 1..5` composition depth, all audited via [`rocq/theories/KernelChecker.v`](../rocq/theories/KernelChecker.v)), proving natively in `polly` achieved **`21/21` (`100%`)** first-attempt passes in **`10,150` static stripped** and **`115,161` dynamic interaction** `o200k_base` tokens. By contrast, reflected deep-embedding proofs in Lean 4 solved `18/21` using **`20.68×`** matched static and **`11.12×`** dynamic interaction tokens across all 21 tasks (scaling superlinearly as $d^{2.77}$ and failing at `d >= 3` kernel recursion limits, versus Polly's linear $O(d)$ scaling), while Direct Rocq solved only `6/21` using **`12.34×`** matched static tokens and **`25.65×`** censored dynamic tokens.

Note that **virtually no automechanisation-specific ergonomic, tactic, or interface improvements have been implemented in `polly` yet**—the measurements above reflect the unmodified, zero-`import` baseline engine. Remaining baseline headroom includes adding targeted `?`-hole inspection flags (`--holes-only` / `--theorem`) in `polly inspect` instead of full-module dumps, surface pretty-printing on all error diagnostics (replacing raw de Bruijn S-expressions), automatic `(D1)` unit normalisation, selective `rec def` equation unfolding, and `_` wildcard argument inference in `simp`/`rw`, plus DAG `let`-sharing in `export-rocq` and direct boolean lowering of `by_cases` in Layer-4 Dialectica extraction. For the complete experimental survey, all 21 case-study tasks, raw artefacts, and full backlog specifications, see [`../benchmarks/README.md`](../benchmarks/README.md) and [`../benchmarks/reports/polly_improvements_backlog.md`](../benchmarks/reports/polly_improvements_backlog.md).

