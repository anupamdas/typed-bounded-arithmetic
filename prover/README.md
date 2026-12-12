# `mupv-prover` (`prover/`)

Trust-minimized proof checker, standard-model evaluator, Cobham polynomial complexity analyzer, certified Rocq exporter, and polynomial-time program extractor for multi-sorted bounded arithmetic ($\mu\mathsf{IPV}$, $\mu\mathsf{PV}$, $\mu\mathsf{IS}^i_2$, $\mu\mathsf{S}^i_2$).

## Architecture

`prover/` implements **Layer 1** (trusted checking kernel + standard-model evaluation & bounds + Rocq certificate bridge), **Layer 2** (`.mupv` surface syntax & bidirectional elaborator), **Layer 3** (proof-producing tactics & normalization), and **Layer 4** ($\neg\neg$-translation + Gödel Dialectica / KPT extraction & codegen), compiling all surface modules down to Layer 1 [`rocq/theories/KernelChecker.v`](../rocq/theories/KernelChecker.v) certificates:

- `src/kernel/`:
  - `types.rs`: Strict positive inductive sorts (`0`, `1`, `X_i`, `+`, `*`, `mu X. F(X)`), closedness checks, decidable inhabitation (`is_inhabited`), standard sorts (`2`, `N1`, `List(A)`, `W2`, `PureTree`, `Rose(A)`).
  - `terms.rs`: Annotated kernel terms (`KTm`), deterministic type inference (`infer_ktype`), `def_ktm` / `emp_ktm`, and `iter_step_cand`.
  - `formulas.rs`: Formulas (`KFm`), `check_kfm`, bounded formula hierarchy checkers (`is_delta0`, `is_sigma_prec`, `is_pi_prec`, `is_sigma_prec_pos`, `is_pi_prec_pos`), and induction schemas (`sub_ind_fm`).
  - `footprint.rs`: Theory footprint lattice tracking reasoning mode (`Intuitionistic` vs `Classical`) and induction tier (`Delta0`, `Si2(i)`).
  - `proof.rs`: All 37 kernel axioms (`KAxiom`), 20 core Natural Deduction rules + 3 lowering macros (`EqSym`, `EqTrans`, `SumCases`), and `check_module`.
- `src/surface/`:
  - `lexer.rs`, `ast.rs`, `parser.rs`, `elab.rs`: Human-readable `.mupv` parser (`module`, `type`, `def`, `theorem`, `lemma`) and bidirectional elaborator compiling named binders into de Bruijn indices (`0` = head) and verified `KThmEntry` certificates.
- `src/tactics/`:
  - `sub_refl.rs`: Proof-producing substructure reflexivity (`t <= t`) across all closed sorts.
  - `simplify.rs`: Term/formula abstraction, congruence (`prove_cong`), directed rewriting (`build_rw_step`), and balanced `D2`-`D5`/`N1`/`N2` equational normalization (`reduce_term_eq`).
  - `induct.rs`: Derived structural induction tactics (`n1_ind`, `list_ind`, general `sub_ind`) selecting the tightest sound induction axiom (`SubInd`, `ISi2Ind`, `Si2Ind`) permitted by the theorem's `Footprint` budget.
- `src/extract/`:
  - `hterm.rs`: Higher-order polynomial-time functional IR (`HTy`, `HTm`, `HVal`), capture-avoiding $\alpha$-equivalence (`htm_alpha_eq`), equational simplifier (`simplify_htm`), and `Arc`-env interpreter (`eval_htm`).
  - `neg_trans.rs`: Compositional Gödel–Gentzen `\neg\neg`-translation from `CheckedThm` to `Lem`-free `CProof` (`translate_module_for_extraction`, `translate_single_thm`) with standalone `CProof` self-checker (`check_cproof_entry`).
  - `dialectica.rs`: Gödel Dialectica / bounded DP witness extraction (`extract_pi2_witness`) for $\Pi_2$ goals (`muIPV`, `muPV`, `muIS^1_2`, `muS^1_2`) and constant-round KPT Student–Teacher tree unfolding (`extract_kpt_protocol`) for `exists y, forall z, M` (`muIPV`, `muPV`).
  - `codegen.rs`: Self-contained emitters targeting higher-order IR, Rust (`--edition 2021 -D warnings`), and Python 3 (`emit_target`), wired via `extract_module_code` (`mod.rs`).
- `src/semantics/`:
  - `eval.rs`: Standard-model `Val` evaluator with Cobham iteration cutoff (`default_val`), step cost (`eval_cost`), and bounded $\Delta^{\sqsubset}_0$ truth checker (`eval_delta0_fm`).
  - `bounds.rs`: Theorem 2.11 multivariate bounding polynomials (`size_poly`, `cost_poly`) and simplified polynomial formatter.
- `src/rocq_bridge/`:
  - `export.rs`: Macro-free Rocq certificate emitter (`export_module_to_rocq`) and live `coqc` verifier (`verify_with_coqc`).
- `src/format/`:
  - `sexpr.rs`: S-expression parser/printer (`parse_module`, `print_module`) for `.sexpr` modules and JSON report emitter.

De Bruijn index `0` is ALWAYS the head of the term context `G` and hypothesis list `Delta`.

## Building & Testing

Zero external Rust crate dependencies (`std` only). From the repository root:

```bash
make rocq-kernel     # Build KernelChecker.vo (0 warnings, axiom-free)
make prover          # Build mupv CLI binary
make test-prover     # Build KernelChecker.vo + run all Rust integration tests
```

## CLI Usage

`check`, `export-rocq`, `extract`, and `eval` auto-detect `.mupv` and `.sexpr` files; `eval --expr` and `bounds --expr` accept both surface terms and S-expressions.

```bash
# Check a human-readable .mupv module and print a JSON report
./prover/target/debug/mupv check prover/examples/tally_arith.mupv --report-json

# Elaborate a .mupv library into a standalone Layer 1 .sexpr certificate module
./prover/target/debug/mupv elaborate prover/examples/tally_arith.mupv -o /tmp/tally_arith.sexpr

# Export a verified Rocq certificate directly from .mupv and check live via coqc
./prover/target/debug/mupv export-rocq prover/examples/inductive_and_ph.mupv --verify

# Extract Pi_2 witnesses and KPT Student-Teacher protocols to IR, Rust, or Python 3
./prover/target/debug/mupv extract prover/examples/extraction_showcase.mupv --target ir
./prover/target/debug/mupv extract prover/examples/extraction_showcase.mupv --target rust -o /tmp/showcase.rs
./prover/target/debug/mupv extract prover/examples/extraction_showcase.mupv --target python -o /tmp/showcase.py
./prover/target/debug/mupv extract prover/examples/extraction_showcase.mupv --theorem kpt_drinker_w2 --mode kpt --target ir
./prover/target/debug/mupv extract prover/examples/extraction_showcase.mupv --theorem double_norm_witness --mode witness --force-neg-trans --target rust

# Check/export a raw S-expression certificate module
./prover/target/debug/mupv check prover/examples/kernel_demo.sexpr --report-json
./prover/target/debug/mupv export-rocq prover/examples/kernel_demo.sexpr --verify

# Evaluate a closed surface expression or S-expression and inspect Theorem 2.11 bounds
./prover/target/debug/mupv eval --expr "(2 + 3) * 4"
./prover/target/debug/mupv bounds --expr "(2 + 3) * 4"
./prover/target/debug/mupv bounds --ctx "(n1 n1)" --expr "(mul (var 0) (var 1))"
```

## Surface Language (`.mupv`) & Tactics

Showcase libraries live in [`examples/tally_arith.mupv`](examples/tally_arith.mupv), [`examples/inductive_and_ph.mupv`](examples/inductive_and_ph.mupv), and [`examples/extraction_showcase.mupv`](examples/extraction_showcase.mupv):

```rust
module tally_arith

def pred (n : N1) : N1 :=
  case out(n) {
    inl u => 0
  | inr m => m
  }

theorem add_n_zero (n : N1) : n + 0 = n [muIPV] := by {
  n1_ind n {
    zero => simp_eq
  | succ k ih =>
      simp
      rw ih
      refl
  }
}
```

- **Budgets**: `[muIPV]`, `[muPV]`, `[muIS2(i)]`, `[muS2(i)]`.
- **Bounded quantifiers**: `forall (x : T <= u), phi`, `exists (x : T < u), phi`, `exists (x : T <=_norm u), phi`.
- **Tactics (`by { ... }`)**: `intro`, `bintro`, `have`, `rw` / `rw <-`, `simp`, `simp_eq`, `sym`, `refl`, `cong`, `trans`, `trans_sub`, `split`, `left`, `right`, `exfalso`, `exists`, `bexists`, `apply`, `exact`, `assumption`, `trivial`, `cases_sum`, `cases_or`, `cases_exists`, `bcases_exists`, `by_lem`, `n1_ind`, `list_ind`, `sub_ind`.

## S-Expression Module Format (`.sexpr`)

```lisp
(module my_mod
  (theorem remark_2_5
    :ctx ((mu X0))
    :goal bot
    :max-footprint muIPV
    :proof (ax (d1-zero (emp (mu X0)))))

  (theorem add_zero_n
    :ctx (n1)
    :goal (eq n1 (add zero-n1 (var 0)) (var 0))
    :max-footprint muIPV
    :proof (ax (n1-add-zero (var 0)))))
```

Supported `:max-footprint` values: `muIPV`, `muPV`, `(muIS2 i)`, `(muS2 i)`.
Supported macros lowered cleanly before export: `(eq-sym p)`, `(eq-trans p1 p2)`, `(sum-cases scrut motive left right)`.
