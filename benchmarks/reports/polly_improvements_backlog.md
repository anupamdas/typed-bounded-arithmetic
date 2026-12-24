# Polly Improvement Backlog (Empirical Findings on `v0` -> Implemented in `v0.1` / `0.1.0-alpha`)

> [!WARNING]
> **Experimental Prerelease Software (Pre-Alpha / Alpha Stage)**
> All empirical findings below were surfaced on **Polly Version 0 (`v0`)** — experimental **pre-alpha / alpha prerelease software** with **no improvements made at all to the basic implementation**. All ten items (`IMP-01`–`IMP-10`) are now **implemented in Polly Version 0.1 (`0.1.0-alpha`, pre-alpha/alpha prerelease)** with **zero modifications to the frozen `v0` Layer 1 kernel** (`rocq/theories/` and `prover/src/kernel/`). The original `v0` diagnoses are preserved below verbatim for archival reproducibility.

This backlog tracks concrete improvements to **Polly** (`prover/`) surfaced directly by blinded LLM automechanization agents across **65 controlled `v0` trials**:
- **Experiments 1 & 4** ([`automech_pilot_report.md`](./exp1_exp4_pilot_report.md)): `T1`–`T4` comparative study (`12` main + `2` batch-ablation trials),
- **Experiment 3** ([`automech_exp3_scaling_report.md`](./exp3_scaling_report.md)): `D1`–`D5` composition-depth scaling (`15` trials, `d = 1…5`), and
- **Experiment 2** ([`automech_exp2_tier_report.md`](./exp2_tier_report.md)): `S1_1`–`S4_3` stratified 4-tier benchmark (`36` trials across `[IPV]`, `[PV]`, `[IS12]`, `[S12]` + Layer-4 extraction oracles).

---

## Summary Priority Matrix

| ID | Priority | Status (`v0.1-alpha`) | Component | Empirical Trigger on `v0` & Cost Impact |
| :--- | :---: | :---: | :--- | :--- |
| **`IMP-01`** | **P0** | Implemented (`v0.1-alpha`) | `rocq_bridge/export.rs` | `D3`–`D5` emitted `119.6–136.4 MB` unshared `.v` files (`> 7.35 GiB` RAM); multi-`rec def` `PureTree` (`S2_2`) hit `20.97 MB` / `130.7 s` `coqc`. |
| **`IMP-02`** | **P1** | Implemented (`v0.1-alpha`) | `main.rs` (`polly inspect`/`check`) | `inspect` dumped `~1,900–2,000` tokens per call (`2×` dynamic token tax on `T2`/`T4`). |
| **`IMP-09`** | **P1** | Implemented (`v0.1-alpha`) | `extract/dialectica.rs` | Inductive `by_cases` + `n1_linarith` inside `S4_3` (`isqrt_exists`) extracted `8` nested `_bounded_ind_dp` tables (`66.1 KB` Py / `429 KB` Rust). |
| **`IMP-03`** | **P1** | Implemented (`v0.1-alpha`) | `surface/parser.rs`, `elab.rs` | Repeated `rw <fn>_nil()` / `rw <fn>_cons(...)` chains across `D1`–`D5` and `S2_1`–`S4_2`. |
| **`IMP-04`** | **P1** | Implemented (`v0.1-alpha`) | `tactics/simplify.rs`, `elab.rs` | `cases_sum` / `simp` failed to normalize `(u : One) = unit` (`D1`, `S1_1`–`S1_3`, `S2_1`). |
| **`IMP-05`** | **P1** | Implemented (`v0.1-alpha`) | `surface/pretty.rs` & tactics | Goal/error messages printed raw de Bruijn kernel S-expressions instead of surface syntax. |
| **`IMP-06`** | **P2** | Implemented (`v0.1-alpha`) | `surface/elab.rs` (`simp`) | `simp` normalized `t = t` without auto-closing via `refl` (`T1`, `T2`, `T4`, `D5`). |
| **`IMP-07`** | **P2** | Implemented (`v0.1-alpha`) | `surface/elab.rs` (`rec def`) | Blinded agents hit `duplicate theorem` redeclaring auto-synthesized `<fn>_nil`/`_cons`/`_leaf`/`_node`. |
| **`IMP-08`** | **P2** | Implemented (`v0.1-alpha`) | `surface/elab.rs` (`rw`, `exact`, `apply`) | Lack of `_` argument wildcards / unification forced verbose term repetition (`D1`–`D5`, `S2_1`). |
| **`IMP-10`** | **P2** | Implemented (`v0.1-alpha`) | `surface/elab.rs`, `main.rs`, LSP/Web | Clarified constructive `[IPV]`/`[IS12]` vs. classical `[PV]`/`[S12]` footprint tightening hints. |

---

## Detailed Improvement Specifications

### `IMP-01` [P0] — DAG `let`-Sharing in `export-rocq` & `rec_def` Proof Emission
- **Observed Evidence**:
  - In Experiment 3, adding a single `rec def false_run (n : N1) : W2 bounded_by ((n, n), n)` at `d = 3` inflated the exported Rocq certificate from `12.75 MB` (`D2_polly`) to **`119.63 MB`** (`D3_polly`) and **`136.41 MB`** (`D5_polly`) ([`results_exp3.json`](../exp3_scaling/results_exp3.json)). Single ASCII lines hit `40.66M`–`44.54M` chars because repeated `KTm`/`KP` subterms (`KTmIter` + `BOOTSTRAP_N1` arithmetic subproofs) print unshared.
  - In Experiment 2, even under `< 25 MB` full `coqc` auditing, pairing two `PureTree` `rec def`s (`prune_right` with `bounded_by (t, t)` + `left_depth`) in [`S2_2_polly`](../exp2_stratified/results_exp2.json) emitted **`20,971,867 B` (`20.97 MB`)** requiring **`130.72 s`** of `coqc` audit (`S3_1`: `10.67 MB` / `64.4 s`; `S3_2`: `10.13 MB` / `63.7 s`; `S4_2`: `10.65 MB` / `66.2 s`).
- **Proposed Fix**:
  1. Emit structural hash-consed `Local Definition` / `let` bindings for shared `ktm`, `kfm`, and `kproof` sub-DAGs in [`export.rs`](../../prover/src/rocq_bridge/export.rs).
  2. Factor shared `N1` norm-monotone lemmas in [`rec_def.rs`](../../prover/src/tactics/rec_def.rs) via `KP_Lemma` references instead of inlining expanded `N1` inequality proofs inside every `__<fn>_bound_inv` and `__<fn>_bound_irrel` entry.

### `IMP-02` [P1] — Targeted `?hole`-Only / Incremental Mode for `polly inspect`
- **Observed Evidence**:
  - In Experiment 4 ([`automech_pilot_report.md`](./exp1_exp4_pilot_report.md#L97-L110)), interactive `?` holes gave `1/15` one-shot reliability vs. `2–3` attempts in batch mode, **but** doubled total dynamic tokens (`8.1k–10.1k` vs. `4.2k–4.4k`) because `inspect` prints the entire elaborated module on every call.
  - In Experiment 2, this full-dump tax accounted for why Polly used `9,751` interaction tokens (`4` `inspect` calls) vs. Lean 4's `5,085` on flat circuit task [`S1_2`](../exp2_stratified/results_exp2.json), and `5,486` across `10` calls on `S3_2_polly`. (Overall `49` `tool_calls` across 12 Exp 2 tasks added the bulk of Polly's `48,395` interaction tokens vs. `4,938` static code tokens.)
- **Proposed Fix**:
  - Add `--holes-only` / `--theorem <name>` flags to `polly inspect` returning only targeted `?hole` contexts, hypotheses, and goal formulas, cutting interactive feedback overhead by `~5×–10×` while keeping `100%` first-shot pass reliability.

### `IMP-09` [P1] — Direct Boolean Lowering of `delta0_lem` (`by_cases`) and `n1_linarith` in Layer-4 Dialectica
- **Observed Evidence**:
  - In Experiment 2 [`S4_3_polly`](../exp2_stratified/trials/S4_3_polly/solution.polly#L17-L42), proving `isqrt_exists` inside `n1_ind n` used `by_cases (succ(r) * succ(r) <= succ(k))` plus `n1_linarith` / `trans_sub`. Instead of compiling the decidable guard `(r + 1)^2 <= k + 1` to a direct boolean test, Layer-4 Dialectica interpreted the constructive proof of Theorem 5.2 (`delta0_lem.rs`) and `n1_linarith`'s `subInd` certificates computationally, producing `8` nested `_bounded_ind_dp` / `_bforall_sub` loops (`66,137 B` Python / `429,214 B` Rust).
  - Running [`extraction_results_exp2.json`](../exp2_stratified/extraction_results_exp2.json) showed Python taking `4.68 ms` (`n=1`), `87.4 ms` (`n=2`), `434.4 ms` (`n=3`), `1,525.3 ms` (`n=4`), and stalling (`> 13 s`) at `n = 5` (when `r` increments from `1` to `2`); compiled `rustc -O` showed the same scaling curve (`1.70 ms -> 32.9 ms -> 177.2 ms -> 670.4 ms`, `> 14.1 s` at `n = 5`), confirming structural DP nesting overhead rather than Python interpreter overhead.
- **Proposed Fix**:
  1. In [`dialectica.rs`](../../prover/src/extract/dialectica.rs), recognize `delta0_lem` / `is_delta0` `OrE` / `SubInd` patterns (or tag proof-irrelevant $\Delta^{\sqsubset}_0$ witness/arithmetic lemmas) and extract `by_cases (P)` cleanly as `HTm::If(decide_delta0(P), ...)` in $O(1)$ DP nesting depth instead of running bounded induction combinators inside `step_fn`.
  2. Memoize `_bounded_ind_dp` / `lookup` tables per induction instance when generating Python/Rust code for proofs invoking multiple `n1_linarith` obligations inside a single `n1_ind` step.

### `IMP-03` [P1] — Controlled Unfolding of `rec def` Equations in `simp` (`simp [f_nil, f_cons]` / Constructor Unfolding)
- **Observed Evidence**:
  - In [`D5_polly/solution.polly`](../exp3_scaling/trials/D5_polly/solution.polly#L62-L136), `21` of `130` lines (`> 15%`) were manual `rw <fn>_nil` / `_cons` chains; similarly `S2_1`–`S4_2` required spelling out explicit `rw word_parity_cons(...)` and `rw mask_bits_cons(...)` arguments manually.
- **Proposed Fix**:
  - Support `simp [thm1, thm2]` or `unfold <fn>` (and safe head-constructor reduction of auto-generated `rec def` equations when scrutinee is an explicit constructor).

### `IMP-04` [P1] — Automatic `(D1)` Unit-Eta Normalization (`u : One |- u = unit`) on `Two` / `Sum` Splits
- **Observed Evidence**:
  - Every `Two` case split in Polly across Experiments 1, 2 (`S1_1`–`S1_3`, `S2_1`), and 3 (`D1`–`D5`) required manually writing `rw ax_d1_one(u)` inside `inl u` / `inr v` branches so `inl[One, One](u)` unified with `ff`.
- **Proposed Fix**:
  - Normalize `x : One` subterms to `unit` via `(D1)` automatically inside `simp` / `simp_eq` (and optionally add `cases_two b { ff => ... | tt => ... }` binding no dummy `One` variable).

### `IMP-05` [P1] — Surface Pretty-Printing in `polly inspect` / `polly check` Goal & Error Diagnostics
- **Observed Evidence**:
  - Diagnostics inside `inspect` / `check` emit raw de Bruijn kernel S-expressions like `(eq w2 (in (sum 1 (prod two (var 0))) ...))` rather than surface syntax (`cons(ff, ws)`), increasing cognitive and token load on complex multi-sorted goals (`S2_1`, `S2_2`, `D3`–`D5`).
- **Proposed Fix**:
  - Pretty-print goal formulas, hypotheses, and mismatch terms back to surface syntax using local binder names, falling back to S-expressions only via `--raw-sexpr`.

### `IMP-06` [P2] — Auto-Try `refl` at the End of `simp`
- **Observed Evidence**:
  - Repeated `simp; refl` pairs appeared across Experiments 1 (`T1`, `T2`, `T4_batch`), 2 (`S1_1`, `S2_2`, `S4_1`), and 3 (`D1`–`D5`).
- **Proposed Fix**:
  - Attempt `refl` (`EqI`) automatically at the end of `simp` whenever the resulting goal is syntactically `t = t`.

### `IMP-07` [P2] — Clearer Diagnostics & Tool Output for Auto-Synthesized `rec def` Lemmas
- **Observed Evidence**:
  - Pilot trials hit `duplicate theorem` attempting to manually declare `<name>_nil`/`_cons`/`_leaf`/`_node`; prompts in Experiments 2 & 3 had to warn agents explicitly (`"do not manually redeclare them"`).
- **Proposed Fix**:
  - When a duplicate theorem collides with an auto-synthesized `rec def` equation, emit an explicit diagnostic naming the synthesized lemma and parameter order (`e.g., mask_bits_cons(m, b, rest)`).

### `IMP-08` [P2] — Pattern/Hole Inference (`_`) in `rw` and `exact`
- **Observed Evidence**:
  - Explicit argument repetition in `rw step_cost_cons(case ff { ... }, neg_bits(false_run(k)))` and `rw spine_len_node(leaf, t)` inflated term verbosity in recursive proofs (`D5`, `S2_1`, `S4_2`).
- **Proposed Fix**:
  - Support matching/instantiating quantified theorem parameters directly from the goal (`rw thm(_, _)`).

### `IMP-10` [P2] — Footprint Feedback When `by_cases` Eliminates Classical Axioms Under `[PV]`/`[S12]`
- **Observed Evidence**:
  - In [`S4_3_polly`](../exp2_stratified/trials/S4_3_polly/solution.polly), `isqrt_exists` declared `[S12]` (classical) while proving the step constructively via `by_cases` (`muIS^1_2`), which `polly inspect` reported via `[exported=IS12]` / extractor `footprint=muIS^1_2`. Making this downgrade surface explicitly in `polly check` / `inspect` ("theorem `[S12]` only used constructive `IS12` footprint") helps authors spot unnecessary classical budgets and informs optimizer choices.
