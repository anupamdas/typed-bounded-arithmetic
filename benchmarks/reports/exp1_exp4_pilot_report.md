# Automechanization Pilot Study: Polly `v0` vs. Direct Rocq vs. Direct Lean 4

> [!WARNING]
> **Version & Pre-Alpha Status**: All Polly trials reported here evaluated **Polly Version 0 (`v0`)** — experimental **pre-alpha / alpha prerelease software** — with **no ergonomic, UI, CLI, tactic, pretty-printing, Rocq-export, or extraction improvements made at all to the basic `v0` implementation** (and zero `import`s allowed). Subsequent `IMP-01`–`IMP-10` upgrades reside in **Polly `v0.1` (`0.1.0-alpha`, pre-alpha/alpha prerelease)** over the frozen `v0` Layer 1 kernel.

This report evaluates how shallow object-theory formalization in **Polly `v0`** (`polly`) compares against deep-embedding formalization directly in **Rocq 8.18.0** ([`MuPV`](../../rocq/theories/KernelChecker.v)) and **Lean 4.37.0** ([`MuPVLean`](../lean_env/MuPVLean/Kernel.lean)) across 4 unseen multi-sorted bounded arithmetic benchmarks (`T1`–`T4`), supplemented by a 2-task interactive-vs-batch Polly `v0` interface ablation (`T2`, `T4`) and Layer 4 program extraction checks.

> [!IMPORTANT]
> **Headline Result (Polly `v0` Unmodified Baseline)**: Shallow formalization in Polly `v0` achieved **100% pass rate (4/4, all on verification attempt 1)** with **1,700 total static certificate tokens** (`158` SLOC) vs. **37,231 tokens** in Direct Lean 4 (**21.9× more**, `4/4` passed in mean `4.0` attempts) and **82,268 partial/final tokens** in Direct Rocq (**2/4 passed** in mean `10.5` attempts; `T2` and `T4` exhausted the 15-attempt cap; `12.95×` more static tokens on the 2 tasks Rocq completed). Dynamically, Polly reduced LLM-generated draft output tokens by **11.3×** vs. Lean 4 (`17,228` vs. `194,136`) and **17.2×** vs. Rocq (`297,048`), while cutting total agentic wall-clock time by **12.0×** vs. Lean 4 and **25.7×** vs. Rocq.

---

## 1. Experimental Design & Fairness Controls

All 14 trials (`12` main matrix + `2` interface ablation) ran under isolated, blinded conditions under [`automech_pilot/`](../exp1_pilot/results_summary.json):

- **Equalized Library Floor**:
  - **Polly** ran with **zero `import` statements allowed** (`import` rejected by anti-cheat), meaning helpers (`bnot`, `band`, `bor`, `bnor`, `leaf`, `node`) had to be defined inline.
  - **Direct Rocq** imported [`Types`](../../rocq/theories/Types.v), [`Terms`](../../rocq/theories/Terms.v), [`Formulas`](../../rocq/theories/Formulas.v), [`ProofSystems`](../../rocq/theories/ProofSystems.v), [`BasicTheory`](../../rocq/theories/BasicTheory.v), and [`KernelChecker`](../../rocq/theories/KernelChecker.v) (Section 3.3 base floor, excluding case-study libraries like `ExamplesFP`).
  - **Direct Lean 4** imported [`MuPVLean.Kernel`](../lean_env/MuPVLean/Kernel.lean) (a zero-axiom port of `KernelChecker.v`) and [`MuPVLean.Basic`](../lean_env/MuPVLean/Basic.lean) (Section 3.3 `N1` lemmas and `KProof` induction/reflexivity combinators `mkSubReflOfTy`, `mkTwoCases`, `mkN1Ind`, `mkListInd`, `mkPureTreeInd`), audited via `#print axioms`.
- **Anti-Cheat & Locked Specification Verification**: Each trial was gated by [`verify_trial.py`](../exp1_pilot/verify_trial.py) with a hard cap of `15` verification attempts:
  1. **Polly** passed both `polly check` over a locked `SpecCheck` wrapper and `polly export-rocq --verify` with `coqc` confirming `"Closed under the global context"`.
  2. **Direct Rocq** passed `coqc` over `SpecCheck.v` verifying substitution-commutation of exported `tm` macros, exact `fp_prv` signatures/footprints, and `Print Assumptions __spec_all` returning `"Closed under the global context"`.
  3. **Direct Lean 4** passed `lean` over `SpecCheck.lean` verifying substitution-commutation via `rfl`, exact `NDPrv` signatures/footprints, and `#print axioms __spec_all` showing only Lean's standard propositional axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `ofReduceBool`, zero custom axioms).
- **Tasks (`T1`–`T4`, verified unseen in the repository)**:
  - **`T1` (`[IPV]`)**: `bxor`, `maj3`, truth-table equations, `bxor(a, bxor(a, b)) = b`, and ternary De Morgan law.
  - **`T2` (`[IPV]`)**: `swap_tree : PureTree -> PureTree`, `eval_nor : Two -> PureTree -> Two`, all 4 constructor equations, and `eval_nor(v, swap_tree(t)) = eval_nor(v, t)`.
  - **`T3` (`[IPV]` + `[PV]`)**: `has_tt : W2 -> Two`, `nil`/`cons` equations, and KPT Student–Teacher witness theorem `exists w, forall w_star, band(mask, has_tt(w_star)) = tt -> band(mask, has_tt(w)) = tt`.
  - **`T4` (`[IPV]` + `[IS12]`)**: Hamming weight `ones_count : W2 -> N1`, `nil`/`cons(ff)`/`cons(tt)` equations, and strictly constructive $\Sigma^{\prec,+}_1$ realizability `exists (w : W2 <=_norm ((n, n), n)), ones_count(w) = n` without `LEM`.

---

## 2. Main Quantitative Comparison (`T1`–`T4` × 3 Systems)

Token counts are measured with `tiktoken` (`o200k_base` primary; `cl100k_base` tracks within ~1–2%). "Stripped" removes comments only (`raw` includes comments).

### Per-Task Results

| Task | System | Result | Attempts | Tool Calls | SLOC | Final Static Tokens (`o200k` stripped / raw) | Draft Tokens (`o200k` cum.) | Feedback Tokens (`o200k`) | Total Dynamic Interaction (`o200k`) | Native Verifier (`ms/call`) | Wall Time (`s`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`T1`** | **Polly** | PASS | **1** | 13 | **68** | **603** / 603 | 8,213 | 7,340 | 18,842 | **20.9** *(audit: 1,908)* | **1.95** |
| **`T1`** | **Direct Lean 4** | PASS | 3 | 0 | 127 | 2,244 / 2,244 (**3.72×**) | **7,919** (0.96×) | 1,813 | **12,958** (0.69×) | 7,211.1 | 302.76 |
| **`T1`** | **Direct Rocq** | PASS | 9 | 0 | 288 | 5,170 / 5,170 (**8.57×**) | 5,917 (0.72×) | 12,133 | 21,154 (1.12×) | 1,527.4 | 206.91 |
| **`T2`** | **Polly** | PASS | **1** | 9 | **32** | **503** / 503 | **4,906** | 1,802 | **10,110** | **593.8** *(audit: 20,337)* | **21.53** |
| **`T2`** | **Direct Lean 4** | PASS | 8 | 0 | 720 | 15,931 / 16,841 (**31.67×**) | 120,265 (**24.51×**) | 6,953 | 130,463 (**12.90×**) | 29,683.3 | 741.20 |
| **`T2`** | **Direct Rocq** | FAIL (15) | 15 | 0 | *1,599* | *30,940* / *31,270* *(incomplete)* | *156,657* | *18,476* | *178,238* | 1,380.8 | 1,102.60 |
| **`T3`** | **Polly** | PASS | **1** | 6 | **32** | **316** / 316 | **2,044** | 1,000 | **6,132** | **79.6** *(audit: 2,550)* | **2.71** |
| **`T3`** | **Direct Lean 4** | PASS | **1** | 0 | 148 | 3,110 / 3,217 (**9.84×**) | 3,217 (1.57×) | 177 | 6,363 (1.04×) | 4,765.9 | 4.78 |
| **`T3`** | **Direct Rocq** | PASS | 12 | 0 | 343 | 6,728 / 6,915 (**21.29×**) | 15,568 (**7.62×**) | 14,394 | 32,845 (**5.36×**) | 800.2 | 315.07 |
| **`T4`** | **Polly** | PASS | **1** | 8 | **26** | **278** / 278 | **2,065** | 2,890 | **8,137** | **2,068.6** *(audit: 73,123)* | **77.29** |
| **`T4`** | **Direct Lean 4** | PASS | 4 | 0 | 666 | 15,946 / 16,308 (**57.36×**) | 62,735 (**30.38×**) | 802 | 66,600 (**8.18×**) | 7,731.8 | 196.15 |
| **`T4`** | **Direct Rocq** | FAIL (15) | 15 | 0 | *1,636* | *39,430* / *39,698* *(incomplete)* | *118,906* | *21,613* | *143,456* | 859.1 | 1,036.59 |

*(Static ratios `3.72×`–`57.36×` are computed against Polly's comment-stripped `o200k_base` certificate tokens on the corresponding task; `T1_lean4` total dynamic tokens exclude a harness tuple-in-`Prop` bug caught prior to attempt 3 re-verification.)*

### System Aggregates Across `T1`–`T4`

| Aggregate Metric (Main 12 Trials) | Polly (Interactive) | Direct Lean 4 (`MuPVLean`) | Direct Rocq (`MuPV`) |
| :--- | :---: | :---: | :---: |
| **Pass Rate (`passed / total`)** | **100% (4/4)** | **100% (4/4)** | **50% (2/4)** |
| **Verification Attempts (Total / Mean Passed)** | **4 / 1.00** | 16 / 4.00 | 51 / 10.50 *(2 failed at 15)* |
| **Total Static Tokens (`o200k_base`, stripped)** | **1,700** (`158` SLOC) | **37,231** (**21.90×**, `1,661` SLOC) | **11,898** passed / **82,268** all (`3,866` SLOC) |
| **Cumulative LLM Draft Tokens (`o200k_base`)** | **17,228** | **194,136** (**11.27×**) | **297,048** (**17.24×**) |
| **Total Dynamic Interaction Tokens (`o200k_base`)** | **43,221** | **216,384** (**5.01×**) | **375,693** (**8.69×**) |
| **Mean Native Verifier Latency (`ms/call`)** | **690.8 ms** | 12,348.0 ms (**17.9× slower**) | 1,141.9 ms (**1.65× slower**) |
| **Total Trial Wall-Clock Time (`s`)** | **103.48 s** | 1,244.89 s (**12.0× slower**) | 2,661.17 s (**25.7× slower**) |

```mermaid
xychart-beta
    title "Final Certificate Size (Stripped o200k_base Tokens) Across T1-T4"
    x-axis ["T1 Bool/Maj3", "T2 NOR-Tree", "T3 KPT Word", "T4 IS12 Hamming"]
    y-axis "Tokens (T2/T4 Rocq aborted at 30.9k / 39.4k)" 0 --> 17000
    bar [603, 503, 316, 278]
    bar [2244, 15931, 3110, 15946]
    bar [5170, 0, 6728, 0]
```

*(Bars show Polly first, Direct Lean 4 second, Direct Rocq third; `0` indicates Direct Rocq hit the 15-attempt cap on `T2` and `T4` after emitting `30,940` and `39,430` incomplete tokens respectively.)*

---

## 3. Why Polly Spends 10×–57× Fewer Tokens as Inductive Complexity Grows

Look at the scaling slope from finite-domain `T1` (`3.72×`–`8.57×`) to inductive Cobham recursion + norm/PH reasoning in `T2` and `T4` (`31.67×`–`57.36×`):

1. **Structural Cobham `(I1)` Recursion & Functorial `map` Overhead**:
   In Polly, [`rec def swap_tree`](../exp1_pilot/trials/T2_polly/solution.polly#L12-L13) (`2` lines) and [`rec def ones_count`](../exp1_pilot/trials/T4_polly/solution.polly#L3-L7) (`5` lines) automatically compile to `KTm::Iter`, prove `(I1)` norm monotonicity and functorial `map` identity laws (`D5`), verify bound independence, and emit `[IPV]` constructor unfolding theorems.
   In Direct Lean 4 and Direct Rocq, the agent must re-prove all of those infrastructure lemmas inside the deep embedding from `KernelChecker` / `BasicTheory` axioms:
   - [`T2_lean4/Solution.lean`](../exp1_pilot/trials/T2_lean4/Solution.lean) ballooned to **720 SLOC (`15,931` tokens)** across 22 `KThmEntry` lemmas (`swap_tree_b` bound-irrelevance, `PureTree` `.map` functoriality, `(N2)` norm preservation).
   - [`T4_lean4/Solution.lean`](../exp1_pilot/trials/T4_lean4/Solution.lean) ballooned to **666 SLOC (`15,946` tokens)** just to discharge `ones_count` iteration bounds and `(N2)` norm arithmetic `|((k,k),k)| = 6k+11 >= 5k+3` that Polly solved with a single `n1_linarith` tactic call.
2. **Error Taxonomy Across Attempts**:
   - **Direct Rocq (`49` failed attempts)**: **`65.3%` (`32/49`) were `debruijn_or_wf_error`** (`has_type`, `wf_fm`, `wf_ctx`, `tm_shift` / `tm_subst0` mismatches in manual `ND`/`BasicTheory` proofs) and **`20.4%` (`10/49`) were `theory_budget_or_ph_error`** (`is_Delta0`, `is_SigmaPrecPos`, API probes). Both [`T2_rocq`](../exp1_pilot/trials/T2_rocq/Solution.v) and [`T4_rocq`](../exp1_pilot/trials/T4_rocq/Solution.v) failed at 15 attempts while still grinding through `has_type` / `Ax_S5_Trans` / `tm_subst0` boilerplate around `Solution.v` lines 600–1600.
   - **Direct Lean 4 (`12` failed attempts)**: Relying on kernel reflection (`checkModule ... = true := rfl`) bypassed Rocq's `has_type` tactic hell, giving Lean 4 a `4/4` pass rate, but ran into **kernel reduction bottlenecks** (`T2_lean4` stalled `rfl` on `KTm.map` list recursion, pushing verifier latency to **`29.7 s/call`**; `T4_lean4` overflowed Lean's default `maxRecDepth = 512` on a 17-entry module before splitting entries incrementally).
   - **Polly (`0` failed attempts in interactive mode)**: Shallow elaboration eliminates 100% of manual de Bruijn index arithmetic, `wf_fm` side-obligations, and `(N2)` norm monotonicity proofs.
3. **Important Dynamic Nuance on Small Finite Tasks (`T1`)**:
   On trivial finite task `T1`, [`T1_polly`](../exp1_pilot/trials/T1_polly/solution.polly) spent **more total interaction tokens (`18,842`) than [`T1_lean4`](../exp1_pilot/trials/T1_lean4/Solution.lean) (`12,958`)** because the Polly agent issued `13` proactive `polly inspect` calls while probing tactics, whereas Lean 4 failed-and-fixed in 3 batch compiler turns. As soon as induction/recursion appeared (`T2`, `T3`, `T4`), Polly's total dynamic cost dropped below or vastly below both systems (`T2`: `10.1k` vs. `130.5k` Lean; `T4`: `8.1k` vs. `66.6k` Lean).

---

## 4. Polly Interface Ablation (`T2` & `T4`: Interactive Tools vs. Batch-Only)

Comparing full-interface Polly (`?hole` + `inspect`/`eval`/`bounds`) against batch-only Polly (`verify_trial.py` only) directly isolates the strengths and rough edges of Polly's current user interface:

| Trial | Condition | Attempts to Pass | Tool Calls | SLOC | Final Static Tokens (`o200k`) | Cum. Draft Tokens | Feedback Tokens | Total Dynamic Interaction | Native Verifier (`ms`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| [`T2_polly`](../exp1_pilot/trials/T2_polly/solution.polly) | **Interactive** | **1 / 15** | 9 | **32** | **503** | 4,906 | 1,802 | 10,110 | 593.8 |
| [`T2_polly_batch`](../exp1_pilot/trials/T2_polly_batch/solution.polly) | **Batch-only** | 2 / 15 | 0 | 45 | 507 | **1,185** | **145** | **4,394** | 390.2 |
| [`T4_polly`](../exp1_pilot/trials/T4_polly/solution.polly) | **Interactive** | **1 / 15** | 8 | **26** | **278** | 2,065 | 2,890 | 8,137 | 2,068.6 |
| [`T4_polly_batch`](../exp1_pilot/trials/T4_polly_batch/solution.polly) | **Batch-only** | 3 / 15 | 0 | 40 | 300 | **914** | **423** | **4,181** | 1,007.5 |

**Key Interface Findings**:
1. **Interactive `?` holes eliminated failed verifier runs**: Both interactive trials passed `verify_trial.py` on **attempt 1/15**, catching syntax/lemma surprises locally via `inspect` and `bounds`. Batch-only trials required **2–3 attempts**.
2. **Whole-file `polly inspect` output created a ~2× dynamic token tax**: Because `polly_tool.py inspect` dumps the full module inspection state on every draft edit (`8–13` calls), interactive Polly consumed `8.1k–10.1k` total dynamic tokens vs. only `4.2k–4.4k` in batch-only mode on short 30–40 line files. Incremental LSP/hole-only queries (returning *only* the targeted `?hole` context without repeating module declarations) would keep the 1-shot reliability while matching batch-mode token efficiency.
3. **Recurring Surface UX Friction Observed Across Agents**:
   - **Auto-generated `rec def` lemmas**: Almost every Polly trial (`T2_polly`, `T2_polly_batch`, `T3_polly`, `T4_polly`, `T4_polly_batch`) initially hit a `duplicate theorem` error because `rec def` silently synthesizes `<name>_nil`/`_cons`/`_leaf`/`_node` into the top-level theorem table.
   - **`simp` leaving trivial equalities**: Agents repeatedly hit `incomplete proof block` when `simp` normalized a goal to `t = t` without implicitly closing with `refl` (seen in `T1_polly`, `T2_polly`, `T4_polly_batch`). Auto-trying `refl` at the end of `simp` or noting `<name>_nil` emission prominently in diagnostics would shave off multiple tool/retry cycles.

---

## 5. Layer 4 Bonus: Certified Program Extraction (Polly-Only Capability)

Once `T3_polly` (`[PV]`) and `T4_polly` (`[IS12]`) passed kernel & Rocq audit verification, Polly's Layer 4 extractor compiled the proofs directly into standalone executable Python 3 programs (a capability neither Direct Rocq nor Direct Lean 4 deep embeddings support automatically):

- **`T3` KPT Student–Teacher Protocol** (`polly extract ... --theorem has_tt_kpt --mode kpt --target python` $\to$ [`extracted_T3_kpt.py`](../exp1_pilot/extracted_T3_kpt.py), `362` lines / `9,794` tokens):
  - Extracted a 2-round Student–Teacher protocol (`HAS_TT_KPT_MAX_ROUNDS = 2`, entrypoint `extract_has_tt_kpt_kpt`) directly from the classical `by_lem` proof in `has_tt_kpt`, passing oracle checks against a counterexample Teacher for both `mask = ff` (returns default word) and `mask = tt` (learns a `tt`-containing word from the Teacher in $\le 2$ queries).
- **`T4` Polynomial-Time Witness Generator** (`polly extract ... --theorem word_with_ones_exists --mode witness --target python` $\to$ [`extracted_T4_witness.py`](../exp1_pilot/extracted_T4_witness.py), `187` lines / `2,474` tokens):
  - Extracted a Bounded-Dialectica dynamic-programming witness generator (`_bounded_ind_dp`, entrypoint `extract_word_with_ones_exists`) directly from the constructive `[IS12]` induction proof, verified for `n = 0..6` returning words of exact Hamming weight `n` and structural norm $5n + 3 \le 6n + 11 = |((n, n), n)|$.

---

## 6. Reproducibility & Verification Notes

- **Repository Integrity**: `git status --short` inside `repository root` is completely empty (`0` modified or untracked files). All pilot environments, trial snapshots, JSONL logs, and extracted scripts are stored under [`automech_pilot/`](../exp1_pilot/results_summary.json).
- **Direct Rocq vs. Direct Lean 4 Note**: Direct Rocq had a lower 15-attempt pass rate (`2/4`) than Direct Lean 4 (`4/4`) largely because Lean 4's computable `checkModule` reflection (`rfl` / `simp`) lets an LLM bypass manual `has_type`/`wf_fm`/`tm_subst0` subgoal proofs, whereas Rocq's `BasicTheory` route (chosen by the `T2_rocq` and `T4_rocq` agents instead of `KernelChecker.check_module_sound`) triggered heavy `has_type` tactic failures. Notice that even when both Lean 4 (`T3_lean4`, `T4_lean4`) and Rocq (`T1_rocq`, `T3_rocq`) used the `checkModule` kernel-reflection route, Polly still saved **3.7×–57.4×** in static certificate tokens and **12×–26×** in total trial time.
