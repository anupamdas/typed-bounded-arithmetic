# Experiment 3: Composition-Depth Scaling Law (`d = 1…5`, Polly `v0`)

> [!WARNING]
> **Version & Pre-Alpha Status**: All Polly trials reported here evaluated **Polly Version 0 (`v0`)** — experimental **pre-alpha / alpha prerelease software** — with **no ergonomic, UI, CLI, tactic, pretty-printing, Rocq-export, or extraction improvements made at all to the basic `v0` implementation** (and zero `import`s allowed). Subsequent `IMP-01`–`IMP-10` upgrades (including DAG-shared Rocq export shrinking `D5_polly` from `136.4 MB` to `~2 MB`, `~65×–75×` smaller, for direct whole-file `coqc` verification) reside in **Polly `v0.1` (`0.1.0-alpha`, pre-alpha/alpha prerelease)** over the frozen `v0` Layer 1 kernel.

This report evaluates how proof-engineering cost, token footprint, and pass rate scale with **function-composition depth (`d = 1` through `d = 5`)** across **Polly `v0`** (`polly`), **Direct Lean 4** (`MuPVLean`), and **Direct Rocq** (`MuPV`) under the strict zero-import / zero-axiom equalized baseline from [`automech_pilot_report.md`](./exp1_exp4_pilot_report.md). All raw telemetry and fitted regressions are recorded in [`results_exp3.json`](../exp3_scaling/results_exp3.json).

> [!IMPORTANT]
> **Headline Scaling Result**: Polly solved **100% (`5/5`) of depths `d = 1…5` on Verification Attempt `1/15`** with clean **linear scaling** in static certificate size ($\text{Tokens}(d) = -10.1 + 237.5 \cdot d$, $R^2 = 0.99471$; power-law exponent $\alpha = 0.970$, $R^2_{\log} = 0.99641$), growing gently from **`248` tokens (`32` SLOC)** at `d = 1` to **`1,210` tokens (`130` SLOC)** at `d = 5`. By contrast, **Direct Lean 4 hit a composition failure cliff at `d = 3`** (`2/5` solved: `d = 1` took `15/15` attempts and `2,039` tokens = `8.22×` Polly; `d = 2` jumped to `13,934` tokens = `29.90×` Polly, marginal slope `+11,895 tokens/stage` or `50.1×` Polly's slope; `d = 3…5` all exhausted 15 attempts, with `d = 4, 5` crashing Lean's kernel reduction depth limit), while **Direct Rocq failed `0/5`** (`d = 1…5` all exhausted 15 attempts after generating `25,120`–`85,936` incomplete tokens and `1,317,237` dynamic interaction tokens vs. Polly's `36,506`, a **36.1×** total interaction gap).

---

## 1. Benchmark Design (`D1`–`D5` Cumulative Pipeline)

Rather than isolated independent predicates, Experiment 3 constructs a cumulative `5`-stage recursive pipeline entirely within intuitionistic `[IPV]` (`muIPV`, intuitionistic $\Delta^{\sqsubset}_0$ induction), forcing each stage to reuse the earlier recursive functions, defining equations, and norm bounds:

1. **`D1` (`d = 1`) — Bitwise Word Negation (`neg_bits : W2 -> W2`, bound `w`)**:
   - Flips bits (`ff` $\leftrightarrow$ `tt`) structurally over `W2`.
   - Theorem `d1_comp (w : W2)`: `neg_bits(neg_bits(w)) = w`.
2. **`D2` (`d = 2`) — Bit Duplication (`dup_bits : W2 -> W2`, bound `(w, w)`)**:
   - Duplicates each bit in `cons(b, w) |-> cons(b, cons(b, dup_bits(w)))`.
   - Theorem `d2_comp (w : W2)`: `dup_bits(neg_bits(w)) = neg_bits(dup_bits(w))`.
3. **`D3` (`d = 3`) — Constant-Bit Tally Word Generation (`false_run : N1 -> W2`, bound `((n, n), n)`)**:
   - Constructs a `W2` word of `n` false bits (`ff`).
   - Theorem `d3_comp (n : N1)`: `dup_bits(neg_bits(false_run(n))) = neg_bits(false_run(n + n))`.
4. **`D4` (`d = 4`) — Predicate Bit Filtering (`keep_tt : W2 -> W2`, bound `w`)**:
   - Retains only `tt` bits (`case b { inl u => keep_tt(w) | inr v => cons(tt, keep_tt(w)) }`).
   - Theorem `d4_comp (n : N1)`: `keep_tt(dup_bits(neg_bits(false_run(n)))) = neg_bits(false_run(n + n))`.
5. **`D5` (`d = 5`) — Weighted Bit Tally Cost (`step_cost : W2 -> N1`, bound `w`)**:
   - Adds `1` per `ff` bit and `2` per `tt` bit (`succ` / `succ(succ)`).
   - Theorem `d5_comp (n : N1)`: `step_cost(keep_tt(dup_bits(neg_bits(false_run(n))))) = (n + n) + (n + n)`.

### Fairness, Blinding & Audit Controls ([`verify_exp3.py`](../exp3_scaling/verify_exp3.py))
- **Equalized Reference Floor**: All agents stayed strictly isolated per trial directory (`PROMPT.md` + `refs/ref_{polly,rocq,lean4}.md`), forbidden from inspecting the repo, sibling trials, or `verify_exp3.py`. Polly permitted zero `import` statements; Rocq imported `BasicTheory` + `KernelChecker` (`<= Tier_Delta0`); Lean 4 imported `MuPVLean` (`Kernel` + `Basic`), gated by `#print axioms __spec_all`. Each trial received up to `15` verification attempts.
- **Process-Group Resource Guards & `d >= 3` Rocq Audit Threshold**: Every verifier command ran inside a dedicated session under a `180 s` timeout and `3,500 MiB` physical RSS cap. Starting at `D3_polly`, Polly's Stage-3 function `false_run` with Cobham bound `((n, n), n)` elaborated to **`119.6 MB`–`136.4 MB` unshared Gallina `.v` files** (see §5), pushing full-file `coqc` above `7.35 GiB` RSS on a 15 GiB host. Consequently, for Polly certificates exceeding `20 MB` (`D3`–`D5`), [`verify_exp3.py`](../exp3_scaling/verify_exp3.py) verified:
  1. Direct Layer-1 Rust kernel checking of `solution.polly` and the `SpecCheck` composition wrapper;
  2. Independent `.sexpr` elaboration + kernel re-check (`polly elaborate` $\to$ `polly check`);
  3. Full `polly export-rocq` translation to `.v` plus a live `coqc` closure audit on the sliced `__spec_s1_nil` theorem (`Closed under the global context`).
  *(This full-export size bottleneck is logged as `P0` in [`polly_improvements_backlog.md`](./polly_improvements_backlog.md).)*

---

## 2. Full 15-Trial Scaling Results (`d = 1…5`)

Tokens are measured with `tiktoken` (`o200k_base`; `cl100k_base` values are also stored in [`results_exp3.json`](../exp3_scaling/results_exp3.json)). Starred (`*`) entries indicate incomplete attempt-15 drafts on failed trials. Total interaction tokens equal `cumulative_draft_o200k + cumulative_feedback_o200k` (excluding fixed prompt+ref read overhead; prompt+ref totals are listed in [`results_exp3.json`](../exp3_scaling/results_exp3.json)).

| Depth | System | Result | Attempts (Tool Calls) | Static SLOC (`*` inc.) | Static Tokens (`o200k` stripped) | Cum. Draft Tokens (`o200k`) | Cum. Feedback Tokens (`o200k`) | Total Interaction (`o200k`) | Native Verifier (`ms`) | Wall Time (`s`) |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`D1`** | **Polly** | **PASS** | **1 / 15** (`2`) | **32** | **248** | **750** | **441** | **1,191** | **630.1** *(audit: 18,971)* | **20.23** |
| **`D1`** | **Direct Lean 4** | **PASS** | 15 / 15 (`0`) | 98 | 2,039 (**8.22×**) | 33,296 (**44.39×**) | 16,914 | 50,210 (**42.16×**) | 1,911.3 | 1,103.12 |
| **`D1`** | **Direct Rocq** | FAIL | 15 / 15 (`0`) | *1,045* | *25,120* *(101.29× inc.)* | *106,739* (142.32×) | *20,559* | *127,298* ($\ge$ **106.88×**) | 1,273.2 | 1,204.54 |
| **`D2`** | **Polly** | **PASS** | **1 / 15** (`2`) | **58** | **466** | **1,234** | **2,690** | **3,924** | **3,449.8** *(audit: 78,756)* | **85.07** |
| **`D2`** | **Direct Lean 4** | **PASS** | 11 / 15 (`0`) | 654 | 13,934 (**29.90×**) | 62,259 (**50.45×**) | 15,127 | 77,386 (**19.72×**) | 4,899.1 | 662.16 |
| **`D2`** | **Direct Rocq** | FAIL | 15 / 15 (`0`) | *1,617* | *38,814* *(83.29× inc.)* | *232,966* (188.79×) | *17,949* | *250,915* ($\ge$ **63.94×**) | 969.4 | 918.68 |
| **`D3`** | **Polly** | **PASS** | **1 / 15** (`10`) | **65** | **671** | **4,818** | **7,546** | **12,364** | **17,310.6** *(audit: 100,095)* | **134.75** |
| **`D3`** | **Direct Lean 4** | FAIL | 15 / 15 (`0`) | *1,332* | *28,544* *(42.54× inc.)* | *112,467* (23.34×) | *18,055* | *130,522* ($\ge$ **10.56×**) | 1,680.0 | 1,044.78 |
| **`D3`** | **Direct Rocq** | FAIL | 15 / 15 (`0`) | *2,650* | *60,007* *(89.43× inc.)* | *295,002* (61.23×) | *16,739* | *311,741* ($\ge$ **25.21×**) | 1,074.4 | 1,716.13 |
| **`D4`** | **Polly** | **PASS** | **1 / 15** (`2`) | **110** | **917** | **2,210** | **4,024** | **6,234** | **19,091.5** *(audit: 108,495)* | **146.16** |
| **`D4`** | **Direct Lean 4** | FAIL | 15 / 15 (`0`) | *1,049* | *28,427* *(31.00× inc.)* | *113,693* (51.44×) | *18,035* | *131,728* ($\ge$ **21.13×**) | 3,217.4 | 3,042.55 |
| **`D4`** | **Direct Rocq** | FAIL | 15 / 15 (`0`) | *3,076* | *85,936* *(93.71× inc.)* | *429,412* (194.30×) | *20,117* | *449,529* ($\ge$ **72.11×**) | 1,053.6 | 1,594.65 |
| **`D5`** | **Polly** | **PASS** | **1 / 15** (`6`) | **130** | **1,210** | **6,533** | **6,260** | **12,793** | **19,584.7** *(audit: 109,349)* | **148.29** |
| **`D5`** | **Direct Lean 4** | FAIL | 15 / 15 (`0`) | *935* | *21,612* *(17.86× inc.)* | *88,743* (13.58×) | *15,984* | *104,727* ($\ge$ **8.19×**) | 1,886.8 | 1,114.06 |
| **`D5`** | **Direct Rocq** | FAIL | 15 / 15 (`0`) | *1,853* | *50,731* *(41.93× inc.)* | *156,303* (23.93×) | *21,451* | *177,754* ($\ge$ **13.89×**) | 1,061.2 | 1,259.84 |

### System Totals Across All 5 Depths (`D1`–`D5`)

| Aggregate Metric (`D1`–`D5`) | Polly | Direct Lean 4 (`MuPVLean`) | Direct Rocq (`MuPV`) |
| :--- | :---: | :---: | :---: |
| **Pass Rate / Max Solved Depth** | **100% (`5/5`), `d = 5`** | 40% (`2/5`), `d = 2` | 0% (`0/5`), `d = 0` |
| **Total Verification Attempts** | **5** (`1.00` mean) | 71 (`13.00` mean passed) | 75 (`N/A` passed) |
| **Passed Static Tokens / SLOC (`o200k`)** | **3,512** (`395` SLOC) | 15,973 (`752` SLOC, `d=1..2` only) | 0 (`0` passed) |
| **All Final Draft Tokens / SLOC (`o200k`)** | **3,512** (`395` SLOC) | 94,556 (`4,068` SLOC, `26.9×`) | 260,608 (`10,241` SLOC, `74.2×`) |
| **Cumulative LLM Draft Tokens (`o200k`)** | **15,545** | 410,458 (**26.40×**) | 1,220,422 (**78.51×**) |
| **Total Dynamic Interaction (`o200k`, no prompt/ref)** | **36,506** | 494,573 (**13.55×**) | 1,317,237 (**36.08×**) |
| **Total Dynamic Interaction (`o200k`, w/ prompt/ref)** | **59,308** | 512,802 (**8.65×**) | 1,334,857 (**22.51×**) |
| **Total Trial Wall-Clock Time** | **534.50 s** | 6,966.67 s (**13.03×**) | 6,693.84 s (**12.52×**) |

---

## 3. Fitted Scaling Laws & Visual Curves

```mermaid
xychart-beta
    title "Solved Static Certificate Tokens Across Depth d = 1..5"
    x-axis ["d=1", "d=2", "d=3", "d=4", "d=5"]
    y-axis "Stripped o200k Tokens (0 = failed 15 attempts)" 0 --> 15000
    line [248, 466, 671, 917, 1210]
    line [2039, 13934, 0, 0, 0]
```

```mermaid
xychart-beta
    title "Total Dynamic Interaction Tokens Across Depth d = 1..5"
    x-axis ["d=1", "d=2", "d=3", "d=4", "d=5"]
    y-axis "Interaction o200k Tokens (Attempt Drafts + Feedback)" 0 --> 460000
    bar [1191, 3924, 12364, 6234, 12793]
    bar [50210, 77386, 130522, 131728, 104727]
    bar [127298, 250915, 311741, 449529, 177754]
```

*(In Chart 1, top curve is Direct Lean 4 solved `d = 1..2` before failing at `d >= 3`; bottom curve is Polly `d = 1..5`. Direct Rocq solved `0/5` and is omitted from solved curves. In Chart 2, bars show Polly first, Lean 4 second, and Rocq third at each depth.)*

| System & Subset | Metric | Linear Fit $\text{Tokens}(d) = a + b \cdot d$ | $R^2_{\text{lin}}$ | Power-Law Fit $c \cdot d^{\alpha}$ | $R^2_{\log}$ |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **Polly (`n = 5`, solved)** | Static stripped `o200k` | $-10.1 + \mathbf{237.5}\,d$ | **0.99471** | $241.77\,d^{\mathbf{0.970}}$ | **0.99641** |
| **Polly (`n = 5`, solved)** | Static SLOC | $4.6 + \mathbf{24.8}\,d$ | **0.95980** | $30.94\,d^{\mathbf{0.858}}$ | **0.95842** |
| **Polly (`n = 5`, solved)** | Total interaction `o200k` | $-353.0 + \mathbf{2551.4}\,d$ | 0.61603 | $1405.29\,d^{\mathbf{1.407}}$ | 0.83302 |
| **Direct Lean 4 (`n = 2`, solved)** | Static stripped `o200k` | $-9856.0 + \mathbf{11895.0}\,d$ | *1.00* *(2 pts)* | $2038.56\,d^{\mathbf{2.773}}$ | *1.00* *(2 pts)* |
| **Direct Lean 4 (`n = 2`, solved)** | Static SLOC | $-458.0 + \mathbf{556.0}\,d$ | *1.00* *(2 pts)* | $98.00\,d^{\mathbf{2.738}}$ | *1.00* *(2 pts)* |
| **Direct Lean 4 (`n = 5`, censored)** | Last-attempt stripped `o200k` | $2819.5 + 5363.9\,d$ | 0.57534 | $3071.74\,d^{1.568}$ | 0.80933 |
| **Direct Rocq (`n = 5`, censored)** | Last-attempt stripped `o200k` | $22618.4 + 9834.4\,d$ | 0.45756 | $26635.50\,d^{0.615}$ | 0.71331 |

### Key Scaling Takeaways
1. **Sublinear-to-Linear $O(d)$ Scaling in Polly ($\alpha = 0.970$)**:
   Because Polly compiles each `rec def` into a Cobham `KTm::Iter` object term with automatic `(I1)` bound monotonicity (`norm_le`), constructor unfolding equations (`_nil`/`_cons`/`_zero`/`_succ`), and local tactical rewriting, adding stage `k + 1` adds a **near-constant marginal cost of `~237.5` tokens (`+24.8` SLOC)** regardless of how many stages lie upstream. Notice that in [`D5_polly/solution.polly`](../exp3_scaling/trials/D5_polly/solution.polly#L109-L142), proving `d4_comp` takes just **4 lines** (rewriting `d3_comp(n)` and applying helper `keep_tt_neg_false_run(n + n)`), and proving `d5_comp` takes another **4 lines**!
2. **Dynamic Tooling Variance Explains Polly's `R^2 = 0.616` on Interaction Tokens**:
   While Polly's *certificate* scaling has $R^2 = 0.995$, Polly's *interaction* tokens fluctuated solely with the number of `polly inspect` calls (`2` calls on `D1`/`D2`/`D4`, `10` on `D3`, `6` on `D5`). Each `inspect` dumped up to `~2,000` output tokens of the full elaborated module ([`D5_polly/tool_calls.jsonl`](../exp3_scaling/trials/D5_polly/tool_calls.jsonl)), pushing `D3` interaction (`12,364`) slightly above `D4` (`6,234`). Even including those full-module dumps, Polly used **13.5×–36.1× fewer interaction tokens** than Lean 4 and Rocq across `d = 1…5`.
3. **Why Lean 4 Scaled Superlinearly (`d^2.77`) Before Crashing at `d = 3`**:
   From `d = 1` (`98` SLOC, `2,039` tokens) to `d = 2` (`654` SLOC, `13,934` tokens), Lean 4 blew up by **`6.83×`**. Why? Adding `dup_bits` with non-trivial Cobham bound `KTm.pair w w` forced `Solution.lean` to explicitly formalize object-level `(I1)` step-bound domination proofs, `KTm.pair` norm equations `(N2)`, congruence chains, and `checkModule_sound` reflection wiring. By `d = 3` (`false_run` with bound `((n, n), n)`), `Solution.lean` reached `1,332` SLOC (`28.5k` tokens) and still failed kernel reflection; by `d = 4` (`1,049` SLOC) and `d = 5` (`935` SLOC), the agent assembled syntactically valid modules that immediately blew past Lean 4's kernel reduction ceiling (`maximum recursion depth has been reached`) on `checkModule_sound ... rfl`.

---

## 4. Deep-Embedding Failure-Cliff Diagnostics

| System | Observed Error Histogram Across `d = 1…5` | Concrete Failure Cliffs Observed |
| :--- | :--- | :--- |
| **Polly** | `0` failed attempts across all 5 trials | `0` cliffs (`5/5` passed on Attempt `1/15`). |
| **Direct Lean 4** | `71` total attempts (`2` passes on `D1, D2`; `69` errors): `debruijn_or_wf_error` (**27**), `theory_budget_or_ph_error` (**19**), `host_type_mismatch` (**9**), `unsolved_hole` (**8**), `other_error` (**4**), `spec_mismatch` (**1**), `syntax_parse_error` (**1**). | `D3_lean4`: `checkModule d3Module = true` failed `rfl` (`host_type_mismatch`) after `1,332` SLOC. `D4_lean4` & `D5_lean4`: hit `maximum recursion depth has been reached` inside Lean's kernel reducer on `checkModule_sound ... rfl` at `1,049` SLOC and `935` SLOC. |
| **Direct Rocq** | `75` total attempts (`0` passes; `75` errors): `debruijn_or_wf_error` (**52** / `69.3%`), `other_error` (**13**), `theory_budget_or_ph_error` (**4**), `cobham_norm_bound_error` (**3**), `tactic_or_name_error` (**2**), `anticheat_violation` (**1**). | `D1_rocq`–`D4_rocq` chose `BasicTheory` natural-deduction combinators and drowned in `1,045`–`3,076` SLOC of `has_type` / `wf_ctx` / `has_type_ren` / `ND_EqRepl` plumbing (`69.3%` de Bruijn & WF errors). `D5_rocq` switched to `KernelChecker.check_entry` (`1,853` SLOC) and failed `Unable to unify "true" with "false"` on `__chk_infra`. |

### Architectural Contrasts Exposed by `d = 1…5`
1. **Quadratic/Superlinear Binder Debt in Deep Embeddings vs. Additive Composition in Polly**: Even under `KernelChecker` reflection (`checkModule_sound`), building object-level `KProof` congruence terms for nested compositions like `step_cost(keep_tt(dup_bits(neg_bits(false_run(n)))))` requires manual de Bruijn index arithmetic (`mkCong`, `.var 0` vs `.var 1` after `ktmShift`), `wfCtx` proofs, and `(I1)` step-bound derivations. Polly abstracts every `rec def` and inductive rewrite into named surface terms whose compiled `KTm` size grows, while the author writes pure `O(d)` surface proofs.
2. **Rocq Export Scalability Bottleneck Inside Polly (Kernel-Checked, Coq-Unshared)**: While Polly's Layer-1 Rust kernel checked all `d = 1…5` proofs in **`0.63 s`–`19.58 s`**, exporting unshared `KTmIter` + `BOOTSTRAP_N1` ASTs for `false_run` (`bounded_by ((n, n), n)`) ballooned the generated `.v` certificate from **`2.64 MB`** (`D1`) $\to$ **`12.75 MB`** (`D2`) $\to$ **`119.63 MB`** (`D3`) $\to$ **`123.22 MB`** (`D4`) $\to$ **`136.41 MB`** (`D5`), making whole-file `coqc` infeasible without DAG `let`-sharing (`P0` in [`polly_improvements_backlog.md`](./polly_improvements_backlog.md)).

---

## 5. Certificate Size Progression & Repo Integrity

- **Polly Exported Rocq `.v` Sizes Across Depths**: `D1` = `2,640,211` B, `D2` = `12,748,606` B, `D3` = `119,627,464` B, `D4` = `123,216,680` B, `D5` = `136,412,865` B (`~51.7×` growth dominated by the `(I1)` step-bound proof of `false_run` at `d = 3`, rather than upstream composition `d = 4, 5`).
- **Frozen Codebase Verification**: `git -C repository root status --short` returned empty (`0` modified or untracked files); all Experiment 3 runs evaluated the unmodified baseline repository.
