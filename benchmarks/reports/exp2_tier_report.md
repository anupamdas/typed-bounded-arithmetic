# Experiment 2: Stratified 4-Tier Bounded Arithmetic & Proof-Complexity Benchmark (Polly `v0`)

> [!WARNING]
> **Version & Pre-Alpha Status**: All Polly trials reported here evaluated **Polly Version 0 (`v0`)** — experimental **pre-alpha / alpha prerelease software** — with **no ergonomic, UI, CLI, tactic, pretty-printing, Rocq-export, or extraction improvements made at all to the basic `v0` implementation** (and zero `import`s allowed). Subsequent `IMP-01`–`IMP-10` upgrades reside in **Polly `v0.1` (`0.1.0-alpha`, pre-alpha/alpha prerelease)** over the frozen `v0` Layer 1 kernel.

This report evaluates automechanization efficiency across **four bounded-arithmetic proof-complexity tiers** (`Tier 1`: `[IPV]` finite algebra; `Tier 2`: `[IPV]` multi-sorted Cobham recursion; `Tier 3`: `[PV]` KPT Student–Teacher protocols; `Tier 4`: `[IS12]` / `[S12]` bounded $\Sigma^{\prec}_1$ witnessing) across **Polly `v0`** (`polly`), **Direct Lean 4** (`MuPVLean`), and **Direct Rocq** (`MuPV`) under the strict zero-import / zero-axiom equalized baseline from [`automech_pilot_report.md`](./exp1_exp4_pilot_report.md). All 36 trial logs and aggregations are recorded in [`results_exp2.json`](../exp2_stratified/results_exp2.json) and Layer-4 extraction oracle telemetry in [`extraction_results_exp2.json`](../exp2_stratified/extraction_results_exp2.json).

> [!IMPORTANT]
> **Headline Benchmark Result (36 Blinded Trials)**:
> - **Polly achieved a `100.0%` pass rate (`12/12`), passing ALL `12/12` on Verification Attempt `1/15`** (including live whole-module `coqc` closure audits up to `20.97 MB`), spending **`4,938` static stripped `o200k` tokens** (`444` SLOC, mean `411.5` tokens/task), **`48,395` total interaction tokens** (drafts + tool/verifier feedback), and **`435.5 s`** (`7.3 min`) cumulative wall-clock time.
> - **Direct Lean 4 achieved `100.0%` (`12/12`) via kernel reflection, with `0/12` first-shot passes** (mean **`9.58` attempts**), requiring **`98,857` static stripped `o200k` tokens** (**`20.02×`** overall sum; median **`25.91×`** per task), **`582,216` total interaction tokens** (**`12.03×`** sum; median **`15.21×`**), and **`5,642.3 s`** (`1.57 hr`, **`12.96×`**) wall-clock time.
> - **Direct Rocq passed only `33.3%` (`4/12`)** (`0/12` first-shot; `0/3` on Tier 4; mean `13.08` attempts), spending **`12.06×`** static tokens on the 4 easier tasks it solved (`S1_1`, `S1_2`, `S2_3`, `S3_3`), and accumulating **`253,557` final-draft tokens** ($\ge$ **`51.35×`** censored) and **`1,272,725` interaction tokens** ($\ge$ **`26.30×`** censored) across **`10,397.6 s`** (`2.89 hr`, **`23.88×`**).

---

## 1. Benchmark Architecture, Tasks & Controls

### 1.1 Stratified 12-Task Suite (`S1_1`–`S4_3`)

Three unseen tasks were authored in each of the four proof-complexity strata (checked against `prover/stdlib/`, `prover/examples/`, and `rocq/theories/` for zero symbol overlap):

| Tier | Theory / Budget | Task | Target Specification Summary |
| :---: | :--- | :--- | :--- |
| **Tier 1** | `[IPV]` (`muIPV`) | **`S1_1`** | 2-to-1 boolean multiplexer `mux2 (sel x y : Two)` (`ff`, `tt`, idempotence, negated selector, `bnot` distribution) |
| **Tier 1** | `[IPV]` (`muIPV`) | **`S1_2`** | 1-bit full adder `fa_sum`, `fa_carry (a b cin : Two)` (`zero_cin`, `all_tt`, `ab` commutativity, `self_carry`, De Morgan inversion) |
| **Tier 1** | `[IPV]` (`muIPV`) | **`S1_3`** | Conditional pair swap `cond_swap (flag : Two) (p : N1 * N1)` (`ff`, `tt`, involutivity on general `p`, `fst` substructure, norm invariance) |
| **Tier 2** | `[IPV]` (`muIPV`) | **`S2_1`** | Binary-word `W2` Cobham recursion `word_parity` & `mask_bits` (`nil`/`cons` equations + `word_parity_mask`) |
| **Tier 2** | `[IPV]` (`muIPV`) | **`S2_2`** | `PureTree` Cobham recursion `prune_right` (`bounded_by (t, t)`) & `left_depth` (`prune_right_idem`, `left_depth_prune`) |
| **Tier 2** | `[IPV]` (`muIPV`) | **`S2_3`** | Tally `N1` Cobham recursion `rep_add (c n : N1)` (`bounded_by (n * c) + n`, `rep_add_eq_mul`, `rep_add_hom`) |
| **Tier 3** | `[IPV]` + `[PV]` | **`S3_1`** | `W2` zero count `zero_count (w : W2)` + classical KPT protocol `exists y, forall z, zero_count(z) = target -> zero_count(y) = target` |
| **Tier 3** | `[IPV]` + `[PV]` | **`S3_2`** | `PureTree` `right_height` + classical KPT protocol `exists y, forall z, right_height(z) = succ(target) -> right_height(y) = succ(target)` |
| **Tier 3** | `[IPV]` + `[PV]` | **`S3_3`** | Quadratic `poly_f (x : N1) := (x * x) + x` + classical KPT protocol `exists y, forall z, poly_f(z) = c -> poly_f(y) = c` |
| **Tier 4** | `[IPV]` + `[IS12]` | **`S4_1`** | `triple (q : N1)` + constructive $\Sigma^{\prec,+}_1$ witnessing `div3_exists (n : N1)` (`exists q <=_norm n, n = 3q \/ 3q+1 \/ 3q+2`) |
| **Tier 4** | `[IPV]` + `[IS12]` | **`S4_2`** | `PureTree` `spine_len` + constructive $\Sigma^{\prec,+}_1$ witnessing `tree_with_spine_exists (n : N1)` (`exists t <=_norm (n+n)+n, spine_len(t) = n`) |
| **Tier 4** | `[IPV]` + `[S12]` | **`S4_3`** | Bounded integer square root (`[IPV] zero_sq_le` + `[S12]` `isqrt_exists (n : N1)`: `exists r <=_norm n, r*r <= n /\ ~(succ(r)*succ(r) <= n)`) |

### 1.2 Blinding, Equalized Floor & Infrastructure Pinning Note

- **Isolation**: Every subagent read only its own `PROMPT.md` and [`refs/`](../exp2_stratified/refs/ref_polly.md) card (`ref_polly.md`, `ref_lean4.md`, or `ref_rocq.md`), capped at `15` verification attempts via [`verify_exp2.py`](../exp2_stratified/verify_exp2.py) (`240 s` timeout, `3,500 MiB` RSS cap). Polly allowed **zero `import` statements**; Direct Rocq forbade `Delta0Decidability`, `ExamplesFP`, `Witnessing`, `BoundedHierarchy`, etc.; Direct Lean 4 forbade `sorry`/`axiom`/`native_decide`/`ofReduceBool` and checked `#print axioms __spec_all`.
- **Whole-Module `coqc` Audits on Polly**: Raising `FULL_COQC_MAX_BYTES` to `25 MB` meant **all `12/12` Polly solutions** (`14,985 B` to `20,971,867 B`) passed Layer-1 Rust kernel checking, `.sexpr` roundtrip elaboration, **and full un-sliced `coqc` closure checking** (`"Closed under the global context"`).
- **Lean `v4.37.0` Mid-Run Upstream Pinning Note**: During `S2_3_lean4` Attempt 8 (`13:55 UTC`), `~/.elan/bin/lean` running in `/tmp/verify_*` resolved `"stable"` online to a newly released `leanprover/lean4:v4.37.1`, breaking `import MuPVLean` with `.olean` `incompatible header` against `MuPVLean` (built on `v4.37.0`). We pinned `elan default` to `leanprover/lean4:v4.37.0`, pointed [`verify_exp2.py`](../exp2_stratified/verify_exp2.py) directly at `~/.elan/toolchains/leanprover--lean4---v4.37.0/bin/lean`, backed up the 2 header-mismatch attempts in [`attempts_pre_elan_fix.jsonl`](../exp2_stratified/trials/S2_3_lean4/attempts_pre_elan_fix.jsonl), and resumed `S2_3_lean4` cleanly at attempt 7/15 (passing on Attempt 9).
- **Clean Repository**: `git status --short` in `repository root` remained empty throughout (`0` edits to `prover/` or `rocq/`).

---

## 2. Quantitative Results Across Tiers & Tasks

### 2.1 Per-Tier Aggregated Metrics (`Tier 1`–`Tier 4` & Overall)

| Tier | System | Pass Rate | 1st-Shot Passes | Mean Attempts | Static SLOC *(passed / all-last)* | Static Stripped `o200k` *(passed / all-last)* | Total Interaction `o200k` *(no prompt/ref)* | Verifier + Audit (`s`) | Wall Time (`s`) | Lean / Polly (`static` \| `inter`) | Rocq / Polly (`static` \| `inter`) |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **T1** | **Polly** | **100% (3/3)** | **3/3** | **1.00** | **135** / 135 | **1,891** / 1,891 | **17,668** | 0.77 + 10.29 | **11.8** | — | — |
| **T1** | **Lean 4** | **100% (3/3)** | 0/3 | 4.33 | 301 / 301 | 7,621 / 7,621 | 29,415 | 71.23 + 0 | 495.9 | **4.03×** \| **1.66×** | — |
| **T1** | **Rocq** | 66.7% (2/3) | 0/3 | 10.67 | 551 / *1,131* | 10,723 / *24,792* | 166,507 | 36.51 + 0 | 1,026.2 | — | *7.03×* (`2/2`) \| $\ge$**9.42×** |
| **T2** | **Polly** | **100% (3/3)** | **3/3** | **1.00** | **97** / 97 | **1,040** / 1,040 | **7,974** | 5.35 + 189.54 | **200.5** | — | — |
| **T2** | **Lean 4** | **100% (3/3)** | 0/3 | 11.67 | 1,412 / 1,412 | 37,055 / 37,055 | 180,665 | 151.42 + 0 | 1,843.9 | **35.63×** \| **22.66×** | — |
| **T2** | **Rocq** | 33.3% (1/3) | 0/3 | 14.67 | 573 / *3,177* | 11,534 / *73,824* | 358,009 | 58.89 + 0 | 3,037.1 | — | *49.72×* (`1/1`) \| $\ge$**44.90×** |
| **T3** | **Polly** | **100% (3/3)** | **3/3** | **1.00** | **80** / 80 | **731** / 731 | **8,198** | 4.07 + 130.91 | **138.8** | — | — |
| **T3** | **Lean 4** | **100% (3/3)** | 0/3 | 9.00 | 886 / 886 | 21,191 / 21,191 | 111,530 | 49.00 + 0 | 1,176.2 | **28.99×** \| **13.60×** | — |
| **T3** | **Rocq** | 33.3% (1/3) | 0/3 | 12.00 | 121 / *2,867* | 1,844 / *68,623* | 229,463 | 38.75 + 0 | 2,473.4 | — | *7.68×* (`1/1`) \| $\ge$**27.99×** |
| **T4** | **Polly** | **100% (3/3)** | **3/3** | **1.00** | **132** / 132 | **1,276** / 1,276 | **14,555** | 2.29 + 79.72 | **84.3** | — | — |
| **T4** | **Lean 4** | **100% (3/3)** | 0/3 | 13.33 | 1,265 / 1,265 | 32,990 / 32,990 | 260,606 | 281.25 + 0 | 2,126.3 | **25.85×** \| **17.90×** | — |
| **T4** | **Rocq** | **0.0% (0/3)** | 0/3 | 15.00 | 0 / *3,790* | 0 / *86,318* | 518,746 | 45.03 + 0 | 3,860.9 | — | $\ge$*67.65×* cens. \| $\ge$**35.64×** |
| **ALL** | **Polly** | **100% (12/12)** | **12/12** | **1.00** | **444** / 444 | **4,938** / 4,938 | **48,395** | 12.48 + 410.45 | **435.5** | — | — |
| **ALL** | **Lean 4** | **100% (12/12)** | 0/12 | 9.58 | 3,864 / 3,864 | 98,857 / 98,857 | 582,216 | 552.90 + 0 | 5,642.3 | **20.02×** \| **12.03×** | — |
| **ALL** | **Rocq** | **33.3% (4/12)** | 0/12 | 13.08 | 1,245 / *10,965* | 24,101 / *253,557* | 1,272,725 | 179.17 + 0 | 10,397.6 | — | **12.06×** (`4/4`) / $\ge$**51.35×** \| $\ge$**26.30×** |

*(Also tracked in [`results_exp2.json`](../exp2_stratified/results_exp2.json): per-task median ratios for Lean 4 / Polly are **`25.91×` static** and **`15.21×` interaction**; including fixed `PROMPT.md` + `ref_*.md` reads, overall censored total interaction sums are `104,671` Polly vs. `627,193` Lean 4 (**`5.99×`**) and `1,319,006` Rocq (**`12.60×`**). `cl100k_base` totals match `o200k_base` within ~1–3%: `4,897` Polly vs. `100,143` Lean 4 vs. `24,633` passed Rocq.)*

```mermaid
xychart-beta
    title "Final Code Size (Stripped o200k Tokens) by Complexity Tier (Sum of 3 Tasks/Tier)"
    x-axis ["Tier 1 (IPV Finite)", "Tier 2 (IPV Cobham)", "Tier 3 (PV KPT)", "Tier 4 (IS12/S12 Witness)"]
    y-axis "Sum of Stripped o200k Tokens" 0 --> 40000
    bar [1891, 1040, 731, 1276]
    bar [7621, 37055, 21191, 32990]
    bar [10723, 11534, 1844, 0]
```

*(Left bars = Polly (`3/3` in all tiers), middle bars = Direct Lean 4 (`3/3` in all tiers), right bars = Direct Rocq passed-only totals: `2/3` in T1, `1/3` in T2, `1/3` in T3, `0/3` in T4 — Rocq incomplete attempt-15 drafts reached `24,792`, `73,824`, `68,623`, and `86,318` tokens.)*

### 2.2 Complete 36-Trial Breakdown (`S1_1`–`S4_3`)

| Task | Tier [Budget] | System | Result | Att (Tools) | SLOC | Static `o200k` *(last)* | Interaction `o200k` *(w/ prompt+ref)* | Verifier + Audit (`s`) | Wall (`s`) | Ratio vs. Polly (`static` \| `inter`) |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`S1_1`** | T1 `[IPV]` | **Polly** | PASS | **1** (`3`) | **35** | **374** | **2,901** *(7,601)* | 0.26 + 2.30 | **2.8** | — |
| **`S1_1`** | T1 `[IPV]` | **Lean 4** | PASS | 3 (`0`) | 86 | 1,979 | 5,743 *(9,583)* | 4.88 + 0 | 106.4 | 5.29× \| 1.98× |
| **`S1_1`** | T1 `[IPV]` | **Rocq** | PASS | 8 (`0`) | 204 | 4,035 | 18,532 *(22,488)* | 9.70 + 0 | 178.0 | 10.79× \| 6.39× |
| **`S1_2`** | T1 `[IPV]` | **Polly** | PASS | **1** (`4`) | **70** | **1,152** | 9,751 *(14,663)* | 0.26 + 5.44 | **6.0** | — |
| **`S1_2`** | T1 `[IPV]` | **Lean 4** | PASS | 3 (`0`) | 93 | 2,035 | **5,085** *(9,090)* | 55.13 + 0 | 145.7 | 1.77× \| **0.52×** |
| **`S1_2`** | T1 `[IPV]` | **Rocq** | PASS | 9 (`0`) | 347 | 6,688 | 20,052 *(24,210)* | 9.45 + 0 | 224.0 | 5.81× \| 2.06× |
| **`S1_3`** | T1 `[IPV]` | **Polly** | PASS | **1** (`5`) | **30** | **365** | **5,016** *(9,736)* | 0.26 + 2.55 | **3.1** | — |
| **`S1_3`** | T1 `[IPV]` | **Lean 4** | PASS | 7 (`0`) | 122 | 3,607 | 18,587 *(22,422)* | 11.22 + 0 | 243.8 | 9.88× \| 3.71× |
| **`S1_3`** | T1 `[IPV]` | **Rocq** | FAIL | 15 (`0`) | *580* | *14,069* | *127,923* *(131,869)* | 17.36 + 0 | 624.2 | *38.55× inc.* \| $\ge$25.50× |
| **`S2_1`** | T2 `[IPV]` | **Polly** | PASS | **1** (`4`) | **42** | **458** | **5,010** *(9,887)* | 0.76 + 17.83 | **19.4** | — |
| **`S2_1`** | T2 `[IPV]` | **Lean 4** | PASS | 14 (`0`) | 481 | 12,388 | 74,520 *(78,340)* | 74.91 + 0 | 759.5 | 27.05× \| 14.87× |
| **`S2_1`** | T2 `[IPV]` | **Rocq** | FAIL | 15 (`0`) | *1,109* | *32,581* | *51,045* *(54,965)* | 11.21 + 0 | 1,000.9 | *71.14× inc.* \| $\ge$10.19× |
| **`S2_2`** | T2 `[IPV]` | **Polly** | PASS | **1** (`2`) | **34** | **350** | **2,143** *(6,889)* | 3.31 + 130.72 | **137.6** | — |
| **`S2_2`** | T2 `[IPV]` | **Lean 4** | PASS | 12 (`0`) | 676 | 17,572 | 77,363 *(81,186)* | 62.23 + 0 | 556.2 | **50.21×** \| **36.10×** |
| **`S2_2`** | T2 `[IPV]` | **Rocq** | FAIL | 15 (`0`) | *1,495* | *29,709* | *218,660* *(222,577)* | 17.33 + 0 | 1,495.5 | *84.88× inc.* \| $\ge$102.03× |
| **`S2_3`** | T2 `[IPV]` | **Polly** | PASS | **1** (`1`) | **21** | **232** | **821** *(5,507)* | 1.27 + 40.98 | **43.5** | — |
| **`S2_3`** | T2 `[IPV]` | **Lean 4** | PASS | 9 (`0`) | 255 | 7,095 | 28,782 *(32,519)* | 14.28 + 0 | 528.3 | 30.58× \| 35.06× |
| **`S2_3`** | T2 `[IPV]` | **Rocq** | PASS | 14 (`0`) | 573 | 11,534 | 88,304 *(92,155)* | 30.35 + 0 | 540.7 | **49.72×** \| **107.56×** |
| **`S3_1`** | T3 `[PV]` | **Polly** | PASS | **1** (`4`) | **25** | **213** | **1,982** *(6,644)* | 2.04 + 64.43 | **68.3** | — |
| **`S3_1`** | T3 `[PV]` | **Lean 4** | PASS | 11 (`0`) | 430 | 10,506 | 60,364 *(64,046)* | 24.02 + 0 | 601.4 | **49.32×** \| 30.46× |
| **`S3_1`** | T3 `[PV]` | **Rocq** | FAIL | 15 (`0`) | *1,630* | *40,717* | *79,743* *(83,531)* | 15.08 + 0 | 1,311.3 | *191.16× inc.* \| $\ge$40.23× |
| **`S3_2`** | T3 `[PV]` | **Polly** | PASS | **1** (`10`) | **28** | **278** | **5,486** *(10,179)* | 1.78 + 63.67 | **67.2** | — |
| **`S3_2`** | T3 `[PV]` | **Lean 4** | PASS | 9 (`0`) | 349 | 8,430 | 35,453 *(39,115)* | 17.33 + 0 | 405.1 | 30.32× \| 6.46× |
| **`S3_2`** | T3 `[PV]` | **Rocq** | FAIL | 15 (`0`) | *1,116* | *26,062* | *138,193* *(141,959)* | 17.82 + 0 | 1,018.3 | *93.75× inc.* \| $\ge$25.19× |
| **`S3_3`** | T3 `[PV]` | **Polly** | PASS | **1** (`1`) | **27** | **240** | **730** *(5,268)* | 0.26 + 2.81 | **3.3** | — |
| **`S3_3`** | T3 `[PV]` | **Lean 4** | PASS | 7 (`0`) | 107 | 2,255 | 15,713 *(19,363)* | 7.65 + 0 | 169.7 | 9.40× \| 21.52× |
| **`S3_3`** | T3 `[PV]` | **Rocq** | PASS | 6 (`0`) | 121 | 1,844 | 11,527 *(15,279)* | 5.86 + 0 | 143.8 | 7.68× \| 15.79× |
| **`S4_1`** | T4 `[IS12]` | **Polly** | PASS | **1** (`5`) | **69** | **569** | **6,159** *(10,709)* | 0.26 + 3.83 | **4.3** | — |
| **`S4_1`** | T4 `[IS12]` | **Lean 4** | PASS | 11 (`0`) | 383 | 9,857 | 86,646 *(90,307)* | 195.38 + 0 | 836.8 | 17.32× \| 14.07× |
| **`S4_1`** | T4 `[IS12]` | **Rocq** | FAIL | 15 (`0`) | *573* | *12,668* | *106,860* *(110,620)* | 12.51 + 0 | 855.6 | *22.26× inc.* \| $\ge$17.35× |
| **`S4_2`** | T4 `[IS12]` | **Polly** | PASS | **1** (`5`) | **19** | **243** | **3,169** *(7,854)* | 1.78 + 66.16 | **69.7** | — |
| **`S4_2`** | T4 `[IS12]` | **Lean 4** | PASS | 15 (`0`) | 447 | 11,636 | 92,653 *(96,316)* | 53.78 + 0 | 683.3 | **47.88×** \| **29.24×** |
| **`S4_2`** | T4 `[IS12]` | **Rocq** | FAIL | 15 (`0`) | *1,890* | *42,022* | *304,824* *(308,586)* | 13.62 + 0 | 1,875.3 | *172.93× inc.* \| $\ge$96.19× |
| **`S4_3`** | T4 `[S12]` | **Polly** | PASS | **1** (`5`) | **44** | **464** | **5,227** *(9,734)* | 0.26 + 9.72 | **10.2** | — |
| **`S4_3`** | T4 `[S12]` | **Lean 4** | PASS | 14 (`0`) | 435 | 11,497 | 81,307 *(84,906)* | 32.08 + 0 | 606.2 | 24.78× \| 15.56× |
| **`S4_3`** | T4 `[S12]` | **Rocq** | FAIL | 15 (`0`) | *1,327* | *31,628* | *107,062* *(110,767)* | 18.90 + 0 | 1,130.0 | *68.16× inc.* \| $\ge$20.48× |

### 2.3 Key Stratification Patterns

1. **Tier 1 Anomaly Explains When Batch Compilers Beat Full-Dump Interactive Tools**:
   On `S1_2` (a flat propositional full-adder circuit with zero induction), Polly still compressed the final proof artifact by `1.77×` vs. Lean 4 (`1,152` vs. `2,035`) and `5.81×` vs. Rocq (`6,688`), yet [`S1_2_polly`](../exp2_stratified/trials/S1_2_polly/solution.polly) spent `9,751` interaction tokens vs. `5,085` for [`S1_2_lean4`](../exp2_stratified/trials/S1_2_lean4/Solution.lean) (`0.52×`). Why? Polly issued `4` full-module `polly inspect` calls while drafting exhaustive `Two` truth-table splits, whereas Lean's batch `#eval` / reflection solved `fa_sum` & `fa_carry` in 3 sparse compiler roundtrips.
   Immediately upon crossing into **Tier 2 (`[IPV]` Cobham recursion)**, **Tier 3 (`[PV]` KPT)**, and **Tier 4 (`[IS12]`/`[S12]` bounded witnessing)**, the picture reverses completely: Polly used **`13.60×`–`22.66×` fewer interaction tokens than Lean 4** and **`27.99×`–`44.90×` fewer than Rocq**, because full-module `inspect` overhead (`~1.5k`–`5.5k` tokens total) is tiny next to deep-embedding induction boilerplate (`60k`–`305k` interaction tokens).
2. **Tier-Specific Jump at Multi-Sorted Structural Recursion (`W2`, `PureTree`)**:
   Within every tier, Polly's advantage was smallest on pure `N1` macro tasks (`S1_2`: `1.77×`; `S3_3`: `9.40×` Lean / `7.68×` Rocq; `S4_1`: `17.32×` Lean) and largest whenever Cobham `rec def` iterated over **`W2` or `PureTree`** (`S2_2`: **`50.21×`** Lean / **`84.88×` incomplete Rocq**; `S3_1`: **`49.32×`** Lean / **`191.16×` incomplete Rocq**; `S4_2`: **`47.88×`** Lean / **`172.93×` incomplete Rocq**). Notice Rocq failed **`8/8` multi-sorted `PureTree`, `W2`, `Prod`, and `isqrt` tasks**, passing only the simple `Two` (`S1_1`, `S1_2`) and `N1`-macro/iter (`S2_3`, `S3_3`) tasks.
3. **Polly Whole-Module `coqc` Export Audit Succeeded `12/12` Under `25 MB`**:
   All 12 Polly `.v` exports ranged between `14.9 KB` (`S1_1`) and `20.97 MB` (`S2_2_polly` `prune_right` + `left_depth`), auditing cleanly with live `coqc` (`10.29 s` total on T1, `189.54 s` on T2, `130.91 s` on T3, `79.72 s` on T4) — confirming end-to-end Rocq kernel soundness for every Polly solution.

---

## 3. Layer-4 Program Extraction & Semantic Oracle Verification (Tiers 3 & 4)

For the 6 Tier-3 and Tier-4 Polly solutions, [`extract_exp2.py`](../exp2_stratified/extract_exp2.py) extracted executable Python 3 programs (and compiled Rust `-O -D warnings` on `S4_3`) via `polly extract` and verified them against semantic oracles (`extraction_results_exp2.json`):

| Task | Theorem | Mode (`Actual FP`) | `neg_trans` | Extract (`ms`) | Output Size | `MAX_ROUNDS` | Semantic Oracle Verification | Exec (`ms`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- | :---: |
| **`S3_1`** | `zero_count_hit_kpt` | `kpt` (`muPV`) | `false` | 1,955.5 | `10,126 B` (`182` SLOC) | **2** | **`5/5` OK**: `target=0..3` (`1–2` Teacher queries, exact `zero_count(y) = target`) + non-witness adversarial Teacher (`1` query) | **0.32 ms** |
| **`S3_2`** | `right_height_hit_kpt` | `kpt` (`muPV`) | `false` | 1,665.2 | `9,327 B` (`182` SLOC) | **2** | **`5/5` OK**: `target=0..3` (`2` Teacher queries, exact `right_height(y) = target+1`) + non-witness adversarial Teacher (`1` query) | **0.47 ms** |
| **`S3_3`** | `poly_root_kpt` | `kpt` (`muPV`) | `false` | 51.2 | `7,936 B` (`182` SLOC) | **2** | **`8/8` OK**: realizable `c in {0,2,6,12,20}` (`2` queries, exact `y*(y+1)=c`) + unrealizable `c in {1,3,5}` (`1` query) | **0.19 ms** |
| **`S4_1`** | `div3_exists` | `witness` (`muIS^1_2`) | `false` | 190.4 | `7,729 B` (`162` SLOC) | — | **`11/11` OK** (`n = 0..10`): `val_size(q) <= val_size(n)` and `n in {3q, 3q+1, 3q+2}` | **1.79 ms** |
| **`S4_2`** | `tree_with_spine_exists` | `witness` (`muIS^1_2`) | `false` | 3,279.1 | `7,102 B` (`162` SLOC) | — | **`7/7` OK** (`n = 0..6`): `spine_len(t) = n` and exact norm saturation `val_size(t) = 6n + 3 <= val_size(3n)` | **1.04 ms** |
| **`S4_3`** | `isqrt_exists` | `witness` (`muIS^1_2`*) | `false`* | 2,607.5 | `66,137 B` (`429,214 B` Rust) | — | **`5/5` OK** Python (`n = 0..4`: `2,051.9 ms`) & **`5/5` OK** `rustc -O -D warnings` (`n = 0..4`: `886.3 ms`); `r == math.isqrt(n)` & `|r| <= |n|` | **2,051.9 ms** *(Py)* / **886.3 ms** *(Rust)* |

**Two Notable Extraction Findings on [`S4_3_polly`](../exp2_stratified/trials/S4_3_polly/solution.polly)**:
1. **Tight Automatic Footprint Inference**: Although `S4_3_polly` declared budget `[S12]`, the blinded agent solved `isqrt_exists` constructively using `by_cases (succ(r)*succ(r) <= succ(k))` (Theorem 5.2 $\Delta^{\sqsubset}_0$ LEM) rather than classical `by_lem`, so Polly's kernel inferred the tighter actual footprint `muIS^1_2` (`neg_trans=false`), bypassing the Gödel–Gentzen $\neg\neg$-translation pass cleanly.
2. **DP Nesting Overhead from In-Proof `by_cases` + `n1_linarith`**: Whereas `S3_1`–`S4_2` ran in `0.19`–`1.79 ms` total, [`S4_3_isqrt_exists.py`](../exp2_stratified/extracted/S4_3_isqrt_exists.py) compiled to `66.1 KB` containing `8` nested `_bounded_ind_dp` / `_bforall_sub` combinators emitted by `by_cases` and `n1_linarith` proof terms inside `n1_ind`. Per-input execution times scaled cleanly as witness `r` crossed from `1` (`n <= 3`) to `2` (`n = 4`, raising `(r+1)^2` from `4` to `9`):

| Metric (`S4_3` `isqrt_exists`) | `n = 0` (`r=0`) | `n = 1` (`r=1`) | `n = 2` (`r=1`) | `n = 3` (`r=1`) | `n = 4` (`r=2`) | `n >= 5` *(exceeded 15s/40s cap)* |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Python 3 (`ms`)** | `0.036` | `4.683` | `87.433` | `434.380` | `1,525.282` | > 13,000 |
| **Compiled `rustc -O` (`ms`)** | `0.018` | `1.701` | `32.899` | `177.231` | `670.399` | > 14,100 |

Compiling to native `rustc --edition 2021 -O -D warnings` (as an `--crate-type rlib` linked cleanly by [`S4_3_rust_oracle.rs`](../exp2_stratified/extracted/S4_3_rust_oracle.rs)) gave a consistent `~2.3×`–`2.6×` constant speedup (`670.4 ms` vs. `1,525.3 ms` at `n = 4`), confirming that high-degree polynomial nesting in Dialectica's translation of `by_cases` / `n1_linarith` proofs—not Python interpreter speed—drives the step cost (`IMP-09` in [`polly_improvements_backlog.md`](./polly_improvements_backlog.md)).

---

## 4. Deep-Embedding Error Taxonomy (`256` Failed Attempts vs. `0` in Polly)

| System | Total Attempts (Passed / Total) | Failure Breakdown Across Failed Attempts | Dominant Deep-Embedding Bottlenecks |
| :--- | :---: | :--- | :--- |
| **Polly** | **12** (`12/12`, `0` failed) | `0` failed attempts (`49` interactive `polly_tool` calls handled drafts prior to verification) | Only minor surface UX friction (`simp` + `refl`, auto-generated `rec def` theorem names) |
| **Direct Lean 4** | **115** (`12/12`, `103` failed) | `debruijn_or_wf_error` (**47**), `theory_budget_or_ph_error` (**28**), `cobham_norm_bound_error` (**9**), `host_type_mismatch` (**7**), `spec_mismatch` (**5**), `syntax_parse_error` (**3**), `unsolved_hole` (**2**), `oom_limit_exceeded` (**1**), `tactic_or_name_error` (**1**) | `checkModule_sound ... rfl` allowed `12/12` recovery, but demanded custom object-level `KProof` combinators (`mkN1Ind_tier1` in `S4_2`), manual `ktmShift`/`.var` indexing, and careful entry splitting (`S4_1` hit the `3,500 MiB` RSS cap once before tuning) |
| **Direct Rocq** | **157** (`4/12`, `153` failed) | `debruijn_or_wf_error` (**98**, `64.1%`), `other_error` (**32**, proof-focus/Ltac mismatches), `theory_budget_or_ph_error` (**13**), `anticheat_violation` (**3**), `cobham_norm_bound_error` (**3**), `tactic_or_name_error` (**3**), `syntax_parse_error` (**1**) | Using `BasicTheory` combinators triggered severe `has_type` / `wf_fm` / `tm_subst` subgoal explosion (`S1_3` failed at line 591, `S2_2` at line 626 in `1,495` SLOC, `S3_1` at `1,630` SLOC, `S4_2` at `1,890` SLOC); even `KernelChecker` routes burned `7`–`10` attempts probing constructor names without type holes |

---

## 5. Unified 4-Experiment Synthesis (`65` Controlled Trials Across Experiments 1, 2, 3, and 4)

Combining all three experimental suites and the interface ablation yields **`65` controlled, blinded benchmark trials** (`21` matched tasks × `3` systems = `63` main trials + `2` Polly batch-mode ablation trials):

| Study | Scope & Design | Polly | Direct Lean 4 (`MuPVLean`) | Direct Rocq (`MuPV`) | Key Empirical Conclusion |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **Exp 1 & 4** ([`automech_pilot_report.md`](./exp1_exp4_pilot_report.md)) | `4` core multi-sorted tasks (`T1`–`T4` × `3` + `2` batch ablations = `14` trials) | **4/4** (`1.00` att, **1,700** str., `30,260` inter.*) / Batch **2/2** (`2.5` att) | **4/4** (`4.00` att, **37,231** str. `21.9×`, `203,881` inter.*) | **2/4** (`10.50` passed att, *82,268* str., `363,664` inter.*) | First demonstration: `3.7×`–`57.4×` static token compression; `?` holes ensure `100%` first-shot pass vs. `~2×` batch token efficiency. |
| **Exp 3** ([`automech_exp3_scaling_report.md`](./exp3_scaling_report.md)) | `5` cumulative `[IPV]` composition depths (`d = 1…5` × `3` = `15` trials) | **5/5** (`1.00` att, **3,512** str., **36,506** inter., `d = 5` max) | **2/5** (`13.00` passed att, *94,556* str., `494,573` inter., cliff `d = 3`) | **0/5** (*260,608* incomplete str., `1,317,237` inter., cliff `d = 1`) | **Linear $O(d)$ scaling** in Polly ($\alpha = 0.970$, $R^2_{\log} = 0.996$) vs. **`d^2.77` superlinear blowup & kernel-depth crash** in Lean 4 at `d >= 3`. |
| **Exp 2** *(this report)* | `12` unseen stratified tasks across Tiers 1–4 (`S1_1`–`S4_3` × `3` = `36` trials) | **12/12** (`1.00` att, **4,938** str., **48,395** inter.) | **12/12** (`9.58` att, **98,857** str. `20.02×`, `582,216` inter. `12.03×`) | **4/12** (`33.3%`, *253,557* last str., `1,272,725` inter. `26.30×`) | Holds across **every complexity tier** (`IPV`, `PV`, `IS12`, `S12`): `100%` Tier-3 KPT & Tier-4 witness extraction, vs. Rocq `0/3` on Tier 4. |
| **Grand Total (`63` Main + `2` Batch)** | **`21` unique tasks (`65` trials total)** | **21/21 (`100.0%`)** (`21/21` Attempt 1; **10,150** static; **115,161** inter. no pr.; **1,073.4 s** wall) | **18/21 (`85.7%`)** (`1/21` Attempt 1, `202` att; **152,061** passed / **230,644** all static; **1,280,670** inter.; **13,853.8 s**) | **6/21 (`28.6%`)** (`0/21` Attempt 1, `283` att; **35,999** passed / **596,433** all static; **2,953,626** inter.; **19,752.6 s**) | Matched-pass (`18` tasks vs. Lean; `6` vs. Rocq): Polly compresses static code **`20.68×`** vs. Lean (`10.91×` dynamic) and **`12.34×`** vs. Rocq (`5.68×` dynamic); censored `21`-task dynamic savings: **`11.12×`** vs. Lean, **`25.65×`** vs. Rocq. |

*(Here `*inter.*` denotes `cumulative_draft_o200k + cumulative_feedback_o200k`, normalized uniformly without fixed `PROMPT.md`/`ref_*.md` tokens across all three studies. Including fixed prompt/reference read tokens across all 63 main trials yields `207,200` Polly vs. `1,356,379` Lean 4 = **`6.55×`** and `3,029,556` Rocq = **`14.62×`**, plus the 2/2 passing batch ablations in Exp 4.)*

### Synthesized Proof of the Core Hypothesis

Across **65 controlled LLM automechanization trials** even on the **unmodified baseline version of Polly** (with zero standard library `import`s allowed):
1. **Working shallowly inside the object theory (`Polly`) yields an order-of-magnitude reduction in tokens and retries (`20.68×` matched static code, `11.12×`–`25.65×` dynamic interaction, `100%` first-attempt convergence on all `21/21` interactive tasks)** compared to formalizing the same theorems inside deep embeddings in Lean 4 or Rocq, while preserving identical kernel soundness via `polly export-rocq` closure checks.
2. **The advantage widens sharply with structural and proof-complexity depth**: on trivial closed finite-sort identities (`T1`, `S1_1`, `S1_2`), deep kernel reflection in Lean 4 trails Polly by only `1.8×`–`5.3×` statically (and can match dynamic tokens when Polly dumps full modules repeatedly); as soon as multi-sorted Cobham recursion (`W2`, `PureTree`), cumulative composition (`d >= 3`), KPT extraction (`[PV]`), or bounded $\Sigma^{\prec}_1$ witnessing (`[IS12]`, `[S12]`) appears, deep encodings spend `25×`–`57×` more certificate tokens—or fail outright at kernel recursion limits (`Lean 4` at `d >= 3`) and de Bruijn/well-formedness plumbing (`Rocq` at `71.4%` failure rate).
3. **Prioritized Roadmap Without Slowing Momentum**: Implementing the targeted fixes in [`polly_improvements_backlog.md`](./polly_improvements_backlog.md)—especially `IMP-01` (`export-rocq` DAG `let`-sharing), `IMP-02` (targeted `--holes-only` inspection), and `IMP-09` (Dialectica `by_cases` direct boolean evaluation)—targets the exact remaining interface and runtime bottlenecks uncovered across these 65 trials.
