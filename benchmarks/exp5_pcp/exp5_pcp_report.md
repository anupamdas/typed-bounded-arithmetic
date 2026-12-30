# Experiment 5: Mechanising Ján Pich's PCP Theorem in `PV` (5-Pillar Benchmark)

This report evaluates automechanisation cost and proof scalability on a **5-pillar modular mechanisation** of Ján Pich's formalisation of Dinur's PCP theorem in `PV` (*"Logical strength of complexity theory and a formalization of the PCP theorem in bounded arithmetic"*, *LMCS* Vol. 11(2:8), 2015, `arXiv:1412.3246`, Sections 6–7) across **Polly** (`polly`), **Direct Lean 4** (`MuPVLean`), and **Direct Rocq** (`MuPV`) under the same zero-import / zero-axiom equalised baseline as [`exp1_exp4_pilot_report.md`](../reports/exp1_exp4_pilot_report.md), [`exp2_tier_report.md`](../reports/exp2_tier_report.md), and [`exp3_scaling_report.md`](../reports/exp3_scaling_report.md). All 15 trial logs and aggregates are recorded in [`results_exp5.json`](./results_exp5.json), and standard-model `polly eval` oracles plus unmodified Layer-4 KPT probes are recorded in [`extraction_results_exp5.json`](./extraction_results_exp5.json).

> [!IMPORTANT]
> **Headline Benchmark Result (15 Blinded Trials, `P1`–`P5` × 3 Systems, Unoptimised Polly Baseline)**:
> - **Polly achieved `100.0%` (`5/5`), passing `4/5` (`80.0%`) on Verification Attempt `1/15`** (`P1`, `P2`, `P4`, `P5` first-shot; `P3` passed on Attempt `3/15` after two `3,500 MiB` RSS kills during `polly check` elaboration on Attempts 1–2), totaling `7` attempts (`mean 1.40`), `4,006` SLOC, **`53,814` static stripped `o200k` tokens** (`53,256` `cl100k`), **`1,260,414` dynamic interaction tokens** (`1,293,063` with prompt/ref), and **`12,990.3 s`** active wall-clock time. On `P3_polly` alone, `56` full-module `polly inspect` calls generated **`913,542` `tool_draft` tokens (`87.5%`) + `60,869` `inspect` output tokens (`5.8%`)** = **`974,411` (`93.3%`)** of `P3_polly`'s `1,044,138` dynamic tokens (`IMP-02`).
> - **Direct Lean 4 achieved `100.0%` (`5/5`) via kernel reflection, with `0/5` first-shot passes** (`25` total attempts, `mean 5.00`), `11,458` SLOC (**`2.86×`**), **`259,059` static stripped `o200k` tokens** (**`4.81×` sum**, **`5.59×` geomean**, `5.94×` mean, `6.15×` median; `260,001` `cl100k` = **`4.88×`**), **`1,372,493` dynamic interaction tokens** (`1.09×` sum; **`2.00×` geomean**, `2.42×` mean, `2.11×` median; `1,400,112` with prompt/ref), and **`14,169.7 s`** active wall-clock time.
> - **Direct Rocq achieved `80.0%` (`4/5`)** (`P3_rocq` exhausted `15/15` attempts with `4,382` SLOC / `101,162` stripped `o200k` tokens), with `0/5` first-shot passes (`57` total attempts, `mean 11.40`, passing mean `10.50`), **`233,261` matched passing static `o200k` tokens** vs. Polly's `30,320` across `P1, P2, P4, P5` (**`7.69×` matched sum**, **`9.37×` matched geomean**, `10.20×` mean, `10.37×` median; `334,423` all-5 censored = `6.21×`), **`2,731,820` matched dynamic interaction tokens** (**`12.63×` matched sum**, **`11.08×` matched geomean**; `4,249,924` all-5 censored = `3.37×`; `4,279,440` with prompt/ref), and **`10,113.8 s`** active wall-clock time.

---

## 1. Benchmark Architecture, Pich (2015) Mapping & Controls

### 1.1 Five-Pillar Modular Suite (`P1`–`P5`)

Each pillar isolates a core bounded-arithmetic component of Pich's *LMCS* 2015 Sections 6–7 formalisation of Dinur's gap-amplification proof, formulated with exact cross-multiplied inequalities in `N1` so no division or subtraction axioms are required:

| Pillar | Budget | Pich (2015) Reference | Mathematical Content & Key Specifications |
| :---: | :---: | :--- | :--- |
| **`P1`** | `[IPV]` + `[PV]` | Sec. 7, Thm 7.0 (`PCP(log n, 1) ⊆ NP`) | 2-query truth-table verifier (`Coin2`, `PCPVerifier`), transcript extraction (`extract_transcript`), deterministic `NP` checker (`check_transcript`), length/acceptance equivalence, soundness `<= 1/2` rejection, and classical `[PV]` KPT witness `pcp_np_witness_kpt`. |
| **`P2`** | `[IPV]` | Sec. 7, Prop. 7.9 (`CL` / `n1`) | $3\mathsf{CSP}_2 \to 2\mathsf{CSP}_8$ arity reduction (`arity_red`) with `m' = 3m` constraint blowup, completeness under consistent `SuperAssign`, unconditional soundness `count_ff(eval_3cnf) <= count_ff(arity_red)`, and cross-multiplied `eps -> eps/3` gap preservation. |
| **`P3`** | `[IPV]` | Sec. 7, Props. 7.6–7.7 (`cc2` + `prox`) | $\mathbb{F}_2^2$ 4-bit Walsh–Hadamard encoding/decoding (`wh_encode`, `wh_decode`), `wh_is_linear` iff codeword (BLR characterization), `m' = 6m` binary check blowup (`alpha_red`) with folded `(1, 1)` parity query requiring BLR linearity, completeness, unconditional decoding soundness `count_ff(eval_2csp4_dec) <= count_ff(alpha_red)`, and `eps -> eps/6` gap preservation. |
| **`P4`** | `[IPV]` | Sec. 6 Prop. 6.2 & Sec. 7 Prop. 7.8(2) (`stat`) | Subtraction-free discrete Cauchy–Schwarz and Paley–Zygmund second-moment lemmas for Dinur's walk powering: $2ab \le a^2 + b^2$, $(\sum V)^2 \le \mathrm{count\_pos}(V) \cdot (\sum V^2)$, and walk amplification $\sum V^2 \le K \sum V \implies \sum V \le K \cdot \mathrm{count\_pos}(V)$. |
| **`P5`** | `[IPV]` + `[PV]` | Sec. 7, Thm 7 (`NP ⊆ PCP(log n, 1)`) | Cobham capacity-bounded gap-doubling (`amp_unsat_at`), completeness (`amp_unsat_at(cap, 0, k) = 0`), $k$-round linear factor $2^k \cdot u_0$, `O(log m_0)` rounds reaching the `1/3` unsat cap, 2-query sequential repetition amplifying soundness from `2/3` to `<= 1/2`, and classical `[PV]` `pcp_gap_target_kpt`. |

### 1.2 Blinding, Audit Thresholds & Active Wall-Time Accounting

- **Isolation & Equalised Zero-Import Floor**: Every trial ran in an isolated directory containing only `PROMPT.md`, `meta.json`, and its single-system reference card under [`refs/`](./refs/), capped at **`15` verification attempts** under [`verify_exp5.py`](./verify_exp5.py) (`3,500 MiB` RSS cap). Polly forbade all `import` statements (`prover/stdlib/` disallowed); Direct Lean 4 pinned `leanprover/lean4:v4.37.0` (`MuPVLean`, `#print axioms __spec_all`); Direct Rocq imported only Section 3.3 base modules (`Types`–`BasicTheory`, `KernelChecker`) and verified `"Closed under the global context"`.
- **Polly Rocq Closure Audits (`FULL_COQC_MAX_BYTES = 25 MB`)**: `P4_polly` (`18,129,125 B` / `18.13 MB`) and `P5_polly` (`2,154,103 B` / `2.15 MB`) passed full un-sliced `coqc` closure audits. `P1_polly` (`30,672,838 B` / `30.67 MB`), `P2_polly` (`56,211,587 B` / `56.21 MB`), and `P3_polly` (`64,652,021 B` / `64.65 MB`) exceeded the `25 MB` full-`coqc` threshold due to unshared `export-rocq` output (`IMP-01`), so each passed Layer-1 Rust kernel checking, `.sexpr` roundtrip checking, **and** a live `coqc` closure slice (`--theorem __spec_1`, `"Closed under the global context"`).
- **Active Wall-Time Accounting**: Mid-way through Wave 3 (`P3_*`), a subscription quota pause introduced an idle gap of ~30 hours (`raw_calendar_span_sec`: `118,539.7 s` on `P3_lean4`, `113,222.3 s` on `P3_rocq`). [`analyze_exp5.py`](./analyze_exp5.py) excludes idle inter-event gaps exceeding `QUOTA_PAUSE_GAP_SEC = 3600.0` from `wall_clock_sec` while preserving `raw_calendar_span_sec` verbatim. *(Note: on first-shot Polly trials `P1`, `P2`, `P4`, `P5`, `raw_calendar_span_sec` measures only attempt-to-attempt span `14.3–150.1 s`, whereas `wall_clock_sec` includes all pre-Attempt-1 `polly inspect` calls.)*

---

## 2. Quantitative Results Across All 15 Trials (`P1`–`P5`)

### 2.1 System-Level Aggregates (`results_exp5.json`)

| System | Pass Rate | 1st-Shot | Total Att (mean) | Static SLOC *(pass / all-last)* | Static `o200k` *(pass / all-last)* | Static `cl100k` *(pass / all-last)* | Dynamic `o200k` *(no p+r \| w/ p+r)* | Verifier + Audit (`s`) | Active Wall (`s`) | Ratio vs. Polly *(matched static \| matched inter)* |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Polly** | **100.0% (5/5)** | **4/5 (80%)** | **7** (`1.40`) | **4,006** / 4,006 | **53,814** / 53,814 | **53,256** / 53,256 | **1,260,414** \| 1,293,063 | 263.1 + 435.0 | **12,990.3** | — |
| **Lean 4** | **100.0% (5/5)** | 0/5 (0%) | 25 (`5.00`) | 11,458 / 11,458 | 259,059 / 259,059 | 260,001 / 260,001 | 1,372,493 \| 1,400,112 | 2,734.4 + 0 | 14,169.7 | **4.81×** sum (**5.59×** gm) \| **1.09×** sum (**2.00×** gm) |
| **Rocq** | 80.0% (4/5) | 0/5 (0%) | 57 (`11.40`) | 10,272 / *14,654* | 233,261 / *334,423* | 240,294 / *342,868* | 2,731,820 pass / *4,249,924* all \| *4,279,440* | 241.1 + 0 | 10,113.8 | **7.69×** sum (**9.37×** gm) \| **12.63×** sum (**11.08×** gm) |

*Additional distributional metrics: Lean 4 / Polly static `o200k` ratios have mean `5.94×` and median `6.15×` (`cl100k` sum `4.88×`); interaction `o200k` ratios have mean `2.42×` and median `2.11×` (`1.08×` sum with prompt/ref). Rocq / Polly matched (`P1, P2, P4, P5`) static `o200k` ratios have mean `10.20×` and median `10.37×` (`cl100k` sum `8.01×`; all-5 censored sum `6.21×`); interaction ratios have mean `12.86×` and median `12.73×` (all-5 censored sum `3.37×`; `3.31×` with prompt/ref).*

```mermaid
xychart-beta
    title "Experiment 5 Final Code Size (Stripped o200k Tokens, Last Attempt for P3_rocq)"
    x-axis ["P1 (PCP in NP)", "P2 (CL Arity Red.)", "P3 (WH + BLR)", "P4 (Cauchy-Schwarz)", "P5 (Gap Doubling)"]
    y-axis "Stripped o200k Tokens" 0 --> 125000
    bar [3878, 18279, 23494, 5589, 2574]
    bar [35046, 55243, 117750, 34399, 16621]
    bar [59384, 86380, 101162, 63197, 24300]
```

*(Left bars = Polly (`5/5` passed), middle bars = Direct Lean 4 (`5/5` passed), right bars = Direct Rocq (`P1, P2, P4, P5` passed; `P3` incomplete attempt-15 draft `101,162` tokens).)*

### 2.2 Complete 15-Trial Breakdown (`P1`–`P5`)

| Pillar | System | Result | Att (Tools) | SLOC *(last)* | Static `o200k` *(last)* | Dynamic `o200k` *(w/ p+r)* | Verifier + Audit (`s`) | Active Wall (`s`) | Rocq Export (`MB`) | Ratio vs. Polly (`static` \| `inter`) |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`P1`** | **Polly** | PASS | **1** (`13`) | **331** | **3,878** | **39,786** *(46,220)* | 7.38 + 40.97 | **852.3** | `30.67` *(slice)* | — |
| **`P1`** | **Lean 4** | PASS | 5 (`0`) | 1,699 | 35,046 | 167,439 *(173,190)* | 334.54 + 0 | 1,395.0 | — | **9.04×** \| **4.21×** |
| **`P1`** | **Rocq** | PASS | 10 (`0`) | 2,604 | 59,384 | 596,863 *(602,740)* | 38.76 + 0 | 1,222.5 | — | **15.31×** \| **15.00×** |
| **`P2`** | **Polly** | PASS | **1** (`15`) | **1,371** | **18,279** | **107,938** *(115,120)* | 19.59 + 111.06 | **1,472.3** | `56.21` *(slice)* | — |
| **`P2`** | **Lean 4** | PASS | 4 (`0`) | 2,129 | 55,243 | 228,259 *(233,927)* | 311.28 + 0 | 1,252.0 | — | **3.02×** \| **2.11×** |
| **`P2`** | **Rocq** | PASS | 13 (`0`) | 3,656 | 86,380 | 1,128,518 *(1,135,122)* | 61.09 + 0 | 1,032.9 | — | **4.73×** \| **10.46×** |
| **`P3`** | **Polly** | PASS | **3** (`56`) | **1,679** | **23,494** | 1,044,138 *(1,052,237)* | 232.28 + 150.68 | **9,656.5** | `64.65` *(slice)* | — |
| **`P3`** | **Lean 4** | PASS | 10 (`0`) | 4,987 | 117,750 | **787,512** *(793,898)* | 1,670.79 + 0 | 9,394.8 | — | **5.01×** \| **0.75×** |
| **`P3`** | **Rocq** | FAIL | 15 (`0`) | *4,382* | *101,162* | *1,518,104* *(1,525,060)* | 91.79 + 0 | 5,381.4 | — | *4.31× inc.* \| >=`1.45×` |
| **`P4`** | **Polly** | PASS | **1** (`14`) | **430** | **5,589** | **41,052** *(46,554)* | 3.32 + 119.04 | **637.1** | `18.13` *(full)* | — |
| **`P4`** | **Lean 4** | PASS | 4 (`0`) | 1,820 | 34,399 | 154,688 *(159,568)* | 400.72 + 0 | 2,065.3 | — | **6.15×** \| **3.77×** |
| **`P4`** | **Rocq** | PASS | 14 (`0`) | 2,815 | 63,197 | 883,797 *(888,774)* | 39.02 + 0 | 2,286.4 | — | **11.31×** \| **21.53×** |
| **`P5`** | **Polly** | PASS | **1** (`12`) | **195** | **2,574** | **27,500** *(32,932)* | 0.51 + 13.22 | **372.1** | `2.15` *(full)* | — |
| **`P5`** | **Lean 4** | PASS | 2 (`0`) | 823 | 16,621 | 34,595 *(39,529)* | 17.05 + 0 | 62.6 | — | **6.46×** \| **1.26×** |
| **`P5`** | **Rocq** | PASS | 5 (`0`) | 1,197 | 24,300 | 122,642 *(127,744)* | 10.43 + 0 | 190.6 | — | **9.44×** \| **4.46×** |

---

## 3. Key Findings & Error Taxonomy

### 3.1 Why Multi-Lemma Reductions (`P2`, `P3`) Compressed Less Than Exp 2 — Yet Still Saved `3×`–`15×` Statically

Unlike Experiments 1–3 (where Polly achieved `17×`–`57×` static compression on compact recursive specs), `P2` (`3.02×` Lean / `4.73×` Rocq) and `P3` (`5.01×` Lean / `4.31×` incomplete Rocq) forced Polly to define complex multi-level product lists (`IClause3`, `Sym8`, `Con2_4`, `WH4`, `Coin2`) without `import std.*`. Two unimplemented Polly limitations expanded Polly's source code on those pillars:
1. **`IMP-11` (`tactics/rec_def.rs`, `tactics/n1_arith.rs`)**: Lack of memoized `(D5Prod)` functor-map normalization on multi-level tuple list elements and `KTm::Mul` constant-factor/monotone product rules in `n1_linarith` forced authors to replace `rec def` with capacity-bounded `iter` wrappers (`eval_3cnf_at`, `arity_red_at`, `eval_2csp4_at`, `alpha_red_at`, `sum_sq_at`) plus manual norm-monotonicity helper lemmas.
2. **`IMP-12` (`tactics/simplify.rs`)**: High-arity step binders (`wh_consistent` and `alpha_red_at` in `P3_polly`, each expanding `wh4_nth`, `sym4_nth`, and `wh_encode` across multiple occurrences of `q`) triggered heavy elaboration memory during `polly check` without DAG/opaque-subterm congruence factoring, causing Attempts 1 and 2 (`1,641` and `1,650` SLOC) to hit the `3,500 MiB` RSS cap (`RSS=3516 MiB` / `3519 MiB`) before Attempt 3 refactored the proof and passed in `32.3 s`.

Even with those unoptimised rough edges, Polly still achieved **`4.81×` sum / `5.59×` geomean static reduction vs. Lean 4** and **`7.69×` matched sum / `9.37×` matched geomean static reduction vs. Rocq** across all five PCP pillars.

### 3.2 `P3_polly` Confirms `IMP-02` at Scale (`974.4k` of `1,044.1k` Dynamic Tokens)

Across all 5 Polly trials, `110` interactive `polly inspect` calls accounted for **`1,060,411` `tool_draft` tokens** (re-passing the full growing file on each inspection) plus **`99,828` `inspect` output tokens** — **`92.1%`** of Polly's `1,260,414` total dynamic tokens. On `P3_polly` alone (`1,679` SLOC), `56` `polly inspect` calls accounted for **`913,542` `tool_draft` tokens (`87.5%`) + `60,869` output tokens (`5.8%`) = `974,411` (`93.3%`)** of `P3_polly`'s `1,044,138` interaction tokens, explaining why `P3_lean4` (`787,512` tokens across 10 batch attempts) beat `P3_polly` dynamically (`0.75×`) despite writing **`5.01×` more final code** (`117,750` vs. `23,494` tokens). Adding incremental / `--holes-only` inspection (`IMP-02`) directly removes that tax.

### 3.3 Error Taxonomy Across `75` Failed Verification Attempts

| System | Failed / Total Att | Breakdown by Error Category (`results_exp5.json`) | Notes |
| :--- | :---: | :--- | :--- |
| **Polly** | **2 / 7** | `oom_limit_exceeded` (**2**) | Zero proof, type, syntax, or de Bruijn failures across all 5 pillars; both OOMs were `P3_polly` Attempts 1–2 hitting `3,500 MiB` RSS during `polly check` (`audit_ms = 0.0`). |
| **Lean 4** | **20 / 25** | `timeout` (**4**), `theory_budget_or_ph_error` (**3**), `cobham_norm_bound_error` (**3**), `unsolved_hole` (**3**), `other_error` (**3**), `oom_limit_exceeded` (**2**), `syntax_parse_error` (**1**), `host_type_mismatch` (**1**) | `P3_lean4` hit 4 timeouts, 3 unsolved holes, and 1 norm-bound failure across 10 attempts (`1,670.8 s` total Lean verifier time). |
| **Rocq** | **53 / 57** | `other_error` (**27**), `debruijn_or_wf_error` (**21**), `tactic_or_name_error` (**4**), `host_type_mismatch` (**1**) | `P3_rocq` exhausted 15/15 attempts, terminating at `Solution.v` line `2849` (`tactic_or_name_error`, `4,382` SLOC / `101,162` tokens). |

---

## 4. Standard-Model `polly eval` Oracles & Unmodified Layer-4 KPT Probes (`IMP-13`)

[`extract_exp5.py`](./extract_exp5.py) runs **17 closed standard-model `polly eval` semantic checks** across all five Polly modules plus **2 bounded `polly extract --mode kpt --target python` probes** on the unmodified prototype ([`extraction_results_exp5.json`](./extraction_results_exp5.json)):

- **Suite A — Standard-Model `polly eval` Oracles (`17/17` PASS)**:
  - **`P1`** (`3/3`): accepting 2-query XOR transcript (`tt`, `295` steps), rejecting 2-query XOR `count_tt` (`0`, `558` steps), `coin_count` (`1`, `130` steps).
  - **`P2`** (`3/3`): `sat_3cnf_count_ff` (`0`, `968` steps), `arity_red_len_3m` (`3`, `1,831` steps), `arity_red_unsat_soundness` (`3`, `1,944` steps, confirming `count_ff(eval_3cnf) = 1 <= 3`).
  - **`P3`** (`5/5`): `wh_decode(wh_encode((tt, ff))) = (tt, ff)` (`71` steps), `wh_is_linear` accepts codeword (`tt`, `155` steps) and rejects non-codeword (`ff`, `19` steps), `alpha_red_len_6m` (`6`, `3,444` steps), and satisfying 2-variable `alpha_red_complete_count_ff` (`0`, `5,680` steps).
  - **`P4`** (`3/3`): on `[2, 0, 3]`, `sum_vals = 5` (`197` steps), `count_pos = 2` (`150` steps), `sum_sq_vals = 13` (`958` steps; `5^2 = 25 <= 2 * 13 = 26`).
  - **`P5`** (`3/3`): `amp_unsat_at(16, 0, 3) = 0` (`107` steps), `amp_unsat_at(16, 2, 3) = 16` (`227` steps), and Cobham capacity cutoff `amp_unsat_at(10, 2, 3) = 0` (`215` steps).
- **Suite B — Unmodified Layer-4 KPT Probes (`2/2` Diagnostics Reproduced — `IMP-13`)**:
  - **`P5::pcp_gap_target_kpt`** (`rc=1`, `384.9 ms`): `error: KPT symbolic unfolding: FIter step captures Teacher oracle`. In [`prover/src/extract/dialectica.rs`](../../prover/src/extract/dialectica.rs#L5758-L5769), `sym_eval_tree` rejects `HTm::FIter` whenever `htm_has_oracle_in_env` holds on `step` (`inl u => u0`) **before** forcing free `HTy::Base` variables captured inside `step` (unlike `scrut` and `bound`, which are forced on lines 5775 and 5787).
  - **`P1::pcp_np_witness_kpt`** (bounded probe timeout at `20 s`; confirmed `> 240 s` prior to probe cap): `extract_transcript_at` both captures Teacher oracle `pi0` inside `HTm::FIter.step` (`eval_coin(pi0, fst(p))`) and invokes `[IPV]` `list_ind` lemmas (`transcript_len`, `transcript_accepts_iff`) via `by_lem`, causing `neg_trans` / `extract_kpt_protocol` to inline and translate the entire transitive `list_ind` + `BOOTSTRAP_N1` closure rather than short-circuiting `Unit`-witness `[IPV]` `Pi_1` lemmas.

Both root causes remain unpatched to preserve the unoptimised Polly baseline and are tracked as **`IMP-13`** in [`polly_improvements_backlog.md`](../reports/polly_improvements_backlog.md).
