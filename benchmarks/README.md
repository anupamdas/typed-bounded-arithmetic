# Automechanisation Benchmarks & Experimental Survey (Evaluated on Polly Version 0, `v0`)

> [!WARNING]
> **Experimental Prerelease Software (Pre-Alpha / Alpha Stage) — Version Attribution**
> All **`65` controlled trials**, demos, and Lean 4 / Rocq comparisons in this directory evaluated **Polly Version 0 (`v0`)** — experimental prerelease software at the **pre-alpha / alpha stage**. **No ergonomic, UI, CLI, tactic, pretty-printing, Rocq-export, or extraction improvements were made at all to the basic `v0` implementation** (and zero `import`s were permitted). Subsequent improvements (`IMP-01`–`IMP-10`) live in **Polly Version 0.1 (`0.1.0-alpha`, pre-alpha/alpha prerelease)** over the frozen `v0` Layer 1 kernel.

This directory archives the complete suite of **`65` controlled, blinded LLM automechanisation trials** evaluating **Polly Version 0 (`v0`)** against deep object-language formalisations directly in **Lean 4** ([`lean_env/`](lean_env/)) and **Rocq** ([`../rocq/theories/`](../rocq/theories/)), together with all task prompts, verification harnesses, logged attempt histories, extracted Layer-4 programs, raw `tiktoken` telemetry, and analytical reports.

> [!IMPORTANT]
> **Unmodified `v0` Baseline Floor**: Every trial ran on unmodified **Polly `v0`** under a **zero-`import` constraint** (disallowing [`../prover/stdlib/`](../prover/stdlib/)), with baseline rough edges catalogued in [`reports/polly_improvements_backlog.md`](reports/polly_improvements_backlog.md) (`IMP-01`–`IMP-10`, now implemented in `v0.1` / `0.1.0-alpha` without touching the frozen `v0` kernel). Despite this completely unimproved `v0` floor, shallow object-theory formalisation inside Polly eliminated deep-embedding de Bruijn/well-formedness boilerplate and delivered `10×`–`25×+` lower token consumption alongside `100%` first-attempt verification across all `21` unique tasks.

---

## 1. Executive Synthesis Across All 65 Controlled Trials

Across **Experiments 1–4** (`21` unseen bounded-arithmetic tasks × `3` systems = `63` main blinded trials, plus `2` interactive-vs-batch Polly ablation trials), total outcomes under a hard `15`-attempt verifier cap are summarised below:

| Study | Scope | Polly (`polly`) | Direct Lean 4 (`MuPVLean`) | Direct Rocq (`MuPV`) | Detailed Report |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **Exp 1 & 4** | `4` core multi-sorted tasks (`T1`–`T4` × `3` + `2` batch ablations = `14` trials) | **4/4** (`1.00` att, **1,700** str., `30,260` inter.*) / Batch **2/2** (`2.5` att) | **4/4** (`4.00` att, `37,231` str. `21.9×`, `203,881` inter.*) | **2/4** (`10.50` passed att, *82,268* all str., `363,664` inter.*) | [`reports/exp1_exp4_pilot_report.md`](reports/exp1_exp4_pilot_report.md) |
| **Exp 3** | `5` cumulative `[IPV]` composition depths (`D1`–`D5`, `d = 1…5` = `15` trials) | **5/5** (`1.00` att, **3,512** str., **36,506** inter.*, max `d = 5`) | **2/5** (`13.00` passed att, *94,556* all str., `494,573` inter.*, cliff `d = 3`) | **0/5** (`0` passed, *260,608* all str., `1,317,237` inter.*, cliff `d = 1`) | [`reports/exp3_scaling_report.md`](reports/exp3_scaling_report.md) |
| **Exp 2** | `12` stratified 4-tier tasks (`S1_1`–`S4_3` × `3` = `36` trials + `6` oracles) | **12/12** (`1.00` att, **4,938** str., **48,395** inter.*) | **12/12** (`9.58` att, `98,857` str. `20.02×`, `582,216` inter.*) | **4/12** (`13.08` att, `24,101` passed / *253,557* all str., `1,272,725` inter.*) | [`reports/exp2_tier_report.md`](reports/exp2_tier_report.md) |
| **Total (`63` main + `2` batch)** | **`21` unique tasks (`65` trials total)** | **21/21 (`100.0%`)** (`21/21` Attempt 1; **10,150** static; **115,161** inter.*; **1,073.4 s** wall) | **18/21 (`85.7%`)** (`1/21` Attempt 1, `202` att; **152,061** passed / **230,644** all static; **1,280,670** inter.*; **13,853.8 s**) | **6/21 (`28.6%`)** (`0/21` Attempt 1, `283` att; **35,999** passed / **596,433** all static; **2,953,626** inter.*; **19,752.6 s**) | [`reports/polly_improvements_backlog.md`](reports/polly_improvements_backlog.md) |

> *Token Accounting Convention:* Throughout the unified table, `str.` counts comment-stripped `o200k_base` tokens of the final certificate (`cl100k_base` tracks within ~1–3%), and `inter.*` counts `cumulative_draft_o200k + cumulative_feedback_o200k` normalised across all three studies **without** fixed `PROMPT.md` + `ref_*.md` read tokens (`total_interaction_o200k` in [`exp1_exp4_pilot_report.md`](reports/exp1_exp4_pilot_report.md) includes prompt/ref reads: `43,221` Polly vs. `216,384` Lean 4 and `375,693` Rocq). Including fixed prompt/reference reads across all 63 main trials yields `207,200` Polly vs. `1,356,379` Lean 4 (`6.55×`) and `3,029,556` Rocq (`14.62×`). On matched solved subsets, Polly reduces static certificate size by **`20.68×`** (`18` tasks) and dynamic interaction by **`10.91×`** vs. Lean 4, and **`12.34×`** static / **`5.68×`** dynamic (`6` tasks) vs. Rocq (`11.12×` and `25.65×` censored dynamic across all `21` tasks).

---

## 2. Experimental Methodology, Blinding & Fairness Controls

Every experiment used automated isolated harnesses (`setup_*.py`, `verify_*.py`, `polly_tool*.py`, `analyze_*.py`) built around five experimental controls:

1. **Strict Agent Blinding & Workspace Isolation**:
   - Each trial ran in an isolated directory containing only `PROMPT.md` and meta-tracking files (`meta.json`, plus append-only `attempts.jsonl`, `tool_calls.jsonl`, and `snapshots/attempt_<k>.*` written by the locked verifier).
   - Agents were forbidden from inspecting the host repository (`prover/`, `rocq/`), the verification scripts (`verify_*.py`), or sibling trials, reading only the single-system reference card (`refs/ref_{polly,lean4,rocq}.md`) alongside their trial `PROMPT.md`.
   - Every trial received a hard budget of **`15` verification attempts** under dedicated process-group resource caps (`180 s` timeout / `3,500 MiB` RSS in Exp 3; `240 s` timeout / `3,500 MiB` RSS in Exp 2).

2. **Equalised Zero-Import / Zero-Axiom Library Floor**:
   - **Polly (`polly`)**: Allowed **zero `import` statements** (rejecting `import std.*` via anti-cheat), forcing inline definition of booleans, constructors, and helper recursors. Interactive trials could call `polly_tool*.py <trial_dir> <inspect|eval|bounds>`, whereas Experiment 4 batch-ablation trials (`T2_polly_batch`, `T4_polly_batch`) disabled all interactive tools.
   - **Direct Lean 4 ([`lean_env/`](lean_env/))**: Pinned to `leanprover/lean4:v4.37.0` (`MuPVLean.Kernel` in `2,639` lines porting [`../rocq/theories/KernelChecker.v`](../rocq/theories/KernelChecker.v) axiom-free, plus `MuPVLean.Basic` in `674` lines providing Section 3.3 `N1` base lemmas and `KProof` combinators `mkSubReflOfTy`, `mkTwoCases`, `mkSumCases`, `mkN1Ind`, `mkListInd`, `mkPureTreeInd`). Anti-cheat prohibited `sorry`, `admit`, `axiom`, `constant`, `opaque`, `unsafe`, `partial`, `@[extern]`, `implemented_by`, `native_decide`, and `ofReduceBool`, verifying `#print axioms __spec_all`. *(Note: during `S2_3_lean4` Attempt 8 in Exp 2, upstream `elan` resolved `"stable"` to `v4.37.1` causing two `.olean` header-mismatch attempts backed up in [`attempts_pre_elan_fix.jsonl`](exp2_stratified/trials/S2_3_lean4/attempts_pre_elan_fix.jsonl); `elan` and [`verify_exp2.py`](exp2_stratified/verify_exp2.py) were immediately pinned to `v4.37.0` and `S2_3_lean4` passed on Attempt 9.)*
   - **Direct Rocq (`MuPV`)**: Imported Section 3.3 base modules ([`Types`](../rocq/theories/Types.v), [`Terms`](../rocq/theories/Terms.v), [`Formulas`](../rocq/theories/Formulas.v), [`ProofSystems`](../rocq/theories/ProofSystems.v), [`BasicTheory`](../rocq/theories/BasicTheory.v), and [`KernelChecker`](../rocq/theories/KernelChecker.v)), while strictly forbidding higher case-study or metatheoretic libraries (`ExamplesFP`, `SerializationFP`, `Delta0Decidability`, `Witnessing`, `ConservativityPV`, `PropReflection`, `BoundedHierarchy`, `BH*`, `CookLevin`, `KarpLipton`, `PKFrege`) and requiring `Print Assumptions __spec_all` to return `"Closed under the global context"`.

3. **Locked `SpecCheck` Wrapper & End-to-End `KernelChecker` Audit**:
   - Passing required more than file compilation: each verifier appended a locked `SpecCheck` harness checking exact object-level types/signatures, open-term substitution commutation (`rfl` / `vm_compute`), exact `Footprint` budgets (`muIPV`, `muPV`, `muIS12`, `muS12`), and zero phantom axioms.
   - For Polly, every passing solution underwent (i) `polly check` on the `SpecCheck` wrapper, (ii) `polly elaborate` $\to$ `.sexpr` $\to$ `polly check`, and (iii) `polly export-rocq` followed by live `coqc` closure checking against [`../rocq/theories/KernelChecker.v`](../rocq/theories/KernelChecker.v) (`Closed under the global context`). In Exp 2, raising `FULL_COQC_MAX_BYTES` to `25 MB` audited all `12/12` full `.v` exports (`14.9 KB` to `20.97 MB`); in Exp 3 `D3`–`D5`, unshared `false_run` ASTs reached `119.6–136.4 MB` (`> 7.35 GiB` `coqc` RSS), so [`verify_exp3.py`](exp3_scaling/verify_exp3.py) audited both the Layer-1 `.sexpr` kernel roundtrip and a live `coqc` slice (`--theorem __spec_s1_nil`).

4. **Telemetry & Token Counting**:
   - `verify_*.py` and `polly_tool*.py` logged `tiktoken` (`o200k_base` and `cl100k_base`) token counts for every attempt draft (raw and comment-stripped), tool call, verifier error/feedback payload, `SLOC`, verifier/audit latency (`ms`), classified failure categories, and cumulative wall-clock time.

---

## 3. Survey of Experiments & Case Studies (`21` Unseen Tasks)

All `21` tasks were authored freshly for these experiments and verified absent from [`../prover/stdlib/`](../prover/stdlib/), [`../prover/examples/`](../prover/examples/), and `rocq/theories/`.

### 3.1 Experiment 1 (`T1`–`T4` Pilot) & Experiment 4 (Interface Ablation)
Report: [`reports/exp1_exp4_pilot_report.md`](reports/exp1_exp4_pilot_report.md) · Artefacts: [`exp1_pilot/`](exp1_pilot/) (`12` main trials + `2` batch ablations)

| Task | Budget | Specification / Case Study | Polly Static `o200k` | Lean 4 Static (`Ratio`) | Rocq Static (`Ratio`) | Layer-4 / Extraction Check |
| :--- | :---: | :--- | :---: | :---: | :---: | :--- |
| **`T1`** | `[IPV]` | `bxor` & `maj3` truth tables, involution `bxor(a, bxor(a, b)) = b`, ternary De Morgan law | **603** (`1` att) | `2,244` (`3.72×`, `3` att) | `5,170` (`8.57×`, `9` att) | — |
| **`T2`** | `[IPV]` | `PureTree` structural recursion `swap_tree`, `eval_nor`, and invariance `eval_nor(v, swap_tree(t)) = eval_nor(v, t)` | **503** (`1` att) | `15,931` (`31.67×`, `8` att) | *FAIL* (`30,940` inc. @ 15) | Batch ablation `T2_polly_batch`: `2` att, `4,394` vs. `10,110` total w/ prompt |
| **`T3`** | `[IPV]`+`[PV]` | `W2` predicate `has_tt` & classical KPT witness `exists w, forall w*, band(m, has_tt(w*)) = tt -> band(m, has_tt(w)) = tt` | **316** (`1` att) | `3,110` (`9.84×`, `1` att) | `6,728` (`21.29×`, `12` att) | Extracted [`extracted_T3_kpt.py`](exp1_pilot/extracted_T3_kpt.py) (`<= 2` Teacher rounds) |
| **`T4`** | `[IPV]`+`[IS12]` | Constructive Hamming-weight realization `exists (w <=_norm ((n, n), n)), ones_count(w) = n` without `LEM` | **278** (`1` att) | `15,946` (`57.36×`, `4` att) | *FAIL* (`39,430` inc. @ 15) | Extracted [`extracted_T4_witness.py`](exp1_pilot/extracted_T4_witness.py) (`n=0..6` exact); batch ablation `3` att, `4,181` vs. `8,137` |

**Interface Ablation Takeaway (Exp 4)**: Interactive `?` holes drove `100%` (`1/15`) first-attempt verifier convergence in `T2` and `T4`, compared to `2`–`3` attempts in batch-only mode, but roughly doubled total interaction tokens (`10,110` vs. `4,394` on `T2`; `8,137` vs. `4,181` on `T4`, including prompt reads) because `polly inspect` echoes the entire module instead of only the targeted hole context (`IMP-02`).

### 3.2 Experiment 2 (`S1_1`–`S4_3` Stratified 4-Tier & Proof-Complexity Benchmark)
Report: [`reports/exp2_tier_report.md`](reports/exp2_tier_report.md) · Artefacts: [`exp2_stratified/`](exp2_stratified/) (`36` trials + `6` Layer-4 extracted programs)

Experiment 2 tested `3` unseen tasks in each of `4` bounded-arithmetic complexity strata:

| Tier & Budget | Task | Case Study Specification | Polly (`att=1` all 12) | Lean 4 (`mean 9.58 att`) | Rocq (`4/12 passed`) |
| :---: | :--- | :--- | :---: | :---: | :---: |
| **T1** `[IPV]` | **`S1_1`** | 2-to-1 boolean multiplexer `mux2 (sel x y : Two)` equations & `bnot` distribution | **374** str. / **2,901** int. | `1,979` (`5.29×`) / `5,743` (`3` att) | `4,035` (`10.79×`) / `18,532` (`8` att) |
| **T1** `[IPV]` | **`S1_2`** | 1-bit full adder `fa_sum`, `fa_carry (a b cin : Two)` algebraic & De Morgan laws | **1,152** str. / `9,751` int. | `2,035` (`1.77×`) / **5,085** (`0.52×`, `3` att) | `6,688` (`5.81×`) / `20,052` (`9` att) |
| **T1** `[IPV]` | **`S1_3`** | Conditional swap `cond_swap (flag : Two) (p : N1 * N1)` (involution, `fst` sub, norm) | **365** str. / **5,016** int. | `3,607` (`9.88×`) / `18,587` (`7` att) | *FAIL* (*14,069* str. / *127,923* int.) |
| **T2** `[IPV]` | **`S2_1`** | `W2` Cobham recursion `word_parity` & `mask_bits` (`nil`/`cons` + `word_parity_mask`) | **458** str. / **5,010** int. | `12,388` (`27.05×`) / `74,520` (`14` att) | *FAIL* (*32,581* str. / *51,045* int.) |
| **T2** `[IPV]` | **`S2_2`** | `PureTree` `prune_right (bounded_by (t, t))` & `left_depth` (`idem`, `left_depth_prune`) | **350** str. / **2,143** int. | `17,572` (`50.21×`) / `77,363` (`12` att) | *FAIL* (*29,709* str. / *218,660* int.) |
| **T2** `[IPV]` | **`S2_3`** | Tally `N1` Cobham `rep_add (c n : N1)` (`bounded_by (n * c) + n`, `eq_mul`, `hom`) | **232** str. / **821** int. | `7,095` (`30.58×`) / `28,782` (`9` att) | `11,534` (`49.72×`) / `88,304` (`14` att) |
| **T3** `[PV]` | **`S3_1`** | `W2` `zero_count` + KPT protocol `exists y, forall z, zero_count(z) = t -> zero_count(y) = t` | **213** str. / **1,982** int. | `10,506` (`49.32×`) / `60,364` (`11` att) | *FAIL* (*40,717* str. / *79,743* int.) |
| **T3** `[PV]` | **`S3_2`** | `PureTree` `right_height` + KPT `exists y, forall z, right_height(z) = succ(t) -> right_height(y) = succ(t)` | **278** str. / **5,486** int. | `8,430` (`30.32×`) / `35,453` (`9` att) | *FAIL* (*26,062* str. / *138,193* int.) |
| **T3** `[PV]` | **`S3_3`** | `poly_f(x) := x*x + x` + KPT `exists y, forall z, poly_f(z) = c -> poly_f(y) = c` | **240** str. / **730** int. | `2,255` (`9.40×`) / `15,713` (`7` att) | `1,844` (`7.68×`) / `11,527` (`6` att) |
| **T4** `[IS12]` | **`S4_1`** | `triple(q)` + constructive `div3_exists`: `exists q <=_norm n, n = 3q \/ 3q+1 \/ 3q+2` | **569** str. / **6,159** int. | `9,857` (`17.32×`) / `86,646` (`11` att) | *FAIL* (*12,668* str. / *106,860* int.) |
| **T4** `[IS12]` | **`S4_2`** | `PureTree` `spine_len` + constructive `tree_with_spine_exists`: `exists t <=_norm (n+n)+n, spine_len(t) = n` | **243** str. / **3,169** int. | `11,636` (`47.88×`) / `92,653` (`15` att) | *FAIL* (*42,022* str. / *304,824* int.) |
| **T4** `[S12]` | **`S4_3`** | Bounded integer square root (`[IPV] zero_sq_le` + `[S12]` `isqrt_exists`: `exists r <=_norm n, r*r <= n /\ ~(S(r)*S(r) <= n)`) | **464** str. / **5,227** int. | `11,497` (`24.78×`) / `81,307` (`14` att) | *FAIL* (*31,628* str. / *107,062* int.) |

**Tier 3 & 4 Layer-4 Extraction Oracles (`polly extract`)**: All `6` Polly solutions (`S3_1`–`S4_3`) extracted cleanly with `neg_trans=false` (`S4_3` used constructive `by_cases`, yielding tight `muIS^1_2` footprint inference) and passed Python 3 oracle tests (`S3_1` `5/5`, `S3_2` `5/5`, `S3_3` `8/8`, `MAX_ROUNDS=2` in `0.19–0.47 ms`; `S4_1` `11/11` `n=0..10` in `1.79 ms`; `S4_2` `7/7` `n=0..6` in `1.04 ms`). On `S4_3`, [`S4_3_isqrt_exists.py`](exp2_stratified/extracted/S4_3_isqrt_exists.py) and compiled `rustc --edition 2021 -O -D warnings` ([`S4_3_rust_oracle.rs`](exp2_stratified/extracted/S4_3_rust_oracle.rs)) both verified `5/5` cases (`n = 0..4`) in `2,051.9 ms` / `886.3 ms`, while `n >= 5` exceeded test timeouts (`> 13 s` / `> 14.1 s`) due to `8` nested `_bounded_ind_dp` loops emitted from in-proof `by_cases` + `n1_linarith` (`IMP-09`). See [`exp2_stratified/extraction_results_exp2.json`](exp2_stratified/extraction_results_exp2.json).

### 3.3 Experiment 3 (`D1`–`D5` Composition-Depth Scaling Law, `d = 1…5`)
Report: [`reports/exp3_scaling_report.md`](reports/exp3_scaling_report.md) · Artefacts: [`exp3_scaling/`](exp3_scaling/) (`15` trials)

Experiment 3 built a cumulative `5`-stage `[IPV]` recursive pipeline where each stage proves a composition law reusing all prior stages:
1. **`D1` (`d = 1`)**: `neg_bits (w : W2) : W2 bounded_by w` (`d1_comp`: `neg_bits(neg_bits(w)) = w`).
2. **`D2` (`d = 2`)**: `dup_bits (w : W2) : W2 bounded_by (w, w)` (`d2_comp`: `dup_bits(neg_bits(w)) = neg_bits(dup_bits(w))`).
3. **`D3` (`d = 3`)**: `false_run (n : N1) : W2 bounded_by ((n, n), n)` (`d3_comp`: `dup_bits(neg_bits(false_run(n))) = neg_bits(false_run(n + n))`).
4. **`D4` (`d = 4`)**: `keep_tt (w : W2) : W2 bounded_by w` (`d4_comp`: `keep_tt(dup_bits(neg_bits(false_run(n)))) = neg_bits(false_run(n + n))`).
5. **`D5` (`d = 5`)**: `step_cost (w : W2) : N1 bounded_by w` (`d5_comp`: `step_cost(keep_tt(dup_bits(neg_bits(false_run(n))))) = (n + n) + (n + n)`).

**Scaling Results**:
- **Polly (`5/5`, `att = 1` across `d = 1..5`)**: Clean **linear scaling** (`248 -> 466 -> 671 -> 917 -> 1,210` static `o200k` tokens; linear fit `-10.1 + 237.5 * d`, `R^2 = 0.99471`; power-law `241.77 * d^0.970`, `R^2_log = 0.99641`). Unshared Rocq `.v` export size jumped at `d = 3` from `12.75 MB` (`D2`) to `119.63 MB` (`D3`)–`136.41 MB` (`D5`), motivating `IMP-01` DAG `let`-sharing.
- **Direct Lean 4 (`2/5`, cliff at `d = 3`)**: Scaled as `2038.56 * d^2.773` (`2,039` tokens / `15` attempts at `d = 1` $\to$ `13,934` tokens / `11` attempts at `d = 2`), then failed all `15` attempts on `D3`–`D5`, crashing Lean's kernel reduction depth (`maximum recursion depth has been reached`) on `D4` and `D5`.
- **Direct Rocq (`0/5`, cliff at `d = 1`)**: Exhausted all `15` attempts at every depth (`25,120`–`85,936` incomplete static tokens, `1,317,237` interaction tokens).

---

## 4. Deep-Embedding Failure Taxonomy & Unimplemented Polly Backlog

Across all `21` interactive Polly trials, Polly recorded **`0` failed verification attempts**. Across `485` total verification attempts on deep embeddings (`202` Lean 4; `283` Rocq), failures stemmed overwhelmingly from object-syntax encoding mechanics rather than mathematical difficulty:
- **Direct Rocq (`277` failures across `21` tasks)**: Dominated by **`debruijn_or_wf_error`** (`65.3%` in Exp 1, `69.3%` in Exp 3, `64.1%` / `98/153` in Exp 2) from manual `has_type`, `wf_fm`, `wf_ctx`, and `tm_shift`/`tm_subst` proof obligations, passing only on simple boolean/numerical problems (`6/21`) and failing `8/8` multi-sorted `W2`/`PureTree`/`Prod` tasks in Exp 2.
- **Direct Lean 4 (`184` failures across `21` tasks)**: Reflected `checkModule_sound` bypassed manual Rocq tactic goals cleanly on Tiers 1–4 (`18/21` overall), but still spent `47` `debruijn_or_wf_error` + `28` `theory_budget_or_ph_error` attempts in Exp 2 (`27` + `19` in Exp 3) assembling raw `KProof` combinators, and hit `maxRecDepth` kernel crashes at composition depth `d >= 3`.

All empirical improvement opportunities observed across the `65` trials remain **unimplemented** and are tracked in [`reports/polly_improvements_backlog.md`](reports/polly_improvements_backlog.md):

| ID | Priority | Component | Empirical Bottleneck Observed |
| :--- | :---: | :--- | :--- |
| **`IMP-01`** | **P0** | `rocq_bridge/export.rs`, `tactics/rec_def.rs` | Emit DAG `let`-sharing and factored `KP_Lemma` norm proofs to eliminate `120–136 MB` unshared `.v` blowup (`D3`–`D5`) and `20.97 MB` / `130.7 s` `coqc` audits (`S2_2`). |
| **`IMP-02`** | **P1** | `surface/mod.rs` (`polly inspect`) | Add `--holes-only` / `--theorem <name>` so `inspect` stops dumping ~2k-token full modules (`~2×` dynamic tax in Exp 4, `S1_2`, `S3_2`). |
| **`IMP-09`** | **P1** | `extract/dialectica.rs`, `tactics/delta0_lem.rs` | Lower `by_cases` (`delta0_lem`) directly to `HTm::If` and memoize `_bounded_ind_dp` tables so `S4_3` runs past `n = 4` without 8 nested DP loops. |
| **`IMP-03`–`IMP-05`** | **P1** | `tactics/{simplify,cases,rec_def}.rs`, `pretty.rs` | Selective `rec def` equation unfolding (`simp [f_nil, f_cons]`), auto `(D1)` unit normalisation (`u = unit`), and surface pretty-printing in error diagnostics instead of de Bruijn S-expressions. |
| **`IMP-06`–`IMP-08`, `IMP-10`** | **P2** | `tactics/`, `surface/elab.rs` | Auto-try `refl` after `simp`, clearer diagnostics for auto-emitted `rec def` equations, `_` wildcard matching in `rw`/`exact`, and constructive footprint downgrade notices. |

---

## 5. Directory Layout & Reproduction Guide

```text
benchmarks/
├── README.md                              # This survey document
├── lean_env/                              # Axiom-free Lean 4.37.0 kernel port (MuPVLean)
│   ├── lean-toolchain                     # leanprover/lean4:v4.37.0
│   ├── lakefile.lean / lake-manifest.json
│   └── MuPVLean/{Kernel,Basic}.lean       # Deep-embedded kernel & Section 3.3 helpers
├── exp1_pilot/                            # Experiments 1 & 4 (T1–T4 + T2/T4 batch, 14 trials)
│   ├── setup_trials.py, verify_trial.py, polly_tool.py, analyze_pilot.py
│   ├── extracted_T3_kpt.py, extracted_T4_witness.py
│   ├── refs/ref_{polly,polly_batch_only,lean4,rocq}.md
│   ├── trials/<trial_id>/{PROMPT.md,meta.json,attempts.jsonl,tool_calls.jsonl,snapshots/,solution.*}
│   └── results_summary.json
├── exp2_stratified/                       # Experiment 2 (S1_1–S4_3, 36 trials + 6 oracles)
│   ├── setup_exp2.py, verify_exp2.py, polly_tool_exp2.py, extract_exp2.py, analyze_exp2.py
│   ├── refs/ref_{polly,lean4,rocq}.md
│   ├── trials/<trial_id>/{PROMPT.md,meta.json,attempts.jsonl,tool_calls.jsonl,snapshots/,solution.*}
│   ├── extracted/*.{py,rs}                # Layer-4 extracted Python/Rust programs & oracle harness
│   └── results_exp2.json, extraction_results_exp2.json
├── exp3_scaling/                          # Experiment 3 (D1–D5, 15 trials)
│   ├── setup_exp3.py, verify_exp3.py, polly_tool_exp3.py, analyze_exp3.py
│   ├── refs/ref_{polly,lean4,rocq}.md
│   ├── trials/<trial_id>/{PROMPT.md,meta.json,attempts.jsonl,tool_calls.jsonl,snapshots/,solution.*}
│   └── results_exp3.json
├── exp5_pcp/                              # Experiment 5: Pich PCP-in-PV case-study paper & 15 trials
│   ├── README.md, exp5_pcp_report.md
│   ├── paper/{main.pdf,main.tex,references.bib,Makefile}
│   ├── setup_exp5.py, verify_exp5.py, polly_tool_exp5.py, extract_exp5.py, analyze_exp5.py
│   ├── refs/ref_{polly,lean4,rocq}.md
│   ├── trials/<trial_id>/{PROMPT.md,meta.json,attempts.jsonl,tool_calls.jsonl,snapshots/,solution.*}
│   └── results_exp5.json, extraction_results_exp5.json
└── reports/                               # Detailed standalone experiment reports & backlog
    ├── exp1_exp4_pilot_report.md
    ├── exp2_tier_report.md
    ├── exp3_scaling_report.md
    └── polly_improvements_backlog.md
```

*Follow-up Case Study:* A standalone academic writeup and 15-trial benchmark on Ján Pich's PCP-in-`PV` formalisation (unmodified Polly `v0`, bringing the cumulative suite to `80` controlled trials) lives in [`exp5_pcp/`](exp5_pcp/) ([`paper/main.pdf`](exp5_pcp/paper/main.pdf)).

### Reproducing Aggregations & Verifiers

1. **Build prerequisites** (from repository root):
   ```bash
   cargo build --release --manifest-path prover/Cargo.toml
   make rocq-kernel
   (cd benchmarks/lean_env && lake build)   # requires elan + Lean v4.37.0
   ```
2. **Recompute JSON summaries from archived logs** (requires Python 3 + `tiktoken`; `trials/` and `refs/` keep the exact prompts and reference cards seen by the agents so all token counts match deterministically):
   ```bash
   python3 benchmarks/exp1_pilot/analyze_pilot.py
   python3 benchmarks/exp2_stratified/analyze_exp2.py
   python3 benchmarks/exp3_scaling/analyze_exp3.py
   ```
3. **Re-run an individual verifier or Layer-4 oracle** *(note: `verify_*.py` appends a new record to that trial's `attempts.jsonl`, so copy a trial directory before running interactively if you want to keep logs untouched)*:
   ```bash
   python3 benchmarks/exp2_stratified/verify_exp2.py /tmp/copy_of_S4_1_polly
   python3 benchmarks/exp2_stratified/extract_exp2.py
   ```
