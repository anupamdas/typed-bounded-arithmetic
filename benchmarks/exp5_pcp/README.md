# Experiment 5: Pich's PCP-in-`PV` Automechanisation Case Study

> *Prepared for Anupam Das by Antigravity* — School of Computer Science, University of Birmingham, United Kingdom

This self-contained subfolder archives the academic case-study writeup, full experimental report, raw `tiktoken` telemetry, standard-model semantic oracles, Layer-4 KPT probes, verification harnesses, reference cards, and all **15 blinded trial workspaces** (`P1`–`P5` × Polly, Direct Lean 4, Direct Rocq) for our 5-pillar mechanisation of Ján Pich's formalisation of Dinur's PCP theorem in `PV` (*LMCS* Vol. 11(2:8), 2015, `arXiv:1412.3246`, Sections 6–7).

All trials ran under a strict zero-`import` / zero-axiom floor on **unmodified Polly Version 0 (`v0`)** prior to the `v0.1` (`0.1.0-alpha`) ergonomic and DAG-export upgrades merged in PR #14.

## Key Artefacts

- **Academic Case-Study Paper**: [`paper/main.pdf`](paper/main.pdf) (12 pages, A4, compiled from [`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib), and [`paper/Makefile`](paper/Makefile))
- **Technical Experiment Report**: [`exp5_pcp_report.md`](exp5_pcp_report.md)
- **Aggregated Telemetry & Oracles**: [`results_exp5.json`](results_exp5.json) · [`extraction_results_exp5.json`](extraction_results_exp5.json)
- **Blinded Trial Workspaces & Reference Cards**: [`trials/`](trials/) (`P1`–`P5` × `{polly, lean4, rocq}`) · [`refs/`](refs/) (`ref_{polly,lean4,rocq}.md`)
- **Harness & Reproduction Scripts**: [`setup_exp5.py`](setup_exp5.py) · [`verify_exp5.py`](verify_exp5.py) · [`polly_tool_exp5.py`](polly_tool_exp5.py) · [`extract_exp5.py`](extract_exp5.py) · [`analyze_exp5.py`](analyze_exp5.py)

## Headline Results (`P1`–`P5`, 15 Blinded Trials)

| System | Pass Rate | 1st-Shot | Attempts (mean) | Static `o200k` *(pass / all-last)* | Dynamic `o200k` *(no p+r)* | vs. Polly *(matched static \| dyn.)* |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Polly (`v0`)** | **5/5 (100%)** | **4/5 (80%)** | **7** (`1.40`) | **53,814** / 53,814 | **1,260,414**† | — |
| **Direct Lean 4** (`MuPVLean`) | **5/5 (100%)** | 0/5 (0%) | 25 (`5.00`) | 259,059 / 259,059 | 1,372,493 | **4.81×** sum (**5.59×** gm) \| 1.09× sum (**2.00×** gm) |
| **Direct Rocq** (`MuPV`) | 4/5 (80%) | 0/5 (0%) | 57 (`11.40`) | 233,261 / *334,423* | 2,731,820 pass / *4,249,924* all | **7.69×** sum (**9.37×** gm) \| **12.63×** sum (**11.08×** gm) |

*†`974,411` (`93.3%`) of `P3_polly`'s `1,044,138` dynamic tokens came from `56` full-module `polly inspect` calls echoing the `1,679`-line draft on every `?`-hole query (`IMP-02`). All `17/17` closed standard-model `polly eval` oracle checks pass; Layer-4 KPT probes document `IMP-13` at `prover/src/extract/dialectica.rs:5758-5769`.*

## Reproducing Paper, Telemetry & Oracles

```bash
# Rebuild the standalone academic case-study PDF
make -C benchmarks/exp5_pcp/paper pdf

# Recompute results_exp5.json deterministically from archived logs (requires tiktoken)
python3 benchmarks/exp5_pcp/analyze_exp5.py

# Re-run the 17 standard-model `polly eval` oracles and 2 Layer-4 KPT probes
python3 benchmarks/exp5_pcp/extract_exp5.py
```
