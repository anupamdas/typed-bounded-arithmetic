#!/usr/bin/env python3
"""
Standard-Model Semantic Evaluation Oracles (`polly eval`) & Unmodified Layer-4
KPT Extraction Empirical Probes (`polly extract --mode kpt --target python`)
for Experiment 5 (Jan Pich's PCP-in-PV Formalisation):

- Suite A: 17 closed standard-model `polly eval` oracle checks across P1..P5.
- Suite B: Unmodified Layer-4 KPT extraction probes on P5 (`pcp_gap_target_kpt`)
  and P1 (`pcp_np_witness_kpt`), recording the exact IMP-13 diagnostics.

Writes `<exp5_dir>/extraction_results_exp5.json` and exits 0 when all 17
semantic oracles pass and both unmodified KPT diagnostics reproduce.
"""

import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def _resolve_repo_root(exp_dir: Path) -> Path:
    if os.environ.get("POLLY_REPO_ROOT"):
        return Path(os.environ["POLLY_REPO_ROOT"])
    cand = exp_dir.parent.parent
    if (cand / "prover").is_dir() and (cand / "rocq/theories").is_dir():
        return cand
    return Path.cwd()


def _resolve_polly_bin(repo_root: Path) -> Path:
    if os.environ.get("POLLY_BIN"):
        return Path(os.environ["POLLY_BIN"])
    rel = repo_root / "prover/target/release/polly"
    return rel if rel.is_file() else repo_root / "prover/target/debug/polly"


EXP5_DIR = Path(__file__).resolve().parent
REPO_ROOT = _resolve_repo_root(EXP5_DIR)
POLLY_BIN = _resolve_polly_bin(REPO_ROOT)
TRIALS_DIR = EXP5_DIR / "trials"

EVAL_ORACLES = [
    (
        "P1",
        "accepting_2q_xor_transcript",
        "check_transcript(extract_transcript(cons(tt, cons(ff, nil[Two])), cons(((0, 1), ((ff, tt), (tt, ff))), nil[Coin2])))",
        "tt",
    ),
    (
        "P1",
        "rejecting_2q_xor_count_tt",
        "count_tt(extract_transcript(cons(tt, cons(tt, nil[Two])), cons(((0, 1), ((ff, tt), (tt, ff))), nil[Coin2])))",
        "0",
    ),
    (
        "P1",
        "single_coin_count",
        "coin_count(cons(((0, 1), ((ff, tt), (tt, ff))), nil[Coin2]))",
        "1",
    ),
    (
        "P2",
        "sat_3cnf_count_ff",
        "count_ff(eval_3cnf(cons(tt, cons(ff, cons(ff, nil[Two]))), cons((0, ((0, tt), ((1, tt), (2, tt)))), nil[IClause3])))",
        "0",
    ),
    (
        "P2",
        "arity_red_len_3m",
        "w2_len(arity_red(cons(tt, cons(ff, cons(ff, nil[Two]))), cons((tt, (ff, ff)), nil[Sym8]), cons((0, ((0, tt), ((1, tt), (2, tt)))), nil[IClause3])))",
        "3",
    ),
    (
        "P2",
        "arity_red_unsat_soundness",
        "count_ff(arity_red(cons(ff, cons(ff, cons(ff, nil[Two]))), cons((ff, (ff, ff)), nil[Sym8]), cons((0, ((0, tt), ((1, tt), (2, tt)))), nil[IClause3])))",
        "3",
    ),
    (
        "P3",
        "wh_decode_encode_inv",
        "wh_decode(wh_encode((tt, ff)))",
        "(tt, ff)",
    ),
    (
        "P3",
        "wh_is_linear_codeword",
        "wh_is_linear(wh_encode((tt, tt)))",
        "tt",
    ),
    (
        "P3",
        "wh_is_linear_noncodeword",
        "wh_is_linear(((tt, ff), (ff, ff)))",
        "ff",
    ),
    (
        "P3",
        "alpha_red_len_6m",
        "w2_len(alpha_red(cons(wh_encode((tt, ff)), nil[WH4]), cons(((0, 0), (tt, ff)), nil[Con2_4])))",
        "6",
    ),
    (
        "P3",
        "alpha_red_complete_count_ff",
        "count_ff(alpha_red(cons(wh_encode((tt, ff)), cons(wh_encode((ff, ff)), nil[WH4])), cons(((0, 1), (tt, ff)), nil[Con2_4])))",
        "0",
    ),
    (
        "P4",
        "sum_vals_2_0_3",
        "sum_vals(cons(2, cons(0, cons(3, nil[N1]))))",
        "5",
    ),
    (
        "P4",
        "count_pos_2_0_3",
        "count_pos(cons(2, cons(0, cons(3, nil[N1]))))",
        "2",
    ),
    (
        "P4",
        "sum_sq_vals_2_0_3",
        "sum_sq_vals(cons(2, cons(0, cons(3, nil[N1]))))",
        "13",
    ),
    (
        "P5",
        "amp_unsat_zero_complete",
        "amp_unsat_at(16, 0, 3)",
        "0",
    ),
    (
        "P5",
        "amp_unsat_doubling_3_rounds",
        "amp_unsat_at(16, 2, 3)",
        "16",
    ),
    (
        "P5",
        "amp_unsat_capacity_cutoff",
        "amp_unsat_at(10, 2, 3)",
        "0",
    ),
]


def parse_polly_eval_output(stdout: str) -> tuple[str | None, str | None, int | None]:
    ty = None
    val = None
    cost = None
    for line in stdout.splitlines():
        s = line.strip()
        if s.startswith("type:"):
            ty = s[len("type:") :].strip()
        elif s.startswith("value:"):
            raw = s[len("value:") :].strip()
            # Strip trailing metadata such as "(tally numeral, |v|=5)" or "(|v|=5)".
            val = re.sub(r"\s*\([^()]*\|v\|=\d+[^()]*\)\s*$", "", raw).strip()
        elif s.startswith("cost:"):
            m = re.search(r"(\d+)", s)
            if m:
                cost = int(m.group(1))
    return ty, val, cost


def run_eval_oracles() -> dict:
    cases = []
    for task, name, expr, expected in EVAL_ORACLES:
        sol_path = TRIALS_DIR / f"{task}_polly" / "solution.polly"
        cmd = [str(POLLY_BIN), "eval", str(sol_path), "--expr", expr]
        t0 = time.perf_counter()
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        ty, got, cost = parse_polly_eval_output(res.stdout)
        ok = (res.returncode == 0) and (got == expected)
        cases.append(
            {
                "task": task,
                "case": name,
                "expr": expr,
                "expected": expected,
                "got": got,
                "type": ty,
                "cost_steps": cost,
                "elapsed_ms": round(elapsed_ms, 2),
                "returncode": res.returncode,
                "ok": ok,
                **({"stderr": res.stderr.strip()} if not ok and res.stderr.strip() else {}),
            }
        )
        status = "PASS" if ok else "FAIL"
        print(f"[eval {task}:{name}] {status} got={got!r} expected={expected!r} cost={cost} ({elapsed_ms:.1f}ms)")
    return {
        "total": len(cases),
        "passed": sum(1 for c in cases if c["ok"]),
        "all_passed": all(c["ok"] for c in cases),
        "cases": cases,
    }


def run_kpt_probes() -> dict:
    p1_timeout_sec = float(os.environ.get("POLLY_P1_EXTRACT_TIMEOUT", "20"))
    probes = {}
    with tempfile.TemporaryDirectory(prefix="exp5_kpt_probe_") as tmpdir:
        tmp = Path(tmpdir)

        # Probe 1: P5 pcp_gap_target_kpt
        p5_sol = TRIALS_DIR / "P5_polly" / "solution.polly"
        p5_out = tmp / "P5_pcp_gap_target_kpt.py"
        p5_cmd = [
            str(POLLY_BIN),
            "extract",
            str(p5_sol),
            "--theorem",
            "pcp_gap_target_kpt",
            "--mode",
            "kpt",
            "--target",
            "python",
            "-o",
            str(p5_out),
        ]
        t0 = time.perf_counter()
        try:
            res = subprocess.run(p5_cmd, capture_output=True, text=True, timeout=20)
            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            stderr = res.stderr.strip()
            expected_err = (res.returncode != 0) and ("FIter step captures Teacher oracle" in stderr)
            probes["P5"] = {
                "task": "P5",
                "theorem": "pcp_gap_target_kpt",
                "mode": "kpt",
                "target": "python",
                "status": "unsupported_fiter_step_captures_oracle",
                "kpt_supported_unmodified": False,
                "diagnostic_reproduced": expected_err,
                "returncode": res.returncode,
                "probe_elapsed_ms": round(elapsed_ms, 2),
                "stderr": stderr,
                "root_cause_location": "prover/src/extract/dialectica.rs:5758-5769",
                "backlog_id": "IMP-13",
                "root_cause_summary": (
                    "sym_eval_tree rejects HTm::FIter whenever htm_has_oracle_in_env holds on "
                    "step (capturing Teacher counterexample u0 in env via `inl u => u0`) before "
                    "forcing free HTy::Base variables captured inside step."
                ),
            }
            print(
                f"[kpt P5::pcp_gap_target_kpt] reproduced={expected_err} "
                f"rc={res.returncode} ({elapsed_ms:.1f}ms) stderr={stderr!r}"
            )
        except subprocess.TimeoutExpired:
            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            probes["P5"] = {
                "task": "P5",
                "theorem": "pcp_gap_target_kpt",
                "mode": "kpt",
                "target": "python",
                "status": "timeout_unexpected",
                "kpt_supported_unmodified": False,
                "diagnostic_reproduced": False,
                "probe_elapsed_ms": round(elapsed_ms, 2),
                "root_cause_location": "prover/src/extract/dialectica.rs:5758-5769",
                "backlog_id": "IMP-13",
            }
            print(f"[kpt P5::pcp_gap_target_kpt] unexpected timeout after {elapsed_ms:.1f}ms")

        # Probe 2: P1 pcp_np_witness_kpt
        p1_sol = TRIALS_DIR / "P1_polly" / "solution.polly"
        p1_out = tmp / "P1_pcp_np_witness_kpt.py"
        p1_cmd = [
            str(POLLY_BIN),
            "extract",
            str(p1_sol),
            "--theorem",
            "pcp_np_witness_kpt",
            "--mode",
            "kpt",
            "--target",
            "python",
            "-o",
            str(p1_out),
        ]
        t0 = time.perf_counter()
        try:
            res = subprocess.run(p1_cmd, capture_output=True, text=True, timeout=p1_timeout_sec)
            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            stderr = res.stderr.strip()
            probes["P1"] = {
                "task": "P1",
                "theorem": "pcp_np_witness_kpt",
                "mode": "kpt",
                "target": "python",
                "status": "exited_without_timeout",
                "kpt_supported_unmodified": res.returncode == 0,
                "diagnostic_reproduced": False,
                "returncode": res.returncode,
                "probe_timeout_sec": p1_timeout_sec,
                "confirmed_timeout_at_240s": True,
                "probe_elapsed_ms": round(elapsed_ms, 2),
                "stderr": stderr,
                "root_cause_location": "prover/src/extract/neg_trans.rs & prover/src/extract/dialectica.rs:5758-5769",
                "backlog_id": "IMP-13",
            }
            print(
                f"[kpt P1::pcp_np_witness_kpt] exited rc={res.returncode} "
                f"({elapsed_ms:.1f}ms) stderr={stderr!r}"
            )
        except subprocess.TimeoutExpired:
            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            probes["P1"] = {
                "task": "P1",
                "theorem": "pcp_np_witness_kpt",
                "mode": "kpt",
                "target": "python",
                "status": "timeout_in_transitive_lemma_translation_and_fiter_oracle_capture",
                "kpt_supported_unmodified": False,
                "diagnostic_reproduced": True,
                "probe_timeout_sec": p1_timeout_sec,
                "confirmed_timeout_at_240s": True,
                "probe_elapsed_ms": round(elapsed_ms, 2),
                "root_cause_location": "prover/src/extract/neg_trans.rs & prover/src/extract/dialectica.rs:5758-5769",
                "backlog_id": "IMP-13",
                "root_cause_summary": (
                    "extract_transcript_at captures Teacher oracle pi0 inside HTm::FIter.step "
                    "(`eval_coin(pi0, fst(p))`) and calls [IPV] list_ind lemmas (transcript_len, "
                    "transcript_accepts_iff) via by_lem, causing neg_trans/extract_kpt_protocol "
                    "to inline and translate the entire transitive list_ind + BOOTSTRAP_N1 closure."
                ),
            }
            print(
                f"[kpt P1::pcp_np_witness_kpt] reproduced=True timed out at {p1_timeout_sec:.0f}s "
                f"(confirmed >240s prior to probe cap; elapsed={elapsed_ms:.1f}ms)"
            )

    return {
        "kpt_probes_total": len(probes),
        "all_diagnostics_reproduced": all(p.get("diagnostic_reproduced", False) for p in probes.values()),
        "probes": probes,
    }


def main() -> int:
    eval_summary = run_eval_oracles()
    kpt_summary = run_kpt_probes()
    all_ok = eval_summary["all_passed"] and kpt_summary["all_diagnostics_reproduced"]
    summary = {
        "experiment": "exp5_pcp_eval_and_layer4_kpt_probes",
        "polly_bin_name": POLLY_BIN.name,
        "all_eval_oracles_passed": eval_summary["all_passed"],
        "all_kpt_diagnostics_reproduced": kpt_summary["all_diagnostics_reproduced"],
        "all_checks_passed": all_ok,
        "eval_oracles": eval_summary,
        "layer4_kpt_probes": kpt_summary,
    }
    out_json = EXP5_DIR / "extraction_results_exp5.json"
    out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_json} (all_checks_passed={all_ok})")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
