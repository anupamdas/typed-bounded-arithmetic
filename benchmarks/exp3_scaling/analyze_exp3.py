#!/usr/bin/env python3
"""
Aggregate Experiment 3 (Composition-Depth Scaling Law, d = 1..5) metrics,
cross-system compression ratios, and OLS linear / log-log power-law scaling fits.
Writes $EXP3_DIR/results_exp3.json.
"""

import json
import math
import os
import re
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

try:
    import tiktoken
except ModuleNotFoundError as exc:
    _alt_py = os.environ.get("POLLY_BENCH_PYTHON") or str(
        Path(__file__).resolve().parent.parent / ".venv/bin/python3"
    )
    if Path(_alt_py).is_file() and Path(_alt_py).resolve() != Path(sys.executable).resolve():
        os.execv(_alt_py, [_alt_py, *sys.argv])
    raise ModuleNotFoundError(
        "Install tiktoken (`pip install tiktoken`) or set POLLY_BENCH_PYTHON"
    ) from exc

def _resolve_polly_bin(repo_root: Path) -> Path:
    if os.environ.get("POLLY_BIN"):
        return Path(os.environ["POLLY_BIN"])
    rel = repo_root / "prover/target/release/polly"
    return rel if rel.is_file() else repo_root / "prover/target/debug/polly"

EXP3_DIR = Path(__file__).resolve().parent
TRIALS_DIR = EXP3_DIR / "trials"
REFS_DIR = EXP3_DIR / "refs"
BENCHMARKS_DIR = EXP3_DIR.parent
REPO_ROOT = BENCHMARKS_DIR.parent
POLLY_BIN = _resolve_polly_bin(REPO_ROOT)

sys.path.insert(0, str(EXP3_DIR))
import verify_exp3  # noqa: E402

ENC_O200K = tiktoken.get_encoding("o200k_base")
ENC_CL100K = tiktoken.get_encoding("cl100k_base")

DEPTHS = [1, 2, 3, 4, 5]
SYSTEMS = ["polly", "rocq", "lean4"]


def tok(s: str) -> tuple[int, int]:
    return (
        len(ENC_O200K.encode(s, disallowed_special=())),
        len(ENC_CL100K.encode(s, disallowed_special=())),
    )


def load_jsonl(path: Path) -> list[dict]:
    if not path.is_file():
        return []
    return [json.loads(ln) for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]


def parse_or_measure_rocq_export_bytes(task: str, sol_path: Path, pass_feedback: str) -> int | None:
    m = re.search(r"\((\d+)\s+bytes", pass_feedback)
    if m:
        return int(m.group(1))
    if not sol_path.is_file():
        return None
    spec_src = sol_path.read_text(encoding="utf-8") + "\n" + verify_exp3.POLLY_SPEC[task]
    with tempfile.TemporaryDirectory(prefix="exp3_measure_rocq_") as tmp:
        tdir = Path(tmp)
        spec_file = tdir / "spec.polly"
        out_v = tdir / "exported.v"
        spec_file.write_text(spec_src, encoding="utf-8")
        res = verify_exp3.run_pg_bounded(
            [str(POLLY_BIN), "export-rocq", str(spec_file), "-o", str(out_v)],
            cwd=tdir,
            timeout=180,
            max_rss_mb=3500,
        )
        if res.returncode == 0 and out_v.is_file():
            return out_v.stat().st_size
    return None


def ols_linear(xs: list[float], ys: list[float]) -> dict | None:
    n = len(xs)
    if n < 2:
        return None
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    if sxx == 0.0:
        return None
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx
    intercept = my - slope * mx
    sst = sum((y - my) ** 2 for y in ys)
    sse = sum((y - (intercept + slope * x)) ** 2 for x, y in zip(xs, ys))
    r2 = 1.0 - (sse / sst) if sst > 0.0 else 1.0
    return {
        "n": n,
        "depths": xs,
        "intercept": round(intercept, 3),
        "slope": round(slope, 3),
        "r2": round(r2, 5),
    }


def loglog_power_law(xs: list[float], ys: list[float]) -> dict | None:
    pairs = [(math.log(x), math.log(y)) for x, y in zip(xs, ys) if x > 0 and y > 0]
    if len(pairs) < 2:
        return None
    lxs = [p[0] for p in pairs]
    lys = [p[1] for p in pairs]
    fit = ols_linear(lxs, lys)
    if fit is None:
        return None
    return {
        "n": len(pairs),
        "depths": xs,
        "prefactor_c": round(math.exp(fit["intercept"]), 3),
        "alpha": fit["slope"],
        "r2_log": fit["r2"],
    }


def summarize_trial(trial_dir: Path) -> dict:
    meta = json.loads((trial_dir / "meta.json").read_text(encoding="utf-8"))
    task = meta["task"]
    depth = int(meta["depth"])
    sys_name = meta["system"]
    sol_path = trial_dir / meta["solution_file"]
    ref_path = REFS_DIR / f"ref_{sys_name}.md"

    prompt_txt = (trial_dir / "PROMPT.md").read_text(encoding="utf-8")
    ref_txt = ref_path.read_text(encoding="utf-8")
    p_o200, p_cl100 = tok(prompt_txt)
    r_o200, r_cl100 = tok(ref_txt)

    attempts = load_jsonl(trial_dir / "attempts.jsonl")
    tools = load_jsonl(trial_dir / "tool_calls.jsonl")

    pass_rec = next((a for a in attempts if a.get("passed")), None)
    passed = pass_rec is not None
    assert passed or len(attempts) == verify_exp3.MAX_ATTEMPTS, (
        f"Trial {meta['trial_id']} incomplete: passed={passed}, attempts={len(attempts)}"
    )
    last_rec = attempts[-1] if attempts else {}
    static_rec = pass_rec if pass_rec is not None else last_rec

    att_draft_o200 = sum(a.get("raw_tokens_o200k", 0) for a in attempts)
    att_draft_cl100 = sum(a.get("raw_tokens_cl100k", 0) for a in attempts)
    tool_draft_o200 = sum(t.get("draft_tokens_o200k", 0) for t in tools)
    tool_draft_cl100 = sum(t.get("draft_tokens_cl100k", 0) for t in tools)

    cum_draft_o200 = att_draft_o200 + tool_draft_o200
    cum_draft_cl100 = att_draft_cl100 + tool_draft_cl100

    att_fb_o200 = sum(a.get("feedback_tokens_o200k", 0) for a in attempts)
    att_fb_cl100 = sum(a.get("feedback_tokens_cl100k", 0) for a in attempts)
    tool_fb_o200 = sum(t.get("output_tokens_o200k", 0) for t in tools)
    tool_fb_cl100 = sum(t.get("output_tokens_cl100k", 0) for t in tools)

    cum_fb_o200 = att_fb_o200 + tool_fb_o200
    cum_fb_cl100 = att_fb_cl100 + tool_fb_cl100

    total_inter_o200 = cum_draft_o200 + cum_fb_o200
    total_inter_cl100 = cum_draft_cl100 + cum_fb_cl100
    total_with_pr_o200 = p_o200 + r_o200 + total_inter_o200
    total_with_pr_cl100 = p_cl100 + r_cl100 + total_inter_cl100

    ver_lats = [a["verifier_ms"] for a in attempts if a.get("verifier_ms", 0.0) > 0.0]
    aud_lats = [a["audit_ms"] for a in attempts if a.get("audit_ms", 0.0) > 0.0]
    wall_sec = attempts[-1]["elapsed_sec"] if attempts else 0.0

    err_hist: dict[str, int] = {}
    for a in attempts:
        if not a.get("passed"):
            ec = a.get("error_category", "other_error")
            err_hist[ec] = err_hist.get(ec, 0) + 1

    exported_rocq_bytes = None
    if sys_name == "polly" and pass_rec is not None:
        exported_rocq_bytes = parse_or_measure_rocq_export_bytes(
            task, sol_path, pass_rec.get("feedback", "")
        )

    return {
        "trial_id": meta["trial_id"],
        "task": task,
        "depth": depth,
        "system": sys_name,
        "allow_polly_tools": meta["allow_polly_tools"],
        "passed": passed,
        "attempts": len(attempts),
        "pass_attempt": pass_rec["attempt"] if pass_rec is not None else None,
        "tool_calls": len(tools),
        "sloc": pass_rec["sloc"] if pass_rec is not None else None,
        "last_attempt_sloc": last_rec.get("sloc", 0),
        "stripped_tokens_o200k": pass_rec["stripped_tokens_o200k"] if pass_rec is not None else None,
        "stripped_tokens_cl100k": pass_rec["stripped_tokens_cl100k"] if pass_rec is not None else None,
        "raw_tokens_o200k": pass_rec["raw_tokens_o200k"] if pass_rec is not None else None,
        "raw_tokens_cl100k": pass_rec["raw_tokens_cl100k"] if pass_rec is not None else None,
        "last_attempt_stripped_tokens_o200k": static_rec.get("stripped_tokens_o200k", 0),
        "last_attempt_stripped_tokens_cl100k": static_rec.get("stripped_tokens_cl100k", 0),
        "last_attempt_raw_tokens_o200k": static_rec.get("raw_tokens_o200k", 0),
        "prompt_tokens_o200k": p_o200,
        "ref_tokens_o200k": r_o200,
        "prompt_plus_ref_o200k": p_o200 + r_o200,
        "attempt_draft_tokens_o200k": att_draft_o200,
        "tool_draft_tokens_o200k": tool_draft_o200,
        "cumulative_draft_tokens_o200k": cum_draft_o200,
        "cumulative_draft_tokens_cl100k": cum_draft_cl100,
        "cumulative_feedback_tokens_o200k": cum_fb_o200,
        "cumulative_feedback_tokens_cl100k": cum_fb_cl100,
        "total_interaction_tokens_o200k": total_inter_o200,
        "total_interaction_tokens_cl100k": total_inter_cl100,
        "total_interaction_with_prompt_ref_o200k": total_with_pr_o200,
        "total_interaction_with_prompt_ref_cl100k": total_with_pr_cl100,
        "mean_verifier_ms": round(statistics.mean(ver_lats), 2) if ver_lats else 0.0,
        "mean_audit_ms": round(statistics.mean(aud_lats), 2) if aud_lats else 0.0,
        "wall_clock_sec": round(wall_sec, 2),
        "exported_rocq_bytes": exported_rocq_bytes,
        "error_histogram": err_hist,
    }


def main() -> int:
    rows = []
    for d in DEPTHS:
        for sys_name in SYSTEMS:
            tdir = TRIALS_DIR / f"D{d}_{sys_name}"
            rows.append(summarize_trial(tdir))

    # Per-depth comparisons
    by_depth = []
    for d in DEPTHS:
        m = {r["system"]: r for r in rows if r["depth"] == d}
        p, r, l = m["polly"], m["rocq"], m["lean4"]

        def cmp_pair(base: dict, other: dict) -> dict:
            res = {
                "other_passed": other["passed"],
                "censored": not other["passed"],
                "sloc_ratio_exact": None,
                "sloc_ratio_vs_last_attempt": None,
                "stripped_o200k_ratio_exact": None,
                "stripped_o200k_ratio_vs_last_attempt": None,
                "interaction_o200k_ratio_exact": None,
                "interaction_o200k_lower_bound": round(
                    other["total_interaction_tokens_o200k"] / max(1, base["total_interaction_tokens_o200k"]),
                    2,
                ),
                "interaction_with_prompt_ref_o200k_ratio": round(
                    other["total_interaction_with_prompt_ref_o200k"]
                    / max(1, base["total_interaction_with_prompt_ref_o200k"]),
                    2,
                ),
                "draft_o200k_ratio": round(
                    other["cumulative_draft_tokens_o200k"] / max(1, base["cumulative_draft_tokens_o200k"]),
                    2,
                ),
            }
            if base["passed"] and base["sloc"] and other["last_attempt_sloc"]:
                res["sloc_ratio_vs_last_attempt"] = round(other["last_attempt_sloc"] / base["sloc"], 2)
            if base["passed"] and base["stripped_tokens_o200k"]:
                res["stripped_o200k_ratio_vs_last_attempt"] = round(
                    other["last_attempt_stripped_tokens_o200k"] / base["stripped_tokens_o200k"],
                    2,
                )
            if base["passed"] and other["passed"]:
                res["sloc_ratio_exact"] = round(other["sloc"] / base["sloc"], 2)
                res["stripped_o200k_ratio_exact"] = round(
                    other["stripped_tokens_o200k"] / base["stripped_tokens_o200k"],
                    2,
                )
                res["interaction_o200k_ratio_exact"] = res["interaction_o200k_lower_bound"]
            return res

        by_depth.append(
            {
                "depth": d,
                "task": f"D{d}",
                "polly": p,
                "lean4": l,
                "rocq": r,
                "lean4_over_polly": cmp_pair(p, l),
                "rocq_over_polly": cmp_pair(p, r),
            }
        )

    # System aggregates & scaling fits
    system_summary = {}
    for sys_name in SYSTEMS:
        srows = sorted((r for r in rows if r["system"] == sys_name), key=lambda x: x["depth"])
        passed_rows = [r for r in srows if r["passed"]]
        failed_rows = [r for r in srows if not r["passed"]]

        xs_pass = [float(r["depth"]) for r in passed_rows]
        ys_static_pass = [float(r["stripped_tokens_o200k"]) for r in passed_rows]
        ys_sloc_pass = [float(r["sloc"]) for r in passed_rows]
        ys_inter_pass = [float(r["total_interaction_tokens_o200k"]) for r in passed_rows]

        xs_all = [float(r["depth"]) for r in srows]
        ys_last_all = [float(r["last_attempt_stripped_tokens_o200k"]) for r in srows]
        ys_draft_all = [float(r["cumulative_draft_tokens_o200k"]) for r in srows]
        ys_inter_all = [float(r["total_interaction_tokens_o200k"]) for r in srows]

        err_agg: dict[str, int] = {}
        for r in srows:
            for k, v in r["error_histogram"].items():
                err_agg[k] = err_agg.get(k, 0) + v

        system_summary[sys_name] = {
            "passed_count": len(passed_rows),
            "total_count": len(srows),
            "pass_rate": round(len(passed_rows) / len(srows), 3),
            "max_depth_solved": max((r["depth"] for r in passed_rows), default=0),
            "first_failed_depth": min((r["depth"] for r in failed_rows), default=None),
            "total_attempts": sum(r["attempts"] for r in srows),
            "mean_attempts_passed": round(statistics.mean(r["attempts"] for r in passed_rows), 2)
            if passed_rows
            else None,
            "total_tool_calls": sum(r["tool_calls"] for r in srows),
            "sum_passed_sloc": sum(r["sloc"] for r in passed_rows),
            "sum_passed_stripped_o200k": sum(r["stripped_tokens_o200k"] for r in passed_rows),
            "sum_all_last_attempt_sloc": sum(r["last_attempt_sloc"] for r in srows),
            "sum_all_last_attempt_stripped_o200k": sum(r["last_attempt_stripped_tokens_o200k"] for r in srows),
            "sum_cumulative_draft_o200k": sum(r["cumulative_draft_tokens_o200k"] for r in srows),
            "sum_cumulative_feedback_o200k": sum(r["cumulative_feedback_tokens_o200k"] for r in srows),
            "sum_total_interaction_o200k": sum(r["total_interaction_tokens_o200k"] for r in srows),
            "sum_total_interaction_with_prompt_ref_o200k": sum(
                r["total_interaction_with_prompt_ref_o200k"] for r in srows
            ),
            "total_wall_clock_sec": round(sum(r["wall_clock_sec"] for r in srows), 2),
            "error_histogram": err_agg,
            "scaling_fits_passing_only": {
                "static_stripped_o200k": {
                    "linear": ols_linear(xs_pass, ys_static_pass),
                    "power_law": loglog_power_law(xs_pass, ys_static_pass),
                },
                "sloc": {
                    "linear": ols_linear(xs_pass, ys_sloc_pass),
                    "power_law": loglog_power_law(xs_pass, ys_sloc_pass),
                },
                "total_interaction_o200k": {
                    "linear": ols_linear(xs_pass, ys_inter_pass),
                    "power_law": loglog_power_law(xs_pass, ys_inter_pass),
                },
            },
            "scaling_fits_all_depths_including_censored": {
                "last_attempt_stripped_o200k": {
                    "linear": ols_linear(xs_all, ys_last_all),
                    "power_law": loglog_power_law(xs_all, ys_last_all),
                },
                "cumulative_draft_o200k": {
                    "linear": ols_linear(xs_all, ys_draft_all),
                    "power_law": loglog_power_law(xs_all, ys_draft_all),
                },
                "total_interaction_o200k": {
                    "linear": ols_linear(xs_all, ys_inter_all),
                    "power_law": loglog_power_law(xs_all, ys_inter_all),
                },
            },
        }

    out = {
        "experiment": "exp3_composition_depth_scaling",
        "depths": DEPTHS,
        "systems": SYSTEMS,
        "trials": rows,
        "by_depth": by_depth,
        "system_summary": system_summary,
    }
    out_path = EXP3_DIR / "results_exp3.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path} ({len(rows)} trials)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
