#!/usr/bin/env python3
"""
Aggregate static and dynamic automechanization metrics across all 14 pilot trials.
Writes $PILOT_DIR/results_summary.json.
"""

import json
import os
import statistics
import sys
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

PILOT_DIR = Path(__file__).resolve().parent
TRIALS_DIR = PILOT_DIR / "trials"
ENC_O200K = tiktoken.get_encoding("o200k_base")
ENC_CL100K = tiktoken.get_encoding("cl100k_base")


def tok(s: str) -> tuple[int, int]:
    return (
        len(ENC_O200K.encode(s, disallowed_special=())),
        len(ENC_CL100K.encode(s, disallowed_special=())),
    )


def load_jsonl(path: Path) -> list[dict]:
    if not path.is_file():
        return []
    return [json.loads(ln) for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]


def summarize_trial(trial_dir: Path) -> dict:
    meta = json.loads((trial_dir / "meta.json").read_text(encoding="utf-8"))
    prompt_txt = (trial_dir / "PROMPT.md").read_text(encoding="utf-8")
    ref_path = Path(meta["ref_file"])
    if not ref_path.is_absolute():
        ref_path = PILOT_DIR / ref_path
    ref_txt = ref_path.read_text(encoding="utf-8")
    p_o200, p_cl100 = tok(prompt_txt)
    r_o200, r_cl100 = tok(ref_txt)

    attempts = load_jsonl(trial_dir / "attempts.jsonl")
    tools = load_jsonl(trial_dir / "tool_calls.jsonl")

    passed = any(a.get("passed") for a in attempts)
    pass_attempt = next((a["attempt"] for a in attempts if a.get("passed")), None)
    final_rec = attempts[-1] if attempts else {}

    cum_draft_o200 = sum(a.get("raw_tokens_o200k", 0) for a in attempts) + sum(
        t.get("draft_tokens_o200k", 0) for t in tools
    )
    cum_draft_cl100 = sum(a.get("raw_tokens_cl100k", 0) for a in attempts) + sum(
        t.get("draft_tokens_cl100k", 0) for t in tools
    )
    cum_fb_o200 = sum(a.get("feedback_tokens_o200k", 0) for a in attempts) + sum(
        t.get("output_tokens_o200k", 0) for t in tools
    )
    cum_fb_cl100 = sum(a.get("feedback_tokens_cl100k", 0) for a in attempts) + sum(
        t.get("output_tokens_cl100k", 0) for t in tools
    )

    total_interaction_o200 = p_o200 + r_o200 + cum_draft_o200 + cum_fb_o200
    total_interaction_cl100 = p_cl100 + r_cl100 + cum_draft_cl100 + cum_fb_cl100

    verifier_latencies = [a["verifier_ms"] for a in attempts if a.get("verifier_ms", 0.0) > 0.0]
    audit_latencies = [a["audit_ms"] for a in attempts if a.get("audit_ms", 0.0) > 0.0]
    wall_sec = attempts[-1]["elapsed_sec"] if attempts else 0.0

    err_hist: dict[str, int] = {}
    for a in attempts:
        if not a.get("passed"):
            ec = a.get("error_category", "other_error")
            err_hist[ec] = err_hist.get(ec, 0) + 1

    return {
        "trial_id": meta["trial_id"],
        "task": meta["task"],
        "system": meta["system"],
        "allow_polly_tools": meta["allow_polly_tools"],
        "passed": passed,
        "attempts": len(attempts),
        "pass_attempt": pass_attempt,
        "tool_calls": len(tools),
        "wall_sec": round(wall_sec, 2),
        "prompt_tokens_o200k": p_o200,
        "ref_tokens_o200k": r_o200,
        "prompt_plus_ref_o200k": p_o200 + r_o200,
        "final_sloc": final_rec.get("sloc", 0),
        "final_raw_o200k": final_rec.get("raw_tokens_o200k", 0),
        "final_stripped_o200k": final_rec.get("stripped_tokens_o200k", 0),
        "final_raw_cl100k": final_rec.get("raw_tokens_cl100k", 0),
        "final_stripped_cl100k": final_rec.get("stripped_tokens_cl100k", 0),
        "cum_draft_o200k": cum_draft_o200,
        "cum_feedback_o200k": cum_fb_o200,
        "total_interaction_o200k": total_interaction_o200,
        "cum_draft_cl100k": cum_draft_cl100,
        "cum_feedback_cl100k": cum_fb_cl100,
        "total_interaction_cl100k": total_interaction_cl100,
        "mean_verifier_ms": round(statistics.mean(verifier_latencies), 2) if verifier_latencies else 0.0,
        "final_audit_ms": round(audit_latencies[-1], 2) if audit_latencies else 0.0,
        "error_histogram": err_hist,
    }


def main() -> None:
    trial_dirs = sorted(d for d in TRIALS_DIR.iterdir() if d.is_dir())
    rows = [summarize_trial(d) for d in trial_dirs]

    main_rows = [r for r in rows if not r["trial_id"].endswith("_batch")]
    ablation_rows = [r for r in rows if r["trial_id"] in ("T2_polly", "T2_polly_batch", "T4_polly", "T4_polly_batch")]

    by_sys: dict[str, dict] = {}
    for sys_name in ("polly", "rocq", "lean4"):
        srows = [r for r in main_rows if r["system"] == sys_name]
        passed_rows = [r for r in srows if r["passed"]]
        by_sys[sys_name] = {
            "total_trials": len(srows),
            "passed_trials": len(passed_rows),
            "pass_rate": round(len(passed_rows) / len(srows), 3) if srows else 0.0,
            "total_attempts": sum(r["attempts"] for r in srows),
            "mean_attempts_passed": round(statistics.mean(r["attempts"] for r in passed_rows), 2) if passed_rows else None,
            "sum_final_stripped_o200k": sum(r["final_stripped_o200k"] for r in srows),
            "sum_final_stripped_o200k_passed": sum(r["final_stripped_o200k"] for r in passed_rows),
            "sum_final_sloc": sum(r["final_sloc"] for r in srows),
            "sum_cum_draft_o200k": sum(r["cum_draft_o200k"] for r in srows),
            "sum_cum_feedback_o200k": sum(r["cum_feedback_o200k"] for r in srows),
            "sum_total_interaction_o200k": sum(r["total_interaction_o200k"] for r in srows),
            "mean_verifier_ms": round(statistics.mean(r["mean_verifier_ms"] for r in srows if r["mean_verifier_ms"] > 0), 2) if any(r["mean_verifier_ms"] > 0 for r in srows) else 0.0,
            "total_wall_sec": round(sum(r["wall_sec"] for r in srows), 2),
        }

    # Pairwise ratios over tasks passed by both systems
    by_task = {t: {r["system"]: r for r in main_rows if r["task"] == t} for t in ("T1", "T2", "T3", "T4")}
    pairwise = []
    for t, m in sorted(by_task.items()):
        p = m.get("polly")
        r = m.get("rocq")
        l = m.get("lean4")
        entry = {"task": t}
        if p and p["passed"] and r and r["passed"] and p["final_stripped_o200k"] > 0:
            entry["static_rocq_over_polly"] = round(r["final_stripped_o200k"] / p["final_stripped_o200k"], 2)
            entry["draft_rocq_over_polly"] = round(r["cum_draft_o200k"] / max(1, p["cum_draft_o200k"]), 2)
            entry["dynamic_rocq_over_polly"] = round(r["total_interaction_o200k"] / max(1, p["total_interaction_o200k"]), 2)
        if p and p["passed"] and l and l["passed"] and p["final_stripped_o200k"] > 0:
            entry["static_lean4_over_polly"] = round(l["final_stripped_o200k"] / p["final_stripped_o200k"], 2)
            entry["draft_lean4_over_polly"] = round(l["cum_draft_o200k"] / max(1, p["cum_draft_o200k"]), 2)
            entry["dynamic_lean4_over_polly"] = round(l["total_interaction_o200k"] / max(1, p["total_interaction_o200k"]), 2)
        pairwise.append(entry)

    out = {
        "trials": rows,
        "system_summary_main12": by_sys,
        "pairwise_ratios": pairwise,
        "ablation": ablation_rows,
    }
    out_path = PILOT_DIR / "results_summary.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
