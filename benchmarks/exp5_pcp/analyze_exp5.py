#!/usr/bin/env python3
"""
Aggregate Experiment 5 (5-Pillar Mechanisation of Jan Pich's PCP-in-PV
Formalisation across Polly, Direct Lean 4, and Direct Rocq; 15 trials) metrics.
Writes $EXP5_DIR/results_exp5.json.
"""

import json
import math
import os
import re
import statistics
import sys
import tempfile
from pathlib import Path

try:
    import tiktoken
except ModuleNotFoundError as exc:
    _here = Path(__file__).resolve()
    _cands = [
        os.environ.get("POLLY_BENCH_PYTHON") or "",
        str(_here.parent.parent / ".venv/bin/python3"),
        str(_here.parent.parent / "automech_pilot/.venv/bin/python3"),
    ]
    for _alt in _cands:
        if _alt and Path(_alt).is_file() and Path(_alt).resolve() != Path(sys.executable).resolve():
            os.execv(_alt, [_alt, *sys.argv])
    raise ModuleNotFoundError(
        "Install tiktoken (`pip install tiktoken`) or set POLLY_BENCH_PYTHON"
    ) from exc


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
TRIALS_DIR = EXP5_DIR / "trials"
REFS_DIR = EXP5_DIR / "refs"
REPO_ROOT = _resolve_repo_root(EXP5_DIR)
POLLY_BIN = _resolve_polly_bin(REPO_ROOT)

sys.path.insert(0, str(EXP5_DIR))
import verify_exp5  # noqa: E402

ENC_O200K = tiktoken.get_encoding("o200k_base")
ENC_CL100K = tiktoken.get_encoding("cl100k_base")

TASKS = [
    ("P1", "IPV+PV", "PCP(log n, 1) subseteq NP & KPT Transcript Witness (Pich Thm 7.0)"),
    ("P2", "IPV", "3CSP_2 -> 2CSP_8 CL Arity Reduction (Pich Prop 7.9 / n1)"),
    ("P3", "IPV", "Walsh-Hadamard Alphabet Reduction & BLR Gadget (Pich Props 7.6-7.7 / cc2+prox)"),
    ("P4", "IPV", "Discrete Cauchy-Schwarz & Paley-Zygmund Second Moment (Pich Props 6.2 & 7.8(2) / stat)"),
    ("P5", "IPV+PV", "Log-Iterated CL Gap-Doubling & Query Repetition -> Pich Thm 7"),
]
SYSTEMS = ["polly", "lean4", "rocq"]
QUOTA_PAUSE_GAP_SEC = 3600.0


def tok(s: str) -> tuple[int, int]:
    return (
        len(ENC_O200K.encode(s, disallowed_special=())),
        len(ENC_CL100K.encode(s, disallowed_special=())),
    )


def geomean(xs: list[float]) -> float | None:
    pos = [x for x in xs if x > 0]
    if not pos:
        return None
    return math.exp(sum(math.log(x) for x in pos) / len(pos))


def load_jsonl(path: Path) -> list[dict]:
    if not path.is_file():
        return []
    return [json.loads(ln) for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]


def compute_active_wall_sec(attempts: list[dict], tools: list[dict]) -> tuple[float, float]:
    raw_wall = attempts[-1]["elapsed_sec"] if attempts else 0.0
    events = sorted(
        [t["ts"] for t in tools if "ts" in t]
        + [a["start_ts"] for a in attempts[:1] if "start_ts" in a]
        + [a["ts"] for a in attempts if "ts" in a]
    )
    if len(events) < 2:
        return raw_wall, raw_wall
    paused = 0.0
    for t0, t1 in zip(events, events[1:]):
        gap = t1 - t0
        if gap > QUOTA_PAUSE_GAP_SEC:
            paused += gap
    span = events[-1] - events[0]
    active = max(raw_wall if paused == 0.0 else 0.0, span - paused)
    return active, raw_wall


def parse_or_measure_rocq_export_bytes(task: str, sol_path: Path, pass_feedback: str) -> int | None:
    m = re.search(r"\((\d+)\s+bytes", pass_feedback)
    if m:
        return int(m.group(1))
    if not sol_path.is_file():
        return None
    spec_src = sol_path.read_text(encoding="utf-8") + "\n" + verify_exp5.POLLY_SPEC[task]
    with tempfile.TemporaryDirectory(prefix="exp5_measure_rocq_") as tmp:
        tdir = Path(tmp)
        spec_file = tdir / "spec.polly"
        out_v = tdir / "exported.v"
        spec_file.write_text(spec_src, encoding="utf-8")
        res = verify_exp5.run_pg_bounded(
            [str(POLLY_BIN), "export-rocq", str(spec_file), "-o", str(out_v)],
            cwd=tdir,
            timeout=180,
            max_rss_mb=3500,
        )
        if res.returncode == 0 and out_v.is_file():
            return out_v.stat().st_size
    return None


def summarize_trial(trial_dir: Path, title: str) -> dict:
    meta = json.loads((trial_dir / "meta.json").read_text(encoding="utf-8"))
    task = meta["task"]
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
    assert passed or len(attempts) == verify_exp5.MAX_ATTEMPTS, (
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

    sum_verifier_ms = sum(a.get("verifier_ms", 0.0) for a in attempts)
    sum_audit_ms = sum(a.get("audit_ms", 0.0) for a in attempts)
    ver_lats = [a["verifier_ms"] for a in attempts if a.get("verifier_ms", 0.0) > 0.0]
    aud_lats = [a["audit_ms"] for a in attempts if a.get("audit_ms", 0.0) > 0.0]
    active_wall_sec, raw_wall_sec = compute_active_wall_sec(attempts, tools)

    err_hist: dict[str, int] = {}
    for a in attempts:
        if not a.get("passed"):
            ec = a.get("error_category", "other_error")
            err_hist[ec] = err_hist.get(ec, 0) + 1

    exported_rocq_bytes = None
    full_coqc_audited = None
    if sys_name == "polly" and pass_rec is not None:
        exported_rocq_bytes = parse_or_measure_rocq_export_bytes(
            task, sol_path, pass_rec.get("feedback", "")
        )
        full_coqc_audited = (
            exported_rocq_bytes is not None
            and exported_rocq_bytes <= verify_exp5.FULL_COQC_MAX_BYTES
        )

    return {
        "trial_id": meta["trial_id"],
        "task": task,
        "title": title,
        "budget": meta["budget"],
        "system": sys_name,
        "allow_polly_tools": meta["allow_polly_tools"],
        "passed": passed,
        "first_shot_pass": bool(passed and pass_rec["attempt"] == 1),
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
        "final_verifier_ms": round(pass_rec["verifier_ms"], 2) if pass_rec is not None else None,
        "final_audit_ms": round(pass_rec["audit_ms"], 2) if pass_rec is not None else None,
        "sum_verifier_ms": round(sum_verifier_ms, 2),
        "sum_audit_ms": round(sum_audit_ms, 2),
        "mean_verifier_ms": round(statistics.mean(ver_lats), 2) if ver_lats else 0.0,
        "mean_audit_ms": round(statistics.mean(aud_lats), 2) if aud_lats else 0.0,
        "wall_clock_sec": round(active_wall_sec, 2),
        "raw_calendar_span_sec": round(raw_wall_sec, 2),
        "exported_rocq_bytes": exported_rocq_bytes,
        "full_coqc_audited": full_coqc_audited,
        "error_histogram": err_hist,
    }


def cmp_pair(base: dict, other: dict) -> dict:
    res = {
        "other_passed": other["passed"],
        "censored": not other["passed"],
        "sloc_ratio_exact": None,
        "sloc_ratio_vs_last_attempt": None,
        "stripped_o200k_ratio_exact": None,
        "stripped_o200k_ratio_vs_last_attempt": None,
        "stripped_cl100k_ratio_exact": None,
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
        res["stripped_cl100k_ratio_exact"] = round(
            other["stripped_tokens_cl100k"] / base["stripped_tokens_cl100k"],
            2,
        )
        res["interaction_o200k_ratio_exact"] = res["interaction_o200k_lower_bound"]
    return res


def agg_group(rows: list[dict]) -> dict:
    n = len(rows)
    passed_rows = [r for r in rows if r["passed"]]
    failed_rows = [r for r in rows if not r["passed"]]

    err_hist: dict[str, int] = {}
    for r in rows:
        for k, v in r["error_histogram"].items():
            err_hist[k] = err_hist.get(k, 0) + v

    rocq_bytes = [r["exported_rocq_bytes"] for r in passed_rows if r["exported_rocq_bytes"] is not None]

    return {
        "trials": n,
        "passed": len(passed_rows),
        "failed": len(failed_rows),
        "pass_rate_pct": round(100.0 * len(passed_rows) / n, 1) if n else 0.0,
        "first_shot_passes": sum(1 for r in rows if r["first_shot_pass"]),
        "first_shot_rate_pct": round(100.0 * sum(1 for r in rows if r["first_shot_pass"]) / n, 1) if n else 0.0,
        "mean_attempts_all": round(statistics.mean(r["attempts"] for r in rows), 2) if rows else None,
        "median_attempts_all": statistics.median(r["attempts"] for r in rows) if rows else None,
        "mean_attempts_passing": round(statistics.mean(r["attempts"] for r in passed_rows), 2) if passed_rows else None,
        "mean_sloc_passing": round(statistics.mean(r["sloc"] for r in passed_rows), 1) if passed_rows else None,
        "sum_sloc_passing": sum(r["sloc"] for r in passed_rows),
        "sum_sloc_last_attempt_all": sum(r["last_attempt_sloc"] for r in rows),
        "mean_stripped_o200k_passing": round(statistics.mean(r["stripped_tokens_o200k"] for r in passed_rows), 1) if passed_rows else None,
        "sum_stripped_o200k_passing": sum(r["stripped_tokens_o200k"] for r in passed_rows),
        "sum_stripped_cl100k_passing": sum(r["stripped_tokens_cl100k"] for r in passed_rows),
        "sum_last_attempt_stripped_o200k_all": sum(r["last_attempt_stripped_tokens_o200k"] for r in rows),
        "sum_last_attempt_stripped_cl100k_all": sum(r["last_attempt_stripped_tokens_cl100k"] for r in rows),
        "mean_last_attempt_stripped_o200k_all": round(statistics.mean(r["last_attempt_stripped_tokens_o200k"] for r in rows), 1) if rows else None,
        "sum_interaction_o200k_passing": sum(r["total_interaction_tokens_o200k"] for r in passed_rows),
        "sum_interaction_o200k_all": sum(r["total_interaction_tokens_o200k"] for r in rows),
        "mean_interaction_o200k_all": round(statistics.mean(r["total_interaction_tokens_o200k"] for r in rows), 1) if rows else None,
        "sum_interaction_cl100k_all": sum(r["total_interaction_tokens_cl100k"] for r in rows),
        "sum_interaction_with_prompt_ref_o200k_all": sum(r["total_interaction_with_prompt_ref_o200k"] for r in rows),
        "sum_interaction_with_prompt_ref_cl100k_all": sum(r["total_interaction_with_prompt_ref_cl100k"] for r in rows),
        "sum_tool_calls": sum(r["tool_calls"] for r in rows),
        "sum_verifier_ms_all": round(sum(r["sum_verifier_ms"] for r in rows), 2),
        "sum_audit_ms_all": round(sum(r["sum_audit_ms"] for r in rows), 2),
        "mean_wall_clock_sec": round(statistics.mean(r["wall_clock_sec"] for r in rows), 1) if rows else None,
        "sum_wall_clock_sec": round(sum(r["wall_clock_sec"] for r in rows), 1),
        "exported_rocq_bytes_total": sum(rocq_bytes) if rocq_bytes else None,
        "exported_rocq_bytes_max": max(rocq_bytes) if rocq_bytes else None,
        "error_histogram": err_hist,
    }


def pair_agg(rows: list[dict], sys_name: str) -> dict:
    tasks = sorted({r["task"] for r in rows})
    by_t = {}
    for t in tasks:
        sub = {r["system"]: r for r in rows if r["task"] == t}
        if "polly" in sub and sys_name in sub:
            by_t[t] = (sub["polly"], sub[sys_name])

    matched = [(p, o) for p, o in by_t.values() if p["passed"] and o["passed"]]
    all_pairs = list(by_t.values())

    out = {
        "tasks_total": len(all_pairs),
        "matched_pass_tasks": [p["task"] for p, _ in matched],
        "matched_pass_count": len(matched),
    }

    if matched:
        p_str = sum(p["stripped_tokens_o200k"] for p, _ in matched)
        o_str = sum(o["stripped_tokens_o200k"] for _, o in matched)
        p_str_cl = sum(p["stripped_tokens_cl100k"] for p, _ in matched)
        o_str_cl = sum(o["stripped_tokens_cl100k"] for _, o in matched)
        p_int = sum(p["total_interaction_tokens_o200k"] for p, _ in matched)
        o_int = sum(o["total_interaction_tokens_o200k"] for _, o in matched)
        p_sloc = sum(p["sloc"] for p, _ in matched)
        o_sloc = sum(o["sloc"] for _, o in matched)
        per_str = [o["stripped_tokens_o200k"] / p["stripped_tokens_o200k"] for p, o in matched]
        per_int = [o["total_interaction_tokens_o200k"] / p["total_interaction_tokens_o200k"] for p, o in matched]
        out["matched_sum_sloc_ratio"] = round(o_sloc / p_sloc, 2)
        out["matched_sum_stripped_o200k_ratio"] = round(o_str / p_str, 2)
        out["matched_sum_stripped_cl100k_ratio"] = round(o_str_cl / p_str_cl, 2)
        out["matched_sum_interaction_o200k_ratio"] = round(o_int / p_int, 2)
        out["matched_geomean_stripped_o200k_ratio"] = round(geomean(per_str) or 0.0, 2)
        out["matched_mean_stripped_o200k_ratio"] = round(statistics.mean(per_str), 2)
        out["matched_median_stripped_o200k_ratio"] = round(statistics.median(per_str), 2)
        out["matched_geomean_interaction_o200k_ratio"] = round(geomean(per_int) or 0.0, 2)
        out["matched_mean_interaction_o200k_ratio"] = round(statistics.mean(per_int), 2)
        out["matched_median_interaction_o200k_ratio"] = round(statistics.median(per_int), 2)

    if all_pairs:
        p_str_all = sum(p["last_attempt_stripped_tokens_o200k"] for p, _ in all_pairs)
        o_str_all = sum(o["last_attempt_stripped_tokens_o200k"] for _, o in all_pairs)
        p_int_all = sum(p["total_interaction_tokens_o200k"] for p, _ in all_pairs)
        o_int_all = sum(o["total_interaction_tokens_o200k"] for _, o in all_pairs)
        p_pr_all = sum(p["total_interaction_with_prompt_ref_o200k"] for p, _ in all_pairs)
        o_pr_all = sum(o["total_interaction_with_prompt_ref_o200k"] for _, o in all_pairs)
        p_sloc_all = sum(p["last_attempt_sloc"] for p, _ in all_pairs)
        o_sloc_all = sum(o["last_attempt_sloc"] for _, o in all_pairs)
        out["all_tasks_censored_sum_sloc_ratio"] = round(o_sloc_all / p_sloc_all, 2)
        out["all_tasks_censored_sum_stripped_o200k_ratio"] = round(o_str_all / p_str_all, 2)
        out["all_tasks_censored_sum_interaction_o200k_ratio"] = round(o_int_all / p_int_all, 2)
        out["all_tasks_censored_sum_interaction_with_pr_o200k_ratio"] = round(o_pr_all / p_pr_all, 2)

    return out


def main() -> int:
    rows = []
    for task, _, title in TASKS:
        for sys_name in SYSTEMS:
            rows.append(summarize_trial(TRIALS_DIR / f"{task}_{sys_name}", title))

    by_task = []
    for task, budget, title in TASKS:
        m = {r["system"]: r for r in rows if r["task"] == task}
        p, l, r = m["polly"], m["lean4"], m["rocq"]
        by_task.append({
            "task": task,
            "title": title,
            "budget": budget,
            "polly": p,
            "lean4": l,
            "rocq": r,
            "lean4_over_polly": cmp_pair(p, l),
            "rocq_over_polly": cmp_pair(p, r),
        })

    overall = {
        "systems": {s: agg_group([r for r in rows if r["system"] == s]) for s in SYSTEMS},
        "lean4_over_polly": pair_agg(rows, "lean4"),
        "rocq_over_polly": pair_agg(rows, "rocq"),
    }

    summary = {
        "experiment": "exp5_pcp_in_pv_pich",
        "reference_paper": "Jan Pich, 'Logical strength of complexity theory and a formalization of the PCP theorem in bounded arithmetic', LMCS 11(2:8), 2015 (arXiv:1412.3246)",
        "max_attempts": verify_exp5.MAX_ATTEMPTS,
        "full_coqc_max_bytes": verify_exp5.FULL_COQC_MAX_BYTES,
        "overall": overall,
        "by_task": by_task,
        "trials": rows,
    }

    out_path = EXP5_DIR / "results_exp5.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")

    for s in SYSTEMS:
        ov = overall["systems"][s]
        print(
            f"[{s:5s}] pass={ov['passed']}/{ov['trials']} ({ov['pass_rate_pct']}%) "
            f"first_shot={ov['first_shot_passes']}/{ov['trials']} mean_att={ov['mean_attempts_all']} "
            f"pass_str_o200={ov['sum_stripped_o200k_passing']} all_last_o200={ov['sum_last_attempt_stripped_o200k_all']} "
            f"all_inter_o200={ov['sum_interaction_o200k_all']} wall_s={ov['sum_wall_clock_sec']}"
        )
    print("Lean4 / Polly:", json.dumps(overall["lean4_over_polly"]))
    print("Rocq  / Polly:", json.dumps(overall["rocq_over_polly"]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
