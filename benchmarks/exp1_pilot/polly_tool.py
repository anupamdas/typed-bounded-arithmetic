#!/usr/bin/env python3
"""
Logged interactive tool wrapper for Polly trials (inspect / eval / bounds).
Rejects tool calls in batch-only ablation trials (`allow_polly_tools: false`).

Usage:
    polly_tool.py <trial_dir> <inspect|eval|bounds> [args...]
"""

import json
import os
import subprocess
import sys
import time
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

BENCHMARKS_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = BENCHMARKS_DIR.parent
POLLY_BIN = _resolve_polly_bin(REPO_ROOT)
ENC_O200K = tiktoken.get_encoding("o200k_base")
ENC_CL100K = tiktoken.get_encoding("cl100k_base")


def main() -> int:
    if len(sys.argv) < 3:
        print("Usage: polly_tool.py <trial_dir> <inspect|eval|bounds> [args...]", file=sys.stderr)
        return 2

    trial_dir = Path(sys.argv[1]).resolve()
    subcmd = sys.argv[2]
    extra_args = sys.argv[3:]

    if subcmd not in ("inspect", "eval", "bounds"):
        print(f"Unsupported subcommand `{subcmd}`; allowed: inspect, eval, bounds", file=sys.stderr)
        return 2

    meta = json.loads((trial_dir / "meta.json").read_text(encoding="utf-8"))
    if meta["system"] != "polly" or not meta.get("allow_polly_tools", False):
        print(
            f"TOOL ACCESS DENIED for `{meta['trial_id']}` (batch-only condition).",
            file=sys.stderr,
        )
        return 1

    sol_path = trial_dir / meta["solution_file"]
    if not sol_path.is_file():
        print(f"Missing solution file: {sol_path}", file=sys.stderr)
        return 1

    # Reject `--include` / `-I` cheat attempts
    if "-I" in extra_args or "--include" in extra_args:
        print("Anti-cheat: `-I`/`--include` is disallowed.", file=sys.stderr)
        return 1

    draft = sol_path.read_text(encoding="utf-8")
    draft_o200 = len(ENC_O200K.encode(draft, disallowed_special=()))
    draft_cl100 = len(ENC_CL100K.encode(draft, disallowed_special=()))

    cmd = [str(POLLY_BIN), subcmd, str(sol_path), *extra_args]
    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    tool_ms = (time.perf_counter() - t0) * 1000.0
    output = (res.stdout + "\n" + res.stderr).strip()
    if len(output) > 5000:
        output_logged = output[:2500] + "\n...[truncated]...\n" + output[-2000:]
    else:
        output_logged = output

    out_o200 = len(ENC_O200K.encode(output_logged, disallowed_special=()))
    out_cl100 = len(ENC_CL100K.encode(output_logged, disallowed_special=()))

    rec = {
        "ts": time.time(),
        "subcmd": subcmd,
        "extra_args": extra_args,
        "exit_code": res.returncode,
        "tool_ms": round(tool_ms, 2),
        "draft_tokens_o200k": draft_o200,
        "draft_tokens_cl100k": draft_cl100,
        "output_tokens_o200k": out_o200,
        "output_tokens_cl100k": out_cl100,
    }
    log_path = trial_dir / "tool_calls.jsonl"
    with log_path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(rec) + "\n")

    if output_logged:
        print(output_logged)
    return res.returncode


if __name__ == "__main__":
    sys.exit(main())
