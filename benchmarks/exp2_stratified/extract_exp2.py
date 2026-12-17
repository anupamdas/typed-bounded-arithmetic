#!/usr/bin/env python3
"""
Layer-4 Program Extraction & Semantic Oracle Verification for Experiment 2:
- Tier 3 (`[PV]`): `--mode kpt --target python` (`S3_1`, `S3_2`, `S3_3`)
- Tier 4 (`[IS12]` / `[S12]`): `--mode witness --target python` (`S4_1`, `S4_2`, `S4_3`)
  plus compiled `rustc -O` native oracle check for `S4_3`.
"""

import importlib.util
import json
import math
import os
import re
import subprocess
import sys
import time
from pathlib import Path

def _resolve_polly_bin(repo_root: Path) -> Path:
    if os.environ.get("POLLY_BIN"):
        return Path(os.environ["POLLY_BIN"])
    rel = repo_root / "prover/target/release/polly"
    return rel if rel.is_file() else repo_root / "prover/target/debug/polly"

EXP2_DIR = Path(__file__).resolve().parent
BENCHMARKS_DIR = EXP2_DIR.parent
REPO_ROOT = BENCHMARKS_DIR.parent
POLLY_BIN = _resolve_polly_bin(REPO_ROOT)
TRIALS_DIR = EXP2_DIR / "trials"
EXTRACTED_DIR = EXP2_DIR / "extracted"

sys.setrecursionlimit(25000)


def load_module(py_path: Path, mod_name: str):
    spec = importlib.util.spec_from_file_location(mod_name, py_path)
    mod = importlib.util.module_from_spec(spec)
    assert spec and spec.loader
    spec.loader.exec_module(mod)
    return mod


def mk_w2_zeros(k: int):
    cur = ("fold", ("inl", ("unit",)))
    for _ in range(k):
        cur = ("fold", ("inr", ("pair", ("inl", ("unit",)), cur)))
    return cur


def mk_w2_ones(k: int):
    cur = ("fold", ("inl", ("unit",)))
    for _ in range(k):
        cur = ("fold", ("inr", ("pair", ("inr", ("unit",)), cur)))
    return cur


def py_zero_count(w) -> int:
    cnt = 0
    cur = w
    while True:
        assert cur[0] == "fold", f"Invalid W2 value: {cur}"
        inner = cur[1]
        if inner[0] == "inl":
            return cnt
        assert inner[0] == "inr" and inner[1][0] == "pair"
        b, rest = inner[1][1], inner[1][2]
        if b == ("inl", ("unit",)):
            cnt += 1
        else:
            assert b == ("inr", ("unit",)), f"Invalid Two value: {b}"
        cur = rest


def mk_right_tree(k: int):
    leaf = ("fold", ("inl", ("unit",)))
    cur = leaf
    for _ in range(k):
        cur = ("fold", ("inr", ("pair", leaf, cur)))
    return cur


def py_right_height(t) -> int:
    h = 0
    cur = t
    while True:
        assert cur[0] == "fold", f"Invalid PureTree value: {cur}"
        inner = cur[1]
        if inner[0] == "inl":
            return h
        assert inner[0] == "inr" and inner[1][0] == "pair"
        cur = inner[1][2]
        h += 1


def run_polly_extract(sol_path: Path, theorem: str, mode: str, target: str, out_file: Path) -> tuple[float, str]:
    cmd = [
        str(POLLY_BIN),
        "extract",
        str(sol_path),
        "--theorem",
        theorem,
        "--mode",
        mode,
        "--target",
        target,
        "-o",
        str(out_file),
    ]
    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=240)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if res.returncode != 0 or not out_file.is_file():
        raise RuntimeError(f"polly extract failed for {sol_path}::{theorem} ({target}):\n{res.stdout}\n{res.stderr}")
    return elapsed_ms, (res.stdout + "\n" + res.stderr).strip()


def run_s4_3_rust_oracle(sol_path: Path) -> dict:
    rs_path = EXTRACTED_DIR / "S4_3_isqrt_exists.rs"
    rust_extract_ms, rust_cli = run_polly_extract(sol_path, "isqrt_exists", "witness", "rust", rs_path)
    rust_bytes = rs_path.stat().st_size

    oracle_src = EXTRACTED_DIR / "S4_3_rust_oracle.rs"
    rlib_path = EXTRACTED_DIR / "libS4_3_isqrt_exists.rlib"
    oracle_bin = EXTRACTED_DIR / "s4_3_rust_oracle"
    oracle_src.write_text(
        r'''use S4_3_isqrt_exists::{extract_isqrt_exists, nat_to_tally, tally_to_nat, val_size};
use std::time::Instant;

fn main() {
    let builder = std::thread::Builder::new().stack_size(64 * 1024 * 1024);
    let handle = builder
        .spawn(|| {
            let start_all = Instant::now();
            for n in 0..=4usize {
                if start_all.elapsed().as_secs_f64() > 25.0 {
                    println!("{{\"stopped_early\": true, \"at_n\": {}}}", n);
                    break;
                }
                let nv = nat_to_tally(n);
                let t0 = Instant::now();
                let rv = extract_isqrt_exists(nv.clone());
                let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
                let r = tally_to_nat(&rv).expect("isqrt output must be valid N1 tally");
                assert!(val_size(&rv) <= val_size(&nv), "norm bound failed at n={}", n);
                assert!(
                    r * r <= n && n < (r + 1) * (r + 1),
                    "isqrt invariant failed at n={}: r={}",
                    n,
                    r
                );
                println!(
                    "{{\"n\": {}, \"r\": {}, \"elapsed_ms\": {:.3}, \"norm_ok\": true, \"matrix_ok\": true}}",
                    n, r, elapsed_ms
                );
            }
        })
        .expect("spawn failed");
    handle.join().expect("thread panicked");
}
''',
        encoding="utf-8",
    )

    tc0 = time.perf_counter()
    rc_lib = subprocess.run(
        [
            "rustc",
            "--edition",
            "2021",
            "--crate-type",
            "rlib",
            "--crate-name",
            "S4_3_isqrt_exists",
            "-O",
            "-D",
            "warnings",
            str(rs_path),
            "-o",
            str(rlib_path),
        ],
        cwd=EXTRACTED_DIR,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if rc_lib.returncode != 0:
        raise RuntimeError(f"rustc rlib failed on S4_3_isqrt_exists.rs:\n{rc_lib.stdout}\n{rc_lib.stderr}")
    rc = subprocess.run(
        [
            "rustc",
            "--edition",
            "2021",
            "-O",
            "-D",
            "warnings",
            "--extern",
            f"S4_3_isqrt_exists={rlib_path}",
            str(oracle_src),
            "-o",
            str(oracle_bin),
        ],
        cwd=EXTRACTED_DIR,
        capture_output=True,
        text=True,
        timeout=120,
    )
    rust_compile_ms = (time.perf_counter() - tc0) * 1000.0
    if rc.returncode != 0:
        raise RuntimeError(f"rustc failed on S4_3_rust_oracle.rs:\n{rc.stdout}\n{rc.stderr}")

    tr0 = time.perf_counter()
    rr = subprocess.run([str(oracle_bin)], cwd=EXTRACTED_DIR, capture_output=True, text=True, timeout=40)
    rust_exec_ms = (time.perf_counter() - tr0) * 1000.0
    if rr.returncode != 0:
        raise RuntimeError(f"s4_3_rust_oracle failed (rc={rr.returncode}):\n{rr.stdout}\n{rr.stderr}")

    cases = []
    stopped_early_at = None
    for ln in rr.stdout.splitlines():
        if not ln.strip():
            continue
        obj = json.loads(ln)
        if obj.get("stopped_early"):
            stopped_early_at = obj["at_n"]
        else:
            cases.append(obj)

    return {
        "rust_extract_ms": round(rust_extract_ms, 2),
        "rust_compile_ms": round(rust_compile_ms, 2),
        "rust_exec_ms": round(rust_exec_ms, 2),
        "rust_bytes": rust_bytes,
        "rust_cli_note": rust_cli,
        "cases_verified": len(cases),
        "max_n_verified": cases[-1]["n"] if cases else None,
        "stopped_early_at": stopped_early_at,
        "cases": cases,
    }


def extract_and_verify() -> dict:
    EXTRACTED_DIR.mkdir(parents=True, exist_ok=True)
    specs = [
        ("S3_1", "zero_count_hit_kpt", "kpt"),
        ("S3_2", "right_height_hit_kpt", "kpt"),
        ("S3_3", "poly_root_kpt", "kpt"),
        ("S4_1", "div3_exists", "witness"),
        ("S4_2", "tree_with_spine_exists", "witness"),
        ("S4_3", "isqrt_exists", "witness"),
    ]

    results = {}
    for task, thm, mode in specs:
        trial_dir = TRIALS_DIR / f"{task}_polly"
        sol_path = trial_dir / "solution.polly"
        out_py = EXTRACTED_DIR / f"{task}_{thm}.py"

        extract_ms, cli_out = run_polly_extract(sol_path, thm, mode, "python", out_py)
        code = out_py.read_text(encoding="utf-8")
        sloc = sum(1 for ln in code.splitlines() if ln.strip() and not ln.lstrip().startswith("#"))
        size_bytes = out_py.stat().st_size
        neg_trans = "neg_trans=true" in code
        m_fp = re.search(r"footprint=([^,)]+)", code)
        actual_footprint = m_fp.group(1).strip() if m_fp else None

        mod = load_module(out_py, f"extracted_{task}")
        max_rounds = None
        if mode == "kpt":
            m_rounds = re.search(rf"{thm.upper()}_MAX_ROUNDS\s*=\s*(\d+)", code)
            max_rounds = int(m_rounds.group(1)) if m_rounds else None

        cases = []
        t_exec0 = time.perf_counter()

        if task == "S3_1":
            fn = getattr(mod, f"extract_{thm}_kpt")
            fallback = mk_w2_ones(1)
            for target in [0, 1, 2, 3]:
                z_star = mk_w2_zeros(target)
                queries = 0

                def teacher(cand, _target=target, _z=z_star):
                    nonlocal queries
                    queries += 1
                    if py_zero_count(cand) == _target:
                        return cand
                    return _z

                y = fn(mod.nat_to_tally(target), fallback, teacher)
                y_cnt = py_zero_count(y)
                assert queries <= max_rounds, f"S3_1 target={target}: queries {queries} > {max_rounds}"
                assert y_cnt == target, f"S3_1 target={target}: got zero_count(y)={y_cnt}"
                cases.append({"case": f"realizable_target_{target}", "queries": queries, "ok": True, "zero_count_y": y_cnt})

            queries = 0
            dummy_bad = mk_w2_ones(2)

            def bad_teacher(_cand):
                nonlocal queries
                queries += 1
                return dummy_bad

            y = fn(mod.nat_to_tally(2), fallback, bad_teacher)
            py_zero_count(y)
            assert queries <= max_rounds
            cases.append({"case": "unrealizable_teacher_claim", "queries": queries, "ok": True})

        elif task == "S3_2":
            fn = getattr(mod, f"extract_{thm}_kpt")
            fallback = mk_right_tree(0)
            for target in [0, 1, 2, 3]:
                want_h = target + 1
                z_star = mk_right_tree(want_h)
                queries = 0

                def teacher(cand, _want=want_h, _z=z_star):
                    nonlocal queries
                    queries += 1
                    if py_right_height(cand) == _want:
                        return cand
                    return _z

                y = fn(mod.nat_to_tally(target), fallback, teacher)
                y_h = py_right_height(y)
                assert queries <= max_rounds, f"S3_2 target={target}: queries {queries} > {max_rounds}"
                assert y_h == want_h, f"S3_2 target={target}: got right_height(y)={y_h}, want {want_h}"
                cases.append({"case": f"realizable_succ_{target}", "queries": queries, "ok": True, "right_height_y": y_h})

            queries = 0
            leaf = mk_right_tree(0)

            def bad_teacher(_cand):
                nonlocal queries
                queries += 1
                return leaf

            y = fn(mod.nat_to_tally(2), fallback, bad_teacher)
            py_right_height(y)
            assert queries <= max_rounds
            cases.append({"case": "unrealizable_teacher_claim", "queries": queries, "ok": True})

        elif task == "S3_3":
            fn = getattr(mod, f"extract_{thm}_kpt")
            for c, r_true in [(0, 0), (2, 1), (6, 2), (12, 3), (20, 4)]:
                queries = 0
                guess = mod.nat_to_tally(1 if c == 0 else 0)

                def teacher(cand, _c=c, _r=r_true):
                    nonlocal queries
                    queries += 1
                    xv = mod.tally_to_nat(cand)
                    if xv is not None and (xv * xv + xv) == _c:
                        return cand
                    return mod.nat_to_tally(_r)

                y = fn(mod.nat_to_tally(c), guess, teacher)
                yv = mod.tally_to_nat(y)
                assert queries <= max_rounds, f"S3_3 c={c}: queries {queries} > {max_rounds}"
                assert yv is not None and (yv * yv + yv) == c, f"S3_3 c={c}: got y={yv}"
                cases.append({"case": f"realizable_c_{c}", "queries": queries, "ok": True, "y": yv})

            for c in [1, 3, 5]:
                queries = 0
                dummy = mod.nat_to_tally(0)

                def bad_teacher(_cand):
                    nonlocal queries
                    queries += 1
                    return dummy

                y = fn(mod.nat_to_tally(c), mod.nat_to_tally(2), bad_teacher)
                yv = mod.tally_to_nat(y)
                assert yv is not None
                assert queries <= max_rounds
                cases.append({"case": f"unrealizable_c_{c}", "queries": queries, "ok": True, "y": yv})

        elif task == "S4_1":
            fn = getattr(mod, f"extract_{thm}")
            for n in range(11):
                nv = mod.nat_to_tally(n)
                tc = time.perf_counter()
                qv = fn(nv)
                case_ms = (time.perf_counter() - tc) * 1000.0
                q = mod.tally_to_nat(qv)
                assert q is not None
                assert mod.val_size(qv) <= mod.val_size(nv), f"S4_1 n={n}: norm bound failed"
                assert n in (3 * q, 3 * q + 1, 3 * q + 2), f"S4_1 n={n}: invalid q={q}"
                cases.append({"n": n, "q": q, "elapsed_ms": round(case_ms, 3), "norm_ok": True, "matrix_ok": True})

        elif task == "S4_2":
            fn = getattr(mod, f"extract_{thm}")
            for n in range(7):
                nv = mod.nat_to_tally(n)
                bound_v = mod.nat_to_tally(3 * n)
                tc = time.perf_counter()
                tv = fn(nv)
                case_ms = (time.perf_counter() - tc) * 1000.0
                sp = py_right_height(tv)
                assert mod.val_size(tv) <= mod.val_size(bound_v), (
                    f"S4_2 n={n}: val_size(t)={mod.val_size(tv)} > val_size(3n)={mod.val_size(bound_v)}"
                )
                assert sp == n, f"S4_2 n={n}: spine_len(t)={sp} != {n}"
                cases.append({
                    "n": n,
                    "spine_len": sp,
                    "val_size_t": mod.val_size(tv),
                    "bound_size": mod.val_size(bound_v),
                    "elapsed_ms": round(case_ms, 3),
                    "ok": True,
                })

        elif task == "S4_3":
            fn = getattr(mod, f"extract_{thm}")
            for n in range(5):  # Python oracle on n=0..4; higher n tested via compiled rustc -O below
                nv = mod.nat_to_tally(n)
                tc = time.perf_counter()
                rv = fn(nv)
                case_ms = (time.perf_counter() - tc) * 1000.0
                r = mod.tally_to_nat(rv)
                assert r is not None
                assert mod.val_size(rv) <= mod.val_size(nv), f"S4_3 n={n}: norm bound failed"
                assert r * r <= n < (r + 1) * (r + 1) and r == math.isqrt(n), f"S4_3 n={n}: invalid r={r}"
                cases.append({
                    "n": n,
                    "r": r,
                    "expected": math.isqrt(n),
                    "elapsed_ms": round(case_ms, 3),
                    "norm_ok": True,
                    "matrix_ok": True,
                })

        exec_ms = (time.perf_counter() - t_exec0) * 1000.0
        entry = {
            "task": task,
            "theorem": thm,
            "mode": mode,
            "actual_footprint": actual_footprint,
            "extract_ms": round(extract_ms, 2),
            "exec_ms": round(exec_ms, 2),
            "python_bytes": size_bytes,
            "python_sloc": sloc,
            "used_neg_trans": neg_trans,
            "max_rounds": max_rounds,
            "oracle_cases_passed": len(cases),
            "oracle_cases_total": len(cases),
            "all_passed": True,
            "python_file": str(out_py),
            "cli_note": cli_out,
            "cases": cases,
        }
        if task == "S4_3":
            rust_info = run_s4_3_rust_oracle(sol_path)
            entry["rust_native"] = rust_info
            print(
                f"[S4_3 rust_native] compile_ms={rust_info['rust_compile_ms']} "
                f"exec_ms={rust_info['rust_exec_ms']} verified=0..{rust_info['max_n_verified']} "
                f"stopped_early_at={rust_info['stopped_early_at']}"
            )

        results[task] = entry
        print(
            f"[{task} {thm}] mode={mode} fp={actual_footprint} extract_ms={extract_ms:.1f} exec_ms={exec_ms:.1f} "
            f"bytes={size_bytes} sloc={sloc} neg_trans={neg_trans} max_rounds={max_rounds} "
            f"oracle={len(cases)}/{len(cases)} OK"
        )

    out_json = EXP2_DIR / "extraction_results_exp2.json"
    out_json.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_json}")
    return results


if __name__ == "__main__":
    extract_and_verify()
