#!/usr/bin/env node
/**
 * End-to-end Node 22 WebAssembly verification harness for web/dist/mupv_wasm.wasm and corpus.json.
 */

import fs from "node:fs";
import path from "node:path";
import assert from "node:assert/strict";

const ROOT = path.resolve(import.meta.dirname, "..");
const DIST_DIR = path.join(ROOT, "web", "dist");
const WASM_PATH = path.join(DIST_DIR, "mupv_wasm.wasm");
const CORPUS_PATH = path.join(DIST_DIR, "corpus.json");

const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8");

function makeWasmClient(wasmBytes) {
  const mod = new WebAssembly.Module(wasmBytes);
  assert.deepEqual(WebAssembly.Module.imports(mod), [], "WASM must have zero host imports");
  const instance = new WebAssembly.Instance(mod, {});
  const exports = instance.exports;

  return function call(payloadObj) {
    const reqBytes = encoder.encode(JSON.stringify(payloadObj));
    const reqPtr = exports.mupv_alloc(reqBytes.length);
    try {
      const mem = new Uint8Array(exports.memory.buffer, reqPtr, reqBytes.length);
      mem.set(reqBytes);
      const outLen = exports.mupv_call(reqPtr, reqBytes.length);
      const outPtr = exports.mupv_result_ptr();
      const outSlice = new Uint8Array(exports.memory.buffer, outPtr, outLen);
      const copy = new Uint8Array(outSlice);
      return JSON.parse(decoder.decode(copy));
    } finally {
      exports.mupv_dealloc(reqPtr, reqBytes.length);
    }
  };
}

function main() {
  const wasmBytes = fs.readFileSync(WASM_PATH);
  const corpus = JSON.parse(fs.readFileSync(CORPUS_PATH, "utf-8"));
  const call = makeWasmClient(wasmBytes);

  const ping = call({ op: "ping" });
  assert.equal(ping.ok, true, "ping failed");
  assert.equal(ping.engine, "mupv-prover-wasm");
  console.log(`PING OK: ${ping.engine} v${ping.version} (${(wasmBytes.length / (1024 * 1024)).toFixed(2)} MiB)`);

  for (const entry of corpus.entries) {
    const t0 = performance.now();
    const rep = call({ op: "inspect", source: entry.source, uri: `file:///${entry.filename}` });
    const ms = Math.round(performance.now() - t0);
    assert.equal(rep.ok, true, `inspect RPC failed on ${entry.id}`);
    assert.equal(rep.errors.length, 0, `unexpected errors on ${entry.id}: ${JSON.stringify(rep.errors)}`);

    let evalSource = entry.source;
    if (entry.id === "tutorial_holes") {
      assert.equal(rep.verified, false, "tutorial_holes should initially report open holes");
      assert.equal(rep.holes.length, 2, `expected 2 holes on tutorial_holes, got ${rep.holes.length}`);
      const solvedRep = call({ op: "inspect", source: entry.solved_source, uri: "file:///tutorial_solved.mupv" });
      assert.equal(solvedRep.ok, true);
      assert.equal(solvedRep.verified, true, `tutorial solved_source failed: ${JSON.stringify(solvedRep.errors)}`);
      assert.equal(solvedRep.holes.length, 0);
      evalSource = entry.solved_source;
      console.log(`INSPECT OK: ${entry.id} (2 holes verified; solved checked clean, ${ms}ms)`);
    } else {
      assert.equal(rep.verified, true, `${entry.id} did not verify cleanly: errors=${JSON.stringify(rep.errors)} holes=${JSON.stringify(rep.holes)}`);
      assert.ok(rep.theorems.length > 0, `${entry.id} had 0 theorems`);
      console.log(`INSPECT OK: ${entry.id} (${rep.theorems.length} thms, ${rep.defs.length} defs, ${ms}ms)`);
    }

    for (const smp of entry.sample_exprs || []) {
      const ev = call({ op: "eval_expr", source: evalSource, expr: smp.expr });
      assert.equal(ev.ok, true, `eval_expr failed on ${entry.id} (${smp.expr}): ${ev.error}`);
      assert.ok(ev.type && ev.friendly && ev.size_poly && ev.cost_poly);
    }
    if ((entry.sample_exprs || []).length > 0) {
      console.log(`  EVAL OK: ${entry.sample_exprs.length} sample expression(s) verified`);
    }
  }

  // Test extraction across all 3 targets and both Witness & KPT modes
  const byId = Object.fromEntries(corpus.entries.map((e) => [e.id, e]));
  const extractionCases = [
    { id: "cook_levin_tseitin", theorem: "cook_levin_tseitin_witness", mode: "witness" },
    { id: "karp_lipton_kpt", theorem: "karp_lipton_sat_kpt", mode: "kpt" },
    { id: "local_max_cut", theorem: "local_max_cut_search", mode: "witness" },
    { id: "dyadic_local_search", theorem: "dyadic_improving_step_witness", mode: "witness" },
    { id: "extraction_showcase", theorem: "bnot_inverse", mode: "witness" },
    { id: "extraction_showcase", theorem: "classical_zero_flag", mode: "witness", force_neg_trans: true },
  ];

  for (const tc of extractionCases) {
    for (const target of ["ir", "rust", "python", "ocaml", "lisp", "haskell"]) {
      const res = call({
        op: "extract",
        source: byId[tc.id].source,
        theorem: tc.theorem,
        target,
        mode: tc.mode,
        force_neg_trans: Boolean(tc.force_neg_trans),
      });
      assert.equal(res.ok, true, `extract failed (${tc.id}.${tc.theorem} -> ${target}): ${res.error}`);
      assert.ok(res.code.includes(tc.theorem) || res.code.length > 40, "empty extracted code");
    }
    console.log(`EXTRACT OK: ${tc.id}.${tc.theorem} -> IR / Rust / Python / OCaml / Lisp / Haskell`);
  }

  // Test Rocq and S-expr certificate slicing on Tier-2 theorem
  for (const format of ["rocq", "sexpr"]) {
    const cert = call({
      op: "export_cert",
      source: byId.dyadic_local_search.source,
      theorem: "dyadic_local_opt_or_dominating_cut_s22",
      format,
    });
    assert.equal(cert.ok, true, `export_cert ${format} failed: ${cert.error}`);
    assert.ok(cert.sliced_entries > 0 && cert.sliced_entries < cert.total_entries, "expected strict transitive dependency slice");
    if (format === "rocq") {
      assert.ok(cert.content.includes("KernelChecker"), "Rocq certificate missing KernelChecker import");
    }
    console.log(`CERT OK (${format}): sliced ${cert.sliced_entries}/${cert.total_entries} entries`);
  }

  // Test LSP hover on local_max_cut `cut_weight` def line
  const lmcLines = byId.local_max_cut.source.split("\n");
  const cutLine0 = lmcLines.findIndex((l) => l.includes("rec def cut_weight"));
  assert.ok(cutLine0 >= 0);
  const hover = call({
    op: "hover",
    source: byId.local_max_cut.source,
    uri: "file:///local_max_cut.mupv",
    line: cutLine0,
    character: 10,
  });
  assert.equal(hover.ok, true);
  assert.ok(
    typeof hover.contents === "string" && hover.contents.includes("cut_weight") && hover.contents.includes("Theorem 2.11"),
    `unexpected hover payload: ${JSON.stringify(hover)}`
  );
  console.log("LSP HOVER OK: returned Theorem 2.11 signature for `cut_weight`");

  console.log("ALL WASM HARNESS CHECKS PASSED.");
}

main();
