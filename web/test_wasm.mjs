#!/usr/bin/env node
/**
 * End-to-end Node 22 WebAssembly verification harness for web/dist/polly_wasm.wasm and corpus.json.
 */

import fs from "node:fs";
import path from "node:path";
import assert from "node:assert/strict";

const ROOT = path.resolve(import.meta.dirname, "..");
const DIST_DIR = path.join(ROOT, "web", "dist");
const WASM_PATH = path.join(DIST_DIR, "polly_wasm.wasm");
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
    const reqPtr = exports.polly_alloc(reqBytes.length);
    try {
      const mem = new Uint8Array(exports.memory.buffer, reqPtr, reqBytes.length);
      mem.set(reqBytes);
      const outLen = exports.polly_call(reqPtr, reqBytes.length);
      const outPtr = exports.polly_result_ptr();
      const outSlice = new Uint8Array(exports.memory.buffer, outPtr, outLen);
      const copy = new Uint8Array(outSlice);
      return JSON.parse(decoder.decode(copy));
    } finally {
      exports.polly_dealloc(reqPtr, reqBytes.length);
    }
  };
}

function main() {
  const wasmBytes = fs.readFileSync(WASM_PATH);
  const corpus = JSON.parse(fs.readFileSync(CORPUS_PATH, "utf-8"));
  const call = makeWasmClient(wasmBytes);

  const ping = call({ op: "ping" });
  assert.equal(ping.ok, true, "ping failed");
  assert.equal(ping.engine, "polly-prover-wasm");
  assert.equal(ping.version, "0.1.0-alpha", "expected 0.1.0-alpha version");
  assert.equal(ping.stage, "pre-alpha", "expected pre-alpha stage");
  assert.equal(ping.kernel, "frozen-v0", "expected frozen-v0 kernel tag");
  console.log(`PING OK: ${ping.engine} v${ping.version} (${ping.stage}, kernel=${ping.kernel}, ${(wasmBytes.length / (1024 * 1024)).toFixed(2)} MiB)`);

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
      assert.ok(Array.isArray(rep.holes[0].scaffolds), "expected scaffolds array on goal hole");
      const h0 = rep.holes[0];
      const goalAt = call({
        op: "goal_at",
        source: entry.source,
        uri: `file:///${entry.filename}`,
        line: h0.span.line,
        col: h0.span.col,
      });
      assert.equal(goalAt.ok, true, "goal_at failed");
      assert.equal(goalAt.state.found, true, "goal_at should find hole");
      assert.equal(goalAt.state.kind, "hole", "goal_at should report kind=hole");
      const solvedRep = call({ op: "inspect", source: entry.solved_source, uri: "file:///tutorial_solved.polly" });
      assert.equal(solvedRep.ok, true);
      assert.equal(solvedRep.verified, true, `tutorial solved_source failed: ${JSON.stringify(solvedRep.errors)}`);
      assert.equal(solvedRep.holes.length, 0);
      evalSource = entry.solved_source;
      console.log(`INSPECT OK: ${entry.id} (2 holes + scaffolds + goal_at verified; solved checked clean, ${ms}ms)`);
    } else {
      assert.equal(rep.verified, true, `${entry.id} did not verify cleanly: errors=${JSON.stringify(rep.errors)} holes=${JSON.stringify(rep.holes)}`);
      assert.ok(rep.theorems.length > 0, `${entry.id} had 0 theorems`);
      if (entry.id === "local_max_cut") {
        const cw = rep.defs.find((d) => d.name === "cut_weight");
        assert.ok(cw && Array.isArray(cw.synthesized_theorems) && cw.synthesized_theorems.length > 0, "expected synthesized_theorems on rec def cut_weight");
      }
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
    uri: "file:///local_max_cut.polly",
    line: cutLine0,
    character: 10,
  });
  assert.equal(hover.ok, true);
  assert.ok(
    typeof hover.contents === "string" && hover.contents.includes("cut_weight") && hover.contents.includes("Theorem 2.11"),
    `unexpected hover payload: ${JSON.stringify(hover)}`
  );
  console.log("LSP HOVER OK: returned Theorem 2.11 signature for `cut_weight`");

  // Verify prefix theory tags ([IPV], [PV], [IS12], [S12], [IS22], [S22], [IS2], [S2]) and syntax guards
  const showcaseRep = call({
    op: "inspect",
    source: byId.extraction_showcase.source,
    uri: "file:///extraction_showcase.polly",
  });
  const byThm = Object.fromEntries(showcaseRep.theorems.map((t) => [t.name, t]));
  assert.equal(byThm.bnot_inverse.exported_footprint, "IPV");
  assert.equal(byThm.double_norm_witness.exported_footprint, "IS12");
  assert.equal(byThm.classical_zero_flag.exported_footprint, "PV");
  assert.equal(byThm.classical_s12_half_witness.exported_footprint, "S12");

  const dyadicRep = call({
    op: "inspect",
    source: byId.dyadic_local_search.source,
    uri: "file:///dyadic_local_search.polly",
  });
  const dyThms = Object.fromEntries(dyadicRep.theorems.map((t) => [t.name, t]));
  assert.equal(dyThms.dyadic_cut_bitwidth_max_is22.exported_footprint, "IS22");
  assert.equal(dyThms.dyadic_local_opt_or_dominating_cut_s22.exported_footprint, "S22");

  const unionRep = call({
    op: "inspect",
    uri: "file:///union_check.polly",
    source: `
module union_check
lemma [IPV] l0 : 0 = 0 := by { refl }
theorem [PV] t_pv (n : N1) : n = 0 \\/ n != 0 := by {
  by_lem (n = 0) { h0 => left; exact h0 | hnz => right; exact hnz }
}
theorem [IS2] t_is2 (n : N1) : exists (x : N1 <=_norm n), forall (y : N1 <=_norm n), x = x := by {
  n1_ind n {
    zero => bexists 0 { refl } { intro y hy; refl }
  | succ k ih => bexists succ(k) { refl } { intro y hy; refl }
  }
}
theorem [S2] t_s2 (n : N1) : ((exists (m : N1 <=_norm n), m = 0) -> 0 = 0) := by {
  sub_ind n { (x, hbx, ih) => intro h; refl }
}
`,
  });
  assert.equal(unionRep.verified, true, `union_check failed: ${JSON.stringify(unionRep.errors)}`);
  const uThms = Object.fromEntries(unionRep.theorems.map((t) => [t.name, t]));
  assert.equal(uThms.l0.exported_footprint, "IPV");
  assert.equal(uThms.t_pv.exported_footprint, "PV");
  assert.equal(uThms.t_is2.exported_footprint, "IS2");
  assert.equal(uThms.t_s2.exported_footprint, "S2");

  const badTrail = call({
    op: "inspect",
    uri: "file:///bad_trail.polly",
    source: "module bad_trail\ntheorem t : 0 = 0 [PV] := by { refl }\n",
  });
  assert.equal(badTrail.verified, false);
  assert.ok(badTrail.errors.length > 0, "trailing [PV] must produce diagnostic");

  const badParen = call({
    op: "inspect",
    uri: "file:///bad_paren.polly",
    source: "module bad_paren\ntheorem [S2(1)] t : 0 = 0 := by { refl }\n",
  });
  assert.equal(badParen.verified, false);
  assert.ok(badParen.errors.some((e) => e.message.includes("[S12]")), "expected guidance toward [S12]");
  console.log("THEORY SYNTAX OK: prefix [IPV]/[PV]/[IS12]/[S12]/[IS22]/[S22]/[IS2]/[S2] + guards");

  console.log("ALL WASM HARNESS CHECKS PASSED.");
}

main();

