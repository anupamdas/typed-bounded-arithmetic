const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8");

let wasmExports = null;
let initPromise = null;

async function ensureWasm() {
  if (wasmExports) return wasmExports;
  if (initPromise) return initPromise;

  initPromise = (async () => {
    const t0 = performance.now();
    let instance;
    const wasmUrl = "./polly_wasm.wasm";
    try {
      const resp = await fetch(wasmUrl);
      if (!resp.ok) {
        throw new Error(`HTTP ${resp.status} loading ${wasmUrl}`);
      }
      if (typeof WebAssembly.instantiateStreaming === "function") {
        try {
          const streamed = await WebAssembly.instantiateStreaming(resp.clone(), {});
          instance = streamed.instance;
        } catch (_mimeErr) {
          const buf = await resp.arrayBuffer();
          const instantiated = await WebAssembly.instantiate(buf, {});
          instance = instantiated.instance;
        }
      } else {
        const buf = await resp.arrayBuffer();
        const instantiated = await WebAssembly.instantiate(buf, {});
        instance = instantiated.instance;
      }
    } catch (err) {
      initPromise = null;
      throw err;
    }

    wasmExports = instance.exports;
    const pingRes = callWasmRaw({ op: "ping" });
    return {
      exports: wasmExports,
      elapsedMs: Math.round(performance.now() - t0),
      ping: pingRes,
    };
  })();

  const res = await initPromise;
  return res.exports || wasmExports;
}

function callWasmRaw(payloadObj) {
  if (!wasmExports) {
    throw new Error("WASM engine is not initialized");
  }
  const reqJson = JSON.stringify(payloadObj);
  const reqBytes = encoder.encode(reqJson);
  const reqLen = reqBytes.length;
  const reqPtr = wasmExports.polly_alloc(reqLen);
  try {
    const mem = new Uint8Array(wasmExports.memory.buffer, reqPtr, reqLen);
    mem.set(reqBytes);
    const outLen = wasmExports.polly_call(reqPtr, reqLen);
    const outPtr = wasmExports.polly_result_ptr();
    const outView = new Uint8Array(wasmExports.memory.buffer, outPtr, outLen);
    const copy = new Uint8Array(outLen);
    copy.set(outView);
    const outJson = decoder.decode(copy);
    return JSON.parse(outJson);
  } finally {
    wasmExports.polly_dealloc(reqPtr, reqLen);
  }
}

self.onmessage = async (event) => {
  const { id, op, payload } = event.data || {};
  const t0 = performance.now();
  try {
    if (op === "init") {
      await ensureWasm();
      const ping = callWasmRaw({ op: "ping" });
      self.postMessage({
        id,
        ok: true,
        result: { ...ping, elapsedMs: Math.round(performance.now() - t0) },
      });
      return;
    }

    await ensureWasm();
    const result = callWasmRaw({ op, ...(payload || {}) });
    self.postMessage({
      id,
      ok: true,
      result,
      elapsedMs: Math.round(performance.now() - t0),
    });
  } catch (err) {
    self.postMessage({
      id,
      ok: false,
      error: err instanceof Error ? err.message : String(err),
      elapsedMs: Math.round(performance.now() - t0),
    });
  }
};
