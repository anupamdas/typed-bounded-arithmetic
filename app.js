const SCRATCH_TEMPLATE = `// Scratch .polly module checked inside client-side WASM Layer 1 Kernel.
module scratch_module

import std.bool
import std.tally

def toggle_twice (b : Two) : Two := bnot(bnot(b))

theorem [IPV] double_bnot (b : Two) : toggle_twice(b) = b := by {
  simp
  exact bnot_involutive(b)
}

theorem [IPV] two_plus_three : (2 + 3) = 5 := by {
  decide
}
`;

const STATE = {
  corpus: [],
  activeId: null,
  originalSource: "",
  activeSource: "",
  lastReport: null,
  isDirty: false,
  wasmReady: false,
  busy: false,
  hoverTimer: null,
  autoCheckTimer: null,
  lastCursorKey: "",
  pendingVerifySeq: 0,
  lastExtractCode: "",
  lastExtractExt: "txt",
  lastCertContent: "",
  lastCertExt: "v",
};

const els = {
  kernelStatus: document.getElementById("kernel-status"),
  kernelStatusText: document.getElementById("kernel-status-text"),
  chkAutoCheck: document.getElementById("chk-auto-check"),
  btnVerify: document.getElementById("btn-verify"),
  btnNewScratch: document.getElementById("btn-new-scratch"),
  btnTheme: document.getElementById("btn-theme"),
  themeLabel: document.getElementById("theme-label"),
  corpusSearch: document.getElementById("corpus-search"),
  corpusList: document.getElementById("corpus-list"),

  guideSection: document.getElementById("guide-section"),
  guideTitle: document.getElementById("guide-title"),
  guideFootprints: document.getElementById("guide-footprints"),
  guideBody: document.getElementById("guide-body"),
  guideSummary: document.getElementById("guide-summary"),
  guideQuickActions: document.getElementById("guide-quick-actions"),
  btnFillHoles: document.getElementById("btn-fill-holes"),
  btnResetSource: document.getElementById("btn-reset-source"),
  btnDownloadSource: document.getElementById("btn-download-source"),
  btnToggleGuide: document.getElementById("btn-toggle-guide"),

  editorFilename: document.getElementById("editor-filename"),
  dirtyIndicator: document.getElementById("dirty-indicator"),
  editorModuleName: document.getElementById("editor-module-name"),
  editorCursorPos: document.getElementById("editor-cursor-pos"),
  editorGutter: document.getElementById("editor-gutter"),
  editorHighlight: document.getElementById("editor-highlight"),
  editorHighlightCode: document.getElementById("editor-highlight-code"),
  sourceEditor: document.getElementById("source-editor"),
  hoverContent: document.getElementById("hover-content"),

  tabBtns: Array.from(document.querySelectorAll(".tab-btn")),
  tabPanels: Array.from(document.querySelectorAll(".tab-panel")),
  tabBadgeProofs: document.getElementById("tab-badge-proofs"),

  verifySummaryCard: document.getElementById("verify-summary-card"),
  infoviewCard: document.getElementById("infoview-card"),
  diagnosticsSection: document.getElementById("diagnostics-section"),
  diagnosticsList: document.getElementById("diagnostics-list"),
  holesSection: document.getElementById("holes-section"),
  holesList: document.getElementById("holes-list"),
  importsTypesSection: document.getElementById("imports-types-section"),
  importsTypesList: document.getElementById("imports-types-list"),
  theoremsCountLabel: document.getElementById("theorems-count-label"),
  theoremsList: document.getElementById("theorems-list"),

  evalExprInput: document.getElementById("eval-expr-input"),
  btnRunEval: document.getElementById("btn-run-eval"),
  evalPresets: document.getElementById("eval-presets"),
  evalResultBox: document.getElementById("eval-result-box"),
  defsCountLabel: document.getElementById("defs-count-label"),
  boundsTableWrap: document.getElementById("bounds-table-wrap"),

  extractTheorem: document.getElementById("extract-theorem"),
  extractTarget: document.getElementById("extract-target"),
  extractMode: document.getElementById("extract-mode"),
  extractForceNeg: document.getElementById("extract-force-neg"),
  btnRunExtract: document.getElementById("btn-run-extract"),
  btnCopyExtract: document.getElementById("btn-copy-extract"),
  btnDownloadExtract: document.getElementById("btn-download-extract"),
  extractStatus: document.getElementById("extract-status"),
  extractOutput: document.getElementById("extract-output"),

  certTheorem: document.getElementById("cert-theorem"),
  certFormat: document.getElementById("cert-format"),
  btnRunCert: document.getElementById("btn-run-cert"),
  btnCopyCert: document.getElementById("btn-copy-cert"),
  btnDownloadCert: document.getElementById("btn-download-cert"),
  certMeta: document.getElementById("cert-meta"),
  certOutput: document.getElementById("cert-output"),
};

/* ---- Web Worker RPC Client ---- */
const worker = new Worker("./worker.js");
let nextWorkerReqId = 1;
const pendingRpc = new Map();

worker.onmessage = (event) => {
  const { id, ok, result, error, elapsedMs } = event.data || {};
  const entry = pendingRpc.get(id);
  if (!entry) return;
  pendingRpc.delete(id);
  if (ok) {
    entry.resolve({ result, elapsedMs });
  } else {
    entry.reject(new Error(error || "Worker call failed"));
  }
};

worker.onerror = (event) => {
  setKernelStatus("error", `WASM Worker Error: ${event.message || "unknown"}`);
};

function rpcCall(op, payload = {}) {
  return new Promise((resolve, reject) => {
    const id = nextWorkerReqId++;
    pendingRpc.set(id, { resolve, reject });
    worker.postMessage({ id, op, payload });
  });
}

function setKernelStatus(kind, text) {
  els.kernelStatus.classList.remove("status-loading", "status-ready", "status-error");
  els.kernelStatus.classList.add(`status-${kind}`);
  els.kernelStatusText.textContent = text;
}

/* ---- HTML & Syntax Highlighting Helpers ---- */
function escapeHtml(str) {
  return str
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;");
}

const TOKEN_RE = new RegExp(
  [
    /(\/\/[^\n]*|\/\*[\s\S]*?\*\/)/.source, // 1: comment
    /(\[(?:(?:mu)?(?:IPV|PV|IS[0-9]*2|S[0-9]*2|IS[0-9]+_2|S[0-9]+_2))\])/.source, // 2: footprint
    /(\?[A-Za-z_][A-Za-z0-9_]*|\?(?![A-Za-z0-9_]))/.source, // 3: goal hole
    /(\b(?:module|import|as|type|rec|def|theorem|lemma|by|match|case|bounded_by|forall|exists|in|out|inl|inr|fst|snd|map|iter|nil|cons|succ|default|absurd|emp)\b)/.source, // 4: keyword
    /(\b(?:intro|bintro|have|rw|simp|simp_eq|n1_ring|n1_linarith|unfold_iter|sub_auto|contradiction|discriminate|decide|delta0_lem|by_cases|sym|refl|cong|trans|trans_sub|split|left|right|exfalso|bexists|apply|exact|assumption|trivial|cases|cases_sum|cases_and|cases_or|cases_exists|bcases_exists|by_lem|n1_ind|list_ind|tree_ind|sub_ind)\b)/.source, // 5: tactic
    /(\b(?:Zero|One|Two|N1|W2|PureTree|List|Rose|mu|tt|ff)\b)/.source, // 6: sort / bool constant
    /(\b[0-9]+\b)/.source, // 7: numeric
    /(<=_norm|<-|->|=>|:=|<=|>=|!=|\/\\|\\\/|~|[=+*|<>])/.source, // 8: operator
  ].join("|"),
  "g"
);

function highlightPolly(text) {
  let out = "";
  let lastIdx = 0;
  TOKEN_RE.lastIndex = 0;
  for (let m; (m = TOKEN_RE.exec(text)) !== null; ) {
    if (m.index > lastIdx) {
      out += escapeHtml(text.slice(lastIdx, m.index));
    }
    const lexeme = m[0];
    let cls = "";
    if (m[1]) cls = "tok-comment";
    else if (m[2]) cls = "tok-footprint";
    else if (m[3]) cls = "tok-hole";
    else if (m[4]) cls = "tok-kw";
    else if (m[5]) cls = "tok-tactic";
    else if (m[6]) cls = "tok-type";
    else if (m[7]) cls = "tok-num";
    else if (m[8]) cls = "tok-op";
    out += `<span class="${cls}">${escapeHtml(lexeme)}</span>`;
    lastIdx = m.index + lexeme.length;
  }
  if (lastIdx < text.length) {
    out += escapeHtml(text.slice(lastIdx));
  }
  if (text.endsWith("\n") || text.length === 0) {
    out += " ";
  }
  return out;
}

function footprintClass(fp) {
  const s = (fp || "")
    .replace(/^budget:\s*/i, "")
    .replace(/^\[|\]$/g, "")
    .trim()
    .toLowerCase();
  if (s === "ipv" || s === "muipv" || s.includes("(intuitionistic, delta0)")) return "fp-ipv";
  if (s === "pv" || s === "polly") return "fp-pv";
  if (s.startsWith("is") || s.startsWith("muis") || s.includes("intuitionistic")) return "fp-isi2";
  if (/^(mu)?s([0-9]*_?2|2)/.test(s) || s.includes("classical")) return "fp-si2";
  return "";
}

function makeBadgeEl(text) {
  const span = document.createElement("span");
  span.className = `fp-badge ${footprintClass(text)}`;
  span.textContent = text;
  return span;
}

/* ---- Editor Gutter, Scroll Sync, and Cursor ---- */
function renderEditorHighlightAndGutter() {
  const text = els.sourceEditor.value;
  els.editorHighlightCode.innerHTML = highlightPolly(text);

  const lines = text.split("\n");
  const errLines = new Set((STATE.lastReport?.errors || []).map((e) => e.span?.line).filter(Boolean));
  const holeLines = new Set((STATE.lastReport?.holes || []).map((h) => h.span?.line).filter(Boolean));

  const frag = document.createDocumentFragment();
  for (let i = 1; i <= lines.length; i++) {
    const div = document.createElement("div");
    div.className = "gutter-line";
    if (errLines.has(i)) {
      div.classList.add("has-err");
      const m = document.createElement("span");
      m.className = "gutter-marker";
      m.textContent = "●";
      div.appendChild(m);
    } else if (holeLines.has(i)) {
      div.classList.add("has-hole");
      const m = document.createElement("span");
      m.className = "gutter-marker";
      m.textContent = "?";
      div.appendChild(m);
    }
    const num = document.createElement("span");
    num.textContent = String(i);
    div.appendChild(num);
    frag.appendChild(div);
  }
  els.editorGutter.innerHTML = "";
  els.editorGutter.appendChild(frag);
  syncEditorScroll();
}

function syncEditorScroll() {
  els.editorHighlight.scrollTop = els.sourceEditor.scrollTop;
  els.editorHighlight.scrollLeft = els.sourceEditor.scrollLeft;
  els.editorGutter.scrollTop = els.sourceEditor.scrollTop;
}

function getCursorLineCol() {
  const pos = els.sourceEditor.selectionStart || 0;
  const before = els.sourceEditor.value.slice(0, pos);
  const parts = before.split("\n");
  return {
    line0: parts.length - 1,
    char0: parts[parts.length - 1].length,
  };
}

function jumpToLineCol(line1, col1) {
  const text = els.sourceEditor.value;
  const lines = text.split("\n");
  const l0 = Math.max(0, Math.min(lines.length - 1, (line1 || 1) - 1));
  let offset = 0;
  for (let i = 0; i < l0; i++) {
    offset += lines[i].length + 1;
  }
  const c0 = Math.max(0, Math.min(lines[l0].length, (col1 || 1) - 1));
  offset += c0;
  els.sourceEditor.focus();
  els.sourceEditor.setSelectionRange(offset, offset);
  els.sourceEditor.scrollTop = Math.max(0, l0 * 20 - 120);
  syncEditorScroll();
  updateCursorAndHover();
}

function applyHoleScaffold(hole, snippet) {
  const text = els.sourceEditor.value;
  const lines = text.split("\n");
  const l0 = (hole.span?.line || 1) - 1;
  if (l0 < 0 || l0 >= lines.length) return;
  let offset = 0;
  for (let i = 0; i < l0; i++) offset += lines[i].length + 1;
  const c0 = (hole.span?.col || 1) - 1;
  const tokLen = 1 + (hole.label ? hole.label.length : 0);
  const start = offset + c0;
  const end = start + tokLen;
  if (text.slice(start, end).startsWith("?")) {
    els.sourceEditor.value = `${text.slice(0, start)}${snippet}${text.slice(end)}`;
    els.sourceEditor.focus();
    els.sourceEditor.setSelectionRange(start, start + snippet.length);
    els.sourceEditor.dispatchEvent(new Event("input"));
    verifyCurrentSource();
  }
}

function renderInfoviewState(st) {
  if (!els.infoviewCard) return;
  if (!st || !st.found) {
    els.infoviewCard.className = "infoview-card empty-state";
    els.infoviewCard.innerHTML =
      "Move the editor cursor inside a theorem proof or onto a <code>?hole</code> to inspect the live sequent state.";
    return;
  }
  els.infoviewCard.className = "infoview-card";
  els.infoviewCard.innerHTML = "";
  const meta = document.createElement("div");
  meta.className = "infoview-meta";
  const lbl =
    st.kind === "hole"
      ? `Hole ${st.label ? "?" + st.label : "?"} in ${st.theorem}`
      : `Tactic \`${st.tactic || ""}\` in ${st.theorem}`;
  meta.innerHTML = `<strong>${escapeHtml(lbl)}</strong><span>budget: ${escapeHtml(st.budget || "inferred")} · used: ${escapeHtml(st.used || "IPV")}</span>`;
  els.infoviewCard.appendChild(meta);

  const pre = document.createElement("pre");
  pre.className = "hole-sequent";
  pre.textContent = st.formatted || st.goal || "";
  els.infoviewCard.appendChild(pre);

  if (Array.isArray(st.scaffolds) && st.scaffolds.length > 0 && st.kind === "hole") {
    const holeMatch = (STATE.lastReport?.holes || []).find(
      (h) => h.theorem === st.theorem && (h.label || null) === (st.label || null)
    );
    if (holeMatch) {
      const row = document.createElement("div");
      row.className = "scaffold-row";
      for (const sc of st.scaffolds) {
        const chip = document.createElement("button");
        chip.type = "button";
        chip.className = "scaffold-chip";
        chip.textContent = sc.label;
        chip.title = sc.snippet;
        chip.addEventListener("click", () => applyHoleScaffold(holeMatch, sc.snippet));
        row.appendChild(chip);
      }
      els.infoviewCard.appendChild(row);
    }
  }
}

function updateCursorAndHover() {
  const { line0, char0 } = getCursorLineCol();
  els.editorCursorPos.textContent = `Ln ${line0 + 1}, Col ${char0 + 1}`;
  if (!STATE.wasmReady) return;
  const key = `${line0}:${char0}:${els.sourceEditor.value.length}`;
  if (key === STATE.lastCursorKey) return;
  STATE.lastCursorKey = key;

  clearTimeout(STATE.hoverTimer);
  STATE.hoverTimer = setTimeout(async () => {
    const src = els.sourceEditor.value;
    try {
      const [hoverRes, goalRes] = await Promise.all([
        rpcCall("hover", {
          source: src,
          uri: "file:///studio.polly",
          line: line0,
          character: char0,
        }),
        rpcCall("goal_at", {
          source: src,
          uri: "file:///studio.polly",
          line: line0 + 1,
          col: char0 + 1,
        }),
      ]);
      if (els.sourceEditor.value !== src) return;
      if (hoverRes.result.ok && hoverRes.result.contents) {
        els.hoverContent.textContent = hoverRes.result.contents;
      } else {
        els.hoverContent.textContent =
          "No symbol info at cursor. Place cursor on a `def`, `rec def`, `theorem`, local variable, or `?hole`.";
      }
      if (goalRes.result.ok) {
        renderInfoviewState(goalRes.result.state);
      }
    } catch (_err) {
      // Non-fatal hover/infoview failure
    }
  }, 150);
}

/* ---- Corpus Sidebar & Case Study Guide ---- */
const CATEGORIES = [
  { key: "tutorial", label: "Interactive Tutorial" },
  { key: "case_study", label: "Section 8 Case Studies" },
  { key: "showcase", label: "Foundational Showcases" },
  { key: "stdlib", label: "[IPV] Standard Library" },
];

function renderCorpusList() {
  const query = (els.corpusSearch.value || "").trim().toLowerCase();
  els.corpusList.innerHTML = "";

  for (const cat of CATEGORIES) {
    const items = STATE.corpus.filter((entry) => {
      if (entry.category !== cat.key) return false;
      if (!query) return true;
      const hay = `${entry.title} ${entry.section} ${entry.summary} ${(entry.footprints || []).join(" ")} ${entry.filename}`.toLowerCase();
      return hay.includes(query);
    });
    if (items.length === 0) continue;

    const group = document.createElement("div");
    group.className = "corpus-group";
    const h = document.createElement("div");
    h.className = "corpus-group-title";
    h.textContent = cat.label;
    group.appendChild(h);

    for (const item of items) {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "corpus-item";
      if (item.id === STATE.activeId) btn.classList.add("active");
      btn.dataset.entryId = item.id;

      const top = document.createElement("div");
      top.className = "corpus-item-top";
      const title = document.createElement("span");
      title.className = "corpus-item-title";
      title.textContent = item.title;
      const sec = document.createElement("span");
      sec.className = "corpus-item-sec";
      sec.textContent = item.section;
      top.appendChild(title);
      top.appendChild(sec);
      btn.appendChild(top);

      const badges = document.createElement("div");
      badges.className = "corpus-item-badges";
      for (const fp of item.footprints || []) {
        badges.appendChild(makeBadgeEl(fp));
      }
      btn.appendChild(badges);

      btn.addEventListener("click", () => selectCorpusEntry(item.id));
      group.appendChild(btn);
    }

    els.corpusList.appendChild(group);
  }
}

function getActiveEntry() {
  return STATE.corpus.find((e) => e.id === STATE.activeId) || null;
}

function renderGuideAndPresets() {
  const entry = getActiveEntry();
  if (!entry) {
    els.guideSection.textContent = "Scratch";
    els.guideTitle.textContent = "Custom .polly Scratch Module";
    els.guideFootprints.innerHTML = "";
    els.guideFootprints.appendChild(makeBadgeEl("[IPV]"));
    els.guideSummary.textContent =
      "Write custom multi-sorted bounded arithmetic definitions, theorems, or goal holes (`?`). Imports from std.* (bool, tally, list, tree, delta0, prop, dyadic) are embedded directly in WASM.";
    els.btnFillHoles.classList.add("hidden");
    els.guideQuickActions.innerHTML = "";
    els.evalPresets.innerHTML = "";
    return;
  }

  els.guideSection.textContent = entry.section;
  els.guideTitle.textContent = entry.title;
  els.guideFootprints.innerHTML = "";
  for (const fp of entry.footprints || []) {
    els.guideFootprints.appendChild(makeBadgeEl(fp));
  }
  els.guideSummary.textContent = entry.summary;

  if (entry.solved_source) {
    els.btnFillHoles.classList.remove("hidden");
  } else {
    els.btnFillHoles.classList.add("hidden");
  }

  // Quick action chips inside guide banner
  els.guideQuickActions.innerHTML = "";
  for (const feat of entry.featured_theorems || []) {
    const chip = document.createElement("button");
    chip.type = "button";
    chip.className = "quick-chip chip-extract";
    chip.textContent = `${feat.label} (${feat.name})`;
    chip.addEventListener("click", () => {
      if (feat.kind === "rocq") {
        activateTab("rocq");
        els.certTheorem.value = feat.name;
        els.certFormat.value = "rocq";
        runExportCert();
      } else {
        activateTab("extract");
        els.extractTheorem.value = feat.name;
        els.extractMode.value = feat.kind === "kpt" ? "kpt" : "witness";
        runExtraction();
      }
    });
    els.guideQuickActions.appendChild(chip);
  }
  for (const smp of (entry.sample_exprs || []).slice(0, 2)) {
    const chip = document.createElement("button");
    chip.type = "button";
    chip.className = "quick-chip";
    chip.textContent = `Eval: ${smp.label}`;
    chip.addEventListener("click", () => {
      activateTab("eval");
      els.evalExprInput.value = smp.expr;
      runEvalExpr();
    });
    els.guideQuickActions.appendChild(chip);
  }

  // Presets inside Eval & Bounds tab
  els.evalPresets.innerHTML = "";
  for (const smp of entry.sample_exprs || []) {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "preset-chip";
    btn.textContent = smp.label;
    btn.title = smp.expr;
    btn.addEventListener("click", () => {
      els.evalExprInput.value = smp.expr;
      runEvalExpr();
    });
    els.evalPresets.appendChild(btn);
  }
  if ((entry.sample_exprs || []).length > 0 && !els.evalExprInput.value.trim()) {
    els.evalExprInput.value = entry.sample_exprs[0].expr;
  }
}

function selectCorpusEntry(id) {
  const entry = STATE.corpus.find((e) => e.id === id);
  if (!entry) return;
  STATE.activeId = id;
  STATE.originalSource = entry.source;
  STATE.activeSource = entry.source;
  STATE.isDirty = false;
  STATE.lastReport = null;

  els.editorFilename.textContent = entry.filename;
  els.dirtyIndicator.classList.add("hidden");
  els.btnResetSource.classList.add("hidden");
  els.sourceEditor.value = entry.source;
  els.evalExprInput.value = (entry.sample_exprs && entry.sample_exprs[0]?.expr) || "";
  els.evalResultBox.className = "result-box empty-state";
  els.evalResultBox.textContent = 'Choose a sample expression or type a closed term and click "Run Eval".';
  els.extractStatus.classList.add("hidden");
  els.extractOutput.textContent = "// Select a theorem (or Auto-extract all) and click \"Extract Program\".";
  els.certMeta.classList.add("hidden");
  els.certOutput.textContent = "(* Select scope and click \"Export Certificate\". *)";

  renderCorpusList();
  renderGuideAndPresets();
  renderEditorHighlightAndGutter();
  verifyCurrentSource();
}

function loadScratchModule() {
  STATE.activeId = null;
  STATE.originalSource = SCRATCH_TEMPLATE;
  STATE.activeSource = SCRATCH_TEMPLATE;
  STATE.isDirty = false;
  STATE.lastReport = null;
  els.editorFilename.textContent = "scratch_module.polly";
  els.dirtyIndicator.classList.add("hidden");
  els.btnResetSource.classList.add("hidden");
  els.sourceEditor.value = SCRATCH_TEMPLATE;
  els.evalExprInput.value = "toggle_twice(tt)";
  renderCorpusList();
  renderGuideAndPresets();
  renderEditorHighlightAndGutter();
  verifyCurrentSource();
}

/* ---- Module Verification & Workbench Rendering ---- */
async function verifyCurrentSource() {
  const source = els.sourceEditor.value;
  if (!STATE.wasmReady) return;
  const seq = ++STATE.pendingVerifySeq;
  setKernelStatus("loading", "Kernel checking…");
  els.btnVerify.disabled = true;

  try {
    const { result, elapsedMs } = await rpcCall("inspect", {
      source,
      uri: "file:///studio.polly",
    });
    if (seq !== STATE.pendingVerifySeq) return;
    STATE.lastReport = result;
    renderInspectReport(result, elapsedMs);
    renderEditorHighlightAndGutter();
    updateCursorAndHover();
  } catch (err) {
    if (seq !== STATE.pendingVerifySeq) return;
    setKernelStatus("error", `Kernel check failed`);
    els.verifySummaryCard.className = "summary-banner summary-err";
    els.verifySummaryCard.textContent = err.message || String(err);
  } finally {
    if (seq === STATE.pendingVerifySeq) {
      els.btnVerify.disabled = false;
    }
  }
}

function renderInspectReport(report, elapsedMs) {
  const modName = report.module || "<parse-error>";
  els.editorModuleName.textContent = `module: ${modName}`;

  const errs = report.errors || [];
  const holes = report.holes || [];
  const thms = report.theorems || [];
  const defs = report.defs || [];
  const typeDefs = report.type_defs || [];
  const imports = report.imports || [];

  // Summary banner & top kernel status pill
  if (errs.length > 0) {
    setKernelStatus("error", `${errs.length} error(s) · ${elapsedMs}ms`);
    els.verifySummaryCard.className = "summary-banner summary-err";
    els.verifySummaryCard.innerHTML = `<strong>Check Failed (${errs.length} diagnostic${errs.length === 1 ? "" : "s"})</strong> — Kernel rejected module <code>${escapeHtml(modName)}</code> (${elapsedMs}ms).`;
    els.tabBadgeProofs.textContent = `!${errs.length}`;
  } else if (holes.length > 0) {
    setKernelStatus("ready", `${holes.length} open hole(s) · ${elapsedMs}ms`);
    els.verifySummaryCard.className = "summary-banner summary-holes";
    els.verifySummaryCard.innerHTML = `<strong>${holes.length} Open Goal Hole${holes.length === 1 ? "" : "s"}</strong> — Fill each <code>?hole</code> below to emit full Layer 1 kernel certificates (${elapsedMs}ms).`;
    els.tabBadgeProofs.textContent = `?${holes.length}`;
  } else {
    setKernelStatus("ready", `Verified (${thms.length} thms · ${elapsedMs}ms)`);
    els.verifySummaryCard.className = "summary-banner summary-ok";
    els.verifySummaryCard.innerHTML = `<strong>Layer 1 Kernel Verified</strong> — All ${thms.length} theorem${thms.length === 1 ? "" : "s"} in <code>${escapeHtml(modName)}</code> checked cleanly with zero holes (${elapsedMs}ms).`;
    els.tabBadgeProofs.textContent = String(thms.length);
  }

  // Diagnostics
  els.diagnosticsList.innerHTML = "";
  if (errs.length > 0) {
    els.diagnosticsSection.classList.remove("hidden");
    for (const err of errs) {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "diag-card";
      btn.innerHTML = `<span class="diag-loc">Ln ${err.span?.line || 1}, Col ${err.span?.col || 1}</span>${escapeHtml(err.message)}`;
      btn.addEventListener("click", () => jumpToLineCol(err.span?.line || 1, err.span?.col || 1));
      els.diagnosticsList.appendChild(btn);
    }
  } else {
    els.diagnosticsSection.classList.add("hidden");
  }

  // Open Goal Holes
  els.holesList.innerHTML = "";
  if (holes.length > 0) {
    els.holesSection.classList.remove("hidden");
    for (const hole of holes) {
      const card = document.createElement("div");
      card.className = "hole-card";
      const head = document.createElement("div");
      head.className = "hole-card-head";
      const label = hole.label ? `?${hole.label}` : "?";
      head.innerHTML = `<span>${escapeHtml(label)} in <code>${escapeHtml(hole.theorem)}</code> (Ln ${hole.span?.line || 1})</span><span>budget: ${escapeHtml(hole.budget || "inferred")} · used: ${escapeHtml(hole.used_footprint)}</span>`;
      head.addEventListener("click", () => jumpToLineCol(hole.span?.line || 1, hole.span?.col || 1));

      const pre = document.createElement("pre");
      pre.className = "hole-sequent";
      pre.textContent = hole.formatted || `⊢ ${hole.goal}`;
      card.appendChild(head);
      card.appendChild(pre);
      if (Array.isArray(hole.scaffolds) && hole.scaffolds.length > 0) {
        const srow = document.createElement("div");
        srow.className = "scaffold-row";
        for (const sc of hole.scaffolds) {
          const btn = document.createElement("button");
          btn.type = "button";
          btn.className = "scaffold-chip";
          btn.textContent = sc.label;
          btn.title = sc.snippet;
          btn.addEventListener("click", () => applyHoleScaffold(hole, sc.snippet));
          srow.appendChild(btn);
        }
        card.appendChild(srow);
      }
      els.holesList.appendChild(card);
    }
  } else {
    els.holesSection.classList.add("hidden");
  }

  // Imports & Type aliases
  els.importsTypesList.innerHTML = "";
  if (imports.length > 0 || typeDefs.length > 0) {
    els.importsTypesSection.classList.remove("hidden");
    for (const imp of imports) {
      const chip = document.createElement("span");
      chip.className = "meta-chip";
      chip.textContent = `import ${imp}`;
      els.importsTypesList.appendChild(chip);
    }
    for (const td of typeDefs) {
      const chip = document.createElement("button");
      chip.type = "button";
      chip.className = "preset-chip";
      chip.textContent = `type ${td.name} := ${td.body}`;
      chip.addEventListener("click", () => jumpToLineCol(td.span?.line || 1, td.span?.col || 1));
      els.importsTypesList.appendChild(chip);
    }
  } else {
    els.importsTypesSection.classList.add("hidden");
  }

  // Theorems List
  els.theoremsCountLabel.textContent = `${thms.length} theorem${thms.length === 1 ? "" : "s"}`;
  els.theoremsList.innerHTML = "";
  for (const thm of thms) {
    const card = document.createElement("div");
    card.className = "thm-card";

    const head = document.createElement("div");
    head.className = "thm-head";

    const nameBtn = document.createElement("button");
    nameBtn.type = "button";
    nameBtn.className = "thm-name";
    nameBtn.textContent = `${thm.name}  (Ln ${thm.span?.line || 1})`;
    nameBtn.addEventListener("click", () => jumpToLineCol(thm.span?.line || 1, thm.span?.col || 1));
    head.appendChild(nameBtn);

    const badges = document.createElement("div");
    badges.className = "thm-badges";
    if (thm.declared_budget) badges.appendChild(makeBadgeEl(`budget: ${thm.declared_budget}`));
    badges.appendChild(makeBadgeEl(thm.exported_footprint));
    head.appendChild(badges);
    card.appendChild(head);

    const goal = document.createElement("p");
    goal.className = "thm-goal";
    const paramSig = (thm.params || []).map((p) => `(${p.name} : ${p.type})`).join(" ");
    goal.textContent = `${paramSig ? paramSig + " ⊢ " : ""}${thm.goal}`;
    card.appendChild(goal);

    if (thm.footprint_hint) {
      const hint = document.createElement("p");
      hint.className = "thm-hint";
      hint.textContent = `Hint: ${thm.footprint_hint}`;
      card.appendChild(hint);
    }

    if (!thm.has_holes && errs.length === 0) {
      const acts = document.createElement("div");
      acts.className = "thm-actions";
      if (thm.extractable_pi2) {
        const b = document.createElement("button");
        b.type = "button";
        b.className = "btn btn-ghost btn-sm";
        b.textContent = "Extract Π₂";
        b.addEventListener("click", () => {
          activateTab("extract");
          els.extractTheorem.value = thm.name;
          els.extractMode.value = "witness";
          runExtraction();
        });
        acts.appendChild(b);
      }
      if (thm.extractable_kpt) {
        const b = document.createElement("button");
        b.type = "button";
        b.className = "btn btn-ghost btn-sm";
        b.textContent = "Extract KPT";
        b.addEventListener("click", () => {
          activateTab("extract");
          els.extractTheorem.value = thm.name;
          els.extractMode.value = "kpt";
          runExtraction();
        });
        acts.appendChild(b);
      }
      const bRocq = document.createElement("button");
      bRocq.type = "button";
      bRocq.className = "btn btn-ghost btn-sm";
      bRocq.textContent = "Rocq .v";
      bRocq.addEventListener("click", () => {
        activateTab("rocq");
        els.certTheorem.value = thm.name;
        els.certFormat.value = "rocq";
        runExportCert();
      });
      acts.appendChild(bRocq);
      card.appendChild(acts);
    }

    els.theoremsList.appendChild(card);
  }

  // Update Theorem 2.11 Cobham Bounds Table
  els.defsCountLabel.textContent = `${defs.length} definition${defs.length === 1 ? "" : "s"}`;
  if (defs.length === 0) {
    els.boundsTableWrap.innerHTML =
      '<div class="result-box empty-state">No <code>def</code> or <code>rec def</code> declarations parsed yet.</div>';
  } else {
    const tbl = document.createElement("table");
    tbl.className = "bounds-table";
    tbl.innerHTML =
      "<thead><tr><th>Definition</th><th>Type</th><th>Size Poly (Thm 2.11)</th><th>Cost Poly</th></tr></thead><tbody></tbody>";
    const tbody = tbl.querySelector("tbody");
    for (const d of defs) {
      const tr = document.createElement("tr");
      const kind = d.is_rec_def ? "rec def" : "def";
      const synHtml =
        Array.isArray(d.synthesized_theorems) && d.synthesized_theorems.length > 0
          ? `<span class="synth-tag">auto: ${escapeHtml(d.synthesized_theorems.join(", "))}</span>`
          : "";
      tr.innerHTML = `
        <td><button type="button" class="thm-name">${escapeHtml(d.name)}</button><div class="muted-count">${kind} · Ln ${d.span?.line || 1}</div>${synHtml}</td>
        <td class="mono">${escapeHtml(d.ret_ty)}</td>
        <td class="mono">${escapeHtml(d.size_poly)}</td>
        <td class="mono">${escapeHtml(d.cost_poly)}</td>
      `;
      tr.querySelector("button").addEventListener("click", () => jumpToLineCol(d.span?.line || 1, d.span?.col || 1));
      tbody.appendChild(tr);
    }
    els.boundsTableWrap.innerHTML = "";
    els.boundsTableWrap.appendChild(tbl);
  }

  // Populate Extraction & Certificate dropdowns preserving current choice when valid
  const prevExtract = els.extractTheorem.value;
  els.extractTheorem.innerHTML = '<option value="">All extractable theorems</option>';
  for (const thm of thms) {
    if (thm.extractable_pi2 || thm.extractable_kpt) {
      const opt = document.createElement("option");
      opt.value = thm.name;
      const tags = [thm.extractable_pi2 ? "Π₂" : null, thm.extractable_kpt ? "KPT" : null]
        .filter(Boolean)
        .join("/");
      opt.textContent = `${thm.name} [${tags}]`;
      els.extractTheorem.appendChild(opt);
    }
  }
  if (Array.from(els.extractTheorem.options).some((o) => o.value === prevExtract)) {
    els.extractTheorem.value = prevExtract;
  }

  const prevCert = els.certTheorem.value;
  els.certTheorem.innerHTML = '<option value="">Full module closure</option>';
  for (const thm of thms) {
    const opt = document.createElement("option");
    opt.value = thm.name;
    opt.textContent = thm.name;
    els.certTheorem.appendChild(opt);
  }
  if (Array.from(els.certTheorem.options).some((o) => o.value === prevCert)) {
    els.certTheorem.value = prevCert;
  }
}

/* ---- Standard-Model Eval & Bounds Action ---- */
async function runEvalExpr() {
  const expr = els.evalExprInput.value.trim();
  if (!expr) return;
  els.btnRunEval.disabled = true;
  els.evalResultBox.className = "result-box";
  els.evalResultBox.textContent = "Evaluating in standard model…";
  try {
    const { result, elapsedMs } = await rpcCall("eval_expr", {
      source: els.sourceEditor.value,
      expr,
    });
    if (!result.ok) {
      els.evalResultBox.className = "result-box";
      els.evalResultBox.innerHTML = `<div class="diag-card">${escapeHtml(result.error)}</div>`;
      return;
    }
    els.evalResultBox.className = "result-box";
    els.evalResultBox.innerHTML = `
      <div class="kv-grid">
        <div class="kv-key">Inferred Type</div><div class="kv-val">${escapeHtml(result.type)}</div>
        <div class="kv-key">Decoded Value</div><div class="kv-val">${escapeHtml(result.friendly)}</div>
        <div class="kv-key">Kernel Val</div><div class="kv-val">${escapeHtml(result.value)} (|v| = ${result.val_size})</div>
        <div class="kv-key">Work Cost</div><div class="kv-val">${result.cost_steps} step(s) · ${elapsedMs}ms</div>
        <div class="kv-key">Size Bound</div><div class="kv-val">${escapeHtml(result.size_poly)}</div>
        <div class="kv-key">Cost Bound</div><div class="kv-val">${escapeHtml(result.cost_poly)}</div>
      </div>
    `;
  } catch (err) {
    els.evalResultBox.innerHTML = `<div class="diag-card">${escapeHtml(err.message)}</div>`;
  } finally {
    els.btnRunEval.disabled = false;
  }
}

/* ---- Layer 4 Program Extraction Action ---- */
async function runExtraction() {
  els.btnRunExtract.disabled = true;
  els.extractStatus.className = "status-note";
  els.extractStatus.classList.remove("hidden");
  els.extractStatus.textContent = "Running ¬¬-translation / Dialectica / KPT extraction…";
  const target = els.extractTarget.value;
  try {
    const { result, elapsedMs } = await rpcCall("extract", {
      source: els.sourceEditor.value,
      theorem: els.extractTheorem.value,
      target,
      mode: els.extractMode.value,
      force_neg_trans: Boolean(els.extractForceNeg.checked),
    });
    if (!result.ok) {
      els.extractStatus.className = "status-note is-error";
      els.extractStatus.textContent = result.error;
      return;
    }
    STATE.lastExtractCode = result.code;
    const extMap = { rust: "rs", python: "py", ocaml: "ml", lisp: "lisp", haskell: "hs", ir: "ir" };
    STATE.lastExtractExt = extMap[target] || "txt";
    els.extractStatus.className = "status-note";
    els.extractStatus.textContent = `Extracted ${target.toUpperCase()} (${result.code.split("\n").length} lines) in ${elapsedMs}ms — post-checked CProof & simplified via simplify_htm.`;
    els.extractOutput.textContent = result.code;
  } catch (err) {
    els.extractStatus.className = "status-note is-error";
    els.extractStatus.textContent = err.message;
  } finally {
    els.btnRunExtract.disabled = false;
  }
}

/* ---- Layer 1 Rocq / S-Expr Certificate Export Action ---- */
async function runExportCert() {
  els.btnRunCert.disabled = true;
  els.certMeta.classList.remove("hidden");
  els.certMeta.innerHTML = '<span class="meta-chip">Slicing dependency closure &amp; serializing…</span>';
  const format = els.certFormat.value;
  try {
    const { result, elapsedMs } = await rpcCall("export_cert", {
      source: els.sourceEditor.value,
      theorem: els.certTheorem.value,
      format,
    });
    if (!result.ok) {
      els.certMeta.innerHTML = `<span class="diag-card">${escapeHtml(result.error)}</span>`;
      return;
    }
    STATE.lastCertContent = result.content;
    STATE.lastCertExt = format === "rocq" ? "v" : "sexpr";
    els.certMeta.innerHTML = `
      <span class="meta-chip">Format: ${escapeHtml(format)}</span>
      <span class="meta-chip">Slice: ${result.sliced_entries} / ${result.total_entries} theorem entries</span>
      <span class="meta-chip">${result.content.split("\n").length} lines · ${elapsedMs}ms</span>
    `;
    els.certOutput.textContent = result.content;
  } catch (err) {
    els.certMeta.innerHTML = `<span class="diag-card">${escapeHtml(err.message)}</span>`;
  } finally {
    els.btnRunCert.disabled = false;
  }
}

/* ---- Tabs, Clipboard, Downloads, Theme ---- */
function activateTab(tabName) {
  for (const btn of els.tabBtns) {
    const active = btn.dataset.tab === tabName;
    btn.classList.toggle("active", active);
    btn.setAttribute("aria-selected", active ? "true" : "false");
  }
  for (const panel of els.tabPanels) {
    panel.classList.toggle("active", panel.id === `tab-panel-${tabName}`);
  }
}

function downloadText(filename, content) {
  const blob = new Blob([content], { type: "text/plain;charset=utf-8" });
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url;
  a.download = filename;
  document.body.appendChild(a);
  a.click();
  a.remove();
  URL.revokeObjectURL(url);
}

async function copyText(text, btn) {
  if (!text) return;
  const orig = btn.textContent;
  try {
    await navigator.clipboard.writeText(text);
    btn.textContent = "Copied!";
    setTimeout(() => {
      btn.textContent = orig;
    }, 1300);
  } catch (_err) {
    btn.textContent = "Copy failed";
    setTimeout(() => {
      btn.textContent = orig;
    }, 1300);
  }
}

function toggleTheme() {
  const html = document.documentElement;
  const next = html.getAttribute("data-theme") === "dark" ? "light" : "dark";
  html.setAttribute("data-theme", next);
  els.themeLabel.textContent = next === "dark" ? "Light" : "Dark";
  localStorage.setItem("polly_theme", next);
}

/* ---- Event Wiring ---- */
function wireEvents() {
  els.btnVerify.addEventListener("click", verifyCurrentSource);
  els.btnNewScratch.addEventListener("click", loadScratchModule);
  els.btnTheme.addEventListener("click", toggleTheme);
  els.corpusSearch.addEventListener("input", renderCorpusList);

  els.btnToggleGuide.addEventListener("click", () => {
    const hidden = els.guideBody.classList.toggle("hidden");
    els.btnToggleGuide.textContent = hidden ? "Show Guide" : "Hide Guide";
    els.btnToggleGuide.setAttribute("aria-expanded", hidden ? "false" : "true");
  });

  els.btnFillHoles.addEventListener("click", () => {
    const entry = getActiveEntry();
    if (!entry?.solved_source) return;
    els.sourceEditor.value = entry.solved_source;
    STATE.isDirty = true;
    els.dirtyIndicator.classList.remove("hidden");
    els.btnResetSource.classList.remove("hidden");
    renderEditorHighlightAndGutter();
    verifyCurrentSource();
  });

  els.btnResetSource.addEventListener("click", () => {
    els.sourceEditor.value = STATE.originalSource;
    STATE.isDirty = false;
    els.dirtyIndicator.classList.add("hidden");
    els.btnResetSource.classList.add("hidden");
    renderEditorHighlightAndGutter();
    verifyCurrentSource();
  });

  els.btnDownloadSource.addEventListener("click", () => {
    downloadText(els.editorFilename.textContent || "module.polly", els.sourceEditor.value);
  });

  els.sourceEditor.addEventListener("input", () => {
    STATE.isDirty = els.sourceEditor.value !== STATE.originalSource;
    els.dirtyIndicator.classList.toggle("hidden", !STATE.isDirty);
    els.btnResetSource.classList.toggle("hidden", !STATE.isDirty);
    renderEditorHighlightAndGutter();
    clearTimeout(STATE.autoCheckTimer);
    if (els.chkAutoCheck && els.chkAutoCheck.checked && STATE.wasmReady) {
      STATE.autoCheckTimer = setTimeout(() => {
        verifyCurrentSource();
      }, 320);
    }
  });

  els.sourceEditor.addEventListener("scroll", syncEditorScroll);
  els.sourceEditor.addEventListener("click", updateCursorAndHover);
  els.sourceEditor.addEventListener("keyup", updateCursorAndHover);

  els.sourceEditor.addEventListener("keydown", (e) => {
    if ((e.ctrlKey || e.metaKey) && e.key === "Enter") {
      e.preventDefault();
      verifyCurrentSource();
      return;
    }
    if (e.key === "Tab") {
      e.preventDefault();
      const start = els.sourceEditor.selectionStart;
      const end = els.sourceEditor.selectionEnd;
      const val = els.sourceEditor.value;
      els.sourceEditor.value = `${val.slice(0, start)}  ${val.slice(end)}`;
      els.sourceEditor.setSelectionRange(start + 2, start + 2);
      els.sourceEditor.dispatchEvent(new Event("input"));
    }
  });

  for (const btn of els.tabBtns) {
    btn.addEventListener("click", () => activateTab(btn.dataset.tab));
  }

  els.btnRunEval.addEventListener("click", runEvalExpr);
  els.evalExprInput.addEventListener("keydown", (e) => {
    if (e.key === "Enter") {
      e.preventDefault();
      runEvalExpr();
    }
  });

  els.btnRunExtract.addEventListener("click", runExtraction);
  els.btnCopyExtract.addEventListener("click", () =>
    copyText(STATE.lastExtractCode || els.extractOutput.textContent, els.btnCopyExtract)
  );
  els.btnDownloadExtract.addEventListener("click", () => {
    const base = (els.extractTheorem.value || els.editorModuleName.textContent.replace("module: ", "") || "extracted").replace(/\W+/g, "_");
    downloadText(`${base}.${STATE.lastExtractExt}`, STATE.lastExtractCode || els.extractOutput.textContent);
  });

  els.btnRunCert.addEventListener("click", runExportCert);
  els.btnCopyCert.addEventListener("click", () =>
    copyText(STATE.lastCertContent || els.certOutput.textContent, els.btnCopyCert)
  );
  els.btnDownloadCert.addEventListener("click", () => {
    const base = (els.certTheorem.value || els.editorModuleName.textContent.replace("module: ", "") || "certificate").replace(/\W+/g, "_");
    downloadText(`${base}.${STATE.lastCertExt}`, STATE.lastCertContent || els.certOutput.textContent);
  });
}

/* ---- Boot Sequence ---- */
async function boot() {
  const savedTheme = localStorage.getItem("polly_theme");
  if (savedTheme === "dark" || savedTheme === "light") {
    document.documentElement.setAttribute("data-theme", savedTheme);
    els.themeLabel.textContent = savedTheme === "dark" ? "Light" : "Dark";
  }

  wireEvents();

  const [corpusResp, wasmInit] = await Promise.all([
    fetch("./corpus.json").then((r) => {
      if (!r.ok) throw new Error(`HTTP ${r.status} loading corpus.json`);
      return r.json();
    }),
    rpcCall("init"),
  ]);

  STATE.corpus = corpusResp.entries || [];
  STATE.wasmReady = true;
  setKernelStatus("ready", `WASM Ready (${wasmInit.result?.elapsedMs || 0}ms)`);

  const urlParams = new URLSearchParams(window.location.search);
  const requestedId = urlParams.get("example");
  const initialId =
    (requestedId && STATE.corpus.some((e) => e.id === requestedId) && requestedId) ||
    (STATE.corpus.some((e) => e.id === "tutorial_holes") ? "tutorial_holes" : STATE.corpus[0]?.id);

  if (initialId) {
    selectCorpusEntry(initialId);
  } else {
    loadScratchModule();
  }
}

boot().catch((err) => {
  setKernelStatus("error", `Startup failed: ${err.message}`);
  els.verifySummaryCard.className = "summary-banner summary-err";
  els.verifySummaryCard.textContent = `Failed to initialize studio: ${err.message}`;
});
