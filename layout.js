/*
 * Polly Browser Studio — user-resizable frames.
 *
 * Zero-dependency (vanilla JS) controller for the three drag splitters:
 *   #split-sidebar   : width of the Modules & Case Studies sidebar
 *   #split-workbench : width of the Proofs & Goals / Eval / Extraction / Rocq workbench
 *   #split-hover     : height of the LSP hover panel under the editor
 * The editor (coding frame) takes the remaining width/height.
 *
 * Interaction: pointer drag (mouse / touch / pen), arrow keys when a splitter
 * is focused (Shift = larger steps, Home = reset), double-click to reset one
 * pane, Escape cancels an in-progress drag, and the header "Reset Layout"
 * button restores every default. Sizes persist in localStorage ("polly_layout")
 * and are re-clamped whenever the window is resized.
 */
(function () {
  "use strict";

  const STORAGE_KEY = "polly_layout";
  const SPLITTER_PX = 6;
  const MIN_EDITOR_W = 280;
  const MIN_EDITOR_SHELL_H = 120;
  const LIMITS = {
    sidebar: { min: 160, max: 640 },
    workbench: { min: 280, max: 1400 },
    hover: { min: 28, max: 900 },
  };
  const KEY_STEP = 16;
  const KEY_STEP_LARGE = 64;

  const workspace = document.querySelector(".workspace");
  const sidebar = document.querySelector(".sidebar");
  const editorPane = document.querySelector(".editor-pane");
  const editorShell = document.querySelector(".editor-shell");
  const hoverBar = document.getElementById("hover-bar");
  const workbench = document.querySelector(".workbench-pane");
  const splitSidebar = document.getElementById("split-sidebar");
  const splitWorkbench = document.getElementById("split-workbench");
  const splitHover = document.getElementById("split-hover");
  const btnReset = document.getElementById("btn-reset-layout");

  if (!workspace || !sidebar || !editorPane || !workbench || !hoverBar) return;

  /** @type {{sidebar: number|null, workbench: number|null, hover: number|null}} */
  const sizes = { sidebar: null, workbench: null, hover: null };

  function loadSizes() {
    try {
      const raw = localStorage.getItem(STORAGE_KEY);
      if (!raw) return;
      const parsed = JSON.parse(raw);
      for (const k of Object.keys(sizes)) {
        const v = parsed && parsed[k];
        sizes[k] = typeof v === "number" && Number.isFinite(v) && v > 0 ? v : null;
      }
    } catch (_) {
      /* corrupt or unavailable storage: fall back to defaults */
    }
  }

  function saveSizes() {
    try {
      if (sizes.sidebar === null && sizes.workbench === null && sizes.hover === null) {
        localStorage.removeItem(STORAGE_KEY);
      } else {
        localStorage.setItem(STORAGE_KEY, JSON.stringify(sizes));
      }
    } catch (_) {
      /* storage may be disabled (private mode); resizing still works */
    }
  }

  const clampRange = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
  const isVisible = (el) => !!el && el.offsetParent !== null;
  const width = (el) => el.getBoundingClientRect().width;
  const height = (el) => el.getBoundingClientRect().height;

  /** Maximum width for one side column, leaving room for the editor and the other column. */
  function maxColumnWidth(which) {
    const total = width(workspace);
    const other = which === "sidebar" ? width(workbench) : width(sidebar);
    const room = total - other - MIN_EDITOR_W - 2 * SPLITTER_PX;
    return Math.max(LIMITS[which].min, Math.min(LIMITS[which].max, room));
  }

  function maxHoverHeight() {
    const shellH = editorShell ? height(editorShell) : 0;
    const room = shellH + height(hoverBar) - MIN_EDITOR_SHELL_H;
    return Math.max(LIMITS.hover.min, Math.min(LIMITS.hover.max, room));
  }

  function clampSize(which, v) {
    if (which === "hover") return Math.round(clampRange(v, LIMITS.hover.min, maxHoverHeight()));
    return Math.round(clampRange(v, LIMITS[which].min, maxColumnWidth(which)));
  }

  function applySizes() {
    if (sizes.sidebar !== null) workspace.style.setProperty("--sidebar-w", `${sizes.sidebar}px`);
    else workspace.style.removeProperty("--sidebar-w");

    if (sizes.workbench !== null) workspace.style.setProperty("--workbench-w", `${sizes.workbench}px`);
    else workspace.style.removeProperty("--workbench-w");

    if (sizes.hover !== null) {
      editorPane.style.setProperty("--hover-h", `${sizes.hover}px`);
      editorPane.classList.add("hover-sized");
    } else {
      editorPane.style.removeProperty("--hover-h");
      editorPane.classList.remove("hover-sized");
    }
    updateAria();
  }

  function updateAria() {
    const pairs = [
      [splitSidebar, "sidebar", () => width(sidebar)],
      [splitWorkbench, "workbench", () => width(workbench)],
      [splitHover, "hover", () => height(hoverBar)],
    ];
    for (const [el, which, measure] of pairs) {
      if (!el) continue;
      el.setAttribute("aria-valuemin", String(LIMITS[which].min));
      el.setAttribute("aria-valuemax", String(LIMITS[which].max));
      el.setAttribute("aria-valuenow", String(Math.round(measure())));
    }
  }

  /** Current rendered size of a pane (used as the starting point for drags / key steps). */
  function currentSize(which) {
    if (which === "sidebar") return width(sidebar);
    if (which === "workbench") return width(workbench);
    return height(hoverBar);
  }

  function setSize(which, v) {
    sizes[which] = clampSize(which, v);
    applySizes();
  }

  function resetSize(which) {
    sizes[which] = null;
    applySizes();
    saveSizes();
  }

  function resetAll() {
    sizes.sidebar = sizes.workbench = sizes.hover = null;
    applySizes();
    saveSizes();
  }

  /** Re-clamp persisted sizes after viewport changes so the editor never collapses. */
  function reclampAll() {
    let changed = false;
    for (const which of ["sidebar", "workbench", "hover"]) {
      if (sizes[which] === null) continue;
      // In the stacked (mobile) layout the column splitters are hidden; keep the
      // stored desktop widths untouched rather than clamping against full-width panes.
      const handle = which === "sidebar" ? splitSidebar : which === "workbench" ? splitWorkbench : splitHover;
      if (!isVisible(handle)) continue;
      const v = clampSize(which, sizes[which]);
      if (v !== sizes[which]) {
        sizes[which] = v;
        changed = true;
      }
    }
    applySizes();
    if (changed) saveSizes();
  }

  /**
   * Attach drag + keyboard + double-click behavior.
   * @param {HTMLElement|null} handle
   * @param {"sidebar"|"workbench"|"hover"} which
   * @param {"x"|"y"} axis
   * @param {1|-1} sign  +1 if moving right/down grows the pane, -1 otherwise
   */
  function wireSplitter(handle, which, axis, sign) {
    if (!handle) return;
    let drag = null;

    const finish = (commit) => {
      if (!drag) return;
      if (!commit) {
        sizes[which] = drag.prevStored;
        applySizes();
      } else {
        saveSizes();
      }
      try {
        handle.releasePointerCapture(drag.pointerId);
      } catch (_) {
        /* already released */
      }
      handle.classList.remove("dragging");
      document.body.classList.remove("is-resizing", "resizing-col", "resizing-row");
      drag = null;
    };

    handle.addEventListener("pointerdown", (ev) => {
      if (ev.button !== undefined && ev.button !== 0) return;
      if (!isVisible(handle)) return;
      ev.preventDefault();
      drag = {
        pointerId: ev.pointerId,
        start: axis === "x" ? ev.clientX : ev.clientY,
        startSize: currentSize(which),
        prevStored: sizes[which],
      };
      handle.setPointerCapture(ev.pointerId);
      handle.classList.add("dragging");
      document.body.classList.add("is-resizing", axis === "x" ? "resizing-col" : "resizing-row");
      handle.focus({ preventScroll: true });
    });

    handle.addEventListener("pointermove", (ev) => {
      if (!drag || ev.pointerId !== drag.pointerId) return;
      const pos = axis === "x" ? ev.clientX : ev.clientY;
      setSize(which, drag.startSize + sign * (pos - drag.start));
    });

    handle.addEventListener("pointerup", (ev) => {
      if (drag && ev.pointerId === drag.pointerId) finish(true);
    });
    handle.addEventListener("pointercancel", () => finish(false));
    handle.addEventListener("lostpointercapture", () => finish(true));

    handle.addEventListener("dblclick", (ev) => {
      ev.preventDefault();
      resetSize(which);
    });

    handle.addEventListener("keydown", (ev) => {
      if (ev.key === "Escape" && drag) {
        ev.preventDefault();
        finish(false);
        return;
      }
      if (ev.key === "Home" || ev.key === "Enter") {
        ev.preventDefault();
        resetSize(which);
        return;
      }
      const step = ev.shiftKey ? KEY_STEP_LARGE : KEY_STEP;
      let delta = 0;
      if (axis === "x") {
        if (ev.key === "ArrowLeft") delta = -step;
        else if (ev.key === "ArrowRight") delta = step;
      } else {
        if (ev.key === "ArrowUp") delta = -step;
        else if (ev.key === "ArrowDown") delta = step;
      }
      if (!delta) return;
      ev.preventDefault();
      setSize(which, currentSize(which) + sign * delta);
      saveSizes();
    });
  }

  // Sidebar grows when dragged right; workbench grows when dragged left;
  // hover panel grows when its top edge is dragged up.
  wireSplitter(splitSidebar, "sidebar", "x", 1);
  wireSplitter(splitWorkbench, "workbench", "x", -1);
  wireSplitter(splitHover, "hover", "y", -1);

  if (btnReset) btnReset.addEventListener("click", resetAll);

  let resizeRaf = 0;
  window.addEventListener("resize", () => {
    if (resizeRaf) cancelAnimationFrame(resizeRaf);
    resizeRaf = requestAnimationFrame(() => {
      resizeRaf = 0;
      reclampAll();
    });
  });

  loadSizes();
  applySizes();
  // Clamp once layout has settled (fonts / guide banner may change heights).
  requestAnimationFrame(reclampAll);

  // Small debugging / testing hook (no globals are required by app.js).
  window.pollyLayout = {
    get sizes() {
      return { ...sizes };
    },
    reset: resetAll,
  };
})();
