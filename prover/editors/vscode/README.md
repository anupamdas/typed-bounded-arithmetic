# Polly VS Code Extension

Lightweight syntax highlighting and zero-dependency LSP 3.17 integration for `.polly` bounded-arithmetic developments via `polly lsp`.

## Features

- Syntax highlighting for sorts (`Zero`, `One`, `Two`, `N1`, `W2`, `PureTree`, `List`, `Rose`, `mu`), prefix theory budgets (`theorem [IPV]`, `theorem [PV]`, `[IS12]`, `[S12]`, ..., `[IS2]`, `[S2]`), `rec def ... bounded_by`, tactics (`n1_ind`, `list_ind`, `tree_ind`, `sub_ind`, `n1_ring`, `n1_linarith`, `decide`, `sub_auto`, `contradiction`, `discriminate`), and interactive goal holes (`?`, `?label`).
- Live parse/elaboration/kernel diagnostics and interactive goal-hole context inspection (`textDocument/publishDiagnostics`).
- Hover tooltips (`textDocument/hover`) displaying Theorem 2.11 size/cost polynomial bounds on `def`/`rec def`, footprints and Witness/KPT extractability on `theorem`s, and goal-hole states on `?` / `?label`.
- Document outline (`textDocument/documentSymbol`) for `type`, `def`/`rec def`, and `theorem` declarations.

## Local Setup

1. Build the `polly` binary (`make prover` at repo root) and add `prover/target/debug` to `PATH` (or configure `polly.executablePath` in VS Code settings).
2. Symlink `prover/editors/vscode` into `~/.vscode/extensions/polly-vscode` (or launch VS Code with `--extensionDevelopmentPath=/path/to/prover/editors/vscode`).
3. Optional: set `polly.includeDirs` in workspace settings for additional `-I` search directories.
