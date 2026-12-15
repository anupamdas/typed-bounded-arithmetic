// Zero-npm-dependency VS Code client connecting directly to `polly lsp` via stdio Content-Length JSON-RPC 2.0.
const vscode = require("vscode");
const { spawn } = require("child_process");

class PollyLspClient {
  constructor(command, args, diagnostics) {
    this.diagnostics = diagnostics;
    this.nextId = 1;
    this.pending = new Map();
    this.buf = Buffer.alloc(0);
    this.proc = spawn(command, args, { stdio: ["pipe", "pipe", "pipe"] });
    this.proc.stdout.on("data", (chunk) => this._onData(chunk));
    this.proc.stderr.on("data", (chunk) => {
      console.error("[polly lsp]", chunk.toString("utf8"));
    });
    this.proc.on("exit", () => {
      for (const [, entry] of this.pending) {
        entry.reject(new Error("polly lsp exited"));
      }
      this.pending.clear();
    });
  }

  _send(msg) {
    if (!this.proc || !this.proc.stdin.writable) return;
    const body = Buffer.from(JSON.stringify(msg), "utf8");
    const hdr = Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, "ascii");
    this.proc.stdin.write(Buffer.concat([hdr, body]));
  }

  request(method, params) {
    const id = this.nextId++;
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this._send({ jsonrpc: "2.0", id, method, params });
    });
  }

  notify(method, params) {
    this._send({ jsonrpc: "2.0", method, params });
  }

  _onData(chunk) {
    this.buf = Buffer.concat([this.buf, chunk]);
    while (true) {
      const sep = this.buf.indexOf("\r\n\r\n");
      if (sep < 0) return;
      const headerText = this.buf.slice(0, sep).toString("ascii");
      const match = /Content-Length:\s*(\d+)/i.exec(headerText);
      if (!match) {
        this.buf = this.buf.slice(sep + 4);
        continue;
      }
      const len = Number(match[1]);
      const total = sep + 4 + len;
      if (this.buf.length < total) return;
      const payload = this.buf.slice(sep + 4, total).toString("utf8");
      this.buf = this.buf.slice(total);
      let msg;
      try {
        msg = JSON.parse(payload);
      } catch (_) {
        continue;
      }
      if (msg.id !== undefined && this.pending.has(msg.id)) {
        const entry = this.pending.get(msg.id);
        this.pending.delete(msg.id);
        if (msg.error) entry.reject(new Error(msg.error.message || "LSP error"));
        else entry.resolve(msg.result);
      } else if (msg.method === "textDocument/publishDiagnostics" && msg.params) {
        const uri = vscode.Uri.parse(msg.params.uri);
        const list = (msg.params.diagnostics || []).map((d) => {
          const r = new vscode.Range(
            d.range.start.line,
            d.range.start.character,
            d.range.end.line,
            d.range.end.character
          );
          const sev =
            d.severity === 1
              ? vscode.DiagnosticSeverity.Error
              : d.severity === 2
              ? vscode.DiagnosticSeverity.Warning
              : vscode.DiagnosticSeverity.Information;
          const diag = new vscode.Diagnostic(r, d.message, sev);
          diag.source = d.source || "polly";
          return diag;
        });
        this.diagnostics.set(uri, list);
      }
    }
  }

  async initialize(rootUri) {
    await this.request("initialize", {
      processId: process.pid,
      rootUri: rootUri || null,
      capabilities: {},
    });
    this.notify("initialized", {});
  }

  async dispose() {
    try {
      await this.request("shutdown", null);
      this.notify("exit", null);
    } catch (_) {
      try {
        this.proc.kill();
      } catch (_) {}
    }
  }
}

let client;

async function activate(context) {
  const cfg = vscode.workspace.getConfiguration("polly");
  const exe = cfg.get("executablePath", "polly");
  const includeDirs = cfg.get("includeDirs", []);
  const args = ["lsp"];
  for (const dir of includeDirs) {
    args.push("-I", dir);
  }
  const diagnostics = vscode.languages.createDiagnosticCollection("polly");
  context.subscriptions.push(diagnostics);

  client = new PollyLspClient(exe, args, diagnostics);
  const rootUri =
    vscode.workspace.workspaceFolders && vscode.workspace.workspaceFolders.length > 0
      ? vscode.workspace.workspaceFolders[0].uri.toString()
      : null;
  await client.initialize(rootUri);

  for (const doc of vscode.workspace.textDocuments) {
    if (doc.languageId === "polly") {
      client.notify("textDocument/didOpen", {
        textDocument: {
          uri: doc.uri.toString(),
          languageId: "polly",
          version: doc.version,
          text: doc.getText(),
        },
      });
    }
  }

  context.subscriptions.push(
    vscode.workspace.onDidOpenTextDocument((doc) => {
      if (doc.languageId === "polly") {
        client.notify("textDocument/didOpen", {
          textDocument: {
            uri: doc.uri.toString(),
            languageId: "polly",
            version: doc.version,
            text: doc.getText(),
          },
        });
      }
    }),
    vscode.workspace.onDidChangeTextDocument((ev) => {
      if (ev.document.languageId === "polly") {
        client.notify("textDocument/didChange", {
          textDocument: {
            uri: ev.document.uri.toString(),
            version: ev.document.version,
          },
          contentChanges: [{ text: ev.document.getText() }],
        });
      }
    }),
    vscode.workspace.onDidSaveTextDocument((doc) => {
      if (doc.languageId === "polly") {
        client.notify("textDocument/didSave", {
          textDocument: { uri: doc.uri.toString() },
          text: doc.getText(),
        });
      }
    }),
    vscode.workspace.onDidCloseTextDocument((doc) => {
      if (doc.languageId === "polly") {
        client.notify("textDocument/didClose", {
          textDocument: { uri: doc.uri.toString() },
        });
      }
    }),
    vscode.languages.registerHoverProvider("polly", {
      async provideHover(doc, pos) {
        const res = await client.request("textDocument/hover", {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character },
        });
        if (!res || !res.contents) return null;
        const value =
          typeof res.contents === "string" ? res.contents : res.contents.value || "";
        return new vscode.Hover(new vscode.MarkdownString(value));
      },
    }),
    vscode.languages.registerDocumentSymbolProvider("polly", {
      async provideDocumentSymbols(doc) {
        const res = await client.request("textDocument/documentSymbol", {
          textDocument: { uri: doc.uri.toString() },
        });
        if (!Array.isArray(res)) return [];
        return res.map((s) => {
          const rng = new vscode.Range(
            s.range.start.line,
            s.range.start.character,
            s.range.end.line,
            s.range.end.character
          );
          const sel = new vscode.Range(
            s.selectionRange.start.line,
            s.selectionRange.start.character,
            s.selectionRange.end.line,
            s.selectionRange.end.character
          );
          const kind =
            s.kind === 23
              ? vscode.SymbolKind.Struct
              : s.kind === 12
              ? vscode.SymbolKind.Function
              : vscode.SymbolKind.Method;
          return new vscode.DocumentSymbol(s.name, s.detail || "", kind, rng, sel);
        });
      },
    })
  );
}

async function deactivate() {
  if (client) {
    await client.dispose();
    client = undefined;
  }
}

module.exports = { activate, deactivate };
