//! Zero-dependency JSON interchange and LSP 3.17 stdio server for `.polly`.

pub mod json;
pub mod server;

pub use json::{json_escape_str, parse_json, JsonVal};
pub use server::{read_lsp_message, run_stdio_lsp, uri_to_path, write_lsp_message, LspSession};
