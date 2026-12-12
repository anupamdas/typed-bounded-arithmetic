//! Layer 2: Human-readable `.mupv` surface syntax, parser, and bidirectional elaborator.

pub mod ast;
pub mod elab;
pub mod lexer;
pub mod parser;

pub use ast::{SBoundKind, SDecl, SFm, SModule, SProof, STactic, STm, STy};
pub use elab::{elaborate_module, parse_and_elaborate_expr, parse_and_elaborate_mupv};
pub use lexer::{Span, SurfaceError};
pub use parser::{parse_surface_module, parse_surface_term};
