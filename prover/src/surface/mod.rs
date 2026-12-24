//! Layer 2: Human-readable `.polly` surface syntax, parser, and bidirectional elaborator.

pub mod ast;
pub mod elab;
pub mod lexer;
pub mod parser;
pub mod pretty;

pub use ast::{
    SBoundKind, SDecl, SFm, SImport, SModule, SProof, SSimpArg, STactic, STheoryBudget, STm,
    STmMatchArm, STmMatchPat, STy,
};
pub use elab::{
    collect_goal_holes, collect_goal_holes_file, default_stdlib_dir, elaborate_module,
    elaborate_polly_with_resolver, embedded_stdlib_source, inspect_polly_file, inspect_polly_str,
    load_and_elaborate_polly_file, load_and_elaborate_polly_str, parse_and_elaborate_expr,
    parse_and_elaborate_expr_in_file, parse_and_elaborate_expr_in_str, parse_and_elaborate_polly,
    suggest_hole_scaffolds, GoalHole, HoleScaffold, ImportedDefInfo, ImportedThmInfo,
    InspectDiagnostic, InspectReport, InspectedDef, InspectedThm, InspectedTypeDef, LoadedProgram,
    TacticStateSnapshot,
};
pub use lexer::{Span, SurfaceError};
pub use parser::{parse_surface_module, parse_surface_term};
pub use pretty::{
    pretty_footprint, pretty_kfm, pretty_kfm_with_abbrevs, pretty_ktm, pretty_ktm_with_abbrevs,
    pretty_ty, PrettyAbbrev,
};
