//! Rocq certificate bridge (Layer 1 -> verified Rocq `KernelChecker.v` artifacts).

pub mod export;

pub use export::{default_rocq_theories_dir, export_module_to_rocq, verify_with_coqc};
