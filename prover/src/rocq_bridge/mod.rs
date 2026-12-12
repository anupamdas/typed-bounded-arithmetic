//! Rocq certificate bridge (Layer 1 -> verified Rocq `KernelChecker.v` artifacts).

pub mod export;

pub use export::{
    default_rocq_theories_dir, export_module_to_rocq, slice_module_by_names,
    slice_module_closure, verify_with_coqc,
};
