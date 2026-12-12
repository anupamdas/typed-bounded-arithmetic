//! Layer 3: Proof-producing tactics and decision procedures compiling to `crate::kernel::KProof`.

pub mod induct;
pub mod simplify;
pub mod sub_refl;

pub use induct::{
    prove_list_ind, prove_n1_ind, prove_sub_ind, select_constructive_ind_axiom,
    select_general_ind_axiom,
};
pub use simplify::{
    abstract_term_in_fm, abstract_term_in_tm, build_rw_step, prove_cong, reduce_term_eq,
};
pub use sub_refl::prove_sub_refl;
