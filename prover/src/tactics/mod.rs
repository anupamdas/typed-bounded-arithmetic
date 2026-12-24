//! Layer 3: Proof-producing tactics and decision procedures compiling to `crate::kernel::KProof`.

pub mod cases;
pub mod decide;
pub mod delta0_lem;
pub mod induct;
pub mod n1_arith;
pub mod rec_def;
pub mod simplify;
pub mod sub_auto;
pub mod sub_refl;

pub use cases::{
    prove_cases_list, prove_cases_mu, prove_cases_n1, prove_cases_prod, prove_cases_pure_tree,
    prove_cases_sum, prove_cases_two,
};
pub use decide::prove_ground_decide;
pub use delta0_lem::prove_delta0_lem;
pub use induct::{
    prove_list_ind, prove_n1_ind, prove_pure_tree_ind, prove_sub_ind,
    select_constructive_ind_axiom, select_general_ind_axiom, select_general_ind_axiom_with_spec,
};
pub use n1_arith::{
    prove_mu_free_norm_upper_bound, prove_n1_linarith, prove_n1_ring, prove_remark_4_6_i1_guard,
    prove_remark_4_6_iter_unfold,
};
pub use rec_def::{compile_rec_def, ktm_drop_unused_var, ktm_uses_var, RecDefKind, RecDefSpec};
pub use simplify::{
    abstract_term_in_fm, abstract_term_in_tm, build_rw_step, fixed_mu_free_norm, is_mu_free,
    mu_free_bound_term, mu_free_max_norm, prove_closed_func_map_id, prove_cong,
    prove_fixed_mu_free_norm_eq, reduce_term_eq, reduce_term_eq_d1,
};
pub use sub_auto::{prove_contradiction, prove_sub_auto};
pub use sub_refl::prove_sub_refl;
