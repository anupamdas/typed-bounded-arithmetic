//! Trusted kernel layer (Layer 1) matching `rocq/theories/KernelChecker.v`.

pub mod footprint;
pub mod formulas;
pub mod proof;
pub mod terms;
pub mod types;

pub use footprint::{IndTier, Footprint, Mode};
pub use formulas::{
    check_kfm, ind_hyp_ante, is_delta0, is_pi_prec, is_pi_prec_pos, is_sigma_prec,
    is_sigma_prec_pos, kfm_bexists_prec, kfm_bexists_strict_sub, kfm_bexists_sub,
    kfm_bforall_prec, kfm_bforall_strict_sub, kfm_bforall_sub, kfm_eq_erased, kfm_guard_eq,
    kfm_iff, kfm_not, kfm_prec, kfm_ren, kfm_shift, kfm_strict_sub, kfm_subst, kfm_subst0,
    sub_ind_fm, KFm,
};
pub use proof::{check_kaxiom, check_module, CheckedThm, KAxiom, KProof, KThmEntry, KernelError};
pub use terms::{
    def_ktm, emp_ktm, infer_kbranches, infer_ktype, iter_step_cand, ktm_cons, ktm_eq_erased,
    ktm_ff, ktm_nat, ktm_nil, ktm_ren, ktm_shift, ktm_subst, ktm_subst0, ktm_succ, ktm_tt,
    ktm_w2_bits, ktm_zero_n1, uses_var, KTm,
};
pub use types::{
    f_list, f_n1, f_pure_tree, f_rose, inhab_ty, is_closed, is_inhabited, ty_inst, ty_list,
    ty_n1, ty_pure_tree, ty_ren, ty_rose, ty_shift, ty_subst, ty_subst0, ty_two, ty_w2,
    unfold_mu, wf_ctx, wf_ty, Ctx, Ty,
};
