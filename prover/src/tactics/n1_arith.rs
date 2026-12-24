//! Proof-producing `N1` commutative-semiring normalizer, linear-arithmetic solver,
//! and Remark 4.6 `mu`-free norm bound automation (`[muIPV]`-only, zero external crates).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use crate::kernel::formulas::kfm_inst_args;
use crate::kernel::types::up_ren;
use crate::kernel::{
    check_kaxiom, emp_ktm, infer_ktype, kfm_ren, kfm_shift, kfm_subst0, ktm_eq_erased, ktm_nat,
    ktm_ren, ktm_shift, ktm_subst0, ktm_succ, ktm_zero_n1, ty_n1, Footprint, KAxiom, KFm, KProof,
    KThmEntry, KTm, Ty,
};
use crate::surface::parse_and_elaborate_polly;
use crate::tactics::simplify::{
    abstract_term_in_fm, is_mu_free, mu_free_bound_term, mu_free_max_norm, prove_cong,
    prove_fixed_mu_free_norm_eq, reduce_term_eq,
};
use crate::tactics::sub_refl::prove_sub_refl;

const BOOTSTRAP_N1_POLLY: &str = r#"
module bootstrap_n1

def pred (n : N1) : N1 :=
  case out(n) {
    inl u => 0
  | inr m => m
  }

theorem [IPV] succ_neq_zero (n : N1) : succ(n) != 0 := by {
  intro h;
  have hsym : 0 = succ(n) := by { sym; exact h }
  have hdis : inl[One, N1](()) = inr[One, N1](n) := by {
    trans out(0) { simp_eq } {
      trans out(succ(n)) { cong (x => out(x)) hsym } { simp_eq }
    }
  }
  apply ax_d3_disj((), n) { exact hdis }
}

theorem [IPV] succ_inj (a : N1) (b : N1) : succ(a) = succ(b) -> a = b := by {
  intro h;
  trans pred(succ(a)) { simp_eq } {
    trans pred(succ(b)) { cong (x => pred(x)) h } { simp_eq }
  }
}

theorem [IPV] add_zero_l (n : N1) : 0 + n = n := by { simp_eq }

theorem [IPV] add_n_zero (n : N1) : n + 0 = n := by {
  n1_ind n {
    zero => simp_eq
  | succ k ih => simp; rw ih; refl
  }
}

theorem [IPV] add_succ_r (m : N1) (n : N1) : m + succ(n) = succ(m + n) := by {
  n1_ind m {
    zero => simp_eq
  | succ k ih => simp; rw ih; refl
  }
}

theorem [IPV] add_succ_l (m : N1) (n : N1) : succ(m) + n = succ(m + n) := by { simp_eq }

theorem [IPV] add_comm (m : N1) (n : N1) : m + n = n + m := by {
  n1_ind m {
    zero => simp; rw add_n_zero(n); refl
  | succ k ih => simp; rw ih; rw add_succ_r(n, k); refl
  }
}

theorem [IPV] add_assoc (a : N1) (b : N1) (c : N1) : (a + b) + c = a + (b + c) := by {
  n1_ind a {
    zero => simp_eq
  | succ k ih => simp; rw ih; refl
  }
}

theorem [IPV] mul_zero_l (n : N1) : 0 * n = 0 := by { simp_eq }

theorem [IPV] mul_n_zero (n : N1) : n * 0 = 0 := by {
  n1_ind n {
    zero => simp_eq
  | succ k ih => simp; exact ih
  }
}

theorem [IPV] mul_one_l (n : N1) : 1 * n = n := by {
  simp
  rw add_n_zero(n)
  refl
}

theorem [IPV] mul_succ_r (m : N1) (n : N1) : m * succ(n) = (m * n) + m := by {
  n1_ind m {
    zero => simp_eq
  | succ k ih =>
      simp
      rw ih
      rw add_succ_r(n + (k * n), k)
      rw add_assoc(n, k * n, k)
      simp_eq
  }
}

theorem [IPV] mul_comm (m : N1) (n : N1) : m * n = n * m := by {
  n1_ind m {
    zero => simp; sym; exact mul_n_zero(n)
  | succ k ih =>
      simp
      rw ih
      rw mul_succ_r(n, k)
      rw add_comm(n, n * k)
      refl
  }
}

theorem [IPV] mul_distrib_l (a : N1) (b : N1) (c : N1) : a * (b + c) = (a * b) + (a * c) := by {
  n1_ind a {
    zero => simp_eq
  | succ k ih =>
      simp
      rw ih
      have hmid : c + ((k * b) + (k * c)) = (k * b) + (c + (k * c)) := by {
        rw <- add_assoc(c, k * b, k * c)
        rw add_comm(c, k * b)
        rw add_assoc(k * b, c, k * c)
        refl
      }
      rw add_assoc(b, c, (k * b) + (k * c))
      rw hmid
      rw <- add_assoc(b, k * b, c + (k * c))
      refl
  }
}

theorem [IPV] mul_distrib_r (a : N1) (b : N1) (c : N1) : (a + b) * c = (a * c) + (b * c) := by {
  rw mul_comm(a + b, c)
  rw mul_distrib_l(c, a, b)
  rw mul_comm(c, a)
  rw mul_comm(c, b)
  refl
}

theorem [IPV] mul_assoc (a : N1) (b : N1) (c : N1) : (a * b) * c = a * (b * c) := by {
  n1_ind a {
    zero => simp_eq
  | succ k ih =>
      simp
      rw mul_distrib_r(b, k * b, c)
      rw ih
      refl
  }
}

theorem [IPV] n1_le_succ (x : N1) : x <= succ(x) := by {
  apply ax_s4(N1, x, inr[One, N1](x)) {
    right
    apply ax_s3_r(One, x, x) { right; refl }
  }
}

theorem [IPV] n1_le_zero (n : N1) : 0 <= n := by {
  n1_ind n {
    zero => refl
  | succ k ih =>
      trans_sub k { exact ih } { exact n1_le_succ(k) }
  }
}

theorem [IPV] n1_zero_sub_elim (a : N1) : a <= 0 -> a = 0 := by {
  intro h;
  have hdisj : a = 0 \/ a <= inl[One, N1](()) := by {
    apply ax_s4(N1, a, inl[One, N1](())) { exact h }
  }
  cases_or hdisj {
    heq => exact heq
  | hsub =>
      have hinl : a <= () := by {
        have h3 : bot \/ a <= () := by {
          apply ax_s3_l(N1, a, ()) { exact hsub }
        }
        cases_or h3 {
          hbot => exfalso; exact hbot
        | h1 => exact h1
        }
      }
      exfalso
      apply ax_s1(a) { exact hinl }
  }
}

theorem [IPV] n1_sub_succ_elim (a : N1) (b : N1) : a <= succ(b) -> a = succ(b) \/ a <= b := by {
  intro h;
  have h1 : a = succ(b) \/ a <= inr[One, N1](b) := by {
    apply ax_s4(N1, a, inr[One, N1](b)) { exact h }
  }
  cases_or h1 {
    heq => left; exact heq
  | hr =>
      have h2 : bot \/ a <= b := by {
        apply ax_s3_r(One, a, b) { exact hr }
      }
      cases_or h2 {
        hbot => exfalso; exact hbot
      | hsub => right; exact hsub
      }
  }
}

theorem [IPV] n1_sub_succ_mono (b : N1) (a : N1) : a <= b -> succ(a) <= succ(b) := by {
  n1_ind b {
    zero =>
      intro h;
      have ha0 : a = 0 := by { apply n1_zero_sub_elim(a) { exact h } }
      rw ha0
      refl
  | succ k ih =>
      intro h;
      have hdisj : a = succ(k) \/ a <= k := by { apply n1_sub_succ_elim(a, k) { exact h } }
      cases_or hdisj {
        heq => rw heq; refl
      | hsub =>
          trans_sub succ(k) {
            apply ih { exact hsub }
          } { exact n1_le_succ(succ(k)) }
      }
  }
}

theorem [IPV] succ_le_succ_inv (x : N1) (y : N1) : succ(x) <= succ(y) -> x <= y := by {
  intro h;
  have hdisj : succ(x) = succ(y) \/ succ(x) <= y := by {
    apply n1_sub_succ_elim(succ(x), y) { exact h }
  }
  cases_or hdisj {
    heq =>
      have hxy : x = y := by { apply succ_inj(x, y) { exact heq } }
      rw hxy
      refl
  | hsub =>
      trans_sub succ(x) { exact n1_le_succ(x) } { exact hsub }
  }
}

theorem [IPV] n1_not_succ_le_self (k : N1) : ~(succ(k) <= k) := by {
  n1_ind k {
    zero =>
      intro h;
      have heq : succ(0) = 0 := by { apply n1_zero_sub_elim(succ(0)) { exact h } }
      apply succ_neq_zero(0) { exact heq }
  | succ m ih =>
      intro h;
      have hdisj : succ(succ(m)) = succ(m) \/ succ(succ(m)) <= m := by {
        apply n1_sub_succ_elim(succ(succ(m)), m) { exact h }
      }
      cases_or hdisj {
        heq =>
          have hm : succ(m) = m := by { apply succ_inj(succ(m), m) { exact heq } }
          apply ih { rw hm; refl }
      | hsub =>
          apply ih {
            trans_sub succ(succ(m)) { exact n1_le_succ(succ(m)) } { exact hsub }
          }
      }
  }
}

theorem [IPV] n1_le_antisym (b : N1) (a : N1) : a <= b -> b <= a -> a = b := by {
  n1_ind b {
    zero => intro hab; intro hba; apply n1_zero_sub_elim(a) { exact hab }
  | succ k ih =>
      intro hab; intro hba;
      have hdisj : a = succ(k) \/ a <= k := by { apply n1_sub_succ_elim(a, k) { exact hab } }
      cases_or hdisj {
        heq => exact heq
      | hsub =>
          exfalso
          apply n1_not_succ_le_self(k) {
            trans_sub a { exact hba } { exact hsub }
          }
      }
  }
}

theorem [IPV] le_add_r (a : N1) (b : N1) : a <= a + b := by {
  n1_ind b {
    zero => rw add_n_zero(a); refl
  | succ k ih =>
      rw add_succ_r(a, k)
      trans_sub a + k { exact ih } { exact n1_le_succ(a + k) }
  }
}

theorem [IPV] le_add_l (a : N1) (b : N1) : b <= a + b := by {
  rw add_comm(a, b)
  exact le_add_r(b, a)
}

theorem [IPV] add_le_mono_l (c : N1) (a : N1) (b : N1) : a <= b -> c + a <= c + b := by {
  n1_ind c {
    zero => intro h; simp; exact h
  | succ k ih =>
      intro h; simp;
      apply n1_sub_succ_mono(k + b, k + a) {
        apply ih { exact h }
      }
  }
}

theorem [IPV] add_le_mono_r (c : N1) (a : N1) (b : N1) : a <= b -> a + c <= b + c := by {
  intro h;
  rw add_comm(a, c)
  rw add_comm(b, c)
  apply add_le_mono_l(c, a, b) { exact h }
}

theorem [IPV] add_le_mono (a : N1) (b : N1) (c : N1) (d : N1) : a <= b -> c <= d -> a + c <= b + d := by {
  intro hab; intro hcd;
  trans_sub a + d {
    apply add_le_mono_l(a, c, d) { exact hcd }
  } {
    apply add_le_mono_r(d, a, b) { exact hab }
  }
}

theorem [IPV] add_le_cancel_l (c : N1) (a : N1) (b : N1) : c + a <= c + b -> a <= b := by {
  n1_ind c {
    zero =>
      intro h;
      have ha : 0 + a = a := by { simp_eq }
      have hb : 0 + b = b := by { simp_eq }
      rw <- ha
      rw <- hb
      exact h
  | succ k ih =>
      intro h;
      have hk : succ(k + a) <= succ(k + b) := by {
        have hl : succ(k + a) = succ(k) + a := by { simp_eq }
        have hr : succ(k) + b = succ(k + b) := by { simp_eq }
        rw hl
        rw <- hr
        exact h
      }
      apply ih {
        apply succ_le_succ_inv(k + a, k + b) { exact hk }
      }
  }
}

theorem [IPV] n1_eq_or_succ_le (a : N1) (b : N1) : a <= b -> a = b \/ succ(a) <= b := by {
  n1_ind b {
    zero =>
      intro h;
      left
      apply n1_zero_sub_elim(a) { exact h }
  | succ k ih =>
      intro h;
      have hdisj : a = succ(k) \/ a <= k := by { apply n1_sub_succ_elim(a, k) { exact h } }
      cases_or hdisj {
        heq => left; exact heq
      | hsub =>
          have ih_res : a = k \/ succ(a) <= k := by { apply ih { exact hsub } }
          cases_or ih_res {
            hak =>
              right
              rw hak
              refl
          | hsa =>
              right
              trans_sub k { exact hsa } { exact n1_le_succ(k) }
          }
      }
  }
}

theorem [IPV] n1_le_total (a : N1) (b : N1) : a <= b \/ b <= a := by {
  n1_ind b {
    zero => right; exact n1_le_zero(a)
  | succ k ih =>
      cases_or ih {
        hak =>
          left
          trans_sub k { exact hak } { exact n1_le_succ(k) }
      | hka =>
          have hdisj : k = a \/ succ(k) <= a := by {
            apply n1_eq_or_succ_le(k, a) { exact hka }
          }
          cases_or hdisj {
            heq =>
              left
              rw <- heq
              exact n1_le_succ(k)
          | hsk =>
              right
              exact hsk
          }
      }
  }
}

theorem [IPV] mul_le_mono_l (c : N1) (a : N1) (b : N1) : a <= b -> c * a <= c * b := by {
  n1_ind c {
    zero => intro h; simp; refl
  | succ k ih =>
      intro h; simp;
      apply add_le_mono(a, b, k * a, k * b) { exact h } { apply ih { exact h } }
  }
}

theorem [IPV] mul_pos_le_cancel_l (m : N1) (a : N1) (b : N1) : succ(m) * a <= succ(m) * b -> a <= b := by {
  intro h;
  have htot : a <= b \/ b <= a := by { exact n1_le_total(a, b) }
  cases_or htot {
    hab => exact hab
  | hba =>
      have hdisj : b = a \/ succ(b) <= a := by {
        apply n1_eq_or_succ_le(b, a) { exact hba }
      }
      cases_or hdisj {
        heq => rw heq; refl
      | hsb =>
          exfalso
          have h1 : succ(m) * succ(b) <= succ(m) * a := by {
            apply mul_le_mono_l(succ(m), succ(b), a) { exact hsb }
          }
          have h2 : succ(m) * succ(b) = succ((succ(m) * b) + m) := by {
            rw mul_succ_r(succ(m), b)
            exact add_succ_r(succ(m) * b, m)
          }
          have h3 : succ(succ(m) * b) <= succ((succ(m) * b) + m) := by {
            apply n1_sub_succ_mono((succ(m) * b) + m, succ(m) * b) {
              exact le_add_r(succ(m) * b, m)
            }
          }
          apply n1_not_succ_le_self(succ(m) * b) {
            trans_sub succ((succ(m) * b) + m) { exact h3 } {
              trans_sub succ(m) * succ(b) { rw h2; refl } {
                trans_sub succ(m) * a { exact h1 } { exact h }
              }
            }
          }
      }
  }
}

theorem [IPV] n1_strict_lt_succ_le (a : N1) (b : N1) : a < b -> succ(a) <= b := by {
  intro h;
  cases_and h { (hle, hneq) =>
    have hdisj : a = b \/ succ(a) <= b := by {
      apply n1_eq_or_succ_le(a, b) { exact hle }
    }
    cases_or hdisj {
      heq => exfalso; apply hneq { exact heq }
    | hsb => exact hsb
    }
  }
}

theorem [IPV] succ_le_zero_bot (k : N1) : succ(k) <= 0 -> bot := by {
  intro h;
  have heq : succ(k) = 0 := by {
    apply n1_zero_sub_elim(succ(k)) { exact h }
  }
  apply succ_neq_zero(k) { exact heq }
}

theorem [IPV] norm_add_eq (a : N1) (b : N1) : succ(succ(succ(|a + b|))) = |a| + |b| := by {
  n1_ind a {
    zero => simp_eq
  | succ k ih => simp; rw ih; refl
  }
}

theorem [IPV] norm_n1_eq (n : N1) : |n| = (n + n) + 3 := by {
  n1_ind n {
    zero => simp_eq
  | succ k ih =>
      have hs1 : succ(k) + succ(k) = succ(succ(k + k)) := by {
        simp
        rw add_succ_r(k, k)
        refl
      }
      rw hs1
      simp
      rw ih
      refl
  }
}
"#;

const BOOTSTRAP_SENTINEL_BASE: usize = usize::MAX / 2;

pub(crate) fn is_bootstrap_sentinel(id: usize) -> bool {
    id >= BOOTSTRAP_SENTINEL_BASE
}

#[derive(Clone)]
struct BootstrapLemma {
    id: usize,
    name: String,
    ctx: Vec<Ty>,
    goal: KFm,
    closed_goal: KFm,
    raw_open_proof: KProof,
    raw_closed_proof: KProof,
    deps: Vec<usize>,
}

struct BootstrapCache {
    by_name: BTreeMap<String, usize>,
    by_id: Vec<BootstrapLemma>,
}

fn shift_lemmas_to_sentinels(p: &KProof, deps_out: &mut BTreeSet<usize>) -> KProof {
    match p {
        KProof::Ax(_) | KProof::Hyp(_) | KProof::TopI | KProof::EqI(_) => p.clone(),
        KProof::Lemma(id, args) => {
            deps_out.insert(*id);
            KProof::Lemma(BOOTSTRAP_SENTINEL_BASE + *id, args.clone())
        }
        KProof::BotE(phi, sub) => {
            KProof::BotE(phi.clone(), Box::new(shift_lemmas_to_sentinels(sub, deps_out)))
        }
        KProof::AndI(a, b) => KProof::AndI(
            Box::new(shift_lemmas_to_sentinels(a, deps_out)),
            Box::new(shift_lemmas_to_sentinels(b, deps_out)),
        ),
        KProof::AndE1(sub) => KProof::AndE1(Box::new(shift_lemmas_to_sentinels(sub, deps_out))),
        KProof::AndE2(sub) => KProof::AndE2(Box::new(shift_lemmas_to_sentinels(sub, deps_out))),
        KProof::OrI1(sub, b) => {
            KProof::OrI1(Box::new(shift_lemmas_to_sentinels(sub, deps_out)), b.clone())
        }
        KProof::OrI2(a, sub) => {
            KProof::OrI2(a.clone(), Box::new(shift_lemmas_to_sentinels(sub, deps_out)))
        }
        KProof::OrE(d, l, r) => KProof::OrE(
            Box::new(shift_lemmas_to_sentinels(d, deps_out)),
            Box::new(shift_lemmas_to_sentinels(l, deps_out)),
            Box::new(shift_lemmas_to_sentinels(r, deps_out)),
        ),
        KProof::ImpI(a, sub) => {
            KProof::ImpI(a.clone(), Box::new(shift_lemmas_to_sentinels(sub, deps_out)))
        }
        KProof::ImpE(a, b) => KProof::ImpE(
            Box::new(shift_lemmas_to_sentinels(a, deps_out)),
            Box::new(shift_lemmas_to_sentinels(b, deps_out)),
        ),
        KProof::ForallI(s, sub) => {
            KProof::ForallI(s.clone(), Box::new(shift_lemmas_to_sentinels(sub, deps_out)))
        }
        KProof::ForallE(sub, t) => {
            KProof::ForallE(Box::new(shift_lemmas_to_sentinels(sub, deps_out)), t.clone())
        }
        KProof::ExistsI(s, phi, t, sub) => KProof::ExistsI(
            s.clone(),
            phi.clone(),
            t.clone(),
            Box::new(shift_lemmas_to_sentinels(sub, deps_out)),
        ),
        KProof::ExistsE(psi, a, b) => KProof::ExistsE(
            psi.clone(),
            Box::new(shift_lemmas_to_sentinels(a, deps_out)),
            Box::new(shift_lemmas_to_sentinels(b, deps_out)),
        ),
        KProof::EqE(phi, a, b) => KProof::EqE(
            phi.clone(),
            Box::new(shift_lemmas_to_sentinels(a, deps_out)),
            Box::new(shift_lemmas_to_sentinels(b, deps_out)),
        ),
        KProof::EqSym(sub) => KProof::EqSym(Box::new(shift_lemmas_to_sentinels(sub, deps_out))),
        KProof::EqTrans(a, b) => KProof::EqTrans(
            Box::new(shift_lemmas_to_sentinels(a, deps_out)),
            Box::new(shift_lemmas_to_sentinels(b, deps_out)),
        ),
        KProof::Lem(phi) => KProof::Lem(phi.clone()),
        KProof::SumCases {
            scrut,
            motive,
            left_branch,
            right_branch,
        } => KProof::SumCases {
            scrut: scrut.clone(),
            motive: motive.clone(),
            left_branch: Box::new(shift_lemmas_to_sentinels(left_branch, deps_out)),
            right_branch: Box::new(shift_lemmas_to_sentinels(right_branch, deps_out)),
        },
    }
}

fn collect_sentinels_in_proof(p: &KProof, out: &mut BTreeSet<usize>) {
    match p {
        KProof::Ax(_) | KProof::Hyp(_) | KProof::TopI | KProof::EqI(_) | KProof::Lem(_) => {}
        KProof::Lemma(lid, _) => {
            if *lid >= BOOTSTRAP_SENTINEL_BASE {
                out.insert(*lid - BOOTSTRAP_SENTINEL_BASE);
            }
        }
        KProof::BotE(_, sub)
        | KProof::AndE1(sub)
        | KProof::AndE2(sub)
        | KProof::OrI1(sub, _)
        | KProof::OrI2(_, sub)
        | KProof::ImpI(_, sub)
        | KProof::ForallI(_, sub)
        | KProof::ForallE(sub, _)
        | KProof::ExistsI(_, _, _, sub)
        | KProof::EqSym(sub) => collect_sentinels_in_proof(sub, out),
        KProof::AndI(a, b)
        | KProof::ImpE(a, b)
        | KProof::ExistsE(_, a, b)
        | KProof::EqE(_, a, b)
        | KProof::EqTrans(a, b)
        | KProof::SumCases {
            left_branch: a,
            right_branch: b,
            ..
        } => {
            collect_sentinels_in_proof(a, out);
            collect_sentinels_in_proof(b, out);
        }
        KProof::OrE(d, l, r) => {
            collect_sentinels_in_proof(d, out);
            collect_sentinels_in_proof(l, out);
            collect_sentinels_in_proof(r, out);
        }
    }
}

fn subst_sentinels(
    p: &KProof,
    scope_ids: &[usize],
    shift_free_hyps: usize,
    h_depth: usize,
) -> KProof {
    match p {
        KProof::Ax(_) | KProof::TopI | KProof::EqI(_) | KProof::Lem(_) => p.clone(),
        KProof::Hyp(idx) => {
            if *idx < h_depth {
                KProof::Hyp(*idx)
            } else {
                KProof::Hyp(*idx + shift_free_hyps)
            }
        }
        KProof::Lemma(lid, args) if *lid >= BOOTSTRAP_SENTINEL_BASE => {
            let id = *lid - BOOTSTRAP_SENTINEL_BASE;
            let pos = scope_ids
                .binary_search(&id)
                .expect("bootstrap sentinel missing from scope");
            let mut acc = KProof::Hyp(h_depth + (scope_ids.len() - 1 - pos));
            for a in args.iter().rev() {
                acc = KProof::ForallE(Box::new(acc), a.clone());
            }
            acc
        }
        KProof::Lemma(lid, args) => KProof::Lemma(*lid, args.clone()),
        KProof::BotE(phi, sub) => KProof::BotE(
            phi.clone(),
            Box::new(subst_sentinels(sub, scope_ids, shift_free_hyps, h_depth)),
        ),
        KProof::AndI(a, b) => KProof::AndI(
            Box::new(subst_sentinels(a, scope_ids, shift_free_hyps, h_depth)),
            Box::new(subst_sentinels(b, scope_ids, shift_free_hyps, h_depth)),
        ),
        KProof::AndE1(sub) => {
            KProof::AndE1(Box::new(subst_sentinels(sub, scope_ids, shift_free_hyps, h_depth)))
        }
        KProof::AndE2(sub) => {
            KProof::AndE2(Box::new(subst_sentinels(sub, scope_ids, shift_free_hyps, h_depth)))
        }
        KProof::OrI1(sub, b) => KProof::OrI1(
            Box::new(subst_sentinels(sub, scope_ids, shift_free_hyps, h_depth)),
            b.clone(),
        ),
        KProof::OrI2(a, sub) => KProof::OrI2(
            a.clone(),
            Box::new(subst_sentinels(sub, scope_ids, shift_free_hyps, h_depth)),
        ),
        KProof::OrE(d, l, r) => KProof::OrE(
            Box::new(subst_sentinels(d, scope_ids, shift_free_hyps, h_depth)),
            Box::new(subst_sentinels(l, scope_ids, shift_free_hyps, h_depth + 1)),
            Box::new(subst_sentinels(r, scope_ids, shift_free_hyps, h_depth + 1)),
        ),
        KProof::ImpI(a, sub) => KProof::ImpI(
            a.clone(),
            Box::new(subst_sentinels(sub, scope_ids, shift_free_hyps, h_depth + 1)),
        ),
        KProof::ImpE(a, b) => KProof::ImpE(
            Box::new(subst_sentinels(a, scope_ids, shift_free_hyps, h_depth)),
            Box::new(subst_sentinels(b, scope_ids, shift_free_hyps, h_depth)),
        ),
        KProof::ForallI(s, sub) => KProof::ForallI(
            s.clone(),
            Box::new(subst_sentinels(sub, scope_ids, shift_free_hyps, h_depth)),
        ),
        KProof::ForallE(sub, t) => KProof::ForallE(
            Box::new(subst_sentinels(sub, scope_ids, shift_free_hyps, h_depth)),
            t.clone(),
        ),
        KProof::ExistsI(s, phi, t, sub) => KProof::ExistsI(
            s.clone(),
            phi.clone(),
            t.clone(),
            Box::new(subst_sentinels(sub, scope_ids, shift_free_hyps, h_depth)),
        ),
        KProof::ExistsE(psi, a, b) => KProof::ExistsE(
            psi.clone(),
            Box::new(subst_sentinels(a, scope_ids, shift_free_hyps, h_depth)),
            Box::new(subst_sentinels(b, scope_ids, shift_free_hyps, h_depth + 1)),
        ),
        KProof::EqE(phi, a, b) => KProof::EqE(
            phi.clone(),
            Box::new(subst_sentinels(a, scope_ids, shift_free_hyps, h_depth)),
            Box::new(subst_sentinels(b, scope_ids, shift_free_hyps, h_depth)),
        ),
        KProof::EqSym(sub) => {
            KProof::EqSym(Box::new(subst_sentinels(sub, scope_ids, shift_free_hyps, h_depth)))
        }
        KProof::EqTrans(a, b) => KProof::EqTrans(
            Box::new(subst_sentinels(a, scope_ids, shift_free_hyps, h_depth)),
            Box::new(subst_sentinels(b, scope_ids, shift_free_hyps, h_depth)),
        ),
        KProof::SumCases {
            scrut,
            motive,
            left_branch,
            right_branch,
        } => KProof::SumCases {
            scrut: scrut.clone(),
            motive: motive.clone(),
            left_branch: Box::new(subst_sentinels(left_branch, scope_ids, shift_free_hyps, h_depth)),
            right_branch: Box::new(subst_sentinels(right_branch, scope_ids, shift_free_hyps, h_depth)),
        },
    }
}

pub(crate) fn finalize_bootstrap_proof(raw_prf: KProof) -> KProof {
    let mut seeds = BTreeSet::new();
    collect_sentinels_in_proof(&raw_prf, &mut seeds);
    if seeds.is_empty() {
        return raw_prf;
    }
    let cache = bootstrap_n1();
    let mut needed_set = BTreeSet::new();
    let mut work: Vec<usize> = seeds.into_iter().collect();
    while let Some(id) = work.pop() {
        if needed_set.insert(id) {
            for &dep in &cache.by_id[id].deps {
                if !needed_set.contains(&dep) {
                    work.push(dep);
                }
            }
        }
    }
    let needed: Vec<usize> = needed_set.into_iter().collect();
    let k = needed.len();
    let mut acc = subst_sentinels(&raw_prf, &needed, k, 0);
    for j in (0..k).rev() {
        let lem_j = &cache.by_id[needed[j]];
        let p_j = subst_sentinels(&lem_j.raw_closed_proof, &needed[..j], j, 0);
        acc = KProof::ImpE(
            Box::new(KProof::ImpI(lem_j.closed_goal.clone(), Box::new(acc))),
            Box::new(p_j),
        );
    }
    acc
}

fn rewrite_lemma_ids_for_module(
    p: &KProof,
    needed: &[usize],
    shift_non_boot: usize,
) -> KProof {
    match p {
        KProof::Ax(_) | KProof::Hyp(_) | KProof::TopI | KProof::EqI(_) | KProof::Lem(_) => {
            p.clone()
        }
        KProof::Lemma(lid, args) if *lid >= BOOTSTRAP_SENTINEL_BASE => {
            let id = *lid - BOOTSTRAP_SENTINEL_BASE;
            let pos = needed
                .binary_search(&id)
                .expect("bootstrap sentinel missing from module closure");
            KProof::Lemma(pos, args.clone())
        }
        KProof::Lemma(lid, args) => KProof::Lemma(*lid + shift_non_boot, args.clone()),
        KProof::BotE(phi, sub) => KProof::BotE(
            phi.clone(),
            Box::new(rewrite_lemma_ids_for_module(sub, needed, shift_non_boot)),
        ),
        KProof::AndI(a, b) => KProof::AndI(
            Box::new(rewrite_lemma_ids_for_module(a, needed, shift_non_boot)),
            Box::new(rewrite_lemma_ids_for_module(b, needed, shift_non_boot)),
        ),
        KProof::AndE1(sub) => KProof::AndE1(Box::new(rewrite_lemma_ids_for_module(
            sub,
            needed,
            shift_non_boot,
        ))),
        KProof::AndE2(sub) => KProof::AndE2(Box::new(rewrite_lemma_ids_for_module(
            sub,
            needed,
            shift_non_boot,
        ))),
        KProof::OrI1(sub, b) => KProof::OrI1(
            Box::new(rewrite_lemma_ids_for_module(sub, needed, shift_non_boot)),
            b.clone(),
        ),
        KProof::OrI2(a, sub) => KProof::OrI2(
            a.clone(),
            Box::new(rewrite_lemma_ids_for_module(sub, needed, shift_non_boot)),
        ),
        KProof::OrE(d, l, r) => KProof::OrE(
            Box::new(rewrite_lemma_ids_for_module(d, needed, shift_non_boot)),
            Box::new(rewrite_lemma_ids_for_module(l, needed, shift_non_boot)),
            Box::new(rewrite_lemma_ids_for_module(r, needed, shift_non_boot)),
        ),
        KProof::ImpI(a, sub) => KProof::ImpI(
            a.clone(),
            Box::new(rewrite_lemma_ids_for_module(sub, needed, shift_non_boot)),
        ),
        KProof::ImpE(a, b) => KProof::ImpE(
            Box::new(rewrite_lemma_ids_for_module(a, needed, shift_non_boot)),
            Box::new(rewrite_lemma_ids_for_module(b, needed, shift_non_boot)),
        ),
        KProof::ForallI(s, sub) => KProof::ForallI(
            s.clone(),
            Box::new(rewrite_lemma_ids_for_module(sub, needed, shift_non_boot)),
        ),
        KProof::ForallE(sub, t) => KProof::ForallE(
            Box::new(rewrite_lemma_ids_for_module(sub, needed, shift_non_boot)),
            t.clone(),
        ),
        KProof::ExistsI(s, phi, t, sub) => KProof::ExistsI(
            s.clone(),
            phi.clone(),
            t.clone(),
            Box::new(rewrite_lemma_ids_for_module(sub, needed, shift_non_boot)),
        ),
        KProof::ExistsE(psi, a, b) => KProof::ExistsE(
            psi.clone(),
            Box::new(rewrite_lemma_ids_for_module(a, needed, shift_non_boot)),
            Box::new(rewrite_lemma_ids_for_module(b, needed, shift_non_boot)),
        ),
        KProof::EqE(phi, a, b) => KProof::EqE(
            phi.clone(),
            Box::new(rewrite_lemma_ids_for_module(a, needed, shift_non_boot)),
            Box::new(rewrite_lemma_ids_for_module(b, needed, shift_non_boot)),
        ),
        KProof::EqSym(sub) => KProof::EqSym(Box::new(rewrite_lemma_ids_for_module(
            sub,
            needed,
            shift_non_boot,
        ))),
        KProof::EqTrans(a, b) => KProof::EqTrans(
            Box::new(rewrite_lemma_ids_for_module(a, needed, shift_non_boot)),
            Box::new(rewrite_lemma_ids_for_module(b, needed, shift_non_boot)),
        ),
        KProof::SumCases {
            scrut,
            motive,
            left_branch,
            right_branch,
        } => KProof::SumCases {
            scrut: scrut.clone(),
            motive: motive.clone(),
            left_branch: Box::new(rewrite_lemma_ids_for_module(
                left_branch,
                needed,
                shift_non_boot,
            )),
            right_branch: Box::new(rewrite_lemma_ids_for_module(
                right_branch,
                needed,
                shift_non_boot,
            )),
        },
    }
}

pub(crate) fn finalize_bootstrap_module(
    entries: &mut Vec<KThmEntry>,
    entry_fps: Option<&mut Vec<Footprint>>,
) -> usize {
    let mut seeds = BTreeSet::new();
    for e in entries.iter() {
        collect_sentinels_in_proof(&e.proof, &mut seeds);
    }
    if seeds.is_empty() {
        return 0;
    }
    let cache = bootstrap_n1();
    let mut needed_set = BTreeSet::new();
    let mut work: Vec<usize> = seeds.into_iter().collect();
    while let Some(id) = work.pop() {
        if needed_set.insert(id) {
            for &dep in &cache.by_id[id].deps {
                if !needed_set.contains(&dep) {
                    work.push(dep);
                }
            }
        }
    }
    let needed: Vec<usize> = needed_set.into_iter().collect();
    let k = needed.len();

    let mut boot_entries = Vec::with_capacity(k);
    for &id in &needed {
        let lem = &cache.by_id[id];
        boot_entries.push(KThmEntry {
            name: format!("__n1_boot.{}", lem.name),
            ctx: lem.ctx.clone(),
            goal: lem.goal.clone(),
            max_footprint: Some(Footprint::mu_ipv()),
            proof: rewrite_lemma_ids_for_module(&lem.raw_open_proof, &needed, 0),
        });
    }

    for e in entries.iter_mut() {
        e.proof = rewrite_lemma_ids_for_module(&e.proof, &needed, k);
    }

    let old_entries = std::mem::take(entries);
    *entries = boot_entries;
    entries.extend(old_entries);

    if let Some(fps) = entry_fps {
        let mut boot_fps = vec![Footprint::mu_ipv(); k];
        let old_fps = std::mem::take(fps);
        boot_fps.extend(old_fps);
        *fps = boot_fps;
    }

    k
}

fn bootstrap_n1() -> &'static BootstrapCache {
    static CACHE: OnceLock<BootstrapCache> = OnceLock::new();
    CACHE.get_or_init(|| {
        #[cfg(not(target_arch = "wasm32"))]
        let (_, entries, checked) = std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(|| parse_and_elaborate_polly(BOOTSTRAP_N1_POLLY))
            .expect("spawn bootstrap_n1 thread")
            .join()
            .expect("bootstrap_n1 thread panicked")
            .expect("BOOTSTRAP_N1_POLLY must elaborate cleanly");
        #[cfg(target_arch = "wasm32")]
        let (_, entries, checked) = parse_and_elaborate_polly(BOOTSTRAP_N1_POLLY)
            .expect("BOOTSTRAP_N1_POLLY must elaborate cleanly");
        let mut by_name = BTreeMap::new();
        let mut by_id = Vec::with_capacity(entries.len());
        for (id, (entry, chk)) in entries.iter().zip(checked.iter()).enumerate() {
            let mut deps_set = BTreeSet::new();
            let raw_open_proof = shift_lemmas_to_sentinels(&chk.expanded_proof, &mut deps_set);
            let mut acc = raw_open_proof.clone();
            let mut closed_goal = entry.goal.clone();
            for ty in &entry.ctx {
                acc = KProof::ForallI(ty.clone(), Box::new(acc));
                closed_goal = KFm::Forall(ty.clone(), Box::new(closed_goal));
            }
            by_name.insert(entry.name.clone(), id);
            by_id.push(BootstrapLemma {
                id,
                name: entry.name.clone(),
                ctx: entry.ctx.clone(),
                goal: entry.goal.clone(),
                closed_goal,
                raw_open_proof,
                raw_closed_proof: acc,
                deps: deps_set.into_iter().collect(),
            });
        }
        BootstrapCache { by_name, by_id }
    })
}

fn inst_lem(name: &str, args: &[KTm]) -> Result<(KFm, KProof), String> {
    let cache = bootstrap_n1();
    let id = *cache
        .by_name
        .get(name)
        .ok_or_else(|| format!("missing bootstrap lemma `{}`", name))?;
    let lem = &cache.by_id[id];
    if args.len() != lem.ctx.len() {
        return Err(format!(
            "bootstrap lemma `{}` expected {} arg(s), got {}",
            name,
            lem.ctx.len(),
            args.len()
        ));
    }
    Ok((
        kfm_inst_args(args, &lem.goal),
        KProof::Lemma(BOOTSTRAP_SENTINEL_BASE + lem.id, args.to_vec()),
    ))
}

fn inst_lem_imp(name: &str, args: &[KTm], prem: KProof) -> Result<(KFm, KProof), String> {
    let (fm, p_imp) = inst_lem(name, args)?;
    let body = match fm {
        KFm::Imp(_, b) => *b,
        other => {
            return Err(format!(
                "bootstrap lemma `{}` did not have implication type, got {}",
                name,
                crate::surface::pretty::pretty_kfm(&[], &other)
            ))
        }
    };
    Ok((body, KProof::ImpE(Box::new(p_imp), Box::new(prem))))
}

fn inst_lem_imp2(
    name: &str,
    args: &[KTm],
    prem1: KProof,
    prem2: KProof,
) -> Result<(KFm, KProof), String> {
    let (fm1, p1) = inst_lem_imp(name, args, prem1)?;
    let body = match fm1 {
        KFm::Imp(_, b) => *b,
        other => {
            return Err(format!(
                "bootstrap lemma `{}` expected 2nd implication, got {}",
                name,
                crate::surface::pretty::pretty_kfm(&[], &other)
            ))
        }
    };
    Ok((body, KProof::ImpE(Box::new(p1), Box::new(prem2))))
}

fn mk_n1_add(a: KTm, b: KTm) -> KTm {
    KTm::Add(Box::new(a), Box::new(b))
}

fn mk_n1_mul(a: KTm, b: KTm) -> KTm {
    KTm::Mul(Box::new(a), Box::new(b))
}

fn prove_succ_cong(ctx: &[Ty], from: &KTm, to: &KTm, eq_prf: KProof) -> Result<KProof, String> {
    prove_cong(ctx, &ktm_succ(KTm::Var(0)), from, to, eq_prf)
}

fn prove_add_cong_l(
    ctx: &[Ty],
    a1: &KTm,
    a2: &KTm,
    b: &KTm,
    eq_prf: KProof,
) -> Result<KProof, String> {
    prove_cong(ctx, &mk_n1_add(KTm::Var(0), ktm_shift(b)), a1, a2, eq_prf)
}

fn prove_add_cong_r(
    ctx: &[Ty],
    a: &KTm,
    b1: &KTm,
    b2: &KTm,
    eq_prf: KProof,
) -> Result<KProof, String> {
    prove_cong(ctx, &mk_n1_add(ktm_shift(a), KTm::Var(0)), b1, b2, eq_prf)
}

fn prove_mul_cong_l(
    ctx: &[Ty],
    a1: &KTm,
    a2: &KTm,
    b: &KTm,
    eq_prf: KProof,
) -> Result<KProof, String> {
    prove_cong(ctx, &mk_n1_mul(KTm::Var(0), ktm_shift(b)), a1, a2, eq_prf)
}

fn prove_mul_cong_r(
    ctx: &[Ty],
    a: &KTm,
    b1: &KTm,
    b2: &KTm,
    eq_prf: KProof,
) -> Result<KProof, String> {
    prove_cong(ctx, &mk_n1_mul(ktm_shift(a), KTm::Var(0)), b1, b2, eq_prf)
}

fn eq_trans(p1: KProof, p2: KProof) -> KProof {
    KProof::EqTrans(Box::new(p1), Box::new(p2))
}

// ---------- Remark 4.6 mu-free norm upper bound automation ----------

fn emp_term_for_empty(tm: &KTm, ty: &Ty) -> Option<KTm> {
    if let Some(emp) = emp_ktm(ty) {
        return Some(ktm_subst0(tm, &emp));
    }
    match ty {
        Ty::Zero => Some(tm.clone()),
        Ty::Prod(a, b) => {
            if mu_free_max_norm(a).is_none() {
                emp_term_for_empty(&KTm::Fst(Box::new(tm.clone())), a)
            } else if mu_free_max_norm(b).is_none() {
                emp_term_for_empty(&KTm::Snd(Box::new(tm.clone())), b)
            } else {
                None
            }
        }
        Ty::Sum(a, b) => {
            let l = emp_term_for_empty(&KTm::Var(0), a)?;
            let r = emp_term_for_empty(&KTm::Var(0), b)?;
            Some(KTm::Case(Box::new(tm.clone()), Box::new(l), Box::new(r)))
        }
        _ => None,
    }
}

fn prove_const_le(ctx: &[Ty], a: usize, b: usize) -> Result<KProof, String> {
    if a > b {
        return Err(format!("prove_const_le: {} > {}", a, b));
    }
    let mut prf = prove_sub_refl(ctx, &ktm_nat(a))?;
    for k in a..b {
        let step = inst_lem("n1_le_succ", &[ktm_nat(k)])?.1;
        let trans = KProof::Ax(KAxiom::S5Trans(ktm_nat(a), ktm_nat(k), ktm_nat(k + 1)));
        prf = KProof::ImpE(
            Box::new(trans),
            Box::new(KProof::AndI(Box::new(prf), Box::new(step))),
        );
    }
    Ok(prf)
}

fn prove_s5_trans_prf(x: KTm, y: KTm, z: KTm, p1: KProof, p2: KProof) -> KProof {
    KProof::ImpE(
        Box::new(KProof::Ax(KAxiom::S5Trans(x, y, z))),
        Box::new(KProof::AndI(Box::new(p1), Box::new(p2))),
    )
}

fn prove_mu_free_norm_le_k(ctx: &[Ty], tm: &KTm, ty: &Ty) -> Result<(usize, KProof), String> {
    if !is_mu_free(ty) {
        return Err(format!("type `{}` is not mu-free", ty));
    }
    if let Ok(Some((k, p_eq))) = prove_fixed_mu_free_norm_eq(ctx, tm, ty) {
        let n1 = ty_n1();
        let motive = KFm::Sub(n1.clone(), n1, KTm::Var(0), ktm_nat(k));
        let p_le = KProof::EqE(
            motive,
            Box::new(KProof::EqSym(Box::new(p_eq))),
            Box::new(prove_sub_refl(ctx, &ktm_nat(k))?),
        );
        return Ok((k, p_le));
    }
    let n1 = ty_n1();
    let max_k = match mu_free_max_norm(ty) {
        Some(k) => k,
        None => {
            let empty_tm = emp_term_for_empty(tm, ty)
                .ok_or_else(|| format!("expected uninhabited mu-free witness for `{}`", ty))?;
            let goal = KFm::Sub(n1.clone(), n1, KTm::Norm(Box::new(tm.clone())), ktm_nat(1));
            let bot = KProof::Ax(KAxiom::D1Zero(empty_tm));
            return Ok((1, KProof::BotE(goal, Box::new(bot))));
        }
    };
    match ty {
        Ty::One => {
            let p_one = KProof::Ax(KAxiom::D1One(tm.clone()));
            let p_nunit = KProof::Ax(KAxiom::N2Unit);
            let p_ntm = prove_cong(
                ctx,
                &KTm::Norm(Box::new(KTm::Var(0))),
                tm,
                &KTm::Unit,
                p_one,
            )?;
            let p_eq = eq_trans(p_ntm, p_nunit);
            let motive = KFm::Sub(n1.clone(), n1, KTm::Var(0), ktm_nat(1));
            Ok((
                1,
                KProof::EqE(
                    motive,
                    Box::new(KProof::EqSym(Box::new(p_eq))),
                    Box::new(prove_sub_refl(ctx, &ktm_nat(1))?),
                ),
            ))
        }
        Ty::Prod(a, b) => {
            let fst_tm = KTm::Fst(Box::new(tm.clone()));
            let snd_tm = KTm::Snd(Box::new(tm.clone()));
            let (ka, pa) = prove_mu_free_norm_le_k(ctx, &fst_tm, a)?;
            let (kb, pb) = prove_mu_free_norm_le_k(ctx, &snd_tm, b)?;
            let p_eta = KProof::Ax(KAxiom::D2Eta(tm.clone()));
            let pair_tm = KTm::Pair(Box::new(fst_tm.clone()), Box::new(snd_tm.clone()));
            let p_ntm = prove_cong(
                ctx,
                &KTm::Norm(Box::new(KTm::Var(0))),
                tm,
                &pair_tm,
                p_eta,
            )?;
            let p_n2 = KProof::Ax(KAxiom::N2Pair(fst_tm.clone(), snd_tm.clone()));
            let sum_norm = mk_n1_add(
                KTm::Norm(Box::new(fst_tm.clone())),
                KTm::Norm(Box::new(snd_tm.clone())),
            );
            let p_eq = eq_trans(p_ntm, p_n2);
            let (_, p_sum_le) = inst_lem_imp2(
                "add_le_mono",
                &[
                    KTm::Norm(Box::new(fst_tm)),
                    ktm_nat(ka),
                    KTm::Norm(Box::new(snd_tm)),
                    ktm_nat(kb),
                ],
                pa,
                pb,
            )?;
            let (_, p_succ_le) = inst_lem_imp(
                "n1_sub_succ_mono",
                &[mk_n1_add(ktm_nat(ka), ktm_nat(kb)), sum_norm.clone()],
                p_sum_le,
            )?;
            let (nf, p_nf) = reduce_term_eq(ctx, &mk_n1_add(ktm_nat(ka), ktm_nat(kb)), 128)?;
            if !ktm_eq_erased(&nf, &ktm_nat(ka + kb)) {
                return Err("internal error reducing concrete N1 sum".to_string());
            }
            let p_succ_nat =
                prove_succ_cong(ctx, &mk_n1_add(ktm_nat(ka), ktm_nat(kb)), &ktm_nat(ka + kb), p_nf)?;
            let p_rhs = KProof::EqE(
                KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    ktm_shift(&ktm_succ(sum_norm)),
                    KTm::Var(0),
                ),
                Box::new(p_succ_nat),
                Box::new(p_succ_le),
            );
            let p_final = KProof::EqE(
                KFm::Sub(n1.clone(), n1, KTm::Var(0), ktm_nat(max_k)),
                Box::new(KProof::EqSym(Box::new(p_eq))),
                Box::new(p_rhs),
            );
            Ok((max_k, p_final))
        }
        Ty::Sum(a, b) => {
            let motive = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(KTm::Var(0))),
                ktm_nat(max_k),
            );
            let mut ctx_l = Vec::with_capacity(ctx.len() + 1);
            ctx_l.push((**a).clone());
            ctx_l.extend_from_slice(ctx);
            let left_branch = {
                let inl_v = KTm::Inl((**a).clone(), (**b).clone(), Box::new(KTm::Var(0)));
                if let Some(emp) = emp_term_for_empty(&KTm::Var(0), a) {
                    KProof::BotE(
                        KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(inl_v)), ktm_nat(max_k)),
                        Box::new(KProof::Ax(KAxiom::D1Zero(emp))),
                    )
                } else {
                    let (ka, pa) = prove_mu_free_norm_le_k(&ctx_l, &KTm::Var(0), a)?;
                    let p_n2 = KProof::Ax(KAxiom::N2Inl((**b).clone(), KTm::Var(0)));
                    let p_succ = inst_lem_imp(
                        "n1_sub_succ_mono",
                        &[ktm_nat(ka), KTm::Norm(Box::new(KTm::Var(0)))],
                        pa,
                    )?
                    .1;
                    let p_up = prove_const_le(&ctx_l, 1 + ka, max_k)?;
                    let p_chain = prove_s5_trans_prf(
                        ktm_succ(KTm::Norm(Box::new(KTm::Var(0)))),
                        ktm_nat(1 + ka),
                        ktm_nat(max_k),
                        p_succ,
                        p_up,
                    );
                    KProof::EqE(
                        KFm::Sub(n1.clone(), n1.clone(), KTm::Var(0), ktm_nat(max_k)),
                        Box::new(KProof::EqSym(Box::new(p_n2))),
                        Box::new(p_chain),
                    )
                }
            };
            let mut ctx_r = Vec::with_capacity(ctx.len() + 1);
            ctx_r.push((**b).clone());
            ctx_r.extend_from_slice(ctx);
            let right_branch = {
                let inr_v = KTm::Inr((**a).clone(), (**b).clone(), Box::new(KTm::Var(0)));
                if let Some(emp) = emp_term_for_empty(&KTm::Var(0), b) {
                    KProof::BotE(
                        KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(inr_v)), ktm_nat(max_k)),
                        Box::new(KProof::Ax(KAxiom::D1Zero(emp))),
                    )
                } else {
                    let (kb, pb) = prove_mu_free_norm_le_k(&ctx_r, &KTm::Var(0), b)?;
                    let p_n2 = KProof::Ax(KAxiom::N2Inr((**a).clone(), KTm::Var(0)));
                    let p_succ = inst_lem_imp(
                        "n1_sub_succ_mono",
                        &[ktm_nat(kb), KTm::Norm(Box::new(KTm::Var(0)))],
                        pb,
                    )?
                    .1;
                    let p_up = prove_const_le(&ctx_r, 1 + kb, max_k)?;
                    let p_chain = prove_s5_trans_prf(
                        ktm_succ(KTm::Norm(Box::new(KTm::Var(0)))),
                        ktm_nat(1 + kb),
                        ktm_nat(max_k),
                        p_succ,
                        p_up,
                    );
                    KProof::EqE(
                        KFm::Sub(n1.clone(), n1, KTm::Var(0), ktm_nat(max_k)),
                        Box::new(KProof::EqSym(Box::new(p_n2))),
                        Box::new(p_chain),
                    )
                }
            };
            Ok((
                max_k,
                KProof::SumCases {
                    scrut: tm.clone(),
                    motive,
                    left_branch: Box::new(left_branch),
                    right_branch: Box::new(right_branch),
                },
            ))
        }
        Ty::Zero | Ty::Var(_) | Ty::Mu(_) => unreachable!(),
    }
}

pub(crate) fn prove_mu_free_norm_upper_bound_raw(ctx: &[Ty], tm: &KTm) -> Result<(KTm, KProof), String> {
    let ty = infer_ktype(ctx, tm)
        .ok_or_else(|| "prove_mu_free_norm_upper_bound: ill-typed term".to_string())?;
    if !is_mu_free(&ty) {
        return Err(format!(
            "prove_mu_free_norm_upper_bound: target sort `{}` contains inductive `mu`",
            ty
        ));
    }
    let bnd = mu_free_bound_term(&ty);
    if mu_free_max_norm(&ty).is_none() {
        let empty_tm = emp_term_for_empty(tm, &ty)
            .ok_or_else(|| format!("missing empty destructor for `{}`", ty))?;
        let n1 = ty_n1();
        let goal = KFm::Sub(
            n1.clone(),
            n1,
            KTm::Norm(Box::new(tm.clone())),
            KTm::Norm(Box::new(bnd.clone())),
        );
        return Ok((
            bnd,
            KProof::BotE(goal, Box::new(KProof::Ax(KAxiom::D1Zero(empty_tm)))),
        ));
    }
    let (k, p_le_k) = prove_mu_free_norm_le_k(ctx, tm, &ty)?;
    let (bnd_norm_nf, p_bnd_eq) =
        reduce_term_eq(ctx, &KTm::Norm(Box::new(bnd.clone())), 128)?;
    let k_bnd = 2 * (k / 2) + 3;
    if !ktm_eq_erased(&bnd_norm_nf, &ktm_nat(k_bnd)) {
        return Err("internal error normalizing Remark 4.6 bound term".to_string());
    }
    let p_k_le_kbnd = prove_const_le(ctx, k, k_bnd)?;
    let n1 = ty_n1();
    let p_k_le_bnd = KProof::EqE(
        KFm::Sub(
            n1.clone(),
            n1,
            ktm_shift(&ktm_nat(k)),
            KTm::Var(0),
        ),
        Box::new(KProof::EqSym(Box::new(p_bnd_eq))),
        Box::new(p_k_le_kbnd),
    );
    let p_final = prove_s5_trans_prf(
        KTm::Norm(Box::new(tm.clone())),
        ktm_nat(k),
        KTm::Norm(Box::new(bnd.clone())),
        p_le_k,
        p_k_le_bnd,
    );
    Ok((bnd, p_final))
}

/// Remark 4.6 helper: given any `tm : sigma` with `is_mu_free(sigma)`, construct the canonical
/// `N1` bound term `b = mu_free_bound_term(sigma)` and a `[muIPV]` proof of `|tm| <= |b|`.
pub fn prove_mu_free_norm_upper_bound(ctx: &[Ty], tm: &KTm) -> Result<(KTm, KProof), String> {
    let (bnd, p) = prove_mu_free_norm_upper_bound_raw(ctx, tm)?;
    Ok((bnd, finalize_bootstrap_proof(p)))
}

pub(crate) fn prove_remark_4_6_i1_guard_raw(
    ctx: &[Ty],
    hyps: &[KFm],
    f_body: &Ty,
    sig: &Ty,
    v: &KTm,
    step: &KTm,
    bound: &KTm,
) -> Result<KProof, String> {
    if !is_mu_free(sig) {
        return Err(format!("Remark 4.6 guard requires `mu`-free target sort, got `{}`", sig));
    }
    let ax = KAxiom::I1(
        f_body.clone(),
        sig.clone(),
        v.clone(),
        step.clone(),
        bound.clone(),
    );
    let (ax_fm, _) = check_kaxiom(ctx, &ax).map_err(|e| e.message)?;
    let cand = match ax_fm {
        KFm::Imp(_, eq_fm) => match *eq_fm {
            KFm::Eq(_, _, c) => c,
            _ => unreachable!(),
        },
        _ => unreachable!(),
    };
    let (canon_bnd, p_cand_le_canon) = prove_mu_free_norm_upper_bound_raw(ctx, &cand)?;
    if ktm_eq_erased(&canon_bnd, bound) {
        return Ok(p_cand_le_canon);
    }
    let n1 = ty_n1();
    let sub_goal = KFm::Sub(
        n1.clone(),
        n1,
        KTm::Norm(Box::new(canon_bnd.clone())),
        KTm::Norm(Box::new(bound.clone())),
    );
    let p_canon_le_bound = prove_n1_linarith_raw(ctx, hyps, &sub_goal)?;
    Ok(prove_s5_trans_prf(
        KTm::Norm(Box::new(cand)),
        KTm::Norm(Box::new(canon_bnd)),
        KTm::Norm(Box::new(bound.clone())),
        p_cand_le_canon,
        p_canon_le_bound,
    ))
}

/// Prove the Cobham `(I1)` guard `|cand| <= |bound|` automatically when `is_mu_free(sig)`.
pub fn prove_remark_4_6_i1_guard(
    ctx: &[Ty],
    hyps: &[KFm],
    f_body: &Ty,
    sig: &Ty,
    v: &KTm,
    step: &KTm,
    bound: &KTm,
) -> Result<KProof, String> {
    let p = prove_remark_4_6_i1_guard_raw(ctx, hyps, f_body, sig, v, step, bound)?;
    Ok(finalize_bootstrap_proof(p))
}

pub(crate) fn prove_remark_4_6_iter_unfold_raw(
    ctx: &[Ty],
    hyps: &[KFm],
    f_body: &Ty,
    sig: &Ty,
    v: &KTm,
    step: &KTm,
    bound: &KTm,
) -> Result<(KTm, KProof), String> {
    let p_guard = prove_remark_4_6_i1_guard_raw(ctx, hyps, f_body, sig, v, step, bound)?;
    let ax = KAxiom::I1(
        f_body.clone(),
        sig.clone(),
        v.clone(),
        step.clone(),
        bound.clone(),
    );
    let (ax_fm, _) = check_kaxiom(ctx, &ax).map_err(|e| e.message)?;
    let cand = match ax_fm {
        KFm::Imp(_, eq_fm) => match *eq_fm {
            KFm::Eq(_, _, c) => c,
            _ => unreachable!(),
        },
        _ => unreachable!(),
    };
    Ok((cand, KProof::ImpE(Box::new(KProof::Ax(ax)), Box::new(p_guard))))
}

/// Automatically unfold `iter[sig](in(v), step, bound)` when `is_mu_free(sig)`.
pub fn prove_remark_4_6_iter_unfold(
    ctx: &[Ty],
    hyps: &[KFm],
    f_body: &Ty,
    sig: &Ty,
    v: &KTm,
    step: &KTm,
    bound: &KTm,
) -> Result<(KTm, KProof), String> {
    let (cand, prf) = prove_remark_4_6_iter_unfold_raw(ctx, hyps, f_body, sig, v, step, bound)?;
    Ok((cand, finalize_bootstrap_proof(prf)))
}

// ---------- N1 commutative-semiring normalizer (prove_n1_ring) ----------

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Poly(BTreeMap<Vec<usize>, u64>);

impl Poly {
    fn zero() -> Self {
        Poly(BTreeMap::new())
    }

    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    fn from_const(c: u64) -> Self {
        let mut m = BTreeMap::new();
        if c > 0 {
            m.insert(Vec::new(), c);
        }
        Poly(m)
    }

    fn from_term_entry(mon: Vec<usize>, c: u64) -> Self {
        let mut m = BTreeMap::new();
        if c > 0 {
            m.insert(mon, c);
        }
        Poly(m)
    }

    fn split_first(&self) -> Option<(Vec<usize>, u64, Poly)> {
        let (mon, c) = self.0.iter().next()?;
        let mut rest = self.0.clone();
        rest.remove(mon);
        Some((mon.clone(), *c, Poly(rest)))
    }

    fn add_mon(&mut self, mon: Vec<usize>, c: u64) -> Result<(), String> {
        if c == 0 {
            return Ok(());
        }
        let next = self
            .0
            .get(&mon)
            .copied()
            .unwrap_or(0)
            .checked_add(c)
            .ok_or_else(|| "polynomial coefficient overflow".to_string())?;
        self.0.insert(mon, next);
        Ok(())
    }

    fn add_poly(&self, other: &Poly) -> Result<Poly, String> {
        let mut res = self.clone();
        for (m, c) in &other.0 {
            res.add_mon(m.clone(), *c)?;
        }
        Ok(res)
    }
}

fn match_n1_const(tm: &KTm) -> Option<u64> {
    let mut cur = tm;
    let mut k = 0u64;
    let f_n1 = Ty::sum(Ty::One, Ty::Var(0));
    loop {
        match cur {
            KTm::In(f, inner) if *f == f_n1 => match inner.as_ref() {
                KTm::Inl(Ty::One, _, u) if matches!(u.as_ref(), KTm::Unit) => return Some(k),
                KTm::Inr(Ty::One, _, pred) => {
                    k = k.checked_add(1)?;
                    cur = pred.as_ref();
                }
                _ => return None,
            },
            _ => return None,
        }
    }
}

fn match_n1_succ(tm: &KTm) -> Option<&KTm> {
    let f_n1 = Ty::sum(Ty::One, Ty::Var(0));
    if let KTm::In(f, inner) = tm {
        if *f == f_n1 {
            if let KTm::Inr(Ty::One, _, pred) = inner.as_ref() {
                return Some(pred.as_ref());
            }
        }
    }
    None
}

fn collect_n1_atoms(tm: &KTm, atoms: &mut Vec<KTm>) {
    if match_n1_const(tm).is_some() {
        return;
    }
    if let Some(p) = match_n1_succ(tm) {
        collect_n1_atoms(p, atoms);
        return;
    }
    match tm {
        KTm::Add(a, b) | KTm::Mul(a, b) => {
            collect_n1_atoms(a, atoms);
            collect_n1_atoms(b, atoms);
        }
        _ => {
            if !atoms.iter().any(|x| ktm_eq_erased(x, tm)) {
                atoms.push(tm.clone());
            }
        }
    }
}

fn atom_index(atoms: &[KTm], tm: &KTm) -> usize {
    atoms
        .iter()
        .position(|x| ktm_eq_erased(x, tm))
        .expect("atom must exist in collected atom list")
}

fn ktm_of_monomial(atoms: &[KTm], mon: &[usize]) -> KTm {
    let Some((&first, rest)) = mon.split_first() else {
        return ktm_nat(1);
    };
    if rest.is_empty() {
        atoms[first].clone()
    } else {
        mk_n1_mul(atoms[first].clone(), ktm_of_monomial(atoms, rest))
    }
}

fn ktm_of_term_entry(atoms: &[KTm], mon: &[usize], c: u64) -> KTm {
    if mon.is_empty() {
        ktm_nat(c as usize)
    } else if c == 1 {
        ktm_of_monomial(atoms, mon)
    } else {
        mk_n1_mul(ktm_nat(c as usize), ktm_of_monomial(atoms, mon))
    }
}

fn ktm_of_poly(atoms: &[KTm], poly: &Poly) -> KTm {
    let Some((mon, c, rest)) = poly.split_first() else {
        return ktm_zero_n1();
    };
    let head = ktm_of_term_entry(atoms, &mon, c);
    if rest.is_zero() {
        head
    } else {
        mk_n1_add(head, ktm_of_poly(atoms, &rest))
    }
}

fn prove_merge_monomials(
    ctx: &[Ty],
    atoms: &[KTm],
    m1: &[usize],
    m2: &[usize],
) -> Result<(Vec<usize>, KProof), String> {
    if m1.is_empty() {
        let t2 = ktm_of_monomial(atoms, m2);
        return Ok((m2.to_vec(), inst_lem("mul_one_l", &[t2])?.1));
    }
    if m2.is_empty() {
        let t1 = ktm_of_monomial(atoms, m1);
        let p_c = inst_lem("mul_comm", &[t1.clone(), ktm_nat(1)])?.1;
        let p_o = inst_lem("mul_one_l", &[t1])?.1;
        return Ok((m1.to_vec(), eq_trans(p_c, p_o)));
    }
    let a = m1[0];
    let r1 = &m1[1..];
    let b = m2[0];
    let r2 = &m2[1..];
    let t1 = ktm_of_monomial(atoms, m1);
    let t2 = ktm_of_monomial(atoms, m2);
    if r1.is_empty() && r2.is_empty() {
        if a <= b {
            Ok((vec![a, b], KProof::EqI(mk_n1_mul(t1, t2))))
        } else {
            let p = inst_lem("mul_comm", &[atoms[a].clone(), atoms[b].clone()])?.1;
            Ok((vec![b, a], p))
        }
    } else if a <= b {
        if r1.is_empty() {
            let mut merged = vec![a];
            merged.extend_from_slice(m2);
            Ok((merged, KProof::EqI(mk_n1_mul(t1, t2))))
        } else {
            let tr1 = ktm_of_monomial(atoms, r1);
            let p1 = inst_lem("mul_assoc", &[atoms[a].clone(), tr1.clone(), t2.clone()])?.1;
            let (m_tail, p_tail) = prove_merge_monomials(ctx, atoms, r1, m2)?;
            let tm_tail = ktm_of_monomial(atoms, &m_tail);
            let p2 = prove_mul_cong_r(ctx, &atoms[a], &mk_n1_mul(tr1, t2), &tm_tail, p_tail)?;
            let mut merged = vec![a];
            merged.extend(m_tail);
            Ok((merged, eq_trans(p1, p2)))
        }
    } else {
        // b < a: swap t1 * (b * r2) -> (b * r2) * t1 -> ...
        let p_comm1 = inst_lem("mul_comm", &[t1.clone(), t2.clone()])?.1;
        let (m_rev, p_rev) = prove_merge_monomials(ctx, atoms, m2, m1)?;
        Ok((m_rev, eq_trans(p_comm1, p_rev)))
    }
}

fn prove_factor_coeff_mon(
    ctx: &[Ty],
    atoms: &[KTm],
    mon: &[usize],
    c: u64,
) -> Result<(KTm, KProof), String> {
    let m_tm = ktm_of_monomial(atoms, mon);
    let term_tm = ktm_of_term_entry(atoms, mon, c);
    if mon.is_empty() {
        return Ok((term_tm.clone(), KProof::EqI(term_tm)));
    }
    if c == 1 {
        let one_mul = mk_n1_mul(ktm_nat(1), m_tm);
        let p = KProof::EqSym(Box::new(inst_lem("mul_one_l", &[term_tm])?.1));
        let _ = ctx;
        Ok((one_mul, p))
    } else {
        Ok((term_tm.clone(), KProof::EqI(term_tm)))
    }
}

fn prove_add_single_same_mon(
    ctx: &[Ty],
    atoms: &[KTm],
    mon: &[usize],
    c1: u64,
    c2: u64,
) -> Result<KProof, String> {
    let sum_c = c1
        .checked_add(c2)
        .ok_or_else(|| "coefficient sum overflow".to_string())?;
    if mon.is_empty() {
        let lhs = mk_n1_add(ktm_nat(c1 as usize), ktm_nat(c2 as usize));
        let (nf, p_nf) = reduce_term_eq(ctx, &lhs, 128)?;
        if !ktm_eq_erased(&nf, &ktm_nat(sum_c as usize)) {
            return Err("internal constant addition mismatch".to_string());
        }
        return Ok(p_nf);
    }
    let m_tm = ktm_of_monomial(atoms, mon);
    let (lhs1, p1) = prove_factor_coeff_mon(ctx, atoms, mon, c1)?;
    let (lhs2, p2) = prove_factor_coeff_mon(ctx, atoms, mon, c2)?;
    let e1 = ktm_of_term_entry(atoms, mon, c1);
    let e2 = ktm_of_term_entry(atoms, mon, c2);
    let p_conv1 = prove_add_cong_l(ctx, &e1, &lhs1, &e2, p1)?;
    let p_conv2 = prove_add_cong_r(ctx, &lhs1, &e2, &lhs2, p2)?;
    let p_dist = KProof::EqSym(Box::new(
        inst_lem(
            "mul_distrib_r",
            &[ktm_nat(c1 as usize), ktm_nat(c2 as usize), m_tm.clone()],
        )?
        .1,
    ));
    let sum_expr = mk_n1_add(ktm_nat(c1 as usize), ktm_nat(c2 as usize));
    let (nf, p_nf) = reduce_term_eq(ctx, &sum_expr, 128)?;
    if !ktm_eq_erased(&nf, &ktm_nat(sum_c as usize)) {
        return Err("internal constant addition mismatch".to_string());
    }
    let p_c = prove_mul_cong_l(ctx, &sum_expr, &ktm_nat(sum_c as usize), &m_tm, p_nf)?;
    Ok(eq_trans(eq_trans(p_conv1, p_conv2), eq_trans(p_dist, p_c)))
}

fn prove_poly_add(
    ctx: &[Ty],
    atoms: &[KTm],
    p1: &Poly,
    p2: &Poly,
) -> Result<(Poly, KProof), String> {
    let t1 = ktm_of_poly(atoms, p1);
    let t2 = ktm_of_poly(atoms, p2);
    let Some((m1, c1, r1)) = p1.split_first() else {
        return Ok((p2.clone(), inst_lem("add_zero_l", &[t2])?.1));
    };
    let Some((m2, c2, r2)) = p2.split_first() else {
        return Ok((p1.clone(), inst_lem("add_n_zero", &[t1])?.1));
    };
    let h1 = ktm_of_term_entry(atoms, &m1, c1);
    let h2 = ktm_of_term_entry(atoms, &m2, c2);
    let tr1 = ktm_of_poly(atoms, &r1);
    let tr2 = ktm_of_poly(atoms, &r2);
    if m1 < m2 {
        if r1.is_zero() {
            let res = Poly::from_term_entry(m1, c1).add_poly(p2)?;
            Ok((res, KProof::EqI(mk_n1_add(t1, t2))))
        } else {
            let pr1 = inst_lem("add_assoc", &[h1.clone(), tr1.clone(), t2.clone()])?.1;
            let (tail_poly, pr_tail) = prove_poly_add(ctx, atoms, &r1, p2)?;
            let tail_ktm = ktm_of_poly(atoms, &tail_poly);
            let pr2 = prove_add_cong_r(ctx, &h1, &mk_n1_add(tr1, t2), &tail_ktm, pr_tail)?;
            let mut res = Poly::from_term_entry(m1, c1);
            res = res.add_poly(&tail_poly)?;
            Ok((res, eq_trans(pr1, pr2)))
        }
    } else if m2 < m1 {
        let p_comm = inst_lem("add_comm", &[t1.clone(), t2.clone()])?.1;
        let (res, p_sub) = prove_poly_add(ctx, atoms, p2, p1)?;
        Ok((res, eq_trans(p_comm, p_sub)))
    } else {
        // m1 == m2
        let sum_c = c1
            .checked_add(c2)
            .ok_or_else(|| "polynomial coefficient overflow".to_string())?;
        let head_sum = ktm_of_term_entry(atoms, &m1, sum_c);
        let p_head = prove_add_single_same_mon(ctx, atoms, &m1, c1, c2)?;
        if r1.is_zero() && r2.is_zero() {
            return Ok((Poly::from_term_entry(m1, sum_c), p_head));
        } else if r1.is_zero() {
            // h1 + (h2 + tr2) = (h1 + h2) + tr2 = head_sum + tr2
            let p1_eq = KProof::EqSym(Box::new(
                inst_lem("add_assoc", &[h1.clone(), h2.clone(), tr2.clone()])?.1,
            ));
            let p2_eq = prove_add_cong_l(ctx, &mk_n1_add(h1, h2), &head_sum, &tr2, p_head)?;
            let mut res = Poly::from_term_entry(m1, sum_c);
            res = res.add_poly(&r2)?;
            return Ok((res, eq_trans(p1_eq, p2_eq)));
        } else if r2.is_zero() {
            // (h1 + tr1) + h2 = h1 + (tr1 + h2) = h1 + (h2 + tr1) = (h1 + h2) + tr1
            let p_a1 = inst_lem("add_assoc", &[h1.clone(), tr1.clone(), h2.clone()])?.1;
            let p_sw = prove_add_cong_r(
                ctx,
                &h1,
                &mk_n1_add(tr1.clone(), h2.clone()),
                &mk_n1_add(h2.clone(), tr1.clone()),
                inst_lem("add_comm", &[tr1.clone(), h2.clone()])?.1,
            )?;
            let p_a2 = KProof::EqSym(Box::new(
                inst_lem("add_assoc", &[h1.clone(), h2.clone(), tr1.clone()])?.1,
            ));
            let p_hd = prove_add_cong_l(ctx, &mk_n1_add(h1, h2), &head_sum, &tr1, p_head)?;
            let mut res = Poly::from_term_entry(m1, sum_c);
            res = res.add_poly(&r1)?;
            return Ok((
                res,
                eq_trans(eq_trans(p_a1, p_sw), eq_trans(p_a2, p_hd)),
            ));
        }
        // (h1 + tr1) + (h2 + tr2) = (h1 + h2) + (tr1 + tr2)
        let step1 = inst_lem(
            "add_assoc",
            &[h1.clone(), tr1.clone(), mk_n1_add(h2.clone(), tr2.clone())],
        )?
        .1;
        let mid_sw = KProof::EqSym(Box::new(
            inst_lem("add_assoc", &[tr1.clone(), h2.clone(), tr2.clone()])?.1,
        ));
        let mid_c = prove_add_cong_l(
            ctx,
            &mk_n1_add(tr1.clone(), h2.clone()),
            &mk_n1_add(h2.clone(), tr1.clone()),
            &tr2,
            inst_lem("add_comm", &[tr1.clone(), h2.clone()])?.1,
        )?;
        let mid_a = inst_lem("add_assoc", &[h2.clone(), tr1.clone(), tr2.clone()])?.1;
        let step2 = prove_add_cong_r(
            ctx,
            &h1,
            &mk_n1_add(tr1.clone(), mk_n1_add(h2.clone(), tr2.clone())),
            &mk_n1_add(h2.clone(), mk_n1_add(tr1.clone(), tr2.clone())),
            eq_trans(mid_sw, eq_trans(mid_c, mid_a)),
        )?;
        let step3 = KProof::EqSym(Box::new(
            inst_lem(
                "add_assoc",
                &[h1.clone(), h2.clone(), mk_n1_add(tr1.clone(), tr2.clone())],
            )?
            .1,
        ));
        let (tail_poly, p_tail) = prove_poly_add(ctx, atoms, &r1, &r2)?;
        let tail_ktm = ktm_of_poly(atoms, &tail_poly);
        let step4 = prove_add_cong_l(
            ctx,
            &mk_n1_add(h1, h2),
            &head_sum,
            &mk_n1_add(tr1.clone(), tr2.clone()),
            p_head,
        )?;
        let step5 = prove_add_cong_r(ctx, &head_sum, &mk_n1_add(tr1, tr2), &tail_ktm, p_tail)?;
        let mut res = Poly::from_term_entry(m1, sum_c);
        res = res.add_poly(&tail_poly)?;
        Ok((
            res,
            eq_trans(
                eq_trans(step1, step2),
                eq_trans(step3, eq_trans(step4, step5)),
            ),
        ))
    }
}

fn prove_mul_single_terms(
    ctx: &[Ty],
    atoms: &[KTm],
    m1: &[usize],
    c1: u64,
    m2: &[usize],
    c2: u64,
) -> Result<(Vec<usize>, u64, KProof), String> {
    let prod_c = c1
        .checked_mul(c2)
        .ok_or_else(|| "coefficient product overflow".to_string())?;
    let e1 = ktm_of_term_entry(atoms, m1, c1);
    let e2 = ktm_of_term_entry(atoms, m2, c2);
    if m1.is_empty() && m2.is_empty() {
        let (nf, p_nf) = reduce_term_eq(ctx, &mk_n1_mul(e1, e2), 128)?;
        if !ktm_eq_erased(&nf, &ktm_nat(prod_c as usize)) {
            return Err("internal constant multiply mismatch".to_string());
        }
        return Ok((Vec::new(), prod_c, p_nf));
    }
    if m1.is_empty() {
        if c2 == 1 {
            if c1 == 1 {
                let p = inst_lem("mul_one_l", &[e2])?.1;
                return Ok((m2.to_vec(), 1, p));
            }
            return Ok((m2.to_vec(), prod_c, KProof::EqI(mk_n1_mul(e1, e2))));
        }
        let k1 = ktm_nat(c1 as usize);
        let k2 = ktm_nat(c2 as usize);
        let mon2_tm = ktm_of_monomial(atoms, m2);
        let p_a = KProof::EqSym(Box::new(
            inst_lem("mul_assoc", &[k1.clone(), k2.clone(), mon2_tm.clone()])?.1,
        ));
        let (nf, p_nf) = reduce_term_eq(ctx, &mk_n1_mul(k1.clone(), k2.clone()), 128)?;
        if !ktm_eq_erased(&nf, &ktm_nat(prod_c as usize)) {
            return Err("internal constant multiply mismatch".to_string());
        }
        let p_c = prove_mul_cong_l(
            ctx,
            &mk_n1_mul(k1, k2),
            &ktm_nat(prod_c as usize),
            &mon2_tm,
            p_nf,
        )?;
        return Ok((m2.to_vec(), prod_c, eq_trans(p_a, p_c)));
    }
    if m2.is_empty() {
        let p_comm = inst_lem("mul_comm", &[e1, e2])?.1;
        let (m, c, p_sub) = prove_mul_single_terms(ctx, atoms, m2, c2, m1, c1)?;
        return Ok((m, c, eq_trans(p_comm, p_sub)));
    }
    // Both m1 and m2 non-empty
    let mon1_tm = ktm_of_monomial(atoms, m1);
    let mon2_tm = ktm_of_monomial(atoms, m2);
    let (m_merged, p_mon) = prove_merge_monomials(ctx, atoms, m1, m2)?;
    let merged_tm = ktm_of_monomial(atoms, &m_merged);
    if c1 == 1 && c2 == 1 {
        return Ok((m_merged, 1, p_mon));
    }
    if c1 == 1 {
        // mon1 * (c2 * mon2) = (c2 * mon2) * mon1 = c2 * (mon2 * mon1)
        let k2 = ktm_nat(c2 as usize);
        let p1 = inst_lem("mul_comm", &[mon1_tm.clone(), e2.clone()])?.1;
        let p2 = inst_lem("mul_assoc", &[k2.clone(), mon2_tm.clone(), mon1_tm.clone()])?.1;
        let (m_rev, p_rev) = prove_merge_monomials(ctx, atoms, m2, m1)?;
        let rev_tm = ktm_of_monomial(atoms, &m_rev);
        let p3 = prove_mul_cong_r(
            ctx,
            &k2,
            &mk_n1_mul(mon2_tm, ktm_of_monomial(atoms, m1)),
            &rev_tm,
            p_rev,
        )?;
        return Ok((m_rev, c2, eq_trans(eq_trans(p1, p2), p3)));
    }
    if c2 == 1 {
        let k1 = ktm_nat(c1 as usize);
        let p1 = inst_lem("mul_assoc", &[k1.clone(), mon1_tm.clone(), mon2_tm.clone()])?.1;
        let p2 = prove_mul_cong_r(ctx, &k1, &mk_n1_mul(mon1_tm, mon2_tm), &merged_tm, p_mon)?;
        return Ok((m_merged, c1, eq_trans(p1, p2)));
    }
    // (c1 * mon1) * (c2 * mon2) = (c1 * c2) * (mon1 * mon2)
    let k1 = ktm_nat(c1 as usize);
    let k2 = ktm_nat(c2 as usize);
    let s1 = inst_lem("mul_assoc", &[k1.clone(), mon1_tm.clone(), e2.clone()])?.1;
    let m1_comm = inst_lem("mul_comm", &[mon1_tm.clone(), e2.clone()])?.1;
    let m1_assoc = inst_lem("mul_assoc", &[k2.clone(), mon2_tm.clone(), mon1_tm.clone()])?.1;
    let m1_sw = prove_mul_cong_r(
        ctx,
        &k2,
        &mk_n1_mul(mon2_tm.clone(), mon1_tm.clone()),
        &mk_n1_mul(mon1_tm.clone(), mon2_tm.clone()),
        inst_lem("mul_comm", &[mon2_tm.clone(), mon1_tm.clone()])?.1,
    )?;
    let s2 = prove_mul_cong_r(
        ctx,
        &k1,
        &mk_n1_mul(mon1_tm, e2),
        &mk_n1_mul(k2.clone(), mk_n1_mul(ktm_of_monomial(atoms, m1), mon2_tm.clone())),
        eq_trans(m1_comm, eq_trans(m1_assoc, m1_sw)),
    )?;
    let s3 = KProof::EqSym(Box::new(
        inst_lem(
            "mul_assoc",
            &[
                k1.clone(),
                k2.clone(),
                mk_n1_mul(ktm_of_monomial(atoms, m1), mon2_tm.clone()),
            ],
        )?
        .1,
    ));
    let (nf, p_nf) = reduce_term_eq(ctx, &mk_n1_mul(k1.clone(), k2.clone()), 128)?;
    if !ktm_eq_erased(&nf, &ktm_nat(prod_c as usize)) {
        return Err("internal constant multiply mismatch".to_string());
    }
    let s4 = prove_mul_cong_l(
        ctx,
        &mk_n1_mul(k1, k2),
        &ktm_nat(prod_c as usize),
        &mk_n1_mul(ktm_of_monomial(atoms, m1), mon2_tm.clone()),
        p_nf,
    )?;
    let s5 = prove_mul_cong_r(
        ctx,
        &ktm_nat(prod_c as usize),
        &mk_n1_mul(ktm_of_monomial(atoms, m1), mon2_tm),
        &merged_tm,
        p_mon,
    )?;
    Ok((
        m_merged,
        prod_c,
        eq_trans(eq_trans(s1, s2), eq_trans(s3, eq_trans(s4, s5))),
    ))
}

fn prove_mul_single_by_poly(
    ctx: &[Ty],
    atoms: &[KTm],
    m1: &[usize],
    c1: u64,
    p2: &Poly,
) -> Result<(Poly, KProof), String> {
    let e1 = ktm_of_term_entry(atoms, m1, c1);
    let t2 = ktm_of_poly(atoms, p2);
    let Some((m2, c2, r2)) = p2.split_first() else {
        return Ok((Poly::zero(), inst_lem("mul_n_zero", &[e1])?.1));
    };
    let h2 = ktm_of_term_entry(atoms, &m2, c2);
    if r2.is_zero() {
        let (m, c, p) = prove_mul_single_terms(ctx, atoms, m1, c1, &m2, c2)?;
        return Ok((Poly::from_term_entry(m, c), p));
    }
    let tr2 = ktm_of_poly(atoms, &r2);
    let p_dist = inst_lem("mul_distrib_l", &[e1.clone(), h2.clone(), tr2.clone()])?.1;
    let (m_h, c_h, p_h) = prove_mul_single_terms(ctx, atoms, m1, c1, &m2, c2)?;
    let p_head = Poly::from_term_entry(m_h, c_h);
    let k_head = ktm_of_poly(atoms, &p_head);
    let (p_tail, p_tl) = prove_mul_single_by_poly(ctx, atoms, m1, c1, &r2)?;
    let k_tail = ktm_of_poly(atoms, &p_tail);
    let p_c1 = prove_add_cong_l(ctx, &mk_n1_mul(e1.clone(), h2), &k_head, &mk_n1_mul(e1.clone(), tr2.clone()), p_h)?;
    let p_c2 = prove_add_cong_r(ctx, &k_head, &mk_n1_mul(e1, tr2), &k_tail, p_tl)?;
    let (res, p_add) = prove_poly_add(ctx, atoms, &p_head, &p_tail)?;
    let _ = t2;
    Ok((res, eq_trans(eq_trans(p_dist, p_c1), eq_trans(p_c2, p_add))))
}

fn prove_poly_mul(
    ctx: &[Ty],
    atoms: &[KTm],
    p1: &Poly,
    p2: &Poly,
) -> Result<(Poly, KProof), String> {
    let t1 = ktm_of_poly(atoms, p1);
    let t2 = ktm_of_poly(atoms, p2);
    let Some((m1, c1, r1)) = p1.split_first() else {
        return Ok((Poly::zero(), inst_lem("mul_zero_l", &[t2])?.1));
    };
    let h1 = ktm_of_term_entry(atoms, &m1, c1);
    if r1.is_zero() {
        return prove_mul_single_by_poly(ctx, atoms, &m1, c1, p2);
    }
    let tr1 = ktm_of_poly(atoms, &r1);
    let p_dist = inst_lem("mul_distrib_r", &[h1.clone(), tr1.clone(), t2.clone()])?.1;
    let (p_h, p_hl) = prove_mul_single_by_poly(ctx, atoms, &m1, c1, p2)?;
    let k_h = ktm_of_poly(atoms, &p_h);
    let (p_tl, p_tll) = prove_poly_mul(ctx, atoms, &r1, p2)?;
    let k_tl = ktm_of_poly(atoms, &p_tl);
    let p_c1 = prove_add_cong_l(ctx, &mk_n1_mul(h1, t2.clone()), &k_h, &mk_n1_mul(tr1.clone(), t2.clone()), p_hl)?;
    let p_c2 = prove_add_cong_r(ctx, &k_h, &mk_n1_mul(tr1, t2), &k_tl, p_tll)?;
    let (res, p_add) = prove_poly_add(ctx, atoms, &p_h, &p_tl)?;
    let _ = t1;
    Ok((res, eq_trans(eq_trans(p_dist, p_c1), eq_trans(p_c2, p_add))))
}

fn normalize_to_poly(
    ctx: &[Ty],
    atoms: &[KTm],
    tm: &KTm,
) -> Result<(Poly, KProof), String> {
    if let Some(c) = match_n1_const(tm) {
        return Ok((Poly::from_const(c), KProof::EqI(tm.clone())));
    }
    if let Some(inner) = match_n1_succ(tm) {
        let (p_in, pf_in) = normalize_to_poly(ctx, atoms, inner)?;
        let k_in = ktm_of_poly(atoms, &p_in);
        let p_s = prove_succ_cong(ctx, inner, &k_in, pf_in)?;
        // 1 + k_in = succ(0 + k_in) = succ(k_in)
        let p_one_plus = KProof::EqSym(Box::new(eq_trans(
            KProof::Ax(KAxiom::N1AddSucc(ktm_zero_n1(), k_in.clone())),
            prove_succ_cong(
                ctx,
                &mk_n1_add(ktm_zero_n1(), k_in.clone()),
                &k_in,
                KProof::Ax(KAxiom::N1AddZero(k_in.clone())),
            )?,
        )));
        let (p_res, p_add) = prove_poly_add(ctx, atoms, &Poly::from_const(1), &p_in)?;
        return Ok((p_res, eq_trans(eq_trans(p_s, p_one_plus), p_add)));
    }
    match tm {
        KTm::Add(a, b) => {
            let (pa, pfa) = normalize_to_poly(ctx, atoms, a)?;
            let (pb, pfb) = normalize_to_poly(ctx, atoms, b)?;
            let ka = ktm_of_poly(atoms, &pa);
            let kb = ktm_of_poly(atoms, &pb);
            let p_ca = prove_add_cong_l(ctx, a, &ka, b, pfa)?;
            let p_cb = prove_add_cong_r(ctx, &ka, b, &kb, pfb)?;
            let (p_res, p_add) = prove_poly_add(ctx, atoms, &pa, &pb)?;
            Ok((p_res, eq_trans(eq_trans(p_ca, p_cb), p_add)))
        }
        KTm::Mul(a, b) => {
            let (pa, pfa) = normalize_to_poly(ctx, atoms, a)?;
            let (pb, pfb) = normalize_to_poly(ctx, atoms, b)?;
            let ka = ktm_of_poly(atoms, &pa);
            let kb = ktm_of_poly(atoms, &pb);
            let p_ca = prove_mul_cong_l(ctx, a, &ka, b, pfa)?;
            let p_cb = prove_mul_cong_r(ctx, &ka, b, &kb, pfb)?;
            let (p_res, p_mul) = prove_poly_mul(ctx, atoms, &pa, &pb)?;
            Ok((p_res, eq_trans(eq_trans(p_ca, p_cb), p_mul)))
        }
        _ => {
            let idx = atom_index(atoms, tm);
            Ok((Poly::from_term_entry(vec![idx], 1), KProof::EqI(tm.clone())))
        }
    }
}

fn reduce_non_semiring_atoms_impl(
    ctx: &[Ty],
    tm: &KTm,
    preserve_norm: bool,
) -> Result<(KTm, KProof), String> {
    if match_n1_const(tm).is_some()
        || matches!(tm, KTm::Var(_))
        || (preserve_norm && matches!(tm, KTm::Norm(_) | KTm::Iter { .. }))
    {
        return Ok((tm.clone(), KProof::EqI(tm.clone())));
    }
    if let Some(inner) = match_n1_succ(tm) {
        let (inner_r, p_in) = reduce_non_semiring_atoms_impl(ctx, inner, preserve_norm)?;
        if ktm_eq_erased(inner, &inner_r) {
            return Ok((tm.clone(), KProof::EqI(tm.clone())));
        }
        let prf = prove_succ_cong(ctx, inner, &inner_r, p_in)?;
        return Ok((ktm_succ(inner_r), prf));
    }
    match tm {
        KTm::Add(a, b) => {
            let (ar, pa) = reduce_non_semiring_atoms_impl(ctx, a, preserve_norm)?;
            let (br, pb) = reduce_non_semiring_atoms_impl(ctx, b, preserve_norm)?;
            let a_eq = ktm_eq_erased(a, &ar);
            let b_eq = ktm_eq_erased(b, &br);
            if a_eq && b_eq {
                return Ok((tm.clone(), KProof::EqI(tm.clone())));
            }
            let out = mk_n1_add(ar.clone(), br.clone());
            let prf = if a_eq {
                prove_add_cong_r(ctx, a, b, &br, pb)?
            } else if b_eq {
                prove_add_cong_l(ctx, a, &ar, b, pa)?
            } else {
                let mid = mk_n1_add(ar.clone(), (**b).clone());
                let p1 = prove_add_cong_l(ctx, a, &ar, b, pa)?;
                let p2 = prove_add_cong_r(ctx, &ar, b, &br, pb)?;
                let _ = mid;
                eq_trans(p1, p2)
            };
            Ok((out, prf))
        }
        KTm::Mul(a, b) => {
            let (ar, pa) = reduce_non_semiring_atoms_impl(ctx, a, preserve_norm)?;
            let (br, pb) = reduce_non_semiring_atoms_impl(ctx, b, preserve_norm)?;
            let a_eq = ktm_eq_erased(a, &ar);
            let b_eq = ktm_eq_erased(b, &br);
            if a_eq && b_eq {
                return Ok((tm.clone(), KProof::EqI(tm.clone())));
            }
            let out = mk_n1_mul(ar.clone(), br.clone());
            let prf = if a_eq {
                prove_mul_cong_r(ctx, a, b, &br, pb)?
            } else if b_eq {
                prove_mul_cong_l(ctx, a, &ar, b, pa)?
            } else {
                let p1 = prove_mul_cong_l(ctx, a, &ar, b, pa)?;
                let p2 = prove_mul_cong_r(ctx, &ar, b, &br, pb)?;
                eq_trans(p1, p2)
            };
            Ok((out, prf))
        }
        _ => reduce_term_eq(ctx, tm, 32),
    }
}

fn reduce_non_semiring_atoms(ctx: &[Ty], tm: &KTm) -> Result<(KTm, KProof), String> {
    reduce_non_semiring_atoms_impl(ctx, tm, false)
}

fn reduce_n1_non_norm_atoms(ctx: &[Ty], tm: &KTm) -> Result<(KTm, KProof), String> {
    reduce_non_semiring_atoms_impl(ctx, tm, true)
}

fn abstract_semiring_tm(atoms: &[KTm], tm: &KTm) -> KTm {
    if match_n1_const(tm).is_some() {
        return tm.clone();
    }
    if let Some(p) = match_n1_succ(tm) {
        return ktm_succ(abstract_semiring_tm(atoms, p));
    }
    match tm {
        KTm::Add(a, b) => mk_n1_add(
            abstract_semiring_tm(atoms, a),
            abstract_semiring_tm(atoms, b),
        ),
        KTm::Mul(a, b) => mk_n1_mul(
            abstract_semiring_tm(atoms, a),
            abstract_semiring_tm(atoms, b),
        ),
        _ => KTm::Var(atom_index(atoms, tm)),
    }
}

fn prove_n1_semiring_eq_raw(ctx: &[Ty], lhs: &KTm, rhs: &KTm) -> Result<KProof, String> {
    let mut atoms = Vec::new();
    collect_n1_atoms(lhs, &mut atoms);
    collect_n1_atoms(rhs, &mut atoms);
    let lhs_abs = abstract_semiring_tm(&atoms, lhs);
    let rhs_abs = abstract_semiring_tm(&atoms, rhs);
    let k = atoms.len();
    let n1 = ty_n1();
    let var_atoms: Vec<KTm> = (0..k).map(KTm::Var).collect();
    let mut ext_ctx = Vec::with_capacity(k + ctx.len());
    for _ in 0..k {
        ext_ctx.push(n1.clone());
    }
    ext_ctx.extend_from_slice(ctx);
    let (p_l, pf_l) = normalize_to_poly(&ext_ctx, &var_atoms, &lhs_abs)?;
    let (p_r, pf_r) = normalize_to_poly(&ext_ctx, &var_atoms, &rhs_abs)?;
    if p_l != p_r {
        let names: Vec<String> = (0..ctx.len()).map(|i| format!("x{}", i)).collect();
        return Err(format!(
            "n1_ring: semiring normal forms differ (`{}` vs `{}`)",
            crate::surface::pretty::pretty_ktm(&names, &ktm_of_poly(&atoms, &p_l)),
            crate::surface::pretty::pretty_ktm(&names, &ktm_of_poly(&atoms, &p_r)),
        ));
    }
    let mut prf = eq_trans(pf_l, KProof::EqSym(Box::new(pf_r)));
    for _ in 0..k {
        prf = KProof::ForallI(n1.clone(), Box::new(prf));
    }
    for a in atoms.iter().rev() {
        prf = KProof::ForallE(Box::new(prf), a.clone());
    }
    Ok(prf)
}

pub(crate) fn prove_n1_ring_raw(ctx: &[Ty], lhs: &KTm, rhs: &KTm) -> Result<KProof, String> {
    let n1 = ty_n1();
    if infer_ktype(ctx, lhs).as_ref() != Some(&n1) || infer_ktype(ctx, rhs).as_ref() != Some(&n1) {
        return Err("prove_n1_ring requires both sides to have sort `N1`".to_string());
    }
    let (lhs_r, p_lr) = reduce_non_semiring_atoms(ctx, lhs)?;
    let (rhs_r, p_rr) = reduce_non_semiring_atoms(ctx, rhs)?;
    let p_core = prove_n1_semiring_eq_raw(ctx, &lhs_r, &rhs_r)?;
    let p1 = if ktm_eq_erased(lhs, &lhs_r) {
        p_core
    } else {
        eq_trans(p_lr, p_core)
    };
    if ktm_eq_erased(rhs, &rhs_r) {
        Ok(p1)
    } else {
        Ok(eq_trans(p1, KProof::EqSym(Box::new(p_rr))))
    }
}

/// Prove `lhs = rhs` in the `N1` commutative semiring (`0`, `succ`, `+`, `*`) modulo
/// definitional `reduce_term_eq` reductions on subterms.
pub fn prove_n1_ring(ctx: &[Ty], lhs: &KTm, rhs: &KTm) -> Result<KProof, String> {
    Ok(finalize_bootstrap_proof(prove_n1_ring_raw(ctx, lhs, rhs)?))
}

// ---------- Exact Rational Simplex (Bland's rule) & Linear Arithmetic Solver ----------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Rat {
    num: i128,
    den: i128,
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.saturating_abs();
    b = b.saturating_abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 {
        1
    } else {
        a
    }
}

fn lcm_i128(a: i128, b: i128) -> Result<i128, String> {
    if a == 0 || b == 0 {
        return Ok(1);
    }
    let g = gcd_i128(a, b);
    (a / g)
        .checked_mul(b)
        .map(|v| v.abs())
        .ok_or_else(|| "n1_linarith: LCM overflow".to_string())
}

impl Rat {
    fn zero() -> Self {
        Rat { num: 0, den: 1 }
    }

    fn one() -> Self {
        Rat { num: 1, den: 1 }
    }

    fn from_i128(n: i128) -> Self {
        Rat { num: n, den: 1 }
    }

    fn new(mut num: i128, mut den: i128) -> Result<Self, String> {
        if den == 0 {
            return Err("rational division by zero".to_string());
        }
        if den < 0 {
            num = num
                .checked_neg()
                .ok_or_else(|| "rational sign overflow".to_string())?;
            den = den
                .checked_neg()
                .ok_or_else(|| "rational denominator overflow".to_string())?;
        }
        if num == 0 {
            return Ok(Rat::zero());
        }
        let g = gcd_i128(num, den);
        Ok(Rat {
            num: num / g,
            den: den / g,
        })
    }

    fn add(self, o: Self) -> Result<Self, String> {
        let g = gcd_i128(self.den, o.den);
        let d1 = self.den / g;
        let d2 = o.den / g;
        let n = self
            .num
            .checked_mul(d2)
            .and_then(|x| o.num.checked_mul(d1).and_then(|y| x.checked_add(y)))
            .ok_or_else(|| "rational add overflow".to_string())?;
        let d = self
            .den
            .checked_mul(d2)
            .ok_or_else(|| "rational den overflow".to_string())?;
        Rat::new(n, d)
    }

    fn sub(self, o: Self) -> Result<Self, String> {
        let neg = o
            .num
            .checked_neg()
            .ok_or_else(|| "rational neg overflow".to_string())?;
        self.add(Rat {
            num: neg,
            den: o.den,
        })
    }

    fn mul(self, o: Self) -> Result<Self, String> {
        if self.num == 0 || o.num == 0 {
            return Ok(Rat::zero());
        }
        let g1 = gcd_i128(self.num, o.den);
        let g2 = gcd_i128(o.num, self.den);
        let n = (self.num / g1)
            .checked_mul(o.num / g2)
            .ok_or_else(|| "rational mul overflow".to_string())?;
        let d = (self.den / g2)
            .checked_mul(o.den / g1)
            .ok_or_else(|| "rational mul den overflow".to_string())?;
        Rat::new(n, d)
    }

    fn div(self, o: Self) -> Result<Self, String> {
        if o.num == 0 {
            return Err("rational division by zero".to_string());
        }
        self.mul(Rat::new(o.den, o.num)?)
    }

    fn is_pos(self) -> bool {
        self.num > 0
    }

    fn is_neg(self) -> bool {
        self.num < 0
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // Safe compare using sub when possible, fallback u128 cross-mult
        let a_neg = self.num < 0;
        let b_neg = other.num < 0;
        if a_neg != b_neg {
            return if a_neg {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            };
        }
        let abs_l = (self.num.unsigned_abs()) * (other.den.unsigned_abs());
        let abs_r = (other.num.unsigned_abs()) * (self.den.unsigned_abs());
        if a_neg {
            abs_r.cmp(&abs_l)
        } else {
            abs_l.cmp(&abs_r)
        }
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

struct FarkasSolution {
    scale: u64,
    weights: Vec<u64>,
    slacks: Vec<u64>,
    const_slack: u64,
}

/// Solve `sum_i lambda_i * constr[i] - r = target` with `lambda >= 0`, `r >= 0`.
fn solve_farkas_conic(
    num_vars: usize,
    constrs: &[Vec<i128>],
    target: &[i128],
) -> Result<Option<FarkasSolution>, String> {
    let num_rows = num_vars + 1;
    let m = constrs.len();
    // Columns: 0..m = lambda_i, m..m+num_rows = r_k, followed by artificial variables.
    let mut art_rows = Vec::new();
    for k in 0..num_rows {
        if target[k] > 0 {
            art_rows.push(k);
        }
    }
    let total_cols = m + num_rows + art_rows.len();
    let mut tab = vec![vec![Rat::zero(); total_cols]; num_rows];
    let mut rhs = vec![Rat::zero(); num_rows];
    let mut basis = vec![0usize; num_rows];

    let mut art_idx = 0usize;
    for k in 0..num_rows {
        if target[k] <= 0 {
            for i in 0..m {
                tab[k][i] = Rat::from_i128(-constrs[i][k]);
            }
            tab[k][m + k] = Rat::one();
            rhs[k] = Rat::from_i128(-target[k]);
            basis[k] = m + k;
        } else {
            for i in 0..m {
                tab[k][i] = Rat::from_i128(constrs[i][k]);
            }
            tab[k][m + k] = Rat::from_i128(-1);
            let acol = m + num_rows + art_idx;
            tab[k][acol] = Rat::one();
            rhs[k] = Rat::from_i128(target[k]);
            basis[k] = acol;
            art_idx += 1;
        }
    }

    let mut obj = vec![Rat::zero(); total_cols];
    let mut obj_val = Rat::zero();
    for &k in &art_rows {
        obj_val = obj_val.add(rhs[k])?;
        for j in 0..(m + num_rows) {
            obj[j] = obj[j].sub(tab[k][j])?;
        }
    }

    // Bland's Phase-I Simplex
    for _iter in 0..4096 {
        let enter_opt = obj.iter().position(|c| c.is_neg());
        let Some(enter) = enter_opt else {
            break;
        };
        let mut leave_opt: Option<(usize, Rat, usize)> = None;
        for i in 0..num_rows {
            if tab[i][enter].is_pos() {
                let ratio = rhs[i].div(tab[i][enter])?;
                let bvar = basis[i];
                let better = match leave_opt {
                    None => true,
                    Some((_, best_r, best_bv)) => ratio < best_r || (ratio == best_r && bvar < best_bv),
                };
                if better {
                    leave_opt = Some((i, ratio, bvar));
                }
            }
        }
        let Some((leave, _, _)) = leave_opt else {
            return Err("n1_linarith: unexpected unbounded Phase-I LP".to_string());
        };
        let piv = tab[leave][enter];
        for j in 0..total_cols {
            tab[leave][j] = tab[leave][j].div(piv)?;
        }
        rhs[leave] = rhs[leave].div(piv)?;
        for i in 0..num_rows {
            if i == leave {
                continue;
            }
            let f = tab[i][enter];
            if f.num != 0 {
                for j in 0..total_cols {
                    let sub = f.mul(tab[leave][j])?;
                    tab[i][j] = tab[i][j].sub(sub)?;
                }
                let sub_r = f.mul(rhs[leave])?;
                rhs[i] = rhs[i].sub(sub_r)?;
            }
        }
        let f_obj = obj[enter];
        if f_obj.num != 0 {
            for j in 0..total_cols {
                let sub = f_obj.mul(tab[leave][j])?;
                obj[j] = obj[j].sub(sub)?;
            }
            obj_val = obj_val.add(f_obj.mul(rhs[leave])?)?;
        }
        basis[leave] = enter;
    }

    if obj_val.is_pos() {
        return Ok(None);
    }

    let mut sol_r = vec![Rat::zero(); m + num_rows];
    for i in 0..num_rows {
        if basis[i] < m + num_rows {
            sol_r[basis[i]] = rhs[i];
        }
    }
    let mut denom_lcm = 1i128;
    for r in &sol_r {
        denom_lcm = lcm_i128(denom_lcm, r.den)?;
    }
    let scale = u64::try_from(denom_lcm).map_err(|_| "n1_linarith: scale overflow".to_string())?;
    let mut to_u64 = Vec::with_capacity(sol_r.len());
    for r in &sol_r {
        let num = r.num.max(0);
        let scaled = (num * (denom_lcm / r.den)) as i128;
        to_u64.push(u64::try_from(scaled).map_err(|_| "n1_linarith: multiplier overflow".to_string())?);
    }
    Ok(Some(FarkasSolution {
        scale,
        weights: to_u64[0..m].to_vec(),
        slacks: to_u64[m..m + num_vars].to_vec(),
        const_slack: to_u64[m + num_vars],
    }))
}

#[derive(Clone)]
struct LeConstraint {
    lhs: KTm,
    rhs: KTm,
    proof: KProof,
}

fn eq_to_sub_fwd(ctx: &[Ty], _a: &KTm, b: &KTm, p_eq: KProof) -> Result<KProof, String> {
    let n1 = ty_n1();
    let motive = KFm::Sub(n1.clone(), n1, KTm::Var(0), ktm_shift(b));
    Ok(KProof::EqE(
        motive,
        Box::new(KProof::EqSym(Box::new(p_eq))),
        Box::new(prove_sub_refl(ctx, b)?),
    ))
}

fn eq_to_sub_bwd(ctx: &[Ty], _a: &KTm, b: &KTm, p_eq: KProof) -> Result<KProof, String> {
    let n1 = ty_n1();
    let motive = KFm::Sub(n1.clone(), n1, ktm_shift(b), KTm::Var(0));
    Ok(KProof::EqE(
        motive,
        Box::new(KProof::EqSym(Box::new(p_eq))),
        Box::new(prove_sub_refl(ctx, b)?),
    ))
}

fn collect_norm_terms_in_ktm_at(tm: &KTm, depth: usize, out: &mut Vec<KTm>) {
    match tm {
        KTm::Norm(inner) => {
            if (0..depth).all(|v| !crate::kernel::uses_var(v, inner)) {
                let outer = if depth == 0 {
                    (**inner).clone()
                } else {
                    crate::kernel::ktm_ren(inner, &|i| i - depth)
                };
                if !out.iter().any(|x| ktm_eq_erased(x, &outer)) {
                    out.push(outer);
                }
            }
            collect_norm_terms_in_ktm_at(inner, depth, out);
        }
        KTm::Fst(x) | KTm::Snd(x) | KTm::Out(x) | KTm::In(_, x) | KTm::Absurd(_, x) => {
            collect_norm_terms_in_ktm_at(x, depth, out);
        }
        KTm::Inl(_, _, x) | KTm::Inr(_, _, x) => {
            collect_norm_terms_in_ktm_at(x, depth, out);
        }
        KTm::Pair(a, b) | KTm::Add(a, b) | KTm::Mul(a, b) => {
            collect_norm_terms_in_ktm_at(a, depth, out);
            collect_norm_terms_in_ktm_at(b, depth, out);
        }
        KTm::Case(s, l, r) => {
            collect_norm_terms_in_ktm_at(s, depth, out);
            collect_norm_terms_in_ktm_at(l, depth + 1, out);
            collect_norm_terms_in_ktm_at(r, depth + 1, out);
        }
        KTm::Map { arg, branches, .. } => {
            collect_norm_terms_in_ktm_at(arg, depth, out);
            for b in branches {
                collect_norm_terms_in_ktm_at(b, depth + 1, out);
            }
        }
        KTm::Iter {
            scrut, step, bound, ..
        } => {
            collect_norm_terms_in_ktm_at(scrut, depth, out);
            collect_norm_terms_in_ktm_at(step, depth + 1, out);
            collect_norm_terms_in_ktm_at(bound, depth, out);
        }
        KTm::Var(_) | KTm::Unit => {}
    }
}

fn collect_norm_terms_in_ktm(tm: &KTm, out: &mut Vec<KTm>) {
    collect_norm_terms_in_ktm_at(tm, 0, out);
}

fn push_le_unique(le_list: &mut Vec<LeConstraint>, c: LeConstraint) {
    if !le_list
        .iter()
        .any(|x| ktm_eq_erased(&x.lhs, &c.lhs) && ktm_eq_erased(&x.rhs, &c.rhs))
    {
        le_list.push(c);
    }
}

fn push_eq_constraints(
    ctx: &[Ty],
    a: KTm,
    b: KTm,
    p_eq: KProof,
    le_list: &mut Vec<LeConstraint>,
) -> Result<(), String> {
    let p_fwd = eq_to_sub_fwd(ctx, &a, &b, p_eq.clone())?;
    let p_bwd = eq_to_sub_bwd(ctx, &a, &b, p_eq)?;
    push_le_unique(
        le_list,
        LeConstraint {
            lhs: a.clone(),
            rhs: b.clone(),
            proof: p_fwd,
        },
    );
    push_le_unique(
        le_list,
        LeConstraint {
            lhs: b,
            rhs: a,
            proof: p_bwd,
        },
    );
    Ok(())
}

fn saturate_constraints(
    ctx: &[Ty],
    hyps: &[KFm],
    extra_roots: &[&KTm],
) -> Result<Vec<LeConstraint>, String> {
    let n1 = ty_n1();
    let mut le_list = Vec::new();
    let mut norm_queue = Vec::new();
    let mut seen_norms = Vec::new();

    for root in extra_roots {
        collect_norm_terms_in_ktm(root, &mut norm_queue);
    }

    let mut queue_hyps: Vec<(KFm, KProof)> = hyps
        .iter()
        .enumerate()
        .map(|(i, h)| (h.clone(), KProof::Hyp(i)))
        .collect();
    let mut idx = 0usize;
    while idx < queue_hyps.len() {
        let (hfm, hprf) = queue_hyps[idx].clone();
        idx += 1;
        match &hfm {
            KFm::And(a, b) => {
                queue_hyps.push(((**a).clone(), KProof::AndE1(Box::new(hprf.clone()))));
                queue_hyps.push(((**b).clone(), KProof::AndE2(Box::new(hprf))));
            }
            KFm::Sub(sig, tau, a, b) => {
                if *sig == n1 && *tau == n1 {
                    collect_norm_terms_in_ktm(a, &mut norm_queue);
                    collect_norm_terms_in_ktm(b, &mut norm_queue);
                    push_le_unique(
                        &mut le_list,
                        LeConstraint {
                            lhs: a.clone(),
                            rhs: b.clone(),
                            proof: hprf,
                        },
                    );
                    let (a_nf, pa_nf) = reduce_n1_non_norm_atoms(ctx, a)?;
                    if !ktm_eq_erased(a, &a_nf) {
                        collect_norm_terms_in_ktm(&a_nf, &mut norm_queue);
                        push_eq_constraints(ctx, a.clone(), a_nf, pa_nf, &mut le_list)?;
                    }
                    let (b_nf, pb_nf) = reduce_n1_non_norm_atoms(ctx, b)?;
                    if !ktm_eq_erased(b, &b_nf) {
                        collect_norm_terms_in_ktm(&b_nf, &mut norm_queue);
                        push_eq_constraints(ctx, b.clone(), b_nf, pb_nf, &mut le_list)?;
                    }
                } else {
                    let nx = KTm::Norm(Box::new(a.clone()));
                    let ny = KTm::Norm(Box::new(b.clone()));
                    collect_norm_terms_in_ktm(&nx, &mut norm_queue);
                    collect_norm_terms_in_ktm(&ny, &mut norm_queue);
                    push_le_unique(
                        &mut le_list,
                        LeConstraint {
                            lhs: nx,
                            rhs: ny,
                            proof: KProof::ImpE(
                                Box::new(KProof::Ax(KAxiom::S5NormMono(a.clone(), b.clone()))),
                                Box::new(hprf),
                            ),
                        },
                    );
                }
            }
            KFm::Eq(sig, a, b) if *sig == n1 => {
                collect_norm_terms_in_ktm(a, &mut norm_queue);
                collect_norm_terms_in_ktm(b, &mut norm_queue);
                push_eq_constraints(ctx, a.clone(), b.clone(), hprf, &mut le_list)?;
                let (a_nf, pa_nf) = reduce_n1_non_norm_atoms(ctx, a)?;
                if !ktm_eq_erased(a, &a_nf) {
                    collect_norm_terms_in_ktm(&a_nf, &mut norm_queue);
                    push_eq_constraints(ctx, a.clone(), a_nf, pa_nf, &mut le_list)?;
                }
                let (b_nf, pb_nf) = reduce_n1_non_norm_atoms(ctx, b)?;
                if !ktm_eq_erased(b, &b_nf) {
                    collect_norm_terms_in_ktm(&b_nf, &mut norm_queue);
                    push_eq_constraints(ctx, b.clone(), b_nf, pb_nf, &mut le_list)?;
                }
            }
            KFm::Eq(_, a, b) => {
                let na = KTm::Norm(Box::new(a.clone()));
                let nb = KTm::Norm(Box::new(b.clone()));
                if !matches!(a, KTm::Iter { .. }) {
                    collect_norm_terms_in_ktm(&na, &mut norm_queue);
                }
                if !matches!(b, KTm::Iter { .. }) {
                    collect_norm_terms_in_ktm(&nb, &mut norm_queue);
                }
                let p_neq = prove_cong(ctx, &KTm::Norm(Box::new(KTm::Var(0))), a, b, hprf)?;
                push_eq_constraints(ctx, na, nb, p_neq, &mut le_list)?;
            }
            _ => {}
        }
    }

    // Check strict inequalities (`a <= b /\ ~(a = b)`): `succ(a) <= b`
    for (i, h) in hyps.iter().enumerate() {
        if let KFm::And(sub, neg) = h {
            if let KFm::Sub(sig, tau, a, b) = sub.as_ref() {
                if *sig == n1 && *tau == n1 {
                    if let KFm::Imp(eq_f, bot) = neg.as_ref() {
                        if matches!(bot.as_ref(), KFm::Bot)
                            && matches!(eq_f.as_ref(), KFm::Eq(s, ea, eb) if *s == n1 && ktm_eq_erased(ea, a) && ktm_eq_erased(eb, b))
                        {
                            let (_, p_strict) = inst_lem_imp(
                                "n1_strict_lt_succ_le",
                                &[a.clone(), b.clone()],
                                KProof::Hyp(i),
                            )?;
                            push_le_unique(
                                &mut le_list,
                                LeConstraint {
                                    lhs: ktm_succ(a.clone()),
                                    rhs: b.clone(),
                                    proof: p_strict,
                                },
                            );
                        }
                    }
                }
            }
        }
    }

    let mut q_idx = 0usize;
    while q_idx < norm_queue.len() && seen_norms.len() < 128 {
        let inner = norm_queue[q_idx].clone();
        q_idx += 1;
        if seen_norms.iter().any(|x| ktm_eq_erased(x, &inner)) {
            continue;
        }
        seen_norms.push(inner.clone());

        if infer_ktype(ctx, &inner).as_ref() == Some(&n1) {
            let (inner_nf, p_nf) = reduce_n1_non_norm_atoms(ctx, &inner)?;
            if !ktm_eq_erased(&inner, &inner_nf) {
                let p_eq =
                    prove_cong(ctx, &KTm::Norm(Box::new(KTm::Var(0))), &inner, &inner_nf, p_nf)?;
                push_eq_constraints(
                    ctx,
                    KTm::Norm(Box::new(inner.clone())),
                    KTm::Norm(Box::new(inner_nf.clone())),
                    p_eq,
                    &mut le_list,
                )?;
            }
            collect_norm_terms_in_ktm(&inner_nf, &mut norm_queue);
            if let KTm::Fst(p) | KTm::Snd(p) = &inner_nf {
                norm_queue.push((**p).clone());
            }
            let (_, p_ne) = inst_lem("norm_n1_eq", &[inner_nf.clone()])?;
            let rhs = mk_n1_add(
                mk_n1_add(inner_nf.clone(), inner_nf.clone()),
                ktm_nat(3),
            );
            push_eq_constraints(
                ctx,
                KTm::Norm(Box::new(inner_nf)),
                rhs,
                p_ne,
                &mut le_list,
            )?;
            continue;
        }

        let (inner_nf, p_nf) = if matches!(inner, KTm::Iter { .. }) {
            (inner.clone(), KProof::EqI(inner.clone()))
        } else {
            reduce_term_eq(ctx, &inner, 32)?
        };
        if !ktm_eq_erased(&inner, &inner_nf) {
            let p_eq = prove_cong(ctx, &KTm::Norm(Box::new(KTm::Var(0))), &inner, &inner_nf, p_nf)?;
            push_eq_constraints(
                ctx,
                KTm::Norm(Box::new(inner.clone())),
                KTm::Norm(Box::new(inner_nf.clone())),
                p_eq,
                &mut le_list,
            )?;
            if !seen_norms.iter().any(|x| ktm_eq_erased(x, &inner_nf)) {
                norm_queue.push(inner_nf.clone());
            }
        }

        match &inner_nf {
            KTm::Unit => {
                push_eq_constraints(
                    ctx,
                    KTm::Norm(Box::new(inner_nf.clone())),
                    ktm_nat(1),
                    KProof::Ax(KAxiom::N2Unit),
                    &mut le_list,
                )?;
            }
            KTm::Pair(a, b) => {
                let p_n2 = KProof::Ax(KAxiom::N2Pair((**a).clone(), (**b).clone()));
                let rhs = ktm_succ(mk_n1_add(
                    KTm::Norm(Box::new((**a).clone())),
                    KTm::Norm(Box::new((**b).clone())),
                ));
                push_eq_constraints(
                    ctx,
                    KTm::Norm(Box::new(inner_nf.clone())),
                    rhs,
                    p_n2,
                    &mut le_list,
                )?;
                norm_queue.push((**a).clone());
                norm_queue.push((**b).clone());
            }
            KTm::Inl(_, s2, a) => {
                let p_n2 = KProof::Ax(KAxiom::N2Inl(s2.clone(), (**a).clone()));
                let rhs = ktm_succ(KTm::Norm(Box::new((**a).clone())));
                push_eq_constraints(
                    ctx,
                    KTm::Norm(Box::new(inner_nf.clone())),
                    rhs,
                    p_n2,
                    &mut le_list,
                )?;
                norm_queue.push((**a).clone());
            }
            KTm::Inr(s1, _, b) => {
                let p_n2 = KProof::Ax(KAxiom::N2Inr(s1.clone(), (**b).clone()));
                let rhs = ktm_succ(KTm::Norm(Box::new((**b).clone())));
                push_eq_constraints(
                    ctx,
                    KTm::Norm(Box::new(inner_nf.clone())),
                    rhs,
                    p_n2,
                    &mut le_list,
                )?;
                norm_queue.push((**b).clone());
            }
            KTm::In(f_body, z) => {
                let p_n2 = KProof::Ax(KAxiom::N2In(f_body.clone(), (**z).clone()));
                let rhs = ktm_succ(KTm::Norm(Box::new((**z).clone())));
                push_eq_constraints(
                    ctx,
                    KTm::Norm(Box::new(inner_nf.clone())),
                    rhs,
                    p_n2,
                    &mut le_list,
                )?;
                norm_queue.push((**z).clone());
            }
            KTm::Add(a, b) => {
                let (_, p_na) = inst_lem("norm_add_eq", &[(**a).clone(), (**b).clone()])?;
                let lhs = ktm_succ(ktm_succ(ktm_succ(KTm::Norm(Box::new(inner_nf.clone())))));
                let rhs = mk_n1_add(
                    KTm::Norm(Box::new((**a).clone())),
                    KTm::Norm(Box::new((**b).clone())),
                );
                push_eq_constraints(ctx, lhs, rhs, p_na, &mut le_list)?;
                norm_queue.push((**a).clone());
                norm_queue.push((**b).clone());
            }
            KTm::Fst(p) | KTm::Snd(p) => {
                norm_queue.push((**p).clone());
            }
            _ => {}
        }

        if let Some(ty_in) = infer_ktype(ctx, &inner_nf) {
            if ty_in == n1 {
                let (_, p_ne) = inst_lem("norm_n1_eq", &[inner_nf.clone()])?;
                let rhs = mk_n1_add(
                    mk_n1_add(inner_nf.clone(), inner_nf.clone()),
                    ktm_nat(3),
                );
                push_eq_constraints(
                    ctx,
                    KTm::Norm(Box::new(inner_nf.clone())),
                    rhs,
                    p_ne,
                    &mut le_list,
                )?;
            } else if is_mu_free(&ty_in) {
                if let Ok(Some((k, p_eq))) = prove_fixed_mu_free_norm_eq(ctx, &inner_nf, &ty_in) {
                    push_eq_constraints(
                        ctx,
                        KTm::Norm(Box::new(inner_nf.clone())),
                        ktm_nat(k),
                        p_eq,
                        &mut le_list,
                    )?;
                } else if let Ok((k, p_le)) = prove_mu_free_norm_le_k(ctx, &inner_nf, &ty_in) {
                    push_le_unique(
                        &mut le_list,
                        LeConstraint {
                            lhs: KTm::Norm(Box::new(inner_nf.clone())),
                            rhs: ktm_nat(k),
                            proof: p_le,
                        },
                    );
                }
            }
            if matches!(ty_in, Ty::Prod(_, _)) && !matches!(inner_nf, KTm::Pair(_, _)) {
                let fst_tm = KTm::Fst(Box::new(inner_nf.clone()));
                let snd_tm = KTm::Snd(Box::new(inner_nf.clone()));
                let pair_tm = KTm::Pair(Box::new(fst_tm.clone()), Box::new(snd_tm.clone()));
                let p_eta = KProof::Ax(KAxiom::D2Eta(inner_nf.clone()));
                let p_norm_eta = prove_cong(
                    ctx,
                    &KTm::Norm(Box::new(KTm::Var(0))),
                    &inner_nf,
                    &pair_tm,
                    p_eta,
                )?;
                let p_n2_pair = KProof::Ax(KAxiom::N2Pair(fst_tm.clone(), snd_tm.clone()));
                let p_eq = eq_trans(p_norm_eta, p_n2_pair);
                let rhs = ktm_succ(mk_n1_add(
                    KTm::Norm(Box::new(fst_tm)),
                    KTm::Norm(Box::new(snd_tm)),
                ));
                push_eq_constraints(
                    ctx,
                    KTm::Norm(Box::new(inner_nf.clone())),
                    rhs,
                    p_eq,
                    &mut le_list,
                )?;
            }
        }
    }

    Ok(le_list)
}

fn mul_poly_pure(p1: &Poly, p2: &Poly) -> Result<Poly, String> {
    let mut res = Poly::zero();
    for (m1, &c1) in &p1.0 {
        for (m2, &c2) in &p2.0 {
            let prod_c = c1
                .checked_mul(c2)
                .ok_or_else(|| "coefficient product overflow".to_string())?;
            let mut m = Vec::with_capacity(m1.len() + m2.len());
            m.extend_from_slice(m1);
            m.extend_from_slice(m2);
            m.sort_unstable();
            res.add_mon(m, prod_c)?;
        }
    }
    Ok(res)
}

fn eval_poly_pure(atoms: &[KTm], tm: &KTm) -> Result<Poly, String> {
    if let Some(c) = match_n1_const(tm) {
        return Ok(Poly::from_const(c));
    }
    if let Some(inner) = match_n1_succ(tm) {
        return Poly::from_const(1).add_poly(&eval_poly_pure(atoms, inner)?);
    }
    match tm {
        KTm::Add(a, b) => eval_poly_pure(atoms, a)?.add_poly(&eval_poly_pure(atoms, b)?),
        KTm::Mul(a, b) => mul_poly_pure(&eval_poly_pure(atoms, a)?, &eval_poly_pure(atoms, b)?),
        _ => Ok(Poly::from_term_entry(vec![atom_index(atoms, tm)], 1)),
    }
}

fn solve_le_with_constraints(
    ctx: &[Ty],
    le_list: &[LeConstraint],
    goal_lhs: &KTm,
    goal_rhs: &KTm,
) -> Result<Option<KProof>, String> {
    let mut atoms = Vec::new();
    collect_n1_atoms(goal_lhs, &mut atoms);
    collect_n1_atoms(goal_rhs, &mut atoms);
    for c in le_list {
        collect_n1_atoms(&c.lhs, &mut atoms);
        collect_n1_atoms(&c.rhs, &mut atoms);
    }

    let mut mono_set: BTreeSet<Vec<usize>> = BTreeSet::new();
    let collect_monos = |tm: &KTm, ms: &mut BTreeSet<Vec<usize>>| -> Result<Poly, String> {
        let p = eval_poly_pure(&atoms, tm)?;
        for mon in p.0.keys() {
            if !mon.is_empty() {
                ms.insert(mon.clone());
            }
        }
        Ok(p)
    };

    let pg_l = collect_monos(goal_lhs, &mut mono_set)?;
    let pg_r = collect_monos(goal_rhs, &mut mono_set)?;
    let mut c_polys = Vec::with_capacity(le_list.len());
    for c in le_list {
        let pl = collect_monos(&c.lhs, &mut mono_set)?;
        let pr = collect_monos(&c.rhs, &mut mono_set)?;
        c_polys.push((pl, pr));
    }

    let monos: Vec<Vec<usize>> = mono_set.into_iter().collect();
    let num_vars = monos.len();
    let poly_to_vec = |pl: &Poly, pr: &Poly| -> Result<Vec<i128>, String> {
        let mut row = vec![0i128; num_vars + 1];
        for (j, mon) in monos.iter().enumerate() {
            let l = i128::from(pl.0.get(mon).copied().unwrap_or(0));
            let r = i128::from(pr.0.get(mon).copied().unwrap_or(0));
            row[j] = l - r;
        }
        let empty: &[usize] = &[];
        let lc = i128::from(pl.0.get(empty).copied().unwrap_or(0));
        let rc = i128::from(pr.0.get(empty).copied().unwrap_or(0));
        row[num_vars] = lc - rc;
        Ok(row)
    };

    let mut constr_vecs = Vec::with_capacity(c_polys.len());
    for (pl, pr) in &c_polys {
        constr_vecs.push(poly_to_vec(pl, pr)?);
    }
    let target_vec = poly_to_vec(&pg_l, &pg_r)?;
    let Some(sol) = solve_farkas_conic(num_vars, &constr_vecs, &target_vec)? else {
        return Ok(None);
    };

    // Build Slack = sum_j R_j * mon_j + S_c
    let mut slack_parts = Vec::new();
    for (j, &rj) in sol.slacks.iter().enumerate() {
        if rj > 0 {
            let m_tm = ktm_of_monomial(&atoms, &monos[j]);
            if rj == 1 {
                slack_parts.push(m_tm);
            } else {
                slack_parts.push(mk_n1_mul(ktm_nat(rj as usize), m_tm));
            }
        }
    }
    if sol.const_slack > 0 {
        slack_parts.push(ktm_nat(sol.const_slack as usize));
    }
    let slack_tm = if slack_parts.is_empty() {
        ktm_zero_n1()
    } else {
        let mut acc = slack_parts[0].clone();
        for p in &slack_parts[1..] {
            acc = mk_n1_add(acc, p.clone());
        }
        acc
    };

    let scale_tm = ktm_nat(sol.scale as usize);
    let scaled_lhs = if sol.scale == 1 {
        goal_lhs.clone()
    } else {
        mk_n1_mul(scale_tm.clone(), goal_lhs.clone())
    };
    let scaled_rhs = if sol.scale == 1 {
        goal_rhs.clone()
    } else {
        mk_n1_mul(scale_tm.clone(), goal_rhs.clone())
    };

    // Combine active weighted constraints: sum_{w_i > 0} w_i A_i <= sum_{w_i > 0} w_i B_i
    let mut sum_a: Option<KTm> = None;
    let mut sum_b: Option<KTm> = None;
    let mut sum_prf: Option<KProof> = None;
    for (i, &wi) in sol.weights.iter().enumerate() {
        if wi == 0 {
            continue;
        }
        let w_tm = ktm_nat(wi as usize);
        let (a_i, b_i, prf_i) = if wi == 1 {
            (
                le_list[i].lhs.clone(),
                le_list[i].rhs.clone(),
                le_list[i].proof.clone(),
            )
        } else {
            let p_scaled = inst_lem_imp(
                "mul_le_mono_l",
                &[w_tm.clone(), le_list[i].lhs.clone(), le_list[i].rhs.clone()],
                le_list[i].proof.clone(),
            )?
            .1;
            (
                mk_n1_mul(w_tm.clone(), le_list[i].lhs.clone()),
                mk_n1_mul(w_tm, le_list[i].rhs.clone()),
                p_scaled,
            )
        };
        match (sum_a.take(), sum_b.take(), sum_prf.take()) {
            (None, None, None) => {
                sum_a = Some(a_i);
                sum_b = Some(b_i);
                sum_prf = Some(prf_i);
            }
            (Some(sa), Some(sb), Some(sp_acc)) => {
                let combined_prf = inst_lem_imp2(
                    "add_le_mono",
                    &[sa.clone(), sb.clone(), a_i.clone(), b_i.clone()],
                    sp_acc,
                    prf_i,
                )?
                .1;
                sum_a = Some(mk_n1_add(sa, a_i));
                sum_b = Some(mk_n1_add(sb, b_i));
                sum_prf = Some(combined_prf);
            }
            _ => unreachable!(),
        }
    }

    let p_scaled_le = if let (Some(sa), Some(sb), Some(p_sum_le)) = (sum_a, sum_b, sum_prf) {
        let lhs_base = mk_n1_add(sb.clone(), scaled_lhs.clone());
        let p_le_slack = inst_lem("le_add_r", &[lhs_base.clone(), slack_tm.clone()])?.1;
        let ring_lhs = mk_n1_add(lhs_base.clone(), slack_tm);
        let ring_rhs = mk_n1_add(sa.clone(), scaled_rhs.clone());
        let p_ring = prove_n1_semiring_eq_raw(ctx, &ring_lhs, &ring_rhs)?;
        let n1 = ty_n1();
        let p_base_le_sa_rhs = KProof::EqE(
            KFm::Sub(n1.clone(), n1, ktm_shift(&lhs_base), KTm::Var(0)),
            Box::new(p_ring),
            Box::new(p_le_slack),
        );
        let p_sa_rhs_le_sb_rhs = inst_lem_imp(
            "add_le_mono_r",
            &[scaled_rhs.clone(), sa.clone(), sb.clone()],
            p_sum_le,
        )?
        .1;
        let p_combined = prove_s5_trans_prf(
            lhs_base,
            mk_n1_add(sa, scaled_rhs.clone()),
            mk_n1_add(sb.clone(), scaled_rhs.clone()),
            p_base_le_sa_rhs,
            p_sa_rhs_le_sb_rhs,
        );
        inst_lem_imp(
            "add_le_cancel_l",
            &[sb, scaled_lhs.clone(), scaled_rhs.clone()],
            p_combined,
        )?
        .1
    } else {
        // scaled_lhs <= scaled_lhs + slack == scaled_rhs
        let p_le_slack = inst_lem("le_add_r", &[scaled_lhs.clone(), slack_tm.clone()])?.1;
        let ring_lhs = mk_n1_add(scaled_lhs.clone(), slack_tm);
        let p_ring = prove_n1_semiring_eq_raw(ctx, &ring_lhs, &scaled_rhs)?;
        let n1 = ty_n1();
        KProof::EqE(
            KFm::Sub(n1.clone(), n1, ktm_shift(&scaled_lhs), KTm::Var(0)),
            Box::new(p_ring),
            Box::new(p_le_slack),
        )
    };

    if sol.scale == 1 {
        Ok(Some(p_scaled_le))
    } else {
        let m_scale = ktm_nat((sol.scale - 1) as usize);
        Ok(Some(
            inst_lem_imp(
                "mul_pos_le_cancel_l",
                &[m_scale, goal_lhs.clone(), goal_rhs.clone()],
                p_scaled_le,
            )?
            .1,
        ))
    }
}

fn prove_bot_from_constraints(
    ctx: &[Ty],
    le_list: &[LeConstraint],
) -> Result<Option<KProof>, String> {
    if let Some(p_one_le_zero) =
        solve_le_with_constraints(ctx, le_list, &ktm_nat(1), &ktm_zero_n1())?
    {
        return Ok(Some(
            inst_lem_imp("succ_le_zero_bot", &[ktm_zero_n1()], p_one_le_zero)?.1,
        ));
    }
    Ok(None)
}

fn collect_case_scrutinees_at(
    ctx: &[Ty],
    tm: &KTm,
    bdepth: usize,
    out: &mut Vec<KTm>,
) {
    let ty_ctx_ok = |outer: &KTm| -> bool {
        if let Some(Ty::Sum(_, _)) = infer_ktype(ctx, outer) {
            !matches!(outer, KTm::Inl(_, _, _) | KTm::Inr(_, _, _))
        } else {
            false
        }
    };
    match tm {
        KTm::Case(s, l, r) => {
            if (0..bdepth).all(|v| !crate::kernel::uses_var(v, s)) {
                let outer = if bdepth == 0 {
                    (**s).clone()
                } else {
                    ktm_ren(s, &|i| i - bdepth)
                };
                if ty_ctx_ok(&outer) && !out.iter().any(|x| ktm_eq_erased(x, &outer)) {
                    out.push(outer);
                }
            }
            collect_case_scrutinees_at(ctx, s, bdepth, out);
            collect_case_scrutinees_at(ctx, l, bdepth + 1, out);
            collect_case_scrutinees_at(ctx, r, bdepth + 1, out);
        }
        KTm::Norm(x)
        | KTm::Fst(x)
        | KTm::Snd(x)
        | KTm::Out(x)
        | KTm::In(_, x)
        | KTm::Absurd(_, x)
        | KTm::Inl(_, _, x)
        | KTm::Inr(_, _, x) => {
            collect_case_scrutinees_at(ctx, x, bdepth, out);
        }
        KTm::Pair(a, b) | KTm::Add(a, b) | KTm::Mul(a, b) => {
            collect_case_scrutinees_at(ctx, a, bdepth, out);
            collect_case_scrutinees_at(ctx, b, bdepth, out);
        }
        KTm::Map { arg, branches, .. } => {
            collect_case_scrutinees_at(ctx, arg, bdepth, out);
            for b in branches {
                collect_case_scrutinees_at(ctx, b, bdepth + 1, out);
            }
        }
        KTm::Iter {
            scrut, step, bound, ..
        } => {
            collect_case_scrutinees_at(ctx, scrut, bdepth, out);
            collect_case_scrutinees_at(ctx, step, bdepth + 1, out);
            collect_case_scrutinees_at(ctx, bound, bdepth, out);
        }
        KTm::Var(_) | KTm::Unit => {}
    }
}

fn collect_case_scrutinees_in_fm(ctx: &[Ty], fm: &KFm, bdepth: usize, out: &mut Vec<KTm>) {
    match fm {
        KFm::Bot | KFm::Top => {}
        KFm::Eq(_, a, b) | KFm::Sub(_, _, a, b) => {
            collect_case_scrutinees_at(ctx, a, bdepth, out);
            collect_case_scrutinees_at(ctx, b, bdepth, out);
        }
        KFm::And(a, b) | KFm::Or(a, b) | KFm::Imp(a, b) => {
            collect_case_scrutinees_in_fm(ctx, a, bdepth, out);
            collect_case_scrutinees_in_fm(ctx, b, bdepth, out);
        }
        KFm::Forall(_, body) | KFm::Exists(_, body) => {
            collect_case_scrutinees_in_fm(ctx, body, bdepth + 1, out);
        }
    }
}

fn try_prove_by_case_split(
    ctx: &[Ty],
    hyps: &[KFm],
    goal: &KFm,
    depth: usize,
) -> Option<KProof> {
    if depth >= 3 {
        return None;
    }
    let mut candidates = Vec::new();
    collect_case_scrutinees_in_fm(ctx, goal, 0, &mut candidates);
    for h in hyps {
        collect_case_scrutinees_in_fm(ctx, h, 0, &mut candidates);
    }
    let hyps_shifted: Vec<KFm> = hyps.iter().map(kfm_shift).collect();

    for scrut in candidates.into_iter().take(4) {
        let Some(Ty::Sum(sig, tau)) = infer_ktype(ctx, &scrut) else {
            continue;
        };
        let occ_idxs: Vec<usize> = hyps
            .iter()
            .enumerate()
            .filter_map(|(i, h)| {
                if abstract_term_in_fm(h, &scrut, 0).1 > 0 {
                    Some(i)
                } else {
                    None
                }
            })
            .collect();
        let mut wrapped = goal.clone();
        for &i in occ_idxs.iter().rev() {
            wrapped = KFm::Imp(Box::new(hyps[i].clone()), Box::new(wrapped));
        }
        let (motive, count) = abstract_term_in_fm(&wrapped, &scrut, 0);
        if count == 0 {
            continue;
        }
        let motive_lifted = kfm_ren(&motive, &|i| up_ren(&|j| j + 1, i));

        let build_branch = |inj_var0: KTm, branch_ty: Ty| -> Option<KProof> {
            let mut branch_ctx = Vec::with_capacity(ctx.len() + 1);
            branch_ctx.push(branch_ty);
            branch_ctx.extend_from_slice(ctx);
            let exp = kfm_subst0(&inj_var0, &motive_lifted);
            let mut cur_fm = exp;
            let mut added = Vec::with_capacity(occ_idxs.len());
            for _ in 0..occ_idxs.len() {
                match cur_fm {
                    KFm::Imp(prem, rest) => {
                        added.push(*prem);
                        cur_fm = *rest;
                    }
                    _ => return None,
                }
            }
            let branch_hyps: Vec<KFm> = added
                .iter()
                .rev()
                .cloned()
                .chain(hyps_shifted.iter().cloned())
                .collect();
            let mut body_prf =
                prove_n1_linarith_raw_depth(&branch_ctx, &branch_hyps, &cur_fm, depth + 1).ok()?;
            for prem in added.iter().rev() {
                body_prf = KProof::ImpI(prem.clone(), Box::new(body_prf));
            }
            Some(body_prf)
        };

        let inl_v = KTm::Inl((*sig).clone(), (*tau).clone(), Box::new(KTm::Var(0)));
        let inr_v = KTm::Inr((*sig).clone(), (*tau).clone(), Box::new(KTm::Var(0)));
        let Some(left_branch) = build_branch(inl_v, *sig) else {
            continue;
        };
        let Some(right_branch) = build_branch(inr_v, *tau) else {
            continue;
        };
        let mut out = KProof::SumCases {
            scrut,
            motive,
            left_branch: Box::new(left_branch),
            right_branch: Box::new(right_branch),
        };
        for &hi in &occ_idxs {
            out = KProof::ImpE(Box::new(out), Box::new(KProof::Hyp(hi)));
        }
        return Some(out);
    }
    None
}

fn prove_n1_linarith_raw_depth(
    ctx: &[Ty],
    hyps: &[KFm],
    goal: &KFm,
    depth: usize,
) -> Result<KProof, String> {
    let n1 = ty_n1();
    match goal {
        KFm::Sub(sig, tau, lhs, rhs) if *sig == n1 && *tau == n1 => {
            let (lhs_nf, p_lhs_nf) = reduce_n1_non_norm_atoms(ctx, lhs)?;
            let (rhs_nf, p_rhs_nf) = reduce_n1_non_norm_atoms(ctx, rhs)?;
            let le_list = saturate_constraints(ctx, hyps, &[&lhs_nf, &rhs_nf])?;
            if let Some(p_nf) = solve_le_with_constraints(ctx, &le_list, &lhs_nf, &rhs_nf)? {
                let mut prf = p_nf;
                if !ktm_eq_erased(&rhs_nf, rhs) {
                    prf = KProof::EqE(
                        KFm::Sub(n1.clone(), n1.clone(), ktm_shift(&lhs_nf), KTm::Var(0)),
                        Box::new(KProof::EqSym(Box::new(p_rhs_nf))),
                        Box::new(prf),
                    );
                }
                if !ktm_eq_erased(&lhs_nf, lhs) {
                    prf = KProof::EqE(
                        KFm::Sub(n1.clone(), n1, KTm::Var(0), ktm_shift(rhs)),
                        Box::new(KProof::EqSym(Box::new(p_lhs_nf))),
                        Box::new(prf),
                    );
                }
                return Ok(prf);
            }
            if let Some(p_bot) = prove_bot_from_constraints(ctx, &le_list)? {
                return Ok(KProof::BotE(goal.clone(), Box::new(p_bot)));
            }
            if let Some(p_split) = try_prove_by_case_split(ctx, hyps, goal, depth) {
                return Ok(p_split);
            }
            let names: Vec<String> = (0..ctx.len()).map(|i| format!("x{}", i)).collect();
            Err(format!(
                "n1_linarith: could not prove `{}`",
                crate::surface::pretty::pretty_kfm(&names, goal)
            ))
        }
        KFm::Eq(sig, lhs, rhs) if *sig == n1 => {
            if let Ok(p_ring) = prove_n1_ring_raw(ctx, lhs, rhs) {
                return Ok(p_ring);
            }
            let (lhs_nf, p_lhs_nf) = reduce_n1_non_norm_atoms(ctx, lhs)?;
            let (rhs_nf, p_rhs_nf) = reduce_n1_non_norm_atoms(ctx, rhs)?;
            let lift_eq_nf = |p_nf_eq: KProof| -> KProof {
                let mut prf = p_nf_eq;
                if !ktm_eq_erased(lhs, &lhs_nf) {
                    prf = eq_trans(p_lhs_nf.clone(), prf);
                }
                if !ktm_eq_erased(&rhs_nf, rhs) {
                    prf = eq_trans(prf, KProof::EqSym(Box::new(p_rhs_nf.clone())));
                }
                prf
            };
            if let Ok(p_ring) = prove_n1_ring_raw(ctx, &lhs_nf, &rhs_nf) {
                return Ok(lift_eq_nf(p_ring));
            }
            let le_list = saturate_constraints(ctx, hyps, &[&lhs_nf, &rhs_nf])?;
            let p1 = solve_le_with_constraints(ctx, &le_list, &lhs_nf, &rhs_nf)?;
            let p2 = solve_le_with_constraints(ctx, &le_list, &rhs_nf, &lhs_nf)?;
            if let (Some(p1), Some(p2)) = (p1, p2) {
                let p_eq_nf = inst_lem_imp2(
                    "n1_le_antisym",
                    &[rhs_nf.clone(), lhs_nf.clone()],
                    p1,
                    p2,
                )?
                .1;
                return Ok(lift_eq_nf(p_eq_nf));
            }
            if let Some(p_bot) = prove_bot_from_constraints(ctx, &le_list)? {
                return Ok(KProof::BotE(goal.clone(), Box::new(p_bot)));
            }
            if let Some(p_split) = try_prove_by_case_split(ctx, hyps, goal, depth) {
                return Ok(p_split);
            }
            let names: Vec<String> = (0..ctx.len()).map(|i| format!("x{}", i)).collect();
            Err(format!(
                "n1_linarith: could not prove `{}`",
                crate::surface::pretty::pretty_kfm(&names, goal)
            ))
        }
        KFm::And(a, b) => {
            let pa = prove_n1_linarith_raw_depth(ctx, hyps, a, depth)?;
            let pb = prove_n1_linarith_raw_depth(ctx, hyps, b, depth)?;
            Ok(KProof::AndI(Box::new(pa), Box::new(pb)))
        }
        KFm::Imp(prem, concl) if matches!(concl.as_ref(), KFm::Bot) => {
            let mut ext_hyps = Vec::with_capacity(hyps.len() + 1);
            ext_hyps.push((**prem).clone());
            ext_hyps.extend_from_slice(hyps);
            let p_bot = prove_n1_linarith_raw_depth(ctx, &ext_hyps, &KFm::Bot, depth)?;
            Ok(KProof::ImpI((**prem).clone(), Box::new(p_bot)))
        }
        KFm::Bot => {
            let le_list = saturate_constraints(ctx, hyps, &[])?;
            if let Some(p_bot) = prove_bot_from_constraints(ctx, &le_list)? {
                return Ok(p_bot);
            }
            if let Some(p_split) = try_prove_by_case_split(ctx, hyps, goal, depth) {
                return Ok(p_split);
            }
            Err("n1_linarith: constraints appear consistent; cannot derive `bot`".to_string())
        }
        _ => {
            let le_list = saturate_constraints(ctx, hyps, &[])?;
            if let Some(p_bot) = prove_bot_from_constraints(ctx, &le_list)? {
                return Ok(KProof::BotE(goal.clone(), Box::new(p_bot)));
            }
            if let Some(p_split) = try_prove_by_case_split(ctx, hyps, goal, depth) {
                return Ok(p_split);
            }
            let names: Vec<String> = (0..ctx.len()).map(|i| format!("x{}", i)).collect();
            Err(format!(
                "n1_linarith: unsupported goal `{}` (and hypotheses are consistent)",
                crate::surface::pretty::pretty_kfm(&names, goal)
            ))
        }
    }
}

pub(crate) fn prove_n1_linarith_raw(ctx: &[Ty], hyps: &[KFm], goal: &KFm) -> Result<KProof, String> {
    prove_n1_linarith_raw_depth(ctx, hyps, goal, 0)
}

/// Proof-producing linear arithmetic decision procedure over `N1` ordering and norms.
/// Handles `<=`, `=`, `<` (conjunction `<=` /\ `!=`), `!=`, `bot`, `N1` norm linearity,
/// `S5_NormMono` lifting across non-`N1` `<=` hypotheses, and contradiction discharge.
pub fn prove_n1_linarith(ctx: &[Ty], hyps: &[KFm], goal: &KFm) -> Result<KProof, String> {
    Ok(finalize_bootstrap_proof(prove_n1_linarith_raw(ctx, hyps, goal)?))
}
