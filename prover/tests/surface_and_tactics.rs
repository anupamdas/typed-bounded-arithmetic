use polly_prover::format::{parse_module, print_module};
use polly_prover::kernel::{check_module, ty_n1, Footprint};
use polly_prover::rocq_bridge::{
    default_rocq_theories_dir, export_module_to_rocq, verify_with_coqc,
};
use polly_prover::semantics::{
    cost_poly, eval_cost, eval_ktm, eval_mpoly, size_poly, tally_to_nat, val_size,
};
use polly_prover::surface::{parse_and_elaborate_expr, parse_and_elaborate_polly};

fn with_large_stack<F, T>(f: F) -> T
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(f)
        .expect("spawn test thread with 16MB stack")
        .join()
        .expect("large-stack test thread panicked")
}

#[test]
fn elaborate_and_roundtrip_tally_arith() {
    with_large_stack(|| {
        let src = include_str!("../examples/tally_arith.polly");
        let (mod_name, entries, checked) =
            parse_and_elaborate_polly(src).expect("tally_arith.polly must elaborate and check");
        assert_eq!(mod_name, "tally_arith");
        assert_eq!(checked.len(), 7);
        for thm in &checked {
            assert_eq!(
                thm.actual_footprint,
                Footprint::mu_ipv(),
                "expected `{}` to stay inside muIPV, got {}",
                thm.name,
                thm.actual_footprint
            );
        }

        let sexpr = print_module(&mod_name, &entries);
        let (rt_name, rt_entries) =
            parse_module(&sexpr).expect("printed tally_arith sexpr must parse back");
        assert_eq!(rt_name, "tally_arith");
        let rt_checked = check_module(&rt_entries).expect("roundtripped tally_arith must check");
        assert_eq!(rt_checked.len(), checked.len());
        for (a, b) in checked.iter().zip(rt_checked.iter()) {
            assert_eq!(a.name, b.name);
            assert_eq!(a.actual_footprint, b.actual_footprint);
            assert_eq!(a.exported_footprint, b.exported_footprint);
        }

        let rocq_src =
            export_module_to_rocq(&mod_name, &entries).expect("Rocq export of tally_arith");
        let coqc_out =
            verify_with_coqc(&rocq_src, &default_rocq_theories_dir()).expect("coqc tally_arith");
        assert!(
            coqc_out.contains("Closed under the global context"),
            "expected axiom-free coqc verification, got:\n{}",
            coqc_out
        );
    });
}

#[test]
fn elaborate_and_roundtrip_inductive_and_ph() {
    with_large_stack(|| {
        let src = include_str!("../examples/inductive_and_ph.polly");
        let (mod_name, entries, checked) =
            parse_and_elaborate_polly(src).expect("inductive_and_ph.polly must elaborate and check");
        assert_eq!(mod_name, "inductive_and_ph");
        assert_eq!(checked.len(), 7);

        let fp_of = |name: &str| {
            checked
                .iter()
                .find(|t| t.name == name)
                .unwrap_or_else(|| panic!("missing theorem `{}`", name))
                .actual_footprint
        };
        assert_eq!(fp_of("bnot_involutive"), Footprint::mu_ipv());
        assert_eq!(fp_of("empty_mu_exfalso"), Footprint::mu_ipv());
        assert_eq!(fp_of("sub_refl_w2"), Footprint::mu_ipv());
        assert_eq!(fp_of("sub_ind_refl_n1"), Footprint::mu_ipv());
        assert_eq!(fp_of("map_id_w2"), Footprint::mu_ipv());
        assert_eq!(fp_of("sigma1_pos_self_witness"), Footprint::mu_isi2(1));
        assert_eq!(fp_of("classical_zero_or_nonzero"), Footprint::mu_pv());

        let sexpr = print_module(&mod_name, &entries);
        let (rt_name, rt_entries) =
            parse_module(&sexpr).expect("printed inductive_and_ph sexpr must parse back");
        assert_eq!(rt_name, "inductive_and_ph");
        let rt_checked =
            check_module(&rt_entries).expect("roundtripped inductive_and_ph must check");
        assert_eq!(rt_checked.len(), checked.len());

        let rocq_src =
            export_module_to_rocq(&mod_name, &entries).expect("Rocq export of inductive_and_ph");
        let coqc_out =
            verify_with_coqc(&rocq_src, &default_rocq_theories_dir()).expect("coqc inductive_and_ph");
        assert!(
            coqc_out.contains("Closed under the global context"),
            "expected axiom-free coqc verification, got:\n{}",
            coqc_out
        );
    });
}

#[test]
fn surface_expr_eval_and_cobham_bounds() {
    let (tm1, ty1) = parse_and_elaborate_expr(&[], "(2 + 3) * 4")
        .expect("arithmetic surface expression must elaborate");
    assert_eq!(ty1, ty_n1());
    let val1 = eval_ktm(&[], &tm1);
    assert_eq!(tally_to_nat(&val1), Some(20));
    let sp1 = size_poly(&tm1);
    let cp1 = cost_poly(&tm1);
    assert!(val_size(&val1) <= eval_mpoly(&[], &sp1));
    assert!(eval_cost(&[], &tm1) <= eval_mpoly(&[], &cp1));

    let (tm2, ty2) = parse_and_elaborate_expr(&[], "|cons(tt, cons(ff, nil[Two]))|")
        .expect("norm over W2 list surface expression must elaborate");
    assert_eq!(ty2, ty_n1());
    let val2 = eval_ktm(&[], &tm2);
    let sp2 = size_poly(&tm2);
    let cp2 = cost_poly(&tm2);
    assert!(val_size(&val2) >= 1);
    assert!(val_size(&val2) <= eval_mpoly(&[], &sp2));
    assert!(eval_cost(&[], &tm2) <= eval_mpoly(&[], &cp2));
}

#[test]
fn reject_surface_and_tactic_errors() {
    // 1. Unbound variable reports a non-zero source Span.
    let err_unbound = parse_and_elaborate_polly(
        r#"
module bad_unbound
theorem [IPV] t (n : N1) : n = m := by { refl }
"#,
    )
    .expect_err("unbound variable `m` must be rejected");
    assert!(err_unbound.span.line >= 3);
    assert!(err_unbound.span.col >= 1);

    // 2. Type mismatch in term/equality is rejected.
    let err_ty = parse_and_elaborate_polly(
        r#"
module bad_ty
theorem [IPV] t (n : N1) : n = tt := by { refl }
"#,
    )
    .expect_err("comparing N1 and Two must fail sort inference");
    assert!(err_ty.span.line >= 3);

    // 3. `rw` when pattern does not occur in goal is rejected.
    let err_rw = parse_and_elaborate_polly(
        r#"
module bad_rw
theorem [IPV] t (n : N1) : n = n := by {
  have h : 0 + 0 = 0 := by { simp_eq }
  rw h
  refl
}
"#,
    )
    .expect_err("`rw` with absent LHS must be rejected");
    assert!(
        err_rw.message.contains("does not occur"),
        "unexpected error for absent `rw`: {}",
        err_rw
    );

    // 4. `by_lem` inside a theorem with `[muIPV]` budget is rejected.
    let err_lem = parse_and_elaborate_polly(
        r#"
module bad_lem
theorem [IPV] t (n : N1) : n = 0 \/ n != 0 := by {
  by_lem (n = 0) {
    h0 => left; exact h0
  | hneq => right; exact hneq
  }
}
"#,
    )
    .expect_err("classical LEM under muIPV budget must be rejected");
    assert!(err_lem.message.contains("footprint") || err_lem.message.contains("budget"));

    // 5. `n1_ind` on an unbounded existential over W2 is rejected even under [muS2(1)].
    let err_unbounded = parse_and_elaborate_polly(
        r#"
module bad_unbounded
theorem [S12] t (n : N1) : exists (w : W2), n = n := by {
  n1_ind n {
    zero => exists nil[Two]; refl
  | succ k ih => exists nil[Two]; refl
  }
}
"#,
    )
    .expect_err("induction on unbounded W2 existential must be rejected");
    assert!(
        err_unbounded.message.contains("induction")
            || err_unbounded.message.contains("Sigma")
            || err_unbounded.message.contains("Delta")
            || err_unbounded.message.contains("budget")
            || err_unbounded.message.contains("footprint"),
        "unexpected error for unbounded existential induction: {}",
        err_unbounded
    );

    // 6. Non-positive implication inside `n1_ind` under `[muIS2(1)]` budget is rejected.
    let err_nonpos = parse_and_elaborate_polly(
        r#"
module bad_nonpos
theorem [IS12] t (n : N1) : ((exists (m : N1 <=_norm n), m = 0) -> 0 = 0) := by {
  n1_ind n {
    zero => intro h; refl
  | succ k ih => intro h; refl
  }
}
"#,
    )
    .expect_err("non-positive implication under muIS2(1) must be rejected");
    assert!(
        err_nonpos.message.contains("Sigma")
            || err_nonpos.message.contains("positive")
            || err_nonpos.message.contains("budget")
            || err_nonpos.message.contains("classical"),
        "unexpected error for non-positive muIS2 induction: {}",
        err_nonpos
    );
}

#[test]
fn prefix_theory_tags_and_s2_hierarchy() {
    use polly_prover::surface::{inspect_polly_str, STheoryBudget};

    with_large_stack(|| {
        // 1. Positive suite: [IPV], [PV], lemma [IS12], [S12], [IS22], [S22], [IS2], [S2], omitted tag.
        let ok_src = r#"
module theory_syntax_suite

theorem [IPV] t_ipv (n : N1) : n = n := by { refl }

theorem [PV] t_pv (n : N1) : n = 0 \/ n != 0 := by {
  by_lem (n = 0) {
    h0 => left; exact h0
  | hnz => right; exact hnz
  }
}

lemma [IS12] l_is12 (n : N1) : exists (m : N1 <=_norm n), m = n := by {
  n1_ind n {
    zero => bexists 0 { refl } { refl }
  | succ k ih => bexists succ(k) { refl } { refl }
  }
}

theorem [S12] t_s12 (n : N1) : exists (m : N1 <=_norm n), m = n := by {
  exact l_is12(n)
}

theorem [IS22] t_is22 (n : N1) : exists (x : N1 <=_norm n), forall (y : N1 <=_norm n), x = x := by {
  n1_ind n {
    zero => bexists 0 { refl } { intro y hy; refl }
  | succ k ih => bexists succ(k) { refl } { intro y hy; refl }
  }
}

theorem [S22] t_s22 (n : N1) : ((exists (m : N1 <=_norm n), m = 0) -> 0 = 0) := by {
  sub_ind n { (x, hbx, ih) => intro h; refl }
}

theorem [IS2] t_is2_uses_tier1_and_tier2 (n : N1) :
    (exists (x : N1 <=_norm n), forall (y : N1 <=_norm n), x = x) := by {
  n1_ind n {
    zero =>
      have h1 : exists (m : N1 <=_norm 0), m = 0 := by { exact l_is12(0) }
      bexists 0 { refl } { intro y hy; refl }
  | succ k ih =>
      bexists succ(k) { refl } { intro y hy; refl }
  }
}

theorem [S2] t_s2_classical_tier2 (n : N1) :
    ((exists (m : N1 <=_norm n), m = 0) -> 0 = 0) := by {
  sub_ind n { (x, hbx, ih) =>
    by_lem (x = 0) {
      h0 => intro h; refl
    | hnz => intro h; refl
    }
  }
}

theorem t_inferred (n : N1) : n = n := by { refl }
"#;

        let report = inspect_polly_str("<theory_syntax_suite>", ok_src, &[]);
        assert!(
            report.errors.is_empty(),
            "unexpected inspection errors: {:#?}",
            report.errors
        );
        let find_thm = |nm: &str| {
            report
                .theorems
                .iter()
                .find(|t| t.name == nm)
                .unwrap_or_else(|| panic!("missing theorem `{}`", nm))
        };
        assert_eq!(find_thm("t_ipv").exported_theory, STheoryBudget::ipv());
        assert_eq!(find_thm("t_pv").exported_theory, STheoryBudget::pv());
        assert_eq!(find_thm("l_is12").exported_theory, STheoryBudget::isi2(1));
        assert_eq!(find_thm("t_s12").exported_theory, STheoryBudget::si2(1));
        assert_eq!(find_thm("t_is22").exported_theory, STheoryBudget::isi2(2));
        assert_eq!(find_thm("t_s22").exported_theory, STheoryBudget::si2(2));
        assert_eq!(find_thm("t_is2_uses_tier1_and_tier2").exported_theory, STheoryBudget::IS2);
        assert_eq!(
            find_thm("t_is2_uses_tier1_and_tier2").actual_footprint,
            Some(Footprint::mu_isi2(2))
        );
        assert_eq!(find_thm("t_s2_classical_tier2").exported_theory, STheoryBudget::S2);
        assert_eq!(
            find_thm("t_s2_classical_tier2").actual_footprint,
            Some(Footprint::mu_si2(2))
        );
        assert_eq!(find_thm("t_inferred").declared_theory, None);
        assert_eq!(find_thm("t_inferred").exported_theory, STheoryBudget::ipv());

        let (_, _, checked) =
            parse_and_elaborate_polly(ok_src).expect("positive theory suite must check");
        assert_eq!(checked.len(), 9);

        // 2. [IS2] must reject classical `by_lem` and calls to `[PV]` or `[S2]` lemmas.
        let is2_lem_err = parse_and_elaborate_polly(
            r#"
module bad_is2_lem
theorem [IS2] bad (n : N1) : n = 0 \/ n != 0 := by {
  by_lem (n = 0) {
    h0 => left; exact h0
  | hnz => right; exact hnz
  }
}
"#,
        )
        .expect_err("[IS2] must reject classical by_lem");
        assert!(is2_lem_err.message.contains("budget") || is2_lem_err.message.contains("PV"));

        let is2_calls_pv = parse_and_elaborate_polly(
            r#"
module bad_is2_calls_pv
lemma [PV] cl (n : N1) : n = 0 \/ n != 0 := by {
  by_lem (n = 0) { h0 => left; exact h0 | hnz => right; exact hnz }
}
theorem [IS2] bad (n : N1) : n = 0 \/ n != 0 := by { exact cl(n) }
"#,
        )
        .expect_err("[IS2] must reject calling a [PV] lemma");
        assert!(is2_calls_pv.message.contains("budget"));

        let is2_calls_s2 = parse_and_elaborate_polly(
            r#"
module bad_is2_calls_s2
lemma [S2] cs2 : 0 = 0 := by { refl }
theorem [IS2] bad : 0 = 0 := by { exact cs2 }
"#,
        )
        .expect_err("[IS2] must reject calling an [S2] lemma");
        assert!(is2_calls_s2.message.contains("budget"));

        // 3. Finite-tier budgets must reject calling union-tier `[S2]` or `[IS2]` lemmas.
        for bad_caller in [
            "module b1\nlemma [S2] ls2 : 0 = 0 := by { refl }\ntheorem [S12] t : 0 = 0 := by { exact ls2 }\n",
            "module b2\nlemma [S2] ls2 : 0 = 0 := by { refl }\ntheorem [PV] t : 0 = 0 := by { exact ls2 }\n",
            "module b3\nlemma [IS2] lis2 : 0 = 0 := by { refl }\ntheorem [IS12] t : 0 = 0 := by { exact lis2 }\n",
            "module b4\nlemma [IS2] lis2 : 0 = 0 := by { refl }\ntheorem [IPV] t : 0 = 0 := by { exact lis2 }\n",
        ] {
            let err = parse_and_elaborate_polly(bad_caller)
                .expect_err("finite tier must reject calling union [S2]/[IS2] lemma");
            assert!(
                err.message.contains("budget") || err.message.contains("S2") || err.message.contains("IS2"),
                "unexpected union-leak error: {}",
                err
            );
        }

        // 4. Reject trailing theory tag placement `theorem t : 0 = 0 [IPV] := ...`.
        let err_trailing = parse_and_elaborate_polly(
            "module bad_trail\ntheorem t : 0 = 0 [IPV] := by { refl }\n",
        )
        .expect_err("trailing [IPV] after goal must be rejected");
        assert!(
            err_trailing.message.contains("immediately after `theorem` or `lemma`"),
            "unexpected trailing tag error: {}",
            err_trailing
        );

        // 5. Reject deprecated parenthesized forms `[S2(1)]`, `[IS2(1)]`, `[muS2(1)]`.
        for (src, needle) in [
            ("module bad_p1\ntheorem [S2(1)] t : 0 = 0 := by { refl }\n", "[S12]"),
            ("module bad_p2\ntheorem [IS2(1)] t : 0 = 0 := by { refl }\n", "[IS12]"),
            ("module bad_p3\ntheorem [muS2(1)] t : 0 = 0 := by { refl }\n", "[S12]"),
        ] {
            let err = parse_and_elaborate_polly(src)
                .expect_err("parenthesized S2(1)/IS2(1) must be rejected");
            assert!(
                err.message.contains(needle),
                "expected guidance mentioning `{}`, got: {}",
                needle,
                err
            );
        }
    });
}

