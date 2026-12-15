use std::collections::HashMap;
use std::process::Command;

use polly_prover::extract::{
    check_cproof_entry, eval_htm, eval_kpt_tree, extract_kpt_protocol, extract_module_code,
    extract_pi2_witness, translate_single_thm, ExtractionMode, HVal, Pi2ExtractionResult,
    TargetLang, VarId,
};
use polly_prover::kernel::{
    check_module, ktm_zero_n1, ty_n1, CheckedThm, Ctx, Footprint, KAxiom, KFm, KProof, KThmEntry,
    KTm, Mode,
};
use polly_prover::rocq_bridge::{
    default_rocq_theories_dir, export_module_to_rocq, verify_with_coqc,
};
use polly_prover::semantics::{eval_delta0_fm, nat_to_tally, tally_to_nat, Val};
use polly_prover::surface::parse_and_elaborate_polly;

fn with_extraction_stack<F, T>(f: F) -> T
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(f)
        .expect("spawn test thread with 64MB stack")
        .join()
        .expect("extraction test thread panicked")
}

fn find_thm_idx(checked: &[CheckedThm], name: &str) -> usize {
    checked
        .iter()
        .position(|t| t.name == name)
        .unwrap_or_else(|| panic!("missing theorem `{}`", name))
}

fn two_val(b: bool) -> Val {
    if b {
        Val::Inr(Box::new(Val::Unit))
    } else {
        Val::Inl(Box::new(Val::Unit))
    }
}

fn w2_val(bits: &[bool]) -> Val {
    let mut acc = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));
    for &b in bits.iter().rev() {
        acc = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(
            Box::new(two_val(b)),
            Box::new(acc),
        )))));
    }
    acc
}

fn eval_pi2_base(res: &Pi2ExtractionResult, args: &[Val]) -> Val {
    assert_eq!(res.params.len(), args.len());
    let mut env: HashMap<VarId, HVal> = HashMap::new();
    for ((var, _), arg) in res.params.iter().zip(args.iter()) {
        env.insert(var.clone(), HVal::Base(arg.clone()));
    }
    match eval_htm(&env, &res.body) {
        HVal::Base(v) => v,
        other => panic!(
            "expected base witness Val for `{}`, got {:?}",
            res.theorem_name, other
        ),
    }
}

#[test]
fn neg_trans_self_checks_all_examples() {
    with_extraction_stack(|| {
        let examples: &[(&str, &str)] = &[
            ("tally_arith", include_str!("../examples/tally_arith.polly")),
            (
                "inductive_and_ph",
                include_str!("../examples/inductive_and_ph.polly"),
            ),
            (
                "extraction_showcase",
                include_str!("../examples/extraction_showcase.polly"),
            ),
        ];
        for &(mod_label, src) in examples {
            let (_mod_name, _entries, checked) = parse_and_elaborate_polly(src)
                .unwrap_or_else(|e| panic!("failed to elaborate {}: {}", mod_label, e));
            let orig_env: Vec<(Ctx, KFm)> = checked
                .iter()
                .map(|t| (t.ctx.clone(), t.goal.clone()))
                .collect();

            for (idx, thm) in checked.iter().enumerate() {
                if thm.actual_footprint.mode == Mode::Intuitionistic {
                    let direct_entry = translate_single_thm(&checked, idx, false)
                        .unwrap_or_else(|e| {
                            panic!(
                                "direct CProof translation failed for `{}.{}`: {}",
                                mod_label, thm.name, e
                            )
                        });
                    check_cproof_entry(&orig_env, &direct_entry).unwrap_or_else(|e| {
                        panic!(
                            "direct CProof self-check failed for `{}.{}`: {}",
                            mod_label, thm.name, e
                        )
                    });
                }

                let neg_entry = translate_single_thm(&checked, idx, true).unwrap_or_else(|e| {
                    panic!(
                        "neg-trans CProof translation failed for `{}.{}`: {}",
                        mod_label, thm.name, e
                    )
                });
                check_cproof_entry(&orig_env, &neg_entry).unwrap_or_else(|e| {
                    panic!(
                        "neg-trans CProof self-check failed for `{}.{}`: {}",
                        mod_label, thm.name, e
                    )
                });
            }
        }
    });
}

#[test]
fn pi2_witnesses_satisfy_standard_model_matrix() {
    with_extraction_stack(|| {
        let src = include_str!("../examples/extraction_showcase.polly");
        let (_mod_name, _entries, checked) =
            parse_and_elaborate_polly(src).expect("extraction_showcase.polly must elaborate");

        // 1. Constructive muIPV theorems under both direct Dialectica and forced \neg\neg-translation.
        for force_nn in [false, true] {
            let bnot_idx = find_thm_idx(&checked, "bnot_inverse");
            let bnot_res = extract_pi2_witness(&checked, bnot_idx, force_nn)
                .expect("extract bnot_inverse");
            assert_eq!(bnot_res.used_neg_trans, force_nn);
            for b in [false, true] {
                let arg = two_val(b);
                let wit = eval_pi2_base(&bnot_res, std::slice::from_ref(&arg));
                assert_eq!(
                    eval_delta0_fm(&bnot_res.matrix_ctx, &[wit, arg], &bnot_res.matrix_fm),
                    Ok(true),
                    "bnot_inverse failed matrix check for b={} (force_nn={})",
                    b,
                    force_nn
                );
            }

            let pred_idx = find_thm_idx(&checked, "pred_decomp");
            let pred_res = extract_pi2_witness(&checked, pred_idx, force_nn)
                .expect("extract pred_decomp");
            assert_eq!(pred_res.used_neg_trans, force_nn);
            for n in 0..=8 {
                let arg = nat_to_tally(n);
                let wit = eval_pi2_base(&pred_res, std::slice::from_ref(&arg));
                assert_eq!(
                    eval_delta0_fm(&pred_res.matrix_ctx, &[wit, arg], &pred_res.matrix_fm),
                    Ok(true),
                    "pred_decomp failed matrix check for n={} (force_nn={})",
                    n,
                    force_nn
                );
            }

            let dbl_idx = find_thm_idx(&checked, "double_norm_witness");
            let dbl_res = extract_pi2_witness(&checked, dbl_idx, force_nn)
                .expect("extract double_norm_witness");
            assert_eq!(dbl_res.used_neg_trans, force_nn);
            for n in 0..=8 {
                let arg = nat_to_tally(n);
                let wit = eval_pi2_base(&dbl_res, std::slice::from_ref(&arg));
                assert_eq!(
                    tally_to_nat(&wit),
                    Some(2 * n),
                    "double_norm_witness returned wrong witness for n={} (force_nn={})",
                    n,
                    force_nn
                );
                assert_eq!(
                    eval_delta0_fm(&dbl_res.matrix_ctx, &[wit, arg], &dbl_res.matrix_fm),
                    Ok(true),
                    "double_norm_witness failed matrix check for n={} (force_nn={})",
                    n,
                    force_nn
                );
            }
        }

        // 2. Classical muPV & muS^1_2 theorems (always use \neg\neg-translation).
        let zflag_idx = find_thm_idx(&checked, "classical_zero_flag");
        let zflag_res = extract_pi2_witness(&checked, zflag_idx, false)
            .expect("extract classical_zero_flag");
        assert!(zflag_res.used_neg_trans);
        for n in 0..=6 {
            let arg = nat_to_tally(n);
            let wit = eval_pi2_base(&zflag_res, std::slice::from_ref(&arg));
            assert_eq!(
                eval_delta0_fm(&zflag_res.matrix_ctx, &[wit, arg], &zflag_res.matrix_fm),
                Ok(true),
                "classical_zero_flag failed matrix check for n={}",
                n
            );
        }

        let half_idx = find_thm_idx(&checked, "classical_s12_half_witness");
        let half_res = extract_pi2_witness(&checked, half_idx, false)
            .expect("extract classical_s12_half_witness");
        assert!(half_res.used_neg_trans);
        for n in 0..=8 {
            let arg = nat_to_tally(n);
            let wit = eval_pi2_base(&half_res, std::slice::from_ref(&arg));
            assert_eq!(
                tally_to_nat(&wit),
                Some(n / 2),
                "classical_s12_half_witness expected n/2={} for n={}",
                n / 2,
                n
            );
            assert_eq!(
                eval_delta0_fm(&half_res.matrix_ctx, &[wit, arg], &half_res.matrix_fm),
                Ok(true),
                "classical_s12_half_witness failed matrix check for n={}",
                n
            );
        }
    });
}

#[test]
fn kpt_drinker_w2_defeats_adversarial_teacher() {
    with_extraction_stack(|| {
        let src = include_str!("../examples/extraction_showcase.polly");
        let (_mod_name, _entries, checked) =
            parse_and_elaborate_polly(src).expect("extraction_showcase.polly must elaborate");
        let kpt_idx = find_thm_idx(&checked, "kpt_drinker_w2");
        let kpt = extract_kpt_protocol(&checked, kpt_idx).expect("extract kpt_drinker_w2");

        assert!(
            kpt.max_rounds >= 1 && kpt.max_rounds <= 2,
            "expected constant round bound 1 <= max_rounds <= 2, got {}",
            kpt.max_rounds
        );

        let inputs = vec![
            w2_val(&[]),
            w2_val(&[false]),
            w2_val(&[true]),
            w2_val(&[false, true]),
            w2_val(&[true, false, true]),
        ];

        // Adversarial Teacher returning a 5-bit `tt`-headed word on every query.
        let tt_word_5 = w2_val(&[true, false, true, false, true]);
        // Also test a worst-case adversarial Teacher returning a 5-bit `ff`-headed word.
        let ff_word_5 = w2_val(&[false, true, false, true, false]);

        for reply_word in [&tt_word_5, &ff_word_5] {
            for w_in in &inputs {
                let mut env: HashMap<VarId, HVal> = HashMap::new();
                assert_eq!(kpt.params.len(), 1);
                env.insert(kpt.params[0].0.clone(), HVal::Base(w_in.clone()));

                let query_count = std::cell::Cell::new(0usize);
                let teacher = |_cand: &Val| -> Val {
                    query_count.set(query_count.get() + 1);
                    reply_word.clone()
                };

                let y_final = eval_kpt_tree(&kpt.tree, &env, &teacher);
                let rounds = query_count.get();
                assert!(
                    rounds <= kpt.max_rounds,
                    "student used {} rounds > max_rounds {}",
                    rounds,
                    kpt.max_rounds
                );
                let z_final = reply_word.clone();
                assert_eq!(
                    eval_delta0_fm(
                        &kpt.matrix_ctx,
                        &[z_final, y_final.clone(), w_in.clone()],
                        &kpt.matrix_fm
                    ),
                    Ok(true),
                    "KPT final answer failed matrix against teacher={:?} on input={:?}",
                    reply_word,
                    w_in
                );
            }
        }
    });
}

#[test]
fn live_coqc_rustc_and_python3_roundtrip() {
    with_extraction_stack(|| {
        let src = include_str!("../examples/extraction_showcase.polly");
        let (mod_name, entries, checked) =
            parse_and_elaborate_polly(src).expect("extraction_showcase.polly must elaborate");

        // 1. Live Rocq `coqc` verification of Layer 1 certificate.
        let rocq_src =
            export_module_to_rocq(&mod_name, &entries).expect("Rocq export of extraction_showcase");
        let coqc_out = verify_with_coqc(&rocq_src, &default_rocq_theories_dir())
            .expect("coqc extraction_showcase");
        assert!(
            coqc_out.contains("Closed under the global context"),
            "expected axiom-free coqc output, got:\n{}",
            coqc_out
        );

        let pid = std::process::id();
        let tmp_dir = std::env::temp_dir().join(format!("polly_extract_test_{}", pid));
        std::fs::create_dir_all(&tmp_dir).expect("create temp test dir");

        // 2. Live `rustc --edition 2021 -D warnings` compilation + execution.
        let rust_code = extract_module_code(
            &mod_name,
            &checked,
            None,
            ExtractionMode::Auto,
            TargetLang::Rust,
            false,
        )
        .expect("extract Rust target");
        let rust_driver = format!(
            "{}\n\nfn main() {{\n\
             \tassert!(KPT_DRINKER_W2_MAX_ROUNDS >= 1 && KPT_DRINKER_W2_MAX_ROUNDS <= 2);\n\
             \tassert_eq!(tally_to_nat(&extract_pred_decomp(nat_to_tally(0))), Some(0));\n\
             \tassert_eq!(tally_to_nat(&extract_pred_decomp(nat_to_tally(5))), Some(4));\n\
             \tfor n in 0..=8usize {{\n\
             \t\tassert_eq!(tally_to_nat(&extract_double_norm_witness(nat_to_tally(n))), Some(2 * n));\n\
             \t\tassert_eq!(tally_to_nat(&extract_classical_s12_half_witness(nat_to_tally(n))), Some(n / 2));\n\
             \t}}\n\
             \tlet b0 = extract_bnot_inverse(bool_to_two(false));\n\
             \tassert_eq!(two_to_bool(&b0), Some(true));\n\
             \tlet b1 = extract_bnot_inverse(bool_to_two(true));\n\
             \tassert_eq!(two_to_bool(&b1), Some(false));\n\
             \tlet z0 = extract_classical_zero_flag(nat_to_tally(0));\n\
             \tlet z3 = extract_classical_zero_flag(nat_to_tally(3));\n\
             \tassert_ne!(two_to_bool(&z0), two_to_bool(&z3));\n\
             \tlet cnt = std::cell::Cell::new(0usize);\n\
             \tlet w_tt = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(Box::new(bool_to_two(true)), Box::new(Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))))))))));\n\
             \tlet w_ff = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(Box::new(bool_to_two(false)), Box::new(Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))))))))));\n\
             \tlet head_is_tt = |w: &Val| -> bool {{\n\
             \t\tmatch w {{\n\
             \t\t\tVal::Fold(f) => match f.as_ref() {{\n\
             \t\t\t\tVal::Inl(_) => false,\n\
             \t\t\t\tVal::Inr(p) => match p.as_ref() {{\n\
             \t\t\t\t\tVal::Pair(b, _) => two_to_bool(b) == Some(true),\n\
             \t\t\t\t\t_ => false,\n\
             \t\t\t\t}},\n\
             \t\t\t\t_ => false,\n\
             \t\t\t}},\n\
             \t\t\t_ => false,\n\
             \t\t}}\n\
             \t}};\n\
             \tlet teacher_cell = |_cand: &Val| -> Val {{ cnt.set(cnt.get() + 1); w_tt.clone() }};\n\
             \tlet ans1 = extract_kpt_drinker_w2_kpt(w_ff.clone(), &teacher_cell);\n\
             \tassert!(cnt.get() <= KPT_DRINKER_W2_MAX_ROUNDS);\n\
             \tassert!(head_is_tt(&ans1));\n\
             \tlet cnt2 = std::cell::Cell::new(0usize);\n\
             \tlet teacher_ff = |_cand: &Val| -> Val {{ cnt2.set(cnt2.get() + 1); w_ff.clone() }};\n\
             \tlet ans2 = extract_kpt_drinker_w2_kpt(w_tt, &teacher_ff);\n\
             \tassert!(cnt2.get() <= KPT_DRINKER_W2_MAX_ROUNDS);\n\
             \tassert!(!head_is_tt(&w_ff) || head_is_tt(&ans2));\n\
             \tprintln!(\"RUST_EXTRACT_OK\");\n\
             }}\n",
            rust_code
        );
        let rs_path = tmp_dir.join("showcase_driver.rs");
        let bin_path = tmp_dir.join("showcase_driver");
        std::fs::write(&rs_path, rust_driver).expect("write Rust driver");

        let rustc_out = Command::new("rustc")
            .args([
                "--edition",
                "2021",
                "-D",
                "warnings",
                rs_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
            ])
            .output()
            .expect("invoke rustc");
        assert!(
            rustc_out.status.success(),
            "rustc failed:\n{}",
            String::from_utf8_lossy(&rustc_out.stderr)
        );
        let run_rs = Command::new(&bin_path)
            .output()
            .expect("execute compiled Rust binary");
        assert!(
            run_rs.status.success(),
            "Rust extracted binary failed:\n{}",
            String::from_utf8_lossy(&run_rs.stderr)
        );
        assert!(String::from_utf8_lossy(&run_rs.stdout).contains("RUST_EXTRACT_OK"));

        // 3. Live `python3` compilation + execution.
        let py_code = extract_module_code(
            &mod_name,
            &checked,
            None,
            ExtractionMode::Auto,
            TargetLang::Python,
            false,
        )
        .expect("extract Python target");
        let py_driver = format!(
            "{}\n\nif __name__ == \"__main__\":\n\
             \tassert 1 <= KPT_DRINKER_W2_MAX_ROUNDS <= 2\n\
             \tassert tally_to_nat(extract_pred_decomp(nat_to_tally(0))) == 0\n\
             \tassert tally_to_nat(extract_pred_decomp(nat_to_tally(5))) == 4\n\
             \tfor n in range(9):\n\
             \t\tassert tally_to_nat(extract_double_norm_witness(nat_to_tally(n))) == 2 * n\n\
             \t\tassert tally_to_nat(extract_classical_s12_half_witness(nat_to_tally(n))) == n // 2\n\
             \tassert two_to_bool(extract_bnot_inverse(bool_to_two(False))) is True\n\
             \tassert two_to_bool(extract_bnot_inverse(bool_to_two(True))) is False\n\
             \tassert two_to_bool(extract_classical_zero_flag(nat_to_tally(0))) != two_to_bool(extract_classical_zero_flag(nat_to_tally(3)))\n\
             \tw_tt = (\"fold\", (\"inr\", (\"pair\", bool_to_two(True), (\"fold\", (\"inl\", (\"unit\",))))))\n\
             \tw_ff = (\"fold\", (\"inr\", (\"pair\", bool_to_two(False), (\"fold\", (\"inl\", (\"unit\",))))))\n\
             \tdef head_is_tt(w):\n\
             \t\treturn w[0] == \"fold\" and w[1][0] == \"inr\" and two_to_bool(w[1][1][1]) is True\n\
             \tcalls_tt = [0]\n\
             \tdef teacher_tt(cand):\n\
             \t\tcalls_tt[0] += 1\n\
             \t\treturn w_tt\n\
             \tans_tt = extract_kpt_drinker_w2_kpt(w_ff, teacher_tt)\n\
             \tassert calls_tt[0] <= KPT_DRINKER_W2_MAX_ROUNDS and head_is_tt(ans_tt)\n\
             \tcalls_ff = [0]\n\
             \tdef teacher_ff(cand):\n\
             \t\tcalls_ff[0] += 1\n\
             \t\treturn w_ff\n\
             \tans_ff = extract_kpt_drinker_w2_kpt(w_tt, teacher_ff)\n\
             \tassert calls_ff[0] <= KPT_DRINKER_W2_MAX_ROUNDS and ((not head_is_tt(w_ff)) or head_is_tt(ans_ff))\n\
             \tprint(\"PYTHON_EXTRACT_OK\")\n",
            py_code
        );
        let py_path = tmp_dir.join("showcase_driver.py");
        std::fs::write(&py_path, py_driver).expect("write Python driver");

        let run_py = Command::new("python3")
            .arg(py_path.to_str().unwrap())
            .output()
            .expect("run python3 extracted script");
        assert!(
            run_py.status.success(),
            "Python extracted script failed:\n{}",
            String::from_utf8_lossy(&run_py.stderr)
        );
        assert!(String::from_utf8_lossy(&run_py.stdout).contains("PYTHON_EXTRACT_OK"));

        let _ = std::fs::remove_dir_all(&tmp_dir);
    });
}

#[test]
fn adversarial_tier_and_goal_shape_rejections() {
    with_extraction_stack(|| {
        // 1. Both Si2Ind(2) (muS2(2)) and ISi2Ind(2) (muIS2(2)) exceed tier 1 and must be rejected.
        let src_tier2 = r#"
module tier2_mod

theorem [IS22] isi2_tier2 (n : N1) : (exists (x : N1 <=_norm n), forall (y : N1 <=_norm n), x = x) := by {
  n1_ind n {
    zero =>
      bexists 0 { refl } { intro y hby; refl }
  | succ k ih =>
      bexists succ(k) { refl } { intro y hby; refl }
  }
}

theorem [S22] si2_tier2 (n : N1) : (exists (x : N1 <=_norm n), forall (y : N1 <=_norm n), x = x) := by {
  by_lem (n = 0) {
    h0 =>
      bexists n { refl } { intro y hby; refl }
  | hneq =>
      bexists n { refl } { intro y hby; refl }
  }
}
"#;
        let (_m2, _e2, checked2) =
            parse_and_elaborate_polly(src_tier2).expect("tier-2 module must check in Layer 1");
        let idx_isi2_2 = find_thm_idx(&checked2, "isi2_tier2");
        assert!(extract_pi2_witness(&checked2, idx_isi2_2, false).is_err());
        assert!(extract_kpt_protocol(&checked2, idx_isi2_2).is_err());

        // Classical muS2(2) forcing classical mode via `by_lem` inside Sigma_2 `n1_ind`.
        let src_si2_2 = r#"
module si2_tier2_mod

theorem [S22] si2_explicit_tier2 (n : N1) : (exists (x : N1 <=_norm n), forall (y : N1 <=_norm n), x = x) := by {
  n1_ind n {
    zero =>
      by_lem (n = 0) {
        h0 => bexists 0 { refl } { intro y hby; refl }
      | hneq => bexists 0 { refl } { intro y hby; refl }
      }
  | succ k ih =>
      bexists succ(k) { refl } { intro y hby; refl }
  }
}
"#;
        let (_ms2, _es2, checked_si2_2) = parse_and_elaborate_polly(src_si2_2)
            .expect("explicit Si2(2) module must check in Layer 1");
        let idx_si2_2 = find_thm_idx(&checked_si2_2, "si2_explicit_tier2");
        assert_eq!(checked_si2_2[idx_si2_2].actual_footprint, Footprint::mu_si2(2));
        assert!(extract_pi2_witness(&checked_si2_2, idx_si2_2, false).is_err());
        assert!(extract_kpt_protocol(&checked_si2_2, idx_si2_2).is_err());

        // Direct Layer 1 certificates using KAxiom::ISi2Ind(2, ...) and KAxiom::Si2Ind(2, ...).
        let ex_eq_goal = KFm::Exists(
            ty_n1(),
            Box::new(KFm::Eq(ty_n1(), KTm::Var(0), KTm::Var(0))),
        );
        let trivial_ex = KProof::ExistsI(
            ty_n1(),
            KFm::Eq(ty_n1(), KTm::Var(0), KTm::Var(0)),
            ktm_zero_n1(),
            Box::new(KProof::EqI(ktm_zero_n1())),
        );
        let direct_entries = vec![
            KThmEntry {
                name: "direct_isi2_2".to_string(),
                ctx: vec![ty_n1()],
                goal: ex_eq_goal.clone(),
                max_footprint: Some(Footprint::mu_isi2(2)),
                proof: KProof::AndE2(Box::new(KProof::AndI(
                    Box::new(KProof::Ax(KAxiom::ISi2Ind(
                        2,
                        ty_n1(),
                        KTm::Var(0),
                        KFm::Top,
                    ))),
                    Box::new(trivial_ex.clone()),
                ))),
            },
            KThmEntry {
                name: "direct_si2_2".to_string(),
                ctx: vec![ty_n1()],
                goal: ex_eq_goal,
                max_footprint: Some(Footprint::mu_si2(2)),
                proof: KProof::AndE2(Box::new(KProof::AndI(
                    Box::new(KProof::Ax(KAxiom::Si2Ind(
                        2,
                        ty_n1(),
                        KTm::Var(0),
                        KFm::Top,
                    ))),
                    Box::new(trivial_ex),
                ))),
            },
        ];
        let direct_checked =
            check_module(&direct_entries).expect("direct tier-2 Layer 1 entries must check");
        assert_eq!(direct_checked[0].actual_footprint, Footprint::mu_isi2(2));
        assert_eq!(direct_checked[1].actual_footprint, Footprint::mu_si2(2));
        for d_idx in [0usize, 1usize] {
            let e_pi2 = extract_pi2_witness(&direct_checked, d_idx, false)
                .expect_err("tier-2 theorem must be rejected by Pi_2 extraction");
            assert!(e_pi2.contains("tier > 1"), "unexpected error: {}", e_pi2);
            let e_kpt = extract_kpt_protocol(&direct_checked, d_idx)
                .expect_err("tier-2 theorem must be rejected by KPT extraction");
            assert!(
                e_kpt.contains("Delta0") || e_kpt.contains("tier > 1"),
                "unexpected error: {}",
                e_kpt
            );
        }

        // 2. muIS2(1) and muS2(1) induction-tier theorems must be rejected by KPT protocol extraction.
        let src_showcase = include_str!("../examples/extraction_showcase.polly");
        let (_ms, entries_s, checked_s) =
            parse_and_elaborate_polly(src_showcase).expect("showcase must elaborate");
        let idx_muis2_1 = find_thm_idx(&checked_s, "double_norm_witness");
        let err_kpt_is12 = extract_kpt_protocol(&checked_s, idx_muis2_1)
            .expect_err("muIS2(1) must be rejected by KPT extraction");
        assert!(!err_kpt_is12.is_empty());

        let idx_mus2_1 = find_thm_idx(&checked_s, "classical_s12_half_witness");
        let err_kpt_s12 = extract_kpt_protocol(&checked_s, idx_mus2_1)
            .expect_err("muS2(1) must be rejected by KPT extraction");
        assert!(!err_kpt_s12.is_empty());

        // 3. Goal shape mismatches: Pi_1 and exists-forall rejected by `extract_pi2_witness`.
        let idx_pi1 = find_thm_idx(&checked_s, "n1_le_succ");
        let err_pi1 = extract_pi2_witness(&checked_s, idx_pi1, false)
            .expect_err("Pi_1 theorem must be rejected by Pi_2 witness extraction");
        assert!(err_pi1.contains("no existential witness"));

        let idx_kpt = find_thm_idx(&checked_s, "kpt_drinker_w2");
        let err_ex_fa = extract_pi2_witness(&checked_s, idx_kpt, false)
            .expect_err("exists-forall theorem must be rejected by Pi_2 witness extraction");
        assert!(err_ex_fa.contains("Delta^sub_0"));

        // 4. Tampered KProof rejected by Layer 1 `check_module`.
        let mut tampered = entries_s.clone();
        tampered[idx_kpt].proof = KProof::BotE(
            checked_s[idx_kpt].goal.clone(),
            Box::new(KProof::TopI),
        );
        check_module(&tampered).expect_err("tampered KProof must be rejected by check_module");
    });
}
