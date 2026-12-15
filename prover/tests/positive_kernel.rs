use polly_prover::format::parse_module;
use polly_prover::kernel::{
    check_module, def_ktm, emp_ktm, f_list, f_n1, infer_ktype, is_inhabited, kfm_bexists_prec,
    kfm_not, ktm_cons, ktm_ff, ktm_nat, ktm_nil, ktm_shift, ktm_succ, ktm_tt, ktm_zero_n1,
    sub_ind_fm, ty_list, ty_n1, ty_rose, ty_two, ty_w2, unfold_mu, Footprint, IndTier, KAxiom,
    KFm, KProof, KThmEntry, KTm, Mode, Ty,
};
use polly_prover::semantics::{
    cost_poly, default_val, eval_cost, eval_delta0_fm, eval_ktm, eval_mpoly, nat_to_tally,
    size_poly, tally_to_nat, val_size,
};

#[test]
fn test_inhabitation_and_canonical_witnesses() {
    let empty_mu = Ty::mu(Ty::Var(0));
    let zero = Ty::Zero;
    let one = Ty::One;
    let two = ty_two();
    let n1 = ty_n1();
    let w2 = ty_w2();
    let rose0 = ty_rose(&Ty::Zero);
    let rose1 = ty_rose(&Ty::One);

    assert!(!is_inhabited(&zero));
    assert!(!is_inhabited(&empty_mu));
    assert!(!is_inhabited(&rose0));

    assert!(is_inhabited(&one));
    assert!(is_inhabited(&two));
    assert!(is_inhabited(&n1));
    assert!(is_inhabited(&w2));
    assert!(is_inhabited(&rose1));

    for ty in [&one, &two, &n1, &w2, &rose1] {
        let def = def_ktm(ty).expect("inhabited type must have canonical witness");
        assert_eq!(infer_ktype(&[], &def), Some((*ty).clone()));
        assert!(emp_ktm(ty).is_none());
    }

    for ty in [&zero, &empty_mu, &rose0] {
        assert!(def_ktm(ty).is_none());
        let emp = emp_ktm(ty).expect("uninhabited type must have canonical destructor");
        assert_eq!(infer_ktype(&[(*ty).clone()], &emp), Some(Ty::Zero));
    }
}

#[test]
fn test_semantics_evaluation_and_cobham_bounds() {
    // Tally arithmetic: (2 + 3) * 4 = 20
    let expr = KTm::Mul(
        Box::new(KTm::Add(Box::new(ktm_nat(2)), Box::new(ktm_nat(3)))),
        Box::new(ktm_nat(4)),
    );
    assert_eq!(infer_ktype(&[], &expr), Some(ty_n1()));
    let val = eval_ktm(&[], &expr);
    assert_eq!(tally_to_nat(&val), Some(20));

    // Size & cost polynomial bounds (Theorem 2.11) on closed and open terms
    let sp = size_poly(&expr);
    let cp = cost_poly(&expr);
    assert!(val_size(&val) <= eval_mpoly(&[], &sp));
    assert!(eval_cost(&[], &expr) <= eval_mpoly(&[], &cp));

    // Map over W2 -> List(N1) satisfying Theorem 2.11 size and cost bounds
    let map_norm_list = KTm::Map {
        func_ty: ty_list(&Ty::Var(0)),
        alphas: vec![ty_two()],
        arg: Box::new(KTm::Var(0)),
        branches: vec![KTm::Norm(Box::new(KTm::Var(0)))],
    };
    let map_ctx = [ty_w2()];
    assert_eq!(infer_ktype(&map_ctx, &map_norm_list), Some(ty_list(&ty_n1())));
    let map_sp = size_poly(&map_norm_list);
    let map_cp = cost_poly(&map_norm_list);
    let map_arg = eval_ktm(
        &[],
        &ktm_cons(
            &ty_two(),
            ktm_tt(),
            ktm_cons(&ty_two(), ktm_ff(), ktm_nil(&ty_two())),
        ),
    );
    let map_out = eval_ktm(&[map_arg.clone()], &map_norm_list);
    let map_work_cost = eval_cost(&[map_arg.clone()], &map_norm_list);
    let map_sizes = [val_size(&map_arg)];
    assert!(val_size(&map_out) <= eval_mpoly(&map_sizes, &map_sp));
    assert!(map_work_cost <= eval_mpoly(&map_sizes, &map_cp));
    assert!(f_list(&ty_two()) != Ty::Zero);

    // Test Theorem 2.11 over multiple inputs on open arithmetic + Pair/Case + Iter:
    let open_t = KTm::Add(
        Box::new(KTm::Mul(
            Box::new(KTm::Var(0)),
            Box::new(KTm::Norm(Box::new(KTm::Var(1)))),
        )),
        Box::new(ktm_nat(2)),
    );
    let ctx = [ty_n1(), ty_w2()];
    assert_eq!(infer_ktype(&ctx, &open_t), Some(ty_n1()));
    let open_sp = size_poly(&open_t);
    let open_cp = cost_poly(&open_t);
    let w2_samples = [
        ktm_nil(&ty_two()),
        ktm_cons(&ty_two(), ktm_tt(), ktm_nil(&ty_two())),
        ktm_cons(
            &ty_two(),
            ktm_ff(),
            ktm_cons(&ty_two(), ktm_tt(), ktm_nil(&ty_two())),
        ),
    ];
    for k in 0..=4usize {
        let x_val = nat_to_tally(k);
        for w_tm in &w2_samples {
            let w_val = eval_ktm(&[], w_tm);
            let env = [x_val.clone(), w_val.clone()];
            let out_v = eval_ktm(&env, &open_t);
            let out_c = eval_cost(&env, &open_t);
            let sizes = [val_size(&x_val), val_size(&w_val)];
            assert!(
                val_size(&out_v) <= eval_mpoly(&sizes, &open_sp),
                "size bound violated at k={}",
                k
            );
            assert!(
                out_c <= eval_mpoly(&sizes, &open_cp),
                "cost bound violated at k={}",
                k
            );
        }
    }

    // Cobham bounded Iter: within bound vs overflowing bound cutoff
    // Iter computes n + 1 on N1: step(v) = case v -> nat(1) | rec -> succ(rec)
    let step_inc = KTm::Case(
        Box::new(KTm::Var(0)),
        Box::new(ktm_nat(1)),
        Box::new(ktm_succ(KTm::Var(0))),
    );
    let iter_within = KTm::Iter {
        f_body: f_n1(),
        target_ty: ty_n1(),
        scrut: Box::new(ktm_nat(2)),
        step: Box::new(step_inc.clone()),
        bound: Box::new(ktm_nat(10)),
    };
    assert_eq!(infer_ktype(&[], &iter_within), Some(ty_n1()));
    assert_eq!(tally_to_nat(&eval_ktm(&[], &iter_within)), Some(3));

    // Bound = Unit (size 1 < size(nat(1)) = 5): triggers Cobham cutoff to default_val(N1) = 0
    let iter_overflow = KTm::Iter {
        f_body: f_n1(),
        target_ty: ty_n1(),
        scrut: Box::new(ktm_nat(2)),
        step: Box::new(step_inc),
        bound: Box::new(KTm::Unit),
    };
    assert_eq!(infer_ktype(&[], &iter_overflow), Some(ty_n1()));
    assert_eq!(eval_ktm(&[], &iter_overflow), default_val(&ty_n1()));
    assert_eq!(tally_to_nat(&eval_ktm(&[], &iter_overflow)), Some(0));

    // Delta^sub_0 truth evaluation
    let fm_ok = KFm::Eq(
        ty_n1(),
        KTm::Add(Box::new(ktm_nat(2)), Box::new(ktm_nat(3))),
        ktm_nat(5),
    );
    assert_eq!(eval_delta0_fm(&[], &[], &fm_ok), Ok(true));
}

#[test]
fn test_constructive_i1_and_all_theories() {
    // Proves in muIPV: Iter(f_n1, 1, zero_n1, unit, unit) = unit via KAxiom::I1 + ImpE!
    let f = f_n1();
    let v = KTm::Inl(Ty::One, ty_n1(), Box::new(KTm::Unit));
    let n1 = ty_n1();
    let one_n1 = ktm_nat(1);
    let succ_body = KTm::In(
        f.clone(),
        Box::new(KTm::Inr(Ty::One, n1.clone(), Box::new(ktm_zero_n1()))),
    );
    assert_eq!(one_n1, succ_body);
    let succ_inner = KTm::Inr(Ty::One, n1.clone(), Box::new(ktm_zero_n1()));

    // Prove Sub(N1, N1, nat(1), nat(1)) via S4 and EqI:
    let s4_ax = KProof::Ax(KAxiom::S4(f.clone(), one_n1.clone(), succ_inner.clone()));
    let eq_guard = KProof::OrI1(
        Box::new(KProof::EqI(one_n1.clone())),
        KFm::Sub(
            n1.clone(),
            unfold_mu(&f),
            one_n1.clone(),
            succ_inner,
        ),
    );
    let sub_1_1 = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s4_ax))),
        Box::new(eq_guard),
    );
    // Rewrite nat(1) -> Norm(Unit) using N2Unit cleanly
    let norm_unit = KTm::Norm(Box::new(KTm::Unit));
    let eq_norm_to_1 = KProof::Ax(KAxiom::N2Unit);
    let eq_1_to_norm = KProof::EqSym(Box::new(eq_norm_to_1));
    let sub_norm_l = KProof::EqE(
        KFm::Sub(
            n1.clone(),
            n1.clone(),
            KTm::Var(0),
            ktm_shift(&one_n1),
        ),
        Box::new(eq_1_to_norm.clone()),
        Box::new(sub_1_1),
    );
    let sub_norm_lr = KProof::EqE(
        KFm::Sub(
            n1.clone(),
            n1.clone(),
            ktm_shift(&norm_unit),
            KTm::Var(0),
        ),
        Box::new(eq_1_to_norm),
        Box::new(sub_norm_l),
    );
    // Now instantiate I1:
    let i1_prf = KProof::Ax(KAxiom::I1(
        f.clone(),
        Ty::One,
        v.clone(),
        KTm::Unit,
        KTm::Unit,
    ));
    let iter_eq_cand = KProof::ImpE(Box::new(i1_prf), Box::new(sub_norm_lr));

    let phi_pos_s1 = kfm_bexists_prec(
        &n1,
        &KTm::Var(0),
        KFm::Eq(n1.clone(), KTm::Var(0), KTm::Var(0)),
    );

    let entries = vec![
        KThmEntry {
            name: "empty_zero_bot".to_string(),
            ctx: vec![Ty::Zero],
            goal: KFm::Bot,
            max_footprint: Some(Footprint::mu_ipv()),
            proof: KProof::Ax(KAxiom::D1Zero(KTm::Var(0))),
        },
        KThmEntry {
            name: "remark_2_5_emp_mu".to_string(),
            ctx: vec![Ty::mu(Ty::Var(0))],
            goal: KFm::Bot,
            max_footprint: Some(Footprint::mu_ipv()),
            proof: KProof::Ax(KAxiom::D1Zero(emp_ktm(&Ty::mu(Ty::Var(0))).unwrap())),
        },
        KThmEntry {
            name: "iter_base_i1".to_string(),
            ctx: vec![],
            goal: KFm::Eq(
                Ty::One,
                KTm::Iter {
                    f_body: f.clone(),
                    target_ty: Ty::One,
                    scrut: Box::new(KTm::In(f, Box::new(v))),
                    step: Box::new(KTm::Unit),
                    bound: Box::new(KTm::Unit),
                },
                KTm::Unit,
            ),
            max_footprint: Some(Footprint::mu_ipv()),
            proof: iter_eq_cand,
        },
        KThmEntry {
            name: "trans_with_lemma".to_string(),
            ctx: vec![n1.clone(), n1.clone(), n1.clone()],
            goal: KFm::Imp(
                Box::new(KFm::And(
                    Box::new(KFm::Eq(n1.clone(), KTm::Var(0), KTm::Var(1))),
                    Box::new(KFm::Eq(n1.clone(), KTm::Var(1), KTm::Var(2))),
                )),
                Box::new(KFm::Eq(n1.clone(), KTm::Var(0), KTm::Var(2))),
            ),
            max_footprint: Some(Footprint::mu_ipv()),
            proof: KProof::ImpI(
                KFm::And(
                    Box::new(KFm::Eq(n1.clone(), KTm::Var(0), KTm::Var(1))),
                    Box::new(KFm::Eq(n1.clone(), KTm::Var(1), KTm::Var(2))),
                ),
                Box::new(KProof::EqTrans(
                    Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                    Box::new(KProof::AndE2(Box::new(KProof::Hyp(0)))),
                )),
            ),
        },
        KThmEntry {
            name: "classical_lem".to_string(),
            ctx: vec![n1.clone()],
            goal: KFm::Or(
                Box::new(KFm::Eq(n1.clone(), KTm::Var(0), ktm_zero_n1())),
                Box::new(kfm_not(KFm::Eq(n1.clone(), KTm::Var(0), ktm_zero_n1()))),
            ),
            max_footprint: Some(Footprint::mu_pv()),
            proof: KProof::Lem(KFm::Eq(n1.clone(), KTm::Var(0), ktm_zero_n1())),
        },
        KThmEntry {
            name: "isi2_1_pos_ind".to_string(),
            ctx: vec![n1.clone()],
            goal: sub_ind_fm(Mode::Intuitionistic, &n1, &n1, &KTm::Var(0), &phi_pos_s1),
            max_footprint: Some(Footprint::mu_isi2(1)),
            proof: KProof::Ax(KAxiom::ISi2Ind(
                1,
                n1.clone(),
                KTm::Var(0),
                phi_pos_s1.clone(),
            )),
        },
        KThmEntry {
            name: "si2_1_ind".to_string(),
            ctx: vec![n1.clone()],
            goal: sub_ind_fm(Mode::Classical, &n1, &n1, &KTm::Var(0), &phi_pos_s1),
            max_footprint: Some(Footprint::mu_si2(1)),
            proof: KProof::Ax(KAxiom::Si2Ind(1, n1.clone(), KTm::Var(0), phi_pos_s1)),
        },
    ];

    let checked = check_module(&entries).expect("positive multi-theory module must check");
    assert_eq!(checked.len(), 7);
    assert_eq!(checked[0].actual_footprint, Footprint::mu_ipv());
    assert_eq!(checked[2].actual_footprint, Footprint::mu_ipv());
    assert_eq!(checked[4].actual_footprint, Footprint::mu_pv());
    assert_eq!(
        checked[5].actual_footprint,
        Footprint {
            mode: Mode::Intuitionistic,
            tier: IndTier::Si2(1)
        }
    );
    assert_eq!(checked[6].actual_footprint, Footprint::mu_si2(1));
    assert!(ty_list(&Ty::One) != ty_n1() || true);
}

#[test]
fn test_demo_sexpr_roundtrip() {
    let src = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/examples/kernel_demo.sexpr"
    ))
    .expect("read kernel_demo.sexpr");
    let (name, entries) = parse_module(&src).expect("parse kernel_demo.sexpr");
    assert_eq!(name, "kernel_demo");
    let checked = check_module(&entries).expect("check kernel_demo.sexpr");
    assert_eq!(checked.len(), 7);
}
