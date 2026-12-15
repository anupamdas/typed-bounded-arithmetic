use polly_prover::format::parse_module;
use polly_prover::kernel::{
    emp_ktm, f_list, f_n1, kfm_bexists_prec, kfm_not, ktm_nat, ktm_shift, ktm_zero_n1, sub_ind_fm,
    ty_n1, ty_two, unfold_mu, Footprint, KAxiom, KFm, KProof, KThmEntry, KTm, Mode, Ty,
};
use polly_prover::rocq_bridge::{
    default_rocq_theories_dir, export_module_to_rocq, verify_with_coqc,
};

#[test]
fn roundtrip_multi_theory_certificate_with_coqc() {
    let n1 = ty_n1();
    let f = f_n1();
    let two = ty_two();
    let empty_mu = Ty::mu(Ty::Var(0));

    // Constructive I1 proof identical in spirit to positive_kernel
    let v_zero = KTm::Inl(Ty::One, n1.clone(), Box::new(KTm::Unit));
    let one_n1 = ktm_nat(1);
    let succ_inner = KTm::Inr(Ty::One, n1.clone(), Box::new(ktm_zero_n1()));
    let s4_ax = KProof::Ax(KAxiom::S4(f.clone(), one_n1.clone(), succ_inner.clone()));
    let eq_guard = KProof::OrI1(
        Box::new(KProof::EqI(one_n1.clone())),
        KFm::Sub(n1.clone(), unfold_mu(&f), one_n1.clone(), succ_inner),
    );
    let sub_1_1 = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s4_ax))),
        Box::new(eq_guard),
    );
    let norm_unit = KTm::Norm(Box::new(KTm::Unit));
    let eq_1_to_norm = KProof::EqSym(Box::new(KProof::Ax(KAxiom::N2Unit)));
    let sub_norm_l = KProof::EqE(
        KFm::Sub(n1.clone(), n1.clone(), KTm::Var(0), ktm_shift(&one_n1)),
        Box::new(eq_1_to_norm.clone()),
        Box::new(sub_1_1),
    );
    let sub_norm_lr = KProof::EqE(
        KFm::Sub(n1.clone(), n1.clone(), ktm_shift(&norm_unit), KTm::Var(0)),
        Box::new(eq_1_to_norm),
        Box::new(sub_norm_l),
    );
    let iter_i1_prf = KProof::ImpE(
        Box::new(KProof::Ax(KAxiom::I1(
            f.clone(),
            Ty::One,
            v_zero.clone(),
            KTm::Unit,
            KTm::Unit,
        ))),
        Box::new(sub_norm_lr),
    );

    // KTm::Map example: D5_SumL on List functor
    let list_f = f_list(&Ty::Var(0));
    let g_sum = Ty::sum(Ty::One, Ty::Var(0));
    let map_d5_ax = KProof::Ax(KAxiom::D5SumL(
        Ty::One,
        Ty::Var(0),
        vec![n1.clone()],
        vec![KTm::Norm(Box::new(KTm::Var(0)))],
        KTm::Unit,
    ));
    let _ = list_f;
    let map_goal = KFm::Eq(
        Ty::sum(Ty::One, n1.clone()),
        KTm::Map {
            func_ty: g_sum,
            alphas: vec![n1.clone()],
            arg: Box::new(KTm::Inl(Ty::One, n1.clone(), Box::new(KTm::Unit))),
            branches: vec![KTm::Norm(Box::new(KTm::Var(0)))],
        },
        KTm::Inl(
            Ty::One,
            n1.clone(),
            Box::new(KTm::Map {
                func_ty: Ty::One,
                alphas: vec![n1.clone()],
                arg: Box::new(KTm::Unit),
                branches: vec![KTm::Norm(Box::new(KTm::Var(0)))],
            }),
        ),
    );

    let d0_ind_phi = KFm::Eq(n1.clone(), KTm::Var(0), KTm::Var(0));
    let pos_s1_phi = kfm_bexists_prec(
        &n1,
        &KTm::Var(0),
        KFm::Eq(n1.clone(), KTm::Var(0), KTm::Var(0)),
    );

    let entries = vec![
        KThmEntry {
            name: "remark_2_5_emp_mu".to_string(),
            ctx: vec![empty_mu.clone()],
            goal: KFm::Bot,
            max_footprint: Some(Footprint::mu_ipv()),
            proof: KProof::Ax(KAxiom::D1Zero(emp_ktm(&empty_mu).unwrap())),
        },
        KThmEntry {
            name: "add_zero_n".to_string(),
            ctx: vec![n1.clone()],
            goal: KFm::Eq(
                n1.clone(),
                KTm::Add(Box::new(ktm_zero_n1()), Box::new(KTm::Var(0))),
                KTm::Var(0),
            ),
            max_footprint: Some(Footprint::mu_ipv()),
            proof: KProof::Ax(KAxiom::N1AddZero(KTm::Var(0))),
        },
        KThmEntry {
            name: "n_eq_add_zero_n_via_lemma".to_string(),
            ctx: vec![n1.clone()],
            goal: KFm::Eq(
                n1.clone(),
                KTm::Var(0),
                KTm::Add(Box::new(ktm_zero_n1()), Box::new(KTm::Var(0))),
            ),
            max_footprint: Some(Footprint::mu_ipv()),
            proof: KProof::EqSym(Box::new(KProof::Lemma(1, vec![KTm::Var(0)]))),
        },
        KThmEntry {
            name: "eq_trans_macro".to_string(),
            ctx: vec![n1.clone()],
            goal: KFm::Eq(
                n1.clone(),
                KTm::Add(Box::new(ktm_zero_n1()), Box::new(KTm::Var(0))),
                KTm::Add(Box::new(ktm_zero_n1()), Box::new(KTm::Var(0))),
            ),
            max_footprint: Some(Footprint::mu_ipv()),
            proof: KProof::EqTrans(
                Box::new(KProof::Lemma(1, vec![KTm::Var(0)])),
                Box::new(KProof::Lemma(2, vec![KTm::Var(0)])),
            ),
        },
        KThmEntry {
            name: "sum_cases_two".to_string(),
            ctx: vec![two.clone()],
            goal: KFm::Eq(
                Ty::One,
                KTm::Case(Box::new(KTm::Var(0)), Box::new(KTm::Unit), Box::new(KTm::Unit)),
                KTm::Unit,
            ),
            max_footprint: Some(Footprint::mu_ipv()),
            proof: KProof::SumCases {
                scrut: KTm::Var(0),
                motive: KFm::Eq(
                    Ty::One,
                    KTm::Case(Box::new(KTm::Var(0)), Box::new(KTm::Unit), Box::new(KTm::Unit)),
                    KTm::Unit,
                ),
                left_branch: Box::new(KProof::Ax(KAxiom::D3BetaL(
                    Ty::One,
                    KTm::Var(0),
                    KTm::Unit,
                    KTm::Unit,
                ))),
                right_branch: Box::new(KProof::Ax(KAxiom::D3BetaR(
                    Ty::One,
                    KTm::Var(0),
                    KTm::Unit,
                    KTm::Unit,
                ))),
            },
        },
        KThmEntry {
            name: "map_d5_suml".to_string(),
            ctx: vec![],
            goal: map_goal,
            max_footprint: Some(Footprint::mu_ipv()),
            proof: map_d5_ax,
        },
        KThmEntry {
            name: "iter_i1_constructive".to_string(),
            ctx: vec![],
            goal: KFm::Eq(
                Ty::One,
                KTm::Iter {
                    f_body: f.clone(),
                    target_ty: Ty::One,
                    scrut: Box::new(KTm::In(f, Box::new(v_zero))),
                    step: Box::new(KTm::Unit),
                    bound: Box::new(KTm::Unit),
                },
                KTm::Unit,
            ),
            max_footprint: Some(Footprint::mu_ipv()),
            proof: iter_i1_prf,
        },
        KThmEntry {
            name: "sub_ind_muipv".to_string(),
            ctx: vec![n1.clone()],
            goal: sub_ind_fm(Mode::Intuitionistic, &n1, &n1, &KTm::Var(0), &d0_ind_phi),
            max_footprint: Some(Footprint::mu_ipv()),
            proof: KProof::Ax(KAxiom::SubInd(
                Mode::Intuitionistic,
                n1.clone(),
                KTm::Var(0),
                d0_ind_phi,
            )),
        },
        KThmEntry {
            name: "lem_polly".to_string(),
            ctx: vec![n1.clone()],
            goal: KFm::Or(
                Box::new(KFm::Eq(n1.clone(), KTm::Var(0), ktm_zero_n1())),
                Box::new(kfm_not(KFm::Eq(n1.clone(), KTm::Var(0), ktm_zero_n1()))),
            ),
            max_footprint: Some(Footprint::mu_pv()),
            proof: KProof::Lem(KFm::Eq(n1.clone(), KTm::Var(0), ktm_zero_n1())),
        },
        KThmEntry {
            name: "isi2_1_ind".to_string(),
            ctx: vec![n1.clone()],
            goal: sub_ind_fm(Mode::Intuitionistic, &n1, &n1, &KTm::Var(0), &pos_s1_phi),
            max_footprint: Some(Footprint::mu_isi2(1)),
            proof: KProof::Ax(KAxiom::ISi2Ind(
                1,
                n1.clone(),
                KTm::Var(0),
                pos_s1_phi.clone(),
            )),
        },
        KThmEntry {
            name: "si2_1_ind".to_string(),
            ctx: vec![n1.clone()],
            goal: sub_ind_fm(Mode::Classical, &n1, &n1, &KTm::Var(0), &pos_s1_phi),
            max_footprint: Some(Footprint::mu_si2(1)),
            proof: KProof::Ax(KAxiom::Si2Ind(1, n1, KTm::Var(0), pos_s1_phi)),
        },
    ];

    let rocq_src =
        export_module_to_rocq("rocq_roundtrip_suite", &entries).expect("export must succeed");
    let theories_dir = default_rocq_theories_dir();
    let out = verify_with_coqc(&rocq_src, &theories_dir)
        .expect("live coqc must accept exported multi-theory certificate");
    assert!(out.contains("Closed under the global context"));
}

#[test]
fn roundtrip_kernel_demo_sexpr_with_coqc() {
    let src = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/examples/kernel_demo.sexpr"
    ))
    .expect("read kernel_demo.sexpr");
    let (name, entries) = parse_module(&src).expect("parse kernel_demo.sexpr");
    let rocq_src = export_module_to_rocq(&name, &entries).expect("export kernel_demo");
    let out = verify_with_coqc(&rocq_src, &default_rocq_theories_dir())
        .expect("coqc must verify kernel_demo");
    assert!(out.contains("Closed under the global context"));
}
