use polly_prover::kernel::{
    check_kaxiom, check_module, infer_ktype, is_delta0, is_sigma_prec, is_sigma_prec_pos,
    kfm_bforall_prec, ktm_nat, ktm_succ, sub_ind_fm, ty_n1, ty_w2, Footprint, KAxiom, KFm,
    KProof, KThmEntry, KTm, Mode, Ty,
};

fn single_thm(ctx: Vec<Ty>, goal: KFm, max_footprint: Option<Footprint>, proof: KProof) -> Vec<KThmEntry> {
    vec![KThmEntry {
        name: "neg_case".to_string(),
        ctx,
        goal,
        max_footprint,
        proof,
    }]
}

#[test]
fn reject_empty_sort_trap() {
    // `|- (forall 0. bot)` holds vacuously, but eliminating it to `|- bot` without a witness of sort 0 fails!
    let vacuous = KProof::ForallI(
        Ty::Zero,
        Box::new(KProof::Ax(KAxiom::D1Zero(KTm::Var(0)))),
    );
    // Witness of wrong sort `1` (KTm::Unit)
    let bad_elim = KProof::ForallE(Box::new(vacuous.clone()), KTm::Unit);
    assert!(check_module(&single_thm(vec![], KFm::Bot, None, bad_elim)).is_err());

    // Claiming closed `bot` directly from `D1Zero(Unit)` fails
    let bad_d1 = KProof::Ax(KAxiom::D1Zero(KTm::Unit));
    assert!(check_module(&single_thm(vec![], KFm::Bot, None, bad_d1)).is_err());

    // Claiming `|- forall 0. bot` IS valid, but `|- bot` cannot be deduced via ImpE/Hyp
    assert!(check_module(&single_thm(
        vec![],
        KFm::Forall(Ty::Zero, Box::new(KFm::Bot)),
        Some(Footprint::mu_ipv()),
        vacuous,
    ))
    .is_ok());
}

#[test]
fn reject_unconditional_i1_without_guard() {
    // KAx_I1 returns `(|cand| <= |b|) -> iter = cand`, NOT `iter = cand` directly
    let f = polly_prover::kernel::f_n1();
    let v = KTm::Inl(Ty::One, ty_n1(), Box::new(KTm::Unit));
    let n1 = ty_n1();
    let big_step = ktm_succ(ktm_nat(1));
    let small_b = ktm_nat(0);
    let cand = polly_prover::kernel::iter_step_cand(&f, &n1, &v, &big_step, &small_b);

    let unguarded_goal = KFm::Eq(
        n1.clone(),
        KTm::Iter {
            f_body: f.clone(),
            target_ty: n1.clone(),
            scrut: Box::new(KTm::In(f.clone(), Box::new(v.clone()))),
            step: Box::new(big_step.clone()),
            bound: Box::new(small_b.clone()),
        },
        cand,
    );
    let ax_prf = KProof::Ax(KAxiom::I1(f, n1.clone(), v, big_step, small_b));
    assert!(check_module(&single_thm(vec![], unguarded_goal.clone(), None, ax_prf.clone())).is_err());

    // Applying ImpE with an unrelated identity EqI proof for guard fails
    let bad_imp_e = KProof::ImpE(Box::new(ax_prf), Box::new(KProof::EqI(ktm_nat(0))));
    assert!(check_module(&single_thm(vec![], unguarded_goal, None, bad_imp_e)).is_err());
}

#[test]
fn reject_prop_3_9_unbounded_existential_over_w2() {
    // Proposition 3.9 guard: an unbounded existential over (W2)* = W2 cannot enter Delta^sub_0 or Sigma^prec_i!
    let w2 = ty_w2();
    let n1 = ty_n1();
    let unbounded_ex = KFm::Exists(
        w2.clone(),
        Box::new(KFm::Eq(n1.clone(), KTm::Norm(Box::new(KTm::Var(0))), ktm_nat(2))),
    );
    assert!(!is_delta0(&unbounded_ex));
    assert!(!is_sigma_prec(1, &unbounded_ex));
    assert!(!is_sigma_prec(2, &unbounded_ex));
    assert!(!is_sigma_prec_pos(1, &unbounded_ex));

    let ctx = vec![n1.clone()];
    assert!(check_kaxiom(
        &ctx,
        &KAxiom::SubInd(Mode::Classical, n1.clone(), KTm::Var(0), unbounded_ex.clone())
    )
    .is_err());
    assert!(check_kaxiom(
        &ctx,
        &KAxiom::Si2Ind(1, n1.clone(), KTm::Var(0), unbounded_ex.clone())
    )
    .is_err());
    assert!(check_kaxiom(
        &ctx,
        &KAxiom::ISi2Ind(1, n1, KTm::Var(0), unbounded_ex)
    )
    .is_err());
}

#[test]
fn reject_non_positive_implication_in_isi2() {
    // Antecedent is bforall_prec (Pi^prec_1, NOT Delta0), consequent is Top (Delta0):
    // Accepted by Sigma^prec_1 (classical muS^1_2), REJECTED by positive Sigma^{prec,+}_1 (muIS^1_2)!
    let n1 = ty_n1();
    let antecedent = kfm_bforall_prec(
        &n1,
        &KTm::Var(0),
        KFm::Eq(n1.clone(), KTm::Var(0), KTm::Var(0)),
    );
    let phi = KFm::Imp(Box::new(antecedent), Box::new(KFm::Top));

    assert!(!is_delta0(&phi));
    assert!(is_sigma_prec(1, &phi));
    assert!(!is_sigma_prec_pos(1, &phi));

    let ctx = vec![n1.clone()];
    assert!(check_kaxiom(&ctx, &KAxiom::Si2Ind(1, n1.clone(), KTm::Var(0), phi.clone())).is_ok());
    assert!(check_kaxiom(&ctx, &KAxiom::ISi2Ind(1, n1, KTm::Var(0), phi)).is_err());
}

#[test]
fn reject_footprint_budget_violations() {
    let n1 = ty_n1();
    // 1. LEM in muIPV-budgeted theorem
    let lem_goal = KFm::Or(
        Box::new(KFm::Eq(n1.clone(), KTm::Var(0), KTm::Var(0))),
        Box::new(KFm::Imp(
            Box::new(KFm::Eq(n1.clone(), KTm::Var(0), KTm::Var(0))),
            Box::new(KFm::Bot),
        )),
    );
    assert!(check_module(&single_thm(
        vec![n1.clone()],
        lem_goal.clone(),
        Some(Footprint::mu_ipv()),
        KProof::Lem(KFm::Eq(n1.clone(), KTm::Var(0), KTm::Var(0))),
    ))
    .is_err());

    // 2. Si2_Ind(1) in muPV-budgeted theorem
    let d0_phi = KFm::Eq(n1.clone(), KTm::Var(0), KTm::Var(0));
    let ind_goal = sub_ind_fm(Mode::Classical, &n1, &n1, &KTm::Var(0), &d0_phi);
    assert!(check_module(&single_thm(
        vec![n1.clone()],
        ind_goal,
        Some(Footprint::mu_pv()),
        KProof::Ax(KAxiom::Si2Ind(1, n1.clone(), KTm::Var(0), d0_phi.clone())),
    ))
    .is_err());

    // 3. ISi2_Ind(1) in muIPV-budgeted theorem
    let pos_ind_goal = sub_ind_fm(Mode::Intuitionistic, &n1, &n1, &KTm::Var(0), &d0_phi);
    assert!(check_module(&single_thm(
        vec![n1.clone()],
        pos_ind_goal,
        Some(Footprint::mu_ipv()),
        KProof::Ax(KAxiom::ISi2Ind(1, n1.clone(), KTm::Var(0), d0_phi)),
    ))
    .is_err());

    // 4. Calling a muPV lemma inside a muIPV-budgeted theorem
    let mod_entries = vec![
        KThmEntry {
            name: "lem_in_polly".to_string(),
            ctx: vec![n1.clone()],
            goal: lem_goal.clone(),
            max_footprint: Some(Footprint::mu_pv()),
            proof: KProof::Lem(KFm::Eq(n1.clone(), KTm::Var(0), KTm::Var(0))),
        },
        KThmEntry {
            name: "illegally_tagged_muipv".to_string(),
            ctx: vec![n1.clone()],
            goal: lem_goal,
            max_footprint: Some(Footprint::mu_ipv()),
            proof: KProof::Lemma(0, vec![KTm::Var(0)]),
        },
    ];
    assert!(check_module(&mod_entries).is_err());
}

#[test]
fn reject_out_of_scope_vars_and_bad_map_arities() {
    let n1 = ty_n1();
    assert_eq!(infer_ktype(&[], &KTm::Var(0)), None);
    assert_eq!(infer_ktype(&[n1.clone()], &KTm::Var(1)), None);

    // Non-closed variable in ctx
    assert!(check_module(&single_thm(
        vec![Ty::Var(0)],
        KFm::Top,
        None,
        KProof::TopI,
    ))
    .is_err());

    // KTm::Map with wrong branch count (2 alphas, 1 branch)
    let bad_map = KTm::Map {
        func_ty: Ty::prod(Ty::Var(0), Ty::Var(1)),
        alphas: vec![n1.clone(), n1.clone()],
        arg: Box::new(KTm::Pair(Box::new(ktm_nat(0)), Box::new(ktm_nat(1)))),
        branches: vec![KTm::Var(0)],
    };
    assert_eq!(infer_ktype(&[], &bad_map), None);

    // KTm::Map where functor references out-of-range type var X1 with only 1 alpha
    let bad_functor = KTm::Map {
        func_ty: Ty::Var(1),
        alphas: vec![n1],
        arg: Box::new(ktm_nat(0)),
        branches: vec![KTm::Var(0)],
    };
    assert_eq!(infer_ktype(&[], &bad_functor), None);
}
