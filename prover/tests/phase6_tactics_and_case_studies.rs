use std::cell::Cell;
use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

use mupv_prover::extract::{
    emit_target, eval_htm, eval_kpt_tree, extract_kpt_protocol, extract_pi2_witness,
    kpt_max_rounds, ExtractedArtifact, HVal, KptExtractionResult, Pi2ExtractionResult,
    TargetLang,
};
use mupv_prover::format::{parse_module, print_module};
use mupv_prover::kernel::{check_module, CheckedThm, Footprint, KProof, KThmEntry};
use mupv_prover::rocq_bridge::{
    default_rocq_theories_dir, export_module_to_rocq, verify_with_coqc,
};
use mupv_prover::semantics::{eval_delta0_fm, nat_to_tally, Val};
use mupv_prover::surface::{
    load_and_elaborate_mupv_file, parse_and_elaborate_mupv, LoadedProgram,
};

static TMP_ID: AtomicU64 = AtomicU64::new(0);

fn unique_tmp_dir(tag: &str) -> PathBuf {
    let n = TMP_ID.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "mupv_phase6_{}_{}_{}",
        tag,
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create phase6 temp dir");
    dir
}

fn with_large_stack<F, T>(f: F) -> T
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(f)
        .expect("spawn phase6 test thread with 64 MiB stack")
        .join()
        .expect("phase6 test thread panicked")
}

fn load_inline_with_stdlib(tag: &str, src: &str) -> Result<LoadedProgram, String> {
    let dir = unique_tmp_dir(tag);
    let file = dir.join("test_mod.mupv");
    fs::write(&file, src).map_err(|e| format!("failed to write temp module: {}", e))?;
    let res = load_and_elaborate_mupv_file(&file, &[]);
    let _ = fs::remove_dir_all(&dir);
    res
}

fn examples_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples")
}

fn find_thm_idx(checked: &[CheckedThm], name: &str) -> usize {
    checked
        .iter()
        .position(|t| t.name == name)
        .unwrap_or_else(|| panic!("missing theorem `{}`", name))
}

fn load_cached_example(slot: &'static OnceLock<LoadedProgram>, filename: &str) -> &'static LoadedProgram {
    slot.get_or_init(|| {
        let path = examples_dir().join(filename);
        let label = filename.to_string();
        with_large_stack(move || {
            load_and_elaborate_mupv_file(&path, &[])
                .unwrap_or_else(|e| panic!("failed to load and check `{}`: {}", label, e))
        })
    })
}

fn cached_cook() -> &'static LoadedProgram {
    static CELL: OnceLock<LoadedProgram> = OnceLock::new();
    load_cached_example(&CELL, "cook_levin_tseitin.mupv")
}

fn cached_kl() -> &'static LoadedProgram {
    static CELL: OnceLock<LoadedProgram> = OnceLock::new();
    load_cached_example(&CELL, "karp_lipton_kpt.mupv")
}

fn cached_psim() -> &'static LoadedProgram {
    static CELL: OnceLock<LoadedProgram> = OnceLock::new();
    load_cached_example(&CELL, "p_simulation_pk_frege.mupv")
}

fn cached_lmc() -> &'static LoadedProgram {
    static CELL: OnceLock<LoadedProgram> = OnceLock::new();
    load_cached_example(&CELL, "local_max_cut.mupv")
}

fn cached_kl_kpt() -> &'static KptExtractionResult {
    static CELL: OnceLock<KptExtractionResult> = OnceLock::new();
    CELL.get_or_init(|| {
        with_large_stack(|| {
            let kl = cached_kl();
            let kl_idx = find_thm_idx(&kl.checked, "karp_lipton_sat_kpt");
            assert_eq!(kl.checked[kl_idx].actual_footprint, Footprint::mu_pv());
            extract_kpt_protocol(&kl.checked, kl_idx).expect("extract karp_lipton_sat_kpt KPT")
        })
    })
}

fn cached_lmc_witness() -> &'static Pi2ExtractionResult {
    static CELL: OnceLock<Pi2ExtractionResult> = OnceLock::new();
    CELL.get_or_init(|| {
        with_large_stack(|| {
            let lmc = cached_lmc();
            let lmc_idx = find_thm_idx(&lmc.checked, "local_max_cut_search");
            assert_eq!(
                lmc.checked[lmc_idx].actual_footprint,
                Footprint::mu_isi2(1)
            );
            extract_pi2_witness(&lmc.checked, lmc_idx, false)
                .expect("extract local_max_cut_search")
        })
    })
}

fn collect_kproof_lemmas(p: &KProof, out: &mut Vec<usize>) {
    match p {
        KProof::Ax(_) | KProof::Hyp(_) | KProof::TopI | KProof::EqI(_) | KProof::Lem(_) => {}
        KProof::Lemma(lid, _) => out.push(*lid),
        KProof::BotE(_, p0)
        | KProof::AndE1(p0)
        | KProof::AndE2(p0)
        | KProof::OrI1(p0, _)
        | KProof::OrI2(_, p0)
        | KProof::ImpI(_, p0)
        | KProof::ForallI(_, p0)
        | KProof::ForallE(p0, _)
        | KProof::ExistsI(_, _, _, p0)
        | KProof::EqSym(p0) => collect_kproof_lemmas(p0, out),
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
            collect_kproof_lemmas(a, out);
            collect_kproof_lemmas(b, out);
        }
        KProof::OrE(a, b, c) => {
            collect_kproof_lemmas(a, out);
            collect_kproof_lemmas(b, out);
            collect_kproof_lemmas(c, out);
        }
    }
}

fn remap_kproof_lemmas(p: &KProof, map: &[Option<usize>]) -> KProof {
    match p {
        KProof::Ax(ax) => KProof::Ax(ax.clone()),
        KProof::Hyp(n) => KProof::Hyp(*n),
        KProof::Lemma(lid, args) => KProof::Lemma(
            map[*lid].expect("dependency must precede dependent theorem"),
            args.clone(),
        ),
        KProof::TopI => KProof::TopI,
        KProof::BotE(phi, p0) => KProof::BotE(phi.clone(), Box::new(remap_kproof_lemmas(p0, map))),
        KProof::AndI(a, b) => KProof::AndI(
            Box::new(remap_kproof_lemmas(a, map)),
            Box::new(remap_kproof_lemmas(b, map)),
        ),
        KProof::AndE1(p0) => KProof::AndE1(Box::new(remap_kproof_lemmas(p0, map))),
        KProof::AndE2(p0) => KProof::AndE2(Box::new(remap_kproof_lemmas(p0, map))),
        KProof::OrI1(p0, psi) => KProof::OrI1(Box::new(remap_kproof_lemmas(p0, map)), psi.clone()),
        KProof::OrI2(phi, p0) => KProof::OrI2(phi.clone(), Box::new(remap_kproof_lemmas(p0, map))),
        KProof::OrE(a, b, c) => KProof::OrE(
            Box::new(remap_kproof_lemmas(a, map)),
            Box::new(remap_kproof_lemmas(b, map)),
            Box::new(remap_kproof_lemmas(c, map)),
        ),
        KProof::ImpI(phi, p0) => KProof::ImpI(phi.clone(), Box::new(remap_kproof_lemmas(p0, map))),
        KProof::ImpE(a, b) => KProof::ImpE(
            Box::new(remap_kproof_lemmas(a, map)),
            Box::new(remap_kproof_lemmas(b, map)),
        ),
        KProof::ForallI(sig, p0) => {
            KProof::ForallI(sig.clone(), Box::new(remap_kproof_lemmas(p0, map)))
        }
        KProof::ForallE(p0, t) => {
            KProof::ForallE(Box::new(remap_kproof_lemmas(p0, map)), t.clone())
        }
        KProof::ExistsI(sig, phi, t, p0) => KProof::ExistsI(
            sig.clone(),
            phi.clone(),
            t.clone(),
            Box::new(remap_kproof_lemmas(p0, map)),
        ),
        KProof::ExistsE(psi, pex, pbody) => KProof::ExistsE(
            psi.clone(),
            Box::new(remap_kproof_lemmas(pex, map)),
            Box::new(remap_kproof_lemmas(pbody, map)),
        ),
        KProof::EqI(t) => KProof::EqI(t.clone()),
        KProof::EqE(phi, peq, psub) => KProof::EqE(
            phi.clone(),
            Box::new(remap_kproof_lemmas(peq, map)),
            Box::new(remap_kproof_lemmas(psub, map)),
        ),
        KProof::Lem(phi) => KProof::Lem(phi.clone()),
        KProof::EqSym(p0) => KProof::EqSym(Box::new(remap_kproof_lemmas(p0, map))),
        KProof::EqTrans(a, b) => KProof::EqTrans(
            Box::new(remap_kproof_lemmas(a, map)),
            Box::new(remap_kproof_lemmas(b, map)),
        ),
        KProof::SumCases {
            scrut,
            motive,
            left_branch,
            right_branch,
        } => KProof::SumCases {
            scrut: scrut.clone(),
            motive: motive.clone(),
            left_branch: Box::new(remap_kproof_lemmas(left_branch, map)),
            right_branch: Box::new(remap_kproof_lemmas(right_branch, map)),
        },
    }
}

fn slice_entries_closure(entries: &[KThmEntry], target_indices: &[usize]) -> Vec<KThmEntry> {
    let mut keep = vec![false; entries.len()];
    let mut stack = target_indices.to_vec();
    while let Some(idx) = stack.pop() {
        if idx >= entries.len() || keep[idx] {
            continue;
        }
        keep[idx] = true;
        collect_kproof_lemmas(&entries[idx].proof, &mut stack);
    }
    let mut map = vec![None; entries.len()];
    let mut out = Vec::new();
    for old_idx in 0..entries.len() {
        if !keep[old_idx] {
            continue;
        }
        let new_idx = out.len();
        map[old_idx] = Some(new_idx);
        let mut entry = entries[old_idx].clone();
        entry.proof = remap_kproof_lemmas(&entry.proof, &map);
        out.push(entry);
    }
    out
}

fn slice_named_closure(prog: &LoadedProgram, names: &[&str]) -> Vec<KThmEntry> {
    let idxs: Vec<usize> = names
        .iter()
        .map(|name| find_thm_idx(&prog.checked, name))
        .collect();
    slice_entries_closure(&prog.entries, &idxs)
}

fn two_val(b: bool) -> Val {
    if b {
        Val::Inr(Box::new(Val::Unit))
    } else {
        Val::Inl(Box::new(Val::Unit))
    }
}

fn list_val(elems: &[Val]) -> Val {
    let mut acc = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));
    for el in elems.iter().rev() {
        acc = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(
            Box::new(el.clone()),
            Box::new(acc),
        )))));
    }
    acc
}

fn w2_val(bits: &[bool]) -> Val {
    let elems: Vec<Val> = bits.iter().map(|&b| two_val(b)).collect();
    list_val(&elems)
}

fn decode_w2_bits(mut v: &Val) -> Option<Vec<bool>> {
    let mut bits = Vec::new();
    while let Val::Fold(inner) = v {
        match inner.as_ref() {
            Val::Inl(_) => return Some(bits),
            Val::Inr(p) => match p.as_ref() {
                Val::Pair(b, tl) => {
                    let bit = match b.as_ref() {
                        Val::Inl(_) => false,
                        Val::Inr(_) => true,
                        _ => return None,
                    };
                    bits.push(bit);
                    v = tl.as_ref();
                }
                _ => return None,
            },
            _ => return None,
        }
    }
    None
}

fn edge_val(u: usize, v: usize) -> Val {
    Val::Pair(Box::new(nat_to_tally(u)), Box::new(nat_to_tally(v)))
}

fn lit_val(var: usize, pol: bool) -> Val {
    Val::Pair(Box::new(nat_to_tally(var)), Box::new(two_val(pol)))
}

fn clause3_val(l1: Val, l2: Val, l3: Val) -> Val {
    Val::Pair(
        Box::new(l1),
        Box::new(Val::Pair(Box::new(l2), Box::new(l3))),
    )
}

fn pk_step_val(is_ax: bool, atom: usize) -> Val {
    Val::Pair(Box::new(two_val(is_ax)), Box::new(nat_to_tally(atom)))
}

#[test]
fn new_tactics_tree_ind_sub_auto_contradiction_decide() {
    with_large_stack(|| {
        let src = r#"
module phase6_tactics_demo

import std.bool
import std.tally
import std.list
import std.tree

type ListN1 := List(N1)

theorem tree_ind_node_count_mirror (t : PureTree) :
  node_count(mirror(t)) = node_count(t) [muIPV] := by {
  tree_ind t {
    leaf =>
      rw mirror_leaf
      refl
  | node l r ihl ihr =>
      rw mirror_node(l, r)
      rw node_count_node(mirror(r), mirror(l))
      rw node_count_node(l, r)
      rw ihr
      rw ihl
      rw add_comm(node_count(r), node_count(l))
      refl
  }
}

theorem sub_auto_nested (x : N1) (y : N1) (l : PureTree) (r : PureTree) :
  x <= cons(y, cons(x, nil[N1])) /\ l <= (0, node(l, r)) [muIPV] := by {
  split {
    sub_auto
  } {
    sub_auto
  }
}

theorem sub_auto_hyp_chain (a : PureTree) (b : PureTree) (c : N1) (l : PureTree) :
  a <= b -> a <= (c, node(b, l)) [muIPV] := by {
  intro h;
  sub_auto
}

theorem contra_empty_zero (z : Zero) : 0 = 1 [muIPV] := by {
  contradiction
}

theorem contra_bool_clash : ff = tt -> 0 = 1 [muIPV] := by {
  intro h;
  discriminate
}

theorem contra_n1_ctor (n : N1) : ~(0 = succ(n)) [muIPV] := by {
  discriminate
}

theorem contra_list_ctor (h : Two) (t : W2) : ~(nil[Two] = cons(h, t)) [muIPV] := by {
  discriminate
}

theorem contra_tree_ctor (l : PureTree) (r : PureTree) : ~(leaf = node(l, r)) [muIPV] := by {
  discriminate
}

theorem contra_sub_impossible (n : N1) : succ(n) <= 0 -> n = 7 [muIPV] := by {
  intro h;
  contradiction
}

theorem contra_n1_linarith_gap (n : N1) : n + 2 <= n + 1 -> 0 = 1 [muIPV] := by {
  intro h;
  contradiction
}

theorem decide_ground_eq_and_iter :
  (2 + 3) * 4 = 20 /\
  node_count(node(leaf, node(leaf, leaf))) = 2 /\
  w2_len(cons(tt, cons(ff, nil[Two]))) = 2 [muIPV] := by {
  decide
}

theorem decide_ground_sub_and_conn :
  (leaf <= node(leaf, leaf) /\ ~(succ(1) <= 1)) /\ (1 <= 2 \/ 3 = 0) [muIPV] := by {
  decide
}

theorem decide_ground_bounded_quantifiers :
  (forall (x : N1 <= 3), x <= 4) /\
  (exists (b : Two <= cons(ff, cons(tt, nil[Two]))), b = tt) [muIPV] := by {
  decide
}
"#;

        let prog = load_inline_with_stdlib("tactics_demo", src)
            .expect("phase6 tactics demo must elaborate and check");
        for thm in &prog.checked[prog.root_start_idx..] {
            assert_eq!(
                thm.actual_footprint,
                Footprint::mu_ipv(),
                "expected [muIPV] for `{}`",
                thm.name
            );
        }
        let sexpr = print_module(&prog.root_module, &prog.entries);
        let (rt_name, rt_entries) = parse_module(&sexpr).expect("S-expr roundtrip parse");
        assert_eq!(rt_name, prog.root_module);
        let rt_checked = check_module(&rt_entries).expect("S-expr roundtrip check");
        assert_eq!(rt_checked.len(), prog.checked.len());

        let theories = default_rocq_theories_dir();
        let demo_targets: Vec<usize> = (prog.root_start_idx..prog.entries.len()).collect();
        let demo_slice = slice_entries_closure(&prog.entries, &demo_targets);
        let coq_src =
            export_module_to_rocq(&prog.root_module, &demo_slice).expect("export tactics demo");
        let coqc_out = verify_with_coqc(&coq_src, &theories).expect("live coqc on tactics demo");
        assert!(coqc_out.contains("Closed under the global context"));
    });
}

#[test]
fn section8_case_studies_witness_and_kpt_oracles() {
    with_large_stack(|| {
        // 1. Case Study I: Constructive Cook-Levin & Tseitin Compilation [muIPV]
        let cook = cached_cook();
        let cook_idx = find_thm_idx(&cook.checked, "cook_levin_tseitin_witness");
        assert_eq!(cook.checked[cook_idx].actual_footprint, Footprint::mu_ipv());
        let cook_res = extract_pi2_witness(&cook.checked, cook_idx, false)
            .expect("extract cook_levin_tseitin_witness");
        assert_eq!(cook_res.params.len(), 5);

        let w_wire = nat_to_tally(3);
        let z_wire = nat_to_tally(2);
        let x_wire = nat_to_tally(0);
        let y_wire = nat_to_tally(1);
        for env_bits in [
            vec![true, true, true, false], // valid NAND gate: x=1, y=1, z=1, w=0
            vec![true, true, true, true],  // corrupted gate: w=1 != nand(1,1) -> falsified clause
            vec![false, true, false, true],
            vec![false, true, true, false],
        ] {
            let env_v = w2_val(&env_bits);
            let mut env_map = HashMap::new();
            let arg_vals = [
                env_v.clone(),
                w_wire.clone(),
                z_wire.clone(),
                x_wire.clone(),
                y_wire.clone(),
            ];
            for ((var, _), val) in cook_res.params.iter().zip(arg_vals.iter()) {
                env_map.insert(var.clone(), HVal::Base(val.clone()));
            }
            let wit = match eval_htm(&env_map, &cook_res.body) {
                HVal::Base(v) => v,
                other => panic!("expected base Clause3 witness, got {:?}", other),
            };
            assert_eq!(
                eval_delta0_fm(
                    &cook_res.matrix_ctx,
                    &[
                        wit,
                        env_v,
                        w_wire.clone(),
                        z_wire.clone(),
                        x_wire.clone(),
                        y_wire.clone(),
                    ],
                    &cook_res.matrix_fm
                ),
                Ok(true),
                "cook_levin_tseitin_witness oracle failed on {:?}",
                env_bits
            );
        }

        // 2. Case Study II: Karp-Lipton SAT Self-Reducibility & 2-Round KPT Protocol [muPV]
        let kpt = cached_kl_kpt();
        assert_eq!(kpt_max_rounds(&kpt.tree), 2);
        assert_eq!(kpt.params.len(), 2);

        let lit_0_t = lit_val(0, true);
        let lit_0_f = lit_val(0, false);
        let phi_sat = list_val(&[clause3_val(lit_0_t.clone(), lit_0_t.clone(), lit_0_t.clone())]);
        let phi_unsat = list_val(&[
            clause3_val(lit_0_t.clone(), lit_0_t.clone(), lit_0_t),
            clause3_val(lit_0_f.clone(), lit_0_f.clone(), lit_0_f),
        ]);
        let env_ff = w2_val(&[false]);
        let env_tt = w2_val(&[true]);

        // SAT instance with failing default assignment `env_ff`: Teacher supplies `env_tt`.
        let mut kpt_env_sat = HashMap::new();
        kpt_env_sat.insert(kpt.params[0].0.clone(), HVal::Base(env_ff.clone()));
        kpt_env_sat.insert(kpt.params[1].0.clone(), HVal::Base(phi_sat.clone()));
        let q_sat = Cell::new(0usize);
        let ans_sat = eval_kpt_tree(&kpt.tree, &kpt_env_sat, &|_cand| {
            q_sat.set(q_sat.get() + 1);
            env_tt.clone()
        });
        assert!(q_sat.get() >= 1 && q_sat.get() <= 2);
        assert_eq!(ans_sat, env_tt);
        assert_eq!(
            eval_delta0_fm(
                &kpt.matrix_ctx,
                &[env_tt.clone(), ans_sat, env_ff.clone(), phi_sat],
                &kpt.matrix_fm
            ),
            Ok(true)
        );

        // UNSAT instance: Teacher returns arbitrary `env_tt`, matrix holds vacuously within 2 rounds.
        let mut kpt_env_unsat = HashMap::new();
        kpt_env_unsat.insert(kpt.params[0].0.clone(), HVal::Base(env_ff.clone()));
        kpt_env_unsat.insert(kpt.params[1].0.clone(), HVal::Base(phi_unsat.clone()));
        let q_unsat = Cell::new(0usize);
        let ans_unsat = eval_kpt_tree(&kpt.tree, &kpt_env_unsat, &|_cand| {
            q_unsat.set(q_unsat.get() + 1);
            env_tt.clone()
        });
        assert!(q_unsat.get() <= 2);
        assert_eq!(
            eval_delta0_fm(
                &kpt.matrix_ctx,
                &[env_tt, ans_unsat, env_ff, phi_unsat],
                &kpt.matrix_fm
            ),
            Ok(true)
        );

        // 3. Case Study III: Verified PK -> Frege p-Simulation [muIPV]
        let psim = cached_psim();
        let psim_idx = find_thm_idx(&psim.checked, "pk_to_frege_p_simulation");
        assert_eq!(psim.checked[psim_idx].actual_footprint, Footprint::mu_ipv());
        let psim_res = extract_pi2_witness(&psim.checked, psim_idx, false)
            .expect("extract pk_to_frege_p_simulation");
        assert_eq!(psim_res.params.len(), 2);

        let psim_env = w2_val(&[true, false]);
        let dag_empty = list_val(&[]);
        let dag_valid = list_val(&[pk_step_val(false, 0), pk_step_val(true, 1)]);
        let dag_invalid = list_val(&[pk_step_val(false, 1)]);
        for dag in [dag_empty, dag_valid, dag_invalid] {
            let mut m = HashMap::new();
            m.insert(psim_res.params[0].0.clone(), HVal::Base(psim_env.clone()));
            m.insert(psim_res.params[1].0.clone(), HVal::Base(dag.clone()));
            let wit = match eval_htm(&m, &psim_res.body) {
                HVal::Base(v) => v,
                other => panic!("expected FregeDag Val, got {:?}", other),
            };
            assert_eq!(
                eval_delta0_fm(
                    &psim_res.matrix_ctx,
                    &[wit, psim_env.clone(), dag],
                    &psim_res.matrix_fm
                ),
                Ok(true)
            );
        }

        // 4. Case Study IV: Local Max-Cut in [muIS2(1)]
        let lmc_res = cached_lmc_witness();
        assert_eq!(lmc_res.params.len(), 2);

        // Star graph g = [(0, 2), (1, 2)]: from c0 = [ff, ff], 2 flips yield optimal cut [tt, tt].
        let star_g = list_val(&[edge_val(0, 2), edge_val(1, 2)]);
        for (label, g, c0, expect_tt_tt) in [
            (
                "star_climb_2steps",
                star_g.clone(),
                w2_val(&[false, false]),
                true,
            ),
            ("star_already_opt", star_g, w2_val(&[true, true]), true),
            ("empty_graph", list_val(&[]), w2_val(&[false, true]), false),
        ] {
            let mut m = HashMap::new();
            m.insert(lmc_res.params[0].0.clone(), HVal::Base(g.clone()));
            m.insert(lmc_res.params[1].0.clone(), HVal::Base(c0.clone()));
            let cut_wit = match eval_htm(&m, &lmc_res.body) {
                HVal::Base(v) => v,
                other => panic!("expected W2 cut witness, got {:?}", other),
            };
            if expect_tt_tt {
                assert_eq!(
                    decode_w2_bits(&cut_wit),
                    Some(vec![true, true]),
                    "expected optimal [tt, tt] cut for `{}`",
                    label
                );
            }
            assert_eq!(
                eval_delta0_fm(&lmc_res.matrix_ctx, &[cut_wit, g, c0], &lmc_res.matrix_fm),
                Ok(true),
                "local_max_cut oracle failed on `{}`",
                label
            );
        }
    });
}

#[test]
fn section8_live_coqc_rustc_and_python3_roundtrip() {
    with_large_stack(|| {
        let theories = default_rocq_theories_dir();
        let tmp_dir = unique_tmp_dir("live_toolchains");

        let cook = cached_cook();
        let kl = cached_kl();
        let psim = cached_psim();
        let lmc = cached_lmc();

        // 1. S-expression roundtrip + live coqc verification on transitive theorem-closure slices
        //    covering all 4 Section 8 case studies and all 3 footprint regimes ([muIPV], [muPV], [muIS2(1)]).
        for (label, mod_name, entries) in [
            (
                "cook_levin_tseitin",
                "cook_levin_tseitin_slice",
                slice_named_closure(
                    cook,
                    &[
                        "nand_tree_mirror_invariant",
                        "tseitin_not_contains_clause0",
                        "gate_leaf_neq_node",
                    ],
                ),
            ),
            (
                "karp_lipton_kpt",
                "karp_lipton_kpt_slice",
                slice_named_closure(kl, &["self_red_local_err_sound", "karp_lipton_sat_kpt"]),
            ),
            (
                "p_simulation_pk_frege",
                "p_simulation_pk_frege_slice",
                slice_named_closure(psim, &["step_compile_valid"]),
            ),
            (
                "local_max_cut",
                "local_max_cut_slice",
                slice_named_closure(lmc, &["local_max_cut_climb"]),
            ),
        ] {
            let sexpr = print_module(mod_name, &entries);
            let (rt_name, rt_entries) = parse_module(&sexpr)
                .unwrap_or_else(|e| panic!("S-expr roundtrip parse failed on `{}`: {}", label, e));
            assert_eq!(rt_name, mod_name);
            let rt_checked = check_module(&rt_entries)
                .unwrap_or_else(|e| panic!("S-expr roundtrip check failed on `{}`: {}", label, e));
            assert_eq!(rt_checked.len(), entries.len());

            let rocq_src = export_module_to_rocq(mod_name, &entries)
                .unwrap_or_else(|e| panic!("Rocq export failed on `{}`: {}", label, e));
            let coqc_out = verify_with_coqc(&rocq_src, &theories)
                .unwrap_or_else(|e| panic!("live coqc failed on `{}`: {}", label, e));
            assert!(
                coqc_out.contains("Closed under the global context"),
                "missing global closure confirmation on `{}`:\n{}",
                label,
                coqc_out
            );
        }

        // 2. Bundled Rust & Python 3 codegen for cached Local Max-Cut (`[muIS2(1)]`) + KPT (`[muPV]`).
        let bundle = vec![
            ExtractedArtifact::Witness(cached_lmc_witness().clone()),
            ExtractedArtifact::Kpt(cached_kl_kpt().clone()),
        ];

        let bundle_rs = emit_target(TargetLang::Rust, "section8_bundle", &bundle, &[]);
        let driver_rs = format!(
            "{}\n\nfn main() {{\n\
             \tlet nil_edge = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));\n\
             \tlet cons_edge = |u: usize, v: usize, tl: Val| -> Val {{\n\
             \t\tlet e = Val::Pair(Box::new(nat_to_tally(u)), Box::new(nat_to_tally(v)));\n\
             \t\tVal::Fold(Box::new(Val::Inr(Box::new(Val::Pair(Box::new(e), Box::new(tl))))))\n\
             \t}};\n\
             \tlet star_g = cons_edge(0, 2, cons_edge(1, 2, nil_edge));\n\
             \tlet nil_w2 = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));\n\
             \tlet cons_w2 = |b: bool, tl: Val| -> Val {{ Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(Box::new(bool_to_two(b)), Box::new(tl)))))) }};\n\
             \tlet c0 = cons_w2(false, cons_w2(false, nil_w2.clone()));\n\
             \tlet cut = extract_local_max_cut_search(star_g, c0);\n\
             \tlet bits = match &cut {{\n\
             \t\tVal::Fold(f1) => match f1.as_ref() {{\n\
             \t\t\tVal::Inr(p1) => match p1.as_ref() {{\n\
             \t\t\t\tVal::Pair(b0, t1) => match t1.as_ref() {{\n\
             \t\t\t\t\tVal::Fold(f2) => match f2.as_ref() {{\n\
             \t\t\t\t\t\tVal::Inr(p2) => match p2.as_ref() {{\n\
             \t\t\t\t\t\t\tVal::Pair(b1, _) => (two_to_bool(b0), two_to_bool(b1)),\n\
             \t\t\t\t\t\t\t_ => (None, None),\n\
             \t\t\t\t\t\t}},\n\
             \t\t\t\t\t\t_ => (None, None),\n\
             \t\t\t\t\t}},\n\
             \t\t\t\t\t_ => (None, None),\n\
             \t\t\t\t}},\n\
             \t\t\t\t_ => (None, None),\n\
             \t\t\t}},\n\
             \t\t\t_ => (None, None),\n\
             \t\t}},\n\
             \t\t_ => (None, None),\n\
             \t}};\n\
             \tassert_eq!(bits, (Some(true), Some(true)));\n\
             \tassert_eq!(KARP_LIPTON_SAT_KPT_MAX_ROUNDS, 2);\n\
             \tlet env_ff = cons_w2(false, nil_w2.clone());\n\
             \tlet env_tt = cons_w2(true, nil_w2.clone());\n\
             \tlet lit_t = Val::Pair(Box::new(nat_to_tally(0)), Box::new(bool_to_two(true)));\n\
             \tlet clause = Val::Pair(Box::new(lit_t.clone()), Box::new(Val::Pair(Box::new(lit_t.clone()), Box::new(lit_t))));\n\
             \tlet phi_sat = Val::Fold(Box::new(Val::Inr(Box::new(Val::Pair(Box::new(clause), Box::new(nil_w2))))));\n\
             \tlet q = std::cell::Cell::new(0usize);\n\
             \tlet teacher = |_cand: &Val| -> Val {{ q.set(q.get() + 1); env_tt.clone() }};\n\
             \tlet ans = extract_karp_lipton_sat_kpt_kpt(env_ff, phi_sat, &teacher);\n\
             \tassert!(q.get() <= KARP_LIPTON_SAT_KPT_MAX_ROUNDS);\n\
             \tassert_eq!(ans, env_tt);\n\
             \tprintln!(\"PHASE6_SECTION8_RUST_OK\");\n\
             }}\n",
            bundle_rs
        );
        let rs_path = tmp_dir.join("bundle_driver.rs");
        let bin_path = tmp_dir.join("bundle_driver");
        fs::write(&rs_path, driver_rs).expect("write bundled Rust driver");
        let rc_out = Command::new("rustc")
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
            .expect("compile bundled Rust driver");
        assert!(
            rc_out.status.success(),
            "bundled rustc failed:\n{}",
            String::from_utf8_lossy(&rc_out.stderr)
        );
        let run_rs = Command::new(&bin_path)
            .output()
            .expect("run bundled Rust binary");
        assert!(
            run_rs.status.success()
                && String::from_utf8_lossy(&run_rs.stdout).contains("PHASE6_SECTION8_RUST_OK"),
            "bundled Rust binary failed:\n{}",
            String::from_utf8_lossy(&run_rs.stderr)
        );

        let bundle_py = emit_target(TargetLang::Python, "section8_bundle", &bundle, &[]);
        let driver_py = format!(
            "{}\n\nif __name__ == \"__main__\":\n\
             \tnil = (\"fold\", (\"inl\", (\"unit\",)))\n\
             \tcons_e = lambda u, v, tl: (\"fold\", (\"inr\", (\"pair\", (\"pair\", nat_to_tally(u), nat_to_tally(v)), tl)))\n\
             \tcons_b = lambda b, tl: (\"fold\", (\"inr\", (\"pair\", bool_to_two(b), tl)))\n\
             \tstar_g = cons_e(0, 2, cons_e(1, 2, nil))\n\
             \tc0 = cons_b(False, cons_b(False, nil))\n\
             \tcut = extract_local_max_cut_search(star_g, c0)\n\
             \tassert two_to_bool(cut[1][1][1]) is True and two_to_bool(cut[1][1][2][1][1][1]) is True\n\
             \tassert KARP_LIPTON_SAT_KPT_MAX_ROUNDS == 2\n\
             \tenv_ff = cons_b(False, nil)\n\
             \tenv_tt = cons_b(True, nil)\n\
             \tlit_t = (\"pair\", nat_to_tally(0), bool_to_two(True))\n\
             \tclause = (\"pair\", lit_t, (\"pair\", lit_t, lit_t))\n\
             \tphi_sat = (\"fold\", (\"inr\", (\"pair\", clause, nil)))\n\
             \tqueries = [0]\n\
             \tdef teacher(_cand):\n\
             \t\tqueries[0] += 1\n\
             \t\treturn env_tt\n\
             \tans = extract_karp_lipton_sat_kpt_kpt(env_ff, phi_sat, teacher)\n\
             \tassert queries[0] <= KARP_LIPTON_SAT_KPT_MAX_ROUNDS and ans == env_tt\n\
             \tprint(\"PHASE6_SECTION8_PY_OK\")\n",
            bundle_py
        );
        let py_path = tmp_dir.join("bundle_driver.py");
        fs::write(&py_path, driver_py).expect("write bundled Python driver");
        let run_py = Command::new("python3")
            .arg(py_path.to_str().unwrap())
            .output()
            .expect("run bundled Python script");
        assert!(
            run_py.status.success()
                && String::from_utf8_lossy(&run_py.stdout).contains("PHASE6_SECTION8_PY_OK"),
            "bundled Python failed:\n{}",
            String::from_utf8_lossy(&run_py.stderr)
        );

        let _ = fs::remove_dir_all(&tmp_dir);
    });
}

#[test]
fn adversarial_tactic_and_tier_rejections() {
    with_large_stack(|| {
        let bad_cases: &[(&str, &str)] = &[
            (
                "decide_non_delta0",
                "module bad1\ntheorem t : (forall (x : N1), x = x) [muIPV] := by { decide }\n",
            ),
            (
                "decide_open_var",
                "module bad2\ntheorem t (x : N1) : x = x [muIPV] := by { decide }\n",
            ),
            (
                "decide_false_ground",
                "module bad3\ntheorem t : 2 + 2 = 5 [muIPV] := by { decide }\n",
            ),
            (
                "decide_oversized_bound",
                "module bad4\ntheorem t : (forall (x : N1 <= 260), x <= 260) [muIPV] := by { decide }\n",
            ),
            (
                "sub_auto_false",
                "module bad5\ntheorem t (x : N1) : succ(x) <= x [muIPV] := by { sub_auto }\n",
            ),
            (
                "contradiction_consistent",
                "module bad6\ntheorem t (x : N1) : x = 0 [muIPV] := by { contradiction }\n",
            ),
            (
                "discriminate_consistent",
                "module bad7\ntheorem t (x : N1) : x = 0 [muIPV] := by { discriminate }\n",
            ),
            (
                "tree_ind_non_tree",
                "module bad8\ntheorem t (x : N1) : x = x [muIPV] := by {\n  tree_ind x {\n    leaf => refl\n  | node l r ihl ihr => refl\n  }\n}\n",
            ),
        ];

        for &(label, src) in bad_cases {
            assert!(
                parse_and_elaborate_mupv(src).is_err(),
                "adversarial case `{}` unexpectedly succeeded",
                label
            );
        }

        // KPT extraction MUST reject [muIS2(1)] induction tier (`local_max_cut_search`).
        let lmc = cached_lmc();
        let lmc_idx = find_thm_idx(&lmc.checked, "local_max_cut_search");
        let kpt_err = extract_kpt_protocol(&lmc.checked, lmc_idx)
            .expect_err("extract_kpt_protocol must reject [muIS2(1)] theorem");
        assert!(
            kpt_err.contains("Delta0") || kpt_err.contains("muIS^1_2"),
            "unexpected KPT tier rejection message: {}",
            kpt_err
        );
    });
}
