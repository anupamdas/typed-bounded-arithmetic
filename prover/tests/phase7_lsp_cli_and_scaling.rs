use std::fs;
use std::io::{BufReader, BufWriter};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use polly_prover::extract::{
    check_cproof_entry, eval_htm, extract_pi2_witness, translate_single_thm, CProof, HVal,
};
use polly_prover::kernel::{Ctx, KFm};
use polly_prover::lsp::{parse_json, read_lsp_message, write_lsp_message, JsonVal};
use polly_prover::rocq_bridge::{
    default_rocq_theories_dir, export_module_to_rocq, slice_module_by_names,
    slice_module_closure, verify_with_coqc,
};
use polly_prover::semantics::{eval_delta0_fm, nat_to_tally};
use polly_prover::surface::load_and_elaborate_polly_file;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn unique_tmp_dir(tag: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "polly_phase7_{}_{}_{}",
        tag,
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create phase7 temp dir");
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
        .expect("spawn phase7 thread with 64 MiB stack")
        .join()
        .expect("phase7 thread panicked")
}

fn examples_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples")
}

#[test]
fn targeted_rocq_slicing_and_linear_export_coqc() {
    with_large_stack(|| {
        let ex = examples_dir();
        let theories = default_rocq_theories_dir();
        let tmp = unique_tmp_dir("rocq_slice");

        // 1. Multi-lemma transitive closure + remapping + linear Local Definition emission + coqc.
        let showcase_path = ex.join("extraction_showcase.polly");
        let ex_mod = load_and_elaborate_polly_file(&showcase_path, &[])
            .expect("load extraction_showcase.polly");

        let sliced_dnw = slice_module_by_names(
            &ex_mod.entries,
            ex_mod.root_start_idx,
            &["double_norm_witness".to_string()],
        )
        .expect("slice double_norm_witness");
        assert_eq!(sliced_dnw.len(), 2);
        assert!(sliced_dnw.len() < ex_mod.entries.len());
        let dnw_coq =
            export_module_to_rocq("dnw_slice", &sliced_dnw).expect("export dnw slice");
        assert!(dnw_coq.contains("Local Definition exported_thm_0 : kthm_entry :="));
        assert!(dnw_coq.contains("Local Definition exported_thm_1 : kthm_entry :="));
        assert!(dnw_coq.contains(
            "Definition exported_module : list kthm_entry := [\n  exported_thm_0;\n  exported_thm_1\n]."
        ));
        let dnw_out = verify_with_coqc(&dnw_coq, &theories).expect("coqc on dnw slice");
        assert!(dnw_out.contains("Closed under the global context"));

        let sliced_mono = slice_module_by_names(
            &ex_mod.entries,
            ex_mod.root_start_idx,
            &["n1_sub_succ_mono".to_string()],
        )
        .expect("slice 4-lemma n1_sub_succ_mono chain");
        assert_eq!(sliced_mono.len(), 4);
        assert!(sliced_mono.len() < ex_mod.entries.len());
        export_module_to_rocq("mono_slice", &sliced_mono).expect("export mono slice");

        // 2. Cross-module 4-stdlib-import slicing via CLI `--theorem <name> --verify`.
        let bin = env!("CARGO_BIN_EXE_polly");
        let kl_path = ex.join("karp_lipton_kpt.polly");
        let kl_v_path = tmp.join("kl_slice.v");
        let cli_kl = Command::new(bin)
            .args([
                "export-rocq",
                kl_path.to_str().unwrap(),
                "--theorem",
                "karp_lipton_sat_kpt",
                "-o",
                kl_v_path.to_str().unwrap(),
                "--verify",
                "--rocq-theories",
                theories.to_str().unwrap(),
            ])
            .output()
            .expect("run polly export-rocq --theorem karp_lipton_sat_kpt --verify");
        assert!(
            cli_kl.status.success(),
            "CLI export-rocq failed:\n{}",
            String::from_utf8_lossy(&cli_kl.stderr)
        );
        assert!(String::from_utf8_lossy(&cli_kl.stdout).contains("Closed under the global context"));
        let kl_coq = fs::read_to_string(&kl_v_path).expect("read exported kl_slice.v");
        assert!(kl_coq.contains("Local Definition exported_thm_0 : kthm_entry :="));
        assert!(kl_coq.contains(
            "Definition exported_module : list kthm_entry := [\n  exported_thm_0\n]."
        ));

        // 3. Adversarial rejections: empty target list, unknown theorem, out-of-bounds index.
        assert!(slice_module_by_names(&ex_mod.entries, ex_mod.root_start_idx, &[]).is_err());
        assert!(slice_module_by_names(
            &ex_mod.entries,
            ex_mod.root_start_idx,
            &["does_not_exist".to_string()]
        )
        .is_err());
        assert!(slice_module_closure(&ex_mod.entries, &[99999]).is_err());

        let cli_bad = Command::new(bin)
            .args([
                "export-rocq",
                showcase_path.to_str().unwrap(),
                "--theorem",
                "does_not_exist",
            ])
            .output()
            .expect("run CLI export-rocq with missing theorem");
        assert!(!cli_bad.status.success());

        let _ = fs::remove_dir_all(&tmp);
    });
}

#[test]
fn unit_witness_dialectica_scaling_and_cproof_soundness() {
    with_large_stack(|| {
        let ex = examples_dir();

        // 1. Both direct and \neg\neg-translated paths succeed with Unit-witness short-circuit
        //    and satisfy eval_delta0_fm over standard-model inputs.
        let ex_mod = load_and_elaborate_polly_file(&ex.join("extraction_showcase.polly"), &[])
            .expect("load extraction_showcase.polly");

        for thm_name in ["pred_decomp", "double_norm_witness"] {
            let idx = ex_mod
                .checked
                .iter()
                .position(|t| t.name == thm_name)
                .unwrap_or_else(|| panic!("missing theorem `{}`", thm_name));

            for force_nn in [false, true] {
                let res = extract_pi2_witness(&ex_mod.checked, idx, force_nn).unwrap_or_else(
                    |e| panic!("extract `{}` (force_nn={}) failed: {}", thm_name, force_nn, e),
                );
                assert_eq!(res.used_neg_trans, force_nn);
                assert_eq!(res.params.len(), 1);
                for n in 0..=6 {
                    let n_val = nat_to_tally(n);
                    let mut m = std::collections::HashMap::new();
                    m.insert(res.params[0].0.clone(), HVal::Base(n_val.clone()));
                    let wit = match eval_htm(&m, &res.body) {
                        HVal::Base(v) => v,
                        other => panic!("expected N1 Base value, got {:?}", other),
                    };
                    assert_eq!(
                        eval_delta0_fm(&res.matrix_ctx, &[wit, n_val], &res.matrix_fm),
                        Ok(true),
                        "{} matrix failed for n={} (force_nn={})",
                        thm_name,
                        n,
                        force_nn
                    );
                }
            }
        }

        // 2. Unit-witness short-circuit NEVER skips CProof self-checking:
        //    tampering a Unit-witness helper's CProof must still be rejected.
        let helper_idx = ex_mod
            .checked
            .iter()
            .position(|t| t.name == "n1_sub_succ_mono")
            .expect("n1_sub_succ_mono helper index");
        let env_sigs: Vec<(Ctx, KFm)> = ex_mod
            .checked
            .iter()
            .map(|t| (t.ctx.clone(), t.goal.clone()))
            .collect();
        let mut c_entry = translate_single_thm(&ex_mod.checked, helper_idx, true)
            .expect("neg_trans n1_sub_succ_mono");
        check_cproof_entry(&env_sigs, &c_entry).expect("valid CProof must pass self-check");

        c_entry.proof = CProof::Hyp(999);
        assert!(
            check_cproof_entry(&env_sigs, &c_entry).is_err(),
            "tampered CProof::Hyp(999) on Unit-witness lemma must be rejected"
        );
        c_entry.proof = CProof::TopI;
        assert!(
            check_cproof_entry(&env_sigs, &c_entry).is_err(),
            "tampered CProof::TopI on Unit-witness lemma must be rejected"
        );
    });
}

#[test]
fn cli_inspect_bounds_and_contextual_eval() {
    let tmp = unique_tmp_dir("cli");
    let hole_file = tmp.join("hole_demo.polly");
    let err_file = tmp.join("err_demo.polly");
    let bin = env!("CARGO_BIN_EXE_polly");

    let hole_src = r#"module hole_demo
import std.bool

rec def flip_bits (w : W2) : W2 bounded_by w :=
  match w {
    nil => nil[Two]
  | cons h t rec => cons(bnot(h), rec)
  }

theorem [IPV] bnot_id (b : Two) : bnot(bnot(b)) = b := by {
  exact bnot_involutive(b)
}

theorem [IPV] work_in_progress (b : Two) : band(b, tt) = b := by {
  ?todo
}
"#;
    fs::write(&hole_file, hole_src).expect("write hole_demo.polly");

    let err_src = r#"module err_demo
import std.bool

theorem [IPV] broken (b : Two) : bnot(b) = b := by {
  refl
}
"#;
    fs::write(&err_file, err_src).expect("write err_demo.polly");

    // 1. `polly inspect --json` on file with goal hole -> exit 0 with hole payload + bounds.
    let ins_hole = Command::new(bin)
        .args(["inspect", hole_file.to_str().unwrap(), "--json"])
        .output()
        .expect("run polly inspect --json on hole_demo.polly");
    assert!(
        ins_hole.status.success(),
        "inspect with holes only must exit 0:\n{}",
        String::from_utf8_lossy(&ins_hole.stderr)
    );
    let hole_json = parse_json(&String::from_utf8_lossy(&ins_hole.stdout))
        .expect("parse inspect --json output");
    assert_eq!(hole_json.get("module").and_then(|v| v.as_str()), Some("hole_demo"));
    assert_eq!(hole_json.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        hole_json.get("errors").and_then(|v| v.as_arr()).map(|a| a.len()),
        Some(0)
    );
    let holes_arr = hole_json
        .get("holes")
        .and_then(|v| v.as_arr())
        .expect("holes array");
    assert_eq!(holes_arr.len(), 1);
    assert_eq!(holes_arr[0].get("label").and_then(|v| v.as_str()), Some("todo"));
    assert_eq!(
        holes_arr[0].get("theorem").and_then(|v| v.as_str()),
        Some("work_in_progress")
    );
    let defs_arr = hole_json
        .get("defs")
        .and_then(|v| v.as_arr())
        .expect("defs array");
    assert_eq!(defs_arr[0].get("name").and_then(|v| v.as_str()), Some("flip_bits"));
    assert!(defs_arr[0]
        .get("size_poly")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .contains("|w|"));

    // 2. `polly inspect --json` on broken file -> nonzero exit + error diagnostic JSON.
    let ins_err = Command::new(bin)
        .args(["inspect", err_file.to_str().unwrap(), "--json"])
        .output()
        .expect("run polly inspect --json on err_demo.polly");
    assert!(!ins_err.status.success(), "inspect with errors must exit nonzero");
    let err_json = parse_json(&String::from_utf8_lossy(&ins_err.stdout))
        .expect("parse error inspect --json output");
    let errs_arr = err_json
        .get("errors")
        .and_then(|v| v.as_arr())
        .expect("errors array");
    assert!(!errs_arr.is_empty());

    // 3. `polly bounds <file.polly> --def ... --json` with named polynomials.
    let psim_path = examples_dir().join("p_simulation_pk_frege.polly");
    let bnd_def = Command::new(bin)
        .args([
            "bounds",
            psim_path.to_str().unwrap(),
            "--def",
            "compile_pk_to_frege",
            "--json",
        ])
        .output()
        .expect("run polly bounds --def compile_pk_to_frege --json");
    assert!(
        bnd_def.status.success(),
        "bounds --def failed:\n{}",
        String::from_utf8_lossy(&bnd_def.stderr)
    );
    let bnd_json =
        parse_json(&String::from_utf8_lossy(&bnd_def.stdout)).expect("parse bounds --json");
    let bdefs = bnd_json
        .get("defs")
        .and_then(|v| v.as_arr())
        .expect("bounds defs array");
    assert_eq!(bdefs.len(), 1);
    assert_eq!(
        bdefs[0].get("name").and_then(|v| v.as_str()),
        Some("compile_pk_to_frege")
    );
    assert_eq!(bdefs[0].get("is_rec_def").and_then(|v| v.as_bool()), Some(true));
    assert!(bdefs[0]
        .get("size_poly")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .contains("|d|"));

    // 4. Module-scoped `polly eval <file.polly> --expr <term>` & `polly bounds <file.polly> --expr <term>`.
    let lmc_path = examples_dir().join("local_max_cut.polly");
    let eval_ec = Command::new(bin)
        .args([
            "eval",
            lmc_path.to_str().unwrap(),
            "--expr",
            "edge_count(cons((0, 1), cons((1, 2), nil[Edge])))",
        ])
        .output()
        .expect("run contextual polly eval");
    assert!(
        eval_ec.status.success(),
        "contextual eval failed:\n{}",
        String::from_utf8_lossy(&eval_ec.stderr)
    );
    assert!(String::from_utf8_lossy(&eval_ec.stdout).contains("value: 2 (tally numeral"));

    let eval_cw = Command::new(bin)
        .args([
            "eval",
            lmc_path.to_str().unwrap(),
            "--expr",
            "cut_weight(cons(ff, cons(tt, nil[Two])), cons((0, 1), nil[Edge]))",
        ])
        .output()
        .expect("run contextual cut_weight eval");
    assert!(
        eval_cw.status.success(),
        "contextual cut_weight eval failed:\n{}",
        String::from_utf8_lossy(&eval_cw.stderr)
    );
    assert!(String::from_utf8_lossy(&eval_cw.stdout).contains("value: 1 (tally numeral"));

    let bnd_expr = Command::new(bin)
        .args([
            "bounds",
            lmc_path.to_str().unwrap(),
            "--expr",
            "cut_weight(cons(ff, cons(tt, nil[Two])), cons((0, 1), nil[Edge]))",
            "--json",
        ])
        .output()
        .expect("run contextual bounds --expr --json");
    assert!(bnd_expr.status.success());
    let be_json =
        parse_json(&String::from_utf8_lossy(&bnd_expr.stdout)).expect("parse bounds --expr json");
    let cs = be_json
        .get("closed_size")
        .and_then(|v| v.as_usize())
        .expect("closed_size");
    let sb = be_json
        .get("size_bound")
        .and_then(|v| v.as_usize())
        .expect("size_bound");
    assert!(cs <= sb);

    let eval_hole = Command::new(bin)
        .args([
            "eval",
            hole_file.to_str().unwrap(),
            "--expr",
            "flip_bits(cons(tt, cons(ff, nil[Two])))",
        ])
        .output()
        .expect("run contextual polly eval on hole_demo.polly");
    assert!(
        eval_hole.status.success(),
        "contextual eval on hole_demo failed:\n{}",
        String::from_utf8_lossy(&eval_hole.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn zero_dep_lsp_stdio_diagnostics_hover_and_symbols() {
    let tmp = unique_tmp_dir("lsp");
    let doc_path = tmp.join("lsp_demo.polly");
    let doc_uri = format!("file://{}", doc_path.display());
    let bin = env!("CARGO_BIN_EXE_polly");

    let mut child = Command::new(bin)
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn polly lsp");

    let mut writer = BufWriter::new(child.stdin.take().expect("lsp stdin"));
    let mut reader = BufReader::new(child.stdout.take().expect("lsp stdout"));

    let send = |w: &mut BufWriter<std::process::ChildStdin>, v: JsonVal| {
        write_lsp_message(w, &v.to_json_string()).expect("write LSP frame");
    };
    let recv = |r: &mut BufReader<std::process::ChildStdout>| -> JsonVal {
        let raw = read_lsp_message(r)
            .expect("read LSP frame")
            .expect("unexpected EOF from polly lsp");
        parse_json(&raw).expect("parse LSP JSON response")
    };

    // 1. initialize + initialized
    send(
        &mut writer,
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("id", JsonVal::Int(1)),
            ("method", JsonVal::Str("initialize".to_string())),
            ("params", JsonVal::obj(vec![])),
        ]),
    );
    let init_resp = recv(&mut reader);
    assert_eq!(init_resp.get("id").and_then(|v| v.as_i64()), Some(1));
    let caps = init_resp
        .get("result")
        .and_then(|r| r.get("capabilities"))
        .expect("capabilities");
    assert_eq!(
        caps.get("hoverProvider").and_then(|v| v.as_bool()),
        Some(true)
    );
    assert_eq!(
        caps.get("documentSymbolProvider").and_then(|v| v.as_bool()),
        Some(true)
    );
    assert_eq!(
        caps.get("textDocumentSync")
            .and_then(|s| s.get("change"))
            .and_then(|v| v.as_i64()),
        Some(1)
    );
    send(
        &mut writer,
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("method", JsonVal::Str("initialized".to_string())),
            ("params", JsonVal::obj(vec![])),
        ]),
    );

    // 2. didOpen with hole `?todo`
    let doc_with_hole = "\
module lsp_demo
import std.bool

rec def flip_len (w : W2) : N1 bounded_by w :=
  match w {
    nil => 0
  | cons h t rec => succ(rec)
  }

theorem [IPV] complete_bnot (b : Two) : bnot(bnot(b)) = b := by {
  exact bnot_involutive(b)
}

theorem [IPV] hole_thm (b : Two) : band(b, tt) = b := by {
  ?todo
}
";
    send(
        &mut writer,
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("method", JsonVal::Str("textDocument/didOpen".to_string())),
            (
                "params",
                JsonVal::obj(vec![(
                    "textDocument",
                    JsonVal::obj(vec![
                        ("uri", JsonVal::Str(doc_uri.clone())),
                        ("languageId", JsonVal::Str("polly".to_string())),
                        ("version", JsonVal::Int(1)),
                        ("text", JsonVal::Str(doc_with_hole.to_string())),
                    ]),
                )]),
            ),
        ]),
    );
    let diag_open = recv(&mut reader);
    assert_eq!(
        diag_open.get("method").and_then(|v| v.as_str()),
        Some("textDocument/publishDiagnostics")
    );
    let open_diags = diag_open
        .get("params")
        .and_then(|p| p.get("diagnostics"))
        .and_then(|d| d.as_arr())
        .expect("open diagnostics");
    assert_eq!(open_diags.len(), 1);
    assert_eq!(open_diags[0].get("severity").and_then(|v| v.as_i64()), Some(3));
    assert!(open_diags[0]
        .get("message")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .contains("todo"));

    // 3. Hover on `?todo` (line 14, col 3 -> 0-indexed line 14, char 3)
    send(
        &mut writer,
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("id", JsonVal::Int(2)),
            ("method", JsonVal::Str("textDocument/hover".to_string())),
            (
                "params",
                JsonVal::obj(vec![
                    (
                        "textDocument",
                        JsonVal::obj(vec![("uri", JsonVal::Str(doc_uri.clone()))]),
                    ),
                    (
                        "position",
                        JsonVal::obj(vec![
                            ("line", JsonVal::Int(14)),
                            ("character", JsonVal::Int(3)),
                        ]),
                    ),
                ]),
            ),
        ]),
    );
    let hover_hole = recv(&mut reader);
    let hh_val = hover_hole
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(|v| v.as_str())
        .expect("hole hover markdown");
    assert!(hh_val.contains("?todo") && hh_val.contains("hole_thm"));

    // 4. Hover on `flip_len` (line 3, col 9)
    send(
        &mut writer,
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("id", JsonVal::Int(3)),
            ("method", JsonVal::Str("textDocument/hover".to_string())),
            (
                "params",
                JsonVal::obj(vec![
                    (
                        "textDocument",
                        JsonVal::obj(vec![("uri", JsonVal::Str(doc_uri.clone()))]),
                    ),
                    (
                        "position",
                        JsonVal::obj(vec![
                            ("line", JsonVal::Int(3)),
                            ("character", JsonVal::Int(10)),
                        ]),
                    ),
                ]),
            ),
        ]),
    );
    let hover_def = recv(&mut reader);
    let hd_val = hover_def
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(|v| v.as_str())
        .expect("def hover markdown");
    assert!(hd_val.contains("Theorem 2.11 size bound") && hd_val.contains("|w|"));

    // 5. Hover on `complete_bnot` (line 9, col 10)
    send(
        &mut writer,
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("id", JsonVal::Int(4)),
            ("method", JsonVal::Str("textDocument/hover".to_string())),
            (
                "params",
                JsonVal::obj(vec![
                    (
                        "textDocument",
                        JsonVal::obj(vec![("uri", JsonVal::Str(doc_uri.clone()))]),
                    ),
                    (
                        "position",
                        JsonVal::obj(vec![
                            ("line", JsonVal::Int(9)),
                            ("character", JsonVal::Int(10)),
                        ]),
                    ),
                ]),
            ),
        ]),
    );
    let hover_thm = recv(&mut reader);
    let ht_val = hover_thm
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(|v| v.as_str())
        .expect("theorem hover markdown");
    assert!(ht_val.contains("Actual footprint") && ht_val.contains("Extractable"));

    // 6. documentSymbol
    send(
        &mut writer,
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("id", JsonVal::Int(5)),
            (
                "method",
                JsonVal::Str("textDocument/documentSymbol".to_string()),
            ),
            (
                "params",
                JsonVal::obj(vec![(
                    "textDocument",
                    JsonVal::obj(vec![("uri", JsonVal::Str(doc_uri.clone()))]),
                )]),
            ),
        ]),
    );
    let sym_resp = recv(&mut reader);
    let syms = sym_resp
        .get("result")
        .and_then(|v| v.as_arr())
        .expect("symbols array");
    assert!(syms
        .iter()
        .any(|s| s.get("name").and_then(|v| v.as_str()) == Some("flip_len")
            && s.get("kind").and_then(|v| v.as_i64()) == Some(12)));
    assert!(syms
        .iter()
        .any(|s| s.get("name").and_then(|v| v.as_str()) == Some("complete_bnot")
            && s.get("kind").and_then(|v| v.as_i64()) == Some(6)));

    // 7. didChange with error -> severity 1 diagnostic
    let doc_broken = "\
module lsp_demo
import std.bool

theorem [IPV] bad (b : Two) : bnot(b) = b := by {
  refl
}
";
    send(
        &mut writer,
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("method", JsonVal::Str("textDocument/didChange".to_string())),
            (
                "params",
                JsonVal::obj(vec![
                    (
                        "textDocument",
                        JsonVal::obj(vec![
                            ("uri", JsonVal::Str(doc_uri.clone())),
                            ("version", JsonVal::Int(2)),
                        ]),
                    ),
                    (
                        "contentChanges",
                        JsonVal::Arr(vec![JsonVal::obj(vec![(
                            "text",
                            JsonVal::Str(doc_broken.to_string()),
                        )])]),
                    ),
                ]),
            ),
        ]),
    );
    let diag_err = recv(&mut reader);
    let err_list = diag_err
        .get("params")
        .and_then(|p| p.get("diagnostics"))
        .and_then(|d| d.as_arr())
        .expect("error diagnostics");
    assert_eq!(err_list.len(), 1);
    assert_eq!(err_list[0].get("severity").and_then(|v| v.as_i64()), Some(1));

    // 8. didChange fixing cleanly -> 0 diagnostics
    let doc_fixed = "\
module lsp_demo
import std.bool

theorem [IPV] hole_thm (b : Two) : band(b, tt) = b := by {
  cases b {
    ff => simp_eq
  | tt => simp_eq
  }
}
";
    send(
        &mut writer,
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("method", JsonVal::Str("textDocument/didChange".to_string())),
            (
                "params",
                JsonVal::obj(vec![
                    (
                        "textDocument",
                        JsonVal::obj(vec![
                            ("uri", JsonVal::Str(doc_uri.clone())),
                            ("version", JsonVal::Int(3)),
                        ]),
                    ),
                    (
                        "contentChanges",
                        JsonVal::Arr(vec![JsonVal::obj(vec![(
                            "text",
                            JsonVal::Str(doc_fixed.to_string()),
                        )])]),
                    ),
                ]),
            ),
        ]),
    );
    let diag_fixed = recv(&mut reader);
    let fixed_list = diag_fixed
        .get("params")
        .and_then(|p| p.get("diagnostics"))
        .and_then(|d| d.as_arr())
        .expect("fixed diagnostics");
    assert!(fixed_list.is_empty());

    // 9. Unknown request -> -32601
    send(
        &mut writer,
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("id", JsonVal::Int(99)),
            ("method", JsonVal::Str("polly/nonexistent".to_string())),
        ]),
    );
    let unk_resp = recv(&mut reader);
    assert_eq!(
        unk_resp
            .get("error")
            .and_then(|e| e.get("code"))
            .and_then(|v| v.as_i64()),
        Some(-32601)
    );

    // 10. shutdown + exit
    send(
        &mut writer,
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("id", JsonVal::Int(100)),
            ("method", JsonVal::Str("shutdown".to_string())),
        ]),
    );
    let shut_resp = recv(&mut reader);
    assert_eq!(shut_resp.get("result"), Some(&JsonVal::Null));
    send(
        &mut writer,
        JsonVal::obj(vec![
            ("jsonrpc", JsonVal::Str("2.0".to_string())),
            ("method", JsonVal::Str("exit".to_string())),
        ]),
    );
    drop(writer);
    let status = child.wait().expect("wait polly lsp");
    assert!(status.success(), "polly lsp exited with {:?}", status.code());

    let _ = fs::remove_dir_all(&tmp);
}
