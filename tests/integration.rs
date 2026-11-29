use plumb::catalogue::{CatalogueError, parse_json_strict};
use plumb::domain::{Disposition, RefusalReason};
use plumb::runner::{run_audit, validate_catalogue_dir};
use plumb::syntax::elab::ElabDisposition;
use plumb::syntax::{SyntaxVariant, elaborate_module, parse_plumb};
use serde::Deserialize;
use std::fs;
use std::path::{Path, PathBuf};
use tempfile::tempdir;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

#[derive(Debug, Deserialize)]
struct BenchmarkManifest {
    schema_version: String,
    cases: Vec<BenchmarkCase>,
}

#[derive(Debug, Deserialize)]
struct BenchmarkCase {
    id: String,
    spec: String,
    obligation: String,
    expected_class: String,
    expected_refusal: Option<RefusalReason>,
}

#[test]
fn catalogue_validates_with_locked_hashes() {
    let cat = validate_catalogue_dir(&repo_root().join("catalogue"))
        .expect("catalogue must validate cleanly");
    assert_eq!(cat.entries.len(), 4);
    assert_eq!(cat.scopes.len(), 1);
    assert_eq!(cat.axes.len(), 1);
}

#[test]
fn duplicate_json_keys_are_rejected() {
    let raw = br#"{"a": 1, "a": 2}"#;
    let err = parse_json_strict::<serde_json::Value>(raw, "dup.json")
        .expect_err("duplicate keys must be rejected");
    assert!(matches!(err, CatalogueError::DuplicateJsonKey { key, .. } if key == "a"));
}

#[test]
fn benchmark_manifest_matches_all_cases_without_silent_skips() {
    let root = repo_root();
    let raw = fs::read(root.join("tests/benchmark/manifest.json")).unwrap();
    let manifest: BenchmarkManifest = parse_json_strict(&raw, "manifest.json").unwrap();
    assert_eq!(manifest.schema_version, "plumb.benchmark_manifest/v0");

    let mut evaluated_count = 0usize;
    for case in &manifest.cases {
        let receipt = run_audit(&root.join("catalogue"), &root.join(&case.spec), None)
            .unwrap_or_else(|e| panic!("case `{}` failed to run: {e}", case.id));
        let finding = receipt
            .body
            .findings
            .get(&case.obligation)
            .unwrap_or_else(|| {
                panic!(
                    "case `{}` missing obligation `{}`",
                    case.id, case.obligation
                )
            });
        assert_eq!(
            finding.disposition.class_key(),
            case.expected_class,
            "case `{}` wrong disposition class",
            case.id
        );
        if let Some(expected_refusal) = case.expected_refusal {
            match &finding.disposition {
                Disposition::Blocked { reason, .. } => {
                    assert_eq!(
                        *reason, expected_refusal,
                        "case `{}` wrong refusal reason",
                        case.id
                    );
                }
                other => panic!("case `{}` expected Blocked, got {other:?}", case.id),
            }
        }
        evaluated_count += 1;
    }

    assert_eq!(evaluated_count, manifest.cases.len());
}

#[test]
fn receipt_is_written_atomically_and_refuses_overwrite() {
    let root = repo_root();
    let dir = tempdir().unwrap();
    let attempt_dir = dir.path().join("attempt-1");
    let spec = root.join("tests/fixtures/desi-scaling-pass.run.json");

    let r1 = run_audit(&root.join("catalogue"), &spec, Some(&attempt_dir)).unwrap();
    assert!(attempt_dir.join("receipt.json").exists());
    assert!(attempt_dir.join("report.md").exists());

    // Free-ruler scaling must not secretly carry cold_dark_matter, while the conditioned BAO check does.
    let scaling = &r1.body.findings["desi.free_ruler_scaling"];
    assert!(!scaling.assumptions.contains("cold_dark_matter"));
    let conditioned = &r1.body.findings["desi.dr2_compressed_comparison"];
    assert!(conditioned.assumptions.contains("cold_dark_matter"));

    let err = run_audit(&root.join("catalogue"), &spec, Some(&attempt_dir))
        .expect_err("reusing attempt directory must fail");
    assert_eq!(err.exit_code(), 2);
}

#[test]
fn plumb_syntax_variants_parse_and_elaborate_scientifically() {
    let root = repo_root();

    // 1. Clause variant: DESI conditioning gate
    let desi_src = fs::read_to_string(root.join("experiments/syntax/clause/desi.plumb")).unwrap();
    let desi_mod = parse_plumb(&desi_src, SyntaxVariant::Clause).unwrap();
    let desi_elab = elaborate_module(&desi_mod);

    let scaling = desi_elab
        .findings
        .iter()
        .find(|f| f.name == "free_ruler_scaling")
        .unwrap();
    assert!(!scaling.assumptions.contains("ontology.cold_dark_matter"));

    let without_cdm = desi_elab
        .findings
        .iter()
        .find(|f| f.name == "desi_dr2_without_cdm")
        .unwrap();
    assert!(matches!(
        without_cdm.disposition,
        ElabDisposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            expected: true,
            ..
        }
    ));

    let with_cdm = desi_elab
        .findings
        .iter()
        .find(|f| f.name == "desi_dr2_with_cdm")
        .unwrap();
    assert!(matches!(
        with_cdm.disposition,
        ElabDisposition::Ready { .. }
    ));
    assert!(with_cdm.assumptions.contains("ontology.cold_dark_matter"));

    // 2. Clause variant: Gravity Cassini conditioning refusal
    let grav_src =
        fs::read_to_string(root.join("experiments/syntax/clause/gravity.plumb")).unwrap();
    let grav_elab = elaborate_module(&parse_plumb(&grav_src, SyntaxVariant::Clause).unwrap());
    let cassini = grav_elab
        .findings
        .iter()
        .find(|f| f.name == "yukawa_vs_cassini")
        .unwrap();
    assert!(matches!(
        cassini.disposition,
        ElabDisposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            expected: true,
            ..
        }
    ));

    // 3. Clause variant: SN Malmquist truncation blocked as UnconsumedBias by gaussian_ldlt
    let sn_src = fs::read_to_string(root.join("experiments/syntax/clause/sn_bias.plumb")).unwrap();
    let sn_elab = elaborate_module(&parse_plumb(&sn_src, SyntaxVariant::Clause).unwrap());
    let sn_cmp = sn_elab
        .findings
        .iter()
        .find(|f| f.name == "sn_vs_lcdm")
        .unwrap();
    assert!(matches!(
        sn_cmp.disposition,
        ElabDisposition::Blocked {
            reason: RefusalReason::UnconsumedBias,
            expected: true,
            ..
        }
    ));
    assert_eq!(sn_cmp.bias_stack.len(), 5);

    // 4. Clause variant: NGC 3198 rotation curve isolates cold_dark_matter to the halo theory only
    let rot_src =
        fs::read_to_string(root.join("experiments/syntax/clause/rotation_curve.plumb")).unwrap();
    let rot_elab = elaborate_module(&parse_plumb(&rot_src, SyntaxVariant::Clause).unwrap());
    let baryons = rot_elab
        .findings
        .iter()
        .find(|f| f.name == "ngc3198_baryons")
        .unwrap();
    let mond = rot_elab
        .findings
        .iter()
        .find(|f| f.name == "ngc3198_mond")
        .unwrap();
    let nfw = rot_elab
        .findings
        .iter()
        .find(|f| f.name == "ngc3198_nfw")
        .unwrap();
    assert!(!baryons.assumptions.contains("ontology.cold_dark_matter"));
    assert!(!mond.assumptions.contains("ontology.cold_dark_matter"));
    assert!(mond.assumptions.contains("ontology.mond_dynamics"));
    assert!(nfw.assumptions.contains("ontology.cold_dark_matter"));

    // 5. Pipeline & Record variants parse cleanly too
    let pipe_src = fs::read_to_string(root.join("experiments/syntax/pipeline/desi.plumb")).unwrap();
    let pipe_mod = parse_plumb(&pipe_src, SyntaxVariant::Pipeline).unwrap();
    assert!(
        pipe_mod
            .items
            .iter()
            .any(|i| i.name == "dr2" && !i.pipeline.is_empty())
    );

    let pipe_sn =
        fs::read_to_string(root.join("experiments/syntax/pipeline/sn_bias.plumb")).unwrap();
    let pipe_sn_mod = parse_plumb(&pipe_sn, SyntaxVariant::Pipeline).unwrap();
    let detected = pipe_sn_mod
        .items
        .iter()
        .find(|i| i.name == "detected")
        .unwrap();
    assert_eq!(
        detected.pipeline,
        vec!["sn.forward", "calibration", "detection"]
    );

    let rec_src = fs::read_to_string(root.join("experiments/syntax/record/desi.plumb")).unwrap();
    let rec_mod = parse_plumb(&rec_src, SyntaxVariant::Record).unwrap();
    assert_eq!(rec_mod.items.len(), 7);
}

#[test]
fn pure_modules_do_not_use_fs_clocks_or_hashmap() {
    let root = repo_root();
    let pure_dirs = [
        "src/domain",
        "src/bridges",
        "src/evaluate",
        "src/report",
        "src/syntax",
    ];
    for rel in pure_dirs {
        let dir = root.join(rel);
        check_pure_dir(&dir);
    }
}

fn check_pure_dir(dir: &Path) {
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            check_pure_dir(&path);
        } else if path.extension().and_then(|s| s.to_str()) == Some("rs") {
            let content = fs::read_to_string(&path).unwrap();
            for forbidden in ["std::fs", "SystemTime", "HashMap"] {
                assert!(
                    !content.contains(forbidden),
                    "pure module {} must not reference `{forbidden}`",
                    path.display()
                );
            }
        }
    }
}
