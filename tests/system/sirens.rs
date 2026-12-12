use plumb::domain::{AuditStatus, Disposition, RefusalReason};
use plumb::evaluate::num::{q_from_str, q_int};
use plumb::runner::{AuditSelection, RunOptions, run_audit};
use std::path::Path;

#[test]
fn siren_host_velocities_constrain_the_product_of_hubble_rate_and_distance() {
    let candidate = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/system/siren_controls.plumb");
    let scope = "std.cosmology.sirens";
    for (theory, expected, status) in [
        ("nearby_host", "compared", AuditStatus::Incomplete),
        ("rescaled_host", "compared", AuditStatus::Incomplete),
        ("faster_expansion", "conflict", AuditStatus::Contradicted),
        ("hubble_only", "blocked", AuditStatus::Incomplete),
    ] {
        let run = run_audit(
            &candidate,
            AuditSelection {
                theory: Some(theory),
                scope: Some(scope),
                witness: None,
            },
            RunOptions::default(),
        )
        .unwrap();
        let host = &run.report.findings["std.cosmology.sirens::host_velocities"];
        assert_eq!(host.disposition.class_key(), expected, "{theory}: {host:?}");
        if expected == "compared" {
            assert_eq!(
                q_from_str(&host.measures["chi2_min"].as_interval().unwrap().hi).unwrap(),
                q_int(7).pow(2) / q_int(72).pow(2)
            );
        }
        if theory == "hubble_only" {
            assert!(matches!(
                host.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::MissingBridge,
                    ..
                }
            ));
        }
        assert_eq!(
            run.report.findings["gw170817_strain_likelihood"]
                .disposition
                .class_key(),
            "unassessed"
        );
        assert_eq!(run.report.audit_summary.unwrap().status, status, "{theory}");
    }
}

#[test]
fn gw170817_provenance_tracks_the_extractor_and_its_release_pins() {
    use crate::support::fixtures::sha256_hex;
    use plumb::check::{MemoryStore, check_with_lean_evidence, prepare};
    use plumb::syntax::{resolve::std_modules, span::SourceFile};

    let mut store = MemoryStore::default();
    store.insert_hashed(
        "data/gw170817_h0_bins.axes.json",
        include_bytes!("../../std/data/gw170817_h0_bins.axes.json").as_slice(),
    );
    let output = store.insert_hashed(
        "data/gw170817_h0_bins.table.json",
        include_bytes!("../../std/data/gw170817_h0_bins.table.json").as_slice(),
    );
    let source = SourceFile::new(
        "siren.plumb",
        r#"
import std.astronomy.sirens.gw170817 (gw170817_posterior_counts as counts)
claim released: sum(r in counts, r["draws"]) == 131072 expect conditional_result by exact_rational
"#,
    );
    let prepared = prepare(&[source], &std_modules(), &store, None).unwrap();
    let report = check_with_lean_evidence(&prepared, &Default::default(), None);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(report.expectations["released"]);
    let body = report.to_audit_body(None);
    assert_eq!(
        body.artifact_provenance,
        prepared.program.artifact_provenance
    );
    assert_eq!(body.artifact_provenance.len(), 1);
    let record = &body.artifact_provenance[&output];
    let script = include_str!("../../examples/astronomy/extract_gw170817.py");
    assert_eq!(record.script.path, "examples/astronomy/extract_gw170817.py");
    assert_eq!(record.script.sha256, sha256_hex(script.as_bytes()));
    assert!(record.files().all(|file| !file.supplied));
    assert_eq!(record.inputs.len(), 4);
    for input in &record.inputs {
        assert!(script.contains(&format!(r#""{}": "{}""#, input.path, input.sha256)));
    }
}
