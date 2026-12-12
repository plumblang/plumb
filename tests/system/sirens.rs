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
