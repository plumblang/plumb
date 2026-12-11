use plumb::domain::{AuditStatus, ConflictKind, Disposition, Finding, Outcome, RefusalReason};
use plumb::evaluate::num::{q_from_str, q_int};
use plumb::runner::{AuditSelection, RunOptions, default_std_root, run_audit, run_check};
use std::fs;
use std::path::Path;

fn lunar_audit(theory: &str, expected: AuditStatus) -> Finding {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let scope = "std.gravity.lunar_ranging";
    let mut report = run_audit(
        &root.join("examples/gravity/varying_g_lunar_ranging.plumb"),
        AuditSelection {
            theory: Some(theory),
            scope: Some(scope),
            witness: None,
        },
        RunOptions {
            std_root: Some(&root.join("std")),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.status, expected);
    if matches!(theory, "constant_g" | "late_g_plateau") {
        assert_eq!(summary.empirical, plumb::domain::EmpiricalResult::Agreement);
        // The local drift is proportional to H0 times the logarithmic slope.
        // At zero slope no lunar timing measurement can determine H0.
        if theory == "constant_g" {
            assert_eq!(summary.unused_parameters, ["H0"]);
        } else {
            assert!(summary.unused_parameters.is_empty());
        }
    }
    report
        .findings
        .remove(&format!("{scope}::secular_drift"))
        .unwrap()
}

#[test]
fn lunar_ranges_reject_persistent_evolution_but_admit_a_late_plateau() {
    let drift = lunar_audit("enhanced_early_g", AuditStatus::Contradicted);
    assert!(matches!(
        drift.disposition,
        Disposition::Evaluated {
            outcome: Outcome::Conflict {
                kind: ConflictKind::CertifiedEnclosure,
                ..
            }
        }
    ));
    assert_eq!(drift.measures["at.H0"].as_interval().unwrap().lo, "60");
    assert_eq!(drift.measures["at.H0"].as_interval().unwrap().hi, "80");
    assert_eq!(
        drift.measures["conflict_core"],
        "biskupek_2021_lunar_g_drift"
    );
    assert!(
        q_from_str(&drift.measures["chi2_min"].as_interval().unwrap().lo).unwrap() > q_int(4000)
    );

    for (theory, status) in [
        ("constant_g", AuditStatus::Unaffected),
        ("late_g_plateau", AuditStatus::Consistent),
    ] {
        let zero = lunar_audit(theory, status);
        assert_eq!(zero.disposition.class_key(), "compared");
        assert_eq!(
            zero.measures["chi2_min"].as_interval().unwrap().hi,
            "625/2304"
        );
    }
}

#[test]
fn lunar_ranges_need_both_a_present_derivative_and_a_local_transfer() {
    let no_transfer = lunar_audit("varying_g_without_local_transfer", AuditStatus::Incomplete);
    assert!(matches!(
        no_transfer.disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "ontology.lunar_g_tracks_background"
    ));
    let no_slope = lunar_audit("early_g_only", AuditStatus::Incomplete);
    assert!(matches!(
        no_slope.disposition,
        Disposition::Blocked {
            reason: RefusalReason::MissingBridge,
            ..
        }
    ));
}

#[test]
fn lunar_drift_uses_the_signed_linear_fit_with_its_ephemeris() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("local_drift.plumb");
    fs::write(
        &path,
        r#"
import std.gravity.llr

theory local_drift {
  param rate: 1/yr
  predict gravity.g_dot_over_g = rate
    assuming regime.llr_linear_ephemeris
}

compare centre: biskupek_2021_lunar_g_drift ~ local_drift
  at rate = -5e-15 yr^-1
  accept chi2 <= 9
  by gaussian_ldlt

compare four_scales_above: biskupek_2021_lunar_g_drift ~ local_drift
  at rate = 33.4e-15 yr^-1
  accept chi2 <= 9
  by gaussian_ldlt

theory different_ephemeris {
  predict gravity.g_dot_over_g = -5e-15 yr^-1
}

compare missing_fit: biskupek_2021_lunar_g_drift ~ different_ephemeris
  accept chi2 <= 9
  by gaussian_ldlt
"#,
    )
    .unwrap();
    let report = run_check(
        &path,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let centre = &report.findings["centre"];
    assert_eq!(centre.disposition.class_key(), "compared");
    assert_eq!(centre.measures["chi2"], "0");
    let shifted = &report.findings["four_scales_above"];
    assert_eq!(shifted.disposition.class_key(), "conflict");
    assert_eq!(shifted.measures["chi2"], "16");
    assert!(matches!(
        &report.findings["missing_fit"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "regime.llr_linear_ephemeris"
    ));
}
