use plumb::domain::{AuditStatus, ConflictKind, Disposition, Finding, Outcome, RefusalReason};
use plumb::evaluate::num::{q_from_str, q_int};
use plumb::runner::run_audit;
use std::path::Path;

fn lunar_audit(theory: &str, expected: AuditStatus) -> Finding {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let scope = "std.gravity.lunar_ranging";
    let mut report = run_audit(
        &root.join("examples/gravity/varying_g_lunar_ranging.plumb"),
        Some(&root.join("std")),
        None,
        theory,
        scope,
        None,
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.audit_summary.unwrap().status, expected);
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
    assert_eq!(drift.measures["at.H0.lo"], "60");
    assert_eq!(drift.measures["at.H0.hi"], "80");
    assert_eq!(
        drift.measures["conflict_core"],
        "biskupek_2021_lunar_g_drift"
    );
    assert!(q_from_str(&drift.measures["chi2_min.lo"]).unwrap() > q_int(4000));

    for theory in ["constant_g", "late_g_plateau"] {
        let zero = lunar_audit(theory, AuditStatus::NotContradicted);
        assert_eq!(zero.disposition.class_key(), "compared");
        assert_eq!(zero.measures["chi2_min.hi"], "625/2304");
    }
}

#[test]
fn lunar_ranges_need_both_a_present_derivative_and_a_local_transfer() {
    let no_transfer = lunar_audit("varying_g_without_local_transfer", AuditStatus::Uncovered);
    assert!(matches!(
        no_transfer.disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "ontology.lunar_g_tracks_background"
    ));
    let no_slope = lunar_audit("early_g_only", AuditStatus::Uncovered);
    assert!(matches!(
        no_slope.disposition,
        Disposition::Blocked {
            reason: RefusalReason::MissingBridge,
            ..
        }
    ));
}
