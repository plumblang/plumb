use plumb::check::Report;
use plumb::domain::{AuditStatus, Finding};
use plumb::runner::{AuditSelection, RunOptions, run_audit};
use std::fs;

fn point<'a>(report: &'a Report, name: &str, verdict: &str) -> &'a Finding {
    let finding = &report.findings[name];
    assert_eq!(finding.disposition.class_key(), verdict, "{finding:?}");
    finding
}

fn example_audit(source: &str, theory: &str, scope: &str, status: AuditStatus) -> Report {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("candidate.plumb");
    let (candidate, _) = source.split_once("\ncompare ").unwrap();
    fs::write(&path, candidate).unwrap();
    let report = run_audit(
        &path,
        AuditSelection {
            theory: Some(theory),
            scope: Some(scope),
            witness: None,
        },
        RunOptions::default(),
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(
        report.audit_summary.as_ref().unwrap().status,
        status,
        "{:?}",
        report.findings
    );
    report
}

#[test]
fn screened_fifth_force_scope_audits_the_screened_scalar() {
    let scope = "std.gravity.screened_fifth_force";
    let audit = example_audit(
        include_str!("../../examples/gravity/screened_fifth_force.plumb"),
        "screened_scalar",
        scope,
        AuditStatus::Consistent,
    );
    point(&audit, &format!("{scope}::global_joint"), "compared");
}

#[test]
fn pulsar_dipole_drift_scope_audits_secular_gravity() {
    let scope = "std.gravity.pulsar_dipole_drift";
    let audit = example_audit(
        include_str!("../../examples/gravity/pulsar_dipole_drift.plumb"),
        "secular_gravity",
        scope,
        AuditStatus::Consistent,
    );
    let lunar = point(&audit, &format!("{scope}::lunar_drift"), "compared");
    assert_eq!(
        lunar.measures["chi2_min"].as_interval().unwrap().hi,
        "625/2304"
    );
    point(&audit, &format!("{scope}::double_pulsar"), "compared");
    point(
        &audit,
        &format!("{scope}::white_dwarf_binaries"),
        "compared",
    );
}

#[test]
fn the_frozen_gw_scope_checks_observables_and_marks_polarization_open() {
    let source = include_str!("../../examples/gravity/gw_strong_field.plumb");
    let scope = "std.gravity.gw_strong_field";
    let audit = example_audit(
        source,
        "strong_field_reference",
        scope,
        AuditStatus::Incomplete,
    );
    for check in [
        "counterpart_arrival",
        "graviton_mass",
        "overtone_frequency",
        "m87_shadow",
        "sgra_shadow",
    ] {
        point(&audit, &format!("{scope}::{check}"), "compared");
    }
    let evidence = point(&audit, "polarization_evidence", "unassessed");
    assert!(
        evidence.measures["phenomenon"]
            .as_str()
            .unwrap()
            .contains("-14.72")
    );
    assert!(
        evidence.measures["phenomenon"]
            .as_str()
            .unwrap()
            .contains("-5.33")
    );

    let shifted = source.replace(
        "predict gw250114.frequency_221_fraction = 0",
        "predict gw250114.frequency_221_fraction = 1",
    );
    let rejected = example_audit(
        &shifted,
        "strong_field_reference",
        scope,
        AuditStatus::Contradicted,
    );
    point(
        &rejected,
        &format!("{scope}::overtone_frequency"),
        "conflict",
    );
}
