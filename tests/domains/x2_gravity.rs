use plumb::check::Report;
use plumb::domain::{AuditStatus, Disposition, Finding, RefusalReason};
use plumb::evaluate::num::q_from_str;
use plumb::runner::{run_audit, run_check_with_std};
use std::fs;
use std::path::Path;

fn example(name: &str) -> Report {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = root.join("examples/gravity").join(format!("{name}.plumb"));
    let report = run_check_with_std(&path, None, None).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn point<'a>(report: &'a Report, name: &str, verdict: &str) -> &'a Finding {
    let finding = &report.findings[name];
    assert_eq!(finding.disposition.class_key(), verdict, "{finding:?}");
    finding
}

fn blocked<'a>(report: &'a Report, name: &str, reason: RefusalReason) -> &'a Finding {
    let finding = point(report, name, "blocked");
    assert!(
        matches!(&finding.disposition, Disposition::Blocked { reason: actual, .. } if *actual == reason),
        "{finding:?}"
    );
    finding
}

fn measure_between(finding: &Finding, key: &str, lower: &str, upper: &str) {
    let value = q_from_str(&finding.measures[key]).unwrap();
    assert!(
        q_from_str(lower).unwrap() < value && value < q_from_str(upper).unwrap(),
        "{key} = {value}, expected {lower} < value < {upper}"
    );
}

fn example_audit(source: &str, theory: &str, scope: &str, status: AuditStatus) -> Report {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("candidate.plumb");
    let (candidate, _) = source.split_once("\ncompare ").unwrap();
    fs::write(&path, candidate).unwrap();
    let report = run_audit(&path, None, None, theory, scope, None)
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
fn screened_charge_tests_use_apparatus_and_stellar_response() {
    let report = example("screened_fifth_force");
    let foil = point(&report, "foil_suppresses_torque", "compared");
    assert_eq!(foil.measures["limit"], "1");
    assert_eq!(
        point(&report, "unit_range_pass", "compared").measures["limit"],
        "193/5"
    );
    point(&report, "unit_range_conflict", "conflict");
    assert_eq!(
        point(&report, "unsuppressed_foil_conflict", "conflict").measures["predicted"],
        "2"
    );
    point(&report, "screened_atom", "compared");
    let high_gradient = point(&report, "high_gradient_atom", "conflict");
    measure_between(high_gradient, "predicted.lo", "3120", "3121");
    assert_eq!(
        point(&report, "greater_stellar_force", "conflict").measures["chi2"],
        "3969/289"
    );
    blocked(
        &report,
        "unknown_foil_transfer",
        RefusalReason::IncompatibleConditioning,
    );
    blocked(
        &report,
        "source_screening_not_certified",
        RefusalReason::DomainViolation,
    );
    let scope = "std.gravity.screened_fifth_force";
    let audit = example_audit(
        include_str!("../../examples/gravity/screened_fifth_force.plumb"),
        "screened_scalar",
        scope,
        AuditStatus::NotContradicted,
    );
    point(&audit, &format!("{scope}::global_joint"), "compared");
}

#[test]
fn the_three_pulsar_fit_preserves_covariance_and_refuses_its_projections() {
    let report = example("pulsar_dipole_drift");
    let gr = point(&report, "timing_joint_gr", "compared");
    measure_between(gr, "chi2", "0.51", "0.52");
    let large_dipole = point(&report, "timing_joint_large_dipole", "conflict");
    measure_between(large_dipole, "chi2", "95.57", "95.58");
    let joint_drift = point(&report, "timing_joint_large_drift", "conflict");
    let j1713_drift = point(&report, "timing_j1713_large_drift", "conflict");
    measure_between(joint_drift, "chi2", "13.95", "13.96");
    measure_between(j1713_drift, "chi2", "10.67", "10.68");
    assert!(
        q_from_str(&joint_drift.measures["chi2"]).unwrap()
            > q_from_str(&j1713_drift.measures["chi2"]).unwrap()
    );
    let marginal = point(&report, "drift_marginal_gr", "compared");
    assert_eq!(marginal.measures["interval.lower"], "-1");
    assert_eq!(marginal.measures["interval.upper"], "4/5");
    point(&report, "drift_marginal_large_drift", "conflict");
    measure_between(
        point(&report, "timing_j0437_gr", "compared"),
        "chi2",
        "0.127",
        "0.128",
    );
    let j0437_positive_drift = point(&report, "timing_j0437_positive_drift", "compared");
    let joint_positive_drift = point(&report, "timing_joint_positive_drift", "compared");
    measure_between(j0437_positive_drift, "chi2", "0.710", "0.711");
    assert!(
        q_from_str(&j0437_positive_drift.measures["chi2"]).unwrap()
            < q_from_str(&joint_positive_drift.measures["chi2"]).unwrap()
    );
    for name in [
        "timing_marginal_reuses_fit",
        "timing_j1713_reuses_input",
        "timing_j0437_reuses_input",
        "timing_j1738_reuses_input",
    ] {
        let overlap = blocked(&report, name, RefusalReason::UnknownDatasetDependence);
        assert_eq!(overlap.measures["overlap.class"], "Duplicate");
    }
    point(&report, "timing_j1738_gr", "compared");
    point(&report, "timing_j1738_large_dipole", "conflict");
    blocked(
        &report,
        "lunar_requires_shared_drift",
        RefusalReason::IncompatibleConditioning,
    );

    let scope = "std.gravity.pulsar_dipole_drift";
    let audit = example_audit(
        include_str!("../../examples/gravity/pulsar_dipole_drift.plumb"),
        "secular_gravity",
        scope,
        AuditStatus::NotContradicted,
    );
    let lunar = point(&audit, &format!("{scope}::lunar_drift"), "compared");
    assert_eq!(lunar.measures["chi2_min.hi"], "625/2304");
    point(&audit, &format!("{scope}::double_pulsar"), "compared");
    point(
        &audit,
        &format!("{scope}::white_dwarf_binaries"),
        "compared",
    );
}

#[test]
fn propagation_and_ringdown_preserve_their_conditioning() {
    let report = example("gw_strong_field");
    let mass = point(&report, "catalog_mass_pass", "compared");
    assert_eq!(q_from_str(&mass.measures["limit"]), q_from_str("1.92e-23"));
    point(&report, "catalog_mass_conflict", "conflict");
    point(&report, "catalog_quartic_pass", "compared");
    point(&report, "catalog_quartic_conflict", "conflict");
    point(&report, "timing_quadratic_pass", "compared");
    let timing = point(&report, "timing_quadratic_conflict", "conflict");
    measure_between(timing, "chi2.lo", "6779", "6781");
    blocked(
        &report,
        "changed_distance_needs_refit",
        RefusalReason::IncompatibleConditioning,
    );

    let overtone = point(&report, "kerr_overtone", "compared");
    assert_eq!(overtone.measures["interval.lower"], "-21/100");
    assert_eq!(overtone.measures["interval.upper"], "19/50");
    point(&report, "doubled_overtone_frequency", "conflict");
    blocked(
        &report,
        "shifted_ringdown_start",
        RefusalReason::DomainViolation,
    );
    blocked(
        &report,
        "overtone_requires_imr_reference",
        RefusalReason::IncompatibleConditioning,
    );
    let damping = point(&report, "kerr_overtone_damping", "compared");
    assert_eq!(damping.measures["predicted"], "34/25");
    assert_eq!(damping.measures["interval.lower"], "4/5");
    assert_eq!(damping.measures["interval.upper"], "57/20");
    point(&report, "tripled_overtone_damping", "conflict");
    blocked(
        &report,
        "overtone_summaries_reuse_strain",
        RefusalReason::UnknownDatasetDependence,
    );
    point(&report, "kerr_fundamental_frequency", "compared");
    point(&report, "kerr_fundamental_damping", "compared");
    point(&report, "doubled_fundamental_damping", "conflict");
}

#[test]
fn the_frozen_gw_scope_checks_observables_and_marks_polarization_open() {
    let source = include_str!("../../examples/gravity/gw_strong_field.plumb");
    let scope = "std.gravity.gw_strong_field";
    let audit = example_audit(
        source,
        "strong_field_reference",
        scope,
        AuditStatus::Uncovered,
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
    assert!(evidence.measures["phenomenon"].contains("-14.72"));
    assert!(evidence.measures["phenomenon"].contains("-5.33"));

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

#[test]
fn the_m87_prior_branches_share_visibilities_independent_of_sgra() {
    let report = example("gw_strong_field");
    let stellar = point(&report, "m87_stellar_kerr", "compared");
    let gas = point(&report, "m87_gas_kerr", "conflict");
    point(&report, "sgra_zero_shadow_shift", "compared");
    assert_eq!(stellar.measures["interval.lower"], "-9/50");
    assert_eq!(gas.measures["interval.lower"], "12/25");
    assert!(
        !stellar
            .assumptions
            .assumptions
            .contains_key("ontology.m87_gas_dynamics")
    );
    assert!(
        !gas.assumptions
            .assumptions
            .contains_key("ontology.m87_stellar_dynamics")
    );
    blocked(
        &report,
        "m87_stellar_prior_required",
        RefusalReason::IncompatibleConditioning,
    );
    let overlap = blocked(
        &report,
        "m87_prior_branches_reuse_visibilities",
        RefusalReason::UnknownDatasetDependence,
    );
    assert_eq!(
        overlap.measures["overlap.first"],
        "eht_m87_2017_visibilities"
    );
    let disjoint = blocked(
        &report,
        "independent_shadows_need_joint_checker",
        RefusalReason::IncompatibleConditioning,
    );
    assert!(
        matches!(&disjoint.disposition, Disposition::Blocked { detail, .. }
            if detail.contains("multiple marginal contours"))
    );
}
