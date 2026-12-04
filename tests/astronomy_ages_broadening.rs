use plumb::check::Report;
use plumb::domain::{Disposition, RefusalReason};
use plumb::runner::run_check_with_std;
use std::path::Path;

fn check_example(name: &str) -> Report {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/astronomy")
        .join(format!("{name}.plumb"));
    let report = run_check_with_std(&path, None, None).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(!report.expectations.is_empty());
    for (finding, passed) in &report.expectations {
        assert!(*passed, "{finding}: {:?}", report.findings[finding]);
    }
    report
}

fn assert_blocked(report: &Report, finding: &str, expected: RefusalReason) {
    let disposition = &report.findings[finding].disposition;
    assert!(
        matches!(disposition, Disposition::Blocked { reason, .. } if *reason == expected),
        "{finding}: {disposition:?}"
    );
}

#[test]
fn subgiant_clock_requires_a_positive_formation_time_and_fixed_abundances() {
    let report = check_example("stars_subgiant_isochrones");
    assert!(
        report.findings["bond_conditional_age"]
            .bridge_id
            .as_deref()
            .is_some_and(|bridge| bridge.starts_with("hd140283_age_since_formation("))
    );
    assert_blocked(
        &report,
        "bond_no_formation_time",
        RefusalReason::MissingBridge,
    );
    assert_blocked(
        &report,
        "bond_zero_formation_time",
        RefusalReason::DomainViolation,
    );
    assert_blocked(
        &report,
        "bond_omitted_abundances_refused",
        RefusalReason::IncompatibleConditioning,
    );
    assert_eq!(
        report.findings["bond_oxygen_sensitive"]
            .disposition
            .class_key(),
        "systematics_limited",
    );
}

#[test]
fn white_dwarf_clocks_refuse_joint_scoring_for_the_shared_cluster() {
    let report = check_example("stars_47tuc_wd_age");
    assert_blocked(
        &report,
        "tuc47_needs_progenitor_lifetime",
        RefusalReason::MissingBridge,
    );
    assert!(
        report.findings["tuc47_envelope_is_not_gaussian"]
            .bridge_id
            .as_deref()
            .is_some_and(|bridge| bridge.starts_with("tuc47_age_from_member("))
    );
    assert_blocked(
        &report,
        "tuc47_zero_progenitor_lifetime",
        RefusalReason::DomainViolation,
    );
    assert_blocked(
        &report,
        "tuc47_negative_cooling_time",
        RefusalReason::DomainViolation,
    );
    for finding in [
        "ngc6397_overlaps_valcin_2021",
        "ngc6397_overlaps_valcin_2026",
    ] {
        assert_blocked(&report, finding, RefusalReason::UnknownDatasetDependence);
        let measures = &report.findings[finding].measures;
        assert_eq!(measures["overlap.class"], "SharedLineage");
        assert_eq!(measures["overlap.count"], "1");
        assert!(measures["overlap.first"].contains("benchmark.cluster_ngc6397"));
    }
}

#[test]
fn galaxy_age_rejects_insufficient_cosmic_time_on_one_side_only() {
    let report = check_example("stars_population_ages");
    let pass = &report.findings["zfuds7329_flat_lcdm_allows_age"];
    let fast = &report.findings["zfuds7329_fast_expansion_excludes_age"];
    let older = &report.findings["zfuds7329_older_background_still_allows_age"];
    assert_eq!(pass.disposition.class_key(), "compared");
    assert_eq!(fast.disposition.class_key(), "conflict");
    assert_eq!(older.disposition.class_key(), "compared");
    assert_blocked(
        &report,
        "zfuds7329_missing_sfh",
        RefusalReason::IncompatibleConditioning,
    );
    assert_blocked(
        &report,
        "zfuds7329_missing_fiducial_cosmology",
        RefusalReason::IncompatibleConditioning,
    );
    assert_blocked(
        &report,
        "zfuds7329_missing_formation_bridge",
        RefusalReason::MissingBridge,
    );
    assert_blocked(
        &report,
        "zfuds7329_shared_spectrum",
        RefusalReason::UnknownDatasetDependence,
    );
}
