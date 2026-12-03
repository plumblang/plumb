use std::path::Path;

use plumb::check::Report;
use plumb::domain::{Disposition, RefusalReason};
use plumb::runner::run_check_with_std;

fn check_example(example: &str) -> Report {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let target = root.join("examples").join(example);
    let report = run_check_with_std(&target, None, None)
        .unwrap_or_else(|err| panic!("{example}: {err:?}"))
        .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(
        report.expectations.values().all(|passed| *passed),
        "{:?}",
        report.expectations
    );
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
fn megamaser_flow_and_ladder_anchor() {
    let report = check_example("astronomy/megamaser_2020.plumb");
    assert_eq!(
        report.findings["flow_subset_with_ladder_anchor"]
            .disposition
            .class_key(),
        "compared"
    );
    assert_eq!(
        report.findings["offset_flow_is_inconsistent"]
            .disposition
            .class_key(),
        "conflict"
    );
    assert_blocked(
        &report,
        "six_disks_reuse_ladder_anchor",
        RefusalReason::UnknownDatasetDependence,
    );
}

#[test]
fn gw170817_joint_response_and_distance_roles() {
    let report = check_example("astronomy/gw170817_joint.plumb");
    assert_eq!(
        report.findings["joint_response_prefers_matching_strain_distance"]
            .disposition
            .class_key(),
        "conditional_result"
    );
    assert_eq!(
        report.findings["jet_viewed_too_far_off_axis"]
            .disposition
            .class_key(),
        "conflict"
    );
    assert_blocked(
        &report,
        "photon_distance_cannot_replace_gw_distance",
        RefusalReason::IncompatibleConditioning,
    );
    assert_blocked(
        &report,
        "both_reductions_reuse_the_same_strain",
        RefusalReason::UnknownDatasetDependence,
    );
}
