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
        "bond_changed_abundances_need_refit",
        RefusalReason::IncompatibleConditioning,
    );
    assert_eq!(
        report.findings["bond_oxygen_sensitive"]
            .disposition
            .class_key(),
        "systematics_limited",
    );
}
