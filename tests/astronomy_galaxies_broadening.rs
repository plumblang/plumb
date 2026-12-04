use plumb::check::Report;
use plumb::runner::run_check_with_std;
use std::path::Path;

fn check_example(name: &str) -> Report {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/astronomy")
        .join(format!("galaxies_{name}.plumb"));
    let report = run_check_with_std(&path, None, None).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(!report.expectations.is_empty(), "{name}");
    for (finding, passed) in &report.expectations {
        assert!(*passed, "{finding}: {:?}", report.findings[finding]);
    }
    report
}

#[test]
fn sfh_keeps_agn_classification_separate_from_statistical_excursions() {
    let report = check_example("cosmic_sfh");
    let fit = &report.findings["matching_shell"];
    assert_eq!(fit.disposition.class_key(), "systematics_limited");
    assert_eq!(fit.measures["interval.lower"], "-69/50");
    assert_eq!(fit.measures["interval.upper"], "-61/50");
    assert_eq!(fit.measures["interval.level"], "9/25");
}
