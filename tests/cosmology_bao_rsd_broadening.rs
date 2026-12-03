use plumb::check::Report;
use plumb::runner::run_check_with_std;
use std::path::Path;

fn check_example(file: &str, expected_checks: usize) -> Report {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/cosmology")
        .join(file);
    let report = run_check_with_std(&path, None, None).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.expectations.len(), expected_checks);
    for (id, passed) in &report.expectations {
        assert!(*passed, "{id}: {:?}", report.findings[id].disposition);
    }
    report
}

#[test]
fn mgs_scores_the_released_non_gaussian_profile() {
    let report = check_example("bao_sdss_mgs.plumb", 4);
    assert_eq!(
        report.findings["mgs_near_peak"].measures["predicted"],
        "932208925881/10223200000000000"
    );
}
