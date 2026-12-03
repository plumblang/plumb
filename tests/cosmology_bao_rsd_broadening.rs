use plumb::check::Report;
use plumb::domain::{Disposition, RefusalReason};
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

fn assert_shared_origin(report: &Report, comparison: &str, origin: &str) {
    let finding = &report.findings[comparison];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                detail,
                ..
            } if detail.contains(origin)
        ),
        "{:?}",
        finding.disposition
    );
    assert_eq!(finding.measures["overlap.class"], "SharedLineage");
}

#[test]
fn mgs_scores_the_released_non_gaussian_profile() {
    let report = check_example("bao_sdss_mgs.plumb", 4);
    assert_eq!(
        report.findings["mgs_near_peak"].measures["predicted"],
        "932208925881/10223200000000000"
    );
}

#[test]
fn boss_consensus_refuses_to_reuse_the_high_redshift_cmass_tracers() {
    let report = check_example("rsd_boss_dr12.plumb", 4);
    assert_shared_origin(
        &report,
        "boss_eboss_cmass_overlap",
        "benchmark.boss_dr12_high_z_cmass",
    );
}

#[test]
fn eboss_elg_uses_the_tabulated_profile() {
    check_example("bao_eboss_dr16_elg.plumb", 4);
}

#[test]
fn eboss_qso_uses_the_joint_distance_and_growth_covariance() {
    check_example("rsd_eboss_dr16_qso.plumb", 3);
}
