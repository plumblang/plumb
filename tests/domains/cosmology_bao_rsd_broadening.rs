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
fn planck_bao_posterior_refuses_reused_survey_inputs() {
    let report = check_example("planck_bao_lineage.plumb", 4);
    for (comparison, origin) in [
        ("planck_and_mgs", "benchmark.sdss_dr7_mgs_bao"),
        (
            "planck_and_sixdf_velocities",
            "benchmark.sixdf_redshift_survey",
        ),
        ("planck_and_sixdf_bao", "benchmark.sixdf_redshift_survey"),
        ("planck_and_boss", "benchmark.boss_dr12_lowz_cmass"),
        ("planck_and_boss", "benchmark.boss_dr12_high_z_cmass"),
    ] {
        assert_shared_origin(&report, comparison, origin);
    }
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
fn eboss_elg_uses_the_nominal_two_sigma_profile_cut() {
    let report = check_example("bao_eboss_dr16_elg.plumb", 6);
    let measures = &report.findings["elg_moderate_distance"].measures;
    assert_eq!(measures["limit"], "4");
    assert_eq!(measures["confidence"], "1909/2000");
}

#[test]
fn eboss_qso_uses_the_joint_distance_and_growth_covariance() {
    check_example("rsd_eboss_dr16_qso.plumb", 3);
}

#[test]
fn forest_likelihoods_refuse_overlapping_measurements() {
    let report = check_example("bao_lya_forests.plumb", 9);
    for comparison in [
        "forest_cross_survey_overlap",
        "forest_inside_desi_combination",
    ] {
        assert_shared_origin(&report, comparison, "benchmark.sdss_desi_lya_forest_volume");
    }
    assert_shared_origin(&report, "forest_and_desi_quasars", "desi_dr1_dr2_tracers");
    assert_shared_origin(
        &report,
        "components_inside_desi_combination",
        "benchmark.desi_dr2_lrg3_elg1",
    );
    // Both residuals are nonzero. This value uses the published off-diagonal entry.
    assert_eq!(
        report.findings["desi_lya_shifted"].measures["chi2"],
        "1064109252090586180301104333121793716190727459991/7349398428291320399612201455427615232500000000"
    );
}

#[test]
fn shapefit_refuses_its_own_growth_marginal_and_desi_dr2() {
    let report = check_example("rsd_desi_dr1_full_shape.plumb", 6);
    assert_shared_origin(&report, "lrg2_and_its_amplitude", "desi_growth_sample");
    assert_shared_origin(&report, "lrg2_and_desi_dr2", "desi_dr1_dr2_tracers");
}

#[test]
fn said_peculiar_velocities_refuse_reused_density_and_flow_inputs() {
    let said = check_example("pv_said_2020.plumb", 6);
    assert_eq!(
        said.findings["local_growth_near_centre"].measures["chi2"],
        "16/81"
    );
    assert_shared_origin(
        &said,
        "sixdf_density_and_velocities",
        "benchmark.sixdf_redshift_survey",
    );
    assert_shared_origin(
        &said,
        "ngc4993_flow_and_velocities",
        "benchmark.carrick2015_ngc4993_flow",
    );

    assert_shared_origin(
        &said,
        "sdss_density_and_velocities",
        "benchmark.sdss_dr7_galaxy_redshifts",
    );
}

#[test]
fn desi_peculiar_velocities_keep_the_bgs_density_lineage() {
    let desi = check_example("pv_desi_dr1.plumb", 4);
    assert_shared_origin(
        &desi,
        "desi_bgs_density_and_flow",
        "benchmark.desi_bgs_density_field",
    );
}
