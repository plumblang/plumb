use plumb::check::Report;
use plumb::domain::{Disposition, RefusalReason};
use plumb::runner::run_check;
use std::path::Path;

fn example(name: &str) -> Report {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/cosmology")
        .join(name);
    let report = run_check(&path, None).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(
        report.expectations.values().all(|passed| *passed),
        "{:?}",
        report.expectations
    );
    report
}

fn assert_claims_pass(report: &Report, names: &[&str]) {
    for name in names {
        assert_eq!(
            report.findings[*name].disposition.class_key(),
            "conditional_result",
            "{name}"
        );
    }
}

#[test]
fn mantz_table1_checks_distance_response_at_fixed_shared_calibration() {
    let report = example("fgas_mantz.plumb");
    assert_claims_pass(&report, &["reference_mass_to_depletion_pivot"]);
    let reference = &report.findings["reference_geometry"];
    assert_eq!(reference.disposition.class_key(), "compared");
    assert_eq!(
        reference.measures["chi2"],
        "323030938633407066725107/4185693049030783290000"
    );
    assert_eq!(
        report.findings["smaller_distances"].disposition.class_key(),
        "conflict"
    );
    assert!(matches!(
        &report.findings["missing_lensing_mass_scale"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "calibration.mantz_shared_mass_scale"
    ));
}

#[test]
fn kids_1000_keeps_tomographic_cosebis_and_refuses_reused_shear() {
    let report = example("wl_kids_1000.plumb");
    assert_eq!(
        report.findings["kids_reference_prediction"]
            .disposition
            .class_key(),
        "compared"
    );
    assert_eq!(
        report.findings["kids_zero_shear"].disposition.class_key(),
        "conflict"
    );
    assert!(matches!(
        &report.findings["kids_shear_reused_in_3x2pt"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence,
            ..
        }
    ));
}

#[test]
fn hsc_y3_fourier_and_real_space_share_the_shape_catalogue() {
    let report = example("wl_hsc_y3.plumb");
    for name in ["hsc_fourier_zero_shear", "hsc_real_zero_shear"] {
        assert_eq!(report.findings[name].disposition.class_key(), "conflict");
    }
    assert!(matches!(
        &report.findings["hsc_common_shapes"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence,
            ..
        }
    ));
}

#[test]
fn des_3x2pt_retains_both_releases_and_refuses_overlapping_scores() {
    let report = example("wl_des_3x2pt.plumb");
    for name in ["des_y3_zero_correlations", "des_y6_zero_correlations"] {
        assert_eq!(report.findings[name].disposition.class_key(), "conflict");
    }
    for name in ["des_y3_shear_reused", "des_y3_and_y6_overlap"] {
        assert!(matches!(
            &report.findings[name].disposition,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                ..
            }
        ));
    }
}

#[test]
fn erass1_cluster_counts_do_not_double_count_any_shear_calibrator() {
    let report = example("cluster_erass1.plumb");
    assert_claims_pass(
        &report,
        &[
            "erass1_intensity_after_both_cuts",
            "erass1_wl_log_bias_and_slope",
        ],
    );
    assert_eq!(
        report.findings["erass1_low_amplitude"].measures["chi2"],
        "64"
    );
    for name in [
        "erass1_des_calibrator_overlap",
        "erass1_kids_calibrator_overlap",
        "erass1_hsc_calibrator_overlap",
    ] {
        assert!(matches!(
            &report.findings[name].disposition,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                ..
            }
        ));
    }
}
