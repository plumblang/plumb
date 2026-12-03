use plumb::domain::{Disposition, RefusalReason};
use plumb::runner::run_check;
use std::path::Path;

fn check_example(name: &str, expected: usize) -> plumb::runner::CheckRun {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/cosmology")
        .join(format!("cmb_{name}.plumb"));
    let run = run_check(&path, None).unwrap_or_else(|error| panic!("{name}: {error:?}"));
    assert_eq!(run.report.expectations.len(), expected, "{name}");
    for (finding, passed) in &run.report.expectations {
        assert!(*passed, "{name}: {:?}", run.report.findings[finding]);
    }
    run
}

#[test]
fn hcn_thermometry_preserves_sightline_overlap() {
    let run = check_example("molecular_thermometry", 4);
    let disposition = &run.report.findings["shared_pks1830_sightline"].disposition;
    assert!(
        matches!(disposition, Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence,
            detail,
            ..
        } if detail.contains("pks1830_sw_sightline")),
        "{disposition:?}"
    );
}

#[test]
fn co_thermometry_checks_the_two_sightlines_separately() {
    check_example("co_thermometry", 6);
}

#[test]
fn sz_temperature_uses_the_shared_bandpass_error() {
    check_example("sz_thermometry", 5);
}

#[test]
fn firas_distortion_fits_project_the_temperature_and_foreground_modes() {
    check_example("firas_distortions", 11);
}

#[test]
fn spt_damping_tail_needs_the_windowed_primary_spectrum() {
    let run = check_example("spt_damping_tail", 10);
    for name in ["spt_reuses_planck_pr3", "spt_reuses_planck_pr4"] {
        let finding = &run.report.findings[name];
        assert!(
            matches!(&finding.disposition, Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                detail,
                ..
            } if detail.contains("planck_hfi_high_ell_sky")),
            "{finding:?}"
        );
        assert_eq!(finding.measures["overlap.class"], "SharedLineage", "{name}");
    }
}

#[test]
fn reconstructed_lensing_checks_planck_and_spt_map_lineage() {
    let run = check_example("reconstructed_lensing", 5);
    for (finding, tags) in [
        (
            "aps_reuses_planck_pr4",
            &["planck_pr4_lensing", "planck_hfi_high_ell_sky"][..],
        ),
        ("aps_reuses_spt_maps", &["spt3g_d1_main_2019_2020"][..]),
    ] {
        let disposition = &run.report.findings[finding].disposition;
        assert!(
            matches!(disposition, Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                detail,
                ..
            } if tags.iter().all(|tag| detail.contains(tag))),
            "{disposition:?}"
        );
    }
}
