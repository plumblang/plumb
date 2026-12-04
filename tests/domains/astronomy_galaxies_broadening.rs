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

#[test]
fn higher_redshift_mass_functions_keep_covariance_and_survey_lineage() {
    let report = check_example("highz_smf");
    let joint = &report.findings["cross_shells_need_covariance"];
    assert_eq!(joint.disposition.class_key(), "blocked");
    assert!(format!("{joint:?}").contains("zfourge_catalogue"));
}

#[test]
fn universe_machine_refuses_to_score_its_calibration_as_held_out() {
    let report = check_example("shmr");
    let fit = &report.findings["calibration_is_not_held_out"];
    assert_eq!(fit.disposition.class_key(), "blocked");
    assert!(format!("{fit:?}").contains("zfourge_catalogue"));
}

#[test]
fn early_galaxy_density_can_exceed_a_fixed_efficiency_without_exceeding_the_baryon_budget() {
    let report = check_example("jwst_highz");
    assert_eq!(
        report.findings["ten_percent_efficiency"]
            .disposition
            .class_key(),
        "conflict"
    );
    assert_eq!(
        report.findings["absolute_baryon_ceiling"]
            .disposition
            .class_key(),
        "conditional_result"
    );
}
