use plumb::domain::{Disposition, RefusalReason};
use plumb::runner::{CheckRun, run_check};
use std::path::Path;

fn check_example(name: &str, expected: usize) -> CheckRun {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/cosmology")
        .join(format!("{name}.plumb"));
    let run = run_check(&path, None).unwrap_or_else(|error| panic!("{name}: {error:?}"));
    assert_eq!(run.report.expectations.len(), expected, "{name}");
    for (finding, passed) in &run.report.expectations {
        assert!(*passed, "{name}: {:?}", run.report.findings[finding]);
    }
    run
}

fn assert_lineage(run: &CheckRun, name: &str, origins: &[&str]) {
    let finding = &run.report.findings[name];
    assert!(
        matches!(&finding.disposition, Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence,
            detail,
            ..
        } if origins.iter().all(|origin| detail.contains(origin))),
        "{finding:?}"
    );
}

#[test]
fn optical_depth_compares_a_history_and_preserves_planck_lineage() {
    let run = check_example("reionization/optical_depth", 5);
    assert_lineage(
        &run,
        "shared_planck_h0",
        &["planck_2018_cmb_likelihood", "planck_hfi_high_ell_sky"],
    );
    assert_lineage(&run, "shared_planck_pr4", &["planck_hfi_high_ell_sky"]);
}

#[test]
fn gunn_peterson_flux_and_spikes_keep_their_sightline_and_model_conditions() {
    let run = check_example("reionization/gunn_peterson", 8);
    assert_lineage(
        &run,
        "reused_sightlines",
        &["xqr30_bosman_2022_lya_sightlines"],
    );
}
