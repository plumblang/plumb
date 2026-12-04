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

#[test]
fn hera_phase_two_uses_the_native_windows_and_every_covariance_block_is_spd() {
    use plumb::domain::parse_json_strict;
    use plumb::evaluate::num::{ldlt_factor, q_from_str};
    use plumb::stdlib::std_artifacts;
    use plumb::syntax::ir::MatrixArtifact;

    check_example("reionization/hera_phase2", 5);
    let artifacts = std_artifacts();
    for (i, count) in [10, 9, 10, 6, 10, 9, 8, 7].into_iter().enumerate() {
        let path = format!("data/reion_hera_phase2_spw{:02}.cov.json", i + 1);
        let covariance: MatrixArtifact = parse_json_strict(&artifacts[&path], &path).unwrap();
        assert_eq!(covariance.labels.len(), count, "{path}");
        let entries: Vec<Vec<_>> = covariance
            .entries
            .iter()
            .map(|row| row.iter().map(|cell| q_from_str(cell).unwrap()).collect())
            .collect();
        assert!(ldlt_factor(&entries).is_some(), "{path}");
    }
}

#[test]
fn the_edges_monopole_does_not_predict_hera_spatial_power() {
    check_example("reionization/monopole_21cm", 7);
}

#[test]
fn igm_temperature_and_slope_share_flux_and_simulation_lineage() {
    let run = check_example("reionization/lya_thermal_history", 4);
    assert_lineage(
        &run,
        "correlated_thermal_marginals",
        &[
            "gaikwad_2021_lya_flux_spectra",
            "gaikwad_2021_sherwood_thermal_grid",
        ],
    );
}

#[test]
fn lithium_requires_a_stellar_bridge_and_keeps_the_shared_nuclear_rates() {
    let run = check_example("bbn_lithium", 7);
    assert_lineage(&run, "reuses_cmb_for_baryons", &["planck_hfi_high_ell_sky"]);
    let finding = &run.report.findings["cooke_rate_box_propagates"];
    assert!(
        finding
            .active_biases
            .iter()
            .any(|bias| bias == "cooke_rate_envelope.shared.bbn_nuclear_rates"),
        "{finding:?}"
    );
}
