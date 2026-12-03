use plumb::domain::{Disposition, RefusalReason};
use plumb::runner::{CheckRun, RunnerError, run_check};
use std::fs;

fn check_source(source: &str) -> CheckRun {
    let entry = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(entry.path(), source).unwrap();
    run_check(entry.path(), None).unwrap()
}

fn assert_included_overlap(source: &str, passing: &str, nuisance: &str) {
    let run = check_source(source);
    let findings = &run.report.findings;
    let pass = &findings[passing].disposition;
    assert_eq!(pass.class_key(), "compared", "{pass:?}");
    let disposition = &findings["double_count"].disposition;
    assert!(
        matches!(disposition, Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence, detail, ..
        } if detail.contains(nuisance) && detail.contains("already includes")),
        "{disposition:?}"
    );
}

#[test]
fn chronometer_covariance_compares_and_refuses_a_separately_shared_nuisance() {
    let clocks = include_str!("hubble/clocks.plumb");
    for nuisance in ["cc_imf", "cc_sps"] {
        assert_included_overlap(
            &format!(
                "{clocks}
measurement independent_clock: cc.bc03_rate = 70 +- 5 km/s/Mpc {{
  shared {nuisance} along 1 km/s/Mpc
}}

compare double_count: moresco_2020_cc15, independent_clock ~ cc_flat
  at H0 = 67.4 km/s/Mpc, Omega_m = 0.315
  accept chi2 <= 25
  by gaussian_ldlt
"
            ),
            "cc15_reference",
            nuisance,
        );
    }
}

#[test]
fn chronometer_covariance_allows_a_joint_check_with_an_unrelated_nuisance() {
    let clocks = include_str!("hubble/clocks.plumb").replace(
        "theory cc_flat {",
        "role probe.clock_rate: km/s/Mpc\ntheory cc_flat {\n  predict probe.clock_rate = 70 km/s/Mpc",
    );
    let run = check_source(&format!(
        "{clocks}
nuisance unrelated_calibration: Dimensionless ~ gaussian(sigma = 1)

measurement independent_clock: probe.clock_rate = 70 +- 5 km/s/Mpc {{
  shared unrelated_calibration along 1 km/s/Mpc
}}

compare joint_reference: moresco_2020_cc15, independent_clock ~ cc_flat
  at H0 = 67.4 km/s/Mpc, Omega_m = 0.315
  accept chi2 <= 25
  by gaussian_ldlt
"
    ));
    let joint = &run.report.findings["joint_reference"].disposition;
    assert_eq!(joint.class_key(), "compared", "{joint:?}");
}

#[test]
fn chronometer_covariance_rejects_a_shared_nuisance_on_the_same_observation() {
    let entry = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(
        entry.path(),
        r#"import std.cosmology.chronometers

inference double_count: Vector[cc15_axes, km/s/Mpc] {
  value cc15_values["value"]
  noise gaussian(cov = cc15_cov)
  shared cc_imf along 1 km/s/Mpc
  shared cc_sps along 1 km/s/Mpc
}
"#,
    )
    .unwrap();
    let Err(RunnerError::Diagnostics { diagnostics, .. }) = run_check(entry.path(), None) else {
        panic!("expected duplicate-nuisance diagnostics");
    };
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    for nuisance in ["cc_imf", "cc_sps"] {
        assert!(diagnostics.iter().any(|diagnostic| {
            diagnostic.code.as_deref() == Some("P0315")
                && diagnostic.message.contains(nuisance)
                && diagnostic.message.contains("cc15_cov")
        }));
    }
}

#[test]
fn desi_covariance_refuses_each_reused_ly_alpha_shift() {
    for (nuisance, role, value) in [
        ("desi_dr2_lya_radial_shift", "d_h_over_r_d", "8.6"),
        ("desi_dr2_lya_transverse_shift", "d_m_over_r_d", "39.0"),
    ] {
        assert_included_overlap(
            &format!(
                r#"import std.cosmology.lss.desi_dr2_bao

measurement independent_distance: bao.{role} = {value} +- 0.1 {{
  shared {nuisance} along {value}
}}

compare reference: desi_dr2_bao ~ flat_flrw_free_ruler
  at H0 = 69.03 km/s/Mpc, r_d = 147.09 Mpc, Omega_m = 0.2975
  assuming ontology.cold_dark_matter, regime.template_near_fiducial
  accept chi2 <= 22.362
  by gaussian_ldlt

compare double_count: desi_dr2_bao, independent_distance ~ flat_flrw_free_ruler
  at H0 = 69.03 km/s/Mpc, r_d = 147.09 Mpc, Omega_m = 0.2975
  assuming ontology.cold_dark_matter, regime.template_near_fiducial
  accept chi2 <= 22.362
  by gaussian_ldlt
"#
            ),
            "reference",
            nuisance,
        );
    }
}
