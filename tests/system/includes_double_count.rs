use plumb::domain::{Disposition, RefusalReason};
use plumb::runner::{CheckRun, RunOptions, RunnerError, default_std_root, run_check};
use std::fs;

fn check_source(source: &str) -> CheckRun {
    let entry = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(entry.path(), source).unwrap();
    run_check(
        entry.path(),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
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
    let Err(RunnerError::Diagnostics { diagnostics, .. }) = run_check(
        entry.path(),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    ) else {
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

fn h0dn_source(additional_imports: &str, shared: &str) -> String {
    format!(
        r#"import std.astronomy.ladder.h0dn
import std.astronomy.supernovae (sn.m_b_pantheon_plus)
{additional_imports}

theory published_point {{
  assume stat.h0dn_gls, stat.h0dn_range_projection, regime.h0dn_flow_cosmography
  predict h0dn.five_log10_h0 = 9.3313998730 mag
  predict sn.m_b_pantheon_plus = -19.2518234074 mag
}}

measurement independent_magnitude: sn.m_b_pantheon_plus = -19.25 +- 0.03 mag {{
  {shared}
}}

compare reference: h0dn_v00_h0_mb ~ published_point
  accept chi2 <= 1
  by gaussian_ldlt

compare double_count: h0dn_v00_h0_mb, independent_magnitude ~ published_point
  accept chi2 <= 1
  by gaussian_ldlt
"#
    )
}

#[test]
fn h0dn_covariance_refuses_each_reused_canonical_nuisance_under_an_alias() {
    for (module, nuisance, loading) in [
        ("parallax", "lmc_deb_sys", "1"),
        ("parallax", "maser_disk_sys", "1 mag / 1 Mpc"),
        ("same_host", "ngc4258_geom", "1"),
        ("same_host", "n4258_ceph_intercept", "1"),
        ("same_host", "n4258_trgb_tip", "1"),
    ] {
        assert_included_overlap(
            &h0dn_source(
                &format!("import std.astronomy.ladder.{module} ({nuisance} as reused_{nuisance})"),
                &format!("shared reused_{nuisance} along ({loading})"),
            ),
            "reference",
            nuisance,
        );
    }
}

#[test]
fn h0dn_covariance_allows_a_joint_check_with_an_unrelated_nuisance() {
    let source = h0dn_source(
        "nuisance local_calibration: mag ~ gaussian(sigma = 0.01 mag)",
        "shared local_calibration along 1",
    );
    let run = check_source(&source.replace("compare double_count:", "compare joint_reference:"));
    let joint = &run.report.findings["joint_reference"];
    assert_eq!(joint.disposition.class_key(), "compared", "{joint:?}");
    let ledger = &joint.assumptions.assumptions;
    assert!(ledger.contains_key("calibration.ngc4258_maser_disk"));
    assert!(ledger.contains_key("stat.anchor_systematic_gaussian"));
    assert!(!ledger.contains_key("calibration.n4258_only"));
}

#[test]
fn top_helicity_covariance_refuses_reusing_the_template_mass_uncertainty() {
    let helicity = include_str!("../../examples/particle/top_helicity.plumb");
    assert_included_overlap(
        &format!(
            "{helicity}
measurement independent_fraction: top.w_longitudinal_fraction = 0.69 +- 0.01 {{
  shared atlas_cms_8tev_top_template_mass along (0.003 / 1 GeV)
}}

compare double_count: atlas_cms_8tev_top_helicity, independent_fraction ~ top_va_with_template_response
  at m_top = 172.8 GeV, m_w = 80.401 GeV
  accept chi2 <= 5.991
  by gaussian_ldlt
"
        ),
        "left_chiral_tree_point",
        "atlas_cms_8tev_top_template_mass",
    );
}

#[test]
fn lep_covariance_refuses_reusing_the_bhabha_luminosity_uncertainty() {
    let lep = include_str!("../../examples/particle/z_pole.plumb");
    assert_included_overlap(
        &format!(
            "{lep}
measurement independent_peak: ew.lep_hadronic_peak_nb = 41.5 +- 0.05 {{
  shared lep_i_bhlumi_luminosity along 0.025
}}

compare double_count: lep_z_pole, independent_peak ~ z_pole_neutrino_width_lep
  at m_z = 91.187 GeV, r_lepton = 20.767, n_light = 3, r_neutrino = 1.99125
  assuming regime.lep_sm_width_ratio_scan
  accept chi2 <= 25
  by gaussian_ldlt
"
        ),
        "three_light_neutrinos",
        "lep_i_bhlumi_luminosity",
    );
}

#[test]
fn bacon_covariance_refuses_each_reused_clock_shift() {
    let clocks = include_str!("../../examples/atomic/optical_clocks.plumb");
    for (nuisance, role, value) in [
        ("bacon_2025_al_shift", "al_over_sr", "2.61"),
        ("bacon_2025_yb_shift", "yb_over_sr", "1.21"),
        ("bacon_2025_sr_shift", "al_over_sr", "2.61"),
    ] {
        assert_included_overlap(
            &format!(
                "{clocks}
measurement independent_ratio: optical_clock.{role} = {value} +- 1e-12 {{
  shared {nuisance} along 1e-18
}}

compare double_count: bacon_2025_optical_ratios, independent_ratio ~ optical_clock_triangle
  at al_yb = 2.1628871275166636674, yb_sr = 1.207507039343337723
  assuming stat.bacon_2025_hierarchical
  accept chi2 <= 9
  by gaussian_ldlt
"
            ),
            "bacon_2025_closure_witness",
            nuisance,
        );
    }
}
