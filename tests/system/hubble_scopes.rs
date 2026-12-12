use crate::support::for_each_parallel;
use plumb::domain::AuditStatus;
use plumb::evaluate::num::q_int;
use plumb::runner::{AuditSelection, RunOptions, run_audit};
use std::fs;

#[test]
fn frozen_hubble_scopes_accept_certify_conflicts_and_refuse_missing_responses() {
    // Independent fixed coordinates exercise the referee. These are synthetic
    // responses, not models of the expansion history.
    let directory = tempfile::tempdir().unwrap();
    let cases = [
        (
            "std.cosmology",
            "shear_s8",
            "predict growth.s8 = VALUE",
            "0.789",
            "0.1",
            "regime.s8_reduction",
            "synthetic_independent_supernova_magnitudes",
            "",
        ),
        (
            "std.cosmology.bbn",
            "helium",
            "predict bbn.helium_mass_fraction = VALUE",
            "0.2453",
            "0.4",
            "calibration.primordial_helium_fit",
            "fixed_deuterium",
            "",
        ),
        (
            "std.cosmology.expansion",
            "ladder",
            "override predict sn.m_b_pantheon_plus = VALUE",
            "-19.2488845401 mag",
            "-18 mag",
            "calibration.pantheon_cepheid_distances, calibration.sn_standardization",
            "fixed_primary_geometry",
            "override predict sn.m_b_pantheon_plus = M_B assuming calibration.sn_standardization",
        ),
        (
            "std.cosmology.expansion.dovekie",
            "shoes_mb",
            "override predict sn.m_b_pantheon_plus = VALUE",
            "-19.252917112 mag",
            "-18 mag",
            "calibration.shoes_2022_baseline, calibration.sn_standardization, regime.r22_kinematic_q0j0",
            "fixed_dovekie_geometry",
            "override predict sn.m_b_pantheon_plus = M_B",
        ),
        (
            "std.cosmology.expansion.h0dn",
            "h0dn_local",
            "predict h0dn.five_log10_h0 = VALUE",
            "5 mag * log10(73.4988)",
            "5 mag * log10(60)",
            "stat.h0dn_gls, stat.h0dn_range_projection, regime.h0dn_flow_cosmography",
            "fixed_h0dn_coordinates",
            "",
        ),
        (
            "std.cosmology.growth",
            "growth_desi",
            "predict growth.desi_lrg2 = VALUE",
            "0.483623",
            "0.1",
            "regime.velocity_index, regime.shapefit_response",
            "fixed_shear",
            "",
        ),
        (
            "std.cosmology.same_host",
            "paired_hosts",
            "predict local_ladder.ceph_minus_trgb(h) = VALUE",
            "0 mag",
            "-2 mag",
            "calibration.n4258_only, regime.paired_stellar_reduction",
            "direct_response",
            "",
        ),
        (
            "std.cosmology.duality",
            "duality_tilt",
            "predict propagation.tilt = VALUE",
            "0",
            "1",
            "regime.flat_lcdm_background, regime.template_near_fiducial, ontology.cold_dark_matter",
            "direct_response",
            "",
        ),
        (
            "std.cosmology.time_delays",
            "b1608",
            "predict lens.b1608_time_delay_distance = VALUE",
            "5100 Mpc",
            "7500 Mpc",
            "ontology.b1608_lensing_gravity, regime.b1608_lens_profile, regime.b1608_stellar_kinematics, calibration.b1608_external_convergence",
            "fixed_he0435",
            "",
        ),
        (
            "std.cosmology.growth.pre_desi",
            "sixdf",
            "predict bao.sixdf_drag_over_volume = VALUE",
            "0.336",
            "0.368",
            "ontology.cold_dark_matter, regime.sixdf_correlation_template",
            "fixed_eboss",
            "",
        ),
    ];
    let mut jobs = Vec::with_capacity(cases.len() * 3);
    for (scope, block, prediction, centre, displaced, grants, parent, refusal) in cases {
        for (value, expected, status) in [
            (centre, "compared", AuditStatus::Consistent),
            (displaced, "conflict", AuditStatus::Contradicted),
            (centre, "blocked", AuditStatus::Incomplete),
        ] {
            jobs.push((
                jobs.len(),
                scope,
                block,
                prediction,
                value,
                expected,
                status,
                grants,
                parent,
                refusal,
            ));
        }
    }
    let dir_path = directory.path();
    for_each_parallel(
        &jobs,
        |&(idx, scope, block, prediction, value, expected, status, grants, parent, refusal)| {
            let candidate = dir_path.join(format!("candidate_{idx}.plumb"));
            let bridge = if expected == "blocked" {
                refusal.to_owned()
            } else {
                format!("{} assuming {grants}", prediction.replace("VALUE", value))
            };
            let source = format!(
                "{}\ntheory response extends {parent} {{\n  {bridge}\n}}\n",
                include_str!("hubble_scope_fixtures.plumb")
            );
            fs::write(&candidate, source).unwrap();
            let run = run_audit(
                &candidate,
                AuditSelection {
                    theory: Some("response"),
                    scope: Some(scope),
                    witness: None,
                },
                RunOptions::default(),
            )
            .unwrap();
            let status = if block == "shoes_mb" && expected == "compared" {
                AuditStatus::Incomplete
            } else {
                status
            };
            assert_eq!(
                run.report.audit_summary.as_ref().unwrap().status,
                status,
                "{scope} {expected}"
            );
            let finding = &run.report.findings[&format!("{scope}::{block}")];
            assert_eq!(
                finding.disposition.class_key(),
                expected,
                "{scope} {finding:?}"
            );
            if scope == "std.cosmology" && expected == "compared" {
                let joint = &run.report.findings[&format!("{scope}::global_joint")];
                assert!(
                    joint
                        .measures
                        .contains_key("bonvin_2017_b1608_656_dt.chi2.hi")
                );
            }
            if block == "shoes_mb" && expected == "compared" {
                let joint = &run.report.findings[&format!("{scope}::global_joint")];
                assert!(joint.measures.contains_key("witness.des_offset"));
                assert!(
                    joint.measures["joint.excluded"]
                        .as_str()
                        .unwrap()
                        .contains("shoes_mb")
                );
                assert!(
                    joint.measures["joint.excluded"]
                        .as_str()
                        .unwrap()
                        .contains("benchmark.sn2001ah_event")
                );
                assert!(
                    !joint
                        .measures
                        .contains_key("shoes_2022_mb_marginal.chi2.hi")
                );
                for (probe, budget) in [("des_dovekie_split_sn", 27), ("desi_dr2_bao", 25)] {
                    let upper = &joint.measures[&format!("{probe}.chi2.hi")];
                    assert!(upper.as_rational().unwrap() <= q_int(budget));
                }
            }
        },
    );
}

#[test]
fn dropping_cmb_compression_preserves_direct_abundance_tests() {
    let directory = tempfile::tempdir().unwrap();
    let candidate = directory.path().join("candidate.plumb");
    fs::write(
        &candidate,
        r#"import std.cosmology.expansion
theory independent_abundances {
  predict bbn.deuterium_ratio = 2.41e-5 assuming calibration.primordial_deuterium_fit
  predict bbn.helium_mass_fraction = 0.2453 assuming calibration.primordial_helium_fit
}"#,
    )
    .unwrap();
    let scope = "std.cosmology.expansion";
    let run = run_audit(
        &candidate,
        AuditSelection {
            theory: Some("independent_abundances"),
            scope: Some(scope),
            witness: None,
        },
        RunOptions::default(),
    )
    .unwrap();
    for (block, expected) in [
        ("early", "blocked"),
        ("deuterium", "conflict"),
        ("helium", "compared"),
    ] {
        assert_eq!(
            run.report.findings[&format!("{scope}::{block}")]
                .disposition
                .class_key(),
            expected
        );
    }
    assert_eq!(
        run.report.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
}

#[test]
fn combined_cosmology_rejects_flat_lcdm_with_one_supernova_absolute_magnitude() {
    let candidate = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(
        candidate.path(),
        "import std.cosmology\ntheory tied_absolute_magnitude extends flat_lcdm_growth {\n}\n",
    )
    .unwrap();
    let scope = "std.cosmology";
    let run = run_audit(
        candidate.path(),
        AuditSelection {
            theory: Some("tied_absolute_magnitude"),
            scope: Some(scope),
            witness: None,
        },
        RunOptions::default(),
    )
    .unwrap();
    let summary = run.report.audit_summary.as_ref().unwrap();
    assert_eq!(summary.status, AuditStatus::Contradicted);
    let joint = &run.report.findings[&format!("{scope}::global_joint")];
    assert_eq!(joint.disposition.class_key(), "conflict");
    assert!(
        joint.measures["joint.blocks"]
            .as_str()
            .unwrap()
            .contains("std.cosmology::time_delay")
    );
    assert_eq!(
        joint.measures["conflict_core"],
        "pantheon_plus_calibrator_mb,pantheon_plus_disjoint_sn,planck_pr4_camspec_compressed"
    );
}

fn companion_audit(scope: &str, theory: &str) -> plumb::runner::CheckRun {
    let candidate = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(candidate.path(), format!("import {scope}\n{theory}\n")).unwrap();
    run_audit(
        candidate.path(),
        AuditSelection {
            theory: Some("response"),
            scope: Some(scope),
            witness: None,
        },
        RunOptions::default(),
    )
    .unwrap()
}

#[test]
fn same_host_replays_the_gr_null_before_judging_an_added_stellar_offset() {
    let scope = "std.cosmology.same_host";
    let run = companion_audit(
        scope,
        r#"theory response extends flat_lcdm_background {
      param offset in [0, 0.02] mag
      predict local_ladder.ceph_host_true_minus_gr = offset
      predict local_ladder.ceph_n4258_true_minus_gr = 0 mag
      predict local_ladder.trgb_host_minus_n4258_correction = 0 mag
    }"#,
    );
    let summary = run.report.audit_summary.unwrap();
    assert_eq!(summary.complexity.free_parameters, 1);
    assert_eq!(summary.status, AuditStatus::Consistent);
    let null = companion_audit(scope, "theory response extends flat_lcdm_same_host {}");
    let host = &null.report.findings["std.cosmology.same_host::paired_hosts"];
    let chi2 = host.measures["chi2.hi"].as_rational().unwrap();
    assert!(chi2 > q_int(5) && chi2 < q_int(6));
}

#[test]
fn duality_replays_transparent_propagation_before_judging_an_added_tilt() {
    let scope = "std.cosmology.duality";
    let run = companion_audit(
        scope,
        r#"theory response extends flat_lcdm_background {
      param epsilon in [-0.1, 0.1]
      predict propagation.tilt = epsilon
        assuming regime.flat_lcdm_background, regime.template_near_fiducial, ontology.cold_dark_matter
    }"#,
    );
    let summary = run.report.audit_summary.unwrap();
    assert_eq!(summary.complexity.free_parameters, 1);
    assert_eq!(summary.status, AuditStatus::Consistent);
    let null = companion_audit(scope, "theory response extends flat_lcdm_duality {}");
    let tilt = &null.report.findings["std.cosmology.duality::duality_tilt"];
    assert_eq!(tilt.measures["chi2"], "841/225");
}

#[test]
fn h0dn_baseline_tests_one_shared_expansion_history() {
    let scope = "std.cosmology.expansion.h0dn";
    let run = companion_audit(scope, "theory response extends flat_lcdm_h0dn {}");
    assert_eq!(
        run.report.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
    for block in ["h0dn_local", "early_cmb", "bao_desi_dr2"] {
        assert_eq!(
            run.report.findings[&format!("{scope}::{block}")]
                .disposition
                .class_key(),
            "compared"
        );
    }
    assert_eq!(
        run.report.findings[&format!("{scope}::global_joint")]
            .disposition
            .class_key(),
        "conflict"
    );
}

#[test]
fn dovekie_baseline_profiles_one_offset_and_leaves_the_r22_flow_transfer_open() {
    let scope = "std.cosmology.expansion.dovekie";
    let run = companion_audit(scope, "theory response extends flat_lcdm_dovekie {}");
    let summary = run.report.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Incomplete);
    assert_eq!(
        summary.unsatisfied_conditioning,
        ["regime.r22_kinematic_q0j0"]
    );
    let joint = &run.report.findings[&format!("{scope}::global_joint")];
    assert!(joint.measures.contains_key("witness.des_offset"));
    assert_eq!(
        run.report.findings[&format!("{scope}::dovekie_sn")]
            .disposition
            .class_key(),
        "compared"
    );
}
