use plumb::check::Report;
use plumb::domain::{AuditStatus, Disposition, NextAction, RefusalReason};
use plumb::runner::{AuditSelection, RunOptions, run_audit};
use std::fs;

const CMB: &str = "std.cosmology.cmb.drag_ruler";
const CMB_MODULE: &str = "std.cosmology.cmb.early_lcdm";
const CMB_BLOCK: &str = "std.cosmology.cmb.drag_ruler::ruler";
const EARLY_GRANTS: &str = "ontology.cold_dark_matter, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination, ontology.planck_base_gravity";
const BBN: &str = "std.cosmology.bbn.baryon_density";
const BBN_BLOCK: &str = "std.cosmology.bbn.baryon_density::deuterium";
const EXPANSION: &str = "std.cosmology.expansion";
const ACT_MODULE: &str = "std.cosmology.cmb.act_dr6_spectra\nimport std.cosmology.cmb.early_lcdm";

fn audit(module: &str, scope: &str, predictions: &str) -> Report {
    let dir = tempfile::tempdir().unwrap();
    let candidate = dir.path().join("candidate.plumb");
    fs::write(
        &candidate,
        format!("import {module}\ntheory candidate {{\n{predictions}\n}}"),
    )
    .unwrap();
    run_audit(
        &candidate,
        AuditSelection {
            theory: Some("candidate"),
            scope: Some(scope),
            witness: None,
        },
        RunOptions::default(),
    )
    .unwrap()
    .report
}

fn assert_routed(report: &Report, block: &str, from: &str, to: &str, premise: &str, cut: &str) {
    let finding = &report.findings[block];
    assert_eq!(finding.observed.len(), 1);
    assert_eq!(finding.observed[0].name, to);
    assert_eq!(
        finding.measures["supersession"],
        format!("{from} -> {to} when not {premise}; when {to} accept chi2 <= {cut}")
    );
}

#[test]
fn planck_drag_ruler_routes_to_the_full_early_cmb_vector() {
    let run = |predictions: &str| audit(CMB_MODULE, CMB, predictions);
    let standard = run(&format!(
        "assume {EARLY_GRANTS}, regime.flat_lcdm_background\npredict cosmo.drag_horizon = 147.09 Mpc"
    ));
    let finding = &standard.findings[CMB_BLOCK];
    assert_eq!(finding.observed[0].name, "planck_2018_rd");
    assert!(!finding.measures.contains_key("supersession"));
    assert_eq!(finding.disposition.class_key(), "compared");
    assert_eq!(
        standard.audit_summary.unwrap().status,
        AuditStatus::Consistent
    );

    for (theta, expected, status) in [
        // These residuals give chi2 about 5.55 and 8.2, bracketing the vector cut.
        ("0.0104158", "compared", AuditStatus::Consistent),
        ("0.010417", "conflict", AuditStatus::Contradicted),
    ] {
        let report = run(&format!(
            "assume {EARLY_GRANTS}, regime.early_cmb_compression
             predict cosmo.drag_horizon = 147.09 Mpc
             predict early.theta_star = {theta}
             predict cosmo.omega_b = 0.02223208
             predict early.omega_bc = 0.14207901"
        ));
        let finding = &report.findings[CMB_BLOCK];
        assert_eq!(finding.disposition.class_key(), expected, "{finding:?}");
        assert_routed(
            &report,
            CMB_BLOCK,
            "planck_2018_rd",
            "planck_pr4_camspec_compressed",
            "regime.flat_lcdm_background",
            "7.815",
        );
        assert!(!finding.assumptions.contains("regime.flat_lcdm_background"));
        assert_eq!(report.audit_summary.unwrap().status, status);
    }

    let missing = run(&format!(
        "assume {EARLY_GRANTS}, regime.early_cmb_compression\npredict cosmo.drag_horizon = 147.09 Mpc"
    ));
    assert_routed(
        &missing,
        CMB_BLOCK,
        "planck_2018_rd",
        "planck_pr4_camspec_compressed",
        "regime.flat_lcdm_background",
        "7.815",
    );
    assert!(matches!(
        missing.findings[CMB_BLOCK].disposition,
        Disposition::Blocked {
            reason: RefusalReason::MissingBridge,
            ..
        }
    ));
    let summary = missing.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Incomplete);
    assert_eq!(summary.next_action, NextAction::ProvideBridge);
}

#[test]
fn routed_early_cmb_vector_leaves_the_drag_horizon_unchecked() {
    let report = audit(
        CMB_MODULE,
        CMB,
        &format!(
            "assume {EARLY_GRANTS}, regime.early_cmb_compression
             predict cosmo.drag_horizon = 100 Mpc
             predict early.theta_star = 0.01041027
             predict cosmo.omega_b = 0.02223208
             predict early.omega_bc = 0.14207901"
        ),
    );
    assert_routed(
        &report,
        CMB_BLOCK,
        "planck_2018_rd",
        "planck_pr4_camspec_compressed",
        "regime.flat_lcdm_background",
        "7.815",
    );
    assert_eq!(
        report.findings[CMB_BLOCK].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        report.audit_summary.unwrap().status,
        AuditStatus::Consistent
    );
}

#[test]
fn routed_early_cmb_vector_requires_valid_compression() {
    let report = audit(
        CMB_MODULE,
        CMB,
        &format!(
            "assume {EARLY_GRANTS}
             predict cosmo.drag_horizon = 147.09 Mpc
             predict early.theta_star = 0.01041027
             predict cosmo.omega_b = 0.02223208
             predict early.omega_bc = 0.14207901"
        ),
    );
    assert_routed(
        &report,
        CMB_BLOCK,
        "planck_2018_rd",
        "planck_pr4_camspec_compressed",
        "regime.flat_lcdm_background",
        "7.815",
    );
    assert!(matches!(
        &report.findings[CMB_BLOCK].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "regime.early_cmb_compression"
    ));
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Incomplete);
    assert_eq!(summary.next_action, NextAction::CheckConditioning);
    assert_eq!(
        summary.unsatisfied_conditioning,
        ["regime.early_cmb_compression"]
    );
}

#[test]
fn mossa_baryon_density_routes_to_the_absorber_abundance() {
    let run = |predictions: &str| audit("std.cosmology.bbn.deuterium", BBN, predictions);
    let standard = run(
        "predict cosmo.omega_b = 0.02233 assuming regime.mossa_2020_rates, regime.conserved_baryon_photon_ratio, calibration.primordial_deuterium_fit",
    );
    let finding = &standard.findings[BBN_BLOCK];
    assert_eq!(finding.observed[0].name, "mossa_2020_bbn_baryon_density");
    assert!(!finding.measures.contains_key("supersession"));
    assert_eq!(finding.disposition.class_key(), "compared");
    assert_eq!(
        standard.audit_summary.unwrap().status,
        AuditStatus::Consistent
    );

    for (ratio, kept, dropped, expected, status) in [
        (
            "2.527e-5",
            "regime.conserved_baryon_photon_ratio",
            "regime.mossa_2020_rates",
            "compared",
            AuditStatus::Consistent,
        ),
        (
            "2.587e-5",
            "regime.mossa_2020_rates",
            "regime.conserved_baryon_photon_ratio",
            "conflict",
            AuditStatus::Contradicted,
        ),
    ] {
        let report = run(&format!(
            "assume calibration.primordial_deuterium_fit, {kept}
             predict cosmo.omega_b = 0.02233
             predict bbn.deuterium_ratio = {ratio}"
        ));
        let finding = &report.findings[BBN_BLOCK];
        assert_eq!(finding.disposition.class_key(), expected, "{finding:?}");
        assert_routed(
            &report,
            BBN_BLOCK,
            "mossa_2020_bbn_baryon_density",
            "cooke_2018_dh_for_bbn",
            dropped,
            "3.841",
        );
        assert!(
            finding.observed[0]
                .lineage
                .origins
                .contains("std.cosmology.bbn.primordial.cooke_2018_dh")
        );
        assert_eq!(report.audit_summary.unwrap().status, status);
    }
}

#[test]
fn mossa_density_routes_once_when_both_bbn_premises_are_missing() {
    for (ratio, expected, status) in [
        ("2.527e-5", "compared", AuditStatus::Consistent),
        ("2.587e-5", "conflict", AuditStatus::Contradicted),
    ] {
        let report = audit(
            "std.cosmology.bbn.deuterium",
            BBN,
            &format!(
                "assume calibration.primordial_deuterium_fit
                 predict cosmo.omega_b = 0.03
                 predict bbn.deuterium_ratio = {ratio}"
            ),
        );
        assert_routed(
            &report,
            BBN_BLOCK,
            "mossa_2020_bbn_baryon_density",
            "cooke_2018_dh_for_bbn",
            "regime.conserved_baryon_photon_ratio,regime.mossa_2020_rates",
            "3.841",
        );
        let finding = &report.findings[BBN_BLOCK];
        assert_eq!(finding.disposition.class_key(), expected, "{finding:?}");
        assert_eq!(report.audit_summary.unwrap().status, status);
    }
}

#[test]
fn routed_mossa_density_requires_a_deuterium_bridge() {
    let report = audit(
        "std.cosmology.bbn.deuterium",
        BBN,
        "assume regime.conserved_baryon_photon_ratio, calibration.primordial_deuterium_fit
         predict cosmo.omega_b = 0.02233",
    );
    assert_routed(
        &report,
        BBN_BLOCK,
        "mossa_2020_bbn_baryon_density",
        "cooke_2018_dh_for_bbn",
        "regime.mossa_2020_rates",
        "3.841",
    );
    assert!(matches!(
        report.findings[BBN_BLOCK].disposition,
        Disposition::Blocked {
            reason: RefusalReason::MissingBridge,
            ..
        }
    ));
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Incomplete);
    assert_eq!(summary.next_action, NextAction::ProvideBridge);
}

#[test]
fn routed_mossa_density_requires_absorber_calibration() {
    let run = |baryon_density| {
        audit(
            "std.cosmology.bbn.deuterium",
            BBN,
            &format!(
                "assume regime.conserved_baryon_photon_ratio
                 predict cosmo.omega_b = {baryon_density}
                 predict bbn.deuterium_ratio = 2.527e-5"
            ),
        )
    };
    let uncalibrated = run("0.02233");
    assert_eq!(
        uncalibrated.findings[BBN_BLOCK].observed[0].name,
        "mossa_2020_bbn_baryon_density"
    );
    // The grant satisfies the Mossa lineage only while reading the omega_b prediction.
    let routed = run("0.02233 assuming calibration.primordial_deuterium_fit");
    assert_routed(
        &routed,
        BBN_BLOCK,
        "mossa_2020_bbn_baryon_density",
        "cooke_2018_dh_for_bbn",
        "regime.mossa_2020_rates",
        "3.841",
    );
    for report in [uncalibrated, routed] {
        assert!(matches!(
            &report.findings[BBN_BLOCK].disposition,
            Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning,
                blocked_by: Some(premise),
                ..
            } if premise == "calibration.primordial_deuterium_fit"
        ));
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.status, AuditStatus::Incomplete);
        assert_eq!(summary.next_action, NextAction::CheckConditioning);
        assert_eq!(
            summary.unsatisfied_conditioning,
            ["calibration.primordial_deuterium_fit"]
        );
    }
}

#[test]
fn expansion_still_requires_valid_cmb_compression() {
    let report = audit(
        EXPANSION,
        EXPANSION,
        "assume ontology.standard_bbn_recombination
         predict early.theta_star = 0.01041027
         predict cosmo.omega_b = 0.02223208
         predict early.omega_bc = 0.14207901
         predict bbn.deuterium_ratio = 2.527e-5 assuming calibration.primordial_deuterium_fit",
    );
    let early = &report.findings["std.cosmology.expansion::early"];
    assert_eq!(early.observed[0].name, "planck_pr4_camspec_compressed");
    assert!(!early.measures.contains_key("supersession"));
    assert!(matches!(
        &early.disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "regime.early_cmb_compression"
    ));
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Incomplete);
    assert!(
        summary
            .unsatisfied_conditioning
            .contains(&"regime.early_cmb_compression".into())
    );
}

const ACT: &str = "std.cosmology.cmb.act_dr6_floor";
const ACT_BLOCK: &str = "std.cosmology.cmb.act_dr6_floor::early";
const ACT_GRANTS: &str = "ontology.standard_bbn_recombination, regime.lensed_primary_cmb_spectra, regime.act_dr6_foreground_model";

/// Reads the named column of the pinned CAMB reference bandpowers of the ACT DR6 example.
fn act_reference(column: &str) -> [String; 3] {
    let reference = fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("examples/data/act_dr6_camb_reference.csv"),
    )
    .unwrap();
    let mut lines = reference.lines();
    let column = lines
        .next()
        .unwrap()
        .split(',')
        .position(|name| name == column)
        .unwrap();
    let mut spectra: [Vec<&str>; 3] = Default::default();
    for row in lines {
        let fields: Vec<_> = row.split(',').collect();
        let spectrum = ["tt", "te", "ee"]
            .iter()
            .position(|s| fields[0].starts_with(s))
            .unwrap();
        spectra[spectrum].push(fields[column]);
    }
    spectra.map(|bands| {
        assert_eq!(bands.len(), 45);
        format!("1e-12 K^2 * [{}][band]", bands.join(", "))
    })
}

fn act_candidate(column: &str, grants: &str) -> String {
    let [tt, te, ee] = act_reference(column);
    format!(
        "param A_act in [1, 1]
         param P_act in [1, 1]
         assume {grants}
         predict cmb.act_dr6_tt_bandpower(band) = act_dr6_tt_response({tt}, A_act)
         predict cmb.act_dr6_te_bandpower(band) = act_dr6_te_response({te}, A_act, P_act)
         predict cmb.act_dr6_ee_bandpower(band) = act_dr6_ee_response({ee}, A_act, P_act)
         predict cmb.act_dr6_calibration = A_act"
    )
}

fn assert_act_routed(report: &Report) {
    let finding = &report.findings[ACT_BLOCK];
    let observed: Vec<_> = finding.observed.iter().map(|o| o.name.as_str()).collect();
    assert_eq!(observed, ["act_dr6_calibration_prior", "act_dr6_cmb_only"]);
    assert!(
        finding.measures["supersession"]
            .as_str()
            .unwrap()
            .starts_with("planck_pr4_camspec_compressed -> "),
        "{:?}",
        finding.measures["supersession"]
    );
    assert!(
        finding.measures["supersession"]
            .as_str()
            .unwrap()
            .ends_with("accept chi2 <= 164.216"),
        "{:?}",
        finding.measures["supersession"]
    );
}

#[test]
fn act_dr6_bandpowers_replace_the_early_compression() {
    let calibrated = format!("{ACT_GRANTS}, calibration.act_dr6_lite_response");
    for (column, expected, status) in [
        ("lcdm_uk2", "compared", AuditStatus::Consistent),
        ("h73_uk2", "conflict", AuditStatus::Contradicted),
    ] {
        let report = audit(ACT_MODULE, ACT, &act_candidate(column, &calibrated));
        assert_act_routed(&report);
        let finding = &report.findings[ACT_BLOCK];
        assert_eq!(finding.disposition.class_key(), expected, "{finding:?}");
        assert!(!finding.assumptions.contains("regime.early_cmb_compression"));
        assert_eq!(report.audit_summary.unwrap().status, status);
    }

    // Keeping the compression but dropping standard recombination also routes.
    let nonstandard = audit(
        ACT_MODULE,
        ACT,
        &act_candidate(
            "lcdm_uk2",
            &calibrated.replace(
                "ontology.standard_bbn_recombination",
                "regime.early_cmb_compression",
            ),
        ),
    );
    assert_act_routed(&nonstandard);
    assert_eq!(
        nonstandard.findings[ACT_BLOCK].disposition.class_key(),
        "compared"
    );

    let uncalibrated = audit(ACT_MODULE, ACT, &act_candidate("lcdm_uk2", ACT_GRANTS));
    assert_act_routed(&uncalibrated);
    assert!(matches!(
        &uncalibrated.findings[ACT_BLOCK].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "calibration.act_dr6_lite_response"
    ));
    let summary = uncalibrated.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Incomplete);
    assert_eq!(summary.next_action, NextAction::CheckConditioning);
}

#[test]
fn act_dr6_bandpowers_and_calibration_prior_are_one_promotion_hop() {
    let dir = tempfile::tempdir().unwrap();
    let module = dir.path().join("module.plumb");
    fs::write(
        &module,
        format!(
            "import {ACT_MODULE}
theory candidate {{
  assume ontology.standard_bbn_recombination
  predict early.theta_star = 0.0104112
  predict cosmo.omega_b = 0.02249754018
  predict early.omega_bc = 0.14168939108
}}
compare early : planck_pr4_camspec_compressed ~ candidate accept chi2 <= 9 by gaussian_ldlt
"
        ),
    )
    .unwrap();
    let report = plumb::runner::run_check(
        &module,
        plumb::runner::RunOptions {
            std_root: plumb::runner::default_std_root().as_deref(),
            ..Default::default()
        },
    )
    .unwrap()
    .report;
    let goal = report
        .open_goals
        .iter()
        .find(|g| g.observation.as_deref() == Some("planck_pr4_camspec_compressed"))
        .unwrap_or_else(|| panic!("{:#?}", report.open_goals));
    assert_eq!(
        goal.promotion_targets,
        ["act_dr6_calibration_prior", "act_dr6_cmb_only"]
    );
    assert!(!goal.summary.contains("ambiguous"), "{goal:#?}");
    assert_eq!(
        goal.next_step().as_deref(),
        Some(
            "test against `act_dr6_calibration_prior` and `act_dr6_cmb_only` together instead of `planck_pr4_camspec_compressed` (via `supersedes`)"
        )
    );
}

#[test]
fn act_dr6_floor_keeps_the_compression_for_early_lcdm_candidates() {
    let coordinates = "predict early.theta_star = 0.0104112
         predict cosmo.omega_b = 0.02249754018
         predict early.omega_bc = 0.14168939108";
    let standard = audit(
        ACT_MODULE,
        ACT,
        &format!(
            "assume ontology.standard_bbn_recombination, regime.early_cmb_compression\n{coordinates}"
        ),
    );
    let finding = &standard.findings[ACT_BLOCK];
    assert_eq!(finding.observed[0].name, "planck_pr4_camspec_compressed");
    assert!(!finding.measures.contains_key("supersession"));
    assert_eq!(finding.disposition.class_key(), "compared");

    let compressed_only = audit(
        ACT_MODULE,
        ACT,
        &format!("assume {ACT_GRANTS}, calibration.act_dr6_lite_response\n{coordinates}"),
    );
    assert_act_routed(&compressed_only);
    assert!(matches!(
        compressed_only.findings[ACT_BLOCK].disposition,
        Disposition::Blocked {
            reason: RefusalReason::MissingBridge,
            ..
        }
    ));
    assert_eq!(
        compressed_only.audit_summary.unwrap().status,
        AuditStatus::Incomplete
    );
}
