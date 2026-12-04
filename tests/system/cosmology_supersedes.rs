use plumb::check::Report;
use plumb::domain::{AuditStatus, Disposition, NextAction, RefusalReason};
use plumb::runner::run_audit;
use std::fs;

const CMB: &str = "std.cosmology.cmb.drag_ruler";
const CMB_MODULE: &str = "std.cosmology.cmb.early_lcdm";
const CMB_BLOCK: &str = "std.cosmology.cmb.drag_ruler::ruler";
const EARLY_GRANTS: &str = "ontology.cold_dark_matter, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination, ontology.planck_base_gravity";
const EXPANSION: &str = "std.cosmology.expansion";

fn audit(module: &str, scope: &str, predictions: &str) -> Report {
    let dir = tempfile::tempdir().unwrap();
    let candidate = dir.path().join("candidate.plumb");
    fs::write(
        &candidate,
        format!("import {module}\ntheory candidate {{\n{predictions}\n}}"),
    )
    .unwrap();
    run_audit(&candidate, None, None, "candidate", scope, None)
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
        AuditStatus::NotContradicted
    );

    for (theta, expected, status) in [
        // These residuals give chi2 about 5.55 and 8.2, bracketing the vector cut.
        ("0.0104158", "compared", AuditStatus::NotContradicted),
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
    assert_eq!(summary.status, AuditStatus::Uncovered);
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
        AuditStatus::NotContradicted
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
    assert_eq!(summary.status, AuditStatus::Uncovered);
    assert_eq!(summary.next_action, NextAction::EscalateTier);
    assert_eq!(
        summary.unsatisfied_conditioning,
        ["regime.early_cmb_compression"]
    );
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
    assert_eq!(summary.status, AuditStatus::Uncovered);
    assert!(
        summary
            .unsatisfied_conditioning
            .contains(&"regime.early_cmb_compression".into())
    );
}
