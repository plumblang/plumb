use plumb::domain::{ConflictKind, Disposition, Outcome, RefusalReason};
use plumb::evaluate::num::q_from_str;
use plumb::runner::{AuditSelection, RunOptions, lock_dir, run_audit, run_check};
use std::fs;
use std::path::Path;

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

#[test]
fn planck_pr4_lensing_matches_cmblikes_and_refuses_unqualified_combinations() {
    let root = Path::new(ROOT);
    let run = run_check(
        &root.join("examples/cosmology/planck_pr4_lensing.plumb"),
        RunOptions {
            std_root: Some(&root.join("std")),
            locked: true,
            cache: false,
            ..RunOptions::default()
        },
    )
    .unwrap();
    let report = run.report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.expectations.len(), 7);
    for (name, passed) in &report.expectations {
        assert!(*passed, "{name}: {:?}", report.findings[name]);
    }

    // -2 * log_likelihood({"pp": spectrum}) from the pinned Cobaya CMBlikes.
    for (name, oracle) in [
        ("ffp10", "8.8634470960273077"),
        ("aps_reference", "9.9437732074956084"),
        ("amplified_ffp10", "474.7806562757122"),
    ] {
        let chi2 = report.findings[name].measures["chi2"]
            .as_rational()
            .unwrap();
        let oracle = q_from_str(oracle).unwrap();
        let tolerance = q_from_str("1e-13").unwrap() * &oracle;
        assert!(
            &oracle - &tolerance < chi2 && chi2 < &oracle + &tolerance,
            "{name}: {chi2} vs {oracle}"
        );
    }

    assert!(matches!(
        report.findings["amplified_ffp10"].disposition,
        Disposition::Evaluated {
            outcome: Outcome::Conflict {
                kind: ConflictKind::DeclaredBudgetExceeded,
                ..
            }
        }
    ));
    for (name, premise) in [
        (
            "missing_response",
            "calibration.planck_pr4_lensing_response",
        ),
        (
            "missing_marginalization",
            "regime.planck_pr4_lensing_cmbmarged",
        ),
    ] {
        assert!(matches!(
            &report.findings[name].disposition,
            Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning,
                blocked_by: Some(missing),
                ..
            } if missing == premise
        ));
    }
    for name in ["shared_aps_lensing", "shared_camspec_lensing"] {
        assert!(matches!(
            &report.findings[name].disposition,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                detail,
                ..
            } if detail.contains("benchmark.planck_pr4_lensing")
        ));
    }
}

#[test]
fn planck_pr4_lensing_routes_around_withheld_early_compression() {
    let root = Path::new(ROOT);
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("referee.plumb"),
        r#"
import std.cosmology.cmb.planck_pr4_lensing
import std.cosmology.cmb.early_lcdm

scope early_lensing {
  allow ontology.standard_bbn_recombination, regime.early_cmb_compression,
      calibration.planck_pr4_lensing_response, regime.planck_pr4_lensing_cmbmarged
  check early: planck_pr4_camspec_compressed accept chi2 <= 7.815
      when planck_pr4_reconstructed_cmb_lensing accept chi2 <= 16.919
}
"#,
    )
    .unwrap();
    let candidate = dir.path().join("candidate.plumb");
    fs::write(
        &candidate,
        r#"
import std.cosmology.cmb.planck_pr4_lensing
import std.cosmology.cmb.early_lcdm
import std.cosmology.cmb.plik_lite
import std.cosmology.cmb.act_dr6_spectra

theory no_lensing {
  assume ontology.standard_bbn_recombination, calibration.planck_pr4_lensing_response,
      regime.planck_pr4_lensing_cmbmarged
  predict early.theta_star = 0.01041027
  predict cosmo.omega_b = 0.02223208
  predict early.omega_bc = 0.14207901
  predict cmb.planck_pr4_lensing_bandpower = 0
}

theory compressed extends no_lensing {
  assume regime.early_cmb_compression
}
"#,
    )
    .unwrap();
    lock_dir(dir.path()).unwrap();

    let audit = |theory| {
        let mut report = run_audit(
            &candidate,
            AuditSelection {
                theory: Some(theory),
                scope: Some("early_lensing"),
                witness: None,
            },
            RunOptions {
                std_root: Some(&root.join("std")),
                cache: false,
                ..RunOptions::default()
            },
        )
        .unwrap()
        .report;
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        report.findings.remove("early_lensing::early").unwrap()
    };

    let compressed = audit("compressed");
    assert_eq!(compressed.disposition.class_key(), "compared");
    assert_eq!(compressed.observed.len(), 1);
    assert_eq!(compressed.observed[0].name, "planck_pr4_camspec_compressed");

    let routed = audit("no_lensing");
    let lensing = "planck_pr4_reconstructed_cmb_lensing";
    assert_eq!(routed.disposition.class_key(), "conflict", "{routed:?}");
    assert_eq!(routed.observed.len(), 1);
    assert_eq!(routed.observed[0].name, lensing);
    assert_eq!(
        routed.measures["supersession"],
        format!(
            "planck_pr4_camspec_compressed -> {lensing} when not regime.early_cmb_compression; when {lensing} accept chi2 <= 16.919"
        )
    );
}
