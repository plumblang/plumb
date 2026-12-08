use plumb::domain::{AuditStatus, Disposition, Outcome};
use plumb::evaluate::num::{q_from_str, q_int};
use plumb::runner::{AuditSelection, RunOptions, lock_dir, run_audit};
use std::fs;

#[test]
fn quartic_optimizer_a_cannot_share_a_magnitude_between_calibration_and_shape() {
    let workspace = tempfile::tempdir().unwrap();
    let candidate = workspace.path().join("candidate.plumb");
    let point = workspace.path().join("witness.json");
    fs::write(
        workspace.path().join("referee.plumb"),
        "import std.astronomy.supernovae.pantheon_plus
import std.cosmology.lcdm (numeric.gl8_quadrature)
scope local_magnitude {
  allow calibration.pantheon_cepheid_distances, calibration.sn_standardization, calibration.pantheon_disjoint, numeric.gl8_quadrature
  check calibration: pantheon_plus_calibrator_mb accept chi2 <= 9
  check shape: pantheon_plus_disjoint_sn accept chi2 <= 40
}",
    )
    .unwrap();
    let source = include_str!("quartic_emg_magnitude.plumb");
    for (h, magnitude, expected) in [
        ("0.6963271", "-19.37624", AuditStatus::Contradicted),
        // Moving only H0 permits a common M_B, at the same Omega_m and cuts.
        ("0.7366", "-19.25", AuditStatus::Consistent),
    ] {
        fs::write(&candidate, source.replace("0.6963271", h)).unwrap();
        fs::write(&point, format!(r#"{{"M_B":"{magnitude} mag"}}"#)).unwrap();
        lock_dir(workspace.path()).unwrap();
        let report = run_audit(
            &candidate,
            AuditSelection {
                theory: Some("quartic_optimizer_a"),
                scope: Some("local_magnitude"),
                witness: Some(&point),
            },
            RunOptions::default(),
        )
        .unwrap()
        .report;
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for id in ["local_magnitude::calibration", "local_magnitude::shape"] {
            let finding = &report.findings[id];
            assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        }
        let joint = &report.findings["local_magnitude::global_joint"];
        assert_eq!(
            joint.measures["joint.blocks"],
            "local_magnitude::calibration,local_magnitude::shape"
        );
        assert!(joint.assumptions.contains("stat.pantheon_calibrator_shape"));
        if expected == AuditStatus::Contradicted {
            assert!(
                matches!(
                    joint.disposition,
                    Disposition::Evaluated {
                        outcome: Outcome::Conflict { .. }
                    }
                ),
                "{joint:?}"
            );
            assert_eq!(
                joint.measures["conflict_core"],
                "pantheon_plus_calibrator_mb,pantheon_plus_disjoint_sn"
            );
            assert_eq!(
                joint.measures["conditional.observed"],
                "pantheon_plus_disjoint_sn"
            );
            assert!(q_from_str(&joint.measures["conditional.chi2.lo"]).unwrap() > q_int(40));
        } else {
            assert_eq!(joint.disposition.class_key(), "compared", "{joint:?}");
        }
        assert_eq!(report.audit_summary.unwrap().status, expected);
    }
}
