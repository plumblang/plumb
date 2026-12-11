use plumb::domain::{AuditStatus, Disposition, Finding, RefusalReason};
use plumb::evaluate::num::{Q, q_from_str};
use plumb::runner::{AuditSelection, RunOptions, run_audit, run_check};
use std::fs;
use std::path::Path;

const MODULE: &str = "std.cosmology.lss.desi_dr1_lrg2_multipoles";
const EXAMPLE: &str = "examples/cosmology/desi_dr1_lrg2_multipoles.plumb";
const REFERENCE_POLES: &str = include_str!("../../examples/data/desi_dr1_lrg2_reference_poles.csv");

// mpmath (60 digits) from the SHA-verified DESI HDF5 after binary64 pairwise
// symmetrization. At each amplitude, form r = d - W P and solve C x = r.
const REFERENCE_CHI2: &str = "25.95985732348451811274653144907645137279363950447150995";
const RESCALED_CHI2: &str = "218.7157806371782150119996208664371332073193058965012839";

fn measure(finding: &Finding, name: &str) -> Q {
    q_from_str(&finding.measures[name]).unwrap()
}

fn assert_chi2(finding: &Finding, prefix: &str, oracle: &str) {
    let expected = q_from_str(oracle).unwrap();
    let tolerance = q_from_str("0.000000002").unwrap();
    let lo = measure(finding, &format!("{prefix}.lo"));
    let hi = measure(finding, &format!("{prefix}.hi"));
    assert!(
        lo <= expected && expected <= hi,
        "oracle {oracle}, Plumb [{lo}, {hi}]"
    );
    assert!(
        lo >= &expected - &tolerance && hi <= &expected + &tolerance,
        "oracle {oracle}, Plumb [{lo}, {hi}]"
    );
}

#[test]
fn desi_dr1_lrg2_multipoles_matches_hdf5_oracle_and_requires_catalogue_grid() {
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join(EXAMPLE);
    let report = run_check(&example, RunOptions::default()).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.expectations.len(), 3);
    for (name, passed) in &report.expectations {
        assert!(*passed, "{name}: {:?}", report.findings[name]);
    }
    assert_chi2(
        &report.findings["lrg2_reference_pass"],
        "chi2",
        REFERENCE_CHI2,
    );
    assert_chi2(
        &report.findings["lrg2_rescaled_conflict"],
        "chi2",
        RESCALED_CHI2,
    );
    assert!(matches!(
        &report.findings["lrg2_missing_catalogue_grid"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "calibration.desi_dr1_lrg2_catalogue_grid"
    ));
}

#[test]
fn desi_dr1_lrg2_multipoles_refuses_overlapping_reductions() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("overlap.plumb");
    fs::write(
        &path,
        format!(
            "import {MODULE}
import std.cosmology.lss.growth (desi_dr1_lrg2_fsigma8, growth.desi_lrg2)
import std.cosmology.lss.desi_dr1_full_shape (desi_dr1_lrg2_shape_fit, bao.d_h_over_d_m, growth.desi_shapefit_m_plus_n)
import std.cosmology.lss.desi_dr2_bao (desi_dr2_bao)
import std.cosmology.flrw (bao.d_m_over_r_d, bao.d_h_over_r_d, bao.d_v_over_r_d)
theory proposal {{
  predict lss.desi_dr1_lrg2_rotated_power = 0
  predict growth.desi_lrg2 = 0
  predict growth.desi_shapefit_m_plus_n = 0
  predict bao.d_h_over_d_m = 0
  predict bao.d_m_over_r_d = 0
  predict bao.d_h_over_r_d = 0
  predict bao.d_v_over_r_d = 0
}}
compare growth: desi_dr1_lrg2_multipoles, desi_dr1_lrg2_fsigma8 ~ proposal accept chi2 <= 100 by consistency_graph
compare shape: desi_dr1_lrg2_multipoles, desi_dr1_lrg2_shape_fit ~ proposal accept chi2 <= 100 by consistency_graph
compare bao: desi_dr1_lrg2_multipoles, desi_dr2_bao ~ proposal accept chi2 <= 100 by consistency_graph"
        ),
    )
    .unwrap();
    let report = run_check(&path, RunOptions::default()).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for name in ["growth", "shape", "bao"] {
        let finding = &report.findings[name];
        assert!(
            matches!(
                finding.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::UnknownDatasetDependence,
                    ..
                }
            ),
            "{name}: {finding:?}"
        );
        assert_eq!(finding.measures["overlap.class"], "SharedLineage");
    }
}

#[test]
fn desi_dr1_lrg2_multipoles_supersedes_each_compression() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("candidate.plumb");
    for (name, summary, retained, broken) in [
        (
            "growth",
            "desi_dr1_lrg2_fsigma8",
            "",
            "regime.velocity_index",
        ),
        (
            "shape",
            "desi_dr1_lrg2_shape_fit",
            ", regime.velocity_index",
            "regime.template_near_fiducial",
        ),
    ] {
        let scope = format!("std.cosmology.lss.desi_dr1_lrg2_{name}_floor");
        fs::write(
            &path,
            format!(
                "import {MODULE}
import std.cosmology.lss.growth (regime.shapefit_response, regime.velocity_index)
def rotated = matvec(desi_dr1_lrg2_window, [{}])
theory candidate {{
  assume regime.desi_dr1_lrg2_redshift_space, calibration.desi_dr1_lrg2_catalogue_grid,
      calibration.desi_dr1_lrg2_rotated_window, regime.shapefit_response{retained}
  predict lss.desi_dr1_lrg2_rotated_power(row) = rotated[row]
}}",
                REFERENCE_POLES.trim(),
            ),
        )
        .unwrap();
        let report = run_audit(
            &path,
            AuditSelection {
                theory: Some("candidate"),
                scope: Some(&scope),
                witness: None,
            },
            RunOptions::default(),
        )
        .unwrap()
        .report;
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let finding = &report.findings[&format!("{scope}::{name}")];
        assert_eq!(finding.observed.len(), 1);
        assert_eq!(finding.observed[0].name, "desi_dr1_lrg2_multipoles");
        assert!(
            finding.measures["supersession"].starts_with(&format!(
                "{summary} -> desi_dr1_lrg2_multipoles when not {broken}"
            )),
            "{finding:?}"
        );
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Consistent
        );
    }
}
