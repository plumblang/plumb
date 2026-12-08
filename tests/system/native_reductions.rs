use plumb::domain::{ConflictKind, Disposition, Outcome, RefusalReason, factor::IntervalBound};
use plumb::evaluate::num::{q_from_str, q_zero};
use plumb::runner::{RunOptions, default_std_root, lock_dir, run_check};
use std::{fs, path::Path};

const R22: &str = "std/astronomy/supernovae/shoes_2022.plumb";
const PANTHEON: &str = "std/astronomy/supernovae/pantheon_plus.plumb";
const DOVEKIE: &str = "std/astronomy/supernovae/des_dovekie.plumb";

fn contains(bound: &IntervalBound, expected: &str) {
    let expected = q_from_str(expected).unwrap();
    let lo = q_from_str(&bound.lo).unwrap();
    let hi = q_from_str(&bound.hi).unwrap();
    assert!(
        lo <= expected && expected <= hi,
        "{bound:?} misses {expected}"
    );
    assert!(hi - lo < q_from_str("1e-7").unwrap(), "{bound:?}");
}

#[test]
fn rung_factor_preserves_marginals_and_refuses_a_second_use() {
    let report = run_check(
        Path::new(R22),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.expectations.values().all(|value| *value));
    let mb = &report.emitted["shoes_2022_r22_summary.absolute_magnitude"];
    let flow = &report.emitted["shoes_2022_r22_summary.flow_intercept"];
    let joint = &report.emitted["shoes_2022_r22_summary"];
    assert_eq!(mb.identity, flow.identity);
    assert_eq!(mb.identity, joint.identity);
    contains(&mb.mean[0], "-19.2529171120");
    contains(&flow.mean[0], "-28.5708047446");
    contains(&mb.cov_stat[0][0], "0.00083513407479");
    contains(&flow.cov_stat[0][0], "0.00007823836085");
    contains(&joint.cov_stat[0][1], "0.00000844680182");
    assert!(matches!(
        report.findings["shoes_2022_r22_refuse_reuse"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence,
            ..
        }
    ));
}

#[test]
fn independent_probe_pins_the_std_fit_and_certifies_disagreement() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("probe.plumb");
    fs::write(
        dir.path().join("axes.json"),
        br#"{"schema_version":"plumb.axis_manifest/v1","id":"probe_axis","items":[{"id":"absolute_magnitude","role":"sn.m_b_pantheon_plus","unit":"mag","coordinate":""}]}"#,
    )
    .unwrap();
    fs::write(dir.path().join("design.csv"), "1\n").unwrap();
    fs::write(
        &entry,
        r#"
import std.astronomy.supernovae (sn.m_b_pantheon_plus, regime.r22_kinematic_q0j0)
import std.astronomy.supernovae.shoes_2022 (
  shoes_2022_r22_summary, calibration.shoes_2022_baseline, calibration.sn_standardization
)
artifact probe_axis: Axes from "axes.json"
artifact probe_design: CSV from "design.csv" axes probe_axis, probe_axis layout matrix
measurement matching: Vector[probe_axis, mag] {
  value -19.2529171120 mag
  noise gaussian(sigma = 0.02 mag)
}
measurement shifted: Vector[probe_axis, mag] {
  value -18 mag
  noise gaussian(sigma = 0.02 mag)
}
fit pass: matching ~ linear(probe_design) as q
  assuming calibration.shoes_2022_baseline, calibration.sn_standardization, regime.r22_kinematic_q0j0
  pin absolute_magnitude from shoes_2022_r22_summary.absolute_magnitude
  emit (M_B: sn.m_b_pantheon_plus = q["absolute_magnitude"])
  accept chi2 <= 1
  expect compared
  by validated_gls
fit disagreement: shifted ~ linear(probe_design)
  assuming calibration.shoes_2022_baseline, calibration.sn_standardization, regime.r22_kinematic_q0j0
  pin absolute_magnitude from shoes_2022_r22_summary.absolute_magnitude
  accept chi2 <= 1
  expect conflict certified_enclosure
  by validated_gls
"#,
    )
    .unwrap();
    lock_dir(dir.path()).unwrap();
    let report = run_check(
        &entry,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(
        report.expectations.values().all(|value| *value),
        "{:?}",
        report.findings
    );
    let result = &report.emitted["pass"];
    contains(&result.mean[0], "-19.2529171120");
    assert!(q_from_str(&result.cov_stat[0][0].hi).unwrap() < q_from_str("0.0004").unwrap());
    assert!(q_from_str(&result.chi2_min.lo).unwrap() == q_zero());
    assert_eq!(result.dof, 1);
    assert!(matches!(
        report.findings["disagreement"].disposition,
        Disposition::Evaluated {
            outcome: Outcome::Conflict {
                kind: ConflictKind::CertifiedEnclosure,
                ..
            }
        }
    ));
}

#[test]
fn pantheon_calibrator_factor_retains_the_source_lineage() {
    let report = run_check(
        Path::new(PANTHEON),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.expectations["pantheon_plus_calibrator_summary"]);
    let factor = &report.emitted["pantheon_plus_calibrator_summary"];
    assert_eq!(factor.axes[0].role, "sn.m_b_pantheon_plus");
    contains(&factor.mean[0], "-19.2488845401");
    contains(&factor.cov_stat[0][0], "0.00090635267135");
    assert!(
        factor
            .identity
            .keys()
            .any(|id| id.contains("pantheon_calibrators_77"))
    );
}

#[test]
fn pantheon_shape_refuses_an_independent_calibrator_pin() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("probe.plumb");
    fs::write(dir.path().join("design.csv"), ["1"; 20].join(",") + "\n").unwrap();
    fs::write(
        &entry,
        r#"
import std.astronomy.supernovae.pantheon_plus

artifact offset_design: CSV from "design.csv" axes pantheon_calibrator_axes, pantheon_disjoint_axes layout matrix

fit pin_calibrator: pantheon_plus_disjoint_sn ~ linear(offset_design)
  assuming calibration.pantheon_disjoint, calibration.pantheon_cepheid_distances, calibration.sn_standardization
  pin calibrator_mb from pantheon_plus_calibrator_summary.calibrator_mb
  expect blocked unknown_dataset_dependence
  by validated_gls
"#,
    )
    .unwrap();
    lock_dir(dir.path()).unwrap();
    let report = run_check(
        &entry,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    let refusal = &report.findings["pin_calibrator"].disposition;
    assert!(
        matches!(
            refusal,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                blocked_by: Some(factor),
                detail,
            } if factor == "pantheon_plus_calibrator_summary.calibrator_mb"
                && detail.contains("benchmark.pantheon_plus_magnitude_covariance")
        ),
        "{refusal:?}"
    );
}

#[test]
fn des_marginal_uses_joint_means_and_the_principal_covariance() {
    let report = run_check(
        Path::new(DOVEKIE),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.expectations["des_dovekie_summary"]);
    let split = &report.emitted["des_dovekie_summary"];
    let des = &report.emitted["des_dovekie_summary.des_only"];
    assert_eq!(des.identity, split.identity);
    assert_eq!(des.axes, split.axes[6..]);
    assert_eq!(des.mean, split.mean[6..]);
    for (actual, joint) in des.cov_stat.iter().zip(&split.cov_stat[6..]) {
        assert_eq!(actual, &joint[6..]);
    }
    let stored = include_str!("../../std/data/dovekie_split_cov.csv");
    for (row, artifact) in des.cov_stat.iter().zip(stored.lines().skip(6)) {
        for (bound, value) in row.iter().zip(artifact.split(',').skip(6)) {
            contains(bound, value);
        }
    }
}

#[test]
fn dovekie_split_refuses_its_des_only_factor_as_a_pin() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("probe.plumb");
    fs::write(
        &entry,
        r#"
import std.astronomy.supernovae.des_dovekie

fit pin_des: des_dovekie_split_sn ~ linear(dovekie_summary_design)
  assuming calibration.dovekie_split
  pin (dovekie_des_01, dovekie_des_02, dovekie_des_03, dovekie_des_04,
       dovekie_des_05, dovekie_des_06, dovekie_des_07, dovekie_des_08,
       dovekie_des_09, dovekie_des_10, dovekie_des_11, dovekie_des_12,
       dovekie_des_13, dovekie_des_14, dovekie_des_15, dovekie_des_16)
    from des_dovekie_summary.des_only
  expect blocked unknown_dataset_dependence
  by validated_gls
"#,
    )
    .unwrap();
    lock_dir(dir.path()).unwrap();
    let report = run_check(
        &entry,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    let refusal = &report.findings["pin_des"].disposition;
    assert!(
        matches!(
            refusal,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                blocked_by: Some(factor),
                detail,
            } if factor == "des_dovekie_summary.des_only"
                && detail.contains("dovekie_split_values")
        ),
        "{refusal:?}"
    );
}
