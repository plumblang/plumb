use plumb::check::Report;
use plumb::domain::{Disposition, Outcome};
use plumb::runner::{RunOptions, default_std_root, run_check};
use std::fmt::Write as _;
use std::fs;

fn checked(source: &str) -> Report {
    let candidate = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(candidate.path(), source).unwrap();
    let report = run_check(
        candidate.path(),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

// Two correlated blocks plus 63 padding rows take the validated covariance path.
// Without the drift the singleton windows are x in [-1, 1] and x in [3, 5].
fn drifted(limit: &str) -> Report {
    let mut source = format!(
        "role fixed: Dimensionless
role near: Dimensionless
role far: Dimensionless
assumption calibration.synthetic_drift: CalibrationAndInstrument \"Synthetic zero-point drift.\"
bounded drift: abs(delta) <= {limit} assuming calibration.synthetic_drift
measurement a: near = 0 +- 1 {{
  shared drift along 1
}}
measurement b: far = 4 +- 1 {{}}
correlated calibration: a, b cov 0.5
"
    );
    let mut padding = Vec::new();
    for i in 0..63 {
        writeln!(source, "measurement pad{i}: fixed = 0 +- 1 {{}}").unwrap();
        padding.push(format!("pad{i}"));
    }
    writeln!(
        source,
        "theory model {{
  x in [-2, 8]
  predict near = x
  predict far = x
  predict fixed = 0
}}
compare agreement: a, b, {} ~ model
  accept a.chi2 <= 1
  accept b.chi2 <= 1
  by consistency_graph",
        padding.join(", ")
    )
    .unwrap();
    checked(&source)
}

#[test]
fn a_bounded_drift_widens_its_affine_projection_by_its_support() {
    // |x| <= 1 + 1.5 stays disjoint from [3, 5].
    let report = drifted("1.5");
    let finding = &report.findings["agreement"];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated { outcome: Outcome::Conflict { witness, .. } }
                if witness.contains("budget projections on x are disjoint")
        ),
        "{finding:?}"
    );
    assert_eq!(finding.measures["conflict_core"], "a,b");
    assert_eq!(finding.measures["conflict_core.minimal"], "proved");

    // |x| <= 1 + 2.5 meets [3, 5], so only the drift admits a common point.
    let report = drifted("2.5");
    let finding = &report.findings["agreement"];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated { outcome: Outcome::SystematicsLimited { limited_by, .. } }
                if limited_by == &["drift"]
        ),
        "{finding:?}"
    );
}

#[test]
fn an_unbounded_drift_supplies_no_projection() {
    let report = drifted("inf");
    let finding = &report.findings["agreement"];
    assert_ne!(finding.disposition.class_key(), "conflict", "{finding:?}");
    assert!(!finding.measures.contains_key("conflict_core"));
}

// The pinned flat T1 acoustic-angle bound moves the CMB projection of free flat LCDM
// along theta. The Pantheon+ calibration and shape still exclude every remaining point.
#[test]
fn flat_t1_error_keeps_the_free_lcdm_core_certified() {
    let source = r#"
import std.cosmology.expansion

inference compressed_with_tangent_error: Vector[cmb_axes, Dimensionless] {
  value planck_pr4_camspec_compressed
  shared flat_theta_star_t1_error along cmb_mean["theta_direction"]
}

compare core_with_t1: pantheon_plus_calibrator_mb, pantheon_plus_disjoint_sn, compressed_with_tangent_error ~ flat_lcdm_background
  accept pantheon_plus_calibrator_mb.chi2 <= 9
  accept pantheon_plus_disjoint_sn.chi2 <= 40
  accept compressed_with_tangent_error.chi2 <= 9
  expect conflict certified_enclosure
  by consistency_graph

compare early_and_ladder_with_t1: compressed_with_tangent_error, pantheon_plus_calibrator_mb ~ flat_lcdm_background
  witness little_h = 0.6724786, b = 0.02223208, bc = 0.14207901, M_B = -19.252917112 mag
  accept compressed_with_tangent_error.chi2 <= 9
  accept pantheon_plus_calibrator_mb.chi2 <= 9
  expect compared
  by consistency_graph
"#;
    let candidate = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(candidate.path(), source).unwrap();
    let run = run_check(
        candidate.path(),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap();
    assert!(
        run.report.diagnostics.is_empty(),
        "{:?}",
        run.report.diagnostics
    );
    assert_eq!(run.receipt.body.expectations.len(), 2);
    for (name, passed) in &run.receipt.body.expectations {
        assert!(*passed, "{name}: {:?}", run.receipt.body.findings[name]);
    }
    let core = &run.receipt.body.findings["core_with_t1"];
    assert!(
        core.active_biases
            .iter()
            .any(|bias| bias.ends_with(".shared.flat_theta_star_t1_error"))
    );
}

// The Valcin age carries a 0.23 Gyr stellar-scale bound beside its 0.25 Gyr width.
// At 12.76 Gyr the central chi2 is 11.56 and the shifted chi2 is 6.15; at 12.6 Gyr
// even the shifted chi2 exceeds 9. The marginal check and the dense joint check, which
// use different kernels, must give the same verdict.
#[test]
fn marginal_and_joint_checks_agree_on_a_bounded_age_shift() {
    let report = checked(
        r#"
import std.cosmology.expansion

theory clock {
  t0 in [10, 16] Gyr
  M_B in [-19.6, -19.1] mag
  predict age.globular_cluster = t0
    assuming calibration.cluster_clock
  predict sn.m_b_pantheon_plus = M_B
    assuming calibration.shoes_2022_baseline, calibration.pantheon_cepheid_distances, calibration.sn_standardization
}

compare single_shifted: valcin_2026_gc_age ~ clock
  at t0 = 12.76 Gyr
  accept chi2 <= 9
  by consistency_graph

compare joint_shifted: pantheon_plus_calibrator_mb, valcin_2026_gc_age ~ clock
  at t0 = 12.76 Gyr, M_B = -19.25 mag
  accept pantheon_plus_calibrator_mb.chi2 <= 9
  accept valcin_2026_gc_age.chi2 <= 9
  by consistency_graph

compare single_free: valcin_2026_gc_age ~ clock
  witness t0 = 12.76 Gyr
  accept chi2 <= 9
  by consistency_graph

compare joint_free: pantheon_plus_calibrator_mb, valcin_2026_gc_age ~ clock
  witness t0 = 12.76 Gyr, M_B = -19.25 mag
  accept pantheon_plus_calibrator_mb.chi2 <= 9
  accept valcin_2026_gc_age.chi2 <= 9
  by consistency_graph

compare single_beyond: valcin_2026_gc_age ~ clock
  at t0 = 12.6 Gyr
  accept chi2 <= 9
  by consistency_graph

compare joint_beyond: pantheon_plus_calibrator_mb, valcin_2026_gc_age ~ clock
  at t0 = 12.6 Gyr, M_B = -19.25 mag
  accept pantheon_plus_calibrator_mb.chi2 <= 9
  accept valcin_2026_gc_age.chi2 <= 9
  by consistency_graph
"#,
    );
    for (case, verdict) in [
        ("shifted", "systematics_limited"),
        ("free", "compared"),
        ("beyond", "conflict"),
    ] {
        for kernel in ["single", "joint"] {
            let finding = &report.findings[&format!("{kernel}_{case}")];
            assert_eq!(
                finding.disposition.class_key(),
                verdict,
                "{kernel}_{case}: {finding:?}"
            );
        }
    }
    let joint = &report.findings["joint_shifted"];
    assert!(matches!(
        &joint.disposition,
        Disposition::Evaluated { outcome: Outcome::SystematicsLimited { limited_by, .. } }
            if limited_by == &["valcin_stellar_scale"]
    ));
    assert!(joint.measures.contains_key("chi2_no_sys.lo"));
}
