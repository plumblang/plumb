use plumb::check::Report;
use plumb::domain::{Disposition, Outcome};
use plumb::runner::run_check;
use std::fmt::Write as _;
use std::fs;

fn checked(source: &str) -> Report {
    let candidate = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(candidate.path(), source).unwrap();
    let report = run_check(candidate.path(), None).unwrap().report;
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

    // |x| <= 1 + 2.5 meets [3, 5], so a shared offset admits a common point.
    let report = drifted("2.5");
    let finding = &report.findings["agreement"];
    assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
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
    let run = run_check(candidate.path(), None).unwrap();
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
