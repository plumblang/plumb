use crate::support::Case;
use crate::support::fixtures::repo_root;
use plumb::domain::{Disposition, RefusalReason};
use plumb::runner::{run_check, validate_dir};

#[test]
fn examples_workspace_validates_cleanly() {
    let summary = validate_dir(&repo_root().join("examples"))
        .expect("examples workspace must validate cleanly");
    assert_eq!(summary.modules, 12);
    assert_eq!(summary.artifacts, 9);
    assert!(summary.findings >= 30);
}

#[test]
fn runner_checks_plumb_modules_with_expected_dispositions() {
    let root = repo_root();
    let run = run_check(&root.join("examples/cosmology/desi_bao.plumb"), None).unwrap();
    assert_eq!(
        run.receipt.body.findings["free_ruler_scaling"]
            .disposition
            .class_key(),
        "conditional_result"
    );
    assert!(matches!(
        run.receipt.body.findings["desi_without_cdm"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            ..
        }
    ));
    assert_eq!(
        run.receipt.body.findings["desi_with_cdm"]
            .disposition
            .class_key(),
        "compared"
    );
}

#[test]
fn scope_after_propagates_blocked_by_upstream() {
    let src = r#"
import std.statistics

assumption ontology.cdm : PhysicalOntology
assumption stat.gauss   : StatisticalModel

inference obs_a : Scalar[demo.a, Dimensionless]
  value 1
  noise gaussian(sigma := 1) assuming stat.gauss
  conditioned on fiducial requires ontology.cdm

measurement obs_b : Scalar[demo.b, Dimensionless]
  value 1
  noise gaussian(sigma := 1) assuming stat.gauss

theory t
  param theta : Dimensionless

bridge b_a : t -> obs_a
  | a => theta

bridge b_b : t -> obs_b
  | b => theta

compare check_a : obs_a ~ b_a
  at theta := 1
  accept chi2 <= 4
  := by gaussian_ldlt

compare check_b : obs_b ~ b_b
  at theta := 1
  accept chi2 <= 4
  := by gaussian_ldlt

scope demo.ordered
  obligation check_a
  obligation check_b after check_a
"#;
    let checked = Case::inline("ordered.plumb", src).check();
    checked.assert_blocked_by(
        "check_a",
        RefusalReason::IncompatibleConditioning,
        "ontology.cdm",
    );
    checked.assert_blocked_by("check_b", RefusalReason::BlockedByUpstream, "check_a");
    checked.assert_assumptions("check_b", &["ontology.cdm", "stat.gauss"]);
}
