use plumb::check::Report;
use plumb::domain::{Disposition, Outcome};
use plumb::evaluate::num::{q_from_str, q_int};
use plumb::runner::run_check_with_std;
use std::fs;

fn check_bbn(source: &str) -> Report {
    let directory = tempfile::tempdir().unwrap();
    let entry = directory.path().join("bbn.plumb");
    fs::write(&entry, source).unwrap();
    let report = run_check_with_std(&entry, None, None).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for (id, passed) in &report.expectations {
        assert!(*passed, "{id}: {:?}", report.findings[id]);
    }
    report
}

#[test]
fn release_hull_has_agreement_an_existential_pass_and_a_conflict() {
    let report = check_bbn(
        r#"
import std.cosmology.bbn.deuterium (bbn_release_dh_at_0224, bbn_release_dh_at_0228, bbn_release_dh_at_0250, regime.bbn_two_release_dh)
import std.cosmology.bbn.primordial (cooke_2018_dh, calibration.primordial_deuterium_fit)

compare standard_bbn: cooke_2018_dh ~ bbn_release_dh_at_0224
  assuming calibration.primordial_deuterium_fit, regime.bbn_two_release_dh
  accept chi2 <= 9
  expect compared
  by bounded_gaussian

compare prescription_sensitive: cooke_2018_dh ~ bbn_release_dh_at_0228
  assuming calibration.primordial_deuterium_fit, regime.bbn_two_release_dh
  accept chi2 <= 9
  expect systematics_limited
  by bounded_gaussian

compare neither_release: cooke_2018_dh ~ bbn_release_dh_at_0250
  assuming calibration.primordial_deuterium_fit, regime.bbn_two_release_dh
  accept chi2 <= 9
  expect conflict
  by bounded_gaussian

compare unqualified_release_hull: cooke_2018_dh ~ bbn_release_dh_at_0224
  assuming regime.bbn_two_release_dh
  accept chi2 <= 9
  expect blocked incompatible_conditioning from calibration.primordial_deuterium_fit
  by bounded_gaussian
"#,
    );
    assert_eq!(report.expectations.len(), 4);
    let finding = &report.findings["prescription_sensitive"];
    assert!(matches!(
        &finding.disposition,
        Disposition::Evaluated {
            outcome: Outcome::SystematicsLimited { limited_by, .. },
        } if limited_by.iter().any(|bias| bias == "bbn_dh_prescription")
    ));
    assert!(q_from_str(&finding.measures["chi2.lo"]).unwrap() < q_int(9));
    assert!(q_from_str(&finding.measures["chi2.hi"]).unwrap() > q_int(9));
}
