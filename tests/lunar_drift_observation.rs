use plumb::domain::{Disposition, RefusalReason};
use plumb::runner::run_check;
use std::fs;

#[test]
fn lunar_drift_uses_the_signed_linear_fit_with_its_ephemeris() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("local_drift.plumb");
    fs::write(
        &path,
        r#"
import std.gravity.llr

theory local_drift {
  rate: 1/yr
  predict gravity.g_dot_over_g = rate
    assuming regime.llr_linear_ephemeris
}

compare centre: biskupek_2021_lunar_g_drift ~ local_drift
  at rate = -5e-15 yr^-1
  accept chi2 <= 9
  by gaussian_ldlt

compare four_scales_above: biskupek_2021_lunar_g_drift ~ local_drift
  at rate = 33.4e-15 yr^-1
  accept chi2 <= 9
  by gaussian_ldlt

theory different_ephemeris {
  predict gravity.g_dot_over_g = -5e-15 yr^-1
}

compare missing_fit: biskupek_2021_lunar_g_drift ~ different_ephemeris
  accept chi2 <= 9
  by gaussian_ldlt
"#,
    )
    .unwrap();
    let report = run_check(&path, None).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let centre = &report.findings["centre"];
    assert_eq!(centre.disposition.class_key(), "compared");
    assert_eq!(centre.measures["chi2"], "0");
    let shifted = &report.findings["four_scales_above"];
    assert_eq!(shifted.disposition.class_key(), "conflict");
    assert_eq!(shifted.measures["chi2"], "16");
    assert!(matches!(
        &report.findings["missing_fit"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "regime.llr_linear_ephemeris"
    ));
}
