use plumb::check::Report;
use plumb::domain::{Disposition, Outcome, RefusalReason};
use plumb::evaluate::num::{q_from_str, q_int};
use plumb::runner::{AuditSelection, RunOptions, run_audit, run_check};
use std::fs;

fn check_bbn(source: &str) -> Report {
    let directory = tempfile::tempdir().unwrap();
    let entry = directory.path().join("bbn.plumb");
    fs::write(&entry, source).unwrap();
    let report = run_check(&entry, RunOptions::default()).unwrap().report;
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
import std.cosmology.bbn.deuterium (bbn_release_dh_at_0224, bbn_release_dh_at_0228, bbn_release_dh_at_0250, bbn.dh_residual, regime.bbn_two_release_dh)
import std.cosmology.bbn.primordial (cooke_2018_dh, aver_2021_yp, bbn.helium_mass_fraction, calibration.primordial_deuterium_fit, calibration.primordial_helium_fit)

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

inference high_density_dh_residual: bbn.dh_residual {
  value cooke_2018_dh - bbn_release_dh_at_0250
}

inference sensitive_density_dh_residual: bbn.dh_residual {
  value cooke_2018_dh - bbn_release_dh_at_0228
}

theory release_hull_with_free_helium {
  param helium_fraction in [0, 1]
  predict bbn.dh_residual = 0
  predict bbn.helium_mass_fraction = helium_fraction
}

compare prescription_witness: sensitive_density_dh_residual, aver_2021_yp ~ release_hull_with_free_helium
  at helium_fraction = 0.2453
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit, regime.bbn_two_release_dh
  accept chi2 <= 9
  expect systematics_limited
  by consistency_graph

-- The D/H lower bound excludes both prescriptions even with any physical Y_p.
compare neither_release_joint: high_density_dh_residual, aver_2021_yp ~ release_hull_with_free_helium
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit, regime.bbn_two_release_dh
  accept chi2 <= 9
  expect conflict certified_enclosure
  by consistency_graph

compare unqualified_release_hull: cooke_2018_dh ~ bbn_release_dh_at_0224
  assuming regime.bbn_two_release_dh
  accept chi2 <= 9
  expect blocked incompatible_conditioning from calibration.primordial_deuterium_fit
  by bounded_gaussian

compare missing_release_regime: sensitive_density_dh_residual, aver_2021_yp ~ release_hull_with_free_helium
  at helium_fraction = 0.2453
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit
  accept chi2 <= 9
  expect blocked incompatible_conditioning from regime.bbn_two_release_dh
  by consistency_graph
"#,
    );
    assert_eq!(report.expectations.len(), 7);
    let witness = &report.findings["prescription_witness"];
    assert!(matches!(
        &witness.disposition,
        Disposition::Evaluated {
            outcome: Outcome::SystematicsLimited { limited_by, .. },
        } if limited_by.iter().any(|bias| bias == "bbn_dh_prescription")
    ));
    let offset = witness.measures["witness.systematic.bbn_dh_prescription"]
        .as_rational()
        .unwrap();
    assert!(offset != q_int(0) && -q_int(1) <= offset && offset <= q_int(1));
    assert!(witness.measures["chi2_with_sys.hi"].as_rational().unwrap() <= q_int(9));
    let finding = &report.findings["prescription_sensitive"];
    assert!(matches!(
        &finding.disposition,
        Disposition::Evaluated {
            outcome: Outcome::SystematicsLimited { limited_by, .. },
        } if limited_by.iter().any(|bias| bias == "bbn_dh_prescription")
    ));
    assert!(q_from_str(&finding.measures["chi2"].as_interval().unwrap().lo).unwrap() < q_int(9));
    assert!(q_from_str(&finding.measures["chi2"].as_interval().unwrap().hi).unwrap() > q_int(9));
    assert_eq!(
        report.findings["neither_release_joint"].measures["conflict_core"],
        "high_density_dh_residual"
    );
}

#[test]
fn joint_lifetime_covariance_uses_both_signed_responses_and_retains_lineage() {
    let report = check_bbn(
        r#"
import std.cosmology.bbn.pisanti
import std.cosmology.bbn.primordial (cooke_2018_dh, aver_2021_yp, calibration.primordial_deuterium_fit, calibration.primordial_helium_fit)
import std.cosmology.bbn.deuterium (mossa_2020_bbn_baryon_density)

-- The nuclear-rate derivatives in Pisanti et al., arXiv:2011.11537v1,
-- Eqs. (16) and (17) have opposite signs. Only the shared neutron-lifetime
-- direction is propagated below. Matched nuclear-rate covariance remains open.
claim dh_rate_direction: pisanti_pivot_dh_response(0, 0, 0 s, 1, 2, 3, 4) == -4.03 * 2.51e-5
  expect conditional_result
  by exact_rational

claim yp_rate_direction: pisanti_pivot_yp_response(0, 0, 0 s, 1, 2, 3, 4) == 0.0434 * 0.2469
  expect conditional_result
  by exact_rational

compare joint_pivot: pisanti_pivot_dh, pisanti_pivot_yp ~ pisanti_2021_bbn_pivot
  at dh_error = 0, yp_error = 0
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit
  accept chi2 <= 9
  expect compared
  by gaussian_ldlt

compare duplicate_deuterium: cooke_2018_dh, pisanti_pivot_dh, pisanti_pivot_yp ~ pisanti_2021_bbn_pivot
  at dh_error = 0, yp_error = 0
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit
  accept chi2 <= 9
  expect blocked unknown_dataset_dependence
  by gaussian_ldlt

compare duplicate_helium: aver_2021_yp, pisanti_pivot_dh, pisanti_pivot_yp ~ pisanti_2021_bbn_pivot
  at dh_error = 0, yp_error = 0
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit
  accept chi2 <= 9
  expect blocked unknown_dataset_dependence
  by gaussian_ldlt

compare duplicate_bbn_baryons: mossa_2020_bbn_baryon_density, pisanti_pivot_dh, pisanti_pivot_yp ~ pisanti_2021_bbn_pivot
  at dh_error = 0, yp_error = 0
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit
  accept chi2 <= 9
  expect blocked unknown_dataset_dependence
  by gaussian_ldlt

compare lifetime_outside_pivot: pisanti_pivot_dh, pisanti_pivot_yp ~ pisanti_2021_bbn
  at baryon_density = 0.025, bbn_excess = 0, dh_error = 0, yp_error = 0
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit, regime.pisanti_lifetime_at_pivot
  accept chi2 <= 9
  expect blocked domain_violation from pisanti_pivot_deuterium
  by gaussian_ldlt
"#,
    );
    assert_eq!(report.expectations.len(), 7);

    let q = |value: &str| q_from_str(value).unwrap();
    let dh = q("2.527e-5") - q("1961233544168578357781045753/78125000000000000000000000000000");
    let yp = q("0.2453") - q("19295351335526342334872764209/78125000000000000000000000000");
    let from_lifetime_dh = q("2.51e-5") * q("0.43") * q("0.6") / q("879.4");
    let from_lifetime_yp = q("0.2469") * q("0.72") * q("0.6") / q("879.4");
    let var_dh = q("3e-7").pow(2) + from_lifetime_dh.pow(2);
    let var_yp = q("0.0034").pow(2) + from_lifetime_yp.pow(2);
    let cov = from_lifetime_dh * from_lifetime_yp;
    let chi2 = (&var_yp * dh.pow(2) - q_int(2) * &cov * dh * yp.clone() + &var_dh * yp.pow(2))
        / (var_dh * var_yp - cov.pow(2));
    assert_eq!(
        report.findings["joint_pivot"].measures["chi2"]
            .as_rational()
            .unwrap(),
        chi2
    );
}

#[test]
fn nominal_abundance_box_is_qualified_in_density_and_radiation() {
    let report = check_bbn(
        r#"
import std.cosmology.bbn.pisanti

compare joint_standard_box: cooke_2018_dh, aver_2021_yp ~ pisanti_2021_bbn
  at baryon_density in [0.0223, 0.0226], bbn_excess in [-0.05, 0.05]
  witness baryon_density = 0.02242, bbn_excess = 0, dh_error = 0, yp_error = 0
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit
  accept chi2 <= 9
  expect compared
  by consistency_graph

compare joint_high_density_box: cooke_2018_dh, aver_2021_yp ~ pisanti_2021_bbn
  at baryon_density in [0.0249, 0.0251], bbn_excess in [-0.02, 0.02]
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit
  accept chi2 <= 9
  expect conflict certified_enclosure
  by consistency_graph

compare outside_density_fit: cooke_2018_dh, aver_2021_yp ~ pisanti_2021_bbn
  at baryon_density in [0.0299, 0.0301], bbn_excess = 0
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit
  accept chi2 <= 9
  expect blocked domain_violation from pisanti_deuterium_from_bbn_inputs
  by consistency_graph

compare outside_radiation_fit: cooke_2018_dh, aver_2021_yp ~ pisanti_2021_bbn
  at baryon_density = 0.02242, bbn_excess in [2.99, 3.01]
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit
  accept chi2 <= 9
  expect blocked domain_violation from pisanti_deuterium_from_bbn_inputs
  by consistency_graph

theory unspecified_expansion_regime {
  assume regime.pisanti_central_rates
  predict bbn.omega_b = 0.02242
  predict bbn.expansion_excess = 0
  predict bbn.dh_fit_residual = 0
  predict bbn.yp_fit_residual = 0
}

compare missing_expansion_regime: cooke_2018_dh, aver_2021_yp ~ unspecified_expansion_regime
  assuming calibration.primordial_deuterium_fit, calibration.primordial_helium_fit
  accept chi2 <= 9
  expect blocked incompatible_conditioning from regime.pisanti_bbn_expansion
  by consistency_graph
"#,
    );
    assert_eq!(report.expectations.len(), 5);
    let finding = &report.findings["joint_high_density_box"];
    assert_eq!(finding.measures["conflict_core"], "cooke_2018_dh");
}

#[test]
fn pivot_rules_and_frozen_scope_cover_pass_conflict_and_refusal() {
    let candidates = r#"
import std.cosmology.bbn.pisanti

theory at_pivot {
  assume regime.pisanti_bbn_expansion, regime.pisanti_central_rates, regime.pisanti_lifetime_at_pivot
  assume calibration.primordial_deuterium_fit, calibration.primordial_helium_fit
  predict bbn.omega_b = 0.02242
  predict bbn.expansion_excess = 0
  predict bbn.deuterium_ratio = 2.527e-5
  predict bbn.helium_mass_fraction = 0.2453
}

theory offset_dh extends at_pivot {
  override predict bbn.deuterium_ratio = 3e-5
}

theory off_pivot extends at_pivot {
  override predict bbn.omega_b = 0.025
}
"#;
    let report = check_bbn(&format!(
        "{candidates}{}",
        r#"
compare offset_pivot: pisanti_pivot_dh, pisanti_pivot_yp ~ offset_dh
  accept chi2 <= 9
  expect conflict
  by gaussian_ldlt
"#
    ));
    assert_eq!(report.expectations.len(), 1);

    let directory = tempfile::tempdir().unwrap();
    let entry = directory.path().join("candidate.plumb");
    fs::write(&entry, candidates).unwrap();
    let scope = "std.cosmology.bbn.pisanti_pivot";
    for (theory, expected) in [
        ("at_pivot", "compared"),
        ("offset_dh", "conflict"),
        ("off_pivot", "blocked"),
    ] {
        let run = run_audit(
            &entry,
            AuditSelection {
                theory: Some(theory),
                scope: Some(scope),
                witness: None,
            },
            RunOptions::default(),
        )
        .unwrap();
        let finding = &run.report.findings[&format!("{scope}::abundances")];
        assert_eq!(finding.disposition.class_key(), expected, "{finding:?}");
        if theory == "off_pivot" {
            assert!(matches!(
                finding.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ..
                }
            ));
        }
    }
}
