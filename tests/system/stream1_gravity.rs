use crate::support::bounds;
use plumb::check::Report;
use plumb::domain::{ConflictKind, Disposition, Finding, Outcome, RefusalReason};
use plumb::evaluate::num::{Q, q_int};
use plumb::runner::{RunOptions, default_std_root, run_check};
use std::fs;
use std::process::Command;

const CROSS_FIELD: &str = "std.gravity.solar_and_cosmo";
const SOLAR: &str = "std.gravity.cassini";

fn audit(theory: &str, scope: &str) -> Report {
    let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args([
            "audit",
            "examples/gravity/brans_dicke_h0.plumb",
            "--theory",
            theory,
            "--scope",
            scope,
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: Report = serde_json::from_slice(&output.stdout).unwrap();
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn measure(finding: &Finding, key: &str) -> Q {
    finding.measures[key].as_rational().unwrap()
}

fn assert_certified_conflict(f: &Finding) {
    assert!(
        matches!(
            f.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::CertifiedEnclosure,
                    ..
                }
            }
        ),
        "{f:?}"
    );
}

#[test]
fn cassini_excludes_the_ruler_relief_box_while_the_distance_probes_fit() {
    let r = audit("bd_relief", CROSS_FIELD);
    let block = |name| &r.findings[&format!("{CROSS_FIELD}::{name}")];
    assert_certified_conflict(block("global_joint"));
    assert_eq!(
        block("global_joint").measures["conflict_core"],
        "cassini_gamma"
    );
    let cassini = block("cassini");
    assert_certified_conflict(cassini);
    assert_eq!(
        cassini.bridge_id.as_deref(),
        Some("brans_dicke_ppn(bd_h0.gravity.scalar_tensor_omega)")
    );
    assert!(bounds(cassini, "chi2_min").lo > q_int(357).pow(2));
    assert!(bounds(cassini, "chi2_min").lo < q_int(358).pow(2));
    assert_eq!(block("desi").disposition.class_key(), "compared");
    assert_eq!(block("shoes").disposition.class_key(), "compared");
    assert_eq!(
        measure(block("desi"), "witness.reference_ruler"),
        q_int(145)
    );
    assert_eq!(
        r.findings["strong_field_screening"].disposition.class_key(),
        "unassessed"
    );
    assert_eq!(
        r.findings["standard_g_ruler_control"]
            .disposition
            .class_key(),
        "conditional_result"
    );
}

#[test]
fn cassini_bounds_the_unscreened_coupling_and_refuses_the_screened_transfer() {
    let key = format!("{SOLAR}::cassini");
    let r = audit("bd_h0", SOLAR);
    let f = &r.findings[&key];
    assert_eq!(f.disposition.class_key(), "compared");
    assert_eq!(bounds(f, "at.omega_bd").lo, q_int(50));
    let lower = bounds(f, "param.omega_bd").lo;
    assert!(lower >= q_int(25000) && lower <= q_int(39998));
    assert_eq!(bounds(f, "param.omega_bd").hi, q_int(100000));

    let screened = audit("bd_screened", SOLAR);
    assert!(
        matches!(&screened.findings[&key].disposition, Disposition::Blocked {
        reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(premise), ..
    } if premise == "regime.unscreened_solar_system")
    );
}

#[test]
fn independent_ruler_control_and_shared_ppn_lineage() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("controls.plumb");
    fs::write(
        &path,
        r#"
import std.gravity

theory test_coupling {
  param omega : Dimensionless in [100, 100]
  predict gravity.scalar_tensor_omega = omega
    assuming regime.unscreened_solar_system, regime.ppn_metric, regime.nariai_matter_era_powerlaw
  predict cosmo.reference_drag_horizon = 150 Mpc
    assuming regime.uniform_pre_drag_g_rescale
}

measurement synthetic_ruler : cosmo.drag_horizon {
  value 144.08 Mpc
  noise gaussian(sigma = 0.1 Mpc)
}

compare two_hops : synthetic_ruler ~ test_coupling
  accept chi2 <= 1
  by consistency_graph

compare cassini_point : cassini_gamma ~ test_coupling
  accept chi2 <= 4
  by consistency_graph

theory gr_control {
  assume regime.ppn_metric, regime.messenger_constrained_orbit
  predict gr_ppn_control {
    gravity.ppn_gamma_minus_one = 0
    gravity.ppn_beta_minus_one = 0
  }
}

compare mercury_control : messenger_beta ~ gr_control
  accept chi2 <= 4
  by consistency_graph

theory mercury_shift {
  assume regime.ppn_metric, regime.messenger_constrained_orbit
  predict gravity.ppn_beta_minus_one = 0.0001
}

compare mercury_conflict : messenger_beta ~ mercury_shift
  accept chi2 <= 4
  by consistency_graph

theory light_time_only {
  assume regime.ppn_metric
  predict gravity.ppn_beta_minus_one = 0
}

compare missing_mercury_dynamics : messenger_beta ~ light_time_only
  accept chi2 <= 4
  by consistency_graph

compare shared_fit : cassini_gamma, messenger_beta ~ gr_control
  accept chi2 <= 4
  by consistency_graph
"#,
    )
    .unwrap();
    let report = run_check(
        &path,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let ruler = &report.findings["two_hops"];
    assert_eq!(ruler.disposition.class_key(), "compared");
    assert_eq!(
        ruler.bridge_id.as_deref(),
        Some(
            "early_g_to_drag_horizon(test_coupling.cosmo.reference_drag_horizon,brans_dicke_early_g(test_coupling.gravity.scalar_tensor_omega))"
        )
    );
    let point = &report.findings["cassini_point"];
    assert_certified_conflict(point);
    assert!(bounds(point, "chi2_min").lo > q_int(400).pow(2));
    assert_eq!(
        report.findings["mercury_control"].disposition.class_key(),
        "compared"
    );
    assert_certified_conflict(&report.findings["mercury_conflict"]);
    assert!(matches!(
        report.findings["missing_mercury_dynamics"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            ..
        }
    ));
    assert!(matches!(
        report.findings["shared_fit"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence,
            ..
        }
    ));
}

#[test]
fn gravity_rescaling_requires_a_reference_and_refuses_its_calibration_as_a_holdout() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("ruler.plumb");
    let proposal = fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/examples/gravity/brans_dicke_h0.plumb"
    ))
    .unwrap();
    fs::write(&path, ["import std.cosmology.cmb.planck_2018\n", &proposal, r#"
compare fixed_gr_extraction: planck_2018_rd ~ bd_relief
  assuming ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination
  accept chi2 <= 9 by consistency_graph

theory calibrated {
  param g
  assume regime.flat_lcdm_background, ontology.cold_dark_matter, ontology.standard_neutrinos_neff3046
  assume ontology.standard_bbn_recombination, ontology.planck_base_gravity, regime.uniform_pre_drag_g_rescale
  predict cosmo.reference_drag_horizon = planck_2018_rd
  predict gravity.g_ratio_early = g
}
compare baseline: planck_2018_rd ~ calibrated at g = 1 accept chi2 <= 9 by gaussian_ldlt
compare shifted: planck_2018_rd ~ calibrated at g = 1.02 accept chi2 <= 9 by gaussian_ldlt

measurement independent: cosmo.drag_horizon = 145 +- 1 Mpc
theory ratio_only { predict gravity.g_ratio_early = 1.02 }
compare missing_ruler: independent ~ ratio_only accept chi2 <= 9 by gaussian_ldlt
theory missing_scaling extends ratio_only { predict cosmo.reference_drag_horizon = 150 Mpc }
compare missing_approximation: independent ~ missing_scaling accept chi2 <= 9 by gaussian_ldlt
"#].concat()).unwrap();
    let report = run_check(
        &path,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(
        matches!(&report.findings["fixed_gr_extraction"].disposition, Disposition::Blocked {
        reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(premise), ..
    } if premise == "ontology.planck_base_gravity")
    );
    for name in ["baseline", "shifted"] {
        assert!(matches!(
            report.findings[name].disposition,
            Disposition::Blocked {
                reason: RefusalReason::CircularCalibration,
                ..
            }
        ));
    }
    assert!(matches!(
        report.findings["missing_ruler"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::MissingBridge,
            ..
        }
    ));
    assert!(
        matches!(&report.findings["missing_approximation"].disposition, Disposition::Blocked {
        reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(premise), ..
    } if premise == "regime.uniform_pre_drag_g_rescale")
    );
}

#[test]
fn nariai_equality_requires_expanding_positive_time_dust() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("dust.plumb");
    fs::write(
        &path,
        r#"
import std.gravity

inference sample: gravity.g_ratio_early = 1.084 +- 0.001
theory dust {
  param omega
  assume regime.nariai_matter_era_powerlaw
  predict gravity.scalar_tensor_omega = omega
}

compare expanding: sample ~ dust
  at omega = 100
  accept chi2 <= 1
  expect compared
  by gaussian_ldlt

compare expanding_mismatch: sample ~ dust
  at omega = 0
  accept chi2 <= 1
  expect conflict
  by gaussian_ldlt

compare contracting: sample ~ dust
  at omega = -1.25
  accept chi2 <= 1
  expect blocked domain_violation
  by gaussian_ldlt
"#,
    )
    .unwrap();
    let report = run_check(
        &path,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.expectations.len(), 3);
    assert!(report.expectations.values().all(|passed| *passed));
}

#[test]
fn b1913_galactic_box_only_applies_to_intrinsic_decay() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("timing.plumb");
    fs::write(
        &path,
        r#"
import std.orbital

theory apparent_period_drift {
  param pdot
  assume calibration.b1913_timing_fit
  predict orbital.apparent_pbdot = pdot
}

compare fitted_timing: b1913_timing ~ apparent_period_drift
  at pdot = -2.423e-12
  accept chi2 <= 1
  expect compared
  by gaussian_ldlt

compare timing_offset: b1913_timing ~ apparent_period_drift
  at pdot = -2.421e-12
  accept chi2 <= 1
  expect conflict declared_budget_exceeded
  by gaussian_ldlt

theory intrinsic_without_galactic_model {
  assume calibration.b1913_timing_fit
  predict pulsar.intrinsic_pbdot = -2.398e-12
}

compare missing_correction: b1913_corrected_timing ~ intrinsic_without_galactic_model
  accept chi2 <= 1
  expect blocked incompatible_conditioning from regime.b1913_galactic_box
  by bounded_gaussian
"#,
    )
    .unwrap();
    let report = run_check(
        &path,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.expectations.len(), 3);
    assert!(report.expectations.values().all(|passed| *passed));
}
