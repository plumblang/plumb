use plumb::check::Report;
use plumb::domain::{ConflictKind, Disposition, Finding, Outcome, RefusalReason};
use plumb::evaluate::num::{Q, q_from_str, q_int};
use plumb::runner::run_check;
use std::fs;
use std::process::Command;

const CROSS_FIELD: &str = "std.gravity.solar_and_cosmo_audit";
const SOLAR: &str = "std.gravity.cassini_audit";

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
    q_from_str(&finding.measures[key]).unwrap()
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
    let cassini = block("cassini");
    assert_certified_conflict(cassini);
    assert_eq!(
        cassini.bridge_id.as_deref(),
        Some("brans_dicke_ppn(bd_omega)")
    );
    assert!(measure(cassini, "chi2_min.lo") > q_int(357).pow(2));
    assert!(measure(cassini, "chi2_min.lo") < q_int(358).pow(2));
    assert_eq!(block("desi").disposition.class_key(), "compared");
    assert_eq!(block("shoes").disposition.class_key(), "compared");
    assert_certified_conflict(block("global_joint"));
    assert_eq!(
        block("global_joint").measures["conflict_core"],
        "cassini_unscreened"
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
    assert_eq!(measure(f, "at.omega_bd.lo"), q_int(50));
    let lower = measure(f, "param.omega_bd.lo");
    assert!(lower >= q_int(25000) && lower <= q_int(39998));
    assert_eq!(measure(f, "param.omega_bd.hi"), q_int(100000));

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
    fs::write(&path, r#"
import std.gravity

theory test_coupling
  param omega : Dimensionless in [100, 100]

bridge omega_only : test_coupling -> gravity.scalar_tensor_omega
  grants regime.unscreened_solar_system, regime.ppn_metric, regime.nariai_matter_era_powerlaw, regime.uniform_pre_drag_g_rescale, ontology.cold_dark_matter, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination
  => omega

measurement synthetic_ruler : Scalar[cosmo.drag_horizon]
  value 141.28 Mpc
  noise gaussian(sigma := 0.1 Mpc)

compare two_hops : synthetic_ruler ~ test_coupling
  accept chi2 <= 1
  := by consistency_graph

compare cassini_point : cassini_unscreened ~ test_coupling
  accept chi2 <= 4
  := by consistency_graph

theory gr_control
  grants regime.ppn_metric

bridge gr_ppn_control : gr_control -> gravity.ppn_gamma_minus_one, gravity.ppn_beta_minus_one
  | gravity.ppn_gamma_minus_one => 0
  | gravity.ppn_beta_minus_one => 0

compare mercury_control : messenger_beta ~ gr_control
  accept chi2 <= 4
  := by consistency_graph

compare shared_fit : cassini_gamma, messenger_beta ~ gr_control
  accept chi2 <= 4
  := by consistency_graph
"#).unwrap();
    let report = run_check(&path, None).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let ruler = &report.findings["two_hops"];
    assert_eq!(ruler.disposition.class_key(), "compared");
    assert_eq!(
        ruler.bridge_id.as_deref(),
        Some("early_g_to_drag_horizon(brans_dicke_early_g(omega_only))")
    );
    let point = &report.findings["cassini_point"];
    assert_certified_conflict(point);
    assert!(measure(point, "chi2_min.lo") > q_int(400).pow(2));
    assert_eq!(
        report.findings["mercury_control"].disposition.class_key(),
        "compared"
    );
    assert!(matches!(
        report.findings["shared_fit"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence,
            ..
        }
    ));
}
