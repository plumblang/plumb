use plumb::evaluate::num::{q_from_str, q_int};
use plumb::runner::{RunOptions, default_std_root, run_check};
use std::fs;

#[test]
fn desi_shoes_block_budget_rejects_the_diluted_witness_but_admits_another() {
    let workspace = tempfile::tempdir().unwrap();
    let entry = workspace.path().join("dilution.plumb");
    let observations = "desi_dr2_bao, shoes_2022_h0, planck_2018_rd ~ flat_lcdm_hubble_network";
    let fixed = "at H0 = 69.7 km/s/Mpc, r_d = 147 Mpc, Omega_m = 0.288";
    let all = "desi_dr2_bao.chi2 <= 22, shoes_2022_h0.chi2 <= 9, chi2 <= 25";
    let network = include_str!("../../examples/cosmology/hubble_tension.plumb");
    fs::write(
        &entry,
        format!(
            "{network}
compare global_only : {observations}
  {fixed}
  accept chi2 <= 25
  by consistency_graph
compare block_dilution : {observations}
  {fixed}
  accept {all}
  by consistency_graph
compare full_box : {observations}
  at H0 in [66 km/s/Mpc, 73.4 km/s/Mpc], r_d in [145 Mpc, 149 Mpc], Omega_m in [0.256, 0.320]
  witness H0 = 70.02 km/s/Mpc, r_d = 146.96 Mpc, Omega_m = 0.285
  accept {all}
  by consistency_graph
"
        ),
    )
    .unwrap();
    let run = run_check(
        &entry,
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
    let findings = &run.report.findings;
    assert_eq!(findings["global_only"].disposition.class_key(), "compared");
    let diluted = &findings["block_dilution"];
    assert_eq!(diluted.disposition.class_key(), "conflict", "{diluted:?}");
    assert_eq!(diluted.measures["conflict_core"], "shoes_2022_h0");
    assert_eq!(
        diluted.measures["core.chi2_min.lo"].as_rational().unwrap(),
        q_int(334).pow(2) / q_int(101).pow(2)
    );
    let valid = &findings["full_box"];
    assert_eq!(
        valid.measures["shoes_2022_h0.chi2.hi"]
            .as_rational()
            .unwrap(),
        q_int(302).pow(2) / q_int(101).pow(2)
    );
    assert_eq!(valid.disposition.class_key(), "compared", "{valid:?}");
    for (name, unit, value) in [("H0", "km/s/Mpc", "70.02"), ("r_d", "Mpc", "146.96")] {
        for prefix in ["at", "param", "witness"] {
            assert_eq!(valid.measures[&format!("{prefix}.{name}.unit")], unit);
        }
        assert_eq!(
            valid.measures[&format!("witness.{name}")].as_rational(),
            q_from_str(value)
        );
    }
    for (key, budget) in [
        ("chi2.hi", 25),
        ("desi_dr2_bao.chi2.hi", 22),
        ("shoes_2022_h0.chi2.hi", 9),
    ] {
        assert!(valid.measures[key].as_rational().unwrap() < q_int(budget));
    }
}
