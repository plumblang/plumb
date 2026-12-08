use plumb::check::Report;
use plumb::domain::Disposition;
use plumb::runner::{RunOptions, default_std_root, run_check};
use std::fs;

fn verify_source(source: &str, expected_checks: usize) -> Report {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("source_verification.plumb");
    fs::write(&path, source).unwrap();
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
    assert_eq!(report.expectations.len(), expected_checks);
    for (name, passed) in &report.expectations {
        assert!(passed, "{name}: {:?}", report.findings.get(name));
    }
    report
}

#[test]
fn conventional_electrical_readings_convert_to_revised_si() {
    verify_source(
        r#"
import std.metrology.electrical
import std.metrology.planck_determinations

-- CODATA 2018 (Tiesinga et al., Rev. Mod. Phys. 93, 025010, 2021), Sec. XXII.B.1,
-- p. 025010-56, unnumbered electrical-unit conversions, doi:10.1103/RevModPhys.93.025010.
claim volt_factor: 106.665e-9 < volt_90_to_si - 1 < 106.666e-9
  expect conditional_result
  by exact_rational

claim ohm_factor: 17.793e-9 < ohm_90_to_si - 1 < 17.794e-9
  expect conditional_result
  by exact_rational

claim ampere_factor: 88.871e-9 < ampere_90_to_si - 1 < 88.872e-9
  expect conditional_result
  by exact_rational

claim watt_factor: 195.536e-9 < watt_90_to_si - 1 < 195.537e-9
  expect conditional_result
  by exact_rational

claim watt_ratio_closes_on_planck: planck_from_kibble_power_ratio(watt_90_to_si) == h
  expect conditional_result
  by exact_rational

claim converted_josephson_hall_current: ampere_90_to_si * ((70 GHz / K_J90) / (R_K90 / 2)) == josephson_hall_current(70 GHz, 1, 2)
  assuming regime.josephson_locked_steps, regime.integer_quantum_hall_plateau
  expect conditional_result
  by exact_rational
"#,
        6,
    );
}

#[test]
fn historical_planck_comparisons_keep_their_adjustment_lineage() {
    let report = verify_source(
        concat!(
            include_str!("../../examples/metrology/planck_determinations.plumb"),
            r#"

-- Bartl Eq. (17), CODATA 2014 Table XXXIII, and the independent first-order terms.
claim original_xrcd_variance: (7.707e-42 J*s)^2 < iac_2017_h_variance < (7.709e-42 J*s)^2
  assuming calibration.planck_pre_2019_si, stat.planck_cross_method_covariance
  expect conditional_result
  by exact_rational

compare held_in_xrcd_against_revised_definition: iac_2017_xrcd_planck ~ historical_candidate_from_si_definition
  assuming calibration.planck_pre_2019_si, stat.planck_cross_method_covariance
  accept abs(pull) <= 3
  expect blocked circular_calibration
  by gaussian_ldlt

prediction planck_candidate_using_fujii_revision: planck_metrology.historical_planck_constant {
  value 6.6260702e-34 J*s
  derived from benchmark.fujii_2018_xrcd_revision
}

compare fujii_revision_is_held_in: codata_2017_special_h ~ planck_candidate_using_fujii_revision
  assuming calibration.planck_pre_2019_si, calibration.kibble_conventional_electrical_scale
  accept abs(pull) <= 3
  expect blocked circular_calibration
  by gaussian_ldlt

theory historical_planck_test_point {
  predict planck_metrology.historical_planck_constant = 6.6260702e-34 J*s
}

compare planck_adjustment_with_electrical_scale: codata_2017_special_h ~ historical_planck_test_point
  assuming calibration.planck_pre_2019_si, calibration.kibble_conventional_electrical_scale
  accept abs(pull) <= 3
  expect compared
  by gaussian_ldlt

compare planck_adjustment_without_electrical_scale: codata_2017_special_h ~ historical_planck_test_point
  assuming calibration.planck_pre_2019_si
  accept abs(pull) <= 3
  expect blocked incompatible_conditioning from calibration.kibble_conventional_electrical_scale
  by gaussian_ldlt
"#
        ),
        12,
    );
    let refusal = &report.findings["planck_adjustment_without_electrical_scale"].disposition;
    assert!(
        matches!(refusal, Disposition::Blocked { detail, .. }
            if detail.contains("is conditioned on `codata_2017_special_adjustment`")),
        "{refusal:?}"
    );
}

#[test]
fn positronium_orders_reproduce_the_published_triplet_intervals() {
    verify_source(
        concat!(
            include_str!("../../examples/atomic/positronium.plumb"),
            r#"

-- Czarnecki, Melnikov and Yelkhovsky, doi:10.1103/PhysRevA.59.4316,
-- arXiv:hep-ph/9901394v2 Eqs. (91)–(93) and (95). h_n is Ψ(n)+γ_E.
def alpha_point = positronium_alpha_reference
def mass_frequency: MHz = 2 * positronium_rydberg_reference / alpha_point^2
def p2 = pi^2
def zeta3 = 1.2020569031595942854
def ln2 = ln(2)
def log_alpha_inverse = ln(1 / alpha_point)
def s40(n): MHz = mass_frequency * alpha_point^4 / n^3 * ((11 / (4 * n) - 1) / 16 + 7 / 48)
def s51(n): MHz = mass_frequency * alpha_point^5 / (8 * pi * n^3) * 6 * log_alpha_inverse
def s50(n, h_n, bethe): MHz = mass_frequency * alpha_point^5 / (8 * pi * n^3) * (-16 / 3 * bethe + 14 / 3 * (ln(4 / n) + h_n) - 37 / 45 - 3 * ln2 + 7 / (3 * n) - 2 * (8 / 9 + ln2 / 2))
def s61(n): MHz = mass_frequency * alpha_point^6 / n^3 * (1 / 32 + 5 / 96) * log_alpha_inverse
def s60(n, h_n): MHz = mass_frequency * alpha_point^6 / n^3 * ((ln(n) - h_n + 141 / 4 * zeta3 / p2 + (137 / 6 - 68 / p2) * ln2 + 1421 / (27 * p2) - 2435 / 432 - 7 / n + 17 / (12 * n^2) - 69 / (16 * n^3)) / 32 + (-5 / 24 * (-ln(n) + h_n) + 1367 / (648 * p2) - 4297 / 3456 + (221 / 144 + 1 / (2 * p2)) * ln2 - 53 * zeta3 / (32 * p2) + 5 / (8 * n) - 85 / (96 * n^2)) / 4)
def s72(n): MHz = -(499 / 15 + 7) * mass_frequency * alpha_point^7 * log_alpha_inverse^2 / (32 * pi * n^3)

-- Appendix C, Eqs. (C1)–(C2), evaluated at n=2.
def p40(coefficient): MHz = -mass_frequency * alpha_point^4 / 32 * (coefficient - 11 / 32)
def p50(coefficient): MHz = -mass_frequency * alpha_point^5 / (64 * pi) * (coefficient + 16 / 3 * -0.030016708630213)
def p60(coefficient): MHz = mass_frequency * alpha_point^6 / 8 * (coefficient - 69 / 4096)
def microwave(a40, a50, a60): MHz = s40(2) - p40(a40) + s51(2) + s50(2, 1, 2.811769893120563) - p50(a50) + s61(2) + s60(2, 1) - p60(a60) + s72(2)
def j0_a60 = 119 / 960 - 1 / 6 - 923 / 4320 + ln2 / 8 - 3 * zeta3 / (16 * p2) - 203 / (576 * p2)
def j1_a60 = 77 / 1280 - 25 / 384 + ln2 / 48 - zeta3 / (32 * p2) - 179 / (3456 * p2) + 493 / 17280
def j2_a60 = 559 / 19200 - 169 / 9600 + 20677 / 432000 - 3 * ln2 / 80 + 9 * zeta3 / (160 * p2) + 13 / (128 * p2)

-- Compare each line with Adkins et al. Table 2 within half a printed digit.
claim j0_total_rounds_to_table: abs(microwave(4 / 3, 25 / 18, j0_a60) - 18498.25 MHz) < 0.005 MHz
  expect conditional_result
  by interval_enclosure

claim j1_total_rounds_to_table: abs(microwave(5 / 6, 5 / 9, j1_a60) - 13012.41 MHz) < 0.005 MHz
  expect conditional_result
  by interval_enclosure

claim adopted_j2_is_the_table_centre: positronium_signed_microwave(positronium_rydberg_reference, 1, 1) == 8626.71 MHz
  expect conditional_result
  by exact_rational

claim j2_total_rounds_to_table: abs(microwave(13 / 30, 4 / 45, j2_a60) - positronium_signed_microwave(positronium_rydberg_reference, 1, 1)) < 0.005 MHz
  expect conditional_result
  by interval_enclosure

-- Adkins et al. Table 1 estimates omitted orders as half the leading double log.
claim optical_truncation_rounds_to_table: 0.575 MHz < abs(s72(2) - s72(1)) / 2 < 0.585 MHz
  expect conditional_result
  by interval_enclosure

claim microwave_truncation_rounds_to_table: 0.075 MHz < abs(s72(2)) / 2 < 0.085 MHz
  expect conditional_result
  by interval_enclosure

def optical_from_level_equations: MHz = positronium_coulomb_interval(positronium_rydberg_reference, 1 / 2) + s40(2) - s40(1) + s51(2) - s51(1) + s50(2, 1, 2.811769893120563) - s50(1, 0, 2.984128555765498) + s61(2) - s61(1) + s60(2, 1) - s60(1, 0) + s72(2) - s72(1)

claim optical_total_rounds_to_table: abs(optical_from_level_equations - 1233607222.12 MHz) < 0.005 MHz
  expect conditional_result
  by interval_enclosure
"#
        ),
        16,
    );
}
