use crate::support::edit::replace_in;
use crate::support::{Case, Interval, Rat};
use plumb::domain::ConflictKind;

const SOURCE: &str = r#"assumption regime.flat_flrw_background : RegimeApproximation

theory flat_flrw
  param Omega_m : Dimensionless
  grants regime.flat_flrw_background
  def E (z : Dimensionless) := sqrt(Omega_m * (1 + z)^3 + 1 - Omega_m)
  def DM_H0_over_c (z_s : Dimensionless) := integral(z in range(0, z_s), 1 / E(z))

-- Einstein-de Sitter: the integral of (1 + z)^(-3/2) over [0, 3] is 2 * (1 - 1/2) = 1.
claim eds_comoving_distance : flat_flrw.DM_H0_over_c(3) == 1
  at Omega_m := 1
  := by certified_quadrature

claim empty_comoving_distance : flat_flrw.DM_H0_over_c(2) == 2
  at Omega_m := 0
  := by certified_quadrature

-- Reference value 0.77142706642781... from a 20000-panel Simpson rule at 50 digits.
claim lcdm_comoving_distance : abs(flat_flrw.DM_H0_over_c(1) - 0.7714270664) <= 1e-9
  at Omega_m := 0.3
  := by certified_quadrature
"#;

fn nano() -> Rat {
    Rat::dec("1e-9")
}

#[test]
#[ignore = "spec: Phase 4 — certified_quadrature: Omega_m = 1, z = 3 encloses D_M H0 / c = 1 within 1e-9"]
fn einstein_de_sitter_distance_is_enclosed() {
    let base = Case::inline("quadrature.plumb", SOURCE);
    let ok = base.check();
    ok.assert_class("eds_comoving_distance", "conditional_result");
    ok.assert_encloses(
        "eds_comoving_distance",
        "value",
        Interval::point(Rat::ONE),
        nano(),
    );
    ok.assert_assumptions("eds_comoving_distance", &["regime.flat_flrw_background"]);
    let off = base.edit(replace_in(
        "eds_comoving_distance",
        "== 1\n",
        "== 101/100\n",
    ));
    off.check()
        .assert_conflict("eds_comoving_distance", ConflictKind::CertifiedEnclosure);
}

#[test]
#[ignore = "spec: Phase 4 — certified_quadrature: Omega_m = 0 gives exactly z_s"]
fn empty_universe_distance_is_z() {
    let ok = Case::inline("quadrature.plumb", SOURCE).check();
    ok.assert_class("empty_comoving_distance", "conditional_result");
    ok.assert_encloses(
        "empty_comoving_distance",
        "value",
        Interval::point(Rat::int(2)),
        nano(),
    );
}

#[test]
#[ignore = "spec: Phase 4 — certified_quadrature: the enclosure is tight enough to separate values 2e-9 apart"]
fn enclosure_separates_nearby_values() {
    let base = Case::inline("quadrature.plumb", SOURCE);
    base.check()
        .assert_class("lcdm_comoving_distance", "conditional_result");
    let shifted = base.edit(replace_in(
        "lcdm_comoving_distance",
        "0.7714270664)",
        "0.7714270684)",
    ));
    shifted
        .check()
        .assert_conflict("lcdm_comoving_distance", ConflictKind::CertifiedEnclosure);
}
