use crate::support::edit::{append, delete_line, insert_after, replace_in};
use crate::support::oracle::{
    gaussian_chi2, liv_delay_const_h, liv_kernel_const_h, schwarzschild_envelope, yukawa_excess,
};
use crate::support::{Case, Checked, Rat, rat};
use plumb::domain::{ConflictKind, RefusalReason, UnassessedReason};
use plumb::syntax::diag::Code;

const STATIC: &str = "gravity/static_support.plumb";
const LIV: &str = "gravity/lorentz_violation.plumb";
const BH: &str = "gravity/black_hole_entropy.plumb";

fn nano() -> Rat {
    Rat::dec("1e-9")
}

#[test]
fn schwarzschild_support_is_inside_the_envelope() {
    let base = Case::example(STATIC);
    let ok = base.check();
    ok.assert_class("gr_static_support", "conditional_result");
    ok.assert_encloses(
        "gr_static_support",
        "bound",
        schwarzschild_envelope(Rat::dec("1e-6"), 15),
        nano(),
    );
    ok.assert_assumptions(
        "gr_static_support",
        &[
            "ontology.universal_metric_coupling",
            "regime.ppn_expandable",
            "regime.static_observer",
            "regime.static_spherical_vacuum",
        ],
    );
    ok.assert_class("lapse_static_support", "conditional_result");

    let steeper = base.edit(replace_in(
        "schwarzschild_gr",
        "(1 - x)^(-1 / 2)",
        "(1 - x)^(-1)",
    ));
    steeper
        .check()
        .assert_class("gr_static_support", "conflict");
}

#[test]
fn yukawa_excess_conflicts_at_the_envelope_edge() {
    let base = Case::example(STATIC);
    let bad = base.check();
    bad.assert_conflict("yukawa_finite_conflict", ConflictKind::CertifiedEnclosure);
    bad.assert_encloses(
        "yukawa_finite_conflict",
        "value",
        yukawa_excess(rat(1, 10), Rat::ONE, 24),
        nano(),
    );
    bad.assert_assumptions(
        "yukawa_finite_conflict",
        &[
            "regime.point_force_holding",
            "regime.static_spherical_vacuum",
        ],
    );

    let weak = base.edit(replace_in(
        "yukawa_finite_conflict",
        "alpha = 1 / 10",
        "alpha = 1 / 1000",
    ));
    let checked = weak.check();
    checked.assert_not_class("yukawa_finite_conflict", "conflict");
    checked.assert_encloses(
        "yukawa_finite_conflict",
        "value",
        yukawa_excess(rat(1, 1000), Rat::ONE, 24),
        nano(),
    );
}

#[test]
fn cassini_separates_gr_from_the_exponential_lapse() {
    let (obs, sigma) = (Rat::dec("2.1e-5"), Rat::dec("2.3e-5"));
    let checked = Case::example(STATIC).check();
    checked.assert_class("gr_vs_cassini", "compared");
    checked.assert_measure("gr_vs_cassini", "chi2", rat(441, 529));
    checked.assert_conflict("lapse_vs_cassini", ConflictKind::DeclaredBudgetExceeded);
    checked.assert_measure("lapse_vs_cassini", "predicted", Rat::int(-1));
    checked.assert_measure(
        "lapse_vs_cassini",
        "chi2",
        gaussian_chi2(obs, sigma, Rat::int(-1), Rat::ZERO),
    );
    for name in ["gr_vs_cassini", "lapse_vs_cassini"] {
        checked.assert_assumptions(
            name,
            &[
                "calibration.cassini_doppler",
                "ontology.universal_metric_coupling",
                "regime.ppn_expandable",
                "regime.static_observer",
                "regime.static_spherical_vacuum",
                "stat.gaussian_ppn",
            ],
        );
    }
}

#[test]
fn yukawa_cannot_meet_the_ppn_inference() {
    let base = Case::example(STATIC);
    base.check().assert_blocked_by(
        "yukawa_vs_cassini",
        RefusalReason::IncompatibleConditioning,
        "regime.ppn_expandable",
    );
    let granted = base.edit(replace_in(
        "yukawa_point_mass",
        "assume regime.static_spherical_vacuum",
        "assume regime.static_spherical_vacuum, regime.ppn_expandable, ontology.universal_metric_coupling",
    ));
    granted
        .check()
        .assert_not_blocked_for("yukawa_vs_cassini", RefusalReason::IncompatibleConditioning);
}

#[test]
fn torsion_balance_needs_a_bridge() {
    let base = Case::example(STATIC);
    base.check()
        .assert_blocked("yukawa_vs_torsion_balance", RefusalReason::MissingBridge);
    // The Lee et al. limit is a length at unit strength, so the bridge must carry um and the comparison
    // must run at |alpha| = 1: lambda = lambda_rg * G * M / c^2 for a declared laboratory source mass.
    let bridged = base.edit(append(
        "-- Gravitational radius G * M / c^2 of a synthetic laboratory source mass, as a length.\ndef r_g_lab = 1e-25 um",
    ))
    .edit(replace_in("yukawa_point_mass", "theory yukawa_point_mass {", "theory yukawa_point_mass {\n  predict gravity.yukawa_range_limit_unit_strength = lambda_rg * r_g_lab"))
    .edit(replace_in(
        "yukawa_vs_torsion_balance",
        "alpha = 1 / 10, lambda_rg = 200",
        "alpha = 1, lambda_rg = 3e26",
    ));
    let checked = bridged.check();
    checked
        .assert_no_code(Code::DimensionMismatch)
        .assert_class("yukawa_vs_torsion_balance", "compared");
    let dimensionless = base_with_bare_bridge();
    dimensionless.assert_code(Code::DimensionMismatch);
}

/// A bridge that maps the length limit onto the dimensionless `lambda_rg` is a dimension error.
fn base_with_bare_bridge() -> Checked {
    Case::example(STATIC)
        .edit(replace_in("yukawa_point_mass", "theory yukawa_point_mass {",
            "theory yukawa_point_mass {\n  predict gravity.yukawa_range_limit_unit_strength = lambda_rg",
        ))
        .check()
}

#[test]
fn liv_ir_residual_is_exact() {
    let base = Case::example(LIV);
    base.check()
        .assert_class("liv_ir_residual", "conditional_result");
    let flipped = base.edit(replace_in(
        "liv_dispersion",
        "sqrt(1 - s_n * (E / E_QG)^n)",
        "sqrt(1 + s_n * (E / E_QG)^n)",
    ));
    flipped
        .check()
        .assert_conflict("liv_ir_residual", ConflictKind::ExactWitness);
}

#[test]
fn liv_kernel_matches_the_oracle() {
    let h0 = Rat::dec("2.25e-18");
    let base = Case::example(LIV);
    let ok = base.check();
    ok.assert_class("liv_kernel_oracle", "conditional_result");
    ok.assert_measure(
        "liv_kernel_oracle",
        "value",
        liv_kernel_const_h(1, Rat::ONE, h0),
    );
    let wrong = base.edit(replace_in(
        "liv_kernel_oracle",
        "== 3 / (2 * liv_dispersion.H0)",
        "== 1 / liv_dispersion.H0",
    ));
    wrong
        .check()
        .assert_conflict("liv_kernel_oracle", ConflictKind::ExactWitness);
}

#[test]
fn liv_lag_scales_inversely_with_the_quantum_gravity_scale() {
    let (h0, e_qg) = (Rat::dec("2.25e-18"), Rat::dec("1.22e19"));
    let lag = |e_qg: Rat, s_n| {
        liv_delay_const_h(1, s_n, Rat::int(30), Rat::dec("0.1"), e_qg, Rat::ONE, h0)
    };
    let base = Case::example(LIV);
    base.check()
        .assert_measure("grb_vs_liv", "predicted", lag(e_qg, 1));
    let ten = base.clone().edit(replace_in(
        "grb_vs_liv",
        "E_QG = 1.22e19 GeV",
        "E_QG = 1.22e20 GeV",
    ));
    ten.check()
        .assert_measure("grb_vs_liv", "predicted", lag(e_qg * Rat::int(10), 1));
    let sub = base
        .clone()
        .edit(replace_in("grb_vs_liv", "s_n = 1,", "s_n = -1,"));
    sub.check()
        .assert_measure("grb_vs_liv", "predicted", lag(e_qg, -1));
    let equal = base.edit(replace_in(
        "liv_dispersion",
        "delay_prop(30 GeV, 0.1 GeV, z_burst)",
        "delay_prop(30 GeV, 30 GeV, z_burst)",
    ));
    equal
        .check()
        .assert_measure("grb_vs_liv", "predicted", Rat::ZERO);
}

#[test]
fn area_law_limit_is_one_for_any_log_coefficient() {
    let base = Case::example(BH);
    let ok = base.check();
    ok.assert_class("area_law_recovered", "conditional_result");
    ok.assert_measure("area_law_recovered", "limit", Rat::ONE);
    ok.assert_assumptions(
        "area_law_recovered",
        &["math.bounded_remainder", "regime.semiclassical_horizon"],
    );

    let other_log = base.clone().edit(replace_in(
        "area_law_recovered",
        "c_log = -3 / 2",
        "c_log = 7",
    ));
    let same = other_log.check();
    same.assert_class("area_law_recovered", "conditional_result");
    same.assert_measure("area_law_recovered", "limit", Rat::ONE);

    let fifth = base.edit(replace_in(
        "log_corrected_entropy",
        "x / 4 + c_log",
        "x / 5 + c_log",
    ));
    let bad = fifth.check();
    bad.assert_class("area_law_recovered", "conflict");
    bad.assert_measure("area_law_recovered", "limit", rat(4, 5));
}

#[test]
fn the_bounded_remainder_premise_carries_the_limit() {
    let base = Case::example(BH);
    let unbounded = base
        .clone()
        .edit(delete_line(
            "area_law_recovered",
            "assuming math.bounded_remainder",
        ))
        .check();
    unbounded.assert_not_class("area_law_recovered", "conditional_result");

    let linear = base
        .edit(replace_in("log_corrected_entropy", "+ R(x)", "+ x"))
        .edit(delete_line(
            "area_law_recovered",
            "assuming math.bounded_remainder",
        ))
        .check();
    linear.assert_class("area_law_recovered", "conflict");
    linear.assert_measure("area_law_recovered", "limit", Rat::int(5));
    linear.assert_assumptions(
        "area_law_recovered",
        &[
            "area_law_recovered::fixed.M_R",
            "area_law_recovered::fixed.c_log",
            "regime.semiclassical_horizon",
        ],
    );
}

#[test]
fn planck_microstates_are_unassessed() {
    let base = Case::example(BH);
    let checked = base.check();
    checked.assert_unassessed("planck_microstates", UnassessedReason::OpenObligation);
    checked.assert_class("area_law_recovered", "conditional_result");
    let counts = &checked.report.coverage.counts;
    assert!(
        checked.report.coverage.total_obligations == 2 && counts.get("unassessed") == Some(&1),
        "SPEC-RED: coverage must count the open phenomenon in its denominator: {:?}",
        checked.report.coverage
    );
    let second = base.edit(insert_after(
        "quantum_gravity.planck_regime",
        "open planck_microstates",
        "  open hawking_spectrum \"Direct detection of Hawking radiation from an astrophysical black hole\"",
    ));
    let wider = second.check();
    wider.assert_unassessed("hawking_spectrum", UnassessedReason::OpenObligation);
    assert!(
        wider.report.coverage.total_obligations == 3,
        "SPEC-RED: adding an open phenomenon must grow the denominator"
    );
}

#[test]
fn tensor_speed_requires_detector_band_transfer_and_a_positive_squared_speed() {
    let result = Case::inline(
        "tensor_speed_rule.plumb",
        r#"
import std.gravity.gw_speed
assumption stat.synthetic_speed: StatisticalModel
measurement synthetic_speed: multimessenger.gw_speed_offset = 1 +- 0.01
  assuming stat.synthetic_speed

theory transferred {
  param alpha
  predict gravity.tensor_speed_excess = alpha assuming regime.tensor_speed_in_gw_band
}
theory cosmological {
  param alpha
  predict gravity.tensor_speed_excess = alpha
}
compare twice_light_speed: synthetic_speed ~ transferred
  at alpha = 3
  accept chi2 <= 1
  by gaussian_ldlt
compare luminal: synthetic_speed ~ transferred
  at alpha = 0
  accept chi2 <= 1
  by gaussian_ldlt
compare no_local_transfer: synthetic_speed ~ cosmological
  at alpha = 3
  by gaussian_ldlt
compare stationary_tensor: synthetic_speed ~ transferred
  at alpha = -1
  by gaussian_ldlt
"#,
    )
    .check();
    result.assert_clean();
    result.assert_measure("twice_light_speed", "chi2", Rat::ZERO);
    result.assert_conflict("luminal", ConflictKind::DeclaredBudgetExceeded);
    result.assert_blocked_by(
        "no_local_transfer",
        RefusalReason::IncompatibleConditioning,
        "regime.tensor_speed_in_gw_band",
    );
    result.assert_blocked_by(
        "stationary_tensor",
        RefusalReason::DomainViolation,
        "gw_band_tensor_speed",
    );
}
