use crate::support::edit::replace_in;
use crate::support::fixtures::{json, render, set_includes};
use crate::support::oracle::{bounded_chi2_range, liv_delay_const_h, quadrature_chi2};
use crate::support::{Case, Rat, rat};
use plumb::domain::{ConflictKind, RefusalReason};
use plumb::syntax::diag::Code;

const LIV: &str = "gravity/lorentz_violation.plumb";
const SN: &str = "cosmology/sn_photometry.plumb";
const ROTATION: &str = "cosmology/rotation_curve.plumb";

fn residual() -> Rat {
    let lag = liv_delay_const_h(
        1,
        1,
        Rat::int(30),
        Rat::dec("0.1"),
        Rat::dec("1.22e19"),
        Rat::ONE,
        Rat::dec("2.25e-18"),
    );
    Rat::dec("-1.20") - lag
}

fn with_tau(tau: &str) -> Case {
    Case::example(LIV).edit(replace_in(
        "tau_src_max",
        ":= 0.25 s",
        &format!(":= {tau} s"),
    ))
}

#[test]
#[ignore = "spec: Phase 3 — bounded: a finite emission-frame lag that can absorb the residual is systematics-limited"]
fn bounded_source_lag_is_systematics_limited() {
    let sigma = rat(1, 10);
    let (lo, hi) = bounded_chi2_range(residual(), sigma, rat(1, 2));
    let checked = Case::example(LIV).check();
    checked.assert_systematics_limited("grb_vs_liv", "grb_synthetic_lag.source_lag");
    checked.assert_measure("grb_vs_liv", "chi2.lo", lo);
    checked.assert_measure("grb_vs_liv", "chi2.hi", hi);
    checked.assert_measure("grb_vs_liv", "residual", rat(397, 915));
}

#[test]
#[ignore = "spec: Phase 3 — bounded: a zero source-lag bound gives a point verdict with the plain Gaussian chi2"]
fn zero_source_lag_gives_a_point_verdict() {
    let chi2 = residual().pow(2) / rat(1, 100);
    let checked = with_tau("0").check();
    checked.assert_class("grb_vs_liv", "conflict");
    checked.assert_measure("grb_vs_liv", "chi2", chi2);
}

#[test]
#[ignore = "spec: Phase 3 — bounded: a small source lag that cannot absorb the residual still conflicts at both vertices"]
fn small_source_lag_still_conflicts() {
    let (sigma, b) = (rat(1, 10), rat(1, 50));
    let (lo, hi) = bounded_chi2_range(residual(), sigma, b);
    assert!(
        Rat::int(9) < lo && lo < hi,
        "HARNESS: the whole chi2 interval must exceed the budget"
    );
    let checked = with_tau("0.01").check();
    checked.assert_conflict("grb_vs_liv", ConflictKind::DeclaredBudgetExceeded);
    checked.assert_measure("grb_vs_liv", "chi2.lo", lo);
    checked.assert_measure("grb_vs_liv", "chi2.hi", hi);
}

#[test]
#[ignore = "spec: Phase 3 — bounded: a hundredfold source lag follows the vertex formula, never quadrature"]
fn hundredfold_source_lag_follows_the_vertices() {
    let (sigma, b) = (rat(1, 10), Rat::int(50));
    let (lo, hi) = bounded_chi2_range(residual(), sigma, b);
    assert!(
        hi != quadrature_chi2(residual(), sigma, b),
        "HARNESS: vertex and quadrature coincide"
    );
    let checked = with_tau("25").check();
    checked.assert_systematics_limited("grb_vs_liv", "grb_synthetic_lag.source_lag");
    checked.assert_measure("grb_vs_liv", "chi2.lo", lo);
    checked.assert_measure("grb_vs_liv", "chi2.hi", hi);
}

#[test]
#[ignore = "spec: Phase 3 — bounded: an unbounded source lag makes the propagation delay non-identifiable"]
fn unbounded_source_lag_is_non_identifiable() {
    let free = Case::example(LIV).edit(replace_in(
        "grb_synthetic_lag",
        "abs(delta) <= (1 + z_burst) * tau_src_max",
        "abs(delta) <= inf",
    ));
    free.check().assert_class("grb_vs_liv", "non_identifiable");
}

#[test]
#[ignore = "spec: Phase 3 — nuisance: a covariance artifact that already includes zp_cal double counts the shared nuisance"]
fn covariance_artifact_including_the_shared_nuisance_double_counts() {
    let base = Case::example(SN);
    base.check()
        .assert_no_code(Code::NuisanceDoubleCounted)
        .assert_has_findings();
    let cov = set_includes(&json("sn.cov_stat.json"), &["zp_cal"]);
    base.with_artifact("sn_cov_stat", render(&cov))
        .check()
        .assert_code(Code::NuisanceDoubleCounted);
}

#[test]
#[ignore = "spec: Phase 3 — nuisance: the SN ledger carries each premise exactly once"]
fn sn_ledger_carries_each_premise_once() {
    Case::example(SN).check().assert_assumptions(
        "sn_vs_lcdm",
        &[
            "calibration.host_dust_bound",
            "calibration.sn_zeropoint_tie",
            "stat.gaussian_magnitudes",
        ],
    );
}

#[test]
#[ignore = "spec: Phase 3 — conditioning: NGC 3198 ledgers isolate dark matter and MOND to the theories that grant them"]
fn rotation_curve_ledgers_are_isolated() {
    let base = Case::example(ROTATION);
    let checked = base.check();
    checked.assert_assumptions("ngc3198_baryons", &["stat.gaussian_velocities"]);
    checked.assert_assumptions(
        "ngc3198_mond",
        &["ontology.mond_dynamics", "stat.gaussian_velocities"],
    );
    checked.assert_assumptions(
        "ngc3198_nfw",
        &["ontology.cold_dark_matter", "stat.gaussian_velocities"],
    );
    for name in ["ngc3198_baryons", "ngc3198_mond", "ngc3198_nfw"] {
        checked.assert_not_blocked_for(name, RefusalReason::IncompatibleConditioning);
    }
    let leaked = base.edit(replace_in(
        "baryons_only",
        "param mass_to_light : Dimensionless",
        "param mass_to_light : Dimensionless\n  grants ontology.cold_dark_matter",
    ));
    leaked.check().assert_assumptions(
        "ngc3198_baryons",
        &["ontology.cold_dark_matter", "stat.gaussian_velocities"],
    );
}
