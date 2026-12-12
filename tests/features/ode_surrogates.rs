use crate::{cli, ids};
use plumb::check::{MemoryStore, Report, check};
use plumb::domain::{Disposition, Outcome, RefusalReason, UnresolvedReason};
use plumb::evaluate::num::q_from_str;
use plumb::syntax::span::SourceFile;
use serde_json::Value;
use std::fs;
use std::process::Command;
use tempfile::tempdir;

mod repeated;

const DECAY: &str = r#"
def decay_hat(t, k) = 1 - k * t + (k * t)^2 / 2 - (k * t)^3 / 6 + (k * t)^4 / 24 - (k * t)^5 / 120 + (k * t)^6 / 720 - (k * t)^7 / 5040 + (k * t)^8 / 40320
"#;

fn report(source: &str) -> Report {
    let report = check(
        &[SourceFile::new("ode.plumb", format!("{DECAY}{source}"))],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn expect(report: &Report, name: &str, key: &str) {
    let finding = &report.findings[name];
    assert_eq!(finding.disposition.class_key(), key, "{finding:?}");
}

fn detail(report: &Report, name: &str) -> String {
    match &report.findings[name].disposition {
        Disposition::Evaluated {
            outcome:
                Outcome::ConditionalResult { detail, .. }
                | Outcome::Conflict {
                    witness: detail, ..
                }
                | Outcome::Unresolved { detail, .. },
        }
        | Disposition::Blocked { detail, .. } => detail.clone(),
        other => panic!("{other:?}"),
    }
}

fn refused(report: &Report, name: &str, reason: RefusalReason) {
    assert!(
        matches!(
            &report.findings[name].disposition,
            Disposition::Blocked { reason: r, .. } if *r == reason
        ),
        "{:?}",
        report.findings[name]
    );
}

fn too_loose(report: &Report, name: &str) {
    assert!(
        matches!(
            report.findings[name].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    ..
                }
            }
        ),
        "{:?}",
        report.findings[name]
    );
}

fn work_limit(report: &Report, name: &str) {
    assert!(
        matches!(
            report.findings[name].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::WorkLimit,
                    ..
                }
            }
        ),
        "{:?}",
        report.findings[name]
    );
}

#[test]
fn a_surrogate_within_its_residual_bound_certifies_the_solution_error() {
    let report = report(
        r#"
claim decay: forall k in [0.5, 1],
  ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  by ode_residual

claim growth: forall k in [0.5, 1],
  ode t in [0, 1] { y' = k * y from 1 approx decay_hat(t, -k) } residual <= 0.00003, error <= 0.0001
  by ode_residual

claim oscillator:
  ode t in [0, 1] {
    x' = v from 0 approx t - t^3 / 6 + t^5 / 120 - t^7 / 5040,
    v' = -x from 1 approx 1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320
  } residual <= 0.00003, error <= 0.0001
  by ode_residual
"#,
    );
    for (name, states) in [
        ("decay", &["y"][..]),
        ("growth", &["y"]),
        ("oscillator", &["x", "v"]),
    ] {
        expect(&report, name, "conditional_result");
        let measures = &report.findings[name].measures;
        for state in states {
            let error = measures[&format!("error.{state}.hi")]
                .as_rational()
                .unwrap();
            assert!(error < q_from_str("0.0001").unwrap(), "{measures:?}");
            let residual = measures[&format!("residual.{state}.hi")]
                .as_rational()
                .unwrap();
            assert!(residual <= q_from_str("0.00003").unwrap(), "{measures:?}");
        }
    }
    // The exact errors at t = 1 are 3.1e-6 (growth) and below 2.5e-7 (decay at k = 1).
    let growth = report.findings["growth"].measures["error.y.hi"]
        .as_rational()
        .unwrap();
    assert!(growth > q_from_str("0.0000031").unwrap());
    assert_eq!(
        report.findings["decay"].measures["log_norm.hi"], "-1/2",
        "the decay rate bounds the logarithmic norm"
    );
}

#[test]
fn an_initial_tolerance_widens_the_set_of_certified_solutions() {
    let report = report(
        r#"
claim tolerant: forall k in [0.5, 1],
  ode t in [0, 1] { y' = -k * y from 1 within 0.00002 approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  by ode_residual

claim too_tolerant: forall k in [0.5, 1],
  ode t in [0, 1] { y' = -k * y from 1 within 0.0002 approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  by ode_residual

claim negative: forall k in [0.5, 1],
  ode t in [0, 1] { y' = -k * y from 1 within -0.00002 approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  by ode_residual

claim dimensional:
  ode t in [0 s, 1 s] { y' = 0 m/s from 1 m within 1 mm approx 1 m } residual <= 1 m/s, error <= 2 mm
  by ode_residual
"#,
    );
    expect(&report, "tolerant", "conditional_result");
    let defect = report.findings["tolerant"].measures["initial_defect.y.hi"]
        .as_rational()
        .unwrap();
    assert!(defect >= q_from_str("0.00002").unwrap());
    expect(&report, "too_tolerant", "conflict");
    assert!(detail(&report, "too_tolerant").contains("initial value"));
    refused(&report, "negative", RefusalReason::DomainViolation);
    assert!(detail(&report, "negative").contains("nonnegative"));
    expect(&report, "dimensional", "conditional_result");
    let wrong = check(
        &[SourceFile::new(
            "ode.plumb",
            "claim c:\n  ode t in [0 s, 1 s] { y' = 0 m/s from 1 m within 1 s approx 1 m } residual <= 1 m/s, error <= 2 m\n  by ode_residual\n",
        )],
        &MemoryStore::default(),
    );
    assert!(
        wrong
            .diagnostics
            .iter()
            .any(|d| d.code.as_str() == "P0301" && d.message.contains("initial tolerance")),
        "{:?}",
        wrong.diagnostics
    );
}

#[test]
fn a_stiff_rational_ode_contracts_across_a_wide_tube() {
    let report = report(
        r#"
def rate(y) = -1e9 * y / (1 + 100 * y)

claim contraction:
  ode t in [0, 2] { y' = rate(y) from 0 within 0.008 }
    on [0, 1] { y approx 0 } residual <= 1e-12, error <= 0.009
    on [1, 2] { y approx 0 } residual <= 1e-12, error <= 1e-12
  by ode_residual

claim outside:
  ode t in [0, 1] { y' = rate(y) from 0.0091 approx 0 }
  residual <= 1e-12, error <= 0.009
  by ode_residual

claim pole:
  ode t in [0, 1] { y' = rate(y) from 0 approx 0 }
  residual <= 1e-12, error <= 0.011
  by ode_residual
"#,
    );
    expect(&report, "contraction", "conditional_result");
    let log_norm = report.findings["contraction"].measures["log_norm.hi"]
        .as_rational()
        .unwrap();
    assert!(log_norm < q_from_str("-1e6").unwrap());
    expect(&report, "outside", "conflict");
    refused(&report, "pole", RefusalReason::DomainViolation);
}

#[test]
fn a_stiff_rate_can_vanish_along_a_moving_surrogate() {
    let report = report(
        r#"
def equilibrium(t, k) = let s = 1 + t in k * exp(s)
def rate(t, y, k) = let s = 1 + t in let eq = k * exp(s) in 1e14 * (eq - y)
def guarded(dummy, t) = exp(t)

claim tracking: forall k in [1, 2],
  ode t in [0, 1] {
    y' = rate(t, y, k) from equilibrium(0, k) approx equilibrium(t, k)
  } residual <= 16, error <= 1e-10
  by ode_residual

claim moving: forall k in [1, 2],
  ode t in [0, 1] {
    y' = rate(t, y, k) from equilibrium(0, k) approx equilibrium(t, k)
  } residual <= 4, error <= 1e-10
  by ode_residual

claim displaced: forall k in [1, 2],
  ode t in [0, 1] { y' = rate(t, y, k) from equilibrium(0, k) }
  on [0, 0.5] { y approx equilibrium(t, k) } residual <= 16, error <= 1e-10
  on [0.5, 1] { y approx equilibrium(t, k) + 1e-11 } residual <= 16, error <= 1e-10
  by ode_residual

claim independent: forall k in [1, 2], forall j in [1, 2],
  ode t in [0, 1] {
    y' = rate(t, y, k) from equilibrium(0, j) approx equilibrium(t, j)
  } residual <= 16, error <= 1e-10
  by ode_residual

claim pole:
  ode t in [0, 1] {
    y' = (exp(t) - y) / (t - 1 / 2) from 1 approx exp(t)
  } residual <= 3, error <= 1
  by ode_residual

claim hidden_pole:
  ode t in [0, 1] {
    y' = 1e14 * (guarded(1 / (t - 0.5), t) - y) from 1 approx exp(t)
  } residual <= 3, error <= 1e-10
  by ode_residual
"#,
    );
    expect(&report, "tracking", "conditional_result");
    let measures = &report.findings["tracking"].measures;
    // The residual reaches 2 exp(2), even though the rate vanishes on the surrogate.
    let residual = measures["residual.y.hi"].as_rational().unwrap();
    assert!(residual > q_from_str("14.77").unwrap() && residual <= q_from_str("16").unwrap());
    assert_eq!(measures["log_norm.hi"], "-100000000000000");
    for name in ["moving", "displaced", "independent"] {
        expect(&report, name, "conflict");
        assert!(detail(&report, name).contains("residual"));
    }
    refused(&report, "pole", RefusalReason::DomainViolation);
    refused(&report, "hidden_pole", RefusalReason::DomainViolation);
}

#[test]
fn an_inconclusive_start_refines_the_parameter_face_and_keeps_the_carry() {
    let report = report(
        r#"
claim initial_width: forall p in [0,0.5],
  ode t in [0,1] { y' = 1e8*((t+p)^6-y) from p^6 approx (t+p)^6 }
  residual <= 46, error <= 1e-6 by ode_residual
claim wrong_start: forall p in [0,0.5],
  ode t in [0,1] { y' = 1e8*((t+p)^6-y) from p^6 + (p-0.25)^2*1e-4 approx (t+p)^6 }
  residual <= 46, error <= 1e-6 by ode_residual
claim tight: forall p in [0,0.5],
  ode t in [0,1] { y' = 1e8*((t+p)^6-y) from p^6 within 1e-6 approx (t+p)^6 }
  residual <= 46, error <= 1e-6 by ode_residual
claim pole: forall p in [0,0.5],
  ode t in [0,1] { y' = 1e8*((t+p)^6-y) from p^6 + 0/(p-0.125) approx (t+p)^6 }
  residual <= 46, error <= 1e-6 by ode_residual
claim knot: forall p in [0,0.5],
  ode t in [0,1] { y' = 1e8*((t+p)^6-y) from p^6 }
  on [0,0.5] { y approx (t+p)^6 } residual <= 6, error <= 1e-3
  on [0.5,1] { y approx (t+p)^6 } residual <= 46, error <= 1e-6 by ode_residual
"#,
    );
    expect(&report, "initial_width", "conditional_result");
    let measures = &report.findings["initial_width"].measures;
    assert_eq!(measures["residual.y.hi"], "729/16");
    assert!(measures["error.y.hi"].as_rational().unwrap() < q_from_str("1e-6").unwrap());
    assert!(
        measures["cells"]
            .as_str()
            .unwrap()
            .parse::<usize>()
            .unwrap()
            > 1
    );
    expect(&report, "knot", "conditional_result");
    let pieces = &report.findings["knot"].measures;
    assert_eq!(pieces["piece.0.cells"], "1");
    assert!(
        pieces["piece.1.cells"]
            .as_str()
            .unwrap()
            .parse::<usize>()
            .unwrap()
            > 1
    );
    expect(&report, "wrong_start", "conflict");
    assert!(detail(&report, "wrong_start").contains("initial value"));
    refused(&report, "pole", RefusalReason::DomainViolation);
    too_loose(&report, "tight");
    assert_eq!(report.findings["tight"].measures["cells"], "1");
}

#[test]
fn residual_refinement_follows_variation_in_time_or_in_a_parameter() {
    let report = report(
        r#"
claim temporal: forall k in [1, 1.001],
  ode t in [0, 1] {
    y' = k * exp(t) from k approx k * exp(t)
  } residual <= 1e-16, error <= 1e-10
  by ode_residual

claim parametric: forall k in [0, 1],
  ode t in [0, 1] {
    y' = exp(k) from 0 approx t * exp(k)
  } residual <= 1e-15, error <= 1e-10
  by ode_residual

claim off_centre: forall k in [1, 1.001],
  ode t in [0, 1] {
    y' = k * exp(t) from k approx k * exp(t) + 1e-10 * (t - 0.5)^7
  } residual <= 1e-16, error <= 1e-10
  by ode_residual
"#,
    );
    expect(&report, "temporal", "conditional_result");
    expect(&report, "parametric", "conditional_result");
    expect(&report, "off_centre", "conflict");
    assert!(detail(&report, "off_centre").contains("residual"));
}

#[test]
fn a_cancelling_high_power_does_not_monopolize_residual_splits() {
    let report = report(
        r#"
claim misleading: forall p in [0,1],
  ode t in [0,1] { y' = 50000000*t^4 + p^6 from 0 approx 10000000*t^5 + t*p^6 }
  residual <= 1/1073741824, error <= 1e-6 by ode_residual
claim reversed: forall p in [0,1],
  ode t in [0,1] { y' = 7*t^6 from 10000000*p^5 approx 10000000*p^5 + t^7 }
  residual <= 7/1073741824, error <= 1e-6 by ode_residual
claim wrong: forall p in [0,1],
  ode t in [0,1] { y' = 50000000*t^4 + p^6 + 1e-6*(p-0.5) from 0 approx 10000000*t^5 + t*p^6 }
  residual <= 1/1073741824, error <= 1e-6 by ode_residual
claim pole: forall p in [0,1],
  ode t in [0,1] { y' = 50000000*t^4 + p^6 + 0/(p-0.25) from 0 approx 10000000*t^5 + t*p^6 }
  residual <= 1/1073741824, error <= 1e-6 by ode_residual
"#,
    );
    for (name, epsilon) in [("misleading", "1/1073741824"), ("reversed", "7/1073741824")] {
        expect(&report, name, "conditional_result");
        let measures = &report.findings[name].measures;
        assert!(measures["residual.y.hi"].as_rational().unwrap() <= q_from_str(epsilon).unwrap());
        assert!(measures["error.y.hi"].as_rational().unwrap() < q_from_str("1e-6").unwrap());
        assert!(
            measures["cells"]
                .as_str()
                .unwrap()
                .parse::<usize>()
                .unwrap()
                <= 511
        );
    }
    expect(&report, "wrong", "conflict");
    assert!(detail(&report, "wrong").contains("residual"));
    refused(&report, "pole", RefusalReason::DomainViolation);
}

#[test]
fn states_of_different_dimensions_carry_their_own_bounds() {
    let report = report(
        r#"
claim per_state:
  ode t in [0 s, 1 s] {
    x' = v from 0 m approx t * 1 m/s residual <= 0.001 m/s, error <= 1 cm,
    v' = 0 m/s^2 from 1 m/s approx 1 m/s residual <= 0.001 m/s^2, error <= 1 cm/s
  }
  by ode_residual

claim one_shared:
  ode t in [0, 1] {
    x' = v from 0 approx t - t^3 / 6 + t^5 / 120 - t^7 / 5040 residual <= 0.00003, error <= 0.0002,
    v' = -x from 1 approx 1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320
  } residual <= 0.00003, error <= 0.0001
  by ode_residual
"#,
    );
    expect(&report, "per_state", "conditional_result");
    let measures = &report.findings["per_state"].measures;
    assert!(measures.contains_key("error.x.hi") && measures.contains_key("error.v.hi"));
    expect(&report, "one_shared", "conditional_result");
    let measures = &report.findings["one_shared"].measures;
    assert!(measures["error.x.hi"].as_rational().unwrap() < q_from_str("0.0002").unwrap());
    assert!(measures["error.v.hi"].as_rational().unwrap() < q_from_str("0.0001").unwrap());
}

const PIECEWISE: &str = r#"
claim piecewise: forall k in [0.5, 1],
  ode t in [0, 2] { y' = -k * y from 1 }
  on [0, 1] { y approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  on [1, 2] { y approx decay_hat(1, k) * decay_hat(t - 1, k) } residual <= 0.0001, error <= 0.001
  by ode_residual

claim knot_jump: forall k in [0.5, 1],
  ode t in [0, 2] { y' = -k * y from 1 }
  on [0, 1] { y approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  on [1, 2] { y approx 1.01 * decay_hat(1, k) * decay_hat(t - 1, k) } residual <= 0.0001, error <= 0.001
  by ode_residual

claim gap: forall k in [0.5, 1],
  ode t in [0, 2] { y' = -k * y from 1 }
  on [0, 1] { y approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  on [1.5, 2] { y approx decay_hat(1.5, k) * decay_hat(t - 1.5, k) } residual <= 0.0001, error <= 0.001
  by ode_residual

claim overrun: forall k in [0.5, 1],
  ode t in [0, 1] { y' = -k * y from 1 }
  on [0, 1] { y approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  on [1, 2] { y approx decay_hat(1, k) * decay_hat(t - 1, k) } residual <= 0.0001, error <= 0.001
  by ode_residual

claim tight_knot: forall k in [0.5, 1],
  ode t in [0, 2] { y' = -k * y from 1 }
  on [0, 1] { y approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  on [1, 2] { y approx decay_hat(1, k) * decay_hat(t - 1, k) } residual <= 0.0001, error <= 0.0000001
  by ode_residual
"#;

#[test]
fn piecewise_surrogates_chain_the_error_across_exactly_contiguous_knots() {
    let report = report(PIECEWISE);
    expect(&report, "piecewise", "conditional_result");
    let measures = &report.findings["piecewise"].measures;
    assert!(measures["error.y.hi"].as_rational().unwrap() < q_from_str("0.001").unwrap());
    for key in ["piece.0.cells", "piece.1.error_fraction.hi"] {
        assert!(measures.contains_key(key), "{measures:?}");
    }
    expect(&report, "knot_jump", "conflict");
    assert!(detail(&report, "knot_jump").contains("jumps by more than"));
    for name in ["gap", "overrun"] {
        refused(&report, name, RefusalReason::DomainViolation);
        assert!(detail(&report, name).contains("tile"), "{name}");
    }
    assert!(detail(&report, "gap").contains("should start at 1"));
    too_loose(&report, "tight_knot");
    assert!(detail(&report, "tight_knot").contains("on the piece [1, 2]"));
}

#[test]
fn surrogates_are_inline_on_every_equation_or_listed_in_pieces() {
    let diagnostics = |text: &str| {
        check(
            &[SourceFile::new("ode.plumb", format!("{DECAY}{text}"))],
            &MemoryStore::default(),
        )
        .diagnostics
    };
    for (source, code, message) in [
        (
            "claim c:\n  ode t in [0, 1] { y' = -y from 1 approx 1 - t } residual <= 1, error <= 1\n  on [0, 1] { y approx 1 - t } residual <= 1, error <= 1\n  by ode_residual\n",
            "P0110",
            "cannot combine",
        ),
        (
            "claim c:\n  ode t in [0, 1] { x' = 0 from 1 approx 1, y' = 0 from 1 } residual <= 1, error <= 1\n  by ode_residual\n",
            "P0110",
            "every equation",
        ),
        (
            "claim c:\n  ode t in [0, 1] { y' = 0 from 1 approx 1 }\n  by ode_residual\n",
            "P0106",
            "no residual and error bounds",
        ),
        (
            "claim c:\n  ode t in [0, 1] { y' = 0 from 1 approx 1 residual <= 1, error <= 1 } residual <= 1, error <= 1\n  by ode_residual\n",
            "P0105",
            "applies to none",
        ),
        (
            "claim c:\n  ode t in [0, 1] { x' = 0 from 1, y' = 0 from 1 }\n  on [0, 1] { x approx 1 } residual <= 1, error <= 1\n  by ode_residual\n",
            "P0106",
            "no surrogate for `y`",
        ),
        (
            "claim c:\n  ode t in [0, 1] { y' = 0 from 1 }\n  on [0, 1] { y approx 1, z approx 1 } residual <= 1, error <= 1\n  by ode_residual\n",
            "P0120",
            "not a state",
        ),
        (
            "claim c:\n  ode t in [0, 1] { y' = 0 from 1 }\n  by ode_residual\n",
            "P0102",
            "on [a, b]",
        ),
    ] {
        let found = diagnostics(source);
        assert!(
            found
                .iter()
                .any(|d| d.code.as_str() == code && d.message.contains(message)),
            "{source}: {found:?}"
        );
    }
}

#[test]
fn definition_guards_on_states_hold_over_the_certified_tube() {
    let report = report(
        r#"
def root(y) when y >= 0.1 = sqrt(y)
def strict_root(y) when y >= 0.5 = sqrt(y)
def impossible_root(y) when y >= 2 = sqrt(y)

claim guarded:
  ode t in [0, 1] { y' = -root(y) from 1 approx (1 - t / 2)^2 } residual <= 0.0001, error <= 0.01
  by ode_residual

claim straddling:
  ode t in [0, 1] { y' = -strict_root(y) from 1 approx (1 - t / 2)^2 } residual <= 0.0001, error <= 0.01
  by ode_residual

claim outside:
  ode t in [0, 1] { y' = -impossible_root(y) from 1 approx (1 - t / 2)^2 } residual <= 0.0001, error <= 0.01
  by ode_residual
"#,
    );
    expect(&report, "guarded", "conditional_result");
    too_loose(&report, "straddling");
    assert!(detail(&report, "straddling").contains("strict_root"));
    refused(&report, "outside", RefusalReason::DomainViolation);
    assert!(detail(&report, "outside").contains("impossible_root"));
}

#[test]
fn a_point_parameter_box_is_a_single_parameter_value() {
    let report = report(
        r#"
claim point_box: forall k in [1, 1],
  ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  by ode_residual

claim point_and_range: forall k in [1, 1], forall j in [0.5, 1],
  ode t in [0, 1] { y' = -k * j * y from 1 approx decay_hat(t, k * j) } residual <= 0.00003, error <= 0.0001
  by ode_residual

claim wrong_point: forall k in [2, 2],
  ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, 1) } residual <= 0.00003, error <= 0.0001
  by ode_residual
"#,
    );
    expect(&report, "point_box", "conditional_result");
    expect(&report, "point_and_range", "conditional_result");
    expect(&report, "wrong_point", "conflict");
    assert!(detail(&report, "wrong_point").contains("k = 2"));
}

#[test]
fn a_perturbed_surrogate_or_initial_value_is_a_certified_conflict() {
    let report = report(
        r#"
claim perturbed_coefficient: forall k in [0.5, 1],
  ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, k) + 0.001 * t^2 } residual <= 0.00003, error <= 0.0001
  by ode_residual

claim wrong_start: forall k in [0.5, 1],
  ode t in [0, 1] { y' = -k * y from 1.01 approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  by ode_residual
"#,
    );
    expect(&report, "perturbed_coefficient", "conflict");
    assert!(
        detail(&report, "perturbed_coefficient").contains("residual of `y`"),
        "{}",
        detail(&report, "perturbed_coefficient")
    );
    expect(&report, "wrong_start", "conflict");
    assert!(detail(&report, "wrong_start").contains("initial value"));
}

#[test]
fn unbounded_boxes_and_non_lipschitz_right_hand_sides_are_refused() {
    let report = report(
        r#"
claim unbounded: forall k in [0.5, inf),
  ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  by ode_residual

claim forever:
  ode t in [0, inf) { y' = -y from 1 approx 1 } residual <= 1, error <= 1
  by ode_residual

-- y = 0 has zero residual, yet y = t^2 / 4 also solves this problem.
claim non_unique:
  ode t in [0, 1] { y' = sqrt(y) from 0 approx 0 } residual <= 0.001, error <= 0.01
  by ode_residual

-- The tube of radius 2 around y = sqrt(1 + 2 t) reaches the pole at y = 0.
claim pole:
  ode t in [0, 0.1] { y' = 1 / y from 1 approx 1 + t - t^2 / 2 + t^3 / 2 } residual <= 0.01, error <= 2
  by ode_residual

-- abs is Lipschitz, but the certificate needs a bounded Jacobian on the tube.
claim kink:
  ode t in [0, 1] { y' = abs(y) from 0 approx 0 } residual <= 0.001, error <= 0.01
  by ode_residual

claim zero_tolerance:
  ode t in [0, 1] { y' = 0 * y from 1 approx 1 } residual <= 0, error <= 0.01
  by ode_residual
"#,
    );
    for name in [
        "unbounded",
        "forever",
        "non_unique",
        "pole",
        "kink",
        "zero_tolerance",
    ] {
        refused(&report, name, RefusalReason::DomainViolation);
    }
    assert!(detail(&report, "unbounded").contains("bounded box"));
    for name in ["non_unique", "pole", "kink"] {
        assert!(detail(&report, name).contains("Lipschitz"), "{name}");
    }
}

#[test]
fn an_exhausted_budget_or_a_loose_gronwall_bound_is_unresolved_not_a_pass() {
    let report = report(
        r#"
-- The residual -(t - 1)^6 reaches the bound exactly at t = 0. The exponentials cancel only up to
-- enclosure remainders, so no cell next to t = 0 is ever settled.
claim tight_residual:
  ode t in [0, 1] { y' = 1 + exp(t) from 8 / 7 approx t - (t - 1)^7 / 7 + exp(t) } residual <= 1, error <= 100
  by ode_residual

claim piecewise_tight_residual:
  ode t in [0, 2] { y' = 1 + exp(t) from 0 }
  on [0, 1] { y approx t + exp(t) - 1 } residual <= 1, error <= 100
  on [1, 2] { y approx t - (t - 2)^7 / 7 + exp(t) - 8 / 7 } residual <= 1, error <= 100
  by ode_residual

claim steep_gronwall_refinement: forall k in [0.5, 1],
  ode t in [0, 1] { y' = 1000 * k * y from 0 within 0.001 approx 0 } residual <= 1, error <= 1
  by ode_residual

claim overflowing_gronwall:
  ode t in [0, 1] { y' = 2000 * y from 0 within 0.001 approx 0 } residual <= 1, error <= 1
  by ode_residual

claim tight_error: forall k in [0.5, 1],
  ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= 0.00001
  by ode_residual

def oversized_hat(t, k) = let u = 2 * t - 1 in sum(i in range(0, 65), sum(j in range(0, 65), chebyshev(i, u) * chebyshev(j, k) / 10^30))

claim oversized: forall k in [0, 1],
  ode t in [0, 1] { y' = 0 from 0 approx oversized_hat(t, k) } residual <= 1, error <= 1
  by ode_residual

def bump(x) = x
def many_calls(t) = sum(i in range(0, 4100), bump(t) * 0)

claim too_many_defs:
  ode t in [0, 1] { y' = 0 from 0 approx many_calls(t) } residual <= 1, error <= 1
  by ode_residual
"#,
    );
    work_limit(&report, "oversized");
    assert!(detail(&report, "oversized").contains("750000 expression steps"));
    work_limit(&report, "too_many_defs");
    assert!(detail(&report, "too_many_defs").contains("4096 definition calls"));
    work_limit(&report, "tight_residual");
    assert!(detail(&report, "tight_residual").contains("4096 cells"));
    work_limit(&report, "piecewise_tight_residual");
    assert!(detail(&report, "piecewise_tight_residual").contains("4096 cells"));
    assert!(detail(&report, "piecewise_tight_residual").contains("on the piece [1, 2]"));
    assert!(
        report.findings["piecewise_tight_residual"]
            .measures
            .contains_key("piece.0.cells")
    );
    work_limit(&report, "steep_gronwall_refinement");
    assert!(detail(&report, "steep_gronwall_refinement").contains("4096 cells"));
    assert!(detail(&report, "steep_gronwall_refinement").contains("refining the Grönwall bound"));
    too_loose(&report, "overflowing_gronwall");
    assert!(detail(&report, "overflowing_gronwall").contains("exp(mu h)"));
    too_loose(&report, "tight_error");
    assert!(detail(&report, "tight_error").contains("Grönwall"));
    assert!(
        report.findings["tight_error"]
            .measures
            .contains_key("error.y.hi")
    );
}

#[test]
fn ode_differentiation_depth_limit_is_work_limit_not_unsupported() {
    let shallow = ["t"; 60].join(" + ");
    let deep = ["t"; 100].join(" + ");
    let report = report(&format!(
        r#"
table lut(x, v)
  | r0 => 0, 1

claim shallow_sum:
  ode t in [0, 1] {{ y' = {shallow} - 60 * t from 0 approx 0 }} residual <= 0.001, error <= 0.01
  by ode_residual

claim deep_sum:
  ode t in [0, 1] {{ y' = {deep} - 100 * t from 0 approx 0 }} residual <= 0.001, error <= 0.01
  by ode_residual

claim non_differentiable_lookup:
  ode t in [0, 1] {{ y' = lookup(r in lut where r["x"] == t, r["v"]) from 0 approx 0 }} residual <= 1, error <= 1
  by ode_residual
"#
    ));
    expect(&report, "shallow_sum", "conditional_result");
    work_limit(&report, "deep_sum");
    assert!(detail(&report, "deep_sum").contains("96 levels"));
    refused(
        &report,
        "non_differentiable_lookup",
        RefusalReason::Unsupported,
    );
    assert!(detail(&report, "non_differentiable_lookup").contains("differentiable"));
}

#[test]
fn ode_goals_need_the_ode_checker_and_consistent_dimensions() {
    let source = |text: &str| SourceFile::new("ode.plumb", format!("{DECAY}{text}"));
    let wrong_method = check(
        &[source(
            "claim c:\n  ode t in [0, 1] { y' = -y from 1 approx 1 - t } residual <= 0.5, error <= 1\n  by interval_enclosure\n",
        )],
        &MemoryStore::default(),
    );
    assert!(
        wrong_method
            .diagnostics
            .iter()
            .any(|d| d.code.as_str() == "P0207"),
        "{:?}",
        wrong_method.diagnostics
    );
    let wrong_rate = check(
        &[source(
            "claim c:\n  ode t in [0 s, 1 s] { y' = -y from 1 m approx 1 m } residual <= 0.5 m/s, error <= 1 m\n  by ode_residual\n",
        )],
        &MemoryStore::default(),
    );
    assert!(
        wrong_rate
            .diagnostics
            .iter()
            .any(|d| d.code.as_str() == "P0301"),
        "{:?}",
        wrong_rate.diagnostics
    );
    let mixed = check(
        &[source(
            "claim c:\n  ode t in [0 s, 1 s] { x' = v from 0 m approx 0 m, v' = 0 m/s^2 from 0 m/s approx 0 m/s } residual <= 1 m/s, error <= 1 m\n  by ode_residual\n",
        )],
        &MemoryStore::default(),
    );
    assert!(
        mixed.diagnostics.iter().any(|d| d.code.as_str() == "P0301"
            && d.message.contains("one residual bound and one error bound")
            && d.message.contains("`v`")),
        "{:?}",
        mixed.diagnostics
    );
    assert_eq!(mixed.diagnostics.len(), 1, "{:?}", mixed.diagnostics);
    let repeated = check(
        &[source(
            "claim c:\n  ode t in [0, 1] { y' = 0 from 1 approx 1, y' = 0 from 1 approx 1 } residual <= 1, error <= 1\n  by ode_residual\n",
        )],
        &MemoryStore::default(),
    );
    assert!(
        repeated
            .diagnostics
            .iter()
            .any(|d| d.code.as_str() == "P0121"),
        "{:?}",
        repeated.diagnostics
    );
}

const DOWNSTREAM: &str = r#"
def decay_hat(t, k) = 1 - k * t + (k * t)^2 / 2 - (k * t)^3 / 6 + (k * t)^4 / 24 - (k * t)^5 / 120 + (k * t)^6 / 720 - (k * t)^7 / 5040 + (k * t)^8 / 40320

convention decay_error: Dimensionless = 0.0001

assumption numeric.decay_surrogate : numerical "The polynomial stays within decay_error of exp(-k t)."
  states forall k in [0.5, 1], ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= decay_error

claim decay_certificate: forall k in [0.5, 1],
  ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= decay_error
  discharges numeric.decay_surrogate
  by ode_residual

assumption stat.gaussian_reading : statistical "Gaussian reading errors."
bounded decay_surrogate_error: abs(delta) <= decay_error assuming numeric.decay_surrogate

role demo.survival : Dimensionless
measurement survival : demo.survival = 0.47 +- 0.01 assuming stat.gaussian_reading
theory decay {
  param k : Dimensionless in [0.5, 1]
  predict demo.survival = decay_hat(1, k) shared decay_surrogate_error along 1
}
compare survival_fits : survival ~ decay
  at k = 0.75
  accept chi2 <= 4
  by bounded_gaussian
"#;

fn axioms(source: &str) -> Value {
    let dir = tempdir().unwrap();
    fs::write(dir.path().join("main.plumb"), source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(dir.path())
        .env("PLUMB_CACHE_DIR", dir.path().join(".test-cache"))
        .args(["--json", "axioms", "main.plumb"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    serde_json::from_slice(&out.stdout).unwrap()
}

#[test]
fn a_certified_surrogate_discharges_the_error_premise_of_a_comparison() {
    let report = check(
        &[SourceFile::new("main.plumb", DOWNSTREAM)],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    expect(&report, "decay_certificate", "conditional_result");
    expect(&report, "survival_fits", "compared");
    let axioms_report = axioms(DOWNSTREAM);
    assert_eq!(
        ids(&axioms_report, "discharged"),
        ["numeric.decay_surrogate"]
    );
    let proof = &axioms_report["discharged"][0]["discharged_by"];
    assert_eq!(proof["claim"], "decay_certificate");
    assert_eq!(proof["checker"], "ode_residual");

    for (from, to) in [
        // A perturbed surrogate is refuted and proves nothing.
        (
            "approx decay_hat(t, k) }",
            "approx decay_hat(t, k) + 0.001 * t^2 }",
        ),
        // A bound the certificate cannot reach stays open.
        ("error <= decay_error", "error <= 0.00001"),
    ] {
        let source = DOWNSTREAM.replace(from, to);
        let report = axioms(&source);
        assert!(ids(&report, "discharged").is_empty(), "{from} -> {to}");
        assert_eq!(ids(&report, "open_premises"), ["numeric.decay_surrogate"]);
    }
}

// The certified solution at t = 1 is exp(-k) within decay_error: decay_hat(1, 0.75) = 0.4723667...
const CERTIFIED_READS: &str = r#"
claim survival_over_box: forall k in [0.5, 1], 0.36 < numeric.decay_surrogate.y(1, k) < 0.61
  by ode_enclosure
claim survival_within_error: 0.47225 < numeric.decay_surrogate.y(1, 0.75) < 0.47248
  by ode_enclosure
claim survival_read_twice: forall k in [0.7, 0.8], numeric.decay_surrogate.y(1, k) * numeric.decay_surrogate.y(1, k) < 0.25
  by ode_enclosure
claim survival_beyond_surrogate: 0.4723 < numeric.decay_surrogate.y(1, 0.75)
  by ode_enclosure
claim survival_impossible: 0.473 < numeric.decay_surrogate.y(1, 0.75)
  by ode_enclosure
claim survival_after_interval: numeric.decay_surrogate.y(2, 0.75) > 0
  by ode_enclosure
claim survival_outside_box: forall k in [0.4, 1], numeric.decay_surrogate.y(1, k) > 0
  by ode_enclosure
claim survival_at_varying_time: forall s in [0, 1], numeric.decay_surrogate.y(s, 0.75) > 0.4
  by ode_enclosure
claim survival_at_unenclosed_time: forall s in [0, exp(-1)], numeric.decay_surrogate.y(s, 0.75) > 0
  by ode_enclosure
"#;

#[test]
fn a_claim_reads_the_solution_a_cited_ode_enclosure_bounds() {
    let report = check(
        &[SourceFile::new(
            "main.plumb",
            format!("{DOWNSTREAM}{CERTIFIED_READS}"),
        )],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for name in [
        "survival_over_box",
        "survival_within_error",
        "survival_read_twice",
        "survival_at_varying_time",
    ] {
        expect(&report, name, "conditional_result");
        assert!(
            report.findings[name]
                .assumptions
                .assumptions
                .contains_key("numeric.decay_surrogate"),
            "{name} cites the certificate: {:?}",
            report.findings[name].assumptions
        );
    }
    // Both reads are one value of the solution, so they share one offset.
    let measures = &report.findings["survival_read_twice"].measures;
    assert_eq!(
        measures.get("read.0").and_then(|v| v.as_str()),
        Some("numeric.decay_surrogate.y(1, k) within decay_error"),
        "{measures:?}"
    );
    assert!(!measures.contains_key("read.1"), "{measures:?}");
    // The surrogate alone clears 0.4723; the solution within decay_error of it does not.
    // exp(-0.75) exceeds 0.4723, but the stated enclosure spans the cut.
    too_loose(&report, "survival_beyond_surrogate");
    expect(&report, "survival_impossible", "conflict");
    for name in ["survival_after_interval", "survival_outside_box"] {
        refused(&report, name, RefusalReason::DomainViolation);
    }
    refused(
        &report,
        "survival_at_unenclosed_time",
        RefusalReason::Unsupported,
    );
    assert!(detail(&report, "survival_at_unenclosed_time").contains("no enclosure"));

    for (claim, wanted) in [
        (
            "claim c: numeric.decay_surrogate.y(1, 0.75) > 0\n  by interval_enclosure\n",
            "only an `ode_enclosure` claim",
        ),
        (
            "claim c: decay_hat(1, 0.75) > 0\n  by ode_enclosure\n",
            "reads no certified ODE state",
        ),
        (
            "claim c: numeric.decay_surrogate.y(1) > 0\n  by ode_enclosure\n",
            "takes `t` and then `k`",
        ),
    ] {
        let report = check(
            &[SourceFile::new(
                "main.plumb",
                format!("{DOWNSTREAM}{claim}"),
            )],
            &MemoryStore::default(),
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.message.contains(wanted)),
            "{wanted}: {:?}",
            report.diagnostics
        );
    }
}

const FLIGHT: &str = r#"
assumption numeric.flight: numerical "Constant speed, starting at the origin."
  states forall v in [0, 2 m/s],
    ode t in [0, 1 s] { y' = v from 0 m approx v*t }
    residual <= 1e-8 m/s, error <= 1e-8 m
claim proof discharges numeric.flight by ode_residual
"#;

fn dimension_error(source: &str, detail: &str) {
    let report = check(
        &[SourceFile::new("ode.plumb", source)],
        &MemoryStore::default(),
    );
    assert!(
        report.findings.is_empty()
            && report
                .diagnostics
                .iter()
                .any(|d| d.code.as_str() == "P0301" && d.message.contains(detail)),
        "{source}\nexpected a dimension error containing {detail:?}: {:?}",
        report.diagnostics
    );
}

#[test]
fn certified_reads_check_time_parameters_and_result_before_discharge() {
    let result = report(&format!(
        r#"{FLIGHT}
assumption numeric.arrival: numerical "At the specified time and speed, the position exceeds 90 cm."
  states numeric.flight.y(1000 ms, 100 cm/s) > 90 cm
claim converted discharges numeric.arrival by ode_enclosure
claim downstream: 1 == 1 assuming numeric.arrival by exact_rational
claim wrong: numeric.flight.y(1 s, 1 m/s) < 0.9 m by ode_enclosure
claim outside: numeric.flight.y(1001 ms, 1 m/s) > 0 by ode_enclosure
claim origin: abs(numeric.flight.y(0, 0)) < 1 mm by ode_enclosure
claim moving: forall t in [500 ms, 1 s], forall v in [1 m/s, 150 cm/s],
  0 < (let x = numeric.flight.y(t, v) in x) < 2 m by ode_enclosure
"#
    ));
    for name in ["proof", "converted", "downstream", "origin", "moving"] {
        expect(&result, name, "conditional_result");
    }
    let ledger = &result.findings["downstream"].assumptions.assumptions;
    for (premise, proof) in [
        ("numeric.arrival", "converted"),
        ("numeric.flight", "proof"),
    ] {
        assert_eq!(ledger[premise].discharged_by.as_ref().unwrap().claim, proof);
    }
    expect(&result, "wrong", "conflict");
    refused(&result, "outside", RefusalReason::DomainViolation);
    let interval = result.findings["converted"].measures["value"]
        .as_interval()
        .unwrap();
    assert_eq!(interval.lo, "99999999/100000000");
    assert_eq!(interval.hi, "100000001/100000000");

    for (goal, detail) in [
        ("numeric.flight.y(1 kg, 1 m/s) > 0.9 m", "argument 1"),
        ("numeric.flight.y(1 s, 1 kg) > 0.9 m", "argument 2"),
        ("numeric.flight.y(1 m/s, 1 s) > 0.9 m", "argument 1"),
        ("numeric.flight.y(0 kg, 1 m/s) > 0", "argument 1"),
        ("numeric.flight.y(1 s, 0 kg) > 0", "argument 2"),
        ("numeric.flight.y(1, 1 m/s) > 0", "argument 1"),
        ("numeric.flight.y(1 s, 1) > 0", "argument 2"),
        (
            "forall t in [0, 1 kg], numeric.flight.y(t, 1 m/s) > 0",
            "argument 1",
        ),
        (
            "forall t in [0 kg, 0 kg], numeric.flight.y(t, 1 m/s) < 1 m",
            "argument 1",
        ),
        (
            "forall v in [0, 1 kg], numeric.flight.y(1 s, v) > 0",
            "argument 2",
        ),
        (
            "forall t in [0.1, 1 s], numeric.flight.y(t, 1 m/s) > 0",
            "range endpoints",
        ),
        (
            "(let x = numeric.flight.y(1 s, 1 m/s) in x) > 0.9 kg",
            "mass",
        ),
        ("numeric.flight.y(1 s, 1 m/s) + 1 kg > 0", "cannot add"),
        ("numeric.flight.y(1 s, 1 m/s) > 0 kg", "mass"),
        ("numeric.flight.y(1 s, 1 m/s) > 0 > -1 kg", "mass"),
        ("exp(numeric.flight.y(1 s, 1 m/s)) > 1", "dimensionless"),
    ] {
        dimension_error(
            &format!("{FLIGHT}claim bad: {goal} by ode_enclosure\n"),
            detail,
        );
    }
    for discharge in ["", "claim bad discharges numeric.invalid by ode_enclosure"] {
        dimension_error(
            &format!(
                r#"{FLIGHT}
assumption numeric.invalid: numerical "This compares a length to a mass."
  states numeric.flight.y(1 s, 1 m/s) > 0.9 kg
{discharge}
claim downstream: 1 == 1 assuming numeric.invalid by exact_rational
"#
            ),
            "mass",
        );
    }
}

#[test]
fn certified_units_allow_exact_zeros_and_local_dimension_cancellation() {
    let flight = FLIGHT.replace("v*t", "(let z = 0 in v*t + z)");
    let result = report(&format!(
        r#"{flight}
def origin = 0
def standstill = origin
def duration(x) = (1 kg)^x / (1 g)^x * 1 ms
assumption numeric.rest: numerical "Constant at zero."
  states ode t in [origin, 1 s] {{ y' = 0 from 0 within 0 approx 0 }}
    residual <= 1e-8 m/s, error <= 1e-8 m
claim rest discharges numeric.rest by ode_residual
claim resting: abs(numeric.rest.y(1000 ms)) < 1 mm by ode_enclosure
claim converted: numeric.flight.y(duration(1), 1 m/s) > 90 cm by ode_enclosure
claim entry: abs(numeric.flight.y(1-1, standstill)) < 1 mm by ode_enclosure
claim point: forall t in [0, 0],
  abs(numeric.flight.y(t, (let v = 0 in v))) < 1 mm by ode_enclosure
claim stopped: min(numeric.flight.y(1 s, 1 m/s), 0) < 1 mm by ode_enclosure
claim rising: max(0, numeric.flight.y(1 s, 1 m/s)) > 90 cm by ode_enclosure
claim piece: forall q in [0,1],
  (if q < 0.5 then numeric.flight.y(1 s,1 m/s) else 0) < 2 m by ode_enclosure
"#
    ));
    for name in [
        "proof",
        "rest",
        "resting",
        "converted",
        "entry",
        "point",
        "stopped",
        "rising",
        "piece",
    ] {
        expect(&result, name, "conditional_result");
    }

    let exact = r#"
assumption numeric.exact: numerical "An exact linear surrogate."
  states ode t in [0, 1 s] { y' = 1 m/s from 0 approx (1 m/s)*t }
    residual <= 0, error <= 0
claim read: numeric.exact.y(1 s) == 1 m by ode_enclosure
"#;
    expect(&report(exact), "read", "conditional_result");
    dimension_error(&exact.replace("== 1 m", "== 1 kg"), "mass");
}

#[test]
fn certified_components_keep_their_units_across_pieces_and_shadowing() {
    let track = r#"
assumption numeric.track: numerical "Constant velocity from one metre."
  states forall t in [100 cm, 1 m], forall v in [0, 2 kg], forall v in [0, 2 m/s],
    ode t in [0, 1 s] { x' = v from t, v' = 0 from v }
    on [0, 500 ms] {
        v approx v residual <= 1e-8 m/s^2, error <= 1e-7 m/s,
        x approx (let d = v*t in d + 1 m) residual <= 1e-8 m/s, error <= 1e-6 m
    }
    on [500 ms, 1 s] {
        x approx v*t+1 m residual <= 1e-8 m/s, error <= 1e-6 m,
        v approx v residual <= 1e-8 m/s^2, error <= 1e-7 m/s
    }
claim proof discharges numeric.track by ode_residual
"#;
    let result = report(&format!(
        r#"{track}
claim position: numeric.track.x(1000 ms, 1 m, 1 kg, 100 cm/s) > 199 cm by ode_enclosure
claim speed: numeric.track.v(1 s, 100 cm, 1 kg, 1 m/s) > 150 cm/s by ode_enclosure
claim across: forall t in [0, 2 kg], forall v in [400 ms, 1 s],
  1.3 m < numeric.track.x(v, 1 m, t, 1 m/s) < 2.1 m by ode_enclosure
claim ratios: forall q in [0, 1],
  (if q <= 0.5 then numeric.track.x(1 s, 1 m, 1 kg, 1 m/s) / (1 m)
   else numeric.track.v(1 s, 1 m, 1 kg, 1 m/s) / (1 m/s)) < 2.1 by ode_enclosure
"#
    ));
    for name in ["proof", "position", "across", "ratios"] {
        expect(&result, name, "conditional_result");
    }
    expect(&result, "speed", "conflict");
    for (read, detail) in [
        ("x(1 s, 1 kg, 1 kg, 1 m/s) > 1 m", "argument 2"),
        ("x(1 s, 1 m, 1 m/s, 1 m/s) > 1 m", "argument 3"),
        ("v(1 s, 1 m, 1 kg, 1 kg) > 0", "argument 4"),
        ("v(1 s, 1 m, 1 kg, 1 m/s) > 0.9 m", "comparison"),
        ("x(1 s, 1 m, 1 kg, 1 m/s) > 0.9 m/s", "comparison"),
    ] {
        dimension_error(
            &format!("{track}claim bad: numeric.track.{read} by ode_enclosure\n"),
            detail,
        );
    }
    for (old, new, detail) in [
        ("on [500 ms", "on [0.5 kg", "start of a piece"),
        ("x approx v*t+1 m", "x approx 2 kg", "surrogate for `x`"),
        ("1e-8 m/s^2", "1e-8 m/s", "residual bound for `v`"),
        ("1e-7 m/s", "1e-7 m", "error bound for `v`"),
    ] {
        dimension_error(&track.replacen(old, new, 1), detail);
    }
}

#[test]
fn certified_open_premises_obey_the_same_dimensions_as_proofs() {
    let (open, _) = FLIGHT.split_once("claim proof").unwrap();
    let read = "claim read: numeric.flight.y(1 s, 1 m/s) > 90 cm by ode_enclosure\n";
    let result = report(&format!("{open}{read}"));
    expect(&result, "read", "conditional_result");
    assert!(
        result.findings["read"].assumptions.assumptions["numeric.flight"]
            .discharged_by
            .is_none()
    );
    for (old, new, detail) in [
        ("0, 2 m/s", "1, 2 m/s", "range endpoints"),
        ("0, 1 s", "1 kg, 1 s", "range endpoints"),
        ("y' = v", "y' = 1 m", "rate of `y`"),
        ("from 0 m", "from 0 kg", "surrogate for `y`"),
        ("from 0 m", "from 0 m within 0 kg", "initial tolerance"),
        ("approx v*t", "approx 1 kg", "surrogate for `y`"),
        ("1e-8 m/s", "1e-8 m", "residual bound"),
        ("error <= 1e-8 m", "error <= 1e-8 kg", "error bound"),
    ] {
        dimension_error(&format!("{}{read}", open.replace(old, new)), detail);
    }
}

#[test]
fn certified_reads_cannot_hide_unknown_units_in_a_definition() {
    for (definition, detail) in [
        (
            "def hidden(x, y) = ((1 kg)^x)^y + 0 s",
            "known scalar dimension",
        ),
        (
            "def scale(x) = (1 kg)^x\ndef hidden(x, y) = scale(x) / scale(y) * 1 s",
            "exponent",
        ),
        (
            "def scale(x) = [(1 kg)^x]\ndef hidden(x, y) = scale(x)[0] / scale(y)[0] * 1 s",
            "exponent",
        ),
        (
            "def hidden(x, y) = sum(n in range(1,2), (1 kg)^n) / sum(n in range(2,3), (1 kg)^n) * 1 s",
            "exponent",
        ),
    ] {
        dimension_error(
            &format!(
                "{definition}\n{FLIGHT}claim bad: numeric.flight.y(hidden(1, 2), 1 m/s) > 0.9 m by ode_enclosure\n"
            ),
            detail,
        );
    }
}

#[test]
fn certified_state_units_come_from_the_imported_premise() {
    let dir = tempdir().unwrap();
    fs::write(
        dir.path().join("certificate.plumb"),
        r#"
def start = 1 m
assumption numeric.distance: numerical "A fixed length."
  states ode t in [0, 1 s] { y' = 0 from start approx 100 cm }
    residual <= 1e-8 m/s, error <= 1e-6 m
claim certify discharges numeric.distance by ode_residual
"#,
    )
    .unwrap();
    for (unit, exit) in [("m", 0), ("kg", 2)] {
        fs::write(
            dir.path().join("read.plumb"),
            format!(
                r#"
import certificate (numeric.distance as track, certify)
def start = 1 kg
claim reading: forall start in [0, 1 kg], track.y(1000 ms) > 0.9 {unit} by ode_enclosure
"#
            ),
        )
        .unwrap();
        let out = cli(dir.path(), &["check", "--json", "--no-cache", "read.plumb"]);
        assert_eq!(out.status.code(), Some(exit), "{out:?}");
        let result: Value = serde_json::from_slice(&out.stdout).unwrap();
        if exit == 0 {
            assert_eq!(
                result["findings"]["reading"]["disposition"]["outcome"]["outcome"],
                "conditional_result"
            );
        } else {
            assert_eq!(result["diagnostics"][0]["code"], "P0301");
        }
    }
}

#[test]
fn certified_time_binds_inside_the_parameters_even_when_their_names_repeat() {
    let report = report(
        r#"
assumption numeric.clock: numerical "The solution is the time."
  states forall t in [0,1], ode t in [0,1] { y' = 1 from 0 approx t }
    residual <= 1e-6, error <= 1e-6
claim proof discharges numeric.clock by ode_residual
claim wrong: numeric.clock.y(1,0) < 0.1 by ode_enclosure
claim right: numeric.clock.y(1,0) > 0.9 by ode_enclosure
claim outside: numeric.clock.y(0,2) < 0.1 by ode_enclosure

assumption numeric.mix: numerical "Only the last p and the ODE time are visible."
  states forall p in [0,1], forall t in [0,1], forall p in [0,1],
    ode t in [0,1] { y' = 1 from 10*p approx (let t = t + 10*p in (let p = t in p)) }
    residual <= 1e-6, error <= 1e-6
claim mix_proof discharges numeric.mix by ode_residual
claim swapped: forall t in [0.2,0.25], forall p in [0.8,0.9],
  2.7 < numeric.mix.y(p,0,0,t) < 3.5 by ode_enclosure
claim captured: forall t in [0.2,0.25], forall p in [0.8,0.9],
  numeric.mix.y(p,0,0,t) < 2.6 by ode_enclosure
claim hidden: numeric.mix.y(0,2,0,0) < 0.1 by ode_enclosure
"#,
    );
    for name in ["proof", "mix_proof", "right", "swapped"] {
        expect(&report, name, "conditional_result");
    }
    for name in ["wrong", "captured"] {
        expect(&report, name, "conflict");
    }
    for name in ["outside", "hidden"] {
        refused(&report, name, RefusalReason::DomainViolation);
    }
}

#[test]
fn a_parameter_shadowed_by_time_still_identifies_the_solution() {
    let report = report(
        r#"
assumption numeric.hidden: numerical "The initial parameter fixes the whole solution."
  states forall t in [0,1], ode t in [0,1] { y' = 0 from t approx 0.5 }
    residual <= 1e-8, error <= 0.6
claim proof discharges numeric.hidden by ode_residual
claim right: numeric.hidden.y(1,0) - numeric.hidden.y(1,1) > -1.3 by ode_enclosure
claim wrong: numeric.hidden.y(1,0) - numeric.hidden.y(1,1) > -0.5 by ode_enclosure
claim excluded: numeric.hidden.y(1,0) - numeric.hidden.y(1,1) > 1.3 by ode_enclosure
claim repeated: numeric.hidden.y(1,0) - numeric.hidden.y(1,0) > -0.5 by ode_enclosure
claim outside: numeric.hidden.y(1,1.1) - numeric.hidden.y(1,1) > -0.5 by ode_enclosure
"#,
    );
    for name in ["proof", "right", "repeated"] {
        expect(&report, name, "conditional_result");
    }
    too_loose(&report, "wrong");
    expect(&report, "excluded", "conflict");
    assert!(report.findings["wrong"].measures.contains_key("read.1"));
    assert!(!report.findings["repeated"].measures.contains_key("read.1"));
    refused(&report, "outside", RefusalReason::DomainViolation);
}

#[test]
fn certified_partial_derivatives_precede_simultaneous_argument_substitution() {
    let report = report(
        r#"
assumption numeric.slope: numerical "The constant solution is p for every time."
  states forall p in [0,1], ode t in [0,1] { y' = 0 from p approx deriv(t,t*p) }
    residual <= 1e-8, error <= 1e-8
claim proof discharges numeric.slope by ode_residual
claim wrong: forall x in [0.8,0.9], numeric.slope.y(x,x) > 1.5 by ode_enclosure
claim right: forall x in [0.8,0.9], numeric.slope.y(x,x) < 1 by ode_enclosure
claim separate: forall x in [0.8,0.9], forall m in [0.8,0.9], numeric.slope.y(x,m) < 1 by ode_enclosure
claim constant: numeric.slope.y(0.9,0.9) < 1 by ode_enclosure
claim composite: forall x in [0.8,0.9], 0.79 < numeric.slope.y(1-x,x) < 0.91 by ode_enclosure
claim nested: forall x in [0.8,0.9], deriv(x,numeric.slope.y(x,x)) > 1.5 by ode_enclosure
claim outside: forall x in [0.8,1.1], numeric.slope.y(x,x) > 0 by ode_enclosure

def partial(t,p) = deriv(t,t*p)
assumption numeric.mixed: numerical "The state is 2*p + q."
  states forall p in [0,1], forall q in [0,1],
    ode t in [0,1] { y' = 0 from 2*p + q approx
      deriv(t, (let u = t*p in (let t = u in t))) + partial(t,p) + deriv(p,deriv(t,t*p*q)) }
    residual <= 1e-8, error <= 1e-8
claim mixed_proof discharges numeric.mixed by ode_residual
claim mixed_right: forall x in [0.8,0.9], 2.3 < numeric.mixed.y(x,x,x) < 2.8 by ode_enclosure
claim mixed_wrong: forall x in [0.8,0.9], numeric.mixed.y(x,x,x) > 3 by ode_enclosure
claim permuted: forall p in [0.1,0.2], forall q in [0.8,0.9],
  1.6 < numeric.mixed.y(q,q,p) < 2.1 by ode_enclosure
"#,
    );
    for name in [
        "proof",
        "right",
        "separate",
        "constant",
        "composite",
        "mixed_proof",
        "mixed_right",
        "permuted",
    ] {
        expect(&report, name, "conditional_result");
    }
    let value = &report.findings["right"].measures;
    assert_eq!(
        value["value"].as_interval().unwrap().lo,
        "79999999/100000000"
    );
    assert_eq!(
        value["value"].as_interval().unwrap().hi,
        "90000001/100000000"
    );
    for name in ["wrong", "mixed_wrong"] {
        expect(&report, name, "conflict");
    }
    refused(&report, "nested", RefusalReason::Unsupported);
    refused(&report, "outside", RefusalReason::DomainViolation);
}

const RENAMED_READS: &str = r#"
claim survival_beyond_shadowed_bound: forall decay_error in [0, 0], 0.4723 < numeric.decay_surrogate.y(1, 0.75)
  by ode_enclosure
claim survival_with_captured_surrogate: forall decay_hat in [0, 1], numeric.decay_surrogate.y(1, 0.75) > 0
  by ode_enclosure
"#;

#[test]
fn a_claim_variable_cannot_rebind_a_name_of_a_certified_read() {
    let report = check(
        &[SourceFile::new(
            "main.plumb",
            format!("{DOWNSTREAM}{RENAMED_READS}"),
        )],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    // The offsets bind outside the claim, so its variables cannot shrink the error bound.
    too_loose(&report, "survival_beyond_shadowed_bound");
    refused(
        &report,
        "survival_with_captured_surrogate",
        RefusalReason::Unsupported,
    );
}

// exp(-k t) at t = 0.5 / k is exp(-0.5) = 0.60653 for every k, and at t = 1 + 0.5 / k it is
// exp(-k - 0.5), 0.22313 at k = 1. The pieces of decay_pieces bound exp(-k t) within 0.0001 on
// [0, 1] and within 0.2 on [1, 2].
const TIMED_READS: &str = r#"
def late = 2
assumption numeric.decay_pieces : numerical "Two pieces stay within their error bounds of exp(-k t)."
  states forall k in [0.5, 1], ode t in [0, 2] { y' = -k * y from 1 }
  on [0, 1] { y approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  on [1, 2] { y approx decay_hat(1, k) * decay_hat(t - 1, k) } residual <= 0.0001, error <= 0.2
assumption numeric.decay_gap : numerical "Two pieces with a gap between them."
  states forall k in [0.5, 1], ode t in [0, 2] { y' = -k * y from 1 }
  on [0, 1] { y approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  on [1.5, 2] { y approx decay_hat(1.5, k) * decay_hat(t - 1.5, k) } residual <= 0.0001, error <= 0.001
assumption numeric.decay_open : numerical "The polynomial stays within decay_error of exp(-k t) after t = 0."
  states forall k in [0.5, 1], ode t in (0, 1] { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= decay_error
assumption numeric.decay_negative : numerical "A negative error bound."
  states forall k in [0.5, 1], ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= -0.0001
claim half_life_read: forall k in [0.5, 1], 0.5 < numeric.decay_surrogate.y(0.5 / k, k) < 0.7
  by ode_enclosure
claim late_read_beyond_error: forall k in [0.5, 1], numeric.decay_pieces.y(1 + 0.5 / k, k) > 0.15
  by ode_enclosure
claim half_life_after_interval: forall k in [0.5, 1], numeric.decay_surrogate.y(0.6 / k, k) > 0
  by ode_enclosure
claim shadowed_time: forall late in [0.2, 0.3], numeric.decay_surrogate.y(late, 0.75) > 0.7
  by ode_enclosure
claim across_knot: forall s in [0.5, 1.5], numeric.decay_pieces.y(s, 0.75) > 0.05
  by ode_enclosure
claim across_knot_beyond_late_error: forall s in [0.5, 1.5], numeric.decay_pieces.y(s, 0.75) > 0.3
  by ode_enclosure
claim at_knot: numeric.decay_pieces.y(1, 0.75) > 0.47
  by ode_enclosure
claim across_gap: forall s in [0.5, 1.6], numeric.decay_gap.y(s, 0.75) > 0
  by ode_enclosure
claim open_start: numeric.decay_open.y(0, 0.75) > 0
  by ode_enclosure
claim after_open_start: numeric.decay_open.y(0.5, 0.75) > 0.68
  by ode_enclosure
claim negative_error: numeric.decay_negative.y(0.5, 0.75) > 0.68
  by ode_enclosure
"#;

#[test]
fn a_certified_read_at_a_parameter_dependent_time_reads_every_piece_it_may_fall_on() {
    let report = check(
        &[SourceFile::new(
            "main.plumb",
            format!("{DOWNSTREAM}{TIMED_READS}"),
        )],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for name in [
        "half_life_read",
        "shadowed_time",
        "across_knot",
        "at_knot",
        "after_open_start",
    ] {
        expect(&report, name, "conditional_result");
    }
    // The solution at k = 1 is exp(-1.5). Its enclosure overlaps 0.15.
    work_limit(&report, "late_read_beyond_error");
    assert!(
        detail(&report, "half_life_after_interval")
            .contains("outside the certified interval [0, 1]")
    );
    refused(
        &report,
        "half_life_after_interval",
        RefusalReason::DomainViolation,
    );
    // Each piece the time may fall on carries its own offset.
    let measures = &report.findings["across_knot"].measures;
    assert_eq!(
        measures.get("read.0").and_then(|v| v.as_str()),
        Some("numeric.decay_pieces.y(s, 0.75) on [0, 1] within 0.0001"),
        "{measures:?}"
    );
    assert_eq!(
        measures.get("read.1").and_then(|v| v.as_str()),
        Some("numeric.decay_pieces.y(s, 0.75) on [1, 2] within 0.2"),
        "{measures:?}"
    );
    // The later piece admits both sides of 0.3 even near s = 1.5.
    work_limit(&report, "across_knot_beyond_late_error");
    // At a knot the earlier piece's bound applies.
    assert_eq!(
        report.findings["at_knot"]
            .measures
            .get("read.0")
            .and_then(|v| v.as_str()),
        Some("numeric.decay_pieces.y(1, 0.75) within 0.0001")
    );
    refused(&report, "across_gap", RefusalReason::DomainViolation);
    assert!(detail(&report, "across_gap").contains("no piece of its certificate covers (1, 1.5)"));
    refused(&report, "open_start", RefusalReason::DomainViolation);
    assert!(detail(&report, "open_start").contains("(0, 1]"));
    refused(&report, "negative_error", RefusalReason::Unsupported);
    assert!(detail(&report, "negative_error").contains("nonnegative"));
}

#[test]
fn certified_offsets_follow_the_exact_piece_and_arguments_even_when_labels_round_together() {
    let report = report(
        r#"
assumption numeric.flat: numerical "Both pieces enclose the zero solution."
  states ode t in [1,1.0000002] { y' = 0 from 0 }
    on [1,1.0000001] { y approx 0 } residual <= 0.01, error <= 1e-6
    on [1.0000001,1.0000002] { y approx 0.1 } residual <= 0.01, error <= 0.2
claim proof discharges numeric.flat by ode_residual
claim wrong: forall x in [1,1.0000002],
  numeric.flat.y(x) > 1000000*(x-1.00000015) by ode_enclosure
claim partial: forall x in [1.0000001,1.0000002],
  numeric.flat.y(x) > 1000000*(x-1.00000015) by ode_enclosure
claim endpoint: numeric.flat.y(1.0000002) > 0.05 by ode_enclosure
claim excluded: numeric.flat.y(1.0000002) > 0.31 by ode_enclosure
claim right: forall x in [1,1.0000002], -0.11 < numeric.flat.y(x) < 0.31 by ode_enclosure
claim knot: numeric.flat.y(1.0000001) < 0.000002 by ode_enclosure
claim outside: numeric.flat.y(1.00000021) > -1 by ode_enclosure
claim twice: forall x in [1,1.0000002], numeric.flat.y(x) + numeric.flat.y(x) < 0.61 by ode_enclosure
claim distinct: forall x in [1,1.0000002],
  numeric.flat.y(x) + numeric.flat.y(2.0000002-x) < 0.61 by ode_enclosure
"#,
    );
    for name in ["proof", "right", "knot", "twice", "distinct"] {
        expect(&report, name, "conditional_result");
    }
    // At the last piece the enclosing range [-0.1, 0.3] straddles the cut.
    work_limit(&report, "wrong");
    work_limit(&report, "partial");
    too_loose(&report, "endpoint");
    expect(&report, "excluded", "conflict");
    refused(&report, "outside", RefusalReason::DomainViolation);
    for name in ["wrong", "twice"] {
        let reads = &report.findings[name].measures;
        assert_eq!(
            reads["read.0"],
            "numeric.flat.y(x) on [1, 10000001/10000000] within 1e-6"
        );
        assert_eq!(
            reads["read.1"],
            "numeric.flat.y(x) on [10000001/10000000, 5000001/5000000] within 0.2"
        );
        assert!(!reads.contains_key("read.2"));
    }
    let reads = &report.findings["distinct"].measures;
    assert!(reads.contains_key("read.3"));
    assert!(!reads.contains_key("read.4"));
}

#[test]
fn certified_argument_identity_resolves_names_in_the_callers_scope() {
    let report = report(
        r#"
def x = 0.75
assumption numeric.box: numerical "The state is zero on the certified box."
  states forall p in [0,1], ode t in [0,1] { y' = 0 from 0 approx (if p <= 1 then 0 else 10) }
    residual <= 1e-6, error <= 1e-6
claim proof discharges numeric.box by ode_residual
claim exact: numeric.box.y(1,x+0) < 1 by ode_enclosure
claim wrong: numeric.box.y(1,x+0) > 9 by ode_enclosure
claim outside: forall x in [2,3], numeric.box.y(1,x) > 9 by ode_enclosure
claim masked: forall x in [2,3], numeric.box.y(1,x+0) > 9 by ode_enclosure
claim repeated: forall x in [2,3], forall x in [0,1], numeric.box.y(1,x) < 1 by ode_enclosure
"#,
    );
    for name in ["proof", "exact", "repeated"] {
        expect(&report, name, "conditional_result");
    }
    expect(&report, "wrong", "conflict");
    refused(&report, "outside", RefusalReason::DomainViolation);
    refused(&report, "masked", RefusalReason::Unsupported);
}

#[test]
fn certified_bounds_are_fixed_in_the_premises_parameter_scope() {
    let report = report(
        r#"
def p = -1
assumption numeric.shift: numerical "A shifted surrogate encloses zero."
  states forall p in [0,1], ode t in [0,1] { y' = 0 from 0 approx 0.1 }
    residual <= 1e-6, error <= (if p >= 0 then 0.2 else 1e-6)
claim proof discharges numeric.shift by ode_residual
claim wrong: numeric.shift.y(1,0) > 0.05 by ode_enclosure
claim right: numeric.shift.y(1,0) < 0.31 by ode_enclosure

assumption numeric.box: numerical "The certified time and parameter both end at one."
  states forall p in [0,1], forall q in [0,(if p >= 0 then 1 else 2)],
    ode t in [0,(if p >= 0 then 1 else 2)] {
      y' = 0 from 0 approx (if q <= 1 and t <= 1 then 0 else 10)
    } residual <= 1e-6, error <= 1e-6
claim box_proof discharges numeric.box by ode_residual
claim in_box: numeric.box.y(1,0,1) < 1 by ode_enclosure
claim wrong_box: numeric.box.y(0,0,2) > 9 by ode_enclosure
claim wrong_end: numeric.box.y(2,0,0) > 9 by ode_enclosure

assumption numeric.knots: numerical "The switch is at one."
  states forall p in [0,1], ode t in [0,2] { y' = 0 from 0 }
  on [0,(if p >= 0 then 1 else 2)] { y approx (if t <= 1 then 0 else 10) }
    residual <= 1e-6, error <= 1e-6
  on [(if p >= 0 then 1 else 2),2] { y approx 0 } residual <= 1e-6, error <= 1e-6
claim knots_proof discharges numeric.knots by ode_residual
claim wrong_knot: numeric.knots.y(1.5,0) > 9 by ode_enclosure
claim across: forall p in [0.5,1.5], numeric.knots.y(p,0) < 1 by ode_enclosure
"#,
    );
    for name in [
        "proof",
        "box_proof",
        "knots_proof",
        "right",
        "in_box",
        "across",
    ] {
        expect(&report, name, "conditional_result");
    }
    let value = &report.findings["right"].measures;
    assert_eq!(value["value"].as_interval().unwrap().lo, "-1/10");
    assert_eq!(value["value"].as_interval().unwrap().hi, "3/10");
    too_loose(&report, "wrong");
    expect(&report, "wrong_knot", "conflict");
    for name in ["wrong_box", "wrong_end"] {
        refused(&report, name, RefusalReason::DomainViolation);
    }
}

#[test]
fn a_certified_value_does_not_certify_its_derivative_through_a_let() {
    let report = report(
        r#"
assumption numeric.flat: numerical "A tilted surrogate encloses a flat solution."
  states ode t in [0,1] { y' = 0 from 0 approx 0.1*t }
    residual <= 0.11, error <= 0.2
claim proof discharges numeric.flat by ode_residual
claim bounded_value: forall x in [0,1], (let u = numeric.flat.y(x) in u) < 0.4 by ode_enclosure
claim wrong: forall x in [0,1], (let u = numeric.flat.y(x) in u) > 0.05 by ode_enclosure
claim direct: forall x in [0,1], deriv(x,numeric.flat.y(x)) > 0.05 by ode_enclosure
claim alias: forall x in [0,1], (let u = numeric.flat.y(x) in deriv(x,u)) > 0.05 by ode_enclosure
claim indirect: forall x in [0,1],
  (let u = numeric.flat.y(x) in (let v = 2*u in deriv(x,v))) > 0.1 by ode_enclosure
claim chain: forall x in [0,1],
  (let u = numeric.flat.y(x) in (let v = u in (let w = v in deriv(x,w)))) > 0.05 by ode_enclosure
claim rebound: forall x in [0,1],
  (let u = numeric.flat.y(x) in (let u = 2*u in deriv(x,u))) > 0.1 by ode_enclosure
claim retained: forall x in [0,1],
  (let u = numeric.flat.y(x) in (let v = 2*u in (let u = x in deriv(x,v)))) > 0.1 by ode_enclosure
claim shadowed: forall x in [0,1],
  (let u = numeric.flat.y(x) in (let u = x in deriv(x,u))) > 0.9 by ode_enclosure
claim sibling: forall x in [0,1],
  (let u = numeric.flat.y(x) in u + (let u = x in deriv(x,u))) < 1.4 by ode_enclosure
claim independent: forall x in [0,1],
  (let u = numeric.flat.y(x) in u + deriv(x,x)) < 1.4 by ode_enclosure
claim separate: forall x in [0,1],
  (let u = numeric.flat.y(x) in (let v = 2*u in v + deriv(x,x))) < 1.7 by ode_enclosure
claim separate_wrong: forall x in [0,1],
  (let u = numeric.flat.y(x) in (let v = 2*u in v + deriv(x,x))) > 2 by ode_enclosure
claim folded: forall x in [0,1],
  integral(z in range(0,numeric.flat.y(x)),z) < 1 by ode_enclosure
"#,
    );
    for name in [
        "proof",
        "bounded_value",
        "shadowed",
        "sibling",
        "independent",
        "separate",
    ] {
        expect(&report, name, "conditional_result");
    }
    work_limit(&report, "wrong");
    expect(&report, "separate_wrong", "conflict");
    for name in [
        "direct", "alias", "indirect", "chain", "rebound", "retained", "folded",
    ] {
        refused(&report, name, RefusalReason::Unsupported);
    }
}

const READ_PREMISE: &str = r#"
assumption numeric.survival_today : numerical "Every certified history has 0.36 < y < 0.61 at t = 1."
  states forall k in [0.5, 1], 0.36 < numeric.decay_surrogate.y(1, k) < 0.61
claim survival_today discharges numeric.survival_today
  by ode_enclosure
claim uses_survival_today : 1 == 1
  assuming numeric.survival_today
  by exact_rational
"#;

#[test]
fn an_ode_enclosure_claim_discharges_a_premise_stated_through_certified_reads() {
    let source = format!("{DOWNSTREAM}{READ_PREMISE}");
    let report = check(
        &[SourceFile::new("main.plumb", source.clone())],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    expect(&report, "survival_today", "conditional_result");
    assert!(
        report.findings["survival_today"]
            .assumptions
            .assumptions
            .contains_key("numeric.decay_surrogate"),
        "{:?}",
        report.findings["survival_today"].assumptions
    );
    let axioms_report = axioms(&source);
    assert_eq!(
        ids(&axioms_report, "discharged"),
        ["numeric.decay_surrogate", "numeric.survival_today"]
    );
}

const CERTIFICATE_MODULE: &str = r#"
def decay_hat(t, k) = 1 - k * t + (k * t)^2 / 2 - (k * t)^3 / 6 + (k * t)^4 / 24 - (k * t)^5 / 120 + (k * t)^6 / 720 - (k * t)^7 / 5040 + (k * t)^8 / 40320
convention decay_error: Dimensionless = 0.0001
assumption numeric.decay_surrogate : numerical "The polynomial stays within decay_error of exp(-k t)."
  states forall k in [0.5, 1], ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= decay_error
claim decay_certificate discharges numeric.decay_surrogate
  by ode_residual
"#;

#[test]
fn another_module_cites_a_certified_solution() {
    let dir = tempdir().unwrap();
    fs::write(dir.path().join("certificate.plumb"), CERTIFICATE_MODULE).unwrap();
    fs::write(
        dir.path().join("survival.plumb"),
        "import certificate\nclaim survival_today: forall k in [0.5, 1], 0.36 < numeric.decay_surrogate.y(1, k) < 0.61\n  expect conditional_result\n  by ode_enclosure\n",
    )
    .unwrap();
    let out = cli(dir.path(), &["--json", "axioms", "survival.plumb"]);
    assert!(out.status.success(), "{out:?}");
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(ids(&report, "discharged"), ["numeric.decay_surrogate"]);
    assert_eq!(
        report["discharged"][0]["discharged_by"]["checker"],
        "ode_residual"
    );
    assert!(ids(&report, "open_premises").is_empty(), "{report}");
}

// decay_hat(1, 0.75) = 0.47236674513..., and every reading has sigma = decay_error / 2, so the
// certified error alone spans chi2 = 4 on either side of a residual.
const SHIFTED_READINGS: &str = r#"
measurement on_surrogate : demo.survival = 0.472366745 +- 0.00005 assuming stat.gaussian_reading
measurement one_error_high : demo.survival = 0.472466745 +- 0.00005 assuming stat.gaussian_reading
measurement beyond_error : demo.survival = 0.472716745 +- 0.00005 assuming stat.gaussian_reading
measurement same_shift : demo.survival = 0.472466745 +- 0.00005 {
  assuming stat.gaussian_reading
  shared decay_surrogate_error along 1
}
compare within_error : on_surrogate ~ decay
  at k = 0.75
  accept chi2 <= 9
  by bounded_gaussian
compare limited_by_error : one_error_high ~ decay
  at k = 0.75
  accept chi2 <= 9
  by bounded_gaussian
compare outside_error : beyond_error ~ decay
  at k = 0.75
  accept chi2 <= 9
  by bounded_gaussian
compare cancelled_error : same_shift ~ decay
  at k = 0.75
  accept chi2 <= 9
  by bounded_gaussian
role demo.log_survival : Dimensionless
rule log_of_survival : (demo.survival) -> demo.log_survival = ln(survival)
measurement log_reading : demo.log_survival = -0.75 +- 0.01 assuming stat.gaussian_reading
compare through_rule : log_reading ~ decay
  at k = 0.75
  accept chi2 <= 4
  by bounded_gaussian
"#;

#[test]
fn a_theory_carries_its_certified_surrogate_error_as_a_bounded_shift() {
    let report = check(
        &[SourceFile::new(
            "main.plumb",
            format!("{DOWNSTREAM}{SHIFTED_READINGS}"),
        )],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    expect(&report, "within_error", "compared");
    // In quadrature the residual of one error would be a pull below 1; as a bounded shift it
    // spans chi2 from 0 to 16.
    assert!(
        matches!(
            &report.findings["limited_by_error"].disposition,
            Disposition::Evaluated {
                outcome: Outcome::SystematicsLimited { limited_by, .. }
            } if limited_by.iter().any(|label| label.contains("decay_surrogate_error"))
        ),
        "{:?}",
        report.findings["limited_by_error"]
    );
    expect(&report, "outside_error", "conflict");
    // The same shift on the reading and on the prediction cancels in their residual.
    expect(&report, "cancelled_error", "compared");
    refused(&report, "through_rule", RefusalReason::UnconsumedBias);
    assert!(
        detail(&report, "through_rule").contains("decay_surrogate_error"),
        "{}",
        detail(&report, "through_rule")
    );

    let full = format!("{DOWNSTREAM}{SHIFTED_READINGS}");
    for (source, wanted) in [
        // A theory carries worst-case bounds, not Gaussian variance.
        (
            DOWNSTREAM.replace(
                "decay_hat(1, k) shared decay_surrogate_error",
                "decay_hat(1, k) shared gaussian_error",
            ) + "nuisance gaussian_error : Dimensionless ~ gaussian(sigma = 0.0001)\n",
            "a bounded systematic",
        ),
        (
            DOWNSTREAM.replace("along 1\n}", "along 1 m\n}"),
            "dimensionless",
        ),
        // A rule transforms a prediction; it has no shift of its own.
        (
            full.replace(
                "= ln(survival)",
                "= ln(survival) shared decay_surrogate_error along 1",
            ),
            "",
        ),
    ] {
        let report = check(
            &[SourceFile::new("main.plumb", source)],
            &MemoryStore::default(),
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.message.contains(wanted)),
            "{wanted}: {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn chebyshev_polynomials_are_exact_in_claims_and_comparisons() {
    let report = check(
        &[SourceFile::new(
            "cheb.plumb",
            r#"
table series(i, c)
  | t0 => 0, 0.5
  | t3 => 3, 0.25
claim t5: chebyshev(5, 0.3) == 16 * 0.3^5 - 20 * 0.3^3 + 5 * 0.3
  by exact_rational
claim slope: forall x in [-1, 1], deriv(x, chebyshev(4, x)) == 32 * x^3 - 16 * x
  by exact_symbolic
claim folded: sum(r in series, r["c"] * chebyshev(r["i"], 0.9)) == 0.5 + 0.25 * 0.216
  by exact_rational
role demo.v : Dimensionless
measurement m : demo.v = 0.216 +- 0.1
theory cubic {
  param a : Dimensionless
  predict demo.v = chebyshev(3, a)
}
compare at_root : m ~ cubic
  at a = 0.9
  accept chi2 <= 0
  by gaussian_ldlt
"#,
        )],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for name in ["t5", "slope", "folded"] {
        expect(&report, name, "conditional_result");
    }
    expect(&report, "at_root", "compared");
    for degree in ["65", "-1", "1.5"] {
        let literal = check(
            &[SourceFile::new(
                "cheb.plumb",
                format!("claim c: chebyshev({degree}, 0.5) == 1\n  by exact_rational\n"),
            )],
            &MemoryStore::default(),
        );
        assert!(
            literal
                .diagnostics
                .iter()
                .any(|d| d.code.as_str() == "P0303"
                    && d.message.contains("exact integer degree from 0 to 64")),
            "{degree}: {:?}",
            literal.diagnostics
        );
    }
    let computed = check(
        &[SourceFile::new(
            "cheb.plumb",
            r#"
table degrees(i)
  | high => 65
table halves(i)
  | half => 1.5
claim high: sum(r in degrees, chebyshev(r["i"], 0.5)) == 1
  by exact_rational
claim half: sum(r in halves, chebyshev(r["i"], 0.5)) == 1
  by exact_rational
claim boxed: forall n in [1, 2], chebyshev(n, 0.5) <= 1
  by interval_enclosure
def high_degree_of(k) = 60 + k
role demo.v : Dimensionless
measurement m : demo.v = 0.216 +- 0.1
theory high_degree {
  param a : Dimensionless
  predict demo.v = chebyshev(high_degree_of(5), a)
}
compare too_high : m ~ high_degree
  at a = 0.9
  accept chi2 <= 4
  by gaussian_ldlt
"#,
        )],
        &MemoryStore::default(),
    );
    assert!(
        computed.diagnostics.is_empty(),
        "{:?}",
        computed.diagnostics
    );
    for name in ["high", "half", "boxed", "too_high"] {
        refused(&computed, name, RefusalReason::DomainViolation);
        assert!(detail(&computed, name).contains("exact integer degree from 0 to 64"));
    }
    let wrong = check(
        &[SourceFile::new(
            "cheb.plumb",
            "claim c: chebyshev(2, 1 m) == 1\n  by exact_rational\n",
        )],
        &MemoryStore::default(),
    );
    assert!(
        wrong.diagnostics.iter().any(|d| d.code.as_str() == "P0301"),
        "{:?}",
        wrong.diagnostics
    );
}

const SIBLING_READ: &str = r#"
role demo.survival_squared : Dimensionless
theory decay_pair {
  param k : Dimensionless in [0.5, 1]
  predict pair {
    demo.survival = decay_hat(1, k) shared decay_surrogate_error along 1
    demo.survival_squared = demo.survival^2
  }
}
measurement squared_reading : demo.survival_squared = 0.2231 +- 0.001 assuming stat.gaussian_reading
compare through_sibling : squared_reading ~ decay_pair
  at k = 0.75
  accept chi2 <= 4
  by bounded_gaussian
"#;

#[test]
fn an_arm_that_reads_a_shifted_sibling_prediction_is_blocked() {
    let report = check(
        &[SourceFile::new(
            "main.plumb",
            format!("{DOWNSTREAM}{SIBLING_READ}"),
        )],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    refused(&report, "through_sibling", RefusalReason::UnconsumedBias);
    assert!(
        detail(&report, "through_sibling").contains("decay_surrogate_error"),
        "{}",
        detail(&report, "through_sibling")
    );
}

const LDLT_AND_CONTOUR_SHIFTS: &str = r#"
measurement ldlt_on_surrogate : demo.survival = 0.472366745 +- 0.00005 assuming stat.gaussian_reading
measurement ldlt_four_sigma : demo.survival = 0.472566745 +- 0.00005 assuming stat.gaussian_reading
measurement ldlt_seven_sigma : demo.survival = 0.472716745 +- 0.00005 assuming stat.gaussian_reading
measurement ldlt_two_sigma_shared : demo.survival = 0.472466745 +- 0.00005 {
  assuming stat.gaussian_reading
  shared decay_surrogate_error along 1
}
measurement ldlt_four_sigma_shared : demo.survival = 0.472566745 +- 0.00005 {
  assuming stat.gaussian_reading
  shared decay_surrogate_error along 1
}

compare ldlt_within_error : ldlt_on_surrogate ~ decay
  at k = 0.75
  accept chi2 <= 9
  by gaussian_ldlt
compare ldlt_rescued_by_error : ldlt_four_sigma ~ decay
  at k = 0.75
  accept chi2 <= 9
  by gaussian_ldlt
compare ldlt_outside_error : ldlt_seven_sigma ~ decay
  at k = 0.75
  accept chi2 <= 9
  by gaussian_ldlt
compare ldlt_cancelled_pass : ldlt_two_sigma_shared ~ decay
  at k = 0.75
  accept chi2 <= 9
  by gaussian_ldlt
compare ldlt_cancelled_conflict : ldlt_four_sigma_shared ~ decay
  at k = 0.75
  accept chi2 <= 9
  by gaussian_ldlt

measurement limit_above_band : demo.survival {
  value 0.4725
  noise published_limit(confidence = 0.95)
}
measurement limit_in_band : demo.survival {
  value 0.4723
  noise published_limit(confidence = 0.95)
}
measurement limit_below_band : demo.survival {
  value 0.4722
  noise published_limit(confidence = 0.95)
}
measurement limit_shared_pass : demo.survival {
  value 0.4724
  shared decay_surrogate_error along 1
  noise published_limit(confidence = 0.95)
}
measurement limit_shared_conflict : demo.survival {
  value 0.4723
  shared decay_surrogate_error along 1
  noise published_limit(confidence = 0.95)
}

compare contour_limit_pass : limit_above_band ~ decay
  at k = 0.75
  by exclusion_contour
compare contour_limit_rescued : limit_in_band ~ decay
  at k = 0.75
  by exclusion_contour
compare contour_limit_conflict : limit_below_band ~ decay
  at k = 0.75
  by exclusion_contour
compare contour_limit_cancelled_pass : limit_shared_pass ~ decay
  at k = 0.75
  by exclusion_contour
compare contour_limit_cancelled_conflict : limit_shared_conflict ~ decay
  at k = 0.75
  by exclusion_contour

inference interval_around_band : demo.survival {
  noise published_interval(lower = 0.4722, upper = 0.4725, level = 0.9) assuming stat.gaussian_reading
}
inference interval_on_edge : demo.survival {
  noise published_interval(lower = 0.4724, upper = 0.4726, level = 0.9) assuming stat.gaussian_reading
}
inference interval_beyond_band : demo.survival {
  noise published_interval(lower = 0.4725, upper = 0.4727, level = 0.9) assuming stat.gaussian_reading
}
inference interval_shared : demo.survival {
  shared decay_surrogate_error along 1
  noise published_interval(lower = 0.4723, upper = 0.4724, level = 0.9) assuming stat.gaussian_reading
}

compare contour_interval_pass : interval_around_band ~ decay
  at k = 0.75
  by exclusion_contour
compare contour_interval_rescued : interval_on_edge ~ decay
  at k = 0.75
  by exclusion_contour
compare contour_interval_conflict : interval_beyond_band ~ decay
  at k = 0.75
  by exclusion_contour
compare contour_interval_cancelled : interval_shared ~ decay
  at k = 0.75
  by exclusion_contour
"#;

#[test]
fn gaussian_ldlt_and_exclusion_contour_carry_and_cancel_theory_shifts() {
    let report = check(
        &[SourceFile::new(
            "main.plumb",
            format!("{DOWNSTREAM}{LDLT_AND_CONTOUR_SHIFTS}"),
        )],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);

    for name in [
        "ldlt_within_error",
        "ldlt_cancelled_pass",
        "contour_limit_pass",
        "contour_limit_cancelled_pass",
        "contour_interval_pass",
        "contour_interval_cancelled",
    ] {
        expect(&report, name, "compared");
    }

    for name in [
        "ldlt_rescued_by_error",
        "contour_limit_rescued",
        "contour_interval_rescued",
    ] {
        assert!(
            matches!(
                &report.findings[name].disposition,
                Disposition::Evaluated {
                    outcome: Outcome::SystematicsLimited { limited_by, .. }
                } if limited_by.iter().any(|label| label.contains("decay_surrogate_error"))
            ),
            "{name}: {:?}",
            report.findings[name]
        );
    }

    for name in [
        "ldlt_outside_error",
        "ldlt_cancelled_conflict",
        "contour_limit_conflict",
        "contour_limit_cancelled_conflict",
        "contour_interval_conflict",
    ] {
        expect(&report, name, "conflict");
    }

    // Cancellation collapses the box span to a single exact chi2.
    let cancelled_measures = &report.findings["ldlt_cancelled_pass"].measures;
    assert!(
        cancelled_measures["chi2"].as_rational().is_some(),
        "{cancelled_measures:?}"
    );
    // The bounded shift is kept as a box interval, not folded into variance.
    let rescued_measures = &report.findings["ldlt_rescued_by_error"].measures;
    assert!(
        rescued_measures["chi2"].as_interval().is_some(),
        "{rescued_measures:?}"
    );

    for name in [
        "ldlt_within_error",
        "contour_limit_pass",
        "contour_interval_pass",
    ] {
        assert!(
            report.findings[name]
                .assumptions
                .assumptions
                .contains_key("numeric.decay_surrogate"),
            "{name}: {:?}",
            report.findings[name].assumptions
        );
    }
}

// The readings of LDLT_AND_CONTOUR_SHIFTS: on the surrogate, 4 and 7 sigma above it, and 2 and 4
// sigma above it with the same shift. The certified error spans 2 sigma.
const GRAPH_SHIFTS: &str = r#"
compare graph_within_error : ldlt_on_surrogate ~ decay
  at k = 0.75
  accept chi2 <= 9
  by consistency_graph
compare graph_rescued_by_error : ldlt_four_sigma ~ decay
  at k = 0.75
  accept chi2 <= 9
  by consistency_graph
compare graph_outside_error : ldlt_seven_sigma ~ decay
  at k = 0.75
  accept chi2 <= 9
  by consistency_graph
compare graph_cancelled_pass : ldlt_two_sigma_shared ~ decay
  at k = 0.75
  accept chi2 <= 9
  by consistency_graph
compare graph_cancelled_conflict : ldlt_four_sigma_shared ~ decay
  at k = 0.75
  accept chi2 <= 9
  by consistency_graph
compare graph_through_rule : log_reading ~ decay
  at k = 0.75
  accept chi2 <= 4
  by consistency_graph
compare bound_has_no_shift_term : ldlt_on_surrogate ~ decay
  at k = 0.75
  accept excess <= 10
  by gaussian_bound

-- Over k in [0.5, 1] the prediction tops out at 0.6065; the shift spans 2 sigma.
bounded wide_error: abs(delta) <= 0.02
theory decay_wide {
  param k : Dimensionless in [0.5, 1]
  predict demo.survival = decay_hat(1, k) shared wide_error along 1
}
measurement within_range : demo.survival = 0.5 +- 0.01 assuming stat.gaussian_reading
measurement four_sigma_above_range : demo.survival = 0.6465 +- 0.01 assuming stat.gaussian_reading
measurement six_sigma_above_range : demo.survival = 0.6665 +- 0.01 assuming stat.gaussian_reading
compare graph_free_pass : within_range ~ decay_wide
  accept chi2 <= 9
  by consistency_graph
compare graph_free_rescued : four_sigma_above_range ~ decay_wide
  accept chi2 <= 9
  by consistency_graph
compare graph_free_conflict : six_sigma_above_range ~ decay_wide
  accept chi2 <= 9
  by consistency_graph
"#;

#[test]
fn consistency_graph_carries_and_cancels_theory_shifts() {
    let report = check(
        &[SourceFile::new(
            "main.plumb",
            format!("{DOWNSTREAM}{SHIFTED_READINGS}{LDLT_AND_CONTOUR_SHIFTS}{GRAPH_SHIFTS}"),
        )],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);

    for name in [
        "graph_within_error",
        "graph_cancelled_pass",
        "graph_free_pass",
    ] {
        expect(&report, name, "compared");
    }
    // Without the shift chi2 = 16; the worst-case shift of 2 sigma brings it to 4, never in quadrature.
    for (name, systematic) in [
        ("graph_rescued_by_error", "decay_surrogate_error"),
        ("graph_free_rescued", "wide_error"),
    ] {
        assert!(
            matches!(
                &report.findings[name].disposition,
                Disposition::Evaluated {
                    outcome: Outcome::SystematicsLimited { limited_by, .. }
                } if limited_by.iter().any(|label| label.contains(systematic))
            ),
            "{name}: {:?}",
            report.findings[name]
        );
    }
    // The shift reaches 2 of 7 or 6 sigma; on both sides it cancels and leaves 4 sigma.
    for name in [
        "graph_outside_error",
        "graph_cancelled_conflict",
        "graph_free_conflict",
    ] {
        expect(&report, name, "conflict");
    }
    for name in ["graph_through_rule", "bound_has_no_shift_term"] {
        refused(&report, name, RefusalReason::UnconsumedBias);
        assert!(
            detail(&report, name).contains("decay_surrogate_error"),
            "{name}: {}",
            detail(&report, name)
        );
    }
    for name in ["graph_within_error", "graph_rescued_by_error"] {
        assert!(
            report.findings[name]
                .assumptions
                .assumptions
                .contains_key("numeric.decay_surrogate"),
            "{name}: {:?}",
            report.findings[name].assumptions
        );
    }
}

const UNSHIFTED_PREDICTIONS: &str = r#"
theory decay_plain {
  param k : Dimensionless in [0.5, 1]
  predict demo.survival = decay_hat(1, k)
}
compare plain_bounded : on_surrogate ~ decay_plain
  at k = 0.75
  accept chi2 <= 9
  by bounded_gaussian
compare plain_ldlt : ldlt_on_surrogate ~ decay_plain
  at k = 0.75
  accept chi2 <= 9
  by gaussian_ldlt
compare plain_graph : ldlt_on_surrogate ~ decay_plain
  at k = 0.75
  accept chi2 <= 9
  by consistency_graph
compare plain_contour : limit_above_band ~ decay_plain
  at k = 0.75
  by exclusion_contour
"#;

#[test]
fn active_biases_report_the_bounded_shifts_of_theory_predictions() {
    let report = check(
        &[SourceFile::new(
            "main.plumb",
            format!(
                "{DOWNSTREAM}{SHIFTED_READINGS}{LDLT_AND_CONTOUR_SHIFTS}{GRAPH_SHIFTS}{UNSHIFTED_PREDICTIONS}"
            ),
        )],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let shift = "decay.shared.decay_surrogate_error";
    for (name, biases) in [
        ("within_error", vec!["on_surrogate.noise", shift]),
        ("ldlt_within_error", vec!["ldlt_on_surrogate.noise", shift]),
        ("graph_within_error", vec!["ldlt_on_surrogate.noise", shift]),
        ("contour_limit_pass", vec!["limit_above_band.noise", shift]),
        (
            "contour_interval_pass",
            vec!["interval_around_band.noise", shift],
        ),
        (
            "graph_free_pass",
            vec!["within_range.noise", "decay_wide.shared.wide_error"],
        ),
        (
            "cancelled_error",
            vec![
                "same_shift.noise",
                "same_shift.shared.decay_surrogate_error",
                shift,
            ],
        ),
        (
            "ldlt_cancelled_pass",
            vec![
                "ldlt_two_sigma_shared.noise",
                "ldlt_two_sigma_shared.shared.decay_surrogate_error",
                shift,
            ],
        ),
        (
            "graph_cancelled_pass",
            vec![
                "ldlt_two_sigma_shared.noise",
                "ldlt_two_sigma_shared.shared.decay_surrogate_error",
                shift,
            ],
        ),
        (
            "contour_limit_cancelled_pass",
            vec![
                "limit_shared_pass.shared.decay_surrogate_error",
                "limit_shared_pass.noise",
                shift,
            ],
        ),
        (
            "contour_interval_cancelled",
            vec![
                "interval_shared.shared.decay_surrogate_error",
                "interval_shared.noise",
                shift,
            ],
        ),
        ("plain_bounded", vec!["on_surrogate.noise"]),
        ("plain_ldlt", vec!["ldlt_on_surrogate.noise"]),
        ("plain_graph", vec!["ldlt_on_surrogate.noise"]),
        ("plain_contour", vec!["limit_above_band.noise"]),
    ] {
        assert_eq!(
            report.findings[name].active_biases, biases,
            "{name}: {:?}",
            report.findings[name].disposition
        );
    }
    for name in [
        "plain_bounded",
        "plain_ldlt",
        "plain_graph",
        "plain_contour",
    ] {
        expect(&report, name, "compared");
    }
}

// Unit readings and unit cuts on two blocks that share p in [0, 4]. Reading 0 of `demo.first`
// allows p in [-1, 1] on the model and p in [-5/4, 5/4] with its certified shift.
const BOUNDED_PROJECTION: &str = r#"
assumption stat.unit_reading : statistical "Unit-variance Gaussian readings."
assumption numeric.first_model : numerical "The model of demo.first is within 1/4 of p."
bounded first_model_error: abs(delta) <= 0.25 assuming numeric.first_model

role demo.first : Dimensionless
role demo.second : Dimensionless
role demo.first_doubled : Dimensionless

theory first_shifted {
  param p in [0, 4]
  predict demo.first = p shared first_model_error along 1
  predict demo.second = p
}
theory both_shifted {
  param p in [0, 4]
  predict demo.first = p shared first_model_error along 1
  predict demo.second = p shared first_model_error along 1
}
theory sibling_reads_first {
  param p in [0, 4]
  predict pair {
    demo.first = p shared first_model_error along 1
    demo.first_doubled = 2 * demo.first
  }
  predict demo.second = p
}
rule double_first : (demo.first) -> demo.first_doubled = 2 * first

measurement first_at_zero : demo.first = 0 +- 1 assuming stat.unit_reading
measurement first_on_model : demo.first = 0 +- 1 {
  assuming stat.unit_reading
  shared first_model_error along 1
}
measurement doubled_at_zero : demo.first_doubled = 0 +- 2 assuming stat.unit_reading
measurement second_at_two : demo.second = 2 +- 1 assuming stat.unit_reading
measurement second_at_two_point_two : demo.second = 2.2 +- 1 assuming stat.unit_reading
measurement second_at_two_and_half : demo.second = 2.5 +- 1 assuming stat.unit_reading

-- p = 1 meets both cuts without the shift; p = 1.1 with delta = -0.2 meets them inside.
compare projection_pass : first_at_zero, second_at_two ~ first_shifted
  accept first_at_zero.chi2 <= 1
  accept second_at_two.chi2 <= 1
  by consistency_graph
-- p >= 1.2 needs the shift: only p in [1.2, 1.25] meets both cuts.
compare projection_needs_shift : first_at_zero, second_at_two_point_two ~ first_shifted
  accept first_at_zero.chi2 <= 1
  accept second_at_two_point_two.chi2 <= 1
  by consistency_graph
-- p <= 1.25 against p >= 1.5 across the full allowed shift.
compare projection_conflict : first_at_zero, second_at_two_and_half ~ first_shifted
  accept first_at_zero.chi2 <= 1
  accept second_at_two_and_half.chi2 <= 1
  by consistency_graph
-- One key is one coordinate: p + delta <= 1 against p + delta >= 1.2.
compare projection_one_key : first_at_zero, second_at_two_point_two ~ both_shifted
  accept first_at_zero.chi2 <= 1
  accept second_at_two_point_two.chi2 <= 1
  by consistency_graph
-- The same loading on the reading and the prediction cancels back to p <= 1.
compare projection_cancelled : first_on_model, second_at_two_point_two ~ first_shifted
  accept first_on_model.chi2 <= 1
  accept second_at_two_point_two.chi2 <= 1
  by consistency_graph
compare projection_through_rule : doubled_at_zero, second_at_two ~ first_shifted
  accept doubled_at_zero.chi2 <= 1
  accept second_at_two.chi2 <= 1
  by consistency_graph
compare projection_through_sibling : doubled_at_zero, second_at_two ~ sibling_reads_first
  accept doubled_at_zero.chi2 <= 1
  accept second_at_two.chi2 <= 1
  by consistency_graph
"#;

#[test]
fn bounded_projection_widens_one_block_by_the_certified_shift() {
    let report = check(
        &[SourceFile::new("main.plumb", BOUNDED_PROJECTION)],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);

    expect(&report, "projection_pass", "compared");
    assert!(
        matches!(
            &report.findings["projection_needs_shift"].disposition,
            Disposition::Evaluated {
                outcome: Outcome::SystematicsLimited { limited_by, .. }
            } if limited_by.iter().any(|label| label.contains("first_model_error"))
        ),
        "{:?}",
        report.findings["projection_needs_shift"]
    );
    for (name, core) in [
        (
            "projection_conflict",
            "first_at_zero,second_at_two_and_half",
        ),
        (
            "projection_one_key",
            "first_at_zero,second_at_two_point_two",
        ),
        (
            "projection_cancelled",
            "first_on_model,second_at_two_point_two",
        ),
    ] {
        expect(&report, name, "conflict");
        assert_eq!(
            report.findings[name].measures["conflict_core"], core,
            "{name}"
        );
    }
    for name in ["projection_through_rule", "projection_through_sibling"] {
        refused(&report, name, RefusalReason::UnconsumedBias);
        assert!(
            detail(&report, name).contains("first_model_error"),
            "{name}: {}",
            detail(&report, name)
        );
    }
    for name in ["projection_pass", "projection_needs_shift"] {
        assert!(
            report.findings[name]
                .assumptions
                .assumptions
                .contains_key("numeric.first_model"),
            "{name}: {:?}",
            report.findings[name].assumptions
        );
    }
}

// Two correlated blocks plus 63 padding rows take the validated covariance path, where each
// budget projects onto x. Without the shift the windows are x in [-1, 1] and x in [3, 5].
fn shifted_projection(limit: &str, cancel_on_reading: bool) -> Report {
    let pads = (0..63).map(|i| format!("pad{i}")).collect::<Vec<_>>();
    let readings = pads
        .iter()
        .map(|pad| format!("measurement {pad}: fixed = 0 +- 1 {{}}\n"))
        .collect::<String>();
    let reading_a = if cancel_on_reading {
        "measurement a: near = 0 +- 1 { shared near_model_error along 1 }"
    } else {
        "measurement a: near = 0 +- 1 {}"
    };
    let source = format!(
        "role fixed: Dimensionless
role near: Dimensionless
role far: Dimensionless
assumption numeric.near_model: numerical \"The model of near is within the bound of x.\"
bounded near_model_error: abs(delta) <= {limit} assuming numeric.near_model
{reading_a}
measurement b: far = 4 +- 1 {{}}
correlated calibration: a, b cov 0.5
{readings}theory model {{
  param x in [-2, 8]
  predict near = x shared near_model_error along 1
  predict far = x
  predict fixed = 0
}}
compare agreement: a, b, {} ~ model
  accept a.chi2 <= 1
  accept b.chi2 <= 1
  by consistency_graph
",
        pads.join(", ")
    );
    let report = check(
        &[SourceFile::new("main.plumb", source)],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

#[test]
fn bounded_projection_widens_the_ellipsoid_by_a_theory_shift() {
    // |x| <= 1 + 1.5 stays disjoint from [3, 5].
    let report = shifted_projection("1.5", false);
    let finding = &report.findings["agreement"];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated { outcome: Outcome::Conflict { witness, .. } }
                if witness.contains("budget projections on x are disjoint")
        ),
        "{finding:?}"
    );
    assert_eq!(finding.measures["conflict_core"], "a,b");
    assert!(
        finding
            .assumptions
            .assumptions
            .contains_key("numeric.near_model"),
        "{:?}",
        finding.assumptions
    );

    // |x| <= 1 + 2.5 meets [3, 5], so only the shift admits a common point.
    let report = shifted_projection("2.5", false);
    let finding = &report.findings["agreement"];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated { outcome: Outcome::SystematicsLimited { limited_by, .. } }
                if limited_by.iter().any(|label| label.contains("near_model_error"))
        ),
        "{finding:?}"
    );

    // Carrying the same shift on reading `a` cancels the widening and restores the disjoint projection.
    let report = shifted_projection("2.5", true);
    let finding = &report.findings["agreement"];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated { outcome: Outcome::Conflict { witness, .. } }
                if witness.contains("budget projections on x are disjoint")
        ),
        "{finding:?}"
    );
    assert_eq!(finding.measures["conflict_core"], "a,b");
}

#[test]
fn bounded_projection_example_meets_its_expectations() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let run = plumb::runner::run_check(
        &root.join("examples/cosmology/ode_surrogate/bounded_projection.plumb"),
        plumb::runner::RunOptions {
            std_root: plumb::runner::default_std_root().as_deref(),
            cache: false,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(
        run.report.diagnostics.is_empty(),
        "{:?}",
        run.report.diagnostics
    );
    assert_eq!(run.receipt.body.expectations.len(), 5);
    for (name, passed) in &run.receipt.body.expectations {
        assert!(*passed, "{name}: {:?}", run.receipt.body.findings[name]);
    }
}

#[test]
#[ignore = "certifies for minutes; the slow_examples CI job runs it on a release build"]
fn the_full_peebles_history_certifies_from_saha_equilibrium() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/slow");
    let summary = plumb::runner::validate_dir(&root).expect("examples/slow must validate");
    assert!(summary.modules >= 1);
}

const OPEN_ENDS: &str = r#"
assumption numeric.open_decay : numerical "The polynomial stays within decay_error of exp(-k t) for k above 0.5 and t below 1."
  states forall k in (0.5, 1], ode t in [0, 1) { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= decay_error
claim inner_box: forall k in [0.6, 1], 0.36 < numeric.open_decay.y(0.5, k) < 0.8
  by ode_enclosure
claim inner_box_too_tight: forall k in [0.6, 1], numeric.open_decay.y(0.5, k) > 0.8
  by ode_enclosure
claim closed_box: forall k in [0.5, 1], numeric.open_decay.y(0.5, k) > 0
  by ode_enclosure
claim open_end: numeric.open_decay.y(1, 0.75) > 0
  by ode_enclosure
"#;

#[test]
fn a_surrogate_read_respects_open_ends_of_the_certified_boxes() {
    let report = check(
        &[SourceFile::new(
            "main.plumb",
            format!("{DOWNSTREAM}{OPEN_ENDS}"),
        )],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    expect(&report, "inner_box", "conditional_result");
    expect(&report, "inner_box_too_tight", "conflict");
    for name in ["closed_box", "open_end"] {
        refused(&report, name, RefusalReason::DomainViolation);
    }
    for (name, wanted) in [
        (
            "closed_box",
            "`k` of `numeric.open_decay.y` ranges over [0.5, 1]",
        ),
        (
            "open_end",
            "read at 1, outside the certified interval [0, 1)",
        ),
    ] {
        assert!(
            format!("{:?}", report.findings[name].disposition).contains(wanted),
            "{name}: {:?}",
            report.findings[name].disposition
        );
    }
}

const NEGATIVE_ERROR: &str = r#"
assumption numeric.inverted_decay : numerical "A misstated error bound."
  states forall k in [0.5, 1], ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= -decay_error
claim inverted_reading: numeric.inverted_decay.y(1, 0.75) > 1
  by ode_enclosure
"#;

#[test]
fn a_negative_surrogate_error_bound_is_refused() {
    let report = check(
        &[SourceFile::new(
            "main.plumb",
            format!("{DOWNSTREAM}{NEGATIVE_ERROR}"),
        )],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    refused(&report, "inverted_reading", RefusalReason::Unsupported);
    assert!(
        format!("{:?}", report.findings["inverted_reading"].disposition)
            .contains("error bound of `numeric.inverted_decay.y` must be a nonnegative"),
        "{:?}",
        report.findings["inverted_reading"].disposition
    );
}
