use super::*;
use plumb::check::check_with_modules;
use plumb::syntax::span::FileId;
use std::collections::BTreeMap;

#[test]
fn repeated_states_have_zero_difference_without_shrinking_the_state_enclosure() {
    let result = report(
        r#"
assumption numeric.fixed: numerical "A constant length."
  states ode t in [0 s, 1 s] { x' = 0 m/s from 1 m approx 1 m }
    residual <= 1e-8 m/s, error <= 1e-6 m
claim proof discharges numeric.fixed by ode_residual
claim direct: numeric.fixed.x(0.5 s) == numeric.fixed.x(0.5 s) by ode_enclosure
claim converted: numeric.fixed.x(0.5 s) == numeric.fixed.x(500 ms) by ode_enclosure
claim exact: numeric.fixed.x(0.5 s) - numeric.fixed.x(0.5 s) == 0 m by ode_enclosure
claim tight: abs(numeric.fixed.x(0.5 s) - numeric.fixed.x(500 ms)) < 1e-12 m by ode_enclosure
claim false_eq: numeric.fixed.x(0.5 s) - numeric.fixed.x(0.5 s) == 1 m by ode_enclosure
claim strict: numeric.fixed.x(0.5 s) < numeric.fixed.x(500 ms) by ode_enclosure
claim point: numeric.fixed.x(0.5 s) < 1.1 m by ode_enclosure
claim differentiated: forall t in [0 s,1 s], deriv(t,numeric.fixed.x(t)) == 0 m/s by ode_enclosure
claim alias: forall t in [0 s,1 s],
  (let a = numeric.fixed.x(t) - numeric.fixed.x(t) in deriv(t,a)) == 0 m/s by ode_enclosure
"#,
    );
    expect(&result, "proof", "conditional_result");
    for name in ["direct", "converted", "exact", "tight"] {
        expect(&result, name, "conditional_result");
        let finding = &result.findings[name];
        let proof = finding.assumptions.assumptions["numeric.fixed"]
            .discharged_by
            .as_ref()
            .unwrap();
        assert_eq!(proof.claim, "proof");
        assert_eq!(proof.checker, "ode_residual");
        assert!(finding.measures.contains_key("read.0"));
        assert!(!finding.measures.contains_key("read.1"));
    }
    expect(&result, "false_eq", "conflict");
    expect(&result, "strict", "conflict");
    for name in ["direct", "converted", "strict"] {
        let measures = &result.findings[name].measures;
        assert!(!measures.contains_key("value"));
        let difference = measures["difference"].as_interval().unwrap();
        assert_eq!((difference.lo.as_str(), difference.hi.as_str()), ("0", "0"));
    }
    for name in ["exact", "tight", "false_eq"] {
        let value = result.findings[name].measures["value"]
            .as_interval()
            .unwrap();
        assert_eq!((value.lo.as_str(), value.hi.as_str()), ("0", "0"));
    }
    let value = result.findings["point"].measures["value"]
        .as_interval()
        .unwrap();
    assert_eq!(value.lo, "999999/1000000");
    assert_eq!(value.hi, "1000001/1000000");
    for name in ["differentiated", "alias"] {
        refused(&result, name, RefusalReason::Unsupported);
    }
}

#[test]
fn braking_reads_match_exact_time_and_acceleration_on_each_certified_piece() {
    let result = report(
        r#"
assumption numeric.braking: numerical "Constant acceleration."
  states forall a in [-2 m/s^2, 0 m/s^2],
    ode t in [0 s, 2 s] { x' = v from 50 cm, v' = a from 200 cm/s }
    on [0 s, 500 ms] {
        v approx 2 m/s + a*t residual <= 1e-8 m/s^2, error <= 1e-7 m/s,
        x approx 0.5 m + (2 m/s)*t + a*t^2/2 residual <= 1e-8 m/s, error <= 1e-6 m
    }
    on [0.5 s, 2000 ms] {
        x approx 50 cm + (200 cm/s)*t + a*t^2/2 residual <= 1e-8 m/s, error <= 2e-6 m,
        v approx 200 cm/s + a*t residual <= 1e-8 m/s^2, error <= 2e-7 m/s
    }
claim proof discharges numeric.braking by ode_residual
claim repeat: numeric.braking.x(1.5 s,-1 m/s^2) - numeric.braking.x(1500 ms,-100 cm/s^2) == 0 m by ode_enclosure
claim across: forall t in [0 s,2 s], forall a in [-2 m/s^2,0 m/s^2],
  numeric.braking.x(t,a) == numeric.braking.x(t,a) by ode_enclosure
claim knot: numeric.braking.v(500 ms,-100 cm/s^2) == numeric.braking.v(0.5 s,-1 m/s^2) by ode_enclosure
claim later: numeric.braking.x(500 ms,-1 m/s^2) == numeric.braking.x(0.50001 s,-1 m/s^2) by ode_enclosure
claim late: numeric.braking.x(2001 ms,0) == numeric.braking.x(2.001 s,0) by ode_enclosure
claim accelerate: numeric.braking.x(1 s,1 cm/s^2) - numeric.braking.x(1 s,1 cm/s^2) == 0 m by ode_enclosure
"#,
    );
    for name in ["proof", "repeat", "across", "knot"] {
        expect(&result, name, "conditional_result");
    }
    let proof = &result.findings["proof"].measures;
    for key in ["residual.x.hi", "residual.v.hi", "error.x.hi", "error.v.hi"] {
        assert_eq!(proof[key], "0");
    }
    let across = &result.findings["across"].measures;
    assert!(across.contains_key("read.1") && !across.contains_key("read.2"));
    assert!(
        result.findings["knot"].measures["read.0"]
            .as_str()
            .unwrap()
            .ends_with("within 1e-7 m/s")
    );
    expect(&result, "later", "conflict");
    assert!(result.findings["later"].measures.contains_key("read.1"));
    for name in ["late", "accelerate"] {
        refused(&result, name, RefusalReason::DomainViolation);
    }
}

#[test]
fn equal_boxes_and_shadowed_names_do_not_identify_arguments_or_components() {
    let result = report(
        r#"
def q = 0.25
def fixed = q
def echo(x) = x
assumption numeric.track: numerical "Two parallel lines one unit apart."
  states forall p in [0,1], ode t in [0,1] { x' = 1 from p approx t+p, y' = 1 from 1+p approx t+p+1 }
    residual <= 1e-8, error <= 1e-6
claim proof discharges numeric.track by ode_residual
claim same: forall q in [0,1], numeric.track.x(q,0) == numeric.track.x(echo(q),0) by ode_enclosure
claim parameter: numeric.track.x(1,0) == numeric.track.x(1,1) by ode_enclosure
claim component: numeric.track.x(1,0) - numeric.track.y(1,0) == 0 by ode_enclosure
claim independent: forall a in [0,1], forall b in [0,1], numeric.track.x(a,0) == numeric.track.x(b,0) by ode_enclosure
claim reflected: forall q in [0,1], numeric.track.x(q,0) - numeric.track.x(1-q,0) == 0 by ode_enclosure
claim shadow: forall q in [0.8,1], numeric.track.x(q,0) == numeric.track.x(fixed,0) by ode_enclosure
claim scoped: numeric.track.x((let t = 0 in t),0) == numeric.track.x((let t = 1 in t),0) by ode_enclosure
claim same_value: abs(numeric.track.x(1,0) - numeric.track.x(0,1)) < 3e-6 by ode_enclosure
claim near: abs(numeric.track.x(1/3,0) - numeric.track.x(1/3+1e-80,0)) < 3e-6 by ode_enclosure
"#,
    );
    expect(&result, "proof", "conditional_result");
    expect(&result, "same", "conditional_result");
    for name in [
        "parameter",
        "component",
        "independent",
        "reflected",
        "shadow",
        "scoped",
    ] {
        expect(&result, name, "conflict");
        assert!(result.findings[name].measures.contains_key("read.1"));
    }
    for name in ["same_value", "near"] {
        expect(&result, name, "conditional_result");
        let measures = &result.findings[name].measures;
        assert!(measures.contains_key("read.1"));
        assert_ne!(measures["value"].as_interval().unwrap().hi, "0");
    }
}

#[test]
fn imported_premises_keep_distinct_solutions_through_aliases() {
    let library = |id, name, x| {
        SourceFile::with_id(
            FileId(id),
            name,
            format!(
                r#"
assumption numeric.track: numerical "A constant solution."
  states ode t in [0,1] {{ x' = 0 from {x} approx {x} }} residual <= 0.0001, error <= 0.001
claim proof discharges numeric.track by ode_residual
"#
            ),
        )
    };
    let result = check_with_modules(
        &[SourceFile::new(
            "main.plumb",
            r#"
import first (numeric.track as a, proof as verify_a)
import second (numeric.track as b, proof as verify_b)
claim same: a.x(1) == a.x(1) by ode_enclosure
claim different: a.x(0.5) - b.x(0.5) == 0 by ode_enclosure
"#,
        )],
        &BTreeMap::from([
            ("first".into(), library(1, "first.plumb", 1)),
            ("second".into(), library(2, "second.plumb", 2)),
        ]),
        &MemoryStore::default(),
    );
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    expect(&result, "same", "conditional_result");
    expect(&result, "different", "conflict");
    let finding = &result.findings["different"];
    assert!(finding.measures.contains_key("read.1"));
    for (name, proof) in [("a", "verify_a"), ("b", "verify_b")] {
        assert_eq!(
            finding.assumptions.assumptions[name]
                .discharged_by
                .as_ref()
                .unwrap()
                .claim,
            proof
        );
    }
}

#[test]
fn repeated_reads_require_defined_arguments_surrogates_and_surrounding_expressions() {
    let result = report(
        r#"
def checked(t) when t > 0 = t
assumption numeric.track: numerical "A guarded expression."
  states ode t in [0,1] { y' = 1 from 0 approx checked(t) } residual <= 0.01, error <= 0.1
assumption numeric.pole: numerical "A proposed surrogate with a pole."
  states ode t in [0,1] { y' = 0 from 0 approx 1/(t-0.5) } residual <= 0.01, error <= 0.1
claim inside: numeric.track.y(1) == numeric.track.y(1) by ode_enclosure
claim guard: numeric.track.y(0) == numeric.track.y(0) by ode_enclosure
claim crossing: forall q in [0,1], numeric.track.y(q) - numeric.track.y(q) == 0 by ode_enclosure
claim pole: numeric.pole.y(0.5) == numeric.pole.y(0.5) by ode_enclosure
claim argument: numeric.track.y(1) == numeric.track.y(1+checked(0)) by ode_enclosure
claim undefined: numeric.track.y(1/0) == numeric.track.y(1/0) by ode_enclosure
claim reciprocal: 1 / (numeric.track.y(1) - numeric.track.y(1)) == 1 by ode_enclosure
claim cut: numeric.track.y(1) == numeric.track.y(1) accept 0 > 1 by ode_enclosure
"#,
    );
    expect(&result, "inside", "conditional_result");
    assert!(
        result.findings["inside"].assumptions.assumptions["numeric.track"]
            .discharged_by
            .is_none()
    );
    for name in ["guard", "pole", "argument", "reciprocal"] {
        refused(&result, name, RefusalReason::DomainViolation);
    }
    too_loose(&result, "crossing");
    refused(&result, "undefined", RefusalReason::Unsupported);
    expect(&result, "cut", "conflict");
    assert!(detail(&result, "cut").contains("accept clause"));
    dimension_error(
        &format!(
            "{FLIGHT}claim bad: numeric.flight.y(1 kg,0) == numeric.flight.y(1 kg,0) by ode_enclosure"
        ),
        "argument 1",
    );
}

#[test]
fn repeated_reads_still_depend_on_the_complete_residual_and_error_proof() {
    let result = report(
        r#"
assumption numeric.bad: numerical "The residual is one."
  states ode t in [0,1] { y' = 0 from 0 approx t } residual <= 0.9, error <= 1.1
claim faulty discharges numeric.bad by ode_residual
claim cannot_use: numeric.bad.y(1) == numeric.bad.y(1) by ode_enclosure
assumption numeric.loose: numerical "The error reaches one."
  states ode t in [0,1] { y' = 0 from 0 approx t } residual <= 1, error <= 0.5
claim loose discharges numeric.loose by ode_residual
claim still_blocked: numeric.loose.y(1) - numeric.loose.y(1) == 0 by ode_enclosure
"#,
    );
    expect(&result, "faulty", "conflict");
    too_loose(&result, "loose");
    for (name, proof) in [("cannot_use", "faulty"), ("still_blocked", "loose")] {
        refused(&result, name, RefusalReason::BlockedByUpstream);
        assert!(detail(&result, name).contains(proof));
    }
}

#[test]
fn the_work_limit_charges_both_surrogate_evaluations() {
    let result = report(
        r#"
def term(x) = x
def costly(t) = sum(i in range(0,2050), term(t)*0)
assumption numeric.heavy: numerical "A costly representation of zero."
  states ode t in [0,1] { y' = 0 from 0 approx costly(t) } residual <= 1, error <= 1
claim proof discharges numeric.heavy by ode_residual
claim once: numeric.heavy.y(1) < 2 by ode_enclosure
claim both: numeric.heavy.y(1) == numeric.heavy.y(1) by ode_enclosure
claim difference: numeric.heavy.y(1) - numeric.heavy.y(1) == 0 by ode_enclosure
"#,
    );
    expect(&result, "proof", "conditional_result");
    expect(&result, "once", "conditional_result");
    for name in ["both", "difference"] {
        work_limit(&result, name);
        assert!(detail(&result, name).contains("4096 definition calls"));
    }
}

#[test]
fn an_unknown_error_cannot_witness_a_failure_of_the_actual_solution() {
    let result = report(
        r#"
assumption numeric.level: numerical "A stationary state."
  states ode t in [0,1] { y' = 0 from 1 approx 1 }
    residual <= 1e-8, error <= 1e-6
claim proof discharges numeric.level by ode_residual
claim below: numeric.level.y(0) > 0.99999 by ode_enclosure
claim above: numeric.level.y(0) > 1.00001 by ode_enclosure
claim touches: numeric.level.y(0) >= 1 by ode_enclosure
claim two_times: numeric.level.y(0) == numeric.level.y(1) by ode_enclosure
claim physical: forall q in [0,1], numeric.level.y(q) >= q+0.5 by ode_enclosure
"#,
    );
    for id in ["proof", "below"] {
        expect(&result, id, "conditional_result");
    }
    for id in ["touches", "two_times"] {
        too_loose(&result, id);
        assert!(
            !result.findings[id]
                .measures
                .keys()
                .any(|k| k.starts_with("counterexample."))
        );
    }
    for id in ["above", "physical"] {
        expect(&result, id, "conflict");
        assert!(
            !result.findings[id]
                .measures
                .keys()
                .any(|k| k.starts_with("counterexample.@"))
        );
    }
    let lower = &result.findings["physical"].measures["counterexample.q"]
        .as_interval()
        .unwrap()
        .lo;
    assert!(q_from_str(lower).unwrap() > q_from_str("0.500001").unwrap());
}

#[test]
fn equivalent_clock_arguments_share_a_state_after_domain_checks() {
    let result = report(
        r#"
assumption numeric.clock: numerical "A unit clock."
  states forall p in [0,1], ode t in [0,1] { y' = 1 from p approx t+p }
    residual <= 1e-8, error <= 1e-6
claim proof discharges numeric.clock by ode_residual
claim neutral: forall q in [0.5,0.50000001], numeric.clock.y(q,0) == numeric.clock.y(q+0,0) by ode_enclosure
claim scaled: forall q in [0.25,0.75], numeric.clock.y(q,0) == numeric.clock.y(2*q/2,0) by ode_enclosure
claim product: forall q in [0,1], numeric.clock.y(q,0) == numeric.clock.y(1*q,0) by ode_enclosure
claim point: forall q in [0.5,0.5], numeric.clock.y(q,q) == numeric.clock.y(1/2,1/2) by ode_enclosure
claim later: forall q in [0.5,0.50000001], numeric.clock.y(q,0) == numeric.clock.y(q+0.001,0) by ode_enclosure
claim pole: forall q in [0,0.5], numeric.clock.y(q,0) == numeric.clock.y(q*q/q,0) by ode_enclosure
table grid(x, y)
  | lo => 0, 0
  | hi => 1, 1
def uncertain_time = interp_monotone(grid, "x", "y", 1/2)
claim uncertain: numeric.clock.y(uncertain_time,0) == numeric.clock.y(uncertain_time,0) by ode_enclosure
"#,
    );
    expect(&result, "proof", "conditional_result");
    for id in ["neutral", "scaled", "product", "point"] {
        expect(&result, id, "conditional_result");
        assert!(!result.findings[id].measures.contains_key("read.1"));
    }
    expect(&result, "later", "conflict");
    refused(&result, "pole", RefusalReason::Unsupported);
    too_loose(&result, "uncertain");
    assert!(result.findings["uncertain"].measures.contains_key("read.1"));
}
