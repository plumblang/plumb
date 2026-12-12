use plumb::check::{MemoryStore, Report, audit_with_modules, check_with_modules};
use plumb::domain::{Disposition, Finding, RefusalReason};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

fn check(text: &str) -> Report {
    let report = check_with_modules(
        &[SourceFile::new("probe.plumb", text)],
        &BTreeMap::new(),
        &MemoryStore::default(),
    );
    assert!(
        report.diagnostics.is_empty(),
        "{text}\n{:?}",
        report.diagnostics
    );
    report
}

fn blocked(f: &Finding, expected: RefusalReason, context: &str) {
    assert!(
        matches!(&f.disposition, Disposition::Blocked { reason, .. } if *reason == expected),
        "{context}: {f:?}"
    );
    assert!(!f.measures.keys().any(|key| key.starts_with("chi2")));
}

const SETUP: &str = r#"
role lab.signal: Dimensionless
def guarded(t) when t > 0 = t
def nested(t) when t < 5 = guarded(t)
"#;

fn pair(formula: &str) -> Report {
    check(&format!(
        r#"{SETUP}
def reading(x) = {formula}
measurement sample: lab.signal = reading(1) +- 1
measurement other: lab.signal = reading(3) +- 1
theory trial {{ predict lab.signal = 0 }}
theory reused {{ predict lab.signal = reading(3) }}
compare single: sample ~ trial accept chi2 <= 20 by gaussian_ldlt
compare pair: sample, other ~ trial accept chi2 <= 20 by gaussian_ldlt
compare reuse: sample ~ reused accept chi2 <= 9 by gaussian_ldlt
"#
    ))
}

#[test]
fn proportional_polynomials_and_guarded_calls_do_not_create_independent_data() {
    for formula in [
        "4*(x*x + 1)/(x*x + 1)",
        "(4*x*x - 16)/(x*x - 4)",
        "(4*x^2 + 4)/(1 + x^2)",
        "4*((x*x + 1)/(x*x + 1))",
        "(12 + 8*x*x + 16*x^4)/(4*x^4 + 2*x*x + 3)",
        "(2*x*x + 2) / ((1 + x*x) / 2)",
        "4 + (x^2 - 1)/(x + 1) - x + 1",
        "4 + (x^3 - 1)/(x^2 + x + 1) - x + 1",
        "let y = x + 1 in (4*y)/(1+x)",
        "4 + guarded(x) - x",
        "4 + nested(x) - guarded(x)",
        "let y = nested(x) in 4 + y - x",
        "4 + (guarded(x) - guarded(x))",
        "if x > 1 then 4 else 4*(x*x+1)/(x*x+1)",
        "abs((-4*x*x-4)/(1+x*x))",
        "4 + sqrt(x^2) - abs(x)",
        "4 + x^65 - x^65",
        "[4,x][0]",
        "[4,1/(x-2)][x-x]",
        "[4,4+guarded(x)-x][if x > 2 then 1 else 0]",
        "3 + len([x])",
        "3 + len([1/(x-2)])",
    ] {
        let report = pair(formula);
        let sample = &report.findings["single"];
        assert_eq!(
            sample.disposition.class_key(),
            "compared",
            "{formula}: {sample:?}"
        );
        assert_eq!(sample.measures["chi2"], "16", "{formula}");
        blocked(
            &report.findings["pair"],
            RefusalReason::UnknownDatasetDependence,
            formula,
        );
        blocked(
            &report.findings["reuse"],
            RefusalReason::CircularCalibration,
            formula,
        );
    }
}

#[test]
fn equal_results_at_two_points_do_not_prove_a_function_constant() {
    for (formula, class, chi2) in [
        ("(4 + 3*x*x)/(1 + x*x)", "conflict", "1093/50"),
        ("4 + (x-1)*(x-3)", "conflict", "32"),
        ("guarded(x)", "compared", "10"),
        ("if x > 0 then 4 else 6", "conflict", "32"),
        ("4 + sqrt(x*x) - x", "conflict", "32"),
        ("[4,x][1]", "compared", "10"),
        ("[4,x][if x > 2 then 1 else 0]", "conflict", "25"),
        ("4 + x^65 - x^65 + (x-1)*(x-3)", "conflict", "32"),
        ("(4*x*x + 4 + (x-1)*(x-3))/(1+x*x)", "conflict", "32"),
    ] {
        let report = pair(formula);
        let joint = &report.findings["pair"];
        assert_eq!(joint.disposition.class_key(), class, "{formula}: {joint:?}");
        assert_eq!(joint.measures["chi2"], chi2, "{formula}");
        let reused = &report.findings["reuse"];
        assert_eq!(
            reused.disposition.class_key(),
            "compared",
            "{formula}: {reused:?}"
        );
    }
}

#[test]
fn inherited_readings_must_be_independent_of_every_argument() {
    for (formula, joint_score) in [
        ("(-3*guarded(x)*y - 6)/(2*y*x + 4)", None),
        ("(x*y + x)/(1 + y)", Some("10")),
        ("(x*y + y)/(1 + x)", Some("20")),
        ("x + 1 - y", Some("0")),
    ] {
        let report = check(&format!(
            r#"
role lab.signal: Dimensionless
theory provider {{
    def guarded(t) when t > 0 = t
    def reading(x, y) when y > 0 = {formula}
}}
theory child extends provider {{}}
measurement sample: lab.signal = child.reading(1, 2) +- 1
measurement other: lab.signal = provider.reading(3, 4) +- 1
theory trial {{ predict lab.signal = 0 }}
theory reused {{ predict lab.signal = provider.reading(3, 4) }}
compare single: sample ~ trial accept chi2 <= 20 by gaussian_ldlt
compare pair: sample, other ~ trial accept chi2 <= 20 by gaussian_ldlt
compare reuse: sample ~ reused accept chi2 <= 9 by gaussian_ldlt
"#
        ));
        let joint = &report.findings["pair"];
        let reused = &report.findings["reuse"];
        if let Some(score) = joint_score {
            assert_eq!(
                joint.disposition.class_key(),
                "compared",
                "{formula}: {joint:?}"
            );
            assert_eq!(joint.measures["chi2"], score, "{formula}");
            assert_eq!(
                reused.disposition.class_key(),
                "compared",
                "{formula}: {reused:?}"
            );
        } else {
            assert_eq!(report.findings["single"].measures["chi2"], "9/4");
            blocked(joint, RefusalReason::UnknownDatasetDependence, formula);
            blocked(reused, RefusalReason::CircularCalibration, formula);
        }
    }
}

#[test]
fn aliasing_a_constant_function_across_the_referee_boundary_preserves_its_origin() {
    for (formula, fixed) in [
        ("4*(x*x + 1)/(x*x + 1)", true),
        ("4 + guarded(x) - x", true),
        ("(4 + 3*x*x)/(1+x*x)", false),
    ] {
        let library = BTreeMap::from([(
            "referee".into(),
            SourceFile::with_id(
                FileId(1),
                "referee.plumb",
                format!(
                    "{SETUP}\ndef reading(x) = {formula}
measurement sample: lab.signal = reading(1) +- 1
scope frozen {{ check result: sample accept chi2 <= 9 }}"
                ),
            ),
        )]);
        let report = audit_with_modules(
            &[SourceFile::new(
                "candidate.plumb",
                "import referee (reading as calibration)
theory trial { predict lab.signal = calibration(3) }",
            )],
            &library,
            &MemoryStore::default(),
            "trial",
            "frozen",
            None,
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let f = &report.findings["frozen::result"];
        if fixed {
            blocked(f, RefusalReason::CircularCalibration, formula);
        } else {
            assert_eq!(f.disposition.class_key(), "compared", "{f:?}");
            assert_eq!(f.measures["chi2"], "4/25");
        }
    }
}

#[test]
fn cancellation_preserves_guard_failures_and_original_domains() {
    let report = check(
        r#"
role lab.signal: Dimensionless
def guarded(t) when t > 0 = t
def copy(x) = 4 + guarded(x) - x
def hole(x) = (4*x*x - 4)/(x*x-1)
def projection(x) = [4, guarded(x)][0]
claim inside: copy(1) == 4 by exact_rational
claim invalid: copy(0) == 4 by exact_rational
claim bad_array: projection(0) == 4 by exact_rational
claim crosses: forall x in [-1, 1], copy(x) == 4 by exact_symbolic
claim pole: hole(1) == 4 by exact_rational
claim interval_pole: forall x in [0,2], hole(x) == 4 by exact_symbolic
claim conflict_test: copy(1) == 3 by exact_rational
measurement raw: lab.signal = 1 +- 1
theory invalid_trial { predict lab.signal = copy(0) }
compare guard_result: raw ~ invalid_trial accept chi2 <= 9 by gaussian_ldlt
theory hole_trial { predict lab.signal = hole(1) }
compare hole_result: raw ~ hole_trial accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    for name in ["invalid", "bad_array", "guard_result", "hole_result"] {
        blocked(&report.findings[name], RefusalReason::DomainViolation, name);
    }
    for name in ["pole", "interval_pole", "crosses"] {
        assert_eq!(
            report.findings[name].disposition.class_key(),
            "unresolved",
            "{name}"
        );
    }
    assert_eq!(
        report.findings["inside"].disposition.class_key(),
        "conditional_result"
    );
    assert_eq!(
        report.findings["conflict_test"].disposition.class_key(),
        "conflict"
    );
}

#[test]
fn the_same_inherited_function_can_be_constant_on_only_one_receiver() {
    for (first, second) in [("constant", "varying"), ("varying", "constant")] {
        let report = check(&format!(
            r#"
role lab.signal: Dimensionless
theory source {{
    def gain(x) = x
    def reading(x) = 4 + x - gain(x)
}}
theory constant extends source {{}}
theory varying extends source {{ override def gain(x) = 2*x }}
measurement a: lab.signal = {first}.reading(1) +- 1
measurement b: lab.signal = {first}.reading(3) +- 1
measurement c: lab.signal = {second}.reading(1) +- 1
measurement d: lab.signal = {second}.reading(3) +- 1
theory trial {{ predict lab.signal = 0 }}
compare control: a ~ trial accept chi2 <= 16 by gaussian_ldlt
compare earlier: a, b ~ trial accept chi2 <= 9 by gaussian_ldlt
compare later: c, d ~ trial accept chi2 <= 9 by gaussian_ldlt
"#
        ));
        let (fixed, independent) = if first == "constant" {
            ("earlier", "later")
        } else {
            ("later", "earlier")
        };
        blocked(
            &report.findings[fixed],
            RefusalReason::UnknownDatasetDependence,
            fixed,
        );
        let control = &report.findings["control"];
        assert_eq!(control.disposition.class_key(), "compared", "{control:?}");
        assert_eq!(
            control.measures["chi2"],
            if first == "constant" { "16" } else { "9" }
        );
        let f = &report.findings[independent];
        assert_eq!(f.disposition.class_key(), "conflict", "{f:?}");
        assert_eq!(f.measures["chi2"], "10");
    }
}

#[test]
fn unmatched_wrappers_still_expose_inherited_readings_on_their_actual_receiver() {
    let source = r#"
role lab.signal: Dimensionless
theory source {
    def gain(x) = x
    def reading(x) = (4*x*x + 4)/(1+x*x) + x - gain(x)
}
theory sensor extends source {}
theory copy extends source {}
theory varied extends source { override def gain(x) = 2*x }
measurement sample: lab.signal = sensor.reading(1) +- 1
measurement other: lab.signal = 1 +- 1
prediction reference: lab.signal = sensor.reading(2) +- 1 {
    derived from benchmark.response_at_setting
}
def relay(x) = x + copy.reading(x)
theory reused {
    def wrapped(x) = relay(x) - x
    predict lab.signal = wrapped(3)
}
theory changed { predict lab.signal = varied.reading(3) }
compare reuse: sample ~ reused accept chi2 <= 9 by gaussian_ldlt
compare reversed: reference ~ sample accept chi2 <= 9 by gaussian_ldlt
compare projection: other ~ reused accept chi2 <= 9 by gaussian_ldlt
compare pass: other ~ changed accept chi2 <= 9 by gaussian_ldlt
compare conflict_test: sample ~ changed accept chi2 <= 8 by gaussian_ldlt
"#;
    let prepared = plumb::check::prepare(
        &[SourceFile::new("probe.plumb", source)],
        &BTreeMap::new(),
        &MemoryStore::default(),
        None,
    )
    .unwrap();
    let report = plumb::check::check_with_lean_evidence(&prepared, &Default::default(), None);
    let findings = &report.findings;
    for name in ["reuse", "reversed"] {
        blocked(&findings[name], RefusalReason::CircularCalibration, source);
    }
    blocked(
        &findings["projection"],
        RefusalReason::UnspecifiedUncertainty,
        source,
    );
    assert_eq!(findings["pass"].disposition.class_key(), "compared");
    assert_eq!(findings["pass"].measures["chi2"], "0");
    assert_eq!(
        findings["conflict_test"].disposition.class_key(),
        "conflict"
    );
    assert_eq!(findings["conflict_test"].measures["chi2"], "9");

    let proof = |receiver: Option<&str>, name: &str| {
        prepared.program.argument_independence[&(receiver.map(str::to_owned), name.to_owned())]
            .get()
            .copied()
    };
    assert_eq!(proof(Some("copy"), "reading"), Some(true));
    // The change to gain already distinguishes this receiver's origin.
    assert_eq!(proof(Some("varied"), "reading"), None);
    assert_eq!(proof(Some("reused"), "wrapped"), None);
    assert_eq!(proof(None, "relay"), None);
}
