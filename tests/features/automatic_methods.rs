use crate::cli;
use plumb::check::{MemoryStore, Report, check};
use plumb::domain::{Disposition, EvidenceMethod, Outcome, RefusalReason};
use plumb::syntax::{diag::Code, span::SourceFile};
use std::fs;

fn run(source: &str) -> Report {
    check(
        &[SourceFile::new("main.plumb", source)],
        &MemoryStore::default(),
    )
}

fn equivalent(explicit: &str) -> Report {
    let source = explicit
        .replace(" by exact_rational", "")
        .replace(" by gaussian_ldlt", "");
    assert_ne!(source, explicit);
    let implicit = run(&source);
    assert!(
        implicit.diagnostics.is_empty(),
        "{:?}",
        implicit.diagnostics
    );
    assert_eq!(implicit, run(explicit));
    implicit
}

fn needs_method(source: &str, hint: &str) {
    let report = run(source);
    assert!(report.findings.is_empty(), "{source}\n{report:?}");
    let diag = report
        .diagnostics
        .iter()
        .find(|d| d.code == Code::MissingClause)
        .unwrap_or_else(|| panic!("{source}\n{:?}", report.diagnostics));
    assert!(diag.message.contains("explicit `by`"), "{source}\n{diag:?}");
    assert!(
        diag.help.iter().any(|h| h.contains(hint)),
        "{source}\n{diag:?}"
    );
}

#[test]
fn arithmetic_uses_the_same_exact_proof_discharge_conflict_and_unresolved_result() {
    let report = equivalent(
        r#"
assumption math.sum: MathematicalPremise "Two halves add to one." states 1/2 + 1/2 == 1
claim prove_sum discharges math.sum by exact_rational
def squared(x: m) = x^2
def radius: m = 3 m
def shift(x) = let offset = max(x, 4) in offset - 2
claim nested: min(shift(3), 9) == 2 and abs(-3) == 3 and mod(7, 3) == 1 and 2^-3 == 1/8 by exact_rational
claim area: squared(radius) == 9 m^2 and 0 m < 1 km <= 1000 m assuming math.sum by exact_rational
claim decimal: 0.1 + 0.2 == 3e-1 by exact_rational
claim wrong: 1/3 + 1/3 == 3 expect conflict by exact_rational
claim undefined: 1/0 == 1 by exact_rational
"#,
    );
    for id in ["area", "prove_sum", "decimal", "nested"] {
        let f = &report.findings[id];
        assert_eq!(f.checker_id.as_deref(), Some("exact_rational"));
        assert!(matches!(
            f.disposition,
            Disposition::Evaluated {
                outcome: Outcome::ConditionalResult {
                    method: EvidenceMethod::ReviewedAnalytic,
                    ..
                }
            }
        ));
    }
    let proof = report.findings["area"].assumptions.assumptions["math.sum"]
        .discharged_by
        .as_ref()
        .unwrap();
    assert_eq!(proof.checker, "exact_rational");
    assert_eq!(proof.claim, "prove_sum");
    assert!(proof.axioms.is_empty() && proof.theorem.is_none());
    assert_eq!(report.findings["wrong"].disposition.class_key(), "conflict");
    assert_eq!(
        report.findings["undefined"].disposition.class_key(),
        "unresolved"
    );
}

const POINT: &str = r#"
role demo.length: m
assumption stat.normal: StatisticalModel "Gaussian measurement error."
measurement reading: demo.length = 5 +- 1 m assuming stat.normal
theory fixed {
  param length: m
  predict demo.length = length
}
"#;

#[test]
fn fixed_gaussian_keeps_the_budget_ledger_and_covariance_refusals() {
    let report = equivalent(&format!(
        "{POINT}\n{}",
        r#"
def cut = 2/2
compare inclusive: reading ~ fixed at length = 6 m accept chi2 <= cut expect compared by gaussian_ldlt
compare strict: reading ~ fixed at length = 6 m accept cut > chi2 expect conflict by gaussian_ldlt
compare magnitude: reading ~ fixed.demo.length at length = 6 m accept abs(pull) <= 1 by gaussian_ldlt
compare strict_pull: reading ~ fixed at length = 6 m accept 1 > abs(pull) by gaussian_ldlt
measurement singular: demo.length { value 6 m noise gaussian(sigma = 0 m) }
compare invalid: singular ~ fixed at length = 6 m accept chi2 <= 9 by gaussian_ldlt
def published: m = 5 m
measurement measured: demo.length { value published noise gaussian(sigma = 1 m) }
compare reused: measured ~ fixed at length = published accept chi2 <= 1 by gaussian_ldlt
"#
    ));
    for id in [
        "inclusive",
        "strict",
        "magnitude",
        "strict_pull",
        "invalid",
        "reused",
    ] {
        assert_eq!(
            report.findings[id].checker_id.as_deref(),
            Some("gaussian_ldlt")
        );
    }
    let pass = &report.findings["inclusive"];
    assert_eq!(pass.disposition.class_key(), "compared");
    assert_eq!(pass.measures["chi2"], "1");
    assert!(pass.assumptions.contains("stat.normal"));
    assert_eq!(
        report.findings["magnitude"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        report.findings["strict_pull"].disposition.class_key(),
        "conflict"
    );
    assert_eq!(
        report.findings["strict"].disposition.class_key(),
        "conflict"
    );
    assert!(matches!(
        report.findings["invalid"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::NonPositiveDefiniteCovariance,
            ..
        }
    ));
    assert!(matches!(
        report.findings["reused"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::CircularCalibration,
            ..
        }
    ));
    assert!(!report.findings["reused"].measures.contains_key("chi2"));
}

#[test]
fn omitted_methods_cannot_override_the_type_or_dependency_checks() {
    for (source, code) in [
        ("claim wrong_unit: 1 m == 1 s", Code::DimensionMismatch),
        (
            "def x = y\ndef y = x\nclaim cycle: x == 0",
            Code::DependencyCycle,
        ),
    ] {
        let report = run(source);
        assert!(report.findings.is_empty());
        assert!(
            report.diagnostics.iter().any(|d| d.code == code),
            "{report:?}"
        );
    }
}

#[test]
fn no_search_for_a_checker_or_shortcut_around_external_evidence() {
    for source in [
        "claim radical: sqrt(4) == 2",
        "claim real: 2^(1/2) < 2",
        "claim expression: pi > 3",
        "claim angle: 1 rad < 1 arcsec",
        "claim bound: forall x in [0, 1], x^2 <= 1",
        "def hidden(x) = exp(x)\ndef also_hidden = hidden(0)\nclaim test: also_hidden == 1 expect conditional_result",
        "assumption math.real: MathematicalPremise states sqrt(2) < 2\nclaim proof discharges math.real",
    ] {
        needs_method(source, "by interval_enclosure");
    }
    needs_method(
        "claim counter: exists x in [0, 1], x == 0 witness x = 0",
        "by exact_witness",
    );
    let explicit = run(r#"
claim analytic: 1 == 1 by exact_symbolic
claim enclosed: sqrt(4) == 2 by interval_enclosure
assumption math.fact: MathematicalPremise states 1 == 1
claim external discharges math.fact by lean "missing.lean"
claim reader: 1 == 1 assuming math.fact
"#);
    assert!(
        explicit.diagnostics.is_empty(),
        "{:?}",
        explicit.diagnostics
    );
    for (id, method) in [
        ("analytic", "exact_symbolic"),
        ("enclosed", "interval_enclosure"),
        ("external", "lean"),
    ] {
        assert_eq!(explicit.findings[id].checker_id.as_deref(), Some(method));
    }
    assert_eq!(
        explicit.findings["external"].disposition.class_key(),
        "blocked"
    );
    assert!(
        explicit.findings["reader"].assumptions.assumptions["math.fact"]
            .discharged_by
            .is_none()
    );
    assert_ne!(
        run("claim a: 1 == 1").ir_sha256,
        run("claim a: 1 == 1 by exact_symbolic").ir_sha256
    );
    for method in ["auto", "lean", "gaussian_ldlt", "exact_rational \"other\""] {
        let rejected = run(&format!("claim test: 1 == 1 by {method}"));
        assert!(rejected.findings.is_empty());
        assert!(
            rejected
                .diagnostics
                .iter()
                .any(|d| d.code == Code::MethodGoalMismatch),
            "{method}: {rejected:?}"
        );
    }
}

#[test]
fn gaussian_selection_requires_one_known_noise_model_and_a_fixed_test() {
    let graph =
        format!("{POINT}\ncompare test: reading ~ fixed at length = 5 m accept reading.chi2 <= 9");
    needs_method(&graph, "by consistency_graph");
    assert_eq!(run(&graph).diagnostics.len(), 1);
    assert!(
        run(&format!("{graph} by consistency_graph"))
            .diagnostics
            .is_empty()
    );
    for (tail, hint) in [
        (
            "compare test: reading ~ fixed at length = 5 m",
            "accept chi2",
        ),
        (
            "compare test: reading ~ fixed accept chi2 <= 9",
            "by consistency_graph",
        ),
        (
            "compare test: reading ~ fixed at length in [4, 6] m accept chi2 <= 9",
            "by consistency_graph",
        ),
        (
            "compare test: reading ~ fixed witness length = 5 m accept chi2 <= 9",
            "by consistency_graph",
        ),
        (
            "compare test: reading, reading ~ fixed at length = 5 m accept chi2 <= 9",
            "by consistency_graph",
        ),
        (
            "compare test: reading ~ fixed at length = 5 m accept chi2 <= 1, chi2 <= 2",
            "accept chi2",
        ),
        (
            "def chi2 = 9\ncompare test: reading ~ fixed at length = 5 m accept chi2 <= chi2",
            "accept chi2",
        ),
        (
            "compare test: reading ~ reading accept chi2 <= 9",
            "by gaussian_ldlt",
        ),
        (
            "inference inferred: demo.length = 5 +- 1 m\ncompare test: inferred ~ fixed at length = 5 m accept chi2 <= 9",
            "inferences",
        ),
        (
            "theory coordinate { predict demo.length(x) = x }\ncompare test: reading ~ coordinate accept chi2 <= 9",
            "coordinate-dependent",
        ),
        (
            "bounded error: 0.1 m\ntheory shifted { predict demo.length = 5 m shared error along 1 }\ncompare test: reading ~ shifted accept chi2 <= 9",
            "by bounded_gaussian",
        ),
    ] {
        needs_method(&format!("{POINT}\n{tail}"), hint);
    }
    for (stages, hint) in [
        ("", "noise gaussian"),
        ("noise none assuming stat.normal", "noise gaussian"),
        ("noise gaussian(cov = 2)", "covariance"),
        ("noise gaussian(sigma = 1 m, cov = 1)", "noise gaussian"),
        (
            "noise published_limit(confidence = 0.95)",
            "by exclusion_contour",
        ),
        (
            "noise gaussian(sigma = 1 m) select truncate observed x > 0 m",
            "selection",
        ),
        (
            "bounded offset: abs(delta) <= 0.1 m along 1 noise gaussian(sigma = 1 m)",
            "by bounded_gaussian",
        ),
    ] {
        let source = format!(
            "{POINT}\nmeasurement other: demo.length {{ value 5 m {stages} }}\ncompare test: other ~ fixed at length = 2 m accept chi2 <= 9"
        );
        needs_method(&source, hint);
    }
}

#[test]
fn data_template_replays_the_same_readings_with_no_method_clause() {
    let dir = tempfile::tempdir().unwrap();
    let init = cli(dir.path(), &["init", "example", "--template", "data"]);
    assert!(init.status.success(), "{init:?}");
    let file = dir.path().join("example/main.plumb");
    let source = fs::read_to_string(&file).unwrap();
    let check = |source: &str| {
        fs::write(&file, source).unwrap();
        let out = cli(dir.path(), &["--json", "check", "example/main.plumb"]);
        assert!(out.status.success(), "{out:?}");
        serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()
    };
    let implicit = source.replace("by gaussian_ldlt", "");
    let report = check(&implicit);
    assert_eq!(
        report["findings"]["lengths_agree"]["checker_id"],
        "gaussian_ldlt"
    );
    assert_eq!(report, check(&format!("{implicit}\n  by gaussian_ldlt\n")));
}

#[test]
fn receipt_report_and_inspection_identify_the_selected_method() {
    let dir = tempfile::tempdir().unwrap();
    let source = format!(
        "{POINT}\nclaim identity: 1 == 1\ncompare test: reading ~ fixed at length = 5 m accept chi2 <= 1\n"
    );
    fs::write(dir.path().join("main.plumb"), &source).unwrap();
    let check = |args: &[&str]| {
        let out = cli(dir.path(), args);
        assert!(out.status.success(), "{out:?}");
        String::from_utf8(out.stdout).unwrap()
    };
    let stdout = check(&["check", "main.plumb", "--out", "run"]);
    let markdown = fs::read_to_string(dir.path().join("run/report.md")).unwrap();
    let show = check(&["show", "run/receipt.json"]);
    let trace = check(&["trace", "run/receipt.json"]);
    let receipt: serde_json::Value =
        serde_json::from_str(&check(&["--json", "show", "run/receipt.json"])).unwrap();
    let traced: serde_json::Value =
        serde_json::from_str(&check(&["--json", "trace", "run/receipt.json"])).unwrap();
    for (name, method) in [("identity", "exact_rational"), ("test", "gaussian_ldlt")] {
        for text in [&stdout, &markdown, &show, &trace] {
            assert!(text.contains(&format!("by {method}")), "{text}");
        }
        assert_eq!(receipt["body"]["findings"][name]["checker_id"], method);
        assert_eq!(traced[name]["checker_id"], method);
    }
    let explicit = source
        .replace("1 == 1", "1 == 1 by exact_rational")
        .replace("chi2 <= 1", "chi2 <= 1 by gaussian_ldlt");
    fs::write(dir.path().join("main.plumb"), explicit).unwrap();
    check(&["check", "main.plumb", "--out", "written"]);
    let written: serde_json::Value =
        serde_json::from_str(&check(&["--json", "show", "written/receipt.json"])).unwrap();
    assert_eq!(receipt["body"], written["body"]);
    assert_eq!(
        receipt["envelope"]["body_sha256"],
        written["envelope"]["body_sha256"]
    );
    assert_ne!(
        receipt["envelope"]["inputs_sha256"],
        written["envelope"]["inputs_sha256"]
    );
}
