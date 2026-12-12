use super::{
    AuditStatus, EmpiricalResult, Fixture, RefusalReason, SurplusStatus, audit_mem, reason,
};

const LIBRARY: &str = r#"
role r
role s
role t
measurement a: r = 0 +- 1
measurement b: s = 6 +- 1
theory reference { predict r = 0 predict s = 0 }
scope frozen {
  baseline reference
  check left: a accept chi2 <= 1
  check right: b accept chi2 <= 1
}
"#;

fn check_readers(library: &str, body: &str, status: SurplusStatus, expected: &[(&str, &[&str])]) {
    let report = audit_mem(library, &format!("theory proposal {{ {body} }}"));
    let summary = report.audit_summary.unwrap();
    assert_eq!(
        summary.empirical,
        EmpiricalResult::Agreement,
        "{body}: {summary:?}"
    );
    assert_eq!(
        summary.predictive_surplus.status, status,
        "{body}: {summary:?}"
    );
    let baseline = &summary.predictive_surplus.baselines["reference"];
    assert_eq!(baseline.conflict_core, ["b".to_owned()].into());
    assert_eq!(
        baseline.readers,
        expected
            .iter()
            .map(|(name, observations)| (
                name.to_string(),
                observations.iter().map(|s| s.to_string()).collect()
            ))
            .collect(),
        "{body}"
    );
    assert!(baseline.unverified_observations.is_empty(), "{body}");
    assert!(summary.unused_parameters.is_empty(), "{body}");
}

#[test]
fn exact_ties_share_the_readers_of_the_allowed_direction() {
    let both: &[&str] = &["a", "b"];
    check_readers(
        LIBRARY,
        "x in [0,8] predict s = x predict r = x / 6",
        SurplusStatus::OutsideCore,
        &[("x", both)],
    );
    for tie in ["x == y", "y == x", "x - y == 0"] {
        let body = format!("x in [0,8] y in [0,8] where {tie} predict s = x predict r = y / 6");
        check_readers(
            LIBRARY,
            &body,
            SurplusStatus::OutsideCore,
            &[("x", both), ("y", both)],
        );
        check_readers(
            LIBRARY,
            &body.replace("y / 6", "y - x"),
            SurplusStatus::Accommodation,
            &[("x", &["b"]), ("y", &["b"])],
        );
    }
    for (prediction, status, expected) in [
        ("y / 12", SurplusStatus::OutsideCore, both),
        ("y - 2 * x", SurplusStatus::Accommodation, &["b"][..]),
    ] {
        let body = format!(
            "x in [0,8] y in [0,16] where y == 2 * x predict s = x predict r = {prediction}"
        );
        check_readers(LIBRARY, &body, status, &[("x", expected), ("y", expected)]);
    }
    check_readers(
        LIBRARY,
        "x in [0,8] y in [0,8] z in [0,8] where x == y where y == z predict s = x predict r = z / 6",
        SurplusStatus::OutsideCore,
        &[("x", both), ("y", both), ("z", both)],
    );
    check_readers(
        LIBRARY,
        "x in [0,8] y in [0,8] predict s = x predict r = y / 6",
        SurplusStatus::Accommodation,
        &[("x", &["b"]), ("y", &["a"])],
    );
}

#[test]
fn only_the_composed_rule_output_can_read_a_parameter() {
    for (rules, prediction, outside) in [
        ("", "predict r = x - x", false),
        ("rule convert: (s) -> r = s - s", "", false),
        ("rule convert: (s) -> r = 0 * s", "", false),
        ("rule convert: (s) -> r = s / 6", "", true),
        (
            "rule first: (s) -> t = 2 * s\nrule second: (s,t) -> r = t - 2 * s",
            "",
            false,
        ),
        (
            "rule first: (s) -> t = 2 * s\nrule second: (t) -> r = t / 12",
            "",
            true,
        ),
    ] {
        let library = format!("{LIBRARY}\n{rules}");
        let body = format!("x in [0,8] predict s = x {prediction}");
        if outside {
            check_readers(
                &library,
                &body,
                SurplusStatus::OutsideCore,
                &[("x", &["a", "b"])],
            );
        } else {
            check_readers(
                &library,
                &body,
                SurplusStatus::Accommodation,
                &[("x", &["b"])],
            );
        }
    }
}

#[test]
fn reader_analysis_excludes_branches_ruled_out_by_the_domain() {
    for (restriction, expression) in [
        ("x >= 5", "0"),
        ("x >= 5", "if x >= 5 then 0 else x"),
        ("5 <= x", "if x < 5 then 5 - x else 0"),
        ("x > 5", "if x > 5 then 0 else x"),
    ] {
        let body = format!("x in [0,8] where {restriction} predict s = x predict r = {expression}");
        check_readers(
            LIBRARY,
            &body,
            SurplusStatus::Accommodation,
            &[("x", &["b"])],
        );
    }
    for condition in ["x == 3", "x > 7.5"] {
        let body = format!(
            "x in [0,8] where 0 < x < 8 predict s = x predict r = if {condition} then 1 else 0"
        );
        check_readers(
            LIBRARY,
            &body,
            SurplusStatus::OutsideCore,
            &[("x", &["a", "b"])],
        );
    }
    check_readers(
        LIBRARY,
        "x in [0,8] where x >= 5 predict s = x predict r = if x > 5 then 0 else x",
        SurplusStatus::OutsideCore,
        &[("x", &["a", "b"])],
    );
    check_readers(
        LIBRARY,
        "x in [0,8] where x >= 5 predict s = x predict r = x / 6",
        SurplusStatus::OutsideCore,
        &[("x", &["a", "b"])],
    );
}

#[test]
fn missing_predictions_retain_known_readers_and_conflicts_skip_surplus() {
    let single = LIBRARY.replace("a accept chi2 <= 1\n  check right: b", "a, b");
    for library in [LIBRARY, &single] {
        let report = audit_mem(library, "theory proposal { x in [0,8] predict r = x }");
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.status, AuditStatus::Incomplete);
        assert_eq!(
            summary.predictive_surplus.status,
            SurplusStatus::NotAssessed
        );
        assert!(summary.unused_parameters.is_empty());
        let blocked = if library == LIBRARY { "right" } else { "left" };
        assert_eq!(
            reason(&report.findings[&format!("frozen::{blocked}")]),
            RefusalReason::MissingBridge
        );
    }
    let conflict = audit_mem(
        &format!("{LIBRARY}\nrule convert: (s) -> r = s - s"),
        "theory proposal { x in [0,1] predict s = x }",
    )
    .audit_summary
    .unwrap();
    assert_eq!(conflict.status, AuditStatus::Contradicted);
    assert_eq!(
        conflict.predictive_surplus.status,
        SurplusStatus::NotAssessed
    );
}

#[test]
fn uncertain_influence_cannot_certify_an_outside_reader() {
    let candidate =
        "theory proposal { x in [0,8] y in [-1,1] where x * y == 0 predict s = x predict r = y }";
    let fixture = Fixture::new(LIBRARY, candidate);
    let summary = fixture.report(&[]).audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{summary:?}");
    assert_eq!(summary.status, AuditStatus::Unresolved);
    assert_eq!(
        summary.predictive_surplus.status,
        SurplusStatus::Inconclusive
    );
    let baseline = &summary.predictive_surplus.baselines["reference"];
    assert!(baseline.inconclusive_parameters.contains("x"));
    assert!(!baseline.unverified_observations.is_empty());
    assert!(summary.unused_parameters.is_empty());
    assert_eq!(
        fixture
            .audit(&["--deny", "surplus_inconclusive"])
            .status
            .code(),
        Some(1)
    );
}

#[test]
fn only_selected_rows_can_supply_an_outside_reader() {
    let library = LIBRARY
        .replace(
            "measurement a: r = 0 +- 1",
            r#"
artifact bins: Axes from "rows.json"
artifact tab: Table[Dimensionless] from "flags.json" axes bins
measurement a: Vector[bins, Dimensionless] {
  value 0
  noise gaussian(sigma = 1)
  select mask covariate tab["keep"] == 1
}
"#,
        )
        .replace("predict r = 0", "predict r(z) = 0");
    let axes = serde_json::json!({
        "schema_version": "plumb.axis_manifest/v1",
        "id": "masked_roles",
        "items": [
            {"id": "first", "role": "r", "unit": "Dimensionless", "coordinate": "z=0"},
            {"id": "second", "role": "r", "unit": "Dimensionless", "coordinate": "z=1"}
        ]
    })
    .to_string();
    for (flags, status) in [
        (["1", "0"], SurplusStatus::Accommodation),
        (["0", "1"], SurplusStatus::OutsideCore),
    ] {
        let table = serde_json::json!({
            "schema_version": "plumb.table/v1",
            "id": "mask_flags",
            "axis_manifest_sha256": plumb::evidence::sha256_hex(axes.as_bytes()),
            "columns": ["keep"],
            "rows": [
                {"label": "first", "values": {"keep": flags[0]}},
                {"label": "second", "values": {"keep": flags[1]}}
            ]
        })
        .to_string();
        let fixture = Fixture::with_files(
            &library,
            "theory proposal { x in [0,8] predict s = x predict r(z) = z * x / 6 }",
            &[("rows.json", &axes), ("flags.json", &table)],
        );
        let summary = fixture.report(&[]).audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{summary:?}");
        assert_eq!(summary.predictive_surplus.status, status, "{summary:?}");
        let baseline = &summary.predictive_surplus.baselines["reference"];
        assert_eq!(baseline.readers["x"].contains("a"), flags[1] == "1");
        assert!(baseline.unverified_observations.is_empty());
    }
}

#[test]
fn a_cancelled_conversion_cannot_bypass_an_accommodation_denial() {
    for (formula, exit) in [("s - s", 1), ("s / 6", 0)] {
        let fixture = Fixture::new(
            &format!("{LIBRARY}\nrule convert: (s) -> r = {formula}"),
            "theory proposal { x in [0,8] predict s = x }",
        );
        let outcome = fixture.audit(&["--deny", "accommodation", "--deny", "surplus_inconclusive"]);
        assert_eq!(outcome.status.code(), Some(exit), "{outcome:?}");
    }
}

#[test]
fn cancelling_a_nonlinear_input_does_not_make_it_an_outside_reader() {
    for (formula, status, expected) in [
        (
            "rule convert: (s) -> r = s - s",
            SurplusStatus::Accommodation,
            &["b"][..],
        ),
        (
            "rule convert: (s) -> r = s / 7",
            SurplusStatus::OutsideCore,
            &["a", "b"][..],
        ),
        (
            "rule scale: (s) -> t = 2 * s\nrule convert: (s,t) -> r = t - 2 * s",
            SurplusStatus::Accommodation,
            &["b"][..],
        ),
        (
            "rule scale: (s) -> t = 2 * s\nrule convert: (s,t) -> r = (t - s) / 7",
            SurplusStatus::OutsideCore,
            &["a", "b"][..],
        ),
    ] {
        check_readers(
            &format!("{LIBRARY}\n{formula}"),
            "x in [5,7] predict s = x + sin(x * 1 rad)",
            status,
            &[("x", expected)],
        );
    }
}

#[test]
fn cancelling_one_nonlinear_input_keeps_the_other_reader() {
    for (rules, direct) in [
        ("", "predict r = y"),
        ("rule convert: (s,t) -> r = t + s - s", "predict t = y"),
    ] {
        check_readers(
            &format!("{LIBRARY}\n{rules}"),
            &format!("x in [5,7] y in [0,1] predict s = x + sin(x * 1 rad) {direct}"),
            SurplusStatus::Accommodation,
            &[("x", &["b"]), ("y", &["a"])],
        );
    }
}

#[test]
fn a_fixed_direction_or_a_cancelled_other_scope_cannot_hide_an_unused_parameter() {
    let candidate = "theory proposal { x in [0,8] where x == 6 predict r = 0 predict s = x }";
    let summary = audit_mem(LIBRARY, candidate).audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{summary:?}");
    assert_eq!(summary.unused_parameters, ["x"]);
    assert_eq!(
        summary.predictive_surplus.status,
        SurplusStatus::NoActiveReaders
    );
    for (conversion, unused) in [("t", false), ("t - t", true)] {
        let library = format!(
            r#"
            role r
            role s
            role t
            rule convert: (t) -> s = {conversion}
            measurement a: r = 0 +- 1
            measurement b: s = 6 +- 1
            theory reference {{ predict r = 0 }}
            scope frozen {{ baseline reference check left: a accept chi2 <= 1 }}
            scope other {{ baseline reference check right: b accept chi2 <= 1 }}
        "#
        );
        let candidate = "theory proposal extends reference { x in [0,8] predict t = x }";
        let summary = audit_mem(&library, candidate).audit_summary.unwrap();
        assert_eq!(
            summary.unused_parameters.contains(&"x".to_owned()),
            unused,
            "{summary:?}"
        );
        assert_eq!(
            summary.predictive_surplus.status,
            SurplusStatus::NoActiveReaders
        );
    }
}

#[test]
fn agreement_at_probe_points_cannot_prove_a_read_or_a_cancellation() {
    let candidate =
        "theory proposal { x in [0,8] predict s = x predict r = if x * x == 2 then 1 else 0 }";
    let summary = audit_mem(LIBRARY, candidate).audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{summary:?}");
    assert_eq!(
        summary.predictive_surplus.status,
        SurplusStatus::Inconclusive
    );
    let assessment = &summary.predictive_surplus.baselines["reference"];
    assert_eq!(assessment.readers["x"], ["b".to_owned()].into());
    assert_eq!(assessment.unverified_observations, ["a".to_owned()].into());
    assert_eq!(assessment.inconclusive_parameters, ["x".to_owned()].into());
    assert!(assessment.accommodated_parameters.is_empty());
    assert!(summary.unused_parameters.is_empty());
}

#[test]
fn role_arguments_distinguish_a_constant_input_from_a_parameter_fallback() {
    for (response, status, expected) in [
        ("t", SurplusStatus::OutsideCore, &["a", "b"][..]),
        ("t(0)", SurplusStatus::Accommodation, &["b"][..]),
        ("t(x)", SurplusStatus::OutsideCore, &["a", "b"][..]),
    ] {
        check_readers(
            LIBRARY,
            &format!(
                "x in [0,8] predict s = x predict response {{ t(x) = x / 6\n r = {response} }}"
            ),
            status,
            &[("x", expected)],
        );
    }
}
