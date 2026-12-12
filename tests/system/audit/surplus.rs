use super::{
    AuditStatus, DomainKind, EmpiricalResult, Fixture, RefusalReason, SurplusStatus, audit_mem,
    reason,
};
use std::fs;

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
fn fixed_slices_substitute_coefficients_and_guards_but_witnesses_do_not() {
    let library = LIBRARY.replace("reference {", "reference { param y in [0,1]");
    for outside in ["y * x / 6", "if y == 0 then 0 else x / 6"] {
        let candidate = format!(
            "theory proposal extends reference {{ param x in [0,8] override predict r = {outside} override predict s = x }}
             audit held: proposal against frozen {{ fix y = 0\n free x }}"
        );
        let fixture = Fixture::new(&library, &candidate);
        let path = fixture.dir.path().join("point.json");
        let point = path.to_str().unwrap();
        let audit = |flag, values: &str| {
            fs::write(&path, values).unwrap();
            fixture.report(&[flag, point]).audit_summary.unwrap()
        };
        let seed = audit("--witness", r#"{"x":"6","y":"0"}"#);
        let live = audit("--fix", r#"{"y":"1"}"#);
        let held = audit("--fix", r#"{"y":"0"}"#);
        assert_eq!(seed.tested_domain.kind, DomainKind::DeclaredDomain);
        assert_eq!(live.tested_domain.kind, DomainKind::FixedSlice);
        assert_eq!(held.tested_domain.kind, DomainKind::FixedSlice);
        assert_eq!(held.complexity.price, 2);
        for summary in [seed, live] {
            assert_eq!(summary.complexity, held.complexity);
            assert_eq!(
                summary.predictive_surplus.status,
                SurplusStatus::OutsideCore
            );
            assert_eq!(
                summary.predictive_surplus.baselines["reference"].readers["x"],
                ["a".to_owned(), "b".to_owned()].into()
            );
        }
        assert_eq!(held.status, AuditStatus::Accommodation, "{outside}");
        let baseline = &held.predictive_surplus.baselines["reference"];
        assert_eq!(baseline.readers["x"], ["b".to_owned()].into());
        assert!(baseline.unverified_observations.is_empty());
        let case = plumb::runner::run_experiment_in(
            &fixture.target,
            "held",
            plumb::runner::RunOptions {
                std_root: Some(&fixture.std),
                ..Default::default()
            },
            &mut Default::default(),
        )
        .unwrap()
        .report
        .audit_summary
        .unwrap();
        assert_eq!(case.predictive_surplus, held.predictive_surplus);
        assert_eq!(case.complexity, held.complexity);
    }
}

#[test]
fn nonlinear_terms_do_not_restore_a_reader_removed_by_the_fixed_input() {
    let check = |library: &str, prediction: &str, dead: &str, live: &str| {
        let candidate = format!(
            "theory proposal extends reference {{ param x in [0,8] {prediction} override predict s = x }}"
        );
        let f = Fixture::new(library, &candidate);
        let fix = f.dir.path().join("fix.json");
        for (y, expected) in [
            (dead, SurplusStatus::Accommodation),
            (live, SurplusStatus::OutsideCore),
        ] {
            fs::write(&fix, format!(r#"{{"y":"{y}"}}"#)).unwrap();
            let summary = f
                .report(&["--fix", fix.to_str().unwrap()])
                .audit_summary
                .unwrap();
            assert_eq!(summary.predictive_surplus.status, expected, "{summary:?}");
            let baseline = &summary.predictive_surplus.baselines["reference"];
            assert_eq!(baseline.readers["x"].contains("a"), y == live);
            assert!(baseline.unverified_observations.is_empty());
        }
    };
    for (unit, term, dead, live) in [
        ("", "y * x / 6", "0", "1"),
        ("", "(if y == 0 then 0 else x / 6)", "0", "1"),
        ("rad", "(y / (1 rad) - 1) * x / 6", "1 rad", "0 rad"),
    ] {
        let library = LIBRARY.replace(
            "reference {",
            &format!("reference {{ param y in [0,1] {unit} param z in [0,1]"),
        );
        check(
            &library,
            &format!("override predict r = {term} + sin(z * 1 rad)"),
            dead,
            live,
        );
    }
    let reduced = LIBRARY
        .replace("role t", "role t\nrole u\nrule convert: (t,u) -> r = t + u")
        .replace(
            "predict r = 0",
            "param y in [0,1] param z in [0,1] predict t = 0 predict u = 0",
        );
    check(
        &reduced,
        "override predict t = y * x / 6 override predict u = sin(z * 1 rad)",
        "0",
        "1",
    );
}

#[test]
fn fixed_slices_restrict_exact_ties_before_testing_the_remaining_direction() {
    let library = LIBRARY.replace(
        "reference {",
        "reference { param y in [0,1] param z in [0,8] param w in [0,1] param v in [0,1]",
    );
    let direct = "where z == y * x";
    let first = "where v == y where z == v * x";
    let last = "where z == v * x where v == y";
    let mixed = "z - x + sin(w * 1 rad)";
    let guarded = "(if z == x then 0 else x / 6) + sin(w * 1 rad)";
    for (tie, term, y, z, status) in [
        (direct, "z / 6", "0", "0", SurplusStatus::Accommodation),
        (direct, "z / 6", "1", "6", SurplusStatus::OutsideCore),
        (first, "z / 6", "0", "0", SurplusStatus::Accommodation),
        (last, "z / 6", "0", "0", SurplusStatus::Accommodation),
        (last, "z / 6", "1", "6", SurplusStatus::OutsideCore),
        (direct, mixed, "1", "6", SurplusStatus::Accommodation),
        (direct, mixed, "0.99", "5.94", SurplusStatus::OutsideCore),
        (direct, guarded, "1", "6", SurplusStatus::Accommodation),
        (direct, guarded, "0.99", "5.94", SurplusStatus::OutsideCore),
    ] {
        let candidate = format!(
            "theory proposal extends reference {{
                param x in [0,8] {tie} override predict r = {term} override predict s = x
            }}"
        );
        let f = Fixture::new(&library, &candidate);
        let fix = f.dir.path().join("fix.json");
        let seed = f.dir.path().join("seed.json");
        fs::write(&fix, format!(r#"{{"y":"{y}"}}"#)).unwrap();
        fs::write(&seed, format!(r#"{{"x":"6","z":"{z}","w":"0","v":"{y}"}}"#)).unwrap();
        let report = f.report(&[
            "--fix",
            fix.to_str().unwrap(),
            "--witness",
            seed.to_str().unwrap(),
        ]);
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{summary:?}");
        assert_eq!(summary.predictive_surplus.status, status, "{summary:?}");
        let baseline = &summary.predictive_surplus.baselines["reference"];
        assert!(baseline.unverified_observations.is_empty());
        assert_eq!(
            baseline.readers["x"].contains("a"),
            status == SurplusStatus::OutsideCore
        );
        assert!(baseline.readers["x"].contains("b"));
    }
}

#[test]
fn fully_fixed_tests_distinguish_each_coordinate_from_the_other_fixed_inputs() {
    for (outside, unused) in [("y * x / 6", false), ("y - y", true)] {
        let f = Fixture::new(
            LIBRARY,
            &format!(
                "theory proposal {{ param x in [0,8] param y in [0,1] predict r = {outside} predict s = x }}"
            ),
        );
        let fix = f.dir.path().join("fix.json");
        fs::write(&fix, r#"{"x":"6","y":"0"}"#).unwrap();
        let summary = f
            .report(&["--fix", fix.to_str().unwrap()])
            .audit_summary
            .unwrap();
        assert_eq!(summary.tested_domain.kind, DomainKind::FixedPoint);
        assert_eq!(summary.complexity.free_parameters, 2);
        let baseline = &summary.predictive_surplus.baselines["reference"];
        assert_eq!(baseline.readers["x"], ["b".to_owned()].into());
        assert_eq!(baseline.readers["y"].contains("a"), !unused);
        assert_eq!(baseline.accommodated_parameters, ["x".to_owned()].into());
        assert_eq!(summary.unused_parameters.contains(&"y".to_owned()), unused);
        assert!(!summary.unused_parameters.contains(&"x".to_owned()));
    }
}

#[test]
fn an_added_parameter_without_a_reader_on_the_fixed_slice_is_unused() {
    let library = LIBRARY
        .replace("reference {", "reference { param y in [0,1]")
        .replace("check right: b accept chi2 <= 1", "");
    for body in [
        "override predict r = y * x",
        "where x == y override predict r = x",
    ] {
        let candidate = format!("theory proposal extends reference {{ param x in [0,8] {body} }}");
        let f = Fixture::new(&library, &candidate);
        let fix = f.dir.path().join("fix.json");
        let path = fix.to_str().unwrap();
        fs::write(&fix, r#"{"y":"0"}"#).unwrap();
        let summary = f.report(&["--fix", path]).audit_summary.unwrap();
        assert_eq!(summary.unused_parameters, ["x"]);
        assert_eq!(
            summary.predictive_surplus.status,
            SurplusStatus::NoActiveReaders
        );
        assert_eq!(
            f.audit(&["--fix", path, "--deny", "unused_parameters"])
                .status
                .code(),
            Some(1)
        );
        fs::write(&fix, r#"{"y":"2"}"#).unwrap();
        f.refuses(&["--fix", path], "declared box");
    }
}

#[test]
fn exact_ties_share_the_readers_of_the_allowed_direction() {
    let both: &[&str] = &["a", "b"];
    check_readers(
        LIBRARY,
        "param x in [0,8] predict s = x predict r = x / 6",
        SurplusStatus::OutsideCore,
        &[("x", both)],
    );
    for tie in ["x == y", "y == x", "x - y == 0"] {
        let body = format!(
            "param x in [0,8] param y in [0,8] where {tie} predict s = x predict r = y / 6"
        );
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
            "param x in [0,8] param y in [0,16] where y == 2 * x predict s = x predict r = {prediction}"
        );
        check_readers(LIBRARY, &body, status, &[("x", expected), ("y", expected)]);
    }
    check_readers(
        LIBRARY,
        "param x in [0,8] param y in [0,8] param z in [0,8] where x == y where y == z predict s = x predict r = z / 6",
        SurplusStatus::OutsideCore,
        &[("x", both), ("y", both), ("z", both)],
    );
    check_readers(
        LIBRARY,
        "param x in [0,8] param y in [0,8] predict s = x predict r = y / 6",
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
        let body = format!("param x in [0,8] predict s = x {prediction}");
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
        let body =
            format!("param x in [0,8] where {restriction} predict s = x predict r = {expression}");
        check_readers(
            LIBRARY,
            &body,
            SurplusStatus::Accommodation,
            &[("x", &["b"])],
        );
    }
    for condition in ["x == 3", "x > 7.5"] {
        let body = format!(
            "param x in [0,8] where 0 < x < 8 predict s = x predict r = if {condition} then 1 else 0"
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
        "param x in [0,8] where x >= 5 predict s = x predict r = if x > 5 then 0 else x",
        SurplusStatus::OutsideCore,
        &[("x", &["a", "b"])],
    );
    check_readers(
        LIBRARY,
        "param x in [0,8] where x >= 5 predict s = x predict r = x / 6",
        SurplusStatus::OutsideCore,
        &[("x", &["a", "b"])],
    );
}

#[test]
fn missing_predictions_retain_known_readers_and_conflicts_skip_surplus() {
    let single = LIBRARY.replace("a accept chi2 <= 1\n  check right: b", "a, b");
    for library in [LIBRARY, &single] {
        let report = audit_mem(
            library,
            "theory proposal { param x in [0,8] predict r = x }",
        );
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
        "theory proposal { param x in [0,1] predict s = x }",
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
fn a_deferred_root_can_cancel_tied_parameters_even_in_an_incomplete_block() {
    let single = LIBRARY.replace("a accept chi2 <= 1\n  check right: b", "a, b");
    for (factor, unused) in [
        ("certified_root(t in range(-1, 1), t)", true),
        ("certified_root(t in range(-1, 1), t - 0.5)", false),
        (
            "integral(u in range(0, 1), certified_root(t in range(-1, 1), t))",
            true,
        ),
    ] {
        let candidate = format!(
            "theory proposal {{ param x in [-1,1] param y in [-1,1] where x == y predict r = y * {factor} }}"
        );
        for library in [LIBRARY, &single] {
            let summary = audit_mem(library, &candidate).audit_summary.unwrap();
            assert_eq!(summary.status, AuditStatus::Incomplete, "{factor}");
            assert_eq!(
                summary.predictive_surplus.status,
                SurplusStatus::NotAssessed
            );
            assert_eq!(
                summary.unused_parameters,
                if unused { &["x", "y"][..] } else { &[] },
                "{factor}"
            );
        }
    }
}

#[test]
fn unused_parameters_survive_a_conflict_and_a_read_in_a_different_block() {
    for (first, second) in [("x / 8", "y * zero"), ("y * zero", "x / 8")] {
        let candidate = format!(
            "theory proposal {{ param x in [0,8] param y in [-1,1] def zero = certified_root(t in range(-1, 1), t)
              predict r = {first} predict s = {second} }}"
        );
        let summary = audit_mem(LIBRARY, &candidate).audit_summary.unwrap();
        assert_eq!(summary.status, AuditStatus::Contradicted);
        assert_eq!(
            summary.predictive_surplus.status,
            SurplusStatus::NotAssessed
        );
        assert_eq!(summary.unused_parameters, ["y"]);
    }
}

#[test]
fn uncertain_influence_cannot_certify_an_outside_reader() {
    let candidate = "theory proposal { param x in [0,8] param y in [-1,1] where x * y == 0 predict s = x predict r = y }";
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
            "theory proposal { param x in [0,8] predict s = x predict r(z) = z * x / 6 }",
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
            "theory proposal { param x in [0,8] predict s = x }",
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
            "param x in [5,7] predict s = x + sin(x * 1 rad)",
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
            &format!("param x in [5,7] param y in [0,1] predict s = x + sin(x * 1 rad) {direct}"),
            SurplusStatus::Accommodation,
            &[("x", &["b"]), ("y", &["a"])],
        );
    }
}

#[test]
fn a_fixed_direction_or_a_cancelled_other_scope_cannot_hide_an_unused_parameter() {
    let candidate = "theory proposal { param x in [0,8] where x == 6 predict r = 0 predict s = x }";
    let summary = audit_mem(LIBRARY, candidate).audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{summary:?}");
    assert_eq!(summary.unused_parameters, ["x"]);
    assert_eq!(
        summary.predictive_surplus.status,
        SurplusStatus::NoActiveReaders
    );
    for (conversion, predictions, unused) in [
        ("t", "predict t = x", false),
        ("t - t", "predict t = x", true),
        ("t", "predict t = x override predict r = x - x", true),
        (
            "t",
            "predict t = x * certified_root(u in range(-1, 1), u)",
            true,
        ),
        (
            "t",
            "predict t = x * certified_root(u in range(-1, 1), u - 0.5)",
            false,
        ),
    ] {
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
        let candidate =
            format!("theory proposal extends reference {{ param x in [0,8] {predictions} }}");
        let summary = audit_mem(&library, &candidate).audit_summary.unwrap();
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
    let candidate = "theory proposal { param x in [0,8] predict s = x predict r = if x * x == 2 then 1 else 0 }";
    let summary = audit_mem(LIBRARY, candidate).audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    let assessment = &summary.predictive_surplus.baselines["reference"];
    // An admissible sign change brackets sqrt(2), even though all samples miss it.
    assert_eq!(assessment.status, SurplusStatus::OutsideCore);
    assert_eq!(
        assessment.readers["x"],
        ["a".to_owned(), "b".to_owned()].into()
    );
    assert!(assessment.unverified_observations.is_empty());

    // The same samples also miss the cube root. No quadratic proof applies here.
    let cubic = candidate.replace("x * x == 2", "x * x * x == 2");
    let summary = audit_mem(LIBRARY, &cubic).audit_summary.unwrap();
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
                "param x in [0,8] predict s = x predict response {{ t(x) = x / 6\n r = {response} }}"
            ),
            status,
            &[("x", expected)],
        );
    }
}
