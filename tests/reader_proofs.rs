use plumb::check::{MemoryStore, audit_with_modules_and_fixed};
use plumb::domain::{AuditStatus, AuditSummary, EmpiricalResult, SurplusStatus};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

fn audit(
    library: &str,
    proposal: &str,
    seed: &[(&str, &str)],
    fixed: &[(&str, &str)],
) -> AuditSummary {
    let point = |pairs: &[(&str, &str)]| {
        (!pairs.is_empty()).then(|| {
            pairs
                .iter()
                .map(|&(k, v)| (k.to_owned(), v.to_owned()))
                .collect()
        })
    };
    let report = audit_with_modules_and_fixed(
        &[SourceFile::new("proposal.plumb", proposal)],
        &BTreeMap::from([(
            "std.referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", library),
        )]),
        &MemoryStore::default(),
        "model",
        "frozen",
        point(seed).as_ref(),
        point(fixed).as_ref(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report.audit_summary.unwrap()
}

#[test]
fn comparison_coordinates_supply_scalar_binders_even_on_a_fixed_probe() {
    let source = r#"
role epoch
role response(z: epoch)
measurement obs: response = 0 +- 1
theory reference { predict response(z) = 0 }
theory model extends reference { param x in [0,8] override predict response(z) = BODY }
compare probe: obs ~ model at z = VALUE accept chi2 <= 1 by consistency_graph
scope frozen { baseline reference check probe }
"#;
    for body in [
        "z*x/6",
        "sin(z*x*1 rad)",
        "certified_root(u in range(-1,1), u-0.5)*z*x/3",
        "x/6",
    ] {
        for value in ["0", "1"] {
            let library = source.replace("BODY", body).replace("VALUE", value);
            for fixed in [&[][..], &[("x", "6")]] {
                let summary = audit(&library, "", &[], fixed);
                assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{library}");
                let result = &summary.predictive_surplus.baselines["reference"];
                let live = value == "1" || body == "x/6";
                assert!(
                    result.unverified_observations.is_empty(),
                    "{library} {result:?}"
                );
                assert_eq!(result.readers["x"].contains("obs"), live);
                assert_eq!(summary.unused_parameters.is_empty(), live);
                assert_eq!(
                    result.status,
                    if live {
                        SurplusStatus::NoBaselineConflict
                    } else {
                        SurplusStatus::NoActiveReaders
                    }
                );
            }
        }
    }
}

const PAIR: &str = r#"
role r
role s
measurement a: r = 0 +- 1
measurement b: s = 6 +- 1
theory reference { predict r = 0 predict s = 0 }
scope frozen {
  baseline reference
  check first: a accept chi2 <= 1
  check second: b accept chi2 <= 1
}
"#;

#[test]
fn each_addend_requires_its_own_parameter_evidence() {
    let zero = "certified_root(u in range(-1,1), u)";
    let half = "certified_root(u in range(-1,1), u - 1/2)";
    let area = "integral(t in range(0,1), exp(t))";
    for (term, reads_x, reads_y) in [
        (format!("x/8 + y*{zero}"), true, false),
        (format!("y*{zero} - x/8"), true, false),
        (format!("x*{half}/4 + y*{zero}"), true, false),
        (format!("{area}/4 + y*{zero}"), false, false),
        (format!("x*{zero} + y*{half}/4"), false, true),
        (format!("x/8 + y*{half}/8"), true, true),
        (format!("{area}/4 + y*{half}/8"), false, true),
        (format!("1/8 + (x/8 - y*{zero})"), true, false),
    ] {
        let proposal = format!(
            "theory model {{ param x in [0,8] param y in [0,8] predict r = {term} predict s = x }}"
        );
        for library in [
            PAIR.to_string(),
            PAIR.replace("baseline reference", ""),
            PAIR.replace(
                "check second",
                "open phenomenon \"other test\"\n check second",
            ),
        ] {
            let summary = audit(&library, &proposal, &[("x", "6"), ("y", "0")], &[]);
            let expected: &[&str] = if reads_y { &[] } else { &["y"] };
            assert_eq!(summary.unused_parameters, expected, "{term} {summary:?}");
            if library == PAIR {
                assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{term}");
                let result = &summary.predictive_surplus.baselines["reference"];
                assert!(
                    result.unverified_observations.is_empty(),
                    "{term} {result:?}"
                );
                assert_eq!(result.readers["y"].contains("a"), reads_y, "{term}");
                assert!(result.readers["x"].contains("b"));
                assert_eq!(result.readers["x"].contains("a"), reads_x, "{term}");
            }
        }
    }
}

#[test]
fn probing_a_wide_sum_leaves_its_deferred_factor_unanswered() {
    use plumb::evaluate::compare::ComparisonMemo;
    use plumb::evaluate::consistency::readers::{ReaderDomain, ReaderGoal, Reads};
    use plumb::evaluate::roles::compare_plan;

    for (equation, live) in [("u", false), ("u-0.5", true)] {
        let source = format!(
            r#"
role r
measurement obs: r = 0 +- 1
theory model {{
    param x in [0,8]
    param y in [0,8]
    predict r = x/8 + y*certified_root(u in range(-1,1), {equation})
}}
compare probe: obs ~ model at x in [0,8], y in [0,8] accept chi2 <= 1 by consistency_graph
"#
        );
        let prepared = plumb::check::prepare(
            &[SourceFile::new("probe.plumb", source)],
            &BTreeMap::new(),
            &MemoryStore::default(),
            None,
        )
        .unwrap();
        let program = &prepared.program;
        let compare = &program.resolved.compares["probe"];
        let plan = compare_plan(&program.resolved, Some(program), compare)
            .unwrap()
            .unwrap();
        let wanted = ["x", "y"].into();
        let fixed = BTreeMap::new();
        let domain = ReaderDomain::new(program, plan.theory.unwrap(), &fixed, &wanted).unwrap();
        let certificates = Default::default();
        let memo = ComparisonMemo::new(&certificates);
        let read =
            |goal| Reads::for_observation(program, &plan, compare, &memo, Some(&domain), goal);
        let probe = read(ReaderGoal::Probe(&wanted));
        assert!(probe.deferred);
        assert!(probe.confirmed.is_empty());
        assert!(!probe.uncertain.contains("y"));
        let remaining = ["y"].into();
        let retry = read(ReaderGoal::Activity(&remaining));
        assert!(!retry.deferred);
        assert_eq!(
            retry.uncertain.contains("y") || retry.confirmed.contains("y"),
            live
        );
        let full = read(ReaderGoal::Surplus(&wanted));
        assert!(full.uncertain.is_empty());
        assert!(full.confirmed.contains("x"));
        assert_eq!(full.confirmed.contains("y"), live);
    }
}

#[test]
fn repeated_role_calls_cancel_only_with_the_same_arguments() {
    let library = format!("role t\n{PAIR}");
    for arm in [
        "z*sin(x*1 rad)",
        "exp(z*x/8)/4",
        "z*x*certified_root(u in range(-1,1), u-0.5)/3",
        "z*x*integral(h in range(0,1), exp(h))/12",
        "1/(2+z*x)",
    ] {
        for (difference, live) in [("t(1) - t(1)", false), ("t(1) - t(0)", true)] {
            let proposal = format!(
                "theory model {{ param x in [0,8] predict s = x
                 predict response {{ t(z) = {arm}\n r = {difference} }} }}"
            );
            let summary = audit(&library, &proposal, &[("x", "6")], &[]);
            assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{proposal}");
            let result = &summary.predictive_surplus.baselines["reference"];
            assert!(
                result.unverified_observations.is_empty(),
                "{proposal} {result:?}"
            );
            assert_eq!(result.readers["x"].contains("a"), live, "{proposal}");
            assert!(result.readers["x"].contains("b"));
        }
    }
}

#[test]
fn an_undefined_repeated_call_cannot_prove_cancellation() {
    let library = format!("role t\n{PAIR}");
    for (arm, nonzero_suffices, defined_at_zero) in [
        ("1/(x-z)", true, false),
        ("ln(x-z)", false, false),
        ("sqrt(x-z)", false, true),
    ] {
        let direct = arm.replace('z', "1");
        for (restriction, valid) in [
            ("", false),
            ("where x >= 2", true),
            ("where x > 1", true),
            ("where x >= 1", defined_at_zero),
            ("where x != 1", nonzero_suffices),
            ("where (x-1)^2 > 0", nonzero_suffices),
            ("where -(x-1)^2 < 0", nonzero_suffices),
            ("where (x-1)^2 != 0", nonzero_suffices),
            ("where (x-2)^2 > 0", false),
            ("where x != 2", false),
        ] {
            for prediction in [
                format!("predict r = {direct} - {direct}"),
                format!("def read(z) = {arm}\n predict r = read(1) - read(1)"),
                format!("predict response {{ t(z) = {arm}\n r = t(1) - t(1) }}"),
            ] {
                let proposal = format!(
                    "theory model {{ param x in [0,8] {restriction} predict s = x\n {prediction} }}"
                );
                for (seed, fixed) in [(&[("x", "6")][..], &[][..]), (&[], &[("x", "6")])] {
                    let summary = audit(&library, &proposal, seed, fixed);
                    assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{proposal}");
                    let result = &summary.predictive_surplus.baselines["reference"];
                    assert_eq!(result.readers["x"], ["b".into()].into(), "{proposal}");
                    assert_eq!(
                        result.unverified_observations.contains("a"),
                        !valid,
                        "{proposal}"
                    );
                    assert_eq!(
                        result.status,
                        if valid {
                            SurplusStatus::Accommodation
                        } else {
                            SurplusStatus::Inconclusive
                        },
                        "{proposal}"
                    );
                }
            }
        }
    }
}

#[test]
fn totality_uses_the_comparison_coordinate() {
    for (profile, valid) in [
        ("1/(1+(x-z)*(x-z))", true),
        ("1/(x-z)", false),
        ("1/(x+z)", true),
    ] {
        let library = format!(
            "role epoch
             role response(z: epoch)
             measurement obs: response = 0 +- 1
             theory reference {{ predict response(z) = 0 }}
             theory model extends reference {{ param x in [0,8]
               override predict response(z) = {profile} - {profile} }}
             compare probe: obs ~ model at z = 4 accept chi2 <= 1 by consistency_graph
             scope frozen {{ baseline reference check probe }}"
        );
        let summary = audit(&library, "", &[("x", "6")], &[]);
        assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{profile}");
        let result = &summary.predictive_surplus.baselines["reference"];
        assert_eq!(
            result.unverified_observations.contains("obs"),
            !valid,
            "{profile}"
        );
        assert_eq!(
            summary.unused_parameters.contains(&"x".into()),
            valid,
            "{profile}"
        );
    }
}

#[test]
fn a_domain_proof_for_one_coordinate_does_not_cover_another_row() {
    let library = PAIR
        .replace(
            "measurement a: r = 0 +- 1",
            r#"
          artifact bins: Axes from "rows.json"
          measurement a: Vector[bins, Dimensionless] {
            value 0
            noise gaussian(sigma = 1)
          }"#,
        )
        .replace("predict r = 0", "predict r(z) = 0");
    for (first, second, valid) in [(9, 10, true), (9, 4, false), (4, 9, false)] {
        let rows = serde_json::json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "coordinates",
            "items": [
                {"id": "first", "role": "r", "unit": "Dimensionless", "coordinate": format!("z={first}")},
                {"id": "second", "role": "r", "unit": "Dimensionless", "coordinate": format!("z={second}")}
            ]
        });
        let mut store = MemoryStore::default();
        store.insert_hashed("rows.json", rows.to_string().into_bytes());
        let report = audit_with_modules_and_fixed(
            &[SourceFile::new(
                "proposal.plumb",
                "theory model { param x in [0,8]
              predict r(z) = 1/(x-z) - 1/(x-z) predict s = x }",
            )],
            &BTreeMap::from([(
                "std.referee".into(),
                SourceFile::with_id(FileId(1), "referee.plumb", library.as_str()),
            )]),
            &store,
            "model",
            "frozen",
            Some(&BTreeMap::from([("x".into(), "6".into())])),
            None,
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement);
        let result = &summary.predictive_surplus.baselines["reference"];
        assert_eq!(result.unverified_observations.contains("a"), !valid);
        assert_eq!(result.accommodated_parameters.contains("x"), valid);
    }
}

#[test]
fn total_profiles_and_protected_singularities_still_cancel() {
    for (profile, valid) in [
        ("1/(1+(x-4)*(x-4))", true),
        ("log10(1+(x-4)*(x-4))", true),
        ("sqrt((x-4)*(x-4))", true),
        ("1/sqrt(x/8*(1+0.9)^3+1-x/8)", true),
        ("1/(x*x-8*x+17)", true),
        ("1/(x*x-8*x+14)", false),
        ("if x == 1 then 0 else 1/(x-1)", true),
        ("if 1 != x then 1/(x-1) else 0", true),
        ("if (x-1)^2 == 0 then 0 else 1/(x-1)", true),
        ("if (x-2)^2 == 0 then 0 else 1/(x-1)", false),
        ("if x == 2 then 0 else 1/(x-1)", false),
        ("if x > 1 then ln(x-1) else 0", true),
        ("if x >= 1 then ln(x-1) else 0", false),
        ("if 1 < x < 7 then 1/((x-1)*(7-x)) else 0", true),
        ("if 1 <= x < 7 then 1/((x-1)*(7-x)) else 0", false),
        ("if 1 < x <= 7 then 1/((x-1)*(7-x)) else 0", false),
    ] {
        let proposal = format!(
            "theory model {{ param x in [0,8] def profile = {profile}
             predict r = profile - profile predict s = x }}"
        );
        let summary = audit(PAIR, &proposal, &[("x", "6")], &[]);
        assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{profile}");
        let result = &summary.predictive_surplus.baselines["reference"];
        assert_eq!(result.readers["x"], ["b".into()].into(), "{profile}");
        assert_eq!(
            result.unverified_observations.contains("a"),
            !valid,
            "{profile}"
        );
        assert_eq!(
            result.accommodated_parameters.contains("x"),
            valid,
            "{profile}"
        );
    }
}

#[test]
fn totality_follows_affine_ties_and_every_excluded_point() {
    for (profile, domain, valid) in [
        ("ln(2*y-x+2)", "where x == 2*y", true),
        ("1/(y-x+2)", "where x == 2*y", false),
        ("1/(x-2)", "where y != 1 where x == 2*y", true),
        ("1/(y-1)", "where x == 2*y where x != 2", true),
        ("1/(y-1)", "where x != 1 where x == 2*y", false),
        ("1/(1+(x-y)*(x-y))", "", true),
        ("1/((x-2)*(x-1))", "where x != 1 where x != 2", true),
        ("1/((x-1)*(7-x))", "where 1 < x < 7", true),
        ("1/((x-1)*(7-x))", "where 1 < x <= 7", false),
    ] {
        let proposal = format!(
            "theory model {{ param x in [0,8] param y in [0,8] {domain}
             def profile = {profile} predict r = profile - profile predict s = x }}"
        );
        let summary = audit(PAIR, &proposal, &[("x", "6"), ("y", "3")], &[]);
        assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{proposal}");
        let result = &summary.predictive_surplus.baselines["reference"];
        assert_eq!(result.readers["x"], ["b".into()].into(), "{proposal}");
        assert_eq!(
            result.unverified_observations.contains("a"),
            !valid,
            "{proposal}"
        );
        assert_eq!(
            result.accommodated_parameters.contains("x"),
            valid,
            "{proposal}"
        );
    }
}

#[test]
fn a_domain_gap_cannot_prove_a_parameter_unused_during_a_conflict() {
    for (restriction, valid) in [("", false), ("where x != 1", true)] {
        let proposal = format!(
            "theory model {{ param x in [0,8] {restriction}
             predict r = 1/(x-1) - 1/(x-1) predict s = 0 }}"
        );
        let summary = audit(PAIR, &proposal, &[("x", "6")], &[]);
        assert_eq!(summary.empirical, EmpiricalResult::Conflict);
        assert_eq!(summary.status, AuditStatus::Contradicted);
        assert_eq!(summary.unused_parameters.contains(&"x".to_owned()), valid);
        assert_eq!(
            summary
                .secondary_statuses
                .contains(&AuditStatus::Unaffected),
            valid
        );
    }
}

#[test]
fn a_partial_domain_does_not_erase_a_witnessed_change() {
    for term in [
        "1/(x-1) - 1/(x+1)",
        "ln(x-1) - ln(x+1)",
        "x/8 + (x-1)/(x-1) - 1",
    ] {
        let proposal =
            format!("theory model {{ param x in [0,8] predict r = {term} predict s = x }}");
        let summary = audit(PAIR, &proposal, &[("x", "6")], &[]);
        assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{term}");
        let result = &summary.predictive_surplus.baselines["reference"];
        assert_eq!(result.status, SurplusStatus::OutsideCore, "{term}");
        assert_eq!(
            result.readers["x"],
            ["a".into(), "b".into()].into(),
            "{term}"
        );
        assert!(result.unverified_observations.is_empty());
    }
}

#[test]
fn cancelling_a_partial_factor_keeps_other_readers_and_the_domain_obligation() {
    for term in [
        "0 / (x-1)",
        "(x-1)/(x-1) - 1",
        "1/(x-1) - 1/(x-1)",
        "ln(x-1) - ln(x-1)",
    ] {
        for (restriction, valid) in [("", false), ("where x >= 2", true)] {
            let proposal = format!(
                "theory model {{ param x in [0,8] param y in [0,8] {restriction}
                 predict r = y/8 + ({term}) predict s = x }}"
            );
            let summary = audit(PAIR, &proposal, &[("x", "6"), ("y", "0")], &[]);
            assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{proposal}");
            let result = &summary.predictive_surplus.baselines["reference"];
            assert_eq!(result.readers["x"], ["b".into()].into(), "{proposal}");
            assert_eq!(result.readers["y"], ["a".into()].into(), "{proposal}");
            assert_eq!(
                result.inconclusive_parameters.contains("x"),
                !valid,
                "{proposal}"
            );
            assert_eq!(
                result.unverified_observations.contains("a"),
                !valid,
                "{proposal}"
            );
        }
    }
}

#[test]
fn proving_a_reader_unused_preserves_an_independent_conflict() {
    let proposal = r#"
theory model {
  param x in [0,8]
  predict r = x*(integral(h in range(0,1), exp(h)) - integral(t in range(0,1), exp(t)))
  predict s = 0
}"#;
    let summary = audit(PAIR, proposal, &[], &[]);
    assert_eq!(summary.empirical, EmpiricalResult::Conflict);
    assert_eq!(summary.status, AuditStatus::Contradicted);
    assert_eq!(summary.secondary_statuses, [AuditStatus::Unaffected]);
    assert_eq!(summary.unused_parameters, ["x"]);
}

#[test]
fn integral_identity_respects_binders_bounds_and_captures() {
    let area = "integral(h in range(0,1), exp(h))";
    for (other, live) in [
        ("integral(t in range(0,1), exp(t))", false),
        ("integral(t in range(0,1), exp(t/2))", true),
        ("integral(t in range(0,1/2), exp(t))", true),
        ("integral(t in range(0,1), exp(x/8))", true),
    ] {
        let proposal = format!(
            "theory model {{ param x in [0,8] predict r = x * ({area} - {other})/16 predict s = x }}"
        );
        let summary = audit(PAIR, &proposal, &[("x", "6")], &[]);
        assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{other}");
        let result = &summary.predictive_surplus.baselines["reference"];
        assert!(
            result.unverified_observations.is_empty(),
            "{other} {result:?}"
        );
        assert_eq!(result.readers["x"].contains("a"), live, "{other}");
    }
}

#[test]
fn matching_values_never_identify_two_independent_role_arguments() {
    let proposal = r#"
theory model {
  param x in [0,8]
  param y in [0,8]
  predict s = x
  predict response {
    t(z) = exp(z/8)/4
    r = t(x) - t(y)
  }
}
"#;
    let library = format!("role t\n{PAIR}");
    let equal = &[("x", "6"), ("y", "6")];
    for (seed, fixed) in [(equal.as_slice(), &[][..]), (&[], equal.as_slice())] {
        let summary = audit(&library, proposal, seed, fixed);
        assert_eq!(summary.empirical, EmpiricalResult::Agreement);
        let result = &summary.predictive_surplus.baselines["reference"];
        assert_eq!(result.readers["x"], ["a".into(), "b".into()].into());
        assert_eq!(result.readers["y"], ["a".into()].into());
        assert!(result.unverified_observations.is_empty());
    }
}

#[test]
fn opposing_bounds_and_injective_powers_prove_the_same_tie() {
    for relation in [
        "where x <= y where x >= y",
        "where x <= y <= x",
        "where 2*y <= 2*x where x-y <= 0",
        "where x^3 == y^3",
        "where (x-4)^5 == (y-4)^5",
        "where (x-y)^2 == 0",
    ] {
        for (term, live) in [("x - y", false), ("y/6", true)] {
            let proposal = format!(
                "theory model {{ param x in [0,8] param y in [0,8] {relation} predict r = {term} predict s = x }}"
            );
            let summary = audit(PAIR, &proposal, &[("x", "6"), ("y", "6")], &[]);
            assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{proposal}");
            let result = &summary.predictive_surplus.baselines["reference"];
            assert!(
                result.unverified_observations.is_empty(),
                "{proposal} {result:?}"
            );
            for name in ["x", "y"] {
                assert!(result.readers[name].contains("b"), "{proposal}");
                assert_eq!(result.readers[name].contains("a"), live, "{proposal}");
            }
            assert_eq!(
                result.status,
                if live {
                    SurplusStatus::OutsideCore
                } else {
                    SurplusStatus::Accommodation
                }
            );
        }
    }
}

#[test]
fn a_unique_squared_zero_and_a_multi_branch_constraint_are_distinct() {
    for restriction in [
        "x == 6",
        "(x - 6)^2 == 0",
        "0 == (6 - x)^4",
        "(x - 6)*(x - 6) == 0",
        "2*x*x + 72 == 24*x",
        "(x - 6)^2 <= 0",
        "0 >= (x - 6)^2",
        "-(x - 6)^2 >= 0",
        "12*x >= x*x + 36",
        "x <= 6 where x >= 6",
    ] {
        let proposal = format!(
            "theory model {{ param x in [0,8] where {restriction} predict r = x-6 predict s = x }}"
        );
        let summary = audit(PAIR, &proposal, &[("x", "6")], &[]);
        assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{proposal}");
        assert_eq!(summary.unused_parameters, ["x"], "{proposal}");
        assert_eq!(
            summary.predictive_surplus.status,
            SurplusStatus::NoActiveReaders
        );
    }
    for restriction in [
        "x^2 == y^2",
        "x*x == y*y",
        "x*y == 0",
        "x <= y",
        "(x - 5)^2 == 1",
        "x*x - 12*x + 35 <= 0",
    ] {
        let proposal = format!(
            "theory model {{ param x in [-8,8] param y in [-8,8] where {restriction} predict r = y/8 predict s = x }}"
        );
        let y = if restriction == "x*y == 0" { "0" } else { "6" };
        let summary = audit(PAIR, &proposal, &[("x", "6"), ("y", y)], &[]);
        assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{proposal}");
        assert_eq!(
            summary.predictive_surplus.status,
            SurplusStatus::Inconclusive,
            "{proposal}"
        );
        assert!(summary.unused_parameters.is_empty());
    }
}

#[test]
fn a_product_projection_keeps_the_other_independent_input_fixed() {
    let library = PAIR.replace(
        "reference {",
        "reference { param y in [0,1] param z in [0,8] param w in [0,1]",
    );
    let seed = [("x", "6"), ("y", "0"), ("z", "0"), ("w", "0")];
    for tie in [
        "where z == y*x",
        "where y == w where z == w*x",
        "where 2*w*x == 2*z where w == y",
        "where z == y*x where z <= 1",
        "where z < 1 where 2*z == 2*x*y",
    ] {
        for (outside, live) in [
            ("z/6", true),
            ("z - y*x", false),
            ("y", false),
            ("sin(z*1 rad)", true),
        ] {
            let proposal = format!(
                "theory model extends reference {{ param x in [0,8] {tie} override predict r = {outside} override predict s = x }}"
            );
            let summary = audit(&library, &proposal, &seed, &[]);
            assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{proposal}");
            let result = &summary.predictive_surplus.baselines["reference"];
            assert!(
                result.unverified_observations.is_empty(),
                "{proposal} {result:?}"
            );
            assert!(result.readers["x"].contains("b"), "{proposal}");
            assert_eq!(result.readers["x"].contains("a"), live, "{proposal}");
        }
    }
    // If the image meets the bound only at zero, no open patch remains.
    let touching = "theory model extends reference { param x in [0,8] where z == y*x where z <= 0 override predict r = z/6 override predict s = x }";
    let summary = audit(&library, touching, &seed, &[]);
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    assert_eq!(
        summary.predictive_surplus.status,
        SurplusStatus::Inconclusive
    );
    assert!(summary.unused_parameters.is_empty());
}

#[test]
fn a_product_constraint_cannot_choose_which_candidate_to_eliminate() {
    let proposal = r#"
theory model {
  param x in [0,8]
  param y in [0,1]
  param z in [0,8]
  where z == x*y
  predict r = z/6
  predict s = x
}"#;
    let summary = audit(PAIR, proposal, &[("x", "6"), ("y", "0"), ("z", "0")], &[]);
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    let result = &summary.predictive_surplus.baselines["reference"];
    assert_eq!(result.status, SurplusStatus::Inconclusive);
    assert_eq!(
        result.unverified_observations,
        ["a".into(), "b".into()].into()
    );
    assert!(summary.unused_parameters.is_empty());
}

#[test]
fn boundary_witnesses_vary_only_the_requested_direction() {
    let library = PAIR.replace("reference {", "reference { param y in [0,1]");
    for term in [
        "if y == 0 then x/6 else 0",
        "if x == 6 then (if y == 0 then 1 else 0) else 0",
        "if x*y != 0 then 0 else x/6",
        "if y*x^2 == 0 then x/6 else 0",
    ] {
        for (restriction, live) in [
            ("", true),
            ("where 0 < x < 8", true),
            ("where y > 0", false),
        ] {
            let proposal = format!(
                "theory model extends reference {{ param x in [0,8] {restriction} override predict r = {term} override predict s = x }}"
            );
            let summary = audit(&library, &proposal, &[("x", "6"), ("y", "1")], &[]);
            assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{proposal}");
            let result = &summary.predictive_surplus.baselines["reference"];
            assert!(
                result.unverified_observations.is_empty(),
                "{proposal} {result:?}"
            );
            assert_eq!(result.readers["x"].contains("a"), live, "{proposal}");
            assert!(result.readers["x"].contains("b"));
        }
    }
    let proposal = r#"
theory model extends reference {
    param x in [0,8]
    override predict r = if y == 0 then 1 else (if x*x == 2 then 1 else 0)
    override predict s = x
}"#;
    let summary = audit(&library, proposal, &[("x", "6"), ("y", "1")], &[]);
    let result = &summary.predictive_surplus.baselines["reference"];
    assert_eq!(result.status, SurplusStatus::Inconclusive);
    assert_eq!(result.readers["x"], ["b".into()].into());
    assert_eq!(result.unverified_observations, ["a".into()].into());
}

#[test]
fn quadratic_guard_witnesses_need_an_admissible_interval_and_distinct_outputs() {
    for term in [
        "if (x-4)^2 == 2 then 1 else 0",
        "if 2 != (4-x)*(4-x) then 0 else 1",
        "if x*x - 8*x + 14 == 0 then x/8 else 0",
    ] {
        let proposal = format!(
            "theory model {{ param x in [0,8] where 0 < x < 8 predict r = {term} predict s = x }}"
        );
        for (seed, fixed) in [(&[("x", "6")][..], &[][..]), (&[], &[("x", "6")])] {
            let summary = audit(PAIR, &proposal, seed, fixed);
            assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{proposal}");
            let result = &summary.predictive_surplus.baselines["reference"];
            assert_eq!(result.status, SurplusStatus::OutsideCore, "{proposal}");
            assert_eq!(result.readers["x"], ["a".into(), "b".into()].into());
            assert!(result.unverified_observations.is_empty());
        }
    }

    for (domain, exceptional) in [
        ("where (x-4)^2 != 2", "1"),
        ("where x >= 6", "1"),
        ("", "(x-4)^2 - 2"),
    ] {
        let proposal = format!(
            "theory model {{ param x in [0,8] {domain}
             predict r = if (x-4)^2 == 2 then {exceptional} else 0 predict s = x }}"
        );
        let summary = audit(PAIR, &proposal, &[("x", "6")], &[]);
        assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{proposal}");
        let result = &summary.predictive_surplus.baselines["reference"];
        assert!(!result.readers["x"].contains("a"), "{proposal}");
    }
}

#[test]
fn a_single_irrational_guard_in_the_domain_can_witness_variation() {
    for (guard, exceptional, active) in [
        ("x*x==2", "1", true),
        ("(8-x)^2==2", "1", true),
        ("(x+2)^2==5", "1", true),
        ("(x-10)^2==5", "1", true),
        ("x*x==2", "2*x^2-4", false),
        ("2==(x-4)^2", "(x-4)^2-2", false),
    ] {
        let proposal = format!(
            "theory model {{ param x in [0,8] where 0 < x < 8 predict r=if {guard} then {exceptional} else 0 predict s=x }}"
        );
        let summary = audit(PAIR, &proposal, &[("x", "6")], &[]);
        assert_eq!(summary.empirical, EmpiricalResult::Agreement);
        let result = &summary.predictive_surplus.baselines["reference"];
        assert_eq!(result.readers["x"].contains("a"), active, "{proposal}");
        assert!(result.unverified_observations.is_empty(), "{proposal}");
    }
}
