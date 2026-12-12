use plumb::check::{MemoryStore, Report, audit_with_modules};
use plumb::domain::EmpiricalResult;
use plumb::evaluate::compare::consistency::{
    SearchBudget, SearchCap, evaluate_consistency_graph_with_budget,
};
use plumb::evaluate::num::{q_from_str, q_int, q_rat};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

fn audit(referee: &str, candidate: &str) -> Report {
    let report = audit_with_modules(
        &[SourceFile::new("candidate.plumb", candidate)],
        &BTreeMap::from([(
            "std.referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", referee),
        )]),
        &MemoryStore::default(),
        "model",
        "frozen",
        None,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

const CONTACT: &str = r#"
role first
role second
measurement a: first = 0 +- 1
measurement b: second = 6 +- 1
scope frozen {
    check left: a accept chi2 <= 1
    check right: b accept chi2 <= 1
}
"#;

#[test]
fn unequal_slopes_meet_at_one_exact_rational_assignment() {
    for (scale, witness) in [(1, "1"), (3, "1/3"), (-7, "-1/7")] {
        let candidate = format!(
            "theory model {{ param x in [-10,10] predict first = ({scale})*x predict second = 3*({scale})*x + 2 }}"
        );
        let report = audit(CONTACT, &candidate);
        let joint = &report.findings["frozen::global_joint"];
        assert_eq!(joint.disposition.class_key(), "compared", "{joint:?}");
        assert_eq!(joint.measures["witness.x"], witness);
        assert_eq!(
            report.audit_summary.unwrap().empirical,
            EmpiricalResult::Agreement
        );
    }
}

#[test]
fn touching_open_cuts_exclude_the_entire_box() {
    let candidate = "theory model { param x in [-10,10] predict first = x predict second = x }";
    for cut in ["< 9", "<= 9"] {
        let referee = CONTACT.replace("<= 1", "<= 9").replacen("<= 9", cut, 1);
        let report = audit(&referee, candidate);
        let joint = &report.findings["frozen::global_joint"];
        if cut == "< 9" {
            assert_eq!(joint.disposition.class_key(), "conflict", "{joint:?}");
            assert_eq!(joint.measures["conflict_cores"], "a,b");
            assert_eq!(
                report.audit_summary.unwrap().empirical,
                EmpiricalResult::Conflict
            );
        } else {
            assert_eq!(joint.measures["witness.x"], "3");
        }
    }
}

#[test]
fn a_scalar_exclusion_keeps_the_joint_minimum_outside_the_passing_slab() {
    let study = r#"
role first
role second
measurement a: first = 0 +- 1
measurement b: second = 16 +- 1
theory model { param x in [0,8] predict first = x predict second = x^2 }
compare trial: a,b ~ model
    accept a.chi2 <= 1
    accept b.chi2 <= 1
    by consistency_graph
"#;
    let prepared = plumb::check::prepare(
        &[SourceFile::new("trial.plumb", study)],
        &BTreeMap::new(),
        &MemoryStore::default(),
        None,
    )
    .unwrap();
    let program = &prepared.program;
    // The first cut forces x <= 1, where the second score is at least 225.
    // Over the full domain x² + (16 - x²)² = (x² - 31/2)² + 63/4.
    for (nodes, floor) in [(1, 0), (4, 0), (5, 4)] {
        let search = SearchBudget::default()
            .with_limit(SearchCap::BbNodes, nodes)
            .unwrap();
        let joint = evaluate_consistency_graph_with_budget(
            program,
            &program.resolved.compares["trial"],
            &search,
        );
        assert_eq!(joint.disposition.class_key(), "conflict", "{joint:?}");
        assert_eq!(joint.measures["conflict_cores"], "a,b");
        for key in ["chi2_min", "q_dmap"] {
            let bounds = joint.measures[key].as_interval().unwrap();
            let lo = q_from_str(&bounds.lo).unwrap();
            let hi = q_from_str(&bounds.hi).unwrap();
            assert!(lo >= q_int(floor) && lo <= q_rat(63, 4), "{key} {bounds:?}");
            assert!(hi >= q_rat(63, 4) && hi <= q_int(16), "{key} {bounds:?}");
            assert_eq!(joint.measures["core.chi2_min.lo"].as_rational(), Some(lo));
        }
    }
}

#[test]
fn a_contact_must_satisfy_the_model_and_the_uncertainty_contract() {
    let candidate = "theory model { param x in [-10,10] predict first = x predict second = 3*x+2 }";
    let missing = audit(
        &CONTACT.replace(
            "measurement a: first = 0 +- 1",
            "inference a: first { value 0 }",
        ),
        candidate,
    );
    assert_eq!(
        missing.audit_summary.unwrap().empirical,
        EmpiricalResult::Undetermined
    );
    let restricted = audit(
        CONTACT,
        &candidate.replace("] predict", "] where x < 1 predict"),
    );
    assert_eq!(
        restricted.audit_summary.unwrap().empirical,
        EmpiricalResult::Conflict
    );
}

const FREE: &str = r#"
role first
role second
bounded drift: abs(delta) <= inf
measurement a: first = 10 +- 1 { shared drift along 1 }
measurement b: second = -10 +- 1 { shared drift along 1 }
scope frozen {
    check left: a accept chi2 <= 1
    check right: b accept chi2 <= 1
}
"#;

const FIXED: &str = "theory model { predict first = 0 predict second = 0 }";

#[test]
fn one_unbounded_offset_cannot_shift_opposite_readings_in_the_same_direction() {
    for linked in [false, true] {
        let referee = if linked {
            FREE.replace(
                "check right:",
                "share witness with companion } scope companion { check right:",
            )
        } else {
            FREE.to_owned()
        };
        let report = audit(&referee, FIXED);
        let id = if linked {
            "frozen::shared_witness"
        } else {
            "frozen::global_joint"
        };
        let joint = &report.findings[id];
        assert_eq!(joint.disposition.class_key(), "conflict", "{joint:?}");
        let score = joint.measures["chi2_min"].as_interval().unwrap();
        assert_eq!((&score.lo[..], &score.hi[..]), ("200", "200"));
        assert_eq!(
            report.audit_summary.unwrap().empirical,
            EmpiricalResult::Conflict
        );
        for compatible in [
            referee.replace("-10 +- 1", "10 +- 1"),
            referee.replace(
                "-10 +- 1 { shared drift along 1",
                "-10 +- 1 { shared drift along -1",
            ),
        ] {
            let report = audit(&compatible, FIXED);
            assert_eq!(
                report.audit_summary.unwrap().empirical,
                EmpiricalResult::Undetermined
            );
        }
    }
}

#[test]
fn separate_free_offsets_and_additional_noise_prevent_a_false_exclusion() {
    for library in [
        FREE.replace(
            "measurement b:",
            "bounded other: abs(delta) <= inf\nmeasurement b:",
        )
        .replace("-10 +- 1 { shared drift", "-10 +- 1 { shared other"),
        FREE.replace(
            "measurement b:",
            "bounded local: abs(delta) <= 22\nmeasurement b:",
        )
        .replace("-10 +- 1 {", "-10 +- 1 { shared local along 1 "),
        FREE.replace(
            "measurement b:",
            "nuisance local: Dimensionless ~ gaussian(sigma = 22)\nmeasurement b:",
        )
        .replace("-10 +- 1 {", "-10 +- 1 { shared local along 1 "),
    ] {
        let report = audit(&library, FIXED);
        assert_eq!(
            report.audit_summary.unwrap().empirical,
            EmpiricalResult::Undetermined,
            "{library}"
        );
    }
}

#[test]
fn shared_shift_support_respects_strict_cuts_and_confounded_rows() {
    // The necessary intervals are [9,11] and [11,13]. Their common endpoint
    // disproves neither reading, but excluding that endpoint rules out the pair.
    let touching = FREE.replace("-10 +- 1", "12 +- 1");
    assert_eq!(
        audit(&touching, FIXED).audit_summary.unwrap().empirical,
        EmpiricalResult::Undetermined
    );
    for referee in [
        touching.replacen("chi2 <=", "chi2 <", 1),
        touching.replace("right: b accept chi2 <=", "right: b accept chi2 <"),
    ] {
        assert_eq!(
            audit(&referee, FIXED).audit_summary.unwrap().empirical,
            EmpiricalResult::Conflict
        );
    }
    let confounded = FREE
        .replace(
            "measurement b:",
            "bounded other: abs(delta) <= inf\nmeasurement b:",
        )
        .replace("-10 +- 1 {", "-10 +- 1 { shared other along 1 ");
    assert_eq!(
        audit(&confounded, FIXED).audit_summary.unwrap().empirical,
        EmpiricalResult::Undetermined
    );
}

const INTERVAL: &str = r#"
role distance
assumption stat.published: statistical
inference endpt: distance {
    noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.published
}
theory model { param x in [-10,10] predict distance = EXPRESSION }
compare named: endpt ~ model by exclusion_contour
scope frozen { check ENTRY }
"#;

#[test]
fn a_contour_uses_one_parameter_value_at_every_occurrence() {
    for (entry, id) in [
        ("named", "named"),
        ("edge: endpt by exclusion_contour", "frozen::edge"),
    ] {
        for (expr, class) in [
            ("x - x + 2", "compared"),
            ("2 + 3*x - x*3 + x/10", "compared"),
            ("x + 4 - x", "conflict"),
            ("x", "unresolved"),
        ] {
            let study = INTERVAL.replace("ENTRY", entry).replace("EXPRESSION", expr);
            let report = audit(&study, "");
            let endpoint = &report.findings[id];
            assert_eq!(
                endpoint.disposition.class_key(),
                class,
                "{study}: {endpoint:?}"
            );
            if expr == "x - x + 2" {
                assert_eq!(endpoint.measures["predicted"], "2");
            }
        }
        let pole = INTERVAL
            .replace("ENTRY", entry)
            .replace("EXPRESSION", "x/x + 1");
        let report = audit(&pole, "");
        assert_eq!(
            report.audit_summary.unwrap().empirical,
            EmpiricalResult::Undetermined
        );
    }
}

const MIXED: &str = r#"
role first
role second
assumption stat.published: statistical
inference endpt: second {
    noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.published
}
measurement a: first = 6 +- 1
theory model { param x in [-10,10] predict first = x predict second = EXPRESSION }
compare named: endpt ~ model by exclusion_contour
compare probe: a ~ model accept chi2 <= 1 by consistency_graph
scope frozen {
    check DATA
    check ENTRY
}
"#;

#[test]
fn a_disjoint_contour_excludes_a_common_assignment_without_inventing_a_likelihood() {
    for entry in ["named", "edge: endpt by exclusion_contour"] {
        for data in ["probe", "signal: a accept chi2 <= 1"] {
            let study = MIXED.replace("ENTRY", entry).replace("DATA", data);
            for (separator, id) in [
                ("check ", "frozen::global_joint"),
                (
                    "share witness with other } scope other { check ",
                    "frozen::shared_witness",
                ),
            ] {
                let study = study.replace(
                    &format!("    check {entry}"),
                    &format!("    {separator}{entry}"),
                );
                for expression in ["x", "4 - x"] {
                    let report = audit(&study.replace("EXPRESSION", expression), "");
                    let joint = &report.findings[id];
                    assert_eq!(
                        joint.disposition.class_key(),
                        "conflict",
                        "{study} {joint:?}"
                    );
                    assert_eq!(joint.measures["joint.disjoint_parameter"], "x");
                    assert_eq!(joint.observed.len(), 2);
                    assert!(joint.assumptions.contains("stat.published"));
                    assert!(!joint.measures.contains_key("witness.x"));
                    assert_eq!(
                        report.audit_summary.unwrap().empirical,
                        EmpiricalResult::Conflict
                    );
                }
            }
        }
    }
}

#[test]
fn contour_projections_enclose_all_values_of_the_other_parameters() {
    let study = MIXED
        .replace("DATA", "probe")
        .replace("ENTRY", "named")
        .replace("predict first", "param y in [-4,0] predict first")
        .replace("EXPRESSION", "x + y");
    let report = audit(&study, "");
    let bounds = report.findings["named"].measures["param.x"]
        .as_interval()
        .unwrap();
    assert_eq!((&bounds.lo[..], &bounds.hi[..]), ("1", "7"));
    assert_eq!(
        report.audit_summary.unwrap().empirical,
        EmpiricalResult::Undetermined
    );
    let aligned = audit(&study.replace("[-4,0]", "[0,1]"), "");
    assert_eq!(
        aligned.audit_summary.unwrap().empirical,
        EmpiricalResult::Conflict
    );
    let touching = audit(&study.replace("x + y", "x - 2"), "");
    assert_eq!(
        touching.audit_summary.unwrap().empirical,
        EmpiricalResult::Undetermined
    );
}
