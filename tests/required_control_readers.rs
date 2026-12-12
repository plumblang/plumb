use plumb::check::{MemoryStore, Report, audit_with_modules_and_fixed};
use plumb::domain::{BaselineAssessment, EmpiricalResult, SurplusStatus};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

const STUDY: &str = r#"
role r
role s
role t
measurement a: r = 0 +- 1
measurement b: s = 6 +- 1
measurement c: t = 0 +- 1
theory common { param y in [0,1] }
theory reference extends common { predict r=0 predict s=0 }
theory model extends reference {
    param x in [0,8]
    override predict r=x*y/8
    override predict s=x
}
theory control extends common { RESTRICT predict t=y }
compare other: c ~ control accept chi2 <= 1 by consistency_graph
scope frozen { baseline reference check trial: a,b accept chi2 <= 1 check other }
"#;

fn run(source: &str, y: Option<&str>, fix_x: bool) -> Report {
    let point = |name: &str, value: &str| (name.to_owned(), value.to_owned());
    let mut seed = BTreeMap::new();
    if let Some(y) = y {
        seed.insert("y".to_owned(), y.to_owned());
    }
    let fixed = fix_x.then(|| BTreeMap::from([point("x", "6")]));
    if !fix_x {
        seed.insert("x".to_owned(), "6".to_owned());
    }
    run_at(source, seed, fixed)
}

type Point = BTreeMap<String, String>;

fn run_at(source: &str, seed: Point, fixed: Option<Point>) -> Report {
    let report = audit_with_modules_and_fixed(
        &[SourceFile::new("proposal.plumb", "")],
        &BTreeMap::from([(
            "std.referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", source),
        )]),
        &MemoryStore::default(),
        "model",
        "frozen",
        (!seed.is_empty()).then_some(&seed),
        fixed.as_ref(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn assess(source: &str, y: Option<&str>, fix_x: bool) -> BaselineAssessment {
    let summary = run(source, y, fix_x).audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{source}");
    summary.predictive_surplus.baselines["reference"].clone()
}

fn readers(result: BaselineAssessment, reads_a: bool) {
    assert!(result.unverified_observations.is_empty(), "{result:?}");
    assert!(result.readers["x"].contains("b"), "{result:?}");
    assert_eq!(result.readers["x"].contains("a"), reads_a, "{result:?}");
}

#[test]
fn shared_restrictions_apply_in_the_declaring_theory_including_linked_scopes() {
    for linkage in [
        "check other",
        "share witness with companion } scope companion { check other",
    ] {
        let study = STUDY
            .replace("check other", linkage)
            .replace("param x", "def cutoff=1 param x");
        for restriction in [
            "where y == 0",
            "where y^2 == 0",
            "def cutoff=0 where y == cutoff",
        ] {
            let source = study.replace("RESTRICT", restriction);
            let result = assess(&source, Some("0"), false);
            assert_eq!(result.status, SurplusStatus::Accommodation, "{source}");
            readers(result, false);
        }
    }
}

#[test]
fn neither_an_optimum_nor_an_unrelated_namesake_restricts_variation() {
    let independent = STUDY.replace(
        "control extends common { RESTRICT",
        "control { param y in [0,1] where y==0",
    );
    for (source, y) in [
        (independent, "0"),
        (STUDY.replace("RESTRICT", ""), "0"),
        (
            STUDY
                .replace("RESTRICT", "where y==1")
                .replace("c: t = 0", "c: t = 1"),
            "1",
        ),
    ] {
        let result = assess(&source, Some(y), false);
        assert_eq!(result.status, SurplusStatus::OutsideCore, "{source}");
        readers(result, true);
    }
}

const AXES: &str = r#"
role r
role s
role t
measurement a: r = 0 +- 1
measurement b: s = 6 +- 1
measurement c: t = 6 +- 1
theory common { param x in [0,8] OTHER }
theory reference { predict r=0 predict s=0 }
theory model extends common { predict r=TERM predict s=x }
theory control extends common { RESTRICT }
compare other: c ~ control accept chi2 <= 1 by consistency_graph
scope frozen { baseline reference check trial: a,b accept chi2 <= 1 check other }
"#;

#[test]
fn a_control_tie_can_either_introduce_or_cancel_a_reader() {
    let study = AXES
        .replace("OTHER", "param y in [0,8]")
        .replace("RESTRICT", "where x==y predict t=(x+y)/2");
    for (term, live) in [("y/8", true), ("(x-y)/8", false)] {
        readers(assess(&study.replace("TERM", term), Some("6"), false), live);
    }
}

#[test]
fn a_shared_bound_excludes_an_exceptional_guard_even_for_fixed_sensitivity() {
    let study = AXES
        .replace("OTHER", "")
        .replace("TERM", "if (x-4)^2==2 then 1 else 0");
    for fixed in [false, true] {
        readers(
            assess(
                &study.replace("RESTRICT", "where x>=6 predict t=x"),
                None,
                fixed,
            ),
            false,
        );
        readers(
            assess(&study.replace("RESTRICT", "predict t=x"), None, fixed),
            true,
        );
    }
}

#[test]
fn an_unknown_projection_cannot_establish_an_independent_reader() {
    let study = STUDY.replace("RESTRICT", "param u in [0,1] where y==u where u==0");
    let result = assess(&study, Some("0"), false);
    assert!(result.unverified_observations.contains("a"), "{result:?}");
    assert_eq!(result.status, SurplusStatus::Inconclusive);
}

#[test]
fn explicit_control_points_and_boxes_have_the_same_support_as_hard_constraints() {
    for bound in ["at y=0", "at y in [0,0]", "at y in [0,1]"] {
        let study = STUDY
            .replace("RESTRICT", "")
            .replace("~ control ", &format!("~ control {bound} "));
        readers(assess(&study, Some("0"), false), bound == "at y in [0,1]");
        let independent = study.replace("control extends common {", "control { param y in [0,1]");
        readers(assess(&independent, Some("0"), false), true);
    }
}

#[test]
fn shared_checks_can_certify_a_second_optimum_of_a_required_control() {
    for bound in ["", "where x==y"] {
        let study = AXES
            .replace("OTHER", "param y in [0,8]")
            .replace("RESTRICT", "predict t=(x+y)/2")
            .replace("TERM", "(x-y)/8")
            .replace("predict r=(x-y)/8", &format!("{bound} predict r=(x-y)/8"));
        let report = run(&study, Some("6"), false);
        for id in ["other", "frozen::trial", "frozen::global_joint"] {
            let measures = &report.findings[id].measures;
            assert_eq!(measures["chi2"], "0");
            for key in ["witness.x", "witness.y"] {
                assert_eq!(measures[key], "6");
            }
        }
        let summary = report.audit_summary.unwrap();
        assert_eq!(
            summary.tested_domain.witness_obligation.as_deref(),
            Some("frozen::global_joint")
        );
        readers(
            summary.predictive_surplus.baselines["reference"].clone(),
            bound.is_empty(),
        );
    }
}

#[test]
fn the_candidate_point_cannot_replace_a_control_exclusion_or_a_better_optimum() {
    let study = AXES
        .replace("OTHER", "param y in [0,8]")
        .replace("RESTRICT", "predict t=(x+y)/2")
        .replace("TERM", "(x-y)/8")
        .replace(
            "model extends common {",
            "model extends common { where x==y",
        );
    for (control, outcome) in [("1", "compared"), ("20", "conflict")] {
        let report = run(
            &study.replace("c: t = 6", &format!("c: t = {control}")),
            Some("6"),
            false,
        );
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Undetermined);
        assert_eq!(report.findings["other"].disposition.class_key(), outcome);
        if outcome == "conflict" {
            assert_eq!(summary.status, plumb::domain::AuditStatus::Contradicted);
        }
        assert!(summary.tested_domain.witness_obligation.is_none());
        let control = &report.findings["other"].measures;
        assert_ne!(control.get("witness.x").and_then(|v| v.as_str()), Some("6"));
    }
}

#[test]
fn a_product_projection_preserves_the_guard_domain() {
    let study = STUDY
        .replace(
            "reference extends common {",
            "reference extends common { param z in [0,8]",
        )
        .replace("param x in [0,8]", "param x in [0,8] where z == x*y")
        .replace(
            "override predict r=x*y/8",
            "override predict r=if (x-4)^2==2 then y else 0",
        );
    // z is a derived coordinate. The guard becomes reachable as soon as the
    // inherited control allows y > 0, even though its best fit still uses zero.
    for (bound, live) in [("", true), ("where y==0", false), ("where y>=0", true)] {
        let source = study.replace("RESTRICT", bound);
        let seed = BTreeMap::from([
            ("x".into(), "6".into()),
            ("y".into(), "0".into()),
            ("z".into(), "0".into()),
        ]);
        let report = run_at(&source, seed, None);
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement);
        readers(
            summary.predictive_surplus.baselines["reference"].clone(),
            live,
        );
    }
}
