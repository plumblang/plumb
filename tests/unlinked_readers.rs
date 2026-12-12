use plumb::check::{MemoryStore, Report, audit_with_modules_and_fixed};
use plumb::domain::{AuditStatus, EmpiricalResult, SurplusStatus};
use plumb::syntax::diag::Code;
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

const REFEREE: &str = r#"
role r
role s
measurement a: r = 0 +- 1
measurement b: s = 0 +- 1
theory reference { param y in [0,1] predict r = 0 }
theory model extends reference { param x in [0,8] predict s = y*x/6 }
compare probe: b ~ model at y = 0 accept chi2 <= 1 by consistency_graph
scope frozen { baseline reference check first: a accept chi2 <= 1 }
scope other { baseline reference check probe }
"#;

fn audit(source: &str, scope: &str, seed: Option<&str>, fixed: Option<&str>) -> Report {
    let point = |y: &str| BTreeMap::from([("y".to_owned(), y.to_owned())]);
    audit_with_modules_and_fixed(
        &[SourceFile::new("proposal.plumb", "")],
        &BTreeMap::from([(
            "std.referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", source),
        )]),
        &MemoryStore::default(),
        "model",
        scope,
        seed.map(point).as_ref(),
        fixed.map(point).as_ref(),
    )
}

fn at(binding: &str) -> String {
    REFEREE.replace("at y = 0", &format!("at {binding}"))
}

fn check(source: &str, seed: Option<&str>, fixed: Option<&str>, unused: &[&str]) {
    let report = audit(source, "frozen", seed, fixed);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.findings.len(), 1);
    assert!(report.findings.contains_key("frozen::first"));
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    assert_eq!(summary.complexity.free_parameters, 1);
    assert!(
        summary
            .tested_domain
            .unprobed
            .iter()
            .any(|name| name == "x")
    );
    assert_eq!(
        summary.predictive_surplus.status,
        SurplusStatus::NoActiveReaders
    );
    assert_eq!(summary.unused_parameters, unused, "{source}");
    let expected = if unused.is_empty() {
        AuditStatus::Consistent
    } else {
        AuditStatus::Unaffected
    };
    assert_eq!(summary.status, expected);
}

#[test]
fn each_unlinked_comparison_uses_its_own_parameter_slice() {
    for prediction in [
        "y*x/6",
        "if y == 0 then 0 else x/6",
        "certified_root(u in range(-1,1), u - 0.5)*x*y/3",
    ] {
        let source = REFEREE.replace("y*x/6", prediction);
        check(&source, None, None, &["x"]);
        check(&source.replace("at y = 0", "at y = 1"), None, None, &[]);
    }
    let both = REFEREE.replace("check probe", "check probe check live");
    let both =
        format!("{both}\ncompare live: b ~ model at y = 1 accept chi2 <= 1 by consistency_graph");
    check(&both, None, None, &[]);
    check(&REFEREE.replace("y*x/6", "x"), None, None, &[]);
}

#[test]
fn an_unlinked_box_respects_fixed_inputs_and_ignores_search_seeds() {
    let source = at("y in [0,1]");
    check(&source, Some("0"), None, &[]);
    check(&at("y in [0,1] witness x = 6, y = 0"), None, None, &[]);
    check(&source, None, Some("0"), &["x"]);
    check(&source, None, Some("1"), &[]);
    check(REFEREE, None, Some("1"), &["x"]);
    check(&at("y = 1"), None, Some("0"), &["x"]);
    check(&at("y in [0,0]"), None, None, &["x"]);
    let restricted = at("y in [0,1/2]").replace("y*x/6", "if y <= 1/2 then 0 else x/6");
    check(&restricted, None, None, &["x"]);
}

#[test]
fn probing_a_fixed_parameter_keeps_the_other_coordinates_held() {
    for point in ["x = 6", "x in [6,6]"] {
        check(&at(point), None, Some("0"), &["x"]);
        check(&at(point), None, Some("1"), &[]);
        check(&at(&format!("{point}, y = 0")), None, None, &["x"]);
    }
}

#[test]
fn selecting_the_named_slice_still_requires_a_matching_audit_domain() {
    let mismatch = audit(REFEREE, "other", None, None);
    assert!(mismatch.audit_summary.is_none());
    assert!(
        mismatch
            .diagnostics
            .iter()
            .any(|d| d.code == Code::UnexpectedToken && d.message.contains("different domain"))
    );
    let matched = audit(REFEREE, "other", None, Some("0"));
    assert!(matched.diagnostics.is_empty(), "{:?}", matched.diagnostics);
    assert_eq!(matched.audit_summary.unwrap().unused_parameters, ["x"]);
}
