use crate::support::{Case, rat};
use plumb::check::{Report, audit_with_modules};
use plumb::domain::{AuditStatus, Disposition, RefusalReason};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

const LAB: &str = r#"
role lab.signal: Dimensionless
artifact rows_axis: Axes from "rows.json"
artifact parameters: Axes from "parameters.json"
artifact design: CSV layout matrix from "design.csv" axes parameters, rows_axis
measurement raw: lab.signal = 0 +- 1
"#;

fn axis(id: &str) -> Vec<u8> {
    serde_json::to_vec(&serde_json::json!({
        "schema_version": "plumb.axis_manifest/v1", "id": id,
        "items": [{"id": id, "role": "lab.signal", "unit": "1", "coordinate": ""}]
    }))
    .unwrap()
}

fn lab(source: &str) -> Case {
    Case::inline("referee.plumb", &format!("{LAB}{source}"))
        .with_artifact("rows_axis", axis("raw"))
        .with_artifact("parameters", axis("p"))
        .with_artifact("design", b"1\n".to_vec())
}

fn audit(inputs: &Case, candidate: &str) -> Report {
    let report = audit_with_modules(
        &[SourceFile::new("candidate.plumb", candidate)],
        &BTreeMap::from([(
            "referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", inputs.source()),
        )]),
        &inputs.store(),
        "trial",
        "frozen",
        None,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

const PINNED: &str = r#"
def reading = 4
assumption stat.fit: StatisticalModel "Independent calibration noise."
measurement anchor: lab.signal = reading +- 10 { assuming stat.fit }
fit first: raw ~ linear(design)
  emit (shifted: lab.signal = q["p"] + reading, plain: lab.signal = q["p"])
  view clean(plain)
  by validated_gls
artifact later_rows: Axes from "later.json"
artifact later_design: CSV layout matrix from "later.csv" axes parameters, later_rows
measurement later: lab.signal = 1 +- 1
fit second: later ~ linear(later_design)
  pin p from first.clean
  emit (result: lab.signal = q["p"])
  by validated_gls
"#;

fn pinned(source: &str) -> Case {
    lab(&format!("{PINNED}{source}"))
        .with_artifact("later_rows", axis("later"))
        .with_artifact("later_design", b"1\n".to_vec())
}

#[test]
fn a_clean_projection_cannot_discharge_a_whole_fit_prerequisite() {
    for (checks, target, after, blocker) in [
        ("check first", "first.clean", "after first", "first"),
        (
            "check first check second after first",
            "second.result",
            "",
            "second",
        ),
    ] {
        let inputs = pinned(&format!(
            "scope frozen {{ {checks} check result: {target} accept chi2 <= 9 {after} }}"
        ));
        let report = audit(&inputs, "theory trial { predict lab.signal = 5 }");
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Incomplete
        );
        assert!(report.emitted.contains_key("first.clean"));
        assert!(!report.emitted.contains_key("second.result"));
        let result = &report.findings["frozen::result"];
        assert!(matches!(
            &result.disposition,
            Disposition::Blocked { reason: RefusalReason::BlockedByUpstream, blocked_by: Some(id), .. }
                if id == blocker
        ));
        assert!(result.measures.is_empty());
        assert!(result.assumptions.contains("stat.fit"));
        if blocker == "second" {
            assert!(matches!(
                &report.findings["second"].disposition,
                Disposition::Blocked { reason: RefusalReason::BlockedByUpstream, blocked_by: Some(id), .. }
                    if id == "first"
            ));
        }
    }
}

#[test]
fn only_the_comparison_with_after_requires_the_complete_fit() {
    let checked = pinned(
        r#"
theory trial { predict lab.signal = 5 }
theory zero { predict lab.signal = 0 }
compare standalone: first.clean ~ trial accept chi2 <= 9 by gaussian_ldlt
compare gated: first.clean ~ trial accept chi2 <= 9 by gaussian_ldlt
compare stacked: second.result ~ zero accept chi2 <= 9 by gaussian_ldlt
scope ordered { check first check gated after first }
"#,
    )
    .check();
    checked.assert_clean();
    checked.assert_blocked("first", RefusalReason::UnspecifiedUncertainty);
    let gated = checked.assert_blocked_by("gated", RefusalReason::BlockedByUpstream, "first");
    assert!(gated.assumptions.contains("stat.fit"));
    checked.assert_class("standalone", "conflict");
    checked.assert_class("stacked", "compared");
    for (name, score) in [("standalone", rat(25, 1)), ("stacked", rat(1, 2))] {
        assert_eq!(checked.interval(name, "chi2").lo, score);
        assert_eq!(checked.interval(name, "chi2").hi, score);
        assert!(!checked.finding(name).assumptions.contains("stat.fit"));
    }
}

#[test]
fn a_passing_prerequisite_contributes_its_whole_ledger() {
    let checked = lab(r#"
def reading = 4
measurement reference: lab.signal = reading +- 1
assumption stat.hold: StatisticalModel "Hold the calibration centre fixed."
def nominal = reading fixed from reference assuming stat.hold
fit calibrated: raw ~ linear(design)
  emit (shifted: lab.signal = q["p"] + nominal, plain: lab.signal = q["p"])
  by validated_gls
theory trial { predict lab.signal = 0 }
compare plain: calibrated.plain ~ trial accept chi2 <= 9 by gaussian_ldlt
compare gated: calibrated.plain ~ trial accept chi2 <= 9 by gaussian_ldlt
scope ordered { check calibrated check gated after calibrated }
"#)
    .check();
    checked.assert_clean();
    checked.assert_class("calibrated", "compared");
    checked.assert_class("gated", "compared");
    checked.assert_class("plain", "compared");
    checked.assert_assumptions("gated", &["stat.hold"]);
    checked.assert_assumptions("plain", &[]);
}
