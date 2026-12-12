use plumb::check::{MemoryStore, audit_with_modules};
use plumb::domain::{BaselineAssessment, EmpiricalResult, SurplusStatus};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

const REFEREE: &str = r#"
role first
role second
measurement a: first = 0 +- 1
measurement b: second = 6 +- 1
theory common { param z in [0,8] }
theory reference extends common { predict first = z predict second = z }
theory model extends reference { param x in [0,8] override predict second = x }
compare control: a ~ reference accept chi2 <= 1 by consistency_graph
compare probe: b ~ model accept chi2 <= 1 by consistency_graph
scope frozen {
  baseline reference
  check probe
  check control
}
"#;

fn refit(library: &str) -> BaselineAssessment {
    let report = audit_with_modules(
        &[SourceFile::new("candidate.plumb", "")],
        &BTreeMap::from([(
            "std.referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", library),
        )]),
        &MemoryStore::default(),
        "model",
        "frozen",
        None,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{library}");
    let result = &summary.predictive_surplus.baselines["reference"];
    assert_eq!(result.readers["x"], ["b".to_owned()].into());
    result.clone()
}

#[test]
fn refitting_selected_checks_shares_the_reference_with_required_controls() {
    for selected in ["check probe", "check trial: b accept chi2 <= 1"] {
        for control in [
            "check control",
            "share witness with companion } scope companion { check control",
        ] {
            let library = REFEREE
                .replace("check probe", selected)
                .replace("check control", control);
            let conflict = refit(&library);
            assert_eq!(conflict.status, SurplusStatus::Accommodation, "{library}");
            assert_eq!(conflict.conflict_core, ["a".into(), "b".into()].into());
            assert!(conflict.possible_core.is_empty());
            // The individual minima differ, but both cuts hold throughout [5,6].
            let compatible = refit(&library.replace("first = 0", "first = 5"));
            assert_eq!(compatible.status, SurplusStatus::NoBaselineConflict);
            assert!(compatible.conflict_core.is_empty());
            assert!(compatible.possible_core.is_empty());
        }
    }
}

#[test]
fn a_control_point_cannot_replace_the_declared_reference_box() {
    let pinned = REFEREE.replace("~ reference accept", "~ reference at z = 0 accept");
    for library in [
        pinned.clone(),
        pinned
            .replace("z in [0,8]", "z in [5,8]")
            .replace("predict second = z", "predict second = 6")
            .replace("model extends reference", "model")
            .replace("override predict second", "predict second"),
    ] {
        let result = refit(&library);
        assert_eq!(result.status, SurplusStatus::Inconclusive);
        assert!(result.conflict_core.is_empty());
        assert_eq!(result.possible_core, ["a".into(), "b".into()].into());
    }
    let compatible = pinned
        .replace("first = 0", "first = 6")
        .replace("at z = 0", "at z = 6");
    assert_eq!(refit(&compatible).status, SurplusStatus::NoBaselineConflict);
}

#[test]
fn a_blocked_control_cannot_prove_a_refit_conflict() {
    let library = REFEREE
        .replace(
            "role second",
            "role second\nrole third\nmeasurement c: third = 0 +- 1",
        )
        .replace("predict second = z", "predict second = z predict third = 6")
        .replace(
            "predict second = x",
            "predict second = x override predict third = 0",
        )
        .replace(
            "check control",
            "check prerequisite: c accept chi2 <= 1\n  check control after prerequisite",
        );
    let result = refit(&library);
    assert_eq!(result.status, SurplusStatus::Inconclusive);
    assert_eq!(result.conflict_core, ["c".into()].into());
    assert_eq!(result.possible_core, ["a".into(), "b".into()].into());
}

#[test]
fn a_required_control_is_not_a_likelihood_in_the_selected_q_dmap_partition() {
    // Both selected blocks prefer 6, so Q = 0. Including a would give Q = 24.
    let library = r#"
role first
role second
role third
measurement a: first = 0 +- 1
measurement b: second = 6 +- 1
measurement c: third = 6 +- 1
theory reference { param z in [0,8] predict first = z predict second = z predict third = z }
theory model extends reference { param x in [0,8] override predict second = x override predict third = 6 }
compare control: a ~ reference accept chi2 <= 100 by consistency_graph
scope frozen {
  baseline reference
  check trial: b accept chi2 <= 100
  check extra: c accept chi2 <= 100
  check control
  accept q_dmap <= 1
}
"#;
    assert_eq!(refit(library).status, SurplusStatus::NoBaselineConflict);
}

#[test]
fn controls_keep_their_own_predictions_and_parameter_identity() {
    let library = REFEREE.replace(
        "compare control: a ~ reference",
        "theory other extends common { predict first = z }\ncompare control: a ~ other",
    );
    let conflict = refit(&library);
    assert_eq!(conflict.status, SurplusStatus::Accommodation);
    assert_eq!(conflict.conflict_core, ["a".into(), "b".into()].into());
    for compatible in [
        library.replace("other extends common {", "other { param z in [0,8]"),
        library.replace(
            "other extends common { predict first = z",
            "other extends common { predict first = 6 - z",
        ),
    ] {
        let result = refit(&compatible);
        assert_eq!(
            result.status,
            SurplusStatus::NoBaselineConflict,
            "{compatible}"
        );
        assert!(result.conflict_core.is_empty());
        assert!(result.possible_core.is_empty());
    }
}

#[test]
fn overlapping_enclosures_alone_do_not_certify_one_refit_point() {
    let library = REFEREE.replace(
        "compare control: a ~ reference",
        "theory other extends common { predict first = z - 5 }\ncompare control: a ~ other",
    );
    let uncertain = refit(&library);
    assert_eq!(uncertain.status, SurplusStatus::Inconclusive);
    assert!(uncertain.conflict_core.is_empty());
    assert_eq!(uncertain.possible_core, ["a".into(), "b".into()].into());
    assert_eq!(uncertain.inconclusive_parameters, ["x".into()].into());
}

#[test]
fn matching_one_control_before_another_refit_does_not_certify_the_group() {
    // At (z,y) = (4,4) the reference clears b and c. Refitting a and b can move z
    // to 8. Together a and c require y <= 1 and z <= 5, while b needs z + y >= 7.
    let refit = refit(
        r#"
role first
role second
role third
measurement a: first = 0 +- 1
measurement b: second = 8 +- 1
measurement c: third = 4 +- 1
theory common { param z in [0,8] param y in [0,8] }
theory reference extends common { predict first = y predict second = z+y }
theory other extends common { predict third = z }
theory model { param x in [0,8] predict second = x }
compare control: a ~ reference accept chi2 <= 1 by consistency_graph
compare sibling: c ~ other accept chi2 <= 1 by consistency_graph
scope frozen {
  baseline reference
  check trial: b accept chi2 <= 1
  check control
  check sibling
}
"#,
    );
    assert_eq!(refit.status, SurplusStatus::Inconclusive);
    assert!(refit.conflict_core.is_empty());
    assert_eq!(
        refit.possible_core,
        ["a".into(), "b".into(), "c".into()].into()
    );
}
