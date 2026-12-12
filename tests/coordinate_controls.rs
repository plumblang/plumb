use plumb::check::{MemoryStore, Report, audit_with_modules_and_fixed};
use plumb::domain::{Disposition, EmpiricalResult, RefusalReason};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

fn run(
    referee: &str,
    seed: Option<&BTreeMap<String, String>>,
    fixed: Option<&BTreeMap<String, String>>,
) -> Report {
    audit_with_modules_and_fixed(
        &[SourceFile::new(
            "candidate.plumb",
            "import std.referee (model)",
        )],
        &BTreeMap::from([(
            "std.referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", referee),
        )]),
        &MemoryStore::default(),
        "model",
        "frozen",
        seed,
        fixed,
    )
}

fn audit(referee: &str) -> Report {
    let report = run(referee, None, None);
    assert!(
        report.diagnostics.is_empty(),
        "{referee} {:?}",
        report.diagnostics
    );
    report
}

const MIXED: &str = r#"
role duration: s
role epoch: s
role first(z: duration): s
role second(z: epoch): s
measurement a: first = 6 +- 1 s
assumption stat.pub: statistical
inference edge: second {
    noise published_interval(lower = 1 s, upper = 3 s, level = 0.9) assuming stat.pub
}
theory model { param z in [0,10] s predict first(z) = z predict second(z) = z }
compare probe: a ~ model at z in [0,10] s accept chi2 <= 1 by consistency_graph
compare contour: edge ~ model at z in [0,10] s by exclusion_contour
scope frozen { check probe check contour }
"#;

fn parameter_read(study: &str, first: bool) -> String {
    let (role, coordinate) = if first {
        ("first", "duration")
    } else {
        ("second", "epoch")
    };
    study
        .replace(&format!("{role}(z: {coordinate})"), role)
        .replace(&format!("predict {role}(z)"), &format!("predict {role}"))
        .replace(
            if first {
                "a ~ model at z in [0,10] s"
            } else {
                "edge ~ model at z in [0,10] s"
            },
            if first { "a ~ model" } else { "edge ~ model" },
        )
}

#[test]
fn contour_separation_requires_the_same_parameter_on_both_sides() {
    for (join, gate) in [
        ("check contour", "frozen::global_joint"),
        (
            "share witness with aux } scope aux { check contour",
            "frozen::shared_witness",
        ),
    ] {
        let study = MIXED.replace("check contour", join);
        let no_parameters = study.replace("param z in [0,10] s", "");
        let different_units = no_parameters
            .replace("role epoch: s", "role epoch: m")
            .replace("second(z: epoch): s", "second(z: epoch): m")
            .replace("1 s, upper = 3 s", "1 m, upper = 3 m")
            .replace("s by exclusion_contour", "m by exclusion_contour");
        for independent in [
            different_units,
            no_parameters,
            study.clone(),
            study.replace("z: epoch", "z: duration"),
            parameter_read(&study, true),
            parameter_read(&study, false),
        ] {
            let report = audit(&independent);
            assert_eq!(report.findings["probe"].disposition.class_key(), "compared");
            assert_eq!(
                report.findings["contour"].disposition.class_key(),
                "unresolved"
            );
            let joint = &report.findings[gate];
            assert!(
                !joint.measures.contains_key("joint.disjoint_parameter"),
                "{independent}"
            );
            assert_eq!(
                report.audit_summary.unwrap().empirical,
                EmpiricalResult::Undetermined
            );
        }
        let shared = parameter_read(&parameter_read(&study, true), false);
        let report = audit(&shared);
        assert_eq!(
            report.findings[gate].measures["joint.disjoint_parameter"],
            "z"
        );
        assert_eq!(
            report.audit_summary.unwrap().empirical,
            EmpiricalResult::Conflict
        );
    }
}

#[test]
fn a_local_coordinate_does_not_hide_a_different_shared_parameter() {
    let study = parameter_read(MIXED, false)
        .replace("first(z: duration)", "first(t: duration)")
        .replace("first(z) = z", "first(t) = z + t")
        .replace("at z in [0,10] s", "at t in [0,1] s");
    let conflict = audit(&study);
    assert_eq!(
        conflict.findings["frozen::global_joint"].measures["joint.disjoint_parameter"],
        "z"
    );
    assert_eq!(
        conflict.audit_summary.unwrap().empirical,
        EmpiricalResult::Conflict
    );
    let pass = audit(&study.replace("second = z", "second = z - z + 2 s"));
    assert_eq!(
        pass.audit_summary.unwrap().empirical,
        EmpiricalResult::Agreement
    );
    let invalid = audit(&study.replace("at t in [0,1] s", "at t in [0,1] m"));
    assert!(matches!(
        invalid.findings["probe"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::AxisMismatch,
            ..
        }
    ));
    assert_eq!(
        invalid.audit_summary.unwrap().empirical,
        EmpiricalResult::Undetermined
    );
}

#[test]
fn an_explicit_role_argument_does_not_shadow_the_callers_parameter() {
    let study = parameter_read(&parameter_read(MIXED, true), false)
        .replace(
            "role first: s",
            "role helper(z: duration): s\nrole first: s",
        )
        .replace(
            "predict first = z",
            "predict response { helper(z) = z first = z + helper(z = 0 s) }",
        );
    let report = audit(&study);
    assert_eq!(
        report.findings["frozen::global_joint"].measures["joint.disjoint_parameter"],
        "z"
    );
    assert_eq!(
        report.audit_summary.unwrap().empirical,
        EmpiricalResult::Conflict
    );
}
