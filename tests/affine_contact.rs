use plumb::check::{MemoryStore, Report, audit_with_modules};
use plumb::domain::EmpiricalResult;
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
