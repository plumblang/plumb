use plumb::check::{MemoryStore, Report, audit_with_modules};
use plumb::domain::{Disposition, EmpiricalResult, RefusalReason, ScopeCoverage};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

const SURVEY: &str = r#"
role primary
role secondary
role tertiary
measurement low: primary = 0 +- 1 { derived from benchmark.common }
measurement high: secondary = 6 +- 1 { derived from benchmark.common }
measurement extra: tertiary = 0 +- 1
theory atlas { param x in [-10,10] predict primary = x predict secondary = x predict tertiary = x }
compare east: low ~ atlas accept chi2 <= 1 by consistency_graph
compare west: high ~ atlas accept chi2 <= 1 by consistency_graph
compare north: extra ~ atlas accept chi2 <= 1 by consistency_graph
"#;

fn audit(survey: &str, entries: &str) -> Report {
    let referee = format!(
        "import survey (east as dawn, west as dusk, north as noon, low as morning, high as evening, extra as midday)
         scope frozen {{ {entries} }}"
    );
    let report = audit_with_modules(
        &[SourceFile::new(
            "candidate.plumb",
            "import survey (atlas as proposal)",
        )],
        &BTreeMap::from([
            (
                "survey".into(),
                SourceFile::with_id(FileId(1), "survey.plumb", survey),
            ),
            (
                "referee".into(),
                SourceFile::with_id(FileId(2), "referee.plumb", referee),
            ),
        ]),
        &MemoryStore::default(),
        "proposal",
        "frozen",
        None,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn partial(report: &Report, expected: EmpiricalResult) {
    let summary = report.audit_summary.as_ref().unwrap();
    assert_eq!(summary.coverage, ScopeCoverage::Incomplete);
    assert!(summary.tested_domain.witness_obligation.is_none());
    assert_eq!(summary.empirical, expected);
}

const NAMED: &str = "check dawn check dusk check noon";
const JOINT: &str = "frozen::global_joint";

fn assert_exclusion(report: &Report, gate: &str, entries: &str) {
    let joint = &report.findings[gate];
    assert_eq!(joint.disposition.class_key(), "conflict", "{entries}");
    partial(report, EmpiricalResult::Conflict);
    assert_eq!(joint.measures["conflict_cores"], "extra,high");
    let score = joint.measures["chi2_min"].as_interval().unwrap();
    assert_eq!((score.lo.as_str(), score.hi.as_str()), ("18", "18"));
    assert!(!joint.measures.keys().any(|k| k.starts_with("witness.")));
    assert_eq!(joint.observed.len(), 2);
    assert!(joint.comparison_inputs.is_some());
    let blocks = joint.measures["joint.blocks"].as_str().unwrap();
    assert_eq!(blocks.split(',').count(), 2);
    for (id, obs) in blocks.split(',').zip(&joint.observed) {
        let block = &report.findings[id];
        assert_eq!(block.disposition.class_key(), "compared");
        assert_eq!(block.observed, std::slice::from_ref(obs));
        assert!(joint.assumptions.contains(&format!("{id}::box.x")));
    }
    let [excluded] = report.coverage.joint_excluded.as_slice() else {
        panic!("{entries}")
    };
    assert_eq!(report.findings[excluded].observed[0].symbol, "survey.low");
    assert!(!joint.assumptions.contains(&format!("{excluded}::box.x")));
    let reason = joint.measures["joint.excluded"].as_str().unwrap();
    assert!(reason.starts_with(&format!("{excluded}: ")));
    assert!(reason.contains("benchmark.common"));
}

#[test]
fn any_order_of_named_and_inline_checks_retains_the_independent_exclusion() {
    // Only high and extra are both independent and disjoint, requiring x >= 5 and x <= 1.
    let checks = [
        ["check dawn", "check left: morning accept chi2 <= 1"],
        ["check dusk", "check right: evening accept chi2 <= 1"],
        ["check noon", "check last: midday accept chi2 <= 1"],
    ];
    for mask in 0_usize..8 {
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let [a, b, c] = order.map(|i: usize| checks[i][(mask >> i) & 1]);
            for (link, gate) in [
                ("", JOINT),
                (
                    "share witness with companion } scope companion {",
                    "frozen::shared_witness",
                ),
            ] {
                let entries = format!("{a} {b} {link} {c}");
                assert_exclusion(&audit(SURVEY, &entries), gate, &entries);
            }
        }
    }
}

#[test]
fn the_exclusion_has_the_same_evidence_as_the_standalone_pair() {
    let mut report = audit(SURVEY, NAMED);
    let joint = report.findings.get_mut(JOINT).unwrap();
    joint.measures.remove("joint.excluded");
    assert_eq!(
        *joint,
        audit(SURVEY, "check dusk check noon").findings[JOINT]
    );
}

#[test]
fn two_omitted_blocks_can_be_the_only_disjoint_pair() {
    // Both substitutions alone touch the other original at x = 1 or x = -1.
    let survey = SURVEY
        .replace("secondary = 6", "secondary = 2")
        .replace(
            "tertiary = 0 +- 1",
            "tertiary = 0 +- 1 { derived from benchmark.other }
measurement reverse: tertiary = -2 +- 1 { derived from benchmark.other }",
        )
        .replace("north: extra", "north: reverse");
    let report = audit(
        &survey,
        "check dawn check center: midday accept chi2 <= 1 check dusk check noon",
    );
    partial(&report, EmpiricalResult::Conflict);
    let joint = &report.findings[JOINT];
    assert_eq!(joint.measures["conflict_cores"], "high,reverse");
    assert_eq!(report.coverage.joint_excluded, ["frozen::center", "east"]);
    let reason = joint.measures["joint.excluded"].as_str().unwrap();
    assert!(reason.contains("benchmark.common") && reason.contains("benchmark.other"));
}

#[test]
fn duplicate_canonical_rows_keep_both_cuts_and_one_likelihood() {
    let report = audit(
        SURVEY,
        "check left: morning accept chi2 <= 1 check right: midday accept chi2 <= 1
        check also: evening accept chi2 <= 100 check dusk",
    );
    partial(&report, EmpiricalResult::Conflict);
    let joint = &report.findings[JOINT];
    assert_eq!(
        joint.measures["joint.blocks"],
        "frozen::also,frozen::right,west"
    );
    assert_eq!(report.coverage.joint_excluded, ["frozen::left"]);
    assert_eq!(joint.observed.len(), 2);
    assert_eq!(joint.measures["chi2_min"].as_interval().unwrap().lo, "18");
    assert!(!joint.measures.contains_key("q_dmap"));
}

#[test]
fn each_trial_checks_the_actual_domain_measurement_and_budget() {
    let coupled = SURVEY.replace(
        "predict primary = x predict secondary = x",
        "param y in [-10,10] where x == y predict primary = x predict secondary = y",
    );
    let contact = SURVEY.replace("secondary = 6", "secondary = 2");
    for survey in [
        &coupled,
        &contact.replace("high ~ atlas accept chi2 <=", "high ~ atlas accept chi2 <"),
    ] {
        partial(&audit(survey, NAMED), EmpiricalResult::Conflict);
    }
    for survey in [
        coupled.replace("x == y", "x <= y"),
        contact,
        SURVEY.replace(
            "high ~ atlas accept chi2 <= 1",
            "high ~ atlas accept chi2 <= 25",
        ),
        SURVEY
            .replace("secondary = 6", "secondary = 4")
            .replace("tertiary = 0", "tertiary = 2"),
    ] {
        let report = audit(&survey, NAMED);
        partial(&report, EmpiricalResult::Undetermined);
        assert_eq!(report.coverage.joint_excluded, ["west"]);
        assert_eq!(
            report.findings[JOINT].measures["joint.blocks"],
            "east,north"
        );
    }
}

#[test]
fn an_active_control_is_not_a_candidate_likelihood() {
    let control = SURVEY.replace(
        "compare west: high ~ atlas",
        "theory polar { param x in [-10,10] predict secondary = x }
compare west: high ~ polar",
    );
    let report = audit(&control, NAMED);
    assert_eq!(report.findings["west"].disposition.class_key(), "compared");
    assert_eq!(
        report.findings[JOINT].measures["joint.blocks"],
        "east,north"
    );
    assert!(report.coverage.joint_excluded.is_empty());
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Undetermined);
    assert!(summary.tested_domain.witness_obligation.is_none());

    let inactive = audit(SURVEY, "check dawn check noon");
    assert!(!inactive.findings.contains_key("west"));
    assert_eq!(
        inactive.audit_summary.unwrap().empirical,
        EmpiricalResult::Agreement
    );
}

#[test]
fn incomplete_partitions_never_decide_the_scope_tension_cut() {
    let entries = "check left: morning accept chi2 <= 1 check right: midday accept chi2 <= 1 check dusk accept q_dmap <= 0";
    for (high, expected) in [
        (6, EmpiricalResult::Conflict),
        (2, EmpiricalResult::Undetermined),
    ] {
        let report = audit(
            &SURVEY.replace("secondary = 6", &format!("secondary = {high}")),
            entries,
        );
        partial(&report, expected);
        let q = &report.findings["frozen::q_dmap"];
        assert_eq!(q.measures["q_dmap.result"], "unresolved");
        assert!(!q.measures.contains_key("q_dmap"));
    }
}

#[test]
fn completely_dependent_blocks_still_refuse_and_independent_ones_can_agree() {
    let dependent = audit(
        &SURVEY.replace(
            "tertiary = 0 +- 1",
            "tertiary = 0 +- 1 { derived from benchmark.common }",
        ),
        NAMED,
    );
    let joint = &dependent.findings[JOINT];
    assert!(matches!(
        joint.disposition,
        Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence,
            ..
        }
    ));
    assert_eq!(joint.observed.len(), 3);
    assert!(dependent.coverage.joint_excluded.is_empty());
    partial(&dependent, EmpiricalResult::Undetermined);

    let independent = audit(
        &SURVEY
            .replace(" { derived from benchmark.common }", "")
            .replace("secondary = 6", "secondary = 2"),
        NAMED,
    );
    let joint = &independent.findings[JOINT];
    assert_eq!(joint.measures["joint.blocks"], "east,west,north");
    assert_eq!(joint.measures["witness.x"], "1");
    assert!(independent.coverage.joint_excluded.is_empty());
    let summary = independent.audit_summary.unwrap();
    assert_eq!(summary.coverage, ScopeCoverage::Complete);
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    assert_eq!(
        summary.tested_domain.witness_obligation.as_deref(),
        Some("frozen::global_joint")
    );
}
