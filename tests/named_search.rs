use plumb::check::{MemoryStore, Report, audit_with_modules};
use plumb::domain::{AdmissionStatus, EmpiricalResult, ScopeCoverage};
use plumb::runner::{AuditSelection, RunOptions, lock_dir, modules::CheckCache, run_audit_in};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;
use std::fs;

const STUDY: &str = r#"
role r
role s
role t
measurement a: r = 0 +- 1
measurement b: s = 2 +- 1
measurement c: t = 0 +- 1
theory model { param x in [0,8] predict r = x predict s = x predict t = x }
compare first: a ~ model accept chi2 <= 1 by consistency_graph
compare second: b ~ model accept chi2 <= 1 by consistency_graph
compare third: c ~ model accept chi2 <= 1 by consistency_graph
scope unused { check third }
scope frozen { check first check second }
"#;

fn run(source: &str) -> Report {
    let report = audit_with_modules(
        &[SourceFile::new(
            "candidate.plumb",
            "import std.referee (model as proposal)",
        )],
        &BTreeMap::from([(
            "std.referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", source),
        )]),
        &MemoryStore::default(),
        "proposal",
        "frozen",
        None,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

#[test]
fn selected_names_preserve_the_joint_fit_and_its_empirical_inputs() {
    for (entries, joint) in [
        ("check first check second", "frozen::global_joint"),
        ("check second check first", "frozen::global_joint"),
        (
            "check first\n share witness with other } scope other { check second",
            "frozen::shared_witness",
        ),
    ] {
        let named = STUDY.replace("check first check second", entries).replace(
            "scope frozen {",
            "scope frozen { limit free_parameters <= 0\n",
        );
        let direct = named
            .replace("check first", "check left: a accept chi2 <= 1")
            .replace("check second", "check right: b accept chi2 <= 1");
        let expected = run(&direct);
        for source in [
            named.clone(),
            named.replace("check first", "check left: a accept chi2 <= 1"),
        ] {
            let report = run(&source);
            assert!(!report.findings.contains_key("third"));
            let summary = report.audit_summary.unwrap();
            assert_eq!(summary.empirical, EmpiricalResult::Agreement);
            assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
            assert_eq!(
                summary.tested_domain.witness_obligation.as_deref(),
                Some(joint)
            );
            let actual = &report.findings[joint];
            assert_eq!(actual.measures["witness.x"], "1");
            assert_eq!(actual.measures["chi2_min"].as_interval().unwrap().lo, "2");
            assert_eq!(actual.observed, expected.findings[joint].observed);
            assert!(actual.comparison_inputs.is_some());
            assert_eq!(
                actual.comparison_inputs,
                expected.findings[joint].comparison_inputs
            );
        }
    }
}

#[test]
fn a_named_marginal_cut_is_not_a_budget_for_the_full_block() {
    // a requires x <= 1, b requires x >= 2. The loose joint budget alone admits x = 1.
    let source = STUDY.replace("b: s = 2", "b: s = 3").replace(
        "second: b ~ model accept chi2 <= 1",
        "second: b, c ~ model accept chi2 <= 100 accept b.chi2 <= 1",
    );
    let conflict = run(&source);
    for id in ["first", "second"] {
        assert_eq!(conflict.findings[id].disposition.class_key(), "compared");
    }
    let joint = "frozen::global_joint";
    assert_eq!(conflict.findings[joint].disposition.class_key(), "conflict");
    assert_eq!(
        conflict.audit_summary.unwrap().empirical,
        EmpiricalResult::Conflict
    );
    let pass = run(&source.replace("accept b.chi2 <= 1", "accept b.chi2 <= 9"));
    assert_eq!(
        pass.audit_summary.unwrap().empirical,
        EmpiricalResult::Agreement
    );
    assert_ne!(
        conflict.findings[joint].comparison_inputs,
        pass.findings[joint].comparison_inputs
    );
}

#[test]
fn a_shift_on_the_observation_and_prediction_has_one_signed_value() {
    let source = r#"
role r
role s
assumption calibration.drift: calibration
bounded drift: abs(delta) <= 8 assuming calibration.drift
measurement a: r = 4 +- 1 { shared drift along 1 }
measurement b: s = -4 +- 1
theory model { predict r = 0 predict s = 0 shared drift along 1 }
compare first: a ~ model accept chi2 <= 1 by consistency_graph
compare second: b ~ model accept chi2 <= 1 by consistency_graph
scope frozen { check first share witness with other }
scope other { check first check second }
"#;
    let pass = run(source);
    let joint = "frozen::shared_witness";
    assert_eq!(
        pass.findings[joint].measures["joint.blocks"],
        "first,second"
    );
    assert_eq!(
        pass.findings[joint].measures["witness.systematic.drift"],
        "4"
    );
    assert!(
        pass.findings[joint]
            .assumptions
            .contains("calibration.drift")
    );
    assert_eq!(
        pass.audit_summary
            .unwrap()
            .tested_domain
            .witness_obligation
            .as_deref(),
        Some(joint)
    );
    let fail = run(&source.replace("s = -4", "s = 4"));
    assert_eq!(fail.findings[joint].disposition.class_key(), "conflict");
    assert_eq!(
        fail.audit_summary.unwrap().empirical,
        EmpiricalResult::Conflict
    );
}

#[test]
fn q_dmap_uses_only_the_independent_candidate_partition() {
    let selection = STUDY.replace("check first check second",
        "check left: a accept chi2 <= 100\n check right: b accept chi2 <= 100\n check third\n accept q_dmap <= 2");
    let control = selection.replace(
        "compare third: c ~ model",
        "theory control { param x in [0,8] predict t = x }\ncompare third: c ~ control",
    );
    let overlap = selection.replace("compare third: c", "compare third: a");
    for (source, outcome, value) in [
        (selection, "conflict", Some("8/3")),
        (control, "passed", Some("2")),
        (overlap, "unresolved", None),
    ] {
        let report = run(&source);
        let measures = &report.findings["frozen::q_dmap"].measures;
        assert_eq!(measures["q_dmap.result"], outcome);
        let score = measures.get("q_dmap").map(|v| v.as_interval().unwrap());
        assert_eq!(score.map(|v| v.lo.as_str()), value);
        assert_eq!(score.map(|v| v.hi.as_str()), value);
    }
}

#[test]
fn a_partial_joint_cannot_supply_a_witness_for_an_unsupported_check() {
    let all = STUDY.replace(
        "check first check second",
        "check first check second check third",
    );
    let coordinate = all
        .replace("role t\n", "role epoch\nrole t(z: epoch)\n")
        .replace("predict t = x", "predict t(z) = x + z")
        .replace("third: c ~ model", "third: c ~ model at z = -4");
    let blocked = all.replace(
        "measurement c: t = 0 +- 1",
        "assumption extra: regime\ninference c: t = 0 +- 1 { conditioned on m requires extra }",
    );
    let aliases = all
        .replace(
            "measurement a: r = 0 +- 1",
            "inference raw: r {}\ninference a: r = 0 +- 1 { derived from raw }",
        )
        .replace(
            "measurement b: s = 2 +- 1",
            "inference b: s = 2 +- 1 { derived from raw }",
        );
    for (source, coverage, excluded) in [
        (coordinate, ScopeCoverage::Complete, vec![]),
        (blocked, ScopeCoverage::Incomplete, vec![]),
        (aliases, ScopeCoverage::Incomplete, vec!["second"]),
    ] {
        let report = run(&source);
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.coverage, coverage);
        assert_eq!(report.coverage.joint_excluded, excluded);
        assert_eq!(summary.empirical, EmpiricalResult::Undetermined);
        assert!(summary.tested_domain.witness_obligation.is_none());
        let joint = &report.findings["frozen::global_joint"];
        assert_eq!(joint.disposition.class_key(), "unresolved");
        assert!(!joint.measures.keys().any(|k| k.starts_with("witness.")));
    }
}

#[test]
fn an_aliased_named_view_cannot_displace_a_certified_exclusion() {
    let study = STUDY
        .replace(
            "measurement a: r = 0 +- 1",
            "inference raw: r {}\ninference a: r = 0 +- 1 { derived from raw }",
        )
        .replace(
            "measurement b: s = 2 +- 1",
            "inference b: s = 6 +- 1 { derived from raw }",
        )
        .replace(
            "check first check second",
            "check first\n check left: b accept chi2 <= 1\n check right: c accept chi2 <= 1",
        );
    let report = run(&study);
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Conflict);
    assert_eq!(summary.coverage, ScopeCoverage::Incomplete);
    assert_eq!(report.coverage.joint_excluded, ["first"]);
    assert_eq!(
        report.findings["frozen::global_joint"].measures["conflict_cores"],
        "b,c"
    );
}

#[test]
fn block_local_seeds_are_not_incomplete_joint_assignments() {
    let study = STUDY
        .replace("predict s = x", "param y in [0,8] predict s = y")
        .replace(
            "first: a ~ model",
            "first: a ~ model at x in [0,8] witness x = 1",
        )
        .replace(
            "second: b ~ model",
            "second: b ~ model at y in [0,8] witness y = 2",
        );
    let report = run(&study);
    assert_eq!(report.findings["first"].measures["witness.x"], "1");
    let joint = report
        .audit_summary
        .unwrap()
        .tested_domain
        .witness_obligation
        .unwrap();
    assert_eq!(report.findings[&joint].measures["witness.x"], "0");
    assert_eq!(report.findings[&joint].measures["witness.y"], "2");
}

#[test]
fn a_warm_audit_distinguishes_a_search_seed_from_a_fixed_coordinate() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("candidate.plumb");
    let point = dir.path().join("point.json");
    fs::write(&entry, "import referee (model as proposal)").unwrap();
    let study = STUDY.replace("scope frozen { check first",
        "claim identity: 1 == 1 by exact_rational\nscope frozen { check identity check first after identity");
    fs::write(dir.path().join("referee.plumb"), study).unwrap();
    fs::write(&point, r#"{"x":"0"}"#).unwrap();
    lock_dir(dir.path()).unwrap();
    let mut cache = CheckCache::in_memory();
    for (fixed, reused) in [(false, false), (true, false), (false, true)] {
        let evaluate = |cache: &mut CheckCache| {
            run_audit_in(
                &entry,
                AuditSelection {
                    theory: Some("proposal"),
                    scope: Some("frozen"),
                    witness: (!fixed).then_some(point.as_path()),
                },
                RunOptions {
                    fix: fixed.then_some(point.as_path()),
                    cache: false,
                    ..Default::default()
                },
                cache,
            )
            .unwrap()
        };
        let run = evaluate(&mut cache);
        assert_eq!(run.modules.reused > 0, reused);
        let report = run.report;
        assert_eq!(report, evaluate(&mut CheckCache::default()).report);
        let summary = report.audit_summary.unwrap();
        if fixed {
            assert_eq!(summary.empirical, EmpiricalResult::Conflict);
            assert!(summary.tested_domain.witness_obligation.is_none());
        } else {
            assert_eq!(summary.empirical, EmpiricalResult::Agreement);
            let joint = summary.tested_domain.witness_obligation.unwrap();
            assert_eq!(report.findings[&joint].measures["witness.x"], "1");
        }
    }
}

#[test]
fn shared_unbounded_shifts_can_exclude_named_checks_but_never_supply_a_point() {
    let study = r#"
role first
role second
bounded drift: abs(delta) <= inf
measurement a: first = 10 +- 1 { shared drift along 1 }
measurement b: second = -10 +- 1 { shared drift along 1 }
theory model { predict first = 0 predict second = 0 }
compare near: a ~ model accept chi2 <= 1 by consistency_graph
compare far: b ~ model accept chi2 <= 1 by consistency_graph
scope frozen { LEFT
 RIGHT }
"#;
    for left in ["check near", "check left: a accept chi2 <= 1"] {
        for right in ["check far", "check right: b accept chi2 <= 1"] {
            for linked in [false, true] {
                let (join, gate) = if linked {
                    (
                        "share witness with companion } scope companion { ",
                        "frozen::shared_witness",
                    )
                } else {
                    ("", "frozen::global_joint")
                };
                let source = study
                    .replace("LEFT", left)
                    .replace("RIGHT", &format!("{join}{right}"));
                let bad = run(&source);
                let joint = &bad.findings[gate];
                assert_eq!(
                    bad.audit_summary.unwrap().empirical,
                    EmpiricalResult::Conflict
                );
                let bounds = joint.measures["chi2_min"].as_interval().unwrap();
                assert_eq!((&bounds.lo[..], &bounds.hi[..]), ("200", "200"));
                for compatible in [
                    source.replace("-10 +- 1", "10 +- 1"),
                    source.replace(
                        "-10 +- 1 { shared drift along 1",
                        "-10 +- 1 { shared drift along -1",
                    ),
                ] {
                    let unresolved = run(&compatible);
                    let summary = unresolved.audit_summary.unwrap();
                    assert_eq!(summary.empirical, EmpiricalResult::Undetermined);
                    assert!(summary.tested_domain.witness_obligation.is_none());
                }
            }
        }
    }
}

#[test]
fn requiring_the_same_named_block_in_two_scopes_preserves_the_control_witness() {
    let study = r#"
role cyan
role amber
measurement loose: cyan = 0 +- 1
measurement tight: amber = 6 +- 1
theory family { param alpha in [-10,10] }
theory model extends family { predict cyan = alpha/20 }
theory polar extends family { predict amber = alpha }
compare sky: loose ~ model accept chi2 <= 1 by consistency_graph
compare cal: tight ~ polar accept chi2 <= 1 by consistency_graph
scope frozen { check sky share witness with companion }
scope companion { COPY check cal }
"#;
    for copy in ["", "check sky"] {
        let source = study.replace("COPY", copy);
        let good = run(&source);
        assert_eq!(
            good.audit_summary.unwrap().empirical,
            EmpiricalResult::Agreement
        );
        let witness = &good.findings["frozen::shared_witness"].measures;
        assert_eq!(witness["witness.alpha"].as_str(), Some("6"));
        assert_eq!(witness["joint.blocks"].as_str(), Some("sky"));
        let incompatible = run(&source.replace("alpha/20", "alpha"));
        assert_ne!(
            incompatible.audit_summary.unwrap().empirical,
            EmpiricalResult::Agreement
        );
        let separate_cut = source.replace("scope frozen {", "compare strict: loose ~ model accept chi2 <= 0 by consistency_graph\nscope frozen { check strict ");
        assert_ne!(
            run(&separate_cut).audit_summary.unwrap().empirical,
            EmpiricalResult::Agreement
        );
    }
}
