use plumb::check::{MemoryStore, Report, audit_with_modules_and_fixed};
use plumb::domain::{Disposition, EmpiricalResult, Finding, RefusalReason};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

fn run(
    referee: &str,
    seed: Option<&BTreeMap<String, String>>,
    fixed: Option<&BTreeMap<String, String>>,
) -> Report {
    run_with_store(referee, seed, fixed, &MemoryStore::default())
}

fn run_with_store(
    referee: &str,
    seed: Option<&BTreeMap<String, String>>,
    fixed: Option<&BTreeMap<String, String>>,
    store: &MemoryStore,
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
        store,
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
fn a_supplied_row_coordinate_leaves_a_namesake_model_axis_available_in_either_order() {
    let study = r#"
role distance: m
role first(z: distance): m
role second: m
artifact samples: Axes from "axis.json" rows 1 coordinates (z: distance from "Z")
measurement a: Vector[samples,m] { value 6 m noise gaussian(sigma = 1 m) }
measurement b: second = 2 +- 1 m
theory model { param z in [0,1000] cm predict first(z) = z predict second = z }
compare probe: a, b ~ model at z in [0,1000] cm accept chi2 <= 1 by consistency_graph
scope frozen { check probe }
"#;
    for source in [study.to_owned(), study.replace("a, b ~", "b, a ~")] {
        let check = |coordinate: &str| {
            let axis = serde_json::json!({
                "schema_version": "plumb.axis_manifest/v1", "id": "axis",
                "items": [{"id": "row", "role": "first", "unit": "m", "coordinate": coordinate}]
            });
            let mut store = MemoryStore::default();
            store.insert_hashed("axis.json", serde_json::to_vec(&axis).unwrap());
            run_with_store(&source, None, None, &store)
        };
        let pass = check("Z=600 cm");
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        assert_eq!(
            pass.audit_summary.unwrap().empirical,
            EmpiricalResult::Agreement
        );
        let probe = &pass.findings["probe"];
        assert_eq!(probe.measures["witness.z"], "200");
        assert_eq!(probe.measures["witness.z.unit"], "cm");
        assert!(probe.assumptions.contains("probe::box.z"));
        let conflict = check("Z=9 m");
        assert_eq!(
            conflict.audit_summary.unwrap().empirical,
            EmpiricalResult::Conflict
        );
        assert_eq!(conflict.findings["probe"].measures["conflict_core"], "a");
        let refusal = check("Z=6 s");
        assert!(refusal.audit_summary.is_none());
        assert!(
            refusal
                .diagnostics
                .iter()
                .any(|d| d.message.contains("requires length"))
        );
    }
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

const SEARCH: &str = r#"
role duration: s
role first(z: duration): s
role second: s
measurement a: first = 6 +- 1 s
measurement b: second = 2 +- 1 s
theory model { param z in [0,10] s predict first(z) = z predict second = z }
compare probe: a ~ model at z in [0,10] s accept chi2 <= 1 by consistency_graph
compare other: b ~ model accept chi2 <= 1 by consistency_graph
scope frozen { CHECKS }
"#;

#[test]
fn coordinate_evidence_is_distinct_from_the_model_domain_and_witness() {
    let study = SEARCH
        .replace("duration", "distance")
        .replace(": s\n", ": m\n")
        .replace("1 s", "1 m")
        .replace("10] s", "10] m")
        .replace("param z in [0,10] m", "param z in [0,1000] cm");
    let report = audit(&study.replace("CHECKS", "check probe check other"));
    let local = &report.findings["probe"];
    let model = &report.findings["other"];
    assert!(local.assumptions.contains("probe::coordinate.box.z"));
    assert!(!local.assumptions.contains("probe::box.z"));
    assert!(!local.measures.contains_key("witness.z"));
    assert!(!local.measures.contains_key("param.z"));
    assert_eq!(local.measures["coordinate.distance[z].witness"], "6");
    for kind in ["box", "support", "witness"] {
        assert_eq!(
            local.measures[&format!("coordinate.distance[z].{kind}.unit")],
            "m"
        );
    }
    assert_eq!(model.measures["witness.z"], "200");
    assert_eq!(model.measures["witness.z.unit"], "cm");
    assert_eq!(
        report
            .audit_summary
            .unwrap()
            .tested_domain
            .witness_obligation
            .as_deref(),
        Some("other")
    );
    let mixed = audit(MIXED);
    let domain = mixed.audit_summary.unwrap().tested_domain;
    assert!(domain.profiled.is_empty() && domain.whole_box.is_empty());
    assert_eq!(domain.unprobed, ["z"]);
    assert!(domain.witness_obligation.is_none());
    let contour = &mixed.findings["contour"];
    assert_eq!(contour.measures["coordinate.epoch[z].support.unit"], "s");
    assert!(!contour.measures.contains_key("param.z"));
    for finding in [model, local, contour] {
        let json = serde_json::to_string(finding).unwrap();
        assert_eq!(serde_json::from_str::<Finding>(&json).unwrap(), *finding);
    }
}

#[test]
fn a_profiled_input_does_not_activate_a_namesake_parameter() {
    let study = SEARCH
        .replace("CHECKS", "check probe check other")
        .replace("predict second = z", "predict second = 2 s");
    for (name, source) in [
        ("z", study.clone()),
        (
            "u",
            study
                .replace("first(z: duration)", "first(u: duration)")
                .replace("first(z) = z", "first(u) = u")
                .replace("at z in", "at u in"),
        ),
    ] {
        let report = audit(&source);
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement);
        assert_eq!(summary.unused_parameters, ["z"]);
        assert_eq!(summary.tested_domain.unprobed, ["z"]);
        assert!(summary.tested_domain.witness_obligation.is_none());
        assert_eq!(
            report.findings["probe"].measures[&format!("coordinate.duration[{name}].witness")],
            "6"
        );
    }
}

#[test]
fn a_fixed_coordinate_conflict_names_the_local_premise_even_without_parameters() {
    let study = SEARCH
        .replace("CHECKS", "check probe")
        .replace("at z in [0,10] s", "at z = 2 s");
    for source in [
        study.clone(),
        study
            .replace("param z in [0,10] s", "")
            .replace("second = z", "second = 2 s"),
    ] {
        let report = audit(&source);
        assert_eq!(
            report.audit_summary.unwrap().empirical,
            EmpiricalResult::Conflict
        );
        let finding = &report.findings["probe"];
        assert_eq!(finding.measures["coordinate.duration[z].fixed"], "2");
        assert_eq!(finding.measures["coordinate.duration[z].fixed.unit"], "s");
        assert!(!finding.assumptions.contains("probe::fixed.z"));
        let premise = "probe::coordinate.fixed.z";
        assert!(finding.assumptions.contains(premise));
        assert_eq!(finding.measures["conflict_core.assumptions"], premise);
        assert_eq!(
            finding.assumption_hitting_sets.as_ref().unwrap().sets,
            [[premise]]
        );
    }
}

#[test]
fn local_and_model_searches_are_independent_in_either_order() {
    for join in ["\n", " share witness with aux }\nscope aux { "] {
        for other in ["check other", "check fixed: b accept chi2 <= 1"] {
            for order in [["check probe", other], [other, "check probe"]] {
                let study = SEARCH.replace("CHECKS", &order.join(join));
                let renamed = study
                    .replace("first(z: duration)", "first(u: duration)")
                    .replace("first(z) = z", "first(u) = u")
                    .replace("at z in", "at u in");
                for library in [
                    study.clone(),
                    renamed,
                    study.replace("at z in [0,10] s", "at z = 6 s"),
                    study.replace("at z in [0,10] s", "at z in [5,7] s"),
                ] {
                    let report = audit(&library);
                    assert_eq!(report.findings["probe"].disposition.class_key(), "compared");
                    let model = report
                        .findings
                        .iter()
                        .find(|(k, _)| k.as_str() == "other" || k.ends_with("::fixed"))
                        .unwrap()
                        .1;
                    assert_eq!(model.measures["witness.z"], "2");
                    assert_eq!(
                        report.audit_summary.unwrap().empirical,
                        EmpiricalResult::Agreement,
                        "{library}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_real_shared_domain_retains_its_cuts_and_its_identity_in_either_order() {
    let source = SEARCH
        .replace("first(z: duration)", "first")
        .replace("first(z) = z", "first = z");
    for checks in ["check probe check other", "check other check probe"] {
        let study = source.replace("CHECKS", checks);
        let report = audit(&study);
        let joint = &report.findings["frozen::global_joint"];
        assert_eq!(joint.disposition.class_key(), "conflict");
        assert!(joint.measures.contains_key("conflict_cores"));
        assert_eq!(
            report.audit_summary.unwrap().empirical,
            EmpiricalResult::Conflict
        );
        let shared = study.replace("2 +- 1 s", "4 +- 1 s");
        let pass = audit(&shared);
        assert_eq!(
            pass.findings["frozen::global_joint"].measures["witness.z"],
            "5"
        );
        assert_eq!(
            pass.audit_summary.unwrap().empirical,
            EmpiricalResult::Agreement
        );
        for binding in ["at z = 6 s", "at z in [5,7] s"] {
            let mismatch = run(&study.replace("at z in [0,10] s", binding), None, None);
            assert!(mismatch.audit_summary.is_none());
            assert!(
                mismatch
                    .diagnostics
                    .iter()
                    .any(|d| d.message.contains("different domain"))
            );
        }
    }
}

#[test]
fn one_binding_cannot_fix_an_independent_parameter_in_the_same_check() {
    let study = SEARCH.replace("CHECKS", "check probe");
    for mixed in [
        study.replace("probe: a ~", "probe: a, b ~"),
        study.replace("probe: a ~", "probe: b, a ~"),
        study.replace(
            "predict first(z) = z",
            "def other_z = z predict first(z) = z + other_z",
        ),
        study.replace("predict first", "where z <= 3 s predict first"),
    ] {
        let report = audit(&mixed);
        assert!(
            matches!(
                report.findings["probe"].disposition,
                Disposition::Blocked {
                    reason: RefusalReason::AxisMismatch,
                    ..
                }
            ),
            "{mixed} {:?}",
            report.findings["probe"]
        );
        assert_eq!(
            report.audit_summary.unwrap().empirical,
            EmpiricalResult::Undetermined
        );
    }
}

#[test]
fn proposed_and_fixed_model_points_never_bind_a_scalar_coordinate() {
    let study = SEARCH.replace("CHECKS", "check probe check other");
    let point = BTreeMap::from([("z".to_owned(), "2 s".to_owned())]);
    for (name, source) in [
        ("z", study.clone()),
        (
            "u",
            study
                .replace("first(z: duration)", "first(u: duration)")
                .replace("first(z) = z", "first(u) = u")
                .replace("at z in", "at u in"),
        ),
    ] {
        for binding in ["= 6 s", "in [5,7] s"] {
            let library = source.replace("in [0,10] s accept", &format!("{binding} accept"));
            for (seed, fixed) in [(Some(&point), None), (None, Some(&point))] {
                let report = run(&library, seed, fixed);
                assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
                let summary = report.audit_summary.unwrap();
                assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{library}");
                assert_eq!(report.findings["other"].measures["witness.z"], "2");
                assert_eq!(
                    summary.tested_domain.witness_obligation.as_deref(),
                    Some("other")
                );
                assert!(!report.findings["probe"].measures.contains_key("witness.z"));
                assert_eq!(
                    report.findings["probe"].measures
                        [&format!("coordinate.duration[{name}].witness")],
                    "6"
                );
            }
        }
    }
}

#[test]
fn a_seed_keeps_the_actual_model_axis_next_to_a_free_coordinate() {
    let study = SEARCH
        .replace("CHECKS", "check probe")
        .replace(
            "predict first(z) = z",
            "param x in [0,10] s predict first(z) = x + z",
        )
        .replace("at z in [0,10] s", "at z in [1,3] s");
    let seed = BTreeMap::from([
        ("z".to_owned(), "9 s".to_owned()),
        ("x".to_owned(), "4 s".to_owned()),
    ]);
    for (name, source) in [
        ("z", study.clone()),
        (
            "u",
            study
                .replace("first(z: duration)", "first(u: duration)")
                .replace("first(z) = x + z", "first(u) = x + u")
                .replace("at z in", "at u in"),
        ),
    ] {
        let report = run(&source, Some(&seed), None);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement);
        assert_eq!(summary.tested_domain.unprobed, ["z"]);
        let probe = &report.findings["probe"];
        assert_eq!(probe.measures["witness.x"], "4");
        assert!(!probe.measures.contains_key("witness.z"));
        assert_eq!(
            probe.measures[&format!("coordinate.duration[{name}].witness")],
            "2"
        );
    }
}

#[test]
fn a_local_box_cannot_admit_an_invalid_model_seed_or_override_a_named_witness() {
    let study = SEARCH
        .replace("CHECKS", "check probe")
        .replace("param z in [0,10] s", "param z in [0,3] s");
    let invalid = BTreeMap::from([("z".to_owned(), "6 s".to_owned())]);
    for (seed, fixed) in [(Some(&invalid), None), (None, Some(&invalid))] {
        let report = run(&study, seed, fixed);
        assert!(report.audit_summary.is_none());
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.message.contains("declared box"))
        );
    }
    let seed = BTreeMap::from([("z".to_owned(), "2 s".to_owned())]);
    let explicit = study.replace("s accept chi2", "s witness z = 6 s accept chi2");
    let valid = run(&explicit, Some(&seed), None);
    assert!(valid.diagnostics.is_empty(), "{:?}", valid.diagnostics);
    assert_eq!(
        valid.audit_summary.unwrap().empirical,
        EmpiricalResult::Agreement
    );
    assert_eq!(
        valid.findings["probe"].measures["coordinate.duration[z].witness"],
        "6"
    );
    let bad_local = run(
        &explicit.replace("witness z = 6 s", "witness z = 11 s"),
        Some(&seed),
        None,
    );
    assert!(matches!(
        bad_local.findings["probe"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::DomainViolation,
            ..
        }
    ));
}

#[test]
fn an_audit_point_cannot_supply_a_missing_scalar_coordinate() {
    let study = SEARCH
        .replace("CHECKS", "check probe")
        .replace("at z in [0,10] s", "");
    let point = BTreeMap::from([("z".to_owned(), "6 s".to_owned())]);
    for (seed, fixed) in [(None, None), (Some(&point), None), (None, Some(&point))] {
        let report = run(&study, seed, fixed);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert!(matches!(
            report.findings["probe"].disposition,
            Disposition::Blocked {
                reason: RefusalReason::AxisMismatch,
                ..
            }
        ));
        assert_eq!(
            report.audit_summary.unwrap().empirical,
            EmpiricalResult::Undetermined
        );
    }
}

#[test]
fn a_local_coordinate_does_not_decouple_a_second_shared_parameter() {
    let study = SEARCH
        .replace(
            "predict first(z) = z",
            "param x in [0,10] s predict first(z) = z + x",
        )
        .replace("predict second = z", "predict second = x")
        .replace("at z in [0,10] s", "at z = 1 s");
    for checks in ["check probe check other", "check other check probe"] {
        let report = audit(&study.replace("CHECKS", checks));
        assert_eq!(report.findings["probe"].disposition.class_key(), "compared");
        assert_eq!(report.findings["other"].disposition.class_key(), "compared");
        assert_eq!(
            report.findings["frozen::global_joint"]
                .disposition
                .class_key(),
            "unresolved"
        );
        assert_eq!(
            report.audit_summary.unwrap().empirical,
            EmpiricalResult::Undetermined
        );
    }
}

#[test]
fn contour_conflicts_record_each_likelihood_once_in_observation_order() {
    let source = r#"
role distance: m
role duration: s
measurement tight: distance = 6 +- 1 m
assumption stat.pub: statistical
inference endpt: duration {
    noise published_interval(lower = 1 s, upper = 3 s, level = 0.9) assuming stat.pub
}
theory model { param x in [-10,10] predict distance = x * 1 m predict duration = x * 1 s }
compare band: endpt ~ model by exclusion_contour
compare reading: tight ~ model accept chi2 <= 1 by consistency_graph
scope frozen { check BAND LINK check DATA }
"#;
    for (link, gate, observations, units) in [
        ("", "frozen::global_joint", ["endpt", "tight"], ["s", "m"]),
        (
            "share witness with aux } scope aux {",
            "frozen::shared_witness",
            ["tight", "endpt"],
            ["m", "s"],
        ),
    ] {
        for band in ["band", "edge: endpt by exclusion_contour"] {
            for data in ["reading", "signal: tight accept chi2 <= 1"] {
                let study = source
                    .replace("LINK", link)
                    .replace("BAND", band)
                    .replace("DATA", data);
                let report = audit(&study);
                let summary = report.audit_summary.unwrap();
                assert_eq!(summary.empirical, EmpiricalResult::Conflict);
                assert!(summary.tested_domain.witness_obligation.is_none());
                let joint = &report.findings[gate];
                assert_eq!(joint.disposition.class_key(), "conflict");
                assert_eq!(
                    joint
                        .observed
                        .iter()
                        .map(|o| o.name.as_str())
                        .collect::<Vec<_>>(),
                    observations
                );
                assert_eq!(joint.comparison_inputs.as_ref().unwrap().units, units);
                assert!(joint.assumptions.contains("stat.pub"));
            }
        }
    }
}

#[test]
fn scalar_role_dimensions_do_not_come_from_a_namesake_parameter() {
    let study = SEARCH
        .replace("second: s", "second: m")
        .replace("second = 2 +- 1 s", "second = 2 +- 1 m")
        .replace("param z in [0,10] s", "param z in [0,10] m");
    let point = BTreeMap::from([("z".to_owned(), "200 cm".to_owned())]);
    for order in ["check probe check other", "check other check probe"] {
        let study = study.replace("CHECKS", order);
        for (local, source) in [
            ("z", study.clone()),
            (
                "u",
                study
                    .replace("first(z:", "first(u:")
                    .replace("first(z) = z", "first(u) = u")
                    .replace("at z in", "at u in"),
            ),
        ] {
            for (seed, fixed) in [(None, None), (Some(&point), None), (None, Some(&point))] {
                let report = run(&source, seed, fixed);
                assert!(
                    report.diagnostics.is_empty(),
                    "{:?} {source}",
                    report.diagnostics
                );
                let summary = report.audit_summary.unwrap();
                assert_eq!(summary.empirical, EmpiricalResult::Agreement);
                let measures = &report.findings["probe"].measures;
                assert_eq!(
                    measures[&format!("coordinate.duration[{local}].witness")],
                    "6"
                );
                assert_eq!(
                    measures[&format!("coordinate.duration[{local}].witness.unit")],
                    "s"
                );
                assert_eq!(report.findings["other"].measures["witness.z"], "2");
                assert_eq!(report.findings["other"].measures["witness.z.unit"], "m");
            }
            let wrong = source.replace("[0,10] s accept", "[0,10] m accept");
            let hint = source.replace(
                "[0,10] s accept",
                &format!("[0,10] s witness {local} = 6 m accept"),
            );
            let invalid = audit(&wrong);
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
            {
                let report = run(&hint, None, None);
                assert!(report.audit_summary.is_none(), "{hint}");
                assert!(
                    report
                        .diagnostics
                        .iter()
                        .any(|d| d.message.contains("requires dimension")),
                    "{:?}",
                    report.diagnostics
                );
            }
            let bad_seed = BTreeMap::from([("z".to_owned(), "2 s".to_owned())]);
            let invalid = run(&source, Some(&bad_seed), None);
            assert!(invalid.audit_summary.is_none());
            let conflict = audit(&source.replace("first = 6", "first = 20"));
            assert_eq!(
                conflict.audit_summary.unwrap().empirical,
                EmpiricalResult::Conflict
            );
        }
    }
}

#[test]
fn an_ordinary_compare_cannot_bind_two_independent_quantities_by_name() {
    let source = SEARCH.split("compare other").next().unwrap();
    let mixed = source.replace(
        "predict first(z) = z",
        "def time_shift=z predict first(z)=z+time_shift",
    );
    let explicit = mixed
        .replace("first(z:", "first(t:")
        .replace("first(z)=z+time_shift", "first(t)=t+time_shift")
        .replace("at z in", "at t in");
    for (input, outcome) in [
        (source, "compared"),
        (&mixed, "blocked"),
        (&explicit, "compared"),
    ] {
        let report = plumb::check::check_with_modules(
            &[SourceFile::new("probe.plumb", input)],
            &BTreeMap::new(),
            &MemoryStore::default(),
        );
        assert!(
            report.diagnostics.is_empty(),
            "{input} {:?}",
            report.diagnostics
        );
        assert_eq!(
            report.findings["probe"].disposition.class_key(),
            outcome,
            "{input}"
        );
    }
}
