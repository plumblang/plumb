use plumb::check::{MemoryStore, Report, audit_with_modules_and_fixed};
use plumb::domain::{AuditStatus, EmpiricalResult, SurplusStatus};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

fn audit(library: &str, candidate: &str, fixed: Option<&BTreeMap<String, String>>) -> Report {
    let report = audit_with_modules_and_fixed(
        &[SourceFile::new("candidate.plumb", candidate)],
        &BTreeMap::from([(
            "std.referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", library),
        )]),
        &MemoryStore::default(),
        "proposal",
        "frozen",
        None,
        fixed,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

#[test]
fn selected_checks_refit_the_baseline_on_the_frozen_cut() {
    let referee = r#"
role signal
measurement b: signal = 6 +- 1
theory reference { predict signal = 5 }
theory model { param x in [0,8] predict signal = x }
compare probe: b ~ model accept chi2 <= 1 by consistency_graph
scope frozen { baseline reference check probe }
"#;
    for check in ["check probe", "check right: b accept chi2 <= 1"] {
        let source = referee.replace("check probe", check);
        for (reference, cut, expected) in [
            (
                "predict signal = 5",
                "<=",
                SurplusStatus::NoBaselineConflict,
            ),
            ("predict signal = 5", "<", SurplusStatus::Accommodation),
            ("", "<=", SurplusStatus::Inconclusive),
        ] {
            let library = source
                .replace("predict signal = 5", reference)
                .replace("<=", cut);
            let report = audit(&library, "import std.referee (model as proposal)", None);
            let summary = report.audit_summary.unwrap();
            assert_eq!(summary.empirical, EmpiricalResult::Agreement);
            let baseline = &summary.predictive_surplus.baselines["reference"];
            assert_eq!(baseline.status, expected, "{library}");
            assert_eq!(baseline.readers["x"], ["b".to_owned()].into());
            assert_eq!(
                baseline.conflict_core.contains("b"),
                expected == SurplusStatus::Accommodation
            );
            assert_eq!(
                baseline.possible_core.contains("b"),
                expected == SurplusStatus::Inconclusive
            );
        }
    }
}

#[test]
fn a_named_refit_keeps_its_conditioning_and_respects_after() {
    let library = r#"
assumption regime.reading: RegimeApproximation
role first
role second
measurement a: first = 0 +- 1
inference b: second = 6 +- 1 { conditioned on calibrated requires regime.reading }
theory reference { predict first = 6 predict second = 0 }
theory proposal { param x in [0,8] predict first = 0 predict second = x }
compare prerequisite: a ~ proposal accept chi2 <= 1 by consistency_graph
compare probe: b ~ proposal assuming regime.reading accept chi2 <= 1 by consistency_graph
scope frozen { baseline reference check prerequisite check probe }
"#;
    let open = audit(library, "", None).audit_summary.unwrap();
    assert_eq!(open.status, AuditStatus::Accommodation);
    let baseline = &open.predictive_surplus.baselines["reference"];
    assert_eq!(
        baseline.conflict_core,
        ["a".to_owned(), "b".to_owned()].into()
    );
    assert!(baseline.relabeled_assumptions.contains("regime.reading"));
    let gated = audit(
        &library.replace("check probe", "check probe after prerequisite"),
        "",
        None,
    )
    .audit_summary
    .unwrap();
    assert_eq!(gated.empirical, EmpiricalResult::Agreement);
    let baseline = &gated.predictive_surplus.baselines["reference"];
    assert_eq!(baseline.status, SurplusStatus::Inconclusive);
    assert_eq!(baseline.conflict_core, ["a".to_owned()].into());
    assert_eq!(baseline.possible_core, ["b".to_owned()].into());
}

#[test]
fn a_linked_named_refit_shares_the_baseline_coordinate_but_excludes_controls() {
    let library = r#"
role first
role second
role other
measurement a: first = 0 +- 1
measurement b: second = 6 +- 1
measurement c: other = 9 +- 1
theory reference { param y in [0,8] predict first = y predict second = y }
theory proposal { param x in [0,8] predict first = 0 predict second = x }
theory control { predict other = 9 }
compare probe: b ~ proposal accept chi2 <= 1 by consistency_graph
compare extra: c ~ control accept chi2 <= 1 by consistency_graph
scope companion {
  check probe
  check extra
}
scope frozen {
  baseline reference
  check left: a accept chi2 <= 1
  share witness with companion
}
"#;
    for check in ["check probe", "check right: b accept chi2 <= 1"] {
        let summary = audit(&library.replace("check probe", check), "", None)
            .audit_summary
            .unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement);
        let baseline = &summary.predictive_surplus.baselines["reference"];
        assert_eq!(baseline.status, SurplusStatus::Accommodation);
        assert_eq!(
            baseline.conflict_core,
            ["a".to_owned(), "b".to_owned()].into()
        );
        assert!(baseline.possible_core.is_empty());
        assert_eq!(baseline.readers["x"], ["b".to_owned()].into());
    }
}

#[test]
fn a_named_refit_keeps_scalar_coordinates_local_to_their_observations() {
    let library = r#"
role epoch
role first(z: epoch)
role second(z: epoch)
measurement a: first = 2 +- 1
measurement b: second = 6 +- 1
theory reference { predict first(z) = z predict second(z) = z }
theory proposal { param x in [0,8] predict first(z) = z predict second(z) = z + x }
compare early: a ~ proposal at z = 2 accept chi2 <= 1 by consistency_graph
compare late: b ~ proposal at z = 6 accept chi2 <= 1 by consistency_graph
scope frozen { baseline reference check late }
"#;
    for (z, conflict) in [(6, false), (2, true)] {
        let source = library.replace("at z = 6", &format!("at z = {z}"));
        let summary = audit(&source, "", None).audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement);
        let baseline = &summary.predictive_surplus.baselines["reference"];
        assert_eq!(
            baseline.conflict_core.contains("b"),
            conflict,
            "{baseline:?}"
        );
        assert!(baseline.possible_core.is_empty(), "{baseline:?}");
    }
    let source = library.replace("check late", "check early check late");
    let summary = audit(&source, "", None).audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    let baseline = &summary.predictive_surplus.baselines["reference"];
    assert!(baseline.conflict_core.is_empty(), "{baseline:?}");
    assert_eq!(
        baseline.possible_core,
        ["a".to_owned(), "b".to_owned()].into()
    );
    let collision = library.replace(
        "predict first(z) = z predict second(z) = z }",
        "param z in [0,1] predict first(z) = z predict second(z) = z }",
    );
    let summary = audit(&collision, "", None).audit_summary.unwrap();
    let baseline = &summary.predictive_surplus.baselines["reference"];
    assert!(baseline.conflict_core.is_empty());
    assert_eq!(baseline.possible_core, ["b".to_owned()].into());
}

#[test]
fn the_price_includes_only_grants_of_the_selected_checks_in_each_scope() {
    use plumb::domain::AdmissionStatus;
    let library = r#"
assumption regime.base: RegimeApproximation
assumption regime.control: RegimeApproximation
role signal
role other
measurement a: other = 0 +- 1
measurement b: signal = 6 +- 1
theory reference {
  predict signal = 6 assuming regime.base
  predict other = 0 assuming regime.control
}
theory proposal extends reference { param x in [0,8] override predict signal = x }
theory control { predict other = 0 }
compare extra: a ~ control accept chi2 <= 1 by consistency_graph
compare probe: b ~ proposal accept chi2 <= 1 by consistency_graph
scope frozen {
  baseline reference
  limit price <= 1
  check extra
  check probe
}
"#;
    for check in ["check probe", "check right: b accept chi2 <= 1"] {
        let source = library.replace("check probe", check);
        for (replacement, dropped, admission) in [
            ("x", 1, AdmissionStatus::Rejected),
            ("x assuming regime.base", 0, AdmissionStatus::WithinLimits),
        ] {
            let library = source.replace("signal = x", &format!("signal = {replacement}"));
            let summary = audit(&library, "", None).audit_summary.unwrap();
            assert_eq!(summary.empirical, EmpiricalResult::Agreement);
            assert_eq!(summary.complexity.dropped_assumptions, dropped);
            assert_eq!(summary.complexity.price, 1 + dropped);
            assert_eq!(summary.study_admission.status, admission);
            let linked = library.replace(
                &format!("  {check}\n"),
                &format!("  share witness with companion\n}}\nscope companion {{\n  baseline reference\n  limit price <= 1\n  {check}\n"),
            );
            let summary = audit(&linked, "", None).audit_summary.unwrap();
            assert_eq!(summary.empirical, EmpiricalResult::Agreement);
            assert_eq!(summary.complexity.dropped_assumptions, 0);
            let limits = summary.study_admission.limits;
            assert_eq!(
                limits
                    .iter()
                    .find(|l| l.scope == "companion")
                    .unwrap()
                    .actual,
                1 + dropped
            );
            assert_eq!(summary.study_admission.status, admission);
        }
    }
}

#[test]
fn a_named_baseline_grant_requires_its_own_prerequisite_to_pass() {
    let library = r#"
assumption regime.base: RegimeApproximation
assumption math.identity: MathematicalPremise states 1 == 1
role anchor
role raw
role summary
measurement a: anchor = 6 +- 1
measurement b: summary = 1 +- 1
theory reference { predict anchor = 0 predict raw = 1 }
theory proposal extends reference { override predict anchor = 6 predict summary = 1 }
rule conversion: (raw) -> summary requires math.identity grants regime.base = raw
claim identity: 1 == 1 discharges math.identity by exact_rational
compare probe: a ~ proposal accept chi2 <= 1 by consistency_graph
compare result: b ~ proposal accept chi2 <= 1 by consistency_graph
scope frozen {
  baseline reference
  check probe
  check identity after probe
  check result after probe
}
"#;
    for (prediction, dropped) in [(0, 0), (6, 1)] {
        let source = library.replace("anchor = 0", &format!("anchor = {prediction}"));
        let summary = audit(&source, "", None).audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement);
        assert_eq!(summary.complexity.dropped_assumptions, dropped);
    }
}

#[test]
fn an_unlinked_reader_prevents_unused_without_adding_local_evidence() {
    let source = r#"
role first
role second
measurement a: first = 0 +- 1
measurement b: second = 60 +- 1
theory reference { predict first = 0 }
theory proposal extends reference { param x in [0,8] predict second = x }
theory control { predict second = 60 }
compare here: a ~ proposal accept chi2 <= 1 by consistency_graph
compare there: b ~ proposal accept chi2 <= 1 by consistency_graph
compare extra: b ~ control accept chi2 <= 1 by consistency_graph
scope frozen { baseline reference check here }
scope other { baseline reference check there }
"#;
    for active in ["check here", "check local: a accept chi2 <= 1"] {
        for other in ["check there", "check distant: b accept chi2 <= 1"] {
            let library = source
                .replace("check here", active)
                .replace("check there", other);
            for (prediction, unused) in [("x", false), ("x - x", true), ("0", true)] {
                let library = library.replace("second = x", &format!("second = {prediction}"));
                let report = audit(&library, "", None);
                assert_eq!(report.findings.len(), 1);
                let summary = report.audit_summary.unwrap();
                assert_eq!(summary.empirical, EmpiricalResult::Agreement);
                assert_eq!(summary.tested_domain.unprobed, ["x"]);
                assert_eq!(summary.unused_parameters.is_empty(), !unused, "{library}");
                assert_eq!(
                    summary.predictive_surplus.status,
                    SurplusStatus::NoActiveReaders
                );
            }
            let conflict = library.replace("first = 0 +-", "first = 6 +-");
            let summary = audit(&conflict, "", None).audit_summary.unwrap();
            assert_eq!(summary.empirical, EmpiricalResult::Conflict);
            assert!(summary.unused_parameters.is_empty());
        }
    }
    // A control or a comparison outside all scopes has no authority to supply a use.
    for other in ["check extra", ""] {
        let summary = audit(&source.replace("check there", other), "", None)
            .audit_summary
            .unwrap();
        assert_eq!(summary.unused_parameters, ["x"]);
    }
    let cancelled = source.replace(
        "predict second = x",
        "override predict first = x - x predict second = x",
    );
    assert_eq!(
        audit(&cancelled, "", None)
            .audit_summary
            .unwrap()
            .unused_parameters,
        ["x"]
    );
}

#[test]
fn a_candidate_import_cannot_add_a_scope_to_the_frozen_reader_inventory() {
    let library = r#"
role first
role second
measurement a: first = 0 +- 1
measurement b: second = 6 +- 1
theory reference { predict first = 0 }
theory proposal extends reference { param x in [0,8] predict second = x }
scope frozen { baseline reference check local: a accept chi2 <= 1 }
"#;
    for check in ["check there", "check distant: b accept chi2 <= 1"] {
        let extra = format!(
            "import std.referee\ncompare there: b ~ proposal accept chi2 <= 1 by consistency_graph\nscope other {{ {check} }}"
        );
        let report = audit_with_modules_and_fixed(
            &[SourceFile::new("candidate.plumb", "import std.extra")],
            &BTreeMap::from([
                (
                    "std.referee".into(),
                    SourceFile::with_id(FileId(1), "referee.plumb", library),
                ),
                (
                    "std.extra".into(),
                    SourceFile::with_id(FileId(2), "extra.plumb", extra),
                ),
            ]),
            &MemoryStore::default(),
            "proposal",
            "frozen",
            None,
            None,
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(report.audit_summary.unwrap().unused_parameters, ["x"]);
    }
}

const ENDPOINT: &str = r#"
role signal
assumption stat.published: StatisticalModel
inference endpt: signal {
  noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.published
}
theory model { param x in [-10,10] predict signal = x / 20 + 2 }
compare epi: endpt ~ model by exclusion_contour
scope frozen { check epi }
"#;

#[test]
fn selected_endpoints_enclose_the_declared_box_and_respect_fixed_points() {
    use plumb::domain::{Disposition, RefusalReason, ScopeCoverage};
    let candidate = "import std.referee (model as proposal)";
    for (check, id) in [
        ("check epi", "epi"),
        ("check edge: endpt by exclusion_contour", "frozen::edge"),
    ] {
        let library = ENDPOINT.replace("check epi", check);
        for (formula, predicted, empirical) in [
            ("x / 20 + 2", ("3/2", "5/2"), EmpiricalResult::Agreement),
            ("x / 20 + 4", ("7/2", "9/2"), EmpiricalResult::Conflict),
            ("x", ("-10", "10"), EmpiricalResult::Undetermined),
        ] {
            let source = library.replace("x / 20 + 2", formula);
            let report = audit(&source, candidate, None);
            let summary = report.audit_summary.unwrap();
            assert_eq!(summary.empirical, empirical);
            assert_eq!(summary.coverage, ScopeCoverage::Complete);
            assert!(summary.tested_domain.unprobed.is_empty());
            let bounds = &summary.tested_domain.whole_box["x"];
            assert_eq!((bounds.lo.as_str(), bounds.hi.as_str()), ("-10", "10"));
            let finding = &report.findings[id];
            assert!(finding.assumptions.contains(&format!("{id}::box.x")));
            let enclosure = finding.measures["predicted"].as_interval().unwrap();
            assert_eq!((enclosure.lo.as_str(), enclosure.hi.as_str()), predicted);
        }
        let source = library.replace("x / 20 + 2", "x");
        for (x, empirical) in [
            ("2", EmpiricalResult::Agreement),
            ("4", EmpiricalResult::Conflict),
        ] {
            let fixed = BTreeMap::from([("x".into(), x.into())]);
            let summary = audit(&source, candidate, Some(&fixed))
                .audit_summary
                .unwrap();
            assert_eq!(summary.empirical, empirical);
            assert_eq!(summary.tested_domain.fixed, fixed);
            assert!(summary.tested_domain.whole_box.is_empty());
        }
        let wrong = library.replace(
            "inference endpt: signal {\n  noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.published\n}",
            "measurement endpt: signal = 2 +- 1",
        );
        let report = audit(&wrong, candidate, None);
        assert!(matches!(
            report.findings[id].disposition,
            Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning,
                ..
            }
        ));
        assert_eq!(
            report.audit_summary.unwrap().coverage,
            ScopeCoverage::Incomplete
        );
    }
}

#[test]
fn independent_and_standalone_contours_do_not_inherit_the_audited_domain() {
    use plumb::domain::{Disposition, UnassessedReason};
    let control = audit(ENDPOINT, "theory proposal { param x in [-1,1] }", None);
    let standalone = plumb::check::check_with_modules(
        &[SourceFile::new("standalone.plumb", ENDPOINT)],
        &BTreeMap::new(),
        &MemoryStore::default(),
    );
    for report in [control, standalone] {
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let finding = &report.findings["epi"];
        assert!(!finding.assumptions.contains("epi::box.x"));
        assert!(matches!(
            finding.disposition,
            Disposition::Unassessed {
                reason: UnassessedReason::NoApplicableChecker
            }
        ));
    }
}

#[test]
fn point_parity_does_not_evaluate_a_named_contour_over_the_search_box() {
    let report = plumb::check::parity_point_with_modules(
        &[SourceFile::new("candidate.plumb", "")],
        &BTreeMap::from([(
            "std.referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", ENDPOINT),
        )]),
        &MemoryStore::default(),
        "model",
        "frozen",
        &BTreeMap::from([("x".into(), "2".into())]),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(!report.findings["epi"].assumptions.contains("epi::box.x"));
}

#[test]
fn a_named_endpoint_refits_the_reference_over_its_own_box() {
    let source = ENDPOINT.replace(
        "scope frozen {",
        "theory reference { param y in [4,5] predict signal = y }\nscope frozen { baseline reference",
    );
    let candidate = "import std.referee (model as proposal)";
    let summary = audit(&source, candidate, None).audit_summary.unwrap();
    let baseline = &summary.predictive_surplus.baselines["reference"];
    assert_eq!(baseline.status, SurplusStatus::Accommodation);
    assert_eq!(baseline.conflict_core, ["endpt".to_owned()].into());
    let partial = audit(&source.replace("[4,5]", "[2,5]"), candidate, None)
        .audit_summary
        .unwrap();
    let baseline = &partial.predictive_surplus.baselines["reference"];
    assert_eq!(baseline.status, SurplusStatus::Inconclusive);
    assert_eq!(baseline.possible_core, ["endpt".to_owned()].into());
}

#[test]
fn a_linked_named_endpoint_resolves_its_bridge_and_explicit_domain() {
    for model in ["model.signal", "joint(model)", "model at x in [-10,10]"] {
        let source = ENDPOINT
            .replace("~ model by", &format!("~ {model} by"))
            .replace(
                "scope frozen {",
                "scope frozen { share witness with other } scope other {",
            );
        let report = audit(&source, "import std.referee (model as proposal)", None);
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{source}");
        let bounds = &summary.tested_domain.whole_box["x"];
        assert_eq!((bounds.lo.as_str(), bounds.hi.as_str()), ("-10", "10"));
        assert!(report.findings["epi"].assumptions.contains("epi::box.x"));
    }
}

#[test]
fn a_control_on_the_baseline_stays_independent_during_price_replay() {
    let source = r#"
assumption regime.base: RegimeApproximation
assumption math.identity: MathematicalPremise states 1 == 1
assumption stat.published: StatisticalModel
role anchor
role raw
role summary
inference endpt: anchor {
  noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.published
}
measurement b: summary = 1 +- 1
theory reference { param y in [1,3] predict anchor = y predict raw = 1 }
theory alt { param y in [1,3] predict anchor = y predict raw = 1 }
theory proposal extends reference { predict summary = 1 }
rule conversion: (raw) -> summary requires math.identity grants regime.base = raw
claim identity: 1 == 1 discharges math.identity by exact_rational
compare probe: endpt ~ reference by exclusion_contour
compare result: b ~ proposal accept chi2 <= 1 by consistency_graph
scope frozen {
  baseline reference
  limit price <= 0
  check probe
  check identity after probe
  check result
}
"#;
    for (model, expected) in [("reference", 0), ("alt", 0), ("reference at y = 2", 1)] {
        let source = source.replace("~ reference by", &format!("~ {model} by"));
        let report = audit(&source, "", None);
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.complexity.dropped_assumptions, expected, "{model}");
        assert_eq!(summary.complexity.price, expected, "{model}");
        assert_eq!(
            report.findings["identity"].disposition.class_key(),
            if expected == 1 {
                "conditional_result"
            } else {
                "blocked"
            }
        );
    }
}
