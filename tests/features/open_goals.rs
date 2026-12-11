use plumb::check::{MemoryStore, Report, audit_with_modules, check_with_modules};
use plumb::domain::{AuditStatus, ExecutionState, GoalKind, OpenGoal, Receipt, ResolutionPath};
use plumb::evidence::{ReceiptMetadata, build_receipt};
use plumb::syntax::span::{FileId, SourceFile};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

const REFEREE: &str = r#"
role probe.speed: km/s
role probe.ratio
assumption regime.compression: RegimeApproximation
assumption regime.template: RegimeApproximation
measurement speed: probe.speed = 10 +- 1 km/s
measurement ratio: probe.ratio = 2 +- 1
inference summary: probe.ratio = 2 +- 1 {
  conditioned on compressed requires regime.compression, regime.template
}
scope frozen {
    check speed_block: speed accept chi2 <= 4
    check ratio_block: ratio accept chi2 <= 4
}
"#;

const CANDIDATE: &str = r#"
theory proposal {
  param v in [8, 12] km/s
  param x in [1, 3]
  predict probe.speed = v
  predict probe.ratio = x
}
"#;

fn audit(library: &str, candidate: &str) -> Report {
    let report = audit_with_modules(
        &[SourceFile::new("proposal.plumb", candidate)],
        &BTreeMap::from([(
            "referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", library),
        )]),
        &MemoryStore::default(),
        "proposal",
        "frozen",
        None,
    );
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    described(report)
}

fn check(source: &str, store: &MemoryStore) -> Report {
    let report = check_with_modules(
        &[SourceFile::new("module.plumb", source)],
        &BTreeMap::new(),
        store,
    );
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    described(report)
}

/// Every goal reads as a complete sentence, even for a premise declared without a statement.
fn described(report: Report) -> Report {
    for goal in &report.open_goals {
        let summary = goal.summary.trim_end();
        assert!(!summary.is_empty() && !summary.ends_with(':'), "{goal:#?}");
    }
    report
}

fn status(report: &Report) -> AuditStatus {
    report.audit_summary.as_ref().unwrap().status
}

fn goals(report: &Report, kind: GoalKind) -> Vec<&OpenGoal> {
    report
        .open_goals
        .iter()
        .filter(|g| g.kind == kind)
        .collect()
}

/// Goals that keep a check from settling; `unproved_assumption` goals never do.
fn blocking(report: &Report) -> Vec<&OpenGoal> {
    report
        .open_goals
        .iter()
        .filter(|g| g.kind != GoalKind::UnprovedAssumption)
        .collect()
}

fn only(report: &Report, kind: GoalKind) -> &OpenGoal {
    match goals(report, kind).as_slice() {
        [goal] => goal,
        other => panic!("expected one {kind:?} goal, found {other:#?}"),
    }
}

fn with_summary_block(library: &str) -> String {
    library.replace(
        "    check ratio_block: ratio accept chi2 <= 4\n",
        "    check ratio_block: ratio accept chi2 <= 4\n    check summary_block: summary accept chi2 <= 4\n",
    )
}

fn sha256_hex(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn receipt(report: &Report) -> Receipt {
    let receipt = build_receipt(
        ReceiptMetadata {
            workspace_lock_sha256: None,
            audit: None,
            predecessor_attempt_id: None,
            target: "proposal.plumb".into(),
            std_lock_sha256: String::new(),
            inputs_sha256: String::new(),
            execution: ExecutionState::Completed,
        },
        report.to_audit_body(None),
    )
    .unwrap();
    let parsed: Receipt = serde_json::from_slice(&serde_json::to_vec(&receipt).unwrap()).unwrap();
    assert_eq!(parsed.body, receipt.body);
    parsed
}

#[test]
fn missing_prediction_names_the_role_unit_and_theory() {
    let complete = audit(REFEREE, CANDIDATE);
    assert_eq!(status(&complete), AuditStatus::Consistent);
    assert!(blocking(&complete).is_empty(), "{:#?}", complete.open_goals);

    let report = audit(
        REFEREE,
        &CANDIDATE.replace("  predict probe.speed = v\n", ""),
    );
    assert_eq!(status(&report), AuditStatus::Incomplete);
    let goal = only(&report, GoalKind::MissingPrediction);
    assert_eq!(
        goal.id,
        "goal:frozen::speed_block:missing_prediction:probe.speed"
    );
    assert_eq!(goal.block.as_deref(), Some("frozen::speed_block"));
    assert_eq!(goal.observation.as_deref(), Some("speed"));
    assert_eq!(goal.role.as_deref(), Some("probe.speed"));
    assert_eq!(goal.expected_unit.as_deref(), Some("km/s"));
    assert_eq!(goal.theory.as_deref(), Some("proposal"));
    assert_eq!(
        goal.resolution_paths,
        [ResolutionPath::AddPrediction {
            theory: "proposal".into(),
            role: "probe.speed".into(),
            expected_unit: "km/s".into(),
            coordinate_axes: Vec::new(),
        }]
    );
    assert_eq!(blocking(&report).len(), 1, "{:#?}", report.open_goals);
}

#[test]
fn adding_the_missing_arm_exposes_a_certified_conflict() {
    let missing = audit(
        REFEREE,
        &CANDIDATE.replace("  predict probe.ratio = x\n", ""),
    );
    assert_eq!(status(&missing), AuditStatus::Incomplete);
    only(&missing, GoalKind::MissingPrediction);

    let conflict = audit(
        REFEREE,
        &CANDIDATE.replace("predict probe.ratio = x", "predict probe.ratio = x + 10"),
    );
    assert_eq!(status(&conflict), AuditStatus::Contradicted);
    assert!(blocking(&conflict).is_empty(), "{:#?}", conflict.open_goals);
}

#[test]
fn missing_vector_prediction_lists_its_coordinate_axes() {
    let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"axis","items":[
      {"id":"near","role":"demo.flux","unit":"mag","coordinate":"z=1"},
      {"id":"far","role":"demo.flux","unit":"mag","coordinate":"z=2"}
    ]}"#;
    let mut store = MemoryStore::default();
    store.insert_path("axis.json", sha256_hex(axes), axes.to_vec());
    let source = r#"
role demo.flux : mag
artifact flux_axes : Axes from "axis.json" rows 2
measurement raw : Vector[flux_axes, mag] { value 2 mag noise gaussian(sigma = 0.1 mag) }
theory proposal { param k in [0, 1] mag }
compare row_fit : raw ~ proposal accept chi2 <= 1 by consistency_graph
"#;
    let report = check(source, &store);
    let goal = only(&report, GoalKind::MissingPrediction);
    assert_eq!(goal.id, "goal:row_fit:missing_prediction:demo.flux");
    assert_eq!(goal.expected_unit.as_deref(), Some("mag"));
    assert_eq!(goal.coordinate_axes, ["z"]);
    assert!(report.audit_summary.is_none());

    let predicted = check(
        &source.replace(
            "theory proposal { param k in [0, 1] mag }",
            "theory proposal { param k in [2, 2] mag predict demo.flux(z) = k + 0 mag * z }",
        ),
        &store,
    );
    assert_eq!(
        predicted.findings["row_fit"].disposition.class_key(),
        "compared"
    );
    assert!(
        blocking(&predicted).is_empty(),
        "{:#?}",
        predicted.open_goals
    );
}

#[test]
fn broken_premise_lists_the_exact_missing_premises() {
    let library = with_summary_block(REFEREE);
    let report = audit(&library, CANDIDATE);
    assert_eq!(status(&report), AuditStatus::Incomplete);
    let goal = only(&report, GoalKind::BrokenPremise);
    assert_eq!(goal.id, "goal:frozen::summary_block:broken_premise:summary");
    assert_eq!(goal.observation.as_deref(), Some("summary"));
    assert_eq!(
        goal.missing_premises,
        ["regime.compression", "regime.template"]
    );
    assert!(goal.promotion_targets.is_empty());
    assert_eq!(
        goal.resolution_paths,
        [ResolutionPath::GrantPremises {
            observation: "summary".into(),
            missing_premises: vec!["regime.compression".into(), "regime.template".into()],
        }]
    );
    assert!(goals(&report, GoalKind::MissingPrediction).is_empty());
}

#[test]
fn a_revoked_inherited_premise_is_listed_alone() {
    let library = with_summary_block(REFEREE).replace(
        "scope frozen {",
        "scope frozen {\n    allow regime.compression, regime.template",
    );
    let granted = CANDIDATE.replace(
        "theory proposal {",
        "theory proposal {\n  assume regime.compression\n  assume regime.template",
    );
    assert_eq!(status(&audit(&library, &granted)), AuditStatus::Consistent);

    let revoked = granted.replace("theory proposal {", "theory base {")
        + "theory proposal extends base { relax regime.template }\n";
    let report = audit(&library, &revoked);
    assert_eq!(status(&report), AuditStatus::Incomplete);
    let goal = only(&report, GoalKind::BrokenPremise);
    assert_eq!(goal.missing_premises, ["regime.template"]);
}

#[test]
fn a_transfer_bridge_or_supersession_resolves_the_broken_premise() {
    let library = with_summary_block(REFEREE).replace(
        "scope frozen {",
        "scope frozen {\n    allow regime.compression, regime.template",
    );
    let bridged = CANDIDATE.replace(
        "theory proposal {",
        "theory proposal {\n  assume regime.compression\n  assume regime.template",
    );
    let report = audit(&library, &bridged);
    assert_eq!(status(&report), AuditStatus::Consistent);
    assert!(blocking(&report).is_empty(), "{:#?}", report.open_goals);

    let deeper = with_summary_block(REFEREE).replace(
        "scope frozen {",
        "measurement raw_ratio: probe.ratio = 2 +- 1 {\n  supersedes summary when not regime.compression, regime.template\n}\nscope frozen {",
    );
    let report = audit(&deeper, CANDIDATE);
    assert_eq!(status(&report), AuditStatus::Consistent);
    assert!(blocking(&report).is_empty(), "{:#?}", report.open_goals);
}

#[test]
fn a_routed_block_names_the_deeper_prediction_it_needs() {
    let library = with_summary_block(REFEREE).replace(
        "scope frozen {",
        "role probe.deep: km/s\nmeasurement deep: probe.deep = 10 +- 1 km/s {\n  supersedes summary when not regime.compression, regime.template\n}\nscope frozen {",
    );
    let report = audit(&library, CANDIDATE);
    assert_eq!(status(&report), AuditStatus::Incomplete);
    assert!(goals(&report, GoalKind::BrokenPremise).is_empty());
    let goal = only(&report, GoalKind::MissingPrediction);
    assert_eq!(
        goal.id,
        "goal:frozen::summary_block:missing_prediction:probe.deep"
    );
    assert_eq!(goal.observation.as_deref(), Some("deep"));
    assert_eq!(goal.expected_unit.as_deref(), Some("km/s"));

    let predicted = CANDIDATE.replace(
        "  predict probe.ratio = x\n",
        "  predict probe.ratio = x\n  predict probe.deep = v\n",
    );
    let report = audit(&library, &predicted);
    assert_eq!(status(&report), AuditStatus::Consistent);
    assert!(blocking(&report).is_empty(), "{:#?}", report.open_goals);
}

#[test]
fn competing_tiers_without_a_budget_stay_an_ambiguous_promotion() {
    let library = with_summary_block(REFEREE).replace(
        "scope frozen {",
        "measurement raw_a: probe.ratio = 2 +- 1 {\n  supersedes summary when not regime.compression\n}\nmeasurement raw_b: probe.ratio = 2 +- 1 {\n  supersedes summary when not regime.template\n}\nscope frozen {",
    );
    let report = audit(&library, CANDIDATE);
    let goal = only(&report, GoalKind::BrokenPremise);
    assert!(goal.promotion_targets.is_empty(), "{goal:#?}");
    assert!(
        goal.summary
            .contains("ambiguous promotion from `summary` to `raw_a`, `raw_b`"),
        "{goal:#?}"
    );
    let faced: Vec<_> = goal
        .resolution_paths
        .iter()
        .filter_map(|path| match path {
            ResolutionPath::PromoteObservation {
                to_observations,
                missing_premises,
                ..
            } => Some((to_observations.clone(), missing_premises.clone())),
            _ => None,
        })
        .collect();
    assert_eq!(
        faced,
        [
            (
                vec!["raw_a".to_owned()],
                vec!["regime.compression".to_owned()]
            ),
            (vec!["raw_b".to_owned()], vec!["regime.template".to_owned()]),
        ]
    );
}

#[test]
fn a_refused_supersession_keeps_the_candidate_bridge_first() {
    let route = |name: &str| {
        format!(
            "measurement {name}: probe.ratio = 2 +- 1 {{\n  supersedes summary when not regime.compression\n}}\n"
        )
    };
    let library = with_summary_block(REFEREE).replace(
        "scope frozen {",
        &format!("{}{}scope frozen {{", route("raw_a"), route("raw_b")),
    );
    let report = audit(&library, CANDIDATE);
    assert_eq!(status(&report), AuditStatus::Incomplete);
    let goal = only(&report, GoalKind::BrokenPremise);
    assert_eq!(
        goal.missing_premises,
        ["regime.compression", "regime.template"]
    );
    // Without a replacement budget neither the router nor the promotion picks a tier.
    assert!(goal.promotion_targets.is_empty(), "{goal:#?}");
    assert!(
        goal.summary.contains("supersession was refused")
            && goal
                .summary
                .contains("ambiguous promotion from `summary` to `raw_a`, `raw_b`"),
        "{goal:#?}"
    );
    let actions: Vec<_> = goal.resolution_paths.iter().map(|p| p.action()).collect();
    assert_eq!(
        actions,
        [
            "grant_premises",
            "promote_observation",
            "promote_observation"
        ]
    );
}

#[test]
fn supplying_the_premise_can_expose_a_conflict() {
    let library = with_summary_block(REFEREE)
        .replace(
            "inference summary: probe.ratio = 2",
            "inference summary: probe.ratio = 20",
        )
        .replace(
            "scope frozen {",
            "scope frozen {\n    allow regime.compression, regime.template",
        );
    let blocked = audit(&library, CANDIDATE);
    assert_eq!(status(&blocked), AuditStatus::Incomplete);
    only(&blocked, GoalKind::BrokenPremise);

    let bridged = CANDIDATE.replace(
        "theory proposal {",
        "theory proposal {\n  assume regime.compression\n  assume regime.template",
    );
    let report = audit(&library, &bridged);
    assert_eq!(status(&report), AuditStatus::Contradicted);
    assert!(blocking(&report).is_empty(), "{:#?}", report.open_goals);
}

#[test]
fn an_unrouted_superseding_observation_becomes_the_promotion_target() {
    let source = r#"
role probe.ratio
assumption regime.compression: RegimeApproximation
inference summary: probe.ratio = 2 +- 1 {
  conditioned on compressed requires regime.compression
}
measurement raw_ratio: probe.ratio = 2 +- 1 {
  supersedes summary when not regime.compression
}
theory proposal { param x in [1, 3] predict probe.ratio = x }
compare summary_fit : summary ~ proposal accept chi2 <= 4 by consistency_graph
"#;
    let report = check(source, &MemoryStore::default());
    let goal = only(&report, GoalKind::BrokenPremise);
    assert_eq!(goal.block.as_deref(), Some("summary_fit"));
    assert_eq!(goal.missing_premises, ["regime.compression"]);
    assert_eq!(goal.promotion_targets, ["raw_ratio"]);
    assert_eq!(
        goal.resolution_paths,
        [
            ResolutionPath::PromoteObservation {
                from_observation: "summary".into(),
                to_observations: vec!["raw_ratio".into()],
                missing_premises: vec!["regime.compression".into()],
            },
            ResolutionPath::GrantPremises {
                observation: "summary".into(),
                missing_premises: vec!["regime.compression".into()],
            },
        ]
    );

    let promoted = check(
        &source.replace("summary ~ proposal", "raw_ratio ~ proposal"),
        &MemoryStore::default(),
    );
    assert!(blocking(&promoted).is_empty(), "{:#?}", promoted.open_goals);
}

#[test]
fn open_obligations_are_missing_data_not_missing_predictions() {
    let library = REFEREE.replace(
        "    check ratio_block: ratio accept chi2 <= 4\n",
        "    check ratio_block: ratio accept chi2 <= 4\n    open depth \"A deeper probe is needed.\"\n",
    );
    let report = audit(&library, CANDIDATE);
    assert_eq!(status(&report), AuditStatus::Incomplete);
    let goal = only(&report, GoalKind::MissingData);
    assert_eq!(goal.id, "goal:depth:missing_data:depth");
    assert!(
        goal.summary.contains("A deeper probe is needed."),
        "{goal:#?}"
    );
    assert_eq!(
        goal.resolution_paths,
        [ResolutionPath::SupplyEmpiricalInput {
            target: "depth".into(),
            reason: "open_obligation".into(),
        }]
    );
    assert!(goals(&report, GoalKind::MissingPrediction).is_empty());
    assert!(goals(&report, GoalKind::BrokenPremise).is_empty());
}

#[test]
fn supplying_the_data_closes_or_contradicts() {
    let open = REFEREE.replace(
        "    check ratio_block: ratio accept chi2 <= 4\n",
        "    check ratio_block: ratio accept chi2 <= 4\n    open depth \"A deeper probe is needed.\"\n",
    );
    only(&audit(&open, CANDIDATE), GoalKind::MissingData);

    let supplied = |value: &str| {
        REFEREE
            .replace(
                "scope frozen {",
                &format!("measurement depth: probe.ratio = {value} +- 1\nscope frozen {{"),
            )
            .replace(
                "    check ratio_block: ratio accept chi2 <= 4\n",
                "    check ratio_block: ratio accept chi2 <= 4\n    check depth_block: depth accept chi2 <= 4\n",
            )
    };
    let closed = audit(&supplied("2"), CANDIDATE);
    assert_eq!(status(&closed), AuditStatus::Consistent);
    assert!(blocking(&closed).is_empty(), "{:#?}", closed.open_goals);

    let conflict = audit(&supplied("40"), CANDIDATE);
    assert_eq!(status(&conflict), AuditStatus::Contradicted);
    assert!(blocking(&conflict).is_empty(), "{:#?}", conflict.open_goals);
}

#[test]
fn shared_data_is_missing_data_even_with_every_prediction_present() {
    let source = r#"
role r
measurement a: r = 1 +- 1
measurement b: r {
  value a + 0
}
theory proposal { param x in [0, 4] predict r = x }
compare twice : a, b ~ proposal accept chi2 <= 4 by gaussian_ldlt
"#;
    let report = check(source, &MemoryStore::default());
    let goal = only(&report, GoalKind::MissingData);
    assert_eq!(goal.block.as_deref(), Some("twice"));
    assert_eq!(
        goal.resolution_paths,
        [ResolutionPath::SupplyEmpiricalInput {
            target: "twice".into(),
            reason: "unknown_dataset_dependence".into(),
        }]
    );
    assert!(goals(&report, GoalKind::MissingPrediction).is_empty());
}

const PREMISES: &str = r#"
assumption numeric.series_cutoff : NumericalApproximation "Three series terms suffice."
assumption math.sum : MathematicalPremise "One and one make two."
  states 1 + 1 == 2

claim sum_is_two : 1 + 1 == 2
  discharges math.sum
  by exact_rational

role demo.signal : Dimensionless
measurement reading : demo.signal = 2 +- 1
theory steady {
  param x : Dimensionless
  predict demo.signal = x assuming numeric.series_cutoff, math.sum
}
compare steady_fits : reading ~ steady
  at x = 2
  accept chi2 <= 4
  by gaussian_ldlt
"#;

fn unproved(report: &Report) -> Vec<&str> {
    goals(report, GoalKind::UnprovedAssumption)
        .into_iter()
        .map(OpenGoal::target)
        .collect()
}

/// The unproved assumptions whose goal suggests discharging them with a claim.
fn dischargeable(report: &Report) -> Vec<&str> {
    goals(report, GoalKind::UnprovedAssumption)
        .into_iter()
        .filter_map(|g| match g.resolution_paths.as_slice() {
            [ResolutionPath::DischargeAssumption { assumption_id, .. }] => {
                assert_eq!(assumption_id, g.target());
                Some(assumption_id.as_str())
            }
            [] => None,
            other => panic!("{other:#?}"),
        })
        .collect()
}

#[test]
fn each_open_premise_is_an_unproved_assumption_goal_until_proved() {
    let proved = check(PREMISES, &MemoryStore::default());
    assert_eq!(
        proved.findings["steady_fits"].disposition.class_key(),
        "compared"
    );
    assert!(blocking(&proved).is_empty(), "{:#?}", proved.open_goals);
    assert!(unproved(&proved).contains(&"numeric.series_cutoff"));
    assert!(!unproved(&proved).contains(&"math.sum"));
    let goal = goals(&proved, GoalKind::UnprovedAssumption)
        .into_iter()
        .find(|g| g.id == "goal:module:unproved_assumption:numeric.series_cutoff")
        .unwrap();
    assert_eq!(
        goal.resolution_paths,
        [ResolutionPath::DischargeAssumption {
            assumption_id: "numeric.series_cutoff".into(),
            needs_statement: true,
            suggested_checkers: vec![
                "certified_quadrature".into(),
                "ode_residual".into(),
                "ode_enclosure".into(),
                "interval_enclosure".into(),
                "lean".into()
            ],
        }]
    );
    assert_eq!(
        goal.resolution_paths[0].text(),
        "state a proposition on `numeric.series_cutoff` (`states ...`) and discharge it with certified_quadrature, ode_residual, ode_enclosure, interval_enclosure, or lean"
    );
    let stated = check(
        &PREMISES.replace(
            "\"Three series terms suffice.\"\n",
            "\"Three series terms suffice.\"\n  states 1 <= 2\n",
        ),
        &MemoryStore::default(),
    );
    let goal = goals(&stated, GoalKind::UnprovedAssumption)
        .into_iter()
        .find(|g| g.target() == "numeric.series_cutoff")
        .unwrap();
    assert_eq!(
        goal.resolution_paths[0].text(),
        "discharge `numeric.series_cutoff` with certified_quadrature, ode_residual, ode_enclosure, interval_enclosure, or lean"
    );
    let open = &proved.to_audit_body(None).axiom_summary.open_premise_ids;
    assert_eq!(
        unproved(&proved),
        open.iter().map(String::as_str).collect::<Vec<_>>()
    );

    let unproved_premise = check(
        &PREMISES
            .replace("  states 1 + 1 == 2\n", "")
            .replace("  discharges math.sum\n", ""),
        &MemoryStore::default(),
    );
    assert_eq!(
        unproved_premise.findings["steady_fits"]
            .disposition
            .class_key(),
        "compared"
    );
    assert!(unproved(&unproved_premise).contains(&"math.sum"));

    let conflict = check(
        &PREMISES.replace("demo.signal = 2 +- 1", "demo.signal = 20 +- 1"),
        &MemoryStore::default(),
    );
    assert_eq!(
        conflict.findings["steady_fits"].disposition.class_key(),
        "conflict"
    );
    assert!(blocking(&conflict).is_empty(), "{:#?}", conflict.open_goals);
    assert!(unproved(&conflict).contains(&"numeric.series_cutoff"));
    assert!(dischargeable(&conflict).contains(&"numeric.series_cutoff"));
}

#[test]
fn only_a_premise_the_module_may_discharge_suggests_checkers() {
    let module = PREMISES.replace(
        "assuming numeric.series_cutoff, math.sum",
        "assuming numeric.series_cutoff, math.sum, regime.linear",
    ) + "assumption regime.linear : RegimeApproximation \"Linear response suffices.\"\n";
    let report = check(&module, &MemoryStore::default());
    assert!(unproved(&report).contains(&"regime.linear"));
    assert!(!dischargeable(&report).contains(&"regime.linear"));
    assert!(dischargeable(&report).contains(&"numeric.series_cutoff"));
    let goal = goals(&report, GoalKind::UnprovedAssumption)
        .into_iter()
        .find(|g| g.target() == "regime.linear")
        .unwrap();
    assert_eq!(goal.next_step(), None);
    assert_eq!(
        goal.assumption_kind,
        Some(plumb::domain::AssumptionKind::RegimeApproximation)
    );
    assert_eq!(
        goal.summary,
        "`regime.linear` (regime_approximation) is not discharged: Linear response suffices."
    );

    let rendered = plumb::report::render_goals(&report.open_goals);
    assert!(rendered.contains("\n  - regime.linear\n"), "{rendered}");
    assert!(!rendered.contains("  - \n"), "{rendered}");
    assert!(
        !rendered.contains("discharge `regime.linear`"),
        "{rendered}"
    );
}

#[test]
fn an_assumption_without_a_statement_still_names_its_goal() {
    let module = PREMISES.replace(
        "assuming numeric.series_cutoff, math.sum",
        "assuming numeric.series_cutoff, math.sum, regime.linear",
    ) + "assumption regime.linear : RegimeApproximation\n";
    let report = check(&module, &MemoryStore::default());
    let goal = goals(&report, GoalKind::UnprovedAssumption)
        .into_iter()
        .find(|g| g.target() == "regime.linear")
        .unwrap();
    assert_eq!(
        goal.summary,
        "`regime.linear` (regime_approximation) is not discharged"
    );
}

const STD_PREMISE: &str = r#"
assumption math.std_sum : MathematicalPremise "One and one make two."
  states 1 + 1 == 2
"#;

fn check_with_std_premise(entry: SourceFile) -> Report {
    let report = check_with_modules(
        &[entry],
        &BTreeMap::from([(
            "std.demo_premises".into(),
            SourceFile::with_id(FileId(1), "std/demo_premises.plumb", STD_PREMISE),
        )]),
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    report
}

#[test]
fn a_standard_library_premise_suggests_no_workspace_discharge() {
    let module = format!(
        "import std.demo_premises\n{}",
        PREMISES.replace(
            "assuming numeric.series_cutoff, math.sum",
            "assuming numeric.series_cutoff, math.sum, math.std_sum",
        )
    );
    let workspace = check_with_std_premise(SourceFile::new("module.plumb", &module));
    assert!(unproved(&workspace).contains(&"math.std_sum"));
    assert!(!dischargeable(&workspace).contains(&"math.std_sum"));
    assert!(dischargeable(&workspace).contains(&"numeric.series_cutoff"));

    // Standard library trust comes only from the loader's marker, never from a path.
    for name in ["std/demo_entry.plumb", "my-proj/std/demo_entry.plumb"] {
        let unmarked = check_with_std_premise(SourceFile::new(name, &module));
        assert!(
            !dischargeable(&unmarked).contains(&"math.std_sum"),
            "{name}"
        );
    }
    let marked = SourceFile::new("std/demo_entry.plumb", &module).verified_as("std.demo_entry");
    let std_entry = check_with_std_premise(marked);
    assert!(dischargeable(&std_entry).contains(&"math.std_sum"));
}

#[test]
fn only_a_marked_standard_library_entry_discharges_a_standard_library_premise() {
    let module = "import std.demo_premises\nclaim std_sum : 1 + 1 == 2\n  discharges math.std_sum\n  by exact_rational\n";
    let library = BTreeMap::from([(
        "std.demo_premises".to_owned(),
        SourceFile::with_id(FileId(1), "std/demo_premises.plumb", STD_PREMISE),
    )]);
    let run = |entry: SourceFile| check_with_modules(&[entry], &library, &MemoryStore::default());

    let marked = SourceFile::new("std/demo_entry.plumb", module).verified_as("std.demo_entry");
    let report = run(marked);
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);

    for name in ["std/demo_entry.plumb", "my-proj/std/demo_entry.plumb"] {
        let report = run(SourceFile::new(name, module));
        assert!(
            report.diagnostics.iter().any(|d| d.code.as_str() == "P0207"
                && d.message
                    .contains("only the standard library can discharge it")),
            "{name}: {:#?}",
            report.diagnostics
        );
    }
}

#[test]
fn unproved_assumptions_never_change_the_status() {
    let library = REFEREE.replace(
        "scope frozen {",
        "assumption numeric.truncation: NumericalApproximation\nscope frozen {\n    allow regime.compression, numeric.truncation",
    );
    let assuming = CANDIDATE.replace(
        "theory proposal {",
        "theory proposal {\n  assume regime.compression\n  assume numeric.truncation",
    );
    let report = audit(&library, &assuming);
    assert_eq!(status(&report), AuditStatus::Consistent);
    assert!(blocking(&report).is_empty(), "{:#?}", report.open_goals);
    assert!(
        unproved(&report).contains(&"numeric.truncation"),
        "{:#?}",
        report.open_goals
    );
    // A candidate never discharges a referee premise, so no checker is suggested.
    assert!(
        !dischargeable(&report).contains(&"numeric.truncation"),
        "{:#?}",
        report.open_goals
    );
    assert_eq!(
        report.audit_summary.as_ref().unwrap().next_action.as_str(),
        "review_assumptions"
    );

    let conflict = audit(
        &library,
        &assuming.replace("predict probe.ratio = x", "predict probe.ratio = x + 10"),
    );
    assert_eq!(status(&conflict), AuditStatus::Contradicted);
    assert!(unproved(&conflict).contains(&"numeric.truncation"));
}

#[test]
fn goals_are_sorted_deterministically_and_round_trip_strictly() {
    let library = with_summary_block(REFEREE).replace(
        "    check ratio_block: ratio accept chi2 <= 4\n",
        "    check ratio_block: ratio accept chi2 <= 4\n    open depth \"A deeper probe is needed.\"\n",
    );
    let candidate = CANDIDATE.replace("  predict probe.speed = v\n", "");
    let first = audit(&library, &candidate);
    let second = audit(&library, &candidate);
    assert_eq!(first.open_goals, second.open_goals);
    let mut kinds: Vec<_> = first.open_goals.iter().map(|g| g.kind).collect();
    kinds.dedup();
    assert_eq!(
        kinds,
        [
            GoalKind::MissingPrediction,
            GoalKind::BrokenPremise,
            GoalKind::MissingData,
            GoalKind::UnprovedAssumption,
        ]
    );
    let mut sorted = first.open_goals.clone();
    sorted.sort_by(|a, b| {
        (a.kind, &a.block, &a.observation, &a.id).cmp(&(b.kind, &b.block, &b.observation, &b.id))
    });
    assert_eq!(sorted, first.open_goals);

    let parsed = receipt(&first);
    assert_eq!(parsed.body.open_goals, first.open_goals);
    let mut value = serde_json::to_value(&first.open_goals[0]).unwrap();
    value["unexpected"] = serde_json::json!(true);
    assert!(serde_json::from_value::<OpenGoal>(value).is_err());

    let markdown = plumb::report::render_markdown(&parsed);
    let summary = markdown.find("## Audit Summary").unwrap();
    let table = markdown.find("## Open Goals").unwrap();
    let coverage = markdown.find("## Coverage").unwrap();
    assert!(summary < table && table < coverage, "{markdown}");
    assert!(markdown.contains("| Kind | Block / Target | Missing / Kind | Suggested Next Step |"));
    assert!(
        markdown.contains("| `RegimeApproximation` | — |"),
        "{markdown}"
    );
    assert!(markdown.contains("`regime.compression`, `regime.template`"));

    let terminal = plumb::report::render_terminal_summary(&parsed.body);
    let unproved = goals(&first, GoalKind::UnprovedAssumption).len();
    assert!(
        terminal.contains(&format!(
            "goals        open={}  missing_prediction=1  broken_premise=1  missing_data=1  unproved_assumption={unproved}",
            3 + unproved
        )),
        "{terminal}"
    );
    assert!(
        terminal.contains("  - missing_prediction frozen::speed_block / probe.speed"),
        "{terminal}"
    );
    assert!(!terminal.contains("  - unproved_assumption"), "{terminal}");
}

#[test]
fn plumb_goals_prints_a_grouped_list_and_strict_json() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("module.plumb");
    std::fs::write(
        &file,
        "role probe.ratio\nmeasurement ratio: probe.ratio = 2 +- 1\ntheory proposal { param x in [1, 3] }\ncompare ratio_fit : ratio ~ proposal accept chi2 <= 4 by consistency_graph\n",
    )
    .unwrap();
    let run = |args: &[&str]| {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(dir.path())
            .env("PLUMB_CACHE_DIR", dir.path().join(".cache"))
            .args(args)
            .output()
            .unwrap();
        assert!(out.status.success(), "{args:?} {out:?}");
        String::from_utf8(out.stdout).unwrap()
    };
    let checked = run(&["check", "module.plumb"]);
    assert!(
        checked.contains("goals        open=1  missing_prediction=1\n  - missing_prediction ratio_fit / probe.ratio: predict `probe.ratio` from `proposal`\n"),
        "{checked}"
    );
    let text = run(&["goals", "module.plumb"]);
    assert!(
        text.starts_with("plumb goals  module.plumb\ngoals        open=1  missing_prediction=1\n\nMissing Predictions (1)\n"),
        "{text}"
    );
    assert!(
        text.contains("next: predict `probe.ratio` from `proposal`"),
        "{text}"
    );

    let json: serde_json::Value =
        serde_json::from_str(&run(&["goals", "module.plumb", "--json"])).unwrap();
    assert_eq!(json.as_object().unwrap().len(), 2, "{json}");
    assert_eq!(json["status"], serde_json::Value::Null);
    let goals: Vec<OpenGoal> = serde_json::from_value(json["open_goals"].clone()).unwrap();
    assert_eq!(goals[0].id, "goal:ratio_fit:missing_prediction:probe.ratio");
    assert!(
        goals[1..]
            .iter()
            .all(|g| g.kind == GoalKind::UnprovedAssumption),
        "{goals:#?}"
    );
}
