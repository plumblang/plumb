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

const CALIBRATION: &str = r#"
assumption ontology.instrument: PhysicalOntology "Sensor law."
assumption stat.hold: StatisticalModel "Condition on the calibration centre."
assumption stat.local: StatisticalModel "Local reduction."
def reading = 4
inference anchor: lab.signal = reading +- 1 {
  conditioned on instrument requires ontology.instrument
}
def nominal = reading fixed from anchor assuming stat.hold
def limit = nominal
"#;

fn assert_missing(report: &Report, name: &str) {
    let finding = &report.findings[name];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), .. }
                if id == "ontology.instrument"
        ),
        "{finding:?}"
    );
    assert!(finding.assumptions.contains("ontology.instrument"));
    assert!(finding.assumptions.contains("stat.hold"));
    assert_eq!(
        finding.measures.get("conditioning.missing.anchor"),
        Some(&"ontology.instrument".into()),
        "{finding:?}"
    );
    assert!(!finding.measures.keys().any(|key| key.starts_with("chi2")));
}

#[test]
fn shared_and_local_scales_have_the_same_conditioning_on_either_side() {
    let names = [
        "local_noise",
        "scaled",
        "response",
        "shared_box",
        "local_box",
        "guarded",
    ];
    let comparisons = names.iter().map(|name| format!(
        "compare left_{name}: {name} ~ raw assuming stat.local accept chi2 <= 9 by bounded_gaussian\n\
         compare right_{name}: raw ~ {name} assuming stat.local accept chi2 <= 9 by bounded_gaussian\n"
    )).collect::<String>();
    let checked = lab(&format!(r#"
{CALIBRATION}
nuisance gain: Dimensionless ~ gaussian(sigma = limit)
nuisance unit_gain: Dimensionless ~ gaussian(sigma = 1)
bounded drift: abs(delta) <= limit
inference local_noise: lab.signal {{ value 6 noise gaussian(sigma = limit) }}
inference scaled: lab.signal {{ value 6 shared gain along 1 noise gaussian(sigma = 1) }}
inference response: lab.signal {{ value 6 shared unit_gain along limit noise gaussian(sigma = 1) }}
inference shared_box: lab.signal {{ value 6 shared drift along 1 noise gaussian(sigma = 1) }}
inference local_box: lab.signal {{ value 6 bounded local: abs(delta) <= limit along 1 noise gaussian(sigma = 1) }}
inference guarded: lab.signal = 4 +- 1 {{
  conditioned on local_fit requires stat.local valid when predicted <= limit
}}
theory zero {{ predict lab.signal = 0 }}
compare granted: scaled ~ zero assuming ontology.instrument accept chi2 <= 9 by gaussian_ldlt
compare conflict_control: scaled ~ zero assuming ontology.instrument accept chi2 <= 1 by gaussian_ldlt
compare granted_box: shared_box ~ zero assuming ontology.instrument accept chi2 <= 9 by bounded_gaussian
compare local_control: local_box ~ zero assuming ontology.instrument accept chi2 <= 9 by bounded_gaussian
{comparisons}
"#))
    .check();
    checked.assert_clean();
    for obs in names {
        for side in ["left", "right"] {
            assert_missing(&checked.report, &format!("{side}_{obs}"));
        }
    }
    checked.assert_class("granted", "compared");
    checked.assert_measure("granted", "chi2", rat(36, 17));
    checked.assert_class("conflict_control", "conflict");
    for id in ["granted_box", "local_control"] {
        checked.assert_class(id, "systematics_limited");
    }
}

#[test]
fn a_covariance_including_a_nuisance_inherits_its_prerequisites_once() {
    let digest = crate::support::fixtures::sha256_hex(&axis("raw"));
    let data = serde_json::json!({
        "schema_version": "plumb.table/v1", "id": "signals", "axis_manifest_sha256": digest,
        "columns": ["v"], "rows": [{"label": "raw", "values": {"v": "6"}}]
    });
    let covariance = serde_json::json!({
        "schema_version": "plumb.matrix/v1", "id": "covariance", "axis_manifest_sha256": digest,
        "includes": ["gain"], "labels": ["raw"], "entries": [["17"]]
    });
    let checked = lab(&format!(
        r#"
{CALIBRATION}
nuisance gain: Dimensionless ~ gaussian(sigma = limit)
artifact signals: Table from "signals.json" axes rows_axis rows 1
artifact covariance: Matrix from "covariance.json" axes rows_axis includes gain
inference datum: Vector[rows_axis, Dimensionless] {{
  value signals["v"]
  noise gaussian(cov = covariance)
}}
theory zero {{ predict lab.signal = 0 }}
compare missing: datum ~ zero accept chi2 <= 9 by gaussian_ldlt
compare granted: datum ~ zero assuming ontology.instrument accept chi2 <= 9 by gaussian_ldlt
"#
    ))
    .with_artifact("signals", serde_json::to_vec(&data).unwrap())
    .with_artifact("covariance", serde_json::to_vec(&covariance).unwrap())
    .check();
    checked.assert_clean();
    assert_missing(&checked.report, "missing");
    checked.assert_class("granted", "compared");
    checked.assert_measure("granted", "chi2", rat(36, 17));
}

#[test]
fn a_common_noise_scale_is_not_an_additional_measured_centre() {
    let checked = lab(&format!(
        r#"
{CALIBRATION}
nuisance drift: Dimensionless ~ gaussian(sigma = limit)
inference one: lab.signal {{ value 2 shared drift along 1 noise gaussian(sigma = 1) }}
inference two: lab.signal {{ value 6 shared drift along 1 noise gaussian(sigma = 1) }}
compare missing: one ~ two accept chi2 <= 9 by gaussian_ldlt
compare difference: one ~ two assuming ontology.instrument accept chi2 <= 9 by gaussian_ldlt
"#
    ))
    .check();
    checked.assert_clean();
    assert_missing(&checked.report, "missing");
    checked.assert_class("difference", "compared");
    checked.assert_measure("difference", "chi2", rat(8, 1));
}

#[test]
fn a_fit_checks_its_decision_inputs_before_scoring_or_emitting() {
    let checked = lab(&format!(
        r#"
{CALIBRATION}
fit accepted: raw ~ linear(design) as coords
  emit (value_out: lab.signal = coords["p"])
  accept coords["p"] <= limit by validated_gls
fit rejected: raw ~ linear(design)
  accept q["p"] > limit by validated_gls
fit indirect: raw ~ linear(design)
  accept chi2 <= limit by validated_gls
fit validity: raw ~ linear(design)
  valid p in [-1, limit] by validated_gls
fit lower_bound: raw ~ linear(design)
  valid p in [-limit, 1] by validated_gls
fit likelihood: raw ~ linear(design)
  emit (value_out: lab.signal = q["p"])
  defect <= limit by validated_gls
fit adjusted: raw ~ linear(design) + limit
  by validated_gls
fit authorized: raw ~ linear(design) as coords
  emit (value_out: lab.signal = coords["p"])
  assuming ontology.instrument accept coords["p"] <= limit by validated_gls
fit genuine: raw ~ linear(design)
  assuming ontology.instrument accept q["p"] > limit by validated_gls
theory trial {{ predict lab.signal = 0 }}
compare withheld: accepted.value_out ~ trial by gaussian_ldlt
compare revoked: authorized.value_out ~ trial by gaussian_ldlt
compare granted: authorized.value_out ~ trial assuming ontology.instrument by gaussian_ldlt
"#
    ))
    .check();
    checked.assert_clean();
    for fit in [
        "accepted",
        "rejected",
        "indirect",
        "validity",
        "lower_bound",
        "likelihood",
        "adjusted",
    ] {
        assert_missing(&checked.report, fit);
        assert!(!checked.report.emitted.contains_key(fit));
    }
    assert!(!checked.report.emitted.contains_key("accepted.value_out"));
    checked.assert_blocked_by("withheld", RefusalReason::BlockedByUpstream, "accepted");
    checked.assert_class("authorized", "compared");
    checked.assert_class("genuine", "conflict");
    checked.assert_blocked_by(
        "revoked",
        RefusalReason::IncompatibleConditioning,
        "ontology.instrument",
    );
    checked.assert_class("granted", "compared");
}

#[test]
fn fit_thresholds_use_only_the_selected_theory_and_the_scopes_authority() {
    for (allow, grant, authorized) in [
        ("", "", false),
        ("allow ontology.instrument", "", false),
        ("", "assume ontology.instrument", false),
        (
            "allow ontology.instrument",
            "assume ontology.instrument",
            true,
        ),
    ] {
        for (op, expected) in [("<=", "compared"), (">", "conflict")] {
            let inputs = lab(&format!(
                r#"
{CALIBRATION}
fit estimate: raw ~ linear(design)
  emit (result: lab.signal = q["p"])
  accept q["p"] {op} limit by validated_gls
scope frozen {{ {allow} check estimate }}
"#
            ));
            let report = audit(
                &inputs,
                &format!(
                    "theory unused {{ assume ontology.instrument predict lab.signal = 0 }}\ntheory trial {{ {grant} predict lab.signal = 0 }}"
                ),
            );
            if authorized {
                assert_eq!(
                    report.findings["estimate"].disposition.class_key(),
                    expected
                );
                assert_eq!(report.emitted.contains_key("estimate.result"), op == "<=");
            } else {
                assert_missing(&report, "estimate");
                assert_eq!(
                    report.audit_summary.unwrap().status,
                    AuditStatus::Incomplete
                );
                assert!(report.emitted.is_empty());
            }
        }
    }
}

#[test]
fn a_fit_used_only_in_a_companion_scope_uses_that_scopes_grants() {
    for (primary, companion, permitted) in [
        ("", "allow ontology.instrument", true),
        ("allow ontology.instrument", "", false),
    ] {
        let inputs = lab(&format!(
            r#"
{CALIBRATION}
fit estimate: raw ~ linear(design)
  emit (result: lab.signal = q["p"])
  accept q["p"] <= limit by validated_gls
measurement separate: lab.signal = 1 +- 1
scope frozen {{ share witness with external {primary} check control: separate accept chi2 <= 9 }}
scope external {{ {companion} check result: estimate.result accept chi2 <= 9 }}
"#
        ));
        let report = audit(
            &inputs,
            "theory trial { assume ontology.instrument predict lab.signal = 0 }",
        );
        assert_eq!(
            report.emitted.contains_key("estimate.result"),
            permitted,
            "{:?}",
            report.findings
        );
        assert_eq!(
            report.findings["external::result"].disposition.class_key(),
            if permitted { "compared" } else { "blocked" }
        );
    }
}

#[test]
fn a_baseline_must_qualify_for_a_fit_before_it_can_expose_a_conflict() {
    for (baseline_grant, eligible) in [("", false), ("assume ontology.instrument", true)] {
        let inputs = lab(&format!(
            r#"
{CALIBRATION}
fit estimate: raw ~ linear(design)
  accept q["p"] <= limit by validated_gls
measurement separate: lab.signal = 4 +- 1
theory reference {{ {baseline_grant} predict lab.signal = 0 }}
scope frozen {{
  baseline reference
  allow ontology.instrument
  check estimate
  check result: separate accept chi2 <= 1 after estimate
}}
"#
        ));
        let report = audit(
            &inputs,
            "theory trial extends reference { assume ontology.instrument param x in [0, 8] override predict lab.signal = x }",
        );
        for id in ["estimate", "frozen::result"] {
            let finding = &report.findings[id];
            assert_eq!(
                finding.disposition.class_key(),
                "compared",
                "baseline grant {eligible}, {id}: {:?}",
                finding.disposition
            );
        }
        let summary = report.audit_summary.unwrap();
        if eligible {
            assert_eq!(summary.status, AuditStatus::Accommodation);
            assert_eq!(summary.accommodation.unwrap().conflict_core, ["separate"]);
        } else {
            assert_eq!(summary.status, AuditStatus::Unresolved);
            assert!(summary.accommodation.is_none());
        }
    }
}

#[test]
fn comparison_controls_and_selected_predictions_cannot_hide_a_held_calibration() {
    let checked = lab(&format!(r#"
{CALIBRATION}
theory trial {{ param x in [0, 5] predict lab.signal = x }}
theory held {{ predict lab.signal = limit }}
theory boxed {{ param x in [0, limit] predict lab.signal = x }}
bounded systematic: abs(delta) <= limit
theory shifted {{ predict lab.signal = 5 shared systematic along 1 }}
compare cut: raw ~ trial at x = 1 accept chi2 <= limit by gaussian_ldlt
compare at_point: raw ~ trial at x = limit accept chi2 <= 9 by gaussian_ldlt
compare at_box: raw ~ trial at x in [0, limit] accept chi2 <= 9 by consistency_graph
compare default_box: raw ~ boxed accept chi2 <= 9 by consistency_graph
compare via_prediction: raw ~ held accept chi2 <= 9 by gaussian_ldlt
compare via_shift: raw ~ shifted accept chi2 <= 9 by bounded_gaussian
compare with_witness: raw ~ trial witness x = limit accept chi2 <= 9 by consistency_graph
compare consent: raw ~ trial at x = limit assuming ontology.instrument accept chi2 <= 9 by gaussian_ldlt
compare bound_control: raw ~ boxed at x in [0, 5] accept chi2 <= 9 by consistency_graph
"#))
    .check();
    checked.assert_clean();
    for id in [
        "cut",
        "at_point",
        "at_box",
        "default_box",
        "via_prediction",
        "via_shift",
        "with_witness",
    ] {
        assert_missing(&checked.report, id);
    }
    checked.assert_class("consent", "conflict");
    checked.assert_class("bound_control", "compared");
    assert!(
        !checked
            .finding("bound_control")
            .assumptions
            .contains("stat.hold")
    );
}

#[test]
fn a_covariance_scale_needs_its_premises_but_does_not_add_a_third_observation() {
    let checked = lab(&format!(
        r#"
{CALIBRATION}
measurement other: lab.signal = 5 +- 1
correlated pair: raw, other cov (limit / 8) assuming stat.local
correlated separate: raw, anchor cov 0.25
nuisance gain: Dimensionless ~ gaussian(sigma = limit)
inference calibrated: lab.signal {{ value 6 shared gain along 1 noise gaussian(sigma = 1) }}
compare missing: raw ~ other accept chi2 <= 9 by gaussian_ldlt
compare reversed: other ~ raw accept chi2 <= 9 by gaussian_ldlt
compare granted: raw ~ other assuming ontology.instrument accept chi2 <= 9 by gaussian_ldlt
compare scale_only: calibrated ~ raw assuming ontology.instrument accept chi2 <= 9 by gaussian_ldlt
"#
    ))
    .check();
    checked.assert_clean();
    for id in ["missing", "reversed"] {
        assert_missing(&checked.report, id);
    }
    checked.assert_class("granted", "conflict");
    checked.assert_measure("granted", "chi2", rat(25, 1));
    checked.assert_class("scale_only", "compared");
    checked.assert_measure("scale_only", "chi2", rat(2, 1));
}

#[test]
fn a_grant_does_not_certify_an_invalid_calibration_used_for_a_decision() {
    for (op, valid) in [("<", false), ("<=", true)] {
        let calibration = CALIBRATION.replace(
            "requires ontology.instrument",
            &format!("requires ontology.instrument valid when fiducial {op} 4"),
        );
        let checked = lab(&format!(
            r#"
{calibration}
fit decision: raw ~ linear(design)
  emit (result: lab.signal = q["p"])
  assuming ontology.instrument accept q["p"] <= limit by validated_gls
theory trial {{ predict lab.signal = 1 }}
compare point: raw ~ trial assuming ontology.instrument accept chi2 <= limit by gaussian_ldlt
compare graph: raw ~ trial assuming ontology.instrument accept chi2 <= limit by consistency_graph
"#
        ))
        .check();
        checked.assert_clean();
        for id in ["decision", "point", "graph"] {
            if valid {
                checked.assert_class(id, "compared");
            } else {
                checked.assert_blocked_by(id, RefusalReason::DomainViolation, "anchor");
            }
        }
        assert_eq!(
            checked.report.emitted.contains_key("decision.result"),
            valid
        );
    }
}

#[test]
fn a_conditioning_proof_supplied_by_the_referee_also_covers_fit_thresholds() {
    let calibration = CALIBRATION
        .replace("ontology.instrument", "math.unit")
        .replace(
            "PhysicalOntology \"Sensor law.\"",
            "MathematicalPremise \"One equals one.\" states 1 == 1",
        );
    let inputs = lab(&format!(
        r#"
{calibration}
claim unit: 1 == 1 discharges math.unit by exact_rational
fit estimate: raw ~ linear(design)
  emit (result: lab.signal = q["p"])
  accept q["p"] <= limit by validated_gls
scope frozen {{ check estimate check result: estimate.result accept chi2 <= 9 }}
"#
    ));
    let report = audit(&inputs, "theory trial { predict lab.signal = 0 }");
    for id in ["estimate", "frozen::result"] {
        let finding = &report.findings[id];
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        let premise = &finding.assumptions.assumptions["math.unit"];
        assert_eq!(premise.discharged_by.as_ref().unwrap().claim, "unit");
    }
}

#[test]
fn a_prediction_keeps_its_own_ontology_and_checks_its_calibration() {
    let checked = lab(&format!(
        r#"
{CALIBRATION}
assumption ontology.law: PhysicalOntology "Prediction model."
theory law {{ assume ontology.law def central = 2 }}
prediction tabulated: lab.signal {{
  value law.central
  assuming ontology.law
  derived from law
}}
prediction variation: lab.signal {{ value law.central derived from tabulated }}
prediction calibrated: lab.signal {{ value limit derived from tabulated }}
compare direct: raw ~ variation accept chi2 <= 9 by gaussian_ldlt
compare missing: raw ~ calibrated accept chi2 <= 9 by gaussian_ldlt
compare granted: raw ~ calibrated assuming ontology.instrument accept chi2 <= 9 by gaussian_ldlt
"#
    ))
    .check();
    checked.assert_clean();
    checked.assert_class("direct", "compared");
    checked.assert_assumptions("direct", &["ontology.law"]);
    assert_missing(&checked.report, "missing");
    checked.assert_class("granted", "conflict");
    checked.assert_measure("granted", "chi2", rat(16, 1));
}

#[test]
fn the_prediction_using_the_calibration_must_supply_its_own_grant() {
    for (first, second, granted) in [
        ("assuming ontology.instrument", "", true),
        ("", "assuming ontology.instrument", false),
    ] {
        let checked = lab(&format!(
            r#"
{CALIBRATION}
role lab.other: Dimensionless
measurement second: lab.other = 0 +- 1
theory trial {{
  predict lab.signal = limit {first}
  predict lab.other = 0 {second}
}}
theory boxed {{
  param x in [0, limit]
  predict lab.signal = x {first}
  predict lab.other = 0 {second}
}}
compare point: raw, second ~ trial accept chi2 <= 25 by gaussian_ldlt
compare box_fit: raw, second ~ boxed accept chi2 <= 25 by consistency_graph
compare independent: second ~ trial accept chi2 <= 25 by gaussian_ldlt
"#
        ))
        .check();
        checked.assert_clean();
        checked.assert_class("independent", "compared");
        assert!(
            !checked
                .finding("independent")
                .assumptions
                .contains("stat.hold")
        );
        for id in ["point", "box_fit"] {
            if granted {
                checked.assert_class(id, "compared");
            } else {
                assert_missing(&checked.report, id);
            }
        }
    }
}

#[test]
fn an_unqualified_scalar_cannot_set_the_noise_or_the_decision_threshold() {
    let checked = lab(&format!(r#"
{CALIBRATION}
def bare = reading
nuisance gain: Dimensionless ~ gaussian(sigma = bare)
nuisance unit_gain: Dimensionless ~ gaussian(sigma = 1)
bounded shift: abs(delta) <= bare
measurement second: lab.signal = 5 +- 1
correlated pair: raw, second cov (bare/8)
inference noisy: lab.signal {{ value 6 noise gaussian(sigma = bare) }}
inference scaled: lab.signal {{ value 6 shared gain along 1 noise gaussian(sigma = 1) }}
inference response: lab.signal {{ value 6 shared unit_gain along bare noise gaussian(sigma = 1) }}
inference boxed: lab.signal {{ value 6 shared shift along 1 noise gaussian(sigma = 1) }}
inference local_box: lab.signal {{ value 6 bounded drift: abs(delta) <= bare along 1 noise gaussian(sigma = 1) }}
inference within: lab.signal = 4 +- 1 {{
  conditioned on local_fit requires stat.local valid when predicted <= bare
}}
theory trial {{ predict lab.signal = 0 }}
compare covariance_case: raw ~ second accept chi2 <= 15 by gaussian_ldlt
compare test_noise: noisy ~ trial accept chi2 <= 9 by gaussian_ldlt
compare test_shared: scaled ~ trial accept chi2 <= 9 by bounded_gaussian
compare test_response: response ~ trial accept chi2 <= 9 by bounded_gaussian
compare test_box: boxed ~ trial accept chi2 <= 9 by bounded_gaussian
compare test_local_box: local_box ~ trial accept chi2 <= 9 by bounded_gaussian
compare test_guard: within ~ trial assuming stat.local accept chi2 <= 9 by gaussian_ldlt
compare test_threshold: second ~ trial accept chi2 <= bare by gaussian_ldlt
fit accepted: raw ~ linear(design)
  emit (value_out: lab.signal = q["p"])
  accept q["p"] <= bare by validated_gls
fit rejected: raw ~ linear(design)
  accept q["p"] > bare by validated_gls
fit valid_range: raw ~ linear(design)
  valid p in [-1, bare] by validated_gls
compare independent: raw ~ trial accept chi2 <= 4 by gaussian_ldlt
compare conflict: second ~ trial accept chi2 <= 4 by gaussian_ldlt
"#)).check();
    checked.assert_clean();
    for name in [
        "covariance_case",
        "test_noise",
        "test_shared",
        "test_response",
        "test_box",
        "test_local_box",
        "test_guard",
        "test_threshold",
        "accepted",
        "rejected",
        "valid_range",
    ] {
        let f = &checked.report.findings[name];
        assert!(
            matches!(
                f.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::UnspecifiedUncertainty
                        | RefusalReason::IncompatibleConditioning,
                    ..
                }
            ),
            "{f:?}"
        );
        assert!(f.assumptions.contains("ontology.instrument"), "{f:?}");
        assert!(!f.measures.keys().any(|key| key.starts_with("chi2")));
    }
    assert!(checked.report.emitted.is_empty());
    checked.assert_class("independent", "compared");
    checked.assert_class("conflict", "conflict");
}

#[test]
fn repeating_the_estimate_requires_its_premises_but_reusing_a_weight_does_not() {
    let source = r#"
assumption ontology.instrument: PhysicalOntology "Sensor law."
assumption stat.hold: StatisticalModel "Condition on the calibration centre."
assumption stat.local: StatisticalModel "Local reduction."
def low = 3
def high = 6
def replacement = 3
def reading = (2 * low + high) / 3
def again = (high + low * 2) / 3
inference anchor: lab.signal = reading +- 10 {
  conditioned on instrument requires ontology.instrument
}
def nominal = reading fixed from anchor assuming stat.hold
measurement second: lab.signal = 5 +- 1
theory trial { predict lab.signal = 0 }
inference replaced: lab.signal = again +- 1
measurement uncertain: lab.signal = 8 +- ((2 * low + high) / 3)
inference doubled: lab.signal = 8 +- (2 * again)
inference window: lab.signal = 4 +- 1 {
    conditioned on local_fit requires stat.local valid when abs(predicted - again) <= 6
}
inference within_limits: lab.signal = 4 +- 1 {
  conditioned on local_fit requires stat.local valid when predicted <= (2 * low + high) / 3
}
nuisance gain: Dimensionless ~ gaussian(sigma = (2 * low + high) / 3)
measurement scaled: lab.signal { value 6 shared gain along 1 noise gaussian(sigma = 1) }
compare replacement_test: replaced ~ trial accept chi2 <= 9 by gaussian_ldlt
compare noise_test: uncertain ~ trial accept chi2 <= 9 by gaussian_ldlt
compare nested_noise: doubled ~ trial accept chi2 <= 9 by gaussian_ldlt
compare window_test: window ~ trial assuming stat.local accept chi2 <= 9 by gaussian_ldlt
compare validity_test: within_limits ~ trial assuming stat.local accept chi2 <= 9 by gaussian_ldlt
compare scale_test: scaled ~ trial accept chi2 <= 9 by bounded_gaussian
fit accepted: raw ~ linear(design)
  emit (value_out: lab.signal = q["p"])
  accept q["p"] <= (2 * low + high) / 3 by validated_gls
fit rejected: raw ~ linear(design)
  accept q["p"] > again by validated_gls
inference held: lab.signal = 8 +- nominal
measurement different: lab.signal = 8 +- ((2 * replacement + high) / 3)
measurement part: lab.signal = 12 +- low
compare conditional_test: held ~ trial assuming ontology.instrument accept chi2 <= 9 by gaussian_ldlt
compare independent_test: different ~ trial accept chi2 <= 9 by gaussian_ldlt
compare conflict_test: part ~ trial accept chi2 <= 9 by gaussian_ldlt
"#;
    let checked = lab(source).check();
    checked.assert_clean();
    for name in [
        "replacement_test",
        "noise_test",
        "nested_noise",
        "window_test",
        "validity_test",
        "scale_test",
        "accepted",
        "rejected",
    ] {
        let f = &checked.report.findings[name];
        assert!(
            matches!(
                f.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::UnspecifiedUncertainty
                        | RefusalReason::IncompatibleConditioning
                        | RefusalReason::CircularCalibration,
                    ..
                }
            ),
            "{name}: {f:?}"
        );
        assert!(f.assumptions.contains("ontology.instrument"), "{f:?}");
        assert!(!f.measures.keys().any(|key| key.starts_with("chi2")));
    }
    assert!(checked.report.emitted.is_empty());
    let held = checked.assert_class("conditional_test", "compared");
    assert!(held.assumptions.contains("stat.hold"));
    assert_eq!(held.measures["chi2"], "4");
    assert_eq!(
        checked
            .assert_class("independent_test", "compared")
            .measures["chi2"],
        "4"
    );
    assert_eq!(
        checked.assert_class("conflict_test", "conflict").measures["chi2"],
        "16"
    );
}
