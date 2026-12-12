use crate::support::{Case, rat};
use plumb::check::{Report, audit_with_modules};
use plumb::domain::{AuditStatus, ConflictKind, Disposition, RefusalReason};
use plumb::syntax::diag::Code;
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

const INPUTS: &str = r#"
role lab.signal: Dimensionless
artifact rows_axis: Axes from "rows.json"
artifact parameters: Axes from "params.json"
artifact design: CSV layout matrix from "design.csv" axes parameters, rows_axis
def level = 4
measurement raw: lab.signal = level +- 1
"#;

fn axis(id: &str) -> Vec<u8> {
    serde_json::to_vec(&serde_json::json!({
        "schema_version": "plumb.axis_manifest/v1", "id": id,
        "items": [{"id": id, "role": "lab.signal", "unit": "1", "coordinate": ""}]
    }))
    .unwrap()
}

fn case(source: &str) -> Case {
    Case::inline("referee.plumb", &format!("{INPUTS}{source}"))
        .with_artifact("rows_axis", axis("raw"))
        .with_artifact("parameters", axis("p"))
        .with_artifact("design", b"1\n".to_vec())
}

#[test]
fn a_fit_cannot_subtract_its_own_input_before_or_after_solving() {
    let checked = case(
        r#"
def translated(x) = x - level
fit own_offset: raw ~ linear(design) + level as level
  emit (out: lab.signal = level["p"]) by validated_gls
fit own_emission: raw ~ linear(design) as coords
  emit (out: lab.signal = translated(coords["p"])) by validated_gls
fit independent: raw ~ linear(design) + 4 as level
  emit (out: lab.signal = level["p"]) by validated_gls
fit clean: raw ~ linear(design) as level
  emit (out: lab.signal = level["p"]) by validated_gls
theory zero_model { predict lab.signal = 0 }
compare calibrated: own_offset.out ~ zero_model accept chi2 <= 9 by gaussian_ldlt
compare adjusted: own_emission.out ~ zero_model accept chi2 <= 9 by gaussian_ldlt
compare control: independent.out ~ zero_model accept chi2 <= 9 by gaussian_ldlt
compare excluded: clean.out ~ zero_model accept chi2 <= 9 by gaussian_ldlt
"#,
    )
    .check();
    checked.assert_clean();
    for (fit, consumer) in [("own_offset", "calibrated"), ("own_emission", "adjusted")] {
        let refusal = checked.assert_blocked(fit, RefusalReason::CircularCalibration);
        assert_eq!(refusal.measures["overlap.first"], "level");
        assert!(
            !refusal.measures.contains_key("chi2_min.lo")
                && !refusal.measures.contains_key("chi2_min")
        );
        assert!(!checked.report.emitted.contains_key(&format!("{fit}.out")));
        checked.assert_blocked_by(consumer, RefusalReason::BlockedByUpstream, fit);
    }
    checked.assert_class("control", "compared");
    checked.assert_conflict("excluded", ConflictKind::CertifiedEnclosure);
    assert_eq!(checked.interval("excluded", "chi2").lo, rat(16, 1));
}

#[test]
fn a_fold_reuses_its_source_column_but_not_an_independent_column() {
    let samples = serde_json::to_vec(&serde_json::json!({
        "schema_version": "plumb.table/v1", "id": "samples",
        "axis_manifest_sha256": crate::support::fixtures::sha256_hex(&axis("raw")),
        "columns": ["v", "z"],
        "rows": [{"label": "raw", "values": {"v": "4", "z": "4"}}]
    }))
    .unwrap();
    let checked = case(
        r#"
artifact samples: Table[Dimensionless, Dimensionless] from "samples.json" axes rows_axis
measurement vector_input: Vector[rows_axis, Dimensionless] {
  value samples["v"]
  noise gaussian(sigma = 1)
}
def centre = sum(s in samples, s["v"])
def other = sum(s in samples, s["z"])
fit reused: vector_input ~ linear(design) + centre
  emit (out: lab.signal = q["p"]) by validated_gls
fit separate: vector_input ~ linear(design) + other
  emit (out: lab.signal = q["p"] + other) by validated_gls
theory zero_model { predict lab.signal = 0 }
compare control: separate.out ~ zero_model accept chi2 <= 9 by gaussian_ldlt
"#,
    )
    .with_artifact("samples", samples)
    .check();
    checked.assert_clean();
    let refusal = checked.assert_blocked("reused", RefusalReason::CircularCalibration);
    assert!(
        refusal.measures["overlap.first"]
            .as_str()
            .unwrap()
            .ends_with("#v")
    );
    checked.assert_conflict("control", ConflictKind::CertifiedEnclosure);
    assert_eq!(checked.interval("control", "chi2").lo, rat(16, 1));
}

const FITS: &str = r#"
fit via_offset: raw ~ linear(design) + (-reading) as q
  emit (out: lab.signal = q["p"]) by validated_gls
fit via_emit: raw ~ linear(design) as coords
  emit (out: lab.signal = coords["p"] + reading, plain: lab.signal = coords["p"])
  view shifted(out)
  view direct(plain)
  by validated_gls
"#;

const REFERENCE: &str = r#"
def central = 4
measurement anchor: lab.signal = central +- 1
assumption stat.hold: StatisticalModel "Condition on the calibration centre."
def reading = central fixed from anchor assuming stat.hold
"#;

const NOISY_CALIBRATION: &str = r#"
def reading = 4
assumption stat.fit: StatisticalModel "Independent calibration noise."
assumption ontology.instrument: PhysicalOntology "Sensor law."
inference anchor: lab.signal = reading +- 10 {
  assuming stat.fit
  conditioned on instrument requires ontology.instrument
}
"#;

#[test]
fn a_fit_must_account_for_a_separate_calibrations_noise() {
    let checked = case(&format!(
        r#"
{NOISY_CALIBRATION}
{FITS}
theory trial {{ predict lab.signal = 4 }}
inference propagated: lab.signal {{
  value raw + anchor
  conditioned on instrument requires ontology.instrument
}}
compare full: propagated ~ trial assuming ontology.instrument accept chi2 <= 9 by gaussian_ldlt
compare via_calibration: via_emit.out ~ trial accept chi2 <= 9 by gaussian_ldlt
"#
    ))
    .check();
    checked.assert_clean();
    for fit in ["via_offset", "via_emit"] {
        let refusal = checked.assert_blocked(fit, RefusalReason::UnspecifiedUncertainty);
        for premise in ["stat.fit", "ontology.instrument"] {
            assert!(refusal.assumptions.contains(premise));
        }
        assert!(!checked.report.emitted.contains_key(&format!("{fit}.out")));
    }
    checked.assert_blocked_by(
        "via_calibration",
        RefusalReason::BlockedByUpstream,
        "via_emit",
    );
    checked.assert_class("full", "compared");
    checked.assert_measure("full", "chi2", rat(16, 101));
}

#[test]
fn a_frozen_fit_cannot_promote_a_silent_plug_in_estimate_to_a_conflict() {
    for output in ["via_offset.out", "via_emit.out", "via_emit.shifted"] {
        let report = audit(
            NOISY_CALIBRATION,
            output,
            "theory trial { predict lab.signal = 4 }",
        );
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Incomplete
        );
        let downstream = &report.findings["frozen::result"];
        assert!(
            matches!(
                &downstream.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::BlockedByUpstream,
                    blocked_by: Some(upstream),
                    ..
                } if upstream == output.split_once('.').unwrap().0
            ),
            "{downstream:?}"
        );
        for premise in ["stat.fit", "ontology.instrument"] {
            assert!(downstream.assumptions.contains(premise), "{downstream:?}");
        }
    }
}

#[test]
fn calibration_is_an_empirical_input_only_for_the_outputs_that_read_it() {
    let checked = case(&format!(
        r#"
{REFERENCE}
{FITS}
theory trial {{ predict lab.signal = reading }}
theory zero_model {{ predict lab.signal = 0 }}
compare by_offset: via_offset.out ~ trial by gaussian_ldlt
compare by_emit: via_emit.out ~ trial by gaussian_ldlt
compare by_view: via_emit.shifted ~ trial by gaussian_ldlt
compare by_all: via_emit ~ trial by gaussian_ldlt
compare separate: via_emit.direct ~ trial accept chi2 <= 9 by gaussian_ldlt
compare duplicate: via_emit.out, anchor ~ zero_model by gaussian_ldlt
compare different: via_emit.plain, anchor ~ zero_model accept chi2 <= 9 by gaussian_ldlt
compare siblings: via_emit.plain, via_emit.out ~ zero_model by gaussian_ldlt
"#
    ))
    .check();
    checked.assert_clean();
    for id in ["by_offset", "by_emit", "by_view", "by_all"] {
        checked.assert_blocked(id, RefusalReason::CircularCalibration);
    }
    checked.assert_class("separate", "compared");
    checked.assert_conflict("different", ConflictKind::CertifiedEnclosure);
    assert_eq!(checked.interval("different", "chi2").lo, rat(32, 1));
    let duplicate = checked.assert_blocked("duplicate", RefusalReason::UnknownDatasetDependence);
    assert_eq!(duplicate.measures["overlap.first"], "anchor, central");
    checked.assert_blocked("siblings", RefusalReason::UnknownDatasetDependence);
    let factors = &checked.report.emitted;
    assert_eq!(
        factors["via_emit.out"].identity,
        factors["via_emit.shifted"].identity
    );
    assert_ne!(
        factors["via_emit.out"].identity,
        factors["via_emit.plain"].identity
    );
}

const HARDWARE: &str = r#"
assumption ontology.acquisition: PhysicalOntology "Sensor law."
theory instrument {
  assume ontology.acquisition
  def estimate = 4
}
theory hardware extends instrument {}
def reading = hardware.estimate
"#;

#[test]
fn only_the_selected_emissions_add_their_inherited_premises() {
    let checked = case(&format!(
        r#"
{HARDWARE}
{FITS}
theory trial {{ predict lab.signal = 8 }}
theory granted {{ assume ontology.acquisition predict lab.signal = 8 }}
compare by_offset: via_offset.out ~ trial by gaussian_ldlt
compare by_emit: via_emit.out ~ trial by gaussian_ldlt
compare by_view: via_emit.shifted ~ trial by gaussian_ldlt
compare authorized: via_emit.out ~ granted accept chi2 <= 9 by gaussian_ldlt
compare separate: via_emit.direct ~ trial accept chi2 <= 9 by gaussian_ldlt
"#
    ))
    .check();
    checked.assert_clean();
    let premise = "ontology.acquisition";
    for id in ["by_offset", "by_emit", "by_view"] {
        let refusal = checked.assert_blocked(id, RefusalReason::IncompatibleConditioning);
        assert!(refusal.assumptions.contains(premise));
    }
    checked.assert_class("authorized", "compared");
    checked.assert_conflict("separate", ConflictKind::CertifiedEnclosure);
    assert!(!checked.finding("separate").assumptions.contains(premise));
    assert!(checked.finding("via_emit").assumptions.contains(premise));
    for key in [
        "via_offset.out",
        "via_emit",
        "via_emit.out",
        "via_emit.shifted",
    ] {
        assert!(
            checked.report.emitted[key].assumptions.contains(premise),
            "{key}"
        );
    }
    for key in ["via_emit.plain", "via_emit.direct"] {
        assert!(
            !checked.report.emitted[key].assumptions.contains(premise),
            "{key}"
        );
    }
}

#[test]
fn a_proofs_premises_follow_only_the_emissions_that_need_it() {
    let checked = case(&format!(
        r#"
assumption math.one: MathematicalPremise "One equals one."
  states 1 == 1
assumption calibration.read: CalibrationAndInstrument "Exact reference."
claim prove_one: 1 == 1
  assuming calibration.read
  discharges math.one
  by exact_rational
theory hardware {{ assume math.one def estimate = 4 }}
def reading = hardware.estimate
{FITS}
theory trial {{ predict lab.signal = 4 }}
compare separate: via_emit.direct ~ trial accept chi2 <= 9 by gaussian_ldlt
"#
    ))
    .check();
    checked.assert_clean();
    checked.assert_class("separate", "compared");
    for key in ["via_offset.out", "via_emit.shifted", "via_emit.out"] {
        let ledger = &checked.report.emitted[key].assumptions;
        assert!(ledger.contains("calibration.read"), "{key}");
        let proof = ledger.assumptions["math.one"]
            .discharged_by
            .as_ref()
            .unwrap();
        assert_eq!(proof.claim, "prove_one");
    }
    for ledger in [
        &checked.finding("separate").assumptions,
        &checked.report.emitted["via_emit.direct"].assumptions,
        &checked.report.emitted["via_emit.plain"].assumptions,
    ] {
        assert!(!ledger.contains("math.one"));
        assert!(!ledger.contains("calibration.read"));
    }
}

#[test]
fn a_pin_keeps_the_selected_calibration_and_does_not_license_reusing_it() {
    let checked = case(&format!(
        r#"
{HARDWARE}
{FITS}
artifact later_rows: Axes from "later.json"
artifact later_design: CSV layout matrix from "later.csv" axes parameters, later_rows
measurement later: lab.signal = 8 +- 1
fit missing: later ~ linear(later_design)
  pin p from via_emit.shifted
  by validated_gls
fit permitted: later ~ linear(later_design)
  pin p from via_emit.out
  emit (result: lab.signal = q["p"])
  assuming ontology.acquisition
  by validated_gls
fit separate: later ~ linear(later_design)
  pin p from via_emit.direct
  emit (result: lab.signal = q["p"])
  by validated_gls
fit reused_offset: later ~ linear(later_design) + reading
  pin p from via_emit.out
  assuming ontology.acquisition
  by validated_gls
fit reused_emission: later ~ linear(later_design)
  pin p from via_emit.out
  emit (result: lab.signal = q["p"] - level)
  assuming ontology.acquisition
  by validated_gls
theory trial {{ predict lab.signal = 8 }}
compare still_conditioned: permitted.result ~ trial by gaussian_ldlt
compare independent: separate.result ~ trial accept chi2 <= 9 by gaussian_ldlt
"#
    ))
    .with_artifact("later_rows", axis("later"))
    .with_artifact("later_design", b"1\n".to_vec())
    .check();
    checked.assert_clean();
    for id in ["missing", "still_conditioned"] {
        checked.assert_blocked(id, RefusalReason::IncompatibleConditioning);
    }
    for id in ["reused_offset", "reused_emission"] {
        checked.assert_blocked(id, RefusalReason::CircularCalibration);
    }
    for id in ["permitted", "separate", "independent"] {
        checked.assert_class(id, "compared");
    }
    assert_eq!(checked.interval("independent", "chi2").lo, rat(8, 1));
    assert!(
        !checked
            .finding("independent")
            .assumptions
            .contains("ontology.acquisition")
    );
    let factor = &checked.report.emitted["permitted.result"];
    assert!(factor.assumptions.contains("ontology.acquisition"));
    assert!(factor.identity.contains_key("fit:<entry>::via_emit"));
}

#[test]
fn raw_measurements_cannot_wrap_a_conditioned_fit_output() {
    for key in ["via_offset.out", "via_emit.out"] {
        case(&format!(
            "{HARDWARE}{FITS}\nmeasurement wrapped: lab.signal {{ value {key} }}"
        ))
        .check_expecting_diagnostics()
        .assert_code(Code::OntologyInMeasurement);
    }
    case(&format!(
        "{HARDWARE}{FITS}\nmeasurement wrapped: lab.signal {{ value via_emit.plain }}"
    ))
    .check()
    .assert_clean();
}

#[test]
fn an_emission_cannot_read_its_own_output_through_a_definition() {
    case(&format!("def reading = via_emit.out\n{FITS}"))
        .check_expecting_diagnostics()
        .assert_code(Code::DependencyCycle);
}

fn audit(declarations: &str, observed: &str, candidate: &str) -> Report {
    let inputs = case(&format!(
        "{declarations}\n{FITS}\nscope frozen {{ check result: {observed} accept chi2 <= 9 }}\n"
    ));
    audit_case(&inputs, candidate)
}

fn audit_case(inputs: &Case, candidate: &str) -> Report {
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

#[test]
fn a_named_fit_sharing_a_calibration_cannot_certify_an_independent_scope_check() {
    for (fit, status, joint) in [
        ("via_offset", AuditStatus::Unresolved, "unresolved"),
        ("via_emit", AuditStatus::Unresolved, "unresolved"),
        ("clean", AuditStatus::Consistent, "compared"),
    ] {
        let inputs = case(&format!(
            r#"
{REFERENCE}
measurement independent: lab.signal = 4 +- 1
{FITS}
fit clean: raw ~ linear(design)
  emit (out: lab.signal = q["p"]) by validated_gls
scope frozen {{
  check left: anchor accept chi2 <= 1
  check right: independent accept chi2 <= 1
  check {fit}
  accept q_dmap <= 0
}}
"#
        ));
        let report = audit_case(
            &inputs,
            "theory trial { param x in [0, 8] predict lab.signal = x }",
        );
        assert_eq!(report.findings[fit].disposition.class_key(), "compared");
        assert_eq!(
            report.findings["frozen::q_dmap"].disposition.class_key(),
            joint
        );
        assert_eq!(report.audit_summary.unwrap().status, status, "{fit}");
    }
}

#[test]
fn a_frozen_check_cannot_lose_a_calibration_or_its_ontology() {
    for output in ["via_offset.out", "via_emit.out", "via_emit.shifted"] {
        for (declarations, candidate, reason) in [
            (
                HARDWARE,
                "theory trial { predict lab.signal = 8 }",
                RefusalReason::IncompatibleConditioning,
            ),
            (
                "def reading = 4",
                "import referee (reading as calibration)\ntheory trial { predict lab.signal = calibration }",
                RefusalReason::CircularCalibration,
            ),
        ] {
            let report = audit(declarations, output, candidate);
            assert_eq!(
                report.audit_summary.unwrap().status,
                AuditStatus::Incomplete
            );
            let finding = &report.findings["frozen::result"];
            assert!(
                matches!(finding.disposition, Disposition::Blocked { reason: r, .. } if r == reason),
                "{finding:?}"
            );
            let lineage = &finding.observed[0].lineage;
            assert!(lineage.definitions.contains("referee.level"), "{lineage:?}");
            assert!(
                lineage.definitions.contains(if declarations == HARDWARE {
                    "referee.instrument.estimate"
                } else {
                    "referee.reading"
                }),
                "{lineage:?}"
            );
            assert!(!lineage.prediction_inputs.contains("referee.reading"));
        }
    }
}

#[test]
fn frozen_controls_distinguish_independent_agreement_from_conflict() {
    let candidate = "theory trial { predict lab.signal = 8 }";
    let agreement = audit("def reading = 4", "via_emit.out", candidate);
    assert_eq!(
        agreement.audit_summary.unwrap().status,
        AuditStatus::Consistent
    );
    let conflict = audit(HARDWARE, "via_emit.direct", candidate);
    assert_eq!(
        conflict.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
    let result = &conflict.findings["frozen::result"];
    assert!(!result.assumptions.contains("ontology.acquisition"));
    assert!(
        !result.observed[0]
            .lineage
            .definitions
            .contains("referee.reading")
    );
}

#[test]
fn an_uncertain_emission_cannot_leak_into_a_valid_view_or_its_pin() {
    let inputs = case(&format!(
        r#"
{NOISY_CALIBRATION}
{FITS}
artifact later_rows: Axes from "later.json"
artifact later_design: CSV layout matrix from "later.csv" axes parameters, later_rows
measurement later: lab.signal = 5 +- 1
measurement additional: lab.signal = 4 +- 1
fit clean: later ~ linear(later_design)
  pin p from via_emit.direct
  emit (result: lab.signal = q["p"])
  by validated_gls
fit bad: later ~ linear(later_design)
  pin p from via_emit.shifted
  emit (result: lab.signal = q["p"])
  by validated_gls
theory trial {{ predict lab.signal = 4 }}
compare base: via_emit.plain ~ additional accept chi2 <= 9 by gaussian_ldlt
compare reversed: additional ~ via_emit.plain accept chi2 <= 9 by gaussian_ldlt
compare joint: via_emit ~ trial by gaussian_ldlt
compare unavailable: via_emit.out ~ additional accept chi2 <= 9 by gaussian_ldlt
compare unavailable_reversed: additional ~ via_emit.out accept chi2 <= 9 by gaussian_ldlt
compare pinned: clean.result ~ trial accept chi2 <= 9 by gaussian_ldlt
"#
    ))
    .with_artifact("later_rows", axis("later"))
    .with_artifact("later_design", b"1\n".to_vec())
    .check();
    assert!(
        inputs.diagnostics().is_empty(),
        "{:?}",
        inputs.diagnostics()
    );
    let blocked = inputs.assert_blocked("via_emit", RefusalReason::UnspecifiedUncertainty);
    assert!(
        !blocked.measures.contains_key("chi2_min.lo") && !blocked.measures.contains_key("chi2_min")
    );
    for key in ["joint", "bad", "unavailable", "unavailable_reversed"] {
        inputs.assert_blocked_by(key, RefusalReason::BlockedByUpstream, "via_emit");
    }
    for key in ["via_emit", "via_emit.shifted", "via_emit.out", "bad.result"] {
        assert!(!inputs.report.emitted.contains_key(key));
    }
    for key in ["base", "reversed", "pinned"] {
        inputs.assert_class(key, "compared");
        assert!(!inputs.finding(key).assumptions.contains("stat.fit"));
    }
    assert_eq!(inputs.interval("pinned", "chi2").lo, rat(1, 2));
    assert_eq!(inputs.interval("pinned", "chi2").hi, rat(1, 2));
}

#[test]
fn recomputing_a_published_column_does_not_make_an_uncertain_fit_view_exact() {
    let samples = serde_json::to_vec(&serde_json::json!({
        "schema_version": "plumb.table/v1", "id": "samples",
        "axis_manifest_sha256": crate::support::fixtures::sha256_hex(&axis("raw")),
        "columns": ["v", "z"],
        "rows": [{"label": "raw", "values": {"v": "4", "z": "4"}}]
    }))
    .unwrap();
    let result = case(
        r#"
artifact samples: Table[Dimensionless, Dimensionless] from "samples.json" axes rows_axis
artifact mirror: Table[Dimensionless, Dimensionless] from "mirror.json" axes rows_axis
assumption stat.instrument: StatisticalModel "Independent calibration at unit gain."
def reading = sum(row in samples, row["v"])
measurement calibration: lab.signal = reading +- 10 assuming stat.instrument
def duplicate = sum(s in samples, s["v"])
def copied = sum(t in mirror, t["v"])
def separate = sum(u in samples, u["z"])
fit multiple: raw ~ linear(design)
  emit (named: lab.signal = q["p"] - reading,
        recomputed: lab.signal = q["p"] - duplicate,
        mirrored: lab.signal = q["p"] - copied,
        distinct: lab.signal = q["p"] - separate,
        plain: lab.signal = q["p"])
  view alias(mirrored)
  view clean(plain)
  by validated_gls
fit adjusted: raw ~ linear(design) + copied
  emit (out: lab.signal = q["p"]) by validated_gls
theory zero { predict lab.signal = 0 }
theory same { predict lab.signal = duplicate }
inference shifted: lab.signal { value raw transform x => x - copied }
compare translated: shifted ~ zero accept chi2 <= 9 by gaussian_ldlt
compare model_use: raw ~ same accept chi2 <= 9 by gaussian_ldlt
compare held_out: multiple.distinct ~ zero accept chi2 <= 9 by gaussian_ldlt
compare unadjusted: multiple.plain ~ zero accept chi2 <= 9 by gaussian_ldlt
compare propagated: raw ~ calibration accept chi2 <= 9 by gaussian_ldlt
"#,
    )
    .with_artifact("samples", samples.clone())
    .with_artifact("mirror", samples)
    .check();
    result.assert_clean();
    for key in ["multiple", "adjusted", "translated", "model_use"] {
        let f = result.assert_blocked(key, RefusalReason::UnspecifiedUncertainty);
        assert!(f.assumptions.contains("stat.instrument"), "{f:?}");
    }
    for key in [
        "multiple.named",
        "multiple.recomputed",
        "multiple.mirrored",
        "multiple.alias",
        "adjusted.out",
    ] {
        assert!(!result.report.emitted.contains_key(key), "{key}");
    }
    for key in ["multiple.distinct", "multiple.plain", "multiple.clean"] {
        assert!(result.report.emitted.contains_key(key), "{key}");
    }
    result.assert_class("held_out", "compared");
    let score = result.interval("held_out", "chi2");
    assert_eq!((score.lo, score.hi), (rat(0, 1), rat(0, 1)));
    result.assert_conflict("unadjusted", ConflictKind::CertifiedEnclosure);
    result.assert_measure("propagated", "chi2", rat(0, 1));
}

#[test]
fn fit_views_and_chained_pins_retain_the_stochastic_source_of_their_inputs() {
    let checked = case(
        r#"
assumption stat.hold: StatisticalModel "Use the measured centre as a fixed reference."
def nominal = level fixed from raw assuming stat.hold
artifact later_axis: Axes from "later.json"
artifact later_design: CSV layout matrix from "later.csv" axes parameters, later_axis
measurement later: lab.signal = 1 +- 1
measurement other: lab.signal = 4 +- 1
fit identity: raw ~ linear(design)
  emit (result: lab.signal = q["p"])
  view direct(result)
  by validated_gls
fit second: later ~ linear(later_design)
  pin p from identity.direct
  emit (result: lab.signal = q["p"])
  by validated_gls
inference same: lab.signal { value second.result - nominal }
inference nested: lab.signal { value identity.result + (other - nominal) }
inference independent: lab.signal { value other - nominal }
theory trial { predict lab.signal = 0 }
compare pinned: same ~ trial accept chi2 <= 9 by gaussian_ldlt
compare indirect: nested ~ trial accept chi2 <= 9 by gaussian_ldlt
compare control: independent ~ trial accept chi2 <= 9 by gaussian_ldlt
compare original: identity.result ~ trial accept chi2 <= 9 by gaussian_ldlt
"#,
    )
    .with_artifact("later_axis", axis("later"))
    .with_artifact("later_design", b"1\n".to_vec())
    .check();
    checked.assert_clean();
    for key in ["pinned", "indirect"] {
        checked.assert_blocked(key, RefusalReason::CircularCalibration);
    }
    checked.assert_measure("control", "chi2", rat(0, 1));
    let score = checked.interval("original", "chi2");
    assert_eq!((score.lo, score.hi), (rat(16, 1), rat(16, 1)));
}
