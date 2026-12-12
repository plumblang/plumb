use plumb::check::Report;
use plumb::domain::{Disposition, Finding, RefusalReason};
use plumb::runner::{RunOptions, default_std_root, run_check};
use std::fs;

fn evaluate(source: &str) -> Report {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("test.plumb");
    fs::write(&path, source).unwrap();
    let report = run_check(
        &path,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn cassini(prelude: &str, body: &str) -> Finding {
    evaluate(&format!("{prelude}\ntheory trial {{\n  {body} assuming regime.ppn_metric\n}}\naudit trial against std.gravity.cassini\n"))
        .findings.remove("std.gravity.cassini::cassini").unwrap()
}

fn circular(f: &Finding) {
    assert!(
        matches!(
            f.disposition,
            Disposition::Blocked {
                reason: RefusalReason::CircularCalibration,
                ..
            }
        ),
        "{f:?}"
    );
    assert!(!f.measures.contains_key("chi2"));
}

#[test]
fn reported_differences_keep_the_source_without_counting_a_second_observation() {
    let study = r#"
role lab.signal: Dimensionless
def centre = 4
measurement primary: lab.signal = centre +- 1
assumption stat.printed: statistical "Use the printed value with the separately reported error."
def nominal = centre fixed from primary assuming stat.printed
inference difference: lab.signal = (6 - nominal) +- 0.5 {
  derived from primary
  assuming stat.printed
}
theory zero { predict lab.signal = 0 }
compare threshold: difference ~ zero accept chi2 <= 16 by gaussian_ldlt
compare excludes: difference ~ zero accept chi2 <= 9 by gaussian_ldlt
compare again: primary ~ difference accept chi2 <= 9 by gaussian_ldlt
"#;
    let r = evaluate(study);
    for (name, status) in [("threshold", "compared"), ("excludes", "conflict")] {
        let f = &r.findings[name];
        assert_eq!(f.disposition.class_key(), status, "{f:?}");
        assert_eq!(f.measures["chi2"], "16");
        assert!(f.assumptions.contains("stat.printed"));
    }
    circular(&r.findings["again"]);
    for duplicate in ["centre - nominal", "primary - nominal"] {
        let repeated = evaluate(&study.replace("6 - nominal", duplicate));
        circular(&repeated.findings["threshold"]);
    }
}

#[test]
fn published_weights_and_relative_errors_are_not_other_measurements() {
    let study = r#"
role lab.signal: Dimensionless
def sigma = 2
def centre = 6
def weighted = (1 + centre / sigma^2) / (1 + 1 / sigma^2)
measurement first: lab.signal = centre +- sigma
measurement combined: lab.signal = weighted +- sqrt(1 / (1 + 1 / sigma^2))
def observed = 4
measurement fractional: lab.signal = observed +- (observed / 4)
measurement borrowed: lab.signal = 8 +- observed
theory zero { predict lab.signal = 0 }
compare within: first ~ zero accept chi2 <= 9 by gaussian_ldlt
compare outside: first ~ zero accept chi2 <= 8 by gaussian_ldlt
compare fraction: fractional ~ zero accept chi2 <= 9 by gaussian_ldlt
compare other: borrowed ~ zero accept chi2 <= 9 by gaussian_ldlt
"#;
    let r = evaluate(study);
    for (name, status, score) in [
        ("within", "compared", "9"),
        ("outside", "conflict", "9"),
        ("fraction", "conflict", "16"),
    ] {
        let f = &r.findings[name];
        assert_eq!(f.disposition.class_key(), status, "{f:?}");
        assert_eq!(f.measures["chi2"], score);
    }
    assert!(matches!(
        r.findings["other"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::UnspecifiedUncertainty,
            ..
        }
    ));
}

#[test]
fn cassini_independent_null_and_excluded_point() {
    for (prediction, result, score) in [
        ("0", "compared", "441/529"),
        ("1e-4", "conflict", "6241/529"),
        ("2.1e-5", "compared", "0"),
    ] {
        let f = cassini(
            "",
            &format!("predict gravity.ppn_gamma_minus_one = {prediction}"),
        );
        assert_eq!(f.disposition.class_key(), result);
        assert_eq!(f.measures["chi2_min"].as_interval().unwrap().lo, score);
        let lineage = &f.observed[0].lineage;
        assert!(lineage.definitions.contains("std.gravity.cassini_offset"));
        assert!(!lineage.definitions.contains("std.gravity.cassini_error"));
    }
}

#[test]
fn cassini_scalar_and_observation_have_the_same_empirical_origin() {
    for prediction in ["cassini_gamma", "cassini_offset", "cassini_offset + 0"] {
        circular(&cassini(
            "import std.gravity",
            &format!("predict gravity.ppn_gamma_minus_one = {prediction}"),
        ));
    }
    circular(&cassini(
        "import std.gravity (cassini_offset as centre)\ndef add_centre(x) = x + centre\ndef twice = add_centre(centre)",
        "def half = twice / 2\n  predict gravity.ppn_gamma_minus_one = half",
    ));
    let f = cassini(
        "import std.gravity\ndef identity(cassini_offset) = cassini_offset",
        "predict gravity.ppn_gamma_minus_one = identity(0)",
    );
    assert_eq!(f.measures["chi2_min"].as_interval().unwrap().lo, "441/529");
}

#[test]
fn juno_fixed_point_cannot_reuse_a_published_zonal_coefficient() {
    let report = evaluate(
        r#"
import std.planetary.jupiter_gravity
theory polar {
  param amplitude
  assume calibration.juno_2018_orbit, regime.juno_zonal_field
  predict jupiter.j3 = amplitude
}
compare reused: iess_2018_j3 ~ polar
  at amplitude = juno_j3
  accept chi2 <= 9
  by gaussian_ldlt
compare symmetry: iess_2018_j3 ~ polar
  at amplitude = 0
  accept chi2 <= 9
  by gaussian_ldlt
"#,
    );
    circular(&report.findings["reused"]);
    assert_eq!(
        report.findings["symmetry"].disposition.class_key(),
        "conflict"
    );
}

#[test]
fn common_conversions_and_functions_are_not_common_samples() {
    let report = evaluate(
        r#"
role lab.length: m
convention scale: m = 1 m "Reference unit."
def convert(x) = x * scale
def reading(unused) = 2
measurement left: lab.length {
  value convert(reading(0))
  noise gaussian(sigma = 1 m)
}
measurement right: lab.length {
  value convert(2)
  noise gaussian(sigma = 1 m)
}
measurement copy: lab.length {
  value convert(reading(1))
  noise gaussian(sigma = 1 m)
}
theory control {
  predict lab.length = convert(2)
}
compare control_pair: left, right ~ control
  accept chi2 <= 4
  by gaussian_ldlt
compare duplicate_pair: left, copy ~ control
  accept chi2 <= 4
  by gaussian_ldlt
"#,
    );
    assert_eq!(
        report.findings["control_pair"].disposition.class_key(),
        "compared"
    );
    assert!(matches!(
        report.findings["duplicate_pair"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence,
            ..
        }
    ));
}

#[test]
fn conditional_predictions_share_parameters_but_never_erase_data() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
role lab.residual: Dimensionless
def setting = 3
def readout = 4
measurement sample: lab.signal = readout +- 1
benchmark reference: lab.signal = setting +- 1 {
  derived from benchmark.response_at_setting
}
inference residual: lab.residual {
  value sample - reference
}
theory trial {
  predict lab.residual = setting - 3
}
compare fixed_input: residual ~ trial
  accept chi2 <= 4
  by gaussian_ldlt
benchmark wrapped: lab.residual {
  value readout - setting
  derived from benchmark.other_response
}
compare hidden_copy: residual ~ wrapped
  accept chi2 <= 4
  by gaussian_ldlt
inference same_name: lab.residual {
  value reference - setting
}
compare also_empirical: same_name ~ trial
  accept chi2 <= 4
  by gaussian_ldlt
"#,
    );
    let fixed = &report.findings["fixed_input"];
    assert_eq!(fixed.disposition.class_key(), "compared", "{fixed:?}");
    circular(&report.findings["hidden_copy"]);
    circular(&report.findings["also_empirical"]);
}

#[test]
fn interval_endpoints_are_observations_but_confidence_levels_are_not() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
assumption stat.profile: statistical "Reported 90% confidence set."
def low = 2
def high = 6
def confidence = 0.9
inference band: lab.signal {
  noise published_interval(lower = low, upper = high, level = confidence) assuming stat.profile
}
theory midpoint {
  predict lab.signal = (low + high) / 2
}
theory inside {
  predict lab.signal = 4
}
theory outside {
  predict lab.signal = confidence
}
compare reuse: band ~ midpoint by exclusion_contour
compare pass: band ~ inside by exclusion_contour
compare exclude: band ~ outside by exclusion_contour
"#,
    );
    circular(&report.findings["reuse"]);
    assert_eq!(report.findings["pass"].disposition.class_key(), "compared");
    assert_eq!(
        report.findings["exclude"].disposition.class_key(),
        "conflict"
    );
}

#[test]
fn dummy_bindings_and_inherited_values_cannot_create_new_readings() {
    for formula in [
        "let dead = x in 4",
        "4 + 0*x",
        "4 + (x-x)",
        "4 + x - x",
        "let y = x in 4 + (y - x)",
        "4*x/x",
        "4 + (x+1)^2 - x^2 - 2*x - 1",
        "let x = 4 in x",
    ] {
        let report = evaluate(&format!(
            r#"
role lab.signal: Dimensionless
def reading(x) = {formula}
measurement sample: lab.signal = reading(1) +- 1
theory model {{
  predict lab.signal = reading(2)
}}
compare self_test: sample ~ model
  accept chi2 <= 9
  by gaussian_ldlt
"#
        ));
        circular(&report.findings["self_test"]);
    }
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
theory original {
  def reading = 4
}
theory child extends original {
  predict lab.signal = reading
}
measurement sample: lab.signal = original.reading +- 1
compare reuse: sample ~ child
  accept chi2 <= 9
  by gaussian_ldlt
"#,
    );
    circular(&report.findings["reuse"]);
}

#[test]
fn inherited_reductions_follow_the_actual_instrument_inputs() {
    let study = |expression: &str, receivers: &str| {
        evaluate(&format!(
            r#"
role lab.signal: Dimensionless
theory template {{
  def sensor = 8
  def relay = sensor
  def estimate = {expression}
}}
{receivers}
measurement a: lab.signal = left.estimate +- 1
measurement b: lab.signal = right.estimate +- 1
theory trial {{ predict lab.signal = 0 }}
compare pair: a, b ~ trial accept chi2 <= 9 by gaussian_ldlt
compare contrast: a ~ b accept chi2 <= 9 by gaussian_ldlt
"#
        ))
    };
    let independent = r#"
theory left extends template { override def sensor = 1 }
theory right extends template { override def sensor = 3 }
"#;
    for (formula, joint, contrast) in [
        ("sensor", "10", "2"),
        ("sensor + 0", "10", "2"),
        ("2 * sensor", "40", "8"),
        ("2 * relay", "40", "8"),
    ] {
        let report = study(formula, independent);
        for (id, status, score) in [
            ("pair", "conflict", joint),
            ("contrast", "compared", contrast),
        ] {
            let finding = &report.findings[id];
            assert_eq!(
                finding.disposition.class_key(),
                status,
                "{formula}: {finding:?}"
            );
            assert_eq!(finding.measures["chi2"], score);
        }
    }
    let shared = r#"
theory calibrated extends template { override def sensor = 3 }
theory left extends calibrated { def unused = 1 }
theory right extends calibrated { def unused = 2 }
"#;
    for report in [
        study("2 * relay", shared),
        study("4 + sensor - sensor", independent),
        study("4 + relay - relay", independent),
        study("4 + 0 * relay", independent),
        study("let sensor = 4 in sensor", independent),
    ] {
        circular(&report.findings["contrast"]);
        assert!(matches!(
            report.findings["pair"].disposition,
            Disposition::Blocked { .. }
        ));
    }
}

#[test]
fn exact_conversions_retain_their_identity_through_transparent_aliases() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
def factor = 2
convention scale: Dimensionless = factor "Exact conversion."
def alias = scale
def convert(x) = alias * x
measurement left: lab.signal = convert(2) +- 1
measurement right: lab.signal = convert(3) +- 1
theory control {
  predict lab.signal = convert(2.5)
}
compare pair: left, right ~ control
  accept chi2 <= 9
  by gaussian_ldlt
"#,
    );
    assert_eq!(report.findings["pair"].measures["chi2"], "2");
}

#[test]
fn masking_uses_outcomes_without_treating_theory_inputs_as_data() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
def setting = 3
def measured = 4
measurement sample: lab.signal = measured +- 1
benchmark reference: lab.signal = setting +- 1 {
  derived from benchmark.response_at_setting
}
inference residual: lab.signal {
  value sample - reference
  select mask covariate setting > 0
}
inference biased: lab.signal {
  value sample - reference
  select mask covariate measured > 0
}
theory model {
  predict lab.signal = setting - 3
}
compare selected: residual ~ model
  accept chi2 <= 9
  by gaussian_ldlt
compare biased_choice: biased ~ model
  accept chi2 <= 9
  by gaussian_ldlt
"#,
    );
    assert_eq!(report.findings["selected"].measures["chi2"], "1/2");
    assert!(matches!(
        report.findings["biased_choice"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::UnconsumedBias,
            ..
        }
    ));
}

#[test]
fn the_receipt_distinguishes_selected_data_from_the_selection_rule() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for (name, bytes) in [
        (
            "candidate.plumb",
            r#"theory candidate {
  predict lab.signal = 0
}
audit candidate against frozen
"#,
        ),
        (
            "referee.plumb",
            r#"role lab.signal: Dimensionless
artifact rows_axis: Axes from "rows.json"
artifact series: CSV[Dimensionless,Dimensionless] layout table labels "id" from "vals.csv" axes rows_axis
def cut = 0
measurement selected: Vector[rows_axis, Dimensionless] {
  value series["reading"]
  select mask covariate series["mask"] > cut
  noise gaussian(sigma = 1)
}
scope frozen { check result: selected accept chi2 <= 9 }
"#,
        ),
        (
            "rows.json",
            r#"{"schema_version": "plumb.axis_manifest/v1", "id": "rows", "items": [{"id": "a", "role": "lab.signal", "unit": "1", "coordinate": ""}, {"id": "b", "role": "lab.signal", "unit": "1", "coordinate": ""}]}"#,
        ),
        (
            "vals.csv",
            r#"id,reading,mask
a,1,1
b,10,0
"#,
        ),
    ] {
        fs::write(root.join(name), bytes).unwrap();
    }
    plumb::runner::lock_dir(root).unwrap();
    let result = run_check(
        &root.join("candidate.plumb"),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap();
    let finding = &result.report.findings["frozen::result"];
    assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    let lineage = &finding.observed[0].lineage;
    let selection = &lineage.selections[0];
    assert!(selection.predicate.contains("cut"), "{selection:?}");
    assert!(selection.inputs.iter().any(|id| id.ends_with("cut")));
    let (source, values) = lineage.tables.first_key_value().unwrap();
    assert!(values.as_ref().unwrap().contains("reading"));
    assert!(!values.as_ref().unwrap().contains("mask"));
    assert!(selection.tables[source].as_ref().unwrap().contains("mask"));

    let referee = root.join("referee.plumb");
    let rows = fs::read_to_string(&referee).unwrap();
    let input = rows.split_once("scope frozen").unwrap().0;
    let named = input
        .replace("CSV[Dimensionless,Dimensionless]", "CSV")
        .replace(
            "def cut = 0",
            "def cut = 0\ndef reading = series[\"reading\"]",
        )
        .replace("value series[\"reading\"]", "value reading");
    let views = format!(
        r#"{named}
measurement remaining: Vector[rows_axis, Dimensionless] {{
  value reading
  select mask covariate series["mask"] == cut
  noise gaussian(sigma = 1)
}}
theory zero {{ predict lab.signal = 0 }}
compare small: selected ~ zero accept chi2 <= 9 by gaussian_ldlt
compare large: remaining ~ zero accept chi2 <= 9 by gaussian_ldlt
"#
    );
    let probe = root.join("views.plumb");
    fs::write(&probe, views).unwrap();
    let views = run_check(
        &probe,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(views.diagnostics.is_empty(), "{:?}", views.diagnostics);
    for (id, verdict, score) in [("small", "compared", "1"), ("large", "conflict", "100")] {
        let f = &views.findings[id];
        assert_eq!(f.disposition.class_key(), verdict, "{f:?}");
        assert_eq!(f.measures["chi2"], score);
    }
    fs::remove_file(probe).unwrap();
    let with_sensor = fs::read_to_string(&referee)
        .unwrap()
        .replace(
            "def cut = 0",
            r#"
assumption ontology.instrument: ontology "Sensor law."
assumption stat.fit: statistical "The inferred threshold is uncertain."
assumption stat.hold: statistical "Condition on the inferred threshold."
def level = 0
inference run: lab.signal = level +- 1 {
  assuming stat.fit
  conditioned on design requires ontology.instrument
}
def nominal = level fixed from run assuming stat.hold
def cut = nominal"#,
        )
        .replace("measurement selected:", "inference selected:");
    for threshold in ["cut", "x"] {
        fs::write(&referee, with_sensor.replace("cut", threshold)).unwrap();
        plumb::runner::lock_dir(root).unwrap();
        let result = run_check(
            &root.join("candidate.plumb"),
            RunOptions {
                std_root: default_std_root().as_deref(),
                ..RunOptions::default()
            },
        )
        .unwrap();
        let finding = &result.report.findings["frozen::result"];
        assert!(
            matches!(
                finding.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::IncompatibleConditioning,
                    ..
                }
            ),
            "{finding:?}"
        );
        for premise in ["ontology.instrument", "stat.fit", "stat.hold"] {
            assert!(finding.assumptions.contains(premise), "{finding:?}");
        }
        let selection = &finding.observed[0].lineage.selections[0];
        assert!(selection.inputs.contains("referee.run"), "{selection:?}");
    }
}

#[test]
fn raw_subtraction_cannot_remove_a_measurement_and_keep_its_noise() {
    let report = evaluate(
        r#"
import std.gravity
def relay(x) = x
inference centered: gravity.ppn_gamma_minus_one {
  value cassini_gamma - relay(cassini_offset)
}
inference shifted: gravity.ppn_gamma_minus_one {
  value cassini_gamma
  transform x => x - cassini_offset
}
inference cancelled: gravity.ppn_gamma_minus_one {
  value cassini_gamma - cassini_gamma
}
theory null_test {
  assume regime.ppn_metric
  predict gravity.ppn_gamma_minus_one = 0
}
compare a: centered ~ null_test accept chi2 <= 1/2 by gaussian_ldlt
compare b: shifted ~ null_test accept chi2 <= 1/2 by gaussian_ldlt
compare c: cancelled ~ null_test accept chi2 <= 1/2 by gaussian_ldlt
compare d: cassini_gamma ~ null_test accept chi2 <= 1/2 by gaussian_ldlt
"#,
    );
    circular(&report.findings["a"]);
    circular(&report.findings["b"]);
    assert!(matches!(
        report.findings["c"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::NonPositiveDefiniteCovariance,
            ..
        }
    ));
    assert_eq!(report.findings["d"].measures["chi2"], "441/529");
}

#[test]
fn the_two_kaon_marginals_cannot_calibrate_each_other_through_a_scalar() {
    let report = evaluate(
        r#"
import std.weak.ckm_row
benchmark scalar: ckm.kl3_product = 0.78 * kmu2_product_central +- 0.00026 {
  derived from kmu2_product_central
}
compare reuse: kl3_decay_product ~ scalar
  assuming ontology.kaon_left_handed_current, regime.kl3_decay_fit, regime.kmu2_decay_fit
  accept chi2 <= 9
  by gaussian_ldlt
"#,
    );
    circular(&report.findings["reuse"]);
}

#[test]
fn scalar_inputs_carry_the_premises_and_refuse_to_drop_the_noise() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
assumption ontology.reference: ontology "A."
assumption stat.uncertainty: statistical "G."
def measured = 4
inference survey: lab.signal = measured +- 10 {
  assuming stat.uncertainty
  conditioned on physical_model requires ontology.reference
}
measurement target: lab.signal = 0 +- 1
theory plug_in {
  predict lab.signal = measured
}
compare substituted: target ~ plug_in accept chi2 <= 9 by gaussian_ldlt
compare propagated: target ~ survey accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    let loss = &report.findings["substituted"];
    assert!(
        matches!(
            loss.disposition,
            Disposition::Blocked {
                reason: RefusalReason::UnspecifiedUncertainty,
                ..
            }
        ),
        "{loss:?}"
    );
    assert!(loss.assumptions.contains("ontology.reference"), "{loss:?}");
    assert!(loss.assumptions.contains("stat.uncertainty"), "{loss:?}");
    assert_eq!(report.findings["propagated"].measures["chi2"], "16/101");
}

const CONDITIONED_INPUT: &str = r#"
role lab.signal: Dimensionless
assumption stat.hold: statistical "Condition on the calibration centre in this sensitivity check."
def central = 4
measurement reference: lab.signal = central +- 10
def nominal = central fixed from reference assuming stat.hold
measurement near: lab.signal = 5 +- 1
measurement far: lab.signal = 8 +- 1
theory point {
  predict lab.signal = nominal
}
inference residual: lab.signal {
  value reference - nominal
}
theory null_test {
  predict lab.signal = 0
}
compare pass: near ~ point accept chi2 <= 9 by gaussian_ldlt
compare conflict_test: far ~ point accept chi2 <= 9 by gaussian_ldlt
compare calibration: reference ~ point accept chi2 <= 9 by gaussian_ldlt
compare subtraction: residual ~ null_test accept chi2 <= 9 by gaussian_ldlt
"#;

#[test]
fn explicit_fixed_references_are_conditional_and_cannot_hide_overlap() {
    let report = evaluate(CONDITIONED_INPUT);
    assert_eq!(report.findings["pass"].measures["chi2"], "1");
    assert_eq!(report.findings["conflict_test"].measures["chi2"], "16");
    for key in ["pass", "conflict_test", "calibration", "subtraction"] {
        assert!(
            report.findings[key].assumptions.contains("stat.hold"),
            "{key}"
        );
    }
    circular(&report.findings["calibration"]);
    circular(&report.findings["subtraction"]);
}

#[test]
fn fixed_references_require_the_right_source_and_a_statistical_premise() {
    for (from, to) in [
        ("fixed from reference", "fixed from near"),
        (": statistical", ": regime"),
        ("nominal = central", "nominal = 4"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.plumb");
        fs::write(&path, CONDITIONED_INPUT.replace(from, to)).unwrap();
        let result = run_check(
            &path,
            RunOptions {
                std_root: default_std_root().as_deref(),
                ..RunOptions::default()
            },
        )
        .expect_err("invalid projection was accepted");
        assert!(
            result.to_string().contains("fixed input"),
            "{from}: {result:?}"
        );
    }
}

#[test]
fn selective_imports_keep_both_sides_of_a_published_fit() {
    for source in [
        r#"
import std.weak.ckm_row (ckm.kl3_product, kl3_decay_product, ontology.kaon_left_handed_current, regime.kl3_decay_fit, kmu2_product_central as calibration)
theory trial {
  assume ontology.kaon_left_handed_current, regime.kl3_decay_fit
  predict ckm.kl3_product = 0.78 * calibration
}
compare test: kl3_decay_product ~ trial accept chi2 <= 9 by gaussian_ldlt
"#,
        r#"
import std.neutrino.mass_ordering (neutrino.delta_m31_squared, nufit6_ic24_normal_atmospheric_splitting, ontology.three_active_mass_eigenstates, regime.neutrino_normal_spectrum, nufit6_ic24_d21 as calibration)
theory trial {
  assume ontology.three_active_mass_eigenstates, regime.neutrino_normal_spectrum
  predict neutrino.delta_m31_squared = 34 * calibration
}
compare test: nufit6_ic24_normal_atmospheric_splitting ~ trial accept chi2 <= 9 by gaussian_ldlt
"#,
    ] {
        circular(&evaluate(source).findings["test"]);
    }
}

#[test]
fn importing_a_centre_cannot_change_its_owner_or_erase_its_uncertainty() {
    use plumb::check::{MemoryStore, audit_with_modules};
    use plumb::syntax::span::{FileId, SourceFile};
    use std::collections::BTreeMap;
    let library = BTreeMap::from([
        (
            "calibration".to_owned(),
            SourceFile::with_id(
                FileId(1),
                "calibration.plumb",
                r#"
role lab.signal: Dimensionless
assumption ontology.instrument: ontology "Sensor law."
def centre = 4
def alias = centre
def scale = 10
inference anchor: lab.signal = centre +- scale {
  conditioned on physical_model requires ontology.instrument
}
theory provider { def estimate = 4 }
theory inherited extends provider {}
inference proxy: lab.signal = provider.estimate +- 10 {
  conditioned on physical_model requires ontology.instrument
}
"#,
            ),
        ),
        (
            "referee".to_owned(),
            SourceFile::with_id(
                FileId(2),
                "referee.plumb",
                r#"
import calibration (lab.signal)
measurement raw: lab.signal = 0 +- 1
scope frozen { check result: raw accept chi2 <= 9 }
"#,
            ),
        ),
    ]);
    for (imports, expr, class) in [
        ("centre", "centre", "blocked"),
        ("centre, anchor", "centre", "blocked"),
        ("alias as sample", "sample", "blocked"),
        ("inherited as device", "device.estimate", "blocked"),
        ("scale", "scale", "conflict"),
        ("scale", "scale / 10", "compared"),
    ] {
        let candidate = format!(
            "import calibration (lab.signal, {imports})\ntheory trial {{ predict lab.signal = {expr} }}"
        );
        let report = audit_with_modules(
            &[SourceFile::new("candidate.plumb", candidate)],
            &library,
            &MemoryStore::default(),
            "trial",
            "frozen",
            None,
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let f = &report.findings["frozen::result"];
        assert_eq!(f.disposition.class_key(), class, "{imports}: {f:?}");
        if class == "blocked" {
            assert!(
                matches!(
                    f.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::UnspecifiedUncertainty,
                        ..
                    }
                ),
                "{f:?}"
            );
        }
        assert_eq!(
            f.assumptions.contains("ontology.instrument"),
            class == "blocked",
            "{imports}: {f:?}"
        );
    }
}

#[test]
fn a_transform_inherits_the_same_conditioning_as_an_explicit_sum() {
    for calibration in [
        r#"
assumption stat.hold: statistical "Use the calibration centre as fixed."
def reading = 4
inference anchor: lab.signal = reading +- 10 {
  conditioned on physical_model requires ontology.instrument
}
def nominal = reading fixed from anchor assuming stat.hold
"#,
        r#"
theory sensor { assume ontology.instrument def estimate = 4 }
theory child extends sensor {}
def nominal = child.estimate
"#,
    ] {
        let report = evaluate(&format!(
            r#"
role lab.signal: Dimensionless
measurement raw: lab.signal = 0 +- 1
assumption ontology.instrument: ontology "Sensor law."
{calibration}
inference added: lab.signal {{ value raw + nominal }}
inference shifted: lab.signal {{ value raw transform x => x + nominal }}
theory trial {{ predict lab.signal = 4 }}
theory granted {{ assume ontology.instrument predict lab.signal = 4 }}
theory excluded {{ assume ontology.instrument predict lab.signal = 0 }}
compare as_value: added ~ trial accept chi2 <= 9 by gaussian_ldlt
compare as_transform: shifted ~ trial accept chi2 <= 9 by gaussian_ldlt
compare allowed: shifted ~ granted accept chi2 <= 9 by gaussian_ldlt
compare conflict_test: shifted ~ excluded accept chi2 <= 9 by gaussian_ldlt
"#
        ));
        for key in ["as_value", "as_transform"] {
            let f = &report.findings[key];
            assert!(
                matches!(
                    f.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::IncompatibleConditioning,
                        ..
                    }
                ),
                "{f:?}"
            );
            assert!(f.assumptions.contains("ontology.instrument"));
        }
        assert_eq!(
            report.findings["allowed"].disposition.class_key(),
            "compared"
        );
        assert_eq!(report.findings["conflict_test"].measures["chi2"], "16");
    }
}

#[test]
fn hiding_a_fixed_subtraction_in_a_second_observation_cannot_restore_variance() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
assumption stat.hold: statistical "Hold the calibration centre at its published value."
def center = 4
measurement raw: lab.signal = center +- 1
measurement other: lab.signal = 4 +- 1
def nominal = center fixed from raw assuming stat.hold
inference shift: lab.signal { value other - nominal }
inference nested: lab.signal { value raw + shift }
inference direct: lab.signal { value raw + (other - nominal) }
inference propagated: lab.signal { value raw + (other - raw) }
theory trial { predict lab.signal = 0 }
compare nested_test: nested ~ trial accept chi2 <= 9 by gaussian_ldlt
compare direct_test: direct ~ trial accept chi2 <= 9 by gaussian_ldlt
compare propagated_test: propagated ~ trial accept chi2 <= 9 by gaussian_ldlt
compare shift_test: shift ~ trial accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    circular(&report.findings["nested_test"]);
    circular(&report.findings["direct_test"]);
    assert_eq!(report.findings["propagated_test"].measures["chi2"], "16");
    assert_eq!(report.findings["shift_test"].measures["chi2"], "0");
}

#[test]
fn a_new_fold_of_the_same_column_is_still_the_same_reading() {
    use crate::support::Case;
    let rows = br#"{"schema_version":"plumb.axis_manifest/v1","id":"rows","items":[{"id":"raw","role":"lab.signal","unit":"1","coordinate":""}]}"#.to_vec();
    let data = serde_json::to_vec(&serde_json::json!({
        "schema_version": "plumb.table/v1", "id": "sample",
        "axis_manifest_sha256": crate::support::fixtures::sha256_hex(&rows),
        "columns": ["v", "z"],
        "rows": [{"label": "raw", "values": {"v": "4", "z": "4"}}]
    }))
    .unwrap();
    let checked = Case::inline(
        "referee.plumb",
        r#"
role lab.signal: Dimensionless
artifact rows_axis: Axes from "rows.json"
artifact samples: Table[Dimensionless,Dimensionless] from "values.json" axes rows_axis
artifact mirror: Table[Dimensionless,Dimensionless] from "mirror.json" axes rows_axis
def center = sum(row in samples, row["v"])
measurement raw: lab.signal = center +- 1
inference refold: lab.signal { value raw - sum(row in samples, row["v"]) }
inference translated: lab.signal { value raw transform x => x - sum(row in mirror, row["v"]) }
inference named: lab.signal { value raw - center }
inference sibling: lab.signal { value raw - sum(row in samples, row["z"]) }
theory trial { predict lab.signal = 0 }
compare refold_test: refold ~ trial accept chi2 <= 9 by gaussian_ldlt
compare translated_test: translated ~ trial accept chi2 <= 9 by gaussian_ldlt
compare named_test: named ~ trial accept chi2 <= 9 by gaussian_ldlt
compare sibling_test: sibling ~ trial accept chi2 <= 9 by gaussian_ldlt
compare raw_test: raw ~ trial accept chi2 <= 9 by gaussian_ldlt
"#,
    )
    .with_artifact("rows_axis", rows)
    .with_artifact("samples", data.clone())
    .with_artifact("mirror", data)
    .check();
    checked.assert_clean();
    for key in ["refold_test", "translated_test", "named_test"] {
        checked.assert_blocked(key, RefusalReason::CircularCalibration);
    }
    checked.assert_class("sibling_test", "compared");
    checked.assert_class("raw_test", "conflict");
}

#[test]
fn a_refold_cannot_replace_the_uncertainty_of_a_published_statistic() {
    let rows = br#"{"schema_version":"plumb.axis_manifest/v1","id":"rows","items":[{"id":"a","role":"lab.signal","unit":"1","coordinate":""},{"id":"b","role":"lab.signal","unit":"1","coordinate":""}]}"#.to_vec();
    let data = serde_json::to_vec(&serde_json::json!({
        "schema_version": "plumb.table/v1", "id": "sample",
        "axis_manifest_sha256": crate::support::fixtures::sha256_hex(&rows),
        "columns": ["v", "z"],
        "rows": [
            {"label": "a", "values": {"v": "1", "z": "2"}},
            {"label": "b", "values": {"v": "3", "z": "2"}}
        ]
    }))
    .unwrap();
    let checked = crate::support::Case::inline(
        "referee.plumb",
        r#"
role lab.signal: Dimensionless
artifact rows_axis: Axes from "rows.json"
artifact samples: Table[Dimensionless,Dimensionless] from "values.json" axes rows_axis
artifact mirror: Table[Dimensionless,Dimensionless] from "mirror.json" axes rows_axis
assumption ontology.instrument: ontology "Sensor law."
assumption stat.fit: statistical "Original noise."
assumption stat.other: statistical "Claimed interval coverage."
def reading = sum(row in samples, row["v"])
def relay(x) = (x + x) / 2
def copied = sum(sample in mirror, relay(sample["v"]))
inference anchor: lab.signal = reading +- 10 {
  assuming stat.fit
  conditioned on physical_model requires ontology.instrument
}
inference repeated: lab.signal = 0 + sum(s in samples, s["v"]) +- 1
inference duplicate: lab.signal = relay(copied) +- 1
inference limits: lab.signal {
  noise published_interval(lower = copied, upper = 6, level = 0.9) assuming stat.other
}
inference separate: lab.signal = sum(s in samples, s["z"]) +- 1
inference moment: lab.signal = sum(s in samples, s["v"]^2) * 2/5 +- 1
inference product: lab.signal = prod(s in mirror, s["v"]) + 1 +- 1
theory zero { predict lab.signal = 0 }
theory four { predict lab.signal = 4 }
compare reused: repeated ~ zero accept chi2 <= 9 by gaussian_ldlt
compare copied_test: duplicate ~ four accept chi2 <= 9 by gaussian_ldlt
compare endpoint: limits ~ four by exclusion_contour
compare independent: separate ~ zero accept chi2 <= 9 by gaussian_ldlt
compare different: moment ~ four accept chi2 <= 9 by gaussian_ldlt
compare other_op: product ~ zero accept chi2 <= 9 by gaussian_ldlt
"#,
    )
    .with_artifact("rows_axis", rows)
    .with_artifact("samples", data.clone())
    .with_artifact("mirror", data)
    .check();
    checked.assert_clean();
    for (name, reason) in [
        ("reused", RefusalReason::CircularCalibration),
        ("copied_test", RefusalReason::CircularCalibration),
        ("endpoint", RefusalReason::UnspecifiedUncertainty),
    ] {
        let f = checked.assert_blocked_by(name, reason, "anchor");
        assert!(f.assumptions.contains("stat.fit"));
        assert!(f.assumptions.contains("ontology.instrument"));
        assert!(!f.measures.contains_key("chi2"));
    }
    for (name, verdict, score) in [
        ("independent", "conflict", "16"),
        ("different", "compared", "0"),
        ("other_op", "conflict", "16"),
    ] {
        let f = checked.assert_class(name, verdict);
        assert_eq!(f.measures["chi2"], score);
        assert!(!f.assumptions.contains("stat.fit"));
        assert!(!f.assumptions.contains("ontology.instrument"));
    }
}

#[test]
fn a_downstream_refold_does_not_change_the_original_score() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
table cells(v)
  | first => 1
  | second => 3
assumption stat.other: statistical "Only for the reanalysis."
measurement original: lab.signal = sum(row in cells, row["v"]) +- 10
inference reanalysis: lab.signal = sum(r in cells, r["v"] + 0) +- 1 {
  derived from original
  assuming stat.other
}
theory near { predict lab.signal = 0 }
theory far { predict lab.signal = 40 }
compare within: original ~ near accept chi2 <= 9 by gaussian_ldlt
compare outside: original ~ far accept chi2 <= 9 by gaussian_ldlt
compare duplicate: reanalysis ~ near accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    circular(&report.findings["duplicate"]);
    for (name, verdict, score) in [
        ("within", "compared", "4/25"),
        ("outside", "conflict", "324/25"),
    ] {
        let f = &report.findings[name];
        assert_eq!(f.disposition.class_key(), verdict, "{f:?}");
        assert_eq!(f.measures["chi2"], score);
        assert!(!f.assumptions.contains("stat.other"));
    }
}

#[test]
fn a_new_noise_clause_does_not_replace_a_named_calibrations_uncertainty() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
assumption ontology.instrument: ontology "Sensor law."
assumption stat.fit: statistical "Independent calibration noise."
assumption stat.hold: statistical "Condition on the calibration centre."
def reading = 4
inference anchor: lab.signal = reading +- 10 {
  assuming stat.fit
  conditioned on physical_model requires ontology.instrument
}
convention adopted: Dimensionless = reading "Calibration."
def nominal = reading fixed from anchor assuming stat.hold
inference added: lab.signal = 0 + reading +- 1
inference wrapped: lab.signal = 0 + adopted +- 1
inference held: lab.signal = 0 + nominal +- 1
theory trial { assume ontology.instrument predict lab.signal = 4 }
theory excluded { assume ontology.instrument predict lab.signal = 0 }
compare added_test: added ~ trial accept chi2 <= 9 by gaussian_ldlt
compare wrapped_test: wrapped ~ trial accept chi2 <= 9 by gaussian_ldlt
compare held_test: held ~ trial accept chi2 <= 9 by gaussian_ldlt
compare held_excluded: held ~ excluded accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    for key in ["added_test", "wrapped_test"] {
        let f = &report.findings[key];
        assert_eq!(f.disposition.class_key(), "blocked", "{f:?}");
        assert!(f.assumptions.contains("stat.fit"));
    }
    assert_eq!(report.findings["held_test"].measures["chi2"], "0");
    assert!(
        report.findings["held_test"]
            .assumptions
            .contains("stat.hold")
    );
    assert_eq!(report.findings["held_excluded"].measures["chi2"], "16");
}

#[test]
fn an_unused_reanalysis_cannot_change_the_original_score_or_conditioning() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
assumption ontology.instrument: ontology "Used only by the reanalysis."
assumption stat.fit: statistical "Reanalysed summary."
def reading = 4
def alias = reading
measurement original: lab.signal = reading +- 10
inference alternate: lab.signal = alias +- 1 {
  derived from original
  assuming stat.fit
  conditioned on revised_analysis requires ontology.instrument
}
inference further: lab.signal = reading +- 2 { derived from alternate }
theory near { predict lab.signal = 0 }
theory far { predict lab.signal = 40 }
compare within: original ~ near accept chi2 <= 9 by gaussian_ldlt
compare outside: original ~ far accept chi2 <= 9 by gaussian_ldlt
compare replaced: further ~ near accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    for (id, verdict, score) in [
        ("within", "compared", "4/25"),
        ("outside", "conflict", "324/25"),
    ] {
        let f = &report.findings[id];
        assert_eq!(f.disposition.class_key(), verdict, "{f:?}");
        assert_eq!(f.measures["chi2"], score);
        assert!(!f.assumptions.contains("ontology.instrument"));
        assert!(!f.assumptions.contains("stat.fit"));
    }
    assert_eq!(
        report.findings["replaced"].disposition.class_key(),
        "blocked"
    );
}

#[test]
fn transparent_names_and_interval_endpoints_do_not_hide_a_calibration() {
    for center in [
        "reading",
        "alias",
        "identity(alias)",
        "relay(alias)",
        "provider.calibrated",
        "(let v = reading in v)",
        "reading + 0",
        "1 * reading",
        "(3 * reading - reading) / 2",
        "(reading^2 - 1) / (reading + 1) + 1",
        "guarded(reading)",
    ] {
        for (original, derived, checker) in [
            (
                "value CENTER noise gaussian(sigma = 10)",
                "value reading + 0 noise gaussian(sigma = 1)",
                "accept chi2 <= 9 by gaussian_ldlt",
            ),
            (
                "noise published_interval(lower = CENTER, upper = 6, level = 0.9)",
                "value reading + 0 noise gaussian(sigma = 1)",
                "accept chi2 <= 9 by gaussian_ldlt",
            ),
            (
                "value CENTER noise gaussian(sigma = 10)",
                "noise published_interval(lower = alias, upper = 6, level = 0.9)",
                "by exclusion_contour",
            ),
        ] {
            let original = original.replace("CENTER", center);
            let source = format!(
                r#"
role lab.signal: Dimensionless
assumption ontology.instrument: ontology "Original instrument."
assumption stat.fit: statistical "Published calibration."
assumption stat.other: statistical "Independent claimed error."
def reading = 4
def alias = reading
def identity(x) = x
def relay(x) = identity(x)
def guarded(x) when x > 0 = x
theory provider {{ def calibrated = reading }}
inference anchor: lab.signal {{
  {original} assuming stat.fit
  conditioned on calibration_model requires ontology.instrument
}}
inference derived_value: lab.signal {{ {derived} assuming stat.other }}
theory trial {{ predict lab.signal = 4 }}
compare attempted: derived_value ~ trial {checker}
"#
            );
            let checked = crate::support::Case::inline("test.plumb", &source).check();
            checked.assert_clean();
            let reason = if checker == "by exclusion_contour" {
                RefusalReason::UnspecifiedUncertainty
            } else {
                RefusalReason::CircularCalibration
            };
            let f = checked.assert_blocked("attempted", reason);
            assert!(f.assumptions.contains("stat.fit"), "{f:?}");
            assert!(f.assumptions.contains("ontology.instrument"), "{f:?}");
            assert!(!f.measures.contains_key("chi2"));
        }
    }
}

#[test]
fn identity_is_formal_and_preserves_distinct_readings_and_the_original_domain() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
assumption stat.other: statistical "Assumed by the reanalysis alone."
def reading = 4
def separate = 4
def shared_input = 4
def baseline = 4
def guard(x) when x > 0 = x
def identity(x) = (let t = guard(x) in (t + x) / 2)
measurement original: lab.signal = identity(reading) +- 10
inference replacement: lab.signal = 0 + reading +- 1 {
  derived from original
  assuming stat.other
}
measurement independent: lab.signal = identity(separate) +- 1
measurement another: lab.signal = shared_input +- 1
inference different: lab.signal = shared_input + baseline - 4 +- 10 assuming stat.other
measurement invalid: lab.signal = identity(-1) +- 1
theory near { predict lab.signal = 0 }
theory far { predict lab.signal = 40 }
compare within: original ~ near accept chi2 <= 9 by gaussian_ldlt
compare outside: original ~ far accept chi2 <= 9 by gaussian_ldlt
compare duplicate: replacement ~ near accept chi2 <= 9 by gaussian_ldlt
compare control: independent ~ near accept chi2 <= 9 by gaussian_ldlt
compare distinct: another ~ near accept chi2 <= 9 by gaussian_ldlt
compare domain: invalid ~ near accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    circular(&report.findings["duplicate"]);
    for (name, verdict, score) in [
        ("within", "compared", "4/25"),
        ("outside", "conflict", "324/25"),
        ("control", "conflict", "16"),
        ("distinct", "conflict", "16"),
    ] {
        let f = &report.findings[name];
        assert_eq!(f.disposition.class_key(), verdict, "{f:?}");
        assert_eq!(f.measures["chi2"], score);
        assert!(!f.assumptions.contains("stat.other"));
    }
    let f = &report.findings["domain"];
    assert!(
        matches!(
            f.disposition,
            Disposition::Blocked {
                reason: RefusalReason::DomainViolation,
                ..
            }
        ),
        "{f:?}"
    );
}

#[test]
fn repeated_measurements_can_be_scored_once_but_cannot_replace_the_noise() {
    let source = r#"
role lab.signal: Dimensionless
theory shared_sensor { def signal = 8 def estimate = 2 * signal }
theory first extends shared_sensor {}
theory second extends shared_sensor {}
measurement a: lab.signal = first.estimate +- 1
measurement b: lab.signal = second.estimate +- 1
theory trial { predict lab.signal = 0 }
compare single_a: a ~ trial accept chi2 <= 9 by gaussian_ldlt
compare single_b: b ~ trial accept chi2 <= 300 by gaussian_ldlt
compare joint: a, b ~ trial accept chi2 <= 9 by gaussian_ldlt
compare contrast: a ~ b accept chi2 <= 9 by gaussian_ldlt
"#;
    let checked = crate::support::Case::inline("test.plumb", source).check();
    checked.assert_clean();
    for (name, verdict) in [("single_a", "conflict"), ("single_b", "compared")] {
        assert_eq!(checked.assert_class(name, verdict).measures["chi2"], "256");
    }
    checked.assert_blocked("joint", RefusalReason::UnknownDatasetDependence);
    checked.assert_blocked("contrast", RefusalReason::CircularCalibration);
    let changed = source.replace("second.estimate +- 1", "second.estimate +- 10");
    let changed = crate::support::Case::inline("test.plumb", &changed).check();
    changed.assert_clean();
    changed.assert_blocked_by("single_b", RefusalReason::CircularCalibration, "a");

    let implicit = source.replace(
        "theory first extends shared_sensor {}",
        "assumption calibration.sensor: calibration\n\
         theory first extends shared_sensor { assume calibration.sensor }",
    );
    let implicit = crate::support::Case::inline("test.plumb", &implicit).check();
    implicit.assert_clean();
    implicit.assert_class("single_a", "conflict");
    let f = implicit.assert_blocked_by("single_b", RefusalReason::CircularCalibration, "a");
    assert!(f.assumptions.contains("calibration.sensor"));

    let guarded = crate::support::Case::inline(
        "test.plumb",
        r#"
role lab.signal: Dimensionless
def reading = -4
def positive(x) when x > 0 = x
def checked_reading = positive(reading)
measurement source: lab.signal = checked_reading +- 1
measurement unguarded: lab.signal = reading +- 1
theory trial { predict lab.signal = 0 }
compare invalid: unguarded ~ trial accept chi2 <= 9 by gaussian_ldlt
"#,
    )
    .check();
    guarded.assert_clean();
    guarded.assert_blocked_by("invalid", RefusalReason::CircularCalibration, "source");
}

#[test]
fn comparing_in_reverse_keeps_the_same_calibration_and_the_same_propagated_variance() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
assumption stat.hold: statistical "Hold the central value as a reference."
def center = 4
measurement raw: lab.signal = center +- 1
measurement other: lab.signal = 4 +- 1
measurement reference: lab.signal = 0 +- 0.1
def nominal = center fixed from raw assuming stat.hold
inference shift: lab.signal { value other - nominal }
inference nested: lab.signal { value raw + shift }
inference propagated: lab.signal { value raw + (other - raw) }
inference sub: lab.signal { value raw - center }
compare a: reference ~ nested accept chi2 <= 9 by gaussian_ldlt
compare b: nested ~ reference accept chi2 <= 9 by gaussian_ldlt
compare c: sub ~ reference accept chi2 <= 9 by gaussian_ldlt
compare d: reference ~ sub accept chi2 <= 9 by gaussian_ldlt
compare e: propagated ~ reference accept chi2 <= 9 by gaussian_ldlt
compare f: reference ~ propagated accept chi2 <= 9 by gaussian_ldlt
compare g: reference ~ shift accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    for name in ["a", "b", "c", "d"] {
        circular(&report.findings[name]);
    }
    for name in ["e", "f"] {
        assert_eq!(report.findings[name].measures["chi2"], "1600/101");
        assert_eq!(report.findings[name].disposition.class_key(), "conflict");
    }
    assert_eq!(report.findings["g"].measures["chi2"], "0");
}

#[test]
fn a_first_order_expansion_must_keep_the_full_slope_on_the_stochastic_input() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
assumption stat.hold: statistical "Expand the square locally at the observed centre."
def center = 4
measurement raw: lab.signal = center +- 1
def nominal = center fixed from raw assuming stat.hold
def tangent(x, c) = c*c + 2*c*(x-c)
def wrong(x, c) = c*c + c*(x-c)
inference expanded: lab.signal { value tangent(raw, nominal) }
inference partial: lab.signal { value wrong(raw, nominal) }
inference difference: lab.signal { value raw - nominal }
theory trial { predict lab.signal = 0 }
compare allowed: expanded ~ trial accept chi2 <= 9 by gaussian_ldlt
compare excluded: expanded ~ trial accept chi2 <= 3 by gaussian_ldlt
compare wrong_slope: partial ~ trial accept chi2 <= 9 by gaussian_ldlt
compare cancelled: difference ~ trial accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    for (name, status) in [("allowed", "compared"), ("excluded", "conflict")] {
        let f = &report.findings[name];
        assert_eq!(f.disposition.class_key(), status, "{f:?}");
        assert_eq!(f.measures["chi2"], "4");
        assert!(f.assumptions.contains("stat.hold"));
    }
    for name in ["wrong_slope", "cancelled"] {
        circular(&report.findings[name]);
    }
}

#[test]
fn shared_fixed_zero_points_do_not_hide_reuse_of_an_exposure() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
def bias = 1
measurement zero_point: lab.signal = bias +- 2
assumption stat.zero: statistical "Condition on the independent zero point."
def zero = bias fixed from zero_point assuming stat.zero
def signal = 3
def supplied = signal + zero
inference exposure: lab.signal = supplied +- 1
assumption stat.hold: statistical "Hold the central value of this exposure."
def nominal = supplied fixed from exposure assuming stat.hold
measurement other: lab.signal = 4 +- 1
def repeated = signal + zero
inference duplicate: lab.signal = repeated +- 1 { derived from exposure }
def different = 3
def separate = different + zero
inference independent: lab.signal = separate +- 1
inference wrong: lab.signal { value duplicate + (other - nominal) }
inference residual: lab.signal { value duplicate - nominal }
inference propagated: lab.signal { value exposure + (other - exposure) }
inference conditional: lab.signal { value independent + (other - nominal) }
theory trial { predict lab.signal = 0 }
compare full: propagated ~ trial accept chi2 <= 9 by gaussian_ldlt
compare holdout: conditional ~ trial accept chi2 <= 9 by gaussian_ldlt
compare reuse: wrong ~ trial accept chi2 <= 9 by gaussian_ldlt
compare canceled: residual ~ trial accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    circular(&report.findings["reuse"]);
    circular(&report.findings["canceled"]);
    for (name, status, score) in [("full", "conflict", "16"), ("holdout", "compared", "8")] {
        let f = &report.findings[name];
        assert_eq!(f.disposition.class_key(), status, "{f:?}");
        assert_eq!(f.measures["chi2"], score);
        assert!(f.assumptions.contains("stat.zero"));
    }
}

#[test]
fn holding_the_same_external_reference_does_not_duplicate_two_distinct_observations() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
def reading = 4
measurement anchor: lab.signal = reading +- 1
assumption stat.hold: statistical "Condition on an independent reference."
def nominal = reading fixed from anchor assuming stat.hold
measurement a: lab.signal = 5 +- 1
measurement b: lab.signal = 7 +- 1
theory trial { predict lab.signal = 0 }
inference one: lab.signal { value a - nominal }
inference two: lab.signal { value b - nominal }
inference same: lab.signal { value a - nominal }
compare combined: one, two ~ trial accept chi2 <= 9 by gaussian_ldlt
compare contrast: one ~ two accept chi2 <= 9 by gaussian_ldlt
compare duplicate: one ~ same accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    for (name, status, score) in [
        ("combined", "conflict", "10"),
        ("contrast", "compared", "2"),
    ] {
        let f = &report.findings[name];
        assert_eq!(f.disposition.class_key(), status, "{f:?}");
        assert_eq!(f.measures["chi2"], score);
        assert!(f.assumptions.contains("stat.hold"));
    }
    circular(&report.findings["duplicate"]);
}

#[test]
fn identical_conditioned_residuals_can_be_used_once_but_are_not_two_measurements() {
    let report = evaluate(
        r#"
role lab.signal: Dimensionless
assumption stat.printed: statistical "Use the printed exposure with its own published variance."
def level = 4
measurement exposure: lab.signal = level +- 1
def nominal = level fixed from exposure assuming stat.printed
def a = 5
inference one: lab.signal = (a - nominal) +- 1 { assuming stat.printed }
inference two: lab.signal = (a - nominal) +- 1 { assuming stat.printed }
theory zero { predict lab.signal = 0 }
compare pair: one, two ~ zero accept chi2 <= 9 by gaussian_ldlt
compare single: one ~ zero accept chi2 <= 9 by gaussian_ldlt
compare contrast: one ~ two accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    let single = &report.findings["single"];
    assert_eq!(single.disposition.class_key(), "compared", "{single:?}");
    assert_eq!(single.measures["chi2"], "1");
    assert!(single.assumptions.contains("stat.printed"));
    assert!(matches!(
        report.findings["pair"].disposition,
        Disposition::Blocked { .. }
    ));
    circular(&report.findings["contrast"]);
}

#[test]
fn replacing_a_qualified_parameter_keeps_empirical_owners_and_holds() {
    for value in ["cap", "root.cap", "root.helper", "bound()", "root.cap + 0"] {
        let source = format!(
            r#"
role lab.signal
assumption stat.hold: statistical "Hold the central value of primary fixed."
def centre = 4
measurement primary: lab.signal = centre +- 10
measurement near: lab.signal = 5 +- 1
measurement far: lab.signal = 8 +- 1
def nominal = centre fixed from primary assuming stat.hold
def bound() = root.cap
theory root {{
  param cap in [0, 5]
  def helper = cap
  predict lab.signal = {value}
}}
theory copied extends root {{ override def cap = centre }}
theory held extends root {{ override def cap = nominal }}
theory independent extends root {{ override def cap = 4 }}
compare same: primary ~ copied accept chi2 <= 9 by consistency_graph
compare reused: primary ~ held accept chi2 <= 9 by consistency_graph
compare missing_noise: near ~ copied accept chi2 <= 9 by consistency_graph
compare pass: near ~ held accept chi2 <= 9 by consistency_graph
compare excludes: far ~ held accept chi2 <= 9 by consistency_graph
compare control: primary ~ independent accept chi2 <= 9 by consistency_graph
"#
        );
        let report = evaluate(&source);
        for id in ["same", "reused"] {
            circular(&report.findings[id]);
        }
        let missing = &report.findings["missing_noise"];
        assert!(
            matches!(
                missing.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::UnspecifiedUncertainty,
                    ..
                }
            ),
            "{value}: {missing:?}"
        );
        for (id, score) in [("pass", "1"), ("excludes", "16")] {
            let f = &report.findings[id];
            assert!(f.assumptions.contains("stat.hold"), "{value}: {f:?}");
            assert_eq!(f.measures["chi2_min"].as_interval().unwrap().lo, score);
        }
        assert_eq!(
            report.findings["control"].disposition.class_key(),
            "compared"
        );
    }
}
