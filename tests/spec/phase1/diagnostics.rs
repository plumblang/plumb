use crate::support::Case;
use crate::support::edit::replace_in;
use crate::support::fixtures::{files_with_extension, overlaps, repo_root, ui_expectation};
use plumb::syntax::diag::Code;
use std::fs;

#[test]
fn typed_ui_fixtures_report_their_declared_code() {
    let files = files_with_extension(&repo_root().join("tests/ui/typed"), "plumb");
    assert!(files.len() >= 8, "HARNESS: too few typed UI fixtures");
    for path in files {
        let text = fs::read_to_string(&path).expect("HARNESS: unreadable UI fixture");
        let (code, anchor) = ui_expectation(&text);
        let checked =
            Case::inline(&path.display().to_string(), &text).check_expecting_diagnostics();
        let hit = checked.diagnostics().iter().any(|d| {
            d.code.as_str() == code
                && overlaps(
                    (d.primary.span.start as usize, d.primary.span.end as usize),
                    &anchor,
                )
        });
        assert!(
            hit,
            "SPEC-RED: {}: expected {code} on `{}`, got {:?}",
            path.display(),
            &text[anchor],
            checked
                .diagnostics()
                .iter()
                .map(|d| d.code.as_str())
                .collect::<Vec<_>>()
        );
    }
}

#[test]
fn bounded_systematic_in_covariance_is_rejected_at_its_name() {
    let base = Case::example("cosmology/sn_photometry.plumb");
    base.check().assert_clean().assert_has_findings();
    let mixed = base.edit(replace_in(
        "sn_mag",
        "cov = sn_cov_stat)",
        "cov = sn_cov_stat + host_dust)",
    ));
    let d = mixed.check();
    let diag = d.assert_code_at(Code::BoundedInCovariance, "host_dust");
    assert!(
        !diag.help.is_empty() || diag.fix.is_some(),
        "SPEC-RED: P0312 must explain the separate `bounded` clause"
    );
}

#[test]
fn shared_nuisance_inside_covariance_is_double_counted() {
    let base = Case::example("cosmology/sn_photometry.plumb");
    base.check().assert_clean().assert_has_findings();
    let twice = base.edit(replace_in(
        "sn_cov_stat",
        "axes sn_axes",
        "axes sn_axes includes zp_cal",
    ));
    twice.check().assert_code(Code::NuisanceDoubleCounted);
}

#[test]
fn prediction_without_derived_from_has_no_lineage() {
    let base = Case::example("particle/muon_g2.plumb");
    base.check().assert_clean().assert_has_findings();
    let orphan = base.edit(replace_in(
        "a_mu_sm_2020",
        "  derived from benchmark.alpha_and_lepton_masses,\n      benchmark.qed_wp20,\n      benchmark.ew_wp20,\n      benchmark.hlbl_wp20,\n      benchmark.hvp_lo_dispersive_wp20\n",
        "",
    ));
    orphan
        .check()
        .assert_code_at(Code::PredictionWithoutLineage, "a_mu_sm_2020");
}

#[test]
fn measurement_cannot_carry_ontology() {
    let base = Case::example("cosmology/desi_bao.plumb");
    base.check().assert_clean().assert_has_findings();
    let raw = base.edit(replace_in(
        "desi_bao",
        "inference desi_bao",
        "measurement desi_bao",
    ));
    raw.check().assert_code(Code::OntologyInMeasurement);
}

#[test]
fn statistical_method_on_invariance_goal_is_rejected() {
    let base = Case::example("cosmology/desi_bao.plumb");
    base.check()
        .assert_clean()
        .assert_class("free_ruler_scaling", "conditional_result");
    let wrong = base.edit(replace_in(
        "free_ruler_scaling",
        "by exact_scaling",
        "by gaussian_ldlt",
    ));
    let d = wrong.check();
    let diag = d.assert_code_at(Code::MethodGoalMismatch, "gaussian_ldlt");
    assert!(
        diag.help.iter().any(|h| h.contains("exact_scaling")),
        "SPEC-RED: P0207 must list the methods that accept an invariance goal, got {:?}",
        diag.help
    );
}

#[test]
fn rendering_points_at_the_primary_span() {
    let case = Case::example("cosmology/sn_photometry.plumb").edit(replace_in(
        "sn_mag",
        "cov = sn_cov_stat)",
        "cov = sn_cov_stat + host_dust)",
    ));
    let sources = case.sources();
    let checked = case.check();
    let diag = checked.assert_code(Code::BoundedInCovariance);
    let text = plumb::syntax::diag::render(diag, &sources);
    assert!(
        text.starts_with("error[P0312]")
            && text.contains("sn_photometry.plumb:")
            && text.contains('^'),
        "SPEC-RED: rendered diagnostic is not rustc-style: {text}"
    );
    assert!(
        text == plumb::syntax::diag::render(diag, &sources),
        "SPEC-RED: rendering is not deterministic"
    );
}

const STAGED_MEASUREMENT: &str = r#"
assumption ontology.dark : PhysicalOntology "A dark component."
assumption stat.g : StatisticalModel
role demo.reading : Dimensionless
nuisance offset : Dimensionless ~ gaussian(sigma = 1/10) assuming stat.g

theory source_model {
  assume ontology.dark
  def scale = 1 / 10
}
def neutral = 1 / 10

LAYER probe : demo.reading {
  value 1
  STAGE
  NOISE
}
"#;

#[test]
fn every_measurement_stage_is_checked_for_physical_ontology() {
    let noise = "noise gaussian(sigma = 1 / 10) assuming stat.g";
    let stages = [
        ("noise gaussian(sigma = READ) assuming stat.g", ""),
        ("transform x => x + READ", noise),
        ("shared offset along READ", noise),
        ("bounded slack: abs(delta) <= READ along 1", noise),
        ("bounded slack: abs(delta) <= 1 / 10 along READ", noise),
        ("select truncate observed x < READ", noise),
    ];
    let source = |layer: &str, stage: &str, noise: &str, read: &str| {
        STAGED_MEASUREMENT
            .replace("LAYER", layer)
            .replace("STAGE", &stage.replace("READ", read))
            .replace("NOISE", noise)
    };
    for (stage, noise) in stages {
        // Pass: the stage reads an ontology-free definition.
        let neutral = source("measurement", stage, noise, "neutral");
        Case::inline("staged.plumb", &neutral)
            .check()
            .assert_no_code(Code::OntologyInMeasurement);
        // Pass: a model-conditioned inference may read the ontology.
        let conditioned = source(
            "inference",
            &format!("{stage}\n  conditioned on dark_fit requires ontology.dark"),
            noise,
            "source_model.scale",
        );
        Case::inline("staged.plumb", &conditioned)
            .check()
            .assert_no_code(Code::OntologyInMeasurement);
        // Refusal: a measurement stage reads a theory that assumes the ontology.
        let smuggled = source("measurement", stage, noise, "source_model.scale");
        Case::inline("staged.plumb", &smuggled)
            .check()
            .assert_code_at(Code::OntologyInMeasurement, "source_model.scale");
    }
}
