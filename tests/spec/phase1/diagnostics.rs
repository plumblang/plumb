use crate::support::Case;
use crate::support::edit::{delete_line, insert_after, replace_in};
use crate::support::fixtures::{files_with_extension, overlaps, repo_root, ui_expectation};
use plumb::syntax::diag::Code;
use std::fs;

#[test]
#[ignore = "spec: Phase 1 — diagnostics: every typed UI fixture reports its declared code on its anchor"]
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
#[ignore = "spec: Phase 1 — diagnostics: a bounded systematic added to a covariance is P0312 on exactly its name"]
fn bounded_systematic_in_covariance_is_rejected_at_its_name() {
    let base = Case::example("cosmology/sn_photometry.plumb");
    base.check().assert_clean().assert_has_findings();
    let mixed = base.edit(replace_in(
        "sn_mag",
        "cov := sn_cov_stat)",
        "cov := sn_cov_stat + host_dust)",
    ));
    let d = mixed.check();
    let diag = d.assert_code_at(Code::BoundedInCovariance, "host_dust");
    assert!(
        !diag.help.is_empty() || diag.fix.is_some(),
        "SPEC-RED: P0312 must explain the separate `bounded` clause"
    );
}

#[test]
#[ignore = "spec: Phase 1 — diagnostics: a shared nuisance already inside the covariance is double counted"]
fn shared_nuisance_inside_covariance_is_double_counted() {
    let base = Case::example("cosmology/sn_photometry.plumb");
    base.check().assert_clean().assert_has_findings();
    let twice = base.edit(insert_after(
        "sn_cov_stat",
        "axes   sn_axes",
        "  includes zp_cal",
    ));
    twice.check().assert_code(Code::NuisanceDoubleCounted);
}

#[test]
#[ignore = "spec: Phase 1 — diagnostics: a prediction without `derived from` has no lineage"]
fn prediction_without_derived_from_has_no_lineage() {
    let base = Case::example("particle/muon_g2.plumb");
    base.check().assert_clean().assert_has_findings();
    let orphan = base
        .edit(delete_line("a_mu_sm_2020", "derived from"))
        .edit(delete_line(
            "a_mu_sm_2020",
            "benchmark.hvp_lo_dispersive_wp20",
        ));
    orphan
        .check()
        .assert_code_at(Code::PredictionWithoutLineage, "a_mu_sm_2020");
}

#[test]
#[ignore = "spec: Phase 1 — diagnostics: a measurement may not be conditioned on ontology"]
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
#[ignore = "spec: Phase 1 — diagnostics: a statistical method on an invariance goal is a method-goal mismatch"]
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
#[ignore = "spec: Phase 1 — diagnostics: rendering is deterministic and points at the primary span"]
fn rendering_points_at_the_primary_span() {
    let case = Case::example("cosmology/sn_photometry.plumb").edit(replace_in(
        "sn_mag",
        "cov := sn_cov_stat)",
        "cov := sn_cov_stat + host_dust)",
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
