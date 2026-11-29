use crate::support::edit::{replace_in, set_cell};
use crate::support::fixtures::{example_names, json, render, set_table_value};
use crate::support::{Case, declared_expectations, declared_obligations};
use plumb::syntax::diag::Code;

#[test]
#[ignore = "spec: Phase 1 — typing: every example checks cleanly and yields one finding per obligation"]
fn every_example_checks_cleanly_with_one_finding_per_obligation() {
    for name in example_names() {
        let case = Case::example(&name);
        let checked = case.check();
        checked.assert_clean().assert_has_findings();
        checked.ir_hash();
        let mut declared = declared_obligations(case.source());
        declared.sort();
        let reported: Vec<String> = checked.report.findings.keys().cloned().collect();
        assert!(
            declared == reported,
            "SPEC-RED: {name}: findings {reported:?} differ from obligations {declared:?}"
        );
        let coverage = &checked.report.coverage;
        assert!(
            coverage.total_obligations == declared.len()
                && coverage.counts.values().sum::<usize>() == declared.len(),
            "SPEC-RED: {name}: coverage denominators {coverage:?} do not match {} obligations",
            declared.len()
        );
    }
}

#[test]
#[ignore = "spec: Phase 1 — typing: every declared expectation is reported and holds on the examples"]
fn every_declared_expectation_is_reported_and_holds() {
    for name in example_names() {
        let case = Case::example(&name);
        let checked = case.check();
        checked.assert_has_findings();
        checked.assert_expectations_hold(&declared_expectations(case.source()));
    }
}

#[test]
#[ignore = "spec: Phase 1 — typing: assumption kinds form a closed set"]
fn assumption_kinds_form_a_closed_set() {
    let base = Case::example("cosmology/joint_mean.plumb");
    base.check().assert_clean().assert_has_findings();
    let folklore = base.edit(replace_in(
        "stat.independent_gaussian_anchors",
        ": StatisticalModel",
        ": Folklore",
    ));
    folklore
        .check_expecting_diagnostics()
        .assert_code_at(Code::UnknownAssumptionKind, "Folklore");
}

#[test]
#[ignore = "spec: Phase 1 — typing: an undeclared observable is an unresolved name"]
fn undeclared_observable_is_unresolved() {
    let base = Case::example("cosmology/joint_mean.plumb");
    base.check()
        .assert_clean()
        .assert_class("anchor_1_alone", "compared");
    let broken = base.edit(replace_in(
        "anchor_1_alone",
        "anchor_1 ~ mean_1",
        "anchor_3 ~ mean_1",
    ));
    let checked = broken.check_expecting_diagnostics();
    checked.assert_code_at(Code::UnresolvedName, "anchor_3");
    assert!(
        checked.report.findings.is_empty(),
        "SPEC-RED: findings must be empty when an error is reported"
    );
}

#[test]
#[ignore = "spec: Phase 1 — typing: duplicate definitions are rejected"]
fn duplicate_definitions_are_rejected() {
    let base = Case::example("particle/muon_g2.plumb");
    base.check().assert_clean().assert_has_findings();
    let dup = base.edit(replace_in(
        "a_mu_sm_2025",
        "prediction a_mu_sm_2025",
        "prediction a_mu_sm_2020",
    ));
    dup.check_expecting_diagnostics()
        .assert_code(Code::DuplicateDefinition);
}

#[test]
#[ignore = "spec: Phase 1 — typing: a transform must preserve the observable's dimension"]
fn transform_preserves_dimension() {
    let base = Case::example("cosmology/sn_photometry.plumb");
    base.check().assert_clean().assert_has_findings();
    let seconds = base.edit(replace_in("sn_mag", "x - 0.012 mag", "x - 0.012 s"));
    seconds
        .check()
        .assert_code_at(Code::DimensionMismatch, "0.012 s");
}

#[test]
#[ignore = "spec: Phase 1 — typing: comparing different observable roles is a role mismatch"]
fn comparing_different_roles_is_a_role_mismatch() {
    let base = Case::example("particle/muon_g2.plumb");
    base.check()
        .assert_clean()
        .assert_class("muon_vs_lattice_2025", "compared");
    let electron = base.edit(replace_in(
        "a_mu_sm_2025",
        "lepton.a_mu_e11",
        "lepton.a_e_e11",
    ));
    electron.check().assert_code(Code::RoleMismatch);
}

#[test]
#[ignore = "spec: Phase 1 — typing: a rows pin must match the artifact's row count"]
fn rows_pin_matches_artifact() {
    let base = Case::example("cosmology/desi_bao.plumb");
    base.check().assert_clean().assert_has_findings();
    let twelve = base.edit(replace_in("desi_values", "rows   13", "rows   12"));
    twelve.check().assert_code(Code::RowCountMismatch);
}

#[test]
#[ignore = "spec: Phase 1 — typing: served bytes must hash to their pin"]
fn served_bytes_must_hash_to_their_pin() {
    let base = Case::example("cosmology/desi_bao.plumb");
    base.check()
        .assert_clean()
        .assert_class("desi_vs_synthetic_template", "compared");
    let tampered = render(&set_table_value(
        &json("desi_bao.table.json"),
        0,
        "value",
        "9.000",
    ));
    let corrupt = base.with_corrupt_bytes("desi_values", tampered);
    corrupt.check().assert_code(Code::ArtifactHashMismatch);
}

#[test]
#[ignore = "spec: Phase 1 — typing: an unfilled sha256 pin is a hash hole"]
fn unfilled_pin_is_a_hash_hole() {
    let base = Case::example("cosmology/rotation_curve.plumb");
    base.check().assert_clean().assert_has_findings();
    let hole = base.edit(replace_in(
        "ngc3198",
        "sha256 \"dd55e27bb807cc85f0d444a2d29ff1d31c70cc91360f4a9005962dbae960fb75\"",
        "sha256 ?",
    ));
    hole.check().assert_code_at(Code::HashHole, "?");
}

#[test]
#[ignore = "spec: Phase 1 — typing: table cells are exact numbers, so a string cell is rejected"]
fn table_cells_must_be_numbers() {
    let base = Case::example("particle/anomaly_cancellation.plumb");
    base.check()
        .assert_clean()
        .assert_class("grav_u1", "conditional_result");
    let stringly = base.edit(set_cell("sm_generation", "e_R_c", "Y", "\"one\""));
    let checked = stringly.check_expecting_diagnostics();
    assert!(
        !checked.report.diagnostics.is_empty() && checked.report.findings.is_empty(),
        "SPEC-RED: a string hypercharge must be a typing error, got findings {:?}",
        checked.report.findings.keys().collect::<Vec<_>>()
    );
}
