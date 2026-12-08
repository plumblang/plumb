use crate::support::edit::{append, replace_in, set_cell};
use crate::support::fixtures::{example_names, json, render, set_table_value};
use crate::support::{Case, declared_obligations, for_each_parallel};
use plumb::domain::ConflictKind;
use plumb::syntax::diag::Code;

#[test]
fn every_example_checks_cleanly_with_one_finding_per_obligation() {
    let names = example_names();
    for_each_parallel(&names, |name| {
        let case = Case::example(name);
        let checked = Case::checked_example(name);
        checked.assert_clean().assert_has_findings();
        checked.ir_hash();
        let mut declared = declared_obligations(case.source());
        match name.as_str() {
            "atomic/recombination_mass.plumb" => {
                declared.extend(
                    ["clocks", "methanol", "global_joint"]
                        .map(|b| format!("std.atomic.mu_variation::{b}")),
                );
            }
            "atomic/varying_alpha.plumb" => {
                declared.push("oklo_natural_reactor".into());
                declared.extend(
                    ["clocks", "espresso", "global_joint"]
                        .map(|b| format!("std.atomic.alpha_variation::{b}")),
                );
            }
            "astroparticle/early_singlet_audit.plumb" => {
                declared.push("thermalization_history".into());
                declared.extend(
                    ["collider_width", "early_radiation", "global_joint"]
                        .map(|b| format!("std.astroparticle.light_relics::{b}")),
                );
            }
            "cosmology/derivation_tower/audit.plumb" => {
                declared.extend(
                    ["b1608", "he0435", "global_joint"]
                        .map(|b| format!("std.cosmology.time_delays::{b}")),
                );
            }
            "cosmology/derivation_tower/growth_audit.plumb" => {
                // Without Lean the growth block is blocked, so no joint block is formed.
                declared.extend(
                    ["growth_desi", "shear_s8"]
                        .map(|b| format!("running_vacuum_growth_checks::{b}")),
                );
            }
            "gravity/varying_g_lunar_ranging.plumb" => {
                declared.push("std.gravity.lunar_ranging::secular_drift".into());
            }
            "gravity/tensor_speed.plumb" => {
                declared.push("std.gravity.gw_propagation::arrival_lag".into());
            }
            "particle/lmu_ltau_zprime.plumb" => {
                declared.push("ccfr_finite_mediator_response".into());
                declared.extend(
                    [
                        "muon_wp25",
                        "helium",
                        "radiation",
                        "ruler",
                        "deuterium",
                        "ccfr_trident",
                    ]
                    .map(|b| format!("std.cosmology.particle_cosmo::{b}")),
                );
            }
            _ => {}
        }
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
    });
}

#[test]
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
fn undeclared_observable_is_unresolved() {
    let base = Case::example("cosmology/joint_mean.plumb");
    base.check()
        .assert_clean()
        .assert_class("anchor_1_alone", "compared");
    let broken = base.edit(replace_in(
        "anchor_1_alone",
        "anchor_1 ~ shared_mean",
        "anchor_3 ~ shared_mean",
    ));
    let checked = broken.check_expecting_diagnostics();
    checked.assert_code_at(Code::UnresolvedName, "anchor_3");
    assert!(
        checked.report.findings.is_empty(),
        "SPEC-RED: findings must be empty when an error is reported"
    );
}

#[test]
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
fn transform_preserves_dimension() {
    let base = Case::example("cosmology/sn_photometry.plumb");
    base.check().assert_clean().assert_has_findings();
    let seconds = base.edit(replace_in("sn_mag", "x - 0.012 mag", "x - 0.012 s"));
    seconds
        .check()
        .assert_code_at(Code::DimensionMismatch, "0.012 s");
}

#[test]
fn comparing_different_roles_is_a_role_mismatch() {
    let base = Case::example("particle/muon_g2.plumb");
    base.check()
        .assert_clean()
        .assert_class("muon_vs_lattice_2025", "compared");
    // A second declared role of the same dimension: only the role differs.
    let electron = base
        .edit(append("role lepton.a_e_e11 : Dimensionless"))
        .edit(replace_in(
            "a_mu_sm_2025",
            "lepton.a_mu_e11",
            "lepton.a_e_e11",
        ));
    electron.check().assert_code(Code::RoleMismatch);
}

#[test]
fn rows_pin_matches_artifact() {
    let base = Case::example("cosmology/desi_bao.plumb");
    base.check().assert_clean().assert_has_findings();
    let twelve = base.edit(replace_in("desi_values", "rows 13", "rows 12"));
    twelve.check().assert_code(Code::RowCountMismatch);
}

#[test]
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
fn unfilled_pin_is_a_hash_hole() {
    let base = Case::example("cosmology/rotation_curve.plumb");
    base.check().assert_clean().assert_has_findings();
    let hole = base.without_lock_pin("ngc3198");
    hole.check()
        .assert_code_at(Code::HashHole, "\"data/ngc3198.table.json\"");
}

#[test]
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

#[test]
fn inline_table_cells_and_folds_are_dimensionless() {
    let pass = Case::inline(
        "table_dims.plumb",
        r#"
def rung: m = 3 m
table ratios(x)
  | a => rung / 1 m
  | b => 2 km / 1000 m
claim total: sum(r in ratios, r["x"]) == 5
  by exact_rational
claim scaled: sum(r in ratios, r["x"] * 1 m) == 5 m
  by exact_rational
claim wrong: sum(r in ratios, r["x"]) == 6
  by exact_rational
"#,
    );
    let checked = pass.check();
    checked.assert_clean();
    checked.assert_class("total", "conditional_result");
    checked.assert_class("scaled", "conditional_result");
    checked.assert_conflict("wrong", ConflictKind::ExactWitness);

    for (cell, claim, at) in [
        ("1 m", "sum(r in t, r[\"x\"]) == 1", "1 m"),
        ("1 m + 1 s", "sum(r in t, r[\"x\"]) == 2", "1 s"),
        ("rung", "sum(r in t, r[\"x\"]) == 3", "rung"),
        ("1", "sum(r in t, r[\"x\"]) == 1 s", "1 s"),
        (
            "1",
            "1 kg == sum(r in t, r[\"x\"])",
            "sum(r in t, r[\"x\"])",
        ),
        ("1", "prod(r in t, r[\"x\"] * 1 m) == 1 m", "r[\"x\"] * 1 m"),
        ("1", "sum(r in t, r[\"y\"]) == 1", "\"y\""),
    ] {
        let source = format!(
            "def rung: m = 3 m\ntable t(x)\n  | a => {cell}\nclaim probe: {claim}\n  by exact_rational\n"
        );
        let checked = Case::inline("table_dims.plumb", &source).check_expecting_diagnostics();
        checked.assert_code_at(Code::DimensionMismatch, at);
        assert!(
            checked.report.findings.is_empty(),
            "SPEC-RED: `{cell}` / `{claim}` must not certify, got {:?}",
            checked.report.findings.keys().collect::<Vec<_>>()
        );
    }
}

#[test]
fn remainder_takes_two_dimensionless_positional_operands() {
    let checked = Case::inline(
        "remainder.plumb",
        r#"
claim plain: mod(7, 3) == 1
  by exact_rational
claim ratio: mod(7 m / 1 m, 3) == 1
  by exact_rational
claim wrong: mod(7, 3) == 2
  by exact_rational
"#,
    )
    .check();
    checked.assert_clean();
    checked.assert_class("plain", "conditional_result");
    checked.assert_class("ratio", "conditional_result");
    checked.assert_conflict("wrong", ConflictKind::ExactWitness);

    for (call, at) in [
        ("mod(3 m, 2 s)", "3 m"),
        ("mod(3 m, 2 m)", "3 m"),
        ("mod(3, 2 s)", "2 s"),
        ("mod(7)", "mod"),
        ("mod(7, 3, 1)", "mod"),
        ("mod(a = 7, b = 3)", "mod"),
    ] {
        let source = format!("claim probe: {call} == 1\n  by exact_rational\n");
        let checked = Case::inline("remainder.plumb", &source).check_expecting_diagnostics();
        checked.assert_code_at(Code::DimensionMismatch, at);
        assert!(
            checked.report.findings.is_empty(),
            "SPEC-RED: `{call}` must not certify"
        );
    }
}

#[test]
fn calls_bind_each_declared_parameter_exactly_once() {
    let pass = Case::inline(
        "calls.plumb",
        r#"
def span(x: m, y: m): m = x + y
claim positional: span(1 m, 2 m) == 3 m
  by exact_rational
claim named: span(y = 2 m, x = 1 m) == 3 m
  by exact_rational
claim mixed: span(1 m, y = 2 m) == 3 m
  by exact_rational
claim root: sqrt(4) + abs(-1) + min(1, 2) + max(1, 2) == 6
  by exact_rational
claim wrong: span(1 m, 2 m) == 4 m
  by exact_rational
"#,
    )
    .check();
    pass.assert_clean();
    for name in ["positional", "named", "mixed", "root"] {
        pass.assert_class(name, "conditional_result");
    }
    pass.assert_conflict("wrong", ConflictKind::ExactWitness);

    for (call, at) in [
        ("span(1 m, 2 m, 3 m) == 3 m", "3 m"),
        ("span(1 m, z = 2 m) == 3 m", "z"),
        ("span(x = 1 m, x = 2 m, y = 0 m) == 3 m", "x"),
        ("span(1 m) == 3 m", "span"),
        ("sqrt(bogus = 4) == 2", "sqrt"),
        ("sqrt(4, 9) == 2", "sqrt"),
        ("abs(x = -1) == 1", "abs"),
        ("log10(10, 10) == 1", "log10"),
        ("ln() == 0", "ln"),
        ("exp(x = 0) == 1", "exp"),
        ("exp(1, 2) > 0", "exp"),
        ("min(1) == 1", "min"),
        ("min(1, 2, 3) == 1", "min"),
        ("max(a = 1, b = 2) == 2", "max"),
    ] {
        let source =
            format!("def span(x: m, y: m): m = x + y\nclaim probe: {call}\n  by exact_rational\n");
        let checked = Case::inline("calls.plumb", &source).check_expecting_diagnostics();
        checked.assert_code_at(Code::DimensionMismatch, at);
        assert!(
            checked.report.findings.is_empty(),
            "SPEC-RED: `{call}` must not certify"
        );
    }

    // A theory call may leave parameters symbolic but must not name one it lacks.
    let theory = Case::example("gravity/static_support.plumb");
    theory
        .check()
        .assert_clean()
        .assert_class("yukawa_finite_conflict", "conflict");
    theory
        .edit(replace_in(
            "yukawa_finite_conflict",
            "lambda_rg = 200",
            "lambda_r = 200",
        ))
        .check_expecting_diagnostics()
        .assert_code_at(Code::DimensionMismatch, "lambda_r");
}
