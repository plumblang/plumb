use plumb::domain::{Disposition, ExecutionState, RefusalReason};
use plumb::evaluate::num::{q_from_str, q_int};
use plumb::runner::{RunOptions, default_std_root, run_check};
use std::fs;

#[test]
fn flat_acoustic_tangent_certificate_matches_the_native_response() {
    let source = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(
        source.path(),
        r#"
import std.cosmology.lcdm

def original_tangent(h, b, bc) = 0.01041037 + 0.00299418 * (h - 0.672512) - 0.03771543 * (b - 0.02223208) + 0.01060092 * (bc - 0.14207901)
def tangent_change(h, b, bc) = -0.0000001006239 - 0.000000029087 * (h - 0.672512) + 0.000002327490 * (b - 0.02223208) + 0.000000273032 * (bc - 0.14207901)

claim coefficient_change: forall h in [0.6, 0.8], forall b in [0.0214, 0.0234], forall bc in [0.13, 0.15], early_lcdm_theta_linear(h, b, bc) - original_tangent(h, b, bc) == tangent_change(h, b, bc)
  expect conditional_result
  by exact_symbolic

-- The first term is the pinned plumb-hubble 79c9fb9 T1 certificate.
claim uniform_coefficient_change: forall h in [0.6, 0.8], forall b in [0.0214, 0.0234], forall bc in [0.13, 0.15], 0.0000215 + abs(tangent_change(h, b, bc)) < flat_theta_star_t1_error_limit
  expect conditional_result
  by interval_enclosure

def corner_residual = early_lcdm_theta_linear(0.8, 0.0234, 0.13) - flrw_acoustic_angle(camb_star(0.0234, 0.13), 0.0234, 0.13, 3.046, 0.8, 0)

claim corner_within_certified_limit: 0.00002134 < corner_residual < flat_theta_star_t1_error_limit
  assuming regime.linearized_theta_star
  expect conditional_result
  by certified_quadrature

"#,
    )
    .unwrap();
    let run = run_check(
        source.path(),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap();
    assert_eq!(run.receipt.body.expectations.len(), 3);
    for (name, passed) in &run.receipt.body.expectations {
        assert!(*passed, "{name}: {:?}", run.receipt.body.findings[name]);
    }
}

#[test]
fn flat_t1_error_profiles_only_the_acoustic_coordinate() {
    let source = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(
        source.path(),
        r#"
import std.cosmology.lcdm

inference compressed_with_tangent_error: Vector[cmb_axes, Dimensionless] {
  value planck_pr4_camspec_compressed
  shared flat_theta_star_t1_error along cmb_mean["theta_direction"]
}

theory compressed_coordinates {
  param theta
  param baryons
  predict coordinates assuming regime.early_cmb_compression, ontology.standard_bbn_recombination {
    early.theta_star = theta
    cosmo.omega_b = baryons
    early.omega_bc = 0.14207901
  }
}

compare beyond_bound: compressed_with_tangent_error ~ compressed_coordinates
  at theta = 0.010445, baryons = 0.02223208
  accept chi2 <= 9
  expect conflict declared_budget_exceeded
  by bounded_gaussian

compare displaced_density: compressed_with_tangent_error ~ compressed_coordinates
  at theta = 0.01041027, baryons = 0.023
  accept chi2 <= 9
  expect conflict declared_budget_exceeded
  by bounded_gaussian

theory flat_boundary extends flat_lcdm_background {}

compare flat_tangent_at_cut: compressed_with_tangent_error ~ flat_boundary
  at little_h = 0.67016111, b = 0.02223208, bc = 0.14207901
  accept chi2 <= 9
  expect systematics_limited
  by bounded_gaussian

compare flat_tangent_central: planck_pr4_camspec_compressed ~ flat_boundary
  at little_h = 0.67016111, b = 0.02223208, bc = 0.14207901
  accept chi2 <= 9
  expect compared
  by gaussian_ldlt
"#,
    )
    .unwrap();
    let run = run_check(
        source.path(),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap();
    assert_eq!(run.receipt.body.expectations.len(), 4);
    for (name, passed) in &run.receipt.body.expectations {
        assert!(*passed, "{name}: {:?}", run.receipt.body.findings[name]);
    }
    for name in ["beyond_bound", "displaced_density", "flat_tangent_at_cut"] {
        let finding = &run.receipt.body.findings[name];
        assert!(
            finding
                .active_biases
                .iter()
                .any(|bias| bias.ends_with(".shared.flat_theta_star_t1_error"))
        );
        assert!(
            finding
                .assumptions
                .assumptions
                .contains_key("regime.linearized_theta_star")
        );
    }
    let boundary = &run.receipt.body.findings["flat_tangent_at_cut"];
    assert!(q_from_str(&boundary.measures["chi2"].as_interval().unwrap().lo).unwrap() <= q_int(9));
    assert!(q_from_str(&boundary.measures["chi2"].as_interval().unwrap().hi).unwrap() > q_int(9));
}

#[test]
fn wide_cpl_domain_checks_the_continuous_history() {
    let source = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(
        source.path(),
        r#"
import std.cosmology.cpl

claim nonnegative_vacuum: forall om in [0.006, 1], cpl_late_e2_floor(0, om, 1, -1) > 0
  expect conditional_result
  by interval_enclosure

claim physical_negative_vacuum: forall om in [1.1, 1.2], cpl_late_e2_floor(0, om, 0.5, -1) > 0.7
  expect conditional_result
  by interval_enclosure

claim quadrature_inside_physical_domain: gl8_cpl_chi_late(2.33, 1.2, 0.5, -1) > 0
  expect conditional_result
  by interval_enclosure

claim age_inside_physical_domain: gl8_cpl_age(50 km/s/Mpc, 1.2, 0.5, -1) > 0 Gyr
  expect conditional_result
  by interval_enclosure

claim early_distance_inside_physical_domain: cpl_dm_early(1090, 0.142, flrw_light(3.046), 0.31, 0.5, -1) > 0 Mpc
  expect conditional_result
  by interval_enclosure

-- Wide-prior point whose positive radiation floor is needed to certify it.
def wide_baryons = 0.022
def wide_bc = 0.676993
def wide_light = flrw_light(3.044)
def wide_vacuum = flrw_vacuum(0.5, wide_bc, wide_light, 0)
def wide_star = camb_star(wide_baryons, wide_bc)

claim wide_early_floor: 0.00001797 < cpl_early_e2_floor(1 / (1 + wide_star), wide_bc, wide_light, wide_vacuum, 0.5, -1) < 0.00001798
  expect conditional_result
  by interval_enclosure

claim wide_early_distance: cpl_dm_early(wide_star, wide_bc, wide_light, wide_vacuum, 0.5, -1) > 0 Mpc
  expect conditional_result
  by interval_enclosure

def wide_matter = (0.8 + flrw_massive_nu(1)) / 0.25^2
claim published_wide_corner: cpl_e2(0.51, wide_matter, 0.9, -1) > 0
  expect conflict certified_enclosure
  by interval_enclosure

-- E^2 turns negative at z = 1, even though it is positive at all eight nodes.
def narrow_matter = 2.711
claim narrow_unphysical_history: cpl_e2(1, narrow_matter, 0.5, -1) > 0
  expect conflict certified_enclosure
  by interval_enclosure

claim nodes_on_either_side_of_gap: forall r in gauss_legendre_8, cpl_e2(2.33 * (1 + r["node"]) / 2, narrow_matter, 0.5, -1) > 0
  expect conditional_result
  by interval_enclosure

role test.distance
role test.integrated_distance
role test.rate
role test.age: Gyr
role test.early_distance: Mpc

measurement distance: test.distance = 1 +- 1
measurement integrated_distance: test.integrated_distance = 1 +- 1
measurement rate: test.rate = 1 +- 1
measurement age: test.age = 10 +- 1 Gyr
measurement early_distance: test.early_distance = 14000 +- 100 Mpc

theory narrow_gap {
  predict test.distance = gl8_cpl_chi_late(2.33, narrow_matter, 0.5, -1)
  predict test.integrated_distance = cpl_chi(2.33, narrow_matter, 0.5, -1)
  predict test.rate = obs_cpl_e(2.33, narrow_matter, 0.5, -1)
  predict test.age = gl8_cpl_age(50 km/s/Mpc, narrow_matter, 0.5, -1)
  predict test.early_distance = cpl_dm_early(1090, 0.8, flrw_light(3.046), flrw_vacuum(0.25, 0.8, flrw_light(3.046), 0), 0.9, -1)
}

compare skipped_gap_in_gl8: distance ~ narrow_gap
  accept chi2 <= 100
  expect blocked domain_violation
  by bounded_gaussian

compare gap_in_integral: integrated_distance ~ narrow_gap
  accept chi2 <= 100
  expect blocked domain_violation
  by bounded_gaussian

compare rate_after_gap: rate ~ narrow_gap
  accept chi2 <= 100
  expect blocked domain_violation
  by bounded_gaussian

compare age_across_gap: age ~ narrow_gap
  accept chi2 <= 100
  expect blocked domain_violation
  by bounded_gaussian

compare early_distance_across_gap: early_distance ~ narrow_gap
  accept chi2 <= 100
  expect blocked domain_violation
  by bounded_gaussian
"#,
    )
    .unwrap();
    let run = run_check(
        source.path(),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap();
    assert_eq!(run.receipt.body.expectations.len(), 15);
    for (name, passed) in &run.receipt.body.expectations {
        assert!(*passed, "{name}: {:?}", run.receipt.body.findings[name]);
    }
    for name in [
        "skipped_gap_in_gl8",
        "gap_in_integral",
        "rate_after_gap",
        "age_across_gap",
        "early_distance_across_gap",
    ] {
        let finding = &run.receipt.body.findings[name];
        assert!(matches!(finding.execution, ExecutionState::NotRun));
        assert!(
            matches!(&finding.disposition, Disposition::Blocked { reason: RefusalReason::DomainViolation, detail, .. } if detail.contains("division by zero")),
            "{finding:?}"
        );
        assert!(finding.measures.is_empty());
    }
}
