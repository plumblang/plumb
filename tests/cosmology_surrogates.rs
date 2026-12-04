use plumb::domain::ExecutionState;
use plumb::runner::run_check;
use std::fs;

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

claim nodes_on_either_side_of_gap: min(cpl_e2(2.33 * 0.408282678752, narrow_matter, 0.5, -1), cpl_e2(2.33 * 0.591717321248, narrow_matter, 0.5, -1)) > 0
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
  expect unassessed
  by bounded_gaussian

compare gap_in_integral: integrated_distance ~ narrow_gap
  accept chi2 <= 100
  expect unassessed
  by bounded_gaussian

compare rate_after_gap: rate ~ narrow_gap
  accept chi2 <= 100
  expect unassessed
  by bounded_gaussian

compare age_across_gap: age ~ narrow_gap
  accept chi2 <= 100
  expect unassessed
  by bounded_gaussian

compare early_distance_across_gap: early_distance ~ narrow_gap
  accept chi2 <= 100
  expect unassessed
  by bounded_gaussian
"#,
    )
    .unwrap();
    let run = run_check(source.path(), None).unwrap();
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
        assert!(
            matches!(&finding.execution, ExecutionState::Failed { error } if error.contains("outside its domain")),
            "{finding:?}"
        );
        assert!(finding.measures.is_empty());
    }
}
