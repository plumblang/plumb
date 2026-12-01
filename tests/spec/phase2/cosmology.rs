use crate::support::edit::replace_in;
use crate::support::fixtures::{
    json, matrix, render, set_matrix_entry, set_table_value, sha256_hex, swap_axis_items,
    swap_matrix_axes, swap_table_rows, table_column, with_axis_sha,
};
use crate::support::generator::{Gen, seeds};
use crate::support::oracle::{ldlt_chi2, shared_mean_chi2};
use crate::support::{Case, Interval, Rat, rat};
use plumb::domain::{ConflictKind, RefusalReason};

const DESI: &str = "cosmology/desi_bao.plumb";
const JOINT: &str = "cosmology/joint_mean.plumb";
const TEMPLATE: &str = "desi_vs_synthetic_template";
const LYA: (usize, usize) = (11, 12);

fn desi_chi2(
    table: &serde_json::Value,
    template: &serde_json::Value,
    cov: &serde_json::Value,
) -> Rat {
    let r: Vec<Rat> = table_column(table, "value")
        .into_iter()
        .zip(table_column(template, "value"))
        .map(|(d, p)| d - p)
        .collect();
    ldlt_chi2(&matrix(cov), &r).expect("HARNESS: oracle covariance is not SPD")
}

fn baseline() -> (
    serde_json::Value,
    serde_json::Value,
    serde_json::Value,
    serde_json::Value,
) {
    (
        json("desi_bao.axes.json"),
        json("desi_bao.table.json"),
        json("desi_bao.template.json"),
        json("desi_bao.cov.json"),
    )
}

#[test]
fn free_ruler_scaling_is_exact() {
    let base = Case::example(DESI);
    let ok = base.check();
    ok.assert_class("free_ruler_scaling", "conditional_result");
    // The claim reads the bridge, so it carries the theory's grants and the bridge's own.
    ok.assert_assumptions(
        "free_ruler_scaling",
        &[
            "calibration.supplied_ruler",
            "regime.flat_flrw_background",
            "regime.template_near_fiducial",
        ],
    );

    // The extra factor is dimensionless, so the edit is well typed and only the invariance can fail.
    let broken = base.edit(replace_in(
        "flat_flrw_free_ruler",
        "c * I_flat(z, Omega_m) / (H0 * r_d)",
        "c * I_flat(z, Omega_m) / (H0 * r_d) * (r_d / (1 Mpc))",
    ));
    let bad = broken.check();
    bad.assert_no_errors();
    bad.assert_conflict("free_ruler_scaling", ConflictKind::ExactWitness);
}

#[test]
fn cdm_conditioning_gates_the_comparison() {
    let checked = Case::example(DESI).check();
    checked.assert_blocked_by(
        "desi_without_cdm",
        RefusalReason::IncompatibleConditioning,
        "ontology.cold_dark_matter",
    );
    checked.assert_class("desi_with_cdm", "compared");
    checked.assert_encloses("desi_with_cdm", "chi2", lcdm_chi2_at_0_2975(), micro());
    checked.assert_assumptions(
        "desi_with_cdm",
        &[
            "calibration.supplied_ruler",
            "ontology.cold_dark_matter",
            "regime.flat_flrw_background",
            "regime.template_near_fiducial",
            "stat.gaussian_compressed",
        ],
    );

    let shifted = Case::example(DESI)
        .edit(replace_in(
            "desi_with_cdm",
            "Omega_m = 0.2975",
            "Omega_m = 0.3100",
        ))
        .check();
    shifted.assert_conflict("desi_with_cdm", ConflictKind::DeclaredBudgetExceeded);
    shifted.assert_encloses("desi_with_cdm", "chi2", lcdm_chi2_at_0_3100(), micro());
}

fn micro() -> Rat {
    Rat::dec("1e-6")
}

// Reference chi2 of `desi_with_cdm` (H0 = 69.03 km/s/Mpc, r_d = 147.09 Mpc, c = 299792.458 km/s) from a
// Simpson rule for I_flat (4000 and 8000 panels agree to 1e-13) and an exact solve at 50 digits: 11.22905880754... at Omega_m = 0.2975
// and 24.89235220698... at Omega_m = 0.3100.
fn lcdm_chi2_at_0_2975() -> Interval {
    Interval::new(Rat::dec("11.229058807"), Rat::dec("11.229058808"))
}

fn lcdm_chi2_at_0_3100() -> Interval {
    Interval::new(Rat::dec("24.892352206"), Rat::dec("24.892352208"))
}

#[test]
fn template_chi2_equals_the_ldlt_oracle() {
    let (_, table, template, cov) = baseline();
    let checked = Case::example(DESI).check();
    checked.assert_class(TEMPLATE, "compared");
    checked.assert_measure(TEMPLATE, "chi2", desi_chi2(&table, &template, &cov));
    checked.assert_measure(TEMPLATE, "chi2", rat(3229, 2100));
}

#[test]
fn changing_one_value_moves_chi2_to_the_oracle() {
    let (_, table, template, cov) = baseline();
    let edited = set_table_value(&table, 0, "value", "8.300");
    let expected = desi_chi2(&edited, &template, &cov);
    assert!(
        expected != rat(3229, 2100),
        "HARNESS: the edit must move the oracle chi2"
    );
    let checked = Case::example(DESI)
        .with_artifact("desi_values", render(&edited))
        .check();
    checked.assert_measure(TEMPLATE, "chi2", expected);
}

#[test]
fn swapping_table_rows_alone_is_an_axis_mismatch() {
    let (_, table, _, _) = baseline();
    let swapped = swap_table_rows(&table, LYA.0, LYA.1);
    let checked = Case::example(DESI)
        .with_artifact("desi_values", render(&swapped))
        .check();
    checked.assert_blocked(TEMPLATE, RefusalReason::AxisMismatch);
    checked.assert_class("free_ruler_scaling", "conditional_result");
}

#[test]
fn consistent_permutation_leaves_chi2_unchanged() {
    let (axes, table, template, cov) = baseline();
    let axes_p = swap_axis_items(&axes, LYA.0, LYA.1);
    let ax = sha256_hex(&render(&axes_p));
    let table_p = with_axis_sha(&swap_table_rows(&table, LYA.0, LYA.1), &ax);
    let template_p = with_axis_sha(&swap_table_rows(&template, LYA.0, LYA.1), &ax);
    let cov_p = with_axis_sha(&swap_matrix_axes(&cov, LYA.0, LYA.1), &ax);
    assert!(
        desi_chi2(&table_p, &template_p, &cov_p) == rat(3229, 2100),
        "HARNESS: oracle is not permutation invariant"
    );
    let checked = Case::example(DESI)
        .with_artifact("desi_axes", render(&axes_p))
        .with_artifact("desi_values", render(&table_p))
        .with_artifact("desi_lcdm_template", render(&template_p))
        .with_artifact("desi_cov", render(&cov_p))
        .check();
    checked.assert_class(TEMPLATE, "compared");
    checked.assert_measure(TEMPLATE, "chi2", rat(3229, 2100));
}

#[test]
fn non_positive_definite_covariance_is_refused() {
    let (_, _, _, cov) = baseline();
    // Row 2 of the LRG1 block: rho = -1 makes the 2x2 block singular.
    let singular = set_matrix_entry(&cov, 1, 2, "-0.064");
    assert!(
        ldlt_chi2(&matrix(&singular), &[Rat::ZERO; 13]).is_none(),
        "HARNESS: matrix is still SPD"
    );
    Case::example(DESI)
        .with_artifact("desi_cov", render(&singular))
        .check()
        .assert_blocked(TEMPLATE, RefusalReason::NonPositiveDefiniteCovariance);
    let indefinite = set_matrix_entry(&cov, 0, 0, "-0.0064");
    Case::example(DESI)
        .with_artifact("desi_cov", render(&indefinite))
        .check()
        .assert_blocked(TEMPLATE, RefusalReason::NonPositiveDefiniteCovariance);
}

#[test]
fn absent_covariance_is_a_missing_asset() {
    let checked = Case::example(DESI).without_bytes("desi_cov").check();
    checked.assert_blocked(TEMPLATE, RefusalReason::MissingAsset);
    checked.assert_blocked("desi_with_cdm", RefusalReason::MissingAsset);
    checked.assert_class("free_ruler_scaling", "conditional_result");
}

#[test]
fn joint_mean_chi2_is_two_hundred() {
    let sigma = rat(1, 10);
    let checked = Case::example(JOINT).check();
    checked.assert_class("anchor_1_alone", "compared");
    checked.assert_measure("anchor_1_alone", "chi2", Rat::ZERO);
    checked.assert_class("anchor_2_alone", "compared");
    checked.assert_measure("anchor_2_alone", "chi2", Rat::ZERO);
    checked.assert_conflict("joint_anchors", ConflictKind::DeclaredBudgetExceeded);
    checked.assert_measure(
        "joint_anchors",
        "chi2",
        shared_mean_chi2(&[Rat::ZERO, Rat::int(2)], sigma, Rat::ONE),
    );
    checked.assert_measure("joint_anchors", "chi2", Rat::int(200));
    checked.assert_assumptions(
        "joint_anchors",
        &[
            "joint_anchors::fixed.theta",
            "stat.independent_gaussian_anchors",
        ],
    );
}

#[test]
fn joint_mean_family_matches_the_oracle() {
    for seed in seeds() {
        let mut g = Gen::new(seed);
        let (y1, y2, theta) = (g.rat(40, 8), g.rat(40, 8), g.rat(40, 8));
        let sigma = rat(g.int(1, 9), 10);
        let case = [
            ("anchor_1", "= 0 +-", format!("= {y1} +-")),
            ("anchor_2", "= 2 +-", format!("= {y2} +-")),
            ("anchor_1", "+- 1 / 10", format!("+- {sigma}")),
            ("anchor_2", "+- 1 / 10", format!("+- {sigma}")),
            ("joint_anchors", "theta = 1", format!("theta = {theta}")),
        ]
        .into_iter()
        .filter(|(_, from, to)| from != to)
        .fold(Case::example(JOINT), |case, (item, from, to)| {
            case.edit(replace_in(item, from, &to))
        });
        let expected = shared_mean_chi2(&[y1, y2], sigma, theta);
        let checked = case.check();
        checked.assert_measure("joint_anchors", "chi2", expected);
        checked.assert_class(
            "joint_anchors",
            if expected <= Rat::int(9) {
                "compared"
            } else {
                "conflict"
            },
        );
    }
}
