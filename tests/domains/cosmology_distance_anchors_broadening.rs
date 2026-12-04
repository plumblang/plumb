use std::path::Path;

use plumb::check::Report;
use plumb::domain::{ConflictKind, Disposition, Outcome, RefusalReason};
use plumb::evidence::sha256_hex;
use plumb::runner::run_check_with_std;

fn check_example(example: &str) -> Report {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let target = root.join("examples").join(example);
    let report = run_check_with_std(&target, None, None)
        .unwrap_or_else(|err| panic!("{example}: {err:?}"))
        .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(
        report.expectations.values().all(|passed| *passed),
        "{:?}",
        report.expectations
    );
    report
}

fn assert_blocked(report: &Report, finding: &str, expected: RefusalReason) {
    let disposition = &report.findings[finding].disposition;
    assert!(
        matches!(disposition, Disposition::Blocked { reason, .. } if *reason == expected),
        "{finding}: {disposition:?}"
    );
}

#[test]
fn megamaser_flow_and_ladder_anchor() {
    let report = check_example("astronomy/megamaser_2020.plumb");
    assert_eq!(
        report.findings["flow_subset_with_ladder_anchor"]
            .disposition
            .class_key(),
        "compared"
    );
    assert_eq!(
        report.findings["offset_flow_is_inconsistent"]
            .disposition
            .class_key(),
        "conflict"
    );
    assert_blocked(
        &report,
        "six_disks_reuse_ladder_anchor",
        RefusalReason::UnknownDatasetDependence,
    );
    let overlap = "h0dn_reuses_flow_maser_velocities";
    assert_blocked(&report, overlap, RefusalReason::UnknownDatasetDependence);
    assert_eq!(
        report.findings[overlap].measures["overlap.class"],
        "SharedLineage"
    );
    assert!(
        report.findings[overlap].measures["overlap.first"].contains("benchmark.mcp2020_ugc3789")
    );
}

#[test]
fn gw170817_joint_response_and_distance_roles() {
    let report = check_example("astronomy/gw170817_joint.plumb");
    assert_eq!(
        report.findings["strain_rule_matches_reference"]
            .disposition
            .class_key(),
        "compared"
    );
    assert_eq!(
        report.findings["strain_rule_conflicts_with_reference"]
            .disposition
            .class_key(),
        "conflict"
    );
    for finding in [
        "strain_rule_refuses_face_off",
        "strain_rule_refuses_below_grid",
    ] {
        assert_blocked(&report, finding, RefusalReason::DomainViolation);
    }
    for (finding, definition) in [
        (
            "strain_likelihood_refuses_below_kde_cutoff",
            "gw170817_strain_likelihood",
        ),
        (
            "strain_rule_refuses_below_kde_cutoff",
            "gw170817_strain_likelihood",
        ),
        (
            "centroid_displacement_refuses_zero_distance",
            "gw170817_predicted_displacement",
        ),
        (
            "centroid_displacement_refuses_jet_edge",
            "gw170817_predicted_displacement",
        ),
    ] {
        let disposition = &report.findings[finding].disposition;
        assert!(
            matches!(disposition, Disposition::Blocked { reason: RefusalReason::DomainViolation, detail, .. }
                if detail.contains("domain guard") && detail.contains(definition)),
            "{finding}: {disposition:?}"
        );
    }
    for finding in [
        "strain_response_matches_full_grid",
        "centroid_likelihood_has_a_tail",
        "increasing_em_distance_reduces_centroid_shift",
        "centroid_displacement_matches_narrow_jet_response",
    ] {
        assert_eq!(
            report.findings[finding].disposition.class_key(),
            "conditional_result"
        );
    }
    let angle = &report.findings["jet_angle_outside_published_interval"].disposition;
    assert!(
        matches!(
            angle,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::DeclaredBudgetExceeded,
                    ..
                },
            }
        ),
        "{angle:?}"
    );
    assert_blocked(
        &report,
        "photon_distance_cannot_replace_gw_distance",
        RefusalReason::IncompatibleConditioning,
    );
    assert_blocked(
        &report,
        "both_reductions_reuse_the_same_strain",
        RefusalReason::UnknownDatasetDependence,
    );
    assert_blocked(
        &report,
        "angle_and_centroid_reuse_vlbi",
        RefusalReason::UnknownDatasetDependence,
    );
}

#[test]
fn dark_siren_population_and_catalogue_conditioning() {
    let report = check_example("astronomy/dark_sirens.plumb");
    assert_eq!(
        report.findings["dark_sirens_allow_trial_hubble"]
            .disposition
            .class_key(),
        "compared"
    );
    assert_eq!(
        report.findings["dark_sirens_disfavor_large_hubble"]
            .disposition
            .class_key(),
        "conflict"
    );
    assert_blocked(
        &report,
        "changed_gw_propagation_needs_new_selection",
        RefusalReason::IncompatibleConditioning,
    );
    for (finding, lineage) in [
        (
            "bright_siren_result_reuses_gw170817",
            "benchmark.gw170817_ligo_virgo_strain",
        ),
        (
            "des_y6_3x2pt_reuses_gold",
            "benchmark.des_y6_gold_galaxy_catalog",
        ),
    ] {
        assert_blocked(&report, finding, RefusalReason::UnknownDatasetDependence);
        assert_eq!(
            report.findings[finding].measures["overlap.class"],
            "SharedLineage"
        );
        assert!(report.findings[finding].measures["overlap.first"].contains(lineage));
    }
}

#[test]
fn tdcosmo_population_sheet_and_external_data_overlap() {
    let report = check_example("cosmology/tdcosmo_2025.plumb");
    for finding in [
        "pg1115_delay_support",
        "wfi2033_delay_support",
        "slacs_kinematics_reference_profile",
        "slacs_population_summary_support",
    ] {
        assert_eq!(report.findings[finding].disposition.class_key(), "compared");
    }
    for finding in [
        "lower_lambda_moves_wfi2033_outside",
        "slacs_kinematics_lower_sheet",
    ] {
        assert_eq!(report.findings[finding].disposition.class_key(), "conflict");
    }
    let slacs_vrms = format!(
        "{}#vrms",
        sha256_hex(include_bytes!(
            "../../std/data/tdcosmo_slacs_j0029.table.json"
        ))
    );
    let desi_value = format!(
        "{}#value",
        sha256_hex(include_bytes!("../../std/data/desi_dr2_bao.table.json"))
    );
    for (finding, class, identity) in [
        ("no_reused_slacs_ifu", "Duplicate", slacs_vrms.as_str()),
        (
            "pantheon_fit_reuses_pantheon_plus_sne",
            "SharedLineage",
            "benchmark.pantheon_plus_magnitude_covariance",
        ),
        (
            "pantheon_fit_reuses_dovekie_sne",
            "SharedLineage",
            "benchmark.sn2001ah_event",
        ),
        (
            "pantheon_fit_reuses_shoes_sne",
            "SharedLineage",
            "benchmark.sn2001ah_event",
        ),
        (
            "des_fit_reuses_dovekie_sne",
            "SharedLineage",
            "benchmark.des_cid1248677",
        ),
        (
            "des_fit_reuses_pantheon_plus_sne",
            "SharedLineage",
            "benchmark.sn2006ob_event",
        ),
        ("desi_fit_reuses_desi_dr2", "Duplicate", desi_value.as_str()),
    ] {
        assert_blocked(&report, finding, RefusalReason::UnknownDatasetDependence);
        let measures = &report.findings[finding].measures;
        assert_eq!(measures["overlap.class"], class, "{finding}");
        assert!(
            measures["overlap.first"]
                .split(", ")
                .any(|matched| matched == identity),
            "{finding}: expected {identity}, got {}",
            measures["overlap.first"]
        );
    }
}
