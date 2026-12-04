use num_rational::BigRational;
use plumb::check::Report;
use plumb::domain::{Disposition, RefusalReason, parse_json_strict};
use plumb::runner::run_check_with_std;
use plumb::syntax::ir::TableArtifact;
use std::path::Path;

fn check_example(name: &str) -> Report {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = root
        .join("examples/astronomy")
        .join(format!("{name}.plumb"));
    let report = run_check_with_std(&path, None, None).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(!report.expectations.is_empty());
    for (finding, passed) in &report.expectations {
        assert!(*passed, "{finding}: {:?}", report.findings[finding]);
    }
    report
}

#[test]
fn tripp_and_dust_marginals_keep_their_joint_fit_lineage() {
    let report = check_example("sn_tripp_standardization");
    assert_eq!(report.findings["des_alpha"].measures["chi2"], "1");
    assert_eq!(report.findings["des_alpha_shifted"].measures["chi2"], "81");
    for finding in [
        "des_same_fit",
        "jla_same_fit",
        "dust_same_fit",
        "des_and_jla_share_events",
        "des_and_bs21_share_inputs",
        "des_and_dovekie_share_events",
        "des_and_pantheon_plus_share_events",
        "bs21_and_jla_share_inputs",
        "bs21_and_pantheon_plus_share_inputs",
    ] {
        assert!(matches!(
            report.findings[finding].disposition,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                ..
            }
        ));
    }
}

#[test]
fn host_mass_does_not_supply_a_progenitor_age_bridge() {
    let report = check_example("sn_host_environment");
    for finding in [
        "des_nominal_and_g10_share_events",
        "des_nominal_and_bs21_share_events",
        "des_g10_and_bs21_share_events",
    ] {
        assert!(matches!(
            report.findings[finding].disposition,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                ..
            }
        ));
    }
    assert_eq!(
        report.findings["conditional_age_mixture"].measures["chi2"],
        "0"
    );
    assert!(matches!(
        &report.findings["age_needs_population_mapping"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "ontology.local_ssfr_age_response"
    ));
    assert!(matches!(
        report.findings["mass_does_not_predict_local_ssfr"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::MissingBridge,
            ..
        }
    ));
}

#[test]
fn drift_responses_cancel_or_add_before_scoring() {
    let report = check_example("sn_drift_and_scaling");
    assert_eq!(
        report.findings["common_drift_cancels"].measures["chi2"],
        "0"
    );
    let doubled = &report.findings["opposite_drift_adds"].measures;
    assert_eq!(doubled["chi2.lo"], "0");
    assert_eq!(doubled["chi2.hi"], "16");
    let conflict = &report.findings["drift_cannot_rescue_shift"].measures;
    assert_eq!(conflict["chi2.lo"], "16");
    assert_eq!(conflict["chi2.hi"], "144");
    for finding in [
        "flow_with_different_deceleration",
        "drift_outside_reference_span",
    ] {
        assert!(matches!(
            report.findings[finding].disposition,
            Disposition::Blocked {
                reason: RefusalReason::DomainViolation,
                ..
            }
        ));
    }
}

#[test]
fn rates_respect_asymmetric_selection_noise_and_formed_mass() {
    let report = check_example("sn_ia_rates_dtd");
    let ptf_pass = &report.findings["ptf_combined_covers_2p200"];
    assert_eq!(ptf_pass.disposition.class_key(), "compared");
    assert_eq!(ptf_pass.measures["predicted"], "11/500000");
    assert_eq!(ptf_pass.measures["interval.lower"], "39/2000000");
    assert_eq!(ptf_pass.measures["interval.upper"], "61/2000000");
    assert_eq!(
        report.findings["ptf_combined_outside_lower_tail"]
            .disposition
            .class_key(),
        "conflict"
    );
    assert_eq!(
        report.findings["dilday_systematic_can_move_count_tail"]
            .disposition
            .class_key(),
        "systematics_limited"
    );
    let convolution = &report.findings["sfh_convolution_matches_row"];
    assert_eq!(convolution.disposition.class_key(), "compared");
    // Direct Simpson integration in log delay gives 2.81969087299e-5.
    let prediction_lo: BigRational = convolution.measures["predicted.lo"].parse().unwrap();
    let prediction_hi: BigRational = convolution.measures["predicted.hi"].parse().unwrap();
    assert!(BigRational::new(281.into(), 10_000_000.into()) <= prediction_lo);
    assert!(prediction_hi <= BigRational::new(283.into(), 10_000_000.into()));
    assert!(matches!(
        &report.findings["incompatible_formed_mass"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "ontology.maoz_graur_kroupa_formed_mass"
    ));
}

#[test]
fn maoz_graur_table2_matches_the_printed_rows() {
    // arXiv:1703.04540v5, p. 5. Delay/−/+ in Gyr, DTD/stat−/stat+/sys−/sys+
    // in 10^-14 yr^-1 Msun^-1, then whether a systematic was reported.
    let expected = [
        (
            "maoz2011_t021",
            ["0.21", "0.17", "0.21", "136", "56", "110", "0", "0", "0"],
        ),
        (
            "maoz2012_t021",
            ["0.21", "0.17", "0.21", "140", "30", "30", "0", "0", "0"],
        ),
        (
            "maoz2011_t14",
            ["1.4", "1.0", "1.0", "55", "28", "40", "0", "0", "0"],
        ),
        (
            "maoz2012_t14",
            ["1.4", "1.0", "1.0", "25", "6", "6", "0", "0", "0"],
        ),
        (
            "maoz2011_t81",
            ["8.1", "5.7", "5.7", "3", "0.6", "1.5", "0", "0", "0"],
        ),
        (
            "maoz2012_t81",
            ["8.1", "5.7", "5.7", "1.8", "0.4", "0.4", "0", "0", "0"],
        ),
        (
            "graur_maoz2013_t81",
            ["8.1", "5.7", "5.7", "4.5", "0.6", "0.6", "0.5", "0.3", "1"],
        ),
        (
            "maoz2010_t31",
            ["3.1", "1.0", "0.9", "20", "15", "18", "0", "0", "0"],
        ),
        (
            "maoz2010_t41",
            ["4.1", "1.4", "0.3", "12", "6", "13", "0", "0", "0"],
        ),
        (
            "maoz2010_t57",
            ["5.7", "1.5", "0.7", "8.0", "6.1", "7.2", "0", "0", "0"],
        ),
        (
            "maoz2010_t66",
            ["6.6", "1.0", "2.3", "9.3", "6.1", "7.2", "0", "0", "0"],
        ),
        (
            "maoz2010_t84",
            ["8.4", "1.1", "0.7", "5.7", "3.7", "8.3", "0", "0", "0"],
        ),
        (
            "maoz2010_t87",
            ["8.7", "0.7", "1.3", "4.5", "1.0", "1.3", "0", "0", "0"],
        ),
        (
            "maoz2010_t95",
            ["9.5", "0.4", "1.0", "5.0", "2.5", "3.4", "0", "0", "0"],
        ),
        (
            "maoz2010_t103",
            ["10.3", "1.0", "0.6", "3.0", "1.1", "1.5", "0", "0", "0"],
        ),
        (
            "maoz2010_t111",
            ["11.1", "0.3", "0.2", "3.3", "1.0", "1.4", "0", "0", "0"],
        ),
    ];
    let columns = [
        "delay_gyr",
        "delay_minus_gyr",
        "delay_plus_gyr",
        "dtd_1e14",
        "stat_minus",
        "stat_plus",
        "sys_minus",
        "sys_plus",
        "sys_reported",
    ];
    let table: TableArtifact = parse_json_strict(
        include_bytes!("../../std/data/maoz_graur_dtd.table.json"),
        "maoz_graur_dtd.table.json",
    )
    .unwrap();
    assert_eq!(table.columns, columns);
    assert_eq!(table.rows.len(), expected.len());
    for (row, (label, cells)) in table.rows.iter().zip(expected) {
        assert_eq!(row.label, label);
        for (column, cell) in columns.into_iter().zip(cells) {
            assert_eq!(row.values[column], cell, "{label}.{column}");
        }
    }
}
