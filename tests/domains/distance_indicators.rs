use plumb::check::Report;
use plumb::domain::{Disposition, Outcome, RefusalReason, parse_json_strict};
use plumb::runner::{RunOptions, run_check};
use plumb::syntax::ir::TableArtifact;
use sha2::{Digest, Sha256};
use std::fmt::Write;
use std::path::Path;

fn check_example(name: &str) -> Report {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/astronomy")
        .join(format!("{name}.plumb"));
    let report = run_check(&path, RunOptions::default()).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(!report.expectations.is_empty());
    for (name, passed) in &report.expectations {
        assert!(*passed, "{name}: {:?}", report.findings[name]);
    }
    report
}

fn source_rows(raw: &str, columns: &[&str], count: usize, expected_digest: &str) -> TableArtifact {
    let table: TableArtifact = parse_json_strict(raw.as_bytes(), "source table").unwrap();
    assert_eq!(table.columns, columns);
    assert_eq!(table.rows.len(), count);
    let mut canonical = String::new();
    for row in &table.rows {
        assert_eq!(row.values.len(), columns.len());
        canonical.push_str(&row.label);
        for col in columns {
            write!(canonical, " {}", row.values[*col]).unwrap();
        }
        canonical.push('\n');
    }
    assert_eq!(
        format!("{:x}", Sha256::digest(canonical)),
        expected_digest,
        "{} differs from the source row order or numeric cells",
        table.id
    );
    table
}

#[test]
fn type_ii_plateau_catalogue_and_distance_bridges() {
    // Canonical decimal transcription of the three projections of Table 1.
    source_rows(
        include_str!("../../std/data/sn_type_ii_hamuy_pinto_plateau.table.json"),
        &[
            "A_gal_V",
            "A_host_V",
            "V",
            "sigma_V",
            "v_FeII",
            "sigma_v_FeII",
        ],
        17,
        "7556f9aab43827d6de83453eed27661c4b49020798ba5a1148487a42894b62bf",
    );
    source_rows(
        include_str!("../../std/data/sn_type_ii_hamuy_pinto_cmb.table.json"),
        &["cz_CMB"],
        16,
        "0a45418a232fbb9d7b0bfbcc66b811b0d06911330b45cb8874fcbab2a3af2ad4",
    );
    source_rows(
        include_str!("../../std/data/sn_type_ii_hamuy_pinto_i_band.table.json"),
        &["I", "sigma_I"],
        15,
        "3fc63340b4bf4f8266a3330d9fb1e73b6925cf1c7bb8600f10604538b01a8034",
    );

    let report = check_example("sn_type_ii");
    assert_eq!(report.findings["epm_agrees"].measures["chi2"], "0");
    assert_eq!(
        report.findings["epm_wrong_dilution"].measures["chi2"],
        "100"
    );
    assert!(matches!(
        &report.findings["scm_needs_hbeta"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "calibration.type_ii_scm_velocity"
    ));
}

#[test]
fn grb_catalogues_keep_the_published_event_overlap() {
    let platinum = source_rows(
        include_str!("../../std/data/grb_platinum.table.json"),
        &[
            "z",
            "logT",
            "logT_err_minus",
            "logT_err_plus",
            "logFX",
            "logFX_err_minus",
            "logFX_err_plus",
            "beta_x",
            "Fpeak",
            "Fpeak_err",
        ],
        50,
        "d657e403df5b3a62c050cd50377b272cfeb02a3a6db4fd29ef5862d76e5be3ec",
    );
    let a118 = source_rows(
        include_str!("../../std/data/grb_a118.table.json"),
        &["z", "Ep", "Ep_err", "Sbolo", "Sbolo_err"],
        118,
        "bf917beeaf20af049fbd6ef4820e5b0fb3bcbc79619565efe5c8a18e71792be0",
    );
    let overlap: Vec<_> = platinum
        .rows
        .iter()
        .filter(|p| {
            a118.rows.iter().any(|a| {
                a.label == p.label
                    || (matches!(
                        p.label.as_str(),
                        "grb_090418a"
                            | "grb_110213a"
                            | "grb_110818a"
                            | "grb_111008a"
                            | "grb_120922a"
                            | "grb_121128a"
                    ) && p.label.strip_suffix('a') == Some(a.label.as_str()))
            })
        })
        .map(|row| row.label.as_str())
        .collect();
    assert_eq!(
        overlap,
        [
            "grb_060418",
            "grb_080721",
            "grb_081008",
            "grb_090418a",
            "grb_091020",
            "grb_091029",
            "grb_110213a",
            "grb_110818a",
            "grb_111008a",
            "grb_120811c",
            "grb_120922a",
            "grb_121128a",
            "grb_131030a",
            "grb_131105a",
            "grb_140206a",
            "grb_150314a",
            "grb_150403a",
        ]
    );
    let report = check_example("grb_amati");
    let joint = &report.findings["joint_shared_bursts"];
    assert_eq!(joint.measures["overlap.class"], "SharedLineage");
    assert_eq!(joint.measures["overlap.count"], "17");
    assert!(matches!(
        joint.disposition,
        Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence,
            ..
        }
    ));
}

#[test]
fn quasar_fluxes_require_scatter_selection_calibration_and_evolution() {
    source_rows(
        include_str!("../../std/data/quasar_lusso_fluxes.table.json"),
        &[
            "ra",
            "dec",
            "z",
            "logFUV",
            "logFUV_err",
            "logFX",
            "logFX_err",
            "group",
        ],
        2421,
        "1da334078a6fb06fc81a310462298ce116dc7eb485ec958988c13df5c65382a7",
    );
    let report = check_example("quasar_uv_xray");
    for (comparison, premise) in [
        ("missing_scatter_model", "stat.quasar_intrinsic_dispersion"),
        (
            "missing_absolute_calibration",
            "calibration.quasar_intercept",
        ),
        ("missing_evolution_model", "stat.quasar_redshift_evolution"),
        (
            "missing_flux_selection",
            "calibration.quasar_flux_selection",
        ),
    ] {
        assert!(matches!(
            &report.findings[comparison].disposition,
            Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning,
                blocked_by: Some(missing),
                ..
            } if missing == premise
        ));
    }
}

#[test]
fn frb_data_and_hubble_interval_use_the_published_conditioning() {
    source_rows(
        include_str!("../../std/data/frb_macquart_askap.table.json"),
        &["DM", "DM_err", "z"],
        6,
        "5d629d806e9dae9c7855f11120f648d0b6d6e8f19f06f8c6c081e439300934d9",
    );
    source_rows(
        include_str!("../../std/data/frb_james_ics.table.json"),
        &["DM", "DM_ISM", "frequency", "SNR", "survey_band"],
        22,
        "1eb7e0de08d6c20748d5387a740c4ccd990c85aa71b01f970dea5fc199fc0ed1",
    );
    source_rows(
        include_str!("../../std/data/frb_james_ics_redshifts.table.json"),
        &["z", "host_probability"],
        16,
        "a301c9394d5641f8afeeb78554dab8057e00d86f388bb0a9f9c02aa61a671c6b",
    );
    source_rows(
        include_str!("../../std/data/frb_james_high_ism.table.json"),
        &["DM", "DM_ISM", "SNR", "survey"],
        10,
        "ee740dd50e4148824981ab73fd4cc8c0b1a098d6a7d0a4e8eb406d365f58d8b6",
    );
    let report = check_example("frb_dm_z");
    let inside = &report.findings["inside_james_95_percent"];
    assert_eq!(inside.measures["interval"].as_interval().unwrap().lo, "60");
    assert_eq!(inside.measures["interval"].as_interval().unwrap().hi, "102");
    assert!(
        inside
            .assumptions
            .contains("calibration.frb_detection_selection")
    );
    assert_eq!(report.findings["anchored_mean"].measures["chi2"], "0");
    assert!(matches!(
        report.findings["mean_alone_cannot_measure_h0"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::MissingBridge,
            ..
        }
    ));
}

#[test]
fn magnetar_model_reaches_the_inserra_band_and_needs_a_photosphere() {
    source_rows(
        include_str!("../../std/data/slsne_inserra_400.table.json"),
        &[
            "z",
            "subtype",
            "M400_peak",
            "M400_peak_err",
            "delta_M400_30",
            "delta_M400_30_err",
        ],
        20,
        "d060701a7a3b58f303ed99c142d3bb84d4360888d8cbc29b7e9611e3c77fa08e",
    );
    let report = check_example("slsn_magnetar");
    let matched = &report.findings["compatible_with_inserra_line"];
    assert!(matched.assumptions.contains("regime.slsn_blackbody_400"));
    assert!(matched.assumptions.contains("regime.slsn_unimodal_peak"));
    assert!(matched.assumptions.contains("numeric.slsn_peak_phase"));
    assert!(matched.assumptions.contains("ontology.slsn_distance_scale"));
    assert!(matches!(
        matched.disposition,
        Disposition::Evaluated {
            outcome: Outcome::Compared { .. }
        }
    ));
    assert!(matches!(
        report.findings["faint_at_matched_decline"].disposition,
        Disposition::Evaluated {
            outcome: Outcome::Conflict { .. }
        }
    ));
    assert!(matches!(
        report.findings["weak_field_peak_unlocated"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::DomainViolation,
            ..
        }
    ));
    assert!(matches!(
        report.findings["spin_does_not_predict_photometry"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::MissingBridge,
            ..
        }
    ));
    let injected = &report.findings["injected_phase_still_bright"];
    assert!(injected.assumptions.contains("numeric.slsn_peak_phase"));
    assert!(
        !injected
            .bridge_id
            .as_deref()
            .is_some_and(|bridge| bridge.contains("peak_phase"))
    );
    assert!(matches!(
        injected.disposition,
        Disposition::Evaluated {
            outcome: Outcome::Conflict { .. }
        }
    ));
    assert!(matches!(
        report.findings["injected_phase_still_unlocated"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::DomainViolation,
            ..
        }
    ));
}
