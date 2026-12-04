use plumb::check::Report;
use plumb::domain::{AuditStatus, ConflictKind, Disposition, Finding, Outcome, RefusalReason};
use plumb::evaluate::num::q_from_str;
use plumb::runner::{run_audit, run_check};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

fn example(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join(relative)
}

fn checked(relative: &str) -> BTreeMap<String, Finding> {
    let report = run_check(&example(relative), None).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(
        report.expectations.values().all(|ok| *ok),
        "{:?}",
        report.expectations
    );
    report.findings
}

fn audited(relative: &str, theory: &str, scope: &str) -> Report {
    let source = fs::read_to_string(example(relative)).unwrap();
    let (candidates, _) = source.split_once("\ncompare ").unwrap();
    let scratch = tempfile::tempdir().unwrap();
    let path = scratch.path().join("candidate.plumb");
    fs::write(&path, candidates).unwrap();
    let report = run_audit(&path, None, None, theory, scope, None)
        .unwrap()
        .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn conflicts(finding: &Finding) {
    assert!(
        matches!(
            finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::DeclaredBudgetExceeded,
                    ..
                }
            }
        ),
        "{:?}",
        finding.disposition
    );
}

fn refused<'a>(finding: &'a Finding, reason: RefusalReason, premise: Option<&str>) -> &'a str {
    match &finding.disposition {
        Disposition::Blocked {
            reason: actual,
            blocked_by,
            detail,
        } => {
            assert_eq!(*actual, reason);
            if let Some(expected) = premise {
                assert_eq!(blocked_by.as_deref(), Some(expected));
            }
            detail
        }
        other => panic!("{} unexpectedly produced {other:?}", finding.obligation_id),
    }
}

fn measure_is(finding: &Finding, key: &str, expected: &str) {
    assert_eq!(
        q_from_str(&finding.measures[key]).unwrap(),
        q_from_str(expected).unwrap(),
        "{}: {key}",
        finding.obligation_id
    );
}

fn measure_encloses(finding: &Finding, key: &str, expected: &str) {
    let lo = q_from_str(&finding.measures[&format!("{key}.lo")]).unwrap();
    let hi = q_from_str(&finding.measures[&format!("{key}.hi")]).unwrap();
    let expected = q_from_str(expected).unwrap();
    assert!(
        lo <= expected && expected <= hi,
        "{}: {key}",
        finding.obligation_id
    );
}

#[test]
fn thermal_candidate_reuses_the_mediator_and_keeps_the_dwarf_velocity_law() {
    let f = checked("astroparticle/dm/thermal_links.plumb");
    for id in [
        "heavy_relic_density",
        "neighboring_lz_endpoint",
        "heavy_xenonnt_recoil",
        "heavy_fermi_dwarfs",
    ] {
        assert_eq!(f[id].disposition.class_key(), "compared");
    }
    measure_is(
        &f["neighboring_lz_endpoint"],
        "limit",
        "3.056000501431157e-47",
    );
    assert_eq!(f["heavy_lz_off_grid"].disposition.class_key(), "unassessed");
    measure_is(&f["heavy_xenonnt_recoil"], "limit", "5.636e-46");
    measure_is(&f["heavy_fermi_dwarfs"], "limit", "1.9317e-25");
    for id in ["heavy_portal_dwarf_rate", "heavy_portal_si_rate"] {
        assert_eq!(f[id].disposition.class_key(), "conditional_result");
    }
    conflicts(&f["light_portal_above_xenonnt"]);
    conflicts(&f["light_portal_above_fermi"]);
    for (id, premise, target) in [
        (
            "p_wave_cannot_use_s_wave_relic_fit",
            "regime.steigman_s_wave_freezeout",
            "freezeout.omega_chi_h2",
        ),
        (
            "p_wave_needs_velocity_weighted_dwarf_likelihood",
            "regime.steady_s_wave_annihilation",
            "annihilation.sigma_v",
        ),
    ] {
        assert!(f[id].assumptions.assumptions.contains_key(premise));
        let detail = refused(&f[id], RefusalReason::MissingBridge, None);
        assert!(detail.contains(target), "{detail}");
    }
}

#[test]
fn lyman_alpha_requires_the_fiducial_igm_and_a_calibrated_mixed_response() {
    let relative = "astroparticle/dm/lya_forest.plumb";
    let f = checked(relative);
    let thermal = &f["thermal_above_endpoint"];
    assert_eq!(thermal.disposition.class_key(), "compared");
    measure_encloses(thermal, "predicted", "143/175");
    measure_is(thermal, "confidence", "0.95");
    conflicts(&f["thermal_below_endpoint"]);
    measure_encloses(&f["thermal_below_endpoint"], "predicted", "1.43");
    refused(
        &f["missing_igm_history"],
        RefusalReason::IncompatibleConditioning,
        Some("regime.irsic_2024_igm_history"),
    );
    refused(
        &f["mixed_without_flux_calibration"],
        RefusalReason::IncompatibleConditioning,
        Some("regime.irsic_calibrated_half_mode_transfer"),
    );
    assert_eq!(
        f["mixed_if_flux_calibrated"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        f["thermal_endpoint_half_mode"].disposition.class_key(),
        "conditional_result"
    );
    let scope = "std.astroparticle.dm.lya_forest.thermal_structure";
    let audit = audited(relative, "warm_thermal_structure", scope);
    let density = &audit.findings[&format!("{scope}::cmb_abundance")];
    let cutoff = &audit.findings[&format!("{scope}::forest_cutoff")];
    assert_eq!(density.disposition.class_key(), "compared");
    assert_eq!(cutoff.disposition.class_key(), "compared");
    measure_is(&f["thermal_abundance"], "chi2", "30172037401/3106406250000");
    measure_encloses(cutoff, "predicted", "143/175");
    let joint = &audit.findings[&format!("{scope}::global_joint")];
    assert_eq!(joint.disposition.class_key(), "conditional_result");
    assert_eq!(
        joint.measures["joint.endpoints"],
        format!("{scope}::forest_cutoff")
    );
    assert!(audit.coverage.joint_excluded.is_empty());
    let lighter = audited(relative, "lower_mass_thermal_structure", scope);
    assert_eq!(
        lighter.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
    assert_eq!(
        lighter.findings[&format!("{scope}::cmb_abundance")]
            .disposition
            .class_key(),
        "compared",
    );
    conflicts(&lighter.findings[&format!("{scope}::forest_cutoff")]);
}

#[test]
fn dwarf_profiles_face_ring_marginals_with_the_published_projection() {
    let f = checked("astroparticle/dm/dwarf_dynamics.plumb");
    for id in ["core_inner_ring", "core_outer_ring"] {
        assert_eq!(f[id].disposition.class_key(), "compared");
        measure_is(&f[id], "n_selected", "1");
        assert!(q_from_str(&f[id].measures["chi2.hi"]).unwrap() < q_from_str("1").unwrap());
    }
    conflicts(&f["dense_cusp_inner_ring"]);
    assert!(
        q_from_str(&f["dense_cusp_inner_ring"].measures["chi2.lo"]).unwrap()
            > q_from_str("170").unwrap()
    );
    refused(
        &f["core_missing_inclination_conditioning"],
        RefusalReason::IncompatibleConditioning,
        Some("calibration.ddo154_tilted_rings"),
    );
}

#[test]
fn lz_absorption_rescales_fraction_but_refuses_shared_exposure_pooling() {
    let relative = "astroparticle/dm/electron_absorption.plumb";
    let f = checked(relative);
    let alp = &f["alp_quarter_density"];
    let hidden = &f["hidden_photon_quarter_density"];
    assert_eq!(alp.disposition.class_key(), "compared");
    assert_eq!(hidden.disposition.class_key(), "compared");
    measure_is(alp, "limit", "1.142e-14");
    measure_is(alp, "predicted", "1e-14");
    measure_is(hidden, "limit", "6.993e-17");
    measure_is(hidden, "predicted", "5e-17");
    conflicts(&f["alp_full_density"]);
    conflicts(&f["hidden_photon_full_density"]);
    refused(
        &f["hidden_photon_outside_precision_benchmark"],
        RefusalReason::DomainViolation,
        Some("hidden_photon_to_electron_anomaly"),
    );
    refused(
        &f["unphysical_local_fraction"],
        RefusalReason::DomainViolation,
        Some("hidden_photoelectric_at_reference_density"),
    );
    let detail = refused(
        &f["shared_lz_electron_exposure"],
        RefusalReason::UnknownDatasetDependence,
        None,
    );
    for run in [
        "benchmark.lz_ws2022_er_events",
        "benchmark.lz_ws2024_er_events",
    ] {
        assert!(detail.contains(run), "{detail}");
    }
    let detail = refused(
        &f["shared_lz_electronic_and_nuclear_exposure"],
        RefusalReason::UnknownDatasetDependence,
        None,
    );
    for run in [
        "benchmark.lz_ws2022_exposure",
        "benchmark.lz_ws2024_exposure",
    ] {
        assert!(detail.contains(run), "{detail}");
    }

    let scope = "std.astroparticle.dm.electron_absorption.hidden_photon_precision";
    let audit = audited(relative, "hidden_photon_precision_point", scope);
    for label in ["xenon_absorption", "recoil_alpha", "trap_anomaly"] {
        let finding = &audit.findings[&format!("{scope}::{label}")];
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    }
    let joint = &audit.findings[&format!("{scope}::global_joint")];
    assert_eq!(joint.observed.len(), 2);
    assert_eq!(
        joint.measures["joint.endpoints"],
        format!("{scope}::xenon_absorption")
    );
    assert!(!joint.measures.contains_key("joint.excluded"));
    assert!(audit.coverage.joint_excluded.is_empty());
}

#[test]
fn hydrogenic_shifts_use_one_radius_and_rydberg_without_reusing_fit_inputs() {
    let relative = "atomic/hydrogenic_scalar.plumb";
    let f = checked(relative);
    assert_eq!(
        f["weak_scalar_joint_transitions"].disposition.class_key(),
        "systematics_limited"
    );
    assert_eq!(
        f["universal_scalar_parthey"].disposition.class_key(),
        "compared"
    );
    measure_is(
        &f["universal_scalar_parthey"],
        "at.rydberg.lo",
        "10973731.56798",
    );
    measure_is(
        &f["universal_scalar_parthey"],
        "at.rydberg.hi",
        "10973731.56822",
    );
    assert_eq!(
        f["universal_scalar_joint_transitions"]
            .disposition
            .class_key(),
        "conflict"
    );
    assert_eq!(
        f["universal_scalar_joint_transitions"].measures["conflict_core"],
        "scalar_optical_contrast"
    );
    conflicts(&f["muon_philic_crema"]);

    for (id, reused) in [
        (
            "parthey_and_optical_radius_rydberg",
            "parthey_2011_centroid",
        ),
        ("crema_and_derived_radius", "crema_2013_lamb"),
    ] {
        let detail = refused(&f[id], RefusalReason::UnknownDatasetDependence, None);
        assert!(detail.contains(reused), "{detail}");
    }

    let scope = "std.atomic.hydrogenic_scalar.transitions";
    let weak = audited(relative, "scalar_weak_muon_philic", scope);
    assert_eq!(
        weak.audit_summary.unwrap().status,
        AuditStatus::SystematicsLimited
    );
    assert_eq!(
        weak.findings[&format!("{scope}::global_joint")]
            .observed
            .len(),
        4
    );

    let scope = "std.atomic.hydrogenic_scalar.rydberg_free_transitions";
    let universal = audited(relative, "scalar_universal_candidate", scope);
    assert_eq!(
        universal.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
    let joint = &universal.findings[&format!("{scope}::global_joint")];
    assert_eq!(joint.disposition.class_key(), "conflict");
    assert_eq!(joint.observed.len(), 3);
    assert_eq!(joint.measures["conflict_core"], "scalar_optical_contrast");
    let optical = &universal.findings[&format!("{scope}::optical")].observed[0];
    for tag in [
        "benchmark.parthey_2011_hydrogen_1s2s",
        "benchmark.maisenbacher_2026_2s6p",
    ] {
        assert!(optical.lineage.tags.contains(tag), "{optical:?}");
    }
    for line in ["york", "crema"] {
        let finding = &universal.findings[&format!("{scope}::{line}")];
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    }
}
