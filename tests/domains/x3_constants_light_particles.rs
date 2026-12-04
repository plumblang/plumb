use plumb::check::Report;
use plumb::domain::{AuditStatus, ConflictKind, Disposition, Finding, Outcome, RefusalReason};
use plumb::evaluate::num::q_from_str;
use plumb::runner::{run_audit, run_check_with_std};
use std::fs;
use std::path::Path;

const OKLO: &str = "nuclear/oklo_alpha.plumb";
const NEUTRINO: &str = "neutrino/extended_cosmology.plumb";
const NA64: &str = "particle/na64_mu.plumb";

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn check_example(path: &str) -> Report {
    let report = run_check_with_std(
        &root().join("examples").join(path),
        Some(&root().join("std")),
        None,
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for (obligation, matched) in &report.expectations {
        assert!(*matched, "{obligation}: {:?}", report.findings[obligation]);
    }
    report
}

fn audit_example(path: &str, theory: &str, scope: &str) -> Report {
    let source = fs::read_to_string(root().join("examples").join(path)).unwrap();
    let (candidate, _) = source.split_once("\ncompare ").unwrap();
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("candidate.plumb");
    fs::write(&entry, candidate).unwrap();
    run_audit(&entry, Some(&root().join("std")), None, theory, scope, None)
        .unwrap()
        .report
}

#[track_caller]
fn between(finding: &Finding, key: &str, lo: &str, hi: &str) {
    let value = q_from_str(&finding.measures[key]).unwrap();
    assert!(
        q_from_str(lo).unwrap() < value && value < q_from_str(hi).unwrap(),
        "{}: {key} = {value} outside ({lo}, {hi})",
        finding.obligation_id
    );
}

#[track_caller]
fn conflict(finding: &Finding, expected: ConflictKind) {
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict { kind, .. }
            } if *kind == expected
        ),
        "{finding:?}"
    );
}

#[track_caller]
fn refused(finding: &Finding, expected: RefusalReason) -> (&str, Option<&str>) {
    let Disposition::Blocked {
        reason,
        blocked_by,
        detail,
    } = &finding.disposition
    else {
        panic!("expected refusal: {finding:?}");
    };
    assert_eq!(*reason, expected, "{finding:?}");
    (detail, blocked_by.as_deref())
}

#[test]
fn oklo_signed_response_checks_the_history_and_guards_the_alpha_bound() {
    let report = check_example(OKLO);
    let findings = &report.findings;
    let joint = &findings["independent_epochs"];
    assert_eq!(joint.disposition.class_key(), "compared");
    between(joint, "chi2_min.hi", "2.03", "2.04");

    let fast = &findings["sustained_drift"];
    conflict(fast, ConflictKind::CertifiedEnclosure);
    between(fast, "chi2_min.lo", "57.50", "57.51");
    let band = &findings["sustained_drift_outside_reported_band"];
    conflict(band, ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(band.measures["interval.upper"], "13/500");
    assert_eq!(
        findings["constant_alpha_within_published_bound"]
            .disposition
            .class_key(),
        "compared"
    );
    let bound = &findings["published_alpha_bound"];
    conflict(bound, ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(bound.measures["predicted"], "9/250000000");
    assert_eq!(bound.measures["confidence"], "19/20");
    let inside_band = &findings["shallow_coulomb_inside_reported_band"];
    assert_eq!(inside_band.disposition.class_key(), "compared");
    assert_eq!(inside_band.measures["predicted"], "897/40000");
    let (detail, rule) = refused(
        &findings["shallow_coulomb_outside_eq12_domain"],
        RefusalReason::DomainViolation,
    );
    assert_eq!(rule, Some("oklo_alpha_magnitude"));
    assert!(detail.contains("oklo.k_alpha <= -2.18 MeV"), "{detail}");

    let below = &findings["stronger_coulomb_below_ceiling"];
    assert_eq!(below.disposition.class_key(), "compared");
    assert_eq!(below.measures["predicted"], "-14/5");
    assert_eq!(below.measures["limit"], "-48/25");
    let above = &findings["weaker_coulomb_above_ceiling"];
    conflict(above, ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(above.measures["predicted"], "-1");
    assert_eq!(
        refused(
            &findings["coulomb_ceiling_requires_nuclear_response"],
            RefusalReason::IncompatibleConditioning,
        )
        .1,
        Some("regime.oklo_linear_nuclear_response")
    );
    assert_eq!(
        findings["cancellation_in_resonance"]
            .disposition
            .class_key(),
        "compared"
    );
    assert_eq!(
        refused(
            &findings["cancellation_breaks_eq3"],
            RefusalReason::DomainViolation,
        )
        .1,
        Some("oklo_alpha_magnitude")
    );
    assert_eq!(
        refused(
            &findings["oklo_requires_epoch_history"],
            RefusalReason::IncompatibleConditioning,
        )
        .1,
        Some("ontology.alpha_homogeneous_history")
    );
    assert!(
        refused(
            &findings["shared_yb_clock_data"],
            RefusalReason::UnknownDatasetDependence,
        )
        .0
        .contains("benchmark.ptb_yb_e3_e2_2016_2020")
    );
}

#[test]
fn neutrino_profiles_join_independent_laboratory_data_and_refuse_overlaps() {
    let report = check_example(NEUTRINO);
    let findings = &report.findings;
    for (name, lo, hi) in [
        ("normal_cpl_joint", "1.35", "1.37"),
        ("inverted_cpl_joint", "2.12", "2.13"),
        ("normal_flat_profile", "4.85", "4.87"),
    ] {
        assert_eq!(findings[name].disposition.class_key(), "compared");
        between(&findings[name], "chi2_min.hi", lo, hi);
    }
    assert_eq!(
        findings["juno_solar_crosscheck"].disposition.class_key(),
        "compared"
    );
    let flat = &findings["inverted_flat_profile"];
    conflict(flat, ConflictKind::CertifiedEnclosure);
    between(flat, "chi2_min.lo", "9.84", "9.85");
    for (name, floor) in [
        ("zero_mass_desi_floor", "1296/1849"),
        ("zero_mass_katrin_floor", "196/169"),
    ] {
        assert_eq!(findings[name].disposition.class_key(), "compared");
        assert_eq!(findings[name].measures["chi2"], floor);
    }
    assert_eq!(
        refused(
            &findings["free_neff_requires_new_mass_profile"],
            RefusalReason::IncompatibleConditioning,
        )
        .1,
        Some("ontology.desi_standard_neutrino_population")
    );
    assert_eq!(
        refused(
            &findings["neff_outside_desi_mass_profile"],
            RefusalReason::DomainViolation,
        )
        .1,
        Some("ordered_mass_sum_for_desi_profile")
    );
    for (name, shared) in [
        (
            "desi_profile_reuses_planck",
            "benchmark.planck_pr3_simall_ee_low_ell",
        ),
        (
            "desi_profile_reuses_act",
            "benchmark.act_dr6_baseline_lensing",
        ),
        ("desi_profile_reuses_bao", "desi_dr2_values"),
        (
            "juno_and_nufit_reuse_daya_bay",
            "benchmark.daya_bay_2021_unfolded_reactor_spectrum",
        ),
    ] {
        let (detail, _) = refused(&findings[name], RefusalReason::UnknownDatasetDependence);
        assert!(detail.contains(shared), "{detail}");
    }
}

#[test]
fn na64_recasts_the_same_point_tested_by_the_muon_moment_and_trident() {
    let report = check_example(NA64);
    let findings = &report.findings;
    for name in [
        "wp25_na64",
        "wp25_ccfr",
        "wp25_muon",
        "wp20_ccfr",
        "wp20_muon",
        "lowest_tabulated_mass",
    ] {
        assert_eq!(findings[name].disposition.class_key(), "compared");
    }
    let direct = &findings["wp20_na64"];
    conflict(direct, ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(direct.measures["predicted"], "57/100000");
    assert_eq!(direct.measures["limit.hi"], "56021/100000000");
    assert_eq!(direct.measures["confidence"], "9/10");
    let clear_conflict = &findings["na64_clearly_excludes_larger_coupling"];
    conflict(clear_conflict, ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(clear_conflict.measures["predicted"], "13/20000");
    assert_eq!(clear_conflict.measures["excess.lo"], "8979/100000000");
    between(&findings["wp20_muon"], "chi2_min.hi", "1.78", "1.79");
    conflict(
        &findings["ccfr_excludes_larger_coupling"],
        ConflictKind::DeclaredBudgetExceeded,
    );
    let reduced = &findings["reduced_invisible_fraction"];
    assert_eq!(reduced.disposition.class_key(), "compared");
    assert_eq!(reduced.measures["predicted"], "3/10000");
    let above_threshold = &findings["na64_above_dimuon_threshold"];
    let (detail, rule) = refused(above_threshold, RefusalReason::DomainViolation);
    assert_eq!(rule, Some("na64_signal_equivalent_coupling"));
    assert!(detail.contains("zprime_mass <= 211.316751 MeV"), "{detail}");
    assert_eq!(above_threshold.measures["n_selected"], "1");
    assert_eq!(
        refused(
            &findings["na64_requires_acceptance"],
            RefusalReason::IncompatibleConditioning
        )
        .1,
        Some("calibration.na64_mu_signal_box")
    );
    assert_eq!(
        refused(
            &findings["invalid_branching_fraction"],
            RefusalReason::DomainViolation
        )
        .1,
        Some("na64_signal_equivalent_coupling")
    );
    assert!(matches!(
        findings["beyond_pilot_range"].disposition,
        Disposition::Unassessed { .. }
    ));
}

#[test]
fn frozen_scopes_run_with_one_shared_candidate_per_epoch_or_ordering() {
    for (path, theory, scope) in [
        (OKLO, "oklo_constant_alpha", "std.nuclear.oklo_sm149"),
        (
            NEUTRINO,
            "cpl_normal",
            "std.neutrino.extended_cosmology.normal",
        ),
        (
            NEUTRINO,
            "cpl_inverted",
            "std.neutrino.extended_cosmology.inverted",
        ),
    ] {
        let report = audit_example(path, theory, scope);
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::NotContradicted,
            "{:?}",
            report.findings
        );
        assert_eq!(
            report.findings[&format!("{scope}::global_joint")]
                .disposition
                .class_key(),
            "compared"
        );
    }
    let scope = "std.nuclear.oklo_sm149";
    let fast = audit_example(OKLO, "oklo_fast_linear_alpha", scope);
    assert_eq!(
        fast.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
    let reactor = &fast.findings[&format!("{scope}::reactor")];
    conflict(reactor, ConflictKind::CertifiedEnclosure);
    between(reactor, "chi2_min.lo", "43.39", "43.40");
}

#[test]
fn na64_companion_scopes_check_g_minus_two_and_ccfr() {
    for (branch, status, muon_verdict) in [
        ("wp25", AuditStatus::NotContradicted, "compared"),
        ("wp20", AuditStatus::Contradicted, "conflict"),
    ] {
        let theory = format!("{branch}_zero_coupling");
        let scope = format!("std.particle.na64_mu.{branch}");
        let report = audit_example(NA64, &theory, &scope);
        assert_eq!(report.audit_summary.unwrap().status, status);
        let trident = &report.findings[&format!("{scope}::trident")];
        assert_eq!(trident.disposition.class_key(), "compared");
        assert_eq!(trident.measures["chi2"], "81/196");
        let muon = &report.findings[&format!("{scope}::muon")];
        assert_eq!(muon.disposition.class_key(), muon_verdict);
        let joint = &report.findings[&format!("{scope}::global_joint")];
        assert_eq!(
            joint.measures["joint.blocks"],
            format!("{scope}::muon,{scope}::trident")
        );
    }
}
