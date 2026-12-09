use plumb::check::Report;
use plumb::domain::{AuditStatus, Disposition, Finding, RefusalReason};
use plumb::evaluate::num::{Q, q_from_str};
use plumb::runner::{AuditSelection, RunOptions, run_audit, run_check};
use std::fs;
use std::path::{Path, PathBuf};

const EXAMPLE: &str = "examples/particle/lmu_ltau_interacting_bbn.plumb";
const SOURCE: &str = include_str!("../../examples/particle/lmu_ltau_interacting_bbn.plumb");
const BBN_ONLY: &str = "std.cosmology.bbn.interacting_neutrinos.bbn_only";
const JOINT: &str = "std.cosmology.bbn.interacting_neutrinos.joint";
const PRIMARY: &str = "lmu_ltau_interacting_bbn";

const BBN_COMPARISON: &str = r#"
compare bbn_only: interacting_primordial_abundances ~ lmu_ltau_interacting_bbn
  accept chi2 <= 5.991464547
  by gaussian_ldlt
"#;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn check(path: &Path) -> Report {
    let report = run_check(
        path,
        RunOptions {
            std_root: Some(&root().join("std")),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn fixture(source: &str) -> Report {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("case.plumb");
    fs::write(&path, source).unwrap();
    check(&path)
}

fn audit(theory: &str, scope: &str, status: AuditStatus) -> Report {
    let report = run_audit(
        &root().join(EXAMPLE),
        AuditSelection {
            theory: Some(theory),
            scope: Some(scope),
            witness: None,
        },
        RunOptions {
            std_root: Some(&root().join("std")),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(
        report.audit_summary.as_ref().unwrap().status,
        status,
        "{:?}",
        report.findings
    );
    report
}

fn assert_blocked(finding: &Finding, expected: RefusalReason) {
    assert!(
        matches!(finding.disposition, Disposition::Blocked { reason, .. } if reason == expected),
        "{finding:?}"
    );
    assert!(
        !finding.measures.keys().any(|key| key.starts_with("chi2")),
        "{finding:?}"
    );
}

fn assert_missing_premise(finding: &Finding, premise: &str) {
    assert_blocked(finding, RefusalReason::IncompatibleConditioning);
    assert!(
        matches!(&finding.disposition, Disposition::Blocked { blocked_by: Some(missing), .. } if missing == premise),
        "{finding:?}"
    );
}

fn measure(finding: &Finding, key: &str) -> Q {
    q_from_str(&finding.measures[key]).unwrap()
}

fn assert_chi2(finding: &Finding, expected: &str) {
    let expected = q_from_str(expected).unwrap();
    let tolerance = q_from_str("0.000001").unwrap();
    assert!(
        measure(finding, "chi2_min.lo") >= &expected - &tolerance
            && measure(finding, "chi2_min.hi") <= &expected + &tolerance,
        "{finding:?}"
    );
}

#[test]
fn decoupled_passes_and_a_fully_thermalized_five_mev_vector_conflicts() {
    for (theory, status, bbn_chi2, joint_chi2) in [
        (
            "lmu_ltau_decoupled_bbn",
            AuditStatus::Consistent,
            "0.5769434",
            "0.7022516",
        ),
        (
            "lmu_ltau_light_bbn",
            AuditStatus::Contradicted,
            "36.5107717",
            "69.2270267",
        ),
    ] {
        let bbn = audit(theory, BBN_ONLY, status);
        assert_chi2(&bbn.findings[&format!("{BBN_ONLY}::primordial")], bbn_chi2);
        let joint = audit(theory, JOINT, status);
        assert_chi2(&joint.findings[&format!("{JOINT}::cosmology")], joint_chi2);
    }
}

#[test]
fn ten_mev_verdict_depends_on_transport_and_both_rate_sets_are_scored() {
    for (theory, status, transport, rates, bbn_chi2, joint_chi2) in [
        (
            PRIMARY,
            AuditStatus::Consistent,
            "regime.full_flavor_equilibration",
            "regime.parthenope_nuclear_rates",
            "2.1101413",
            "5.7508825",
        ),
        (
            "lmu_ltau_flavor_separated_bbn",
            AuditStatus::Contradicted,
            "regime.flavor_separated_neutrinos",
            "regime.parthenope_nuclear_rates",
            "19.0596829",
            "30.9027788",
        ),
        (
            "lmu_ltau_primat_bbn",
            AuditStatus::Consistent,
            "regime.full_flavor_equilibration",
            "regime.primat_nuclear_rates",
            "0.3982410",
            "4.0618935",
        ),
    ] {
        let bbn = audit(theory, BBN_ONLY, status);
        let finding = &bbn.findings[&format!("{BBN_ONLY}::primordial")];
        assert_chi2(finding, bbn_chi2);
        assert!(finding.assumptions.contains(transport));
        assert!(finding.assumptions.contains(rates));
        assert!(
            finding
                .assumptions
                .contains("regime.interacting_bbn_fixed_omega_b")
        );
        assert!(
            finding.observed[0]
                .lineage
                .tags
                .contains("benchmark.luna_mossa_2020_deuterium_burning")
        );
        let joint = audit(theory, JOINT, status);
        assert_chi2(&joint.findings[&format!("{JOINT}::cosmology")], joint_chi2);
    }
}

#[test]
fn standalone_planck_posterior_has_no_bbn_nuclear_bias() {
    let report = fixture(
        r#"
import std.cosmology.bbn.planck_free_helium
import std.cosmology.bbn.primordial (bbn.helium_mass_fraction)
import std.cosmology.cmb.planck_2018 (ontology.planck_base_gravity, particle.delta_neff)
import std.cosmology.recombination (ontology.cold_dark_matter, regime.flat_lcdm_background)

theory cmb {
  assume regime.planck_free_helium_transfer, ontology.cold_dark_matter, regime.flat_lcdm_background, ontology.planck_base_gravity
  predict particle.delta_neff = -0.07
  predict bbn.helium_mass_fraction = 0.246
}

compare cmb_only: planck_2018_free_helium_neff ~ cmb
  accept chi2 <= 5.991464547
  by gaussian_ldlt
"#,
    );
    let finding = &report.findings["cmb_only"];
    assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    assert_eq!(
        finding.active_biases,
        ["planck_2018_free_helium_neff.noise"]
    );
}

#[test]
fn weak_rates_follow_the_photon_and_electron_neutrino_history() {
    let report = fixture(
        r#"
import std.cosmology.bbn.interacting_neutrinos

claim surviving_neutrons: sum(row in interacting_history, if row["mass_index"] == 10 and row["transport"] == 0 and row["photon_mev"] == 0.8 then row["n_over_p"] else 0) > sum(row in interacting_history, if row["mass_index"] == 10 and row["transport"] == 0 and row["photon_mev"] == 0.07 then row["n_over_p"] else 0)
  by exact_rational
"#,
    );
    let finding = &report.findings["surviving_neutrons"];
    assert_eq!(
        finding.disposition.class_key(),
        "conditional_result",
        "{finding:?}"
    );
}

#[test]
fn missing_transport_or_weak_premises_and_unreplayed_domains_are_refused() {
    for premise in [
        ", ontology.interacting_bbn_weak",
        "regime.interacting_bbn_history,\n      ",
        ",\n      regime.interacting_bbn_fixed_omega_b",
        "  assume regime.full_flavor_equilibration\n",
    ] {
        assert!(SOURCE.contains(premise));
        let report = fixture(&format!(
            "{}\n{BBN_COMPARISON}",
            SOURCE.replace(premise, "")
        ));
        assert_blocked(
            &report.findings["bbn_only"],
            RefusalReason::IncompatibleConditioning,
        );
    }

    let missing_transport = fixture(&format!(
        "{}\n{BBN_COMPARISON}",
        SOURCE.replace("  predict bbn.equilibrated_transport = 0\n", "")
    ));
    assert_blocked(
        &missing_transport.findings["bbn_only"],
        RefusalReason::MissingBridge,
    );

    for (field, candidate) in [
        ("benchmark_mass = 10 MeV", "benchmark_mass = 12 MeV"),
        ("benchmark_mass = 10 MeV", "benchmark_mass = 7 MeV"),
        ("benchmark_coupling = 0.0003", "benchmark_coupling = 0.003"),
        ("benchmark_coupling = 0.0003", "benchmark_coupling = 1e-9"),
        (
            "bbn.equilibrated_transport = 0",
            "bbn.equilibrated_transport = 1",
        ),
        ("bbn.parthenope_rates = 0", "bbn.parthenope_rates = 0.5"),
        ("bbn.parthenope_rates = 0", "bbn.parthenope_rates = 1"),
    ] {
        assert!(SOURCE.contains(field));
        let report = fixture(&format!(
            "{}\n{BBN_COMPARISON}",
            SOURCE.replace(field, candidate)
        ));
        assert_blocked(&report.findings["bbn_only"], RefusalReason::DomainViolation);
    }
}

#[test]
fn rate_selectors_require_their_matching_nuclear_premise() {
    for (base, selector, premise, wrong) in [
        (
            PRIMARY,
            "bbn.parthenope_rates = 0",
            "regime.parthenope_nuclear_rates",
            "regime.primat_nuclear_rates",
        ),
        (
            "lmu_ltau_primat_bbn",
            "bbn.primat_rates = 1",
            "regime.primat_nuclear_rates",
            "regime.parthenope_nuclear_rates",
        ),
    ] {
        let compare = BBN_COMPARISON.replace(PRIMARY, base);
        let grant = format!("predict {selector}\n    assuming {premise}");
        assert!(SOURCE.contains(&grant));
        for replacement in [
            format!("predict {selector}"),
            format!("predict {selector}\n    assuming {wrong}"),
        ] {
            let report = fixture(&format!(
                "{}\n{compare}",
                SOURCE.replace(&grant, &replacement)
            ));
            assert_missing_premise(&report.findings["bbn_only"], premise);
        }
    }
}

#[test]
fn selecting_two_transport_or_rate_branches_is_ambiguous() {
    let compare = BBN_COMPARISON.replace(PRIMARY, "competing_branches");
    for (selector, premise) in [
        (
            "bbn.separated_transport = 1",
            "regime.flavor_separated_neutrinos",
        ),
        ("bbn.primat_rates = 1", "regime.primat_nuclear_rates"),
    ] {
        let report = fixture(&format!(
            "{SOURCE}\ntheory competing_branches extends {PRIMARY} {{\n  predict {selector} assuming {premise}\n}}\n{compare}"
        ));
        assert_blocked(&report.findings["bbn_only"], RefusalReason::AmbiguousBridge);
    }
}

#[test]
fn flavor_separated_branch_requires_its_premise_and_a_supported_mass() {
    let compare = BBN_COMPARISON.replace(PRIMARY, "lmu_ltau_flavor_separated_bbn");
    for (field, candidate, reason) in [
        (
            "  assume regime.flavor_separated_neutrinos\n",
            "",
            RefusalReason::IncompatibleConditioning,
        ),
        (
            "benchmark_mass = 10 MeV",
            "benchmark_mass = 5 MeV",
            RefusalReason::DomainViolation,
        ),
    ] {
        assert!(SOURCE.contains(field));
        let report = fixture(&format!("{}\n{compare}", SOURCE.replace(field, candidate)));
        assert_blocked(&report.findings["bbn_only"], reason);
    }
}

#[test]
fn late_radiation_requires_its_own_transport_premise_and_domain() {
    // Predict helium directly so only the radiation rule is used in this comparison.
    let compare = r#"
theory radiation_control extends TRANSPORT_THEORY {
  predict bbn.helium_mass_fraction = 0.246
}

compare radiation_only: planck_2018_free_helium_neff ~ radiation_control
  accept chi2 <= 5.991464547
  by gaussian_ldlt
"#;
    for (theory, premise) in [
        (PRIMARY, "regime.full_flavor_equilibration"),
        (
            "lmu_ltau_flavor_separated_bbn",
            "regime.flavor_separated_neutrinos",
        ),
    ] {
        let grant = format!("  assume {premise}\n");
        assert!(SOURCE.contains(&grant));
        let compare = compare.replace("TRANSPORT_THEORY", theory);
        let report = fixture(&format!("{}\n{compare}", SOURCE.replace(&grant, "")));
        assert_missing_premise(&report.findings["radiation_only"], premise);
    }

    let separated = compare.replace("TRANSPORT_THEORY", "lmu_ltau_flavor_separated_bbn");
    let report = fixture(&format!(
        "{}\n{separated}",
        SOURCE.replace("benchmark_mass = 10 MeV", "benchmark_mass = 5 MeV")
    ));
    assert_blocked(
        &report.findings["radiation_only"],
        RefusalReason::DomainViolation,
    );
}

#[test]
fn neither_planck_reuse_nor_primordial_abundance_reuse_can_be_scored() {
    let report = fixture(&format!(
        "import std.cosmology.bbn.primordial (aver_2021_yp, cooke_2018_dh)\n{SOURCE}\n{}",
        r#"
theory lineage_control extends lmu_ltau_interacting_bbn {
  assume regime.planck_free_neff, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination
  predict cosmo.drag_horizon = 147.09 Mpc
}

compare duplicate_helium: interacting_primordial_abundances, aver_2021_yp ~ lineage_control
  accept chi2 <= 9
  by gaussian_ldlt

compare duplicate_deuterium: interacting_primordial_abundances, cooke_2018_dh ~ lineage_control
  accept chi2 <= 9
  by gaussian_ldlt

compare duplicate_radiation: planck_2018_free_helium_neff, planck_2018_delta_neff ~ lineage_control
  accept chi2 <= 9
  by gaussian_ldlt

compare duplicate_ruler: planck_2018_free_helium_neff, planck_2018_rd ~ lineage_control
  accept chi2 <= 9
  by gaussian_ldlt
"#
    ));
    for name in [
        "duplicate_helium",
        "duplicate_deuterium",
        "duplicate_radiation",
        "duplicate_ruler",
    ] {
        assert_blocked(
            &report.findings[name],
            RefusalReason::UnknownDatasetDependence,
        );
    }
}
