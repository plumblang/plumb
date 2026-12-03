use crate::support::fixtures::{example_names, path_pins, pins, read_example};
use plumb::syntax::parser::{format, parse};
use plumb::syntax::span::SourceFile;
use std::collections::BTreeSet;

const DOMAINS: &[&str] = &[
    "acoustics",
    "astronomy",
    "astroparticle",
    "atomic",
    "condensed",
    "cosmology",
    "detectors",
    "fluids",
    "geophysics",
    "gravity",
    "materials",
    "metrology",
    "molecular",
    "neutrino",
    "nuclear",
    "optics",
    "orbital",
    "particle",
    "photometry",
    "plasma",
    "quantum",
    "radiation",
    "soft_matter",
    "solar",
    "statistics",
    "statphys",
    "thermo",
    "weak",
];

#[test]
fn examples_cover_the_standard_library_domains() {
    let names = example_names();
    assert_eq!(names.len(), 192, "{names:?}");
    let domains: BTreeSet<&str> = names.iter().map(|n| n.split('/').next().unwrap()).collect();
    assert_eq!(domains, DOMAINS.iter().copied().collect());
}

#[test]
fn example_artifact_pins_resolve_to_exact_bytes() {
    let store = path_pins();
    let mut pinned = BTreeSet::new();
    for name in example_names() {
        for (artifact, path) in pins(&read_example(&name)) {
            let path = path.unwrap_or_else(|| panic!("{name}: `{artifact}` has no `from` path"));
            assert!(
                store.contains_key(&path),
                "{name}: `{artifact}` references `{path}`, which is not under examples/data"
            );
            pinned.insert(path);
        }
    }
    assert_eq!(
        pinned.len(),
        store.len(),
        "every pinned artifact is used and every data file is pinned"
    );
}

#[test]
fn examples_parse_without_diagnostics() {
    for name in example_names() {
        let file = SourceFile::new(name.clone(), read_example(&name));
        let parsed = parse(&file);
        assert!(
            parsed.diagnostics.is_empty(),
            "{name}: {:?}",
            parsed.diagnostics
        );
    }
}

#[test]
fn examples_format_idempotently_and_reparse_cleanly() {
    for name in example_names() {
        let file = SourceFile::new(name.clone(), read_example(&name));
        let once = format(&parse(&file).module, &file);
        let again_file = SourceFile::new(name.clone(), once.clone());
        let reparsed = parse(&again_file);
        assert!(
            reparsed.diagnostics.is_empty(),
            "{name}: formatted output has {:?}",
            reparsed.diagnostics
        );
        let twice = format(&reparsed.module, &again_file);
        assert_eq!(once, twice, "{name}: format is not idempotent");
        assert_eq!(
            parse(&file).module.items.len(),
            reparsed.module.items.len(),
            "{name}: format lost items"
        );
    }
}

#[test]
fn particle_audits_propagate_radiation_and_keep_hvp_branches_separate() {
    use crate::support::fixtures::repo_root;
    use plumb::domain::{AuditStatus, RefusalReason};
    use plumb::runner::run_audit;

    let root = repo_root();
    let candidate = root.join("examples/particle/lmu_ltau_zprime.plumb");
    let audit = |theory, scope| {
        run_audit(
            &candidate,
            Some(&root.join("std")),
            None,
            theory,
            scope,
            None,
        )
        .unwrap()
        .report
    };
    let scope = "std.cosmology.particle_cosmo";
    let physical = audit("lmu_ltau_wp25", scope);
    assert_eq!(
        physical.audit_summary.unwrap().status,
        AuditStatus::Uncovered
    );
    let lattice = physical.findings;
    let muon = &lattice[&format!("{scope}::muon_wp25")];
    let dispersive = audit("lmu_ltau_wp20", "std.leptons.wp20");
    let wp20 = &dispersive.findings["std.leptons.wp20::muon_wp20"];
    let helium = &lattice[&format!("{scope}::helium")];
    let reason = |f: &plumb::domain::Finding| match f.disposition {
        plumb::domain::Disposition::Blocked { reason, .. } => Some(reason),
        _ => None,
    };
    use plumb::domain::RefusalReason::IncompatibleConditioning;
    for finding in [muon, wp20] {
        assert_eq!(finding.disposition.class_key(), "compared");
    }
    assert_eq!(reason(helium), Some(IncompatibleConditioning));
    assert!(matches!(
        &helium.disposition,
        plumb::domain::Disposition::Blocked { blocked_by: Some(source), .. }
            if source == "regime.bbn_equivalent_radiation"
    ));
    let radiation = &lattice[&format!("{scope}::radiation")];
    assert!(matches!(
        &radiation.disposition,
        plumb::domain::Disposition::Blocked { reason: IncompatibleConditioning, blocked_by: Some(source), .. }
            if source == "regime.planck_free_neff"
    ));
    let sensitivity = audit("lmu_ltau_planck_sensitivity", scope);
    assert_eq!(
        sensitivity.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
    let radiation = &sensitivity.findings[&format!("{scope}::radiation")];
    assert_eq!(radiation.disposition.class_key(), "conflict");
    assert_eq!(radiation.measures["chi2_min.lo"], "9");
    assert_eq!(
        radiation.measures["conflict_core"],
        "planck_2018_delta_neff"
    );
    assert!(
        radiation
            .assumptions
            .contains("regime.cand.planck_neff_compression")
    );
    assert!(
        radiation
            .assumptions
            .contains("ontology.planck_base_gravity")
    );
    assert_eq!(
        reason(&lattice[&format!("{scope}::ccfr_trident")]),
        Some(IncompatibleConditioning)
    );

    assert_eq!(
        reason(&lattice[&format!("{scope}::ruler")]),
        Some(IncompatibleConditioning)
    );
    assert_eq!(
        reason(&lattice[&format!("{scope}::deuterium")]),
        Some(RefusalReason::MissingBridge)
    );
    assert_eq!(
        lattice["ccfr_finite_mediator_response"]
            .disposition
            .class_key(),
        "unassessed"
    );
    let wrong_lattice = audit("lmu_ltau_wp20", scope);
    assert_eq!(
        reason(&wrong_lattice.findings[&format!("{scope}::muon_wp25")]),
        Some(IncompatibleConditioning)
    );
    let wrong = audit("lmu_ltau_wp25", "std.leptons.wp20");
    assert_eq!(
        reason(&wrong.findings["std.leptons.wp20::muon_wp20"]),
        Some(IncompatibleConditioning)
    );
}

#[test]
fn the_particle_scope_refuses_a_candidate_assertion_of_bbn_equivalence() {
    use crate::support::Case;
    use crate::support::edit::replace;
    use plumb::domain::RefusalReason::IncompatibleConditioning;

    let checked = Case::example("particle/lmu_ltau_zprime.plumb")
        .edit(replace(
            "  def late_excess",
            "  assume regime.bbn_equivalent_radiation, regime.bbn_linear_helium\n  def late_excess",
        ))
        .check();
    checked.assert_clean().assert_blocked_by(
        "std.cosmology.particle_cosmo::helium",
        IncompatibleConditioning,
        "regime.bbn_equivalent_radiation",
    );
}

#[test]
fn radiation_reduction_only_reaches_a_conditioned_drag_horizon_ratio() {
    use crate::support::Case;
    use crate::support::edit::{append, delete_lines_starting};
    use plumb::domain::ConflictKind::DeclaredBudgetExceeded;
    use plumb::domain::RefusalReason::{DomainViolation, IncompatibleConditioning, MissingBridge};

    // Ratio of independent composite midpoint integrals at N_eff = 3.5 and 3.046.
    let control = r#"
prediction numerical_response : bbn.drag_horizon_ratio {
  value 0.985107150939
  noise gaussian(sigma = 1e-7)
  derived from benchmark.synthetic_midpoint_quadrature
}

compare propagated : numerical_response ~ lmu_ltau_wp25
  at thermal_neff = 3.5
  assuming regime.fixed_drag_inputs
  accept chi2 <= 1
  by gaussian_ldlt

compare altered_radiation : numerical_response ~ lmu_ltau_wp25
  at thermal_neff = 4
  assuming regime.fixed_drag_inputs
  accept chi2 <= 1
  by gaussian_ldlt

compare without_fixed_inputs : numerical_response ~ lmu_ltau_wp25
  at thermal_neff = 3.5
  accept chi2 <= 1
  by gaussian_ldlt

compare without_normalization : planck_2018_rd ~ lmu_ltau_wp25
  at thermal_neff = 3.5
  assuming regime.fixed_drag_inputs, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination, ontology.cold_dark_matter, regime.flat_lcdm_background, ontology.planck_base_gravity
  accept chi2 <= 1
  by gaussian_ldlt

theory radiation_without_gravity {
  thermal_neff
  assume regime.planck_free_neff, ontology.cold_dark_matter, regime.flat_lcdm_background
  predict particle.delta_neff = thermal_neff - 3.046
}

compare ratio_without_gravity : numerical_response ~ radiation_without_gravity
  at thermal_neff = 3.5
  assuming regime.fixed_drag_inputs
  accept chi2 <= 1
  by gaussian_ldlt

compare extraction_without_gravity : planck_2018_delta_neff ~ radiation_without_gravity
  at thermal_neff = 3.5
  accept chi2 <= 1
  by gaussian_ldlt

compare negative_total_radiation : numerical_response ~ radiation_without_gravity
  at thermal_neff = -1
  assuming regime.fixed_drag_inputs, ontology.planck_base_gravity
  accept chi2 <= 1
  by gaussian_ldlt
"#;
    let checked = Case::example("particle/lmu_ltau_zprime.plumb")
        .edit(delete_lines_starting("audit "))
        .edit(append(control))
        .check();
    let propagated = checked
        .assert_clean()
        .assert_class("propagated", "compared");
    assert_eq!(
        propagated.bridge_id.as_deref(),
        Some("rd_ratio_from_delta_neff(lmu_ltau_wp25.particle.delta_neff)")
    );
    assert!(propagated.assumptions.contains("regime.fixed_drag_inputs"));
    checked.assert_conflict("altered_radiation", DeclaredBudgetExceeded);
    checked.assert_blocked_by(
        "without_fixed_inputs",
        IncompatibleConditioning,
        "regime.fixed_drag_inputs",
    );
    checked.assert_blocked("without_normalization", MissingBridge);
    for name in ["ratio_without_gravity", "extraction_without_gravity"] {
        checked.assert_blocked_by(
            name,
            IncompatibleConditioning,
            "ontology.planck_base_gravity",
        );
    }
    checked.assert_blocked("negative_total_radiation", DomainViolation);
}

#[test]
fn the_same_10mev_coupling_fits_only_the_dispersive_residual() {
    use crate::support::Case;
    use crate::support::edit::{append, delete_lines_starting};
    use plumb::domain::ConflictKind;

    let comparisons = r#"
compare box_wp25 : delta_a_mu_wp25 ~ lmu_ltau_wp25
  accept chi2 <= 4
  by consistency_graph
compare box_wp20 : delta_a_mu_wp20 ~ lmu_ltau_wp20
  accept chi2 <= 4
  by consistency_graph
compare at_wp25 : delta_a_mu_wp25 ~ lmu_ltau_wp25
  at g_zp = 0.0005
  accept chi2 <= 4
  by consistency_graph
compare at_wp20 : delta_a_mu_wp20 ~ lmu_ltau_wp20
  at g_zp = 0.0005
  accept chi2 <= 4
  by consistency_graph
"#;
    let checked = Case::example("particle/lmu_ltau_zprime.plumb")
        .edit(delete_lines_starting("audit "))
        .edit(append(comparisons))
        .check();
    checked.assert_clean().assert_class("at_wp20", "compared");
    use num_rational::BigRational;
    let ceiling = |name| {
        checked.finding(name).measures["param.g_zp.hi"]
            .parse::<BigRational>()
            .unwrap()
    };
    let upper_limit = BigRational::new(1.into(), 500.into());
    assert!(ceiling("box_wp25") < ceiling("box_wp20") && ceiling("box_wp20") < upper_limit);
    checked.assert_conflict("at_wp25", ConflictKind::CertifiedEnclosure);
}

#[test]
fn locked_examples_import_every_standard_library_subject() {
    use crate::support::fixtures::examples_dir;
    use plumb::loader::load_and_verify_lockfile;
    use plumb::stdlib::EMBEDDED_STD;

    let library = load_and_verify_lockfile(&examples_dir(), "plumb.lock").unwrap();
    let pins = &library.lockfile.modules;
    let locked_files: BTreeSet<_> = pins.values().map(|module| module.path.clone()).collect();
    assert_eq!(locked_files, example_names().into_iter().collect());

    let subjects: BTreeSet<_> = EMBEDDED_STD
        .iter()
        .filter_map(|(module, _, _)| module.strip_prefix("std.")?.split('.').next())
        .map(str::to_owned)
        .collect();
    let mut imported = BTreeSet::new();
    for source in library.modules.values() {
        let parsed = parse(source);
        assert!(
            parsed.diagnostics.is_empty(),
            "{}: {:?}",
            source.name,
            parsed.diagnostics
        );
        for import in parsed.module.imports {
            if let [namespace, domain, ..] = import.path.segments.as_slice()
                && namespace.text == "std"
            {
                imported.insert(domain.text.clone());
            }
        }
    }
    let missing: Vec<_> = subjects.difference(&imported).collect();
    assert!(
        missing.is_empty(),
        "no locked example imports these standard-library subjects: {missing:?}"
    );
}

#[test]
fn methanol_requires_a_mass_history_at_the_absorber() {
    use crate::support::fixtures::repo_root;
    use plumb::domain::{AuditStatus, Disposition, RefusalReason};
    use plumb::evaluate::num::q_from_str;
    use plumb::runner::run_audit;

    let candidate = repo_root().join("examples/atomic/recombination_mass.plumb");
    let audit = |theory| {
        run_audit(
            &candidate,
            None,
            None,
            theory,
            "std.atomic.mu_variation",
            None,
        )
        .unwrap()
        .report
    };
    let block = "std.atomic.mu_variation::methanol";

    let persistent = audit("mass_shift_through_absorber");
    assert_eq!(
        persistent.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
    let clock = "std.atomic.mu_variation::clocks";
    assert_eq!(persistent.findings[clock].measures["chi2"], "4/81");
    let finding = &persistent.findings[block];
    assert!(
        finding
            .assumptions
            .contains("ontology.cand.shift_through_absorber")
    );
    let q = |s| q_from_str(s).unwrap();
    let residual = q("-7901667/1007901667") - q("-1e-7");
    // Profile the most favorable signed core shift inside the stated box.
    let closest_residual = residual + q("1e-7");
    assert_eq!(
        q(&finding.measures["chi2_min.lo"]),
        (closest_residual / q("8e-8")).pow(2)
    );

    let transient = audit("mass_restored_before_absorber");
    assert_eq!(
        transient.audit_summary.unwrap().status,
        AuditStatus::NotContradicted
    );
    assert_eq!(transient.findings[clock].measures["chi2"], "4/81");
    assert_eq!(transient.findings[block].measures["chi2"], "25/16");
    assert_eq!(transient.findings[block].measures["chi2_min.hi"], "0");
    assert!(
        transient.findings[block]
            .assumptions
            .contains("ontology.cand.restored_below_z50")
    );

    let missing = audit("recombination_mass_only");
    assert_eq!(
        missing.audit_summary.unwrap().status,
        AuditStatus::Uncovered
    );
    assert!(matches!(
        missing.findings[block].disposition,
        Disposition::Blocked {
            reason: RefusalReason::MissingBridge,
            ..
        }
    ));
}

#[test]
fn gw170817_timing_audits_local_tensor_propagation() {
    use plumb::domain::{AuditStatus, ConflictKind, Disposition, Outcome, RefusalReason};
    use plumb::runner::run_audit;

    let example = crate::support::fixtures::repo_root().join("examples/gravity/tensor_speed.plumb");
    let audit = |theory| {
        let report = run_audit(
            &example,
            None,
            None,
            theory,
            "std.gravity.gw_propagation",
            None,
        )
        .unwrap()
        .report;
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let block = report.findings["std.gravity.gw_propagation::arrival_lag"].clone();
        (report.audit_summary.unwrap().status, block)
    };

    let (status, luminal) = audit("luminal_tensor");
    assert_eq!(status, AuditStatus::NotContradicted);
    assert_eq!(luminal.disposition.class_key(), "compared");
    assert_eq!(luminal.measures["at.source_lag.lo"], "0");
    assert_eq!(luminal.measures["at.source_lag.hi"], "10");
    assert_eq!(luminal.measures["at.path_mpc.lo"], "20");
    assert_eq!(luminal.measures["at.path_mpc.hi"], "50");
    for assumption in [
        "regime.tensor_speed_in_gw_band",
        "regime.gw170817_common_path",
        "regime.gw170817_emission_window",
        "regime.ngc4993_distance_box",
        "calibration.gw170817_geocentric_timing",
        "stat.gw170817_lag_gaussian",
    ] {
        assert!(luminal.assumptions.contains(assumption));
    }
    for theory in ["faster_tensor", "slower_tensor"] {
        let (status, shifted) = audit(theory);
        assert_eq!(status, AuditStatus::Contradicted);
        assert!(matches!(
            shifted.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::CertifiedEnclosure,
                    ..
                }
            }
        ));
        assert_eq!(shifted.measures["conflict_core"], "gw170817_grb_lag");
    }

    for (theory, missing) in [
        ("cosmological_speed_only", "regime.tensor_speed_in_gw_band"),
        ("without_emission_window", "regime.gw170817_emission_window"),
    ] {
        let (status, blocked) = audit(theory);
        assert_eq!(status, AuditStatus::Uncovered);
        assert!(matches!(
            blocked.disposition,
            Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(ref premise), .. }
                if premise == missing
        ));
    }
}
