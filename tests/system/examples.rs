use crate::support::fixtures::{example_names, path_pins, pins, read_example};
use plumb::syntax::parser::{format, parse};
use plumb::syntax::span::SourceFile;
use std::collections::BTreeSet;

const DOMAINS: &[&str] = &[
    "astronomy",
    "atomic",
    "cosmology",
    "gravity",
    "materials",
    "metrology",
    "orbital",
    "particle",
    "quantum",
    "statistics",
];

#[test]
fn examples_cover_the_standard_library_domains() {
    let names = example_names();
    assert_eq!(names.len(), 31, "{names:?}");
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
        .findings
    };
    let scope = "std.cosmology.particle_cosmo_audit";
    let lattice = audit("lmu_ltau_wp25", scope);
    let muon = &lattice[&format!("{scope}::muon_wp25")];
    let dispersive = audit("lmu_ltau_wp20", "std.leptons.wp20_audit");
    let wp20 = &dispersive["std.leptons.wp20_audit::muon_wp20"];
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
    assert_eq!(
        lattice[&format!("{scope}::radiation")]
            .disposition
            .class_key(),
        "conflict"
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
        Some(IncompatibleConditioning)
    );
    assert_eq!(
        lattice["ccfr_finite_mediator_response"]
            .disposition
            .class_key(),
        "unassessed"
    );
    let wrong_lattice = audit("lmu_ltau_wp20", scope);
    assert_eq!(
        reason(&wrong_lattice[&format!("{scope}::muon_wp25")]),
        Some(IncompatibleConditioning)
    );
    let wrong = audit("lmu_ltau_wp25", "std.leptons.wp20_audit");
    assert_eq!(
        reason(&wrong["std.leptons.wp20_audit::muon_wp20"]),
        Some(IncompatibleConditioning)
    );
}

#[test]
fn radiation_reduction_reaches_a_drag_horizon_with_compatible_conditioning() {
    use crate::support::Case;
    use crate::support::edit::{append, delete_lines_starting};

    // Independent composite midpoint integral at N_eff = 3.5, using the fixed drag inputs.
    let control = r#"
prediction numerical_ruler : cosmo.drag_horizon {
  value 144.7515272 Mpc
  noise gaussian(sigma = 0.00001 Mpc)
  derived from benchmark.synthetic_midpoint_quadrature
}

compare propagated : numerical_ruler ~ lmu_ltau_wp25
  at thermal_neff = 3.5
  accept chi2 <= 1
  by gaussian_ldlt
"#;
    let checked = Case::example("particle/lmu_ltau_zprime.plumb")
        .edit(delete_lines_starting("audit "))
        .edit(append(control))
        .check();
    checked
        .assert_clean()
        .assert_class("propagated", "compared");
    assert_eq!(
        checked.finding("propagated").bridge_id.as_deref(),
        Some("rd_from_delta_neff(lmu_ltau_wp25.particle.delta_neff)")
    );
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
    use crate::support::Rat;
    let ceiling = |name| Rat::parse(&checked.finding(name).measures["param.g_zp.hi"]).unwrap();
    assert!(ceiling("box_wp25") < ceiling("box_wp20") && ceiling("box_wp20") < Rat::dec("0.002"));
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

    let subject = |module: &str| {
        module
            .strip_prefix("std.")
            .and_then(|tail| tail.split_once('.'))
            .map(|(domain, _)| domain.to_owned())
    };
    let subjects: BTreeSet<_> = EMBEDDED_STD
        .iter()
        .filter_map(|(module, _, _)| subject(module))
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
