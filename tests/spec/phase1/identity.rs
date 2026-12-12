use crate::support::edit::{
    Edit, append, delete_lines_starting, move_item_to_end, rename, replace_in, swap_lines,
};
use crate::support::fixtures::example_names;
use crate::support::generator::{Gen, seeds};
use crate::support::{Case, assert_same_verdicts, for_each_parallel};
use plumb::syntax::parser::{format, parse};
use plumb::syntax::span::SourceFile;

/// Stratified sample covering every checker, domain family, bias/selection/conditioning path,
/// inline audit, and covariance/quadrature pattern. Full-corpus checking runs in
/// `typing::every_example_checks_cleanly_with_one_finding_per_obligation` and `plumb validate`.
const IDENTITY_SAMPLE: &[&str] = &[
    "astronomy/cepheid_calibration.plumb",
    "astroparticle/early_singlet_audit.plumb",
    "astroparticle/dm/electron_absorption.plumb",
    "atomic/recombination_mass.plumb",
    "atomic/spectroscopy.plumb",
    "atomic/varying_alpha.plumb",
    "condensed/hall_fractional.plumb",
    "cosmology/desi_bao.plumb",
    "cosmology/hubble_tension.plumb",
    "cosmology/joint_mean.plumb",
    "cosmology/rotation_curve.plumb",
    "cosmology/sn_photometry.plumb",
    "gravity/black_hole_entropy.plumb",
    "gravity/lorentz_violation.plumb",
    "gravity/static_support.plumb",
    "gravity/tensor_speed.plumb",
    "gravity/varying_g_lunar_ranging.plumb",
    "metrology/planck_determinations.plumb",
    "neutrino/extended_cosmology.plumb",
    "nuclear/oklo_alpha.plumb",
    "particle/anomaly_cancellation.plumb",
    "particle/lmu_ltau_zprime.plumb",
    "particle/muon_g2.plumb",
    "particle/two_higgs_doublet.plumb",
    "quantum/bell_chsh.plumb",
    "quantum/lamb_shift.plumb",
];

fn hash_of(case: &Case) -> String {
    let checked = case.check();
    checked.assert_has_findings();
    checked.ir_hash().to_string()
}

#[test]
fn reports_are_deterministic() {
    for_each_parallel(IDENTITY_SAMPLE, |&name| {
        let a = Case::checked_example(name);
        let b = Case::example(name).check();
        a.assert_has_findings();
        a.ir_hash();
        assert!(a.json() == b.json(), "SPEC-RED: {name}: two runs differ");
    });
}

#[test]
fn layout_does_not_change_the_ir_hash() {
    for_each_parallel(IDENTITY_SAMPLE, |&name| {
        let base = Case::example(name);
        let checked_base = Case::checked_example(name);
        checked_base.assert_has_findings();
        let h = checked_base.ir_hash().to_string();
        let commented = base
            .clone()
            .edit(append("-- a trailing remark\n\n-- and another"));
        assert!(
            hash_of(&commented) == h,
            "SPEC-RED: {name}: comments changed the IR hash"
        );
        let file = SourceFile::new(name, base.source().to_string());
        let formatted = format(&parse(&file).module, &file);
        let reformatted = Case::inline(&format!("examples/{name}"), &formatted);
        assert!(
            hash_of(&reformatted) == h,
            "SPEC-RED: {name}: `format` changed the IR hash"
        );
    });
}

#[test]
fn item_order_does_not_change_the_ir_hash() {
    let base = Case::example("particle/anomaly_cancellation.plumb");
    let moved = base.clone().edit(move_item_to_end("grav_u1"));
    assert!(
        hash_of(&base) == hash_of(&moved),
        "SPEC-RED: moving a claim changed the IR hash"
    );
    let theory = Case::example("gravity/static_support.plumb");
    let theory_moved = theory.clone().edit(move_item_to_end("schwarzschild_gr"));
    assert!(
        hash_of(&theory) == hash_of(&theory_moved),
        "SPEC-RED: moving a theory changed the IR hash"
    );
}

#[test]
fn stage_order_and_literals_change_the_ir_hash() {
    let base = Case::example("cosmology/sn_photometry.plumb");
    let h = hash_of(&base);
    let swapped = base
        .clone()
        .edit(swap_lines("sn_mag", "transform x", "select truncate"));
    assert!(
        hash_of(&swapped) != h,
        "SPEC-RED: swapping two stages kept the IR hash"
    );
    let literal = base.edit(replace_in("sn_mag", "0.012 mag", "0.013 mag"));
    assert!(
        hash_of(&literal) != h,
        "SPEC-RED: changing one literal kept the IR hash"
    );
}

#[test]
fn renaming_is_invisible_to_verdicts() {
    let base = Case::example("particle/anomaly_cancellation.plumb");
    base.check().assert_class("grav_u1", "conditional_result");
    let renamed = base.clone().edit(Edit::chain(vec![
        rename("sm_generation", "fermions"),
        rename("grav_u1", "mixed_gravitational"),
        rename("Q_L", "quark_doublet"),
        rename("math.left_handed_weyl_basis", "math.weyl"),
    ]));
    assert_same_verdicts(
        &base.check(),
        &renamed.check(),
        &[
            ("sm_generation", "fermions"),
            ("grav_u1", "mixed_gravitational"),
            ("Q_L", "quark_doublet"),
            ("math.left_handed_weyl_basis", "math.weyl"),
        ],
    );

    let muon = Case::example("particle/muon_g2.plumb");
    muon.check()
        .assert_class("muon_vs_dispersive_2020", "conflict");
    let muon_renamed = muon.clone().edit(Edit::chain(vec![
        rename("a_mu_exp", "fnal_bnl"),
        rename("a_mu_sm_2020", "wp20"),
        rename("muon_vs_dispersive_2020", "dispersive"),
    ]));
    let mut before = muon.check();
    let mut after = muon_renamed.check();
    // Renaming the declaration changes the identity of the measurement,
    // the covariance block, and the prediction keyed to that measurement.
    // The score, axis, conditions and all three dispositions must agree.
    let mut identity = Vec::new();
    for checked in [&mut before, &mut after] {
        let finding = checked
            .report
            .findings
            .get_mut("muon_vs_lattice_2025")
            .unwrap();
        let plumb::domain::Disposition::Evaluated {
            outcome: plumb::domain::Outcome::Compared { record },
        } = &mut finding.disposition
        else {
            panic!("the lattice comparison must return a score");
        };
        identity.push((
            std::mem::take(&mut record.observation_sha256),
            std::mem::take(&mut record.prediction_sha256),
            record.covariance_sha256.take().unwrap(),
        ));
    }
    assert_ne!(identity[0].0, identity[1].0);
    assert_ne!(identity[0].1, identity[1].1);
    assert_ne!(identity[0].2, identity[1].2);
    assert_same_verdicts(
        &before,
        &after,
        &[
            ("muon_vs_dispersive_2020", "dispersive"),
            ("a_mu_exp", "fnal_bnl"),
            ("a_mu_sm_2020", "wp20"),
        ],
    );
}

#[test]
fn expectations_never_drive_dispositions() {
    for_each_parallel(IDENTITY_SAMPLE, |&name| {
        let base = Case::example(name);
        if !base.source().contains("\n  expect ") {
            return;
        }
        let stripped = base.clone().edit(delete_lines_starting("expect "));
        let a = Case::checked_example(name);
        let b = stripped.check();
        assert!(
            !a.report.expectations.is_empty(),
            "SPEC-RED: {name}: declared expectations are not reported"
        );
        assert_same_verdicts(&a, &b, &[]);
        assert!(
            b.report.expectations.is_empty(),
            "SPEC-RED: {name}: expectations survive without `expect`"
        );
    });
}

#[test]
fn flipping_an_expectation_flips_only_that_expectation() {
    let base = Case::example("particle/muon_g2.plumb");
    let flipped = base.clone().edit(replace_in(
        "muon_vs_lattice_2025",
        "expect compared",
        "expect conflict declared_budget_exceeded",
    ));
    let (a, b) = (base.check(), flipped.check());
    a.assert_expectation("muon_vs_lattice_2025", true);
    b.assert_expectation("muon_vs_lattice_2025", false);
    b.assert_expectation("muon_vs_dispersive_2020", true);
    assert_same_verdicts(&a, &b, &[]);
}

#[test]
fn check_is_total_on_seeded_corruptions() {
    let names = example_names();
    let all_seeds: Vec<_> = seeds().collect();
    for_each_parallel(&all_seeds, |&seed| {
        let mut g = Gen::new(seed);
        let name = g.pick(&names).clone();
        let base = Case::example(&name);
        let src = base.source();
        let at = g.int(0, src.len() as i128 - 1) as usize;
        let at = (0..=at)
            .rev()
            .find(|&i| src.is_char_boundary(i))
            .unwrap_or(0);
        let len = g.int(1, 12) as usize;
        let end = (at + len..=src.len())
            .find(|&i| src.is_char_boundary(i))
            .unwrap_or(src.len());
        let junk = *g.pick(&["", ")", "(", "=", "\"", "^", "-- ", "\n", "by", "~", "|"]);
        let mutated = format!("{}{}{}", &src[..at], junk, &src[end..]);
        let checked = Case::inline(&name, &mutated).check_total();
        assert!(
            !checked.report.diagnostics.is_empty() || !checked.report.findings.is_empty(),
            "SPEC-RED: {name} seed {seed}: corrupted source produced neither diagnostics nor findings"
        );
    });
}
