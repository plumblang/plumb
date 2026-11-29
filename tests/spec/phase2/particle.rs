use crate::support::edit::{Edit, add_row, replace_in, reverse_rows, set_cell};
use crate::support::generator::{Gen, seeds};
use crate::support::oracle::{
    Weyl, anomalies, gaussian_chi2, sm_generation, su2_dynkin_index, thdm_control_minimum,
    thdm_control_v, thdm_path, thdm_v,
};
use crate::support::{Case, Checked, Rat, assert_same_verdicts, rat};
use plumb::domain::{ConflictKind, RefusalReason};

const ANOMALY: &str = "particle/anomaly_cancellation.plumb";
const THDM: &str = "particle/two_higgs_doublet.plumb";
const MUON: &str = "particle/muon_g2.plumb";
const ALL_SUMS: [&str; 5] = [
    "grav_u1",
    "u1_cubed",
    "su2_su2_u1",
    "su3_su3_u1",
    "su3_cubed",
];

fn row_cells(w: &Weyl) -> Vec<String> {
    vec![
        w.d3.to_string(),
        w.d2.to_string(),
        w.t3.to_string(),
        w.t2.to_string(),
        w.a3.to_string(),
        w.y.to_string(),
    ]
}

/// Every anomaly claim must agree with the oracle on its class and its exact residual.
fn assert_matches_oracle(checked: &Checked, fields: &[Weyl]) {
    let a = anomalies(fields);
    for (claim, residual) in a.by_claim() {
        if residual.is_zero() {
            checked.assert_class(claim, "conditional_result");
        } else {
            checked.assert_conflict(claim, ConflictKind::ExactWitness);
        }
        checked.assert_measure(claim, "value", residual);
    }
    if a.witten_ok() {
        checked.assert_class("su2_global_parity", "conditional_result");
    } else {
        checked.assert_conflict("su2_global_parity", ConflictKind::ExactWitness);
    }
    checked.assert_measure(
        "su2_global_parity",
        "residual",
        Rat::int(a.witten_residual()),
    );
}

const REPS: &[(i128, i128, i128)] = &[
    (1, 1, 0),
    (3, 1, 1),
    (3, 1, -1),
    (1, 2, 0),
    (3, 2, 1),
    (3, 2, -1),
];

fn weyl(label: &'static str, (d3, d2, a3): (i128, i128, i128), y: Rat) -> Weyl {
    Weyl {
        label,
        d3,
        d2,
        t3: if d3 == 3 { rat(1, 2) } else { Rat::ZERO },
        t2: su2_dynkin_index(d2),
        a3,
        y,
    }
}

/// One generation plus a single colourless, hypercharge-neutral SU(2) multiplet of dimension `d2`.
fn with_su2_multiplet(d2: i128) -> (Checked, Vec<Weyl>) {
    let extra = weyl("W_L", (1, d2, 0), Rat::ZERO);
    let mut fields = sm_generation();
    fields.push(extra);
    let checked = Case::example(ANOMALY)
        .edit(add_row("sm_generation", "W_L", &row_cells(&extra)))
        .check();
    (checked, fields)
}

#[test]
#[ignore = "spec: Phase 2 — exact_rational: one SM generation cancels every gauge anomaly and has an even Witten index"]
fn one_generation_is_anomaly_free() {
    let checked = Case::example(ANOMALY).check();
    assert_matches_oracle(&checked, &sm_generation());
    for claim in ALL_SUMS {
        checked.assert_assumptions(claim, &["math.left_handed_weyl_basis"]);
    }
}

#[test]
#[ignore = "spec: Phase 2 — exact_rational: one flipped hypercharge breaks exactly the sums it enters"]
fn flipping_one_hypercharge_breaks_only_the_sums_it_enters() {
    let mut fields = sm_generation();
    fields[4].y = Rat::int(-1);
    let checked = Case::example(ANOMALY)
        .edit(set_cell("sm_generation", "e_R_c", "Y", "-1"))
        .check();
    assert_matches_oracle(&checked, &fields);
    checked.assert_measure("grav_u1", "value", Rat::int(-2));
    checked.assert_class("su2_su2_u1", "conditional_result");
}

#[test]
#[ignore = "spec: Phase 2 — exact_rational: 32 seeded rescalings of every hypercharge still cancel"]
fn rescaled_hypercharges_still_cancel() {
    for seed in seeds() {
        let k = Gen::new(seed).nonzero_rat(9, 7);
        let mut fields = sm_generation();
        let mut edits = Vec::new();
        for w in &mut fields {
            w.y = w.y * k;
            edits.push(set_cell("sm_generation", w.label, "Y", &w.y.to_string()));
        }
        let checked = Case::example(ANOMALY).edit(Edit::chain(edits)).check();
        assert_matches_oracle(&checked, &fields);
    }
}

#[test]
#[ignore = "spec: Phase 2 — exact_rational: 32 seeded vector-like pairs keep every sum and the Witten parity"]
fn vector_like_pairs_still_cancel() {
    for seed in seeds() {
        let mut g = Gen::new(seed);
        let (d3, d2, a3) = *g.pick(REPS);
        let y = g.nonzero_rat(5, 6);
        let mut fields = sm_generation();
        let left = weyl("V_L", (d3, d2, a3), y);
        let right = weyl("V_R_c", (d3, d2, -a3), -y);
        fields.extend([left, right]);
        let checked = Case::example(ANOMALY)
            .edit(add_row("sm_generation", "V_L", &row_cells(&left)))
            .edit(add_row("sm_generation", "V_R_c", &row_cells(&right)))
            .check();
        assert_matches_oracle(&checked, &fields);
    }
}

#[test]
#[ignore = "spec: Phase 2 — exact_rational: 32 seeded lone chiral fermions conflict with the oracle residual"]
fn lone_chiral_fermions_conflict_with_the_oracle_residual() {
    for seed in seeds() {
        let mut g = Gen::new(seed);
        let rep = *g.pick(REPS);
        let extra = weyl("X_L", rep, g.nonzero_rat(5, 6));
        let mut fields = sm_generation();
        fields.push(extra);
        let checked = Case::example(ANOMALY)
            .edit(add_row("sm_generation", "X_L", &row_cells(&extra)))
            .check();
        assert_matches_oracle(&checked, &fields);
        checked.assert_class("grav_u1", "conflict");
    }
}

#[test]
#[ignore = "spec: Phase 2 — exact_rational: an extra (1, 2, 0) doublet passes every sum and fails Witten parity"]
fn witten_parity_catches_what_the_sums_miss() {
    let doublet = weyl("H_L", (1, 2, 0), Rat::ZERO);
    let mut fields = sm_generation();
    fields.push(doublet);
    let checked = Case::example(ANOMALY)
        .edit(add_row("sm_generation", "H_L", &row_cells(&doublet)))
        .check();
    for claim in ALL_SUMS {
        checked.assert_class(claim, "conditional_result");
    }
    checked.assert_conflict("su2_global_parity", ConflictKind::ExactWitness);
    checked.assert_measure("su2_global_parity", "residual", Rat::ONE);
    assert_matches_oracle(&checked, &fields);
}

#[test]
#[ignore = "spec: Phase 2 — exact_rational: a Y = 0 SU(2) quartet has 2 * T2 = 10 and keeps the Witten parity even"]
fn su2_quartet_keeps_witten_parity() {
    let (checked, fields) = with_su2_multiplet(4);
    let a = anomalies(&fields);
    assert!(
        a.su2_witten_index == 14 && a.witten_ok(),
        "HARNESS: oracle quartet index"
    );
    for claim in ALL_SUMS {
        checked.assert_class(claim, "conditional_result");
    }
    checked.assert_class("su2_global_parity", "conditional_result");
    checked.assert_measure("su2_global_parity", "residual", Rat::ZERO);
    assert_matches_oracle(&checked, &fields);
}

#[test]
#[ignore = "spec: Phase 2 — exact_rational: a Y = 0 SU(2) sextet has 2 * T2 = 35 and breaks the Witten parity"]
fn su2_sextet_breaks_witten_parity() {
    let (checked, fields) = with_su2_multiplet(6);
    let a = anomalies(&fields);
    assert!(
        a.su2_witten_index == 39 && !a.witten_ok(),
        "HARNESS: oracle sextet index"
    );
    for claim in ALL_SUMS {
        checked.assert_class(claim, "conditional_result");
    }
    checked.assert_conflict("su2_global_parity", ConflictKind::ExactWitness);
    checked.assert_measure("su2_global_parity", "residual", Rat::ONE);
    assert_matches_oracle(&checked, &fields);
}

#[test]
#[ignore = "spec: Phase 2 — exact_rational: a (1, 1, +1) singlet gives residuals (1, 1, 0, 0) until its partner restores zero"]
fn charged_singlet_and_its_partner() {
    let plus = weyl("S_L", (1, 1, 0), Rat::ONE);
    let minus = weyl("S_R_c", (1, 1, 0), -Rat::ONE);
    let one = Case::example(ANOMALY).edit(add_row("sm_generation", "S_L", &row_cells(&plus)));
    let lone = one.check();
    lone.assert_measure("grav_u1", "value", Rat::ONE);
    lone.assert_measure("u1_cubed", "value", Rat::ONE);
    lone.assert_measure("su2_su2_u1", "value", Rat::ZERO);
    lone.assert_measure("su3_su3_u1", "value", Rat::ZERO);
    let paired = one
        .edit(add_row("sm_generation", "S_R_c", &row_cells(&minus)))
        .check();
    let mut fields = sm_generation();
    fields.extend([plus, minus]);
    assert_matches_oracle(&paired, &fields);
}

#[test]
#[ignore = "spec: Phase 2 — exact_rational: reordering multiplets changes no verdict"]
fn reordering_multiplets_changes_nothing() {
    let base = Case::example(ANOMALY);
    let reversed = base.clone().edit(reverse_rows("sm_generation"));
    let reordered = reversed.check();
    assert_matches_oracle(&reordered, &sm_generation());
    assert_same_verdicts(&base.check(), &reordered, &[]);
    let flipped = Case::example(ANOMALY).edit(set_cell("sm_generation", "u_R_c", "Y", "2/3"));
    flipped
        .check()
        .assert_conflict("grav_u1", ConflictKind::ExactWitness);
    assert_same_verdicts(
        &flipped.check(),
        &flipped.clone().edit(reverse_rows("sm_generation")).check(),
        &[],
    );
}

#[test]
#[ignore = "spec: Phase 2 — exact_witness: V = 1 - 2t on the curved 2HDM path, so t = 6 gives -11 below -10 and t <= 5 does not"]
fn curved_path_witness_is_exact() {
    let base = Case::example(THDM);
    for t in [0, 1, 2, 5, 6, 7, 10, 40] {
        let v = thdm_v(thdm_path(Rat::int(t), 1));
        assert!(v == Rat::int(1 - 2 * t), "HARNESS: oracle path at t = {t}");
        let case = if t == 6 {
            base.clone()
        } else {
            base.clone().edit(replace_in(
                "curved_path_unbounded",
                "witness t := 6",
                &format!("witness t := {t}"),
            ))
        };
        let checked = case.check();
        if v < Rat::int(-10) {
            checked.assert_conflict("curved_path_unbounded", ConflictKind::ExactWitness);
        } else {
            checked.assert_not_class("curved_path_unbounded", "conflict");
        }
        checked.assert_measure("curved_path_unbounded", "value", v);
        if t == 6 {
            checked.assert_assumptions("curved_path_unbounded", &["math.bilinear_orbit_space"]);
        }
    }
}

#[test]
#[ignore = "spec: Phase 2 — exact_witness: the sign flip t - i -> t + i invalidates the witness"]
fn sign_flip_invalidates_the_witness() {
    let flipped =
        Case::example(THDM).edit(replace_in("thdm_counterexample", ":= -2 * t", ":= 2 * t"));
    let checked = flipped.check();
    checked.assert_not_class("curved_path_unbounded", "conflict");
    checked.assert_measure(
        "curved_path_unbounded",
        "value",
        thdm_v(thdm_path(Rat::int(6), -1)),
    );
    checked.assert_class("path_on_light_cone", "conditional_result");
}

#[test]
#[ignore = "spec: Phase 2 — exact_symbolic: the curved path lies on the light cone K1^2 + K2^2 + K3^2 = K0^2"]
fn curved_path_lies_on_the_light_cone() {
    let base = Case::example(THDM);
    base.check()
        .assert_class("path_on_light_cone", "conditional_result");
    let off = base.edit(replace_in("thdm_counterexample", ":= -1", ":= -2"));
    off.check()
        .assert_conflict("path_on_light_cone", ConflictKind::ExactWitness);
}

#[test]
#[ignore = "spec: Phase 2 — sos_certificate: the bounded control attains exactly -1/4, whatever looser bound is claimed"]
fn bounded_control_attains_minus_one_quarter() {
    let minimum = thdm_control_minimum(Rat::ZERO);
    assert!(
        minimum == rat(-1, 4) && thdm_control_v(rat(1, 2), Rat::ZERO) == minimum,
        "HARNESS: oracle control minimum"
    );
    let base = Case::example(THDM);
    let ok = base.check();
    ok.assert_class("control_bounded_below", "conditional_result");
    ok.assert_measure("control_bounded_below", "minimum", minimum);
    ok.assert_class("control_marginal_criterion", "conditional_result");

    // A looser claim still holds, but the reported minimum is the attained one, never the claimed bound.
    let loose = base
        .clone()
        .edit(replace_in("control_bounded_below", ">= -1/4", ">= -100"))
        .check();
    loose.assert_class("control_bounded_below", "conditional_result");
    loose.assert_measure("control_bounded_below", "minimum", minimum);

    let tighter = base.edit(replace_in("control_bounded_below", ">= -1/4", ">= -1/5"));
    let bad = tighter.check();
    bad.assert_conflict("control_bounded_below", ConflictKind::ExactWitness);
    bad.assert_measure("control_bounded_below", "minimum", minimum);
    let witness = bad.measure("control_bounded_below", "value");
    assert!(
        minimum <= witness && witness < rat(-1, 5),
        "SPEC-RED: witness value {witness} is not an attained value below -1/5"
    );
}

#[test]
#[ignore = "spec: Phase 2 — gaussian_ldlt: the two SM branches are separate comparisons to one measurement"]
fn muon_branches_are_separate_comparisons() {
    let exp = (Rat::dec("116592071.5"), Rat::dec("14.5"));
    let checked = Case::example(MUON).check();
    checked.assert_conflict(
        "muon_vs_dispersive_2020",
        ConflictKind::DeclaredBudgetExceeded,
    );
    checked.assert_measure("muon_vs_dispersive_2020", "residual", rat(523, 2));
    checked.assert_measure(
        "muon_vs_dispersive_2020",
        "chi2",
        gaussian_chi2(exp.0, exp.1, Rat::int(116_591_810), Rat::int(43)),
    );
    checked.assert_class("muon_vs_lattice_2025", "compared");
    checked.assert_measure("muon_vs_lattice_2025", "residual", rat(77, 2));
    checked.assert_measure(
        "muon_vs_lattice_2025",
        "chi2",
        gaussian_chi2(exp.0, exp.1, Rat::int(116_592_033), Rat::int(62)),
    );
    for name in ["muon_vs_dispersive_2020", "muon_vs_lattice_2025"] {
        checked.assert_assumptions(name, &["stat.gaussian_precession", "stat.gaussian_theory"]);
    }
}

#[test]
#[ignore = "spec: Phase 2 — gaussian_ldlt: joining both branches without a declared cross-dependence is refused"]
fn joining_both_branches_is_refused() {
    let checked = Case::example(MUON).check();
    checked.assert_blocked(
        "muon_vs_both_branches",
        RefusalReason::UnknownDatasetDependence,
    );
    checked.assert_class("muon_vs_dispersive_2020", "conflict");
    let single = Case::example(MUON).edit(replace_in(
        "muon_vs_both_branches",
        "joint(a_mu_sm_2020, a_mu_sm_2025)",
        "a_mu_sm_2025",
    ));
    let one = single.check();
    one.assert_not_blocked_for(
        "muon_vs_both_branches",
        RefusalReason::UnknownDatasetDependence,
    );
    one.assert_class("muon_vs_both_branches", "compared");
    one.assert_measure(
        "muon_vs_both_branches",
        "chi2",
        gaussian_chi2(
            Rat::dec("116592071.5"),
            Rat::dec("14.5"),
            Rat::int(116_592_033),
            Rat::int(62),
        ),
    );
}
