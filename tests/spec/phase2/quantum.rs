use crate::support::edit::replace_in;
use crate::support::oracle::{chsh_vertex_max, dirac_bohr_bound, gaussian_chi2};
use crate::support::{Case, Rat, rat};
use plumb::domain::ConflictKind;

const BELL: &str = "quantum/bell_chsh.plumb";
const LAMB: &str = "quantum/lamb_shift.plumb";

#[test]
#[ignore = "spec: Phase 2 — exact_enumeration: the 16 local vertices bound |S| by 2, and a sign flip breaks it"]
fn local_vertices_bound_chsh_by_two() {
    let base = Case::example(BELL);
    let ok = base.check();
    ok.assert_class("local_realism_bound", "conditional_result");
    ok.assert_measure(
        "local_realism_bound",
        "value",
        chsh_vertex_max([1, 1, 1, -1]),
    );
    ok.assert_assumptions(
        "local_realism_bound",
        &["ontology.local_realism", "regime.measurement_independence"],
    );

    let all_plus = base.edit(replace_in(
        "chsh",
        "e00 + e01 + e10 - e11",
        "e00 + e01 + e10 + e11",
    ));
    let bad = all_plus.check();
    bad.assert_conflict("local_realism_bound", ConflictKind::ExactWitness);
    bad.assert_measure(
        "local_realism_bound",
        "value",
        chsh_vertex_max([1, 1, 1, 1]),
    );
}

#[test]
#[ignore = "spec: Phase 2 — exact_symbolic: |Phi+> saturates Tsirelson, which strictly exceeds the local bound"]
fn tsirelson_is_saturated_and_exceeds_local() {
    let base = Case::example(BELL);
    let ok = base.check();
    ok.assert_class("tsirelson_saturated", "conditional_result");
    ok.assert_class("tsirelson_exceeds_local", "conditional_result");
    ok.assert_assumptions(
        "tsirelson_exceeds_local",
        &[
            "ontology.hilbert_space_born_rule",
            "ontology.local_realism",
            "regime.measurement_independence",
        ],
    );

    let classical = base.edit(replace_in(
        "quantum_mechanics",
        "def chsh_max := 2 * sqrt(2)",
        "def chsh_max := 2",
    ));
    let bad = classical.check();
    bad.assert_class("tsirelson_saturated", "conflict");
    bad.assert_class("tsirelson_exceeds_local", "conflict");
}

#[test]
#[ignore = "spec: Phase 2 — published_null_test: Hensen 2015 rejects locality at 5% but not at 1%, never as an exact witness"]
fn hensen_rejects_at_five_percent_but_not_one() {
    let checked = Case::example(BELL).check();
    checked.assert_conflict(
        "hensen_excludes_local_at_5pct",
        ConflictKind::DeclaredBudgetExceeded,
    );
    checked.assert_measure("hensen_excludes_local_at_5pct", "p_value", rat(39, 1000));
    checked.assert_class("hensen_excludes_local_at_1pct", "compared");
    checked.assert_measure("hensen_excludes_local_at_1pct", "p_value", rat(39, 1000));
    checked.assert_assumptions(
        "hensen_excludes_local_at_5pct",
        &[
            "ontology.local_realism",
            "regime.measurement_independence",
            "stat.memory_aware_null",
        ],
    );

    let threshold = Case::example(BELL).edit(replace_in(
        "hensen_excludes_local_at_5pct",
        ">= 0.05",
        ">= 0.039",
    ));
    threshold
        .check()
        .assert_class("hensen_excludes_local_at_5pct", "compared");
}

#[test]
#[ignore = "spec: Phase 2 — gaussian_ldlt: pure Coulomb-Dirac predicts a zero Lamb interval and conflicts with 1057.845(9) MHz"]
fn dirac_lamb_interval_is_zero_and_conflicts() {
    let obs = Rat::dec("1057.845");
    let base = Case::example(LAMB);
    let checked = base.check();
    checked.assert_conflict("lamb_vs_dirac", ConflictKind::DeclaredBudgetExceeded);
    checked.assert_measure("lamb_vs_dirac", "predicted", Rat::ZERO);
    checked.assert_measure("lamb_vs_dirac", "residual", obs);
    checked.assert_measure(
        "lamb_vs_dirac",
        "chi2",
        gaussian_chi2(obs, Rat::dec("0.009"), Rat::ZERO, Rat::ZERO),
    );
    checked.assert_assumptions(
        "lamb_vs_dirac",
        &[
            "ontology.dirac_coulomb_point_nucleus",
            "regime.physical_level",
            "stat.gaussian_rf_line",
        ],
    );

    let wide = base.edit(replace_in(
        "lamb_2s_2p",
        "sigma := 0.009 MHz",
        "sigma := 300 MHz",
    ));
    let loose = wide.check();
    loose.assert_class("lamb_vs_dirac", "compared");
    loose.assert_measure(
        "lamb_vs_dirac",
        "chi2",
        gaussian_chi2(obs, Rat::int(300), Rat::ZERO, Rat::ZERO),
    );
}

#[test]
#[ignore = "spec: Phase 2 — finite_monotone_bound: Dirac binding energies recover Bohr within alpha^2 / (1 - alpha^2)"]
fn dirac_recovers_bohr_within_the_finite_bound() {
    let base = Case::example(LAMB);
    let ok = base.check();
    ok.assert_class("dirac_recovers_bohr", "conditional_result");
    ok.assert_measure("dirac_recovers_bohr", "bound", dirac_bohr_bound(rat(1, 2)));

    let too_tight = base.edit(replace_in(
        "dirac_recovers_bohr",
        "<= alpha^2 / (1 - alpha^2)",
        "<= alpha^4",
    ));
    too_tight
        .check()
        .assert_class("dirac_recovers_bohr", "conflict");
}

#[test]
#[ignore = "spec: Phase 2 — exact_symbolic: 2S_1/2 and 2P_1/2 are degenerate because E_D depends on n and j only"]
fn two_s_and_two_p_are_degenerate() {
    let base = Case::example(LAMB);
    base.check()
        .assert_class("dirac_2s_2p_degenerate", "conditional_result");
    let l_dependent = base.edit(replace_in(
        "dirac_coulomb",
        "E_D(n, j + 1/2, alpha)",
        "E_D(n, j + 1/2 + l, alpha)",
    ));
    l_dependent
        .check()
        .assert_class("dirac_2s_2p_degenerate", "conflict");
}
