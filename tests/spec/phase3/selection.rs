use crate::support::edit::{delete_line, insert_after, replace, replace_in};
use crate::support::oracle::{larsson_bound, larsson_excess, larsson_threshold};
use crate::support::{Case, Rat, rat};
use plumb::domain::{ConflictKind, RefusalReason};

const BELL: &str = "quantum/bell_chsh.plumb";
const SN: &str = "cosmology/sn_photometry.plumb";
const JOINT: &str = "cosmology/joint_mean.plumb";
const ROTATION: &str = "cosmology/rotation_curve.plumb";

/// Weihs et al. 1998 ran at roughly 5% efficiency with a 6 ns coincidence window, so `eta = 1/20` is the
/// recorded value; every other `eta` below is a synthetic, conditional sweep of the same central S.
fn with_eta(eta: Rat) -> Case {
    let base = Case::example(BELL);
    if eta == rat(1, 20) {
        return base;
    }
    base.edit(replace(
        "def eta_weihs := 1/20",
        &format!("def eta_weihs := {eta}"),
    ))
}

#[test]
#[ignore = "spec: Phase 3 — selection: gaussian_ldlt cannot consume truncation on the observed magnitude"]
fn gaussian_ldlt_cannot_consume_truncation() {
    let base = Case::example(SN);
    base.check()
        .assert_blocked_by("sn_vs_lcdm", RefusalReason::UnconsumedBias, "sn_mag.select");
    let untruncated = base.edit(delete_line("sn_mag", "select    truncate"));
    let checked = untruncated.check();
    checked.assert_not_blocked_for("sn_vs_lcdm", RefusalReason::UnconsumedBias);
    checked.assert_class("sn_vs_lcdm", "compared");
}

#[test]
#[ignore = "spec: Phase 3 — bridges: an untruncated SN comparison against a bare theory with no bridge is a missing bridge"]
fn sn_theory_without_a_bridge_is_a_missing_bridge() {
    let unwired = Case::example(SN)
        .edit(delete_line("sn_mag", "select    truncate"))
        .edit(replace_in(
            "sn_vs_lcdm",
            "sn_mag ~ lcdm_mag_bridge",
            "sn_mag ~ lcdm_mag",
        ));
    unwired
        .check()
        .assert_blocked("sn_vs_lcdm", RefusalReason::MissingBridge);
}

#[test]
#[ignore = "spec: Phase 3 — selection: adding a truncation to a passing comparison blocks it by name; removing it restores the verdict"]
fn adding_a_truncation_blocks_and_removing_it_restores() {
    let base = Case::example(JOINT);
    let before = base.check();
    before.assert_class("anchor_1_alone", "compared");
    before.assert_measure("anchor_1_alone", "chi2", Rat::ZERO);
    let cut = base.clone().edit(insert_after(
        "anchor_1",
        "noise gaussian",
        "  select truncate observed x < 1",
    ));
    cut.check().assert_blocked_by(
        "anchor_1_alone",
        RefusalReason::UnconsumedBias,
        "anchor_1.select",
    );
    let restored = cut.edit(delete_line("anchor_1", "select truncate"));
    restored.check().assert_class("anchor_1_alone", "compared");
    assert!(
        restored.source() == base.source(),
        "HARNESS: restore edit did not round-trip"
    );
}

#[test]
#[ignore = "spec: Phase 3 — selection: a covariate mask is ignorable and keeps exactly the 7 radii beyond 2 kpc"]
fn covariate_mask_is_ignorable() {
    let checked = Case::example(ROTATION).check();
    for name in ["ngc3198_baryons", "ngc3198_mond", "ngc3198_nfw"] {
        checked.assert_not_blocked_for(name, RefusalReason::UnconsumedBias);
        checked.assert_measure(name, "n_selected", Rat::int(7));
    }
    checked.assert_conflict("ngc3198_baryons", ConflictKind::DeclaredBudgetExceeded);
    checked.assert_class("ngc3198_mond", "compared");
    checked.assert_class("ngc3198_nfw", "compared");
    checked.assert_assumptions("ngc3198_baryons", &["stat.gaussian_velocities"]);
    checked.assert_assumptions(
        "ngc3198_mond",
        &["ontology.mond_dynamics", "stat.gaussian_velocities"],
    );
    checked.assert_assumptions(
        "ngc3198_nfw",
        &["ontology.cold_dark_matter", "stat.gaussian_velocities"],
    );
    let latent = Case::example(ROTATION).edit(replace_in(
        "ngc3198_vlos",
        "select  mask covariate",
        "select  truncate latent",
    ));
    latent.check().assert_blocked_by(
        "ngc3198_baryons",
        RefusalReason::UnconsumedBias,
        "ngc3198_vlos.select",
    );
}

#[test]
#[ignore = "spec: Phase 3 — selection: postselected_bound compares at eta = 1/20, 400/473 and 401/473 and conflicts only above 400/463"]
fn larsson_threshold_is_exactly_four_hundred_over_four_seventy_three() {
    let (s, sigma, budget) = (Rat::dec("2.73"), rat(1, 50), Rat::int(5));
    assert!(
        larsson_threshold(s) == rat(400, 473),
        "HARNESS: oracle threshold"
    );
    // (eta, B(eta), (S - B) / sigma, exceeds the 5 sigma budget)
    let sweep = [
        (rat(1, 20), Rat::int(4), rat(-127, 2), false),
        (rat(400, 473), s, Rat::ZERO, false),
        (rat(401, 473), rat(1090, 401), rat(473, 802), false),
        (rat(401, 463), rat(1050, 401), rat(4473, 802), true),
    ];
    for (eta, bound, excess, conflicts) in sweep {
        assert!(
            larsson_bound(eta) == bound
                && larsson_excess(s, sigma, eta) == excess
                && (excess > budget) == conflicts,
            "HARNESS: oracle sweep at eta = {eta}"
        );
        let checked = with_eta(eta).check();
        checked.assert_blocked_by(
            "weihs_naive",
            RefusalReason::UnconsumedBias,
            "weihs_1998.select",
        );
        if conflicts {
            checked.assert_conflict(
                "weihs_efficiency_aware",
                ConflictKind::DeclaredBudgetExceeded,
            );
        } else {
            checked.assert_class("weihs_efficiency_aware", "compared");
        }
        checked.assert_measure("weihs_efficiency_aware", "bound", bound);
        checked.assert_measure("weihs_efficiency_aware", "excess", excess);
    }
}

#[test]
#[ignore = "spec: Phase 3 — selection: only an explicit fair-sampling assumption turns the naive bound into a conflict"]
fn fair_sampling_is_the_only_route_to_a_naive_conflict() {
    let base = Case::example(BELL);
    let checked = base.check();
    checked.assert_blocked_by(
        "weihs_naive",
        RefusalReason::UnconsumedBias,
        "weihs_1998.select",
    );
    checked.assert_conflict("weihs_fair_sampling", ConflictKind::DeclaredBudgetExceeded);
    checked.assert_assumptions(
        "weihs_fair_sampling",
        &[
            "ontology.local_realism",
            "regime.measurement_independence",
            "stat.fair_sampling",
            "stat.gaussian_chsh",
        ],
    );
    assert!(
        !checked
            .assumptions("weihs_naive")
            .contains("stat.fair_sampling"),
        "SPEC-RED: fair sampling leaked into the naive ledger"
    );
    let dropped = base.edit(delete_line(
        "weihs_fair_sampling",
        "assuming stat.fair_sampling",
    ));
    dropped.check().assert_blocked_by(
        "weihs_fair_sampling",
        RefusalReason::UnconsumedBias,
        "weihs_1998.select",
    );
}
