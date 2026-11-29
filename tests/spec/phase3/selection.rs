use crate::support::edit::{delete_line, insert_after, replace, replace_in};
use crate::support::oracle::{larsson_bound, larsson_threshold};
use crate::support::{Case, Rat, rat};
use plumb::domain::{ConflictKind, RefusalReason};

const BELL: &str = "quantum/bell_chsh.plumb";
const SN: &str = "cosmology/sn_photometry.plumb";
const JOINT: &str = "cosmology/joint_mean.plumb";
const ROTATION: &str = "cosmology/rotation_curve.plumb";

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
    checked.assert_not_class("sn_vs_lcdm", "blocked");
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
#[ignore = "spec: Phase 3 — selection: Weihs 1998 excludes local realism only for eta > 400/473"]
fn larsson_threshold_is_exactly_four_hundred_over_four_seventy_three() {
    let s = Rat::dec("2.73");
    assert!(
        larsson_threshold(s) == rat(400, 473),
        "HARNESS: oracle threshold"
    );

    let realistic = with_eta(rat(1, 20)).check();
    realistic.assert_blocked_by(
        "weihs_efficiency_aware",
        RefusalReason::UnconsumedBias,
        "weihs_1998.select",
    );

    let at = with_eta(rat(400, 473)).check();
    at.assert_blocked_by(
        "weihs_efficiency_aware",
        RefusalReason::UnconsumedBias,
        "weihs_1998.select",
    );
    at.assert_measure(
        "weihs_efficiency_aware",
        "bound",
        larsson_bound(rat(400, 473)),
    );

    let above = with_eta(rat(401, 473)).check();
    above.assert_conflict(
        "weihs_efficiency_aware",
        ConflictKind::DeclaredBudgetExceeded,
    );
    above.assert_measure(
        "weihs_efficiency_aware",
        "bound",
        larsson_bound(rat(401, 473)),
    );
    above.assert_measure("weihs_efficiency_aware", "bound", rat(1090, 401));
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
