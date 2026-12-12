use crate::support::edit::{append, move_line_before, replace_in, swap_lines};
use crate::support::fixtures::{json, table_column};
use crate::support::generator::{Gen, seeds};
use crate::support::oracle::truncation_count;
use crate::support::{Case, Rat};
use plumb::domain::{ConflictKind, RefusalReason};

const SN: &str = "cosmology/sn_photometry.plumb";

fn m_b() -> Vec<Rat> {
    table_column(&json("sn.table.json"), "m_B")
}

#[test]
fn selection_does_not_commute_with_the_transform() {
    let (offset, cut) = (Rat::dec("0.012"), Rat::dec("24.5"));
    let base = Case::example(SN);
    let after = base.check();
    after.assert_measure(
        "sn_vs_lcdm",
        "n_selected",
        Rat::int(truncation_count(&m_b(), offset, cut, true) as i128),
    );
    let h_after = after.ir_hash().to_string();

    let moved = base.edit(move_line_before("sn_mag", "select truncate", "transform x"));
    let before = moved.check();
    before.assert_measure(
        "sn_vs_lcdm",
        "n_selected",
        Rat::int(truncation_count(&m_b(), offset, cut, false) as i128),
    );
    assert!(
        before.ir_hash() != h_after,
        "SPEC-RED: moving `select` above `transform` kept the IR hash"
    );
    before.assert_blocked_by("sn_vs_lcdm", RefusalReason::UnconsumedBias, "sn_mag.select");
}

#[test]
fn transform_offset_moves_the_selection_boundary() {
    let cut = Rat::dec("24.5");
    for seed in seeds() {
        let offset = Rat::new(Gen::new(seed).int(-300, 300), 1000);
        let transform = shifted(offset);
        let case = if transform == "x - 0.012 mag" {
            Case::example(SN)
        } else {
            Case::example(SN).edit(replace_in("sn_mag", "x - 0.012 mag", &transform))
        };
        let expected = truncation_count(&m_b(), offset, cut, true) as i128;
        case.check()
            .assert_measure("sn_vs_lcdm", "n_selected", Rat::int(expected));
    }
}

/// `x - offset` with the offset spelled as an exact decimal quantity (offsets are multiples of 1/1000).
fn shifted(offset: Rat) -> String {
    let milli = (offset * Rat::int(1000)).num();
    let magnitude = format!("{}.{:03} mag", milli.abs() / 1000, milli.abs() % 1000);
    if milli < 0 {
        format!("x + {magnitude}")
    } else {
        format!("x - {magnitude}")
    }
}

#[test]
fn active_biases_follow_the_declared_order() {
    let base = Case::example(SN);
    let checked = base.check();
    let stack = &checked.finding("sn_vs_lcdm").active_biases;
    let want = [
        "sn_mag.transform",
        "sn_mag.shared.zp_cal",
        "sn_mag.host_dust",
        "sn_mag.noise",
        "sn_mag.select",
    ];
    assert!(
        stack.iter().map(String::as_str).eq(want),
        "SPEC-RED: active biases {stack:?}, expected {want:?}"
    );

    let swapped = base.edit(swap_lines("sn_mag", "shared zp_cal", "bounded host_dust"));
    let swapped_stack = swapped.check().finding("sn_vs_lcdm").active_biases.clone();
    let want_swapped = [
        "sn_mag.transform",
        "sn_mag.host_dust",
        "sn_mag.shared.zp_cal",
        "sn_mag.noise",
        "sn_mag.select",
    ];
    assert!(
        swapped_stack.iter().map(String::as_str).eq(want_swapped),
        "SPEC-RED: swapped active biases {swapped_stack:?}"
    );
}

#[test]
fn gaussian_model_biases_follow_the_compared_value() {
    let checked = Case::example("atomic/spectroscopy.plumb")
        .edit(append(
            "
inference stacked_observation: hydrogen.four_p_f1_split {
  value beyer_2017_four_p_split
}

prediction stacked_split: hydrogen.four_p_f1_split {
  value four_p_tabulation_sensitivity
  derived from four_p_tabulation_sensitivity
}

prediction central_only: hydrogen.four_p_f1_split {
  value 1367433300 Hz
  derived from four_p_tabulation_sensitivity
}

compare tight_budget: stacked_observation ~ joint(stacked_split)
  accept chi2 <= 1 / 10
  by gaussian_ldlt

compare central: beyer_2017_four_p_split ~ central_only
  accept chi2 <= 1
  by gaussian_ldlt

compare alternatives: beyer_2017_four_p_split ~ joint(stacked_split, central_only)
  by bounded_gaussian
",
        ))
        .check();

    let sampled = "measured_split_across_theory_variation";
    let stages = [
        "beyer_2017_four_p_split.noise",
        "four_p_tabulation_sensitivity.theory_variation",
    ];
    assert_eq!(
        checked.assert_class(sampled, "compared").active_biases,
        stages
    );
    let conflict = checked.assert_conflict("tight_budget", ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(conflict.active_biases, stages);
    for name in [sampled, "tight_budget"] {
        assert_eq!(
            checked.interval(name, "chi2"),
            crate::support::Interval::new(Rat::new(441, 1849), Rat::new(729, 1849))
        );
    }
    let central = checked.assert_class("central", "compared");
    assert_eq!(central.active_biases, [stages[0]]);
    checked.assert_measure("central", "chi2", Rat::new(576, 1849));
    let refused = checked.assert_blocked("alternatives", RefusalReason::UnknownDatasetDependence);
    assert_eq!(refused.active_biases, [stages[0]]);
}
