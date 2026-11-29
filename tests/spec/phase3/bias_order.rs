use crate::support::edit::{move_line_before, replace_in, swap_lines};
use crate::support::fixtures::{json, table_column};
use crate::support::generator::{Gen, seeds};
use crate::support::oracle::truncation_count;
use crate::support::{Case, Rat};
use plumb::domain::RefusalReason;

const SN: &str = "cosmology/sn_photometry.plumb";

fn m_b() -> Vec<Rat> {
    table_column(&json("sn.table.json"), "m_B")
}

#[test]
#[ignore = "spec: Phase 3 — bias order: selecting after the -0.012 mag transform keeps 7 supernovae, before it keeps 6"]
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

    let moved = base.edit(move_line_before(
        "sn_mag",
        "select    truncate",
        "transform x",
    ));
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
#[ignore = "spec: Phase 3 — bias order: 32 seeded transform offsets move the selection boundary exactly as the oracle"]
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
#[ignore = "spec: Phase 3 — bias order: the recorded bias stack follows the declared stage order"]
fn active_biases_follow_the_declared_order() {
    let base = Case::example(SN);
    let checked = base.check();
    let stack = &checked.finding("sn_vs_lcdm").active_biases;
    let want = [
        "sn_mag.transform",
        "sn_mag.shared",
        "sn_mag.host_dust",
        "sn_mag.noise",
        "sn_mag.select",
    ];
    assert!(
        stack.iter().map(String::as_str).eq(want),
        "SPEC-RED: active biases {stack:?}, expected {want:?}"
    );

    let swapped = base.edit(swap_lines(
        "sn_mag",
        "shared    zp_cal",
        "bounded   host_dust",
    ));
    let swapped_stack = swapped.check().finding("sn_vs_lcdm").active_biases.clone();
    let want_swapped = [
        "sn_mag.transform",
        "sn_mag.host_dust",
        "sn_mag.shared",
        "sn_mag.noise",
        "sn_mag.select",
    ];
    assert!(
        swapped_stack.iter().map(String::as_str).eq(want_swapped),
        "SPEC-RED: swapped active biases {swapped_stack:?}"
    );
}
