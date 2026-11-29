use crate::support::Case;
use crate::support::edit::replace_in;
use plumb::domain::RefusalReason;
use plumb::syntax::diag::{Code, Severity};

const DESI: &str = "cosmology/desi_bao.plumb";
const ROTATION: &str = "cosmology/rotation_curve.plumb";

#[test]
#[ignore = "spec: Phase 4 — connectors: a reference-only artifact without bytes blocks its dependents as a missing asset"]
fn reference_only_artifact_is_a_missing_asset() {
    let checked = Case::example(DESI).without_bytes("desi_values").check();
    for name in ["desi_vs_synthetic_template", "desi_with_cdm"] {
        checked.assert_blocked_by(name, RefusalReason::MissingAsset, "desi_values");
    }
    checked.assert_class("free_ruler_scaling", "conditional_result");
    assert!(
        checked.report.coverage.first_blocked.is_some(),
        "SPEC-RED: coverage must record the first blocked obligation"
    );
}

#[test]
#[ignore = "spec: Phase 4 — connectors: every comparison over a missing table is blocked, none is silently skipped"]
fn missing_table_blocks_every_dependent() {
    let checked = Case::example(ROTATION).without_bytes("ngc3198").check();
    for name in ["ngc3198_baryons", "ngc3198_mond", "ngc3198_nfw"] {
        checked.assert_blocked(name, RefusalReason::MissingAsset);
    }
    let blocked = checked
        .report
        .coverage
        .counts
        .get("blocked")
        .copied()
        .unwrap_or(0);
    assert!(
        blocked == 3 && checked.report.coverage.total_obligations == 3,
        "SPEC-RED: coverage {:?} hides blocked obligations",
        checked.report.coverage
    );
}

#[test]
#[ignore = "spec: Phase 4 — connectors: a sha256 hole is a warning whose dependents are missing assets"]
fn hash_hole_is_a_warning_with_missing_asset_dependents() {
    let hole = Case::example(DESI).edit(replace_in(
        "desi_cov",
        "sha256 \"44791fc03bdffe0ba7318f7769e2cc60bae5209cfff179d11fc636bbf9f3d25f\"",
        "sha256 ?",
    ));
    let checked = hole.check();
    let diag = checked.assert_code(Code::HashHole);
    assert!(
        diag.severity == Severity::Warning,
        "SPEC-RED: a hash hole is a warning, not an error"
    );
    checked.assert_blocked("desi_vs_synthetic_template", RefusalReason::MissingAsset);
    checked.assert_class("free_ruler_scaling", "conditional_result");
}
