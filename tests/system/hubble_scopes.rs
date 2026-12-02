use plumb::runner::run_audit;
use std::fs;

#[test]
fn compressed_scope_blocks_accept_displaced_and_undisclosed_responses_as_declared() {
    // Independent fixed coordinates exercise the referee. These are synthetic
    // responses, not models of the expansion history.
    let directory = tempfile::tempdir().unwrap();
    let candidate = directory.path().join("candidate.plumb");
    let cases = [
        (
            "std.cosmology.hubble_backbone",
            "ladder",
            "sn.m_b_pantheon_plus = VALUE",
            "-19.252917112 mag",
            "-18 mag",
            "calibration.shoes_2022_baseline, calibration.sn_standardization",
            "predict sn.flow_magnitude = -28.5708047446 mag assuming regime.r22_kinematic_q0j0, calibration.sn_standardization",
        ),
        (
            "std.cosmology.hubble_companion_dovekie",
            "shoes_mb",
            "sn.m_b_pantheon_plus = VALUE",
            "-19.252917112 mag",
            "-18 mag",
            "calibration.shoes_2022_baseline, calibration.sn_standardization",
            "",
        ),
        (
            "std.cosmology.hubble_companion_h0dn",
            "h0dn_local",
            "h0dn.five_log10_h0 = VALUE",
            "5 mag * log10(73.4988)",
            "5 mag * log10(60)",
            "stat.h0dn_gls, stat.h0dn_range_projection",
            "predict sn.m_b_pantheon_plus = -19.2518 mag assuming stat.h0dn_gls, stat.h0dn_range_projection",
        ),
        (
            "std.cosmology.hubble_companion_growth",
            "growth_desi",
            "growth.desi_lrg2 = VALUE",
            "0.483623",
            "0.1",
            "regime.velocity_index, regime.shapefit_response",
            "",
        ),
        (
            "std.cosmology.hubble_companion_same_host",
            "paired_hosts",
            "local_ladder.ceph_minus_trgb(h) = VALUE",
            "0 mag",
            "-2 mag",
            "calibration.n4258_only, regime.paired_stellar_reduction",
            "",
        ),
        (
            "std.cosmology.hubble_companion_duality",
            "duality_tilt",
            "propagation.tilt = VALUE",
            "0",
            "1",
            "regime.flat_lcdm_background, regime.template_near_fiducial, ontology.cold_dark_matter",
            "",
        ),
    ];
    for (scope, block, prediction, centre, displaced, grants, other) in cases {
        for (value, expected) in [
            (centre, "compared"),
            (displaced, "conflict"),
            (centre, "blocked"),
        ] {
            let source = if expected == "blocked" {
                "import std.cosmology.hubble_companions\n\ntheory response {\n}\n".to_owned()
            } else {
                format!(
                    "import std.cosmology.hubble_companions\n\ntheory response {{\n  predict {} assuming {grants}\n  {other}\n}}\n",
                    prediction.replace("VALUE", value)
                )
            };
            fs::write(&candidate, source).unwrap();
            let run = run_audit(&candidate, None, None, "response", scope, None).unwrap();
            let finding = &run.report.findings[&format!("{scope}::{block}")];
            assert_eq!(
                finding.disposition.class_key(),
                expected,
                "{scope} {finding:?}"
            );
        }
    }
}
