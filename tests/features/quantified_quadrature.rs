use plumb::check::{MemoryStore, Report, check};
use plumb::domain::{Disposition, Outcome, UnresolvedReason};
use plumb::runner::{RunOptions, run_check};
use plumb::syntax::span::SourceFile;

fn expect(report: &Report, name: &str, key: &str) {
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let finding = &report.findings[name];
    assert_eq!(finding.disposition.class_key(), key, "{finding:?}");
}

#[test]
fn quadrature_covers_the_box_and_can_certify_a_counterexample() {
    let source = SourceFile::new(
        "box.plumb",
        r#"
def angle(a, b) = 1 / integral(x in range(b, a), exp(x))
def tangent(a, b) = 0.5819767 - 0.9206736 * (a - 1) + 0.3386969 * b
claim error_bound: forall a in [0.995, 1.005], forall b in [0, 0.005],
  abs(tangent(a, b) - angle(a, b)) < 0.004
  by certified_quadrature
claim false_bound: forall a in [0.995, 1.005], forall b in [0, 0.005],
  abs(tangent(a, b) + 0.05 - angle(a, b)) < 0.004
  by certified_quadrature
claim interior_conflict: forall a in [0.1, 1],
  integral(x in range(0, a), exp(x)) < 1
  by certified_quadrature
claim reversed: forall a in [0, 1], integral(x in range(a, a - 1), exp(x)) < 0
  by certified_quadrature
claim singular: forall a in [0, 0], integral(x in range(a, 1), 1 / x) > 0
  by certified_quadrature
"#,
    );
    let report = check(&[source], &MemoryStore::default());
    expect(&report, "error_bound", "conditional_result");
    expect(&report, "false_bound", "conflict");
    expect(&report, "interior_conflict", "conflict");
    expect(&report, "reversed", "conditional_result");
    expect(&report, "singular", "unresolved");
    assert!(matches!(
        report.findings["singular"].disposition,
        Disposition::Evaluated {
            outcome: Outcome::Unresolved {
                reason: UnresolvedReason::BoundTooLoose,
                ..
            }
        }
    ));
}

#[test]
fn quadrature_stops_when_a_two_sided_enclosure_is_decided() {
    let source = SourceFile::new(
        "window.plumb",
        r#"
def area(k) = integral(x in range(0, 1), exp(k * x))
claim covers: forall k in [0.99, 1.01], abs(area(k) - 1.72) < 0.1
  by certified_quadrature
claim misses: forall k in [0.99, 1.01], abs(area(k) - 1.4) < 0.1
  by certified_quadrature
claim singular: abs(integral(x in range(0, 1), 1 / x) - 1) < 0.1
  by certified_quadrature
"#,
    );
    let report = check(&[source], &MemoryStore::default());
    expect(&report, "covers", "conditional_result");
    expect(&report, "misses", "conflict");
    expect(&report, "singular", "unresolved");
    let panels: usize = report.findings["covers"].measures["quadrature.panels"]
        .as_str()
        .unwrap()
        .parse()
        .unwrap();
    assert!(panels <= 16, "{panels} panels");
}

#[test]
fn flat_t1_acoustic_angle_has_a_certified_tangent_error_on_a_parameter_box() {
    let directory = tempfile::tempdir().unwrap();
    let entry = directory.path().join("theta.plumb");
    std::fs::write(
        &entry,
        r#"
import std.cosmology.lcdm

def tangent(h, b, bc) = 0.01041037 + 0.00299418 * (h - 0.672512) - 0.03771543 * (b - 0.02223208) + 0.01060092 * (bc - 0.14207901)
def flat_t1(h, b, bc) = flrw_acoustic_angle(camb_star(b, bc), b, bc, 3.046, h, 0)

claim theta_error: forall h in [0.67251199, 0.67251201], forall b in [0.02223207, 0.02223209], forall bc in [0.14207900, 0.14207902],
    abs(tangent(h, b, bc) - flat_t1(h, b, bc)) < 0.0000215
    by certified_quadrature
"#,
    ).unwrap();
    let report = run_check(&entry, RunOptions::default()).unwrap().report;
    expect(&report, "theta_error", "conditional_result");
}

#[test]
fn interval_enclosure_bisects_a_parameter_box_but_never_an_integral() {
    let source = SourceFile::new(
        "cells.plumb",
        r#"
claim positive: forall x in [0, 1], x^2 - x + 0.3 > 0
  by interval_enclosure
claim dips: forall x in [0, 1], x^2 - x + 0.2 > 0
  by interval_enclosure
claim touches: forall x in [0, 1], x * (1 - x) < 0.25
  by interval_enclosure
claim integral_box: forall a in [0.1, 1], integral(x in range(0, a), exp(x)) < 1
  by interval_enclosure
"#,
    );
    let report = check(&[source], &MemoryStore::default());
    expect(&report, "positive", "conditional_result");
    expect(&report, "dips", "conflict");
    expect(&report, "touches", "unresolved");
    let cells = |name: &str| {
        report.findings[name]
            .measures
            .get("enclosure.parameter_boxes")
            .cloned()
    };
    assert!(
        cells("positive").is_some_and(|n| n != "1"),
        "{:?}",
        report.findings["positive"]
    );
    assert!(cells("touches").is_some());
    assert_eq!(cells("integral_box"), None);
    assert!(
        !report.findings["integral_box"]
            .measures
            .keys()
            .any(|k| k.starts_with("quadrature.")),
        "{:?}",
        report.findings["integral_box"]
    );
}

#[test]
fn tiled_interval_enclosure_certifies_the_historical_cpl_gl8_error() {
    let source = SourceFile::new(
        "tiles.plumb",
        r#"
table tiles(lo, hi)
  | left => 0, 0.5
  | right => 0.5, 1
claim full_cover: forall r in tiles, forall x in [r["lo"], r["hi"]], x^2 - x + 0.3 > 0
  by interval_enclosure
claim counterexample: forall r in tiles, forall x in [r["lo"], r["hi"]], x < 0.75
  by interval_enclosure
claim empty_tile: forall r in tiles, forall x in [r["lo"], 0.25], x <= 1
  by interval_enclosure
"#,
    );
    let report = check(&[source], &MemoryStore::default());
    expect(&report, "full_cover", "conditional_result");
    expect(&report, "counterexample", "conflict");
    expect(&report, "empty_tile", "blocked");
    assert_eq!(
        report.findings["counterexample"].measures["counterexample.family_case"],
        "2"
    );

    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let entry = root.join("examples/cosmology/cpl_gl8_bernstein.plumb");
    let std_root = root.join("std");
    let report = run_check(
        &entry,
        RunOptions {
            std_root: Some(&std_root),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    for name in [
        "ellipse_tile_cover",
        "ellipse_right_half_plane",
        "cpl_ellipse_bound",
        "cpl_gl8_error_per_redshift",
    ] {
        expect(&report, name, "conditional_result");
    }
    let cells: usize = report.findings["cpl_ellipse_bound"].measures["enclosure.parameter_boxes"]
        .as_str()
        .unwrap()
        .parse()
        .unwrap();
    assert!(cells > 64);
    eprintln!("CPL Bernstein ellipse: {cells} parameter cells");
    assert!(
        report.findings["cpl_gl8_error_per_redshift"]
            .assumptions
            .assumptions["math.cpl_gl8_ellipse"]
            .discharged_by
            .is_some()
    );
    expect(&report, "too_small_ellipse_bound", "conflict");
    expect(&report, "missing_ellipse_tile", "blocked");
}

#[test]
fn cpl_age_and_early_distance_certify_the_gl8_rules() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let std_root = root.join("std");
    let options = RunOptions {
        std_root: Some(&std_root),
        cache: false,
        locked: true,
        ..RunOptions::default()
    };
    for (example, certificate) in [
        ("cpl_gl8_age.plumb", "historical_cpl_gl8_age_error"),
        (
            "cpl_gl8_early_distance.plumb",
            "historical_cpl_gl8_early_distance_error",
        ),
    ] {
        let entry = root.join("examples/cosmology").join(example);
        let report = run_check(&entry, options).unwrap().report;
        expect(&report, certificate, "conditional_result");
        for (claim, passed) in &report.expectations {
            assert!(passed, "{example}: {:?}", report.findings[claim]);
        }
        let pending: Vec<_> = report.findings[certificate]
            .assumptions
            .assumptions
            .iter()
            .filter(|(_, entry)| entry.discharged_by.is_none())
            .map(|(name, _)| name.as_str())
            .collect();
        assert_eq!(
            pending,
            [
                "math.bernstein_boundary_bound",
                "math.bernstein_chebyshev_moments"
            ],
            "{example}"
        );
    }
}

#[test]
fn a_quadrature_rule_and_its_integral_keep_their_shared_parameters_over_a_box() {
    // Two-point Gauss against the comoving distance of a running-vacuum background; the largest
    // relative error on the box is 1.23e-4, at om = 0.33, nu = -0.005.
    let rule = r#"
def e2(z, om, nu) = 1 + om / (1 - nu) * ((1 + z)^(3 * (1 - nu)) - 1)
def inverse_hubble(z, om, nu) = 1 / sqrt(e2(z, om, nu))
def gauss(lo, hi, om, nu) = (hi - lo) / 2 * (inverse_hubble((lo + hi) / 2 - (hi - lo) / 2 / sqrt(3), om, nu) + inverse_hubble((lo + hi) / 2 + (hi - lo) / 2 / sqrt(3), om, nu))
def chi(lo, hi, om, nu) = integral(u in range(lo, hi), inverse_hubble(u, om, nu))
claim rule_error: forall om in [0.27, 0.33], forall nu in [-0.005, 0.005],
  abs(gauss(0, 0.6304, om, nu) / chi(0, 0.6304, om, nu) - 1) <= BOUND
  by certified_quadrature
"#;
    let run = |bound: &str| {
        check(
            &[SourceFile::new("rule.plumb", rule.replace("BOUND", bound))],
            &MemoryStore::default(),
        )
    };
    expect(&run("1.3e-4"), "rule_error", "conditional_result");
    let below = run("1.2e-4");
    expect(&below, "rule_error", "conflict");
    let measures = &below.findings["rule_error"].measures;
    assert_eq!(
        measures["counterexample.om"].as_interval().unwrap().hi,
        "33/100"
    );
    assert_eq!(
        measures["counterexample.nu"].as_interval().unwrap().lo,
        "-1/200"
    );
}

#[test]
fn taylor_models_integrate_reversed_constant_limits() {
    // Over [1, 0] the integral of s * exp(x) is s * (1 - e); only a shared Taylor model in `s`
    // cancels it against s * (e - 1) below the interval width.
    let source = SourceFile::new(
        "reversed.plumb",
        r#"
def gap(s) = integral(x in range(1, 0), s * exp(x)) + s * (exp(1) - 1)
claim cancels: forall s in [1, 2], -1e-9 <= gap(s) <= 1e-9
  by certified_quadrature
claim negative: forall s in [1, 2], gap(s) <= -1e-9
  by certified_quadrature
claim singular: forall s in [1, 2], integral(x in range(1, 0), s / x) < 0
  by certified_quadrature
"#,
    );
    let report = check(&[source], &MemoryStore::default());
    expect(&report, "cancels", "conditional_result");
    expect(&report, "negative", "conflict");
    expect(&report, "singular", "unresolved");
}

#[test]
fn a_taylor_model_bounds_an_absolute_value_across_zero() {
    let source = SourceFile::new(
        "abs.plumb",
        r#"
def gap(s) = integral(x in range(0, 1), s * exp(x)) - s * (exp(1) - 1)
claim tiny: forall s in [1, 2], abs(gap(s)) <= 1e-9
  by certified_quadrature
claim large: forall s in [1, 2], abs(gap(s)) >= 1e-9
  by certified_quadrature
"#,
    );
    let report = check(&[source], &MemoryStore::default());
    expect(&report, "tiny", "conditional_result");
    expect(&report, "large", "conflict");
}
