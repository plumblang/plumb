use plumb::check::{MemoryStore, Report, check};
use plumb::domain::{Disposition, Outcome, UnresolvedReason};
use plumb::runner::run_check_with_std;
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
    let report = run_check_with_std(&entry, None, None).unwrap().report;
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
