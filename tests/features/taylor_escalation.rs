use num_traits::Signed;
use plumb::check::Report;
use plumb::domain::{Disposition, Outcome, UnresolvedReason};
use plumb::evaluate::num::{q_from_str, q_rat};
use plumb::runner::{RunOptions, default_std_root, run_check};
use std::fmt::Write as _;
use std::fs;

// One pinned row, correlated with one of 98 padding rows, takes the validated path without the
// floating-point local proposal. The prediction is x plus a multiple of an identically zero term
// that plain intervals cannot cancel, so no box below the 64-box cap is narrow enough to decide.
fn checked(value: &str, sigma: &str, zero: &str) -> Report {
    checked_with("", value, sigma, zero)
}

fn checked_with(defs: &str, value: &str, sigma: &str, zero: &str) -> Report {
    let mut source = format!(
        "role near: Dimensionless
role fixed: Dimensionless
measurement a: near = {value} +- {sigma} {{}}
measurement b: fixed = 0 +- 1 {{}}
correlated pair: a, b cov 0.0000001
"
    );
    let mut padding = Vec::new();
    for i in 0..97 {
        writeln!(source, "measurement pad{i}: fixed = 0 +- 1 {{}}").unwrap();
        padding.push(format!("pad{i}"));
    }
    writeln!(
        source,
        "theory model {{
  x in [-1, 1]
{defs}
  predict near = x + {zero}
  predict fixed = 0
}}
compare agreement: a, b, {} ~ model
  accept a.chi2 <= 1
  by consistency_graph",
        padding.join(", ")
    )
    .unwrap();
    let candidate = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(candidate.path(), source).unwrap();
    let report = run_check(
        candidate.path(),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

#[test]
fn a_taylor_model_proposal_passes_the_ordinary_witness_check() {
    let report = checked("0.3", "0.000001", "1000 * (exp(x) * exp(-x) - 1)");
    let finding = &report.findings["agreement"];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Compared { .. }
            }
        ),
        "{finding:?}"
    );
    assert_eq!(finding.measures["search.escalation"], "taylor_model");
    let x = q_from_str(&finding.measures["witness.x"]).unwrap();
    assert!((x - q_rat(3, 10)).abs() < q_rat(1, 1_000_000));
}

#[test]
fn taylor_model_enclosures_exclude_every_undecided_box() {
    let report = checked("3", "0.000001", "1000 * (exp(x) * exp(-x) - 1)");
    let finding = &report.findings["agreement"];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated { outcome: Outcome::Conflict { witness, .. } }
                if witness.contains("certified block lower bound exceeds its budget")
        ),
        "{finding:?}"
    );
    assert_eq!(finding.measures["search.escalation"], "taylor_model");
}

fn unresolved(report: &Report) {
    let finding = &report.findings["agreement"];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    ..
                }
            }
        ),
        "{finding:?}"
    );
    assert_eq!(
        finding.measures["search.exhausted_cap"],
        "max_validated_boxes"
    );
    assert!(!finding.measures.contains_key("search.escalation"));
}

#[test]
fn no_taylor_model_encloses_a_logarithm_across_zero() {
    unresolved(&checked("3", "0.000001", "1000 * (ln(x) - ln(x))"));
}

#[test]
fn taylor_call_cache_preserves_polynomial_coefficients_and_partial_domains() {
    let defs = "  def exponential(t) = exp(t)\n  def logarithm(t) = ln(t)";
    let zero = "1000 * (exponential(x) * exponential(-x) - 1)";
    for (value, disposition) in [("0.3", "compared"), ("3", "conflict")] {
        let report = checked_with(defs, value, "0.000001", zero);
        let finding = &report.findings["agreement"];
        assert_eq!(finding.disposition.class_key(), disposition, "{finding:?}");
        assert_eq!(finding.measures["search.escalation"], "taylor_model");
    }
    unresolved(&checked_with(
        defs,
        "3",
        "0.000001",
        "1000 * (logarithm(x) - logarithm(x))",
    ));
}

// q^3 + q = x^3 + x has the root q = x. A root enclosed over a box drops its dependence on x;
// its Taylor model keeps it.
const ROOT: &str = "certified_root(q in range(-2, 2), q * q * q + q - x * x * x - x";

#[test]
fn a_taylor_model_root_proposes_a_passing_witness() {
    let report = checked("0.3", "0.001", &format!("10 * ({ROOT}) - x)"));
    let finding = &report.findings["agreement"];
    assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    assert_eq!(finding.measures["search.escalation"], "taylor_model");
}

#[test]
fn taylor_model_roots_exclude_every_undecided_box() {
    let report = checked("3", "0.001", &format!("1000 * ({ROOT}) - x)"));
    let finding = &report.findings["agreement"];
    assert_eq!(finding.disposition.class_key(), "conflict", "{finding:?}");
    assert_eq!(finding.measures["search.escalation"], "taylor_model");
}

#[test]
fn no_taylor_model_root_takes_a_logarithm_across_zero() {
    unresolved(&checked(
        "3",
        "0.001",
        &format!("1000 * ({ROOT} + ln(x) - ln(x)) - x)"),
    ));
}

// The witness check at a rejected proposal leaves the box cap as the reason.
#[test]
fn a_rejected_taylor_model_proposal_keeps_the_box_cap() {
    let report = checked("1.0000011", "0.000001", "1000 * (exp(x) * exp(-x) - 1)");
    unresolved(&report);
    assert_eq!(
        report.findings["agreement"].measures["search.exhausted_progress"],
        "64"
    );
}

// A definition with exact arguments that reaches x only inside its root is enclosed per box.
const SHIFTED: &str =
    "  def shifted(k) = certified_root(q in range(-2, 2), q * q * q + q - k * (x * x * x + x))";

#[test]
fn a_parameter_read_inside_a_root_definition_is_enclosed_per_box() {
    let pass = checked_with(SHIFTED, "0.3", "0.001", "10 * (shifted(1) - x)");
    let finding = &pass.findings["agreement"];
    assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    assert_eq!(finding.measures["search.escalation"], "taylor_model");
    let conflict = checked_with(SHIFTED, "3", "0.001", "1000 * (shifted(1) - x)");
    let finding = &conflict.findings["agreement"];
    assert_eq!(finding.disposition.class_key(), "conflict", "{finding:?}");
    assert_eq!(finding.measures["search.escalation"], "taylor_model");
}
