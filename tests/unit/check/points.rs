use plumb::check::audit::{Audit, AuditMode};
use plumb::check::{
    MemoryStore, ParitySession, ParseCache, ParsedProgram, Report, audit_with_modules_and_fixed,
    check_with_lean_evidence, check_with_modules, parity_point_with_modules, prepare,
};
use plumb::domain::{Disposition, RefusalReason};
use plumb::runner::{lock_dir, run_parity};
use plumb::syntax::diag::Code;
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;
use std::fs;

const REFEREE: &str = r#"
assumption stat.instrument: StatisticalModel
role signal
measurement datum: signal = 0 +- 1
theory model { param x in [-10,10] predict signal = x }
compare probe: datum ~ model assuming stat.instrument accept chi2 <= 4 by consistency_graph
scope frozen { check probe }
scope direct { check probe: datum accept chi2 <= 4 }
"#;
const ALIAS: &str = "import referee (model as proposal)";

fn library(source: &str) -> BTreeMap<String, SourceFile> {
    BTreeMap::from([(
        "referee".into(),
        SourceFile::with_id(FileId(1), "referee.plumb", source),
    )])
}

fn parity(source: &str, values: &[(&str, &str)]) -> Report {
    parity_point_with_modules(
        &[SourceFile::new("candidate.plumb", ALIAS)],
        &library(source),
        &MemoryStore::default(),
        "proposal",
        "frozen",
        &values
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect(),
    )
}

#[test]
fn reuse_preserves_declared_bindings_and_recovers_after_a_bad_point() {
    let source = r#"
def sq(v: Dimensionless): Dimensionless = v^2
def apply(f: Function[Dimensionless, Dimensionless], x: Dimensionless): Dimensionless = f(x)
role signal
measurement datum: signal = 0 +- 1
theory model { param x in [-10,10] param y in [-10,10] predict signal = x + y }
compare probe: datum ~ model at y = apply(sq, 2) accept chi2 <= 4 by consistency_graph
scope frozen { check probe share witness with other }
scope other { check probe }
"#;
    let parsed = ParsedProgram::read(
        &[SourceFile::new("candidate.plumb", ALIAS)],
        &library(source),
        Some("frozen"),
        &mut ParseCache::default(),
    )
    .unwrap();
    let store = MemoryStore::default();
    let mut session = ParitySession::new("proposal", "frozen");
    for (x, y) in [("-2", "4"), ("0", "4"), ("-2", "3"), ("0", "4")] {
        let parameters = BTreeMap::from([("x".into(), x.into()), ("y".into(), y.into())]);
        let prepared = session.prepare_point(&parsed, &store, &parameters);
        if y == "3" {
            let errors = prepared.err().unwrap();
            assert!(
                errors
                    .iter()
                    .any(|d| d.message.contains("different domain"))
            );
            continue;
        }
        let prepared = prepared.unwrap();
        let audit = Audit {
            theory: "proposal",
            scope: "frozen",
            witness: Some(&parameters),
            fixed: None,
            mode: AuditMode::Parity,
        };
        let reused = check_with_lean_evidence(prepared, &Default::default(), Some(&audit));
        let fresh = parity(source, &[("x", x), ("y", y)]);
        assert_eq!(
            reused.findings["probe"].measures["chi2"],
            if x == "0" { "16" } else { "4" }
        );
        assert_eq!(reused.findings, fresh.findings);
        assert_eq!(reused.ir_sha256, fresh.ir_sha256);
    }
}

#[test]
fn named_parity_rebinds_every_point_and_matches_a_fresh_direct_score() {
    let dir = tempfile::tempdir().unwrap();
    let candidate = dir.path().join("candidate.plumb");
    let points = dir.path().join("points.json");
    fs::write(&candidate, ALIAS).unwrap();
    fs::write(dir.path().join("referee.plumb"), REFEREE).unwrap();
    lock_dir(dir.path()).unwrap();
    let run = |scope, json: &str| {
        fs::write(&points, json).unwrap();
        run_parity(&candidate, None, "proposal", scope, &points)
    };
    let batch = r#"[{"x":"2"},{"x":"4"},{"x":"2"}]"#;
    let named = run("frozen", batch).unwrap().points;
    let direct = run("direct", batch).unwrap().points;
    let fresh = run("frozen", r#"{"x":"4"}"#).unwrap().points;
    for (i, (outcome, chi2, log_l)) in [
        ("compared", "4", "-2"),
        ("conflict", "16", "-8"),
        ("compared", "4", "-2"),
    ]
    .into_iter()
    .enumerate()
    {
        let block = &named[i].blocks["probe"];
        assert_eq!(block.disposition, outcome, "{block:?}");
        assert_eq!(block.chi2.as_ref().unwrap(), chi2);
        assert_eq!(block.log_likelihood.as_ref().unwrap(), log_l);
        assert_eq!(block.chi2, direct[i].blocks["direct::probe"].chi2);
        assert!(block.assumptions.iter().any(|a| a == "stat.instrument"));
        assert!(!block.assumptions.iter().any(|a| a == "probe::box.x"));
    }
    assert_ne!(named[0].ir_sha256, named[1].ir_sha256);
    for (reused, initial) in [(&named[1], &fresh[0]), (&named[2], &named[0])] {
        assert_eq!(reused.ir_sha256, initial.ir_sha256);
        assert_eq!(reused.blocks, initial.blocks);
    }
    for invalid in [r#"{"x":"2 m"}"#, r#"{"x":"11"}"#, "{}"] {
        let later = run("frozen", &format!(r#"[{{"x":"2"}},{invalid}]"#)).unwrap_err();
        let first = run("frozen", invalid).unwrap_err();
        assert_eq!(later.exit_code(), 2);
        assert_eq!(later.to_string(), first.to_string());
    }
}

#[test]
fn a_local_role_coordinate_and_the_point_match_a_parameter_free_control() {
    let control = check_with_modules(
        &[SourceFile::new(
            "manual.plumb",
            r#"
role signal
measurement datum: signal = 0 +- 1
theory two { predict signal = 2 }
theory four { predict signal = 4 }
compare low: datum ~ two accept chi2 <= 4 by gaussian_ldlt
compare high: datum ~ four accept chi2 <= 4 by gaussian_ldlt
"#,
        )],
        &BTreeMap::new(),
        &MemoryStore::default(),
    );
    let source = r#"
role epoch
role signal(z: epoch)
measurement datum: signal = 0 +- 1
theory model { param x in [-10,10] predict signal(z) = x + z }
compare probe: datum ~ model at z = 1 accept chi2 <= 4 by consistency_graph
scope frozen { check probe }
"#;
    for (x, id) in [("1", "low"), ("3", "high")] {
        let report = parity(source, &[("x", x)]);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let actual = &report.findings["probe"];
        let reference = &control.findings[id];
        assert_eq!(
            actual.disposition.class_key(),
            reference.disposition.class_key()
        );
        for key in ["predicted", "residual", "chi2"] {
            assert_eq!(actual.measures[key], reference.measures[key]);
        }
    }
}

#[test]
fn a_named_contour_tests_the_supplied_point() {
    let source = r#"
role signal
assumption stat.published: StatisticalModel
inference endpt: signal {
  noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.published
}
theory model { param x in [-10,10] predict signal = x }
compare probe: endpt ~ model by exclusion_contour
scope frozen { check probe }
"#;
    for (x, outcome) in [("2", "compared"), ("4", "conflict")] {
        let report = parity(source, &[("x", x)]);
        let block = &report.findings["probe"];
        assert_eq!(block.disposition.class_key(), outcome, "{block:?}");
        assert!(block.assumptions.contains("stat.published"));
        assert!(!block.assumptions.contains("probe::box.x"));
    }
}

#[test]
fn named_points_keep_frozen_coordinates_and_check_the_coupled_domain() {
    let source = r#"
role signal: m
measurement datum: signal = 0 +- 1 m
theory model {
  param x in [-10,10] m
  param y in [-10,10] m
  where x <= y
  predict signal = x
}
compare probe: datum ~ model.signal at y = 0.003 km accept chi2 <= 4 by METHOD
scope frozen { share witness with other }
scope other { check probe }
"#;
    for method in ["consistency_graph", "gaussian_ldlt", "bounded_gaussian"] {
        let source = source.replace("METHOD", method);
        let run = |x, y| parity(&source, &[("x", x), ("y", y)]);
        let valid = run("2 m", "3 m");
        assert!(valid.diagnostics.is_empty(), "{:?}", valid.diagnostics);
        assert_eq!(valid.findings["probe"].measures["chi2"], "4");
        let outside = run("4 m", "3 m");
        assert!(matches!(
            outside.findings["probe"].disposition,
            Disposition::Blocked {
                reason: RefusalReason::DomainViolation,
                ..
            }
        ));
        let mismatch = run("2 m", "4 m");
        assert!(
            mismatch
                .diagnostics
                .iter()
                .any(|d| d.message.contains("different domain"))
        );
        for wrong in [
            run("2 m", "3 s"),
            parity(
                &source.replace("0.003 km", "3 s"),
                &[("x", "2 m"), ("y", "3 m")],
            ),
        ] {
            assert!(
                wrong
                    .diagnostics
                    .iter()
                    .any(|d| d.code == Code::DimensionMismatch)
            );
        }
    }
}

#[test]
fn only_the_selected_theory_gets_the_point_even_for_inherited_parameters() {
    let source = r#"
role signal
role reference
measurement a: signal = 0 +- 1
measurement b: reference = 1 +- 1
theory parent { param x in [-10,10] predict signal = x predict reference = x }
theory model extends parent {}
theory control extends parent {}
compare probe: a ~ joint(model) accept chi2 <= 4 by consistency_graph
compare independent: b ~ control at x = 1 accept chi2 <= 1 by gaussian_ldlt
scope frozen { check probe check independent }
"#;
    for x in ["2", "4"] {
        let report = parity(source, &[("x", x)]);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let control = &report.findings["independent"];
        assert_eq!(control.measures["chi2"], "0");
        assert_eq!(control.measures["predicted"], "1");
        assert_eq!(report.findings["probe"].measures["predicted"], x);
    }
}

#[test]
fn scoring_a_point_does_not_relax_a_graphs_frozen_judges() {
    for (judges, reason) in [
        ("", RefusalReason::IncompatibleConditioning),
        ("accept chi2 < 0", RefusalReason::IncompatibleConditioning),
        (
            "accept datum.chi2 <= -1",
            RefusalReason::IncompatibleConditioning,
        ),
        (
            "accept chi2 <= chi2",
            RefusalReason::IncompatibleConditioning,
        ),
        (
            "at x = 2 at x = 2 accept chi2 <= 4",
            RefusalReason::IncompatibleConditioning,
        ),
        (
            "witness x = 0 accept chi2 <= 4",
            RefusalReason::DomainViolation,
        ),
    ] {
        let source = REFEREE.replace("accept chi2 <= 4 by", &format!("{judges} by"));
        let report = parity(&source, &[("x", "2")]);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let block = &report.findings["probe"];
        assert!(
            matches!(block.disposition, Disposition::Blocked { reason: actual, .. } if actual == reason),
            "{judges}: {block:?}"
        );
        assert!(!block.measures.contains_key("chi2"));
    }
}

#[test]
fn a_named_graph_keeps_both_the_marginal_cut_and_joint_likelihood() {
    let source = r#"
role signal
measurement a: signal = 0 +- 1
measurement b: signal = 2 +- 1
theory model { param x in [-10,10] predict signal = x }
compare probe: a, b ~ model accept chi2 <= 100, a.chi2 <= 4 by consistency_graph
scope frozen { check probe }
"#;
    for (x, expected, score) in [("2", "compared", "4"), ("4", "conflict", "20")] {
        let report = parity(source, &[("x", x)]);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let block = &report.findings["probe"];
        assert_eq!(block.disposition.class_key(), expected, "{block:?}");
        assert_eq!(block.measures["chi2"], score);
    }
}

fn backend(source: &str, scope: &str) -> Result<Report, Vec<plumb::syntax::diag::Diagnostic>> {
    let audit = Audit {
        theory: "proposal",
        scope,
        witness: None,
        fixed: None,
        mode: AuditMode::BackendPoint,
    };
    let prepared = prepare(
        &[SourceFile::new("candidate.plumb", ALIAS)],
        &library(source),
        &MemoryStore::default(),
        Some(&audit),
    )?;
    Ok(check_with_lean_evidence(
        &prepared,
        &Default::default(),
        Some(&audit),
    ))
}

#[test]
fn named_backend_points_enclose_numerical_error_without_fitting_it() {
    for method in ["consistency_graph", "gaussian_ldlt", "bounded_gaussian"] {
        for (bounds, outcome) in [
            ("[2,2]", "compared"),
            ("[4,4]", "conflict"),
            ("[1,3]", "unresolved"),
        ] {
            let source = REFEREE
                .replace("consistency_graph", method)
                .replace("[-10,10]", bounds);
            let named = backend(&source, "frozen").unwrap();
            let direct = backend(&source, "direct").unwrap();
            let block = &named.findings["probe"];
            assert_eq!(block.disposition.class_key(), outcome, "{block:?}");
            assert_eq!(
                block.measures["chi2"],
                direct.findings["direct::probe"].measures["chi2"]
            );
            assert!(block.assumptions.contains("stat.instrument"));
            assert!(block.assumptions.contains("probe::box.x"));
        }
    }
    let frozen = REFEREE
        .replace("~ model", "~ model at x = 2")
        .replace("[-10,10]", "[1,3]");
    assert!(
        backend(&frozen, "frozen")
            .unwrap_err()
            .iter()
            .any(|d| d.message.contains("different domain"))
    );
}

#[test]
fn a_backend_graph_checks_marginal_only_cuts_without_profiling_error() {
    let source = r#"
role signal
measurement a: signal = 0 +- 1
measurement b: signal = 2 +- 1
theory model { param x in [1,3] predict signal = x }
compare probe: a, b ~ model accept a.chi2 <= 4 by consistency_graph
scope frozen { check probe }
"#;
    for (cut, outcome) in [
        ("9", "compared"),
        ("4", "unresolved"),
        ("0", "conflict"),
        ("-1", "blocked"),
    ] {
        let report = backend(&source.replace("<= 4", &format!("<= {cut}")), "frozen").unwrap();
        let block = &report.findings["probe"];
        assert_eq!(block.disposition.class_key(), outcome, "{block:?}");
        if outcome != "blocked" {
            let range = block.measures["a.chi2"].as_interval().unwrap();
            assert_eq!((range.lo.as_str(), range.hi.as_str()), ("1", "9"));
        }
    }
}

#[test]
fn a_seed_is_still_refinable_and_a_fix_is_still_binding() {
    let point = BTreeMap::from([("x".into(), "4".into())]);
    let run = |seed, fixed| {
        audit_with_modules_and_fixed(
            &[SourceFile::new("candidate.plumb", ALIAS)],
            &library(REFEREE),
            &MemoryStore::default(),
            "proposal",
            "frozen",
            seed,
            fixed,
        )
    };
    let seeded = run(Some(&point), None);
    assert_eq!(seeded.findings["probe"].measures["witness.x"], "0");
    let fixed = run(None, Some(&point));
    assert_eq!(fixed.findings["probe"].disposition.class_key(), "conflict");
    assert_eq!(fixed.findings["probe"].measures["at.x.fixed"], "4");
}
