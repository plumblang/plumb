use plumb::check::{MemoryStore, Report, audit_with_modules, check, check_with_modules};
use plumb::domain::{
    AdmissionStatus, AuditStatus, Disposition, EmpiricalResult, ExecutionState, LimitMetric,
    Outcome, RefusalReason, UnresolvedReason,
};
use plumb::evidence::sha256_hex;
use plumb::report::render_terminal_summary;
use plumb::syntax::diag::{Code, Severity};
use plumb::syntax::parser::{dump, format, parse};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

fn entry(source: &str) -> SourceFile {
    SourceFile::new("proposal.plumb", source)
}

fn library(module: &str, source: &str) -> BTreeMap<String, SourceFile> {
    [(
        module.to_string(),
        SourceFile::with_id(FileId(1), format!("{module}.plumb"), source),
    )]
    .into()
}

fn clean(report: Report) -> Report {
    assert!(
        report
            .diagnostics
            .iter()
            .all(|d| d.severity != Severity::Error),
        "{:#?}",
        report.diagnostics
    );
    report
}

const REFEREE: &str = r#"
assumption regime.old : regime
assumption regime.extra : regime
assumption regime.bank : regime
role demo.length : m
role demo.control : m
role demo.anchor : m

theory base {
  param gain in [2, 2] m
  assume regime.old, regime.bank
  def scaled = gain
  predict demo.length = scaled assuming regime.extra
  predict demo.control = 4 m
  predict demo.anchor = 1 m assuming regime.old
}
measurement distance : demo.length = 2 +- 1 m {}
measurement control : demo.control = 4 +- 1 m {}
measurement anchor : demo.anchor = 1 +- 1 m {}
scope frozen {
  baseline base
  check distance: distance accept chi2 <= 1
  check control: control accept chi2 <= 1
  check anchor: anchor accept chi2 <= 1
}
"#;

const EXTENSION: &str = r#"
theory proposal extends base {
  override param gain in [1, 3] m
  override def scaled = gain + 0.25 m
  override predict demo.control = 4.25 m
  relax regime.old
}
"#;

fn audit(referee: &str, proposal: &str) -> Report {
    clean(audit_with_modules(
        &[entry(proposal)],
        &library("std.referee", referee),
        &MemoryStore::default(),
        "proposal",
        "frozen",
        None,
    ))
}

#[test]
fn scoped_extension_passes_and_is_priced() {
    let report = audit(REFEREE, EXTENSION);
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Consistent);
    assert_eq!(summary.complexity.free_parameters, 1);
    assert_eq!(summary.complexity.numeric_literals, 2);
    assert_eq!(summary.complexity.dropped_assumptions, 3);
    assert_eq!(summary.complexity.price, 6);
    for finding in report.findings.values() {
        assert_eq!(finding.disposition.class_key(), "compared");
        assert!(!finding.assumptions.contains("regime.old"));
        assert!(!finding.assumptions.contains("regime.extra"));
    }
}

#[test]
fn overrides_format_and_hash_deterministically() {
    let source = entry(&format!(
        "{REFEREE}{}",
        EXTENSION.replace(
            "override predict demo.control = 4.25 m",
            "override predict new_control {\n    demo.control = 4.25 m\n  }",
        )
    ));
    let parsed = parse(&source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let dumped = dump(&parsed.module);
    for declaration in [
        "(theory proposal (extends base)",
        "(override (param gain",
        "(override (def scaled",
        "(override (bridge proposal.new_control",
        "(relax regime.old)",
    ] {
        assert!(dumped.contains(declaration), "{dumped}");
    }
    let formatted = format(&parsed.module, &source);
    let formatted_source = entry(&formatted);
    let parsed_again = parse(&formatted_source);
    assert!(parsed_again.diagnostics.is_empty());
    assert_eq!(formatted, format(&parsed_again.module, &formatted_source));
    let report = clean(check(&[source], &MemoryStore::default()));
    let round_trip = clean(check(&[formatted_source], &MemoryStore::default()));
    assert_eq!(report.ir_sha256, round_trip.ir_sha256);
    let widened = clean(check(
        &[entry(&format!(
            "{REFEREE}{}",
            EXTENSION.replace("[1, 3]", "[1, 4]")
        ))],
        &MemoryStore::default(),
    ));
    assert_ne!(report.ir_sha256, widened.ir_sha256);
}

#[test]
fn widening_a_base_box_is_priced() {
    let report = audit(&REFEREE.replace("[2, 2]", "[1.5, 2.5]"), EXTENSION);
    assert_eq!(report.audit_summary.unwrap().complexity.free_parameters, 1);
}

#[test]
fn prices_widening_through_multiple_extensions() {
    let referee = r#"
role rate.observable
theory base { param rate in [0, 1] predict rate.observable = rate }
measurement measured : rate.observable = 0 +- 1 {}
scope frozen {
  baseline base
  limit free_parameters <= 0
  check test: measured accept chi2 <= 1
}
"#;
    for (proposal, price, expected) in [
        (
            "theory proposal extends base { override param rate: Dimensionless in [0, 2] }",
            1,
            AuditStatus::Consistent,
        ),
        (
            "theory proposal extends base { override param rate in [0, 2] }",
            1,
            AuditStatus::Consistent,
        ),
        (
            "theory wide extends base { override param rate in [0, 2] } theory proposal extends wide { override param rate in [0, 2] }",
            1,
            AuditStatus::Consistent,
        ),
        (
            "theory proposal extends base {}",
            0,
            AuditStatus::Consistent,
        ),
        (
            "theory wide extends base { override param rate in [0, 2] } theory proposal extends wide { override param rate in [0, 1/2] }",
            0,
            AuditStatus::Consistent,
        ),
        (
            "theory proposal extends base { override param rate in [1, 1] }",
            0,
            AuditStatus::Consistent,
        ),
        (
            "theory proposal extends base { override param rate in [2, 2] }",
            1,
            AuditStatus::Contradicted,
        ),
    ] {
        let summary = audit(referee, proposal).audit_summary.unwrap();
        assert_eq!(summary.complexity.free_parameters, price, "{proposal}");
        assert_eq!(
            summary.study_admission.status,
            if price == 0 {
                AdmissionStatus::WithinLimits
            } else {
                AdmissionStatus::Rejected
            },
            "{proposal}"
        );
        assert_eq!(summary.status, expected, "{proposal}");
    }
}

#[test]
fn a_fixed_value_only_changes_a_baseline_box_for_an_inherited_parameter() {
    let library = r#"
role signal
role control
measurement datum: signal = 6 +- 1
measurement local: control = 0 +- 1
theory family { predict control = 0 }
theory base extends family { param x in [0,1] predict signal = x }
scope frozen {
  baseline base
  limit price <= 1, free_parameters <= 0
  check probe: datum accept chi2 <= 1
}
"#;
    let linked = library.replace("scope frozen", "scope companion")
        + "scope frozen { share witness with companion check local: local accept chi2 <= 1 }";
    for lib in [library, &linked] {
        for (parent, name, bounds, free, literal) in [
            ("", "x", "[6,6]", 0, 1),
            ("", "y", "[6,6]", 0, 1),
            ("extends family", "x", "[6,6]", 0, 1),
            ("extends base", "x", "[6,6]", 1, 1),
            ("extends base", "y", "[6,6]", 0, 1),
            ("", "x", "[5,7]", 1, 0),
            ("", "y", "[5,7]", 1, 0),
        ] {
            let param = if parent == "extends base" && name == "x" {
                "override param"
            } else {
                "param"
            };
            let signal = if parent == "extends base" {
                "override predict"
            } else {
                "predict"
            };
            let control = if parent.is_empty() {
                "predict"
            } else {
                "override predict"
            };
            let proposal = format!(
                "theory proposal {parent} {{ {param} {name} in {bounds} {signal} signal = {name} {control} control = 0 }}"
            );
            let summary = audit(lib, &proposal).audit_summary.unwrap();
            assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{proposal}");
            assert_eq!(summary.complexity.numeric_literals, literal, "{proposal}");
            assert_eq!(summary.study_admission.limits.len(), 2);
            for limit in &summary.study_admission.limits {
                let expected = match limit.metric {
                    LimitMetric::FreeParameters => free,
                    LimitMetric::Price => free + literal,
                };
                assert_eq!(limit.actual, expected, "{proposal}");
            }
            assert_eq!(
                summary.study_admission.status == AdmissionStatus::WithinLimits,
                free == 0,
                "{proposal}"
            );
        }
    }
}

#[test]
fn a_sibling_extension_pays_for_widening_the_frozen_baseline_box() {
    let referee = r#"
role demo.x
theory family { param x in [0, 10] predict demo.x = x }
theory base extends family { override param x in [0, 1] }
measurement observed : demo.x = 0 +- 1 {}
scope frozen {
  baseline base
  limit free_parameters <= 0
  check test: observed accept chi2 <= 1
}
"#;
    for proposal in [
        "theory proposal extends family {}",
        "theory proposal extends base { override param x: Dimensionless in [0, 10] }",
    ] {
        let summary = audit(referee, proposal).audit_summary.unwrap();
        assert_eq!(summary.complexity.free_parameters, 1, "{proposal}");
        assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
        assert_eq!(summary.status, AuditStatus::Consistent, "{proposal}");
    }
}

#[test]
fn typed_and_untyped_parameter_overrides_retain_grants_only_for_narrower_boxes() {
    let referee = r#"
assumption regime.valid : regime
role demo.x
theory base { param x in [0, 1] predict demo.x = x assuming regime.valid }
inference observed : demo.x = 0 +- 1 { conditioned on fiducial requires regime.valid }
scope frozen { baseline base check test: observed accept chi2 <= 1 }
"#;
    for (proposal, status, price) in [
        (
            "theory proposal extends base { override param x: Dimensionless in [0, 1/2] }",
            AuditStatus::Consistent,
            0,
        ),
        (
            "theory proposal extends base { override param x in [0, 1/2] }",
            AuditStatus::Consistent,
            0,
        ),
        (
            "theory proposal extends base { override param x: Dimensionless in [0, 10] }",
            AuditStatus::Incomplete,
            2,
        ),
        (
            "theory proposal extends base { override param x in [0, 10] }",
            AuditStatus::Incomplete,
            2,
        ),
    ] {
        let report = audit(referee, proposal);
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.status, status, "{proposal}");
        assert_eq!(summary.complexity.price, price, "{proposal}");
        if status == AuditStatus::Incomplete {
            assert!(matches!(
                &report.findings["frozen::test"].disposition,
                Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), .. }
                    if id == "regime.valid"
            ));
        }
    }
}

#[test]
fn widening_strips_prediction_grants_that_read_a_convention_or_table() {
    for (helper, read, method) in [
        (
            "convention shift : Dimensionless = base.p",
            "shift",
            "consistency_graph",
        ),
        (
            "table samples(v)\n  | first => base.p",
            r#"sum(r in samples, r["v"])"#,
            "gaussian_ldlt",
        ),
        (
            "table samples(v)\n  | first => base.p",
            r#"let samples = 0 in sum(r in samples, r["v"])"#,
            "gaussian_ldlt",
        ),
    ] {
        let widened = if method == "consistency_graph" {
            "compare widened : observed ~ proposal accept chi2 <= 1 by consistency_graph"
        } else {
            ""
        };
        let source = format!(
            r#"
assumption reg.valid : regime
role demo.output
{helper}
theory base {{ param p in [0, 1] predict demo.output = {read} assuming reg.valid }}
theory proposal extends base {{ override param p in [0, 3] }}
inference observed : demo.output = 0 +- 1 {{ conditioned on fiducial requires reg.valid }}
compare control : observed ~ base at p = 0 accept chi2 <= 1 by {method}
{widened}
compare widened_at : observed ~ proposal at p = 0 accept chi2 <= 1 by {method}
"#
        );
        let report = clean(check(&[entry(&source)], &MemoryStore::default()));
        assert_eq!(
            report.findings["control"].disposition.class_key(),
            "compared"
        );
        for name in ["widened_at"]
            .into_iter()
            .chain((!widened.is_empty()).then_some("widened"))
        {
            assert!(
                matches!(
                    &report.findings[name].disposition,
                    Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), .. }
                        if id == "reg.valid"
                ),
                "{name}: {:?}",
                report.findings[name].disposition
            );
        }
    }
}

#[test]
fn extra_vector_binders_read_theory_parameters() {
    let source = r#"
assumption reg.valid : regime
role demo.flux : mag
artifact flux_axes : Axes from "axis.json" rows 1
inference compressed : Vector[flux_axes, mag] {
  value 2 mag
  noise gaussian(sigma = 0.1 mag)
  conditioned on fiducial requires reg.valid
}
measurement raw : Vector[flux_axes, mag] { value 2 mag noise gaussian(sigma = 0.1 mag) }
theory base { param k in [0, 1] mag param z in [0, 0] predict demo.flux(z, k) = k + z * 1 mag assuming reg.valid }
theory proposal extends base { override param k in [0, 3] mag }
theory wider_z extends base { override param z in [0, 3] }
compare control : compressed ~ base at k = 1 mag accept chi2 <= 1 by consistency_graph
compare coordinate_control : compressed ~ wider_z at k = 1 mag, z = 0 accept chi2 <= 1 by consistency_graph
compare widened : compressed ~ proposal accept chi2 <= 1 by consistency_graph
compare row_fit : raw ~ proposal at k = 0 mag, z = 0 accept chi2 <= 1 by consistency_graph
"#;
    let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"axis","items":[
      {"id":"row","role":"demo.flux","unit":"mag","coordinate":"z=1"}
    ]}"#;
    let mut store = MemoryStore::default();
    store.insert_path("axis.json", sha256_hex(axes), axes.to_vec());
    let report = clean(check(&[entry(source)], &store));
    assert_eq!(
        report.findings["control"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        report.findings["coordinate_control"]
            .disposition
            .class_key(),
        "compared"
    );
    assert!(matches!(
        &report.findings["widened"].disposition,
        Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), .. }
            if id == "reg.valid"
    ));
    let finding = &report.findings["row_fit"];
    assert_eq!(finding.disposition.class_key(), "conflict");
    let hits = finding.assumption_hitting_sets.as_ref().unwrap();
    assert!(hits.complete);
    assert_eq!(hits.sets, vec![vec!["row_fit::fixed.k"]]);
}

#[test]
fn a_row_coordinate_shadows_values_but_not_calls() {
    let source = r#"
assumption reg.valid : regime
role demo.flux : mag
artifact flux_axes : Axes from "axis.json" rows 1
inference compressed : Vector[flux_axes, mag] {
  value 1 mag
  noise gaussian(sigma = 0.1 mag)
  conditioned on fiducial requires reg.valid
}
measurement raw : Vector[flux_axes, mag] { value 1 mag noise gaussian(sigma = 0.1 mag) }
theory base {
  param k in [0, 1] mag
  def z() = k
  predict demo.flux(z) = z() assuming reg.valid
}
theory proposal extends base { override param k in [0, 3] mag }
compare control : compressed ~ base at k = 1 mag accept chi2 <= 1 by consistency_graph
compare widened : compressed ~ proposal accept chi2 <= 1 by consistency_graph
compare row_fit : raw ~ proposal at k = 0 mag accept chi2 <= 1 by consistency_graph
"#;
    let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"axis","items":[
      {"id":"row","role":"demo.flux","unit":"mag","coordinate":"z=2"}
    ]}"#;
    let mut store = MemoryStore::default();
    store.insert_path("axis.json", sha256_hex(axes), axes.to_vec());
    let report = check(&[entry(source)], &store);
    assert!(
        report.diagnostics.iter().any(|d| {
            d.code == Code::UnresolvedName && d.message.contains("`z` as a callable name")
        }),
        "{:?}",
        report.diagnostics
    );
    let distinct = source
        .replace("def z() = k", "def h() = k")
        .replace("= z()", "= h()");
    let report = clean(check(&[entry(&distinct)], &store));
    assert_eq!(report.findings["control"].measures["chi2"], "0");
    assert!(matches!(
        &report.findings["widened"].disposition,
        Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), .. }
            if id == "reg.valid"
    ));
    let finding = &report.findings["row_fit"];
    assert_eq!(finding.disposition.class_key(), "conflict");
    let hits = finding.assumption_hitting_sets.as_ref().unwrap();
    assert!(hits.complete);
    assert_eq!(hits.sets, vec![vec!["row_fit::fixed.k"]]);
}

#[test]
fn qualified_parameters_do_not_read_unrelated_model_bindings() {
    let source = r#"
role demo.length : m
role demo.duration : s
measurement length : demo.length = 3 +- 0.1 m
measurement duration : demo.duration = 3 +- 0.1 s
theory other_base { def p() = 0 m def response() = p }
theory other extends other_base { override param p in [0, 0] m }
theory base {
  param p in [3, 3] s
  param z in [1, 1]
  predict demo.length = RESPONSE
  predict demo.duration = base.p
}
theory proposal extends base {}
compare foreign : length ~ proposal at p = 3 s accept chi2 <= 1 by METHOD
compare ancestor : duration ~ proposal at p = 3 s accept chi2 <= 1 by METHOD
"#;
    for method in ["gaussian_ldlt", "consistency_graph"] {
        for response in [
            "other.p",
            "other.p()",
            "other.response()",
            "deriv(z, z * other.p)",
        ] {
            let source = source
                .replace("METHOD", method)
                .replace("RESPONSE", response);
            let report = clean(check(&[entry(&source)], &MemoryStore::default()));
            let ancestor = &report.findings["ancestor"];
            assert_eq!(ancestor.disposition.class_key(), "compared", "{method}");
            assert_eq!(ancestor.measures["chi2"], "0", "{method}");
            let foreign = &report.findings["foreign"];
            assert!(
                matches!(
                    foreign.disposition.class_key(),
                    "unassessed" | "unresolved" | "blocked"
                ),
                "{method}, {response}: {foreign:?}"
            );
            assert!(!foreign.measures.contains_key("chi2"));
        }
    }
}

#[test]
fn fixed_predictions_follow_parameter_replacements_through_ancestor_helpers() {
    let source = r#"
role lab.signal
role lab.adjusted
measurement raw : lab.signal = 3 +- 0.1
measurement adjusted : lab.adjusted = 3 +- 0.1
theory root {
  param cap in [0, 3]
  def helper = cap
  predict lab.signal = RESPONSE
  predict lab.adjusted(cap) = cap + root.cap
}
theory base extends root { override def cap = 3 }
theory selected extends base {}
theory changed extends base { override def cap = 2 }
theory guarded extends base { override def cap when 1 < 0 = 3 }
compare matches : raw ~ selected accept chi2 <= 1 by METHOD
compare mismatch : raw ~ changed accept chi2 <= 1 by METHOD
compare outside : raw ~ guarded accept chi2 <= 1 by METHOD
compare stale : raw ~ selected at cap = 2 accept chi2 <= 1 by METHOD
compare coordinate : adjusted ~ changed at cap = 1 accept chi2 <= 1 by METHOD
"#;
    for method in ["gaussian_ldlt", "bounded_gaussian", "consistency_graph"] {
        for response in ["root.cap", "root.helper", "cap"] {
            let source = source
                .replace("RESPONSE", response)
                .replace("METHOD", method);
            let report = clean(check(&[entry(&source)], &MemoryStore::default()));
            let pass = &report.findings["matches"];
            let conflict = &report.findings["mismatch"];
            assert_eq!(
                pass.disposition.class_key(),
                "compared",
                "{method}, {response}: {pass:?}"
            );
            assert_eq!(pass.measures["chi2"], "0");
            let coordinate = &report.findings["coordinate"];
            assert_eq!(
                coordinate.disposition.class_key(),
                "compared",
                "{method}: {coordinate:?}"
            );
            assert_eq!(coordinate.measures["chi2"], "0");
            assert_eq!(
                conflict.disposition.class_key(),
                "conflict",
                "{method}, {response}: {conflict:?}"
            );
            if method == "consistency_graph" {
                assert_eq!(
                    conflict.measures["chi2_min"].as_interval().unwrap().lo,
                    "100"
                );
            } else {
                assert_eq!(conflict.measures["chi2"], "100");
                assert_eq!(conflict.measures["predicted"], "2");
            }
            for (name, reason, fragment) in [
                (
                    "outside",
                    RefusalReason::DomainViolation,
                    "domain guard failed for `cap`",
                ),
                (
                    "stale",
                    RefusalReason::IncompatibleConditioning,
                    "`at cap` binds no parameter",
                ),
            ] {
                let f = &report.findings[name];
                assert!(
                    matches!(&f.disposition, Disposition::Blocked { reason: actual, detail, .. }
                    if *actual == reason && detail.contains(fragment)),
                    "{method}, {response}: {f:?}"
                );
                assert!(!f.measures.contains_key("chi2"));
            }
        }
    }
}

#[test]
fn aliased_replacements_use_the_selected_scope_and_converted_bindings() {
    let models = library(
        "models",
        r#"
role lab.length : m
theory root {
  param cap in [0, 3] m
  def helper(offset: m) = cap
  predict lab.length = root.helper(100 m)
}
"#,
    );
    let source = r#"
import models (root as ancestor, lab.length as length)
measurement raw : length = 3 +- 0.1 m
theory base extends ancestor {
  param offset : m
  def shift = 1 m
  override def cap = offset + shift
}
theory selected extends base {
  override def shift = 50 cm
  override def helper(offset: m) = 0 m
}
compare supplied : raw ~ selected at offset = 250 cm accept chi2 <= 1 by METHOD
compare missing : raw ~ selected accept chi2 <= 1 by METHOD
"#;
    for method in ["gaussian_ldlt", "bounded_gaussian"] {
        let report = clean(check_with_modules(
            &[entry(&source.replace("METHOD", method))],
            &models,
            &MemoryStore::default(),
        ));
        let supplied = &report.findings["supplied"];
        assert_eq!(
            supplied.disposition.class_key(),
            "compared",
            "{method}: {supplied:?}"
        );
        assert_eq!(supplied.measures["predicted"], "3");
        let missing = &report.findings["missing"];
        assert!(
            matches!(&missing.execution, ExecutionState::Failed { error }
            if error.contains("`selected.offset` has no value")),
            "{method}: {missing:?}"
        );
        assert!(!missing.measures.contains_key("chi2"));
    }
}

#[test]
fn scoped_limits_use_replacements_in_converted_predictions() {
    let referee = r#"
role lab.length : m
assumption stat.source : statistical
inference result : lab.length {
  noise published_interval(lower = 1 m, upper = 3 m, level = 0.9) assuming stat.source
}
theory root {
  param cap in [0, 4] m
  def helper = cap
  predict lab.length = root.helper
}
scope frozen { check length: result by exclusion_contour }
"#;
    for (cm, expected) in [
        (150, EmpiricalResult::Agreement),
        (350, EmpiricalResult::Conflict),
    ] {
        let report = audit(
            referee,
            &format!("theory proposal extends root {{ override def cap = {cm} cm }}"),
        );
        assert_eq!(report.audit_summary.unwrap().empirical, expected);
    }
}

#[test]
fn a_parameter_fixed_again_accepts_inherited_empty_calls() {
    let source = r#"
role lab.signal
measurement raw : lab.signal = 3 +- 0.1
theory original { def cap() = 0 }
theory freed extends original {
  override param cap in [0, 3]
  def helper = cap()
  predict lab.signal = RESPONSE
}
theory selected extends freed { override def cap = 3 }
compare fixed : raw ~ selected accept chi2 <= 1 by METHOD
compare unbound : raw ~ freed accept chi2 <= 1 by METHOD
"#;
    for method in ["gaussian_ldlt", "bounded_gaussian"] {
        for response in ["freed.cap()", "freed.helper"] {
            let source = source
                .replace("RESPONSE", response)
                .replace("METHOD", method);
            let report = clean(check(&[entry(&source)], &MemoryStore::default()));
            let fixed = &report.findings["fixed"];
            assert_eq!(
                fixed.disposition.class_key(),
                "compared",
                "{method}, {response}: {fixed:?}"
            );
            assert_eq!(fixed.measures["chi2"], "0");
            let unbound = &report.findings["unbound"];
            assert_eq!(unbound.disposition.class_key(), "unassessed");
            assert!(!unbound.measures.contains_key("chi2"));
        }
    }
}

#[test]
fn ancestor_helpers_cannot_borrow_a_sibling_instance_or_its_cached_values() {
    let source = r#"
role lab.signal
measurement raw : lab.signal = 3 +- 0.1
theory root { param cap in [0, 3] def helper = cap }
def indirect = root.helper
theory sibling extends root { def read(z) = RESPONSE }
theory live extends root { predict lab.signal = root.helper + sibling.read(1) - 3 }
theory fixed extends live { override def cap = 3 }
compare bound : raw ~ live at cap = 3 accept chi2 <= 1 by METHOD
compare replaced : raw ~ fixed accept chi2 <= 1 by METHOD
"#;
    for method in ["gaussian_ldlt", "bounded_gaussian"] {
        for response in [
            "root.cap",
            "root.helper",
            "indirect",
            "deriv(z, z * root.helper)",
            "live.helper",
        ] {
            let source = source
                .replace("RESPONSE", response)
                .replace("METHOD", method);
            let report = clean(check(&[entry(&source)], &MemoryStore::default()));
            for name in ["bound", "replaced"] {
                let f = &report.findings[name];
                if response == "live.helper" {
                    assert_eq!(f.disposition.class_key(), "compared", "{method}: {f:?}");
                    assert_eq!(f.measures["chi2"], "0");
                } else {
                    assert_eq!(
                        f.disposition.class_key(),
                        "unassessed",
                        "{method}, {response}: {f:?}"
                    );
                    assert!(!f.measures.contains_key("chi2"));
                }
            }
        }
    }
}

#[test]
fn recursive_parameter_replacements_do_not_produce_scores() {
    let source = r#"
role lab.signal
measurement raw : lab.signal = 3 +- 0.1
theory root { param cap in [0, 3] def helper = cap predict lab.signal = root.cap }
theory selected extends root { override def cap = root.helper }
compare direct : raw ~ selected by gaussian_ldlt
compare boxed : raw ~ selected by bounded_gaussian
"#;
    let report = clean(check(&[entry(source)], &MemoryStore::default()));
    for name in ["direct", "boxed"] {
        let f = &report.findings[name];
        assert!(
            matches!(
                &f.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: UnresolvedReason::WorkLimit,
                        ..
                    }
                }
            ),
            "{f:?}"
        );
        assert!(!f.measures.contains_key("chi2"));
    }
}

#[test]
fn integrals_track_inputs_and_guards_of_parameter_replacements() {
    let source = r#"
role lab.signal
measurement raw : lab.signal = 3 +- 0.1
theory root {
  param cap in [0, 3]
  def helper = cap
  predict lab.signal = integral(t in range(1, 2), abs(t) * root.helper)
}
theory selected extends root {
  param level in [1, 2]
  param gate in [-1, 1]
  override def cap when gate > 0 = level
}
compare a_fit : raw ~ selected at level = 2, gate = 1 accept chi2 <= 1 by METHOD
compare b_miss : raw ~ selected at level = 1, gate = 1 accept chi2 <= 1 by METHOD
compare c_outside : raw ~ selected at level = 2, gate = -1 accept chi2 <= 1 by METHOD
"#;
    for method in ["gaussian_ldlt", "bounded_gaussian", "consistency_graph"] {
        let report = clean(check(
            &[entry(&source.replace("METHOD", method))],
            &MemoryStore::default(),
        ));
        assert_eq!(
            report.findings["a_fit"].disposition.class_key(),
            "compared",
            "{method}"
        );
        assert_eq!(
            report.findings["b_miss"].disposition.class_key(),
            "conflict",
            "{method}"
        );
        let outside = &report.findings["c_outside"];
        assert!(
            matches!(&outside.disposition, Disposition::Blocked {
                reason: RefusalReason::DomainViolation, detail, ..
            } if detail.contains("domain guard failed for `cap`")),
            "{method}: {outside:?}"
        );
        assert!(!outside.measures.contains_key("chi2"));
    }
}

#[test]
fn qualified_parameters_are_used_in_audits_and_derivatives() {
    let referee = r#"
role demo.x
measurement observed : demo.x = 3 +- 0.1 {}
theory base { param p in [0, 0] param z in [1, 1] predict demo.x = p }
scope frozen { baseline base check test: observed accept chi2 <= 1 }
"#;
    for response in ["proposal.p", "base.p", "deriv(z, z * base.p)"] {
        let proposal = format!(
            "theory proposal extends base {{ override param p in [0, 3] override predict demo.x = {response} }}"
        );
        let report = audit(referee, &proposal);
        let finding = &report.findings["frozen::test"];
        assert_eq!(finding.measures["witness.p"], "3", "{response}");
        assert_eq!(finding.measures["chi2"], "0", "{response}");
        let summary = report.audit_summary.unwrap();
        assert!(summary.unused_parameters.is_empty(), "{response}");
        assert_eq!(summary.status, AuditStatus::Accommodation, "{response}");
    }
}

#[test]
fn qualified_calls_read_freed_zero_argument_definitions() {
    let source = r#"
role demo.x
measurement observed : demo.x = 3 +- 0.1 {}
theory base { def p() = 0 predict demo.x = p() }
theory freed extends base { override param p in [0, 3] }
theory proposal extends freed { override predict demo.x = RESPONSE }
compare test : observed ~ proposal at p = 3 accept chi2 <= 1 by METHOD
"#;
    for method in ["gaussian_ldlt", "consistency_graph"] {
        for response in ["p()", "proposal.p()", "freed.p()"] {
            let source = source
                .replace("METHOD", method)
                .replace("RESPONSE", response);
            let report = clean(check(&[entry(&source)], &MemoryStore::default()));
            let finding = &report.findings["test"];
            assert_eq!(
                finding.disposition.class_key(),
                "compared",
                "{method}, {response}: {finding:?}"
            );
            assert_eq!(finding.measures["chi2"], "0", "{method}, {response}");
        }
    }
    let invalid = source
        .replace("METHOD", "gaussian_ldlt")
        .replace("RESPONSE", "proposal.p(3)");
    let report = check(&[entry(&invalid)], &MemoryStore::default());
    assert!(
        report.diagnostics.iter().any(|diagnostic| {
            diagnostic.code == Code::DimensionMismatch
                && diagnostic
                    .message
                    .contains("`proposal.p` takes 0 positional argument(s)")
        }),
        "{:#?}",
        report.diagnostics
    );
}

#[test]
fn a_new_member_shadow_revokes_theory_and_prediction_authority() {
    let referee = r#"
assumption regime.theory : regime
assumption regime.reviewed : regime
assumption regime.helper : regime
role demo.direct
role demo.indirect
role demo.unrelated
theory base {
  assume regime.theory
  def calibration() = 10
  def response() = calibration()
  predict demo.direct = calibration() assuming regime.reviewed
  predict demo.indirect = response() assuming regime.helper
  predict demo.unrelated = 10
}
measurement raw : demo.direct = 10 +- 1 {}
inference direct : demo.direct = 10 +- 1 { conditioned on fiducial requires regime.reviewed }
inference indirect : demo.indirect = 10 +- 1 { conditioned on fiducial requires regime.helper }
inference unrelated : demo.unrelated = 10 +- 1 { conditioned on fiducial requires regime.theory }
scope frozen {
  baseline base
  check raw: raw accept chi2 <= 1
  check direct: direct accept chi2 <= 1
  check indirect: indirect accept chi2 <= 1
  check unrelated: unrelated accept chi2 <= 1
}
"#;
    for (proposal, expected) in [
        ("theory proposal extends base {}", AuditStatus::Consistent),
        (
            "theory proposal extends base { override param calibration in [10, 10] }",
            AuditStatus::Incomplete,
        ),
        (
            "theory proposal extends base { override def calibration() = 10 }",
            AuditStatus::Incomplete,
        ),
    ] {
        let report = audit(referee, proposal);
        assert_eq!(report.audit_summary.unwrap().status, expected, "{proposal}");
        assert_eq!(
            report.findings["frozen::raw"].disposition.class_key(),
            "compared"
        );
        for (block, required) in [
            ("direct", "regime.reviewed"),
            ("indirect", "regime.helper"),
            ("unrelated", "regime.theory"),
        ] {
            let f = &report.findings[&format!("frozen::{block}")];
            if expected == AuditStatus::Incomplete {
                assert!(
                    matches!(&f.disposition, Disposition::Blocked {
                    reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), ..
                } if id == required),
                    "{proposal}: {f:?}"
                );
            } else {
                assert_eq!(f.disposition.class_key(), "compared");
            }
        }
    }
    let standalone = format!(
        "{referee}theory proposal extends base {{ override param calibration in [10, 10] }}\n\
         compare fixed_reading : raw ~ proposal at calibration = 10 accept chi2 <= 1 by gaussian_ldlt"
    );
    let report = clean(check(&[entry(&standalone)], &MemoryStore::default()));
    assert_eq!(
        report.findings["fixed_reading"].disposition.class_key(),
        "compared"
    );
}

#[test]
fn grouped_prediction_pricing_normalizes_sibling_role_reads() {
    let referee = r#"
role demo.a
role demo.b
theory base {
  predict pair {
    demo.a = 1
    demo.b = a
  }
}
measurement reading : demo.b = 3 +- 1 {}
scope frozen {
  baseline base
  limit price <= 0
  check test: reading accept chi2 <= 1
}
"#;
    for expr in ["3 * a", "a + a + a", "a() + a() + a()"] {
        let report = audit(
            referee,
            &format!(
                "theory proposal extends base {{ override predict pair2 {{ demo.a = 1\n demo.b = {expr} }} }}"
            ),
        );
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
        assert_eq!(summary.status, AuditStatus::Consistent, "{expr}");
        assert_eq!(summary.complexity.numeric_literals, 1, "{expr}");
    }
}

#[test]
fn a_theory_hash_commits_to_member_origins_and_prediction_and_grant_changes() {
    let referee = r#"
assumption regime.reviewed : regime
role demo.x
theory base { def fixed = 2 predict demo.x = fixed assuming regime.reviewed }
"#;
    let hash = |edits| {
        clean(check(
            &[entry(&format!(
                "{referee}theory proposal extends base {{ {edits} }}"
            ))],
            &MemoryStore::default(),
        ))
        .ir_sha256
    };
    let base = hash("");
    for edits in [
        "override def fixed = 2",
        "override predict demo.x = fixed assuming regime.reviewed",
        "relax regime.reviewed",
    ] {
        assert_ne!(hash(edits), base, "{edits}");
    }
}

#[test]
fn descendants_can_regrant_relaxed_premises_with_scope_permission() {
    let referee = r#"
assumption regime.reviewed : regime
role demo.x
theory base { predict demo.x = 1 assuming regime.reviewed }
inference reading : demo.x = 1 +- 1 { conditioned on fiducial requires regime.reviewed }
scope frozen {
  baseline base
  check test: reading accept chi2 <= 1
}
"#;
    let allowing = referee.replace("baseline base", "baseline base\n  allow regime.reviewed");
    for descendant in [
        "theory proposal extends relaxed { assume regime.reviewed }",
        "theory proposal extends relaxed { override predict demo.x = 1 assuming regime.reviewed }",
    ] {
        let proposal =
            format!("theory relaxed extends base {{ relax regime.reviewed }}\n{descendant}");
        let denied = audit(referee, &proposal).audit_summary.unwrap();
        assert_eq!(denied.status, AuditStatus::Incomplete);
        assert_eq!(denied.complexity.dropped_assumptions, 1);
        let allowed = audit(&allowing, &proposal).audit_summary.unwrap();
        assert_eq!(allowed.status, AuditStatus::Consistent);
        assert_eq!(allowed.complexity.dropped_assumptions, 0);
        assert_eq!(allowed.complexity.candidate_assumptions, 1);
    }
}

#[test]
fn a_repeated_relaxation_below_the_referee_revokes_its_theory_grants() {
    let referee = r#"
assumption reg.a : regime
assumption reg.b : regime
role demo.x
theory root { assume reg.a predict demo.x = 0 }
HISTORY
theory base extends PARENT { assume reg.a, reg.b }
inference observed : demo.x = 0 +- 1 { conditioned on fiducial requires reg.b }
scope frozen { baseline base check test: observed accept chi2 <= 1 }
"#;
    for (history, parent) in [
        ("", "root"),
        (
            "theory intermediate extends root { relax reg.a }",
            "intermediate",
        ),
    ] {
        let library = referee
            .replace("HISTORY", history)
            .replace("PARENT", parent);
        let unchanged = audit(&library, "theory proposal extends base {}");
        assert_eq!(
            unchanged.audit_summary.unwrap().status,
            AuditStatus::Consistent
        );
        let report = audit(&library, "theory proposal extends base { relax reg.a }");
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Incomplete
        );
        assert!(
            matches!(
                &report.findings["frozen::test"].disposition,
                Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), .. }
                    if id == "reg.b"
            ),
            "{history}"
        );
    }
}

#[test]
fn relaxed_prediction_grants_stay_withheld_in_descendants() {
    let referee = REFEREE
        .replace("assume regime.old, regime.bank", "assume regime.bank")
        .replace(
            "measurement control : demo.control = 4 +- 1 m {}",
            "inference control : demo.control = 4 +- 1 m { conditioned on base_model requires regime.bank }",
        )
        .replace(
            "measurement anchor : demo.anchor = 1 +- 1 m {}",
            "inference anchor : demo.anchor = 1 +- 1 m { conditioned on base_model requires regime.old }",
        );
    let report = audit(
        &referee,
        "theory relaxed extends base { relax regime.old }\ntheory proposal extends relaxed {}",
    );
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Incomplete);
    assert_eq!(summary.complexity.dropped_assumptions, 2);
    for (block, required) in [("anchor", "regime.old"), ("control", "regime.bank")] {
        let f = &report.findings[&format!("frozen::{block}")];
        assert!(
            matches!(&f.disposition, Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), ..
        } if id == required),
            "{f:?}"
        );
    }
}

#[test]
fn overriding_a_prediction_withholds_grants_of_arms_that_read_it() {
    let report = clean(check(
        &[entry(
            r#"
assumption regime.original : regime
role demo.a
role demo.b
theory base {
  predict baseline assuming regime.original {
    demo.a = 3
    demo.b = a + 1
  }
}
theory proposal extends base { override predict demo.a = 0 }
measurement raw : demo.b = 1 +- 1 {}
inference compressed : demo.b = 1 +- 1 {
  conditioned on base_model requires regime.original
}
compare sees_replacement : raw ~ proposal accept chi2 <= 1 by consistency_graph
compare loses_grant : compressed ~ proposal accept chi2 <= 1 by consistency_graph
"#,
        )],
        &MemoryStore::default(),
    ));
    let swapped = &report.findings["sees_replacement"];
    assert_eq!(swapped.disposition.class_key(), "compared");
    assert!(!swapped.assumptions.contains("regime.original"));
    assert!(matches!(
        report.findings["loses_grant"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            ..
        }
    ));
}

#[test]
fn selective_import_follows_theory_base_predictions_and_assumptions() {
    let library = library(
        "models",
        r#"
assumption regime.old : regime
role demo.x : m
theory base {
  def fixed() = 2 m
  predict demo.x = fixed() assuming regime.old
}
theory tuned extends base {
  override param fixed : m in [1, 3]
  relax regime.old
}
"#,
    );
    let report = clean(check_with_modules(
        &[entry(
            r#"
import models (tuned as selected)
theory child extends selected {}
measurement measured : models.demo.x = 2 +- 1 m {}
compare test : measured ~ child
  accept chi2 <= 1
  by consistency_graph
"#,
        )],
        &library,
        &MemoryStore::default(),
    ));
    assert_eq!(
        report.findings["test"].disposition.class_key(),
        "compared",
        "{report:?}"
    );
    assert!(!report.findings["test"].assumptions.contains("regime.old"));
}

#[test]
fn composition_contextual_words_remain_identifiers() {
    let source = r#"
def param(x) = x
def override(x) = x
def relax(x) = x
claim same : param(override(relax(1))) == 1 by exact_rational
"#;
    let report = clean(check(&[entry(source)], &MemoryStore::default()));
    assert_eq!(
        report.findings["same"].disposition.class_key(),
        "conditional_result"
    );
}

const CONFLICTS: &str = r#"
assumption obs.a : statistical
assumption obs.b : statistical
assumption obs.shared : statistical
assumption obs.irrelevant : statistical
role demo.a
role demo.b
role demo.c
measurement first : demo.a {
  value 3
  noise gaussian(sigma = 1) assuming obs.a, obs.shared
}
measurement second : demo.b {
  value 3
  noise gaussian(sigma = 1) assuming obs.b, obs.shared
}
measurement bystander : demo.c {
  value 0
  noise gaussian(sigma = 1) assuming obs.irrelevant
}
theory base {
  predict demo.a = 3
  predict demo.b = 0
  predict demo.c = 0
}
theory proposal extends base { override predict demo.a = 0 }
compare joint : first, second, bystander ~ proposal
  accept chi2 <= 1
  by consistency_graph
"#;

#[test]
fn minimal_assumption_sets_use_every_detected_core() {
    for (source, cores, sets) in [
        (
            CONFLICTS.to_string(),
            "first; second",
            vec![vec!["obs.shared"], vec!["obs.a", "obs.b"]],
        ),
        (
            CONFLICTS.replace("obs.b, obs.shared", "obs.b"),
            "first; second",
            vec![vec!["obs.a", "obs.b"], vec!["obs.b", "obs.shared"]],
        ),
        (
            CONFLICTS.replace("first, second, bystander", "first, bystander"),
            "first",
            vec![vec!["obs.a"], vec!["obs.shared"]],
        ),
        (
            CONFLICTS.replace(" assuming obs.b, obs.shared", ""),
            "first; second",
            vec![],
        ),
    ] {
        let report = clean(check(&[entry(&source)], &MemoryStore::default()));
        let finding = &report.findings["joint"];
        assert_eq!(finding.disposition.class_key(), "conflict");
        assert_eq!(finding.measures["conflict_cores"], cores);
        let hits = finding.assumption_hitting_sets.as_ref().unwrap();
        assert!(hits.complete);
        assert_eq!(hits.sets, sets);
        let expected = serde_json::json!({ "sets": sets, "complete": true });
        assert_eq!(
            serde_json::to_value(finding).unwrap()["assumption_hitting_sets"],
            expected
        );
        let terminal = render_terminal_summary(&report.to_audit_body(None));
        assert!(
            terminal.contains("Minimal assumption sets intersecting every detected conflict core")
        );
        if hits.sets.is_empty() {
            assert!(terminal.contains("empty assumption ledger"));
        }
    }
}

#[test]
fn hitting_sets_use_the_calibration_premises_each_core_depends_on() {
    let source = r#"
assumption calib.external : calibration
assumption calib.bystander : calibration
claim calibrated : 1 == 1 assuming calib.external by exact_rational
claim prior : 1 == 1 by exact_rational
claim side : 1 == 1 assuming calib.bystander by exact_rational
role demo.hard
role demo.quiet
inference hard : demo.hard = 3 +- 1 { HARD_LINEAGE }
inference quiet : demo.quiet = 0 +- 1 { derived from side }
theory base { predict demo.hard = 0 predict demo.quiet = 0 }
compare joint : hard, quiet ~ base accept chi2 <= 1 by consistency_graph
scope calibration { check prior after calibrated }
AFTER_SCOPE
"#;
    for (lineage, scope) in [
        ("derived from prior", ""),
        ("", "scope frozen { check prior check joint after prior }"),
    ] {
        let report = clean(check(
            &[entry(
                &source
                    .replace("HARD_LINEAGE", lineage)
                    .replace("AFTER_SCOPE", scope),
            )],
            &MemoryStore::default(),
        ));
        let finding = &report.findings["joint"];
        assert_eq!(finding.disposition.class_key(), "conflict");
        assert_eq!(finding.measures["conflict_cores"], "hard");
        assert!(finding.assumptions.contains("calib.external"));
        assert!(finding.assumptions.contains("calib.bystander"));
        assert_eq!(
            finding.measures["conflict_core.assumptions"],
            "calib.external"
        );
        let hits = finding.assumption_hitting_sets.as_ref().unwrap();
        assert!(hits.complete);
        assert_eq!(hits.sets, vec![vec!["calib.external"]]);
    }
}

#[test]
fn a_frozen_block_core_includes_its_after_premise() {
    let referee = r#"
assumption calib.external : calibration
claim calibrated : 1 == 1 assuming calib.external by exact_rational
role demo.x
measurement hard : demo.x = 3 +- 1 {}
theory base { predict demo.x = 0 }
scope frozen {
  baseline base
  check calibrated
  check hard: hard accept chi2 <= 1 after calibrated
}
"#;
    let report = audit(referee, "theory proposal extends base {}");
    let f = &report.findings["frozen::hard"];
    assert_eq!(f.disposition.class_key(), "conflict");
    assert_eq!(f.measures["conflict_core.assumptions"], "calib.external");
    assert_eq!(
        f.assumption_hitting_sets.as_ref().unwrap().sets,
        vec![vec!["calib.external"]]
    );
}

#[test]
fn a_fixed_binding_only_reaches_cores_that_read_its_parameter() {
    let source = r#"
role demo.hard
role demo.quiet
measurement hard : demo.hard = 3 +- 1 {}
measurement quiet : demo.quiet = 0 +- 1 {}
theory base { param p in [0, 3] def response() = p predict HARD predict demo.quiet = response() }
compare joint : hard, quiet ~ base at p = 0 accept chi2 <= 1 by consistency_graph
"#;
    for (arm, sets) in [
        ("demo.hard = 0", vec![]),
        ("demo.hard = response()", vec![vec!["joint::fixed.p"]]),
        ("demo.hard(p) = p", vec![vec!["joint::fixed.p"]]),
        ("demo.hard = base.response()", vec![vec!["joint::fixed.p"]]),
        ("demo.hard = base.p", vec![vec!["joint::fixed.p"]]),
    ] {
        let source = source.replace("HARD", arm);
        let report = clean(check(&[entry(&source)], &MemoryStore::default()));
        let f = &report.findings["joint"];
        assert_eq!(f.disposition.class_key(), "conflict");
        assert_eq!(f.measures["conflict_cores"], "hard");
        let hits = f.assumption_hitting_sets.as_ref().unwrap();
        assert!(hits.complete);
        assert_eq!(hits.sets, sets, "{arm}");
        if !sets.is_empty() {
            let control = source.replace("hard, quiet ~ base at p = 0", "hard ~ base at p = 3");
            let report = clean(check(&[entry(&control)], &MemoryStore::default()));
            assert_eq!(
                report.findings["joint"].disposition.class_key(),
                "compared",
                "{arm}"
            );
        }
    }
}

#[test]
fn fixed_parameter_reads_in_rule_arms_reach_the_conflict_core() {
    let source = r#"
role demo.input
role demo.output
measurement observed : demo.output = 3 +- 0.1 {}
theory base { param p in [0, 3] predict demo.input = 0 }
rule offset : (demo.input) -> demo.output = input + base.p
compare fixed : observed ~ base at p = 0 accept chi2 <= 1 by consistency_graph
compare control : observed ~ base at p = 3 accept chi2 <= 1 by consistency_graph
"#;
    let report = clean(check(&[entry(source)], &MemoryStore::default()));
    let finding = &report.findings["fixed"];
    assert_eq!(finding.disposition.class_key(), "conflict");
    assert_eq!(
        finding.measures["chi2_min"].as_interval().unwrap().lo,
        "900"
    );
    assert_eq!(
        finding.measures["conflict_core.assumptions"],
        "fixed::fixed.p"
    );
    let hits = finding.assumption_hitting_sets.as_ref().unwrap();
    assert!(hits.complete);
    assert_eq!(hits.sets, vec![vec!["fixed::fixed.p"]]);
    assert_eq!(
        report.findings["control"].disposition.class_key(),
        "compared"
    );
}

#[test]
fn convention_parameter_reads_in_rule_arms_reach_the_conflict_core() {
    let source = r#"
role demo.input
role demo.output
measurement observed : demo.output = 3 +- 0.1 {}
theory base { param p in [0, 3] predict demo.input = 0 }
convention shift : Dimensionless = base.p
rule offset : (demo.input) -> demo.output = input + shift
compare fixed : observed ~ base at p = 0 accept chi2 <= 1 by consistency_graph
compare control : observed ~ base at p = 3 accept chi2 <= 1 by consistency_graph
"#;
    let report = clean(check(&[entry(source)], &MemoryStore::default()));
    let finding = &report.findings["fixed"];
    assert_eq!(finding.disposition.class_key(), "conflict");
    let hits = finding.assumption_hitting_sets.as_ref().unwrap();
    assert!(hits.complete);
    assert_eq!(hits.sets, vec![vec!["fixed::fixed.p"]]);
    assert_eq!(
        report.findings["control"].disposition.class_key(),
        "compared"
    );
}

#[test]
fn sibling_arm_binders_shadow_parameters_only_when_called_with_arguments() {
    let source = r#"
role demo.helper
role demo.hard
measurement hard : demo.hard = 3 +- 0.1 {}
theory base {
  param p in [0, 3]
  predict response {
    demo.helper(p) = p
    demo.hard = RESPONSE
  }
}
compare joint : hard ~ base at p = 0 accept chi2 <= 1 by consistency_graph
"#;
    for (response, sets) in [
        ("helper", vec![vec!["joint::fixed.p"]]),
        ("helper(0)", vec![]),
    ] {
        let source = source.replace("RESPONSE", response);
        let report = clean(check(&[entry(&source)], &MemoryStore::default()));
        let finding = &report.findings["joint"];
        assert_eq!(finding.disposition.class_key(), "conflict", "{response}");
        let hits = finding.assumption_hitting_sets.as_ref().unwrap();
        assert!(hits.complete);
        assert_eq!(hits.sets, sets, "{response}");
    }
}

#[test]
fn theory_authority_accounts_for_unbound_prediction_binders() {
    let referee = r#"
assumption reg.valid : regime
convention p : Dimensionless = 0
role demo.helper
role demo.hard
theory base {
  assume reg.valid
  predict response {
    demo.helper(p) = p
    demo.hard = RESPONSE
  }
}
inference hard : demo.hard = 0 +- 1 { conditioned on fiducial requires reg.valid }
scope frozen { baseline base check test: hard accept chi2 <= 1 }
"#;
    let proposal = "theory proposal extends base { param p in [0, 3] }";
    for (response, dropped) in [("helper", 1), ("p", 1), ("helper(0)", 0)] {
        let report = audit(&referee.replace("RESPONSE", response), proposal);
        let finding = &report.findings["frozen::test"];
        assert_eq!(
            report.audit_summary.unwrap().complexity.dropped_assumptions,
            dropped,
            "{response}"
        );
        if dropped == 0 {
            assert_eq!(finding.measures["chi2"], "0", "{response}");
        } else {
            assert!(
                matches!(
                    &finding.disposition,
                    Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), .. }
                        if id == "reg.valid"
                ),
                "{response}: {finding:?}"
            );
        }
    }
    let scalar = referee
        .replace("RESPONSE", "0")
        .replace("hard : demo.hard", "hard : demo.helper");
    let report = audit(&scalar, proposal);
    assert_eq!(
        report.audit_summary.unwrap().complexity.dropped_assumptions,
        1
    );
    assert!(matches!(
        &report.findings["frozen::test"].disposition,
        Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), .. }
            if id == "reg.valid"
    ));
}

#[test]
fn a_bare_role_read_in_a_rule_revokes_shadowed_theory_authority() {
    let referee = r#"
assumption reg.valid : regime
convention p : Dimensionless = 0
role demo.helper
role demo.sibling
role demo.output
theory base {
  assume reg.valid
  predict response {
    demo.helper(p) = p
    demo.sibling = helper(0)
  }
}
rule derive : (demo.helper) -> demo.output = HELPER
inference observed : demo.output = 0 +- 1 { conditioned on fiducial requires reg.valid }
scope frozen { baseline base check test: observed accept chi2 <= 1 }
"#;
    let proposal = "theory proposal extends base { param p in [0, 3] }";
    let control = audit(&referee.replace("HELPER", "helper(0)"), proposal);
    assert_eq!(
        control.findings["frozen::test"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        control
            .audit_summary
            .unwrap()
            .complexity
            .dropped_assumptions,
        0
    );

    let report = audit(&referee.replace("HELPER", "helper"), proposal);
    assert_eq!(
        report.audit_summary.unwrap().complexity.dropped_assumptions,
        1
    );
    assert!(matches!(
        &report.findings["frozen::test"].disposition,
        Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), .. }
            if id == "reg.valid"
    ));
}

#[test]
fn a_scalar_arm_binder_can_read_an_accommodating_parameter() {
    let referee = r#"
role demo.x
measurement observed : demo.x = 3 +- 0.1 {}
theory base { predict demo.x = 0 }
scope frozen { baseline base check test: observed accept chi2 <= 1 }
"#;
    let proposal = r#"
theory proposal extends base { param p in [0, 3] override predict demo.x(p) = p }
"#;
    let report = audit(referee, proposal);
    assert_eq!(report.findings["frozen::test"].measures["witness.p"], "3");
    let summary = report.audit_summary.unwrap();
    assert!(summary.unused_parameters.is_empty());
    assert_eq!(summary.status, AuditStatus::Accommodation);
}

#[test]
fn a_discharged_premise_only_reaches_cores_that_use_it() {
    let referee = r#"
assumption math.support : mathematical
assumption math.side : mathematical
  states 1 == 1
claim identity : 1 == 1 discharges math.side assuming math.support by exact_rational
role demo.hard
role demo.quiet
inference hard : demo.hard = 3 +- 1 { HARD_REQUIRES }
inference quiet : demo.quiet = 0 +- 1 { conditioned on fiducial requires math.side }
theory base { predict demo.hard = 0 predict demo.quiet = 0 }
scope frozen {
  baseline base
  BLOCKS
}
"#;
    for (required, sets) in [
        ("", vec![]),
        (
            "conditioned on fiducial requires math.side",
            vec![vec!["math.side"], vec!["math.support"]],
        ),
    ] {
        for (blocks, id) in [
            (
                "check combined: hard, quiet accept chi2 <= 1",
                "frozen::combined",
            ),
            (
                "check hard_block: hard accept chi2 <= 1\n  check quiet_block: quiet accept chi2 <= 1",
                "frozen::global_joint",
            ),
        ] {
            let source = referee
                .replace("HARD_REQUIRES", required)
                .replace("BLOCKS", blocks);
            let report = audit(&source, "theory proposal extends base {}");
            let f = &report.findings[id];
            assert_eq!(f.disposition.class_key(), "conflict", "{id}");
            assert_eq!(f.measures["conflict_cores"], "hard", "{id}");
            assert!(
                f.assumptions.assumptions["math.side"]
                    .discharged_by
                    .is_some(),
                "{id}"
            );
            let hits = f.assumption_hitting_sets.as_ref().unwrap();
            assert!(hits.complete, "{id}");
            assert_eq!(hits.sets, sets, "{id}");
        }
    }
}

#[test]
fn hitting_set_output_cap_distinguishes_complete_and_truncated_searches() {
    for count in [32, 33] {
        let premises: Vec<_> = (0..count)
            .map(|index| format!("stat.a{index:02}"))
            .collect();
        let declarations = premises
            .iter()
            .map(|name| format!("assumption {name} : statistical\n"))
            .collect::<String>();
        let source = format!(
            "{declarations}role test\nmeasurement obs : test = 3 +- 1 {{ assuming {} }}\ntheory model {{ predict test = 0 }}\ncompare joint : obs ~ model accept chi2 <= 1 by consistency_graph",
            premises.join(", ")
        );
        let report = clean(check(&[entry(&source)], &MemoryStore::default()));
        let hits = report.findings["joint"]
            .assumption_hitting_sets
            .as_ref()
            .unwrap();
        assert_eq!(hits.complete, count == 32);
        assert_eq!(
            hits.sets,
            premises[..32]
                .iter()
                .map(|name| vec![name.clone()])
                .collect::<Vec<_>>()
        );
    }
}

#[test]
fn capped_hitting_sets_include_singletons_before_pairs() {
    let premises = |group| {
        (0..6)
            .map(|index| format!("obs.{group}{index}"))
            .chain(std::iter::once("obs.z".to_owned()))
            .collect::<Vec<_>>()
    };
    let (first, second) = (premises('a'), premises('b'));
    let declarations = first
        .iter()
        .chain(&second[..6])
        .map(|name| format!("assumption {name} : statistical\n"))
        .collect::<String>();
    let source = CONFLICTS
        .replace("assumption obs.shared : statistical", &declarations)
        .replace("obs.a, obs.shared", &first.join(", "))
        .replace("obs.b, obs.shared", &second.join(", "));
    let report = clean(check(&[entry(&source)], &MemoryStore::default()));
    let finding = &report.findings["joint"];
    assert_eq!(finding.measures["conflict_cores"], "first; second");
    let hits = finding.assumption_hitting_sets.as_ref().unwrap();
    assert!(!hits.complete);
    assert_eq!(hits.sets.len(), 32);
    assert_eq!(hits.sets[0], ["obs.z"]);
    assert!(
        hits.sets[1..]
            .iter()
            .all(|set| set.len() == 2 && !set.iter().any(|id| id == "obs.z"))
    );
}

#[test]
fn composition_refusals_are_actionable() {
    let prefix = r#"
assumption regime.absent : regime
assumption regime.granted : regime
role demo.x : m
role demo.absent : m
theory base {
  assume regime.granted
  param length in [1, 1] m
  def offset = 0 m
  predict demo.x = length + offset
}
"#;
    for (proposal, code, fragment, help) in [
        (
            "theory proposal extends nonexistent {}",
            Code::UnresolvedName,
            "nonexistent",
            "",
        ),
        (
            "theory a extends b {} theory b extends a {}",
            Code::DependencyCycle,
            "cycle",
            "",
        ),
        (
            "theory proposal extends base { override def nonexistent = 1 m }",
            Code::InvalidComposition,
            "cannot override `nonexistent`",
            "name an existing member",
        ),
        (
            "theory proposal extends base { override param nonexistent in [0, 1] m }",
            Code::InvalidComposition,
            "cannot override `nonexistent`",
            "name an existing member",
        ),
        (
            "theory proposal extends base { override predict demo.absent = 1 m }",
            Code::InvalidComposition,
            "cannot override `demo.absent`",
            "name an existing predicted role",
        ),
        (
            "theory proposal extends base { relax regime.absent }",
            Code::InvalidComposition,
            "do not grant it",
            "grant `regime.granted`",
        ),
        (
            "theory proposal extends base { relax regime.misspelled }",
            Code::InvalidComposition,
            "do not grant it",
            "grant `regime.granted`",
        ),
        (
            "theory proposal { relax regime.granted }",
            Code::InvalidComposition,
            "requires a parent theory",
            "theory Child extends Parent",
        ),
        (
            "theory proposal extends base { relax regime.granted override predict demo.x = 1 m assuming regime.granted }",
            Code::InvalidComposition,
            "both relaxes `regime.granted` and assumes it",
            "remove `relax regime.granted`",
        ),
        (
            "theory proposal extends base { override param length in [0, 2] s }",
            Code::DimensionMismatch,
            "length",
            "",
        ),
        (
            "theory proposal extends base { override param length : m in [0 s, 2 s] }",
            Code::DimensionMismatch,
            "bound",
            "",
        ),
        (
            "theory proposal extends base { override def offset = 0 s }",
            Code::DimensionMismatch,
            "offset",
            "",
        ),
        (
            "theory proposal extends base { override predict demo.x = 1 s }",
            Code::DimensionMismatch,
            "demo.x",
            "",
        ),
    ] {
        let report = check(
            &[entry(&format!("{prefix}{proposal}"))],
            &MemoryStore::default(),
        );
        assert!(
            report.diagnostics.iter().any(|d| d.code == code
                && d.message.contains(fragment)
                && (help.is_empty() || d.help.iter().any(|hint| hint.contains(help)))),
            "{proposal}: {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn scalar_prediction_binder_does_not_hide_a_def_call_dimension() {
    let source = r#"
role demo.length : m
role demo.reading : m
def z() = 1 s
theory base { predict demo.length = 1 m }
theory proposal extends base { override predict demo.length(z) = z() }
rule sample : (demo.length) -> demo.reading = length(0 m)
measurement observed : demo.reading = 1 +- 1 m {}
compare test : observed ~ proposal accept chi2 <= 1 by consistency_graph
"#;
    let report = check(&[entry(source)], &MemoryStore::default());
    assert!(
        report.diagnostics.iter().any(|diagnostic| {
            diagnostic.code == Code::UnresolvedName
                && diagnostic.message.contains("`z` as a callable name")
        }),
        "{:?}",
        report.diagnostics
    );
    let unshadowed = source
        .replace("def z() = 1 s", "def h() = 1 s")
        .replace("= z()", "= h()");
    let report = check(&[entry(&unshadowed)], &MemoryStore::default());
    assert!(
        report.diagnostics.iter().any(|diagnostic| {
            diagnostic.code == Code::DimensionMismatch && diagnostic.message.contains("demo.length")
        }),
        "{:?}",
        report.diagnostics
    );
    let valid = unshadowed.replace("def h() = 1 s", "def h() = 1 m");
    let report = clean(check(&[entry(&valid)], &MemoryStore::default()));
    assert_eq!(report.findings["test"].disposition.class_key(), "compared");
    assert_eq!(report.findings["test"].measures["chi2"], "0");
}

#[test]
fn scalar_arm_binders_take_the_dimension_of_their_fallback_binding() {
    let source = r#"
role demo.length : m
role demo.reading : m
theory base { predict demo.length = 1 m }
theory defined { def z = 1 m predict demo.length(z) = z }
theory proposal extends base { param z in [1, 1] s override predict demo.length(z) = z }
theory at_only extends base { override predict demo.length(z) = z }
rule sample : (demo.length) -> demo.reading = length
measurement observed : demo.length = 1 +- 0.1 m {}
measurement reading : demo.reading = 1 +- 0.1 m {}
compare graph : observed ~ proposal accept chi2 <= 1 by consistency_graph
compare gaussian_fit : observed ~ proposal at z = 1 s accept chi2 <= 1 by gaussian_ldlt
compare graph_at_only : observed ~ at_only at z = 1 s accept chi2 <= 1 by consistency_graph
compare gaussian_at_only : observed ~ at_only at z = 1 s accept chi2 <= 1 by gaussian_ldlt
compare graph_through_rule : reading ~ proposal accept chi2 <= 1 by consistency_graph
compare gaussian_through_rule : reading ~ proposal at z = 1 s accept chi2 <= 1 by gaussian_ldlt
compare graph_reads_def : reading ~ defined at z = 1 s accept chi2 <= 1 by consistency_graph
compare gaussian_reads_def : reading ~ defined at z = 1 s accept chi2 <= 1 by gaussian_ldlt
"#;
    let comparisons = [
        "graph",
        "gaussian_fit",
        "graph_at_only",
        "gaussian_at_only",
        "graph_through_rule",
        "gaussian_through_rule",
    ];
    let report = clean(check(&[entry(source)], &MemoryStore::default()));
    for name in ["graph_reads_def", "gaussian_reads_def"] {
        assert_eq!(
            report.findings[name].disposition.class_key(),
            "compared",
            "{name}"
        );
        assert_eq!(report.findings[name].measures["chi2"], "0");
    }
    for name in comparisons {
        assert!(
            matches!(
                report.findings[name].disposition,
                Disposition::Blocked {
                    reason: RefusalReason::AxisMismatch,
                    ..
                }
            ),
            "{name}: {:?}",
            report.findings[name].disposition
        );
    }
    let valid = source.replace("] s", "] m").replace("= 1 s", "= 1 m");
    let report = clean(check(&[entry(&valid)], &MemoryStore::default()));
    for name in comparisons {
        assert_eq!(
            report.findings[name].disposition.class_key(),
            "compared",
            "{name}"
        );
        assert_eq!(report.findings[name].measures["chi2"], "0");
    }
}

#[test]
fn vector_arms_combine_coordinate_and_fallback_dimensions() {
    let source = r#"
role demo.length : m
artifact length_axes : Axes from "axis.json" rows 1
measurement observed : Vector[length_axes, m] { value 1 m noise gaussian(sigma = 0.1 m) }
theory base { param x in [1, 1] s predict demo.length = 1 m }
theory proposal extends base { param z in [1, 1] s override predict demo.length(x, z) = x * z }
compare graph : observed ~ proposal accept chi2 <= 1 by consistency_graph
compare gaussian_fit : observed ~ proposal at z = 1 s accept chi2 <= 1 by gaussian_ldlt
"#;
    let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"axis","items":[
      {"id":"row","role":"demo.length","unit":"m","coordinate":"x=1 m"}
    ]}"#;
    let mut store = MemoryStore::default();
    store.insert_path("axis.json", sha256_hex(axes), axes.to_vec());
    let report = clean(check(&[entry(source)], &store));
    for name in ["graph", "gaussian_fit"] {
        assert!(
            matches!(
                report.findings[name].disposition,
                Disposition::Blocked {
                    reason: RefusalReason::AxisMismatch,
                    ..
                }
            ),
            "{name}: {:?}",
            report.findings[name].disposition
        );
    }
    let valid = source
        .replace("param z in [1, 1] s", "param z in [1, 1]")
        .replace("at z = 1 s", "at z = 1");
    let report = clean(check(&[entry(&valid)], &store));
    for name in ["graph", "gaussian_fit"] {
        assert_eq!(
            report.findings[name].disposition.class_key(),
            "compared",
            "{name}"
        );
        assert_eq!(report.findings[name].measures["chi2"], "0");
    }
}

#[test]
fn composed_arms_check_the_dimensions_of_arguments_and_bare_reads() {
    for (theories, rules, observed_role, at) in [
        (
            "theory base { predict demo.length = 1 m }
             theory proposal extends base { param z in [1, 1] UNIT override predict demo.length(z) = z }",
            "rule sample : (demo.length) -> demo.sample = length(proposal.z)
             rule read : (demo.sample) -> demo.reading = sample",
            "demo.reading",
            "at z = 1 UNIT",
        ),
        (
            "theory base { predict demo.length = 1 m predict demo.reading = 1 m }
             theory proposal extends base {
               param z in [1, 1] UNIT
               override predict response { demo.length(distance) = distance demo.reading(z) = length(distance = z) }
             }",
            "",
            "demo.reading",
            "at z = 1 UNIT",
        ),
        (
            "theory base { def z = 1 UNIT predict demo.length = 1 m }
             theory proposal extends base { override predict demo.length(z) = z }",
            "rule read : (demo.length) -> demo.reading = length",
            "demo.reading",
            "",
        ),
        (
            "def z = 1 UNIT
             theory base { predict demo.length = 1 m }
             theory proposal extends base { override predict demo.length(z) = z }",
            "rule read : (demo.length) -> demo.reading = length",
            "demo.reading",
            "",
        ),
        (
            "convention z : UNIT = 1 UNIT
             theory base { predict demo.length = 1 m }
             theory proposal extends base { override predict demo.length(z) = z }",
            "rule read : (demo.length) -> demo.reading = length",
            "demo.reading",
            "",
        ),
    ] {
        for (unit, value) in [("s", 1), ("m", 1), ("m", 3)] {
            let source = format!(
                "role demo.length : m
                 role demo.sample : m
                 role demo.reading : m
                 {theories}
                 {rules}
                 measurement observed : {observed_role} = {value} +- 0.1 m {{}}
                 compare graph : observed ~ proposal {at} accept chi2 <= 1 by consistency_graph
                 compare gaussian_fit : observed ~ proposal {at} accept chi2 <= 1 by gaussian_ldlt"
            )
            .replace("UNIT", unit);
            let report = clean(check(&[entry(&source)], &MemoryStore::default()));
            for name in ["graph", "gaussian_fit"] {
                let finding = &report.findings[name];
                match (unit, value) {
                    ("s", _) => assert!(
                        matches!(
                            finding.disposition,
                            Disposition::Blocked { reason: RefusalReason::AxisMismatch, .. }
                        ),
                        "{source}\n{name}: {finding:?}"
                    ),
                    (_, 1) => assert_eq!(finding.measures["chi2"], "0", "{source}\n{name}"),
                    _ => assert_eq!(finding.disposition.class_key(), "conflict", "{source}\n{name}"),
                }
            }
        }
    }
}

#[test]
fn row_coordinates_alone_trigger_the_arm_dimension_check() {
    let source = r#"
role demo.length : m
artifact length_axes : Axes from "axis.json" rows 1
measurement observed : Vector[length_axes, m] { value 1 m noise gaussian(sigma = 0.1 m) }
theory base { predict demo.length = 1 m }
theory proposal extends base { override predict demo.length(x) = x }
compare graph : observed ~ proposal accept chi2 <= 1 by consistency_graph
compare gaussian_fit : observed ~ proposal accept chi2 <= 1 by gaussian_ldlt
"#;
    for (unit, coord) in [("s", 1), ("m", 1), ("m", 3)] {
        let axes = format!(
            r#"{{"schema_version":"plumb.axis_manifest/v1","id":"axis","items":[
              {{"id":"row","role":"demo.length","unit":"m","coordinate":"x={coord} {unit}"}}
            ]}}"#
        );
        let mut store = MemoryStore::default();
        store.insert_path("axis.json", sha256_hex(axes.as_bytes()), axes.into_bytes());
        let report = clean(check(&[entry(source)], &store));
        for name in ["graph", "gaussian_fit"] {
            let finding = &report.findings[name];
            match (unit, coord) {
                ("s", _) => assert!(
                    matches!(
                        finding.disposition,
                        Disposition::Blocked {
                            reason: RefusalReason::AxisMismatch,
                            ..
                        }
                    ),
                    "{name}: {finding:?}"
                ),
                (_, 1) => assert_eq!(finding.measures["chi2"], "0", "{name}"),
                _ => assert_eq!(finding.disposition.class_key(), "conflict", "{name}"),
            }
        }
    }
}

fn lean_goals(source: &str) -> BTreeMap<String, String> {
    lean_lowering(source)
        .into_iter()
        .map(|(name, goal)| (name, goal.unwrap()))
        .collect()
}

fn lean_lowering(source: &str) -> BTreeMap<String, Result<String, String>> {
    use plumb::check::elaborate;
    use plumb::evaluate::lean::lower;
    use plumb::syntax::resolve::resolve_program;
    use std::collections::BTreeSet;

    let file = entry(source);
    let parsed = parse(&file);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let (resolved, diagnostics) =
        resolve_program(&[parsed.module], &BTreeMap::new(), &BTreeSet::new());
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let (program, diagnostics) = elaborate(resolved, &[file], &MemoryStore::default());
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    program
        .resolved
        .claims
        .iter()
        .map(|(name, claim)| {
            (
                name.clone(),
                lower(&program, claim)
                    .map(|goal| goal.proposition)
                    .map_err(|err| err.to_string()),
            )
        })
        .collect()
}

#[test]
fn lean_ancestor_parameter_reads_share_the_active_parameter_and_box() {
    let three = "(PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne))";
    let binder = "«p_proposal_p»";
    for proposal in [
        "theory proposal extends base { override param p: Dimensionless in [0, 3] }",
        "theory wide extends base { override param p in [0, 2] }
         theory proposal extends wide { override param p in [0, 3] }",
        "theory proposal extends base { override param p in [0, 3] }",
    ] {
        let goals = lean_goals(&format!(
            r#"
role demo.output
theory base {{ param p in [0, 0] def response = base.p predict demo.output = response }}
{proposal}
claim bound : proposal.response <= 0 by lean "probe.lean"
claim refute_bound : proposal.response <= 0 by lean refute "probe.lean"
claim identity : proposal.response == proposal.p by lean "probe.lean"
"#
        ));
        let domain = format!(
            "∀ ({binder} : PlumbR), (PlumbLe PlumbZero {binder}) → (PlumbLe {binder} {three})"
        );
        let bound = format!("{domain} → (PlumbLe {binder} PlumbZero)");
        assert!(goals["bound"].ends_with(&format!("({bound})")), "{goals:?}");
        assert!(
            goals["refute_bound"].ends_with(&format!("(¬ ({bound}))")),
            "{goals:?}"
        );
        assert!(
            goals["identity"].ends_with(&format!("({domain} → ({binder} = {binder}))")),
            "{goals:?}"
        );
    }
}

#[test]
fn lean_accepts_empty_calls_to_freed_scalar_definitions() {
    let goals = lean_goals(
        r#"
theory base { def p() = 0 def response = p() }
theory proposal extends base { override param p in [0, 3] }
claim nested : proposal.response <= 3 by lean "probe.lean"
claim direct : proposal.p() <= 3 by lean "probe.lean"
claim scalar : proposal.p <= 3 by lean "probe.lean"
"#,
    );
    assert!(goals["scalar"].contains("«p_proposal_p»"));
    assert_eq!(goals["nested"], goals["scalar"]);
    assert_eq!(goals["direct"], goals["scalar"]);
}

#[test]
fn lean_helpers_preserve_the_active_theory_box() {
    for response in ["base.helper", "top_helper"] {
        let goals = lean_goals(&format!(
            r#"
def top_helper = base.p
theory base {{ param p in [0, 0] def helper = p def response = {response} }}
theory proposal extends base {{ override param p in [0, 3] }}
claim wrong : proposal.response <= 0 by lean "probe.lean"
claim expanded : proposal.p <= 0 by lean "probe.lean"
"#
        ));
        assert_eq!(goals["wrong"], goals["expanded"]);
        assert!(goals["wrong"].ends_with(
            "∀ («p_proposal_p» : PlumbR), (PlumbLe PlumbZero «p_proposal_p») → (PlumbLe «p_proposal_p» (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne))) → (PlumbLe «p_proposal_p» PlumbZero))"
        ));
    }
}

#[test]
fn lean_scalar_parameters_do_not_capture_definition_calls() {
    let goals = lean_goals(
        r#"
def p() = 2
theory base { def response = p() }
theory proposal extends base { param p in [0, 0] }
claim wrong : proposal.response <= 0 by lean "probe.lean"
claim expanded : 2 <= 0 by lean "probe.lean"
"#,
    );
    assert_eq!(goals["wrong"], goals["expanded"]);

    let report = check(
        &[entry(
            r#"
theory base { param p in [2, 3] def response = p() }
claim wrong : base.response <= 0 by lean "probe.lean"
"#,
        )],
        &MemoryStore::default(),
    );
    assert!(
        report.diagnostics.iter().any(|d| {
            d.code == Code::UnresolvedName && d.message.contains("`p` as a callable name")
        }),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn a_scalar_parameter_cannot_replace_a_function_parameter() {
    let report = check(
        &[entry(
            r#"
role demo.length : m
theory base { param p: Function[m, s] predict demo.length = 1 m }
theory proposal extends base { override param p in [1, 1] m override predict demo.length = p }
measurement observed : demo.length = 1 +- 0.1 m {}
compare check_free : observed ~ proposal at p = 1 m accept chi2 <= 1 by gaussian_ldlt
"#,
        )],
        &MemoryStore::default(),
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch
                && d.message
                    .contains("replaces a member of `base` with type Function[")),
        "{:?}",
        report.diagnostics
    );
    assert!(
        report
            .findings
            .values()
            .all(|f| f.disposition.class_key() != "compared")
    );
}

#[test]
fn overrides_preserve_full_member_types() {
    for (replacement, diagnostic) in [
        ("override param p in [1, 1] m", "with type Matrix"),
        ("override def length = raw", "has type Matrix"),
        (
            "override def delay(f: Function[kg, s]) : s = f(1 kg)",
            "parameter 1 of `delay` has type Function[",
        ),
    ] {
        let source = format!(
            "theory base {{ param raw: Matrix def p = raw def length = 1 m def delay(f: Function[m, s]) : s = f(1 m) }}
             theory proposal extends base {{ {replacement} }}"
        );
        let report = check(&[entry(&source)], &MemoryStore::default());
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::DimensionMismatch && d.message.contains(diagnostic)),
            "{:?}",
            report.diagnostics
        );
    }

    clean(check(
        &[entry(
            "theory base { def delay(f: Function[m, s]) : s = f(1 m) }
                 theory proposal extends base { override def delay(f: Function[m, s]) : s = f(2 m) }",
        )],
        &MemoryStore::default(),
    ));
}

#[test]
fn lean_theory_context_reaches_indirect_reads_and_parameter_bounds() {
    use std::{fs, process::Command};

    let source = r#"
convention shift : Dimensionless = base.p
table samples(v)
  | first => base.p
theory relay { def read = base.direct }
theory base {
  param p in [0, 0]
  param q in [0, relay.read]
  def direct = base.p
  def via_relay = relay.read
  def via_sibling = sibling.direct
  def via_shift = shift
  def via_table = sum(r in samples, r["v"])
}
theory proposal extends base { override param p in [0, 3] }
theory sibling extends base { override param p in [0, 1] }
theory wrapper { def reading = proposal.direct }
claim via_sibling : proposal.via_sibling <= 0 by lean "probe.lean"
claim via_relay : proposal.via_relay <= 0 by lean "probe.lean"
claim via_shift : proposal.via_shift <= 0 by lean "probe.lean"
claim via_table : proposal.via_table <= 0 by lean "probe.lean"
claim via_wrapper : wrapper.reading <= 0 by lean "probe.lean"
claim via_bound : proposal.q <= 0 by lean "probe.lean"
claim direct : proposal.p <= 0 by lean "probe.lean"
"#;
    let goals = lean_goals(source);
    for name in ["via_relay", "via_shift", "via_table", "via_wrapper"] {
        assert_eq!(goals[name], goals["direct"], "{name}");
    }
    assert!(goals["via_sibling"].contains("«p_sibling_p»"));
    assert!(!goals["via_sibling"].contains("«p_proposal_p»"));
    let p = "«p_proposal_p»";
    let q = "«p_proposal_q»";
    let upper = format!("(PlumbLe {p} (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne)))");
    for theorem in ["direct", "via_bound"] {
        assert!(goals[theorem].contains(&upper), "{}", goals[theorem]);
        assert!(!goals[theorem].contains("p_base_p"), "{}", goals[theorem]);
    }
    assert!(
        goals["via_bound"].contains(&format!("(PlumbLe {q} {p})")),
        "{}",
        goals["via_bound"]
    );

    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let cli = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(root)
            .env("PLUMB_LEAN_CACHE", root.join("cache"))
            .args(args)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        serde_json::from_slice::<serde_json::Value>(&output.stdout).unwrap()
    };
    let info = cli(&["doctor", "--lean", "--json"]);
    let sandboxed = ["bwrap", "namespace", "sandbox_exec"]
        .iter()
        .any(|key| info["backend"][key].is_string());
    if info["available"] != true || !sandboxed {
        assert_ne!(
            std::env::var("PLUMB_REQUIRE_LEAN").as_deref(),
            Ok("1"),
            "{info}"
        );
        return;
    }
    fs::write(
        root.join("probe.lean"),
        "by\n  intro R zero one add sub mul neg inv le lt _ _ _ _ _ _ _ _ _ _ _ _ trans\n  intros\n  first\n  | assumption\n  | constructor <;> (intros; first | assumption | (apply trans <;> assumption))\n",
    )
    .unwrap();
    for (width, disposition) in [
        ("0", "machine_checked_certificate"),
        ("3", "domain_violation"),
    ] {
        fs::write(
            root.join("main.plumb"),
            source.replace(
                "override param p in [0, 3]",
                &format!("override param p in [0, {width}]"),
            ),
        )
        .unwrap();
        let report = cli(&["check", "main.plumb", "--json"]);
        for claim in [
            "via_relay",
            "via_shift",
            "via_table",
            "via_wrapper",
            "via_bound",
        ] {
            let result = &report["findings"][claim]["disposition"];
            let actual = if width == "0" {
                &result["outcome"]["method"]
            } else {
                &result["reason"]
            };
            assert_eq!(actual, disposition, "{claim}: {result}");
        }
    }
}

#[test]
fn overrides_preserve_wrapped_non_scalar_result_types() {
    for ty in ["Matrix", "Vector", "Function[m, s]", "Table"] {
        for value in ["let t = raw in (t)", "if 1 == 1 then raw else raw"] {
            for (original, replacement) in [
                (
                    value.to_string(),
                    "override param p in [1, 1] m".to_string(),
                ),
                ("1 m".to_string(), format!("override def p = {value}")),
            ] {
                let source = format!(
                    "theory base {{ param raw: {ty} def p = {original} }}
                     theory proposal extends base {{ {replacement} }}"
                );
                let report = check(&[entry(&source)], &MemoryStore::default());
                assert!(
                    report.diagnostics.iter().any(|d| {
                        d.code == Code::DimensionMismatch && d.message.contains("replaces")
                    }),
                    "{source}: {:?}",
                    report.diagnostics
                );
            }
        }
    }
}

#[test]
fn fold_grants_follow_the_global_table_even_with_a_same_named_theory_member() {
    for (cell, member, reads_parameter) in [
        ("base.p", "0", true),
        ("0", "p", false),
        ("base.p", r#"sum(r in samples, r["v"])"#, true),
    ] {
        let source = format!(
            r#"
assumption reg.valid : regime
role demo.output
table samples(v)
  | first => {cell}
theory base {{
  param p in [0, 1]
  def samples = {member}
  predict demo.output = sum(r in samples, r["v"]) assuming reg.valid
}}
theory proposal extends base {{ override param p in [0, 3] }}
inference observed : demo.output = 0 +- 1 {{ conditioned on fiducial requires reg.valid }}
compare control : observed ~ base at p = 0 accept chi2 <= 1 by gaussian_ldlt
compare widened : observed ~ proposal at p = 0 accept chi2 <= 1 by gaussian_ldlt
"#
        );
        let report = clean(check(&[entry(&source)], &MemoryStore::default()));
        assert_eq!(
            report.findings["control"].disposition.class_key(),
            "compared"
        );
        let widened = &report.findings["widened"].disposition;
        if reads_parameter {
            assert!(
                matches!(widened, Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), .. } if id == "reg.valid"),
                "{widened:?}"
            );
        } else {
            assert_eq!(widened.class_key(), "compared");
        }
    }
}

#[test]
fn fold_cycles_follow_table_cell_dependencies() {
    let report = check(
        &[entry(
            r#"table samples(v)
  | first => base.samples
theory base { def samples = sum(r in samples, r["v"]) }"#,
        )],
        &MemoryStore::default(),
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DependencyCycle && d.message.contains("table `samples`")),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn definition_bodies_must_match_their_named_result_type() {
    for ty in ["Matrix", "Vector", "Table", "Function[m, s]"] {
        let control = format!(
            "theory base {{ param raw: {ty} def p : {ty} = raw }}
             theory proposal extends base {{ override def p : {ty} = let x = raw in x }}"
        );
        clean(check(&[entry(&control)], &MemoryStore::default()));
        let pass_through = format!("def identity(x: {ty}) : {ty} = x\n{control}");
        clean(check(
            &[entry(&pass_through.replace("in x", "in identity(x)"))],
            &MemoryStore::default(),
        ));
        for source in [
            format!("def p : {ty} = 1 m"),
            control.replace("let x = raw in x", "1 m"),
            format!("def identity(x: {ty}) : {ty} = x def p : {ty} = identity(1 m)"),
            format!("theory base {{ param raw: {ty} def p : m = raw }}"),
        ] {
            let report = check(&[entry(&source)], &MemoryStore::default());
            assert!(
                report
                    .diagnostics
                    .iter()
                    .any(|d| d.code == Code::DimensionMismatch),
                "{source}: {:?}",
                report.diagnostics
            );
        }
    }
}

#[test]
fn deep_alias_chains_cannot_turn_a_matrix_into_a_free_scalar() {
    let mut source = String::from("theory base { param raw: Matrix def helper0 = raw\n");
    for i in 1..128 {
        source.push_str(&format!("def helper{i} = helper{}\n", i - 1));
    }
    source.push_str(
        "def p = helper127 } theory proposal extends base { override param p in [1, 1] m }",
    );
    clean(check(
        &[entry(&source.replace("raw: Matrix", "raw: m"))],
        &MemoryStore::default(),
    ));
    let report = check(&[entry(&source)], &MemoryStore::default());
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch
                && d.message
                    .contains("replaces a member of `base` with type Matrix")),
        "{:?}",
        report.diagnostics
    );
}
