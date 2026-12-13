use plumb::check::{MemoryStore, Report, audit_with_modules, check_with_modules};
use plumb::domain::{Disposition, Outcome, RefusalReason, UnresolvedReason};
use plumb::syntax::diag::Code;
use plumb::syntax::parser::{dump, format, parse};
use plumb::syntax::span::{FileId, SourceFile};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

fn check(source: &str) -> Report {
    check_with_modules(
        &[SourceFile::new("guards.plumb", source)],
        &BTreeMap::new(),
        &MemoryStore::default(),
    )
}

fn check_clean(report: &Report) {
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
}

fn disposition<'a>(report: &'a Report, name: &str) -> &'a Disposition {
    &report.findings[name].disposition
}

fn violation(disposition: &Disposition, definition: &str) {
    assert!(
        matches!(
            disposition,
            Disposition::Blocked { reason: RefusalReason::DomainViolation, detail, .. }
                if detail.contains("domain guard") && detail.contains(definition)
        ),
        "{disposition:?}",
    );
}

fn unresolved(disposition: &Disposition, definition: &str) {
    assert!(
        matches!(
            disposition,
            Disposition::Evaluated { outcome: Outcome::Unresolved { reason: UnresolvedReason::BoundTooLoose, detail } }
                if detail.contains("domain guard") && detail.contains(definition)
        ),
        "{disposition:?}",
    );
}

const CLAIMS: &str = r#"
convention when: km = 3 km

def fraction(r: km): Dimensionless when 1 km < r < when and not (r == 1.5 km) =
  r / 1 km
def reciprocal(x) when x > 0 = 1 / x
def parity(x) when mod(x, 2) == 0 or x == 1 = x
def cancelled(x) = reciprocal(x) - reciprocal(x)
theory thermal {
  def floor = 10 K
  def excess(t: K) when t >= floor = t - floor
}

claim rational: fraction(2 km) + parity(4) + parity(1) == 7
  by exact_rational
claim enclosed: forall r in [2 km, 2.5 km], fraction(r) < 3
  by interval_enclosure
claim identity: forall x in [1, 2], reciprocal(x) * x == 1
  by exact_symbolic
claim member: thermal.excess(12 K) == 2 K
  by exact_rational
claim real_conflict: forall x in [1, 2], reciprocal(x) > 3
  by interval_enclosure
claim inactive: (if 1 > 0 then 3 else reciprocal(0)) == 3
  by exact_rational
claim rational_outside: reciprocal(0) == 0
  by exact_rational
claim interval_outside: forall x in [-2, -1], reciprocal(x) < 0
  by interval_enclosure
claim interval_crossing: forall x in [-1, 1], cancelled(x) == 0
  by interval_enclosure
claim symbolic_crossing: forall x in [-1, 1], cancelled(x) == 0
  by exact_symbolic
claim sos_crossing: forall x in [-1, 1], cancelled(x)^2 >= 0
  by sos_certificate
claim derivative_crossing: forall x in [-1, 1], deriv(x, cancelled(x)) == 0
  by exact_symbolic
"#;

#[test]
fn claim_guards_are_checked_before_numeric_or_symbolic_evaluation() {
    let report = check(CLAIMS);
    check_clean(&report);
    for name in ["rational", "enclosed", "identity", "member", "inactive"] {
        assert_eq!(
            disposition(&report, name).class_key(),
            "conditional_result",
            "{name}"
        );
    }
    assert_eq!(
        disposition(&report, "real_conflict").class_key(),
        "conflict"
    );
    for name in ["rational_outside", "interval_outside"] {
        violation(disposition(&report, name), "reciprocal");
    }
    for name in [
        "interval_crossing",
        "symbolic_crossing",
        "sos_crossing",
        "derivative_crossing",
    ] {
        unresolved(disposition(&report, name), "reciprocal");
    }
}

#[test]
fn predicate_lets_keep_lexical_values_guards_and_lazy_unused_bindings() {
    let report = check(
        r#"
def same(a, b) = a == b
def yes = 1 == 1
def nested = let v = 2 in same(v, 2)
def reciprocal(x) when x > 0 = 1 / x

claim direct: let v = 2 in v == 2 by exact_rational
claim named: let v = 2 in same(v, 2) by exact_rational
claim negated: not (let v = 2 in v == 4) by exact_rational
claim conjoined: let v = 2 in v == 2 and same(v, 2) by exact_rational
claim disjoined: let v = 2 in v == 3 or same(v, 2) by exact_rational
claim shadowed: let v = 2 in let v = v + 1 in v == 3 by exact_rational
claim sibling: let v = 2 in yes by exact_rational
claim nested_definition: nested by exact_rational
claim units: let v = 1 km in v == 1000 m by exact_rational
claim interval_pass: forall x in [1, 2], let y = x in y >= 1 by interval_enclosure
claim interval_conflict: forall x in [1, 2], let y = x in y < 1 by interval_enclosure
claim false_comparison: let v = 2 in v == 3 by exact_rational
claim used_guard: let v = reciprocal(0) in v == 0 by exact_rational
claim unused_guard: let v = reciprocal(0) in 2 == 2 by exact_rational
claim guarded_body: let v = same(1, 1) in reciprocal(0) == 0 by exact_rational
claim used_division: let v = 1 / 0 in v == 0 by exact_rational
claim direct_division: (1 / 0) == 0 by exact_rational
claim unused_division: let v = 1 / 0 in 2 == 2 by exact_rational
"#,
    );
    check_clean(&report);
    for name in [
        "direct",
        "named",
        "negated",
        "conjoined",
        "disjoined",
        "shadowed",
        "sibling",
        "nested_definition",
        "units",
        "interval_pass",
        "unused_guard",
        "unused_division",
    ] {
        assert_eq!(
            disposition(&report, name).class_key(),
            "conditional_result",
            "{name}"
        );
    }
    assert_eq!(
        disposition(&report, "false_comparison").class_key(),
        "conflict"
    );
    assert_eq!(
        disposition(&report, "interval_conflict").class_key(),
        "conflict"
    );
    for name in ["used_guard", "guarded_body"] {
        violation(disposition(&report, name), "reciprocal");
    }
    for name in ["used_division", "direct_division"] {
        assert_eq!(disposition(&report, name).class_key(), "unresolved");
    }
}

#[test]
fn predicate_lets_do_not_turn_boolean_definitions_into_numbers_or_bypass_limits() {
    let report = check(
        r#"
def same(a, b) = a == b
def yes = 1 == 1
claim arithmetic: (let v = same(1, 1) in v + 1) == 2 by exact_rational
claim shadowed_boolean: let yes = 2 in yes by exact_rational
"#,
    );
    check_clean(&report);
    for name in ["arithmetic", "shadowed_boolean"] {
        assert_eq!(disposition(&report, name).class_key(), "unresolved");
    }

    let source = (0..130)
        .map(|index| {
            format!(
                "def d{index} = {}\n",
                if index == 0 {
                    "0".to_owned()
                } else {
                    format!("d{}", index - 1)
                }
            )
        })
        .collect::<String>()
        + "claim deep: let v = d129 in v == 0 by exact_rational\n";
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(move || {
            let report = check(&source);
            check_clean(&report);
            assert!(matches!(
                disposition(&report, "deep"),
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: UnresolvedReason::WorkLimit,
                        ..
                    }
                }
            ));
        })
        .unwrap()
        .join()
        .unwrap();

    let report = check("claim bad: let v = 1 km in v == 1 s by exact_rational");
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch)
    );
}

#[test]
fn guards_round_trip_and_change_the_ir_hash() {
    let file = SourceFile::new("guards.plumb", CLAIMS);
    let parsed = parse(&file);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let formatted = format(&parsed.module, &file);
    let formatted_file = SourceFile::new("guards.plumb", &formatted);
    let reparsed = parse(&formatted_file);
    assert!(
        reparsed.diagnostics.is_empty(),
        "{:?}",
        reparsed.diagnostics
    );
    assert_eq!(formatted, format(&reparsed.module, &formatted_file));
    assert_eq!(dump(&parsed.module), dump(&reparsed.module));
    assert!(dump(&reparsed.module).contains("(when "));
    assert_eq!(check(CLAIMS).ir_sha256, check(&formatted).ir_sha256);
    assert_ne!(
        check(CLAIMS).ir_sha256,
        check(&CLAIMS.replace("r == 1.5 km", "r == 1.4 km")).ir_sha256
    );
}

#[test]
fn elaboration_rejects_incompatible_units_and_non_predicates() {
    for (source, message) in [
        (
            "def bad(t: K): K when t >= 0 m = t",
            "comparison requires matching dimensions",
        ),
        (
            "theory T { def bad(x) when x + 1 = x }",
            "boolean predicate",
        ),
    ] {
        let report = check(source);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| { d.code == Code::DimensionMismatch && d.message.contains(message) }),
            "{:?}",
            report.diagnostics
        );
    }
}

#[test]
fn guards_resolve_selective_imports_and_form_dependency_edges() {
    let library = SourceFile::with_id(
        FileId(1),
        "physics.plumb",
        "def cutoff = 2\ndef allowed(x) when x > cutoff = x\n",
    );
    let report = check_with_modules(
        &[SourceFile::new(
            "guards.plumb",
            "import physics (allowed as test_value)\nclaim pass: test_value(3) == 3 by exact_rational\nclaim fail: test_value(1) == 1 by exact_rational",
        )],
        &BTreeMap::from([("physics".into(), library)]),
        &MemoryStore::default(),
    );
    check_clean(&report);
    assert_eq!(
        disposition(&report, "pass").class_key(),
        "conditional_result"
    );
    violation(disposition(&report, "fail"), "allowed");

    let report = check("def a(x) when b(x) > 0 = x\ndef b(x) = a(x)");
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DependencyCycle),
        "{:?}",
        report.diagnostics
    );
}

const OBSERVATION: &str = "role demo.y: Dimensionless\nmeasurement sample: demo.y = 1 +- 0.1\n";
const THEORY: &str = r#"
theory candidate {
  param x: Dimensionless in [-1, 2]
  def floor = 0
  def positive(v) when v > floor = 1 / v
  predict demo.y = positive(x)
}
"#;

#[test]
fn point_and_box_comparisons_enforce_theory_guards() {
    let mut source = format!("{OBSERVATION}{THEORY}");
    for (name, binding, method) in [
        ("point_inside", "x = 1", "gaussian_ldlt"),
        ("point_conflict", "x = 2", "gaussian_ldlt"),
        ("point_outside", "x = 0", "gaussian_ldlt"),
        ("graph_inside", "x = 1", "consistency_graph"),
        ("graph_box_inside", "x in [0.99, 1.01]", "consistency_graph"),
        ("graph_conflict", "x in [1.9, 2]", "consistency_graph"),
        ("graph_outside", "x = 0", "consistency_graph"),
        ("graph_box_outside", "x in [-2, -1]", "consistency_graph"),
        ("graph_crossing", "x in [-0.1, 1.1]", "consistency_graph"),
    ] {
        source.push_str(&format!(
            "\ncompare {name}: sample ~ candidate\n  at {binding}\n  accept chi2 <= 1\n  by {method}\n"
        ));
    }
    let report = check(&source);
    check_clean(&report);
    for name in ["point_inside", "graph_inside", "graph_box_inside"] {
        let d = disposition(&report, name);
        assert_eq!(d.class_key(), "compared", "{name}: {d:?}");
    }
    for name in ["point_conflict", "graph_conflict"] {
        let d = disposition(&report, name);
        assert_eq!(d.class_key(), "conflict", "{name}: {d:?}");
    }
    for name in ["point_outside", "graph_outside", "graph_box_outside"] {
        violation(disposition(&report, name), "positive");
    }
    unresolved(disposition(&report, "graph_crossing"), "positive");
}

#[test]
fn a_parameter_used_only_in_a_guard_still_supplies_its_default_box() {
    let source = format!(
        r#"{OBSERVATION}
theory candidate {{
  param threshold: Dimensionless in [-1, 1]
  def constant when threshold > 0 = 1
  predict demo.y = constant
}}
compare observation: sample ~ candidate accept chi2 <= 1 by consistency_graph
"#
    );
    let report = check(&source);
    check_clean(&report);
    unresolved(disposition(&report, "observation"), "constant");
    assert_eq!(
        report.findings["observation"].measures["at.threshold"]
            .as_interval()
            .unwrap()
            .lo,
        "-1"
    );
}

#[test]
fn dense_covariance_search_checks_the_guard_before_accepting_a_witness() {
    let source = format!(
        r#"
role demo.y: Dimensionless
artifact ax: Axes from "a"
artifact cov: CSV layout count_prefixed delimiter " " from "c" axes ax, ax
measurement sample: Vector[ax, Dimensionless] {{
  value 1
  noise gaussian(cov = cov)
}}
{THEORY}
theory broad {{
  param x in [-1, 2]
  def curve(v) when v > -5 = sqrt(v^2 - v + 1)
  predict demo.y = curve(x)
}}
theory obscured {{
  param x in [-1, 2]
  def gate(v) when v > 0 = 0
  predict demo.y = sqrt(x^2 - x + 1) + gate(x)
}}
theory singular {{
  param x in [-1, 2]
  def g(v) when v > -5 = v
  predict demo.y = g(x) * 0 + 1 / x
}}
compare obscured_box: sample ~ obscured witness x = 1 accept chi2 <= 1 by consistency_graph
compare singular_box: sample ~ singular witness x = 0 accept chi2 <= 1 by consistency_graph
compare refine: sample ~ broad accept chi2 <= 0.01 by consistency_graph
compare inside: sample ~ candidate
  at x in [0.99, 1.01]
  witness x = 1
  accept chi2 <= 1
  by consistency_graph
compare crossing: sample ~ candidate
  at x in [-1, 2]
  witness x = 1
  accept chi2 <= 1
  by consistency_graph
compare outside: sample ~ candidate
  at x = 0
  accept chi2 <= 1
  by gaussian_ldlt
"#
    );
    let axes = serde_json::json!({
        "schema_version": "plumb.axis_manifest/v1", "id": "a", "items": [
            {"id": "0", "role": "demo.y", "coordinate": "", "unit": "1"},
            {"id": "1", "role": "demo.y", "coordinate": "", "unit": "1"}
        ]
    });
    let mut store = MemoryStore::default();
    for (path, bytes) in [
        ("a", axes.to_string().into_bytes()),
        ("c", b"2\n1.0\n0\n0\n1.0\n".to_vec()),
    ] {
        store.insert_path(path, format!("{:x}", Sha256::digest(&bytes)), bytes);
    }
    let report = check_with_modules(
        &[SourceFile::new("guards.plumb", source)],
        &BTreeMap::new(),
        &store,
    );
    check_clean(&report);
    for name in ["inside", "singular_box"] {
        let result = disposition(&report, name);
        assert_eq!(result.class_key(), "compared", "{name}: {result:?}");
    }
    unresolved(disposition(&report, "obscured_box"), "gate");
    let refined = disposition(&report, "refine");
    assert_eq!(refined.class_key(), "compared", "{refined:?}");
    unresolved(disposition(&report, "crossing"), "positive");
    violation(disposition(&report, "outside"), "positive");
}

#[test]
fn audit_guards_reject_an_outside_witness_and_charge_guard_literals() {
    let referee = SourceFile::with_id(
        FileId(1),
        "referee.plumb",
        format!("{OBSERVATION}\nscope referee {{ check check_y: sample accept chi2 <= 1 }}"),
    );
    let library = BTreeMap::from([("referee".into(), referee)]);
    let audit = |source, witness: Option<&BTreeMap<String, String>>| {
        let report = audit_with_modules(
            &[SourceFile::new("guards.plumb", source)],
            &library,
            &MemoryStore::default(),
            "candidate",
            "referee",
            witness,
        );
        check_clean(&report);
        report
    };
    let witness = BTreeMap::from([("x".to_owned(), "0".to_owned())]);
    let refused = audit(THEORY, Some(&witness));
    violation(disposition(&refused, "referee::check_y"), "positive");

    let inside = THEORY.replace("[-1, 2]", "[0.99, 1.01]");
    let base = audit(inside.as_str(), None);
    let extra = inside.replace("v > floor", "v > floor and v < 17.7");
    let changed = audit(extra.as_str(), None);
    assert_eq!(
        disposition(&changed, "referee::check_y").class_key(),
        "compared"
    );
    assert_eq!(
        changed.audit_summary.unwrap().complexity.numeric_literals,
        base.audit_summary.unwrap().complexity.numeric_literals + 1,
    );
}

#[test]
fn a_guard_does_not_turn_a_loose_prediction_enclosure_into_a_refusal() {
    let source = format!(
        r#"{OBSERVATION}
theory candidate {{
  param x in [-1, 2]
  def curve(v) when v > -5 = sqrt(v^2 - v + 1)
  predict demo.y = curve(x)
}}
compare search: sample ~ candidate accept chi2 <= 1 by consistency_graph
"#
    );
    for source in [source.replace(" when v > -5", ""), source] {
        let report = check(&source);
        check_clean(&report);
        let d = disposition(&report, "search");
        assert_eq!(d.class_key(), "compared", "{d:?}");
    }
}

#[test]
fn claims_certify_guards_using_the_active_branch_range() {
    let report = check(
        r#"
def reciprocal(x) when x > 0 = 1 / x
claim then_branch: forall x in [-1, 1], (if x > 0.5 then reciprocal(x) else 0) >= 0
  by interval_enclosure
claim else_branch: forall x in [-1, 1], (if 0.5 >= x then 0 else reciprocal(x)) >= 0
  by interval_enclosure
claim insufficient: forall x in [-1, 1], (if x > -0.5 then reciprocal(x) else 0) >= 0
  by interval_enclosure
claim inactive_range: forall x in [1, 2], (if x > 0 then x else reciprocal(x - 3)) >= 0
  by interval_enclosure
"#,
    );
    check_clean(&report);
    for name in ["then_branch", "else_branch", "inactive_range"] {
        assert_eq!(
            disposition(&report, name).class_key(),
            "conditional_result",
            "{name}"
        );
    }
    unresolved(disposition(&report, "insufficient"), "reciprocal");
}

#[test]
fn let_bindings_check_guards_when_the_active_branch_reads_them() {
    let report = check(
        r#"
def pos(v) when v > 0 = v
claim inactive: (let y = pos(0) in if 1 == 1 then 1 else y) == 1 by exact_rational
claim taken: (let y = pos(0) in if 1 == 0 then 1 else y) == 1 by exact_rational
claim direct: (let y = pos(0) in y) == 1 by exact_rational
claim narrowed: forall x in [-1, 1],
  (let y = pos(x) in if x > 0.5 then y else 0) >= 0 by interval_enclosure
"#,
    );
    check_clean(&report);
    for name in ["inactive", "narrowed"] {
        let result = disposition(&report, name);
        assert_eq!(result.class_key(), "conditional_result", "{result:?}");
    }
    for name in ["taken", "direct"] {
        violation(disposition(&report, name), "pos");
    }
}

#[test]
fn integral_memo_accounts_for_guarded_parameters_in_nested_inline_tables() {
    let report = check(
        r#"
role demo.y: Dimensionless
measurement sample: demo.y = 3 +- 0.1
table values(v)
  | row => candidate.gate
table nested(v)
  | row => sum(r in values, r["v"])
theory candidate {
  param x in [-1, 2]
  def gate when x > 0 = x
  predict demo.y = integral(t in range(1, 2), abs(t) * sum(r in nested, r["v"]))
}
compare a_fit: sample ~ candidate at x = 2 accept chi2 <= 1 by consistency_graph
compare b_other: sample ~ candidate at x = 1 accept chi2 <= 1 by consistency_graph
compare c_outside: sample ~ candidate at x = -1 accept chi2 <= 1 by consistency_graph
compare d_crossing: sample ~ candidate at x in [-1, 2] witness x = 2
  accept chi2 <= 1 by consistency_graph
compare e_fit_box: sample ~ candidate at x in [1, 2] witness x = 2
  accept chi2 <= 1 by consistency_graph
compare f_default_box: sample ~ candidate accept chi2 <= 1 by consistency_graph
"#,
    );
    check_clean(&report);
    for (name, expected) in [
        ("a_fit", "compared"),
        ("b_other", "conflict"),
        ("e_fit_box", "compared"),
    ] {
        let d = disposition(&report, name);
        assert_eq!(d.class_key(), expected, "{name}: {d:?}");
    }
    violation(disposition(&report, "c_outside"), "gate");
    unresolved(disposition(&report, "d_crossing"), "gate");
    unresolved(disposition(&report, "f_default_box"), "gate");
    assert_eq!(
        report.findings["f_default_box"].measures["at.x"]
            .as_interval()
            .unwrap()
            .lo,
        "-1"
    );
}

#[test]
fn inline_table_names_do_not_replace_scalar_dependencies_in_integrals() {
    let source = r#"
role demo.y: Dimensionless
measurement sample: demo.y = 3 +- 0.1
table x(v)
  | row => 0
theory candidate {
  param x in [1, 2]
  def scaled(v) when v > 0 = v
  predict demo.y = integral(t in range(1, 2), abs(t) * scaled(x))
}
compare a_fit: sample ~ candidate at x = 2 accept chi2 <= 1 by consistency_graph
compare b_other: sample ~ candidate at x = 1 accept chi2 <= 1 by consistency_graph
"#;
    let report = check(source);
    check_clean(&report);
    assert_eq!(disposition(&report, "a_fit").class_key(), "compared");
    assert_eq!(disposition(&report, "b_other").class_key(), "conflict");
}

#[test]
fn scalar_formals_cannot_call_a_shadowed_definition() {
    let report = check(&format!(
        r#"{OBSERVATION}
def positive(x) when x > 0 = 1
def wrapper(positive, v) = positive(v)
theory candidate {{
  param x in [-1, 2]
  predict demo.y = wrapper(0, x)
}}
compare test: sample ~ candidate witness x = -1 accept chi2 <= 1 by consistency_graph
"#
    ));
    assert!(
        report.diagnostics.iter().any(|d| {
            d.code == Code::UnresolvedName
                && d.message == "could not resolve `positive` as a callable name"
        }),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn gaussian_bound_resolves_abs_before_choosing_the_magnitude_kernel() {
    let source = r#"
role demo.y: Dimensionless
measurement sample: demo.y = -1 +- 0.1
condition bound(S, B) = abs(S) <= B
compare wide: sample ~ bound(2) accept excess <= 1 by gaussian_bound
compare tight: sample ~ bound(0) accept excess <= 1 by gaussian_bound
"#;
    let builtin = check(source);
    check_clean(&builtin);
    assert_eq!(disposition(&builtin, "wide").class_key(), "compared");
    assert_eq!(disposition(&builtin, "tight").class_key(), "conflict");

    let shadowed = check(&format!("def abs(x) when x > 0 = x\n{source}"));
    check_clean(&shadowed);
    violation(disposition(&shadowed, "wide"), "abs");
    violation(disposition(&shadowed, "tight"), "abs");

    let affine = check(&format!("def abs(x) when 1 > 0 = x\n{source}"));
    check_clean(&affine);
    assert_eq!(disposition(&affine, "tight").class_key(), "compared");
}

#[test]
fn inline_cells_propagate_ontology_ledger_and_data_lineage() {
    let source = r#"
assumption ontology.hidden: ontology
role demo.y: Dimensionless
inference source_limit: demo.y = 1 +- 0.1 { assuming ontology.hidden }
table source_cells(v)
  | row => source_limit
table relayed(v)
  | row => sum(r in source_cells, r["v"])
inference relay_limit: demo.y {
  value sum(r in relayed, r["v"])
  noise gaussian(sigma = 0.1)
}
theory candidate { predict demo.y = 1 }
compare alone: relay_limit ~ candidate accept chi2 <= 1 by gaussian_ldlt
compare joint_check: source_limit, relay_limit ~ candidate accept chi2 <= 1 by consistency_graph
"#;
    let report = check(source);
    check_clean(&report);
    assert!(
        report.findings["alone"]
            .assumptions
            .contains("ontology.hidden")
    );
    assert!(
        matches!(
            disposition(&report, "joint_check"),
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                ..
            }
        ),
        "{:?}",
        disposition(&report, "joint_check")
    );

    let raw = check(&source.replace("inference relay_limit", "measurement relay_limit"));
    assert!(
        raw.diagnostics
            .iter()
            .any(|d| d.code == Code::OntologyInMeasurement),
        "{:?}",
        raw.diagnostics
    );
}

fn audit_candidate(source: &str, policy: &str) -> plumb::domain::AuditSummary {
    let referee = SourceFile::with_id(
        FileId(1),
        "referee.plumb",
        format!(
            "role demo.y: Dimensionless\nmeasurement sample: demo.y = 1.5 +- 0.1\nscope referee {{\n  check sample_fit: sample accept chi2 <= 1\n  {policy}\n}}"
        ),
    );
    let report = audit_with_modules(
        &[SourceFile::new("guards.plumb", source)],
        &BTreeMap::from([("referee".into(), referee)]),
        &MemoryStore::default(),
        "candidate",
        "referee",
        None,
    );
    check_clean(&report);
    let d = disposition(&report, "referee::sample_fit");
    assert_eq!(d.class_key(), "compared", "{d:?}");
    report.audit_summary.unwrap()
}

#[test]
fn a_redundant_guard_preserves_unused_parameters_and_unaffected_status() {
    let candidate = r#"
theory candidate {
  param z in [1, 2]
  param fudge in [0, 1]
  def pred when z > 0 = z + 0 * fudge
  predict demo.y = pred
}
"#;
    for source in [candidate.replace(" when z > 0", ""), candidate.to_owned()] {
        let summary = audit_candidate(&source, "");
        assert_eq!(summary.unused_parameters, ["fudge"]);
        assert_eq!(summary.status, plumb::domain::AuditStatus::Unaffected);
    }
}

#[test]
fn comparison_operands_get_the_same_price_in_expanded_and_factored_guards() {
    for operand in ["3 * z", "z + z + z"] {
        for guard in [
            format!("{operand} > 1"),
            format!("(z >= 1 and not ({operand} <= 1)) or z == 0"),
        ] {
            let source = format!(
                r#"
theory candidate {{
  param z in [1, 2]
  def pred when {guard} = z
  predict demo.y = pred
}}
"#
            );
            let summary = audit_candidate(&source, "limit price <= 1");
            assert_eq!(summary.complexity.numeric_literals, 1, "{guard}");
            assert_eq!(
                summary.study_admission.status,
                plumb::domain::AdmissionStatus::Rejected
            );
            assert_eq!(summary.study_admission.limits[0].maximum, 1);
            assert_eq!(summary.status, plumb::domain::AuditStatus::Consistent);
        }
    }
}

#[test]
fn a_derivative_only_restricts_guarded_calls_inside_its_body() {
    let report = check(
        r#"
def positive(x) when x > 0 = x
claim separate: forall x in [1, 2], deriv(x, x^2) + positive(1) == 2*x + 1
  by exact_symbolic
claim inside: forall x in [1, 2], deriv(x, positive(x)) == 1
  by exact_symbolic
"#,
    );
    check_clean(&report);
    assert_eq!(
        disposition(&report, "separate").class_key(),
        "conditional_result"
    );
    unresolved(disposition(&report, "inside"), "positive");
}

#[test]
fn nested_guards_report_the_failing_definition_and_allow_when_as_an_identifier() {
    let report = check(&format!(
        r#"{OBSERVATION}
def when(when) when when > 0 = when
def nested(x) when when(x) > 0 = 1
claim pass: nested(1) == 1 by exact_rational
claim fail: nested(0) == 1 by exact_rational
theory candidate {{
  param x in [0, 2]
  predict demo.y = nested(x)
}}
compare point_fail: sample ~ candidate at x = 0 accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    assert_eq!(
        disposition(&report, "pass").class_key(),
        "conditional_result"
    );
    for name in ["fail", "point_fail"] {
        let d = disposition(&report, name);
        violation(d, "`when`");
        assert!(!format!("{d:?}").contains("`nested`"));
    }
}

#[test]
fn inherited_definitions_evaluate_guards_with_the_childs_members() {
    let report = check(&format!(
        r#"{OBSERVATION}
theory parent {{
  param x in [0, 2]
  def floor = 0
  def guarded(v) when v > floor = v
  predict demo.y = guarded(x)
}}
theory child extends parent {{
  override def floor = 2
}}
compare parent_fit: sample ~ parent at x = 1 accept chi2 <= 1 by consistency_graph
compare child_refusal: sample ~ child at x = 1 accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    assert_eq!(disposition(&report, "parent_fit").class_key(), "compared");
    violation(disposition(&report, "child_refusal"), "guarded");
}

#[test]
fn guarded_chi_squared_budgets_report_domain_violation() {
    let report = check(&format!(
        r#"{OBSERVATION}
def budget(x) when x > 0 = x
theory candidate {{ predict demo.y = 1 }}
compare graph: sample ~ candidate accept chi2 <= budget(0) by consistency_graph
compare point_check: sample ~ candidate accept chi2 <= budget(0) by gaussian_ldlt
"#
    ));
    check_clean(&report);
    for name in ["graph", "point_check"] {
        violation(disposition(&report, name), "budget");
    }
}

#[test]
fn guard_certification_checks_siblings_even_when_prediction_arithmetic_fails() {
    let report = check(&format!(
        r#"{OBSERVATION}
def gate(x) when x > 0 = 0
def g(v) when v > -5 = v
theory crossing {{
  param x in [-1, 2]
  predict demo.y = sqrt(x^2 - x + 1) + gate(x)
}}
theory singular_witness {{
  param x in [-1, 2]
  predict demo.y = g(x) * 0 + 1 / x
}}
theory guard_argument {{
  param x in [-1, 2]
  predict demo.y = sqrt(x^2 - x + 1) + gate(sqrt(x^2 - x + 1))
}}
compare crossing_box: sample ~ crossing witness x = 1 accept chi2 <= 1 by consistency_graph
compare outside_box: sample ~ crossing at x in [-2, -1] accept chi2 <= 1 by consistency_graph
compare valid_guard: sample ~ singular_witness witness x = 0 accept chi2 <= 1 by consistency_graph
compare refined_guard: sample ~ guard_argument witness x = 1 accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    unresolved(disposition(&report, "crossing_box"), "gate");
    violation(disposition(&report, "outside_box"), "gate");
    for name in ["valid_guard", "refined_guard"] {
        let result = disposition(&report, name);
        assert_eq!(result.class_key(), "compared", "{name}: {result:?}");
    }
}

#[test]
fn a_guard_violation_in_a_subbox_does_not_refuse_the_outer_box() {
    let report = check(&format!(
        r#"{OBSERVATION}
def h(v) when sqrt(v^2 - v + 1) > 0 and v > 0 = v
def gate(v) = h(v) * 0
theory candidate {{
  param x in [-1, 2]
  predict demo.y = if sqrt(x^2 - x + 1) > 100 then 1 else 1 + gate(x)
}}
compare crossing: sample ~ candidate witness x = 1 accept chi2 <= 1 by consistency_graph
compare invalid_witness: sample ~ candidate witness x = -1 accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    unresolved(disposition(&report, "crossing"), "h");
    violation(disposition(&report, "invalid_witness"), "h");
}

#[test]
fn graph_scans_a_let_body_when_symbolic_calculus_fails() {
    let report = check(&format!(
        r#"{OBSERVATION}
def gate(x) when x > 0 = x
def f(x) = let y = x in if x > 0 then 1 else deriv(x, min(y, 2)) + gate(0)
def swapped(x) = let y = x in if x > 0 then 1 else gate(0) + deriv(x, min(y, 2))
theory first {{
  param x in [-1, 2]
  predict demo.y = f(x)
}}
theory second {{
  param x in [-1, 2]
  predict demo.y = swapped(x)
}}
compare model_f: sample ~ first witness x = 1 accept chi2 <= 1 by consistency_graph
compare swapped_model_f: sample ~ second witness x = 1 accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    for name in ["model_f", "swapped_model_f"] {
        unresolved(disposition(&report, name), "`gate`");
    }
}

#[test]
fn comparison_fallback_differentiates_captured_let_bindings() {
    let report = check(&format!(
        r#"{OBSERVATION}
def zero(v) when v == 0 = 1
def f(x) = let y = x in
  if x > 0 then 1 else deriv(x, min(y, 2)) + zero(deriv(x, y))
theory candidate {{
  param x in [-1, 2]
  predict demo.y = f(x)
}}
compare graph: sample ~ candidate witness x = 1 accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    unresolved(disposition(&report, "graph"), "`zero`");
}

#[test]
fn function_formals_shadow_global_definitions_and_require_function_arguments() {
    let source = r#"
def sq(v: Dimensionless): Dimensionless = v^2
def apply(f: Function[Dimensionless, Dimensionless], x: Dimensionless) = f(x)
def f(x: Dimensionless) = apply(sq, x)
"#;
    check_clean(&check(source));
    let invalid = check(&format!(
        "{source}\ndef wrap(fn: Function[Dimensionless, Dimensionless], x: Dimensionless) = fn(x)\nclaim bad: wrap(0, 1) == 1 by exact_rational"
    ));
    assert!(
        invalid.diagnostics.iter().any(|d| {
            d.code == Code::DimensionMismatch && d.message.contains("must be a function")
        }),
        "{:?}",
        invalid.diagnostics
    );
}

const HIGHER_ORDER: &str = r#"
role demo.lo: Dimensionless
role demo.hi: Dimensionless
measurement lo_sample: demo.lo = 5 +- 0.1
measurement hi_sample: demo.hi = 9 +- 0.1
def sq(v: Dimensionless): Dimensionless = v^2
def apply(f: Function[Dimensionless, Dimensionless], x: Dimensionless): Dimensionless = f(x)
def twice(f: Function[Dimensionless, Dimensionless], x: Dimensionless): Dimensionless = apply(f, apply(f, x))
def total(f: Function[Dimensionless, Dimensionless]): Dimensionless = sum(i in range(0, 4), f(i))
def band(D: Function[Dimensionless, Dimensionless], b): Dimensionless = sum(l in range(2 * b, 2 * b + 2), D(l))
def offset(tt: Function[Dimensionless, Dimensionless], D, b): Dimensionless = let l = b in tt(l) + D
theory windows {
  def tt(l) when 0 <= l < 4 = l + 2
  predict demo.lo = band(tt, 0)
  predict demo.hi = band(tt, 1)
}
theory inline_windows {
  def tt(l) when 0 <= l < 4 = l + 3
  predict demo.lo = sum(l in range(0, 2), tt(l))
  predict demo.hi = sum(l in range(2, 4), tt(l))
}
theory shifted extends windows {
  override def tt(l) when 0 <= l < 4 = l + 3
}
theory overflow extends windows {
  override predict demo.hi = band(tt, 2)
}
theory shadowing extends windows {
  def D = 1
  override predict demo.lo = offset(tt, 0, 3)
}
claim applied: apply(sq, 3) == 9
  expect conditional_result by exact_rational
claim applied_symbolic: forall x in [1, 2], apply(sq, x) == x^2
  expect conditional_result by exact_symbolic
claim applied_enclosure: forall x in [1, 2], apply(sq, x) <= 4
  expect conditional_result by interval_enclosure
claim nested: twice(sq, 2) == 16
  expect conditional_result by exact_rational
claim summed: total(sq) == sum(i in range(0, 4), sq(i))
  expect conditional_result by exact_rational
claim member: band(windows.tt, 1) == 9
  expect conditional_result by exact_rational
claim wrong: apply(sq, 3) == 10
  expect conflict by exact_rational
claim outside: band(windows.tt, 2) == 0
  expect blocked domain_violation by exact_rational
compare inherited: lo_sample, hi_sample ~ windows accept chi2 <= 1
  expect compared by gaussian_ldlt
compare inherited_graph: lo_sample, hi_sample ~ windows accept chi2 <= 1
  expect compared by consistency_graph
compare late: lo_sample, hi_sample ~ shifted accept chi2 <= 1
  expect conflict declared_budget_exceeded by gaussian_ldlt
compare inline: lo_sample, hi_sample ~ inline_windows accept chi2 <= 1
  expect conflict declared_budget_exceeded by gaussian_ldlt
compare late_graph: lo_sample, hi_sample ~ shifted accept chi2 <= 1
  expect conflict by consistency_graph
compare beyond: lo_sample, hi_sample ~ overflow accept chi2 <= 1
  expect blocked domain_violation by gaussian_ldlt
compare hygiene: lo_sample, hi_sample ~ shadowing accept chi2 <= 1
  expect compared by gaussian_ldlt
"#;

#[test]
fn function_arguments_evaluate_like_their_inlined_form() {
    let report = check(HIGHER_ORDER);
    check_clean(&report);
    for (name, passed) in &report.expectations {
        assert!(*passed, "{name}: {:?}", report.findings.get(name));
    }
    assert_eq!(disposition(&report, "late"), disposition(&report, "inline"));
    violation(disposition(&report, "outside"), "`tt`");
    violation(disposition(&report, "beyond"), "`tt`");
}

#[test]
fn copies_of_one_helper_read_each_callables_parameters() {
    let report = check(
        r#"
role demo.lo: Dimensionless
role demo.hi: Dimensionless
measurement lo_sample: demo.lo = 1 +- 0.1
measurement hi_sample: demo.hi = 3 +- 0.1
def bandsum(D: Function[Dimensionless, Dimensionless], b): Dimensionless = sum(l in range(b, b + 2), D(l))
theory pair {
  param a in [0, 2]
  param c in [0, 2]
  def fa(l) = a * l
  def fc(l) = c * l
  predict demo.lo = bandsum(fa, 0)
  predict demo.hi = bandsum(fc, 1)
}
compare graph: lo_sample, hi_sample ~ pair witness a = 1, c = 1 accept chi2 <= 1
  expect compared by consistency_graph
compare point: lo_sample, hi_sample ~ pair at a = 1, c = 1 accept chi2 <= 1
  expect compared by gaussian_ldlt
"#,
    );
    check_clean(&report);
    for (name, passed) in &report.expectations {
        assert!(*passed, "{name}: {:?}", report.findings.get(name));
    }
}

#[test]
fn function_arguments_must_match_the_function_signature() {
    for callable in ["two", "metres", "4"] {
        let report = check(&format!(
            "def two(a, b) = a + b\ndef metres(v: m): m = v\n\
             def apply(f: Function[Dimensionless, Dimensionless], x: Dimensionless): Dimensionless = f(x)\n\
             claim bad: apply({callable}, 3) == 9 by exact_rational"
        ));
        assert!(
            report.diagnostics.iter().any(|d| {
                d.code == Code::DimensionMismatch
                    && d.message
                        .contains("argument `f` of `apply` must be a function")
            }),
            "{callable}: {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn missing_function_parameter_bindings_cannot_call_a_global_definition() {
    let report = check(&format!(
        r#"{OBSERVATION}
def f(v) when v > 0 = v
theory candidate {{
  param f: Function[Dimensionless, Dimensionless]
  def result_value = f(1)
  predict demo.y = result_value
}}
claim symbolic: candidate.result_value == 1 by exact_symbolic
compare graph: sample ~ candidate accept chi2 <= 1 by consistency_graph
compare point: sample ~ candidate accept chi2 <= 1 by gaussian_ldlt
"#
    ));
    check_clean(&report);
    assert_ne!(
        disposition(&report, "symbolic").class_key(),
        "conditional_result"
    );
    for name in ["graph", "point"] {
        let result = disposition(&report, name);
        assert_ne!(result.class_key(), "compared", "{name}: {result:?}");
    }
}

#[test]
fn quantified_inline_tables_carry_ontology_ledger_and_dataset_lineage() {
    let source = r#"
role demo.y: Dimensionless
assumption ontology.hidden: ontology
inference source_limit: demo.y = 1 +- 0.1 { assuming ontology.hidden }
table cells(v)
  | row => if 1 == 1 then 1 else source_limit
claim table_check: forall r in cells, r["v"] == 1 by exact_rational
inference relay_limit: demo.y = 1 +- 0.1 { derived from table_check }
theory candidate { predict demo.y = 1 }
compare joint_check: source_limit, relay_limit ~ candidate accept chi2 <= 1 by consistency_graph
"#;
    let report = check(source);
    check_clean(&report);
    assert_eq!(
        disposition(&report, "table_check").class_key(),
        "conditional_result"
    );
    assert!(
        report.findings["table_check"]
            .assumptions
            .contains("ontology.hidden")
    );
    let joint = disposition(&report, "joint_check");
    assert!(
        matches!(
            joint,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                ..
            }
        ),
        "{joint:?}"
    );

    let raw = check(&source.replace("inference relay_limit", "measurement relay_limit"));
    assert!(
        raw.diagnostics
            .iter()
            .any(|d| d.code == Code::OntologyInMeasurement),
        "{:?}",
        raw.diagnostics
    );
}

#[test]
fn guarded_calls_in_guard_operands_use_the_parameter_box_for_literal_pricing() {
    let price = |guard| {
        let source = format!(
            r#"
theory candidate {{
  param z in [1, 2]
  def pos(v) when v > 0 = v
  def pred when {guard} = z
  predict demo.y = pred
}}
"#
        );
        audit_candidate(&source, "").complexity.numeric_literals
    };
    assert_eq!(
        price("pos(z) + pos(z) + pos(z) > 1"),
        price("3 * pos(z) > 1")
    );
}

#[test]
fn a_claim_accept_threshold_carries_ontology_into_derived_measurements() {
    let raw = check(
        r#"
role demo.y: Dimensionless
assumption ontology.hidden: ontology
inference source_limit: demo.y = 1 +- 0.1 { assuming ontology.hidden }
table thresholds(v)
  | row => source_limit
claim upstream: 1 == 1 accept 0 < sum(r in thresholds, r["v"]) by exact_rational
measurement raw: demo.y = 1 +- 0.1 { derived from upstream }
"#,
    );
    assert!(
        raw.diagnostics
            .iter()
            .any(|d| d.code == Code::OntologyInMeasurement),
        "{:?}",
        raw.diagnostics
    );
}

#[test]
fn an_inline_cell_can_close_a_guard_dependency_cycle() {
    let report = check(
        r#"
table values(v)
  | row => gate(1)
def gate(x) when sum(r in values, r["v"]) > 0 = x
"#,
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DependencyCycle),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn a_claim_accept_guard_can_close_a_dependency_cycle() {
    let report = check(
        r#"
role demo.y: Dimensionless
def gate(x) when relay > 0 = x
claim upstream: 1 == 1 accept gate(1) == 1 by exact_rational
inference relay: demo.y = 1 +- 0.1 { derived from upstream }
"#,
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DependencyCycle),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn guard_derivatives_use_distinct_formals_even_when_actual_arguments_alias() {
    let report = check(&format!(
        r#"{OBSERVATION}
def f(x, y) when deriv(x, y) == 1 = 7
def g(x, y) when deriv(x, x) == 1 = 7
claim invalid: forall t in [1, 2], f(t, t) == 7 by exact_symbolic
claim same_formal: forall t in [1, 2], g(t, t) == 7 by exact_symbolic
theory invalid_model {{
  param t: Dimensionless
  predict demo.y = f(t, t)
}}
theory valid_model {{
  param t: Dimensionless
  predict demo.y = g(t, t) - 6
}}
compare point_invalid: sample ~ invalid_model at t = 1 accept chi2 <= 1 by gaussian_ldlt
compare point_valid: sample ~ valid_model at t = 1 accept chi2 <= 1 by gaussian_ldlt
compare box_invalid: sample ~ invalid_model at t in [1, 2] accept chi2 <= 1 by consistency_graph
compare box_valid: sample ~ valid_model at t in [1, 2] accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    for name in ["invalid", "point_invalid", "box_invalid"] {
        violation(disposition(&report, name), "`f`");
    }
    assert_eq!(
        disposition(&report, "same_formal").class_key(),
        "conditional_result"
    );
    for name in ["point_valid", "box_valid"] {
        assert_eq!(disposition(&report, name).class_key(), "compared", "{name}");
    }
}

#[test]
fn consistency_guard_derivatives_follow_let_bindings_over_a_parameter_box() {
    let report = check(&format!(
        r#"{OBSERVATION}
def good(x) when (let y = x in deriv(x, y)) == 1 = x
def bad(x) when (let y = x in deriv(x, y)) == 0 = x
theory valid_model {{
  param x: Dimensionless
  predict demo.y = good(x)
}}
theory invalid_model {{
  param x: Dimensionless
  predict demo.y = bad(x)
}}
compare valid_box: sample ~ valid_model at x in [1, 2] accept chi2 <= 1 by consistency_graph
compare invalid_box: sample ~ invalid_model at x in [1, 2] accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    let valid = disposition(&report, "valid_box");
    assert_eq!(valid.class_key(), "compared", "{valid:?}");
    violation(disposition(&report, "invalid_box"), "`bad`");
}

#[test]
fn a_derivative_preserves_guard_ranges_in_sibling_terms() {
    let report = check(
        r#"
def posit(x) when x > 0 = x
claim inside: forall x in [1, 2], deriv(x, x^2) + posit(x) == 3 * x by exact_symbolic
claim outside: forall x in [-2, -1], deriv(x, x^2) + posit(x) == 3 * x by exact_symbolic
"#,
    );
    check_clean(&report);
    assert_eq!(
        disposition(&report, "inside").class_key(),
        "conditional_result"
    );
    violation(disposition(&report, "outside"), "posit");
}

#[test]
fn derivatives_preserve_guards_on_let_bound_locals() {
    let report = check(
        r#"
def isolated(v) when v == 0 = v
claim direct: forall x in [0, 0], deriv(x, isolated(x)) == 1 by exact_symbolic
claim let_in_derivative: forall x in [0, 0],
  deriv(x, let y = isolated(x) in y) == 1 by exact_symbolic
claim inactive_let_in_derivative: forall x in [0, 0],
  deriv(x, let y = isolated(x) in if 1 == 1 then x else y) == 1 by exact_symbolic
claim via_let: forall x in [0, 0], (let y = isolated(x) in deriv(x, y)) == 1 by exact_symbolic
claim via_alias: forall x in [0, 0],
  (let y = isolated(x) in let z = y in deriv(x, z)) == 1 by exact_symbolic
claim sibling: forall x in [0, 0],
  (let y = isolated(x) in deriv(x, x) + y) == 1 + x by exact_symbolic
claim shadowed: forall x in [0, 0],
  (let y = isolated(x) in y + (let y = x in deriv(x, y))) == 1 + x by exact_symbolic
claim inactive: forall x in [0, 0],
  (let y = if 1 == 1 then x else isolated(x) in deriv(x, y)) == 1 by exact_symbolic
"#,
    );
    check_clean(&report);
    for name in ["direct", "let_in_derivative", "via_let", "via_alias"] {
        unresolved(disposition(&report, name), "isolated");
    }
    for name in [
        "inactive_let_in_derivative",
        "sibling",
        "shadowed",
        "inactive",
    ] {
        let result = disposition(&report, name);
        assert_eq!(
            result.class_key(),
            "conditional_result",
            "{name}: {result:?}"
        );
    }
}

#[test]
fn comparison_derivatives_preserve_guard_ranges_in_let_bindings() {
    let report = check(
        r#"
role demo.y: Dimensionless
measurement sample: demo.y = 6 +- 0.1
def pos(x) when x > 0 = x
def isolated(x) when x == 0 = x
def with_let(x) = let y = pos(x) in deriv(x, x^2) + y
theory direct {
  param x: Dimensionless
  predict demo.y = deriv(x, x^2) + pos(x)
}
theory sibling {
  param x: Dimensionless
  predict demo.y = let y = pos(x) in deriv(x, x^2) + y
}
theory formal {
  param x: Dimensionless
  predict demo.y = with_let(x)
}
theory inside {
  param x: Dimensionless
  predict demo.y = deriv(x, let y = isolated(x) in y)
}
theory captured {
  param x: Dimensionless
  predict demo.y = let y = isolated(x) in deriv(x, y)
}
compare direct_pass: sample ~ direct at x = 2 accept chi2 <= 1 by gaussian_ldlt
compare direct_fail: sample ~ direct at x = -2 accept chi2 <= 1 by gaussian_ldlt
compare sibling_pass: sample ~ sibling at x = 2 accept chi2 <= 1 by gaussian_ldlt
compare sibling_fail: sample ~ sibling at x = -2 accept chi2 <= 1 by gaussian_ldlt
compare box_pass: sample ~ sibling at x in [2, 2.01] witness x = 2
  accept chi2 <= 1 by consistency_graph
compare box_fail: sample ~ sibling at x in [-2, -1] accept chi2 <= 1 by consistency_graph
compare formal_pass: sample ~ formal at x = 2 accept chi2 <= 1 by gaussian_ldlt
compare formal_fail: sample ~ formal at x = -2 accept chi2 <= 1 by gaussian_ldlt
compare inside_zero: sample ~ inside at x = 0 accept chi2 <= 1 by gaussian_ldlt
compare captured_zero: sample ~ captured at x = 0 accept chi2 <= 1 by gaussian_ldlt
compare inside_outside: sample ~ inside at x = 2 accept chi2 <= 1 by gaussian_ldlt
compare captured_outside: sample ~ captured at x = 2 accept chi2 <= 1 by gaussian_ldlt
"#,
    );
    check_clean(&report);
    for name in ["direct_pass", "sibling_pass", "formal_pass"] {
        let finding = &report.findings[name];
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        assert_eq!(finding.measures["predicted"], "6");
    }
    assert_eq!(disposition(&report, "box_pass").class_key(), "compared");
    for name in ["direct_fail", "sibling_fail", "formal_fail", "box_fail"] {
        violation(disposition(&report, name), "pos");
    }
    for name in ["inside_zero", "captured_zero"] {
        unresolved(disposition(&report, name), "isolated");
    }
    for name in ["inside_outside", "captured_outside"] {
        violation(disposition(&report, name), "isolated");
    }
}

#[test]
fn chi2_in_a_claim_accept_is_a_user_definition() {
    let source = r#"
role demo.y: Dimensionless
assumption ontology.hidden: ontology
theory calibration {
  assume ontology.hidden
  def threshold = 1
}
def chi2 = calibration.threshold
claim upstream: 1 == 1 accept 0 < chi2 by exact_rational
"#;
    let report = check(source);
    check_clean(&report);
    assert_eq!(
        disposition(&report, "upstream").class_key(),
        "conditional_result"
    );
    assert!(
        report.findings["upstream"]
            .assumptions
            .contains("ontology.hidden")
    );

    let raw = check(&format!(
        "{source}\nmeasurement raw: demo.y = 1 +- 0.1 {{ derived from upstream }}"
    ));
    assert!(
        raw.diagnostics
            .iter()
            .any(|d| d.code == Code::OntologyInMeasurement),
        "{:?}",
        raw.diagnostics
    );
}

#[test]
fn a_claim_accept_threshold_carries_inline_table_lineage() {
    let report = check(&format!(
        r#"{OBSERVATION}
table cells(v)
  | row => if 1 == 1 then 1 else sample
claim table_check: 1 == 1 accept sum(r in cells, r["v"]) == 1 by exact_rational
inference relay: demo.y = 1 +- 0.1 {{ derived from table_check }}
theory candidate {{ predict demo.y = 1 }}
compare joint_check: sample, relay ~ candidate accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    assert_eq!(
        disposition(&report, "table_check").class_key(),
        "conditional_result"
    );
    let joint = disposition(&report, "joint_check");
    assert!(
        matches!(
            joint,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                ..
            }
        ),
        "{joint:?}"
    );
}

#[test]
fn a_compare_accept_threshold_carries_ontology_into_derived_measurements() {
    let source = format!(
        r#"{OBSERVATION}
assumption ontology.hidden: ontology
theory calibration {{
  assume ontology.hidden
  def threshold = 1
}}
theory candidate {{ predict demo.y = 1 }}
def budget = calibration.threshold
compare upstream: sample ~ candidate accept chi2 <= calibration.threshold by consistency_graph
compare named_budget: sample ~ candidate accept chi2 <= budget by consistency_graph
"#
    );
    let report = check(&source);
    check_clean(&report);
    for name in ["upstream", "named_budget"] {
        assert_eq!(disposition(&report, name).class_key(), "compared");
        let raw = check(&format!(
            "{source}\nmeasurement raw: demo.y = 1 +- 0.1 {{ derived from {name} }}"
        ));
        assert!(
            raw.diagnostics
                .iter()
                .any(|d| d.code == Code::OntologyInMeasurement),
            "{name}: {:?}",
            raw.diagnostics
        );
        assert!(
            report.findings[name]
                .assumptions
                .contains("ontology.hidden")
        );
    }
}

#[test]
fn guarded_judge_bindings_carry_ontology_into_derived_measurements() {
    let source = format!(
        r#"{OBSERVATION}
assumption ontology.hidden: ontology
theory calibration {{
  assume ontology.hidden
  def minimum = 0
}}
def guarded(x) when x > calibration.minimum = x
theory candidate {{
  param x: Dimensionless in [1, 2]
  predict demo.y = x
}}
claim claim_at: 1 == 1 at x = guarded(1) by exact_rational
claim claim_witness: exists x in [1, 2], x == 1 witness x = guarded(1) by exact_witness
compare compare_at: sample ~ candidate at x in [guarded(1), 2]
  accept chi2 <= 1 by consistency_graph
compare compare_witness: sample ~ candidate witness x = guarded(1)
  accept chi2 <= 1 by consistency_graph
"#
    );
    let report = check(&source);
    check_clean(&report);
    for name in ["claim_at", "claim_witness", "compare_at", "compare_witness"] {
        assert!(
            report.findings[name]
                .assumptions
                .contains("ontology.hidden")
        );
        let raw = check(&format!(
            "{source}\nmeasurement raw: demo.y = 1 +- 0.1 {{ derived from {name} }}"
        ));
        assert!(
            raw.diagnostics
                .iter()
                .any(|d| d.code == Code::OntologyInMeasurement),
            "{name}: {:?}",
            raw.diagnostics
        );
    }
}

#[test]
fn a_comparison_statistic_does_not_read_a_global_definition_of_the_same_name() {
    let report = check(&format!(
        r#"{OBSERVATION}
def chi2 = sample
assumption ontology.hidden: ontology
theory calibration {{
  assume ontology.hidden
  def threshold = 1
}}
def pull = 10 + calibration.threshold
theory candidate {{ predict demo.y = 1 }}
compare aggregate: sample ~ candidate accept chi2 <= 1 by consistency_graph
compare block: sample ~ candidate accept sample.chi2 <= 1 by consistency_graph
compare stat: sample ~ candidate accept pull < 3 by gaussian_ldlt
measurement raw: demo.y = 1 +- 0.1 {{ derived from stat }}
"#
    ));
    check_clean(&report);
    for name in ["aggregate", "block", "stat"] {
        let finding = &report.findings[name];
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        assert_eq!(finding.measures["chi2"], "0");
        assert!(!finding.assumptions.contains("ontology.hidden"));
    }
}

#[test]
fn unavailable_comparison_statistics_never_read_global_definitions() {
    let source = format!(
        r#"{OBSERVATION}
theory candidate {{ predict demo.y = 1 }}
compare p: sample ~ candidate accept p_value > 0.05 by gaussian_ldlt
compare e: sample ~ candidate accept excess <= 1 by gaussian_ldlt
compare local_stat: sample ~ candidate accept (let p_value = 1 in p_value) > 0.05
  by gaussian_ldlt
"#
    );
    let without = check(&source);
    let with = check(&format!(
        r#"{source}
assumption ontology.hidden: ontology
theory calibration {{
  assume ontology.hidden
  def threshold = 1
}}
def p_value = calibration.threshold
def excess = calibration.threshold
"#
    ));
    for report in [&without, &with] {
        check_clean(report);
        assert_eq!(disposition(report, "local_stat").class_key(), "compared");
    }
    for name in ["p", "e"] {
        let finding = &with.findings[name];
        assert_eq!(finding.disposition.class_key(), "unassessed", "{finding:?}");
        assert_eq!(finding, &without.findings[name]);
        assert!(!finding.assumptions.contains("ontology.hidden"));
    }
}

#[test]
fn profiled_budgets_shadow_statistics_and_propagate_definition_guards() {
    let report = check(
        r#"
assumption stat.g: statistical
bounded free_shift: abs(delta) <= inf
role demo.y: Dimensionless
measurement shifted: demo.y as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming stat.g
  shared free_shift along 1
}
measurement anchor: demo.y = 10 +- 1
theory candidate { predict demo.y = 0 }
def chi2 = 0
def cap(x) when x > 0 = x
def good(x) when (let y = x in deriv(x, y)) == 1 = x
def bad(x) when (let y = x in deriv(x, y)) == 0 = x
def isolated(x) when x == 0 = x
def uncertain_cap(x) when deriv(x, isolated(x)) == 1 = 2
def test(x) = let y = x in deriv(x, min(y, 2)) + cap(0)
def zero(v) when v == 0 = 1
def fallback(x) = let y = x in
  if x > 0 then 1 else deriv(x, min(y, 2)) + zero(deriv(x, y))
compare bounded_fallback: shifted, anchor ~ candidate
  accept chi2 <= fallback(sqrt(2)^2 - 2) by bounded_gaussian
def wrapper(x) = let y = x in deriv(x, y) + cap(x)
def invalid_wrapper(x) = let y = x in deriv(x, y) + cap(x) + cap(0)
compare wrapped_stat: shifted, anchor ~ candidate accept wrapper(chi2) <= 50 by bounded_gaussian
compare direct_stat: shifted, anchor ~ candidate accept 1 + cap(chi2) <= 50 by bounded_gaussian
compare invalid_wrapped_stat: shifted, anchor ~ candidate
  accept invalid_wrapper(chi2) <= 50 by bounded_gaussian
compare good_let: shifted ~ candidate accept chi2 <= good(3) by bounded_gaussian
compare bad_let: shifted ~ candidate accept chi2 <= bad(3) by bounded_gaussian
compare control: anchor ~ candidate accept chi2 <= uncertain_cap(0) by gaussian_ldlt
compare one: shifted ~ candidate accept chi2 <= uncertain_cap(0) by bounded_gaussian
compare two: shifted, anchor ~ candidate
  accept chi2 <= 1
  accept abs(pull) <= uncertain_cap(0)
  by bounded_gaussian
compare invalid_after_uncertain: shifted, anchor ~ candidate
  accept abs(pull) <= uncertain_cap(0)
  accept chi2 <= cap(0)
  by bounded_gaussian
compare recursive: shifted, anchor ~ candidate accept chi2 <= chi2 by bounded_gaussian
compare stat_in_budget_operand: shifted, anchor ~ candidate accept cap(chi2) <= 50 by bounded_gaussian
compare invalid: shifted, anchor ~ candidate accept chi2 <= cap(0) by bounded_gaussian
compare invalid_degenerate: shifted ~ candidate accept chi2 <= cap(0) by bounded_gaussian
compare invalid_after_tight: shifted, anchor ~ candidate
  accept chi2 <= 1
  accept chi2 <= cap(0)
  by bounded_gaussian
compare invalid_pull_after_tight: shifted, anchor ~ candidate
  accept chi2 <= 1
  accept abs(pull) <= cap(0)
  by bounded_gaussian
compare invalid_within_operand: shifted, anchor ~ candidate
  accept abs(pull) + cap(0) <= 1
  by bounded_gaussian
compare invalid_in_let_body: shifted, anchor ~ candidate
  accept chi2 <= 1
  accept abs(pull) <= test(1)
  by bounded_gaussian
compare tight: shifted, anchor ~ candidate accept chi2 <= cap(1) by bounded_gaussian
compare loose: shifted, anchor ~ candidate accept chi2 <= cap(101) by bounded_gaussian
"#,
    );
    check_clean(&report);
    unresolved(disposition(&report, "bounded_fallback"), "`zero`");
    let good_let = disposition(&report, "good_let");
    assert_eq!(good_let.class_key(), "non_identifiable", "{good_let:?}");
    violation(disposition(&report, "bad_let"), "`bad`");
    for name in ["control", "one", "two"] {
        unresolved(disposition(&report, name), "`isolated`");
    }
    for name in [
        "recursive",
        "stat_in_budget_operand",
        "wrapped_stat",
        "direct_stat",
    ] {
        let result = disposition(&report, name);
        assert_eq!(result.class_key(), "non_identifiable", "{name}: {result:?}");
    }
    for name in [
        "invalid",
        "invalid_after_uncertain",
        "invalid_degenerate",
        "invalid_after_tight",
        "invalid_pull_after_tight",
        "invalid_within_operand",
        "invalid_in_let_body",
        "invalid_wrapped_stat",
    ] {
        violation(disposition(&report, name), "cap");
    }
    assert_eq!(disposition(&report, "tight").class_key(), "conflict");
    assert_eq!(
        disposition(&report, "loose").class_key(),
        "non_identifiable"
    );
}

#[test]
fn lean_claims_distinguish_uncertified_guards_from_violations() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("guards.plumb");
    std::fs::write(dir.path().join("proof.lean"), "trivial\n").unwrap();
    std::fs::write(
        &entry,
        r#"
def isolated(x) when x == 0 = x
def threshold(x) when deriv(x, isolated(x)) == 1 = 2
def needszero(v) when v == 0 = 2
def forward(v) = needszero(v)
def wrapped(x) = forward(deriv(x, isolated(x)))
claim external: threshold(0) == 2 by lean "proof.lean"
claim forwarded: wrapped(0) == 2 by lean "proof.lean"
claim violated: isolated(1) == 1 by lean "proof.lean"
"#,
    )
    .unwrap();
    let run = plumb::runner::run_check(
        &entry,
        plumb::runner::RunOptions {
            std_root: plumb::runner::default_std_root().as_deref(),
            ..Default::default()
        },
    )
    .unwrap();
    check_clean(&run.report);
    unresolved(disposition(&run.report, "external"), "`isolated`");
    unresolved(disposition(&run.report, "forwarded"), "`isolated`");
    violation(disposition(&run.report, "violated"), "`isolated`");
}

#[test]
fn lean_let_bindings_preserve_derivatives_and_ignore_inactive_values() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("guards.plumb");
    std::fs::write(dir.path().join("proof.lean"), "rfl\n").unwrap();
    std::fs::write(
        &entry,
        r#"
def f(x) when (let y = x in deriv(x, y)) == 0 = 2
def isolated(x) when x == 0 = x
claim external: f(3) == 2 by lean "proof.lean"
claim native: f(3) == 2 by exact_rational
claim inactive: (let y = isolated(1) in if 1 == 1 then 0 else y) == 0 by lean "proof.lean"
claim inactive_native: (let y = isolated(1) in if 1 == 1 then 0 else y) == 0 by exact_rational
"#,
    )
    .unwrap();
    let run = plumb::runner::run_check(
        &entry,
        plumb::runner::RunOptions {
            std_root: plumb::runner::default_std_root().as_deref(),
            ..Default::default()
        },
    )
    .unwrap();
    check_clean(&run.report);
    for name in ["external", "native"] {
        violation(disposition(&run.report, name), "`f`");
    }
    let native = disposition(&run.report, "inactive_native");
    assert_eq!(native.class_key(), "conditional_result", "{native:?}");
    let lean = disposition(&run.report, "inactive");
    if std::env::var("PLUMB_REQUIRE_LEAN").as_deref() != Ok("1")
        && matches!(
            lean,
            Disposition::Blocked {
                reason: RefusalReason::BackendUnavailable,
                ..
            }
        )
    {
        return;
    }
    assert_eq!(lean.class_key(), "conditional_result", "{lean:?}");
}

#[test]
fn consistency_graph_refuses_budgets_that_read_comparison_statistics() {
    let report = check(&format!(
        r#"{OBSERVATION}
def pull = 1
def chi2 = 1
theory candidate {{ predict demo.y = 1 }}
compare from_pull: sample ~ candidate accept chi2 <= pull by consistency_graph
compare from_chi2: sample ~ candidate accept chi2 <= chi2 by consistency_graph
compare from_block: sample ~ candidate accept chi2 <= sample.chi2 by consistency_graph
compare local_budget: sample ~ candidate accept chi2 <= (let pull = 1 in pull)
  by consistency_graph
"#
    ));
    check_clean(&report);
    for (name, statistic) in [
        ("from_pull", "pull"),
        ("from_chi2", "chi2"),
        ("from_block", "sample.chi2"),
    ] {
        let result = disposition(&report, name);
        assert!(
            matches!(
                result,
                Disposition::Blocked {
                    reason: RefusalReason::IncompatibleConditioning,
                    detail,
                    ..
                } if detail.contains(&format!("statistic `{statistic}`"))
            ),
            "{result:?}"
        );
    }
    assert_eq!(disposition(&report, "local_budget").class_key(), "compared");
}

#[test]
fn branch_refinement_preserves_theory_parameter_identity() {
    for condition in ["x", "y"] {
        let report = check(&format!(
            r#"{OBSERVATION}
def zero(v) when v == 0 = 1
theory candidate {{
  param x in [-1, 2]
  predict demo.y = let y = x in
    if {condition} > 0 then 1 else deriv(x, min(y, 2)) + zero(deriv(x, y))
}}
compare box: sample ~ candidate witness x = 1 accept chi2 <= 1 by consistency_graph
compare point: sample ~ candidate at x = -1 accept chi2 <= 1 by consistency_graph
"#
        ));
        check_clean(&report);
        unresolved(disposition(&report, "box"), "`zero`");
        violation(disposition(&report, "point"), "`zero`");
    }
}

#[test]
fn delayed_lets_see_only_their_active_branch_refinements() {
    let report = check(&format!(
        r#"{OBSERVATION}
def cap(v) when v >= 1 = 1
theory valid_branch {{
  param x in [-1, 2]
  predict demo.y = let y = cap(x) in if x >= 1 then y else 1
}}
theory invalid {{
  param x in [-1, 2]
  predict demo.y = let y = cap(x) in if x >= 1 then 1 else y
}}
theory both {{
  param x in [-1, 2]
  predict demo.y = let y = cap(x) in if x >= 1 then y else y
}}
compare pass: sample ~ valid_branch witness x = -1 accept chi2 <= 1 by consistency_graph
compare fail: sample ~ invalid witness x = 1 accept chi2 <= 1 by consistency_graph
compare both_arms: sample ~ both witness x = 1 accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    let pass = disposition(&report, "pass");
    assert_eq!(pass.class_key(), "compared", "{pass:?}");
    unresolved(disposition(&report, "fail"), "`cap`");
    unresolved(disposition(&report, "both_arms"), "`cap`");
}

#[test]
fn uncertified_guard_derivative_cannot_prove_the_guard_false() {
    let report = check(
        r#"
def isolated(t) when t == 3 = t^2
def slopeeq(x) when deriv(x, isolated(x)) == 0 = 2
claim direct: forall x in [3, 3], deriv(x, isolated(x)) == 0 by exact_symbolic
claim wrapped: slopeeq(3) == 2 by exact_rational
claim violated: slopeeq(4) == 2 by exact_rational
"#,
    );
    check_clean(&report);
    unresolved(disposition(&report, "direct"), "`isolated`");
    unresolved(disposition(&report, "wrapped"), "`isolated`");
    violation(disposition(&report, "violated"), "`isolated`");
}

#[test]
fn guarded_callee_cannot_certify_uncertain_derivative_arguments() {
    let report = check(
        r#"
def isolated(t) when t == 3 = t^2
def needszero(v) when v == 0 = 2
def wrapped(x) = needszero(deriv(x, isolated(x)))
claim result: wrapped(3) == 2 by exact_rational
"#,
    );
    check_clean(&report);
    unresolved(disposition(&report, "result"), "`isolated`");
}

#[test]
fn member_guards_see_active_parameter_refinements() {
    let report = check(&format!(
        r#"{OBSERVATION}
theory valid_branch {{
  param x in [-1, 2]
  def capped when x >= 1 = 1
  predict demo.y = if x >= 1 then capped else 1
}}
theory invalid {{
  param x in [-1, 2]
  def capped when x >= 1 = 1
  predict demo.y = if x >= 1 then 1 else capped
}}
compare pass: sample ~ valid_branch witness x = -1 accept chi2 <= 1 by consistency_graph
compare fail: sample ~ invalid at x = -1 accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    let pass = disposition(&report, "pass");
    assert_eq!(pass.class_key(), "compared", "{pass:?}");
    violation(disposition(&report, "fail"), "`capped`");
}

#[test]
fn constant_helper_guard_certifies_under_differentiation() {
    let report = check(
        r#"
def positive(t) when t > 0 = t
def f(t) when positive(1) < 0 = t^2
claim result: forall x in [3, 3], deriv(x, f(x)) == 6 by exact_symbolic
"#,
    );
    check_clean(&report);
    violation(disposition(&report, "result"), "`f`");
}

#[test]
fn shared_lets_preserve_guard_coordinate_dependence() {
    let mut source = String::from(
        r#"
def isolated(t) when t == 3 = t^2
def g(t) = let y = t + 1 in isolated(y)
def transitive(t) = let y = t + 1 in let z = y * 2 in isolated(z / 2)
def slope(x) = deriv(x, g(x))
def nested(x) = deriv(x, transitive(x))
def fixed(x, u) = deriv(x, let y = u + 1 in isolated(y) + x)
"#,
    );
    let mut cases = Vec::new();
    for method in ["exact_rational", "exact_symbolic", "interval_enclosure"] {
        for definition in ["slope", "nested"] {
            for guess in [0, 6] {
                let name = format!("{definition}_{guess}_{method}");
                source.push_str(&format!(
                    "claim {name}: {definition}(2) == {guess} by {method}\n"
                ));
                cases.push(name);
            }
        }
    }
    source.push_str("claim independent: fixed(2, 2) == 1 by exact_rational");
    let report = check(&source);
    check_clean(&report);
    for name in cases {
        unresolved(disposition(&report, &name), "`isolated`");
    }
    assert_eq!(
        disposition(&report, "independent").class_key(),
        "conditional_result"
    );
}

#[test]
fn forwarding_def_preserves_uncertified_derivative_arguments() {
    let report = check(
        r#"
def isolated(t) when t == 3 = t^2
def needszero(v) when v == 0 = 2
def forward(v) = needszero(v)
def relay(v) = forward(v)
def ignore(v) = 2
def skip(v) = ignore(v)
def never when 1 == 0 = 2
def wrapped(x) = forward(deriv(x, isolated(x)))
def deeper(x) = relay(deriv(x, isolated(x)))
def ignored(x) = skip(deriv(x, isolated(x)))
def branch(x) = if deriv(x, isolated(x)) == 6 then never else 2
def branch_let(x) = let y = deriv(x, isolated(x)) in if y == 6 then never else 2
def partial(x) = ignore(if x == 3 then 1 else isolated(x))
def partial_slope(x) = deriv(x, partial(x))
def captured(x) = let y = if x == 3 then 1 else isolated(x) in deriv(x, ignore(y))
claim strict_neighborhood: partial_slope(3) == 0 by exact_rational
claim captured_neighborhood: captured(3) == 0 by exact_rational
claim result: wrapped(3) == 2 by exact_rational
claim deep_result: deeper(3) == 2 by exact_rational
claim control_flow: branch(3) == 2 by exact_rational
claim delayed_control_flow: branch_let(3) == 2 by exact_rational
claim unused_uncertain: ignored(3) == 2 by exact_rational
claim unused_violated: ignored(4) == 2 by exact_rational
claim known_zero: relay(0) == 2 by exact_rational
claim known_nonzero: relay(6) == 2 by exact_rational
"#,
    );
    check_clean(&report);
    for name in [
        "result",
        "deep_result",
        "control_flow",
        "strict_neighborhood",
        "captured_neighborhood",
        "delayed_control_flow",
        "unused_uncertain",
    ] {
        unresolved(disposition(&report, name), "`isolated`");
    }
    violation(disposition(&report, "unused_violated"), "`isolated`");
    assert_eq!(
        disposition(&report, "known_zero").class_key(),
        "conditional_result"
    );
    violation(disposition(&report, "known_nonzero"), "`needszero`");
}

#[test]
fn branch_refinements_reach_sibling_predictions_and_aliased_parameters() {
    let report = check(&format!(
        r#"{OBSERVATION}
role demo.intermediate: Dimensionless
theory sibling {{
  param x in [-1, 2]
  def capped when x >= 1 = 1
  predict outputs {{
    demo.intermediate = capped
    demo.y = if x >= 1 then demo.intermediate else 1
  }}
}}
theory alias {{
  param x in [-1, 2]
  def capped when x >= 1 = 1
  predict demo.y = let y = x in if y >= 1 then capped else 1
}}
theory transitive {{
  param x in [-1, 2]
  def capped when x >= 1 = 1
  predict demo.y = let y = x in let z = y in if z >= 1 then capped else 1
}}
theory invalid {{
  param x in [-1, 2]
  def capped when x >= 1 = 1
  predict demo.y = let y = x in if y >= 1 then 1 else capped
}}
compare sibling_pass: sample ~ sibling witness x = -1 accept chi2 <= 1 by consistency_graph
compare alias_pass: sample ~ alias witness x = -1 accept chi2 <= 1 by consistency_graph
compare transitive_pass: sample ~ transitive witness x = -1 accept chi2 <= 1 by consistency_graph
compare invalid_box: sample ~ invalid witness x = 1 accept chi2 <= 1 by consistency_graph
compare invalid_point: sample ~ invalid at x = -1 accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    for name in ["sibling_pass", "alias_pass", "transitive_pass"] {
        let result = disposition(&report, name);
        assert_eq!(result.class_key(), "compared", "{result:?}");
    }
    unresolved(disposition(&report, "invalid_box"), "`capped`");
    violation(disposition(&report, "invalid_point"), "`capped`");
}

#[test]
fn branch_bounds_follow_captured_names_across_shadowing() {
    let report = check(&format!(
        r#"{OBSERVATION}
role demo.intermediate: Dimensionless
theory shadow {{
  param x in [-1, 2]
  def capped when x >= 1 = 1
  predict outputs {{
    demo.intermediate = capped
    demo.y = let y = x in let x = 0 in let result = demo.intermediate + x in
      if y >= 1 then result else 1
  }}
}}
theory invalid {{
  param x in [-1, 2]
  def capped when x >= 1 = 1
  predict demo.y = let x = -x in let y = x in if y >= 1 then capped else 1
}}
theory other {{
  param x: Dimensionless
  def guarded when x >= 1 = 1
}}
theory collision {{
  param t in [-1, 2]
  def x = t + 1
  predict demo.y = if x >= 1 then other.guarded else 1
}}
compare shadow_pass: sample ~ shadow witness x = -1 accept chi2 <= 1 by consistency_graph
compare shadow_fail: sample ~ invalid witness x = 1 accept chi2 <= 1 by consistency_graph
compare collision_box: sample ~ collision witness t = -1 accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    let pass = disposition(&report, "shadow_pass");
    assert_eq!(pass.class_key(), "compared", "{pass:?}");
    assert!(
        matches!(
            disposition(&report, "shadow_fail"),
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::WorkLimit,
                    detail,
                }
            } if detail.contains("max_validated_boxes")
                && detail.contains("domain guard")
                && detail.contains("`capped`")
        ),
        "{:?}",
        disposition(&report, "shadow_fail"),
    );
    assert!(
        matches!(
            disposition(&report, "collision_box"),
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::WorkLimit,
                    detail,
                }
            } if detail.contains("max_validated_boxes")
                && detail.contains("domain guard")
                && detail.contains("`guarded`")
        ),
        "{:?}",
        disposition(&report, "collision_box"),
    );
}

#[test]
fn guarded_table_cells_follow_the_selected_row() {
    let report = check(
        r#"
def positive(x) when x > 0 = x
table samples(k, x)
  | first => 0, positive(2)
  | second => 1, positive(-1)
claim selected: forall i in [0, 0], samples[i]["x"] == 2 by interval_enclosure
claim failed: lookup(r in samples where r["k"] == 1, r["x"]) == 2 by exact_rational
claim fails_budget: sum(i in range(0, 1), samples[i]["x"]) < 2 by exact_rational
claim uncertain: forall i in [0, 1], samples[i]["x"] == 2 by interval_enclosure
"#,
    );
    check_clean(&report);
    assert_eq!(
        disposition(&report, "selected").class_key(),
        "conditional_result"
    );
    violation(disposition(&report, "failed"), "positive");
    assert_eq!(disposition(&report, "fails_budget").class_key(), "conflict");
    unresolved(disposition(&report, "uncertain"), "positive");
}

#[test]
fn array_operands_preserve_prediction_guard_failures() {
    let report = check(&format!(
        r#"{OBSERVATION}
def gate(x) when x > 0 = 0
theory candidate {{
  param x in [-1, 2]
  predict demo.y = [sqrt(x^2 - x + 1), gate(x)][0]
}}
compare crossing: sample ~ candidate witness x = 1 accept chi2 <= 1 by consistency_graph
"#
    ));
    check_clean(&report);
    unresolved(disposition(&report, "crossing"), "gate");
}
