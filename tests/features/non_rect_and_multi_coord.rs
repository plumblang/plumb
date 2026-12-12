use plumb::check::{
    MemoryStore, Report, audit_with_modules_and_fixed, check_with_modules,
    parity_point_with_modules,
};
use plumb::domain::{AuditStatus, Disposition, Finding, RefusalReason};
use plumb::evaluate::num::{q_from_str, q_int};
use plumb::syntax::{
    ast::{ItemKind, Member},
    diag::Code,
    parser,
    span::{FileId, SourceFile},
};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

const CPL: &str = r#"
role demo.sum : Dimensionless
measurement reading : demo.sum = 1/4 +- 1

theory prior {
  param w0 in [-3, 1]
  param wa in [-3, 2]
  def early = w0 + wa
  where early < 0
  predict demo.sum = early
}
compare test : reading ~ prior
  accept chi2 <= 1
  by consistency_graph
"#;

fn check(source: &str) -> Report {
    check_with_modules(
        &[SourceFile::new("main.plumb", source)],
        &BTreeMap::new(),
        &MemoryStore::default(),
    )
}

fn finding<'a>(report: &'a Report, name: &str) -> &'a Finding {
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report.findings.get(name).expect("finding for comparison")
}

fn assert_class(report: &Report, name: &str, class: &str) {
    let result = finding(report, name);
    assert_eq!(result.disposition.class_key(), class, "{result:?}");
}

fn assert_refusal(report: &Report, name: &str, want: RefusalReason, text: &str) {
    let result = finding(report, name);
    assert!(
        matches!(&result.disposition, Disposition::Blocked {reason, detail, ..}
            if *reason == want && detail.contains(text)),
        "{result:?}"
    );
}

#[test]
fn coupled_domain_certifies_a_witness_and_excludes_a_forbidden_fit() {
    let report = check(CPL);
    assert_class(&report, "test", "compared");
    let measures = &finding(&report, "test").measures;
    let w0 = measures["witness.w0"].as_rational().unwrap();
    let wa = measures["witness.wa"].as_rational().unwrap();
    assert!(w0 + wa < q_int(0));
    assert!(q_from_str(&measures["chi2_min"].as_interval().unwrap().hi).unwrap() > q_int(0));

    let forbidden = CPL.replace("1/4 +- 1", "1 +- 1/4");
    assert_class(&check(&forbidden), "test", "conflict");
    assert_class(
        &check(&forbidden.replace("  where early < 0\n", "")),
        "test",
        "compared",
    );
}

#[test]
fn coupled_domain_checks_fixed_points_and_explicit_witnesses() {
    for method in ["consistency_graph", "gaussian_ldlt"] {
        let at = CPL.replace(
            "  accept chi2 <= 1\n  by consistency_graph",
            &format!("  at w0 = 0, wa = 1\n  accept chi2 <= 1\n  by {method}"),
        );
        assert_refusal(
            &check(&at),
            "test",
            RefusalReason::DomainViolation,
            "domain",
        );
    }
    let witness = CPL.replace("  accept", "  witness w0 = 0, wa = 1\n  accept");
    assert_refusal(
        &check(&witness),
        "test",
        RefusalReason::DomainViolation,
        "outside",
    );
}

#[test]
fn empty_domain_and_ill_typed_predicates_are_refused() {
    let empty = CPL.replace("early < 0", "w0 > 2");
    assert_refusal(
        &check(&empty),
        "test",
        RefusalReason::DomainViolation,
        "empty",
    );
    let empty_after_splitting = CPL.replace("early < 0", "w0 < -1\n  where w0 > 0");
    assert_refusal(
        &check(&empty_after_splitting),
        "test",
        RefusalReason::DomainViolation,
        "empty",
    );
    for (predicate, expected) in [
        ("early", "requires a boolean"),
        ("early < 1 m", "comparison requires matching dimensions"),
        ("early < 0 and wa", "requires a boolean"),
    ] {
        let report = check(&CPL.replace("early < 0", predicate));
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::DimensionMismatch
                    && d.message.contains(expected)
                    && (expected != "requires a boolean"
                        || d.help
                            .iter()
                            .any(|help| help == "write a comparison such as `w0 + wa < 0`"))),
            "{:?}",
            report.diagnostics
        );
    }
}

#[test]
fn a_mixin_cannot_declare_a_where_domain() {
    let mixed = CPL.replace(
        "theory prior {\n  param w0 in [-3, 1]\n  param wa in [-3, 2]\n  def early = w0 + wa\n  where early < 0",
        "mixin coupled {\n  param w0 in [-3, 1]\n  param wa in [-3, 2]\n  def early = w0 + wa\n  where early < 0\n}\ntheory prior {\n  include coupled",
    );
    assert_ne!(mixed, CPL);
    let report = check(&mixed);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::UnexpectedToken
                && d.message.contains("`where` belongs in a theory")),
        "{:?}",
        report.diagnostics
    );
    let hosted = CPL.replace(
        "theory prior {\n  param w0 in [-3, 1]\n  param wa in [-3, 2]\n  def early = w0 + wa",
        "mixin coupled {\n  param w0 in [-3, 1]\n  param wa in [-3, 2]\n  def early = w0 + wa\n}\ntheory prior {\n  include coupled",
    );
    assert_ne!(hosted, CPL);
    assert_class(&check(&hosted), "test", "compared");
}

#[test]
fn where_can_name_an_unboxed_or_backend_parameter() {
    for (body, backend) in [
        ("where", false),
        ("where\n  param wa", false),
        ("where from cls.r(1)", true),
    ] {
        let source = SourceFile::new("main.plumb", format!("theory model {{ param {body} }}"));
        let parsed = parser::parse(&source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let ItemKind::Theory { members, .. } = &parsed.module.items[0].kind else {
            panic!("expected a theory");
        };
        assert!(matches!(&members[0].node, Member::Param { param: p, .. }
            if p.name.text == "where" && p.bounds.is_none() && p.backend.is_some() == backend));
    }
}

#[test]
fn where_can_name_a_parameter_and_point_methods_name_missing_bindings() {
    for declaration in ["where in [-3, 1]", "where : Dimensionless in [-3, 1]"] {
        let source = CPL
            .replace("w0 in [-3, 1]", declaration)
            .replace("w0 + wa", "where + wa");
        assert_class(&check(&source), "test", "compared");
    }
    let unbound = CPL
        .replace("by consistency_graph", "by gaussian_ldlt")
        .replace("  accept", "  at w0 = -1\n  accept");
    assert_refusal(
        &check(&unbound),
        "test",
        RefusalReason::DomainViolation,
        "`at wa = ...`",
    );
    let fixed = unbound.replace("at w0 = -1", "at w0 = -1, wa = 0");
    assert_class(&check(&fixed), "test", "conflict");
}

#[test]
fn a_where_dependency_cannot_pass_ontology_into_a_raw_measurement() {
    let source = r#"
assumption ontology.model : PhysicalOntology
role demo.sum : Dimensionless
inference ontology_cap : demo.sum = 1 +- 1 {
  conditioned on model requires ontology.model
}
measurement reading : demo.sum = 0 +- 1
theory restricted {
  param z in [0, 1]
  where z <= ontology_cap
  predict demo.sum = z
}
compare test : reading ~ restricted
  accept chi2 <= 1
  by consistency_graph
measurement raw : demo.sum = 0 +- 1 {
  derived from LINEAGE
}
"#;
    for lineage in ["restricted", "test"] {
        let src = source.replace("LINEAGE", lineage);
        let report = check(&src);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::OntologyInMeasurement),
            "{lineage}: {:?}",
            report.diagnostics
        );
        let clean = check(&src.replace("where z <= ontology_cap", "where z <= 1"));
        assert!(
            clean.diagnostics.is_empty(),
            "{lineage}: {:?}",
            clean.diagnostics
        );
    }
}

#[test]
fn inherited_constraints_keep_their_imported_dependencies_and_enter_the_hash() {
    const LIBRARY: &str = r#"
role demo.sum : Dimensionless
measurement reading : demo.sum = -1/2 +- 1
def cap = 0
theory prior {
  param w0 in [-3, 1]
  param wa in [-3, 2]
  def early = w0 + wa
  where early < cap
  predict demo.sum = early
}
"#;
    let source = r#"
import priors (reading, prior as base)
theory child extends base {
  where not (wa < -2) and -2 <= w0 <= 1
  where w0 < 0 or wa < 0
}
compare test : reading ~ child
  at w0 = 1, wa = -1
  accept chi2 <= 1
  by consistency_graph
"#;
    let imported = |library: &str| {
        check_with_modules(
            &[SourceFile::new("main.plumb", source)],
            &BTreeMap::from([(
                "priors".into(),
                SourceFile::with_id(FileId(1), "priors.plumb", library),
            )]),
            &MemoryStore::default(),
        )
    };
    let inherited = imported(LIBRARY);
    assert_refusal(&inherited, "test", RefusalReason::DomainViolation, "domain");
    let relaxed = imported(&LIBRARY.replace("def cap = 0", "def cap = 1"));
    assert_class(&relaxed, "test", "compared");
    assert_ne!(inherited.ir_sha256, relaxed.ir_sha256);
    let narrow = imported(&LIBRARY.replace("early < cap", "early <= cap"));
    assert_class(&narrow, "test", "compared");
    assert_ne!(inherited.ir_sha256, narrow.ir_sha256);
}

#[test]
fn formatter_is_idempotent_with_where_clauses() {
    let unformatted = SourceFile::new(
        "main.plumb",
        CPL.replace("early < 0", "early<0\n  where not (w0>0 and wa>0)"),
    );
    let parsed = parser::parse(&unformatted);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let text = parser::format(&parsed.module, &unformatted);
    let formatted = SourceFile::new("formatted.plumb", &text);
    let reparsed = parser::parse(&formatted);
    assert!(
        reparsed.diagnostics.is_empty(),
        "{:?}",
        reparsed.diagnostics
    );
    let dump = parser::dump(&reparsed.module);
    assert!(dump.contains("(where "));
    assert_eq!(parser::dump(&parsed.module), dump);
    assert_eq!(parser::format(&reparsed.module, &formatted), text);
}

const AXIS_COMPARE: &str = r#"
artifact sampling : Axes from "axes.json" rows 2
artifact values : Table from "values.json" axes sampling
artifact cov : Matrix from "cov.json" axes sampling

role demo.field : m/s
measurement reading : Vector[sampling, m/s] {
  value values["speed"]
  noise gaussian(cov = cov)
}
theory model {
  predict demo.field(x, y) = x / y
}
compare point : reading ~ model
  accept chi2 <= 1
  by gaussian_ldlt
compare joint : reading ~ model
  accept chi2 <= 1
  by consistency_graph
"#;

fn axis_comparisons(src: &str, first: &str, second: &str, values: [&str; 2]) -> Report {
    let mut store = MemoryStore::default();
    let axes = serde_json::to_vec(&json!({
        "schema_version": "plumb.axis_manifest/v1",
        "id": "axes",
        "items": [
            {"id": "a", "role": "demo.field", "unit": "m/s", "coordinate": first},
            {"id": "b", "role": "demo.field", "unit": "m/s", "coordinate": second}
        ]
    }))
    .unwrap();
    let axes_sha = format!("{:x}", Sha256::digest(&axes));
    store.insert_path("axes.json", axes_sha.clone(), axes);
    for (file, data) in [
        (
            "values.json",
            json!({
                "schema_version": "plumb.table/v1",
                "id": "values",
                "axis_manifest_sha256": axes_sha,
                "columns": ["speed"],
                "rows": [
                    {"label": "a", "values": {"speed": values[0]}},
                    {"label": "b", "values": {"speed": values[1]}}
                ]
            }),
        ),
        (
            "cov.json",
            json!({
                "schema_version": "plumb.matrix/v1",
                "id": "cov",
                "axis_manifest_sha256": axes_sha,
                "labels": ["a", "b"], "includes": [],
                "entries": [["1", "1/2"], ["1/2", "1"]]
            }),
        ),
    ] {
        let bytes = serde_json::to_vec(&data).unwrap();
        store.insert_path(file, format!("{:x}", Sha256::digest(&bytes)), bytes);
    }
    if src.contains("\"cov.csv\"") {
        let bytes = b"1,0.5\n0.5,1\n";
        store.insert_path(
            "cov.csv",
            format!("{:x}", Sha256::digest(bytes)),
            bytes.to_vec(),
        );
    }
    check_with_modules(
        &[SourceFile::new("main.plumb", src)],
        &BTreeMap::new(),
        &store,
    )
}

#[test]
fn untyped_measurement_cells_require_compatible_coordinate_units() {
    let source = AXIS_COMPARE.replace("demo.field(x, y) = x / y", "demo.field = 3 m / 2 s");
    let transform = source.replace(
        r#"value values["speed"]"#,
        "value 0 m/s\n  transform x => x + values[\"speed\"]",
    );
    let convention = format!(
        "convention cell : m/s = values[\"speed\"]\n{}",
        transform.replace(r#"x + values["speed"]"#, "x + cell")
    );
    let definition = convention.replace("convention cell", "def cell");
    for source in [&source, &transform, &convention, &definition] {
        let invalid = axis_comparisons(
            source,
            "aux=2, speed=1500 g",
            "aux=2, speed=1500 g",
            ["1500", "1500"],
        );
        let valid = axis_comparisons(
            source,
            "aux=2, speed=1500 mm/s",
            "aux=2, speed=1500 mm/s",
            ["1500", "1500"],
        );
        for name in ["point", "joint"] {
            assert_refusal(
                &invalid,
                name,
                RefusalReason::AxisMismatch,
                "coordinate `speed`",
            );
            assert_class(&valid, name, "compared");
            assert_eq!(finding(&valid, name).measures["chi2"], "0");
        }
    }
}

#[test]
fn two_axis_coordinates_bind_in_both_covariance_checkers() {
    let compare =
        |values| axis_comparisons(AXIS_COMPARE, "x=1 m, y=2 s", "y=1 s, x=1/2 km", values);
    let pass = compare(["1/2", "500"]);
    let conflict = compare(["5", "503"]);
    for name in ["point", "joint"] {
        assert_class(&pass, name, "compared");
        assert_eq!(finding(&pass, name).measures["chi2"], "0");
        assert_class(&conflict, name, "conflict");
    }
}

#[test]
fn a_lone_binder_never_infers_physical_equivalence_by_position() {
    let source = AXIS_COMPARE.replace("demo.field(x, y) = x / y", "demo.field(x) = x * 1 m/s");
    for (label, binder) in [("R/R0.3", "x"), ("a", "z"), ("Z", "z")] {
        let source = source.replace("field(x) = x", &format!("field({binder}) = {binder}"));
        let pass = axis_comparisons(
            &source,
            &format!("{binder}=0.5"),
            &format!("{binder}=3"),
            ["1/2", "3"],
        );
        let conflict = axis_comparisons(
            &source,
            &format!("{binder}=0.5"),
            &format!("{binder}=3"),
            ["5", "6"],
        );
        for fallback in [String::new(), format!("  at {binder} = 0.5\n")] {
            let report = axis_comparisons(
                &source.replace("  accept", &format!("{fallback}  accept")),
                &format!("{label}=0.5"),
                &format!("{binder}=3"),
                ["1/2", "3"],
            );
            for name in ["point", "joint"] {
                assert_class(&pass, name, "compared");
                assert_class(&conflict, name, "conflict");
                assert_refusal(
                    &report,
                    name,
                    RefusalReason::AxisMismatch,
                    &format!(
                        "axis row `a` of `reading`: coordinate keys [{label}] must match arm binders [{binder}]"
                    ),
                );
            }
        }
    }

    let report = axis_comparisons(
        AXIS_COMPARE,
        "R/R0.3=1, y=2 s",
        "x=3 m, y=2 s",
        ["1/2", "3/2"],
    );
    for name in ["point", "joint"] {
        assert_refusal(
            &report,
            name,
            RefusalReason::AxisMismatch,
            "invalid coordinate key",
        );
    }
}

#[test]
fn multi_coordinate_name_mismatch_lists_the_manifest_id_and_both_name_lists() {
    let report = axis_comparisons(
        AXIS_COMPARE,
        "east=4 m, north=1 m",
        "north=1 m, east=4 m",
        ["0", "0"],
    );
    for name in ["point", "joint"] {
        assert_refusal(
            &report,
            name,
            RefusalReason::AxisMismatch,
            "axis row `a` of `reading`: coordinate keys [east, north] must match arm binders [x, y]",
        );
    }
}

#[test]
fn single_coordinate_can_share_an_arm_with_an_at_bound_binder() {
    let source = AXIS_COMPARE
        .replace("demo.field(x, y) = x / y", "demo.field(h, z) = z / h")
        .replace("  accept", "  at h = 2 s\n  accept");
    let pass = axis_comparisons(&source, "z=1 m", "z=3 m", ["1/2", "3/2"]);
    for name in ["point", "joint"] {
        assert_class(&pass, name, "compared");
        assert_eq!(finding(&pass, name).measures["chi2"], "0");
    }

    let mixed_pass = axis_comparisons(&source, "z=1 m, h=2 s", "z=3 m", ["1/2", "3/2"]);
    let wrong_coordinate = axis_comparisons(&source, "z=1 m, h=2 s", "z=3 kg", ["1/2", "3/2"]);
    let wrong_binding = axis_comparisons(
        &source.replace("at h = 2 s", "at h = 2 kg"),
        "z=1 m, h=2 s",
        "z=3 m",
        ["1/2", "3/2"],
    );
    for name in ["point", "joint"] {
        assert_class(&mixed_pass, name, "compared");
        for report in [&wrong_coordinate, &wrong_binding] {
            assert_refusal(report, name, RefusalReason::AxisMismatch, "axis row `b`");
        }
    }
}

#[test]
fn two_axis_coordinates_bind_rules_and_the_roles_they_call() {
    let source = AXIS_COMPARE
        .replace(
            "theory model",
            r#"
role demo.length : m
rule field : (demo.length) -> demo.field {
  demo.field(x, y) = length(x, y) / y
}
theory model"#,
        )
        .replace(
            "predict demo.field(x, y) = x / y",
            "predict demo.length(x, y) = x",
        );
    let pass = axis_comparisons(&source, "x=1 m, y=2 s", "x=3 m, y=1 s", ["1/2", "3"]);
    for name in ["point", "joint"] {
        assert_class(&pass, name, "compared");
    }
    let wrong = source.replace("= length(x, y) / y", "= length(y, x) / y");
    let refuse = axis_comparisons(&wrong, "x=1 m, y=2 s", "x=3 m, y=1 s", ["1/2", "3"]);
    for name in ["point", "joint"] {
        assert_refusal(&refuse, name, RefusalReason::AxisMismatch, "demo.length");
    }
}

#[test]
fn an_unmatched_axis_coordinate_cannot_fall_back_to_at() {
    let source = AXIS_COMPARE.replace("  accept", "  at x = 3 m, y = 2 s\n  accept");
    let multi_binder = axis_comparisons(&source, "{}", "typo=3000 kg", ["3/2", "3/2"]);
    let source = AXIS_COMPARE.replace("demo.field(x, y) = x / y", "demo.field(x) = x * 1 m/s");
    let lone_binder = axis_comparisons(&source, "x=1", "x=3, typo=2", ["1", "3"]);
    for name in ["point", "joint"] {
        assert_refusal(
            &multi_binder,
            name,
            RefusalReason::AxisMismatch,
            "axis row `b` of `reading`: coordinate keys [typo]",
        );
        assert_refusal(
            &lone_binder,
            name,
            RefusalReason::AxisMismatch,
            "axis row `b` of `reading`: coordinate keys [x, typo]",
        );
    }
}

#[test]
fn a_binder_free_prediction_ignores_row_coordinates() {
    let source = AXIS_COMPARE.replace("demo.field(x, y) = x / y", "demo.field = 3 m / 2 s");
    let compare = |values| axis_comparisons(&source, "axis=1", "campaign=2025, z=0.5", values);
    let pass = compare(["3/2", "3/2"]);
    let conflict = compare(["5", "7"]);
    for name in ["point", "joint"] {
        assert_class(&pass, name, "compared");
        assert_eq!(finding(&pass, name).measures["chi2"], "0");
        assert_class(&conflict, name, "conflict");
    }
}

#[test]
fn binder_free_rules_type_the_coordinate_arguments_of_roles_they_call() {
    let source = AXIS_COMPARE
        .replace(
            "theory model",
            r#"
role demo.length : m
rule field : (demo.length) -> demo.field {
  demo.field = length(2 m) / 1 s
}
theory model"#,
        )
        .replace(
            "predict demo.field(x, y) = x / y",
            "predict demo.length(x) = x",
        );
    let pass = axis_comparisons(&source, "axis=1", "campaign=2025, z=0.5", ["2", "2"]);
    let wrong = source.replace("length(2 m)", "length(2 kg)");
    let refused = axis_comparisons(&wrong, "axis=1", "campaign=2025, z=0.5", ["2", "2"]);
    for name in ["point", "joint"] {
        assert_class(&pass, name, "compared");
        assert_eq!(finding(&pass, name).measures["chi2"], "0");
        assert_refusal(&refused, name, RefusalReason::AxisMismatch, "demo.length");
    }
}

#[test]
fn scalar_rules_type_the_arguments_of_roles_they_call() {
    let source = r#"
role demo.field : m/s
role demo.length : m
measurement reading : demo.field = 2 +- 1 m/s
rule field : (demo.length) -> demo.field {
  demo.field = length(2 m) / 1 s
}
theory model {
  predict demo.length(x) = x
}
compare point : reading ~ model accept chi2 <= 1 by gaussian_ldlt
compare joint : reading ~ model accept chi2 <= 1 by consistency_graph
"#;
    let pass = check(source);
    let wrong = check(&source.replace("length(2 m)", "length(2 kg)"));
    for name in ["point", "joint"] {
        assert_class(&pass, name, "compared");
        assert_eq!(finding(&pass, name).measures["chi2"], "0");
        assert_refusal(&wrong, name, RefusalReason::AxisMismatch, "demo.length");
    }
}

#[test]
fn malformed_and_incompatible_axis_coordinates_are_refused() {
    for (row, detail) in [
        ("x=1 m, bad", "expected a key=value"),
        ("x=1 m, x=2 s", "duplicate coordinate key"),
        (
            "x=1 m, t=2 s",
            "coordinate keys [x, t] must match arm binders [x, y]",
        ),
        ("x=1 m, y=2 parsecs", "invalid unit"),
        ("x=1 m, y=2 kg", "axis-bound arm"),
    ] {
        let report = axis_comparisons(AXIS_COMPARE, row, "x=1 m, y=2 s", ["1/2", "1/2"]);
        for name in ["point", "joint"] {
            assert_refusal(&report, name, RefusalReason::AxisMismatch, detail);
        }
    }
}

#[test]
fn rule_validity_is_checked_over_the_feasible_domain() {
    let source = r#"
role demo.input : Dimensionless
role demo.output : Dimensionless
rule guarded : (demo.input) -> demo.output valid when input >= 0 = input
measurement reading : demo.output = 1/2 +- 1
theory model {
  param t in [-1, 1]
  where t >= 0
  predict demo.input = t
}
compare boxed : reading ~ model accept chi2 <= 1 by consistency_graph
compare point : reading ~ model at t = 1/2 accept chi2 <= 1 by gaussian_ldlt
"#;
    let report = check(source);
    for name in ["boxed", "point"] {
        assert_class(&report, name, "compared");
    }
    let outside = check(&source.replace("where t >= 0", "where t >= -1/2"));
    assert_refusal(
        &outside,
        "boxed",
        RefusalReason::DomainViolation,
        "rule `guarded`",
    );
    let split = check(
        &source
            .replace("where t >= 0", "where t^2 >= 1/4")
            .replace("predict demo.input = t", "predict demo.input = t^2")
            .replace("valid when input >= 0", "valid when input >= 0.125"),
    );
    assert_class(&split, "boxed", "compared");
}

#[test]
fn validated_covariance_checks_rule_validity_over_the_feasible_domain() {
    let source = AXIS_COMPARE
        .replace(
            "Matrix from \"cov.json\"",
            "CSV layout matrix from \"cov.csv\"",
        )
        .replace(
            "theory model {",
            r#"
role demo.input : Dimensionless
rule guarded : (demo.input) -> demo.field valid when input >= 0 = input * 1 m/s
theory model {
  param t in [-1, 1]
  where t >= 0"#,
        )
        .replace("predict demo.field(x, y) = x / y", "predict demo.input = t");
    let report = axis_comparisons(&source, "", "", ["1/2", "1/2"]);
    assert_class(&report, "joint", "compared");
}

#[test]
fn a_model_coordinate_checks_its_rule_on_the_feasible_subboxes() {
    let source = AXIS_COMPARE
        .replace(
            "Table from \"values.json\"",
            "Table[m/s] from \"values.json\"",
        )
        .replace("value values[\"speed\"]", "value 1 m/s")
        .replace(
            "  noise gaussian",
            "  select model coordinate values[\"speed\"] == demo.pick\n  noise gaussian",
        )
        .replace(
            "theory model {",
            r#"
role demo.input : Dimensionless
role demo.pick : m/s
rule pick : (demo.input) -> demo.pick valid when input >= 0.125 = 1 m/s
theory model {
  param t in [-1, 1]
  where t^2 >= 1/4
  predict demo.input = t^2"#,
        )
        .replace(
            "predict demo.field(x, y) = x / y",
            "predict demo.field = 1 m/s",
        );
    let report = axis_comparisons(&source, "", "", ["1", "2"]);
    assert_class(&report, "joint", "compared");
    assert_eq!(finding(&report, "joint").measures["n_selected"], "1");
}

fn audit(candidate: &str, library: &str, fixed: Option<&BTreeMap<String, String>>) -> Report {
    let sources = [SourceFile::new("main.plumb", candidate)];
    let modules = BTreeMap::from([(
        "referee".into(),
        SourceFile::with_id(FileId(1), "referee.plumb", library),
    )]);
    audit_with_modules_and_fixed(
        &sources,
        &modules,
        &MemoryStore::default(),
        "candidate",
        "frozen",
        None,
        fixed,
    )
}

#[test]
fn an_inherited_where_reference_stays_lexical_and_keeps_its_origin() {
    let library = r#"
assumption calibration.reviewed : CalibrationAndInstrument
def cap = 0
role demo.reading : Dimensionless
inference reading : demo.reading = 0 +- 1 {
  conditioned on calibration requires calibration.reviewed
}
theory parent {
  param z in [0, 1]
  where z <= cap
  assume calibration.reviewed
  predict demo.reading = z
}
scope frozen {
  check probe: reading accept chi2 <= 1
}
"#;
    let candidate = "import referee (parent)\ntheory candidate extends parent { where z >= 0 }";
    let zero = BTreeMap::from([("z".into(), "0".into())]);
    let one = BTreeMap::from([("z".into(), "1".into())]);
    assert_class(
        &audit(candidate, library, Some(&zero)),
        "frozen::probe",
        "compared",
    );
    assert_refusal(
        &audit(candidate, library, Some(&one)),
        "frozen::probe",
        RefusalReason::DomainViolation,
        "domain",
    );

    // A candidate member cannot capture a name the parent's clause resolved lexically.
    let shadow = candidate.replace("where z >= 0", "def cap = 1\n  where z >= 0");
    for library in [
        library.to_string(),
        library.replace("def cap = 0", "convention cap : Dimensionless = 0"),
        library.replace("where z <= cap", "def limit = cap\n  where z <= limit"),
    ] {
        assert_class(
            &audit(&shadow, &library, Some(&zero)),
            "frozen::probe",
            "compared",
        );
        let report = audit(&shadow, &library, Some(&one));
        assert_refusal(
            &report,
            "frozen::probe",
            RefusalReason::DomainViolation,
            "domain",
        );
        let ledger = &finding(&report, "frozen::probe").assumptions.assumptions;
        assert_eq!(
            ledger["parent::where.1"].introduced_by.as_deref(),
            Some("parent")
        );
        assert_eq!(
            ledger["candidate::where.1"].introduced_by.as_deref(),
            Some("candidate")
        );
        assert!(!ledger.contains_key("candidate::where.2"));
    }
}

#[test]
fn narrowing_a_parameter_read_by_where_preserves_inherited_authority() {
    let library = r#"
assumption calibration.reviewed : CalibrationAndInstrument
role demo.reading : Dimensionless
inference reading : demo.reading = 0 +- 1 {
  conditioned on calibration requires calibration.reviewed
}
theory parent {
  param z in [0, 1]
  where z <= 1
  assume calibration.reviewed
  predict demo.reading = z
}
scope frozen {
  check probe: reading accept chi2 <= 1
}
"#;
    let candidate =
        "import referee (parent)\ntheory candidate extends parent { override param z in [0, 1/2] }";
    assert_class(
        &audit(candidate, library, None),
        "frozen::probe",
        "compared",
    );
    let widened = candidate.replace("[0, 1/2]", "[0, 2]");
    assert_refusal(
        &audit(&widened, library, None),
        "frozen::probe",
        RefusalReason::IncompatibleConditioning,
        "calibration.reviewed",
    );
    let library_with_def = library.replace("where z <= 1", "def cap = 1\n  where z <= cap");
    let def_override = candidate.replace("[0, 1/2]", "[0, 1/2]\n  override def cap = 2");
    assert_refusal(
        &audit(&def_override, &library_with_def, None),
        "frozen::probe",
        RefusalReason::IncompatibleConditioning,
        "calibration.reviewed",
    );
}

#[test]
fn a_parameter_read_only_by_where_is_unused_and_unaffected() {
    let library = r#"
role demo.reading : Dimensionless
measurement reading : demo.reading = 0 +- 1
scope frozen {
  check probe: reading accept chi2 <= 1
}
"#;
    let report = audit(
        r#"
theory candidate {
  param z in [0, 1]
  where z >= 0
  predict demo.reading = 0
}
"#,
        library,
        None,
    );
    assert_class(&report, "frozen::probe", "compared");
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.unused_parameters, ["z"]);
    assert_eq!(summary.status, AuditStatus::Unaffected);
}

#[test]
fn where_literals_are_priced_after_normalizing_comparison_operands() {
    let library = r#"
role demo.reading : Dimensionless
measurement reading : demo.reading = 1 +- 1
scope frozen {
  check probe: reading accept chi2 <= 1
}
"#;
    for predicate in [
        "COEFF > 1",
        "not (COEFF <= 1) and (COEFF >= 1 or z == 0)",
        "1 < COEFF <= 4 and not (COEFF < 1 or COEFF == 1) and COEFF != 0",
    ] {
        let candidate = r#"
theory candidate {
  param z in [0, 1]
  where PREDICATE
  predict demo.reading = z
}
"#
        .replace("PREDICATE", predicate);
        let summary = |term| {
            let report = audit(&candidate.replace("COEFF", term), library, None);
            assert_class(&report, "frozen::probe", "compared");
            report.audit_summary.unwrap().complexity
        };
        let written = summary("z + z + z");
        assert_eq!(written, summary("3 * z"), "{predicate}");
        assert_eq!(written, summary("2 * z + z"), "{predicate}");
        assert!(written.numeric_literals > 0);
    }
}

#[test]
fn audit_checks_unread_boxes_without_searching_them() {
    let spare = (0..12)
        .map(|i| format!("param p{i} in [0,1]\n"))
        .collect::<String>();
    let library = BTreeMap::from([(
        "referee".into(),
        SourceFile::with_id(
            FileId(1),
            "referee.plumb",
            format!(
                "role r\nmeasurement reading: r = 0 +- 1\ntheory prior {{ {spare} param z in [0,1] predict r = 0 }}\nscope frozen {{ baseline prior check probe: reading accept chi2 <= 1 }}"
            ),
        ),
    )]);
    let audit = |bounds, value| {
        let src = format!(
            "theory proposal extends prior {{ override param z in {bounds} override predict r = {value} }}"
        );
        audit_with_modules_and_fixed(
            &[SourceFile::new("main.plumb", src)],
            &library,
            &MemoryStore::default(),
            "proposal",
            "frozen",
            None,
            None,
        )
    };
    for (value, disposition) in [("0", "compared"), ("6", "conflict")] {
        let valid = audit("[0,1]", value);
        assert_class(&valid, "frozen::probe", disposition);
        let domain = &valid.audit_summary.as_ref().unwrap().tested_domain;
        assert_eq!(domain.unprobed.len(), 13);
        assert!(domain.profiled.is_empty());
        assert!(
            !valid.findings["frozen::probe"]
                .measures
                .keys()
                .any(|key| key.starts_with("at."))
        );
        for (bounds, error) in [
            ("[1,0]", "ordered bounds"),
            ("[0,1 / 0]", "upper bound"),
            ("[sqrt(-1),1]", "lower bound"),
        ] {
            let report = audit(bounds, value);
            assert!(report.audit_summary.is_none());
            assert!(
                report
                    .diagnostics
                    .iter()
                    .any(|d| d.code == Code::UnexpectedToken
                        && d.message.contains(error)
                        && d.message.contains("`z`")),
                "{:?}",
                report.diagnostics
            );
        }
    }
}

#[test]
fn audit_types_external_parameters_even_without_a_candidate_block() {
    let library = BTreeMap::from([(
        "referee".into(),
        SourceFile::with_id(
            FileId(1),
            "referee.plumb",
            "claim identity: 1 == 1 by exact_rational\nscope frozen { check identity }",
        ),
    )]);
    let wrong = BTreeMap::from([("x".into(), "0 m".into())]);
    for (seed, fixed) in [(None, Some(&wrong)), (Some(&wrong), None)] {
        let report = audit_with_modules_and_fixed(
            &[SourceFile::new(
                "main.plumb",
                "theory proposal { param x in [-1, 1] }",
            )],
            &library,
            &MemoryStore::default(),
            "proposal",
            "frozen",
            seed,
            fixed,
        );
        assert!(report.audit_summary.is_none());
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::DimensionMismatch && d.message.contains("`x`")),
            "{:?}",
            report.diagnostics
        );
    }
}

#[test]
fn check_coupled_domain_even_when_only_a_control_is_required() {
    let library = BTreeMap::from([(
        "referee".into(),
        SourceFile::with_id(
            FileId(1),
            "referee.plumb",
            r#"
role signal
measurement a: signal = 0 +- 1
theory control { param x in [-10,10] predict signal = x }
compare reference_check: a ~ control at x = 0 accept chi2 <= 1 by consistency_graph
scope frozen { check reference_check }
"#,
        ),
    )]);
    let run = |values: &[(&str, &str)]| {
        let point = values
            .iter()
            .map(|(name, value)| (name.to_string(), value.to_string()))
            .collect();
        audit_with_modules_and_fixed(
            &[SourceFile::new(
                "main.plumb",
                "theory proposal { param x in [-10,10] param y in [-1,1] where x == y }",
            )],
            &library,
            &MemoryStore::default(),
            "proposal",
            "frozen",
            None,
            Some(&point),
        )
    };
    for values in [&[("x", "6")][..], &[("x", "1"), ("y", "0")]] {
        let report = run(values);
        assert!(report.audit_summary.is_none());
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.message.contains("where") && d.message.contains("empty")),
            "{:?}",
            report.diagnostics
        );
    }
    let valid = run(&[("x", "1"), ("y", "1")]);
    assert_class(&valid, "reference_check", "compared");
    assert_eq!(valid.findings["reference_check"].measures["witness.x"], "0");
    assert_eq!(
        valid.audit_summary.unwrap().empirical,
        plumb::domain::EmpiricalResult::Undetermined
    );
}

#[test]
fn audit_fixed_and_witness_bindings_respect_the_coupled_domain() {
    let (data, _) = CPL.split_once("theory prior").unwrap();
    let src = CPL
        .split("compare test")
        .next()
        .unwrap()
        .strip_prefix(data)
        .unwrap();
    let sources = [SourceFile::new("main.plumb", src)];
    let library = BTreeMap::from([(
        "referee".into(),
        SourceFile::with_id(
            FileId(1),
            "referee.plumb",
            format!("{data}\nscope referee_scope {{ check probe: reading accept chi2 <= 1 }}",),
        ),
    )]);
    let point = BTreeMap::from([("w0".into(), "0".into()), ("wa".into(), "1".into())]);
    let store = MemoryStore::default();
    let parity =
        parity_point_with_modules(&sources, &library, &store, "prior", "referee_scope", &point);
    let witness = audit_with_modules_and_fixed(
        &sources,
        &library,
        &store,
        "prior",
        "referee_scope",
        Some(&point),
        None,
    );
    let fixed = audit_with_modules_and_fixed(
        &sources,
        &library,
        &store,
        "prior",
        "referee_scope",
        None,
        Some(&point),
    );
    for report in [parity, witness, fixed] {
        assert_refusal(
            &report,
            "referee_scope::probe",
            RefusalReason::DomainViolation,
            "domain",
        );
    }
}

#[test]
fn an_inherited_prediction_grant_depends_on_the_reviewed_where_clauses() {
    let library = r#"
assumption calibration.reviewed : CalibrationAndInstrument
role demo.reading : Dimensionless
inference reading : demo.reading = 2 +- 1 {
  conditioned on calibration requires calibration.reviewed
}
theory base {
  param z in [0, 2]
  def cap = 1
  where z <= cap
}
theory parent extends base {
  predict demo.reading = z assuming calibration.reviewed
}
scope frozen {
  check probe: reading accept chi2 <= 1
}
"#;
    let candidate = "import referee (parent)\ntheory candidate extends parent {}";
    assert_class(
        &audit(candidate, library, None),
        "frozen::probe",
        "compared",
    );
    let override_cap = candidate.replace("{}", "{ override def cap = 2 }");
    assert_refusal(
        &audit(&override_cap, library, None),
        "frozen::probe",
        RefusalReason::IncompatibleConditioning,
        "calibration.reviewed",
    );
    let cap_parameter = library.replace("def cap = 1", "param cap in [0, 1]");
    let fixed = BTreeMap::from([("z".into(), "1".into()), ("cap".into(), "1".into())]);
    let narrow = candidate.replace("{}", "{ override param cap in [1/2, 1] }");
    assert_class(
        &audit(&narrow, &cap_parameter, Some(&fixed)),
        "frozen::probe",
        "compared",
    );
    let widen = candidate.replace("{}", "{ override param cap in [0, 2] }");
    assert_refusal(
        &audit(&widen, &cap_parameter, Some(&fixed)),
        "frozen::probe",
        RefusalReason::IncompatibleConditioning,
        "calibration.reviewed",
    );
}

#[test]
fn qualified_where_definitions_revoke_an_inherited_grant_when_a_bound_widens() {
    let library = r#"
assumption calibration.reviewed : CalibrationAndInstrument
role demo.reading : Dimensionless
inference reading : demo.reading = 2 +- 1 {
  conditioned on calibration requires calibration.reviewed
}
theory base {
  param z in [0, 2]
  param cap in [0, 1]
  def upper = cap
}
theory parent extends base {
  where z <= base.upper
  predict demo.reading = z assuming calibration.reviewed
}
scope frozen {
  check probe: reading accept chi2 <= 1
}
"#;
    let candidate =
        "import referee (parent)\ntheory candidate extends parent { override param cap in BOX }";
    let narrow = candidate.replace("BOX", "[1/2, 1]");
    let fixed_narrow = BTreeMap::from([("z".into(), "1".into()), ("cap".into(), "1".into())]);
    assert_class(
        &audit(&narrow, library, Some(&fixed_narrow)),
        "frozen::probe",
        "compared",
    );
    let library_with_interior_fit = library.replace("= 2 +- 1", "= 1/2 +- 1");
    assert_class(
        &audit(&narrow, &library_with_interior_fit, None),
        "frozen::probe",
        "compared",
    );
    let fixed_wide = BTreeMap::from([("z".into(), "2".into()), ("cap".into(), "2".into())]);
    let wrapped = library.replace(
        "theory parent extends base {\n  where z <= base.upper",
        "def wrapper = base.upper\ntheory parent extends base {\n  where z <= wrapper",
    );
    let convention = wrapped.replace("def wrapper =", "convention wrapper : Dimensionless =");
    let cross_theory = wrapped
        .replace(
            "def wrapper = base.upper",
            "theory helper { def wrapper = base.upper }",
        )
        .replace("where z <= wrapper", "where z <= helper.wrapper");
    let sibling_parameter = cross_theory.replace(
        "theory helper { def wrapper = base.upper }",
        "theory helper { param cap in [0, 1] def wrapper = cap }",
    );
    let wide = candidate.replace("BOX", "[0, 2]");
    for library in [library, &wrapped, &convention, &cross_theory] {
        assert_class(
            &audit(&narrow, library, Some(&fixed_narrow)),
            "frozen::probe",
            "compared",
        );
        assert_refusal(
            &audit(&wide, library, Some(&fixed_wide)),
            "frozen::probe",
            RefusalReason::IncompatibleConditioning,
            "calibration.reviewed",
        );
    }
    for (candidate, fixed) in [(&narrow, &fixed_narrow), (&wide, &fixed_wide)] {
        assert_refusal(
            &audit(candidate, &sibling_parameter, Some(fixed)),
            "frozen::probe",
            RefusalReason::DomainViolation,
            "domain",
        );
    }
}

#[test]
fn axis_rows_check_units_of_theory_parameter_and_at_binders() {
    let source = AXIS_COMPARE.replace("demo.field(x, y) = x / y", "demo.field(z, h) = z / h");
    let parameter = source
        .replace(
            "theory model {",
            "theory model {\n  param h in [2, 2] s\n  where h == 2 s",
        )
        .replace(
            "compare point : reading ~ model",
            "compare point : reading ~ model at h = 2 s",
        );
    let empty = source.replace("  accept", "  at z = 3 m, h = 2 s\n  accept");
    let one_coordinate = |unit| {
        axis_comparisons(
            &parameter,
            "z=1 m, h=2 s",
            &format!("z=3 {unit}"),
            ["1/2", "3/2"],
        )
    };
    let no_coordinates =
        |source: &str| axis_comparisons(source, "z=1 m, h=2 s", "{}", ["1/2", "3/2"]);
    let accepted = [one_coordinate("m"), no_coordinates(&empty)];
    let refused = [
        one_coordinate("kg"),
        no_coordinates(&empty.replace("z = 3 m, h = 2 s", "z = 3 kg, h = 2 kg")),
    ];
    for name in ["point", "joint"] {
        for report in &accepted {
            assert_class(report, name, "compared");
            assert_eq!(finding(report, name).measures["chi2"], "0");
        }
        for report in &refused {
            assert_refusal(report, name, RefusalReason::AxisMismatch, "axis row `b`");
        }
    }
}

#[test]
fn observation_validity_follows_the_where_feasible_domain() {
    let source = r#"
assumption calibration.reviewed : CalibrationAndInstrument
role demo.reading : Dimensionless
inference reading : demo.reading = 1/2 +- 1 {
  conditioned on calibration requires calibration.reviewed valid when predicted >= 0
}
theory model {
  param t in [-1, 1]
  where t >= 0
  assume calibration.reviewed
  predict demo.reading = t
}
compare test : reading ~ model accept chi2 <= 1 by consistency_graph
"#;
    for source in [source.to_owned(), source.replace("[-1, 1]", "[0, 1]")] {
        let report = check(&source);
        assert_class(&report, "test", "compared");
        assert_eq!(
            finding(&report, "test").measures["chi2_min"]
                .as_interval()
                .unwrap()
                .hi,
            "0"
        );
    }
    let disconnected = source
        .replace("where t >= 0", "where t^2 >= 1/4")
        .replace("predict demo.reading = t", "predict demo.reading = t^2")
        .replace("predicted >= 0", "predicted >= 1/8");
    assert_class(&check(&disconnected), "test", "compared");

    for source in [
        source.replace("where t >= 0", "where t <= -1/2"),
        source.replace("predicted >= 0", "predicted >= 2"),
        source
            .replace("where t >= 0", "where t^2 >= 1/4")
            .replace("model accept", "model witness t = -1/2 accept"),
    ] {
        assert_refusal(
            &check(&source),
            "test",
            RefusalReason::DomainViolation,
            "validity premise",
        );
    }
}

#[test]
fn exact_consistency_checks_for_poles_on_the_tightened_box() {
    let source = r#"
role demo.reading : Dimensionless
measurement reading : demo.reading = 0 +- 1 {
  bounded offset : abs(delta) <= inf along ones
}
theory model {
  param t in [-1, 1]
  where t >= 1/2
  predict demo.reading = 1 / t
}
compare test : reading ~ model accept chi2 <= 1 by consistency_graph
"#;
    assert_class(&check(source), "test", "non_identifiable");
    assert_class(
        &check(&source.replace("[-1, 1]", "[1/2, 1]")),
        "test",
        "non_identifiable",
    );
    assert_refusal(
        &check(&source.replace("t >= 1/2", "t >= 2")),
        "test",
        RefusalReason::DomainViolation,
        "empty",
    );
}

#[test]
fn exact_consistency_checks_for_poles_over_the_where_feasible_domain() {
    let source = r#"
role demo.reading : Dimensionless
measurement reading : demo.reading = 0 +- 1 {
  bounded offset : abs(delta) <= inf along ones
}
theory model {
  param t in [-1, 1]
  CONDITION
  predict demo.reading = 1 / t
}
compare test : reading ~ model accept chi2 <= 1 by consistency_graph
"#;
    for condition in ["where t + t >= 1", "param u in [1/2, 1]\n  where t >= u"] {
        assert_class(
            &check(&source.replace("CONDITION", condition)),
            "test",
            "non_identifiable",
        );
    }
    assert_refusal(
        &check(&source.replace("CONDITION", "where t + t >= 0")),
        "test",
        RefusalReason::DomainViolation,
        "undefined",
    );
}

#[test]
fn exact_consistency_splits_interval_overestimation_on_a_feasible_box() {
    let source = r#"
role demo.reading : Dimensionless
measurement reading : demo.reading = 0 +- 1 {
  bounded offset : abs(delta) <= inf along ones
}
theory model {
  param t in [0, 1]
  where t >= 0
  predict demo.reading = 1 / DENOMINATOR
}
compare test : reading ~ model accept chi2 <= 1 by consistency_graph
"#;
    for denominator in ["(1 + t^2 - t)", "((t - 1/2)^2 + 3/4)"] {
        assert_class(
            &check(&source.replace("DENOMINATOR", denominator)),
            "test",
            "non_identifiable",
        );
    }
    for denominator in ["t", "(t - 1/2)"] {
        assert_refusal(
            &check(&source.replace("DENOMINATOR", denominator)),
            "test",
            RefusalReason::DomainViolation,
            "undefined",
        );
    }
}

#[test]
fn exact_consistency_finds_the_rational_point_of_an_equality_domain() {
    let source = r#"
role demo.reading : Dimensionless
measurement reading : demo.reading = 0 +- 1
theory model {
  param t in [-1, 1]
  where t == 1/3
  predict demo.reading = t
}
compare test : reading ~ model accept chi2 <= 1 by consistency_graph
"#;
    let report = check(source);
    assert_class(&report, "test", "compared");
    let result = finding(&report, "test");
    assert_eq!(result.measures["witness.t"], "1/3");
    assert_eq!(result.measures["chi2"], "1/9");

    let conflict = check(&source.replace("chi2 <= 1 by", "chi2 <= 1/10 by"));
    assert_class(&conflict, "test", "conflict");
}

#[test]
fn validated_covariance_splits_before_evaluating_an_excluded_pole() {
    let source = AXIS_COMPARE
        .replace(
            "Matrix from \"cov.json\"",
            "CSV layout matrix from \"cov.csv\"",
        )
        .replace(
            "theory model {",
            "theory model {\n  param t in [-1, 1]\n  where t >= 1/2",
        )
        .replace("x / y", "x / (y * t)")
        .replace("chi2 <= 1", "chi2 <= 1/100");
    for source in [
        source.clone(),
        source.replace("[-1, 1]", "[1/2, 1]"),
        source.replace("t >= 1/2", "t^2 >= 1/4"),
    ] {
        let report = axis_comparisons(&source, "x=3 m, y=2 s", "x=6 m, y=2 s", ["2", "4"]);
        assert_class(&report, "joint", "compared");
        assert_eq!(finding(&report, "joint").measures["witness.t"], "3/4");
        assert_eq!(
            finding(&report, "joint").measures["chi2"]
                .as_interval()
                .unwrap()
                .hi,
            "0"
        );
    }
    let conflict = axis_comparisons(&source, "x=3 m, y=2 s", "x=6 m, y=2 s", ["100", "200"]);
    assert_class(&conflict, "joint", "conflict");

    let singular_witness = source.replace("where t >= 1/2", "where t >= 0").replace(
        "compare joint : reading ~ model",
        "compare joint : reading ~ model witness t = 0",
    );
    let refused = axis_comparisons(
        &singular_witness,
        "x=3 m, y=2 s",
        "x=6 m, y=2 s",
        ["2", "4"],
    );
    assert_refusal(
        &refused,
        "joint",
        RefusalReason::DomainViolation,
        "division by zero",
    );
}

#[test]
fn theory_parameter_reads_do_not_depend_on_unrelated_definitions() {
    let report = check_with_modules(
        &[SourceFile::new(
            "main.plumb",
            r#"
theory A {
  param q : 1 in [0, 1]
  def x = B.y
}
theory B {
  param r : 1 in [0, 1]
  def y = A.q
}
"#,
        )],
        &BTreeMap::new(),
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
}

#[test]
fn qualified_domain_parameters_use_the_active_bindings() {
    for predicate in ["T.p", "Derived.p"] {
        let report = check(&format!(
            r#"
role demo.value : Dimensionless
measurement reading : demo.value = 1 +- 1
theory T {{
  param p : 1 in [0, 1]
  predict demo.value = p
}}
theory Derived extends T {{
  where {predicate} == 1
}}
compare test : reading ~ Derived at p = 1 accept chi2 <= 1 by consistency_graph
"#
        ));
        assert_class(&report, "test", "compared");
    }
}

#[test]
fn foreign_definitions_cannot_read_comparison_parameter_bindings() {
    for parameter in ["p", "E.p"] {
        let report = check(&format!(
            r#"
role demo.duration : s
measurement reading : demo.duration = 1 +- 1 s
theory E {{
  param p : kg in [0 kg, 0 kg]
  where E.p == 0 kg
  def mass : kg = {parameter}
}}
theory T {{
  param p : s in [1 s, 1 s]
  where E.mass == 1 kg
  predict demo.duration = p
}}
compare test : reading ~ T at p = 1 s accept chi2 <= 1 by consistency_graph
"#
        ));
        assert_refusal(&report, "test", RefusalReason::DomainViolation, "domain");
    }
}

#[test]
fn inherited_where_resolves_a_parameter_replaced_by_a_definition() {
    for parameter in ["p", "T.p", "Derived.p"] {
        let report = check(&format!(
            r#"
role demo.value : Dimensionless
measurement reading : demo.value = 1 +- 1
theory T {{
  param p : 1 in [0, 1]
  param k : 1 in [0, 1]
  predict demo.value = k
  where {parameter} == 1
}}
theory Derived extends T {{
  override def p : Dimensionless = 1
}}
compare test : reading ~ Derived at k = 1 accept chi2 <= 1 by consistency_graph
"#
        ));
        assert_class(&report, "test", "compared");
        assert_eq!(finding(&report, "test").measures["chi2"], "0");
    }
}

#[test]
fn foreign_instances_keep_ancestor_members_unbound() {
    for body in ["p", "E.p", "Base.p", "own", "Base.own"] {
        let report = check(&format!(
            r#"
role demo.duration : s
measurement reading : demo.duration = 1 +- 1 s
theory Base {{
  param p : s in [0 s, 2 s]
  def own : s = p
}}
theory E extends Base {{
  def mass : s = {body}
}}
theory T extends Base {{
  where E.mass == 1 s
  predict demo.duration = p
}}
compare test : reading ~ T at p = 1 s accept chi2 <= 1 by consistency_graph
"#
        ));
        assert_refusal(&report, "test", RefusalReason::DomainViolation, "domain");
    }
}

#[test]
fn foreign_definitions_can_name_the_comparison_parameter() {
    let report = check(
        r#"
role demo.duration : s
measurement reading : demo.duration = 1 +- 1 s
theory E {
  def mass : s = T.p
}
theory T {
  param p : s in [0 s, 2 s]
  where E.mass == 1 s
  predict demo.duration = p
}
compare test : reading ~ T at p = 1 s accept chi2 <= 1 by consistency_graph
"#,
    );
    assert_class(&report, "test", "compared");
    assert_eq!(finding(&report, "test").measures["chi2"], "0");
}

#[test]
fn graph_integrals_key_qualified_parameter_reads() {
    for parameter in ["p", "T.p"] {
        let report = check(&format!(
            r#"
role demo.value : Dimensionless
role demo.shift : Dimensionless
measurement anchor : demo.shift = 0 +- 1/1000
measurement reading : demo.value = 2 +- 1/1000
theory T {{
  param p : 1 in [0, 2]
  predict demo.shift = 2 - p
  predict demo.value = integral(x in range(0, 1), exp(x) * {parameter}) / (exp(1) - 1)
}}
compare test : anchor, reading ~ T accept chi2 <= 1 by consistency_graph
"#
        ));
        assert_class(&report, "test", "compared");
    }
}

#[test]
fn foreign_derivatives_cannot_read_comparison_parameter_bindings() {
    let report = check(
        r#"
role demo.duration : s
measurement reading : demo.duration = 1 +- 1 s
theory E {
  param p : s in [0 s, 2 s]
  def slope(x) = deriv(x, x * p)
}
theory T {
  param p : s in [0 s, 2 s]
  where E.slope(1) == 1 s
  predict demo.duration = p
}
compare test : reading ~ T at p = 1 s accept chi2 <= 1 by consistency_graph
"#,
    );
    assert_refusal(&report, "test", RefusalReason::DomainViolation, "domain");
}
