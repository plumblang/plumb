use plumb::check::{
    MemoryStore, Report, audit_with_modules, audit_with_modules_and_fixed, check,
    check_with_modules,
};
use plumb::domain::{AuditStatus, Disposition, Outcome, RefusalReason, UnresolvedReason};
use plumb::syntax::diag::Code;
use plumb::syntax::parser::{format, parse};
use plumb::syntax::span::{FileId, SourceFile};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

fn checked(source: &str, store: &MemoryStore) -> Report {
    let report = check(&[SourceFile::new("l4.plumb", source)], store);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn class(report: &Report, claim: &str, expected: &str) {
    let finding = &report.findings[claim];
    assert_eq!(
        finding.disposition.class_key(),
        expected,
        "{claim}: {finding:?}"
    );
}

fn violation(report: &Report, claim: &str) {
    refusal(report, claim, RefusalReason::DomainViolation);
}

fn refusal(report: &Report, claim: &str, expected: RefusalReason) {
    let finding = &report.findings[claim];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Blocked {
                reason,
                detail,
                ..
            } if *reason == expected && !detail.contains("domain violation:")
        ),
        "{claim}: {finding:?}"
    );
}

fn pin(store: &mut MemoryStore, name: &str, value: Value) -> String {
    let bytes = serde_json::to_vec(&value).unwrap();
    let sha = format!("{:x}", Sha256::digest(&bytes));
    store.insert_path(name, &sha, bytes);
    sha
}

const TABLES: &str = r#"
table peak(x, y)
  | a => 0, 0
  | b => 1, 9
  | c => 2, -3
  | d => 3, 3

table falling(x, y)
  | a => 0, 9
  | b => 2, 3
  | c => 4, 1
"#;

#[test]
fn expressions_and_certified_hulls() {
    let source = format!(
        "{TABLES}{}",
        r#"
def v = [2 m, 3 m]
def matrix = [[2, 1], [0, 3]]
claim vector_index : v[1] == 3 m
  by exact_rational
claim matrix_index : matrix[0][1] == 1
  by exact_rational
claim transposed : transpose([[1, 2], [3, 4]])[1][0] == 2
  by exact_rational
claim rectangular : transpose([[1 m, 2 m, 3 m], [4 m, 5 m, 6 m]])[2][1] == 6 m
  by exact_rational
claim product : dot(v, [4 s, 5 s]) == 23 m*s
  by exact_rational
claim length : len(v) == 2
  by exact_rational
claim transformed : (let scaled = (v + [4 m, 1 m]) / 2 in matvec(matrix + matrix - matrix, scaled)[0]) == 8 m
  by exact_rational
claim differentiated : forall x in [0, 1], deriv(x, dot([x, 2*x], [2, 3])) == 8
  by interval_enclosure
claim symbolic_index : forall x in [0, 1], [2*x, 3*x][0] == 2*x
  by exact_symbolic
claim exact : interp_linear(peak, "x", "y", 1/3) == 3
  by exact_rational
claim zero_error : interp_linear(peak, "x", "y", 1/3, 0) == 3
  by exact_rational
claim exact_with_error : interp_linear(peak, "x", "y", 1/3, 1) == 3
  by exact_rational
claim hull : forall x in [1/2, 5/2], -3 <= interp_linear(peak, "x", "y", x) <= 9
  by interval_enclosure
claim widened : forall x in [1/2, 5/2], interp_linear(peak, "x", "y", x, 1/2) <= 19/2
  by interval_enclosure
claim tight_upper : forall x in [1/2, 5/2], interp_linear(peak, "x", "y", x) > 9
  by interval_enclosure
claim left_endpoint : interp_linear(peak, "x", "y", 0) == 0
  by exact_rational
claim right_endpoint : interp_linear(peak, "x", "y", 3) == 3
  by exact_rational
claim knot : interp_monotone(falling, "x", "y", 2) == 3
  by exact_rational
claim off_grid : 3 <= interp_monotone(falling, "x", "y", 1/2) <= 9
  by interval_enclosure
claim monotone_hull : forall x in [2, 7/2], 1 <= interp_monotone(falling, "x", "y", x) <= 3
  by interval_enclosure
claim uncertain_index : forall i in [0, 1], v[i] == 2 m
  by interval_enclosure
claim uncertain_sign : interp_monotone(falling, "x", "y", 1/2) < 6
  by interval_enclosure
claim uncertain_error : interp_linear(peak, "x", "y", 1/3, 1) < 3
  by interval_enclosure
"#
    );
    let report = checked(&source, &MemoryStore::default());
    for id in [
        "vector_index",
        "matrix_index",
        "transposed",
        "rectangular",
        "product",
        "length",
        "transformed",
        "differentiated",
        "symbolic_index",
        "exact",
        "zero_error",
        "hull",
        "widened",
        "left_endpoint",
        "right_endpoint",
        "knot",
        "off_grid",
        "monotone_hull",
    ] {
        class(&report, id, "conditional_result");
    }
    class(&report, "tight_upper", "conflict");
    for id in [
        "exact_with_error",
        "uncertain_index",
        "uncertain_sign",
        "uncertain_error",
    ] {
        class(&report, id, "unresolved");
    }

    let file = SourceFile::new("l4.plumb", &source);
    let formatted = format(&parse(&file).module, &file);
    let file = SourceFile::new("l4.plumb", &formatted);
    assert_eq!(format(&parse(&file).module, &file), formatted);
    assert_eq!(
        checked(&formatted, &MemoryStore::default()).ir_sha256,
        report.ir_sha256
    );
}

#[test]
fn typed_artifacts_use_header_units_and_pinned_row_order() {
    let mut store = MemoryStore::default();
    let axis = pin(
        &mut store,
        "axis.json",
        json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "mass_grid",
            "items": [
                {"id":"a", "role":"mass", "unit":"GeV", "coordinate":"20"},
                {"id":"b", "role":"mass", "unit":"GeV", "coordinate":"40"}
            ]
        }),
    );
    pin(
        &mut store,
        "limits.json",
        json!({
            "schema_version": "plumb.table/v1",
            "id": "limits",
            "axis_manifest_sha256": axis,
            "columns": ["mass", "limit"],
            "rows": [
                {"label":"a", "values":{"mass":"20", "limit":"1e-47"}},
                {"label":"b", "values":{"mass":"40", "limit":"3e-47"}}
            ]
        }),
    );
    pin(
        &mut store,
        "matrix.json",
        json!({
            "schema_version": "plumb.matrix/v1",
            "id": "covariance",
            "axis_manifest_sha256": axis,
            "labels": ["a", "b"],
            "includes": [],
            "entries": [["4", "1/3"], ["1/3", "9"]]
        }),
    );
    let report = checked(
        r#"
artifact axes_data : Axes from "axis.json"
artifact limits : Table[GeV, cm^2] from "limits.json" axes axes_data
artifact covariance : Matrix[GeV^2] from "matrix.json" axes axes_data
def limit_at(mass : GeV) = interp_linear(limits, "mass", "limit", mass)
claim linear : limit_at(30 GeV) == 2e-47 cm^2
  by exact_rational
claim mass_scan : forall mass in [30 GeV, 36 GeV], 1e-47 cm^2 <= interp_monotone(limits, "mass", "limit", mass) <= 3e-47 cm^2
  by interval_enclosure
claim entry : covariance[1][0] == (1/3) * 1 GeV^2
  by exact_rational
claim bad_entry : covariance[1][2] == 0 GeV^2
  by exact_rational

assumption stat.fixture : statistical
role demo.variance : GeV^2
measurement zero_variance : demo.variance as GeV^2 {
  value 0 GeV^2
  noise gaussian(sigma = 1 GeV^2) assuming stat.fixture
}
theory indexed_matrix {
  predict demo.variance = covariance[1][1]
}
compare artifact_conflict : zero_variance ~ indexed_matrix
  accept chi2 <= 4
  by consistency_graph
"#,
        &store,
    );
    for id in ["linear", "mass_scan", "entry"] {
        class(&report, id, "conditional_result");
    }
    violation(&report, "bad_entry");
    class(&report, "artifact_conflict", "conflict");
}

#[test]
fn comparisons_preserve_conflict_and_overlap() {
    let source = format!(
        "{TABLES}{}",
        r#"
assumption stat.g : statistical
role demo.value : Dimensionless
measurement observed : demo.value as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming stat.g
}
theory linear {
  param x : Dimensionless
  predict demo.value = interp_linear(peak, "x", "y", x)
}
theory monotone {
  param x : Dimensionless
  predict demo.value = interp_monotone(falling, "x", "y", x)
}
theory uncertain {
  param x : Dimensionless
  predict demo.value = interp_linear(peak, "x", "y", x, 1)
}
theory matrix_model {
  param x : Dimensionless
  predict demo.value = matvec([[2, 1], [0, 3]], [x, 1])[0]
}
theory indexed {
  param i : Dimensionless
  predict demo.value = [0, 1][i]
}
compare point_pass : observed ~ linear
  at x = 0
  accept chi2 <= 4
  by gaussian_ldlt
compare linear_conflict : observed ~ linear
  at x = 1
  accept chi2 <= 4
  by gaussian_ldlt
compare monotone_conflict : observed ~ monotone
  at x = 1
  accept chi2 <= 4
  by gaussian_ldlt
compare monotone_overlap : observed ~ monotone
  at x = 3
  accept chi2 <= 4
  by gaussian_ldlt
compare error_overlap : observed ~ uncertain
  at x = 1/3
  accept chi2 <= 9
  by gaussian_ldlt
compare array_conflict : observed ~ matrix_model
  at x = 2
  accept chi2 <= 4
  by gaussian_ldlt
compare graph_conflict : observed ~ matrix_model
  at x in [2, 3]
  accept chi2 <= 4
  by consistency_graph
compare graph_monotone : observed ~ monotone
  at x in [1/2, 1]
  accept chi2 <= 4
  by consistency_graph
compare graph_overlap : observed ~ monotone
  at x = 3
  accept chi2 <= 4
  by consistency_graph
compare graph_bad_index : observed ~ indexed
  at i = 3
  accept chi2 <= 4
  by consistency_graph
compare graph_uncertain_index : observed ~ indexed
  at i in [0, 1]
  accept chi2 <= 4
  by consistency_graph
compare graph_extrapolation : observed ~ linear
  at x in [4, 5]
  accept chi2 <= 4
  by consistency_graph
compare extrapolation : observed ~ linear
  at x = 4
  accept chi2 <= 4
  by gaussian_ldlt
"#
    );
    let report = checked(&source, &MemoryStore::default());
    class(&report, "point_pass", "compared");
    for id in [
        "linear_conflict",
        "monotone_conflict",
        "array_conflict",
        "graph_conflict",
        "graph_monotone",
    ] {
        class(&report, id, "conflict");
    }
    for id in [
        "monotone_overlap",
        "error_overlap",
        "graph_overlap",
        "graph_uncertain_index",
    ] {
        class(&report, id, "unresolved");
    }
    for id in ["extrapolation", "graph_extrapolation", "graph_bad_index"] {
        violation(&report, id);
    }
}

#[test]
fn static_errors_and_undefined_evaluations() {
    for body in [
        "[1 m, 2 s][0] == 1 m",
        "[[1], [2, 3]][0][0] == 1",
        "[1, 2][1 m] == 1",
        "dot([1, 2], [3]) == 1",
        "matvec([[1, 2]], [3]) [0] == 1",
        "interp_linear(peak, \"unknown\", \"y\", 1) == 9",
        "interp_linear(peak, \"x\", \"y\", 1 m) == 9",
        "interp_linear(peak, \"x\", \"y\", 1, 1 m) == 9",
    ] {
        let source = format!("{TABLES}\nclaim bad : {body}\n  by exact_rational\n");
        let report = check(
            &[SourceFile::new("invalid.plumb", source)],
            &MemoryStore::default(),
        );
        assert!(!report.diagnostics.is_empty(), "{body}");
        assert!(report.findings.is_empty(), "{body}");
    }
    let source = format!(
        "{TABLES}{}",
        r#"
table unsorted(x, y)
  | a => 2, 0
  | b => 1, 1
table duplicate(x, y)
  | a => 1, 0
  | b => 1, 1
table tiny(x, y)
  | a => 1, 0
table empty(x, y)
claim non_integer : [2, 3][1/2] == 2
  by exact_rational
claim vector_oob : [2, 3][-1] == 2
  by exact_rational
claim matrix_oob : [[2, 3]][0][2] == 2
  by exact_rational
claim irregular : interp_linear(unsorted, "x", "y", 1) == 0
  by exact_rational
claim repeated : interp_linear(duplicate, "x", "y", 1) == 0
  by exact_rational
claim short : interp_linear(tiny, "x", "y", 1) == 0
  by exact_rational
claim no_rows : interp_linear(empty, "x", "y", 1) == 0
  by exact_rational
claim outside : interp_linear(peak, "x", "y", 4) == 0
  by exact_rational
claim crosses_boundary : forall x in [-1, 2], interp_linear(peak, "x", "y", x) <= 9
  by interval_enclosure
claim nonmonotone : interp_monotone(peak, "x", "y", 1) == 9
  by exact_rational
claim negative_bound : interp_linear(peak, "x", "y", 1, -1) == 9
  by exact_rational
"#
    );
    let report = checked(&source, &MemoryStore::default());
    for id in [
        "non_integer",
        "vector_oob",
        "matrix_oob",
        "irregular",
        "repeated",
        "short",
        "no_rows",
        "outside",
        "nonmonotone",
        "negative_bound",
    ] {
        violation(&report, id);
    }
    class(&report, "crosses_boundary", "unresolved");
}

#[test]
fn selective_imports_follow_arrays_indices_and_table_references() {
    let lib = format!(
        "{TABLES}\ndef i = 0\ndef inputs = [interp_linear(peak, \"x\", \"y\", 1)]\ndef selected = inputs[i]\n"
    );
    let module = SourceFile::with_id(FileId(1), "helpers.plumb", lib);
    let mut modules = plumb::syntax::resolve::std_modules();
    modules.insert("helpers".to_owned(), module);
    let entry = SourceFile::new(
        "l4.plumb",
        "import helpers (selected)\nclaim result : selected == 9\n  by exact_rational\n",
    );
    let report = check_with_modules(&[entry], &modules, &MemoryStore::default());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    class(&report, "result", "conditional_result");
}

const UNIT_GRID: &str = r#"
table grid(x, y)
  | lo => 0, 0
  | hi => 1, 1
"#;

const SCALAR_OBSERVATION: &str = r#"
role demo.value : Dimensionless
measurement observed : demo.value as Dimensionless {
  value 0
  noise gaussian(sigma = 1)
}
"#;

#[test]
fn overlapping_interpolation_enclosures_allow_graph_witnesses() {
    let report = checked(
        &format!(
            "{UNIT_GRID}{SCALAR_OBSERVATION}{}",
            r#"
claim dependent_coordinate : forall x in [0, 1], interp_linear(grid, "x", "y", x - x*x) <= 1
  by interval_enclosure
claim guarded_coordinate : forall x in [0, 2], (if 2*x <= 2 then interp_linear(grid, "x", "y", x) else 0) <= 1
  by interval_enclosure
theory dependent_model {
  param x in [0, 1]
  predict demo.value = interp_linear(grid, "x", "y", x - x*x)
}
theory guarded_model {
  param x in [0, 2]
  predict demo.value = if 2*x <= 2 then interp_linear(grid, "x", "y", x) else 0
}
compare dependent_graph : observed ~ dependent_model
  accept chi2 <= 4
  by consistency_graph
compare guarded_graph : observed ~ guarded_model
  accept chi2 <= 4
  by consistency_graph
"#
        ),
        &MemoryStore::default(),
    );
    for id in ["dependent_coordinate", "guarded_coordinate"] {
        assert!(matches!(
            report.findings[id].disposition.class_key(),
            "unresolved" | "conditional_result"
        ));
    }
    for id in ["dependent_graph", "guarded_graph"] {
        class(&report, id, "compared");
    }
}

#[test]
fn quadrature_memo_keys_include_theory_parameters_read_inside_inline_cells() {
    let prefix = r#"
role demo.value : Dimensionless
measurement observed : demo.value = 2 +- 1 {}
table calibrated(x, y)
  | lo => 0, model.level
  | hi => 1, model.level + 1
theory model {
  param knob : Dimensionless
  def level = knob
  predict demo.value = integral(u in range(0, 1), exp(u) + interp_linear(calibrated, "x", "y", 0))
}
"#;
    for (near, far) in [("a_near", "z_far"), ("z_near", "a_far")] {
        let report = checked(
            &format!(
                r#"{prefix}
compare {near} : observed ~ model
  at knob = 0
  accept chi2 <= 1
  by consistency_graph
compare {far} : observed ~ model
  at knob = 10
  accept chi2 <= 1
  by consistency_graph
"#
            ),
            &MemoryStore::default(),
        );
        class(&report, near, "compared");
        class(&report, far, "conflict");
    }
}

#[test]
fn uncertain_interpolation_guards_do_not_narrow_named_estimates() {
    for (interpolation, expected) in [
        (r#"interp_monotone(grid, "x", "y", 1/2)"#, "unresolved"),
        (r#"interp_linear(grid, "x", "y", 1/2, 1/2)"#, "unresolved"),
        (r#"interp_monotone(grid, "x", "y", 0)"#, "compared"),
    ] {
        for expr in [
            "if estimate == 0 then estimate else 0",
            "let a = estimate in if a == 0 then a else 0",
            "let a = estimate in 0*a + (if a == 0 then a else 0)",
            "let a = estimate in let b = a + 0 in 0*b + guarded(b)",
            "guarded(estimate)",
            r#"sum(r in samples, guarded(r["e"]))"#,
        ] {
            let report = checked(
                &format!(
                    r#"{UNIT_GRID}{SCALAR_OBSERVATION}
def estimate = {interpolation}
table samples(e)
  | only => estimate
def guarded(a : Dimensionless) = if a == 0 then a else 0
claim proof : ({expr}) == 0
  by interval_enclosure
theory model {{
  predict demo.value = {expr}
}}
compare point : observed ~ model
  accept chi2 <= 0
  by gaussian_ldlt
compare graph : observed ~ model
  accept chi2 <= 0
  by consistency_graph
compare graph_enclosed : observed ~ model
  accept chi2 <= 1
  by consistency_graph
"#
                ),
                &MemoryStore::default(),
            );
            class(
                &report,
                "proof",
                if expected == "compared" {
                    "conditional_result"
                } else {
                    expected
                },
            );
            for id in ["point", "graph"] {
                class(&report, id, expected);
            }
            class(&report, "graph_enclosed", "compared");
            let point = &report.findings["point"].measures;
            let graph = &report.findings["graph_enclosed"].measures;
            if expected == "unresolved" {
                assert_eq!(
                    point["chi2"].as_interval().unwrap().lo,
                    "0",
                    "{interpolation}"
                );
                assert_eq!(
                    point["chi2"].as_interval().unwrap().hi,
                    "1",
                    "{interpolation}"
                );
                assert_eq!(graph["chi2.hi"], "1", "{interpolation}");
            } else {
                assert_eq!(point["chi2"], "0", "{interpolation}");
                assert_eq!(graph["chi2"], "0", "{interpolation}");
            }
        }
    }
}

#[test]
fn claim_operands_preserve_domain_violations_in_both_orders() {
    let undecided = "(if x*(1-x) > 1/3 then (x-3)^(1/2) else 0)";
    let invalid = "[0][1]";
    for op in ["+", "-", "*", "^"] {
        let report = checked(
            &format!(
                r#"
claim invalid_right : forall x in [0, 1], {undecided} {op} {invalid} == 0
  by interval_enclosure
claim invalid_left : forall x in [0, 1], {invalid} {op} {undecided} == 0
  by interval_enclosure
"#
            ),
            &MemoryStore::default(),
        );
        violation(&report, "invalid_right");
        violation(&report, "invalid_left");
    }
}

#[test]
fn symbolic_cancellation_requires_point_valued_interpolants() {
    let report = checked(
        &format!(
            "{UNIT_GRID}{SCALAR_OBSERVATION}{}",
            r#"
table other(x, y, z)
  | lo => 0, 0, 0
  | hi => 1, 1, 1
claim separate_monotone : interp_monotone(grid, "x", "y", 1/2) - interp_monotone(other, "x", "y", 1/2) == 0
  by exact_symbolic
claim same_monotone : interp_monotone(grid, "x", "y", 1/2) - interp_monotone(grid, "x", "y", 1/2) == 0
  by exact_symbolic
claim separate_bounds : interp_linear(grid, "x", "y", 1/2, 1) - interp_linear(other, "x", "y", 1/2, 1) == 0
  by exact_symbolic
claim same_bound : interp_linear(grid, "x", "y", 1/2, 1) - interp_linear(grid, "x", "y", 1/2, 1) == 0
  by exact_symbolic
claim separate_columns : interp_monotone(other, "x", "y", 1/2) - interp_monotone(other, "x", "z", 1/2) == 0
  by exact_symbolic
claim exact_knot : interp_monotone(grid, "x", "y", 1) - interp_monotone(other, "x", "y", 1) == 0
  by exact_symbolic
claim exact_line : forall x in [0, 1], interp_linear(grid, "x", "y", x) - interp_linear(grid, "x", "y", x, 0) == 0
  by exact_symbolic
def estimate(x : Dimensionless) = interp_monotone(grid, "x", "y", x)
theory bounded_model {
  predict demo.value = estimate(1/2) - estimate(1/2)
}

compare enclosed_difference : observed ~ bounded_model
  accept chi2 <= 0
  by gaussian_ldlt
"#
        ),
        &MemoryStore::default(),
    );
    for id in [
        "separate_monotone",
        "same_monotone",
        "separate_bounds",
        "same_bound",
        "separate_columns",
    ] {
        class(&report, id, "unresolved");
    }
    class(&report, "exact_knot", "conditional_result");
    class(&report, "exact_line", "conditional_result");
    class(&report, "enclosed_difference", "unresolved");
}

#[test]
fn calculus_calls_only_cancel_point_valued_interpolants() {
    for (interpolation, x, expected) in [
        (r#"interp_monotone(grid, "x", "y", x)"#, "1/2", "unresolved"),
        (
            r#"interp_linear(grid, "x", "y", x, 1)"#,
            "1/2",
            "unresolved",
        ),
        (r#"interp_monotone(grid, "x", "y", x)"#, "1", "compared"),
        (r#"interp_linear(grid, "x", "y", x, 0)"#, "1/2", "compared"),
    ] {
        let source = format!(
            r#"{UNIT_GRID}{SCALAR_OBSERVATION}
def f(x : Dimensionless) = let y = {interpolation} in y + deriv(x, x)
theory model {{
  predict demo.value = f({x}) - f({x})
}}
compare difference : observed ~ model
  accept chi2 <= 0
  by gaussian_ldlt
"#
        );
        class(
            &checked(&source, &MemoryStore::default()),
            "difference",
            expected,
        );
    }
}

#[test]
fn equal_interval_arguments_do_not_identify_calls() {
    let source = format!(
        r#"{SCALAR_OBSERVATION}
def f(x : Dimensionless) = x
theory model {{
  param x : Dimensionless
  param y : Dimensionless
  predict demo.value = f(x) - f(y)
}}
compare distinct : observed ~ model
  at x = sqrt(2), y = sqrt(2 + 1e-60)
  accept chi2 <= 1e-100
  by gaussian_ldlt
"#
    );
    class(
        &checked(&source, &MemoryStore::default()),
        "distinct",
        "unresolved",
    );
}

#[test]
fn symbolic_integrals_preserve_interpolation_uncertainty() {
    let report = checked(
        &format!(
            "{UNIT_GRID}{}",
            r#"
def monotone = interp_monotone(grid, "x", "y", 1/2)
def bounded_line = interp_linear(grid, "x", "y", 1/2, 1/10)
def exact_line = interp_linear(grid, "x", "y", 1/2, 0)
def monotone_area = integral(u in range(0, 1), monotone)
def bounded_area = integral(u in range(0, 1), bounded_line)
def exact_area = integral(u in range(0, 1), exact_line)
claim monotone_identity : monotone_area - monotone_area == 0
  by exact_symbolic
claim bounded_identity : bounded_area - bounded_area == 0
  by exact_symbolic
claim exact_identity : exact_area - exact_area == 0
  by exact_symbolic
"#
        ),
        &MemoryStore::default(),
    );
    class(&report, "monotone_identity", "unresolved");
    class(&report, "bounded_identity", "unresolved");
    class(&report, "exact_identity", "conditional_result");
}

#[test]
fn claims_keep_domain_failures_local_to_the_selected_arm() {
    let report = checked(
        &format!(
            "{UNIT_GRID}{}",
            r#"
claim dead_index : forall x in [0, 1], (if x - x < 0 then [0][1] else 7) == 7
  by interval_enclosure
claim dead_interpolation : forall x in [0, 1], (if x - x < 0 then interp_linear(grid, "x", "y", 2) else 7) == 7
  by exact_symbolic
claim possible_bad_arm : forall x in [0, 1], [if x*(1-x) > 1/3 then (x-3)^(1/2) else 0][0] == 0
  by interval_enclosure
claim deferred_bad_arm : forall x in [0, 1],
  (let invalid = [0][1] in if x*(1-x) > 1/3 then invalid else 0) == 0
  by interval_enclosure
claim either_arm_invalid : forall x in [0, 1], (if x < 1/2 then [0][1] else [1][2]) == 0
  by interval_enclosure
claim chosen_arm_invalid : forall x in [0, 1], (if x - x == 0 then [0][1] else 7) == 7
  by interval_enclosure
"#
        ),
        &MemoryStore::default(),
    );
    class(&report, "dead_index", "conditional_result");
    class(&report, "dead_interpolation", "conditional_result");
    class(&report, "possible_bad_arm", "unresolved");
    class(&report, "deferred_bad_arm", "unresolved");
    violation(&report, "either_arm_invalid");
    violation(&report, "chosen_arm_invalid");
}

#[test]
fn calculus_preserves_structured_domain_errors() {
    let report = checked(
        &format!(
            "{SCALAR_OBSERVATION}{}",
            r#"
def f(x : Dimensionless) = let y = [0][1] in y + deriv(x, x)
theory model {
  predict demo.value = f(1/2)
}
compare point : observed ~ model
  accept chi2 <= 1
  by gaussian_ldlt
compare graph : observed ~ model
  accept chi2 <= 1
  by consistency_graph
"#
        ),
        &MemoryStore::default(),
    );
    violation(&report, "point");
    violation(&report, "graph");
}

#[test]
fn inline_cells_carry_ontology_and_data_lineage() {
    let source = r#"
assumption ontology.calibrated : ontology
theory fiducial {
  assume ontology.calibrated
  def amplitude = 1
}
table calibrated_grid(x, y)
  | lo => 0, fiducial.amplitude
  | hi => 1, 2
role demo.value : Dimensionless
inference conditioned_value : demo.value as Dimensionless {
  value interp_linear(calibrated_grid, "x", "y", 0)
  noise gaussian(sigma = 1)
  conditioned on fiducial requires ontology.calibrated
}
measurement independent : demo.value = 1 +- 1 {}
theory model {
  predict demo.value = interp_linear(calibrated_grid, "x", "y", 0)
}
compare from_grid : independent ~ model
  accept chi2 <= 1
  by gaussian_ldlt
compare agreement : independent ~ conditioned_value
  accept chi2 <= 1
  by gaussian_ldlt
"#;
    let report = checked(source, &MemoryStore::default());
    refusal(&report, "from_grid", RefusalReason::UnspecifiedUncertainty);
    class(&report, "agreement", "compared");
    for check in ["from_grid", "agreement"] {
        assert!(
            report.findings[check]
                .assumptions
                .contains("ontology.calibrated")
        );
    }
    let raw = source
        .replace(
            "inference conditioned_value",
            "measurement conditioned_value",
        )
        .replace(
            "  conditioned on fiducial requires ontology.calibrated\n",
            "",
        );
    let report = check(
        &[SourceFile::new("raw.plumb", raw)],
        &MemoryStore::default(),
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::OntologyInMeasurement),
        "{:?}",
        report.diagnostics
    );

    let report = checked(
        &format!(
            "{SCALAR_OBSERVATION}{}",
            r#"
table reused(x, y)
  | lo => 0, observed
  | hi => 1, 2
theory calibrated {
  predict demo.value = interp_linear(reused, "x", "y", 0)
}
compare circular : observed ~ calibrated
  accept chi2 <= 1
  by consistency_graph
"#
        ),
        &MemoryStore::default(),
    );
    refusal(&report, "circular", RefusalReason::CircularCalibration);
}

#[test]
fn interpolation_provenance_follows_selected_columns() {
    for interp in ["interp_linear", "interp_monotone"] {
        let store = MemoryStore::default();
        let source = format!(
            r#"
assumption ontology.calibrated : ontology
theory fiducial {{
  assume ontology.calibrated
  def amplitude = 0
}}
table grid(x, y, extra)
  | lo => 0, 0, fiducial.amplitude
  | hi => 1, 1, 1
def clean_value = {interp}(grid, "x", "y", 0)
{SCALAR_OBSERVATION}
measurement raw : demo.value as Dimensionless {{
  value clean_value
  noise gaussian(sigma = 1)
}}
assumption stat.hold: statistical "Hold the central ordinate fixed in the sensitivity test."
def fixed_value = clean_value fixed from raw assuming stat.hold
theory model {{
  predict demo.value = fixed_value
}}
theory conditioned_model {{
  predict demo.value = {interp}(grid, "x", "extra", 0)
}}
compare clean : observed ~ model
  accept chi2 <= 0
  by gaussian_ldlt
compare with_ontology : observed ~ conditioned_model
  accept chi2 <= 0
  by gaussian_ldlt
"#
        );
        let report = checked(&source, &store);
        class(&report, "clean", "compared");
        class(&report, "with_ontology", "compared");
        assert!(report.findings["clean"].assumptions.contains("stat.hold"));
        let stripped = source.replace(
            "predict demo.value = fixed_value",
            "predict demo.value = clean_value",
        );
        refusal(
            &checked(&stripped, &store),
            "clean",
            RefusalReason::UnspecifiedUncertainty,
        );
        assert!(
            !report.findings["clean"]
                .assumptions
                .contains("ontology.calibrated")
        );
        assert!(
            report.findings["with_ontology"]
                .assumptions
                .contains("ontology.calibrated")
        );
        for inputs in [r#""x", "y""#, r#""y", "extra""#] {
            let reused = source.replace(r#""x", "extra""#, inputs);
            refusal(
                &checked(&reused, &store),
                "with_ontology",
                RefusalReason::UnspecifiedUncertainty,
            );
        }

        let selected = source.replace("0, 0, fiducial.amplitude", "0, fiducial.amplitude, 0");
        let report = check(&[SourceFile::new("selected.plumb", selected)], &store);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::OntologyInMeasurement),
            "{interp}: {:?}",
            report.diagnostics
        );

        let source = format!(
            r#"{SCALAR_OBSERVATION}
table grid(x, y, extra)
  | lo => 0, 0, observed
  | hi => 1, 1, 1
theory model {{
  predict demo.value = {interp}(grid, "x", "y", 0)
}}
compare calibration : observed ~ model
  accept chi2 <= 0
  by consistency_graph
"#
        );
        let report = checked(&source, &store);
        class(&report, "calibration", "compared");
        let selected = source.replace("0, 0, observed", "0, observed, 0");
        let report = checked(&selected, &store);
        refusal(&report, "calibration", RefusalReason::CircularCalibration);
    }
}

#[test]
fn inline_table_origins_overlap_only_on_shared_columns_or_whole_table_reads() {
    for interp in ["interp_linear", "interp_monotone"] {
        let source = format!(
            r#"
table grid(a, b, c, d)
  | lo => 0, 0, 0, 0
  | hi => 1, 1, 1, 1
role demo.value : Dimensionless
measurement observed : demo.value as Dimensionless {{
  value {interp}(grid, "a", "b", 0)
  noise gaussian(sigma = 1)
}}
theory disjoint {{
  predict demo.value = {interp}(grid, "c", "d", 0)
}}
theory overlapping {{
  predict demo.value = {interp}(grid, "a", "d", 0)
}}
theory whole {{
  predict demo.value = sum(row in grid, 0)
}}
compare independent : observed ~ disjoint
  accept chi2 <= 0
  by gaussian_ldlt
compare circular : observed ~ overlapping
  accept chi2 <= 0
  by consistency_graph
compare circular_whole : observed ~ whole
  accept chi2 <= 0
  by consistency_graph
"#
        );
        let report = checked(&source, &MemoryStore::default());
        class(&report, "independent", "compared");
        for id in ["circular", "circular_whole"] {
            refusal(&report, id, RefusalReason::CircularCalibration);
        }
    }
}

fn axis(store: &mut MemoryStore) -> String {
    pin(
        store,
        "axis.json",
        json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "axis",
            "items": [
                {"id":"a", "role":"demo.value", "unit":"Dimensionless", "coordinate":"0"},
                {"id":"b", "role":"demo.value", "unit":"Dimensionless", "coordinate":"1"}
            ]
        }),
    )
}

#[test]
fn matrix_identity_and_manifest_are_checked_before_using_entries() {
    let mut store = MemoryStore::default();
    let digest = axis(&mut store);
    let matrix = json!({
        "schema_version": "plumb.matrix/v1",
        "id": "grid",
        "axis_manifest_sha256": digest,
        "labels": ["a", "b"],
        "includes": [],
        "entries": [["1", "0"], ["0", "1"]]
    });
    pin(&mut store, "grid.json", matrix.clone());
    let source = r#"
artifact fixture_axes : Axes from "axis.json"
artifact grid : Matrix from "grid.json" axes fixture_axes
role demo.value : Dimensionless
measurement observed : demo.value as Dimensionless {
  value grid[0][0]
  noise gaussian(sigma = 1)
}
theory calibrated {
  predict demo.value = grid[0][0]
}
compare circular : observed ~ calibrated
  accept chi2 <= 1
  by consistency_graph
claim entry : grid[0][0] == 1
  by exact_rational
"#;
    let report = checked(source, &store);
    class(&report, "entry", "conditional_result");
    refusal(&report, "circular", RefusalReason::CircularCalibration);
    let invalid_source = source
        .replace("value grid[0][0]", "value 0")
        .replace("compare circular", "compare indexed");

    let mut inferred_matrix = matrix.clone();
    inferred_matrix
        .as_object_mut()
        .unwrap()
        .remove("axis_manifest_sha256");
    pin(&mut store, "grid.json", inferred_matrix);
    class(&checked(source, &store), "entry", "conditional_result");

    let mut mismatched_digest = matrix.clone();
    mismatched_digest["axis_manifest_sha256"] = json!("0".repeat(64));
    pin(&mut store, "grid.json", mismatched_digest);
    let report = check(&[SourceFile::new("l4.plumb", &invalid_source)], &store);
    assert!(report.diagnostics.iter().any(|diagnostic| {
        diagnostic.code == Code::ArtifactShapeMismatch
            && diagnostic.message.contains("supplies axis digest")
    }));
    assert!(report.findings.is_empty());

    for (key, invalid) in [
        ("labels", json!(["b", "a"])),
        ("entries", json!([["1", "0", "3"], ["0", "1", "3"]])),
    ] {
        let mut store = MemoryStore::default();
        axis(&mut store);
        let mut invalid_matrix = matrix.clone();
        invalid_matrix[key] = invalid;
        pin(&mut store, "grid.json", invalid_matrix);
        let report = checked(&invalid_source, &store);
        for id in ["entry", "indexed"] {
            violation(&report, id);
            let Disposition::Blocked { detail, .. } = &report.findings[id].disposition else {
                unreachable!()
            };
            assert!(detail.contains("declared axis manifest"), "{key}: {detail}");
        }
    }
}

fn pin_unit_grid(store: &mut MemoryStore) {
    let digest = axis(store);
    pin(
        store,
        "table.json",
        json!({
            "schema_version": "plumb.table/v1",
            "id": "grid",
            "axis_manifest_sha256": digest,
            "columns": ["x", "y"],
            "rows": [
                {"label":"a", "values":{"x":"0", "y":"0"}},
                {"label":"b", "values":{"x":"1", "y":"1"}}
            ]
        }),
    );
}

#[test]
fn vector_measurement_interpolates_on_an_independent_pinned_grid() {
    let mut store = MemoryStore::default();
    pin_unit_grid(&mut store);
    pin(
        &mut store,
        "row.json",
        json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "single",
            "items": [
                {"id":"only", "role":"demo.value", "unit":"Dimensionless", "coordinate":"1"}
            ]
        }),
    );
    for interp in ["interp_linear", "interp_monotone"] {
        let source = format!(
            r#"
artifact knot_axes : Axes from "axis.json" rows 2
artifact tbl : Table[Dimensionless, Dimensionless] from "table.json" axes knot_axes
artifact observation_axis : Axes from "row.json" rows 1
role demo.value : Dimensionless
measurement observed : Vector[observation_axis, Dimensionless] {{
  value {interp}(tbl, "x", "y", 1)
  noise gaussian(sigma = 1)
}}
theory model {{
  predict demo.value = 1
}}
compare same : observed ~ model
  accept chi2 <= 0
  by gaussian_ldlt
"#
        );
        let report = checked(&source, &store);
        class(&report, "same", "compared");
        assert_eq!(report.findings["same"].measures["chi2"], "0");

        let unaligned = source.replace(r#""x", "y", 1"#, r#""x", "y", tbl["x"]"#);
        let report = check(&[SourceFile::new("unaligned.plumb", unaligned)], &store);
        assert_eq!(
            report
                .diagnostics
                .iter()
                .filter(|d| d.code == Code::InvalidFoldTable)
                .count(),
            1,
            "{:?}",
            report.diagnostics
        );
    }
}

#[test]
fn pinned_table_input_remains_an_effective_audit_parameter() {
    let mut store = MemoryStore::default();
    pin_unit_grid(&mut store);
    let mut modules = plumb::syntax::resolve::std_modules();
    modules.insert(
        "std.referee".into(),
        SourceFile::with_id(
            FileId(10_000),
            "referee.plumb",
            format!(
                "{SCALAR_OBSERVATION}{}",
                r#"
artifact fixture_axes : Axes from "axis.json"
artifact grid : Table[Dimensionless, Dimensionless] from "table.json" axes fixture_axes
scope frozen {
  check agreement : observed accept chi2 <= 4
}
"#
            ),
        ),
    );
    for interpolate in ["interp_linear", "interp_monotone"] {
        let candidate = SourceFile::new(
            "candidate.plumb",
            format!(
                r#"import std.referee
theory proposal {{
  param knob in [0, 1]
  predict demo.value = {interpolate}(grid, "x", "y", knob)
}}
"#
            ),
        );
        let report = audit_with_modules(&[candidate], &modules, &store, "proposal", "frozen", None);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let summary = report.audit_summary.unwrap();
        assert!(summary.unused_parameters.is_empty(), "{summary:?}");
        assert_eq!(summary.status, AuditStatus::Consistent, "{summary:?}");
    }
}

#[test]
fn structured_diagnostics_name_the_fix() {
    for (body, detail) in [
        ("integral(x in [0, 1], x) == 1", "write `range(lo, hi)`"),
        ("sum(r in [1, 2], r) == 1", "write a table name"),
        (
            r#"interp_linear(grid, "missing", "y", 1) == 1"#,
            "available columns are `x`, `y`",
        ),
        (
            r#"interp_monotone(grid, "x", "y", 1, 0) == 1"#,
            "only `interp_linear` accepts an error bound",
        ),
        ("transpose([1, 2])[0][0] == 1", "pass one matrix"),
        ("dot([1, 2], [3]) == 1", "pass two vectors of equal length"),
        ("([1, 2] + [3])[0] == 1", "use two arrays of the same shape"),
        ("([1, 2] * [3, 4])[0] == 1", "multiply by a scalar"),
        ("1 == [1]", "comparisons require scalar operands"),
        (
            "certified_root(t in range(0, 1), [t - 1/2]) == 1/2",
            "certified_root requires a scalar residual",
        ),
        (
            "certified_root(t in range(0, 1), [[t - 1/2]]) == 1/2",
            "certified_root requires a scalar residual",
        ),
    ] {
        let source = format!("{UNIT_GRID}\nclaim bad : {body}\n  by exact_rational");
        let report = check(
            &[SourceFile::new("bad.plumb", source)],
            &MemoryStore::default(),
        );
        let diagnostics = format!("{:?}", report.diagnostics);
        assert!(diagnostics.contains(detail), "{body}: {diagnostics}");
        if body.contains("missing") {
            assert!(diagnostics.contains("no column `missing`"), "{diagnostics}");
        }
        assert!(report.findings.is_empty());
    }
}

#[test]
fn invalid_interpolation_grid_cells_preserve_domain_errors() {
    let report = checked(
        &format!(
            r#"{SCALAR_OBSERVATION}
table grid(x, y)
  | lo => 0, [0][1]
  | hi => 1, 1
table inexact(x, y)
  | lo => 0, sqrt(2)
  | hi => 1, 1
def estimate = interp_linear(grid, "x", "y", 1/2)
claim bad_grid : estimate == 1
  by interval_enclosure
claim inexact_grid : interp_linear(inexact, "x", "y", 1/2) == 1
  by interval_enclosure
theory model {{
  predict demo.value = estimate
}}
compare point : observed ~ model
  accept chi2 <= 1
  by gaussian_ldlt
compare graph : observed ~ model
  accept chi2 <= 1
  by consistency_graph
"#
        ),
        &MemoryStore::default(),
    );
    for id in ["bad_grid", "point", "graph"] {
        violation(&report, id);
    }
    class(&report, "inexact_grid", "unresolved");
}

#[test]
fn quadrature_preserves_domain_refusals_from_interpolation() {
    let report = checked(
        &format!(
            "{UNIT_GRID}{SCALAR_OBSERVATION}{}",
            r#"
claim bad_integral : integral(x in range(2, 3), interp_linear(grid, "x", "y", x)) == 0
  by certified_quadrature
theory extrapolated {
  predict demo.value = integral(x in range(2, 3), interp_linear(grid, "x", "y", x))
}
compare bad_point : observed ~ extrapolated
  accept chi2 <= 1
  by gaussian_ldlt
compare bad_graph : observed ~ extrapolated
  accept chi2 <= 1
  by consistency_graph
"#
        ),
        &MemoryStore::default(),
    );
    for id in ["bad_integral", "bad_point", "bad_graph"] {
        violation(&report, id);
    }
}

#[test]
fn quadrature_preserves_captured_vectors_and_matrices() {
    for (expression, observed) in [
        ("let v = [1] in integral(x in range(0, 1), x * v[0])", "1/2"),
        (
            "let m = [[2]] in integral(x in range(0, 1), x * m[0][0])",
            "1",
        ),
        ("area(1) + area(2)", "3/2"),
    ] {
        let source = format!(
            r#"
role demo.value : Dimensionless
measurement observed : demo.value = {observed} +- 1 {{}}
def area(a : Dimensionless) = let v = [a] in integral(x in range(0, 1), x * v[0])
theory model {{
  predict demo.value = {expression}
}}
compare point : observed ~ model
  accept chi2 <= 1/1024
  by gaussian_ldlt
compare graph : observed ~ model
  accept chi2 <= 1/1024
  by consistency_graph
"#
        );
        let report = checked(&source, &MemoryStore::default());
        class(&report, "point", "compared");
        class(&report, "graph", "compared");
    }
}

#[test]
fn array_indexing_evaluates_every_element_in_all_checkers() {
    for expr in [
        "[1/0, 2, 7][2]",
        "[2, 1/0, 7][2]",
        "[ln(-1), 2, 7][2]",
        "[2, ln(-1), 7][2]",
        "[0^(-1), 7][1]",
        "[(-2)^(1/4), 7][1]",
        "0^(-1)",
        "(-2)^(1/2)",
        "[[3][5], 1/0, 7][2]",
        "[1/0, [3][5], 7][2]",
        "len([1/0, 2, 7])",
        "a[2]",
        "b[2]",
        "let v = [1/0, 2, 7] in v[2]",
        "let v = [2, 1/0, 7] in v[2]",
        "let i = 2 in let v = b in v[i]",
        "m[0][1]",
        "m[0][2]",
        "[[0, 7], [1/0, 0]][0][1]",
        "make(7)[1]",
        "ignore([1/0, 2][1])[1]",
        "ignore(1/0)[1]",
        "let q = [1/0, 2][1] in ignore(q)[1]",
        "choose(0, [1/0, 2][1])",
    ] {
        let source = format!(
            r#"
def a = [1/0, 2, 7]
def b = [2, 1/0, 7]
def m = [[1/0, 7], [0, 0]]
def make(x : Dimensionless) = [1/0, x]
def ignore(x : Dimensionless) = [0, 7]
def choose(x : Dimensionless, y : Dimensionless) = if x == 0 then 7 else y
claim exact : ({expr}) == 7
  by exact_rational
claim enclosed : ({expr}) == 7
  by interval_enclosure
role demo.value : Dimensionless
measurement observed : demo.value = 7 +- 1 {{}}
theory indexed {{
  predict demo.value = {expr}
}}
compare point : observed ~ indexed
  accept chi2 <= 0
  by gaussian_ldlt
compare graph : observed ~ indexed
  accept chi2 <= 0
  by consistency_graph
"#
        );
        let report = checked(&source, &MemoryStore::default());
        for finding in ["exact", "enclosed", "point", "graph"] {
            violation(&report, finding);
        }
    }
}

#[test]
fn defined_unused_arguments_preserve_the_result() {
    let report = checked(
        &format!(
            r#"{SCALAR_OBSERVATION}
def make(x : Dimensionless) = [0, 7]
claim exact : make(1)[1] == 7
  by exact_rational
claim irrational : make(sqrt(2))[1] == 7
  by exact_rational
claim quantified : forall x in [1, 2], make(1 / x)[1] == 7
  by exact_symbolic
theory model {{
  predict demo.value = make(1)[1] - 7
}}
compare point : observed ~ model
  accept chi2 <= 0
  by gaussian_ldlt
compare graph : observed ~ model
  accept chi2 <= 0
  by consistency_graph
"#
        ),
        &MemoryStore::default(),
    );
    for finding in ["exact", "irrational", "quantified"] {
        class(&report, finding, "conditional_result");
    }
    for finding in ["point", "graph"] {
        class(&report, finding, "compared");
    }
}

#[test]
fn certified_root_differentiates_vector_and_matrix_expressions() {
    for residual in [
        "x - [1/2][0]",
        "[x, 1/2][0] - 1/2",
        "dot([x, 1/2], [1, -1])",
        "matvec(transpose([[1, 2], [-1, 1]]), [x, 1/2])[0]",
        "let v = [x, 1/2] in (2 * v / len(v))[0] - v[1]",
    ] {
        let source = format!(
            r#"{SCALAR_OBSERVATION}
theory model {{
  predict demo.value = certified_root(x in range(0, 1), {residual})
}}
compare point : observed ~ model
  accept chi2 <= 1/4
  by gaussian_ldlt
compare graph : observed ~ model
  accept chi2 <= 1/4
  by consistency_graph
"#
        );
        let report = checked(&source, &MemoryStore::default());
        for finding in ["point", "graph"] {
            class(&report, finding, "compared");
            assert_eq!(
                report.findings[finding].measures["chi2"], "1/4",
                "{residual}"
            );
        }
    }
}

#[test]
fn certified_root_differentiates_under_constant_limit_integrals() {
    let source = format!(
        r#"{SCALAR_OBSERVATION}
measurement located : demo.value as Dimensionless {{
  value 1.2564312086261697
  noise gaussian(sigma = 1e-9)
}}
theory model {{
  param p : Dimensionless
  predict demo.value = certified_root(x in range(1/2, 2), integral(t in range(0, 1), exp(x * t)) - p)
}}
theory moving {{
  predict demo.value = certified_root(x in range(1/2, 2), integral(t in range(0, x), exp(t)) - 2)
}}
def nested_area(c : Dimensionless) =
  integral(t in range(0, 1), integral(s in range(0, t), exp(c * s)))
theory nested {{
  predict demo.value = certified_root(x in range(0, 2), x - nested_area(1)) - 0.718281828459045
}}
claim enclosed : 1.2564312086 < certified_root(x in range(1/2, 2), integral(t in range(0, 1), exp(x * t)) - 2) < 1.2564312087
  by interval_enclosure
compare point : located ~ model
  at p = 2
  accept chi2 <= 1
  by gaussian_ldlt
compare graph : observed ~ model
  at p in [19/10, 21/10]
  accept chi2 <= 2
  by consistency_graph
compare far : observed ~ model
  at p = 2
  accept chi2 <= 1
  by gaussian_ldlt
compare moving_point : observed ~ moving
  accept chi2 <= 4
  by gaussian_ldlt
compare moving_graph : observed ~ moving
  accept chi2 <= 4
  by consistency_graph
compare nested_point : observed ~ nested
  accept chi2 <= 1
  by gaussian_ldlt
compare nested_graph : observed ~ nested
  accept chi2 <= 1
  by consistency_graph
"#
    );
    let report = checked(&source, &MemoryStore::default());
    class(&report, "enclosed", "conditional_result");
    for finding in ["point", "graph"] {
        class(&report, finding, "compared");
    }
    class(&report, "far", "conflict");
    // A variable-limit integral nested in a constant-limit one does not move with the root.
    class(&report, "nested_graph", "compared");
    let nested = format!("{:?}", report.findings["nested_point"].disposition);
    assert!(!nested.contains("limits move"), "{nested}");
    for finding in ["moving_point", "moving_graph"] {
        let finding = &report.findings[finding];
        assert!(
            matches!(
                &finding.disposition,
                Disposition::Blocked { reason: RefusalReason::Unsupported, detail, .. }
                    if detail.contains("limits move with the root variable")
            ),
            "{finding:?}"
        );
    }
}

#[test]
fn certified_root_reports_what_stopped_its_bracket() {
    let mut chain = String::from("def f0(x : Dimensionless) = x\n");
    for i in 1..=18 {
        let prev = i - 1;
        chain.push_str(&format!(
            "def f{i}(x : Dimensionless) = f{prev}(2 * x + 1) + f{prev}(2 * x)\n"
        ));
    }
    let root = |residual: &str| format!("certified_root(x in range(1/2, 2), {residual})");
    let defined = root("x - 1 + 0 * sqrt(x)");
    let undefined = root("x - 1 + 0 * sqrt(x - 3/2)");
    let heavy = root("x - 1 + 0 * f18(x)");
    // The integral's slope is exactly zero, so only the bracketing term decides the sign.
    let capped = root("integral(t in range(0, 1), x * (exp(t) - exp(1) + 1)) + (x - 1) / 1000000");
    let source = format!(
        r#"{SCALAR_OBSERVATION}{chain}
theory defined {{ predict demo.value = {defined} - 1 }}
theory shifted {{ predict demo.value = {defined} + 4 }}
theory undefined {{ predict demo.value = {undefined} - 1 }}
theory heavy {{ predict demo.value = {heavy} - 1 }}
theory capped {{ predict demo.value = {capped} - 1 }}
compare pass : observed ~ defined
  accept chi2 <= 1
  by gaussian_ldlt
compare far : observed ~ shifted
  accept chi2 <= 1
  by gaussian_ldlt
compare undefined_point : observed ~ undefined
  accept chi2 <= 1
  by gaussian_ldlt
compare undefined_graph : observed ~ undefined
  accept chi2 <= 1
  by consistency_graph
compare heavy_point : observed ~ heavy
  accept chi2 <= 1
  by gaussian_ldlt
compare capped_point : observed ~ capped
  accept chi2 <= 1
  by gaussian_ldlt
claim enclosed : {defined} < 2
  by interval_enclosure
claim wrong : {defined} > 2
  by interval_enclosure
claim undefined_claim : {undefined} < 2
  by interval_enclosure
claim capped_claim : {capped} < 2
  by interval_enclosure
"#
    );
    let report = checked(&source, &MemoryStore::default());
    class(&report, "pass", "compared");
    class(&report, "enclosed", "conditional_result");
    for name in ["far", "wrong"] {
        class(&report, name, "conflict");
    }
    for name in ["undefined_point", "undefined_graph", "undefined_claim"] {
        let finding = &report.findings[name];
        assert!(
            matches!(
                &finding.disposition,
                Disposition::Blocked { reason: RefusalReason::DomainViolation, detail, .. }
                    if detail.contains("square root requires a nonnegative argument")
            ),
            "{name}: {finding:?}"
        );
    }
    for (name, limit) in [
        ("heavy_point", "evaluation step budget"),
        ("capped_point", "work limit ran out"),
        ("capped_claim", "work limit ran out"),
    ] {
        let finding = &report.findings[name];
        assert!(
            matches!(
                &finding.disposition,
                Disposition::Evaluated { outcome: Outcome::Unresolved { reason: UnresolvedReason::WorkLimit, detail } }
                    if detail.contains(limit)
            ),
            "{name}: {finding:?}"
        );
    }
}

/// The standard library's pinned data, as the loader supplies it to the embedded modules.
fn std_store() -> MemoryStore {
    let mut store = MemoryStore::default();
    store.pin_path(plumb::stdlib::STD_ARTIFACT_SEAL, "");
    let lock = plumb::loader::verify_embedded_std_lock().expect("valid embedded std lock");
    let std_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
    for pin in lock.artifacts.values() {
        let bytes = std::fs::read(std_dir.join(&pin.path)).expect("read std artifact");
        store.insert_hashed(
            format!("{}{}", plumb::stdlib::STD_ARTIFACT_PREFIX, pin.path),
            bytes,
        );
    }
    store
}

const SLSN_PEAK: &str = r#"
import std.astronomy.supernovae.slsn_magnetar
role probe.phase : d
measurement located : probe.phase as d {
  value 32.9802 d
  noise gaussian(sigma = 0.01 d)
}
measurement displaced : probe.phase as d {
  value 33.5 d
  noise gaussian(sigma = 0.01 d)
}
def diffusion : s = slsn_diffusion_time(5 Msun, 10000 km/s, 0.1 cm^2/g)
def slope(t : d) : mag/d =
  slsn_400_ab_slope(t, slsn_rotational_energy(2 ms), slsn_spin_down_time(2 ms, 1e14 gauss), diffusion, 10000 km/s, 6000 K)
theory wide {
  predict probe.phase = certified_root(t in range(6/5 * diffusion, 3/2 * diffusion), slope(t))
}
theory rising {
  predict probe.phase = certified_root(t in range(diffusion, 6/5 * diffusion), slope(t))
}
claim enclosed : 32.97 d < certified_root(t in range(6/5 * diffusion, 3/2 * diffusion), slope(t)) < 32.99 d
  by interval_enclosure
compare point : located ~ wide
  accept chi2 <= 4
  by gaussian_ldlt
compare graph : located ~ wide
  accept chi2 <= 4
  by consistency_graph
compare far : displaced ~ wide
  accept chi2 <= 4
  by gaussian_ldlt
compare unbracketed : located ~ rising
  accept chi2 <= 4
  by gaussian_ldlt
"#;

/// The SLSN magnitude slope changes sign once in [6/5, 3/2] diffusion times, about 32.98 d for a
/// 2 ms, 1e14 G engine. Certifying it needs a strict sign of the magnitude's second derivative.
#[test]
fn certified_root_brackets_the_wide_slsn_peak() {
    let store = std_store();
    let report = checked(SLSN_PEAK, &store);
    class(&report, "enclosed", "conditional_result");
    for finding in ["point", "graph"] {
        class(&report, finding, "compared");
    }
    class(&report, "far", "conflict");
    violation(&report, "unbracketed");

    let starved = plumb::evaluate::num::with_root_work_limit(64, || checked(SLSN_PEAK, &store));
    for name in ["point", "enclosed"] {
        let finding = &starved.findings[name];
        assert!(
            matches!(
                &finding.disposition,
                Disposition::Evaluated { outcome: Outcome::Unresolved { reason: UnresolvedReason::WorkLimit, detail } }
                    if detail.contains("work limit ran out")
            ),
            "{name}: {finding:?}"
        );
    }
    violation(&starved, "unbracketed");
}

#[test]
fn certified_root_differentiates_integrals_that_capture_a_let() {
    let source = format!(
        r#"{SCALAR_OBSERVATION}
measurement located : demo.value as Dimensionless {{
  value 1.2564312086261697
  noise gaussian(sigma = 1e-9)
}}
def response(x: Dimensionless): Dimensionless =
  let amplitude = x in integral(t in range(0, 1), exp(amplitude * t))
theory model {{
  predict demo.value = certified_root(x in range(1/2, 2), response(x) - 2)
}}
theory unbracketed {{
  predict demo.value = certified_root(x in range(1/2, 2), response(x) - 10)
}}
claim enclosed : 1.2564312086 < certified_root(x in range(1/2, 2), response(x) - 2) < 1.2564312087
  by interval_enclosure
compare point : located ~ model
  accept chi2 <= 1
  by gaussian_ldlt
compare graph : located ~ model
  accept chi2 <= 1
  by consistency_graph
compare far : observed ~ model
  accept chi2 <= 1
  by gaussian_ldlt
compare unlocated : located ~ unbracketed
  accept chi2 <= 1
  by gaussian_ldlt
"#
    );
    let report = checked(&source, &MemoryStore::default());
    class(&report, "enclosed", "conditional_result");
    for finding in ["point", "graph"] {
        class(&report, finding, "compared");
    }
    class(&report, "far", "conflict");
    violation(&report, "unlocated");
}

#[test]
fn certified_root_integral_memo_preserves_receipts() {
    use plumb::domain::ExecutionState;
    use plumb::evaluate::compare::{ComparisonMemo, evaluate_compare_with_memo};
    use plumb::evaluate::linalg::CertificateSession;
    use plumb::evidence::{ReceiptMetadata, build_receipt};

    let source = format!(
        r#"{SCALAR_OBSERVATION}
measurement located : demo.value as Dimensionless {{
  value 1.5
  noise gaussian(sigma = 0.1)
}}
theory model {{
  param p : Dimensionless
  predict demo.value = certified_root(x in range(1/2, 2),
    let k = exp(p) in integral(t in range(1, 2), k * exp(t)) +
      integral(t in range(0, 1), exp(x * t)) - 7)
}}
compare point : located ~ model
  at p = 0
  accept chi2 <= 1
  by gaussian_ldlt
compare box : located ~ model
  at p in [0, 1/100]
  accept chi2 <= 1
  by consistency_graph
compare far : observed ~ model
  at p = 0
  accept chi2 <= 1
  by gaussian_ldlt
compare unlocated : located ~ model
  at p = 1
  accept chi2 <= 1
  by gaussian_ldlt
"#
    );
    let store = MemoryStore::default();
    let report = checked(&source, &store);
    class(&report, "point", "compared");
    class(&report, "box", "compared");
    class(&report, "far", "conflict");
    violation(&report, "unlocated");

    let prepared = plumb::check::prepare(
        &[SourceFile::new("l4.plumb", &source)],
        &plumb::syntax::resolve::std_modules(),
        &store,
        None,
    )
    .unwrap();
    let receipt = |memo: ComparisonMemo<'_>| {
        let mut body = report.to_audit_body(None);
        for (name, compare) in &prepared.program.resolved.compares {
            let finding = evaluate_compare_with_memo(
                &prepared.program,
                compare,
                &memo,
                &Default::default(),
                None,
                &[],
            );
            assert_eq!(finding, body.findings[name], "{name}");
            body.findings.insert(name.clone(), finding);
        }
        let mut receipt = build_receipt(
            ReceiptMetadata {
                workspace_lock_sha256: None,
                audit: None,
                predecessor_attempt_id: None,
                target: "l4.plumb".into(),
                std_lock_sha256: String::new(),
                inputs_sha256: format!("{:x}", Sha256::digest(source.as_bytes())),
                execution: ExecutionState::Completed,
            },
            body,
        )
        .unwrap();
        receipt.envelope.timestamp_utc.clear();
        serde_json::to_vec(&receipt).unwrap()
    };
    let certificates = CertificateSession::default();
    assert_eq!(
        receipt(ComparisonMemo::new(&certificates)),
        receipt(ComparisonMemo::new(&certificates).without_integral_memo()),
    );
}

#[test]
fn strict_arrays_carry_the_whole_expression_provenance() {
    let source = format!(
        r#"{SCALAR_OBSERVATION}
assumption ontology.calibrated : ontology
theory fiducial {{
  assume ontology.calibrated
  def amplitude = 1
}}
claim unavailable : [observed, 0][1] == 0
  by exact_rational
theory calibrated {{
  predict demo.value = [observed, 0][1]
}}
theory premised {{
  predict demo.value = [fiducial.amplitude, 0][1]
}}
compare circular_point : observed ~ calibrated
  accept chi2 <= 0
  by gaussian_ldlt
compare circular_graph : observed ~ calibrated
  accept chi2 <= 0
  by consistency_graph
compare ledger_point : observed ~ premised
  accept chi2 <= 0
  by gaussian_ldlt
compare ledger_graph : observed ~ premised
  accept chi2 <= 0
  by consistency_graph
"#
    );
    let store = MemoryStore::default();
    let report = checked(&source, &store);
    class(&report, "unavailable", "unresolved");
    for id in ["circular_point", "circular_graph"] {
        refusal(&report, id, RefusalReason::CircularCalibration);
    }
    for id in ["ledger_point", "ledger_graph"] {
        class(&report, id, "compared");
        assert!(
            report.findings[id]
                .assumptions
                .contains("ontology.calibrated")
        );
    }

    let raw = format!(
        r#"{source}
measurement raw : demo.value as Dimensionless {{
  value [fiducial.amplitude, 0][1]
  noise gaussian(sigma = 1)
}}
"#
    );
    let report = check(&[SourceFile::new("raw.plumb", raw)], &store);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::OntologyInMeasurement),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn graph_search_separates_partial_root_domains_from_structural_errors() {
    let cases = [
        ("certified_root(x in range(0, 1), x - knob) + [0][0]", false),
        ("certified_root(x in range(0, 1), x - knob + [0][1])", true),
        ("[certified_root(x in range(0, 1), x - knob)][[0][1]]", true),
        ("[certified_root(x in range(0, 1), x - knob)][1]", true),
        ("certified_root(x in range(0, 1), x - knob) + [0][1]", true),
        ("[0][1] + certified_root(x in range(0, 1), x - knob)", true),
        (
            "max(certified_root(x in range(0, 1), x - knob), [0][1])",
            true,
        ),
        (
            "max([0][1], certified_root(x in range(0, 1), x - knob))",
            true,
        ),
        (
            "choose(certified_root(x in range(0, 1), x - knob), [0][1])",
            true,
        ),
        (
            "choose([0][1], certified_root(x in range(0, 1), x - knob))",
            true,
        ),
        (
            "select_value(certified_root(x in range(0, 1), x - knob), [0][1])",
            true,
        ),
        (
            "select_value([0][1], certified_root(x in range(0, 1), x - knob))",
            true,
        ),
        ("[knob][1]", true),
        ("[[0, 1], [2, knob]][0][2]", true),
        ("[1/0, knob, 0][2]", true),
        ("[knob, 1/0, 0][2]", true),
        ("len([1/0, knob])", true),
        (r#"[interp_linear(grid, "x", "y", knob), 1/0, 0][2]"#, true),
        (r#"[1/0, interp_linear(grid, "x", "y", knob), 0][2]"#, true),
        (r#"interp_linear(unsorted, "x", "y", knob)"#, true),
        (r#"interp_monotone(peak, "x", "y", knob)"#, true),
        (r#"interp_linear(grid, "x", "y", knob + 2)"#, true),
    ];
    for (expr, invalid) in cases {
        let source = format!(
            r#"{TABLES}{UNIT_GRID}{SCALAR_OBSERVATION}
table unsorted(x, y)
  | hi => 1, 1
  | lo => 0, 0
def choose(x : Dimensionless, y : Dimensionless) = if x == 0 then 7 else y
role select_value : Dimensionless
theory model {{
  param knob in [0, 3/2]
  predict pair {{
    select_value(x, y) = 7
    demo.value = {expr}
  }}
}}
compare graph : observed ~ model
  accept chi2 <= 1
  by consistency_graph
"#
        );
        let report = checked(&source, &MemoryStore::default());
        if invalid {
            violation(&report, "graph");
            assert!(
                !report.findings["graph"]
                    .measures
                    .contains_key("search.exhausted_cap"),
                "{expr}"
            );
        } else {
            class(&report, "graph", "compared");
            let split = source.replace("knob in [0, 3/2]", "knob in [0, 3]");
            class(
                &checked(&split, &MemoryStore::default()),
                "graph",
                "compared",
            );
        }
    }
}

#[test]
fn structured_precheck_follows_the_selected_prediction() {
    let report = checked(
        &format!(
            "{UNIT_GRID}{SCALAR_OBSERVATION}{}",
            r#"
role demo.other : Dimensionless
theory rooted {
  param knob in [0, 3/2]
  predict demo.value = certified_root(x in range(0, 1), x - knob)
  predict demo.other = interp_linear(grid, "x", "y", 2)
}
compare selected : observed ~ rooted
  accept chi2 <= 1
  by consistency_graph
"#
        ),
        &MemoryStore::default(),
    );
    class(&report, "selected", "compared");
}

#[test]
fn structured_operands_keep_definite_domain_failures() {
    let undecided = r#"interp_linear(grid, "x", "y", x)"#;
    let report = checked(
        &format!(
            r#"{UNIT_GRID}
table invalid_first(x, y)
  | lo => 0, [0][1]
  | hi => 1, sqrt(2)
table invalid_last(x, y)
  | lo => 0, sqrt(2)
  | hi => 1, [0][1]
claim first_cell : interp_linear(invalid_first, "x", "y", 0) == 0
  by interval_enclosure
claim last_cell : interp_linear(invalid_last, "x", "y", 0) == 0
  by interval_enclosure
claim negative_bound : forall x in [-1, 1], interp_linear(grid, "x", "y", x, -1) == 0
  by interval_enclosure
claim invalid_bound : forall x in [-1, 1], interp_linear(grid, "x", "y", {undecided}, [0][1]) == 0
  by interval_enclosure
claim invalid_query : forall x in [-1, 1], interp_linear(grid, "x", "y", [0][1], {undecided}) == 0
  by interval_enclosure
claim invalid_residual : certified_root(t in range(0, 1), t - 1/2 + [0][1]) == 1/2
  by interval_enclosure
claim partial_residual : certified_root(t in range(0, 1), sqrt(t - 1/2) - 1/2) == 3/4
  by interval_enclosure
claim singular_slope_residual : certified_root(t in range(0, 1), sqrt(t) - 1/2) == 1/4
  by interval_enclosure
claim invalid_upper : forall x in [-1, 1], certified_root(t in range({undecided}, [0][1]), t - 1/2) == 1/2
  by interval_enclosure
claim invalid_lower : forall x in [-1, 1], certified_root(t in range([0][1], {undecided}), t - 1/2) == 1/2
  by interval_enclosure
"#
        ),
        &MemoryStore::default(),
    );
    for id in [
        "first_cell",
        "last_cell",
        "negative_bound",
        "invalid_bound",
        "invalid_query",
        "invalid_residual",
        "partial_residual",
        "invalid_upper",
        "invalid_lower",
    ] {
        violation(&report, id);
    }
    class(&report, "singular_slope_residual", "unresolved");
}

#[test]
fn comparison_calculus_limits_preserve_domain_failures() {
    for fold in ["certified_root", "integral"] {
        let undecided =
            r#"interp_linear(grid, "x", "y", knob + interp_monotone(grid, "x", "y", 1/2) - 1/2)"#;
        for (lo, hi) in [(undecided, "[0][1]"), ("[0][1]", undecided)] {
            let report = checked(
                &format!(
                    r#"{UNIT_GRID}{SCALAR_OBSERVATION}
theory model {{
  param knob in [-1, 1]
  predict demo.value = {fold}(t in range({lo}, {hi}), t - 1/2)
}}
compare point : observed ~ model
  at knob = 0
  accept chi2 <= 1
  by gaussian_ldlt
compare graph : observed ~ model
  accept chi2 <= 1
  by consistency_graph
"#
                ),
                &MemoryStore::default(),
            );
            for id in ["point", "graph"] {
                violation(&report, id);
                assert!(
                    !report.findings[id]
                        .measures
                        .contains_key("search.exhausted_cap")
                );
            }
        }
    }
}

#[test]
fn inline_table_cells_keep_inherited_parameters_effective_in_audit() {
    let mut modules = plumb::syntax::resolve::std_modules();
    modules.insert(
        "std.referee".into(),
        SourceFile::with_id(
            FileId(10_000),
            "referee.plumb",
            format!(
                r#"{SCALAR_OBSERVATION}
theory baseline {{
  param knob in [0, 4]
  def level = knob
}}
table grid(x, y)
  | lo => 0, baseline.level
  | hi => 1, baseline.level + 1
scope frozen {{
  check agreement : observed accept chi2 <= 1
}}
"#
            ),
        ),
    );
    let candidate = r#"import std.referee
theory calibrated extends baseline {
  predict demo.value = interp_linear(grid, "x", "y", 0)
}
"#;
    let store = MemoryStore::default();
    for ordinate in ["baseline.level", "baseline.knob", "calibration.level"] {
        let mut modules = modules.clone();
        let module = modules.get_mut("std.referee").unwrap();
        let text = module.text.replace("baseline.level", ordinate);
        *module = SourceFile::with_id(
            FileId(10_000),
            "referee.plumb",
            format!("{text}\ntheory calibration {{\n  def level = baseline.knob\n}}\n"),
        );
        let point_source = format!(
            r#"{candidate}
compare point : observed ~ calibrated
  at knob = 4
  accept chi2 <= 1
  by gaussian_ldlt
"#
        );
        let point_report = check_with_modules(
            &[SourceFile::new("point.plumb", point_source)],
            &modules,
            &store,
        );
        assert!(
            point_report.diagnostics.is_empty(),
            "{:?}",
            point_report.diagnostics
        );
        class(&point_report, "point", "conflict");
        assert_eq!(point_report.findings["point"].measures["chi2"], "16");

        let sources = [SourceFile::new("candidate.plumb", candidate)];
        for (knob, measure, chi2, status) in [
            ("0", "chi2.hi", "0", AuditStatus::Consistent),
            ("4", "chi2_min", "16", AuditStatus::Contradicted),
        ] {
            let fixed = [("knob".to_owned(), knob.to_owned())].into();
            let report = audit_with_modules_and_fixed(
                &sources,
                &modules,
                &store,
                "calibrated",
                "frozen",
                None,
                Some(&fixed),
            );
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            let summary = report.audit_summary.unwrap();
            assert_eq!(summary.complexity.free_parameters, 1, "{summary:?}");
            assert!(summary.unused_parameters.is_empty(), "{summary:?}");
            assert_eq!(summary.status, status, "{summary:?}");
            let finding = &report.findings["frozen::agreement"];
            assert_eq!(
                finding
                    .measures
                    .get(measure)
                    .or_else(|| finding.measures.get("chi2"))
                    .map(|v| match v {
                        plumb::domain::Measure::Text(s) => s.as_str(),
                        plumb::domain::Measure::Interval(bound) => bound.lo.as_str(),
                    }),
                Some(chi2),
                "{finding:?}"
            );
        }
    }
}

#[test]
fn unrelated_grid_parameters_do_not_capture_candidate_bindings() {
    for (ordinate, level) in [
        ("calibration.knob", "knob"),
        ("calibration.level", "knob"),
        ("calibration.level", "deriv(knob, knob^2)"),
    ] {
        let report = checked(
            &format!(
                r#"{SCALAR_OBSERVATION}
theory calibration {{
  param knob in [100, 101]
  def level = {level}
}}
table grid(x, y)
  | lo => 0, {ordinate}
  | hi => 1, {ordinate} + 1
theory model {{
  param knob in [0, 1]
  def level = knob
  predict demo.value = interp_linear(grid, "x", "y", 0)
}}
claim proof : model.knob + interp_linear(grid, "x", "y", 0) == 0
  at knob = 0
  by exact_symbolic
claim control : model.level == 0
  at knob = 0
  by exact_symbolic
compare point : observed ~ model
  at knob = 0
  accept chi2 <= 0
  by gaussian_ldlt
compare graph : observed ~ model
  at knob = 0
  accept chi2 <= 0
  by consistency_graph
"#
            ),
            &MemoryStore::default(),
        );
        class(&report, "proof", "unresolved");
        class(&report, "control", "conditional_result");
        for id in ["point", "graph"] {
            assert!(
                matches!(
                    report.findings[id].disposition.class_key(),
                    "blocked" | "unresolved" | "unassessed"
                ),
                "{:?}",
                report.findings[id]
            );
        }
    }
}

#[test]
fn replacing_an_inherited_parameter_removes_its_point_binding() {
    let report = checked(
        &format!(
            r#"{SCALAR_OBSERVATION}
theory baseline {{
  param knob in [0, 4]
}}
theory model extends baseline {{
  override def knob = 0
  def level = baseline.knob
  predict demo.value = level
}}
claim proof : model.level == 4 at knob = 4 by exact_symbolic
compare point : observed ~ model at knob = 4 accept chi2 <= 1 by gaussian_ldlt
compare graph : observed ~ model at knob = 4 accept chi2 <= 1 by consistency_graph
"#
        ),
        &MemoryStore::default(),
    );
    for id in ["proof", "point", "graph"] {
        let finding = &report.findings[id];
        assert!(
            matches!(
                finding.disposition.class_key(),
                "blocked" | "unresolved" | "unassessed"
            ),
            "{finding:?}"
        );
    }
}

#[test]
fn claims_cannot_certify_or_refute_a_point_the_theory_no_longer_accepts() {
    for (base, parent) in [
        ("theory prior { param knob in [0,4] }", "extends prior {"),
        ("mixin prior { param knob in [0,4] }", "{ include prior"),
    ] {
        let report = checked(
            &format!(
                r#"
{base}
theory calibrated {parent} override def knob = 0 def level = knob }}
theory model extends calibrated {{}}
theory free extends calibrated {{ override param knob in [0,4] }}
claim obsolete_pass : model.level == 0 at knob = 4 by exact_symbolic
claim obsolete_fail : model.level == 4 at knob = 4 by exact_symbolic
claim fixed_pass : model.level == 0 by exact_symbolic
claim fixed_fail : model.level == 4 by exact_symbolic
claim live : free.level == 4 at knob = 4 by exact_symbolic
"#
            ),
            &MemoryStore::default(),
        );
        for id in ["obsolete_pass", "obsolete_fail"] {
            refusal(&report, id, RefusalReason::IncompatibleConditioning);
        }
        class(&report, "fixed_pass", "conditional_result");
        class(&report, "fixed_fail", "conflict");
        class(&report, "live", "conditional_result");
    }
}

#[test]
fn bare_claim_bindings_require_an_owner_and_follow_ancestor_helpers() {
    let source = r#"
theory calibration {
  param knob in [0, 4]
  def signal = knob
}
table grid(x, y)
  | lo => 0, calibration.signal
  | hi => 1, calibration.signal
def level = interp_linear(grid, "x", "y", 0)
claim no_owner : level == 0 at knob = 0 by exact_symbolic
claim shadowed : forall calibration in [0, 1], level + calibration >= 0
  at knob = 0 by interval_enclosure
theory candidate extends calibration {
  def from_grid = level
}
claim inherited : candidate.from_grid == 4 at knob = 4 by exact_symbolic
claim wrong_point : candidate.from_grid == 0 at knob = 4 by exact_symbolic
"#;
    let report = checked(source, &MemoryStore::default());
    class(&report, "no_owner", "unresolved");
    class(&report, "shadowed", "unresolved");
    class(&report, "inherited", "conditional_result");
    class(&report, "wrong_point", "conflict");
}

#[test]
fn interpolation_audit_ignores_parameters_in_unread_columns() {
    let mut modules = plumb::syntax::resolve::std_modules();
    modules.insert(
        "std.referee".into(),
        SourceFile::with_id(
            FileId(10_000),
            "referee.plumb",
            format!(
                r#"{SCALAR_OBSERVATION}
theory base {{
  param knob in [0, 1]
  param other in [0, 1]
  def signal = other
  def level = knob
}}
table grid(x, y, extra)
  | lo => 0, base.signal, base.level
  | hi => 1, base.signal + 1, base.level + 1
scope frozen {{
  check agreement : observed accept chi2 <= 1
}}
"#
            ),
        ),
    );
    let source = SourceFile::new(
        "candidate.plumb",
        r#"import std.referee
theory model extends base {
  predict demo.value = interp_linear(grid, "x", "y", 0)
}
"#,
    );
    let fixed = [("other".to_owned(), "0".to_owned())].into();
    let report = audit_with_modules_and_fixed(
        &[source],
        &modules,
        &MemoryStore::default(),
        "model",
        "frozen",
        None,
        Some(&fixed),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.unused_parameters, ["knob"], "{summary:?}");
    assert_eq!(summary.status, AuditStatus::Unaffected, "{summary:?}");
}

#[test]
fn interpolation_and_indexing_preserve_definite_domain_errors() {
    for cell in ["sqrt(2)", r#"interp_monotone(grid, "x", "y", 1/2)"#] {
        for expr in [
            r#"interp_linear(uncertain_grid, "x", "y", 2)"#,
            r#"interp_linear(duplicate_grid, "x", "y", 0)"#,
            r#"interp_linear(foreign_grid, "x", "y", [0][1])"#,
            r#"interp_linear(foreign_grid, "x", "y", 0, -1)"#,
            r#"sum(r in unresolved_first, r["e"])"#,
            r#"sum(r in invalid_first, r["e"])"#,
            "values[1/2]",
            "values[u/4 + 1/4]",
            "values[-1]",
            "values[2]",
            "(2 * values)[2]",
            "(values * 2)[2]",
            "(values + values)[2]",
            "(values - values)[2]",
            "(-values)[2]",
            "(values / 2)[2]",
            "matvec([[1, 0], [0, 1]], values)[2]",
            "pair(undecided)[2]",
            "(2 * transpose([values, values, values]))[2][0]",
            "transpose(([values, values, values] + [values, values, values]) / 2)[0][3]",
            "matvec(transpose([values, values, values]), [0, 0, 0])[2]",
            "values[5]",
            "values[2 + u]",
            "values[u/4 + 5]",
            "(let alias = values in alias)[2]",
            "transpose([[undecided, 0]])[2][0]",
            r#"sum(r in unresolved_cell, [0][1] + r["e"])"#,
            r#"interp_linear(duplicate_with_unknown, "x", "y", 0)"#,
            r#"interp_linear(reversed_before_unknown, "x", "y", 0)"#,
            r#"interp_monotone(reversed_after_unknown, "x", "y", 0)"#,
            r#"interp_linear(unknown_interior, "x", "y", 3)"#,
            r#"interp_monotone(nonmonotone_with_unknown, "x", "y", 0)"#,
            r#"interp_linear(uncertain_grid, "x", "y", [0][1])"#,
            r#"interp_linear(uncertain_grid, "x", "y", 0, [0][1])"#,
            r#"interp_linear(uncertain_grid, "x", "y", 0, -1)"#,
            r#"interp_linear(grid, "x", "y", undecided, -1)"#,
            r#"interp_linear(grid, "x", "y", 2, undecided)"#,
            "[1, 2][u/4 + 1/4]",
        ] {
            let report = checked(
                &format!(
                    r#"{UNIT_GRID}{SCALAR_OBSERVATION}
table uncertain_grid(x, y)
  | lo => 0, {cell}
  | hi => 1, 1
table duplicate_grid(x, y)
  | lo => 0, {cell}
  | hi => 0, 1
theory calibration {{
  param knob in [100, 101]
  def level = knob
}}
table foreign_grid(x, y)
  | lo => 0, calibration.level
  | hi => 1, 1
table duplicate_with_unknown(x, y)
  | a => 0, 0
  | b => 0, 1
  | c => sqrt(2), 2
table reversed_before_unknown(x, y)
  | a => 0, 0
  | b => 2, 1
  | c => 1, 2
  | d => undecided, 3
table reversed_after_unknown(x, y)
  | a => undecided, 0
  | b => 0, 1
  | c => 2, 2
  | d => 1, 3
table unknown_interior(x, y)
  | a => 0, 0
  | b => undecided, 1
  | c => 2, 2
table nonmonotone_with_unknown(x, y)
  | a => 0, 0
  | b => 1, 2
  | c => 2, 1
  | d => 3, {cell}
table unresolved_cell(e)
  | only => undecided
table unresolved_first(e)
  | lo => undecided
  | hi => [0][1]
table invalid_first(e)
  | lo => [0][1]
  | hi => undecided
def values = [undecided, 0]
def pair(x : Dimensionless) = [x, 0]
def u = interp_monotone(grid, "x", "y", 1/2)
def undecided = interp_linear(grid, "x", "y", u - 1/2)
claim proof : {expr} == 0
  by interval_enclosure
theory model {{
  predict demo.value = {expr}
}}
compare point : observed ~ model
  accept chi2 <= 1
  by gaussian_ldlt
compare graph : observed ~ model
  accept chi2 <= 1
  by consistency_graph
"#
                ),
                &MemoryStore::default(),
            );
            for id in ["proof", "point", "graph"] {
                violation(&report, id);
            }
        }
    }
    let report = checked(
        "claim proof : forall u in [0, 1], [1, 2][u/4 + 1/4] == 0\n  by interval_enclosure\n",
        &MemoryStore::default(),
    );
    violation(&report, "proof");
}

#[test]
fn claim_integral_limits_preserve_definite_domain_errors() {
    let bounded_query =
        r#"interp_linear(grid, "x", "y", interp_monotone(grid, "x", "y", 1/2) - 1/2)"#;
    let quantified_query = r#"interp_linear(grid, "x", "y", x)"#;
    for method in [
        "exact_rational",
        "interval_enclosure",
        "certified_quadrature",
    ] {
        let mut cases = vec![
            ("", "0", "[0][1]"),
            ("", "0", r#"interp_linear(grid, "x", "y", 5)"#),
            ("", bounded_query, "[0][1]"),
            ("", "[0][1]", bounded_query),
        ];
        if method != "certified_quadrature" {
            cases.extend([
                ("forall x in [-1, 1], ", quantified_query, "[0][1]"),
                ("forall x in [-1, 1], ", "[0][1]", quantified_query),
            ]);
        }
        for (quantifier, lo, hi) in cases {
            let report = checked(
                &format!(
                    "{UNIT_GRID}claim proof : {quantifier}integral(t in range({lo}, {hi}), t) == 0\n  by {method}\n"
                ),
                &MemoryStore::default(),
            );
            violation(&report, "proof");
        }
    }
}

#[test]
fn quantified_interpolation_keeps_theory_parameters_qualified() {
    for variable in ["knob", "query"] {
        let report = checked(
            &format!(
                r#"theory calibration {{
  param knob in [100, 101]
}}
table samples(x, y)
  | lo => 0, calibration.knob
  | hi => 1, calibration.knob
claim proof : exists {variable} in [0, 1], interp_linear(samples, "x", "y", {variable}) == 0
  witness {variable} = 0
  by exact_witness
"#
            ),
            &MemoryStore::default(),
        );
        class(&report, "proof", "unresolved");
    }
}

#[test]
fn qualified_derivative_coordinates_match_in_both_comparisons() {
    for (parameter, value) in [
        ("knob^2", "knob^2"),
        ("baseline.knob^2", "knob^2"),
        ("baseline.slopes[0]", "knob^2"),
        ("relay.slopes[0]", "knob^2"),
    ] {
        let derived = format!(
            r#"theory derived_model extends baseline {{
  override predict demo.value = deriv(knob, {parameter}) / 2
}}"#
        );
        for model in ["baseline", "derived_model", "inherited_grid"] {
            let report = checked(
                &format!(
                    r#"{SCALAR_OBSERVATION}
theory baseline {{
  param knob in [0, 4]
  def slopes = [{value}, 0]
  def level = deriv(knob, {parameter}) / 2
  predict demo.value = interp_linear(samples, "x", "y", 0)
}}
def forwarded_slopes = baseline.slopes
theory relay {{
  def slopes = forwarded_slopes
}}
{derived}
theory inherited_grid extends baseline {{}}
table samples(x, y)
  | lo => 0, baseline.level
  | hi => 1, baseline.level
compare point : observed ~ {model}
  at knob = 4
  accept chi2 <= 1
  by gaussian_ldlt
compare graph : observed ~ {model}
  at knob = 4
  accept chi2 <= 1
  by consistency_graph
"#
                ),
                &MemoryStore::default(),
            );
            for id in ["point", "graph"] {
                class(&report, id, "conflict");
                let finding = &report.findings[id];
                assert_eq!(
                    finding
                        .measures
                        .get("chi2")
                        .or_else(|| finding.measures.get("chi2_min"))
                        .map(|v| match v {
                            plumb::domain::Measure::Text(s) => s.as_str(),
                            plumb::domain::Measure::Interval(bound) => bound.lo.as_str(),
                        }),
                    Some("16"),
                    "{finding:?}",
                );
            }
        }
    }
}

#[test]
fn qualified_ancestor_array_reads_keep_audit_parameters_effective() {
    let mut modules = plumb::syntax::resolve::std_modules();
    modules.insert(
        "std.referee".into(),
        SourceFile::with_id(
            FileId(10_000),
            "referee.plumb",
            format!(
                r#"{SCALAR_OBSERVATION}
theory baseline {{
  param knob in [0, 4]
  def slopes = [knob, 0]
}}
scope frozen {{
  check agreement : observed accept chi2 <= 1
}}
"#
            ),
        ),
    );
    let sources = [SourceFile::new(
        "candidate.plumb",
        r#"import std.referee
theory calibrated extends baseline {
  predict demo.value = baseline.slopes[0]
}
"#,
    )];
    let report = audit_with_modules_and_fixed(
        &sources,
        &modules,
        &MemoryStore::default(),
        "calibrated",
        "frozen",
        None,
        None,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Consistent, "{summary:?}");
    assert!(summary.unused_parameters.is_empty(), "{summary:?}");
}
