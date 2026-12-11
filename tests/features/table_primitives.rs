use plumb::check::{MemoryStore, Report, check, check_with_modules};
use plumb::domain::Disposition;
use plumb::syntax::diag::Code;
use plumb::syntax::parser::{format, parse};
use plumb::syntax::span::SourceFile;
use serde_json::json;
use sha2::{Digest, Sha256};

const INPUTS: &str = r#"
role trace.sample: m
artifact ax: Axes from "samples.axes.json"
artifact readings: Table[Dimensionless, Dimensionless, cm] from "samples.json" axes ax
artifact csv_readings: CSV[Dimensionless, Dimensionless, cm] from "samples.csv" axes ax layout table

table events(host, bin)
  | first => 7, 1
  | second => 7, 2
table samples(H, B)
  | origin => 0, 2
  | middle => 1, 4
  | end => 3, 8
"#;

fn input_store() -> MemoryStore {
    let mut store = MemoryStore::default();
    let mut pin = |path: &str, bytes: Vec<u8>| {
        let hash = format!("{:x}", Sha256::digest(&bytes));
        store.insert_path(path, &hash, bytes);
        hash
    };
    let items = ["a", "b", "c"].map(|id| {
        json!({
            "id": id, "role": "trace.sample", "unit": "m", "coordinate": "z=0"
        })
    });
    let axis_sha = pin(
        "samples.axes.json",
        json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "samples",
            "items": items
        })
        .to_string()
        .into_bytes(),
    );
    pin(
        "samples.json",
        json!({
            "schema_version": "plumb.table/v1",
            "id": "readings",
            "axis_manifest_sha256": axis_sha,
            "columns": ["host", "bin", "distance"],
            "rows": [
                {"label": "a", "values": {"host": "7", "bin": "1", "distance": "200"}},
                {"label": "b", "values": {"host": "7", "bin": "2", "distance": "300"}},
                {"label": "c", "values": {"host": "9", "bin": "1", "distance": "600"}}
            ]
        })
        .to_string()
        .into_bytes(),
    );
    pin(
        "samples.csv",
        b"host,bin,distance\n7,1,200\n7,2,300\n9,1,600\n".to_vec(),
    );
    store
}

fn source(body: &str) -> SourceFile {
    SourceFile::new("table_primitives.plumb", format!("{INPUTS}\n{body}"))
}

fn checked(source: SourceFile) -> Report {
    let report = check(&[source], &input_store());
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    for (name, passed) in &report.expectations {
        assert!(*passed, "{name}: {:#?}", report.findings.get(name));
    }
    report
}

const PASS: &str = r#"
def lookup(where: Dimensionless) = where * 2
def keyed(host: Dimensionless, bin: Dimensionless): m =
  lookup(r in readings where r["host"] == host and r["bin"] == bin, r["distance"])
def joined: m = sum(e in events, keyed(e["host"], e["bin"]))
def artifact_join: m =
  sum(e in csv_readings, keyed(e["host"], e["bin"]))
def window =
  sum(i in range(0, len(samples) - 1),
    (samples[i + 1]["H"] - samples[i]["H"]) * (samples[i]["B"] + samples[i + 1]["B"]) / 2)
def at_index(i: Dimensionless): m = readings[i]["distance"]

claim direct: lookup(s in samples where s["H"] == 3, lookup(s["B"])) == 16
  expect conditional_result
  by exact_rational
claim csv_key: lookup(r in csv_readings where r["host"] == 7 and r["bin"] == 2, r["distance"]) == 3 m
  expect conditional_result
  by interval_enclosure
claim join_ok: joined == 5 m
  expect conditional_result
  by exact_rational
claim artifact_join_ok: artifact_join == 11 m
  expect conditional_result
  by exact_rational
claim nested: lookup(e in events where e["bin"] == 2,
  lookup(r in readings where r["host"] == e["host"] and r["bin"] == e["bin"], r["distance"])) == 3 m
  expect conditional_result
  by exact_rational
claim counts: len(samples) == len(readings) == len(csv_readings) == 3
  expect conditional_result
  by exact_rational
claim order: csv_readings[len(csv_readings) - 1]["distance"] == at_index(2) == 6 m
  expect conditional_result
  by exact_rational
claim integral_sum: window == 15
  expect conditional_result
  by exact_rational
claim ranges: sum(i in range(3, 3), 1 / 0) + prod(i in range(-2, 1), 3 + i) == 6
  expect conditional_result
  by exact_rational
claim selected_only: lookup(s in samples where s["H"] == 3, 1 / s["H"]) == 1 / 3
  expect conditional_result
  by exact_rational
claim in_a_box: forall k in [0, 1/2], lookup(s in samples where s["H"] > 2 + k, s["B"]) == 8
  expect conditional_result
  by interval_enclosure
claim dynamic_range: forall n in [3, 3], sum(i in range(0, n), samples[i]["B"]) == 14
  expect conditional_result
  by interval_enclosure
claim symbolic: forall x in [1, 2], deriv(x, keyed(7, 1) * x^2) == 4 m * x
  expect conditional_result
  by exact_symbolic
claim wrong: at_index(1) == 2 m
  expect conflict exact_witness
  by exact_rational

measurement near: trace.sample = 4 +- 0.1 m
measurement far: trace.sample = 6 +- 0.1 m
theory fitted {
  param key in [0, 10]
  def get(i: Dimensionless): m = at_index(i)
  predict trace.sample = keyed(7, key) + get(key - 1)
}
compare observed_ok: near ~ fitted at key = 1 accept chi2 <= 1
  expect compared by gaussian_ldlt
compare count_binding: far ~ fitted at key = len(events) accept chi2 <= 1
  expect compared by gaussian_ldlt
compare observed_bad: far ~ fitted at key = 1 accept chi2 <= 1
  expect conflict by gaussian_ldlt
compare graph_ok: far ~ fitted at key = 2 accept chi2 <= 1
  expect compared by consistency_graph
compare graph_bad: near ~ fitted at key = 2 accept chi2 <= 1
  expect conflict by consistency_graph
"#;

#[test]
fn table_primitives_pass_conflict_and_round_trip() {
    let file = source(PASS);
    let report = checked(file.clone());
    let formatted = format(&parse(&file).module, &file);
    let file = SourceFile::new("table_primitives.plumb", formatted.clone());
    assert_eq!(format(&parse(&file).module, &file), formatted);
    let after = checked(file);
    assert_eq!(report.ir_sha256, after.ir_sha256);
    assert_eq!(report.findings, after.findings);
}

#[test]
fn table_and_array_selectors_compose() {
    checked(source(
        r#"
def matrix = [[1,2], [3,4]]
def picked = samples[matrix[0][0]]["B"]
def vector = [picked, lookup(r in samples where r["H"] == 3, r["B"])]
claim dimensions: len(samples) + len(readings) == len(vector) + len(matrix) + 2
  expect conditional_result by exact_rational
claim selected: vector[len(matrix) - 1] == 8 expect conditional_result by exact_rational
claim bad_row: samples[len(matrix) + 1]["B"] == 0 expect blocked domain_violation by exact_rational
claim undecided_row: forall k in [0, 1], (if k == 0 then samples[-1]["B"] else 2) == 2
  expect unresolved by interval_enclosure
claim mixed_domain: forall k in [0, 1], vector[k] == samples[-1]["B"]
  expect blocked domain_violation by interval_enclosure
claim rejected_accept: 1 == 1
  accept 0 == 1
  accept vector[0] == samples[-1]["B"]
  expect blocked domain_violation by exact_rational
role mixed.signal: Dimensionless
measurement mixed_obs: mixed.signal = 8 +- 0.1
theory mixed_model { predict mixed.signal = vector[len(matrix)-1] }
compare mixed_graph: mixed_obs ~ mixed_model accept chi2 <= 1 expect compared by consistency_graph
"#,
    ));
}

#[test]
fn selective_import_keeps_table_key_body_and_index_dependencies() {
    let mut library = plumb::syntax::resolve::std_modules();
    library.insert(
        "samples_lib".into(),
        source(
            r#"
def target = 7
def offset = 1 m
def last = len(readings) - 1
def item: m = lookup(r in readings where r["host"] == target and r["bin"] == 2,
  r["distance"] + offset) + readings[last]["distance"]
"#,
        ),
    );
    let report = check_with_modules(
        &[SourceFile::new(
            "entry.plumb",
            "import samples_lib (item)\nclaim c: item == 10 m by exact_rational",
        )],
        &library,
        &input_store(),
    );
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    assert_eq!(
        report.findings["c"].disposition.class_key(),
        "conditional_result"
    );
}

#[test]
fn static_refusals_check_columns_predicates_indices_and_units() {
    for (expression, message) in [
        (
            r#"lookup(r in readings where r["host"] == 7, r["missing"])"#,
            "has no column",
        ),
        (
            r#"lookup(r in readings where r["missing"] == 7, r["distance"])"#,
            "has no column",
        ),
        (r#"samples[1]["missing"]"#, "has no column"),
        (r#"readings[1]["missing"]"#, "has no column"),
        (
            r#"readings[1 m]["distance"]"#,
            "row index must be a dimensionless scalar",
        ),
        (
            r#"lookup(r in readings where r["host"], r["distance"])"#,
            "boolean predicate",
        ),
        (
            r#"lookup(r in readings where r["distance"] == 7, r["host"])"#,
            "comparison requires matching dimensions",
        ),
        (
            r#"sum(i in range(0, 1 m), i)"#,
            "range upper bound must be a dimensionless scalar",
        ),
        ("len(1)", "expected an inline table"),
    ] {
        let report = check(
            &[source(&format!(
                "claim c: {expression} == 1 by exact_rational"
            ))],
            &input_store(),
        );
        assert!(report.findings.is_empty(), "{expression}: {report:#?}");
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.message.contains(message)),
            "{expression}: {:#?}",
            report.diagnostics
        );
    }
}

#[test]
fn table_quantifier_rows_keep_their_column_dimensions() {
    let keys = r#"
table keys(i, v)
  | first => 0, 2
  | second => 1, 4
"#;
    for quantifier in ["forall", "exists"] {
        let report = check(
            &[source(&format!(
                r#"{keys}
claim c: {quantifier} r in keys, lookup(s in keys where s["v"] * 1 m == r["v"], 1) == 1
  by exact_enumeration
"#
            ))],
            &input_store(),
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::DimensionMismatch
                    && d.message
                        .contains("comparison requires matching dimensions")),
            "{quantifier}: {:#?}",
            report.diagnostics
        );
    }
    checked(source(&format!(
        r#"{keys}
claim from_index: forall r in keys, samples[r["i"]]["B"] == r["v"]
  expect conditional_result by exact_enumeration
"#
    )));
}

#[test]
fn local_values_cannot_shadow_global_function_calls() {
    let global = "def fetch(i: Dimensionless) = i + 2";
    for body in [
        "claim probe: integral(fetch in range(0, 1), fetch(0)) == 2 by interval_enclosure",
        "claim probe: (let fetch = 1 in fetch(0)) == 2 by exact_rational",
        "claim probe: sum(fetch in range(0, 1), fetch(0)) == 2 by exact_rational",
        "claim probe: prod(fetch in range(0, 1), fetch(0)) == 2 by exact_rational",
        "claim probe: sum(fetch in samples, fetch(0)) == 6 by exact_rational",
        r#"claim probe: lookup(fetch in readings where fetch["host"] == 9, fetch(0)) == 2 by exact_rational"#,
        "claim probe: forall fetch in [0, 1], fetch(0) == 2 by interval_enclosure",
        "claim probe: exists fetch in [0, 1], fetch(0) == 2 by interval_enclosure",
        "def invalid(fetch: Dimensionless) = fetch(0)",
    ] {
        let report = check(&[source(&format!("{global}\n{body}"))], &input_store());
        assert!(report.findings.is_empty(), "{body}: {report:#?}");
        assert!(
            report.diagnostics.iter().any(|d| {
                d.code == Code::UnresolvedName
                    && d.message == "could not resolve `fetch` as a callable name"
            }),
            "{body}: {:#?}",
            report.diagnostics
        );
    }
    checked(source(&format!(
        "{global}\n\
         def apply(fetch: Function[Dimensionless, Dimensionless]): Dimensionless = fetch(0)\n\
         claim ordinary_call: sum(i in range(0, 1), fetch(i)) == 2\n\
         expect conditional_result by exact_rational"
    )));
}

#[test]
fn an_unconstrained_function_argument_shadows_a_global_definition() {
    for global in ["", "def fetch(x: Dimensionless) = x + 8"] {
        checked(source(&format!(
            r#"
{global}
def apply(fetch: Function[Dimensionless, Dimensionless]): Dimensionless =
  sum(i in range(0, 1), fetch(i))
theory alternative {{
  param op: Function[Dimensionless, Dimensionless]
  def applied = apply(op)
}}
claim probe: alternative.applied == 8
  expect unresolved by exact_rational
"#
        )));
    }
}

#[test]
fn unread_fold_columns_do_not_require_discrete_domain_checks() {
    for op in ["sum", "prod"] {
        for unused in ["0", r#"aux[0]["val"]"#] {
            checked(source(&format!(
                r#"
role signal: Dimensionless
table aux(val)
  | first => 42
table cells(plain, other)
  | first => 1, {unused}
measurement observed: signal = 2 +- 0.1
theory model {{
  param k in [0, 1]
  predict signal = k / k + {op}(r in cells, r["plain"])
}}
compare probe: observed ~ model witness k = 1 accept chi2 <= 1
  expect compared by consistency_graph
"#
            )));
        }
    }
}

#[test]
fn claims_spend_the_expansion_budget_only_on_requested_columns() {
    checked(source(
        r#"
table cells(plain, other)
  | first => 2, sum(i in range(0, 1024), sum(j in range(0, 1024), i + j))
claim folded: sum(r in cells, r["plain"]) == 2
  expect conditional_result by exact_rational
claim selected: lookup(r in cells where r["plain"] == 2, r["plain"]) == 2
  expect conditional_result by exact_rational
"#,
    ));
}

#[test]
fn claim_lookup_and_fold_skip_expensive_untaken_arms() {
    checked(source(
        r#"
table cells(plain, heavy)
  | first => 2, sum(i in range(0, 1024), sum(j in range(0, 1024), i + j))
claim selected: lookup(r in cells where r["plain"] == 2,
  if r["plain"] == 2 then r["plain"] else r["heavy"]) == 2
  expect conditional_result by exact_rational
claim folded: sum(r in cells, if r["plain"] == 2 then r["plain"] else r["heavy"]) == 2
  expect conditional_result by exact_rational
claim otherwise: sum(r in cells, if r["plain"] != 2 then r["heavy"] else r["plain"]) == 2
  expect conditional_result by exact_rational
"#,
    ));
}

#[test]
fn quantified_guards_skip_expensive_untaken_arms() {
    for upper in [0, 1] {
        checked(source(&format!(
            r#"
table cells(plain, heavy)
  | first => 2, sum(i in range(0, 1024), sum(j in range(0, 1024), i + j))
claim selected: forall k in [0, {upper}], lookup(r in cells where r["plain"] == 2,
  if k < r["plain"] then r["plain"] else r["heavy"]) == 2
  expect conditional_result by interval_enclosure
claim folded: forall k in [0, {upper}],
  sum(r in cells, if k < r["plain"] then r["plain"] else r["heavy"]) == 2
  expect conditional_result by interval_enclosure
claim at_switch: forall k in [0, 0], deriv(k, if k <= 0 then k else 2 * k) == 1
  expect unresolved by interval_enclosure
claim independent_guard: forall k in [0, {upper}], forall x in [1, 2],
  sum(r in cells, deriv(x, if k < r["plain"] then x else r["heavy"])) == 1
  expect conditional_result by interval_enclosure
"#
        )));
    }
}

#[test]
fn relation_arguments_must_be_defined_even_when_unused() {
    for invalid in [
        "1 / 0",
        "sqrt(-1)",
        r#"samples[1 / 0]["B"]"#,
        r#"samples[-1]["B"]"#,
        "discard(sqrt(-1))",
    ] {
        checked(source(&format!(
            r#"
theory model {{
  param k in [0, 10]
}}
condition equals_one(x: Dimensionless) = 1 == 1
def discard(x: Dimensionless) = 1
claim defined_arguments: model(k = samples[0]["B"]) supports equals_one(sqrt(2))
  expect conditional_result by exact_symbolic
claim invalid_condition_arg: model supports equals_one({invalid})
  expect blocked domain_violation by exact_symbolic
claim invalid_theory_arg: model(k = {invalid}) supports equals_one(1)
  expect blocked domain_violation by exact_symbolic
"#,
        )));
    }
}

#[test]
fn comparisons_differentiate_with_row_columns_as_local_values() {
    for method in ["gaussian_ldlt", "consistency_graph"] {
        let report = checked(source(&format!(
            r#"
role signal: Dimensionless
table cells(key, v)
  | first => 1, 3
measurement observed: signal = 3 +- 0.1
theory selected {{
  param k in [0, 2]
  predict signal = lookup(r in cells where r["key"] == 1, deriv(k, r["v"] * k))
}}
theory folded {{
  param k in [0, 2]
  predict signal = sum(r in cells, deriv(k, r["v"] * k))
}}
compare lookup_check: observed ~ selected at k = 1 accept chi2 <= 0
  expect compared by {method}
compare fold_check: observed ~ folded at k = 1 accept chi2 <= 0
  expect compared by {method}
"#
        )));
        for name in ["lookup_check", "fold_check"] {
            assert_eq!(report.findings[name].measures["chi2"], "0");
        }
    }
}

#[test]
fn comparison_derivatives_expand_parameter_dependent_inline_row_cells() {
    for method in ["gaussian_ldlt", "consistency_graph"] {
        let report = checked(source(&format!(
            r#"
role signal.selected: Dimensionless
role signal.folded: Dimensionless
role signal.constant: Dimensionless
table cells(key, v)
  | first => 1, model.scale
measurement lookup_expected: signal.selected = 4 +- 0.1
measurement lookup_conflict: signal.selected = 2 +- 0.1
measurement fold_expected: signal.folded = 4 +- 0.1
measurement fold_conflict: signal.folded = 2 +- 0.1
measurement pinned_zero: signal.constant = 0 +- 0.1
theory model {{
  param k in [0, 3]
  def scale = k
  predict signal.selected = lookup(r in cells where r["key"] == 1, deriv(k, r["v"] * k))
  predict signal.folded = sum(r in cells, deriv(k, r["v"] * k))
  predict signal.constant = lookup(r in readings where r["bin"] == 2, deriv(k, r["host"]))
    + sum(r in readings, deriv(k, r["host"]))
}}
compare lookup_pass: lookup_expected ~ model at k = 2 accept chi2 <= 0
  expect compared by {method}
compare lookup_fail: lookup_conflict ~ model at k = 2 accept chi2 <= 0
  expect conflict by {method}
compare fold_pass: fold_expected ~ model at k = 2 accept chi2 <= 0
  expect compared by {method}
compare fold_fail: fold_conflict ~ model at k = 2 accept chi2 <= 0
  expect conflict by {method}
compare pinned_pass: pinned_zero ~ model at k = 2 accept chi2 <= 0
  expect compared by {method}
"#
        )));
        for (name, chi2) in [
            ("lookup_pass", "0"),
            ("lookup_fail", "400"),
            ("fold_pass", "0"),
            ("fold_fail", "400"),
            ("pinned_pass", "0"),
        ] {
            let measures = &report.findings[name].measures;
            let score = measures.get("chi2").or_else(|| measures.get("chi2_min"));
            assert_eq!(
                score.map(|v| match v {
                    plumb::domain::Measure::Text(s) => s.as_str(),
                    plumb::domain::Measure::Interval(bound) => bound.lo.as_str(),
                }),
                Some(chi2),
                "{method}: {name}: {measures:#?}"
            );
        }
    }
}

#[test]
fn row_cells_in_untaken_branches_do_not_refuse_comparisons() {
    for operation in [
        r#"lookup(r in cells where r["plain"] >= 0,"#,
        "sum(r in cells,",
    ] {
        for method in ["gaussian_ldlt", "consistency_graph"] {
            for (plain, claim_verdict, compare_verdict) in [
                (1, "conditional_result", "compared"),
                (0, "blocked domain_violation", "blocked domain_violation"),
            ] {
                checked(source(&format!(
                    r#"
role signal: Dimensionless
table cells(plain, other)
  | first => {plain}, samples[-1]["B"]
def predict_value = {operation} if r["plain"] == 1 then 1 else r["other"])
claim check_value: predict_value == 1
  expect {claim_verdict} by exact_rational
measurement observed: signal = 1 +- 0.1
theory model {{
  predict signal = predict_value
}}
compare observed_check: observed ~ model accept chi2 <= 1
  expect {compare_verdict} by {method}
"#
                )));
            }
        }
    }
}

#[test]
fn runtime_refusals_are_explicit_and_intervals_remain_unresolved() {
    let report = checked(source(
        r#"
claim none: lookup(r in readings where r["host"] == 0, r["distance"]) == 0 m
  expect blocked domain_violation by exact_rational
claim duplicate_key: lookup(r in readings where r["host"] == 7, r["distance"]) == 0 m
  expect blocked domain_violation by interval_enclosure
claim negative: samples[-1]["B"] == 0 expect blocked domain_violation by exact_rational
claim beyond: samples[len(samples)]["B"] == 0 expect blocked domain_violation by exact_rational
claim fraction: samples[1/2]["B"] == 0 expect blocked domain_violation by interval_enclosure
claim backwards: sum(i in range(2, 1), i) == 0 expect blocked domain_violation by exact_rational
claim huge: sum(i in range(0, 100000000000000000000), i) == 0 expect blocked domain_violation by exact_rational
claim half: sum(i in range(0, 1/2), i) == 0 expect blocked domain_violation by exact_rational
claim infinite: sum(i in range(0, inf), i) == 0 expect blocked domain_violation by exact_rational
claim unsure_key: forall k in [0, 1], lookup(r in samples where r["H"] == k, r["B"]) >= 0
  expect unresolved by interval_enclosure
claim unsure_index: forall i in [0, 1], samples[i]["B"] >= 0
  expect unresolved by interval_enclosure
claim uncertain_range: forall n in [1, 2], sum(i in range(0, n), i) >= 0
  expect unresolved by interval_enclosure
claim unselected: (if 1 == 1 then 1 else samples[-1]["B"]) == 1
  expect conditional_result by exact_rational
claim one_plus_indeterminate: forall k in [0, 1/2],
  lookup(r in samples where r["H"] == 3 or r["H"] == k, r["B"]) >= 0
  expect unresolved by interval_enclosure

measurement sample: trace.sample = 2 +- 0.1 m
theory keyed {
  param k in [6, 10]
  predict trace.sample = lookup(r in readings where r["host"] == k and r["bin"] == 1, r["distance"])
}
theory indexed {
  param k in [-1, 3]
  predict trace.sample = readings[k]["distance"]
}
condition invalid_threshold(x: m) = 2 * x + readings[-1]["distance"] <= 1 m
compare bound: sample ~ invalid_threshold() accept excess <= 1
  expect blocked domain_violation by gaussian_bound
compare bad_binding: sample ~ indexed at k = events[-1]["bin"] accept chi2 <= 1
  expect blocked domain_violation by gaussian_ldlt
compare no_match: sample ~ keyed at k = 6 accept chi2 <= 1
  expect blocked domain_violation by gaussian_ldlt
compare bad_index: sample ~ indexed at k = -1 accept chi2 <= 1
  expect blocked domain_violation by consistency_graph
compare ambiguous_key: sample ~ keyed at k in [7, 8] accept chi2 <= 1
  expect unresolved by consistency_graph
compare ambiguous_index: sample ~ indexed at k in [0, 1] accept chi2 <= 1
  expect unresolved by consistency_graph
"#,
    ));
    for (name, wanted) in [
        (
            "none",
            "lookup in table `readings` matched 0 rows (expected 1)",
        ),
        (
            "duplicate_key",
            "lookup in table `readings` matched 2 rows (expected 1)",
        ),
    ] {
        let Disposition::Blocked { detail, .. } = &report.findings[name].disposition else {
            panic!("{:?}", report.findings[name]);
        };
        assert_eq!(detail, wanted);
    }
}

#[test]
fn a_sample_window_does_not_need_preexpanded_neighbor_rows() {
    use std::fmt::Write;
    let mut input = String::from("table samples(x, y)\n");
    for i in 0..1024 {
        writeln!(input, "  | r{i} => {i}, {i}").unwrap();
    }
    input.push_str(
        r#"
claim trapezoids:
  sum(i in range(0, len(samples) - 1),
    (samples[i + 1]["x"] - samples[i]["x"]) * (samples[i]["y"] + samples[i + 1]["y"]) / 2)
    == 1046529 / 2
  expect conditional_result by exact_rational
"#,
    );
    checked(SourceFile::new("sample_window.plumb", input));
}

#[test]
fn lean_lowering_pins_inline_cells_and_refuses_keyed_selection() {
    use plumb::check::elaborate;
    use plumb::evaluate::lean;
    use plumb::syntax::resolve::resolve_modules;
    let lower = |value, expr| {
        let text = format!(
            "table values(v)\n  | first => {value}\nclaim c: {expr} == 3 by lean \"proof.lean\""
        );
        let file = SourceFile::new("table_lean.plumb", text);
        let parsed = parse(&file);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let (resolved, diagnostics) = resolve_modules(&[parsed.module]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let (program, diagnostics) = elaborate(resolved, &[file], &MemoryStore::default());
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        lean::lower(&program, &program.resolved.claims["c"])
    };
    let closed = r#"len(values) + values[0]["v"]"#;
    let before = lower(2, closed).unwrap();
    let after = lower(3, closed).unwrap();
    assert_ne!(
        before.dependency_closure_sha256,
        after.dependency_closure_sha256
    );
    let guarded = lower(
        3,
        r#"forall x in [0, 1], values[if 1 / x < 0 then 0 else 0]["v"]"#,
    )
    .unwrap();
    assert!(guarded.proposition.contains('≠'), "{}", guarded.proposition);
    assert_eq!(
        lower(2, r#"lookup(r in values where r["v"] == 2, r["v"])"#)
            .err()
            .unwrap(),
        "Lean does not lower keyed table lookup"
    );
}

#[test]
fn graph_quadrature_keys_include_parameters_in_nested_inline_cells() {
    use std::fmt::Write;

    for access in [
        r#"lookup(r in scales where r["key"] == 0, r["amplitude"])"#,
        r#"scales[0]["amplitude"]"#,
        r#"sum(r in scales, r["amplitude"])"#,
    ] {
        let mut program = format!(
            r#"
role signal: Dimensionless
table source_scale(amplitude)
  | r => model.scale
table scales(key, amplitude)
  | r => 0, source_scale[0]["amplitude"]
theory model {{
  param k in [1, 2]
  def scale = k
  predict signal = integral(z in range(0, 1), exp(z) * {access}) / (exp(1) - 1)
}}
"#
        );
        let names: Vec<_> = (0..65).map(|i| format!("obs_{i}")).collect();
        for name in &names {
            writeln!(program, "measurement {name}: signal = 1 +- 0.1").unwrap();
        }
        program.push_str("correlated cross_noise: obs_0, obs_1 cov 0.000001\n");
        let targets = names.join(", ");
        let compare = |name, value, verdict| {
            format!(
                "compare {name}: {targets} ~ model at k = {value} accept chi2 <= 6450\n  expect {verdict} by consistency_graph\n"
            )
        };
        let read_score = |report: &Report, name: &str| {
            let measures = &report.findings[name].measures;
            let score = measures
                .get("chi2_min")
                .or_else(|| measures.get("chi2"))
                .and_then(|v| v.as_interval())
                .unwrap_or_else(|| panic!("missing lower bound in {measures:#?}"));
            plumb::evaluate::num::q_from_str(&score.lo).unwrap()
        };
        let fail = compare("second", 2, "conflict");
        let at_two = checked(source(&format!("{program}{fail}")));
        let pass_first = checked(source(&format!(
            "{program}{}{fail}",
            compare("first", 1, "compared")
        )));
        // Independent obligations run in name order.
        let fail_first = checked(source(&format!(
            "{program}{}{}",
            compare("first", 2, "conflict"),
            compare("second", 1, "compared")
        )));
        let score = read_score(&at_two, "second");
        assert_eq!(read_score(&pass_first, "second"), score, "{access}");
        assert_eq!(read_score(&fail_first, "first"), score, "{access}");
        assert!(score > plumb::evaluate::num::q_int(6400), "{access}");
    }
}

#[test]
fn inline_cells_carry_ontology_to_measurements_and_ledgers() {
    for access in [
        r#"lookup(r in inline_values where r["key"] == 0, r["distance"])"#,
        r#"inline_values[0]["distance"]"#,
        r#"sum(r in inline_values, r["distance"])"#,
    ] {
        let program = r#"
assumption ontology.base: PhysicalOntology
theory calibration {
  assume ontology.base
  def baseline = 2
}
table base_values(distance)
  | first => calibration.baseline
table inline_values(key, distance)
  | first => 0, base_values[0]["distance"]
"#;
        let report = checked(source(&format!(
            "{program}\nclaim review: {access} == 2 expect conditional_result by exact_rational"
        )));
        assert!(
            report.findings["review"]
                .assumptions
                .contains("ontology.base"),
            "{:#?}",
            report.findings["review"].assumptions
        );
        let raw = format!(
            "{program}\nmeasurement summary: trace.sample {{ value {access} * 1 m noise gaussian(sigma = 0.1 m) }}"
        );
        let report = check(&[source(&raw)], &input_store());
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code.as_str() == "P0322"),
            "{access}: {:#?}",
            report.diagnostics
        );
    }
}

#[test]
fn table_folds_trace_only_columns_read_by_the_body() {
    let program = r#"
assumption ontology.base: PhysicalOntology
theory calibration {
  assume ontology.base
  def baseline = 2
}
table cells(plain, modeled)
  | first => 2, calibration.baseline
  | second => 3, calibration.baseline
"#;
    for (op, expected) in [("sum", 5), ("prod", 6)] {
        let report = checked(source(&format!(
            r#"
{program}
measurement summary: trace.sample {{
  value {op}(cc in cells, cc["plain"]) * 1 m
  noise gaussian(sigma = 0.1 m)
}}
claim review: {op}(cc in cells, cc["plain"]) == {expected}
  expect conditional_result by exact_rational
"#
        )));
        assert!(
            !report.findings["review"]
                .assumptions
                .contains("ontology.base")
        );

        let report = check(
            &[source(&format!(
                r#"{program}
measurement summary: trace.sample {{
  value {op}(cc in cells, cc["modeled"]) * 1 m
  noise gaussian(sigma = 0.1 m)
}}
"#
            ))],
            &input_store(),
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::OntologyInMeasurement),
            "{op}: {:#?}",
            report.diagnostics
        );
    }
}

#[test]
fn table_quantifiers_trace_only_columns_read_by_the_body() {
    let program = r#"
assumption hidden: PhysicalOntology
theory calibration {
  assume hidden
  def baseline = 3
}
table cells(v, other)
  | first => calibration.baseline, 4
table outer_cells(other)
  | first => calibration.baseline
claim reviewed: forall r in cells, r["v"] == 3
  expect conditional_result by exact_rational
claim clean: forall r in cells, r["other"] == 4
  expect conditional_result by exact_rational
claim shadowed: forall r in outer_cells, forall r in cells, r["other"] == 4
  expect conditional_result by exact_rational
claim existential: exists r in cells, r["v"] == 3
  expect unresolved by exact_witness
measurement clean_summary: trace.sample {
  value 4 m
  noise gaussian(sigma = 0.1 m)
  derived from clean
}
"#;
    let report = checked(source(program));
    for name in ["reviewed", "existential"] {
        assert!(report.findings[name].assumptions.contains("hidden"));
    }
    for name in ["clean", "shadowed"] {
        assert!(!report.findings[name].assumptions.contains("hidden"));
    }
    for claim in ["reviewed", "existential"] {
        let report = check(
            &[source(&format!(
                r#"{program}
measurement summary: trace.sample {{
  value 3 m
  noise gaussian(sigma = 0.1 m)
  derived from {claim}
}}
"#
            ))],
            &input_store(),
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::OntologyInMeasurement),
            "{claim}: {:#?}",
            report.diagnostics
        );
    }
}

#[test]
fn table_quantifier_columns_preserve_artifact_lineage() {
    checked(source(
        r#"
table cells(v, other)
  | first => readings[0]["distance"] / (1 m), 2
claim review: forall r in cells, r["v"] == 2
  expect conditional_result by exact_rational
claim clean: forall r in cells, r["other"] == 2
  expect conditional_result by exact_rational
measurement direct: trace.sample {
  value readings[0]["distance"]
  noise gaussian(sigma = 0.1 m)
}
measurement from_review: trace.sample {
  value 2 m
  noise gaussian(sigma = 0.1 m)
  derived from review
}
measurement independent: trace.sample {
  value 2 m
  noise gaussian(sigma = 0.1 m)
  derived from clean
}
theory probe {
  predict trace.sample = 2 m
}
compare duplicate: direct, from_review ~ probe accept chi2 <= 1
  expect blocked unknown_dataset_dependence by consistency_graph
compare separate: direct, independent ~ probe accept chi2 <= 1
  expect compared by consistency_graph
"#,
    ));
}

#[test]
fn inline_cells_preserve_artifact_leaf_identity() {
    checked(source(
        r#"
artifact alias_readings: Table[Dimensionless, Dimensionless, cm] from "samples.json" axes ax
table first(distance)
  | first_row => alias_readings[0]["distance"] / (1 m)
table second(distance)
  | first_row => first[0]["distance"]
measurement direct: trace.sample {
  value readings[0]["distance"]
  noise gaussian(sigma = 0.1 m)
}
measurement indirect: trace.sample {
  value second[0]["distance"] * 1 m
  noise gaussian(sigma = 0.1 m)
}
measurement unrelated: trace.sample = 2 +- 0.1 m
theory probe {
  predict trace.sample = 2 m
}
compare duplicate: direct, indirect ~ probe accept chi2 <= 1
  expect blocked unknown_dataset_dependence by consistency_graph
compare independent: indirect, unrelated ~ probe accept chi2 <= 1
  expect compared by consistency_graph
"#,
    ));
}

#[test]
fn exact_scaling_checks_table_domains_before_discarding_unused_images() {
    checked(source(
        r#"
def constant(x: Dimensionless) = 2
claim good: invariant constant under (x) -> (samples[0]["B"])
  expect conditional_result by exact_scaling
claim zero_match: invariant constant under (x) -> (lookup(r in samples where r["H"] == 99, r["B"]))
  expect blocked domain_violation by exact_scaling
claim invalid_index: invariant constant under (x) -> (samples[-1]["B"])
  expect blocked domain_violation by exact_scaling
claim reversed_range: invariant constant under (x) -> (sum(i in range(2, 1), i))
  expect blocked domain_violation by exact_scaling
claim discarded_argument: invariant constant under (x) -> (constant(samples[-1]["B"]))
  expect blocked domain_violation by exact_scaling
def identity(x: Dimensionless) = x
claim nonconstant_index: forall s in [0, 3], invariant identity under (x) -> (x + 0 * samples[s]["B"])
  expect unresolved by exact_scaling
claim singleton_index: forall s in [2, 2], invariant identity under (x) -> (x + 0 * samples[s]["B"])
  expect conditional_result by exact_scaling
claim singleton_oob: forall s in [3, 3], invariant identity under (x) -> (x + 0 * samples[s]["B"])
  expect blocked domain_violation by exact_scaling
"#,
    ));
}

#[test]
fn graph_integrals_preserve_discrete_domain_refusals_across_a_parameter_box() {
    for access in [
        r#"samples[k]["B"]"#,
        r#"lookup(r in samples where r["H"] == k, r["B"])"#,
        r#"sum(i in range(k, 1), samples[i]["B"])"#,
    ] {
        let report = checked(source(&format!(
            r#"
role signal: Dimensionless
measurement sample: signal = 2 +- 0.1
def amplitude(k: Dimensionless) = {access}
theory indexed {{
  param k in [0, 1]
  predict signal = integral(t in range(0, 1), amplitude(k) + 0 * exp(t))
}}
theory smooth {{
  param k in [0, 1]
  predict signal = k / k + 1
}}
compare boxed: sample ~ indexed at k in [0, 1] witness k = 0 accept chi2 <= 1
  expect unresolved by consistency_graph
compare fixed: sample ~ indexed at k = 0 accept chi2 <= 1
  expect compared by consistency_graph
compare unrelated: sample ~ smooth at k in [0, 1] witness k = 1 accept chi2 <= 1
  expect compared by consistency_graph
"#,
        )));
        let detail = serde_json::to_string(&report.findings["boxed"].disposition).unwrap();
        assert!(
            detail.contains("not exact") || detail.contains("is indeterminate"),
            "{detail}"
        );
        assert!(!detail.contains("table indeterminate:"), "{detail}");
    }
}

#[test]
fn circular_calibration_reports_the_actual_columns_read() {
    checked(source(
        r#"
measurement distance: trace.sample {
  value readings[0]["distance"]
  noise gaussian(sigma = 0.1 m)
}
theory keyed {
  predict trace.sample = lookup(r in readings where r["host"] == 7 and r["bin"] == 1, r["host"] - 5) * 1 m
}
theory indexed {
  predict trace.sample = (readings[0]["host"] - 5) * 1 m
}
theory row_count {
  predict trace.sample = (len(readings) - 1) * 1 m
}
theory circular {
  predict trace.sample = lookup(r in readings where r["host"] == 7 and r["bin"] == 1, r["distance"])
}
compare keyed_check: distance ~ keyed accept chi2 <= 1
  expect compared by consistency_graph
compare indexed_check: distance ~ indexed accept chi2 <= 1
  expect compared by consistency_graph
compare counted_check: distance ~ row_count accept chi2 <= 1
  expect compared by consistency_graph
compare circular_check: distance ~ circular accept chi2 <= 1
  expect blocked circular_calibration by consistency_graph
"#,
    ));
}

#[test]
fn asymptotic_ratio_requires_the_table_operation_to_be_defined_on_the_tail() {
    checked(source(
        r#"
def item(i: Dimensionless) = samples[i]["B"]
def keyed(i: Dimensionless) = lookup(r in samples where r["H"] == i, r["B"])
def counted(i: Dimensionless) = sum(j in range(i, 3), j)
def discard(i: Dimensionless) = 0
claim defined_tail: as x -> inf, 0 * item(0) -> 0
  expect conditional_result by asymptotic_ratio
claim invalid: as x -> inf, 0 * item(x) -> 0
  expect unresolved by asymptotic_ratio
claim invalid_conflict: as x -> inf, 0 * item(x) -> 1
  expect unresolved by asymptotic_ratio
claim invalid_lookup: as x -> inf, 0 * keyed(x) -> 0
  expect unresolved by asymptotic_ratio
claim invalid_range: as x -> inf, 0 * counted(x) -> 0
  expect unresolved by asymptotic_ratio
claim discarded_argument: as x -> inf, discard(item(x)) -> 0
  expect unresolved by asymptotic_ratio
"#,
    ));
}

#[test]
fn fixed_graph_predictions_evaluate_inline_cells_with_the_comparison_bindings() {
    checked(source(
        r#"
role signal: Dimensionless
table inline_readings(amplitude)
  | first => model.scale
measurement observed: signal = 2 +- 0.1
theory model {
  param k in [1, 2]
  def scale = k
  predict signal = inline_readings[0]["amplitude"]
}
compare good: observed ~ model at k = 2 accept chi2 <= 1
  expect compared by consistency_graph
compare bad: observed ~ model at k = 1 accept chi2 <= 1
  expect conflict by consistency_graph
compare default_box: observed ~ model accept chi2 <= 1
  expect compared by consistency_graph
"#,
    ));
}

#[test]
fn two_definite_matches_refuse_even_with_an_indeterminate_candidate() {
    let report = checked(source(
        r#"
claim duplicate: forall k in [2, 4],
  lookup(r in samples where r["H"] < 2 or r["H"] == k, r["B"]) >= 0
  expect blocked domain_violation by interval_enclosure
role signal: Dimensionless
measurement observed: signal = 2 +- 0.1
theory model {
  param k in [2, 4]
  predict signal = lookup(r in samples where r["H"] < 2 or r["H"] == k, r["B"])
}
compare duplicate_prediction: observed ~ model accept chi2 <= 1
  expect blocked domain_violation by consistency_graph
"#,
    ));
    for name in ["duplicate", "duplicate_prediction"] {
        let Disposition::Blocked { detail, .. } = &report.findings[name].disposition else {
            panic!("{:?}", report.findings[name]);
        };
        assert_eq!(
            detail,
            "lookup in table `samples` matched at least 2 rows (expected 1)"
        );
    }
}

#[test]
fn let_guards_preserve_derivative_corners() {
    for method in ["interval_enclosure", "exact_symbolic"] {
        checked(source(&format!(
            r#"
table slopes(k)
  | left => 1
  | right => 2
def identity(x: Dimensionless) = x
claim lookup_corner: forall x in [-1, 0],
  (let y = lookup(r in slopes where
    (x <= 0 and r["k"] == 1) or (x > 0 and r["k"] == 2), r["k"] * x)
   in deriv(x, y)) == 1
  expect unresolved by {method}
claim if_corner: forall x in [-1, 0],
  (let y = identity(if x <= 0 then x else 2 * x)
   in let z = y in deriv(x, z)) == 1
  expect unresolved by {method}
"#,
        )));
    }
}

#[test]
fn supports_checks_power_domains_and_uses_theory_bounds() {
    checked(source(
        r#"
table cells(k)
  | first => -1
theory model {
  param k in [1, 10]
}
condition trivial(x: Dimensionless) = 1 == 1
condition nonneg(x: Dimensionless) = x >= 0
def sq(x: Dimensionless) = x * x
def shift(x: Dimensionless) = x + 1
claim bad_fourth: model supports trivial(cells[0]["k"] ^ (1 / 4))
  expect blocked domain_violation by exact_symbolic
claim bad_three_fourths: model supports trivial(cells[0]["k"] ^ (3 / 4))
  expect blocked domain_violation by exact_symbolic
claim bad_negative_sixth: model supports trivial(cells[0]["k"] ^ (-1 / 6))
  expect blocked domain_violation by exact_symbolic
claim square: model supports nonneg(sq(model.k))
  expect conditional_result by exact_symbolic
claim shifted: model supports nonneg(shift(model.k * model.k))
  expect conditional_result by exact_symbolic
claim rooted: model supports nonneg(sqrt(model.k))
  expect conditional_result by exact_symbolic
claim divided: model supports nonneg(model.k * model.k / model.k)
  expect conditional_result by exact_symbolic
"#,
    ));
}

#[test]
fn specialized_supports_preserves_inline_cells() {
    checked(source(
        r#"
table cells(v)
  | only => model.scale
theory model {
  param k in [1, 10]
  def scale = k
  def indexed = cells[0]["v"]
  def keyed = lookup(r in cells where 1 == 1, r["v"])
}
condition same_index(t: Theory) = t.indexed == t.scale == 3
condition same_lookup(t: Theory) = t.keyed == t.scale == 3
claim fixed_index: model(k = 3) supports same_index()
  expect conditional_result by exact_symbolic
claim fixed_lookup: model(k = 3) supports same_lookup()
  expect conditional_result by exact_symbolic
"#,
    ));
}

#[test]
fn unused_theory_parameter_preserves_univariate_proof() {
    checked(source(
        r#"
theory model {
  param k in [1, 10]
}
condition positive() = forall x in [0, 2], x*x - 2*x + 2 > 0
claim positive_with_unused_parameter: model supports positive()
  expect conditional_result by exact_symbolic
"#,
    ));
}

#[test]
fn unbounded_quantifier_preserves_ground_domain_errors() {
    checked(source(
        r#"
table single(k)
  | only => 1
claim bad_index: forall x in (0, inf), single[-1]["k"] == 1
  expect blocked domain_violation by exact_symbolic
claim missing_key: forall x in (0, inf), lookup(r in single where r["k"] == 2, r["k"]) == 1
  expect blocked domain_violation by exact_symbolic
claim bad_range: forall x in (0, inf), sum(i in range(1, 0), i) == 1
  expect blocked domain_violation by exact_symbolic
"#,
    ));
}

#[test]
fn direct_claims_refuse_negative_bases_with_even_denominator_powers() {
    for method in ["exact_rational", "exact_symbolic", "interval_enclosure"] {
        checked(source(&format!(
            r#"
table negative(k)
  | only => -1
claim fourth_root: negative[0]["k"] ^ (1 / 4) == 1
  expect blocked domain_violation by {method}
claim square_root: negative[0]["k"] ^ (1 / 2) == 1
  expect blocked domain_violation by {method}
"#,
        )));
    }
}

#[test]
fn specialized_supports_differentiates_cells_and_binds_scalar_arguments() {
    for cell in [
        "cells[0][\"v\"]",
        "lookup(r in cells where 1 == 1, r[\"v\"])",
    ] {
        checked(source(&format!(
            r#"
table cells(v)
  | only => model.scale
theory model {{
  param k in [1, 10]
  def scale = k
  def slope = deriv(k, {cell})
}}
condition unit_slope(t: Theory) = t.slope == 1
condition flat(t: Theory) = t.slope == 0
condition is_three(x: Dimensionless) = x == 3
claim unit: model(k = 3) supports unit_slope()
  expect conditional_result by exact_symbolic
claim zero: model(k = 3) supports flat()
  expect conflict by exact_symbolic
claim fixed: model(k = 3) supports is_three({cell})
  expect conditional_result by exact_symbolic
"#,
        )));
    }
}

#[test]
fn discarded_call_arguments_preserve_domains_after_cell_expansion() {
    for method in ["exact_rational", "exact_symbolic", "interval_enclosure"] {
        checked(source(&format!(
            r#"
table cells(v)
  | only => -1
def discard(x: Dimensionless) = 1
claim invalid: discard(cells[0]["v"] ^ (1 / 4)) == 1
  expect blocked domain_violation by {method}
"#,
        )));
    }
}

#[test]
fn unbounded_operands_preserve_domain_errors_in_either_order() {
    for invalid in [
        r#"cells[-1]["v"]"#,
        r#"lookup(r in cells where r["v"] == 2, r["v"])"#,
        "sum(i in range(1, 0), i)",
        r#"cells[0]["v"] ^ (1 / 4)"#,
    ] {
        checked(source(&format!(
            r#"
table cells(v)
  | only => -1
claim right: forall x in (0, inf), x + {invalid} == 1
  expect blocked domain_violation by exact_symbolic
claim left: forall x in (0, inf), {invalid} + x == 1
  expect blocked domain_violation by exact_symbolic
"#,
        )));
    }
}

#[test]
fn branch_and_empty_range_bodies_keep_argument_domains() {
    for method in ["exact_rational", "exact_symbolic", "interval_enclosure"] {
        checked(source(&format!(
            r#"
table t(v)
  | only => -1
def branch(x: Dimensionless) = if 1 == 1 then 1 else x
def empty(x: Dimensionless) = 1 + sum(i in range(1, 1), x)
claim branch_root: branch(t[0]["v"] ^ (1 / 4)) == 1
  expect blocked domain_violation by {method}
claim empty_root: empty(t[0]["v"] ^ (1 / 4)) == 1
  expect blocked domain_violation by {method}
claim branch_fine: branch(t[0]["v"] ^ 2) == 1
  expect conditional_result by {method}
"#,
        )));
    }
}

#[test]
fn derivatives_and_limits_see_through_argument_domain_checks() {
    let common = r#"
table t(v)
  | only => 2
table bad(v)
  | only => -1
def first(a: Dimensionless, b: Dimensionless) = a
def one(x: Dimensionless) = 1
"#;
    for method in ["exact_symbolic", "interval_enclosure"] {
        checked(source(&format!(
            r#"{common}
claim pair: forall k in [1, 2], deriv(k, first(k, 2 * k)) == 1
  expect conditional_result by {method}
claim pair_conflict: forall k in [1, 2], deriv(k, first(k, 2 * k)) == 2
  expect conflict by {method}
claim discarded_cell: forall y in [1, 2], deriv(y, one(t[0]["v"] * y)) == 0
  expect conditional_result by {method}
claim discarded_bad_cell: forall y in [1, 2], deriv(y, one(bad[0]["v"] ^ (1 / 4) * y)) == 0
  expect blocked domain_violation by {method}
"#,
        )));
    }
    checked(source(&format!(
        r#"{common}
theory model {{
  param k in [1, 10]
  def slope = deriv(k, first(k, k * k))
}}
condition unit_slope(m: Theory) = m.slope == 1
claim model_slope: model(k = 3) supports unit_slope()
  expect conditional_result by exact_symbolic
claim limit: as y -> inf, one(t[0]["v"] * y) -> 1
  expect conditional_result by asymptotic_ratio
claim limit_bad: as y -> inf, one(bad[0]["v"] ^ (1 / 4) * y) -> 1
  expect unresolved by asymptotic_ratio
"#,
    )));
}

#[test]
fn exact_scaling_refuses_negative_bases_with_even_denominator_powers() {
    checked(source(
        r#"
table t(v)
  | only => -1
def one(x: Dimensionless) = 1
claim indexed: invariant one under (x) -> (t[0]["v"] ^ (1 / 4))
  expect blocked domain_violation by exact_scaling
claim keyed: invariant one under (x) -> (lookup(r in t where 1 == 1, r["v"]) ^ (1 / 4))
  expect blocked domain_violation by exact_scaling
claim odd: invariant one under (x) -> (t[0]["v"] ^ (1 / 3))
  expect conditional_result by exact_scaling
"#,
    ));
}

#[test]
fn derivative_requires_an_open_domain_for_discarded_arguments() {
    checked(source(
        r#"
table t(v)
  | only => 1
def one(x: Dimensionless) = 1
def slope(y: Dimensionless) = deriv(y, one(t[y]["v"]))
def boundary(y: Dimensionless) = deriv(y, one(sqrt(y)))
claim isolated: slope(0) == 0
  expect unresolved by exact_rational
claim endpoint: boundary(0) == 0
  expect unresolved by exact_rational
"#,
    ));
}

#[test]
fn scaling_a_negative_base_requires_a_certified_real_exponent_domain() {
    checked(source(
        r#"
table t(v)
  | negative => -1
  | positive => 2
def one(x: Dimensionless) = 1
claim variable_power: forall s in [2, 3], invariant one under (x) -> (t[0]["v"] ^ s)
  expect unresolved by exact_scaling
claim unknown_sign: forall s in [2, 3], invariant one under (x) -> (x ^ s)
  expect unresolved by exact_scaling
claim singleton_integer: forall s in [2, 2], invariant one under (x) -> (t[0]["v"] ^ s)
  expect conditional_result by exact_scaling
claim positive_base: forall s in [2, 3], invariant one under (x) -> (t[1]["v"] ^ s)
  expect conditional_result by exact_scaling
claim integer_power: invariant one under (x) -> (t[0]["v"] ^ (-3))
  expect conditional_result by exact_scaling
"#,
    ));
}

#[test]
fn scaling_by_negative_powers_requires_a_nonzero_base() {
    checked(source(
        r#"
table t(v)
  | negative => -1
  | zero => 0
def one(x: Dimensionless) = 1
claim zero_power: invariant one under (x) -> (t[1]["v"] ^ (-1 / 4))
  expect blocked domain_violation by exact_scaling
claim negative_exponents: forall s in [-3, -2], invariant one under (x) -> (t[1]["v"] ^ s)
  expect blocked domain_violation by exact_scaling
claim unknown_base: invariant one under (x) -> (x ^ (-1 / 3))
  expect unresolved by exact_scaling
claim odd_root: invariant one under (x) -> (t[0]["v"] ^ (-1 / 3))
  expect conditional_result by exact_scaling
"#,
    ));
}

#[test]
fn comparison_domain_errors_outrank_indeterminate_cells_in_either_order() {
    checked(source(
        r#"
table t(v)
  | first => 1
  | second => 2
claim right: forall x in [0, 1], t[x]["v"] == t[-1]["v"]
  expect blocked domain_violation by exact_symbolic
claim left: forall x in [0, 1], t[-1]["v"] == t[x]["v"]
  expect blocked domain_violation by exact_symbolic
"#,
    ));
}
