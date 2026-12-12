use super::identity::{THREE, axis, axis_refusal, evaluate, fit_data, score};
use super::*;

const SOURCE: &str = r#"
role epoch.redshift
role epoch.scale_factor
role demo.length: m
role demo.other: m
artifact samples: Axes from "axis.json" coordinates (z: epoch.redshift)
artifact grid: Axes from "grid.json" coordinates (z: epoch.redshift)
artifact readings: Table from "readings.json" axes samples
artifact template: Table from "template.json" axes grid
measurement observed: Vector[samples, m] {
  value readings["length"]
  noise gaussian(sigma = 1 m)
}
theory model { predict demo.length(z) = template["mean"] }
compare point: observed ~ model accept chi2 <= 1 by gaussian_ldlt
compare bound: observed ~ model accept chi2 <= 1 by bounded_gaussian
compare joint: observed ~ model accept chi2 <= 1 by consistency_graph
"#;

type Row<'a> = (&'a str, &'a str, &'a str);
const A: Row = ("release/A", "demo.length", "z=0.5");
const B: Row = ("release/B", "demo.length", "z=3.0");

fn image(values: [f32; 2]) -> Vec<u8> {
    let mut bytes = vec![];
    for card in [
        "SIMPLE  = T",
        "BITPIX  = -32",
        "NAXIS   = 1",
        "NAXIS1  = 2",
        "END",
    ] {
        bytes.extend(format!("{card:<80}").bytes());
    }
    bytes.resize(2880, b' ');
    bytes.extend(values.into_iter().flat_map(f32::to_be_bytes));
    bytes.resize(5760, 0);
    bytes
}

fn fixture(rows: [Row; 2], values: [f32; 2]) -> MemoryStore {
    let mut store = fit_data(["z=1/2", "z=3"]);
    axis(&mut store, "grid.json", &rows);
    let entries = rows
        .iter()
        .zip(values)
        .map(|(row, x)| json!({"label":row.0, "values":{"mean":x.to_string()}}))
        .collect::<Vec<_>>();
    let table = json!({"schema_version":"plumb.table/v1", "id":"template", "columns":["mean"], "rows":entries});
    store.insert_hashed("template.json", serde_json::to_vec(&table).unwrap());
    store.insert_hashed("template.fits", image(values));
    store
}

fn other_role(src: &str) -> String {
    src.replace(
        r#""grid.json" coordinates (z: epoch.redshift)"#,
        r#""axis.json" coordinates (z: epoch.scale_factor)"#,
    )
}

#[test]
fn implicit_predictions_require_the_whole_physical_axis_including_through_helpers() {
    let direct = SOURCE;
    let helper = direct.replace(
        r#"theory model { predict demo.length(z) = template["mean"] }"#,
        r#"def read = template["mean"]
def nested = read
theory model { predict demo.other(z) = nested }
rule proxy: (demo.other) -> demo.length { demo.length(z) = other(z) }"#,
    );
    let fits = direct
        .replace(
            r#"Table from "template.json""#,
            r#"FITS from "template.fits""#,
        )
        .replace(r#"template["mean"]"#, "template");
    for src in [direct, &helper, &fits] {
        let run = |src: &str, rows, values| evaluate(src, &fixture(rows, values));
        score(&run(src, [A, B], [0.5, 3.0]), THREE, "compared", "0");
        score(&run(src, [A, B], [3.0, 0.5]), THREE, "conflict", "25/2");
        for rows in [
            [B, A],
            [A, (B.0, B.1, "z=3.00000000000000000000001")],
            [A, ("other", B.1, B.2)],
            [A, (B.0, "demo.other", B.2)],
        ] {
            axis_refusal(&run(src, rows, [0.5, 3.0]), THREE);
        }
        axis_refusal(&run(&other_role(src), [A, B], [0.5, 3.0]), THREE);
    }
}

#[test]
fn hidden_observation_and_validity_reads_use_the_observations_axis() {
    let plain = SOURCE.replace(r#"template["mean"]"#, "z * 1 m");
    let hidden = plain
        .replace(
            "measurement observed",
            r#"def helper = template["mean"]
def nested = helper
measurement observed"#,
        )
        .replace(r#"readings["length"]"#, "nested");
    let guard = plain
        .replace(
            "measurement observed",
            "assumption regime.valid: regime\ninference observed",
        )
        .replace(
            "noise gaussian(sigma = 1 m)",
            r#"noise gaussian(sigma = 1 m)
  conditioned on calibration requires regime.valid valid when predicted == template["mean"]"#,
        )
        .replace("~ model accept", "~ model assuming regime.valid accept");
    for src in [&hidden, &guard] {
        let run = |s: &str, rows| evaluate(s, &fixture(rows, [0.5, 3.0]));
        score(&run(src, [A, B]), THREE, "compared", "0");
        axis_refusal(&run(src, [B, A]), THREE);
        axis_refusal(&run(&other_role(src), [A, B]), THREE);
    }
    score(
        &evaluate(&hidden, &fixture([A, B], [3.0, 0.5])),
        THREE,
        "conflict",
        "25/2",
    );
}

#[test]
fn implicit_fit_offsets_validate_the_source_before_fitting() {
    let source = SOURCE
        .replace(
            r#"theory model { predict demo.length(z) = template["mean"] }"#,
            r#"
artifact design: CSV layout matrix from "design.csv" axes samples, samples
fit summary: observed ~ linear(design) + template["mean"] as q
  emit (near: demo.length = q["release/A"], far: demo.length = q["release/B"])
  by validated_gls
theory model { predict demo.length = 0 m }"#,
        )
        .replace("observed ~ model", "summary ~ model");
    let run = |src: &str, rows, values| evaluate(src, &fixture(rows, values));
    score(&run(&source, [A, B], [0.5, 3.0]), THREE, "compared", "0");
    score(&run(&source, [A, B], [3.0, 0.5]), THREE, "conflict", "25/2");
    let dense = source
        .replace(
            r#"Table from "template.json""#,
            r#"FITS from "template.fits""#,
        )
        .replace(r#"template["mean"]"#, "template");
    score(&run(&dense, [A, B], [0.5, 3.0]), THREE, "compared", "0");
    for report in [
        run(&source, [B, A], [0.5, 3.0]),
        run(&dense, [B, A], [0.5, 3.0]),
        run(&other_role(&source), [A, B], [0.5, 3.0]),
    ] {
        axis_refusal(&report, &["summary"]);
        for id in THREE {
            let f = &report.findings[*id];
            assert_eq!(f.disposition.class_key(), "blocked", "{f:?}");
        }
    }
}

#[test]
fn explicit_row_access_and_independent_table_folds_do_not_borrow_the_vector_axis() {
    for expr in [
        r#"template[0]["mean"]"#,
        r#"lookup(r in template where r["mean"] == 0.5 m, r["mean"])"#,
        r#"sum(r in template, r["mean"]) - 3 m"#,
    ] {
        let source = SOURCE
            .replace(
                r#"Table from "template.json""#,
                r#"Table[m] from "template.json""#,
            )
            .replace(r#"readings["length"]"#, expr)
            .replace(r#"template["mean"]"#, "0.5 m");
        let store = fixture([B, A], [0.5, 3.0]);
        score(&evaluate(&source, &store), THREE, "compared", "0");
        score(
            &evaluate(
                &source.replace("length(z) = 0.5 m", "length(z) = 3 m"),
                &store,
            ),
            THREE,
            "conflict",
            "25/2",
        );
    }
}

#[test]
fn typed_observation_reads_require_the_pinned_coordinate_declaration() {
    let source = SOURCE
        .replace(
            r#"Table from "template.json""#,
            r#"Table[m] from "template.json""#,
        )
        .replace(r#"template["mean"]"#, "z * 1 m")
        .replace(r#"readings["length"]"#, r#"template["mean"]"#);
    let aligned = source.replace("grid.json", "axis.json");
    let store = fixture([A, B], [0.5, 3.0]);
    score(&evaluate(&aligned, &store), THREE, "compared", "0");
    score(
        &evaluate(&aligned, &fixture([A, B], [3.0, 0.5])),
        THREE,
        "conflict",
        "25/2",
    );
    diagnostic(
        &evaluate(&source, &store),
        Code::InvalidFoldTable,
        "same pinned axis",
    );
    diagnostic(
        &evaluate(&other_role(&source), &store),
        Code::RoleMismatch,
        "different physical coordinates",
    );
}

#[test]
fn implicit_reads_in_box_searches_and_def_guards_refuse_wrong_axes() {
    let source = SOURCE.split("theory model").next().unwrap();
    let wrong = fixture([B, A], [0.5, 3.0]);
    for body in [
        r#"predict demo.length(z) = template["mean"] + theta * 1 m"#,
        r#"def read(x) when template["mean"] > 0 m = x * 1 m
           predict demo.length(z) = read(z + theta)"#,
    ] {
        let src = format!(
            r#"{source}
theory model {{
  param theta: Dimensionless in [-1, 1]
  {body}
}}
compare joint: observed ~ model at theta in [-0.1, 0.1] accept chi2 <= 1 by consistency_graph
"#
        );
        axis_refusal(&evaluate(&src, &wrong), &["joint"]);
    }
}

#[test]
fn a_mask_cannot_hide_a_mismatched_entry_on_an_implicitly_read_axis() {
    let src = SOURCE.replace(
        "noise gaussian(sigma = 1 m)",
        r#"noise gaussian(sigma = 1 m)
  select mask covariate readings["keep"] == 1"#,
    );
    let mut store = fixture([A, (B.0, B.1, "z=3.1")], [0.5, 3.0]);
    let table = json!({"schema_version":"plumb.table/v1", "id":"readings", "columns":["length","keep"],
       "rows":[{"label":A.0, "values":{"length":"1/2","keep":"1"}},{"label":B.0,"values":{"length":"3","keep":"0"}}]});
    store.insert_hashed("readings.json", serde_json::to_vec(&table).unwrap());
    axis_refusal(&evaluate(&src, &store), THREE);
}

#[test]
fn raw_coordinate_columns_use_the_unit_of_the_read_axis() {
    let source = SOURCE
        .replace("role epoch.redshift", "role epoch.redshift: m")
        .replace(r#"template["mean"]"#, r#"template["z"]"#);
    let mut store = data(["z=0.5 m", "z=3 m"]);
    axis(
        &mut store,
        "grid.json",
        &[(A.0, A.1, "z=0.0005 km"), (B.0, B.1, "z=3/1000 km")],
    );
    let table = json!({"schema_version":"plumb.table/v1", "id":"template", "columns":["z"],
        "rows":[{"label":A.0, "values":{"z":"0.0005"}},{"label":B.0,"values":{"z":"0.003"}}]});
    store.insert_hashed("template.json", serde_json::to_vec(&table).unwrap());
    score(&evaluate(&source, &store), THREE, "compared", "0");
    score(
        &evaluate(
            &source.replace(r#"template["z"]"#, r#"2 * template["z"]"#),
            &store,
        ),
        THREE,
        "conflict",
        "37/4",
    );
    axis(
        &mut store,
        "grid.json",
        &[(A.0, A.1, "z=0.0005 m"), (B.0, B.1, "z=3/1000 m")],
    );
    axis_refusal(&evaluate(&source, &store), THREE);
}

const CLOCK: &str = r#"
role lab.time: s
role lab.radius: m
role demo.length(t: lab.time, x: lab.radius): m
artifact samples: Axes from "axis.json" coordinates (t: lab.time from "T", x: lab.radius from "X")
artifact grid: Axes from "grid.json" coordinates (x: lab.radius from "T", t: lab.time from "X")
artifact readings: Table from "readings.json" axes samples
artifact template: Table from "template.json" axes grid
def clock_cell = template["X"]
def elapsed = clock_cell
measurement observed: Vector[samples, m] {
  value readings["length"]
  noise gaussian(sigma = 1 m)
}
theory model { predict demo.length(t, x) = elapsed * (1 m / 1 s) }
compare point: observed ~ model accept chi2 <= 1 by gaussian_ldlt
compare bound: observed ~ model accept chi2 <= 1 by bounded_gaussian
compare joint: observed ~ model accept chi2 <= 1 by consistency_graph
"#;

const CLOCK_ROWS: [&str; 2] = ["T=0.5 s, X=3 m", "X=0.5 m, T=3 s"];

fn clock_data(rows: [&str; 2]) -> MemoryStore {
    let mut store = fit_data(rows);
    axis(
        &mut store,
        "grid.json",
        &[
            (A.0, A.1, "X=500 ms, T=3000 mm"),
            (B.0, B.1, "T=500 mm, X=3000 ms"),
        ],
    );
    let table = json!({"schema_version":"plumb.table/v1", "id":"grid", "columns":["X", "T"],
        "rows":[{"label":A.0, "values":{"X":"500","T":"3000"}},{"label":B.0,"values":{"X":"3000","T":"500"}}]});
    store.insert_hashed("template.json", serde_json::to_vec(&table).unwrap());
    store
}

#[test]
fn implicit_coordinate_dimensions_follow_the_source_mapping_for_every_stage() {
    let store = clock_data(CLOCK_ROWS);
    let run = |src: &str| evaluate(src, &store);
    let converted = "elapsed * (1 m / 1 s)";
    score(&run(CLOCK), THREE, "compared", "0");
    for expr in [r#"template["T"]"#, "x"] {
        score(
            &run(&CLOCK.replace(converted, expr)),
            THREE,
            "conflict",
            "25/2",
        );
    }
    let independent = CLOCK.replace(converted, "t * (1 m / 1 s)");
    score(
        &run(&independent.replace(r#"readings["length"]"#, converted)),
        THREE,
        "compared",
        "0",
    );
    for wrong in [
        CLOCK.replace(converted, "elapsed"),
        independent.replace(r#"readings["length"]"#, "elapsed"),
        independent.replace("sigma = 1 m", "sigma = elapsed"),
    ] {
        axis_refusal(&run(&wrong), THREE);
    }
}

#[test]
fn conditional_predictions_type_both_arms_from_the_supplying_axis() {
    let store = clock_data(CLOCK_ROWS);
    for prediction in [
        r#"(if t < 1 s then template["X"] else gain * t) * (1 m / 1 s)"#,
        r#"(if t >= 1 s then gain * t else template["X"]) * (1 m / 1 s)"#,
        r#"if t < 1 s then template["X"] * (1 m / 1 s) else gain * t * (1 m / 1 s)"#,
        r#"let a = elapsed in let b = a in (if t < 1 s then b else gain * clock_cell) * (1 m / 1 s)"#,
        r#"(if t < 1 s then (let a = template["X"] in a) else gain * t) * (1 m / 1 s)"#,
    ] {
        let source = CLOCK.replace("elapsed * (1 m / 1 s)", prediction);
        for (gain, outcome, chi2) in [("1", "compared", "0"), ("2", "conflict", "9")] {
            let report = evaluate(&source.replace("gain", gain), &store);
            score(&report, THREE, outcome, chi2);
        }
    }
}

#[test]
fn conditional_helpers_keep_source_dimensions_across_bindings_and_return_types() {
    let store = clock_data(CLOCK_ROWS);
    for annotation in ["", ": s"] {
        let source = CLOCK
            .replace("elapsed * (1 m / 1 s)", "choose(t) * (1 m / 1 s)")
            .replace(
                "theory model {",
                &format!(
                    r#"theory model {{
  def choose(stamp: s){annotation} = let a = elapsed in if stamp < 1 s then a else gain * stamp
 "#
                ),
            );
        let run = |gain: &str| evaluate(&source.replace("gain", gain), &store);
        score(&run("1"), THREE, "compared", "0");
        score(&run("2"), THREE, "conflict", "9");
        diagnostic(&run("1 m / 1 s"), Code::DimensionMismatch, "if arms");
    }
}

#[test]
fn conditional_columns_with_the_same_printed_key_can_have_different_units() {
    let mut store = clock_data(CLOCK_ROWS);
    let table = json!({"schema_version":"plumb.table/v1", "id":"receiver", "columns":["X","T"],
        "rows":[{"label":A.0,"values":{"X":"3","T":"0.5"}},{"label":B.0,"values":{"X":"0.5","T":"3"}}]});
    store.insert_hashed("receiver.json", serde_json::to_vec(&table).unwrap());
    let source = CLOCK
        .replace(
            "def clock_cell",
            r#"artifact receiver: Table from "receiver.json" axes samples
def clock_cell"#,
        )
        .replace("elapsed *", "(if t < 1 s then elapsed else later) *");
    let run = |later: &str| evaluate(&source.replace("later", later), &store);
    score(&run(r#"receiver["T"]"#), THREE, "compared", "0");
    score(&run(r#"2 * receiver["T"]"#), THREE, "conflict", "9");
    diagnostic(&run(r#"receiver["X"]"#), Code::DimensionMismatch, "if arms");
}

#[test]
fn conditional_columns_require_matching_dimensions_and_ordered_physical_rows() {
    let store = clock_data(CLOCK_ROWS);
    let source = |expr: &str| CLOCK.replace("elapsed * (1 m / 1 s)", expr);
    for expr in [
        r#"if t < 1 s then template["X"] else x"#,
        r#"if t > 0 s then x else elapsed"#,
        r#"(if t < 1 s then t else template["T"]) * (1 m / 1 s)"#,
        r#"let a = clock_cell in if t < 1 s then a else template["T"]"#,
        r#"if t < 1 s then readings["length"] else x"#,
        r#"(if t < 1 s then template["X"] * readings["length"] / 1 m else t) * (1 m / 1 s)"#,
    ] {
        diagnostic(
            &evaluate(&source(expr), &store),
            Code::DimensionMismatch,
            "if arms",
        );
    }
    let valid = source(r#"(if t < 1 s then template["X"] else t) * (1 m / 1 s)"#);
    let moved = clock_data([CLOCK_ROWS[0], "X=0.5 m, T=4 s"]);
    axis_refusal(&evaluate(&valid, &moved), THREE);
    let mislabeled = source("(if t < 1 s then elapsed else t) * (1 m / 1 s)").replace(
        r#"def clock_cell = template["X"]"#,
        r#"def clock_cell: s = template["T"]"#,
    );
    axis_refusal(&evaluate(&mislabeled, &store), THREE);
}

fn without_clock_coordinates(source: &str) -> String {
    source
        .replace("(t: lab.time, x: lab.radius)", "")
        .replace(
            r#" coordinates (t: lab.time from "T", x: lab.radius from "X")"#,
            "",
        )
        .replace("demo.length(t, x)", "demo.length")
}

#[test]
fn fit_offsets_require_the_observation_dimension_even_without_coordinates() {
    let source = CLOCK
        .replace(
            "theory model { predict demo.length(t, x) = elapsed * (1 m / 1 s) }",
            r#"artifact design: CSV layout matrix from "design.csv" axes samples, samples
fit summary: observed ~ linear(design) + OFFSET as q
  emit (near: demo.length = q["release/A"], far: demo.length = q["release/B"])
  by validated_gls
theory model { predict demo.length(t, x) = 0 m }"#,
        )
        .replace("observed ~ model", "summary ~ model");
    let store = clock_data(CLOCK_ROWS);
    let run = |offset: &str| evaluate(&source.replace("OFFSET", offset), &store);
    score(&run("elapsed * (1 m / 1 s)"), THREE, "compared", "0");
    score(&run("elapsed * (2 m / 1 s)"), THREE, "conflict", "37/4");
    score(&run("1000 mm"), THREE, "conflict", "17/4");
    for expr in [r#"template["X"]"#, "elapsed", "1 s", "0 s", "1"] {
        axis_refusal(&run(expr), &["summary"]);
    }

    let unlocated = without_clock_coordinates(&source);
    let store = clock_data(["", ""]);
    let run = |offset: &str| evaluate(&unlocated.replace("OFFSET", offset), &store);
    score(&run("1 m"), THREE, "conflict", "17/4");
    axis_refusal(&run("1 s"), &["summary"]);
}

#[test]
fn validity_operands_have_the_observation_dimension_including_in_row_expressions() {
    let source = CLOCK
        .replace("elapsed * (1 m / 1 s)", "t * (1 m / 1 s)")
        .replace(
            "measurement observed",
            "assumption regime.valid: regime\ninference observed",
        )
        .replace(
            "noise gaussian(sigma = 1 m)",
            "noise gaussian(sigma = 1 m)\n  conditioned on calibration requires regime.valid valid when CHECK",
        )
        .replace("~ model accept", "~ model assuming regime.valid accept");
    let store = clock_data(CLOCK_ROWS);
    for operand in ["predicted", "fiducial"] {
        let src = if operand == "fiducial" {
            source.replace(
                "theory model",
                r#"benchmark reference: Vector[samples, m] {
  value 500 mm derived from benchmark.clock conditioned on calibration requires regime.valid
}
theory model"#,
            )
        } else {
            source.clone()
        };
        let checked = |rhs: &str| src.replace("CHECK", &format!("{operand} <= {rhs}"));
        let run = |rhs: &str| evaluate(&checked(rhs), &store);
        let valid = "elapsed * (1 m / 1 s)";
        score(&run(valid), THREE, "compared", "0");
        score(
            &evaluate(
                &checked(valid).replace("value readings", "value 2 * readings"),
                &store,
            ),
            THREE,
            "conflict",
            "37/4",
        );
        axis_refusal(&run("elapsed"), THREE);
        let unlocated = without_clock_coordinates(&checked(r#"readings["length"]"#))
            .replace(r#"value readings["length"]"#, "value 0.5 m")
            .replace("t * (1 m / 1 s)", "0.5 m");
        let plain_store = clock_data(["", ""]);
        score(&evaluate(&unlocated, &plain_store), THREE, "compared", "0");
        let wrong = unlocated.replace(r#"readings["length"]"#, r#"readings["length"] * 1 s"#);
        axis_refusal(&evaluate(&wrong, &plain_store), THREE);
        diagnostic(&run("3 s"), Code::DimensionMismatch, "comparison");
        let outside = run("0 m");
        for id in THREE {
            let f = &outside.findings[*id];
            assert!(
                matches!(
                    f.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::DomainViolation,
                        ..
                    }
                ),
                "{f:?}"
            );
        }
    }
}

#[test]
fn positional_inputs_keep_their_labels_through_role_calls_and_implicit_cells() {
    let source = r#"
role epoch.scale_factor
role epoch.redshift(a: epoch.scale_factor)
role demo.base: m
role demo.length(a: epoch.scale_factor): m
rule convert: (demo.base) -> epoch.scale_factor, epoch.redshift, demo.length {
  epoch.scale_factor(a) = a
  epoch.redshift(a) = 1 / a - 1
  demo.length(a) = base(redshift(a))
}
theory model { predict demo.base(z) = z * 1 m }
artifact scale: Axes from "a.json" coordinates (a: epoch.scale_factor from "raw")
artifact red: Axes from "z.json" coordinates (z: epoch.redshift)
artifact grid: Table from "grid.json" axes scale
measurement first: Vector[scale, m] { value 0.25 m noise gaussian(sigma = 0.1 m) }
measurement other: Vector[red, m] { value 3 m noise gaussian(sigma = 0.1 m) }
compare point: first, other ~ model accept chi2 <= 1 by gaussian_ldlt
compare bound: first, other ~ model accept chi2 <= 1 by bounded_gaussian
compare joint: first, other ~ model accept chi2 <= 1 by consistency_graph
"#;
    let mut store = MemoryStore::default();
    axis(&mut store, "a.json", &[("row", "demo.length", "raw=1/4")]);
    axis(&mut store, "z.json", &[("other", "demo.base", "z=3")]);
    let grid = json!({"schema_version":"plumb.table/v1", "id":"scale", "columns":["raw"],
        "rows":[{"label":"row","values":{"raw":"1/4"}}]});
    store.insert_hashed("grid.json", serde_json::to_vec(&grid).unwrap());
    let run = |src: &str| evaluate(src, &store);
    for src in [
        source.to_owned(),
        source.replace("role demo.base:", "role demo.base(z: epoch.redshift):"),
    ] {
        score(&run(&src), THREE, "conflict", "3025/4");
        score(&run(&src.replace("0.25 m", "3 m")), THREE, "compared", "0");
    }
    let call = |expr: &str| source.replace("base(redshift(a))", &format!("base({expr})"));
    score(&run(&call("z = 1 / a - 1")), THREE, "conflict", "3025/4");
    for expr in [
        "scale_factor(a)",
        "scale_factor(0.25)",
        "let k = scale_factor(a) in k",
        "scale_factor(a) + 0",
        "if a > 0 then scale_factor(a) else 0",
        r#"grid["raw"]"#,
        r#"let k = grid["raw"] in k"#,
        r#"if a > 0 then grid["raw"] else 0"#,
        r#"if a > 0 then 0 else grid["raw"]"#,
    ] {
        axis_refusal(&run(&call(expr)), THREE);
    }
    for decl in [
        r#"def raw_a = grid["raw"]
def wrapped = raw_a"#,
        r#"convention wrapped: Dimensionless = grid["raw"]"#,
    ] {
        let hidden = call("wrapped").replace("theory model", &format!("{decl}\ntheory model"));
        axis_refusal(&run(&hidden), THREE);
    }
    let unrelated = source
        .replace(
            "role epoch.redshift(a:",
            "role epoch.redshift\nrole epoch.unrelated(a:",
        )
        .replace(
            "epoch.redshift, demo.length",
            "epoch.unrelated, demo.length",
        )
        .replace("epoch.redshift(a) = 1 / a - 1", "epoch.unrelated(a) = a")
        .replace("base(redshift(a))", "base(unrelated(a) + 0)");
    axis_refusal(&run(&unrelated), THREE);
    let same_label = call("a")
        .replace(
            "demo.length(a: epoch.scale_factor)",
            "demo.length(z: epoch.scale_factor)",
        )
        .replace("demo.length(a) = base(a)", "demo.length(z) = base(z)")
        .replace(
            "coordinates (a: epoch.scale_factor",
            "coordinates (z: epoch.scale_factor",
        );
    axis_refusal(&run(&same_label), THREE);
    axis_refusal(
        &run(&same_label.replace("first, other", "other, first")),
        THREE,
    );
}

#[test]
fn hidden_offsets_in_transforms_and_stacks_report_axis_mismatches() {
    let base = SOURCE
        .replace(r#"template["mean"]"#, "2 * z * 1 m")
        .replace(
            "measurement observed",
            r#"def shift = template["mean"]
measurement observed"#,
        );
    let transformed = base.replace(
        "noise gaussian(sigma = 1 m)",
        "noise gaussian(sigma = 1 m) transform x => x + shift",
    );
    let stacked = base
        .replace(
            "theory model",
            "measurement stacked: Vector[samples, m] { value observed + shift }\ntheory model",
        )
        .replace(": observed ~", ": stacked ~");
    for src in [transformed, stacked] {
        score(
            &evaluate(&src, &fixture([A, B], [0.5, 3.0])),
            THREE,
            "compared",
            "0",
        );
        score(
            &evaluate(&src, &fixture([A, B], [3.0, 0.5])),
            THREE,
            "conflict",
            "25/2",
        );
        axis_refusal(&evaluate(&src, &fixture([B, A], [0.5, 3.0])), THREE);
    }
}

#[test]
fn a_successful_read_cannot_license_a_second_axis_with_the_same_bytes() {
    let src = SOURCE
        .replace(r#""grid.json""#, r#""axis.json""#)
        .replace(
            "measurement observed:",
            r#"artifact second: Axes from "axis.json" coordinates (z: epoch.scale_factor)
measurement other: Vector[second, m] { value 0.5 m noise gaussian(sigma = 1 m) }
measurement observed:"#,
        )
        .replace(r#"value readings["length"]"#, "value 0.5 m")
        .replace(
            r#"theory model { predict demo.length(z) = template["mean"] }"#,
            r#"def read = template["mean"]
theory model { predict demo.length(z) = read }"#,
        );
    let store = fixture([A, B], [0.5, 0.5]);
    for pair in ["observed, other", "other, observed"] {
        let source = src.replace(": observed ~", &format!(": {pair} ~"));
        score(
            &evaluate(
                &source.replace("z: epoch.scale_factor", "z: epoch.redshift"),
                &store,
            ),
            THREE,
            "compared",
            "0",
        );
        axis_refusal(&evaluate(&source, &store), THREE);
    }
}

#[test]
fn numerical_callbacks_preserve_an_axis_failure_from_their_integrand_or_residual() {
    for expr in [
        r#"integral(u in range(0, 1), template["mean"])"#,
        r#"certified_root(u in range(0, 4), u - template["mean"] / 1 m) * 1 m"#,
        "sum(i in range(0, 1), sample)",
    ] {
        let src = SOURCE.replace(r#"template["mean"]"#, expr).replace(
            "theory model",
            "def sample: m = template[\"mean\"]\ntheory model",
        );
        for (values, outcome) in [([0.5, 3.0], "compared"), ([3.0, 0.5], "conflict")] {
            let report = evaluate(&src, &fixture([A, B], values));
            assert!(
                report.diagnostics.is_empty(),
                "{expr}: {:?}",
                report.diagnostics
            );
            for id in THREE {
                let f = &report.findings[*id];
                assert_eq!(f.disposition.class_key(), outcome, "{expr}: {f:?}");
            }
        }
        axis_refusal(&evaluate(&src, &fixture([B, A], [0.5, 3.0])), THREE);
    }
}
