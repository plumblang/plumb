use plumb::check::{MemoryStore, Report, audit_with_modules, check};
use plumb::domain::json::{StrictJsonError, parse_json_strict};
use plumb::syntax::diag::{Code, Diagnostic, did_you_mean_many};
use plumb::syntax::span::SourceFile;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

const AXES: &str = r#"{
  "schema_version":"plumb.axis_manifest/v1", "id":"samples",
  "items":[
    {"id":"first", "role":"demo.reading", "unit":"Dimensionless", "coordinate":0.5},
    {"id":"second", "role":"demo.reading", "unit":"Dimensionless", "coordinate":"z=1"}
  ]
}"#;
const TABLE: &str = r#"{
  "schema_version":"plumb.table/v1", "id":"observations", "columns":["v_los","offset"],
  "rows":[
    {"label":"first", "values":{"v_los":67.4,"offset":"1/3"}},
    {"label":"second", "values":{"v_los":0.50000000000000000001,"offset":-1.2e-3}}
  ]
}"#;
const MATRIX: &str = r#"{
  "schema_version":"plumb.matrix/v1", "id":"covariance", "labels":["first","second"],
  "entries":[[0.5,0],[0,0.5]]
}"#;
const SOURCE: &str = r#"
role demo.reading: Dimensionless
artifact samples: Axes from "axes.json" rows 2
artifact readings: Table[Dimensionless, Dimensionless] from "values.json" axes samples rows 2
artifact cov: Matrix from "cov.json" axes samples rows 2
measurement observed: Vector[samples, Dimensionless] {
  value readings["v_los"]
  noise gaussian(cov = cov)
}
theory fixed { predict demo.reading = 0 }
claim exact_values: sum(r in readings, r["v_los"]) == 67.90000000000000000001 by exact_rational
claim exact_offsets: sum(r in readings, r["offset"]) == 1/3 - 0.0012 by exact_rational
claim rounded_values: sum(r in readings, r["v_los"]) == 67.9 by exact_rational
compare against_zero: observed ~ fixed accept chi2 <= 10000 by gaussian_ldlt
"#;

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn run(src: &str, artifacts: &[(&str, &str)]) -> Report {
    let mut store = MemoryStore::default();
    for &(path, data) in artifacts {
        store.insert_path(path, digest(data.as_bytes()), data.as_bytes().to_vec());
    }
    check(&[SourceFile::new("authoring.plumb", src)], &store)
}

fn json_run(src: &str, table: &str, matrix: &str) -> Report {
    run(
        src,
        &[
            ("axes.json", AXES),
            ("values.json", table),
            ("cov.json", matrix),
        ],
    )
}

fn diagnostic(report: &Report, code: Code) -> &Diagnostic {
    report
        .diagnostics
        .iter()
        .find(|d| d.code == code)
        .unwrap_or_else(|| panic!("missing {code:?} in {:?}", report.diagnostics))
}

fn assert_help(report: &Report, code: Code, expected: &str) {
    let diag = diagnostic(report, code);
    assert!(diag.help.iter().any(|h| h.contains(expected)), "{diag:?}");
}

#[test]
fn json_decimal_cells_and_covariance_preserve_exact_values_without_axis_digest() {
    let report = json_run(SOURCE, TABLE, MATRIX);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for name in ["exact_values", "exact_offsets"] {
        assert_eq!(
            report.findings[name].disposition.class_key(),
            "conditional_result"
        );
    }
    assert_eq!(
        report.findings["rounded_values"].disposition.class_key(),
        "conflict"
    );
    let comparison = &report.findings["against_zero"];
    assert_eq!(comparison.disposition.class_key(), "compared");
    let expected = plumb::evaluate::num::q_from_str;
    let v = expected("50000000000000000001/100000000000000000000").unwrap();
    let w = expected("337/5").unwrap();
    assert_eq!(
        expected(comparison.measures["chi2"].as_str().unwrap()).unwrap(),
        (&v * &v + &w * &w) * expected("2").unwrap()
    );
}

#[test]
fn loaded_check_accepts_json_without_manual_axis_digests() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for (path, data) in [
        ("entry.plumb", SOURCE),
        ("axes.json", AXES),
        ("values.json", TABLE),
        ("cov.json", MATRIX),
    ] {
        std::fs::write(root.join(path), data).unwrap();
    }
    plumb::runner::lock_dir(root).unwrap();
    let actual = plumb::runner::run_check(
        &root.join("entry.plumb"),
        plumb::runner::RunOptions {
            std_root: plumb::runner::default_std_root().as_deref(),
            ..Default::default()
        },
    )
    .unwrap()
    .report;
    let expected = json_run(SOURCE, TABLE, MATRIX);
    assert!(actual.diagnostics.is_empty(), "{:?}", actual.diagnostics);
    assert_eq!(actual.findings, expected.findings);
}

#[test]
fn json_axis_binding_refuses_wrong_digest_wrong_order_and_nonsquare_matrix() {
    let expected = digest(AXES.as_bytes());
    let insert_digest =
        |digest: &str| TABLE.replacen('{', &format!("{{\"axis_manifest_sha256\":\"{digest}\","), 1);
    let good = json_run(SOURCE, &insert_digest(&expected), MATRIX);
    assert!(good.diagnostics.is_empty(), "{:?}", good.diagnostics);
    let wrong = json_run(SOURCE, &insert_digest(&"0".repeat(64)), MATRIX);
    assert!(wrong.findings.is_empty());
    assert_help(&wrong, Code::ArtifactShapeMismatch, &expected);

    let wrong_order = TABLE.replace(r#""label":"first""#, r#""label":"second""#);
    let wrong = json_run(SOURCE, &wrong_order, MATRIX);
    let mismatch = diagnostic(&wrong, Code::ArtifactShapeMismatch);
    assert!(
        mismatch
            .message
            .contains("data row 1 has `second`, but the manifest has `first`")
    );
    assert!(wrong.findings.is_empty());

    let wrong_order = MATRIX.replace(r#""first","second""#, r#""second","first""#);
    let wrong = json_run(SOURCE, TABLE, &wrong_order);
    assert!(
        diagnostic(&wrong, Code::ArtifactShapeMismatch)
            .message
            .contains("data row 1")
    );
    assert!(wrong.findings.is_empty());

    let ragged = MATRIX.replace("[0.5,0]", "[0.5]");
    let wrong = json_run(SOURCE, TABLE, &ragged);
    assert!(
        diagnostic(&wrong, Code::ArtifactShapeMismatch)
            .message
            .contains("2 rows and 2 columns")
    );
    assert!(wrong.findings.is_empty());
}

#[test]
fn json_rejects_unknown_fields_duplicate_keys_and_invalid_numeric_cells() {
    for (replacement, detail) in [
        (r#""v_los":67.4,"v_los":1"#, "duplicate JSON key `v_los`"),
        (
            r#""v_los":null"#,
            "expected a JSON number or quoted exact value",
        ),
        (
            r#""v_los":true"#,
            "expected a JSON number or quoted exact value",
        ),
        (
            r#""v_los":{}"#,
            "expected a JSON number or quoted exact value",
        ),
        (
            r#""v_los":[]"#,
            "expected a JSON number or quoted exact value",
        ),
        (r#""v_los":NaN"#, "invalid JSON"),
        (r#""v_los":Infinity"#, "invalid JSON"),
        (r#""v_los":01"#, "invalid JSON"),
    ] {
        let table = TABLE.replace(r#""v_los":67.4"#, replacement);
        let report = json_run(SOURCE, &table, MATRIX);
        let diag = diagnostic(&report, Code::InvalidDataArtifact);
        assert!(diag.message.contains(detail), "{diag:?}");
        assert!(report.findings.is_empty());
    }
    let unknown = TABLE.replace(r#""id":"observations""#, r#""id":"observations","extra":0"#);
    let report = json_run(SOURCE, &unknown, MATRIX);
    let diag = diagnostic(&report, Code::InvalidDataArtifact);
    assert!(diag.message.contains("unknown field `extra`"), "{diag:?}");
    assert!(diag.message.contains("line 2"), "{diag:?}");
    assert!(report.findings.is_empty());

    let invalid_number = MATRIX.replace("[0.5,0]", r#"["NaN",0]"#);
    let report = json_run(SOURCE, TABLE, &invalid_number);
    let diag = diagnostic(&report, Code::InvalidDataArtifact);
    assert!(
        diag.message
            .contains("JSON matrix row 1, column 1 requires a finite exact number"),
        "{diag:?}"
    );
    assert_eq!(
        report.findings["against_zero"].disposition.class_key(),
        "blocked"
    );

    let err =
        parse_json_strict::<serde_json::Value>(br#"{"a b":1,"a b":2}"#, "draft.json").unwrap_err();
    assert!(matches!(err, StrictJsonError::DuplicateKey { key, .. } if key == "a b"));
}

#[test]
fn csv_errors_name_columns_and_report_data_row_indices() {
    let src = r#"
role demo.reading: Dimensionless
artifact samples: Axes from "axes.json" rows 2
artifact readings: CSV from "readings.csv" axes samples rows 2 labels "id"
measurement observed: Vector[samples, Dimensionless] { value readings["v_los"] }
"#;
    let csv = "\"id\",\"v_los\",offset\n\"first\",\"67.4\",0\nsecond,68.1,1\n";
    let run_csv = |src: &str, csv: &str| run(src, &[("axes.json", AXES), ("readings.csv", csv)]);
    let good = run_csv(src, csv);
    assert!(good.diagnostics.is_empty(), "{:?}", good.diagnostics);
    for misspelled in ["v_lo", "v_lso"] {
        let typo = run_csv(&src.replace("v_los", misspelled), csv);
        assert_help(&typo, Code::DimensionMismatch, "did you mean `v_los`?");
    }
    let typo = run_csv(&src.replace("v_los", "v_lso"), csv);
    assert_help(
        &typo,
        Code::DimensionMismatch,
        "available columns: `id`, `v_los`, `offset`",
    );

    let label_column = run_csv(&src.replace(r#"labels "id""#, r#"labels "ids""#), csv);
    let diag = diagnostic(&label_column, Code::InvalidDataArtifact);
    assert!(diag.message.contains("did you mean `id`?"), "{diag:?}");
    assert!(diag.message.contains("available columns"), "{diag:?}");

    let swapped = "id,v_los,offset\nsecond,68.1,1\nfirst,67.4,0\n";
    let mismatch = run_csv(src, swapped);
    let diag = diagnostic(&mismatch, Code::ArtifactShapeMismatch);
    assert!(
        diag.message.contains("CSV row 1 label `second`"),
        "{diag:?}"
    );
    assert!(diag.message.contains("coordinate `first`"), "{diag:?}");
    assert_help(&mismatch, Code::ArtifactShapeMismatch, "`labels`");

    let objects = AXES
        .replace(r#""id":"second""#, r#""id":"second","object":"SN2""#)
        .replace(r#""id":"first""#, r#""id":"first","object":"SN1""#);
    let object_src = src.replace(r#"labels "id""#, r#"labels "id" objects "sn""#);
    let mismatch = run(
        &object_src,
        &[
            ("axes.json", &objects),
            (
                "readings.csv",
                "id,v_los,sn\nfirst,67.4,SN1\nsecond,68.1,SN3\n",
            ),
        ],
    );
    let diag = diagnostic(&mismatch, Code::ArtifactShapeMismatch);
    assert!(
        diag.message.contains("CSV row 2 object `SN3`") && diag.message.contains("object `SN2`"),
        "{diag:?}"
    );
    assert_help(&mismatch, Code::ArtifactShapeMismatch, "`objects`");

    let wrong_count = run_csv(src, "id,v_los,offset\nfirst,67.4,0\n");
    let diag = diagnostic(&wrong_count, Code::RowCountMismatch);
    assert!(
        diag.message
            .contains("declares `rows 2`, but `readings.csv` contains 1 row"),
        "{diag:?}"
    );
    assert_help(
        &wrong_count,
        Code::RowCountMismatch,
        "replace `rows 2` with `rows 1`",
    );
    let wrong_count = json_run(
        &SOURCE.replace("axes samples rows 2", "axes samples rows 3"),
        TABLE,
        MATRIX,
    );
    assert_help(
        &wrong_count,
        Code::RowCountMismatch,
        "replace `rows 3` with `rows 2`",
    );
}

#[test]
fn authoring_diagnostics_keep_codes_and_suggest_concrete_fixes() {
    for (src, code, hint) in [
        (
            "claim sanity: 1 Km/s == 1 km/s by exact_rational",
            Code::UnknownUnit,
            "did you mean `km`?",
        ),
        (
            "claim sanity: 1 km/s/mpc == 1 km/s/Mpc by exact_rational",
            Code::UnknownUnit,
            "did you mean `Mpc`?",
        ),
        (
            "assumption stat.reading: StatisticModel",
            Code::UnknownAssumptionKind,
            "did you mean `StatisticalModel`?",
        ),
        (
            "import std.cosmology.flr",
            Code::UnknownImport,
            "did you mean `std.cosmology.flrw`?",
        ),
        (
            "role demo.velocity: km/s\nmeasurement reading: demo.velocit = 1 +- 0.5 km/s",
            Code::UnresolvedName,
            "did you mean `demo.velocity`?",
        ),
        (
            "def reference: Dimensionless = 1\nclaim sanity: referenc == 1 by exact_rational",
            Code::UnresolvedName,
            "did you mean `reference`?",
        ),
        (
            "theory fixed { param amplitude }\nclaim sanity: fixed.amplitud == 1 by exact_rational",
            Code::UnresolvedName,
            "did you mean `fixed.amplitude`?",
        ),
        (
            "claim sanity: 1 == 1 by gaussian_ldlt",
            Code::MethodGoalMismatch,
            "`by exact_rational`",
        ),
        (
            "role demo.x: m\nmeasurement reading: demo.x = 1 +- 1 m\ntheory fixed { predict demo.x = 1 m }\ncompare sanity: reading ~ fixed by exact_rational",
            Code::MethodGoalMismatch,
            "`by bounded_gaussian`",
        ),
        (
            "role demo.x: Dimensionless\nassumption model.atoms: PhysicalOntology\nmeasurement reading: demo.x = 1 +- 1 assuming model.atoms",
            Code::OntologyInMeasurement,
            "conditioned on model requires model.atoms",
        ),
    ] {
        assert_help(&run(src, &[]), code, hint);
    }
    let report = run("claim sanity: 1 m == 1 s by exact_rational", &[]);
    let diag = diagnostic(&report, Code::DimensionMismatch);
    assert!(
        diag.message.contains("length") && diag.message.contains("time"),
        "{diag:?}"
    );
    assert_eq!(
        did_you_mean_many("readng", ["demo.reading", "readings", "reading", "reading"]),
        ["reading", "readings", "demo.reading"]
    );
}

#[test]
fn short_unit_typos_only_suggest_case_corrections() {
    let report = run("claim sanity: 5 x == 5 by exact_rational", &[]);
    let diag = diagnostic(&report, Code::UnknownUnit);
    assert!(
        diag.help.iter().all(|hint| !hint.contains("did you mean")),
        "{diag:?}"
    );
    assert_help(&report, Code::UnknownUnit, "insert `*`");
    assert_help(
        &report,
        Code::UnknownUnit,
        "run `plumb list units` or `plumb doc language`",
    );
    assert_eq!(diag.fix.as_ref().unwrap().replacement, " * ");

    let report = run("claim sanity: 10 hz == 10 Hz by exact_rational", &[]);
    assert_help(&report, Code::UnknownUnit, "did you mean `Hz`?");
}

#[test]
fn candidate_namespace_help_spells_out_the_rewritten_path() {
    let candidate = SourceFile::new(
        "candidate.plumb",
        "assumption foo.bar: MathematicalPremise\ntheory proposal {}\n",
    );
    let report = audit_with_modules(
        &[candidate],
        &BTreeMap::new(),
        &MemoryStore::default(),
        "proposal",
        "frozen",
        None,
    );
    assert_help(
        &report,
        Code::CandidateAssumptionNamespace,
        "rename `foo.bar` to `foo.cand.bar`",
    );
}
