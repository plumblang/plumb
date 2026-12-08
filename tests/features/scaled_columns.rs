use plumb::check::{MemoryStore, Report, check};
use plumb::domain::{Disposition, RefusalReason};
use plumb::syntax::diag::Code;
use plumb::syntax::parser::{format, parse};
use plumb::syntax::span::SourceFile;
use serde_json::json;
use sha2::{Digest, Sha256};

const SOURCE: &str = r#"
role trace.sample: m
artifact ax: Axes from "axes.json"
artifact readings: Table[Dimensionless, 1e-2 m, 1e-3 1/s, 1e-9 Dimensionless] from "readings.json" axes ax
artifact csv_readings: CSV[Dimensionless, 1e-2 m, 1e-3 1/s, 1e-9 Dimensionless] from "readings.csv" axes ax layout table
artifact cov: Matrix[1e-4 m^2] from "cov.json" axes ax
artifact precision: Matrix[1e4 m^-2] from "precision.json" axes ax

def lookup(where: Dimensionless) = where * 2
claim selected: lookup(r in readings where r["host"] == 9, r["distance"]) == 2.1 m
  expect conditional_result
  by exact_rational
claim indexed: readings[0]["distance"] == csv_readings[0]["distance"] == 1.9 m
  expect conditional_result
  by exact_rational
claim reciprocal: csv_readings[2]["rate"] == 2e-2 1/s
  expect conditional_result
  by exact_rational
claim folded: sum(r in csv_readings, r["tiny"]) == 15e-9
  expect conditional_result
  by exact_rational
claim interpolated: interp_linear(readings, "distance", "rate", 1.95 m) == 7.5e-3 1/s
  expect conditional_result
  by exact_rational
claim monotone: forall d in [1.9 m, 2 m], 5e-3 1/s <= interp_monotone(readings, "distance", "rate", d) <= 1e-2 1/s
  expect conditional_result
  by interval_enclosure
claim covariance_entry: cov[1][1] == 1e-2 m^2
  expect conditional_result
  by exact_rational
claim precision_entry: precision[2][2] == 1e2 m^-2
  expect conditional_result
  by exact_rational
claim printed: readings[0]["distance"] == 190 m
  expect conflict exact_witness
  by exact_rational

measurement seen: Vector[ax, m] {
  value readings["distance"]
  noise gaussian(cov = cov)
}
measurement seen_precision: Vector[ax, m] {
  value csv_readings["distance"]
  noise gaussian(precision = precision)
}
measurement seen_masked: Vector[ax, m] {
  value readings["distance"]
  select mask covariate readings["tiny"] > 4.5e-9
  noise gaussian(cov = cov)
}
theory flat { predict trace.sample = 2 m }
compare covariance: seen ~ flat accept chi2 == 2
  expect compared by gaussian_ldlt
compare inverse: seen_precision ~ flat accept chi2 == 2
  expect compared by gaussian_ldlt
compare masked: seen_masked ~ flat accept chi2 == 1
  expect compared by gaussian_ldlt
compare tight: seen ~ flat accept chi2 <= 1
  expect conflict by gaussian_ldlt
"#;

fn store() -> MemoryStore {
    let mut store = MemoryStore::default();
    let mut pin = |path: &str, bytes: Vec<u8>| {
        let hash = format!("{:x}", Sha256::digest(&bytes));
        store.insert_path(path, &hash, bytes);
        hash
    };
    let items = ["a", "b", "c"]
        .map(|id| json!({"id": id, "role": "trace.sample", "unit": "m", "coordinate": ""}));
    let axis = pin(
        "axes.json",
        json!({"schema_version": "plumb.axis_manifest/v1", "id": "rows", "items": items})
            .to_string()
            .into_bytes(),
    );
    pin(
        "readings.json",
        json!({
            "schema_version": "plumb.table/v1",
            "id": "readings",
            "axis_manifest_sha256": axis,
            "columns": ["host", "distance", "rate", "tiny"],
            "rows": [
                {"label": "a", "values": {"host": "7", "distance": "190", "rate": "5", "tiny": "4"}},
                {"label": "b", "values": {"host": "8", "distance": "200", "rate": "10", "tiny": "5"}},
                {"label": "c", "values": {"host": "9", "distance": "210", "rate": "20", "tiny": "6"}}
            ]
        })
        .to_string()
        .into_bytes(),
    );
    pin(
        "readings.csv",
        b"host,distance,rate,tiny\n7,190,5,4\n8,200,10,5\n9,210,20,6\n".to_vec(),
    );
    for (path, diagonal) in [("cov.json", "100"), ("precision.json", "1/100")] {
        let entries: Vec<Vec<&str>> = (0..3)
            .map(|i| {
                (0..3)
                    .map(|j| if i == j { diagonal } else { "0" })
                    .collect()
            })
            .collect();
        pin(
            path,
            json!({
                "schema_version": "plumb.matrix/v1",
                "id": path,
                "axis_manifest_sha256": axis,
                "labels": ["a", "b", "c"],
                "includes": [],
                "entries": entries
            })
            .to_string()
            .into_bytes(),
        );
    }
    store
}

fn checked(source: &str) -> Report {
    let report = check(&[SourceFile::new("scaled.plumb", source)], &store());
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    for (name, passed) in &report.expectations {
        assert!(*passed, "{name}: {:#?}", report.findings.get(name));
    }
    report
}

#[test]
fn scaled_columns_read_exact_physical_quantities() {
    let report = checked(SOURCE);
    assert_eq!(report.expectations.len(), 13);

    let file = SourceFile::new("scaled.plumb", SOURCE);
    let formatted = format(&parse(&file).module, &file);
    assert!(formatted.contains("Table[Dimensionless, 1e-2 m, 1e-3 1/s, 1e-9 Dimensionless]"));
    assert!(formatted.contains("Matrix[1e4 m^-2]"));
    assert_eq!(checked(&formatted).ir_sha256, report.ir_sha256);

    let respelled = SOURCE.replacen("1e-2 m, 1e-3 1/s", "0.01 m, 0.001 1/s", 1);
    assert_eq!(checked(&respelled).ir_sha256, report.ir_sha256);
}

#[test]
fn a_csv_covariance_refuses_an_element_scale_it_cannot_apply_exactly() {
    let mut store = store();
    let bytes = b"100,0,0\n0,100,0\n0,0,100\n".to_vec();
    store.insert_path("cov.csv", format!("{:x}", Sha256::digest(&bytes)), bytes);
    let source = SOURCE
        .replace(
            r#"cov: Matrix[1e-4 m^2] from "cov.json" axes ax"#,
            r#"cov: CSV[1e-4 m^2] from "cov.csv" axes ax, ax layout matrix"#,
        )
        .replace("cov[1][1] == 1e-2 m^2", "precision[1][1] == 1e2 m^-2");
    let report = check(&[SourceFile::new("scaled.plumb", &source)], &store);
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    assert!(
        matches!(&report.findings["covariance"].disposition, Disposition::Blocked { reason, .. }
            if *reason == RefusalReason::Unsupported),
        "{:?}",
        report.findings["covariance"]
    );
    let wrong = source.replace("CSV[1e-4 m^2]", "CSV[1e-4 m]");
    let report = check(&[SourceFile::new("scaled.plumb", wrong)], &store);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch),
        "{:#?}",
        report.diagnostics
    );
}

#[test]
fn the_scale_enters_the_ir_digest_and_every_read() {
    let baseline = checked(SOURCE).ir_sha256;
    let rescaled = SOURCE.replacen("1e-2 m, 1e-3 1/s", "1e-1 m, 1e-3 1/s", 1);
    let report = check(&[SourceFile::new("scaled.plumb", rescaled)], &store());
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    assert_ne!(report.ir_sha256, baseline);
    assert_eq!(
        report.findings["selected"].disposition.class_key(),
        "conflict"
    );
}
