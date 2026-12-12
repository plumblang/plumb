use plumb::check::{MemoryStore, check_with_modules};
use plumb::domain::{Disposition, Finding, RefusalReason};
use plumb::syntax::span::{FileId, SourceFile};
use serde_json::json;
use std::collections::BTreeMap;

fn probe(reading: &str, repeat: &str) -> Finding {
    let mut store = MemoryStore::default();
    let items = ["a", "b"].map(|id| {
        json!({
            "id": id, "role": "lab.signal", "unit": "1", "coordinate": ""
        })
    });
    let axes = store.insert_hashed(
        "axis.json",
        json!({
            "schema_version": "plumb.axis_manifest/v1", "id": "axis", "items": items
        })
        .to_string()
        .into_bytes(),
    );
    let data = json!({
        "schema_version": "plumb.table/v1", "id": "sensor", "axis_manifest_sha256": axes,
        "columns": ["v", "z"],
        "rows": [
            {"label": "a", "values": {"v": "4", "z": "1"}},
            {"label": "b", "values": {"v": "4", "z": "3"}}
        ]
    })
    .to_string();
    let digest = store.insert_hashed("samples.json", data.as_bytes());
    store.pin_path("mirror.json", digest);
    store.insert_hashed("other.json", data.replace("sensor", "other").into_bytes());
    let sensor = format!(
        r#"
role lab.signal: Dimensionless
artifact ax: Axes from "axis.json"
artifact samples: Table[Dimensionless, Dimensionless] from "samples.json" axes ax
artifact mirror: Table[Dimensionless, Dimensionless] from "mirror.json" axes ax
artifact other: Table[Dimensionless, Dimensionless] from "other.json" axes ax
artifact scaled: Table[2 Dimensionless, Dimensionless] from "mirror.json" axes ax
artifact timed: Table[s, Dimensionless] from "mirror.json" axes ax
table local(v)
  | first => 4
  | second => 4
assumption ontology.instrument: PhysicalOntology "Sensor law."
assumption stat.fit: StatisticalModel "Original noise."
def reading = {reading}
inference anchor: lab.signal = reading +- 10 {{
  assuming stat.fit
  conditioned on physical_model requires ontology.instrument
}}
"#
    );
    let entry = format!(
        r#"
import sensor (lab.signal, anchor, reading, mirror, other, scaled, timed, local)
def relay(x) = (x + x) / 2
inference datum: lab.signal = ({repeat}) +- 1
theory zero {{ predict lab.signal = 0 }}
compare result: datum ~ zero accept chi2 <= 9 by gaussian_ldlt
"#
    );
    let library = BTreeMap::from([(
        "sensor".into(),
        SourceFile::with_id(FileId(1), "sensor.plumb", sensor),
    )]);
    let mut report = check_with_modules(&[SourceFile::new("probe.plumb", entry)], &library, &store);
    assert!(
        report.diagnostics.is_empty(),
        "{repeat}: {:?}",
        report.diagnostics
    );
    report.findings.remove("result").unwrap()
}

#[track_caller]
fn refused(reading: &str, repeat: &str) {
    let f = probe(reading, repeat);
    assert!(
        matches!(&f.disposition, Disposition::Blocked {
            reason: RefusalReason::CircularCalibration, blocked_by: Some(owner), ..
        } if owner == "anchor"),
        "{repeat}: {f:?}"
    );
    assert!(f.assumptions.contains("ontology.instrument"));
    assert!(f.assumptions.contains("stat.fit"));
    assert!(!f.measures.keys().any(|key| key.starts_with("chi2")));
}

#[track_caller]
fn scored(reading: &str, repeat: &str, verdict: &str, score: &str) {
    let f = probe(reading, repeat);
    assert_eq!(f.disposition.class_key(), verdict, "{repeat}: {f:?}");
    assert_eq!(f.measures["chi2"], score, "{repeat}");
    assert!(!f.assumptions.contains("ontology.instrument"));
    assert!(!f.assumptions.contains("stat.fit"));
}

#[test]
fn indexed_cells_retain_their_physical_row_column_and_source() {
    let cell = r#"samples[0]["v"]"#;
    for expr in [
        r#"mirror[0]["v"]"#,
        r#"let i = 1 - 1 in relay(mirror[i]["v"])"#,
        r#"scaled[0]["v"] / 2"#,
    ] {
        refused(cell, expr);
    }
    scored(cell, r#"mirror[1]["v"]"#, "conflict", "16");
    scored(cell, r#"mirror[0]["z"]"#, "compared", "1");
    scored(cell, r#"scaled[0]["v"]"#, "conflict", "64");
    scored(cell, r#"timed[0]["v"] / (1 s)"#, "conflict", "16");
    refused(r#"local[0]["v"]"#, r#"local[0]["v"]"#);
    scored(r#"local[0]["v"]"#, r#"local[1]["v"]"#, "conflict", "16");
}

#[test]
fn multi_cell_statistics_require_the_same_inputs_and_coefficients() {
    let pair = r#"samples[0]["z"] + samples[1]["z"]"#;
    refused(pair, r#"mirror[1]["z"] + mirror[0]["z"]"#);
    refused(pair, r#"sum(i in range(0, len(mirror)), mirror[i]["z"])"#);
    scored(pair, r#"mirror[0]["z"] + other[1]["z"]"#, "conflict", "16");
    scored(pair, r#"4 * mirror[0]["z"]"#, "conflict", "16");
    scored(
        r#"samples[0]["v"] - samples[0]["v"] + 4"#,
        r#"mirror[1]["v"] - mirror[1]["v"] + 4"#,
        "conflict",
        "16",
    );
}

#[test]
fn only_a_complete_unrolling_reproduces_a_column_sum() {
    let total = r#"sum(r in samples, r["v"])"#;
    refused(total, r#"mirror[1]["v"] + mirror[0]["v"]"#);
    refused(
        r#"samples[0]["z"] + samples[1]["z"]"#,
        r#"sum(s in mirror, 2 * s["z"]) / 2"#,
    );
    scored(total, r#"2 * mirror[0]["v"]"#, "conflict", "64");
    scored(total, r#"mirror[0]["v"] + other[1]["v"]"#, "conflict", "64");
    scored(
        r#"sum(r in samples, r["z"])"#,
        r#"mirror[0]["z"]"#,
        "compared",
        "1",
    );
    scored(
        r#"samples[0]["v"] - samples[0]["v"] + 4"#,
        r#"sum(s in mirror, s["v"]) - mirror[0]["v"] - mirror[1]["v"] + 4"#,
        "conflict",
        "16",
    );
}

#[test]
fn nested_lookups_distinguish_the_enclosing_row_from_the_matched_row() {
    let reading = r#"sum(r in samples, lookup(s in samples where s["z"] == 1, r["v"]))"#;
    refused(
        reading,
        r#"sum(x in mirror, lookup(y in mirror where y["z"] == 1, x["v"]))"#,
    );
    scored(
        reading,
        r#"sum(x in mirror, lookup(y in mirror where y["z"] == 1, y["v"]))"#,
        "conflict",
        "64",
    );
}

#[test]
fn lookup_identity_includes_both_the_query_and_the_result_expression() {
    let reading = r#"lookup(r in samples where r["z"] == 1, r["v"])"#;
    refused(
        reading,
        r#"lookup(s in mirror where s["z"] == 1, relay(s["v"]))"#,
    );
    refused(
        reading,
        r#"lookup(s in mirror where s["z"] == 1, 2 * s["v"]) / 2"#,
    );
    for expr in [
        r#"lookup(s in mirror where s["z"] == 3, s["v"])"#,
        r#"lookup(s in mirror where s["z"] < 2, s["v"])"#,
        r#"lookup(s in mirror where s["z"] < 2, 2 * s["v"]) / 2"#,
        r#"lookup(s in mirror where s["z"] == 1, 4 * s["z"])"#,
        r#"mirror[0]["v"]"#,
    ] {
        scored(reading, expr, "conflict", "16");
    }
    scored(
        reading,
        r#"lookup(s in mirror where s["z"] == 1, s["z"])"#,
        "compared",
        "1",
    );
}

#[test]
fn identity_analysis_does_not_authorise_invalid_selections() {
    for expr in [
        r#"mirror[2]["v"]"#,
        r#"mirror[1/2]["v"]"#,
        r#"lookup(s in mirror where s["v"] == 4, s["z"])"#,
        r#"lookup(s in mirror where s["z"] == 0, s["v"])"#,
        r#"sum(s in mirror, 2 * s["v"] / (s["z"] - 1)) / 2"#,
    ] {
        let f = probe(r#"samples[0]["v"]"#, expr);
        assert!(
            matches!(
                f.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ..
                }
            ),
            "{expr}: {f:?}"
        );
        assert!(!f.measures.contains_key("chi2"));
    }
}

#[test]
fn finite_sums_keep_their_identity_across_exact_linear_rewrites() {
    let total = r#"sum(r in samples, r["z"])"#;
    for expr in [
        r#"sum(s in mirror, 2 * s["z"]) / 2"#,
        r#"sum(s in mirror, s["z"] + s["z"]) / 2"#,
        r#"-3 * sum(s in mirror, relay(s["z"]) / -3)"#,
    ] {
        refused(total, expr);
    }
    refused(
        r#"sum(r in samples, r["v"] + r["z"])"#,
        r#"sum(s in mirror, s["v"]) + sum(t in mirror, t["z"])"#,
    );
    refused(
        r#"sum(r in samples, r["v"])"#,
        r#"sum(s in scaled, s["v"]) / 2"#,
    );
    refused(
        r#"sum(r in samples, r["v"] / r["z"])"#,
        r#"sum(s in mirror, 2 * s["v"] / s["z"]) / 2"#,
    );
}

#[test]
fn changing_a_weight_moment_or_product_still_changes_the_statistic() {
    let total = r#"sum(r in samples, r["z"])"#;
    scored(total, r#"sum(s in mirror, s["z"]) / 2"#, "compared", "4");
    scored(
        total,
        r#"sum(s in mirror, s["z"]^2) * 2/5"#,
        "conflict",
        "16",
    );
    scored(
        r#"prod(r in samples, r["z"])"#,
        r#"prod(s in mirror, 2 * s["z"]) / 2"#,
        "conflict",
        "36",
    );
}
