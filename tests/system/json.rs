use crate::support::fixtures::{data_files, matrix, repo_root, sha256_hex};
use crate::support::oracle::is_spd;
use plumb::domain::json::{StrictJsonError, parse_json_strict};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;

const AXES: &str = "plumb.axis_manifest/v1";
const TABLE: &str = "plumb.table/v1";
const MATRIX: &str = "plumb.matrix/v1";

fn keys(v: &Value) -> BTreeSet<&str> {
    v.as_object()
        .map(|o| o.keys().map(String::as_str).collect())
        .unwrap_or_default()
}

fn is_exact_decimal(s: &str) -> bool {
    let body = s.strip_prefix('-').unwrap_or(s);
    let (int, frac) = body.split_once('.').unwrap_or((body, "1"));
    let int_ok = int == "0"
        || (!int.is_empty() && !int.starts_with('0') && int.bytes().all(|b| b.is_ascii_digit()));
    int_ok && !frac.is_empty() && frac.bytes().all(|b| b.is_ascii_digit()) && s != "-0"
}

fn strings(v: &Value) -> Vec<&str> {
    v.as_array()
        .expect("expected an array")
        .iter()
        .map(|s| s.as_str().expect("expected a string"))
        .collect()
}

fn parsed_artifacts() -> BTreeMap<String, (String, Value)> {
    data_files()
        .into_iter()
        .filter(|(name, _)| name.ends_with(".json"))
        .map(|(name, bytes)| {
            let value: Value =
                parse_json_strict(&bytes, &name).unwrap_or_else(|e| panic!("{name}: {e}"));
            (name, (sha256_hex(&bytes), value))
        })
        .collect()
}

#[test]
fn duplicate_json_keys_are_rejected() {
    let err = parse_json_strict::<Value>(br#"{"a": 1, "a": 2}"#, "dup.json")
        .expect_err("duplicate keys must be rejected");
    assert!(matches!(err, StrictJsonError::DuplicateKey { key, .. } if key == "a"));
}

#[test]
fn example_artifacts_follow_the_locked_byte_schemas() {
    let artifacts = parsed_artifacts();
    assert!(!artifacts.is_empty());
    let manifests: BTreeMap<&str, Vec<&str>> = artifacts
        .values()
        .filter(|(_, v)| v["schema_version"] == AXES)
        .map(|(sha, v)| {
            let ids = v["items"]
                .as_array()
                .unwrap()
                .iter()
                .map(|i| i["id"].as_str().unwrap())
                .collect();
            (sha.as_str(), ids)
        })
        .collect();

    for (name, (_, v)) in &artifacts {
        let schema = v["schema_version"]
            .as_str()
            .unwrap_or_else(|| panic!("{name}: no schema_version"));
        match schema {
            AXES => {
                assert_eq!(
                    keys(v),
                    BTreeSet::from(["schema_version", "id", "items"]),
                    "{name}"
                );
                let mut seen = BTreeSet::new();
                for item in v["items"].as_array().unwrap() {
                    assert_eq!(
                        keys(item),
                        BTreeSet::from(["id", "role", "unit", "coordinate"]),
                        "{name}"
                    );
                    assert!(
                        seen.insert(item["id"].as_str().unwrap()),
                        "{name}: duplicate axis id"
                    );
                }
            }
            TABLE => {
                assert_eq!(
                    keys(v),
                    BTreeSet::from([
                        "schema_version",
                        "id",
                        "axis_manifest_sha256",
                        "columns",
                        "rows"
                    ]),
                    "{name}"
                );
                let axis = manifests
                    .get(v["axis_manifest_sha256"].as_str().unwrap())
                    .unwrap_or_else(|| panic!("{name}: axis_manifest_sha256 names no manifest"));
                let columns: BTreeSet<&str> = strings(&v["columns"]).into_iter().collect();
                let rows = v["rows"].as_array().unwrap();
                let labels: Vec<&str> = rows.iter().map(|r| r["label"].as_str().unwrap()).collect();
                assert_eq!(&labels, axis, "{name}: rows must follow the axis order");
                for row in rows {
                    assert_eq!(keys(row), BTreeSet::from(["label", "values"]), "{name}");
                    assert_eq!(keys(&row["values"]), columns, "{name}");
                    for cell in row["values"].as_object().unwrap().values() {
                        assert!(
                            is_exact_decimal(cell.as_str().unwrap()),
                            "{name}: `{cell}` is not an exact decimal"
                        );
                    }
                }
            }
            MATRIX => {
                assert_eq!(
                    keys(v),
                    BTreeSet::from([
                        "schema_version",
                        "id",
                        "axis_manifest_sha256",
                        "labels",
                        "includes",
                        "entries"
                    ]),
                    "{name}"
                );
                let axis = manifests
                    .get(v["axis_manifest_sha256"].as_str().unwrap())
                    .unwrap_or_else(|| panic!("{name}: axis_manifest_sha256 names no manifest"));
                assert_eq!(
                    &strings(&v["labels"]),
                    axis,
                    "{name}: labels must follow the axis order"
                );
                strings(&v["includes"]);
                let rows = v["entries"].as_array().unwrap();
                assert_eq!(
                    rows.len(),
                    axis.len(),
                    "{name}: matrix must be square on its axis"
                );
                for row in rows {
                    let cells = strings(row);
                    assert_eq!(cells.len(), axis.len(), "{name}: ragged matrix");
                    assert!(
                        cells.iter().all(|c| is_exact_decimal(c)),
                        "{name}: non-exact entry"
                    );
                }
            }
            other => panic!("{name}: unknown schema `{other}`"),
        }
    }
}

#[test]
fn example_covariances_are_symmetric_positive_definite() {
    let mut n = 0;
    for (name, (_, v)) in parsed_artifacts() {
        if v["schema_version"] == MATRIX {
            assert!(
                is_spd(&matrix(&v)),
                "{name} must be symmetric positive definite"
            );
            n += 1;
        }
    }
    assert!(n >= 2);
}

#[test]
fn std_and_examples_lockfiles_are_strict_json() {
    let root = repo_root();
    for rel in ["std/lock.json", "examples/plumb.lock"] {
        let bytes = fs::read(root.join(rel)).unwrap_or_else(|e| panic!("{rel}: {e}"));
        parse_json_strict::<Value>(&bytes, rel).unwrap_or_else(|e| panic!("{rel}: {e}"));
    }
}
