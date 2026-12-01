use crate::support::fixtures::repo_root;
use plumb::domain::json::parse_json_strict;
use serde_json::{Value, json};
use std::{fs, process::Command};

fn read(path: &str) -> Value {
    parse_json_strict(&fs::read(repo_root().join(path)).unwrap(), path).unwrap()
}

// Interpret only the keywords in the lock and parity schemas. Fail on a new
// keyword or pattern so future constraints cannot silently go untested.
fn matches(value: &Value, schema: &Value, root: &Value) -> bool {
    if let Some(allowed) = schema.as_bool() {
        return allowed;
    }
    let has_type = |ty: &Value| match ty.as_str().unwrap() {
        "object" => value.is_object(),
        "array" => value.is_array(),
        "string" => value.is_string(),
        "integer" => value.is_i64() || value.is_u64(),
        "null" => value.is_null(),
        other => panic!("unsupported type {other}"),
    };
    schema
        .as_object()
        .unwrap()
        .iter()
        .all(|(key, rule)| match key.as_str() {
            "$schema" | "$id" | "title" | "$defs" => true,
            "$ref" => {
                let pointer = rule.as_str().unwrap().strip_prefix('#').unwrap();
                matches(value, root.pointer(pointer).unwrap(), root)
            }
            "type" => match rule.as_array() {
                Some(types) => types.iter().any(has_type),
                None => has_type(rule),
            },
            "const" => value == rule,
            "enum" => rule.as_array().unwrap().contains(value),
            "required" => rule
                .as_array()
                .unwrap()
                .iter()
                .all(|k| value.get(k.as_str().unwrap()).is_some()),
            "properties" => rule
                .as_object()
                .unwrap()
                .iter()
                .all(|(k, sub)| value.get(k).is_none_or(|v| matches(v, sub, root))),
            "additionalProperties" => value.as_object().is_none_or(|fields| {
                fields
                    .iter()
                    .all(|(k, v)| schema["properties"].get(k).is_some() || matches(v, rule, root))
            }),
            "items" => value
                .as_array()
                .is_none_or(|a| a.iter().all(|v| matches(v, rule, root))),
            "minItems" => value
                .as_array()
                .is_none_or(|a| a.len() as u64 >= rule.as_u64().unwrap()),
            "minimum" => {
                !value.is_number() || value.as_u64().is_some_and(|n| n >= rule.as_u64().unwrap())
            }
            "maximum" => {
                !value.is_number() || value.as_u64().is_some_and(|n| n <= rule.as_u64().unwrap())
            }
            "pattern" => {
                assert_eq!(rule, "^[a-f0-9]{64}$");
                value.as_str().is_some_and(|s| {
                    s.len() == 64
                        && s.bytes()
                            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
                })
            }
            other => panic!("unsupported schema keyword {other}"),
        })
}

#[test]
fn shipped_lockfiles_match_schema() {
    let schema = read("schemas/v1/lock.schema.json");
    for path in ["std/lock.json", "examples/plumb.lock"] {
        let mut lock = read(path);
        assert!(matches(&lock, &schema, &schema), "{path}");
        let module = lock["modules"]
            .as_object_mut()
            .unwrap()
            .values_mut()
            .next()
            .unwrap();
        module["sha256"] = json!("A".repeat(64));
        assert!(!matches(&lock, &schema, &schema), "{path}: malformed hash");
    }
}

#[test]
fn live_parity_report_matches_schema() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("referee.plumb"),
        r#"role demo.reading : Dimensionless
measurement obs : demo.reading = 1 +- 1
scope calibration {
  check reading: obs accept chi2 <= 1
  open unmeasured "No observation"
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("candidate.plumb"),
        r#"import referee
theory model {
  x in [0, 10]
  predict demo.reading = x
}
"#,
    )
    .unwrap();
    plumb::runner::lock_dir(dir.path()).unwrap();
    fs::write(dir.path().join("points.json"), r#"[{"x":"1"},{"x":"5"}]"#).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(dir.path())
        .args([
            "parity",
            "candidate.plumb",
            "--json",
            "--theory",
            "model",
            "--scope",
            "calibration",
            "--points",
            "points.json",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut report: Value = parse_json_strict(&output.stdout, "parity stdout").unwrap();
    let schema = read("schemas/v1/parity.schema.json");
    assert!(matches(&report, &schema, &schema), "{report}");
    let block = "/points/1/blocks/calibration::reading";
    assert_eq!(report.pointer(block).unwrap()["disposition"], "conflict");
    for (field, invalid) in [
        ("chi2", json!(16)),
        ("disposition", json!("unknown")),
        ("unexpected", json!(true)),
    ] {
        let mut changed = report.clone();
        changed.pointer_mut(block).unwrap()[field] = invalid;
        assert!(!matches(&changed, &schema, &schema), "{field}");
    }
    report["points"][0].as_object_mut().unwrap().remove("index");
    assert!(!matches(&report, &schema, &schema));
}
