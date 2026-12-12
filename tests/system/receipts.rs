use crate::support::fixtures::repo_root;
use plumb::runner::{RunOptions, default_std_root, load_receipt, run_check};
use tempfile::tempdir;

const RECEIPT_SCHEMA: &str = include_str!("../../schemas/v1/receipt.schema.json");

#[test]
fn locked_attempt_binds_compiler_lock_and_audit_inputs() {
    use plumb::evidence::{sha256_file, sha256_hex};
    use plumb::runner::{AuditSelection, BUILD_ID, lock_dir, run_audit};
    use serde_json::json;
    use std::fs;

    let tmp = tempdir().unwrap();
    let target = tmp.path().join("model.plumb");
    let fix = tmp.path().join("fix.json");
    fs::write(
        &target,
        r#"theory light_time {
  param offset in [-1, 1]
  predict gravity.ppn_gamma_minus_one = offset assuming regime.ppn_metric
}"#,
    )
    .unwrap();
    fs::write(&fix, r#"{"offset":"0"}"#).unwrap();
    let (lock, _) = lock_dir(tmp.path()).unwrap();
    let run = run_audit(
        &target,
        AuditSelection {
            theory: Some("light_time"),
            scope: Some("std.gravity.cassini"),
            witness: None,
        },
        RunOptions {
            locked: true,
            fix: Some(&fix),
            ..Default::default()
        },
    )
    .unwrap();
    let receipt = serde_json::to_value(run.receipt).unwrap();
    assert!(receipt_matches_schema(&receipt));
    let envelope = &receipt["envelope"];
    assert_eq!(envelope["build_id"], BUILD_ID);
    assert_eq!(
        envelope["compiler_sha256"],
        sha256_file(&std::env::current_exe().unwrap()).unwrap().0
    );
    assert_eq!(
        envelope["workspace_lock_sha256"],
        sha256_hex(&fs::read(lock).unwrap())
    );
    assert_eq!(
        envelope["audit"],
        json!({
            "theory":"light_time", "scope":"std.gravity.cassini", "fix_sha256":sha256_hex(&fs::read(fix).unwrap())
        })
    );
    let path = tmp.path().join("receipt.json");
    for (field, forged) in [
        (
            "/envelope/build_id",
            format!("{}:{}", env!("CARGO_PKG_VERSION"), "f".repeat(64)),
        ),
        ("/envelope/compiler_sha256", "0".repeat(64)),
        ("/envelope/workspace_lock_sha256", "1".repeat(64)),
        ("/envelope/audit/theory", "other".into()),
        ("/envelope/audit/fix_sha256", "2".repeat(64)),
    ] {
        let mut edited = receipt.clone();
        *edited.pointer_mut(field).unwrap() = forged.into();
        fs::write(&path, serde_json::to_vec(&edited).unwrap()).unwrap();
        let err = load_receipt(&path).unwrap_err();
        assert!(
            err.to_string().contains("receipt digest mismatch"),
            "{field}: {err}"
        );
    }

    let array = json!([receipt["schema_version"], envelope, receipt["body"]]);
    fs::write(&path, serde_json::to_vec(&array).unwrap()).unwrap();
    assert_eq!(load_receipt(&path).unwrap_err().exit_code(), 2);
}

#[test]
fn receipt_is_written_atomically_and_refuses_overwrite() {
    let root = repo_root();
    let dir = tempdir().unwrap();
    let attempt = dir.path().join("attempt-1");
    let target = root.join("examples/cosmology/desi_bao.plumb");

    let run = run_check(
        &target,
        RunOptions {
            std_root: default_std_root().as_deref(),
            out_dir: Some(&attempt),
            ..RunOptions::default()
        },
    )
    .unwrap();
    assert!(attempt.join("receipt.json").exists());
    assert!(attempt.join("report.md").exists());

    // Free-ruler scaling must not secretly carry cold dark matter; the conditioned BAO check does.
    assert!(
        !run.receipt.body.findings["free_ruler_scaling"]
            .assumptions
            .contains("ontology.cold_dark_matter")
    );
    assert!(
        run.receipt.body.findings["desi_with_cdm"]
            .assumptions
            .contains("ontology.cold_dark_matter")
    );

    let reloaded = load_receipt(&attempt.join("receipt.json")).unwrap();
    assert_eq!(reloaded.schema_version, "plumb.receipt/v1");
    assert_eq!(reloaded.body.schema_version, "plumb.audit_body/v1");
    assert_eq!(
        reloaded.envelope.body_sha256,
        run.receipt.envelope.body_sha256
    );

    let err = run_check(
        &target,
        RunOptions {
            std_root: default_std_root().as_deref(),
            out_dir: Some(&attempt),
            ..RunOptions::default()
        },
    )
    .expect_err("reusing an attempt directory must fail");
    assert_eq!(err.exit_code(), 2);
}

#[test]
fn receipt_requires_a_supported_audit_body_even_when_its_digest_matches() {
    use plumb::evidence::{ReceiptMetadata, build_receipt};

    let dir = tempdir().unwrap();
    let target = dir.path().join("simple.plumb");
    std::fs::write(&target, "claim truth: 1 == 1 by exact_rational").unwrap();
    let receipt = run_check(
        &target,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .receipt;
    let mut body = receipt.body;
    body.schema_version = "unrecognized".into();
    let envelope = receipt.envelope;
    let receipt = build_receipt(
        ReceiptMetadata {
            workspace_lock_sha256: None,
            audit: None,
            predecessor_attempt_id: None,
            target: envelope.target,
            std_lock_sha256: envelope.std_lock_sha256,
            inputs_sha256: envelope.inputs_sha256,
            execution: envelope.execution,
        },
        body,
    )
    .unwrap();
    let path = dir.path().join("receipt.json");
    std::fs::write(&path, serde_json::to_vec(&receipt).unwrap()).unwrap();
    let err = load_receipt(&path).unwrap_err();
    assert_eq!(err.exit_code(), 2);
    assert!(err.to_string().contains("unsupported audit body"), "{err}");
}

#[test]
fn receipt_rejects_noncanonical_sha256_fields() {
    use plumb::evidence::{ReceiptMetadata, build_receipt};

    let dir = tempdir().unwrap();
    let target = dir.path().join("simple.plumb");
    std::fs::write(
        &target,
        r#"
role reading : Dimensionless
measurement x: reading = 2 +- 1
theory zero { predict reading = 0 }
compare test: x ~ zero accept chi2 <= 9 by gaussian_ldlt
"#,
    )
    .unwrap();
    let source = run_check(
        &target,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .receipt;
    let path = dir.path().join("receipt.json");
    for field in [
        "std_lock_sha256",
        "inputs_sha256",
        "ir_sha256",
        "certificate_memo_hits",
        "data_sha256",
        "rows_sha256",
        "uncertainty_sha256",
        "conditions_sha256",
    ] {
        let mut body = source.body.clone();
        let mut metadata = ReceiptMetadata {
            workspace_lock_sha256: None,
            audit: None,
            predecessor_attempt_id: None,
            target: source.envelope.target.clone(),
            std_lock_sha256: source.envelope.std_lock_sha256.clone(),
            inputs_sha256: source.envelope.inputs_sha256.clone(),
            execution: source.envelope.execution.clone(),
        };
        let inputs = body
            .findings
            .get_mut("test")
            .unwrap()
            .comparison_inputs
            .as_mut()
            .unwrap();
        match field {
            "data_sha256" => inputs.data_sha256.clear(),
            "rows_sha256" => inputs.rows_sha256 = "A".repeat(64),
            "uncertainty_sha256" => inputs.uncertainty_sha256 = "x".repeat(64),
            "conditions_sha256" => inputs.conditions_sha256 = "f".repeat(63),
            "std_lock_sha256" => metadata.std_lock_sha256.clear(),
            "inputs_sha256" => metadata.inputs_sha256 = "A".repeat(64),
            "ir_sha256" => body.ir_sha256 = "g".repeat(64),
            _ => (),
        }
        let mut receipt = build_receipt(metadata, body).unwrap();
        if field == "certificate_memo_hits" {
            receipt.envelope.certificate_memo_hits.push("f".repeat(63));
        }
        std::fs::write(&path, serde_json::to_vec(&receipt).unwrap()).unwrap();
        let err = load_receipt(&path).unwrap_err();
        assert_eq!(err.exit_code(), 2);
        assert!(err.to_string().contains(field), "{err}");
    }
}

#[test]
fn fixed_claim_bindings_are_load_bearing_only_on_conflict() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("fixed.plumb");
    std::fs::write(&path, "theory t {\n param x\n def prediction_x = x\n}\nclaim pass: t.prediction_x == 1\n at x = 1\n by exact_rational\nclaim fails: t.prediction_x == 1\n at x = 2\n by exact_rational").unwrap();
    let findings = run_check(
        &path,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report
    .findings;
    assert_eq!(findings["fails"].disposition.class_key(), "conflict");
    assert!(findings["fails"].assumptions.contains("fails::fixed.x"));
    assert!(!findings["pass"].assumptions.contains("pass::fixed.x"));
}

#[test]
fn receipt_body_is_deterministic_across_attempts() {
    let root = repo_root();
    let target = root.join("examples/cosmology/desi_bao.plumb");
    let a = run_check(
        &target,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .receipt;
    let b = run_check(
        &target,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .receipt;
    assert_eq!(
        serde_json::to_string(&a.body).unwrap(),
        serde_json::to_string(&b.body).unwrap()
    );
    assert_eq!(a.envelope.body_sha256, b.envelope.body_sha256);
}

/// Check the structural keywords used by the receipt schema without requiring a validator CLI.
fn matches_structure(
    value: &serde_json::Value,
    schema: &serde_json::Value,
    root: &serde_json::Value,
) -> bool {
    if let Some(reference) = schema["$ref"].as_str() {
        return matches_structure(
            value,
            root.pointer(reference.strip_prefix('#').unwrap()).unwrap(),
            root,
        );
    }
    if let Some(branches) = schema["anyOf"].as_array() {
        return branches
            .iter()
            .any(|branch| matches_structure(value, branch, root));
    }
    if let Some(branches) = schema["oneOf"].as_array() {
        let matched = branches
            .iter()
            .filter(|branch| matches_structure(value, branch, root))
            .count()
            == 1;
        if !matched || schema.get("type").is_none() {
            return matched;
        }
    }
    if let Some(constant) = schema.get("const") {
        return value == constant;
    }
    if let Some(variants) = schema["enum"].as_array() {
        return variants.contains(value);
    }
    let has_type = |ty: &str| match ty {
        "null" => value.is_null(),
        "object" => value.is_object(),
        "string" => value.is_string(),
        "array" => value.is_array(),
        "integer" => value.is_i64() || value.is_u64(),
        "boolean" => value.is_boolean(),
        other => panic!("unexpected type {other}"),
    };
    if let Some(types) = schema["type"].as_array() {
        return types.iter().any(|ty| has_type(ty.as_str().unwrap()));
    }
    if !has_type(schema["type"].as_str().expect("untyped receipt field")) {
        return false;
    }
    if schema == &root["$defs"]["rational"] {
        return value.as_str().is_some_and(super::schemas::rational_syntax);
    }
    if let Some(min_length) = schema["minLength"].as_u64()
        && value
            .as_str()
            .is_none_or(|s| (s.chars().count() as u64) < min_length)
    {
        return false;
    }
    if let Some(fields) = value.as_object() {
        if let Some(required) = schema["required"].as_array()
            && required
                .iter()
                .any(|key| !fields.contains_key(key.as_str().unwrap()))
        {
            return false;
        }
        return fields.iter().all(|(key, field)| {
            let definition = schema["properties"]
                .get(key)
                .or_else(|| schema.get("additionalProperties"));
            definition.is_none_or(|sub| {
                sub.as_bool()
                    .unwrap_or_else(|| matches_structure(field, sub, root))
            })
        });
    }
    if let Some(items) = value.as_array() {
        return items
            .iter()
            .all(|item| matches_structure(item, &schema["items"], root));
    }
    true
}

pub(super) fn receipt_matches_schema(receipt: &serde_json::Value) -> bool {
    let schema = serde_json::from_str(RECEIPT_SCHEMA).unwrap();
    matches_structure(receipt, &schema, &schema)
}

const BOUNDED: &str = r#"
role distance : m
measurement obs: distance = 0 +- 1 m
prediction trial: distance {
    value 2 m
    bounded offset: abs(delta) <= 1 m along 1
    derived from benchmark.demo
}
compare inside: obs ~ trial accept chi2 <= 9 by bounded_gaussian
compare outside: obs ~ trial accept chi2 < 1 by bounded_gaussian
compare crossing: obs ~ trial accept chi2 <= 4 by bounded_gaussian
inference unmodelled: distance { value 1 m }
compare missing: obs ~ unmodelled accept chi2 <= 4 by gaussian_ldlt
theory point { predict distance = 1 m / 3 }
compare scalar: obs ~ point accept chi2 <= 1 by gaussian_ldlt
"#;

#[test]
fn declared_parameter_bounds_are_objects_with_two_explicit_plumb_expressions() {
    use plumb::domain::verdict::ParameterBounds;
    let bounds = r#"{"lo":"-10 m","hi":"limit"}"#;
    let parsed: ParameterBounds = serde_json::from_str(bounds).unwrap();
    assert_eq!(serde_json::to_string(&parsed).unwrap(), bounds);
    for malformed in [
        r#"["-10 m","limit"]"#,
        r#"{"lo":"-10","lo":"0","hi":"10"}"#,
        r#"{"lo":"0","hi":"10","unit":"m"}"#,
        r#"{"hi":"10"}"#,
        r#"{"lo":-10,"hi":"10"}"#,
    ] {
        assert!(
            serde_json::from_str::<ParameterBounds>(malformed).is_err(),
            "{malformed}"
        );
    }
}

#[test]
fn interval_receipts_and_reports_keep_exact_bounds_and_verdicts() {
    use plumb::domain::ComparisonVerdict;
    use plumb::runner::run_compare;
    use serde_json::json;

    let dir = tempdir().unwrap();
    let target = dir.path().join("scores.plumb");
    let attempt = dir.path().join("attempt");
    std::fs::write(&target, BOUNDED).unwrap();
    let run = run_check(
        &target,
        RunOptions {
            out_dir: Some(&attempt),
            ..RunOptions::default()
        },
    )
    .unwrap();
    let path = attempt.join("receipt.json");
    let receipt = load_receipt(&path).unwrap();
    assert_eq!(receipt, run.receipt);
    let canonical = serde_json::to_string_pretty(&receipt).unwrap() + "\n";
    assert_eq!(std::fs::read_to_string(&path).unwrap(), canonical);
    assert_eq!(
        plumb::evidence::hash_audit_body(&receipt.body).unwrap(),
        receipt.envelope.body_sha256
    );

    let saved = serde_json::to_value(&receipt).unwrap();
    assert!(receipt_matches_schema(&saved));
    let report = serde_json::to_value(&run.report).unwrap();
    assert_eq!(
        serde_json::from_value::<plumb::check::Report>(report.clone()).unwrap(),
        run.report
    );
    let findings = &saved["body"]["findings"];
    assert_eq!(&report["findings"], findings);
    let mut invalid = report;
    invalid["unrecognised"] = json!(true);
    assert!(serde_json::from_value::<plumb::check::Report>(invalid).is_err());
    let interval = json!({"lo": "1", "hi": "9"});
    for id in ["inside", "outside", "crossing"] {
        let measures = &findings[id]["measures"];
        assert_eq!(measures["chi2"], interval);
        assert!(measures.get("chi2.lo").is_none() && measures.get("chi2.hi").is_none());
        assert_eq!(measures["residual"], "-2");
    }
    let record = &findings["inside"]["disposition"]["outcome"]["record"];
    assert_eq!(record["value"], interval);
    assert_eq!(record["unit"], "1");
    assert_eq!(
        findings["outside"]["disposition"]["outcome"]["outcome"],
        "conflict"
    );
    let limited = &findings["crossing"]["disposition"]["outcome"];
    assert_eq!(limited["outcome"], "systematics_limited");
    assert_eq!(limited["enclosure"], interval);
    assert_eq!(limited["limited_by"], json!(["trial.offset"]));
    assert_eq!(
        findings["missing"]["disposition"]["reason"],
        "unspecified_uncertainty"
    );
    assert!(findings["missing"]["measures"].get("chi2").is_none());
    assert_eq!(findings["scalar"]["measures"]["chi2"], "1/9");

    let verdicts = run_compare(&path, &path).unwrap();
    let json = serde_json::to_value(&verdicts).unwrap();
    assert_eq!(
        serde_json::from_value::<Vec<ComparisonVerdict>>(json.clone()).unwrap(),
        verdicts
    );
    let rows = json.as_array().unwrap();
    let row = |id: &str| rows.iter().find(|r| r["obligation_id"] == id).unwrap();
    assert_eq!(row("inside")["left_value"], interval);
    assert_eq!(row("inside")["right_value"], interval);
    assert_eq!(row("scalar")["left_value"], "1/9");
    assert_eq!(row("outside")["status"], "refused");
    let mut invalid = row("inside").clone();
    invalid["left_value"] = json!("[1, 9]");
    assert!(serde_json::from_value::<ComparisonVerdict>(invalid).is_err());
    let markdown = std::fs::read_to_string(attempt.join("report.md")).unwrap();
    assert!(markdown.contains("COMPARED(chi2=[1, 9])"));
    assert!(plumb::report::render_compare_verdicts(&verdicts).contains("left=[1, 9] right=[1, 9]"));
}

#[test]
fn comparison_metrics_require_matching_values_in_records_and_verdicts() {
    use plumb::domain::{ComparisonRecord, ComparisonVerdict};
    use serde::Deserialize;
    use serde_json::{Value, json};
    let dir = tempdir().unwrap();
    let target = dir.path().join("scores.plumb");
    std::fs::write(&target, BOUNDED).unwrap();
    let receipt = run_check(&target, RunOptions::default()).unwrap().receipt;
    let saved = serde_json::to_value(receipt).unwrap();
    let mut record =
        saved["body"]["findings"]["inside"]["disposition"]["outcome"]["record"].clone();
    let schema: Value = serde_json::from_str(RECEIPT_SCHEMA).unwrap();
    let check_record = |record: &Value, expected: bool| {
        assert_eq!(
            matches_structure(record, &schema["$defs"]["comparison_record"], &schema),
            expected,
            "{record}"
        );
        assert_eq!(
            ComparisonRecord::deserialize(record.clone()).is_ok(),
            expected,
            "{record}"
        );
    };
    check_record(&record, true);
    let mut extra = record.clone();
    extra["note"] = json!("unknown");
    check_record(&extra, false);
    let mut missing = record.clone();
    missing.as_object_mut().unwrap().remove("unit");
    check_record(&missing, false);
    let duplicate = record
        .to_string()
        .replacen('{', r#"{"metri\u0063":"chi2","#, 1);
    assert!(serde_json::from_str::<ComparisonRecord>(&duplicate).is_err());
    let interval = json!({"lo":"9007199254740993/2", "hi":"9007199254740995/2"});
    let label = json!("entire admitted box");
    for (metric, valid, invalid) in [
        ("chi2", interval.clone(), label.clone()),
        ("chi2_min", json!("1/3"), label.clone()),
        ("chi2.hi", json!("5/2"), interval.clone()),
        ("q_dmap", interval.clone(), json!("5/2")),
        (
            "interval_membership",
            json!({"lo":"-1/3","hi":"2/3"}),
            label.clone(),
        ),
        ("predicted", json!("-5/3"), label.clone()),
        ("excess", json!("0"), label.clone()),
        ("p_value", json!("1/2"), label.clone()),
        (
            "published_contour_membership",
            label.clone(),
            interval.clone(),
        ),
    ] {
        record["metric"] = json!(metric);
        record["value"] = valid.clone();
        check_record(&record, true);
        let verdict = json!({"status":"comparable", "obligation_id":"inside", "metric":metric,
            "left_value":valid, "right_value":valid, "same_body_digest":true});
        assert!(ComparisonVerdict::deserialize(verdict.clone()).is_ok());
        for field in ["left_value", "right_value"] {
            let mut bad = verdict.clone();
            bad[field] = invalid.clone();
            assert!(
                ComparisonVerdict::deserialize(bad).is_err(),
                "{metric} {field}"
            );
        }
        record["value"] = invalid;
        check_record(&record, false);
        record["value"] = valid;
        record["metric"] = json!("unknown");
        check_record(&record, false);
    }
}

#[test]
fn receipts_refuse_malformed_enclosures_before_digest_verification() {
    use plumb::domain::{IntervalBound, Measure, Receipt};
    use serde_json::json;

    let dir = tempdir().unwrap();
    let target = dir.path().join("scores.plumb");
    std::fs::write(&target, BOUNDED).unwrap();
    let receipt = run_check(&target, RunOptions::default()).unwrap().receipt;
    let valid = serde_json::to_value(&receipt).unwrap();
    let path = dir.path().join("receipt.json");
    for pointer in [
        "/body/findings/inside/disposition/outcome/record/value",
        "/body/findings/outside/measures/chi2",
        "/body/findings/crossing/disposition/outcome/enclosure",
    ] {
        for invalid in [
            json!("[1, 9]"),
            json!(["1", "9"]),
            json!(null),
            json!({"lo": "1"}),
            json!({"hi": "9"}),
            json!({"lo": 1, "hi": "9"}),
            json!({"lo": "1", "hi": 9.0}),
            json!({"lo": "1", "hi": "9", "unit": "1"}),
            json!({"lo": "1/0", "hi": "9"}),
            json!({"lo": "1.0", "hi": "9"}),
        ] {
            let mut bad = valid.clone();
            *bad.pointer_mut(pointer).unwrap() = invalid;
            assert!(
                !receipt_matches_schema(&bad),
                "{pointer}: {}",
                bad.pointer(pointer).unwrap()
            );
            assert!(serde_json::from_value::<Receipt>(bad).is_err(), "{pointer}");
        }
    }

    for (lo, hi) in [
        ("3", "2"),
        ("1/2", "1/3"),
        ("2/4", "1"),
        ("-0", "1"),
        ("+1", "2"),
        ("01", "2"),
        ("1/1", "2"),
        ("-1/-2", "3"),
        ("1", " 2"),
        ("1", "1e2"),
        ("1", "2/0"),
        ("1", "NaN"),
    ] {
        let bad = json!({"lo": lo, "hi": hi});
        assert!(
            serde_json::from_value::<IntervalBound>(bad.clone()).is_err(),
            "{bad}"
        );
        assert!(
            serde_json::from_value::<Measure>(bad.clone()).is_err(),
            "{bad}"
        );
    }
    let wide: Measure =
        serde_json::from_str(r#"{"hi":"9007199254740993/2","lo":"-9007199254740995/2"}"#).unwrap();
    assert_eq!(
        serde_json::to_string(&wide).unwrap(),
        r#"{"lo":"-9007199254740995/2","hi":"9007199254740993/2"}"#
    );
    for key in [
        "chi2",
        "chi2_min",
        "q_dmap",
        "chi2.cutoff",
        "value",
        "predicted",
        "excess",
    ] {
        let mut split = valid.clone();
        split["body"]["findings"]["outside"]["measures"] =
            json!({format!("{key}.lo"):"1", format!("{key}.hi"):"9"});
        assert!(!receipt_matches_schema(&split), "{key}");
        assert!(serde_json::from_value::<Receipt>(split).is_err(), "{key}");
    }

    let encoded = serde_json::to_string(&receipt).unwrap();
    let repeated = encoded.replacen(r#""measures":{"#, r#""measures":{"k":"1","k":"2","#, 1);
    assert!(serde_json::from_str::<Receipt>(&repeated).is_err());
    for field in ["lo", "hi"] {
        let duplicate = encoded.replacen(
            &format!("\"{field}\":"),
            &format!("\"{field}\":\"1\",\"{field}\":"),
            1,
        );
        std::fs::write(&path, duplicate).unwrap();
        let err = load_receipt(&path).unwrap_err();
        assert!(err.to_string().contains("duplicate JSON key"), "{err}");
    }
    let mut tampered = valid.clone();
    tampered["body"]["findings"]["inside"]["measures"]["chi2"]["hi"] = json!("10");
    std::fs::write(&path, serde_json::to_vec(&tampered).unwrap()).unwrap();
    assert!(
        load_receipt(&path)
            .unwrap_err()
            .to_string()
            .contains("digest mismatch")
    );

    for key in [
        "param.x",
        "at.x",
        "at.x.fixed",
        "qhat.x",
        "witness.systematic.obs.local",
        "coordinate.position",
        "upstream.fit.chi2_min",
        "block.chi2.cutoff",
    ] {
        let mut bad = valid.clone();
        bad["body"]["findings"]["inside"]["measures"][key] = json!("[1, 9]");
        assert!(serde_json::from_value::<Receipt>(bad).is_err(), "{key}");
    }
    let mut annotated = valid;
    annotated["body"]["findings"]["inside"]["measures"]["phenomenon"] = json!("[1, 9]");
    let parsed = serde_json::from_value::<Receipt>(annotated).unwrap();
    assert_eq!(
        parsed.body.findings["inside"].measures["phenomenon"].as_str(),
        Some("[1, 9]")
    );
}

#[test]
fn emitted_receipt_matches_the_v1_schema_structure() {
    let schema = serde_json::from_str(RECEIPT_SCHEMA).unwrap();
    let tmp = tempdir().unwrap();
    let attempt = tmp.path().join("attempt");
    run_check(
        &repo_root().join("examples/cosmology/desi_bao.plumb"),
        RunOptions {
            std_root: default_std_root().as_deref(),
            out_dir: Some(&attempt),
            ..RunOptions::default()
        },
    )
    .unwrap();
    let mut receipt: serde_json::Value =
        serde_json::from_slice(&std::fs::read(attempt.join("receipt.json")).unwrap()).unwrap();
    assert!(matches_structure(&receipt, &schema, &schema));
    assert!(receipt["body"].get("audit_summary").is_none());
    let audit = plumb::runner::run_audit(
        &repo_root().join("examples/atomic/varying_alpha.plumb"),
        plumb::runner::AuditSelection {
            theory: Some("log_varying_alpha_clock_allowed"),
            scope: Some("std.atomic.alpha_variation"),
            witness: None,
        },
        plumb::runner::RunOptions::default(),
    )
    .unwrap()
    .receipt;
    let mut audit = serde_json::to_value(audit).unwrap();
    assert!(audit["body"]["audit_summary"]["complexity"]["free_parameters"].is_u64());
    assert!(matches_structure(&audit, &schema, &schema));
    for required in [
        "empirical",
        "tested_domain",
        "coverage",
        "study_admission",
        "conflicts",
        "uncertainty",
        "non_identifiable",
        "unused_parameters",
        "predictive_surplus",
    ] {
        let mut malformed = audit.clone();
        let summary = &mut malformed["body"]["audit_summary"];
        assert!(summary.as_object_mut().unwrap().remove(required).is_some());
        assert!(serde_json::from_value::<plumb::domain::AuditSummary>(summary.clone()).is_err());
        assert!(
            !matches_structure(&malformed, &schema, &schema),
            "{required}"
        );
    }
    for (field, key, value) in [
        ("tested_domain", "kind", "fully_verified"),
        ("tested_domain", "stale", "field"),
        ("uncertainty", "conflict", "field"),
        ("study_admission", "status", "consistent"),
        ("predictive_surplus", "status", "proof_of_independence"),
    ] {
        let mut malformed = audit.clone();
        let summary = &mut malformed["body"]["audit_summary"];
        summary[field][key] = value.into();
        assert!(serde_json::from_value::<plumb::domain::AuditSummary>(summary.clone()).is_err());
        assert!(
            !matches_structure(&malformed, &schema, &schema),
            "{field}.{key}"
        );
    }
    for key in ["exceeded_limits", "fixed_parameters"] {
        let mut malformed = audit.clone();
        let summary = &mut malformed["body"]["audit_summary"];
        summary[key] = serde_json::json!([]);
        assert!(serde_json::from_value::<plumb::domain::AuditSummary>(summary.clone()).is_err());
        assert!(!matches_structure(&malformed, &schema, &schema), "{key}");
    }
    audit["body"]["audit_summary"]["next_action"] = "unknown".into();
    assert!(!matches_structure(&audit, &schema, &schema));
    let coverage = &mut receipt["body"]["coverage"];
    coverage["incomplete"] = 1.into();
    assert!(matches_structure(&receipt, &schema, &schema));
    receipt["body"]["coverage"]["incomplete"] = "one".into();
    assert!(!matches_structure(&receipt, &schema, &schema));
    receipt["body"]["coverage"]
        .as_object_mut()
        .unwrap()
        .remove("incomplete");
    receipt["body"]["findings"]["desi_without_cdm"]["disposition"]
        .as_object_mut()
        .unwrap()
        .remove("reason");
    assert!(!matches_structure(&receipt, &schema, &schema));
}

#[test]
fn receipt_joint_excluded_requires_an_array_of_strings() {
    use plumb::domain::json::StrictJsonError;
    use plumb::runner::RunnerError;
    use serde_json::json;

    let dir = tempdir().unwrap();
    let target = dir.path().join("simple.plumb");
    std::fs::write(&target, "claim truth: 1 == 1 by exact_rational").unwrap();
    let receipt = run_check(
        &target,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .receipt;
    let mut value = serde_json::to_value(receipt).unwrap();
    let path = dir.path().join("receipt.json");
    value["body"]["coverage"]["joint_excluded"] = json!(["scope::block"]);
    assert!(receipt_matches_schema(&value));

    for malformed in [json!("scope::block"), json!([1])] {
        value["body"]["coverage"]["joint_excluded"] = malformed;
        assert!(!receipt_matches_schema(&value));
        std::fs::write(&path, serde_json::to_vec(&value).unwrap()).unwrap();
        let err = load_receipt(&path).unwrap_err();
        assert_eq!(err.exit_code(), 2);
        assert!(matches!(
            err,
            RunnerError::StrictJson(StrictJsonError::Syntax { source, .. }) if source.is_data()
        ));
    }
}

#[test]
fn parent_receipts_link_repeated_attempts_and_reject_tampering() {
    let dir = tempdir().unwrap();
    let target = dir.path().join("simple.plumb");
    std::fs::write(&target, "claim truth: 1 == 1\n  by exact_rational\n").unwrap();
    let parent = dir.path().join("first");
    let first = run_check(
        &target,
        RunOptions {
            std_root: default_std_root().as_deref(),
            out_dir: Some(&parent),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .receipt;
    let parent = parent.join("receipt.json");
    let child = plumb::runner::run_check(
        &target,
        plumb::runner::RunOptions {
            parent: Some(&parent),
            ..Default::default()
        },
    )
    .unwrap()
    .receipt;
    assert_eq!(
        child.envelope.predecessor_attempt_id.as_ref(),
        Some(&first.envelope.attempt_id)
    );
    assert_ne!(child.envelope.attempt_id, first.envelope.attempt_id);
    let child_dir = dir.path().join("second");
    let child_written = plumb::runner::run_check(
        &target,
        plumb::runner::RunOptions {
            out_dir: Some(&child_dir),
            parent: Some(&parent),
            ..Default::default()
        },
    )
    .unwrap()
    .receipt;
    let child_md = std::fs::read_to_string(child_dir.join("report.md")).unwrap();
    assert!(child_md.contains(&format!(
        "- Predecessor Attempt: `{}`",
        first.envelope.attempt_id
    )));
    assert_eq!(
        child_written.envelope.predecessor_attempt_id.as_ref(),
        Some(&first.envelope.attempt_id)
    );

    // Tampering with envelope.execution or envelope.target invalidates attempt_id.
    let mut value = serde_json::to_value(&first).unwrap();
    for (field, forged) in [
        (
            "execution",
            serde_json::json!({"state": "failed", "error": "x"}),
        ),
        ("target", serde_json::json!("forged.plumb")),
    ] {
        let mut tampered = value.clone();
        tampered["envelope"][field] = forged;
        std::fs::write(&parent, serde_json::to_vec(&tampered).unwrap()).unwrap();
        assert_eq!(load_receipt(&parent).unwrap_err().exit_code(), 2, "{field}");
    }
    // Scope mismatch between parent (non-scoped check) and an audit run is refused with exit code 2.
    std::fs::write(&parent, serde_json::to_vec(&value).unwrap()).unwrap();
    let audit_err = plumb::runner::run_audit(
        &repo_root().join("examples/atomic/varying_alpha.plumb"),
        plumb::runner::AuditSelection {
            theory: Some("log_varying_alpha_clock_allowed"),
            scope: Some("std.atomic.alpha_variation"),
            witness: None,
        },
        plumb::runner::RunOptions {
            parent: Some(&parent),
            ..Default::default()
        },
    )
    .unwrap_err();
    assert_eq!(audit_err.exit_code(), 2);
    assert!(
        audit_err
            .to_string()
            .contains("does not match current run scope"),
        "{audit_err}"
    );
    // Different std_lock_sha256 on parent is refused even when scope matches.
    let alt_std = dir.path().join("alt").join("std");
    std::fs::create_dir_all(&alt_std).unwrap();
    std::fs::write(
        alt_std.join("core.plumb"),
        format!(
            "{}\nclaim ok : 1 == 1 by exact_rational\n",
            include_str!("../../std/core.plumb")
        ),
    )
    .unwrap();
    plumb::runner::lock_dir(&alt_std).unwrap();
    let alt_dir = dir.path().join("alt_parent");
    plumb::runner::run_check(
        &target,
        plumb::runner::RunOptions {
            std_root: Some(&alt_std),
            out_dir: Some(&alt_dir),
            ..Default::default()
        },
    )
    .unwrap();
    let std_err = plumb::runner::run_check(
        &target,
        plumb::runner::RunOptions {
            parent: Some(&alt_dir.join("receipt.json")),
            ..Default::default()
        },
    )
    .unwrap_err();
    assert_eq!(std_err.exit_code(), 2);
    assert!(std_err.to_string().contains("std_lock_sha256"), "{std_err}");

    let mut unknown = value.clone();
    unknown["envelope"]["execution"]["extra"] = true.into();
    std::fs::write(&parent, serde_json::to_vec(&unknown).unwrap()).unwrap();
    assert_eq!(load_receipt(&parent).unwrap_err().exit_code(), 2);
    value["body"]["scope_id"] = "forged".into();
    for bytes in [Some(serde_json::to_vec(&value).unwrap()), None] {
        match bytes {
            Some(bytes) => std::fs::write(&parent, bytes).unwrap(),
            None => std::fs::remove_file(&parent).unwrap(),
        }
        let status = std::process::Command::new(env!("CARGO_BIN_EXE_plumb"))
            .arg("check")
            .arg(&target)
            .arg("--parent")
            .arg(&parent)
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(2));
    }
}

#[test]
fn unspecified_uncertainty_is_counted_as_blocked_and_serializes_its_source() {
    let tmp = tempdir().unwrap();
    let source = tmp.path().join("unmodelled.plumb");
    std::fs::write(
        &source,
        r#"
role count: Dimensionless
measurement events: count { value 8 }
measurement reading: count = 9 +- 1
compare agreement: reading ~ events
  expect blocked unspecified_uncertainty from events
  by gaussian_ldlt
"#,
    )
    .unwrap();
    let receipt = run_check(
        &source,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .receipt;
    assert!(receipt.body.expectations["agreement"]);
    assert_eq!(
        receipt.body.coverage.counts,
        std::collections::BTreeMap::from([("blocked".into(), 1)])
    );
    assert_eq!(
        receipt.body.coverage.first_blocked.as_deref(),
        Some("agreement")
    );
    let value = serde_json::to_value(receipt).unwrap();
    let schema =
        serde_json::from_str(include_str!("../../schemas/v1/receipt.schema.json")).unwrap();
    assert!(matches_structure(&value, &schema, &schema));
    assert_eq!(
        value["body"]["findings"]["agreement"]["disposition"]["reason"],
        "unspecified_uncertainty"
    );
}

#[cfg(unix)]
#[test]
fn authenticated_certificate_cache_is_transparent_and_fails_closed() {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    let cache = tmp.path().join("cache");
    fs::write(root.join("axes.json"), r#"{"schema_version":"plumb.axis_manifest/v1","id":"a","items":[{"id":"1","role":"demo.flux","coordinate":"","unit":"1"},{"id":"2","role":"demo.flux","coordinate":"","unit":"1"}]}"#).unwrap();
    fs::write(root.join("data.csv"), "1,0.2\n0.2,1\n").unwrap();
    let entry = root.join("demo.plumb");
    fs::write(
        &entry,
        r#"role demo.flux: Dimensionless
artifact ax: Axes from "axes.json"
artifact cov: CSV layout matrix from "data.csv" axes ax
measurement data: Vector[ax,Dimensionless] {value 0 noise gaussian(cov = cov)}
theory flat {predict demo.flux = 3}
compare shifted: data ~ flat accept chi2 <= 1 by gaussian_ldlt"#,
    )
    .unwrap();
    plumb::runner::lock_dir(&root).unwrap();
    let run = |attempt: &str, no_cache: bool| {
        let out = tmp.path().join(attempt);
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_plumb"));
        cmd.env("PLUMB_CACHE_DIR", &cache)
            .args(["check"])
            .arg(&entry)
            .arg("--out")
            .arg(&out);
        if no_cache {
            cmd.arg("--no-cache");
        }
        let result = cmd.output().unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let receipt = load_receipt(&out.join("receipt.json")).unwrap();
        assert_eq!(
            receipt.body.findings["shifted"].disposition.class_key(),
            "conflict"
        );
        receipt.envelope
    };
    let cold = run("cold", false);
    let warm = run("warm", false);
    assert!(cold.certificate_memo_hits.is_empty());
    assert_eq!(warm.certificate_memo_hits.len(), 1);
    let entry = cache
        .join("certificates")
        .join(&warm.certificate_memo_hits[0]);
    let mut tampered = fs::read(&entry).unwrap();
    tampered[28] ^= 1;
    fs::write(&entry, tampered).unwrap();
    let forged = run("forged", false);
    fs::write(&entry, b"PLMBSPD1").unwrap();
    let truncated = run("short", false);
    let disabled = run("disabled", true);
    fs::set_permissions(&cache, fs::Permissions::from_mode(0o770)).unwrap();
    let unsafe_dir = run("unsafe", false);
    assert_eq!(cold.body_sha256, warm.body_sha256);
    for envelope in [forged, truncated, disabled, unsafe_dir] {
        assert_eq!(cold.body_sha256, envelope.body_sha256);
        assert!(envelope.certificate_memo_hits.is_empty());
    }
}
