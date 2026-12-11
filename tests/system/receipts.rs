use crate::support::fixtures::repo_root;
use plumb::runner::{RunOptions, default_std_root, load_receipt, run_check};
use tempfile::tempdir;

const RECEIPT_SCHEMA: &str = include_str!("../../schemas/v1/receipt.schema.json");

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
    std::fs::write(&target, "claim truth: 1 == 1 by exact_rational").unwrap();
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
    ] {
        let mut body = source.body.clone();
        let mut metadata = ReceiptMetadata {
            predecessor_attempt_id: None,
            target: source.envelope.target.clone(),
            std_lock_sha256: source.envelope.std_lock_sha256.clone(),
            inputs_sha256: source.envelope.inputs_sha256.clone(),
            execution: source.envelope.execution.clone(),
        };
        match field {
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
    std::fs::write(&path, "theory t {\n x\n def prediction_x = x\n}\nclaim pass: t.prediction_x == 1\n at x = 1\n by exact_rational\nclaim fails: t.prediction_x == 1\n at x = 2\n by exact_rational").unwrap();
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
    if let Some(branches) = schema["oneOf"].as_array() {
        return branches
            .iter()
            .filter(|branch| matches_structure(value, branch, root))
            .count()
            == 1;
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
                .unwrap_or(&schema["additionalProperties"]);
            definition.is_object() && matches_structure(field, definition, root)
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
