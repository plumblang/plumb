use crate::support::fixtures::sha256_hex;
use plumb::check::{MemoryStore, check, check_with_modules};
use plumb::domain::Receipt;
use plumb::loader::{WORKSPACE_LOCK, load_and_verify_lockfile};
use plumb::runner::modules::CheckCache;
use plumb::runner::{RunOptions, load_receipt, lock_dir, run_check, run_check_in};
use plumb::syntax::diag::Code;
use plumb::syntax::parser::{dump, format, parse};
use plumb::syntax::span::{FileId, SourceFile};
use serde_json::json;
use std::{collections::BTreeMap, fs, path::Path};
use tempfile::tempdir;

const AXES: &str = r#"{"schema_version":"plumb.axis_manifest/v1","id":"bins","items":[{"id":"a","unit":"Dimensionless","coordinate":"bin=1"}]}"#;
const OUTPUT: &str = "count\n3\n";
const INPUT: &str = "a\na\na\n";
const PRODUCER: &str = "raise RuntimeError('the checker must never run me')\n";
const TABLE: &str = r#"artifact bins: Axes from "bins.json"
artifact counts: CSV[Dimensionless] from "counts.csv" axes bins layout table"#;
const CLAIMS: &str = r#"
claim correct: counts[0]["count"] == 3 expect conditional_result by exact_rational
claim wrong: counts[0]["count"] == 4 expect conflict exact_witness by exact_rational
"#;

fn pins(from: &str) -> String {
    format!(
        r#"producer {from}"reduce.py" sha256 "{}"
           input {from}"samples.txt" sha256 "{}"
           input "archive.fits" sha256 "{}""#,
        sha256_hex(PRODUCER.as_bytes()),
        sha256_hex(INPUT.as_bytes()),
        sha256_hex(b"external")
    )
}

fn workspace(root: &Path) {
    for (name, bytes) in [
        ("bins.json", AXES),
        ("counts.csv", OUTPUT),
        ("samples.txt", INPUT),
        ("reduce.py", PRODUCER),
    ] {
        fs::write(root.join(name), bytes).unwrap();
    }
}

#[test]
fn supplied_files_are_locked_checked_and_never_executed() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    workspace(root);
    let entry = root.join("study.plumb");
    let text = format!("{TABLE}\n{}\n{CLAIMS}", pins("from "));
    let source = SourceFile::new("study.plumb", text);
    let parsed = parse(&source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let formatted = format(&parsed.module, &source);
    let again = SourceFile::new("study.plumb", &formatted);
    assert_eq!(dump(&parsed.module), dump(&parse(&again).module));
    assert_eq!(formatted, format(&parse(&again).module, &again));
    fs::write(&entry, &formatted).unwrap();
    let (_, lock) = lock_dir(root).unwrap();
    assert_eq!(lock.artifacts.len(), 4);
    let output = sha256_hex(OUTPUT.as_bytes());
    let options = RunOptions {
        locked: true,
        cache: false,
        ..Default::default()
    };
    let run = run_check(&entry, options).unwrap();
    let body = &run.receipt.body;
    assert_eq!(
        body.expectations,
        BTreeMap::from([("correct".into(), true), ("wrong".into(), true)])
    );
    assert_eq!(body.artifact_provenance, run.report.artifact_provenance);
    let record = &body.artifact_provenance[&output];
    assert_eq!(record.script.sha256, lock.artifacts["reduce.py"].sha256);
    assert_eq!(
        record.inputs[0].sha256,
        lock.artifacts["samples.txt"].sha256
    );
    assert!(record.script.supplied && record.inputs[0].supplied && !record.inputs[1].supplied);
    assert!(super::receipts::receipt_matches_schema(&json!(run.receipt)));
    let mut cache = CheckCache::in_memory();
    let live = RunOptions {
        locked: false,
        ..options
    };
    assert_eq!(
        run_check_in(&entry, live, &mut cache).unwrap().receipt.body,
        *body
    );
    for (path, original) in [("samples.txt", INPUT), ("reduce.py", PRODUCER)] {
        let file = root.join(path);
        fs::write(&file, "x".repeat(original.len())).unwrap();
        let err = run_check_in(&entry, live, &mut cache).unwrap_err();
        assert!(err.to_string().contains("P0402"), "{err}");
        assert!(run_check(&entry, options).unwrap_err().is_lock_error());
        assert!(
            lock_dir(root)
                .unwrap_err()
                .to_string()
                .contains("provenance")
        );
        let mut edited = lock.clone();
        edited.artifacts.get_mut(path).unwrap().sha256 = sha256_hex(&fs::read(&file).unwrap());
        fs::write(
            root.join(WORKSPACE_LOCK),
            serde_json::to_vec(&edited).unwrap(),
        )
        .unwrap();
        let err = load_and_verify_lockfile(root, WORKSPACE_LOCK).unwrap_err();
        assert!(err.to_string().contains("provenance"), "{err}");
        fs::write(
            root.join(WORKSPACE_LOCK),
            serde_json::to_vec(&lock).unwrap(),
        )
        .unwrap();
        fs::remove_file(&file).unwrap();
        assert!(run_check(&entry, live).is_err());
        fs::write(file, original).unwrap();
    }
    let changed = b"count\n3.0\n";
    fs::write(root.join("counts.csv"), changed).unwrap();
    let revised = run_check_in(&entry, live, &mut cache).unwrap().receipt.body;
    assert_eq!(body.expectations, revised.expectations);
    assert!(!revised.artifact_provenance.contains_key(&output));
    assert_eq!(&revised.artifact_provenance[&sha256_hex(changed)], record);
}

#[test]
fn warmed_module_rechecks_a_provenance_edit() {
    let dir = tempdir().unwrap();
    workspace(dir.path());
    let entry = dir.path().join("entry.plumb");
    fs::write(
        &entry,
        "import up\nclaim dependent: 3 == 3 assuming math.q by exact_rational\n",
    )
    .unwrap();
    let update = |declaration: &str| {
        fs::write(
            dir.path().join("up.plumb"),
            format!(
                r#"
{TABLE}
{declaration}
assumption math.q: MathematicalPremise "Count." states counts[0]["count"] == 3
claim certified discharges math.q by exact_rational
"#
            ),
        )
        .unwrap();
    };
    let mut cache = CheckCache::in_memory();
    let options = RunOptions {
        cache: false,
        ..Default::default()
    };
    let mut run = || run_check_in(&entry, options, &mut cache).unwrap();
    update(&pins(""));
    let cold = run();
    let warm = run();
    assert_eq!(warm.modules.reused, 1);
    assert_eq!(cold.receipt.body, warm.receipt.body);
    update(&pins("").replace("archive.fits", "revision.fits"));
    let changed = run();
    assert_eq!(changed.modules.checked, 1);
    assert_ne!(
        warm.receipt.body.artifact_provenance,
        changed.receipt.body.artifact_provenance
    );
    assert_eq!(changed.report, run_check(&entry, options).unwrap().report);
}

#[test]
fn provenance_changes_replay_identity_and_survives_the_audit_cache() {
    let dir = tempdir().unwrap();
    let root = dir.path().join("workspace");
    fs::create_dir(&root).unwrap();
    workspace(&root);
    let cache = dir.path().join("cache");
    fs::write(
        root.join("candidate.plumb"),
        "import referee\ntheory trial { predict lab.count = 3 }",
    )
    .unwrap();
    let invoke = |label: &str, extra: &[&str]| {
        std::process::Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(&root)
            .env("PLUMB_CACHE_DIR", &cache)
            .args([
                "audit",
                "candidate.plumb",
                "--scope",
                "sample",
                "--offline",
                "--out",
            ])
            .arg(dir.path().join(label))
            .args(extra)
            .output()
            .unwrap()
    };
    let audit = |label: &str, extra: &[&str]| {
        let result = invoke(label, extra);
        assert!(result.status.success(), "{result:?}");
        load_receipt(&dir.path().join(label).join("receipt.json")).unwrap()
    };
    let write = |declaration: &str| {
        fs::write(
            root.join("referee.plumb"),
            format!(
                r#"
{TABLE}
{declaration}
role lab.count: Dimensionless
measurement n: lab.count {{
  value counts[0]["count"]
  noise gaussian(sigma = 1)
}}
scope sample {{ check estimate: n accept chi2 <= 9 }}
"#
            ),
        )
        .unwrap();
        lock_dir(&root).unwrap();
    };
    let original = pins("");
    write(&original);
    let cold = audit("cold", &[]);
    let warm = audit("warm", &[]);
    assert_eq!(cold.body, warm.body);
    assert_eq!(cold.envelope.attempt_id, warm.envelope.attempt_id);
    assert_eq!(cold.body.artifact_provenance.len(), 1);
    assert_eq!(warm.body, audit("uncached", &["--no-cache"]).body);
    for (name, old) in [("script", PRODUCER), ("input", INPUT)] {
        write(&original.replace(&sha256_hex(old.as_bytes()), &sha256_hex(b"revision")));
        let new = audit(name, &[]);
        assert_eq!(cold.body.findings, new.body.findings);
        assert_ne!(cold.body.artifact_provenance, new.body.artifact_provenance);
        assert_ne!(cold.envelope.inputs_sha256, new.envelope.inputs_sha256);
        assert_ne!(cold.envelope.ir_sha256, new.envelope.ir_sha256);
        assert_ne!(cold.envelope.body_sha256, new.envelope.body_sha256);
        assert_ne!(cold.envelope.attempt_id, new.envelope.attempt_id);
    }
    #[cfg(unix)]
    assert_eq!(fs::read_dir(cache.join("audits")).unwrap().count(), 3);
    write(&pins("from "));
    let supplied = audit("supplied", &[]);
    assert_ne!(supplied.envelope.ir_sha256, cold.envelope.ir_sha256);
    assert_eq!(supplied.body, audit("verified", &[]).body);
    fs::write(root.join("samples.txt"), "a\na\nb\n").unwrap();
    assert_eq!(invoke("tampered", &[]).status.code(), Some(2));
    assert!(!dir.path().join("tampered/receipt.json").exists());
    write("");
    let plain = audit("plain", &[]);
    assert_eq!(cold.body.findings, plain.body.findings);
    assert!(json!(plain.body).get("artifact_provenance").is_none());
}

#[test]
fn malformed_or_modified_receipt_provenance_is_rejected() {
    let dir = tempdir().unwrap();
    workspace(dir.path());
    let entry = dir.path().join("test.plumb");
    fs::write(&entry, format!("{TABLE}\n{}\n{CLAIMS}", pins(""))).unwrap();
    let receipt = run_check(&entry, RunOptions::default()).unwrap().receipt;
    let path = dir.path().join("receipt.json");
    let value = json!(receipt);
    let output = sha256_hex(OUTPUT.as_bytes());
    let record = &value["body"]["artifact_provenance"][&output];
    let mut altered = value.clone();
    altered["body"]["artifact_provenance"][&output]["script"]["sha256"] = json!("d".repeat(64));
    fs::write(&path, altered.to_string()).unwrap();
    assert!(
        load_receipt(&path)
            .unwrap_err()
            .to_string()
            .contains("digest mismatch")
    );
    let duplicate = value
        .to_string()
        .replace("\"script\":", "\"script\":{},\"script\":");
    fs::write(&path, duplicate).unwrap();
    assert!(
        load_receipt(&path)
            .unwrap_err()
            .to_string()
            .contains("duplicate JSON key")
    );
    let array = |file: &serde_json::Value| json!([file["path"], file["sha256"], file["supplied"]]);
    let mut extra = record["script"].clone();
    extra["extra"] = json!(1);
    for (field, bad) in [
        ("", json!([record["script"], record["inputs"]])),
        ("/script", array(&record["script"])),
        ("/inputs/0", array(&record["inputs"][0])),
        ("/script", json!(null)),
        ("/script", extra),
        ("/inputs", json!([])),
        ("/inputs", json!([record["inputs"][0], record["inputs"][0]])),
        ("/inputs/0/path", json!("../bad")),
        ("/script/sha256", json!("A".repeat(64))),
        ("/inputs/0/sha256", json!("x")),
        ("/inputs/1/sha256", record["inputs"][0]["sha256"].clone()),
    ] {
        let mut bad_record = record.clone();
        *bad_record.pointer_mut(field).unwrap() = bad;
        let mut bad_receipt = value.clone();
        bad_receipt["body"]["artifact_provenance"][&output] = bad_record;
        assert!(
            serde_json::from_value::<Receipt>(bad_receipt).is_err(),
            "{field}"
        );
    }
    let mut bad = value;
    let records = bad["body"]["artifact_provenance"].as_object_mut().unwrap();
    let record = records.remove(&output).unwrap();
    records.insert("bogus".into(), record);
    assert!(serde_json::from_value::<Receipt>(bad).is_err());
}

#[test]
fn selective_aliases_keep_the_same_history_and_conflicting_histories_are_refused() {
    let mut store = MemoryStore::default();
    store.insert_hashed("bins.json", AXES.as_bytes());
    let digest = store.insert_hashed("counts.csv", OUTPUT.as_bytes());
    store.insert_hashed("copy.csv", OUTPUT.as_bytes());
    let view = r#"artifact second: CSV[Dimensionless] from "copy.csv" axes bins layout table"#;
    let data = format!("{TABLE}\n{}\n{view}", pins(""));
    let import = |names: &str, data: &str| {
        let entry = SourceFile::new("entry.plumb", format!("import data ({names})\n{CLAIMS}"));
        let lib = SourceFile::with_id(FileId(1), "data.plumb", data);
        check_with_modules(&[entry], &BTreeMap::from([("data".into(), lib)]), &store)
    };
    for names in ["counts", "second as counts", "counts, second as alias"] {
        let report = import(names, &data);
        assert!(
            report.diagnostics.is_empty(),
            "{names}: {:?}",
            report.diagnostics
        );
        assert!(report.expectations.values().all(|ok| *ok));
        assert_eq!(report.artifact_provenance.len(), 1);
        assert_eq!(report.artifact_provenance[&digest].script.path, "reduce.py");
        let changed = import(names, &data.replace("reduce.py", "other.py"));
        assert_ne!(report.ir_sha256, changed.ir_sha256);
        assert_eq!(changed.artifact_provenance[&digest].script.path, "other.py");
    }
    let other = pins("").replace(&sha256_hex(INPUT.as_bytes()), &sha256_hex(b"edited"));
    let both = format!("{data}\n{other}");
    for names in ["counts", "second as counts", "counts, second"] {
        let bad = import(names, &both);
        assert!(
            bad.diagnostics
                .iter()
                .any(|d| d.message.contains("conflicting provenance")),
            "{bad:?}"
        );
    }
}

#[test]
fn declarations_require_one_producer_and_unique_well_formed_inputs() {
    let dir = tempdir().unwrap();
    workspace(dir.path());
    let valid = pins("");
    let producer = valid.lines().next().unwrap();
    for invalid in [
        producer.to_owned(),
        valid.replace(producer, ""),
        format!("{producer}\n{valid}"),
        valid.replace("archive.fits", "samples.txt"),
        valid.replace("archive.fits", "reduce.py"),
        valid.replace("archive.fits", "counts.csv"),
        valid.replace("archive.fits", "../outside"),
        valid.replace("archive.fits", "https://example.org"),
        valid.replace("archive.fits", ""),
        valid.replace(&sha256_hex(b"external"), &sha256_hex(INPUT.as_bytes())),
        valid.replace(&sha256_hex(b"external"), &"A".repeat(64)),
        valid.replace(&sha256_hex(PRODUCER.as_bytes()), "1234"),
    ] {
        let source = SourceFile::new("bad.plumb", format!("{TABLE}\n{invalid}"));
        let parsed = parse(&source);
        assert!(!parsed.diagnostics.is_empty(), "{invalid}");
        fs::write(dir.path().join("bad.plumb"), source.text).unwrap();
        assert!(lock_dir(dir.path()).is_err(), "{invalid}");
    }
    let mut store = MemoryStore::default();
    store.insert_hashed("bins.json", AXES.as_bytes());
    let source = SourceFile::new("absent.plumb", format!("{TABLE}\n{valid}"));
    let report = check(&[source], &store);
    assert!(report.diagnostics.iter().any(|d| d.code == Code::HashHole && d.severity == plumb::syntax::diag::Severity::Error));
    assert!(report.artifact_provenance.is_empty());
    store.insert_hashed("counts.csv", OUTPUT.as_bytes());
    store.insert_path(
        "reduce.py",
        sha256_hex(PRODUCER.as_bytes()),
        b"forged".to_vec(),
    );
    store.insert_hashed("samples.txt", INPUT.as_bytes());
    let source = SourceFile::new("tamper.plumb", format!("{TABLE}\n{}", pins("from ")));
    assert!(
        check(&[source], &store)
            .diagnostics
            .iter()
            .any(|d| d.code == Code::ArtifactHashMismatch)
    );
}
