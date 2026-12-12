use plumb::runner::lock_dir;
use serde_json::{Value, json};
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

const CASES: &str = r#"
theory light_time {
  param offset in [-1, 1]
  predict gravity.ppn_gamma_minus_one = offset assuming regime.ppn_metric
}

audit null: light_time against std.gravity.cassini {
  fix offset = 0
}

audit excluded: light_time against std.gravity.cassini {
  fix offset = 1e-4
}

audit further: light_time against std.gravity.cassini {
  fix offset = 2e-4
}
"#;

const REFEREE: &str = r#"
role lab.reading : Dimensionless
assumption calibration.current : CalibrationAndInstrument "Original reference."
def original = 2
measurement reading : lab.reading {
  value original
  noise gaussian(sigma = 1) assuming calibration.current
}
scope local_scope {
  check measured: reading accept chi2 <= 9
}
"#;

const INLINE: &str = r#"
theory proposal {
  predict lab.reading = 2
}
audit proposal against local_scope
"#;

fn cli(root: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_plumb"));
    cmd.current_dir(root)
        .env("PLUMB_CACHE_DIR", root.join(".cache"))
        .env("PLUMB_OFFLINE", "1");
    cmd
}

fn json_result(cmd: &mut Command, code: i32) -> Value {
    let output = cmd.arg("--json").output().unwrap();
    assert_eq!(output.status.code(), Some(code), "{cmd:?} {output:?}");
    serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{cmd:?} {output:?}"))
}

fn run(root: &Path, args: &[&str]) -> Value {
    json_result(cli(root).args(args), 0)
}

fn check(root: &Path, name: &str) -> Value {
    lock_dir(root).unwrap();
    run(root, &["check", "model.plumb", "--locked", "--out", name])
}

fn case(root: &Path, case: &str) -> Value {
    run(
        root,
        &[
            "audit",
            "model.plumb",
            "--case",
            case,
            "--locked",
            "--out",
            case,
        ],
    )
}

fn change<'a>(diff: &'a Value, path: &str) -> &'a Value {
    diff["scientific"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["path"] == path)
        .unwrap_or_else(|| panic!("missing {path} in {diff}"))
}

#[test]
fn pricing_and_study_limits_are_separate_from_changes_to_observational_evidence() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("model.plumb"), CASES).unwrap();
    lock_dir(root).unwrap();
    let original: plumb::domain::Receipt = serde_json::from_value(case(root, "null")).unwrap();
    let mut repriced = original.clone();
    let summary = repriced.body.audit_summary.as_mut().unwrap();
    summary.complexity.price += 1;
    summary.study_admission =
        plumb::domain::StudyAdmission::assess(vec![plumb::domain::StudyLimit {
            scope: "std.gravity.cassini".into(),
            metric: plumb::domain::LimitMetric::Price,
            maximum: 0,
            actual: summary.complexity.price,
        }]);
    let diff = plumb::evaluate::diff::diff_receipts(&original, &repriced).unwrap();
    assert!(!diff.same_body);
    assert!(diff.scientific.is_empty());
    assert!(
        diff.policy
            .iter()
            .any(|c| c.path == "/body/audit_summary/complexity/price")
    );
    assert!(
        diff.policy
            .iter()
            .any(|c| c.path == "/body/audit_summary/study_admission/status")
    );
}

#[test]
fn diff_finds_changed_conflict_evidence_even_with_an_unchanged_status() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("model.plumb"), CASES).unwrap();
    lock_dir(root).unwrap();
    let pass = case(root, "null");
    let conflict = case(root, "excluded");
    let further = case(root, "further");
    let diff = run(
        root,
        &["diff", "null/receipt.json", "excluded/receipt.json"],
    );
    assert_eq!(diff["same_body"], false);
    assert_eq!(diff["old_attempt_id"], pass["envelope"]["attempt_id"]);
    assert_eq!(diff["new_attempt_id"], conflict["envelope"]["attempt_id"]);
    assert_eq!(
        change(&diff, "/body/audit_summary/status")["old"],
        "consistent"
    );
    assert_eq!(
        change(&diff, "/body/audit_summary/status")["new"],
        "contradicted"
    );
    assert_eq!(
        change(&diff, "/body/audit_summary/tested_domain/fixed/offset")["area"],
        "domain"
    );
    assert_eq!(change(&diff, "/body/coverage/counts/conflict")["new"], 1);
    assert_eq!(
        diff["comparison_refusals"],
        run(
            root,
            &["compare", "null/receipt.json", "excluded/receipt.json"]
        )
    );
    assert_eq!(diff, run(root, &["diff", "null", "excluded"]));

    let changed = run(root, &["diff", "excluded", "further"]);
    for suffix in [
        "disposition/outcome/witness",
        "measures/chi2_min/lo",
        "measures/chi2_min/hi",
    ] {
        let path = format!("/body/findings/std.gravity.cassini::cassini/{suffix}");
        let delta = change(&changed, &path);
        assert_eq!(delta.get("old"), conflict.pointer(&path));
        assert_eq!(delta.get("new"), further.pointer(&path));
        assert_ne!(delta["old"], delta["new"]);
    }
    let text = cli(root)
        .args(["diff", "excluded", "further"])
        .output()
        .unwrap();
    assert!(text.status.success());
    let text = String::from_utf8(text.stdout).unwrap();
    assert!(
        text.contains("witness") && text.contains("plumb compare"),
        "{text}"
    );
}

#[test]
fn diff_tracks_assumptions_lineage_refusals_and_open_goals() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("model.plumb"), INLINE).unwrap();
    let referee = root.join("referee.plumb");
    fs::write(&referee, REFEREE).unwrap();
    check(root, "first");
    fs::write(
        &referee,
        REFEREE
            .replace("original", "alternative")
            .replace("current", "updated"),
    )
    .unwrap();
    check(root, "second");
    let diff = run(root, &["diff", "first", "second"]);
    let path = "/body/findings/local_scope::measured";
    let removed = change(
        &diff,
        &format!("{path}/assumptions/assumptions/calibration.current"),
    );
    assert_eq!(removed["area"], "assumptions");
    assert!(removed.get("new").is_none());
    let lineage = change(&diff, &format!("{path}/observed/0/lineage/definitions"));
    assert_eq!(lineage["area"], "observations");
    assert_eq!(lineage["new"], json!(["referee.alternative"]));
    let comparison = run(root, &["compare", "first", "second"]);
    assert_eq!(comparison, diff["comparison_refusals"]);
    assert!(
        comparison
            .as_array()
            .unwrap()
            .iter()
            .any(|entry| entry["obligation_id"] == "local_scope::measured")
    );

    fs::write(
        root.join("model.plumb"),
        INLINE.replace("reading = 2", "reading = 1"),
    )
    .unwrap();
    check(root, "candidate");
    let comparison = run(root, &["compare", "second", "candidate"]);
    assert!(!comparison.as_array().unwrap().is_empty());
    assert!(
        comparison
            .as_array()
            .unwrap()
            .iter()
            .all(|entry| entry["status"] == "comparable"),
        "{comparison}"
    );

    fs::write(
        root.join("model.plumb"),
        INLINE.replace("predict lab.reading = 2", ""),
    )
    .unwrap();
    check(root, "blocked");
    let diff = run(root, &["diff", "second", "blocked"]);
    assert_eq!(
        change(&diff, &format!("{path}/disposition/reason"))["new"],
        "missing_bridge"
    );
    assert_eq!(
        change(&diff, "/body/coverage/first_blocked").get("old"),
        Some(&Value::Null)
    );
    assert_eq!(
        change(&diff, "/body/open_goals")["new"][0]["kind"],
        "missing_prediction"
    );
    assert_eq!(diff["comparison_refusals"][0]["status"], "refused");
}

#[test]
fn diff_keeps_attempt_noise_out_of_science_and_refuses_malformed_evidence() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("model.plumb"),
        "claim test: 1 == 1 by exact_rational",
    )
    .unwrap();
    let original = check(root, "first");
    let second = root.join("second.json");
    let mut altered = original.clone();
    altered["envelope"]["timestamp_utc"] = json!("unix:0");
    altered["envelope"]["certificate_memo_hits"] = json!(["a".repeat(64)]);
    fs::write(&second, altered.to_string()).unwrap();
    let diff = run(root, &["diff", "first", "second.json"]);
    assert_eq!(diff["same_body"], true);
    for group in ["scientific", "policy", "provenance", "comparison_refusals"] {
        assert_eq!(diff[group], json!([]));
    }
    assert_eq!(diff["packaging"].as_array().unwrap().len(), 2);

    let reproduced = run(root, &["replay", "first"]);
    assert_eq!(run(root, &["replay", "second.json"]), reproduced);
    let mut tampered = original.clone();
    tampered["body"]["coverage"]["total_obligations"] = json!(0);
    let mut unknown = original.clone();
    unknown["envelope"]["command"] = json!("ignored");
    let duplicate = original
        .to_string()
        .replacen(r#""body":{"#, r#""body":{"coverage":{},"#, 1);
    for (contents, why) in [
        (tampered.to_string(), "digest mismatch"),
        (unknown.to_string(), "unknown field"),
        (duplicate, "duplicate JSON key"),
        ("{".to_owned(), "invalid JSON"),
    ] {
        fs::write(&second, contents).unwrap();
        replay_error(root, &["second.json"], why);
        for args in [
            ["diff", "first", "second.json"],
            ["diff", "second.json", "first"],
        ] {
            let error = json_result(cli(root).args(args), 2);
            assert_eq!(error["status"], "error");
            assert!(error["message"].as_str().unwrap().contains(why), "{error}");
        }
    }
}

fn replay_error(root: &Path, args: &[&str], why: &str) {
    let report = json_result(cli(root).arg("replay").args(args), 2);
    assert_eq!(report["status"], "error");
    assert!(
        report["message"].as_str().unwrap().contains(why),
        "{report}"
    );
}

#[test]
fn repinning_equivalent_witness_bytes_only_changes_provenance() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    for (out, bytes) in [
        ("compact", r#"{"offset":"1e-4"}"#),
        ("pretty", r#"{ "offset" : "1e-4" }"#),
    ] {
        let hash = plumb::evidence::sha256_hex(bytes.as_bytes());
        let source = CASES.replace(
            "fix offset = 1e-4",
            &format!("fix offset = 1e-4\n  witness from \"point.json\" sha256 \"{hash}\""),
        );
        fs::write(root.join("model.plumb"), source).unwrap();
        fs::write(root.join("point.json"), bytes).unwrap();
        lock_dir(root).unwrap();
        run(
            root,
            &[
                "audit",
                "model.plumb",
                "--case",
                "excluded",
                "--locked",
                "--out",
                out,
            ],
        );
    }
    let diff = run(root, &["diff", "compact", "pretty"]);
    assert_eq!(diff["same_body"], false);
    assert_eq!(diff["scientific"], json!([]));
    assert!(
        diff["provenance"]
            .as_array()
            .unwrap()
            .iter()
            .any(|entry| { entry["path"] == "/body/audit_summary/experiment/witness_sha256" })
    );
}

#[test]
fn replay_reproduces_named_conflict_with_pinned_witness_in_a_relocated_workspace() {
    use plumb::evidence::sha256_hex;
    let dir = tempdir().unwrap();
    let root = dir.path();
    let bytes = r#"{"offset":"1e-4"}"#;
    let source = CASES.replace(
        "fix offset = 1e-4",
        &format!(
            "fix offset = 1e-4\n  witness from \"point.json\" sha256 \"{}\"",
            sha256_hex(bytes.as_bytes())
        ),
    );
    fs::write(root.join("model.plumb"), &source).unwrap();
    fs::write(root.join("point.json"), bytes).unwrap();
    lock_dir(root).unwrap();
    let archived = case(root, "excluded");
    let receipt_path = root.join("excluded/receipt.json");
    let report_path = root.join("excluded/report.md");
    let snapshot = || {
        (
            fs::read(&receipt_path).unwrap(),
            fs::read(&report_path).unwrap(),
        )
    };
    let original = snapshot();

    let result = run(root, &["replay", "excluded/receipt.json"]);
    assert_eq!(result["status"], "reproduced");
    assert_eq!(result["case"], "excluded");
    assert_eq!(result["scientific"], json!([]));
    assert_eq!(
        result["actual_body_sha256"],
        archived["envelope"]["body_sha256"]
    );
    for key in [
        "attempt_id",
        "compiler_sha256",
        "build_id",
        "std_lock_sha256",
        "workspace_lock_sha256",
        "inputs_sha256",
        "ir_sha256",
    ] {
        assert_eq!(result[key], archived["envelope"][key], "{key}");
    }
    assert_eq!(run(root, &["replay", "excluded"]), result);
    replay_error(
        root,
        &["excluded", "--fix", "point.json"],
        "does not take an external",
    );

    let relocated = tempdir().unwrap();
    for file in ["model.plumb", "point.json", "plumb.lock"] {
        fs::rename(root.join(file), relocated.path().join(file)).unwrap();
    }
    replay_error(root, &["excluded"], "--target");
    let target = relocated.path().join("model.plumb");
    let replay = ["excluded", "--target", target.to_str().unwrap()];
    let moved = run(root, &["replay", replay[0], replay[1], replay[2]]);
    assert_eq!(moved["status"], "reproduced");
    assert_eq!(moved["actual_body_sha256"], result["actual_body_sha256"]);
    fs::write(relocated.path().join("point.json"), "{}").unwrap();
    replay_error(root, &replay, "differs from its declared SHA-256");
    fs::remove_file(relocated.path().join("point.json")).unwrap();
    replay_error(root, &replay, "point.json");
    assert_eq!(snapshot(), original);
    assert_eq!(fs::read_dir(root.join("excluded")).unwrap().count(), 2);
}

#[test]
fn replay_restores_explicit_audit_selection_and_requires_original_coordinate_bytes() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let theory = CASES.split("audit null").next().unwrap();
    fs::write(
        root.join("model.plumb"),
        format!("{theory}\ntheory another {{}}"),
    )
    .unwrap();
    lock_dir(root).unwrap();
    let value = r#"{"offset":"0"}"#;
    for (flag, name) in [("--fix", "fixed"), ("--witness", "witness")] {
        fs::write(root.join("coordinates.json"), value).unwrap();
        run(
            root,
            &[
                "audit",
                "model.plumb",
                "--locked",
                "--scope",
                "std.gravity.cassini",
                "--theory",
                "light_time",
                flag,
                "coordinates.json",
                "--out",
                name,
            ],
        );
        replay_error(root, &[name], flag);
        let replay = ["replay", name, flag, "coordinates.json"];
        let result = run(root, &replay);
        assert!(result.get("case").is_none());
        assert_eq!(result["status"], "reproduced");
        fs::write(root.join("coordinates.json"), format!("{value}\n")).unwrap();
        replay_error(root, &replay[1..], "SHA-256");
    }
}

#[test]
fn replay_checks_all_pins_including_unused_modules_and_the_exact_lock() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let path = root.join("model.plumb");
    let extra = root.join("unused.plumb");
    let lock = root.join("plumb.lock");
    fs::write(&path, "claim truth: 1 == 1 by exact_rational").unwrap();
    fs::write(&extra, "def spare = 1").unwrap();
    run(root, &["check", "model.plumb", "--out", "live"]);
    replay_error(root, &["live"], "--locked");
    check(root, "locked");
    let lock_bytes = fs::read(&lock).unwrap();
    assert_eq!(run(root, &["replay", "locked"])["status"], "reproduced");
    fs::write(&extra, "def spare = 2").unwrap();
    replay_error(root, &["locked"], "unused.plumb");
    fs::write(&extra, "def spare = 1").unwrap();
    fs::write(&lock, [&lock_bytes[..], b"\n"].concat()).unwrap();
    replay_error(root, &["locked"], "workspace_lock_sha256");
    fs::write(&lock, br#"{"modules":{},"modules":{}}"#).unwrap();
    replay_error(root, &["locked"], "duplicate JSON key");
    fs::remove_file(&lock).unwrap();
    replay_error(root, &["locked"], "missing required workspace lockfile");
    assert!(!lock.exists());
    fs::write(&lock, &lock_bytes).unwrap();
    fs::write(&path, "claim truth: 1 == 2 by exact_rational").unwrap();
    replay_error(root, &["locked"], "lockfile pin");
    assert_eq!(fs::read(&lock).unwrap(), lock_bytes);
    lock_dir(root).unwrap();
    replay_error(root, &["locked"], "workspace_lock_sha256");
}

#[test]
fn replay_rejects_positional_records_even_with_matching_pins() {
    use plumb::evidence::sha256_hex;
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("model.plumb"),
        "role demo.reading\nartifact ax: Axes from \"axes.json\"\nclaim truth: 1 == 1 by exact_rational",
    )
    .unwrap();
    let axes = root.join("axes.json");
    let manifest = json!({
        "schema_version": "plumb.axis_manifest/v1",
        "id": "rows",
        "items": [{"id":"a", "role":"demo.reading", "unit":"1", "coordinate":0}]
    });
    fs::write(&axes, manifest.to_string()).unwrap();
    let original: plumb::domain::Receipt = serde_json::from_value(check(root, "first")).unwrap();
    assert_eq!(run(root, &["replay", "first"])["status"], "reproduced");
    let path = root.join("plumb.lock");
    let lock: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let reject = |bad: Value| {
        let bytes = serde_json::to_vec(&bad).unwrap();
        fs::write(&path, &bytes).unwrap();
        let mut receipt = original.clone();
        receipt.envelope.workspace_lock_sha256 = Some(sha256_hex(&bytes));
        rehashed(&root.join("edited.json"), receipt);
        replay_error(root, &["edited.json"], "expected a JSON object");
        assert!(lock_dir(root).is_err());
        assert_eq!(fs::read(&path).unwrap(), bytes);
    };
    reject(json!([
        lock["schema_version"],
        lock["modules"],
        lock["artifacts"]
    ]));
    let mut bad = lock.clone();
    let module = &lock["modules"]["model"];
    bad["modules"]["model"] = json!([
        module["path"],
        module["sha256"],
        module["byte_length"],
        module["revision"],
        null,
        module["imports"],
        module["artifacts"]
    ]);
    reject(bad);
    let mut bad = lock.clone();
    let pin = &lock["artifacts"]["axes.json"];
    bad["artifacts"]["axes.json"] = json!([pin["path"], pin["sha256"], pin["byte_length"]]);
    reject(bad);

    let mut bad = lock;
    let mut positional = manifest;
    positional["items"][0] = json!(["a", "demo.reading", "1", 0]);
    let bytes = serde_json::to_vec(&positional).unwrap();
    fs::write(axes, &bytes).unwrap();
    let pin = &mut bad["artifacts"]["axes.json"];
    pin["sha256"] = sha256_hex(&bytes).into();
    pin["byte_length"] = bytes.len().into();
    reject(bad);
}

#[test]
fn replay_rechecks_a_custom_standard_library_and_ignores_parent_packaging() {
    let dir = tempdir().unwrap();
    let root = dir.path().join("experiment");
    let std = dir.path().join("std");
    fs::create_dir(&root).unwrap();
    fs::create_dir(&std).unwrap();
    let reference = std.join("reference.plumb");
    fs::write(&reference, "def exact = 1").unwrap();
    fs::write(
        root.join("model.plumb"),
        "import std.reference\nclaim truth: std.reference.exact == 1 by exact_rational",
    )
    .unwrap();
    lock_dir(&std).unwrap();
    lock_dir(&root).unwrap();
    let check = ["check", "model.plumb", "--locked", "--std", "../std"];
    let first = json_result(cli(&root).args(check).args(["--out", "first"]), 0);
    json_result(
        cli(&root)
            .args(check)
            .args(["--parent", "first/receipt.json", "--out", "linked"]),
        0,
    );
    let diff = run(&root, &["diff", "first", "linked"]);
    assert_eq!(diff["same_body"], true);
    assert_eq!(diff["scientific"], json!([]));
    assert_eq!(diff["provenance"], json!([]));
    assert!(diff["packaging"].as_array().unwrap().iter().any(|entry| {
        entry["path"] == "/envelope/predecessor_attempt_id"
            && entry["new"] == first["envelope"]["attempt_id"]
    }));
    let replay = ["replay", "linked", "--std", "../std"];
    assert_eq!(run(&root, &replay)["status"], "reproduced");
    fs::write(&reference, "def exact = 2").unwrap();
    replay_error(&root, &replay[1..], "reference.plumb");
    lock_dir(&std).unwrap();
    replay_error(&root, &replay[1..], "std_lock_sha256");
}

#[test]
fn replay_rejects_missing_or_edited_data_and_does_not_repair_a_cache() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("axes.json"), r#"{"schema_version":"plumb.axis_manifest/v1","id":"a","items":[{"id":"a","role":"demo.flux","coordinate":"","unit":"1"}]}"#).unwrap();
    let csv = root.join("data.csv");
    fs::write(&csv, "1\n").unwrap();
    fs::write(
        root.join("model.plumb"),
        r#"
role demo.flux: Dimensionless
artifact ax: Axes from "axes.json"
artifact cov: CSV layout matrix from "data.csv" axes ax
measurement data: Vector[ax,Dimensionless] {value 0 noise gaussian(cov = cov)}
theory flat {predict demo.flux = 3}
compare shifted: data ~ flat accept chi2 <= 1 by gaussian_ldlt
"#,
    )
    .unwrap();
    check(root, "first");
    let empty = tempdir().unwrap();
    let result = json_result(
        cli(root)
            .env("PLUMB_CACHE_DIR", empty.path())
            .args(["replay", "first"]),
        0,
    );
    assert_eq!(result["status"], "reproduced");
    assert_eq!(fs::read_dir(empty.path()).unwrap().count(), 0);
    fs::write(&csv, "2\n").unwrap();
    replay_error(root, &["first"], "lockfile pin");
    fs::remove_file(&csv).unwrap();
    replay_error(root, &["first"], "data.csv");
    assert!(!csv.exists());
}

#[test]
fn replay_checks_the_running_binary_even_with_the_same_build_id() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let path = root.join("model.plumb");
    fs::write(&path, "claim truth: 1 == 1 by exact_rational").unwrap();
    lock_dir(root).unwrap();
    // The test executable and the CLI link the same build with different executable bytes.
    let out = root.join("other");
    let run = plumb::runner::run_check(
        &path,
        plumb::runner::RunOptions {
            locked: true,
            cache: false,
            offline: true,
            out_dir: Some(&out),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(run.receipt.envelope.build_id, plumb::runner::BUILD_ID);
    replay_error(root, &["other"], "compiler_sha256 mismatch");
}

// An editor can recalculate unkeyed hashes. Replay must independently check the inputs and result.
fn write_rehashed(path: &Path, mut receipt: plumb::domain::Receipt) {
    use plumb::evidence::{hash_audit_body, sha256_hex};
    receipt.envelope.body_sha256 = hash_audit_body(&receipt.body).unwrap();
    receipt.envelope.ir_sha256 = receipt.body.ir_sha256.clone();
    let mut stable = receipt.envelope.clone();
    stable.attempt_id.clear();
    stable.timestamp_utc.clear();
    stable.certificate_memo_hits.clear();
    receipt.envelope.attempt_id = format!(
        "attempt-{}",
        sha256_hex(&serde_json::to_vec(&stable).unwrap())
    );
    fs::write(path, serde_json::to_vec(&receipt).unwrap()).unwrap();
}

pub(super) fn rehashed(path: &Path, receipt: plumb::domain::Receipt) {
    write_rehashed(path, receipt);
    plumb::runner::load_receipt(path).unwrap();
}

#[test]
fn receipt_readers_reject_inconsistent_evidence_even_after_rehashing() {
    use plumb::domain::{Disposition, ExecutionState, Outcome, Receipt};
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("model.plumb"),
        r#"role r
measurement datum: r = 2 +- 1
theory flat { predict r = 0 }
compare score: datum ~ flat accept chi2 <= 9 by gaussian_ldlt
compare tension: datum ~ flat accept chi2 <= 1 by gaussian_ldlt
inference unmodelled: r { value 1 }
compare missing: datum ~ unmodelled by gaussian_ldlt"#,
    )
    .unwrap();
    let original: Receipt = serde_json::from_value(check(root, "first")).unwrap();
    assert_eq!(
        original.body.findings["missing"].execution,
        ExecutionState::NotRun
    );
    assert_eq!(
        original.body.findings["tension"].disposition.class_key(),
        "conflict"
    );
    assert_eq!(run(root, &["replay", "first"])["status"], "reproduced");
    let path = root.join("edited.json");
    let reject = |receipt: Receipt, why: &str| {
        write_rehashed(&path, receipt);
        let error = plumb::runner::load_receipt(&path).unwrap_err();
        assert_eq!(error.exit_code(), 2);
        assert!(error.to_string().contains(why), "{error}");
        let output = cli(root)
            .args(["compare", "first/receipt.json", "edited.json"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(why),
            "{output:?}"
        );
        super::assert_cli_refused(
            cli(root)
                .args(["diff", "edited.json", "first", "--json"])
                .output()
                .unwrap(),
            why,
        );
        replay_error(root, &["edited.json"], why);
    };
    for state in [
        ExecutionState::NotRun,
        ExecutionState::Failed {
            error: "test".into(),
        },
    ] {
        let mut bad = original.clone();
        bad.envelope.execution = state.clone();
        reject(bad, "did not complete");
        for id in ["score", "tension"] {
            let mut bad = original.clone();
            bad.body.findings.get_mut(id).unwrap().execution = state.clone();
            reject(bad, "did not complete");
        }
    }
    let mut bad = original.clone();
    bad.body.findings.get_mut("score").unwrap().obligation_id = "other".into();
    reject(bad, "obligation_id");
    let mut bad = original;
    let Disposition::Evaluated {
        outcome: Outcome::Compared { record },
    } = &mut bad.body.findings.get_mut("score").unwrap().disposition
    else {
        panic!("missing comparison");
    };
    record.value = "entire admitted box".into();
    reject(bad, "chi2");
}

#[test]
fn replay_distinguishes_rehashed_identity_errors_from_a_result_mismatch() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("model.plumb"),
        "claim truth: 1 == 1 by exact_rational",
    )
    .unwrap();
    let receipt: plumb::domain::Receipt = serde_json::from_value(check(root, "first")).unwrap();
    let path = root.join("edited.json");
    let mut changed = receipt.clone();
    changed.envelope.inputs_sha256 = "1".repeat(64);
    rehashed(&path, changed);
    replay_error(root, &["edited.json"], "inputs_sha256");
    let mut changed = receipt.clone();
    changed.envelope.std_lock_sha256 = "2".repeat(64);
    rehashed(&path, changed);
    replay_error(root, &["edited.json"], "std_lock_sha256");
    let diff = run(root, &["diff", "first", "edited.json"]);
    assert_eq!(diff["scientific"], json!([]));
    assert_eq!(
        diff["comparison_refusals"][0]["reason"],
        "incompatible_conditioning"
    );
    let mut changed = receipt.clone();
    changed.body.ir_sha256 = "3".repeat(64);
    rehashed(&path, changed);
    replay_error(root, &["edited.json"], "ir_sha256");
    let mut changed = receipt.clone();
    changed.envelope.execution = plumb::domain::ExecutionState::NotRun;
    write_rehashed(&path, changed);
    replay_error(root, &["edited.json"], "did not complete");
    let mut changed = receipt.clone();
    changed.envelope.target = "model.plumb; touch EXECUTED.plumb".into();
    rehashed(&path, changed);
    replay_error(root, &["edited.json"], "--target");
    assert!(!root.join("EXECUTED.plumb").exists());

    let mut changed = receipt.clone();
    changed.body.coverage.total_obligations += 1;
    rehashed(&path, changed);
    let bytes = fs::read(&path).unwrap();
    let mismatch = json_result(cli(root).args(["replay", "edited.json"]), 1);
    assert_eq!(mismatch["status"], "mismatch");
    assert_eq!(mismatch["actual_body_sha256"], receipt.envelope.body_sha256);
    assert_ne!(
        mismatch["actual_body_sha256"],
        mismatch["expected_body_sha256"]
    );
    assert_eq!(
        change(&mismatch, "/body/coverage/total_obligations")["new"],
        1
    );
    assert_eq!(fs::read(path).unwrap(), bytes);
}

#[test]
fn replay_rejects_reachable_lean_before_tool_discovery() {
    use plumb::domain::ExecutionState;
    use plumb::evidence::{ReceiptMetadata, build_receipt};
    use plumb::runner::{ReplayOptions, run_replay};
    let dir = tempdir().unwrap();
    let root = dir.path();
    let target = root.join("model.plumb");
    fs::write(&target, "claim truth: 1 == 1 by lean \"proof.lean\"").unwrap();
    fs::write(root.join("proof.lean"), "by decide").unwrap();
    lock_dir(root).unwrap();
    let loaded = plumb::loader::load_program_with_lock_mode(&target, None, None, true).unwrap();
    let report =
        plumb::check::check_with_modules(&[loaded.entry_file], &loaded.modules, &loaded.store);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let receipt = build_receipt(
        ReceiptMetadata {
            predecessor_attempt_id: None,
            target: target.display().to_string(),
            workspace_lock_sha256: loaded.workspace_lock_sha256,
            audit: None,
            std_lock_sha256: loaded.std_lock_sha256,
            inputs_sha256: loaded.inputs_sha256,
            execution: ExecutionState::Completed,
        },
        report.to_audit_body(None),
    )
    .unwrap();
    let path = root.join("receipt.json");
    fs::write(&path, serde_json::to_vec(&receipt).unwrap()).unwrap();
    let error = run_replay(&path, ReplayOptions::default()).unwrap_err();
    assert_eq!(error.exit_code(), 2);
    assert!(
        error.to_string().contains("does not run external Lean"),
        "{error}"
    );
}
