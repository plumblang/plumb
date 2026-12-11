use plumb::runner::lock_dir;
use serde_json::{Value, json};
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

const CASES: &str = r#"
theory light_time {
  offset in [-1, 1]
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
        change(&diff, "/body/audit_summary/fixed_parameters/offset")["area"],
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
    for suffix in ["disposition/outcome/witness", "measures/chi2_min.lo"] {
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
    for group in ["scientific", "provenance", "comparison_refusals"] {
        assert_eq!(diff[group], json!([]));
    }
    assert_eq!(diff["packaging"].as_array().unwrap().len(), 2);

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
