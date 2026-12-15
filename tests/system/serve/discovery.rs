use super::{Session, cli};
use plumb::runner::lock_dir;
use serde_json::{Value, json};
use std::fs;
use std::process::Command;
use tempfile::tempdir;

const HOST: &str = "std.astronomy.ladder.same_host";
const SCOPE: &str = "std.cosmology.same_host";
const STAR: &str = r#"import std.astronomy.ladder.same_host (local_ladder.ceph_host_true_minus_gr)
theory shift {
  predict local_ladder.ceph_host_true_minus_gr = 0.05 mag
}
"#;

#[test]
fn discovery_without_observations_reports_unimported_role_lineage_and_next_steps() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let cache = root.join("no-cache");
    fs::write(root.join("star.plumb"), STAR).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .args(["discover", "star.plumb", "--offline", "--json"])
        .current_dir(root)
        .env("PLUMB_CACHE_DIR", &cache)
        .env("PLUMB_STD_DATA_DIR", root.join("empty"))
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(fs::read_dir(root).unwrap().count(), 1);
    assert_eq!(report["warnings"], json!([]));
    assert_eq!(report["evaluated"], false);
    assert_eq!(report["modules"], plumb::stdlib::EMBEDDED_STD.len() + 1);
    let rows = report["theories"][0]["candidates"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    let row = &rows[0];
    assert_eq!(row["id"], format!("{HOST}::cchp_r24_ceph_minus_trgb"));
    assert_eq!(row["in_program"], false);
    assert_eq!(row["overlap"][0], rows[1]["id"]);
    assert_eq!(row["blocks"], json!([format!("{SCOPE}::paired_hosts")]));
    assert_eq!(
        row["rules"][0]["id"],
        format!("{HOST}::n4258_stellar_contrast")
    );
    assert_eq!(
        row["requires"],
        json!([
            format!("{HOST}::calibration.n4258_only"),
            format!("{HOST}::regime.paired_stellar_reduction")
        ])
    );
    assert_eq!(
        row["missing_predictions"],
        json!([
            format!("{HOST}::local_ladder.ceph_n4258_true_minus_gr"),
            format!("{HOST}::local_ladder.trgb_host_minus_n4258_correction")
        ])
    );
    assert_eq!(row["next"], "supply_predictions");
    let local = cli(
        root,
        &cache,
        &[
            "discover",
            "star.plumb",
            "--std",
            concat!(env!("CARGO_MANIFEST_DIR"), "/std"),
        ],
    );
    assert_eq!(report, local);
    let mut session = Session::start(root, &cache);
    assert_eq!(
        session.call(1, "discover", json!({"target":"star.plumb"}))["result"],
        report
    );
    let changed = STAR.replace("0.05 mag", "0.06 mag");
    fs::write(root.join("star.plumb"), changed).unwrap();
    let new = session.call(2, "discover", json!({"target":"star.plumb"}));
    assert_ne!(
        new["result"]["catalogue_sha256"],
        report["catalogue_sha256"]
    );
    assert_eq!(new["result"]["theories"], report["theories"]);
    session.finish();
}

#[test]
fn actual_audit_decides_cancellation_conflict_and_missing_input() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let cache = root.join("cache");
    let run = |args: &[&str]| cli(root, &cache, args);
    let file = root.join("star.plumb");
    fs::write(&file, STAR).unwrap();
    let before = run(&["audit", "star.plumb", "--scope", SCOPE]);
    assert_eq!(before["audit_summary"]["status"], "incomplete", "{before}");
    let rows = run(&["discover", "star.plumb", "--scope", SCOPE]);
    assert_eq!(
        rows["theories"][0]["candidates"].as_array().unwrap().len(),
        1
    );
    assert_eq!(before, run(&["audit", "star.plumb", "--scope", SCOPE]));
    let complete = r#"import std.astronomy.ladder.same_host (
    local_ladder.ceph_host_true_minus_gr,
    local_ladder.ceph_n4258_true_minus_gr,
    local_ladder.trgb_host_minus_n4258_correction
)
theory common {
  predict local_ladder.ceph_host_true_minus_gr = 0.05 mag
  predict local_ladder.ceph_n4258_true_minus_gr = 0.05 mag
  predict local_ladder.trgb_host_minus_n4258_correction = 0 mag
}
theory changed extends common {
  override predict local_ladder.ceph_host_true_minus_gr = 1 mag
}
"#;
    fs::write(&file, complete).unwrap();
    let report = run(&[
        "discover",
        "star.plumb",
        "--observation",
        "cchp_r24_ceph_minus_trgb",
    ]);
    let theories = report["theories"].as_array().unwrap();
    assert_eq!(theories.len(), 2);
    for theory in theories {
        assert_eq!(theory["candidates"][0]["missing_predictions"], json!([]));
        assert_eq!(
            theory["candidates"][0]["next"],
            "review_conditions_and_audit"
        );
    }
    let audit = |t: &str| run(&["audit", "star.plumb", "--theory", t, "--scope", SCOPE]);
    let common = audit("common");
    assert_eq!(common["audit_summary"]["empirical"], "agreement");
    assert_eq!(audit("changed")["audit_summary"]["empirical"], "conflict");
    fs::write(file, complete.replace("0.05 mag", "0 mag")).unwrap();
    let block = format!("{SCOPE}::paired_hosts");
    assert_eq!(
        common["findings"][&block]["measures"],
        audit("common")["findings"][&block]["measures"]
    );
}

#[test]
fn discovery_follows_selective_imports_across_pins_and_rejects_changed_sources() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let cache = root.join("cache");
    let query = |extra: &[&str]| {
        cli(
            root,
            &cache,
            &[&["discover", "a.plumb"][..], extra].concat(),
        )
    };
    fs::write(
        root.join("a.plumb"),
        "import roleset (demo.a as start)\ntheory probe { predict start = 1 mag }",
    )
    .unwrap();
    fs::write(
        root.join("roleset.plumb"),
        "role demo.a: mag\nrole demo.b: mag\nrole demo.c: mag",
    )
    .unwrap();
    fs::write(
        root.join("separate.plumb"),
        r#"import roleset
rule convert: (demo.a) -> demo.b = a
rule second: (demo.b) -> demo.c = b
measurement distant: demo.c = 0 +- 1 mag {}
role unrelated: mag
measurement distractor: unrelated = 0 +- 1 mag {}
"#,
    )
    .unwrap();
    lock_dir(root).unwrap();
    let live = query(&[]);
    assert_eq!(
        live["theories"][0]["unconnected"],
        json!(["roleset::demo.a"]),
        "{live}"
    );
    let linked = query(&["--include-workspace"]);
    let rows = &linked["theories"][0]["candidates"];
    assert_eq!(rows[0]["id"], "separate::distant", "{linked}");
    assert_eq!(rows[0]["rules"].as_array().unwrap().len(), 2);
    assert_eq!(rows.as_array().unwrap().len(), 1);
    assert_eq!(rows[0]["missing_predictions"], json!([]));
    assert_eq!(query(&["--role", "demo.unknown"])["exit_code"], 2);
    fs::write(root.join("separate.plumb"), "role demo.c: mag").unwrap();
    assert_eq!(query(&["--include-workspace"])["exit_code"], 2);
}

#[test]
fn a_question_is_a_search_path_but_never_a_prediction_or_a_grant() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let source = root.join("lab.plumb");
    let lab = r#"role stars.brightening: mag
role ladder.distance_shift: mag
role ladder.calibration: mag
assumption regime.fixed_sample: regime "The same stars enter both fits."
rule calibration_response: (ladder.distance_shift) -> ladder.calibration = -distance_shift
measurement sample: ladder.calibration = 0 +- 0.1 mag
scope demo {
  open reduction: (stars.brightening) -> ladder.distance_shift requires regime.fixed_sample "What is the response?"
  check sample_check: sample accept chi2 <= 9
}
"#;
    let trial =
        "import lab (stars.brightening)\ntheory proposed { predict stars.brightening = 0.01 mag }";
    fs::write(&source, lab).unwrap();
    fs::write(root.join("trial.plumb"), trial).unwrap();
    lock_dir(root).unwrap();
    let run = |cmd: &str| {
        cli(
            root,
            &root.join("cache"),
            &[cmd, "trial.plumb", "--scope", "demo"],
        )
    };
    let trace = run("discover");
    let theory = &trace["theories"][0];
    let row = &theory["candidates"][0];
    assert_eq!(row["id"], "lab::sample");
    assert_eq!(row["open_responses"], json!(["demo::reduction"]));
    assert_eq!(row["reached_from"], json!(["lab::stars.brightening"]));
    assert_eq!(row["next"], "review_open_response");
    assert_eq!(
        theory["open_responses"][0]["requires"],
        json!(["lab::regime.fixed_sample"])
    );
    let reverse = cli(
        root,
        &root.join("cache"),
        &["discover", "lab.plumb", "--observation", "lab::sample"],
    );
    assert_eq!(
        reverse["theories"][0]["open_responses"],
        theory["open_responses"]
    );
    let goals = run("goals");
    assert_eq!(goals["status"], "incomplete");
    assert_eq!(goals["open_goals"][0]["kind"], "missing_prediction");
    let gap = &goals["open_goals"][1];
    assert_eq!(gap["kind"], "missing_response");
    assert_eq!(gap["expected_unit"], "mag");
    assert_eq!(
        gap["resolution_paths"],
        json!([{
            "action":"define_response","inputs":["stars.brightening"],
            "output":"ladder.distance_shift","requires":["regime.fixed_sample"]
        }])
    );
    assert_eq!(
        run("requirements")["obligations"]["reduction"]["open_response"],
        gap["resolution_paths"][0]
    );
    let fmt = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .args(["fmt", "lab.plumb"])
        .current_dir(root)
        .output()
        .unwrap();
    assert!(fmt.status.success(), "{fmt:?}");
    lock_dir(root).unwrap();
    assert_eq!(goals, run("goals"));
    let rule = "rule fitted_response: (stars.brightening) -> ladder.distance_shift = brightening\n";
    let supplied = format!("{rule}{lab}");
    fs::write(&source, &supplied).unwrap();
    lock_dir(root).unwrap();
    let still_open = run("goals");
    assert_eq!(still_open["status"], "incomplete");
    assert_eq!(still_open["open_goals"], json!([gap]));
    let reviewed = supplied
        .lines()
        .filter(|line| !line.contains("open reduction"))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(&source, reviewed).unwrap();
    lock_dir(root).unwrap();
    assert_eq!(run("audit")["audit_summary"]["empirical"], "agreement");
    fs::write(root.join("trial.plumb"), trial.replace("0.01 mag", "1 mag")).unwrap();
    assert_eq!(run("audit")["audit_summary"]["empirical"], "conflict");
}
