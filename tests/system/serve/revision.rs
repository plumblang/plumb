use super::{Session, cli};
use plumb::runner::lock_dir;
use serde_json::json;
use std::fs;
use std::process::Command;
use tempfile::tempdir;

const LAB: &str = r#"role common: s
role west: s
role east: s
role earlier: s
role later: s
rule left_sum: (common, west) -> earlier = common + west
rule right_sum: (common, east) -> later = common + east
measurement first: earlier = 1 +- 0.1 s
measurement second: later = 1 +- 0.1 s
measurement third: common = 0 +- 0.1 s
scope bench {
  check left: first accept chi2 <= 1
  check right: second accept chi2 <= 1
  check monitor: third accept chi2 <= 1
}
"#;
const MODELS: &str = r#"import lab
theory initial {
  predict common = 0 s
  predict west = 0 s
  predict east = 0 s
}
theory single extends initial { override predict common = 1 s }
theory both extends initial {
  override predict west = 1 s
  override predict east = 1 s
}
theory missing { predict common = 0 s }
"#;
const QUERY: &[&str] = &[
    "coverage",
    "models.plumb",
    "--scope",
    "bench",
    "--locked",
    "--offline",
];

#[test]
fn revisit_a_shared_prediction_or_both_local_predictions_then_recheck_every_observation() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    fs::write(root.join("lab.plumb"), LAB).unwrap();
    fs::write(root.join("models.plumb"), MODELS).unwrap();
    lock_dir(root).unwrap();
    let report = cli(root, &cache, QUERY);
    let trials = &report["theories"];
    let revision = &trials["initial"]["revision"];
    assert_eq!(
        revision["alternatives"],
        json!([["lab::common"], ["lab::east", "lab::west"]]),
        "{report}"
    );
    assert_eq!(revision["alternatives_limited"], false);
    assert_eq!(revision["incomplete_core_search"], json!([]));
    assert_eq!(revision["untraced_conflicts"], json!({}));
    assert_eq!(
        revision["predictions"]["lab::common"]["recheck"],
        json!(["lab.first", "lab.second", "lab.third"])
    );
    assert_eq!(
        revision["predictions"]["lab::west"]["recheck"],
        json!(["lab.first"])
    );
    assert_eq!(
        revision["predictions"]["lab::east"]["recheck"],
        json!(["lab.second"])
    );
    assert_eq!(
        trials["single"]["revision"]["cores"][0]["observations"],
        json!(["lab.third"])
    );
    assert_eq!(trials["single"]["audit_summary"]["empirical"], "conflict");
    assert_eq!(trials["both"]["audit_summary"]["empirical"], "agreement");
    assert!(trials["both"].get("revision").is_none());
    assert_eq!(trials["missing"]["audit_summary"]["status"], "incomplete");
    assert!(trials["missing"].get("revision").is_none());
    let filtered = cli(root, &cache, &[QUERY, &["--observation", "first"]].concat());
    assert_eq!(filtered["theories"], *trials);
    let mut session = Session::start(root, &cache);
    let args = json!({"target":"models.plumb", "scope":"bench", "locked":true, "offline":true});
    assert_eq!(session.call(1, "coverage", args)["result"], report);
    session.finish();
    let text = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .args(QUERY)
        .current_dir(root)
        .output()
        .unwrap();
    assert!(text.status.success());
    let text = String::from_utf8(text.stdout).unwrap();
    assert!(
        text.contains("lab::east + lab::west") && text.contains("lab.first, lab.second, lab.third"),
        "{text}"
    );
}
#[test]
fn a_conflicting_frozen_control_cannot_be_repaired_by_editing_the_candidate() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let lab = r#"role timing: s
role temperature: K
measurement elapsed: timing = 1 +- 0.1 s
measurement ambient: temperature = 300 +- 1 K
theory frozen { predict temperature = 250 K }
compare external: ambient ~ frozen accept chi2 <= 1 by consistency_graph
scope bench {
  check clock: elapsed accept chi2 <= 1
  check external
}
"#;
    fs::write(root.join("lab.plumb"), lab).unwrap();
    fs::write(
        root.join("models.plumb"),
        "import lab\ntheory candidate { predict timing = 0 s predict temperature = 300 K }\n",
    )
    .unwrap();
    lock_dir(root).unwrap();
    let report = cli(root, &root.join("cache"), QUERY);
    let revision = &report["theories"]["candidate"]["revision"];
    assert_eq!(revision["alternatives"], json!([]), "{report}");
    assert!(
        revision["untraced_conflicts"].get("external").is_some(),
        "{revision}"
    );
    assert!(revision["predictions"].get("lab::temperature").is_none());
    assert_eq!(revision["cores"][0]["predictions"], json!(["lab::timing"]));
}

#[test]
fn a_limited_search_never_claims_to_have_found_all_changes() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let inputs: Vec<_> = (0..35).map(|i| format!("v{i}")).collect();
    let mut lab = String::new();
    let mut theory = "import lab\ntheory trial {\n".to_string();
    for input in &inputs {
        lab.push_str(&format!("role {input}: s\n"));
        theory.push_str(&format!("  predict {input} = 0 s\n"));
    }
    lab.push_str(&format!(
        "role elapsed: s\nrule total: ({}) -> elapsed = {}\n",
        inputs.join(", "),
        inputs.join(" + ")
    ));
    lab.push_str("measurement recorded: elapsed = 1 +- 0.1 s\nscope bench { check timing: recorded accept chi2 <= 1 }\n");
    theory.push_str("}\n");
    fs::write(root.join("lab.plumb"), lab).unwrap();
    fs::write(root.join("models.plumb"), theory).unwrap();
    lock_dir(root).unwrap();
    let report = cli(root, &root.join("cache"), QUERY);
    let revision = &report["theories"]["trial"]["revision"];
    assert_eq!(revision["alternatives_limited"], true, "{report}");
    assert_eq!(revision["alternatives"].as_array().unwrap().len(), 32);
    assert_eq!(
        revision["predictions"].as_object().unwrap().len(),
        inputs.len()
    );
}
