use super::{Session, cli};
use plumb::runner::lock_dir;
use serde_json::{Value, json};
use std::fs;
use std::process::Command;
use tempfile::tempdir;

const CLOCK: &str = r#"role clock: s
role delay: s
role echo: s "Time between transmission and reception."
role tone: Hz
role extra: s
role epoch: s
role drift(z: epoch): s
role guarded: s
assumption linear: regime "Short paths only"
rule reflection: (delay) -> echo = 2 * delay
rule conditional: (delay) -> guarded requires linear = delay
measurement previous: clock = 0 +- 1 s
measurement logbook: echo = 0 +- 1 s
scope bench { check known: previous accept chi2 <= 1 }
"#;

const MODELS: &str = r#"import lab
theory a {
  predict clock = 0 s
  predict delay = 0 s
  predict tone = 0 Hz
  predict drift(z) = z
}
theory b extends a { override predict delay = 1 s }
theory chirp extends a { override predict tone = 500 Hz }
theory rejected extends a { override predict clock = 10 s }
theory incomplete { predict extra = 1 s }
"#;

fn prepare(root: &std::path::Path, lab: &str, models: &str) {
    fs::write(root.join("lab.plumb"), lab).unwrap();
    fs::write(root.join("models.plumb"), models).unwrap();
    lock_dir(root).unwrap();
}

const SEARCH: &[&str] = &[
    "coverage",
    "models.plumb",
    "--scope",
    "bench",
    "--offline",
    "--locked",
    "--suggest",
];

#[test]
fn find_a_measurement_by_rule_then_cover_the_remaining_pair_without_ranking_units() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    prepare(root, CLOCK, MODELS);
    let cache = root.join("cache");
    let report = cli(root, &cache, SEARCH);
    let search = &report["suggestions"];
    assert_eq!(
        search["shortlist"],
        json!([
            {"role":"lab::echo","additional_pairs":[["a","b"],["b","chirp"]]},
            {"role":"lab::tone","additional_pairs":[["a","chirp"]]}
        ]),
        "{report}"
    );
    assert_eq!(search["unseparated_pairs"], json!([]));
    assert_eq!(search["comparable_pairs"].as_array().unwrap().len(), 3);
    assert!(
        search["excluded"]["incomplete"]
            .as_str()
            .unwrap()
            .contains("incomplete")
    );
    assert!(
        search["excluded"]["rejected"]
            .as_str()
            .unwrap()
            .contains("contradicted")
    );
    let roles = &search["roles"];
    assert_eq!(roles["lab::echo"]["next"], "review_existing_observations");
    assert_eq!(roles["lab::echo"]["observations"], json!(["lab::logbook"]));
    assert_eq!(roles["lab::echo"]["audited"], json!({}));
    assert_eq!(
        roles["lab::echo"]["predictions"]["b"]["route"]["lab::echo"],
        "lab::reflection"
    );
    assert_eq!(roles["lab::echo"]["comparisons"][0]["gap_lower"], "2");
    assert_eq!(
        roles["lab::echo"]["comparisons"][0]["sensitivity"]["extra_bias_contact_per_model"],
        "1"
    );
    assert_eq!(roles["lab::echo"]["comparisons"][1]["result"], "overlap");
    assert_eq!(roles["lab::clock"]["next"], "seek_another_discriminator");
    assert_eq!(
        roles["lab::clock"]["audited"]["chirp"],
        json!(["lab::previous"])
    );
    assert_eq!(roles["lab::tone"]["next"], "design_measurement");
    assert!(
        roles["lab::guarded"]["unavailable"]["a"]
            .as_str()
            .unwrap()
            .contains("linear")
    );
    assert_eq!(roles["lab::drift"]["next"], "define_scalar_statistic");
    assert_eq!(roles["lab::drift"]["coordinates"], json!(["lab::epoch"]));
    assert!(roles.get("lab::extra").is_none());
    assert!(report.get("forecast").is_none());
    assert!(search["gaussian"].is_null());
    let regular = cli(root, &cache, &SEARCH[..SEARCH.len() - 1]);
    for field in ["snapshot_sha256", "observations", "theories"] {
        assert_eq!(report[field], regular[field]);
    }
    let mut session = Session::start(root, &cache);
    let args = json!({"target":"models.plumb","scope":"bench", "offline":true,"locked":true,"suggest":true});
    assert_eq!(session.call(1, "coverage", args)["result"], report);
    session.finish();
    let text = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(root)
        .args(SEARCH)
        .output()
        .unwrap();
    assert!(text.status.success());
    let rendered = String::from_utf8(text.stdout).unwrap();
    for message in [
        "1. lab::echo",
        "2. lab::tone",
        "Time between transmission",
        "Excluded  rejected",
        "define scalar statistic",
    ] {
        assert!(rendered.contains(message), "{rendered}");
    }
}

#[test]
fn the_precision_suggestion_matches_an_independent_one_row_study() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let cache = root.join("cache");
    let design = r#"study echo_test {
  datasets ["control", "new"]
  reviewed lab.previous
  identity lab.previous = ["control"]
  forecast echo against bench {
    null a
    alternative b
    unit "s"
    sample "night" uses ["new"]
    selection "Fixed before opening"
    row "pulse" weight 1
    bias 0
    gaussian independent sigma 0.1 repeats 1
    size 0.005 power 0.90
  }
}"#;
    fs::write(root.join("study.plumb"), design).unwrap();
    prepare(root, CLOCK, MODELS);
    let pair = ["--theory", "b", "--theory", "a"];
    let suggested = cli(
        root,
        &cache,
        &[SEARCH, &pair, &["--size", "1/200", "--power", "0.9"]].concat(),
    );
    let s = &suggested["suggestions"];
    let echo = &s["roles"]["lab::echo"];
    let comparison = &echo["comparisons"][0];
    assert_eq!(comparison["theories"], json!(["a", "b"]), "{suggested}");
    let named = cli(
        root,
        &cache,
        &[
            &SEARCH[..SEARCH.len() - 1],
            &pair,
            &["--forecast", "lab::echo"],
        ]
        .concat(),
    );
    assert_eq!(named["forecast"]["predictions"], echo["predictions"]);
    let study = cli(
        root,
        &cache,
        &[
            "forecast",
            "models.plumb",
            "--study",
            "study.plumb",
            "--locked",
        ],
    );
    assert_eq!(study["power"]["verdict"], "sufficient", "{study}");
    for key in ["size_quantile", "power_quantile"] {
        assert_eq!(s["gaussian"][key], study["power"][key]);
    }
    assert_eq!(
        comparison["sensitivity"]["sufficient_standard_error"],
        study["power"]["test"]["sufficient_sigma"]
    );
    assert!(suggested.get("commitment_sha256").is_none());
    let mut session = Session::start(root, &cache);
    let params = json!({"target":"models.plumb","scope":"bench","theories":["b","a"],"offline":true,"locked":true,"suggest":true,"size":"1/200","power":"0.9"});
    assert_eq!(
        session.call(1, "coverage", params.clone())["result"],
        suggested
    );
    for (i, (key, value)) in [
        ("size", json!("1/2")),
        ("power", json!("1")),
        ("size", json!("0/0")),
        ("power", Value::Null),
        ("theories", json!(["a"])),
        ("suggest", json!(false)),
        ("forecast", json!("echo")),
    ]
    .into_iter()
    .enumerate()
    {
        let mut invalid = params.clone();
        invalid[key] = value;
        let err = session.call(2 + i as u64, "coverage", invalid);
        assert_eq!(err["exit_code"], 2, "{err}");
    }
    session.finish();
}
#[test]
fn repeats_missing_predictions_and_unresolved_ranges_are_distinct() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    prepare(
        root,
        CLOCK,
        r#"import lab
theory zero {
  predict clock = 0 s
  predict delay = 0 s
  predict extra = 4 s
}
theory shifted {
  param d in [0, 1]
  predict clock = 0.5 s
  predict delay = (d * d - d + 0.5) * 1 s
}
"#,
    );
    let report = cli(root, &root.join("cache"), SEARCH);
    let search = &report["suggestions"];
    let rows = &search["roles"];
    assert_eq!(search["shortlist"][0]["role"], "lab::clock", "{report}");
    assert_eq!(rows["lab::clock"]["next"], "consider_independent_repeat");
    assert_eq!(rows["lab::extra"]["next"], "review_missing_predictions");
    assert!(
        rows["lab::extra"]["unavailable"]["shifted"]
            .as_str()
            .unwrap()
            .contains("no prediction path")
    );
    assert_eq!(rows["lab::delay"]["comparisons"][0]["result"], "unresolved");
    assert_eq!(rows["lab::delay"]["next"], "refine_bounds_or_find_witness");
    assert!(
        rows["lab::delay"]["comparisons"][0]
            .get("sensitivity")
            .is_none()
    );
}

#[test]
fn a_single_survivor_does_not_generate_a_pair_or_a_power_claim() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    prepare(root, CLOCK, MODELS);
    let report = cli(
        root,
        &root.join("cache"),
        &[SEARCH, &["--theory", "rejected", "--theory", "a"]].concat(),
    );
    let search = &report["suggestions"];
    assert_eq!(search["shortlist"], json!([]));
    assert_eq!(search["comparable_pairs"], json!([]));
    assert_eq!(search["roles"]["lab::delay"]["next"], "review_audits");
    assert_eq!(search["roles"]["lab::delay"]["comparisons"], json!([]));
}
#[test]
fn a_connected_question_reaches_the_experiment_without_supplying_a_prediction() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let lab = format!(
        r#"{CLOCK}
role duration: s
role reading: s
role adjusted: s
role unrelated: s
rule subtract: (reading, clock) -> adjusted = reading - clock
scope questions {{
  open mechanism: physical (delay, extra) -> duration "What delays the pulse?"
  open estimator: measurement (duration) -> reading requires linear "Which pulses are recorded?"
  open other: measurement (extra) -> unrelated "What is unconnected?"
  open alternative: physical (delay) -> echo "Is there another route?"
}}
"#
    );
    prepare(root, &lab, MODELS);
    let search = &cli(root, &root.join("cache"), SEARCH)["suggestions"];
    let rows = &search["roles"];
    let gaps = &search["open_responses"];
    assert_eq!(gaps["questions::mechanism"]["kind"], "physical", "{search}");
    assert_eq!(
        gaps["questions::mechanism"]["inputs"],
        json!(["lab::delay", "lab::extra"])
    );
    assert_eq!(
        gaps["questions::estimator"],
        json!({
            "kind": "measurement", "inputs": ["lab::duration"], "output": "lab::reading",
            "requires": ["lab::linear"], "question": "Which pulses are recorded?"
        })
    );
    assert!(gaps.get("questions::other").is_none());
    assert!(rows.get("lab::unrelated").is_none());
    for name in ["lab::reading", "lab::adjusted"] {
        let row = &rows[name];
        assert_eq!(
            row["open_responses"],
            json!(["questions::estimator", "questions::mechanism"])
        );
        assert_eq!(row["next"], "review_open_response");
        assert_eq!(row["predictions"], json!({}));
        assert_eq!(row["comparisons"], json!([]));
        assert_eq!(row["separates"], json!([]));
    }
    assert_eq!(
        rows["lab::echo"]["open_responses"],
        json!(["questions::alternative"])
    );
    assert_eq!(search["shortlist"][0]["role"], "lab::echo");
    assert_eq!(rows["lab::echo"]["next"], "review_existing_observations");
    let text = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(root)
        .args(SEARCH)
        .output()
        .unwrap();
    assert!(text.status.success());
    let rendered = String::from_utf8(text.stdout).unwrap();
    for message in [
        "Open measurement response",
        "Which pulses are recorded?",
        "Requires  lab::linear",
        "Connected question  questions::mechanism",
    ] {
        assert!(rendered.contains(message), "{rendered}");
    }
}

#[test]
fn cyclic_questions_do_not_bootstrap_answers_or_hide_the_missing_step() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let lab = format!(
        r#"{CLOCK}
role change: s
role recorded: s
scope questions {{
  open first: physical (delay, recorded) -> change "What changes?"
  open second: measurement (change) -> recorded "What is recorded?"
}}
"#
    );
    prepare(root, &lab, MODELS);
    let search = &cli(root, &root.join("cache"), SEARCH)["suggestions"];
    for name in ["lab::change", "lab::recorded"] {
        let row = &search["roles"][name];
        assert_eq!(row["next"], "review_open_response");
        assert_eq!(
            row["open_responses"],
            json!(["questions::first", "questions::second"])
        );
        assert_eq!(row["predictions"], json!({}));
    }
}

#[test]
fn a_study_limit_is_visible_separately_from_empirical_agreement() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let lab = CLOCK.replace("check known", "limit free_parameters <= 0\n check known");
    prepare(
        root,
        &lab,
        r#"import lab
theory fixed { predict clock = 0 s predict delay = 0 s }
theory varied {
  param t in [1, 2]
  predict clock = 0 s
  predict delay = t * 1 s
}
"#,
    );
    let search = &cli(root, &root.join("cache"), SEARCH)["suggestions"];
    assert_eq!(
        search["study_limits_exceeded"],
        json!(["varied"]),
        "{search}"
    );
    assert_eq!(search["comparable_pairs"], json!([["fixed", "varied"]]));
    assert_eq!(search["shortlist"][0]["role"], "lab::echo");
}
