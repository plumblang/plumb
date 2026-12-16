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
    let contrast = &report["quantities"][format!("{HOST}::local_ladder.ceph_minus_trgb")];
    assert_eq!(contrast["unit"], "mag");
    assert_eq!(
        contrast["coordinates"],
        json!([format!("{HOST}::local_ladder.paired_host_index")])
    );
    assert!(
        report["premises"][format!("{HOST}::calibration.n4258_only")]["statement"]
            .as_str()
            .unwrap()
            .contains("NGC 4258")
    );
    assert_eq!(
        row["rules"][0]["expression"],
        "-(ceph_host_true_minus_gr - ceph_n4258_true_minus_gr) + trgb_host_minus_n4258_correction"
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
  open reduction: measurement (stars.brightening) -> ladder.distance_shift requires regime.fixed_sample "What is the response?"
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
    assert_eq!(row["routes"][0]["add_predictions"], json!([]));
    assert_eq!(
        row["routes"][0]["define_responses"],
        json!({"lab::ladder.distance_shift":"demo::reduction"})
    );
    assert_eq!(
        row["routes"][0]["review_premises"],
        json!(["lab::regime.fixed_sample"])
    );
    assert_eq!(row["reached_from"], json!(["lab::stars.brightening"]));
    assert_eq!(row["next"], "review_open_response");
    assert_eq!(theory["open_responses"][0]["kind"], "measurement");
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
            "action":"define_response","response_kind":"measurement","inputs":["stars.brightening"],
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

#[test]
fn reverse_index_keeps_the_joint_test_and_does_not_accuse_every_observation() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let cache = root.join("cache");
    let lab = r#"role sample.mass: kg
role other: kg
measurement a: sample.mass = 84 +- 2 kg
measurement b: sample.mass = 94 +- 2 kg
measurement c: sample.mass = 93 +- 3 kg
scope frozen { check mass: a, b, c accept chi2 <= 12 }
scope joint {
  check low: a accept chi2 <= 1
  check high: b accept chi2 <= 1
}
scope first { check low: a accept chi2 <= 1 }
"#;
    let theories = r#"import lab (sample.mass, other)
theory near { predict sample.mass = 84 kg }
theory far { predict sample.mass = 90 kg }
theory gap { predict other = 1 kg }
theory movable {
  param x: kg in [80 kg,100 kg]
  predict sample.mass = x
}
"#;
    fs::write(root.join("lab.plumb"), lab).unwrap();
    fs::write(root.join("candidate.plumb"), theories).unwrap();
    lock_dir(root).unwrap();
    let query = |args: &[&str]| {
        cli(
            root,
            &cache,
            &[
                &["coverage", "candidate.plumb", "--locked", "--scope"][..],
                args,
            ]
            .concat(),
        )
    };
    let report = query(&["first"]);
    let view = &report["observations"]["lab.a"];
    for (t, result) in [
        ("near", "compared"),
        ("far", "conflict"),
        ("gap", "blocked"),
        ("movable", "compared"),
    ] {
        assert_eq!(view[t][0]["block_result"], result, "{report}");
        let audit = cli(
            root,
            &cache,
            &[
                "audit",
                "candidate.plumb",
                "--scope",
                "first",
                "--theory",
                t,
                "--locked",
            ],
        );
        for key in ["audit_summary", "findings"] {
            assert_eq!(report["theories"][t][key], audit[key]);
        }
    }
    assert!(
        view["gap"][0]["goals"][0]
            .as_str()
            .unwrap()
            .contains("missing_prediction")
    );
    let together = query(&["joint", "--observation", "lab::a", "--theory", "movable"]);
    assert_eq!(together["observations"].as_object().unwrap().len(), 1);
    let rows = &together["observations"]["lab.a"]["movable"];
    assert_eq!(rows[0]["id"], "joint::global_joint");
    assert_eq!(rows[0]["block_result"], "conflict");
    assert_eq!(rows[0]["primary_core_member"], true);
    assert_eq!(rows[1]["block_result"], "compared");
    let measured = &together["theories"]["movable"]["findings"]["joint::global_joint"]["measures"];
    assert_eq!(measured["conflict_core"], "a,b");
    assert_eq!(measured["conflict_core.minimal"], "proved");
    let revision = &together["theories"]["movable"]["revision"];
    assert_eq!(
        revision["alternatives"],
        json!([["lab::sample.mass"]]),
        "{revision}"
    );
    assert_eq!(
        revision["cores"][0]["observations"],
        json!(["lab.a", "lab.b"])
    );
    assert_eq!(
        revision["predictions"]["lab::sample.mass"]["recheck"],
        json!(["lab.a", "lab.b"])
    );
    let triple = query(&["frozen", "--theory", "far", "--theory", "near"]);
    assert_eq!(
        triple["observations"]["lab.c"]["far"][0]["primary_core_member"],
        false
    );
    assert_eq!(
        triple["observations"]["lab.c"]["far"][0]["block_result"],
        "conflict"
    );
    assert_eq!(triple["theories"].as_object().unwrap().len(), 2);
    for args in [
        &["first", "--observation", "missing"][..],
        &["first", "--theory", "unknown"],
        &["first", "--theory", "near", "--theory", "near"],
    ] {
        assert_eq!(query(args)["exit_code"], 2);
    }
    let mut server = Session::start(root, &cache);
    let request = json!({"target":"candidate.plumb","scope":"joint","theories":["movable"],"observation":"lab::a","locked":true});
    let served = server.call(1, "coverage", request.clone());
    assert_eq!(served["result"], together);
    fs::write(root.join("lab.plumb"), lab.replace("94 +-", "84 +-")).unwrap();
    assert_eq!(server.call(2, "coverage", request.clone())["exit_code"], 2);
    lock_dir(root).unwrap();
    let changed = server.call(3, "coverage", request);
    assert_ne!(
        together["snapshot_sha256"],
        changed["result"]["snapshot_sha256"]
    );
    assert_eq!(
        changed["result"]["theories"]["movable"]["audit_summary"]["empirical"],
        "agreement"
    );
    server.finish();
}

#[test]
fn discovery_traces_shared_scopes_and_keeps_other_observations_out() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    fs::write(
        root.join("lab.plumb"),
        r#"role stimulus: mag
role effect: mag
role other: mag
measurement a: stimulus = 0 +- 1 mag
measurement b: effect = 0 +- 1 mag
measurement c: other = 0 +- 1 mag
scope chain {
  share witness with follow
  check first: a accept chi2 <= 1
}
scope follow {
  share witness with last
  check second: b accept chi2 <= 1
}
scope last {
  open needed: physical (stimulus) -> effect "How does the reading change?"
}
scope outside {
  open separate: measurement (stimulus) -> other "Does it depend on the stimulus?"
  check third: c accept chi2 <= 1
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("trial.plumb"),
        "import lab (stimulus)\ntheory model { predict stimulus = 0 mag }",
    )
    .unwrap();
    lock_dir(root).unwrap();
    let query = |extra: &[&str]| {
        cli(
            root,
            &root.join("cache"),
            &[&["discover", "trial.plumb", "--scope", "chain"][..], extra].concat(),
        )
    };
    let report = query(&[]);
    assert_eq!(
        report["theories"][0]["matching_scopes"],
        json!({
            "chain": {"matches":["lab::a","lab::b"],"other_observations":[],"open":["last::needed"]}
        })
    );
    assert_eq!(
        report["theories"][0]["open_responses"][0]["kind"],
        "physical"
    );
    assert_eq!(
        report["scope"]["members"],
        json!(["chain", "follow", "last"]),
        "{report}"
    );
    assert_eq!(
        report["scope"]["checks"]["follow::second"],
        json!(["lab::b"])
    );
    assert_eq!(
        report["scope"]["open"],
        json!({"last::needed":"How does the reading change?"})
    );
    assert_eq!(
        report["theories"][0]["candidates"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    assert_eq!(
        report["theories"][0]["open_responses"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(
        query(&["--observation", "b"])["theories"][0]["candidates"][0]["next"],
        "review_open_response"
    );
    assert_eq!(query(&["--observation", "c"])["exit_code"], 2);
}
#[test]
fn find_alternative_changes_and_the_whole_experiment_before_any_audit() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let cache = root.join("cache");
    fs::write(
        root.join("lab.plumb"),
        r#"role pulse: s
role path_a: s
role path_b: s
role relative: s
role delay: s
role reference: s
assumption steady: regime "Constant travel time"
rule direct: (pulse, path_a) -> relative requires steady = pulse - path_a
rule reflected: (pulse, path_b) -> relative = pulse - path_b
rule transport: (relative) -> delay = 2 * relative
measurement timing: delay = 0 +- 1 s
measurement control: reference = 0 +- 1 s
scope interferometer {
  check arrival: timing accept chi2 <= 1
  check reference_test: control accept chi2 <= 1
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("models.plumb"),
        "import lab (pulse)\ntheory example { predict pulse = 2 s }",
    )
    .unwrap();
    lock_dir(root).unwrap();
    let initial = cli(root, &cache, &["discover", "models.plumb"]);
    let search = &initial["theories"][0];
    assert_eq!(
        search["matching_scopes"],
        json!({"interferometer":{
            "matches":["lab::timing"], "other_observations":["lab::control"], "open":[]
        }})
    );
    let timing = &search["candidates"][0];
    assert_eq!(timing["in_program"], false);
    assert_eq!(timing["route_limits"], json!([]));
    let paths = timing["routes"].as_array().unwrap();
    assert_eq!(paths.len(), 2);
    assert_eq!(paths[0]["uses_seeds"], json!(["lab::pulse"]));
    assert_eq!(paths[0]["add_predictions"], json!(["lab::path_a"]));
    assert_eq!(paths[0]["review_premises"], json!(["lab::steady"]));
    assert_eq!(paths[1]["add_predictions"], json!(["lab::path_b"]));
    assert_eq!(paths[1]["review_premises"], json!([]));
    assert_eq!(
        paths[1]["via_rules"],
        json!({"lab::relative":"lab::reflected", "lab::delay":"lab::transport"})
    );
    let scope = search["matching_scopes"]
        .as_object()
        .unwrap()
        .keys()
        .next()
        .unwrap();
    let run = || {
        cli(
            root,
            &cache,
            &["coverage", "models.plumb", "--scope", scope],
        )
    };
    assert_eq!(
        run()["theories"]["example"]["audit_summary"]["status"],
        "incomplete"
    );
    fs::write(
        root.join("models.plumb"),
        r#"import lab (pulse, path_b, reference)
theory example {
  predict pulse = 2 s
  predict path_b = 2 s
  predict reference = 0 s
}
theory rival extends example { override predict path_b = 1 s }
"#,
    )
    .unwrap();
    lock_dir(root).unwrap();
    let covered = run();
    assert_eq!(
        covered["theories"]["example"]["audit_summary"]["status"],
        "consistent"
    );
    assert_eq!(
        covered["theories"]["rival"]["audit_summary"]["status"],
        "contradicted"
    );
    assert_eq!(
        covered["observations"]["lab.timing"]["rival"][0]["primary_core_member"],
        true
    );
}

#[test]
fn a_cycle_of_missing_responses_is_never_a_complete_route() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    fs::write(
        root.join("lab.plumb"),
        r#"role pulse: s
role effect: s
role reading: s
measurement timing: reading = 0 +- 1 s
scope chain {
  open first: physical (pulse, reading) -> effect "What changes?"
  open second: measurement (effect) -> reading "What is read?"
  check arrival: timing accept chi2 <= 1
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("models.plumb"),
        "import lab (pulse)\ntheory example { predict pulse = 2 s }",
    )
    .unwrap();
    lock_dir(root).unwrap();
    let initial = cli(root, &root.join("cache"), &["discover", "models.plumb"]);
    let row = &initial["theories"][0]["candidates"][0];
    assert_eq!(row["routes"], json!([]), "{initial}");
    assert_eq!(row["route_limits"], json!(["cycle through lab::reading"]));
}
#[test]
fn shared_legs_choose_one_response_and_report_limits_on_alternatives_and_depth() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut lab = String::from(
        r#"role pulse: s
role reflected: s
role left: s
role right: s
role sum_time: s
role extra_leg: s
rule first_leg: (reflected) -> left = reflected
rule other_leg: (reflected) -> right = -reflected
rule add_legs: (left, right, extra_leg) -> sum_time = left + right + extra_leg
measurement timing: sum_time = 0 +- 1 s
"#,
    );
    for i in 0..7 {
        let prev = if i == 0 {
            "pulse".to_owned()
        } else {
            format!("tick{}", i - 1)
        };
        lab.push_str(&format!(
            "role tick{i}: s\nrule shift{i}: ({prev}) -> tick{i} = {prev}\n"
        ));
    }
    lab.push_str("measurement distant: tick6 = 0 +- 1 s\nscope network {\n");
    for i in 0..65 {
        lab.push_str(&format!(
            " open gap{i}: physical (pulse) -> reflected \"Which path?\"\n"
        ));
    }
    lab.push_str(" check pair: timing accept chi2 <= 1\n}\n");
    fs::write(root.join("lab.plumb"), lab).unwrap();
    fs::write(
        root.join("models.plumb"),
        "import lab (pulse)\ntheory example { predict pulse = 2 s }",
    )
    .unwrap();
    lock_dir(root).unwrap();
    let initial = cli(root, &root.join("cache"), &["discover", "models.plumb"]);
    let rows = &initial["theories"][0]["candidates"];
    assert_eq!(rows[0]["id"], "lab::distant", "{initial}");
    assert_eq!(rows[0]["routes"], json!([]));
    assert!(
        rows[0]["route_limits"][0]
            .as_str()
            .unwrap()
            .contains("exceeds")
    );
    assert_eq!(rows[1]["id"], "lab::timing");
    assert!(rows[1]["route_limits"][0].as_str().unwrap().contains("64"));
    let routes = rows[1]["routes"].as_array().unwrap();
    assert_eq!(routes.len(), 64);
    let mut choices = std::collections::BTreeSet::new();
    for route in routes {
        assert_eq!(route["add_predictions"], json!(["lab::extra_leg"]));
        assert!(
            choices.insert(
                route["define_responses"]["lab::reflected"]
                    .as_str()
                    .unwrap()
            )
        );
    }
}
