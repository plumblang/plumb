use super::{Session, cli};
use plumb::runner::lock_dir;
use serde_json::{Value, json};
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

const CASSINI: &str = "std.gravity.cassini::cassini";
const CASES: &str = r#"
theory light_time {
  param offset in [-1, 1]
  predict gravity.ppn_gamma_minus_one = offset assuming regime.ppn_metric
}
theory unconditioned { predict gravity.ppn_gamma_minus_one = 0 }
audit null: light_time against std.gravity.cassini { fix offset = 0 }
audit excluded: light_time against std.gravity.cassini { fix offset = 1e-4 }
audit blocked: unconditioned against std.gravity.cassini
"#;

fn text(root: &Path, args: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(root)
        .env("PLUMB_CACHE_DIR", root.parent().unwrap().join("cli-cache"))
        .env("PLUMB_OFFLINE", "1")
        .args(args)
        .output()
        .unwrap();
    assert!(output.status.success(), "{args:?} {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn scope_discovery_named_cases_and_receipt_explanations_agree_with_the_checker() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    fs::create_dir(&root).unwrap();
    let cache = tmp.path().join("cli-cache");
    let run = |args: &[&str]| cli(&root, &cache, args);
    let mut session = Session::start(&root, &tmp.path().join("server-cache"));

    let scope = run(&["requirements", "--scope", "std.gravity.cassini"]);
    assert_eq!(scope["status"], Value::Null);
    assert_eq!(scope["coverage"], Value::Null);
    assert_eq!(scope["provenance"]["attempt_id"], Value::Null);
    assert_eq!(
        scope["obligations"][CASSINI]["accept"],
        json!(["chi2 <= 4"])
    );
    assert_eq!(
        scope["obligations"][CASSINI]["required_roles"],
        json!(["gravity.ppn_gamma_minus_one"])
    );
    assert_eq!(
        scope["obligations"][CASSINI]["premises"],
        json!(["regime.ppn_metric", "stat.ppn_marginal"])
    );
    assert_eq!(
        scope["scopes"]["std.gravity.cassini"]["allowed_premises"],
        json!(["regime.ppn_metric", "regime.unscreened_solar_system"])
    );
    assert_eq!(scope["obligations"][CASSINI]["disposition"], Value::Null);
    let obs = &scope["observations"]["cassini_gamma"];
    assert_eq!(
        obs["roles"]["gravity.ppn_gamma_minus_one"]["expected_unit"],
        "Dimensionless"
    );
    assert_eq!(
        obs["conditioning"][0]["requires"],
        json!(["regime.ppn_metric"])
    );
    assert_eq!(obs["assuming"], json!(["stat.ppn_marginal"]));
    assert_eq!(
        scope["premises"]["stat.ppn_marginal"]["kind"],
        "statistical_model"
    );
    assert_eq!(
        session.call(
            1,
            "requirements",
            json!({"scope":"std.gravity.cassini", "offline":true})
        )["result"],
        scope
    );
    assert_eq!(fs::read_dir(&root).unwrap().count(), 0);

    fs::write(root.join("test.plumb"), CASES).unwrap();
    for (i, case, status, result) in [
        (2, "null", "consistent", "compared"),
        (3, "excluded", "contradicted", "conflict"),
        (4, "blocked", "incomplete", "blocked"),
    ] {
        let out = run(&["audit", "test.plumb", "--case", case, "--out", case]);
        let body = &out["body"];
        let args = ["requirements", "test.plumb", "--case", case];
        let r = run(&args);
        assert_eq!(r["status"], status, "{r}");
        assert_eq!(r["experiment"], body["audit_summary"]["experiment"]);
        assert_eq!(
            r["open_goals"],
            run(&["goals", "test.plumb", "--case", case])["open_goals"]
        );
        assert_eq!(r["axioms"], run(&["axioms", "test.plumb", "--case", case]));
        assert_eq!(r["coverage"], body["coverage"]);
        assert_eq!(r["scopes"], scope["scopes"]);
        assert_eq!(r["observations"], scope["observations"]);
        assert_eq!(
            r["obligations"][CASSINI]["bridge_id"],
            body["findings"][CASSINI]["bridge_id"]
        );
        assert_eq!(
            r["obligations"][CASSINI]["disposition"],
            body["findings"][CASSINI]["disposition"]
        );
        assert_eq!(r["provenance"]["attempt_id"], out["envelope"]["attempt_id"]);
        assert_eq!(
            session.call(
                i,
                "requirements",
                json!({"target":"test.plumb","case":case})
            )["result"],
            r
        );

        let path = format!("{case}/receipt.json");
        let why = run(&["why", &path, "--obligation", CASSINI]);
        assert_eq!(why["finding"], body["findings"][CASSINI]);
        assert_eq!(why["provenance"], r["provenance"]);
        assert_eq!(why["fixed_parameters"], r["fixed_parameters"]);
        assert_eq!(why["status"], status);
        assert!(why["next_check"].as_str().is_some_and(|s| !s.is_empty()));
        assert_eq!(why["upstream"], json!([]));
        assert_eq!(
            why,
            run(&["why", "test.plumb", "--case", case, "--obligation", CASSINI])
        );
        assert_eq!(
            session.call(
                i + 10,
                "why",
                json!({"target":"test.plumb","case":case,"obligation":CASSINI})
            )["result"],
            why
        );
        let saved = session.call(i + 20, "why", json!({"target":path,"obligation":CASSINI}));
        assert_eq!(saved["result"], why);
        assert!(saved.get("modules").is_none());
        let shown = text(&root, &["why", &path, "--obligation", CASSINI]);
        for fragment in [
            CASSINI,
            result,
            why["meaning"].as_str().unwrap(),
            why["next_check"].as_str().unwrap(),
            "regime.ppn_metric",
            "std.gravity.cassini_gamma",
        ] {
            assert!(shown.contains(fragment), "missing {fragment}: {shown}");
        }
        if case == "blocked" {
            assert!(shown.contains("Coverage gap"));
            assert!(
                why["next_check"]
                    .as_str()
                    .unwrap()
                    .contains("regime.ppn_metric")
            );
            assert_eq!(why["open_goals"][0]["kind"], "broken_premise");
            assert_eq!(
                why["finding"]["disposition"]["reason"],
                "incompatible_conditioning"
            );
            assert!(!why["next_check"].as_str().unwrap().contains("grant"));
        } else {
            assert_eq!(why["finding"]["disposition"]["outcome"]["outcome"], result);
            assert!(
                why["open_goals"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .all(|goal| goal["kind"] == "unproved_assumption")
            );
        }
    }
    assert_eq!(fs::read_to_string(root.join("test.plumb")).unwrap(), CASES);
    fs::remove_file(root.join("test.plumb")).unwrap();
    let saved = run(&["why", "excluded/receipt.json", "--obligation", CASSINI]);
    assert_eq!(saved["finding"]["measures"]["chi2_min"]["lo"], "6241/529");
    assert_eq!(saved["fixed_parameters"]["offset"], "1e-4");
    session.finish();
}

const REFEREE: &str = r#"
role probe.speed: km/s
role probe.ratio
assumption regime.compression: RegimeApproximation "A template is needed for the compressed ratio."
assumption stat.instrument: StatisticalModel "The stated errors are independent."
claim calibration: 2 == 2 by exact_rational
measurement speed: probe.speed = 10 +- 1 km/s { derived from calibration assuming stat.instrument }
inference ratio: probe.ratio = 1 +- 1 { conditioned on template requires regime.compression }
measurement independent: probe.ratio = 1 +- 1
scope primary {
  share witness with companion
  check first: speed accept chi2 <= 1
  check second: ratio accept chi2 <= 4 after first
  check last: independent accept chi2 <= 1 after second
}
scope companion {
  open gap "Missing temperature dependence"
}
scope unrelated {
  open unrelated_gap "Outside the selected scope"
}
"#;
const CANDIDATE: &str = r#"
theory proposal { param v in [0, 20] km/s predict probe.speed = v }
theory unknown {}
audit limited: proposal against primary { fix v = 10 km/s }
audit far: proposal against primary { fix v = 20 km/s }
audit missing: unknown against primary
"#;

#[test]
fn linked_scopes_and_upstream_causes_stay_separate_from_the_selected_finding() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    fs::create_dir(&root).unwrap();
    let cache = tmp.path().join("cache");
    let run = |args: &[&str]| cli(&root, &cache, args);
    fs::write(root.join("referee.plumb"), REFEREE).unwrap();
    lock_dir(&root).unwrap();
    let pre = run(&["requirements", "--scope", "primary"]);
    assert_eq!(
        pre["observations"]["speed"]["upstream"],
        json!(["calibration"])
    );
    assert_eq!(
        pre["obligations"]["primary::first"]["prerequisites"],
        json!(["calibration"])
    );
    assert_eq!(
        pre["scopes"]["primary"]["shared_scopes"],
        json!(["companion"])
    );
    assert_eq!(pre["scopes"]["companion"]["obligations"], json!(["gap"]));
    assert!(pre["scopes"].get("unrelated").is_none());
    assert_eq!(
        pre["obligations"]["primary::last"]["prerequisites"],
        json!(["primary::second"])
    );
    fs::write(root.join("candidate.plumb"), CANDIDATE).unwrap();
    lock_dir(&root).unwrap();
    let manual = [
        "requirements",
        "candidate.plumb",
        "--theory",
        "unknown",
        "--scope",
        "primary",
        "--locked",
    ];
    let result = run(&manual);
    assert_eq!(result["theory"], "unknown");
    assert_eq!(result["scopes"], pre["scopes"]);
    assert_eq!(
        result["obligations"]["primary::last"]["observed"],
        json!([])
    );
    assert_eq!(
        result["obligations"]["primary::last"]["declared"],
        json!(["independent"])
    );
    assert_eq!(
        result["obligations"]["primary::shared_witness"]["disposition"]["outcome"]["outcome"],
        "unresolved"
    );
    assert_eq!(
        result["obligations"]["gap"]["phenomenon"],
        "Missing temperature dependence"
    );
    let human = text(&root, &manual);
    for expected in [
        "primary::first",
        "companion",
        "probe.speed",
        "km/s",
        "stat.instrument",
        "missing_bridge",
        "Missing temperature dependence",
    ] {
        assert!(human.contains(expected), "{human}");
    }
    let missing = run(&[
        "why",
        "candidate.plumb",
        "--theory",
        "unknown",
        "--scope",
        "primary",
        "--obligation",
        "primary::last",
    ]);
    assert_eq!(
        missing["finding"]["disposition"]["reason"],
        "blocked_by_upstream"
    );
    assert_eq!(missing["upstream"][0]["obligation_id"], "primary::second");
    assert_eq!(missing["upstream"][1]["obligation_id"], "primary::first");
    assert_eq!(
        missing["upstream"][1]["disposition"]["reason"],
        "missing_bridge"
    );
    assert_eq!(missing["open_goals"][0]["role"], "probe.speed");
    assert!(
        missing["open_goals"]
            .as_array()
            .unwrap()
            .iter()
            .all(|g| g["block"] != "gap")
    );
    assert!(
        missing["next_check"]
            .as_str()
            .unwrap()
            .contains("probe.speed")
    );
    let joint = run(&[
        "why",
        "candidate.plumb",
        "--case",
        "missing",
        "--obligation",
        "primary::shared_witness",
    ]);
    assert!(
        joint["next_check"]
            .as_str()
            .unwrap()
            .contains("primary::first")
    );
    assert!(joint["next_check"].as_str().unwrap().contains("coverage"));
    let conflict = run(&[
        "why",
        "candidate.plumb",
        "--case",
        "far",
        "--obligation",
        "primary::last",
    ]);
    assert_eq!(conflict["status"], "contradicted");
    assert_eq!(
        conflict["finding"]["disposition"]["reason"],
        "blocked_by_upstream"
    );
    assert_eq!(
        conflict["upstream"][1]["disposition"]["outcome"]["outcome"],
        "conflict"
    );
    assert!(
        conflict["meaning"]
            .as_str()
            .unwrap()
            .contains("Coverage gap")
    );
    let first = run(&[
        "why",
        "candidate.plumb",
        "--case",
        "limited",
        "--obligation",
        "primary::first",
    ]);
    assert_eq!(first["status"], "incomplete");
    assert_eq!(
        first["finding"]["disposition"]["outcome"]["outcome"],
        "compared"
    );
    assert_eq!(first["open_goals"], json!([]));
    fs::write(
        root.join("referee.plumb"),
        REFEREE.replace("10 +- 1", "12 +- 1"),
    )
    .unwrap();
    assert_eq!(run(&["requirements", "--scope", "primary"])["exit_code"], 2);
    assert_eq!(run(&manual)["exit_code"], 2);
}

#[test]
fn routed_observations_and_unretained_blockers_are_not_guessed_from_declared_roles() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    fs::create_dir(&root).unwrap();
    let cache = tmp.path().join("cache");
    let run = |args: &[&str]| cli(&root, &cache, args);
    let referee = r#"
role shallow
role deeper
assumption regime.compression: RegimeApproximation
inference base: shallow = 1 +- 1 { conditioned on compressed requires regime.compression }
claim earlier: 1 == 2 by exact_rational
measurement deep: deeper = 5 +- 1 {
   derived from earlier
   supersedes base when not regime.compression
}
scope frozen { check baseline: base accept chi2 <= 1 }
"#;
    let candidate = "theory proposal { param x in [0, 8] predict shallow = x predict deeper = x }\naudit proposal against frozen\n";
    fs::write(root.join("referee.plumb"), referee).unwrap();
    fs::write(root.join("candidate.plumb"), candidate).unwrap();
    lock_dir(&root).unwrap();
    let requirements = ["requirements", "candidate.plumb"];
    let blocked = run(&requirements);
    let id = "frozen::baseline";
    assert_eq!(
        blocked["obligations"][id]["prerequisites"],
        json!(["earlier"])
    );
    assert_eq!(blocked["obligations"][id]["observed"], json!([]));
    let why = run(&["why", "candidate.plumb", "--obligation", id]);
    assert_eq!(why["missing_upstream"], "earlier");
    assert_eq!(why["upstream"], json!([]));
    assert!(why["next_check"].as_str().unwrap().contains("earlier"));
    fs::write(
        root.join("referee.plumb"),
        referee.replace("1 == 2", "1 == 1"),
    )
    .unwrap();
    lock_dir(&root).unwrap();
    let routed = run(&requirements);
    assert_eq!(routed["theory"], "proposal");
    assert_eq!(routed["status"], "consistent");
    let block = &routed["obligations"][id];
    assert_eq!(block["prerequisites"], json!(["earlier"]));
    assert_eq!(block["declared"], json!(["base"]));
    assert_eq!(block["observed"], json!(["deep"]));
    assert_eq!(block["bridge_id"], "proposal.deeper");
    assert_eq!(block["required_roles"], json!(["deeper"]));
    assert_eq!(
        routed["observations"]["deep"]["roles"]["deeper"]["expected_unit"],
        "Dimensionless"
    );
    assert!(
        routed["axioms"]["open_premises"]
            .as_array()
            .unwrap()
            .is_empty()
    );
}

#[test]
fn strict_requests_and_invalid_receipts_fail_without_losing_the_session() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    fs::create_dir(&root).unwrap();
    let cache = tmp.path().join("cache");
    let run = |args: &[&str]| cli(&root, &cache, args);
    let mut session = Session::start(&root, &cache);
    for (method, params) in [
        ("requirements", json!({})),
        ("requirements", json!({"scope":"primary", "theory":"T"})),
        (
            "requirements",
            json!({"target":"x.plumb","scope":"primary","case":"x"}),
        ),
        ("requirements", json!({"target":"x.plumb","extra":false})),
        ("why", json!({"target":"x.plumb"})),
        (
            "why",
            json!({"target":"x.plumb","obligation":"id","theory":"T","case":"x"}),
        ),
        (
            "why",
            json!({"target":"x.json","obligation":"id","case":"x"}),
        ),
        (
            "why",
            json!({"target":"x.json","obligation":"id","extra":true}),
        ),
        ("why", json!({"target":"x.json","obligation":1})),
    ] {
        let response = session.call(1, method, params);
        assert_eq!(response["error"]["code"], "invalid_params", "{response}");
    }
    let repeated = session.send(
        r#"{"id":2,"method":"why","params":{"target":"a","obligation":"x","obligation":"y"}}"#,
    );
    assert_eq!(repeated["error"]["code"], "invalid_request");

    fs::write(
        root.join("plain.plumb"),
        "claim exact: 1 == 1 by exact_rational\n",
    )
    .unwrap();
    for args in [
        vec!["requirements"],
        vec!["requirements", "--scope", "std.unknown"],
        vec!["requirements", "plain.plumb", "--case", "a", "--scope", "s"],
        vec![
            "why",
            "plain.plumb",
            "--case",
            "a",
            "--theory",
            "t",
            "--obligation",
            "exact",
        ],
        vec!["why", "copy.json", "--locked", "--obligation", "exact"],
    ] {
        let err = run(&args);
        assert_eq!(err["exit_code"], 2, "{args:?} {err}");
        assert_eq!(err["status"], "error");
    }
    let receipt = run(&["check", "plain.plumb", "--out", "original"]);
    let valid = fs::read_to_string(root.join("original/receipt.json")).unwrap();
    let args = ["why", "copy.json", "--obligation", "exact"];
    for mutation in [
        valid.replacen('{', r#"{"extra":true,"#, 1),
        valid.replacen('{', r#"{"envelope":{},"#, 1),
        valid.replacen("plain.plumb", "different.plumb", 1),
        "[]".into(),
    ] {
        fs::write(root.join("copy.json"), mutation).unwrap();
        let err = run(&args);
        assert_eq!(err["exit_code"], 2, "{err}");
        assert_eq!(err["status"], "error");
        let answer = session.call(3, "why", json!({"target":"copy.json","obligation":"exact"}));
        assert_eq!(answer["exit_code"], 2);
        assert_eq!(answer["result"], err);
    }
    fs::write(root.join("copy.json"), valid).unwrap();
    let answer = session.call(4, "why", json!({"target":"copy.json","obligation":"ex"}));
    assert_eq!(answer["exit_code"], 2);
    assert!(
        answer["result"]["message"]
            .as_str()
            .unwrap()
            .contains("exact")
    );
    let ok = run(&args);
    assert_eq!(ok["finding"], receipt["body"]["findings"]["exact"]);
    assert_eq!(ok["status"], Value::Null);
    assert_eq!(
        session.call(5, "why", json!({"target":"copy.json","obligation":"exact"}))["result"],
        ok
    );
    assert_eq!(
        run(&["requirements", "plain.plumb"])["obligations"]["exact"]["disposition"],
        ok["finding"]["disposition"]
    );
    fs::write(root.join("plain.plumb"), "claim broken").unwrap();
    let diagnostic = run(&["requirements", "plain.plumb"]);
    assert_eq!(diagnostic["exit_code"], 2);
    assert_eq!(
        session.call(6, "requirements", json!({"target":"plain.plumb"}))["result"],
        diagnostic
    );
    session.finish();
}

#[test]
fn vector_roles_and_coordinate_axes_follow_live_edits() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    fs::create_dir(&root).unwrap();
    let cache = tmp.path().join("cache");
    let run = |args: &[&str]| cli(&root, &cache, args);
    let mut session = Session::start(&root, &cache);
    let axes = r#"{"schema_version":"plumb.axis_manifest/v1","id":"axis","items":[
      {"id":"near","role":"demo.flux","unit":"mag","coordinate":"z=1"},
      {"id":"far","role":"demo.flux","unit":"mag","coordinate":"z=2"}
    ]}"#;
    let source = r#"
role demo.flux : mag
artifact flux_axes : Axes from "axis.json" rows 2
measurement raw : Vector[flux_axes, mag] { value 2 mag noise gaussian(sigma = 0.1 mag) }
theory proposal { param k in [0, 1] mag }
compare row_fit : raw ~ proposal accept chi2 <= 1 by consistency_graph
"#;
    let file = "vector.plumb";
    fs::write(root.join("axis.json"), axes).unwrap();
    fs::write(root.join(file), source).unwrap();
    let initial = run(&["requirements", file]);
    assert_eq!(
        initial["obligations"]["row_fit"]["required_roles"],
        json!(["demo.flux"]),
        "{initial}"
    );
    assert_eq!(
        initial["observations"]["raw"]["roles"]["demo.flux"],
        json!({"expected_unit":"mag","coordinate_axes":["z"]})
    );
    assert_eq!(initial["open_goals"][0]["coordinate_axes"], json!(["z"]));
    let warm = session.call(1, "requirements", json!({"target":file}));
    assert_eq!(warm["result"], initial);
    let why = session.call(2, "why", json!({"target":file,"obligation":"row_fit"}));
    assert_eq!(why["result"]["open_goals"], initial["open_goals"]);
    assert!(
        why["result"]["next_check"]
            .as_str()
            .unwrap()
            .contains("over (z)")
    );
    fs::write(root.join("axis.json"), axes.replace("z=", "t=")).unwrap();
    let edited = session.call(3, "requirements", json!({"target":file}));
    assert_eq!(
        edited["result"]["observations"]["raw"]["roles"]["demo.flux"]["coordinate_axes"],
        json!(["t"])
    );
    assert_ne!(
        edited["result"]["provenance"]["inputs_sha256"],
        initial["provenance"]["inputs_sha256"]
    );
    let cold = session.call(4, "requirements", json!({"target":file,"no_cache":true}));
    assert_eq!(cold["result"], edited["result"]);
    assert_eq!(cold["result"], run(&["requirements", file, "--no-cache"]));
    assert!(cold.get("modules").is_none());
    session.finish();
}

#[test]
fn compared_block_can_be_excluded_from_joint_coverage() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    fs::create_dir(&root).unwrap();
    let cache = tmp.path().join("cache");
    let run = |args: &[&str]| cli(&root, &cache, args);
    fs::write(
        root.join("library.plumb"),
        r#"
role a
role b
role c
measurement base : a = 0 +- 1
measurement other : b = 0 +- 1
inference copy : c = 0 +- 1 { derived from base }
scope frozen {
 check first: base accept chi2 <= 4
 check other_point: other accept chi2 <= 4
 check alias_point: copy accept chi2 <= 4
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("p.plumb"),
        r#"
theory proposal { param x in [-10, 10] predict a = x predict b = x predict c = x }
audit proposal against frozen
"#,
    )
    .unwrap();
    lock_dir(&root).unwrap();
    let id = "frozen::alias_point";
    let args = ["why", "p.plumb", "--obligation", id];
    let why = run(&args);
    assert_eq!(why["status"], "incomplete");
    assert_eq!(why["coverage"]["incomplete"], 0);
    assert_eq!(why["coverage"]["joint_excluded"], json!([id]));
    assert_eq!(why["joint_excluded"], true);
    assert_eq!(
        why["finding"]["disposition"]["outcome"]["outcome"],
        "compared"
    );
    assert_eq!(
        why["finding"]["observed"][0]["lineage"]["origins"],
        json!(["library.base"])
    );
    assert!(
        why["next_check"]
            .as_str()
            .unwrap()
            .contains("frozen::global_joint")
    );
    let terminal = text(&root, &args);
    assert!(terminal.contains("excluded from joint coverage"));
    assert!(terminal.contains("from library.base"));
    let joint = run(&["why", "p.plumb", "--obligation", "frozen::global_joint"]);
    assert!(
        joint["finding"]["measures"]["joint.excluded"]
            .as_str()
            .unwrap()
            .contains(id)
    );
}
