mod comparison;
mod discovery;
mod forecast;
mod inspection;
mod paired;
mod revision;
mod suggest;

use crate::write_tower;
use plumb::runner::lock_dir;
use serde_json::{Value, json};
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use tempfile::tempdir;

struct Session {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

#[cfg(unix)]
#[test]
fn worker_keeps_its_own_digest_across_atomic_installation_before_the_first_check() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let installed = root.join("plumb");
    fs::copy(env!("CARGO_BIN_EXE_plumb"), &installed).unwrap();
    let (digest, _) = plumb::evidence::sha256_file(&installed).unwrap();
    fs::write(
        root.join("truth.plumb"),
        "claim truth: 1 == 1 by exact_rational",
    )
    .unwrap();
    lock_dir(root).unwrap();
    let mut cmd = Command::new(&installed);
    cmd.current_dir(root)
        .env("PLUMB_CACHE_DIR", root.join("cache"));
    let mut server = Session::start_command(cmd);
    assert_eq!(server.call(1, "invalidate", json!({}))["exit_code"], 0);
    fs::write(root.join("replacement"), "a different file").unwrap();
    fs::rename(root.join("replacement"), &installed).unwrap();
    let answer = server.call(
        2,
        "check",
        json!({"target":"truth.plumb","out":"first","locked":true}),
    );
    assert_eq!(answer["exit_code"], 0, "{answer}");
    let receipt = plumb::runner::load_receipt(&root.join("first/receipt.json")).unwrap();
    assert_eq!(receipt.envelope.compiler_sha256, digest);
    let replay = server.call(3, "replay", json!({"receipt":"first"}));
    assert_eq!(replay["result"]["status"], "reproduced", "{replay}");
    server.finish();
}

impl Session {
    fn start(root: &Path, cache: &Path) -> Self {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_plumb"));
        cmd.current_dir(root).env("PLUMB_CACHE_DIR", cache);
        Self::start_command(cmd)
    }

    fn start_command(mut cmd: Command) -> Self {
        let mut child = cmd
            .arg("serve")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let input = child.stdin.take().unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        Self {
            child,
            input,
            output,
        }
    }

    fn send(&mut self, line: &str) -> Value {
        self.send_bytes(line.as_bytes())
    }

    fn send_bytes(&mut self, line: &[u8]) -> Value {
        self.input.write_all(line).unwrap();
        self.input.write_all(b"\n").unwrap();
        self.input.flush().unwrap();
        let mut response = String::new();
        self.output.read_line(&mut response).unwrap();
        assert!(response.ends_with('\n'), "one response line per request");
        serde_json::from_str(&response).unwrap()
    }

    fn call(&mut self, id: u64, method: &str, params: Value) -> Value {
        let response =
            self.send(&json!({"id": id, "method": method, "params": params}).to_string());
        assert_eq!(response["id"], id, "{response}");
        response
    }

    #[cfg(unix)]
    fn kill_worker(&self) {
        let workers = Command::new("pgrep")
            .args(["-P", &self.child.id().to_string()])
            .output()
            .unwrap();
        let pids = String::from_utf8(workers.stdout).unwrap();
        let [worker] = pids
            .split_whitespace()
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        let killed = Command::new("kill").args(["-9", worker]).status().unwrap();
        assert!(killed.success());
    }

    fn finish(mut self) {
        drop(self.input);
        assert!(self.child.wait().unwrap().success());
    }
}

#[test]
fn receipt_requests_match_cli_success_and_error_results_without_using_worker_memos() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("workspace");
    let cache = tmp.path().join("cache");
    fs::create_dir(&root).unwrap();
    let path = root.join("truth.plumb");
    fs::write(&path, "claim truth: 1 == 1 by exact_rational").unwrap();
    lock_dir(&root).unwrap();
    let mut server = Session::start(&root, &cache);
    for (id, name) in [(1, "old"), (2, "new")] {
        let saved = server.call(
            id,
            "check",
            json!({"target":"truth.plumb","out":name,"locked":true}),
        );
        assert_eq!(saved["exit_code"], 0, "{saved}");
        if id == 1 {
            fs::write(&path, "claim truth: 1 == 2 by exact_rational").unwrap();
            lock_dir(&root).unwrap();
        }
    }
    let mut changed = plumb::runner::load_receipt(&root.join("new/receipt.json")).unwrap();
    changed.body.coverage.total_obligations += 1;
    super::receipt_tools::rehashed(&root.join("changed.json"), changed);
    for (id, code, method, params, args) in [
        (
            3,
            0,
            "diff",
            json!({"old":"old", "new":"new/receipt.json"}),
            vec!["diff", "old", "new/receipt.json"],
        ),
        (
            4,
            0,
            "replay",
            json!({"receipt":"new","target":"truth.plumb"}),
            vec!["replay", "new", "--target", "truth.plumb"],
        ),
        (
            5,
            2,
            "replay",
            json!({"receipt":"old"}),
            vec!["replay", "old"],
        ),
        (
            6,
            2,
            "diff",
            json!({"old":"missing","new":"new"}),
            vec!["diff", "missing", "new"],
        ),
        (
            7,
            1,
            "replay",
            json!({"receipt":"changed.json"}),
            vec!["replay", "changed.json"],
        ),
        (
            8,
            0,
            "compare",
            json!({"left":"old", "right":"new/receipt.json"}),
            vec!["compare", "old", "new/receipt.json"],
        ),
        (
            9,
            2,
            "compare",
            json!({"left":"missing", "right":"new"}),
            vec!["compare", "missing", "new"],
        ),
    ] {
        let response = server.call(id, method, params);
        assert_eq!(response["exit_code"], code, "{response}");
        assert_eq!(response["result"], cli(&root, &cache, &args));
        assert!(response.get("modules").is_none() && response.get("artifacts").is_none());
    }
    for (id, method, params) in [
        (
            10,
            "compare",
            json!({"left":"old","right":"new","accept":true}),
        ),
        (11, "diff", json!({"old":"old","new":"new","extra":1})),
        (12, "replay", json!({"receipt":"new","offline":false})),
        (13, "replay", json!({"receipt":"new","out":"old"})),
        (
            14,
            "replay",
            json!({"receipt":"new","command":"do not run"}),
        ),
        (15, "replay", json!(["new"])),
    ] {
        assert_eq!(
            server.call(id, method, params)["error"]["code"],
            "invalid_params"
        );
    }
    assert_eq!(
        server.call(16, "replay", json!({"receipt":"new"}))["exit_code"],
        0
    );
    server.finish();
}

#[test]
fn replay_rereads_std_blobs_offline_after_a_warm_check_without_writing_the_cache() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("workspace");
    let cache = tmp.path().join("cache");
    let local = tmp.path().join("local");
    let mirror = tmp.path().join("mirror");
    fs::create_dir(&root).unwrap();
    fs::create_dir_all(mirror.join("sha256")).unwrap();
    fs::create_dir_all(local.join("data")).unwrap();
    let lock = plumb::loader::verify_embedded_std_lock().unwrap();
    let original = crate::support::fixtures::repo_root().join("std");
    let pins = &lock.modules["std.particle.charm_cp"].artifacts;
    for key in pins {
        let file = &lock.artifacts[key].path;
        fs::copy(original.join(file), local.join(file)).unwrap();
    }
    fs::write(
        root.join("probe.plumb"),
        "import std.particle.charm_cp\nclaim ok: 1 == 1 by exact_rational",
    )
    .unwrap();
    lock_dir(&root).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_plumb"));
    cmd.current_dir(&root)
        .env("PLUMB_CACHE_DIR", &cache)
        .env(
            "PLUMB_DATA_MIRROR",
            super::data_cache::file_mirror_url(&mirror),
        )
        .env("PLUMB_STD_DATA_DIR", &local)
        .env_remove("PLUMB_DATA_NO_LOCAL")
        .env_remove("PLUMB_OFFLINE");
    let mut server = Session::start_command(cmd);
    let first = server.call(
        1,
        "check",
        json!({"target":"probe.plumb","locked":true,"out":"saved"}),
    );
    assert_eq!(first["exit_code"], 0, "{first}");
    let pin = &lock.artifacts[&pins[0]];
    fs::remove_file(local.join(&pin.path)).unwrap();
    let replay = json!({"receipt":"saved"});
    let missing = server.call(2, "replay", replay.clone());
    assert_eq!(missing["exit_code"], 2, "{missing}");
    let message = missing["result"]["message"].as_str().unwrap();
    assert!(
        message.contains("offline mode") && message.contains(&pin.sha256),
        "{message}"
    );
    let blob = mirror.join("sha256").join(&pin.sha256);
    fs::copy(original.join(&pin.path), &blob).unwrap();
    let fresh = server.call(3, "replay", replay.clone());
    assert_eq!(fresh["result"]["status"], "reproduced", "{fresh}");
    assert!(!cache.join("sha256").exists());
    fs::write(&blob, "damaged").unwrap();
    assert_eq!(server.call(4, "replay", replay)["exit_code"], 2);
    server.finish();
}

fn cli(root: &Path, cache: &Path, args: &[&str]) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .arg("--json")
        .args(args)
        .current_dir(root)
        .env("PLUMB_CACHE_DIR", cache)
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap()
}

fn append(path: &Path, text: &str) {
    let mut file = fs::OpenOptions::new().append(true).open(path).unwrap();
    file.write_all(text.as_bytes()).unwrap();
}

#[test]
fn serve_rechecks_only_edited_modules_and_answers_like_the_cli() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    let dir = write_tower(&root);
    let cache = tmp.path().join("cache");
    let cli_cache = tmp.path().join("cli-cache");
    let target = "cosmology/derivation_tower/audit.plumb";
    let mut session = Session::start(&root, &cache);

    let first = session.call(1, "check", json!({"target": target}));
    assert_eq!(first["exit_code"], 0);
    assert_eq!(
        first["modules"],
        json!({"reused": 0, "checked": 1, "obligations_reused": 1, "baseline_replays_reused": 0})
    );
    assert_eq!(first["result"], cli(&root, &cli_cache, &["check", target]));

    append(&dir.join("audit.plumb"), "\n-- edited leaf\n");
    let leaf = session.call(2, "check", json!({"target": target}));
    assert_eq!(
        leaf["modules"],
        json!({"reused": 1, "checked": 0, "obligations_reused": 1, "baseline_replays_reused": 0})
    );
    assert_eq!(leaf["result"], cli(&root, &cli_cache, &["check", target]));
    assert_eq!(
        leaf["result"],
        cli(&root, &cli_cache, &["check", "--no-cache", target])
    );

    append(&dir.join("background.plumb"), "\n-- edited upstream\n");
    let upstream = session.call(3, "check", json!({"target": target}));
    assert_eq!(
        upstream["modules"],
        json!({"reused": 0, "checked": 1, "obligations_reused": 1, "baseline_replays_reused": 0})
    );
    assert_eq!(upstream["result"], first["result"]);

    for (id, method, args) in [
        (4, "goals", vec!["goals", target]),
        (5, "axioms", vec!["axioms", target]),
        (6, "show", vec!["show", "certified_quadrature"]),
    ] {
        let params = if method == "show" {
            json!({"target": "certified_quadrature"})
        } else {
            json!({"target": target})
        };
        let response = session.call(id, method, params);
        assert_eq!(response["exit_code"], 0, "{method}");
        assert_eq!(
            response["result"],
            cli(&root, &cli_cache, &args),
            "{method}"
        );
    }

    let unknown = session.call(
        7,
        "audit",
        json!({"target": target, "scope": "no.such.scope"}),
    );
    assert_eq!(unknown["exit_code"], 2);
    assert!(unknown.get("modules").is_none(), "{unknown}");
    assert_eq!(
        unknown["result"],
        cli(
            &root,
            &cli_cache,
            &["audit", target, "--scope", "no.such.scope"]
        )
    );

    let uncached = session.call(12, "check", json!({"target": target, "no_cache": true}));
    assert_eq!(uncached["exit_code"], 0);
    assert!(uncached.get("modules").is_none(), "{uncached}");

    let invalidated = session.call(8, "invalidate", json!({}));
    assert_eq!(invalidated, json!({"id": 8, "exit_code": 0}));
    let reloaded = session.call(9, "check", json!({"target": target}));
    assert_eq!(
        reloaded["modules"],
        json!({"reused": 1, "checked": 0, "obligations_reused": 1, "baseline_replays_reused": 0}),
        "the private cache still holds the artifact"
    );
    session.finish();
}

#[test]
fn serve_rejects_malformed_requests_and_stays_alive() {
    let tmp = tempdir().unwrap();
    let mut session = Session::start(tmp.path(), &tmp.path().join("cache"));
    for (line, id, code) in [
        ("not json", Value::Null, "parse_error"),
        (
            r#"{"id": 1, "method": "bogus"}"#,
            json!(1),
            "invalid_request",
        ),
        (r#"{"id": 2, "method": "show"}"#, json!(2), "invalid_params"),
        (
            r#"{"id": 3, "method": "show", "params": {"target": "x", "extra": 1}}"#,
            json!(3),
            "invalid_params",
        ),
        (
            r#"{"id": 4, "method": "show", "params": {"target": "x", "target": "y"}}"#,
            Value::Null,
            "invalid_request",
        ),
        (
            r#"{"id": 5, "id": 6, "method": "invalidate"}"#,
            Value::Null,
            "invalid_request",
        ),
        (
            r#"{"id": 7, "method": "invalidate", "trace": true}"#,
            json!(7),
            "invalid_request",
        ),
        (
            r#"{"method": "invalidate"}"#,
            Value::Null,
            "invalid_request",
        ),
        (
            r#"{"id": 8, "method": "check", "params": {"target": "a.plumb", "force": true}}"#,
            json!(8),
            "invalid_params",
        ),
        (
            r#"{"id": 9, "method": "check", "params": {"target": "a.plumb", "deny": ["nope"]}}"#,
            json!(9),
            "invalid_params",
        ),
        (
            r#"{"id": 15, "method": "audit", "params": {"target": "a.plumb", "class_sha256": "00"}}"#,
            json!(15),
            "invalid_params",
        ),
        (
            r#"{"id": 16, "method": "audit", "params": {"target": "a.plumb", "camb_template_sha256": "00"}}"#,
            json!(16),
            "invalid_params",
        ),
        (
            r#"{"id": 17, "method": "audit", "params": {"target": "a.plumb", "class": "class", "camb": "camb"}}"#,
            json!(17),
            "invalid_params",
        ),
        (
            r#"{"id": 18, "method": "audit", "params": {"target": "a.plumb", "camb": "camb", "fix": "fix.json"}}"#,
            json!(18),
            "invalid_params",
        ),
        (
            r#"{"id": 20, "method": "audit", "params": {"target": "a.plumb", "camb_sha256": "00"}}"#,
            json!(20),
            "invalid_params",
        ),
        (
            r#"{"id": 21, "method": "audit", "params": {"target": "a.plumb", "class": "class", "witness": "w.json"}}"#,
            json!(21),
            "invalid_params",
        ),
        (
            r#"{"id": 22, "method": "audit", "params": {"target": "a.plumb", "class": "class", "fix": "fix.json"}}"#,
            json!(22),
            "invalid_params",
        ),
        (
            r#"{"id": 23, "method": "audit", "params": {"target": "a.plumb", "camb": "camb", "witness": "w.json"}}"#,
            json!(23),
            "invalid_params",
        ),
        (r#"[12, "invalidate"]"#, Value::Null, "invalid_request"),
        (
            r#"{"id": 13, "method": "show", "params": ["certified_quadrature"]}"#,
            json!(13),
            "invalid_params",
        ),
        (
            r#"{"id": 14, "method": "check", "params": "a.plumb"}"#,
            json!(14),
            "invalid_params",
        ),
        (
            r#"{"id": -1, "method": "invalidate"}"#,
            Value::Null,
            "invalid_request",
        ),
    ] {
        let response = session.send(line);
        assert_eq!(response["id"], id, "{line}");
        assert_eq!(response["error"]["code"], code, "{line}");
        assert!(response.get("result").is_none(), "{line}");
    }
    for line in [
        &b"\xff\xfe not utf-8"[..],
        b"{\"id\": 15, \"method\": \"show\", \"params\": {\"target\": \"\xc3\"}}",
    ] {
        let response = session.send_bytes(line);
        assert_eq!(response["id"], Value::Null);
        assert_eq!(response["error"]["code"], "parse_error");
    }
    for backend in ["class", "camb"] {
        let response = session.call(
            19,
            "audit",
            json!({"target": "a.plumb", backend: backend, "locked": true}),
        );
        assert_eq!(response["error"]["code"], "invalid_params", "{response}");
        assert_eq!(
            response["error"]["message"],
            format!("`locked` requires `{backend}_sha256` to pin the backend executable")
        );
    }
    let shown = session.call(10, "show", json!({"target": "certified_quadrature"}));
    assert_eq!(shown["exit_code"], 0);
    let missing = session.call(11, "show", json!({"target": "no_such_thing"}));
    assert_eq!(missing["exit_code"], 2);
    assert!(
        missing["message"]
            .as_str()
            .unwrap()
            .contains("no_such_thing")
    );
    session.finish();
}

#[test]
fn serve_never_carries_upstream_results_between_importers() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    fs::create_dir_all(&root).unwrap();
    fs::write(
        root.join("up.plumb"),
        "assumption math.p: mathematical \"Two equals three.\"\n  states 2 == 3\n\nclaim x: 1 + 1 == 2\n  discharges math.q\n  assuming math.p\n  by exact_rational\n\nassumption math.q: mathematical \"One plus one is two.\"\n  states 1 + 1 == 2\n",
    )
    .unwrap();
    fs::write(
        root.join("side.plumb"),
        "import up\n\nclaim y: 2 == 3\n  discharges math.p\n  by exact_rational\n",
    )
    .unwrap();
    let z = "claim z: 3 == 3\n  assuming math.q\n  by exact_rational\n";
    fs::write(root.join("alone.plumb"), format!("import up\n\n{z}")).unwrap();
    fs::write(
        root.join("sided.plumb"),
        format!("import up\nimport side\n\n{z}"),
    )
    .unwrap();
    lock_dir(&root).unwrap();
    let cli_cache = tmp.path().join("cli-cache");
    let expected = |target: &str| cli(&root, &cli_cache, &["check", "--no-cache", target]);
    assert_eq!(
        expected("sided.plumb")["findings"]["z"]["disposition"]["disposition"],
        "blocked"
    );
    for order in [
        ["alone.plumb", "sided.plumb"],
        ["sided.plumb", "alone.plumb"],
    ] {
        let mut session = Session::start(&root, &tmp.path().join(order[0]));
        let mut id = 0;
        for target in order.iter().chain(&order) {
            id += 1;
            let response = session.call(id, "check", json!({"target": target}));
            assert_eq!(response["result"], expected(target), "{order:?} {target}");
        }
        session.finish();
    }
}

#[test]
fn serve_and_cli_enforce_study_admission_without_changing_the_result() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    let std = root.join("std");
    fs::create_dir_all(&std).unwrap();
    fs::write(std.join("referee.plumb"), "role signal\nmeasurement datum: signal = 0 +- 1\nscope frozen { limit price <= 1, free_parameters <= 1\n check probe: datum accept chi2 <= 1 }").unwrap();
    lock_dir(&std).unwrap();
    fs::write(root.join("candidate.plumb"), "import std.referee\ntheory proposal { param x in [-1, 1] predict signal = 3 * x }\naudit proposal against frozen\n").unwrap();
    let mut session = Session::start(&root, &tmp.path().join("cache"));
    let mut id = 0;
    for method in ["check", "audit"] {
        let expected = cli(
            &root,
            &tmp.path().join("cli-cache"),
            &[method, "--std", "std", "candidate.plumb"],
        );
        assert_eq!(
            expected["audit_summary"]["status"], "consistent",
            "{expected}"
        );
        for (filter, code) in [
            ("policy_rejected", 1),
            ("price_exceeded", 1),
            ("free_parameters_exceeded", 0),
            ("unaffected", 0),
            ("undetermined", 0),
            ("empirical_conflict", 0),
            ("unused_parameters", 0),
            ("open_premises", 0),
            ("surplus_inconclusive", 0),
        ] {
            id += 1;
            let response = session.call(
                id,
                method,
                json!({"target": "candidate.plumb", "std": "std", "deny": [filter]}),
            );
            assert_eq!(response["exit_code"], code, "{response}");
            assert_eq!(response["result"], expected);
        }
    }
    session.finish();
}

#[test]
fn serve_checks_a_point_parameter_box_and_keeps_serving() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    fs::create_dir_all(&root).unwrap();
    fs::write(
        root.join("point.plumb"),
        "def decay_hat(t, k) = 1 - k * t + (k * t)^2 / 2 - (k * t)^3 / 6 + (k * t)^4 / 24 - (k * t)^5 / 120 + (k * t)^6 / 720 - (k * t)^7 / 5040 + (k * t)^8 / 40320\n\nclaim point_box: forall k in [1, 1],\n  ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001\n  by ode_residual\n",
    )
    .unwrap();
    let mut session = Session::start(&root, &tmp.path().join("cache"));
    for id in 1..=2 {
        let response = session.call(id, "check", json!({"target": "point.plumb"}));
        assert_eq!(response["exit_code"], 0, "{response}");
        assert_eq!(
            response["result"]["findings"]["point_box"]["disposition"]["outcome"]["outcome"],
            "conditional_result"
        );
    }
    session.finish();
}

#[cfg(unix)]
#[test]
fn serve_answers_a_request_whose_worker_dies_and_restarts_it() {
    let tmp = tempdir().unwrap();
    let mut session = Session::start(tmp.path(), &tmp.path().join("cache"));
    let shown = session.call(1, "show", json!({"target": "certified_quadrature"}));
    assert_eq!(shown["exit_code"], 0);
    session.kill_worker();
    let failed = session.call(2, "show", json!({"target": "certified_quadrature"}));
    assert_eq!(failed["error"]["code"], "internal_error", "{failed}");
    assert!(failed.get("result").is_none());
    let again = session.call(3, "show", json!({"target": "certified_quadrature"}));
    assert_eq!(again["result"], shown["result"]);
    session.finish();
}

#[cfg(unix)]
#[test]
fn serve_answers_a_request_whose_worker_dies_mid_request_and_restarts_it() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    let dir = write_tower(&root);
    let target = "cosmology/derivation_tower/audit.plumb";
    let witness = tmp.path().join("witness.json");
    let made = Command::new("mkfifo").arg(&witness).status().unwrap();
    assert!(made.success());
    let mut session = Session::start(&root, &tmp.path().join("cache"));
    let first = session.call(1, "check", json!({"target": target}));
    assert_eq!(first["exit_code"], 0);
    let request =
        json!({"id": 2, "method": "audit", "params": {"target": target, "witness": witness}});
    writeln!(session.input, "{request}").unwrap();
    session.input.flush().unwrap();
    // Opening the FIFO returns once the worker has opened it to read the witness, which it
    // then waits on until this writer closes.
    let blocked = fs::OpenOptions::new().write(true).open(&witness).unwrap();
    session.kill_worker();
    let mut response = String::new();
    session.output.read_line(&mut response).unwrap();
    drop(blocked);
    let failed: Value = serde_json::from_str(&response).unwrap();
    assert_eq!(failed["id"], 2, "{failed}");
    assert_eq!(failed["error"]["code"], "internal_error", "{failed}");
    assert!(failed.get("result").is_none());

    append(&dir.join("audit.plumb"), "\n-- edited after the crash\n");
    let again = session.call(3, "check", json!({"target": target}));
    assert_eq!(
        again["modules"],
        json!({"reused": 1, "checked": 0, "obligations_reused": 1, "baseline_replays_reused": 0}),
        "a fresh worker reuses the private cache"
    );
    assert_eq!(again["result"], first["result"]);
    session.finish();
}

#[test]
fn serve_rereads_data_edited_in_place_between_requests() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    fs::create_dir_all(root.join("data")).unwrap();
    fs::copy(
        "examples/statistics/table_folds.plumb",
        root.join("folds.plumb"),
    )
    .unwrap();
    for file in ["sn.axes.json", "sn.table.json"] {
        fs::copy(
            Path::new("examples/data").join(file),
            root.join("data").join(file),
        )
        .unwrap();
    }
    let table = root.join("data/sn.table.json");
    let cli_cache = tmp.path().join("cli-cache");
    let mut session = Session::start(&root, &tmp.path().join("cache"));
    let before = session.call(1, "check", json!({"target": "folds.plumb"}));
    assert_eq!(
        before["result"]["findings"]["redshift_checksum"]["disposition"]["outcome"]["outcome"],
        "conditional_result"
    );

    let modified = fs::metadata(&table).unwrap().modified().unwrap();
    let text = fs::read_to_string(&table).unwrap();
    fs::write(&table, text.replacen("\"0.3473\"", "\"0.3474\"", 1)).unwrap();
    let file = fs::File::options().write(true).open(&table).unwrap();
    file.set_modified(modified).unwrap();
    assert_eq!(fs::metadata(&table).unwrap().len(), text.len() as u64);

    let after = session.call(2, "check", json!({"target": "folds.plumb"}));
    assert_ne!(after["result"], before["result"], "same size and mtime");
    assert_eq!(
        after["result"],
        cli(&root, &cli_cache, &["check", "--no-cache", "folds.plumb"])
    );
    session.finish();
}

#[test]
fn serve_passes_backend_pins_to_audits_like_the_cli() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    write_tower(&root);
    let target = "cosmology/derivation_tower/audit.plumb";
    let solver = root.join("solver");
    fs::write(&solver, "not a solver").unwrap();
    let solver = solver.to_str().unwrap();
    let pin = "0".repeat(64);
    let cli_cache = tmp.path().join("cli-cache");
    let mut session = Session::start(&root, &tmp.path().join("cache"));
    for (id, flag) in [(1, "class"), (2, "camb")] {
        let response = session.call(
            id,
            "audit",
            json!({"target": target, flag: solver, format!("{flag}_sha256"): pin}),
        );
        let expected = cli(
            &root,
            &cli_cache,
            &[
                "audit",
                target,
                &format!("--{flag}"),
                solver,
                &format!("--{flag}-sha256"),
                &pin,
            ],
        );
        assert_ne!(response["exit_code"], 0, "{flag}");
        assert_eq!(response["result"], expected, "{flag}");
    }
    session.finish();
}

#[test]
fn serve_shares_baseline_replays_across_candidate_files() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    write_tower(&root);
    crate::module_cache::write_second_candidate(&root);
    let cli_cache = tmp.path().join("cli-cache");
    let first = "cosmology/derivation_tower/audit.plumb";
    let second = "cosmology/derivation_tower/audit_b.plumb";
    let witness = tmp.path().join("witness.json");
    fs::write(&witness, r#"{"little_h": "0.7", "om": "0.3", "nu": "0"}"#).unwrap();
    let replays = |response: &Value| response["modules"]["baseline_replays_reused"].clone();
    let mut session = Session::start(&root, &tmp.path().join("cache"));

    let cold = session.call(1, "audit", json!({"target": first}));
    assert_eq!(replays(&cold), 0, "{cold}");
    let warm = session.call(2, "audit", json!({"target": second}));
    assert_eq!(replays(&warm), 1, "another candidate file: {warm}");
    assert_eq!(
        warm["result"],
        cli(&root, &cli_cache, &["audit", second, "--no-cache"])
    );

    let uncached = session.call(3, "audit", json!({"target": second, "no_cache": true}));
    assert!(uncached.get("modules").is_none(), "{uncached}");
    assert_eq!(uncached["result"], warm["result"]);

    assert_eq!(
        session.call(4, "invalidate", json!({})),
        json!({"id": 4, "exit_code": 0})
    );
    let reloaded = session.call(5, "audit", json!({"target": second, "witness": witness}));
    assert_eq!(
        replays(&reloaded),
        1,
        "the private cache still holds the replay"
    );
    assert_eq!(
        reloaded["result"],
        cli(
            &root,
            &cli_cache,
            &[
                "audit",
                second,
                "--witness",
                witness.to_str().unwrap(),
                "--no-cache"
            ]
        )
    );
    session.finish();
}

fn observations(flux: [f64; 2]) -> Vec<u8> {
    use crate::data_formats::{GZIP1, empty_primary, extend_covariance, extend_flux_table};
    let mut file = empty_primary();
    extend_flux_table(&mut file, "PHOTOMETRY", flux, b"south    ");
    extend_covariance(&mut file, "COVARIANCE", 2, "GZIP_1", &GZIP1);
    file
}

/// A locked workspace whose check reads two FITS selections, a CSV table and an axis manifest.
fn write_data_workspace(root: &Path) -> std::path::PathBuf {
    use crate::data_formats::{CSV, SOURCE, axes};
    fs::create_dir_all(root).unwrap();
    fs::write(root.join("axes.json"), axes()).unwrap();
    fs::write(root.join("flux.csv"), CSV).unwrap();
    fs::write(root.join("observations.fits"), observations([1., 2.])).unwrap();
    let entry = root.join("example.plumb");
    fs::write(&entry, SOURCE).unwrap();
    lock_dir(root).unwrap();
    entry
}

fn artifact_counts(read: usize, reused: usize, hashed: usize, decoded: usize) -> Value {
    json!({"read": read, "reused": reused, "hashed": hashed, "decoded": decoded})
}

#[test]
fn serve_reuses_identical_artifact_bytes_and_decodings_only() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("ws");
    let entry = write_data_workspace(&root);
    let cli_cache = tmp.path().join("cli-cache");
    let fresh = |root: &Path| cli(root, &cli_cache, &["check", "example.plumb", "--no-cache"]);
    let mut session = Session::start(&root, &tmp.path().join("cache"));
    let target = json!({"target": "example.plumb"});

    let cold = session.call(1, "check", target.clone());
    assert_eq!(cold["artifacts"], artifact_counts(3, 0, 3, 2), "{cold}");
    assert_eq!(cold["result"], fresh(&root));
    let warm = session.call(2, "check", target.clone());
    assert_eq!(warm["artifacts"], artifact_counts(3, 3, 0, 0), "{warm}");
    assert_eq!(warm["result"], cold["result"]);

    // Same length and modification time: only the bytes tell the edit apart.
    let path = root.join("observations.fits");
    let modified = fs::metadata(&path).unwrap().modified().unwrap();
    let edited = observations([1., 3.]);
    assert_eq!(edited.len(), fs::metadata(&path).unwrap().len() as usize);
    let mut file = fs::OpenOptions::new().write(true).open(&path).unwrap();
    file.write_all(&edited).unwrap();
    file.set_modified(modified).unwrap();
    drop(file);
    assert_eq!(fs::metadata(&path).unwrap().modified().unwrap(), modified);
    let changed = session.call(3, "check", target.clone());
    assert_eq!(
        changed["artifacts"],
        artifact_counts(3, 2, 1, 2),
        "{changed}"
    );
    assert_ne!(changed["result"]["findings"], warm["result"]["findings"]);
    assert_eq!(changed["result"], fresh(&root));
    // A locked check reads the same bytes and still refuses the earlier pin.
    let stale = session.call(
        4,
        "check",
        json!({"target": "example.plumb", "locked": true}),
    );
    assert!(
        stale["exit_code"].as_i64() > Some(1) && stale.to_string().contains("observations.fits"),
        "{stale}"
    );

    let source = fs::read_to_string(&entry).unwrap();
    fs::write(&entry, source.replace("hdu 3", r#"hdu "COVARIANCE""#)).unwrap();
    let selection = session.call(5, "check", target.clone());
    assert_eq!(
        selection["artifacts"],
        artifact_counts(3, 3, 0, 1),
        "{selection}"
    );
    assert_eq!(
        selection["result"]["findings"],
        changed["result"]["findings"]
    );
    assert_eq!(selection["result"], fresh(&root));

    let uncached = session.call(
        6,
        "check",
        json!({"target": "example.plumb", "no_cache": true}),
    );
    assert!(uncached.get("artifacts").is_none(), "{uncached}");
    assert_eq!(uncached["result"], selection["result"]);
    session.call(7, "invalidate", json!({}));
    let reloaded = session.call(8, "check", target);
    assert_eq!(
        reloaded["artifacts"],
        artifact_counts(3, 0, 3, 2),
        "{reloaded}"
    );
    assert_eq!(reloaded["result"], selection["result"]);
    session.finish();
}

#[test]
fn artifact_memo_evicts_under_its_byte_budget_without_changing_reports() {
    use plumb::loader::ArtifactStats;
    use plumb::runner::modules::CheckCache;
    use plumb::runner::{RunOptions, default_std_root, run_check_in};
    let tmp = tempdir().unwrap();
    let entry = write_data_workspace(tmp.path());
    let options = || RunOptions {
        cache: false,
        ..RunOptions::default()
    };
    let expected = run_check_in(&entry, options(), &mut CheckCache::default())
        .unwrap()
        .report;
    let counts = |read, reused, hashed, decoded| ArtifactStats {
        read,
        reused,
        hashed,
        decoded,
    };
    let small =
        ["axes.json", "flux.csv"].map(|name| fs::read(tmp.path().join(name)).unwrap().len());
    for (budget, warm) in [
        // The FITS file never fits; the small files stay.
        (small[0] + small[1], counts(3, 2, 1, 2)),
        // Each file evicts the one read before it.
        (small[0] + small[1] - 1, counts(3, 0, 3, 2)),
        (1 << 30, counts(3, 3, 0, 0)),
    ] {
        let mut cache = CheckCache::in_memory_with_artifact_budget(budget);
        for expected_stats in [counts(3, 0, 3, 2), warm] {
            let before = cache.artifact_stats();
            let run = run_check_in(&entry, options(), &mut cache).unwrap();
            assert_eq!(
                cache.artifact_stats().since(before),
                expected_stats,
                "{budget}"
            );
            assert_eq!(run.report, expected, "{budget}");
        }
    }

    let std_root = default_std_root().unwrap();
    let with_std = || RunOptions {
        std_root: Some(&std_root),
        ..options()
    };
    let expected = run_check_in(&entry, with_std(), &mut CheckCache::default())
        .unwrap()
        .report;
    let mut cache = CheckCache::in_memory();
    run_check_in(&entry, with_std(), &mut cache).unwrap();
    let before = cache.artifact_stats();
    let run = run_check_in(&entry, with_std(), &mut cache).unwrap();
    let warm = cache.artifact_stats().since(before);
    assert!(warm.read > 3, "{warm:?}");
    assert_eq!(warm, counts(warm.read, warm.read, 0, 0));
    assert_eq!(run.report, expected);
}

mod inspect;
#[test]
fn expression_holes_in_an_unused_import_cannot_hit_a_warm_result() {
    let dir = tempdir().unwrap();
    let root = dir.path().join("ws");
    fs::create_dir_all(&root).unwrap();
    let cache = dir.path().join("cache");
    let helper = root.join("helper.plumb");
    let complete = "def used = 1\ndef abandoned(t : s, v : m/s) : m = v * t\n";
    fs::write(&helper, complete).unwrap();
    let target = "main.plumb";
    fs::write(
        root.join(target),
        "import helper (used)\nclaim proof: used == 1 by exact_rational\n",
    )
    .unwrap();
    lock_dir(&root).unwrap();
    let mut session = Session::start(&root, &cache);
    let check = |session: &mut Session, id| session.call(id, "check", json!({"target": target}));
    let cold = check(&mut session, 1);
    assert_eq!(cold["exit_code"], 0, "{cold}");
    assert_eq!(check(&mut session, 2)["result"], cold["result"]);
    let stamp = fs::metadata(&helper).unwrap().modified().unwrap();
    fs::write(&helper, complete.replace("v *", "? *")).unwrap();
    fs::File::options()
        .write(true)
        .open(&helper)
        .unwrap()
        .set_modified(stamp)
        .unwrap();
    lock_dir(&root).unwrap();
    let fresh = cli(&root, &cache, &["check", "--no-cache", target]);
    assert_eq!(fresh["diagnostics"][0]["code"], "P0304", "{fresh}");
    assert!(Path::new(fresh["diagnostics"][0]["file"].as_str().unwrap()).ends_with("helper.plumb"));
    assert_eq!(fresh["diagnostics"][0]["hole"]["expected_unit"], "m/s");
    assert_eq!(cli(&root, &cache, &["check", target]), fresh);
    for id in [3, 4] {
        let response = check(&mut session, id);
        assert_eq!(response["exit_code"], 2, "{response}");
        assert_eq!(response["result"], fresh);
        assert!(response.get("modules").is_none());
    }
    fs::write(&helper, complete).unwrap();
    lock_dir(&root).unwrap();
    assert_eq!(check(&mut session, 5)["result"], cold["result"]);
    session.finish();
}
