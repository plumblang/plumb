use std::{fs, process::Command};

#[test]
fn agent_skill_exports_offline_and_its_example_distinguishes_three_outcomes() {
    let project = tempfile::tempdir().unwrap();
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(project.path())
            .arg("--offline")
            .args(args)
            .output()
            .unwrap()
    };
    let run = |args: &[&str]| {
        let out = cli(args);
        assert!(out.status.success(), "{args:?}: {out:?}");
        String::from_utf8(out.stdout).unwrap()
    };
    let skill = run(&["doc", "--skill"]);
    assert_eq!(skill, include_str!("../../skills/plumb/SKILL.md"));
    let json: serde_json::Value =
        serde_json::from_str(&run(&["doc", "--skill", "--json"])).unwrap();
    assert_eq!(json["path"], "SKILL.md");
    assert_eq!(json["content"], skill);
    for arg in ["quickstart", "--all", "--llms", "--search=units"] {
        assert_eq!(cli(&["doc", "--skill", arg]).status.code(), Some(2));
    }

    let examples: Vec<_> = skill
        .split("```plumb\n")
        .skip(1)
        .map(|code| code.split_once("\n```").unwrap().0)
        .collect();
    let [candidate, source, joint] = examples[..] else {
        panic!("exercise every complete skill example");
    };
    let check = |text: &str, dir: &str, name: &str| {
        fs::write(project.path().join("main.plumb"), text).unwrap();
        run(&["check", "main.plumb", "--out", dir]);
        let receipt = fs::read(project.path().join(dir).join("receipt.json")).unwrap();
        let report: serde_json::Value = serde_json::from_slice(&receipt).unwrap();
        let findings = report["body"]["findings"].as_object().unwrap();
        assert_eq!(findings.len(), 1);
        findings[name].clone()
    };
    let pass = check(source, "result", "test");
    assert_eq!(pass["disposition"]["outcome"]["outcome"], "compared");
    assert_eq!(pass["measures"]["chi2"], "9/4");
    run(&["why", "result/receipt.json", "--obligation", "test"]);
    run(&["trace", "result/receipt.json"]);
    let unpinned = cli(&["replay", "result", "--target", "main.plumb"]);
    assert!(!unpinned.status.success());
    assert!(String::from_utf8_lossy(&unpinned.stderr).contains("--locked"));
    run(&["lock", "."]);
    run(&["check", "main.plumb", "--locked", "--out", "archived"]);
    let reproduced: serde_json::Value = serde_json::from_str(&run(&[
        "replay",
        "archived",
        "--target",
        "main.plumb",
        "--json",
    ]))
    .unwrap();
    assert_eq!(reproduced["status"], "reproduced");
    let conflict = check(&source.replace("1.23 m", "1.26 m"), "conflict", "test");
    assert_eq!(conflict["disposition"]["outcome"]["outcome"], "conflict");
    assert_eq!(conflict["measures"]["chi2"], "9");
    let blocked = check(
        &source.replace("  predict", "  where length <= 1 m\n  predict"),
        "blocked",
        "test",
    );
    assert_eq!(blocked["disposition"]["reason"], "domain_violation");
    let pass = check(joint, "joint", "joint");
    assert_eq!(pass["disposition"]["outcome"]["outcome"], "compared");
    assert_eq!(pass["measures"]["chi2"], "2");
    let conflict = check(&joint.replace("10 kg", "14 kg"), "outside", "joint");
    assert_eq!(conflict["disposition"]["outcome"]["outcome"], "conflict");
    assert_eq!(conflict["measures"]["chi2"], "26");
    let shared = check(&joint.replace("trace_b", "trace_a"), "shared", "joint");
    assert_eq!(
        shared["disposition"]["reason"],
        "unknown_dataset_dependence"
    );
    check_skill_audit(candidate, joint);
    assert_eq!(run(&["doc", "--skill", "general"]), skill);
    let study = run(&["doc", "--skill", "study"]);
    assert_eq!(study, include_str!("../../skills/plumb-study/SKILL.md"));
    let json: serde_json::Value =
        serde_json::from_str(&run(&["doc", "--skill=study", "--json"])).unwrap();
    assert_eq!(json["path"], "SKILL.md");
    assert_eq!(json["content"], study);
    for arg in ["quickstart", "--all", "--llms", "--search=units"] {
        assert_eq!(
            cli(&["doc", "--skill", "study", arg]).status.code(),
            Some(2)
        );
    }
}

#[test]
fn study_skill_checks_fixed_and_shared_predictions_against_a_locked_referee() {
    let study = include_str!("../../skills/plumb-study/SKILL.md");
    let examples: Vec<_> = study
        .split("```plumb\n")
        .skip(1)
        .map(|code| code.split_once("\n```").unwrap().0)
        .collect();
    let [fixed, shared] = examples[..] else {
        panic!("exercise every complete study example");
    };
    for (bright, dim, expected) in [
        ("18", "11", ["consistent", "consistent"]),
        ("22", "11", ["consistent", "contradicted"]),
        ("24", "10", ["contradicted", "contradicted"]),
    ] {
        let project = tempfile::tempdir().unwrap();
        let path = project.path();
        let run = |args: &[&str]| {
            let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
                .current_dir(path)
                .arg("--offline")
                .args(args)
                .output()
                .unwrap();
            assert!(output.status.success(), "{args:?}: {output:?}");
        };
        let observations = format!(
            "role lamp.bright: W\nrole lamp.dim: W\n\
             measurement a: lamp.bright = {bright} +- 1 W\n\
             measurement b: lamp.dim = {dim} +- 1 W\n\
             scope lights {{\n  check light: a accept chi2 <= 4\n  check faint: b accept chi2 <= 4\n}}\n"
        );
        fs::write(path.join("observations.plumb"), &observations).unwrap();
        run(&["lock", "."]);
        let lock = fs::read(path.join("plumb.lock")).unwrap();
        for ((file, out), verdict) in [(fixed, "point"), (shared, "family")]
            .into_iter()
            .zip(expected)
        {
            fs::write(path.join("candidate.plumb"), file).unwrap();
            run(&[
                "audit",
                "candidate.plumb",
                "--scope",
                "lights",
                "--theory",
                "proposal",
                "--out",
                out,
            ]);
            let receipt: serde_json::Value =
                serde_json::from_slice(&fs::read(path.join(out).join("receipt.json")).unwrap())
                    .unwrap();
            assert_eq!(receipt["body"]["audit_summary"]["status"], verdict);
            assert_eq!(fs::read(path.join("plumb.lock")).unwrap(), lock);
            assert_eq!(
                fs::read_to_string(path.join("observations.plumb")).unwrap(),
                observations
            );
        }
    }
}

fn check_skill_audit(candidate: &str, joint: &str) {
    let (observations, _) = joint.split_once("theory scale").unwrap();
    let referee = format!(
        "{observations}scope weighing {{\n  check joint: fit_a, fit_b accept chi2 <= 6\n}}\n"
    );
    for (input, theory, status) in [
        (referee.clone(), candidate.to_owned(), "consistent"),
        (
            referee.clone(),
            candidate.replace("10 kg", "14 kg"),
            "contradicted",
        ),
        (
            referee.replace("trace_b", "trace_a"),
            candidate.to_owned(),
            "incomplete",
        ),
    ] {
        let project = tempfile::tempdir().unwrap();
        let path = project.path();
        let invoke = |args: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_plumb"))
                .current_dir(path)
                .arg("--offline")
                .args(args)
                .output()
                .unwrap()
        };
        fs::write(path.join("observations.plumb"), input).unwrap();
        assert!(invoke(&["lock", "."]).status.success());
        let pin = fs::read(path.join("plumb.lock")).unwrap();
        let file = path.join("candidate.plumb");
        fs::write(&file, &theory).unwrap();
        let args = [
            "audit",
            "candidate.plumb",
            "--scope",
            "weighing",
            "--theory",
            "proposal",
            "--out",
            "result",
        ];
        let locked = invoke(&[
            "audit",
            "candidate.plumb",
            "--scope",
            "weighing",
            "--locked",
        ]);
        assert_eq!(locked.status.code(), Some(2), "{locked:?}");
        assert_eq!(fs::read(path.join("plumb.lock")).unwrap(), pin);
        let audit = invoke(&args);
        assert!(audit.status.success(), "{audit:?}");
        let body = fs::read(path.join("result/receipt.json")).unwrap();
        let receipt: serde_json::Value = serde_json::from_slice(&body).unwrap();
        assert_eq!(receipt["body"]["audit_summary"]["status"], status);
        if status == "incomplete" {
            assert_eq!(
                receipt["body"]["findings"]["weighing::joint"]["disposition"]["reason"],
                "unknown_dataset_dependence"
            );
            let copied = theory.replace(
                "import observations",
                &format!("import observations\n{observations}"),
            );
            fs::write(&file, copied).unwrap();
            let err = invoke(&[
                "audit",
                "candidate.plumb",
                "--scope",
                "weighing",
                "--theory",
                "proposal",
                "--out",
                "shadow",
            ]);
            assert_eq!(err.status.code(), Some(2));
            assert!(
                String::from_utf8_lossy(&err.stderr).contains("P0342"),
                "{err:?}"
            );
        }
        assert_eq!(fs::read(path.join("plumb.lock")).unwrap(), pin);
    }
}

#[test]
fn readme_prediction_and_its_counterexample_match_the_reported_scores() {
    let (_, block) = include_str!("../../README.md")
        .split_once("```plumb\n")
        .unwrap();
    let (source, _) = block.split_once("\n```").unwrap();
    let project = tempfile::tempdir().unwrap();
    for (prediction, result, score) in [
        ("305 km/s", "compared", "1/4"),
        ("350 km/s", "conflict", "25"),
    ] {
        fs::write(
            project.path().join("demo.plumb"),
            source.replace("305 km/s", prediction),
        )
        .unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(project.path())
            .args(["check", "demo.plumb", "--json"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        let finding = &report["findings"]["agreement"];
        assert_eq!(finding["measures"]["chi2"], score, "{report}");
        assert_eq!(
            finding["disposition"]["outcome"]["outcome"], result,
            "{report}"
        );
    }
}

#[test]
fn csv_quickstart_runs_without_a_lockfile() {
    let guide = include_str!("../../guide/02-quickstart.md");
    let example = guide
        .split_once("## Check your first dataset in 60 seconds\n")
        .unwrap()
        .1
        .split_once("\n## ")
        .unwrap()
        .0;
    let project = tempfile::tempdir().unwrap();
    for (name, language) in [
        ("obs.csv", "csv"),
        ("axes.json", "json"),
        ("analysis.plumb", "plumb"),
    ] {
        let fence = format!("**`{name}`**\n\n```{language}\n");
        let (_, block) = example.split_once(&fence).unwrap();
        let (contents, _) = block.split_once("\n```").unwrap();
        fs::write(project.path().join(name), format!("{contents}\n")).unwrap();
    }

    let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(project.path())
        .args(["check", "analysis.plumb", "--json"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["expectations"]["agreement"], true, "{report}");
    assert!(!project.path().join("plumb.lock").exists());
}

#[test]
fn the_guide_joint_fit_verifies_a_single_point_and_detects_a_changed_cut() {
    let section = include_str!("../../guide/06-verdicts-and-receipts.md")
        .split_once("### Try a joint fit with a single possible answer\n")
        .unwrap()
        .1;
    let mut examples = section.split("```plumb\n").skip(1);
    let mut next = || examples.next().unwrap().split_once("\n```").unwrap().0;
    let referee = next();
    let project = tempfile::tempdir().unwrap();
    let library = project.path().join("referee.plumb");
    fs::write(&library, referee).unwrap();
    fs::write(project.path().join("test.plumb"), next()).unwrap();
    let run = |cmd: &str, expected| {
        let out = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(project.path())
            .env("PLUMB_OFFLINE", "1")
            .args(cmd.split_ascii_whitespace())
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(expected), "{cmd}: {out:?}");
        out.stdout
    };
    let report = |cmd: &str| -> serde_json::Value {
        serde_json::from_slice(&run(&format!("{cmd} --json"), 0)).unwrap()
    };
    let audit = "audit test.plumb --theory common_value --scope both --locked";
    run("lock .", 0);
    let record = report(&format!("{audit} --out results"));
    let joint = &record["body"]["findings"]["both::global_joint"];
    assert_eq!(joint["measures"]["witness.x"], "1");
    assert_eq!(joint["measures"]["chi2"], "2");
    let why = report("why results/receipt.json --obligation both::global_joint");
    assert_eq!(why["finding"], *joint);
    assert_eq!(
        report("replay results --target test.plumb")["status"],
        "reproduced"
    );
    fs::write(
        &library,
        referee.replace("b accept chi2 <=", "b accept chi2 <"),
    )
    .unwrap();
    run(audit, 2);
    run("lock .", 0);
    let strict = report(&format!("{audit} --out strict"));
    assert_eq!(strict["body"]["audit_summary"]["empirical"], "conflict");
    assert_eq!(
        strict["body"]["findings"]["both::global_joint"]["measures"]["conflict_cores"],
        "a,b"
    );
}

#[test]
fn offline_forecast_guide_runs_from_saved_sources_to_the_synthetic_score() {
    let project = tempfile::tempdir().unwrap();
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .arg("--offline")
            .args(args)
            .current_dir(project.path())
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).unwrap()
    };
    let page = run(&["doc", "forecast"]);
    for name in ["discover", "coverage"] {
        assert_eq!(run(&["doc", name]), page);
    }
    let guide = page.split_once("## Compare a future prediction").unwrap().1;
    let mut modules = guide.split("```plumb\n").skip(1);
    for name in ["lab.plumb", "models.plumb", "study.plumb"] {
        let text = modules.next().unwrap().split_once("```").unwrap().0;
        fs::write(project.path().join(name), text).unwrap();
    }
    run(&["lock"]);
    let base = [
        "forecast",
        "models.plumb",
        "--study",
        "study.plumb",
        "--locked",
    ];
    run(&[&base[..], &["--out", "frozen"]].concat());
    let digest = fs::read_to_string(project.path().join("frozen/commitment.sha256")).unwrap();
    let csv = guide
        .split_once("```csv\n")
        .unwrap()
        .1
        .split_once("```")
        .unwrap()
        .0;
    fs::write(project.path().join("measured.csv"), csv).unwrap();
    let report: serde_json::Value = serde_json::from_str(&run(&[
        &base[..],
        &[
            "--verify",
            digest.trim(),
            "--outcomes",
            "measured.csv",
            "--json",
        ],
    ]
    .concat()))
    .unwrap();
    assert_eq!(report["verified"], true);
    assert_eq!(
        report["design"]["forecast"]["weight_check"],
        "minimum_variance"
    );
    assert_eq!(report["score"]["statistic"], "1/50");
    assert_eq!(report["score"]["decision"], "reject_null");
    assert_eq!(report["score"]["within_prediction_region"]["varying"], true);
}
#[test]
fn offline_laboratory_starter_finds_the_referee_and_the_paired_experiment() {
    let dir = tempfile::tempdir().unwrap();
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .args(["--offline", "--json"])
            .args(args)
            .current_dir(dir.path())
            .env("PLUMB_STD_DATA_DIR", dir.path().join("no-data"))
            .env("PLUMB_CACHE_DIR", dir.path().join(".cache"))
            .output()
            .unwrap();
        assert!(out.status.success(), "{args:?} {out:?}");
        serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()
    };
    let starter = run(&["init", "--template", "laboratory"]);
    assert_eq!(starter["files"].as_array().unwrap().len(), 5);
    assert!(starter["next"].as_str().unwrap().contains("discover"));
    for file in [
        "candidate.plumb",
        "lab.plumb",
        "models.plumb",
        "study.plumb",
    ] {
        let ok = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .args(["--offline", "fmt", "--check", file])
            .current_dir(dir.path())
            .output()
            .unwrap();
        assert!(ok.status.success(), "{ok:?}");
    }
    let report = run(&["discover", "candidate.plumb"]);
    let search = &report["theories"][0];
    let candidates = search["candidates"].as_array().unwrap();
    assert!(candidates.iter().all(|row| row["in_program"] == false));
    let elapsed = candidates
        .iter()
        .find(|row| row["id"] == "lab::timing")
        .unwrap();
    assert_eq!(
        elapsed["routes"][0]["add_predictions"],
        serde_json::json!(["lab::origin"])
    );
    let scopes = search["matching_scopes"].as_object().unwrap();
    assert_eq!(scopes.len(), 1);
    let scope = scopes.keys().next().unwrap();
    assert_eq!(scope, "bench");
    run(&["lock"]);
    let partial = run(&["coverage", "candidate.plumb", "--scope", scope, "--locked"]);
    assert_eq!(
        partial["theories"]["partial"]["audit_summary"]["status"],
        "incomplete"
    );
    let report = run(&[
        "coverage",
        "models.plumb",
        "--scope",
        scope,
        "--suggest",
        "--size",
        "0.005",
        "--power",
        "0.90",
        "--locked",
    ]);
    let suggested = &report["suggestions"];
    assert_eq!(
        report["theories"]["wrong_origin"]["audit_summary"]["status"],
        "contradicted"
    );
    let revision = &report["theories"]["wrong_origin"]["revision"];
    assert_eq!(
        revision["alternatives"],
        serde_json::json!([["lab::origin"], ["lab::pulse"]])
    );
    assert_eq!(
        revision["predictions"]["lab::pulse"]["recheck"],
        serde_json::json!(["lab.monitor", "lab.timing"])
    );
    assert_eq!(
        revision["predictions"]["lab::origin"]["recheck"],
        serde_json::json!(["lab.timing"])
    );
    assert_eq!(
        revision["predictions"]["lab::pulse"]["supplied_by"],
        serde_json::json!(["common.pulse"])
    );
    assert_eq!(
        revision["cores"][0]["rules"],
        serde_json::json!(["lab::synchronize"])
    );
    let moved = &report["theories"]["moved_pulse"];
    assert_eq!(moved["audit_summary"]["status"], "contradicted");
    assert_eq!(
        moved["revision"]["alternatives"],
        serde_json::json!([["lab::pulse"]])
    );
    assert_eq!(
        moved["findings"]["bench::known"]["disposition"]["outcome"]["outcome"],
        "compared"
    );
    assert_eq!(
        moved["findings"]["bench::independent"]["disposition"]["outcome"]["outcome"],
        "conflict"
    );
    assert!(report["theories"]["common"].get("revision").is_none());
    let target = suggested["shortlist"][0]["role"].as_str().unwrap();
    assert_eq!(
        suggested["differences"][target]["study_target"],
        "echo - reference"
    );
    let base = [
        "forecast",
        "models.plumb",
        "--study",
        "study.plumb",
        "--locked",
    ];
    let result = run(&[&base[..], &["--out", "frozen"]].concat());
    assert_eq!(result["power"]["verdict"], "sufficient");
    assert_eq!(
        result["coverage"]["forecast"]["predictions"],
        suggested["differences"][target]["predictions"]
    );
    let digest = fs::read_to_string(dir.path().join("frozen/commitment.sha256")).unwrap();
    let test = run(&[
        &base[..],
        &["--verify", digest.trim(), "--outcomes", "synthetic.csv"],
    ]
    .concat());
    assert_eq!(test["score"]["decision"], "reject_null");
    assert_eq!(test["score"]["statistic"], "1");
}
