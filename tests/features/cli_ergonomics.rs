use crate::cli;
use plumb::evidence::sha256_hex;
use plumb::runner::lock_dir;
use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Output;
use tempfile::tempdir;

const AXES: &str = r#"{"schema_version":"plumb.axis_manifest/v1","id":"samples","items":[
  {"id":"sample","role":"demo.signal","unit":"1","coordinate":"sample"}
]}
"#;
const CSV: &str = "id,signal,sigma\nsample,2,1\n";
const DATA: &str = r#"role demo.signal : Dimensionless
artifact samples : Axes from "axes.json" rows 1
artifact readings : CSV from "readings.csv" axes samples labels "id" rows 1
measurement observed: Vector[samples, Dimensionless] {
  value readings["signal"]
  noise gaussian(sigma = readings["sigma"])
}
theory constant_signal {
  param x : Dimensionless
  predict demo.signal = x
}
compare signal_agrees: observed ~ constant_signal
  at x = 2
  accept chi2 <= 4
  expect compared
  by gaussian_ldlt
"#;
const REFEREE: &str = r#"role demo.signal : Dimensionless
measurement sample : demo.signal = 2 +- 1 {}
scope review {
  check signal: sample accept chi2 <= 4
  open precision "Independent precision measurement"
}
"#;
const PROPOSAL: &str = r#"theory proposal {
  param x in [2, 2]
  predict demo.signal = x
}
audit proposal against review
"#;

fn ok(dir: &Path, args: &[&str]) -> Output {
    let out = cli(dir, args);
    assert!(out.status.success(), "{args:?} {out:?}");
    out
}

fn refuses(dir: &Path, args: &[&str], text: &str) -> Output {
    let out = cli(dir, args);
    assert_eq!(out.status.code(), Some(2), "{args:?} {out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(text),
        "{args:?} missing {text:?} in {stderr}"
    );
    out
}

fn write(dir: &Path, path: &str, content: &str) {
    fs::write(dir.join(path), content).unwrap();
}

fn read_json(dir: &Path, path: &str) -> Value {
    serde_json::from_slice(&fs::read(dir.join(path)).unwrap()).unwrap()
}

#[test]
fn live_audit_reports_the_declared_limit_and_honours_the_recorded_route() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let study = r#"assumption ontology.early : ontology
role lab.radius : Dimensionless
role lab.angle : Dimensionless
inference radius : lab.radius = 147 +- 1 {
  conditioned on initial_fit requires ontology.early
}
measurement angle : lab.angle = 7 +- 1 {
  supersedes radius when not ontology.early
}
scope instrument {
  check ruler: radius accept chi2 <= 4
    when angle accept chi2 < 9
}
"#;
    write(root, "observations.plumb", study);
    lock_dir(root).unwrap();
    for (prediction, status) in [(7, "COMPARED"), (10, "CONFLICT")] {
        write(
            root,
            "candidate.plumb",
            &format!(
                "import observations\ntheory proposal {{ predict lab.angle = {prediction} }}\n"
            ),
        );
        let args = ["audit", "candidate.plumb", "--scope", "instrument"];
        let terminal = String::from_utf8(ok(root, &args).stdout).unwrap();
        assert!(terminal.contains(status), "{terminal}");
        assert!(terminal.contains("Replacement history"), "{terminal}");
        assert!(
            terminal.contains("when angle accept chi2 < 9"),
            "{terminal}"
        );
        assert!(!terminal.contains("chi2 <= 4"), "{terminal}");
        assert!(terminal.contains("suggested follow-up"));
    }
}

#[test]
fn live_audit_distinguishes_blocked_calibrated_and_separate_limits() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let study = r#"role lab.reading : Dimensionless
inference left_fit : lab.reading = 1 +- 1 { derived from benchmark.same }
inference right_fit : lab.reading = 3 +- 1 { derived from benchmark.same }
measurement third : lab.reading = 3 +- 1 {}
scope paired {
  check both: left_fit, right_fit accept chi2 <= 6
}
scope separate {
  check a: left_fit accept chi2 <= 1
  check b: third accept chi2 < 2
}
scope calibrated {
  alpha 0.05
  check one: third accept chi2 <= alpha
}
"#;
    write(root, "observations.plumb", study);
    lock_dir(root).unwrap();
    write(
        root,
        "candidate.plumb",
        "import observations\ntheory proposal { predict lab.reading = 2 }\n",
    );
    let run = |scope: &str| {
        let args = ["audit", "candidate.plumb", "--scope", scope, "--out", scope];
        String::from_utf8(ok(root, &args).stdout).unwrap()
    };
    let blocked = run("paired");
    assert!(blocked.contains("BLOCKED"), "{blocked}");
    assert!(
        blocked.contains("Declared limit (blocked)   chi2 <= 6"),
        "{blocked}"
    );
    let calibrated = run("calibrated");
    assert!(
        calibrated.contains("chi2 calibrated at alpha = 0.05"),
        "{calibrated}"
    );
    assert!(!calibrated.contains("chi2 <= 0.05"));
    let separate = run("separate");
    assert_eq!(separate.matches("Declared limit").count(), 2, "{separate}");
    assert!(
        separate.contains("Declared limit   chi2 <= 1"),
        "{separate}"
    );
    assert!(separate.contains("Declared limit   chi2 < 2"), "{separate}");
    let saved = String::from_utf8(ok(root, &["show", "separate/receipt.json"]).stdout).unwrap();
    assert!(!saved.contains("Declared limit"));
    let report = read_json(root, "separate/receipt.json");
    assert!(!report.to_string().contains("declared_limits"));
}

#[test]
fn prediction_unit_suffix_reports_how_to_scale_an_expression() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let source = |body: &str| {
        format!(
            "role circuit.monitor_a : V\ntheory circuit {{ param k in [0, 1] predict circuit.monitor_a = {body} }}\n"
        )
    };

    for body in ["(10 + 5*k) V", "10 + 5*k V", "k V"] {
        write(root, "model.plumb", &source(body));
        let out = refuses(root, &["check", "model.plumb"], "P0102");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("attach units to numeric literals"),
            "{body}: {stderr}"
        );
        assert!(stderr.contains("10 V + k * 5 V"), "{body}: {stderr}");
        assert!(stderr.contains("(10 + 5*k) * 1 V"), "{body}: {stderr}");
    }

    for body in ["10 V + k * 5 V", "(10 + 5*k) * 1 V", "k * 1 V"] {
        write(root, "model.plumb", &source(body));
        ok(root, &["check", "model.plumb"]);
    }

    for body in ["k voltz", "k V = 2"] {
        write(root, "model.plumb", &source(body));
        let out = refuses(root, &["check", "model.plumb"], "P0102");
        assert!(
            !String::from_utf8_lossy(&out.stderr).contains("attach units to numeric literals"),
            "{body}: {out:?}"
        );
    }
}

#[test]
fn requirements_template_starts_a_scalar_candidate_without_copying_observations() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "referee.plumb",
        "role lab.distance: m\nmeasurement near: lab.distance = 1 +- 1 m\nmeasurement far: lab.distance = 2 +- 1 m\nscope weighing { check both: near, far accept chi2 <= 4 }\n",
    );
    lock_dir(root).unwrap();
    let before = fs::read_dir(root).unwrap().count();
    let source =
        String::from_utf8(ok(root, &["requirements", "--scope", "weighing", "--template"]).stdout)
            .unwrap();
    assert_eq!(fs::read_dir(root).unwrap().count(), before);
    assert!(source.starts_with("import referee\n"), "{source}");
    assert!(source.contains("theory proposal {"), "{source}");
    assert_eq!(source.matches("predict lab.distance = ?").count(), 1);
    assert!(source.contains("expected unit is m"), "{source}");
    assert!(
        source.contains(
            "plumb audit candidate.plumb --theory proposal --scope weighing --out result"
        )
    );
    assert!(source.contains("weighing::both (accept chi2 <= 4)"));
    assert!(!source.contains("measurement "));
    write(root, "candidate.plumb", &source);
    refuses(
        root,
        &[
            "audit",
            "candidate.plumb",
            "--theory",
            "proposal",
            "--scope",
            "weighing",
        ],
        "unfilled expression",
    );
    let edited = source.replace("predict lab.distance = ?", "predict lab.distance = 1 m");
    write(root, "candidate.plumb", &edited);
    let pass: Value = serde_json::from_slice(
        &ok(
            root,
            &[
                "audit",
                "candidate.plumb",
                "--theory",
                "proposal",
                "--scope",
                "weighing",
                "--json",
            ],
        )
        .stdout,
    )
    .unwrap();
    assert_eq!(
        pass["findings"]["weighing::both"]["disposition"]["outcome"]["outcome"],
        "compared"
    );
    write(root, "candidate.plumb", &edited.replace("1 m", "10 m"));
    let conflict: Value = serde_json::from_slice(
        &ok(
            root,
            &[
                "audit",
                "candidate.plumb",
                "--theory",
                "proposal",
                "--scope",
                "weighing",
                "--json",
            ],
        )
        .stdout,
    )
    .unwrap();
    assert_eq!(
        conflict["findings"]["weighing::both"]["disposition"]["outcome"]["outcome"],
        "conflict"
    );
    write(
        root,
        "candidate.plumb",
        &source.replace("predict lab.distance = ?", "predict lab.distance = 1 s"),
    );
    refuses(
        root,
        &[
            "audit",
            "candidate.plumb",
            "--theory",
            "proposal",
            "--scope",
            "weighing",
        ],
        "unit",
    );
    assert_eq!(
        String::from_utf8(ok(root, &["requirements", "--scope", "weighing", "--template"]).stdout)
            .unwrap(),
        source
    );
    for args in [
        vec!["requirements", "--template"],
        vec![
            "requirements",
            "--scope",
            "weighing",
            "--template",
            "--json",
        ],
        vec![
            "requirements",
            "candidate.plumb",
            "--scope",
            "weighing",
            "--template",
        ],
        vec![
            "requirements",
            "--scope",
            "weighing",
            "--theory",
            "proposal",
            "--template",
        ],
    ] {
        assert_eq!(cli(root, &args).status.code(), Some(2), "{args:?}");
    }
}

#[test]
fn requirements_template_refuses_non_scalar_and_indirect_checks() {
    for (source, refusal) in [
        (
            "role reading\nmeasurement a: reading = 1 +- 1\ntheory fixed { predict reading = 1 }\ncompare c: a ~ fixed accept chi2 <= 4 by gaussian_ldlt\nscope study { check c }\n",
            "referenced check",
        ),
        (
            "scope study { open gap \"Needs an independent observation\" }\n",
            "no direct scalar prediction roles",
        ),
        (
            "assumption regime.foo: regime\nrole reading\ninference a: reading = 1 +- 1 { conditioned on calibration requires regime.foo }\nscope study { check c: a accept chi2 <= 4 }\n",
            "conditioning or supersession",
        ),
    ] {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write(root, "referee.plumb", source);
        lock_dir(root).unwrap();
        refuses(
            root,
            &["requirements", "--scope", "study", "--template"],
            refusal,
        );
    }
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(root, "axes.json", AXES);
    write(root, "readings.csv", CSV);
    write(
        root,
        "referee.plumb",
        "role demo.signal\nartifact samples : Axes from \"axes.json\" rows 1\nartifact readings : CSV from \"readings.csv\" axes samples labels \"id\" rows 1\nmeasurement observed: Vector[samples, Dimensionless] { value readings[\"signal\"] noise gaussian(sigma = readings[\"sigma\"]) }\nscope study { check data: observed accept chi2 <= 4 }\n",
    );
    lock_dir(root).unwrap();
    refuses(
        root,
        &["requirements", "--scope", "study", "--template"],
        "vector or non-observation templates are unsupported",
    );
}

#[test]
fn requirements_template_avoids_a_role_named_proposal() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "referee.plumb",
        "role proposal\nmeasurement a: proposal = 0 +- 1\nscope study { check first: a accept chi2 <= 1 }\n",
    );
    lock_dir(root).unwrap();
    let source =
        String::from_utf8(ok(root, &["requirements", "--scope", "study", "--template"]).stdout)
            .unwrap();
    assert!(source.contains("theory proposal_2 {"), "{source}");
    assert!(source.contains("--theory proposal_2 --scope study --out result"));
    assert!(source.contains("predict proposal = ?"), "{source}");
    write(root, "candidate.plumb", &source);
    refuses(
        root,
        &[
            "audit",
            "candidate.plumb",
            "--theory",
            "proposal_2",
            "--scope",
            "study",
        ],
        "unfilled expression",
    );
    write(
        root,
        "candidate.plumb",
        &source.replace("predict proposal = ?", "predict proposal = 0"),
    );
    let pass: Value = serde_json::from_slice(
        &ok(
            root,
            &[
                "audit",
                "candidate.plumb",
                "--theory",
                "proposal_2",
                "--scope",
                "study",
                "--json",
            ],
        )
        .stdout,
    )
    .unwrap();
    assert_eq!(
        pass["findings"]["study::first"]["disposition"]["outcome"]["outcome"],
        "compared"
    );
}

#[test]
fn check_shows_exact_chi2_for_comparisons_and_conflicts_but_not_refusals() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "model.plumb",
        r#"
role reading
measurement a: reading = 3 +- 2
measurement b: reading = 7 +- 2
measurement c: reading = 1 +- 1
measurement third: reading = 1 +- 3
theory zero { predict reading = 0 }
theory positive { param p where p > 0 predict reading = p }
compare agrees: a ~ zero accept chi2 <= 4 by gaussian_ldlt
compare joint: b, c ~ zero accept chi2 <= 4 by gaussian_ldlt
compare inclusive: a ~ zero accept chi2 <= 2.25 by gaussian_ldlt
compare strict: a ~ zero accept chi2 < 2.25 by gaussian_ldlt
compare integer: c ~ zero accept chi2 <= 4 by gaussian_ldlt
compare repeating: third ~ zero accept chi2 <= 1/9 by gaussian_ldlt
compare refused: a ~ positive at p = 0 accept chi2 <= 4 by gaussian_ldlt
"#,
    );
    let output = ok(root, &["check", "model.plumb", "--out", "run"]);
    let stdout = String::from_utf8(output.stdout).unwrap();
    let markdown = fs::read_to_string(root.join("run/report.md")).unwrap();
    let line = |name: &str| {
        let prefix = format!("- {name} ");
        stdout
            .lines()
            .find(|l| l.trim_start().starts_with(&prefix))
            .unwrap_or_else(|| panic!("missing {name} in {stdout}"))
    };
    for (name, expected) in [
        ("agrees", "COMPARED(chi2=2.25 (9/4))"),
        (
            "joint",
            "CONFLICT(DeclaredBudgetExceeded): chi2 = 13.25 (53/4) lies outside",
        ),
        ("inclusive", "COMPARED(chi2=2.25 (9/4))"),
        (
            "strict",
            "CONFLICT(DeclaredBudgetExceeded): chi2 = 2.25 (9/4) lies outside",
        ),
        ("integer", "COMPARED(chi2=1)"),
        ("repeating", "COMPARED(chi2=1/9)"),
        ("refused", "BLOCKED(DomainViolation):"),
    ] {
        assert!(line(name).contains(expected), "{stdout}");
        assert!(markdown.contains(line(name)), "{markdown}");
    }
    assert!(!line("refused").contains("chi2"), "{stdout}");

    let json = ok(root, &["check", "model.plumb", "--json"]);
    let report: Value = serde_json::from_slice(&json.stdout).unwrap();
    let receipt = read_json(root, "run/receipt.json");
    assert_eq!(report["findings"], receipt["body"]["findings"]);
    assert_eq!(report["findings"]["agrees"]["measures"]["chi2"], "9/4");
    assert_eq!(report["findings"]["joint"]["measures"]["chi2"], "53/4");
    assert_eq!(
        report["findings"]["joint"]["disposition"]["outcome"]["witness"],
        "chi2 = 53/4 lies outside the declared acceptance budget"
    );
}

#[test]
fn check_never_rounds_a_score_onto_the_cut_or_down_to_zero() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "model.plumb",
        r#"
role reading
measurement below: reading = 2.9999999999999999 +- 2
measurement above: reading = 3.0000000000000001 +- 2
measurement huge: reading = 1e200 +- 3
measurement tiny: reading = 1e-200 +- 3
measurement small: reading = 1 +- 10000
theory zero { predict reading = 0 }
compare inside: below ~ zero accept chi2 <= 2.25 by gaussian_ldlt
compare outside: above ~ zero accept chi2 <= 2.25 by gaussian_ldlt
compare enormous: huge ~ zero accept chi2 <= 1e401 by gaussian_ldlt
compare minute: tiny ~ zero accept chi2 <= 1 by gaussian_ldlt
compare short: small ~ zero accept chi2 <= 1 by gaussian_ldlt
"#,
    );
    let output = ok(root, &["check", "model.plumb"]);
    let stdout = String::from_utf8(output.stdout).unwrap();
    let zeros = "0".repeat(400);
    let scale = 10_u128.pow(16);
    let score_near_cut = |n: u128| format!("{}/{}", n.pow(2), (2 * scale).pow(2));
    for score in [
        &score_near_cut(3 * scale - 1),
        &format!("1{zeros}/9"),
        &format!("1/9{zeros}"),
        "0.00000001 (1/100000000)",
    ] {
        assert!(
            stdout.contains(&format!("COMPARED(chi2={score})")),
            "{stdout}"
        );
    }
    let above = score_near_cut(3 * scale + 1);
    assert!(
        stdout.contains(&format!(
            "CONFLICT(DeclaredBudgetExceeded): chi2 = {above} lies outside"
        )),
        "{stdout}"
    );
}

#[test]
fn live_check_loads_csv_and_json_and_binds_their_exact_bytes() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let std = root.join("std");
    let workspace = root.join("workspace");
    fs::create_dir(&std).unwrap();
    fs::create_dir(&workspace).unwrap();
    let core = include_str!("../../std/core.plumb");
    write(&std, "core.plumb", core);
    ok(root, &["lock", "std"]);
    write(&workspace, "main.plumb", DATA);
    write(&workspace, "axes.json", AXES);
    write(&workspace, "readings.csv", CSV);

    let manifest = |source: &str, csv: &str| {
        format!(
            " {}\nstd.core {}\nartifact \"axes.json\" {}\nartifact \"readings.csv\" {}\n",
            sha256_hex(source.as_bytes()),
            sha256_hex(core.as_bytes()),
            sha256_hex(AXES.as_bytes()),
            sha256_hex(csv.as_bytes())
        )
    };
    let check = |out: &str| {
        ok(
            &workspace,
            &["check", "--std", "../std", "main.plumb", "--out", out],
        );
        read_json(&workspace, &format!("{out}/receipt.json"))
    };
    let cold = check("cold");
    assert_eq!(cold["body"]["expectations"]["signal_agrees"], true);
    assert_eq!(
        cold["envelope"]["inputs_sha256"],
        sha256_hex(manifest(DATA, CSV).as_bytes())
    );
    assert!(!workspace.join("plumb.lock").exists());
    refuses(
        &workspace,
        &["check", "--locked", "--std", "../std", "main.plumb"],
        "to update plumb.lock.",
    );

    ok(&workspace, &["lock"]);
    let pins = fs::read(workspace.join("plumb.lock")).unwrap();
    ok(
        &workspace,
        &["check", "--locked", "--std", "../std", "main.plumb"],
    );
    let changed = format!("{DATA}\n-- local edit\n");
    write(&workspace, "main.plumb", &changed);
    assert_eq!(
        check("module-edit")["envelope"]["inputs_sha256"],
        sha256_hex(manifest(&changed, CSV).as_bytes())
    );
    for args in [
        &["check", "--locked", "--std", "../std", "main.plumb"][..],
        &["validate", "."],
        &["lock", "--check"],
    ] {
        let out = refuses(&workspace, args, "module");
        assert!(String::from_utf8_lossy(&out.stderr).contains("help: run `plumb lock "));
    }
    write(&workspace, "main.plumb", DATA);
    let edited_csv = "id,signal,sigma\nsample,3,1\n";
    write(&workspace, "readings.csv", edited_csv);
    assert_eq!(
        check("csv-edit")["envelope"]["inputs_sha256"],
        sha256_hex(manifest(DATA, edited_csv).as_bytes())
    );
    for args in [
        &["check", "--locked", "--std", "../std", "main.plumb"][..],
        &["validate", "."],
        &["lock", "--check"],
    ] {
        let out = refuses(&workspace, args, "readings.csv");
        assert!(String::from_utf8_lossy(&out.stderr).contains("help: run `plumb lock "));
    }
    assert_eq!(pins, fs::read(workspace.join("plumb.lock")).unwrap());

    fs::remove_file(workspace.join("readings.csv")).unwrap();
    let missing = refuses(
        &workspace,
        &["check", "--locked", "--std", "../std", "main.plumb"],
        "readings.csv",
    );
    assert!(!String::from_utf8_lossy(&missing.stderr).contains("help: run `plumb lock "));
    write(&workspace, "readings.csv", CSV);
    write(&workspace, "new.plumb", DATA);
    ok(&workspace, &["check", "--std", "../std", "new.plumb"]);
    refuses(
        &workspace,
        &["check", "--locked", "--std", "../std", "new.plumb"],
        "new.plumb` is not pinned",
    );
}

#[test]
fn live_check_rejects_malformed_strict_json_and_unmaterialized_inputs() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(root, "main.plumb", DATA);
    write(root, "readings.csv", CSV);
    for (bytes, error) in [
        ("{", "invalid JSON"),
        (
            &AXES.replacen(
                "\"id\":\"samples\"",
                "\"id\":\"first\",\"id\":\"samples\"",
                1,
            ),
            "duplicate JSON key `id`",
        ),
        (
            &AXES.replacen(
                "\"id\":\"samples\"",
                "\"id\":\"samples\",\"surprise\":true",
                1,
            ),
            "unknown field `surprise`",
        ),
        (
            "version https://git-lfs.github.com/spec/v1\n",
            "git lfs pull",
        ),
    ] {
        write(root, "axes.json", bytes);
        let out = refuses(root, &["check", "main.plumb"], error);
        assert!(String::from_utf8_lossy(&out.stderr).contains("P0404"));
    }
    write(root, "axes.json", AXES);
    fs::remove_file(root.join("readings.csv")).unwrap();
    for (args, message) in [
        (["check", "main.plumb"], "does not exist"),
        (["lock", "."], "readings.csv"),
    ] {
        let missing = refuses(root, &args, message);
        assert!(!String::from_utf8_lossy(&missing.stderr).contains("plumb lock"));
    }
    write(
        root,
        "readings.csv",
        "version https://git-lfs.github.com/spec/v1\n",
    );
    refuses(root, &["check", "main.plumb"], "git lfs pull");
    write(root, "readings.csv", "id,signal,sigma\nsample,2,1,extra\n");
    refuses(root, &["check", "main.plumb"], "P0404");
    write(
        root,
        "main.plumb",
        "artifact bad : FITS from \"bad.fits\"\n",
    );
    write(root, "bad.fits", "missing FITS header\n");
    refuses(root, &["check", "main.plumb"], "P0404");
}

#[test]
fn init_templates_check_without_lockfiles_and_refuse_clobbering() {
    let dir = tempdir().unwrap();
    for template in ["basic", "data", "audit", "lean"] {
        let args = ["init", template, "--template", template];
        let created = ok(dir.path(), &args);
        assert!(
            String::from_utf8_lossy(&created.stdout)
                .contains(&format!("plumb check {template}/main.plumb"))
        );
        let project = dir.path().join(template);
        ok(&project, &["fmt", "--check", "main.plumb"]);
        let mut check = vec!["--json", "check", "main.plumb", "--out", "attempt"];
        if template == "lean" {
            check.extend(["--deny", "conflict"]);
            assert!(project.join("proof.lean").is_file());
        }
        let out = ok(&project, &check);
        let receipt: Value = serde_json::from_slice(&out.stdout).unwrap();
        if template == "lean" {
            let doctor: Value =
                serde_json::from_slice(&ok(&project, &["--json", "doctor", "--lean"]).stdout)
                    .unwrap();
            if doctor["backend"].is_object() {
                assert_eq!(
                    receipt["body"]["findings"]["add_one"]["disposition"]["disposition"],
                    "evaluated",
                    "{receipt}"
                );
            }
        } else if template == "audit" {
            assert_eq!(receipt["body"]["scope_id"], "std.gravity.cassini");
            assert!(receipt["body"]["findings"]["std.gravity.cassini::cassini"].is_object());
        } else {
            let claim = if template == "basic" {
                "distance_conversion"
            } else {
                "lengths_agree"
            };
            assert_eq!(receipt["body"]["expectations"][claim], true, "{receipt}");
        }
        assert!(!project.join("plumb.lock").exists());
        write(&project, "main.plumb", "-- user edit\n");
        write(&project, "notes.txt", "keep\n");
        refuses(dir.path(), &args, "--force");
        assert_eq!(
            fs::read_to_string(project.join("main.plumb")).unwrap(),
            "-- user edit\n"
        );
        ok(dir.path(), &[&args[..], &["--force"]].concat());
        assert_eq!(
            fs::read_to_string(project.join("notes.txt")).unwrap(),
            "keep\n"
        );
    }
    let default = dir.path().join("has spaces");
    fs::create_dir(&default).unwrap();
    let out = ok(dir.path(), &["init", "has spaces"]);
    assert!(String::from_utf8_lossy(&out.stdout).contains("plumb check 'has spaces/main.plumb'"));
    ok(&default, &["check", "main.plumb"]);
}

#[test]
fn check_audit_and_parity_freeze_local_referees() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let refs = format!("import reference\n{REFEREE}");
    let reference = "artifact samples: Axes from \"axes.json\" rows 1\n";
    write(root, "referee.plumb", &refs);
    write(root, "reference.plumb", reference);
    write(root, "axes.json", AXES);
    write(root, "proposal.plumb", PROPOSAL);
    write(root, "points.json", r#"{"x":"2"}"#);
    let audit = ["audit", "proposal.plumb"];
    let check = ["check", "proposal.plumb"];
    let parity = [
        "parity",
        "proposal.plumb",
        "--theory",
        "proposal",
        "--scope",
        "review",
        "--points",
        "points.json",
    ];
    let modes = [&audit[..], &check[..], &parity[..]];
    let freeze_hint =
        "verify the local referee and any edits are intentional, then run `plumb lock ";
    for args in modes {
        refuses(root, args, freeze_hint);
    }
    ok(root, &["lock"]);
    let run = ok(
        root,
        &["--json", "audit", "proposal.plumb", "--out", "first"],
    );
    let receipt: Value = serde_json::from_slice(&run.stdout).unwrap();
    assert_eq!(receipt["body"]["scope_id"], "review");
    assert!(receipt["body"]["findings"]["review::signal"].is_object());
    let parity_json = [&["--json"], &parity[..]].concat();
    let original: Value = serde_json::from_slice(&ok(root, &parity_json).stdout).unwrap();
    assert_eq!(
        original["points"][0]["blocks"]["review::signal"]["chi2"],
        "0"
    );
    for args in modes {
        ok(root, &[args, &["--locked"]].concat());
    }

    write(root, "helper.plumb", "-- new candidate helper\n");
    write(
        root,
        "proposal.plumb",
        &format!("import helper\n{PROPOSAL}"),
    );
    ok(root, &audit);
    let edited: Value = serde_json::from_slice(&ok(root, &parity_json).stdout).unwrap();
    assert_ne!(edited["inputs_sha256"], original["inputs_sha256"]);
    assert_eq!(
        edited["points"][0]["blocks"]["review::signal"],
        original["points"][0]["blocks"]["review::signal"]
    );
    write(
        root,
        "helper.plumb",
        "artifact bad: Table from \"missing.json\"\n",
    );
    refuses(root, &audit, "P0342");
    write(root, "helper.plumb", "-- new candidate helper\n");

    for (path, changed, original) in [
        (
            "referee.plumb",
            refs.replace("<= 4", "<= 400"),
            refs.as_str(),
        ),
        (
            "reference.plumb",
            format!("{reference}-- edit\n"),
            reference,
        ),
        ("axes.json", format!("{AXES}\n"), AXES),
    ] {
        write(root, path, &changed);
        for args in modes {
            let refused = refuses(root, args, path);
            let stderr = String::from_utf8_lossy(&refused.stderr);
            assert!(
                stderr.contains("lockfile pin") && stderr.contains(freeze_hint),
                "{stderr}"
            );
        }
        write(root, path, original);
    }
    fs::remove_file(root.join("axes.json")).unwrap();
    let missing = refuses(root, &audit, "axes.json");
    assert!(!String::from_utf8_lossy(&missing.stderr).contains("plumb lock"));
    write(root, "axes.json", AXES);
    write(
        root,
        "proposal.plumb",
        &format!("{PROPOSAL}\ntheory alternative {{}}\n"),
    );
    refuses(root, &audit, "Available theories: proposal, alternative");
    ok(root, &["audit", "proposal.plumb", "--theory", "proposal"]);
    write(
        root,
        "proposal.plumb",
        PROPOSAL.split("audit ").next().unwrap(),
    );
    refuses(root, &audit, "plumb list scopes");
    ok(root, &["audit", "proposal.plumb", "--scope", "review"]);
    write(root, "proposal.plumb", "-- empty\n");
    refuses(
        root,
        &["audit", "proposal.plumb", "--scope", "review"],
        "available theories: none",
    );
}

#[test]
fn malformed_custom_std_does_not_skip_local_referee_pins() {
    let dir = tempdir().unwrap();
    let std = dir.path().join("std");
    let root = dir.path().join("workspace");
    fs::create_dir(&std).unwrap();
    fs::create_dir(&root).unwrap();
    write(&std, "broken.plumb", "def broken =\n");
    ok(dir.path(), &["lock", "std"]);
    write(&root, "referee.plumb", REFEREE);
    write(&root, "proposal.plumb", PROPOSAL);
    ok(&root, &["lock"]);
    write(&root, "referee.plumb", &format!("{REFEREE}\n-- edit\n"));
    for mode in ["check", "audit"] {
        let args = [mode, "proposal.plumb", "--std", "../std"];
        refuses(
            &root,
            &args,
            "referee.plumb` does not match its lockfile pin",
        );
    }
    write(&root, "referee.plumb", REFEREE);
    for mode in ["check", "audit"] {
        let args = [mode, "proposal.plumb", "--std", "../std"];
        refuses(&root, &args, "broken.plumb");
    }
}

#[test]
fn referee_dependencies_cannot_be_supplied_by_the_candidate_or_the_workspace() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(root, "proposal.plumb", PROPOSAL);
    write(
        root,
        "referee.plumb",
        &format!("import proposal\n{REFEREE}"),
    );
    ok(root, &["lock"]);
    refuses(
        root,
        &["audit", "proposal.plumb"],
        "missing referee dependency `proposal`",
    );

    let std = root.join("std");
    fs::create_dir(&std).unwrap();
    write(&std, "referee.plumb", &format!("import helper\n{REFEREE}"));
    write(root, "helper.plumb", "-- workspace declarations\n");
    ok(root, &["lock", "std"]);
    refuses(
        root,
        &["audit", "proposal.plumb"],
        "cannot depend on workspace module `helper`",
    );
}

#[test]
fn force_replaces_attempt_outputs_and_default_refuses_overwrite() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    ok(root, &["init", "--template", "audit"]);
    for mode in ["check", "audit"] {
        let args = [mode, "main.plumb", "--out", mode];
        ok(root, &args);
        let out = root.join(mode);
        let original = read_json(&out, "receipt.json");
        write(&out, "notes.txt", "keep\n");
        write(&out, "report.md", "previous report\n");
        let refused = refuses(root, &args, "or pass --force to overwrite.");
        let hint = String::from_utf8_lossy(&refused.stderr);
        let previous = Path::new(mode).join("receipt.json");
        assert!(hint.contains(previous.to_str().unwrap()), "{hint}");
        let denied = cli(root, &[&["--json"], &args[..]].concat());
        assert_eq!(denied.status.code(), Some(2));
        assert!(!out.join("diagnostics.json").exists());
        assert_eq!(original, read_json(&out, "receipt.json"));
        let source = fs::read_to_string(root.join("main.plumb")).unwrap();
        write(root, "main.plumb", &format!("{source}\n-- edit\n"));
        ok(root, &[&args[..], &["--force"]].concat());
        assert_ne!(
            original["envelope"]["inputs_sha256"],
            read_json(&out, "receipt.json")["envelope"]["inputs_sha256"]
        );
        assert_ne!(
            fs::read_to_string(out.join("report.md")).unwrap(),
            "previous report\n"
        );
        assert_eq!(fs::read_to_string(out.join("notes.txt")).unwrap(), "keep\n");
    }
}

#[test]
fn discovery_lists_and_filters_catalogs_and_suggests_corrections() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let list = |kind, filter| -> Value {
        serde_json::from_slice(&ok(root, &["--json", "list", kind, "--filter", filter]).stdout)
            .unwrap()
    };
    let units = list("units", "");
    assert!(
        units["length"]
            .as_array()
            .unwrap()
            .iter()
            .any(|u| u["symbol"] == "Mpc")
    );
    let declared = |symbol: &str| {
        units["length"]
            .as_array()
            .unwrap()
            .iter()
            .find(|u| u["symbol"] == symbol)
            .unwrap()
            .clone()
    };
    assert_eq!(declared("pc")["scale"], "648000 / pi * 1 AU");
    assert_eq!(
        declared("pc")["authority"],
        "IAU 2015 Resolution B2 exact definition."
    );
    assert_eq!(declared("m")["scale"], Value::Null);
    assert_eq!(declared("m")["authority"], "SI 2019 base unit of length.");
    let plain = ok(root, &["list", "units", "--filter", "megaparsec"]);
    let plain = String::from_utf8_lossy(&plain.stdout);
    assert!(
        plain.contains("Mpc") && plain.contains("= 1e6 pc") && plain.contains("SI prefix mega.")
    );
    let by_authority = list("units", "IAU 2015 Resolution B2");
    assert_eq!(by_authority["length"][0]["symbol"], "pc");
    let base: Vec<_> = list("units", "base unit")
        .as_object()
        .unwrap()
        .values()
        .flat_map(|entries| entries.as_array().unwrap().clone())
        .map(|unit| {
            assert_eq!(unit["base"], true, "{unit}");
            unit["symbol"].as_str().unwrap().to_owned()
        })
        .collect();
    for symbol in ["m", "s", "kg", "A", "K", "mol", "arcsec", "mag"] {
        assert!(base.iter().any(|s| s == symbol), "{symbol}: {base:?}");
    }
    assert_eq!(declared("pc")["base"], false);
    let plain = ok(root, &["list", "units"]);
    let plain = String::from_utf8_lossy(&plain.stdout);
    assert!(plain.lines().all(|line| line == line.trim_end()), "{plain}");
    assert!(plain.contains("dimensionless unity"), "{plain}");
    let doc = ok(root, &["doc", "units"]);
    let doc = String::from_utf8_lossy(&doc.stdout);
    assert!(
        doc.contains("Units declared in std.core")
            && doc.contains("= 648000 / pi * 1 AU")
            && doc.contains("IAU 2015 Resolution B2 exact definition.")
    );
    let doc: Value = serde_json::from_slice(&ok(root, &["--json", "doc", "units"]).stdout).unwrap();
    assert_eq!(doc["units"], list("units", ""));
    let roles = list("roles", "HUBBLE");
    let roles = roles.as_array().unwrap();
    assert!(
        roles
            .iter()
            .any(|r| r["role"] == "cosmo.hubble_constant" && r["unit"] == "km/s/Mpc")
    );
    assert!(roles.iter().all(|r| r.to_string().contains("hubble")));
    let coordinates = list("roles", "cosmo.redshift");
    assert!(coordinates.as_array().unwrap().iter().any(|r| {
        r["role"] == "cc.bc03_rate"
            && r["coordinates"] == "(z: cosmo.redshift)"
            && r["unit"] == "km/s/Mpc"
    }));
    let plain = ok(root, &["list", "roles", "--filter", "cc.bc03_rate"]);
    assert!(String::from_utf8_lossy(&plain.stdout).contains("cc.bc03_rate(z: cosmo.redshift)"));
    let scopes = list("scopes", "cosmo");
    assert!(
        scopes
            .as_array()
            .unwrap()
            .iter()
            .any(|s| s["scope"] == "std.cosmology.expansion")
    );
    assert!(list("modules", "supernovae").as_array().unwrap().len() > 1);
    let checkers = list("checkers", "exact_rational");
    assert_eq!(checkers.as_array().unwrap().len(), 1);

    for name in ["solar_and_cosmo", "std.gravity.solar_and_cosmo"] {
        let shown = ok(root, &["--json", "show", name]);
        let scope: Value = serde_json::from_slice(&shown.stdout).unwrap();
        assert_eq!(scope["module"], "std.gravity");
        assert!(
            scope["checks"]
                .as_array()
                .unwrap()
                .iter()
                .any(|c| c["name"] == "cassini")
        );
        assert_eq!(scope["open"][0]["name"], "strong_field_screening");
        assert!(
            scope["required_roles"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r == "gravity.ppn_gamma_minus_one")
        );
    }
    for (args, expected) in [
        (["show", "exact_rationl"], "did you mean `exact_rational`?"),
        (["explain", "P0312x"], "did you mean `P0312`?"),
        (["doc", "verdictss"], "did you mean `verdicts`?"),
    ] {
        refuses(root, &args, expected);
    }
    for (topic, heading) in [
        ("goals", "### Open goals"),
        ("axioms", "## What a result rests on (`plumb axioms`)"),
        (
            "serve",
            "## A long-lived checker for agents (`plumb serve`)",
        ),
        ("ode", "`ode_residual`"),
        ("surrogate", "`ode_residual`"),
    ] {
        let page = ok(root, &["doc", topic]);
        assert!(
            String::from_utf8_lossy(&page.stdout).contains(heading),
            "{topic}"
        );
    }
    let shown = ok(root, &["show", "std.gravity.cassini"]);
    assert!(!String::from_utf8_lossy(&shown.stdout).contains("Open items"));
    refuses(
        root,
        &["doc", "cassini"],
        "try `plumb show std.gravity.cassini`",
    );
    refuses(root, &["show", "HUBBLE"], "`std.cosmology.expansion.h0dn`");
    write(root, "main.plumb", "import std.cosmology.flww\n");
    let err = refuses(root, &["check", "main.plumb"], "`std.cosmology.flrw`");
    assert!(String::from_utf8_lossy(&err.stderr).contains("plumb list modules"));
}

#[test]
fn explain_distinguishes_diagnostic_codes_from_receipts() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let explained = ok(root, &["--json", "explain", "p0312"]);
    let explained: Value = serde_json::from_slice(&explained.stdout).unwrap();
    assert_eq!(explained["code"], "P0312");
    assert!(
        explained["explanation"]
            .as_str()
            .is_some_and(|s| !s.is_empty())
    );

    write(
        root,
        "model.plumb",
        "claim identity: 1 == 1\n  expect conditional_result\n  by exact_rational\n",
    );
    ok(root, &["check", "model.plumb", "--out", "result"]);
    let shown = ok(root, &["--json", "show", "result/receipt.json"]);
    let shown: Value = serde_json::from_slice(&shown.stdout).unwrap();
    let obligation = shown["body"]["findings"]
        .as_object()
        .unwrap()
        .keys()
        .next()
        .unwrap()
        .as_str();
    ok(
        root,
        &["why", "result/receipt.json", "--obligation", obligation],
    );

    let typo = refuses(root, &["explain", "P0312x"], "did you mean `P0312`?");
    assert!(String::from_utf8_lossy(&typo.stderr).contains("takes a diagnostic code"));

    for (input, path) in [
        ("result/receipt.json", "result/receipt.json"),
        ("result", "result/receipt.json"),
    ] {
        let err = refuses(root, &["explain", input], "takes a diagnostic code");
        let message = String::from_utf8_lossy(&err.stderr);
        assert!(message.contains(&format!("plumb show {path}")), "{message}");
        assert!(
            message.contains(&format!("plumb why {path} --obligation <id>")),
            "{message}"
        );
        assert!(!message.contains("did you mean"), "{message}");
    }

    let arbitrary = refuses(root, &["explain", "whatever"], "takes a diagnostic code");
    let message = String::from_utf8_lossy(&arbitrary.stderr);
    assert!(message.contains("plumb show <receipt.json>"), "{message}");
    assert!(!message.contains("did you mean"), "{message}");

    let odd_dir = "run's $(touch bad); result";
    fs::create_dir(root.join(odd_dir)).unwrap();
    fs::copy(
        root.join("result/receipt.json"),
        root.join(odd_dir).join("receipt.json"),
    )
    .unwrap();
    let err = refuses(root, &["explain", odd_dir], "takes a diagnostic code");
    let message = String::from_utf8_lossy(&err.stderr);
    let quoted = "'run'\\''s $(touch bad); result/receipt.json'";
    assert!(
        message.contains(&format!("plumb show {quoted}")),
        "{message}"
    );
    assert!(
        message.contains(&format!("plumb why {quoted} --obligation <id>")),
        "{message}"
    );
    assert!(!root.join("bad").exists());
}

#[cfg(unix)]
#[test]
fn class_and_camb_hash_live_backends_and_enforce_explicit_pins() {
    use std::os::unix::fs::PermissionsExt;

    let dir = tempdir().unwrap();
    let root = dir.path().join("workspace");
    let std = dir.path().join("std");
    fs::create_dir(&root).unwrap();
    fs::create_dir(&std).unwrap();
    write(
        &std,
        "referee.plumb",
        r#"
role demo.ruler : Mpc
measurement ruler : demo.ruler = 146 +- 1 Mpc {}
scope std.review {
  backend class
  backend camb
  check ruler_fit: ruler accept chi2 <= 4
}
"#,
    );
    ok(dir.path(), &["lock", "std"]);
    let class_tables = [
        "external/HyRec2020/Alpha_inf.dat",
        "external/HyRec2020/R_inf.dat",
        "external/HyRec2020/fit_swift.dat",
        "external/HyRec2020/two_photon_tables.dat",
        "external/HyRec2020/two_photon_tables_hires.dat",
        "external/heating/Galli_et_al_2013.dat",
        "external/bbn/sBBN_2025.dat",
    ];
    const CAMB_TEMPLATE: &str = "HighLExtrapTemplate_lenspotentialCls.dat";
    let class = r#"#!/bin/sh
test -f external/bbn/sBBN_2025.dat || exit 1
printf '%s\n' 'Running CLASS version 3.3.4-custom' 'Computing thermodynamics using HyRec 2020' 'with comoving sound horizon rs = 146.000000 Mpc'
"#;
    let camb = r#"#!/bin/sh
test -f HighLExtrapTemplate_lenspotentialCls.dat || exit 1
{
  printf '%s\n' 'version_check = 1.6.6-custom'
  while IFS= read -r line; do printf '%s\n' "$line"; done < point.ini
} > point_params.ini
printf '%s\n' 'r_s(zdrag)/Mpc = 146.00'
"#;
    for (solver, flag, sha_flag, executable, coords, version, tables) in [
        (
            "class",
            "--class",
            "--class-sha256",
            class,
            "0.7, 0.02, 0.12, 2.03, 1",
            "3.3.4-custom",
            &class_tables[..],
        ),
        (
            "camb",
            "--camb",
            "--camb-sha256",
            camb,
            "0.7, 0.02, 0.12, 3.044, 1.0146666666666666, 0.000644866570625114, 0.245, 2.1e-9, 0.965, 0.054",
            "1.6.6-custom",
            &[CAMB_TEMPLATE][..],
        ),
    ] {
        write(
            &root,
            "proposal.plumb",
            &format!(
                "import helper\ntheory proposal {{\n  param ruler_value : Mpc from {solver}.drag_horizon({coords}, 0.01 Mpc)\n  predict demo.ruler = ruler_value\n}}\naudit proposal against std.review\n"
            ),
        );
        write(&root, "helper.plumb", "-- live candidate helper\n");
        for path in tables {
            fs::create_dir_all(root.join(path).parent().unwrap()).unwrap();
            write(&root, path, path);
        }
        write(&root, solver, executable);
        fs::set_permissions(root.join(solver), fs::Permissions::from_mode(0o700)).unwrap();
        let args = ["audit", "proposal.plumb", "--std", "../std", flag, solver];
        let run = |name: &str| -> Value {
            let args = [&["--json"], &args[..], &["--out", name]].concat();
            serde_json::from_slice(&ok(&root, &args).stdout).unwrap()
        };
        let cold = run(&format!("{solver}-cold"));
        let expected = sha256_hex(executable.as_bytes());
        let backend = &cold["body"]["backend_point"];
        assert_eq!(backend["version"], version);
        assert_eq!(backend["executable_sha256"], expected);
        for path in tables {
            assert_eq!(backend["data_sha256"][path], sha256_hex(path.as_bytes()));
        }
        assert!(!root.join("plumb.lock").exists());
        write(&root, tables[0], "changed");
        let changed = run(&format!("{solver}-changed"));
        assert_eq!(
            changed["body"]["backend_point"]["data_sha256"][tables[0]],
            sha256_hex(b"changed")
        );
        assert_ne!(
            changed["envelope"]["inputs_sha256"],
            cold["envelope"]["inputs_sha256"]
        );
        refuses(
            &root,
            &[&args[..], &[sha_flag, &"0".repeat(64)]].concat(),
            solver,
        );
        let pinned = [&args[..], &[sha_flag, &expected]].concat();
        let failed = refuses(&root, &pinned, "SHA-256 mismatch");
        assert!(String::from_utf8_lossy(&failed.stderr).contains(tables[0]));
        ok(&root, &["lock"]);
        refuses(&root, &[&args[..], &["--locked"]].concat(), sha_flag);
        let failed = refuses(
            &root,
            &[pinned.as_slice(), &["--locked"]].concat(),
            "SHA-256 mismatch",
        );
        assert!(String::from_utf8_lossy(&failed.stderr).contains(tables[0]));
        fs::remove_file(root.join("plumb.lock")).unwrap();
    }
}

#[test]
fn derived_units_in_a_pinned_alternate_library_reach_checks_audits_and_parity() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let std = root.join("std");
    let work = root.join("work");
    fs::create_dir(&std).unwrap();
    fs::create_dir(&work).unwrap();
    let core = format!(
        "{}\nunit furlong \"test length\": m = 201.168 m \"example\"\n",
        include_str!("../../std/core.plumb")
    );
    write(&std, "core.plumb", &core);
    // This module sorts before core. Its scaled column must be visible while constructing the lock.
    write(
        &std,
        "a.plumb",
        r#"role demo.signal : m
artifact samples: Axes from "axes.json"
artifact readings: CSV[1e-2 furlong] from "readings.csv" axes samples layout table
claim indexed: readings[0]["distance"] == 201.168 m
  expect conditional_result
  by exact_rational
measurement sample : demo.signal = 201.168 +- 1 m {}
scope review {
  check signal: sample accept chi2 <= 4
  open precision "Independent precision measurement"
}
"#,
    );
    write(
        &std,
        "axes.json",
        &AXES.replace("\"unit\":\"1\"", "\"unit\":\"furlong\""),
    );
    write(&std, "readings.csv", "distance\n100\n");
    ok(root, &["lock", "std"]);
    ok(root, &["lock", "--check", "std"]);
    let lock = read_json(&std, "lock.json");
    assert_eq!(
        lock["modules"]["std.a"]["artifacts"],
        serde_json::json!(["axes.json", "readings.csv"])
    );
    for path in ["std/core.plumb", "std/a.plumb"] {
        ok(root, &["check", "--std", "std", path]);
    }
    let columns = root.join("columns");
    fs::create_dir(&columns).unwrap();
    for path in ["axes.json", "readings.csv"] {
        fs::copy(std.join(path), columns.join(path)).unwrap();
    }
    let source = fs::read_to_string(std.join("a.plumb")).unwrap();
    write(
        &columns,
        "data.plumb",
        source.split_once("measurement").unwrap().0,
    );
    ok(&columns, &["fmt", "--std", "../std", "data.plumb"]);
    ok(
        &columns,
        &["fmt", "--check", "--std", "../std", "data.plumb"],
    );
    ok(&columns, &["lock", "--std", "../std"]);
    ok(&columns, &["lock", "--check", "--std", "../std"]);
    assert_eq!(
        read_json(&columns, "plumb.lock")["modules"]["data"]["artifacts"],
        lock["modules"]["std.a"]["artifacts"]
    );
    ok(
        &columns,
        &["check", "--locked", "--std", "../std", "data.plumb"],
    );
    refuses(root, &["validate", "std"], "embedded");
    write(
        &work,
        "main.plumb",
        "claim length : 1 furlong == 201.168 m by exact_rational\n",
    );
    write(
        &work,
        "proposal.plumb",
        &format!(
            "import std.a\n{}",
            PROPOSAL.replace("[2, 2]", "[0, 2] furlong")
        ),
    );
    write(&work, "points.json", r#"{"x":"1 furlong"}"#);
    ok(&work, &["lock"]);
    let check = ["check", "--locked", "--std", "../std", "main.plumb"];
    ok(&work, &[&check[..], &["--out", "first"]].concat());
    ok(
        &work,
        &[&check[..], &["--out", "second", "--no-cache"]].concat(),
    );
    let first = read_json(&work, "first/receipt.json");
    let second = read_json(&work, "second/receipt.json");
    assert_eq!(first["body"], second["body"]);
    for pin in [
        "ir_sha256",
        "inputs_sha256",
        "body_sha256",
        "std_lock_sha256",
    ] {
        assert!(first["envelope"][pin].is_string());
        assert_eq!(first["envelope"][pin], second["envelope"][pin]);
    }
    refuses(&work, &["check", "main.plumb"], "unknown unit");
    for flag in ["--fix", "--witness"] {
        let run = ok(
            &work,
            &[
                "--json",
                "audit",
                "--locked",
                "--std",
                "../std",
                "proposal.plumb",
                flag,
                "points.json",
            ],
        );
        let report: Value = serde_json::from_slice(&run.stdout).unwrap();
        assert_eq!(
            report["findings"]["review::signal"]["measures"]["chi2"],
            "0"
        );
    }
    let run = ok(
        &work,
        &[
            "--json",
            "parity",
            "--locked",
            "--std",
            "../std",
            "proposal.plumb",
            "--theory",
            "proposal",
            "--scope",
            "review",
            "--points",
            "points.json",
        ],
    );
    let parity: Value = serde_json::from_slice(&run.stdout).unwrap();
    assert_eq!(parity["points"][0]["blocks"]["review::signal"]["chi2"], "0");
    write(&std, "core.plumb", &core.replace("201.168 m", "201.169 m"));
    refuses(&work, &check, "does not match its lockfile pin");
    ok(root, &["lock", "std"]);
    ok(&work, &[&check[..], &["--out", "changed"]].concat());
    let changed = read_json(&work, "changed/receipt.json");
    assert_ne!(first["body"]["ir_sha256"], changed["body"]["ir_sha256"]);
    assert_ne!(
        first["envelope"]["std_lock_sha256"],
        changed["envelope"]["std_lock_sha256"]
    );
    assert_eq!(
        changed["body"]["findings"]["length"]["disposition"]["outcome"]["outcome"],
        "conflict"
    );
}
