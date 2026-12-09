use crate::support::Case;
use crate::support::fixtures::{example_names, repo_root};
use plumb::check::{MemoryStore, check_with_modules};
use plumb::domain::RefusalReason;
use plumb::runner::{RunOptions, default_std_root, lock_dir, run_check, validate_dir};
use plumb::stdlib::{EMBEDDED_STD, EMBEDDED_STD_ARTIFACTS};
use plumb::syntax::resolve::std_modules;
use plumb::syntax::span::SourceFile;
use std::fs;
use tempfile::tempdir;

#[test]
fn std_library_validates_with_locked_hashes_and_embedded_parity() {
    let summary =
        validate_dir(&repo_root().join("std")).expect("std library must validate cleanly");
    assert_eq!(summary.modules, EMBEDDED_STD.len());
    assert!(
        EMBEDDED_STD
            .iter()
            .map(|entry| entry.0)
            .is_sorted_by(|a, b| a < b)
    );
    assert!(
        EMBEDDED_STD_ARTIFACTS
            .iter()
            .map(|entry| entry.0)
            .is_sorted_by(|a, b| a < b)
    );
    assert_eq!(summary.artifacts, EMBEDDED_STD_ARTIFACTS.len());
    assert!(summary.findings >= 10);
}

#[test]
fn examples_workspace_validates_cleanly() {
    let summary = validate_dir(&repo_root().join("examples"))
        .expect("examples workspace must validate cleanly");
    assert_eq!(summary.modules, example_names().len());
    assert!(summary.artifacts >= 20);
    assert!(summary.findings >= 30);
}

#[test]
fn a_directory_with_its_own_lockfile_is_a_separate_workspace() {
    let dir = tempdir().unwrap();
    let nested = dir.path().join("slow");
    fs::create_dir_all(&nested).unwrap();
    fs::write(
        dir.path().join("fast.plumb"),
        "claim fast: 1 + 1 == 2\n  by exact_rational\n",
    )
    .unwrap();
    fs::write(
        nested.join("long.plumb"),
        "claim long: 2 * 2 == 4\n  by exact_rational\n",
    )
    .unwrap();
    assert_eq!(lock_dir(dir.path()).unwrap().1.modules.len(), 2);

    let (_, inner) = lock_dir(&nested).unwrap();
    let (_, outer) = lock_dir(dir.path()).unwrap();
    assert_eq!(inner.modules.keys().collect::<Vec<_>>(), ["long"]);
    assert_eq!(outer.modules.keys().collect::<Vec<_>>(), ["fast"]);
    assert_eq!(validate_dir(dir.path()).unwrap().modules, 1);
    assert_eq!(validate_dir(&nested).unwrap().modules, 1);

    // Without its lockfile the nested module is an unpinned module of the outer workspace.
    fs::remove_file(nested.join("plumb.lock")).unwrap();
    assert!(validate_dir(dir.path()).is_err());
}

#[test]
fn plumb_lock_round_trip_and_tamper_detection() {
    let dir = tempdir().unwrap();
    let data_dir = dir.path().join("data");
    fs::create_dir_all(&data_dir).unwrap();
    let axes_bytes = fs::read(repo_root().join("examples/data/ngc3198.axes.json")).unwrap();
    let table_bytes = fs::read(repo_root().join("examples/data/ngc3198.table.json")).unwrap();
    fs::write(data_dir.join("ngc3198.axes.json"), &axes_bytes).unwrap();
    fs::write(data_dir.join("ngc3198.table.json"), &table_bytes).unwrap();
    let mod_path = dir.path().join("demo.plumb");
    fs::write(
        &mod_path,
        r#"
import std.astronomy.galaxies.rotation

assumption stat.gauss : StatisticalModel

artifact ax  : Axes  from "data/ngc3198.axes.json"  rows 9
artifact tbl : Table from "data/ngc3198.table.json" axes ax rows 9

measurement obs : Vector[ax, km/s] {
  value tbl["v_los"]
  noise gaussian(sigma = tbl["sigma_v"]) assuming stat.gauss
}

theory flat_v {
  v0 : km/s
  predict kinematics.v_los(R) = v0
}

compare flat_check : obs ~ flat_v.kinematics.v_los
  at v0 = 150 km/s
  accept chi2 <= 10000
  by gaussian_ldlt
"#,
    )
    .unwrap();

    let unlocked = run_check(
        &mod_path,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap();
    assert!(unlocked.report.diagnostics.is_empty());
    assert_eq!(
        unlocked.report.findings["flat_check"]
            .disposition
            .class_key(),
        "compared"
    );

    let (lock_path, lock) = lock_dir(dir.path()).unwrap();
    assert!(lock_path.exists());
    assert_eq!(lock.modules.len(), 1);
    assert_eq!(lock.artifacts.len(), 2);

    let run_locked = || {
        plumb::runner::run_check(
            &mod_path,
            plumb::runner::RunOptions {
                cache: false,
                locked: true,
                ..Default::default()
            },
        )
    };
    let locked = run_locked().unwrap();
    assert!(locked.report.diagnostics.is_empty());
    assert_eq!(
        locked.report.findings["flat_check"].disposition.class_key(),
        "compared"
    );
    validate_dir(dir.path()).unwrap();

    assert_eq!(unlocked.report, locked.report);
    let mut edited = table_bytes;
    edited.push(b'\n');
    fs::write(data_dir.join("ngc3198.table.json"), edited).unwrap();
    let live = run_check(
        &mod_path,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap();
    assert_ne!(
        unlocked.receipt.envelope.inputs_sha256,
        live.receipt.envelope.inputs_sha256
    );
    let error = run_locked().unwrap_err();
    assert_eq!(error.exit_code(), 2);
    assert!(
        error
            .to_string()
            .contains("does not match its lockfile pin")
    );
}

#[test]
fn ir_sha256_tracks_imported_std_module_changes() {
    let src = SourceFile::new(
        "merkle.plumb",
        r#"
import std.cosmology.flrw
claim e0 : E_flat(0, 0.3) == 1
  by exact_rational
"#,
    );
    let base_lib = std_modules();
    let mut mod_lib = base_lib.clone();
    let cosmo = mod_lib.get_mut("std.cosmology.flrw").unwrap();
    cosmo.text = cosmo.text.replace("(1 + z)^3 - 1", "(1 + z)^3 - 1 + 0");

    let a = check_with_modules(
        std::slice::from_ref(&src),
        &base_lib,
        &MemoryStore::default(),
    );
    let b = check_with_modules(
        std::slice::from_ref(&src),
        &mod_lib,
        &MemoryStore::default(),
    );
    assert!(a.diagnostics.is_empty());
    assert!(b.diagnostics.is_empty());
    assert_ne!(
        a.ir_sha256, b.ir_sha256,
        "editing an imported std module must change ir_sha256"
    );
}

#[test]
fn scope_after_propagates_blocked_by_upstream() {
    let src = r#"
import std.statistics

assumption ontology.cdm : PhysicalOntology
assumption stat.gauss   : StatisticalModel

role demo.a : Dimensionless
role demo.b : Dimensionless

inference obs_a : demo.a as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.gauss
  conditioned on fiducial requires ontology.cdm
}

measurement obs_b : demo.b as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.gauss
}

theory t {
  theta : Dimensionless
  predict demo.a = theta
  predict demo.b = theta
}

compare check_a : obs_a ~ t.demo.a
  at theta = 1
  accept chi2 <= 4
  by gaussian_ldlt

compare check_b : obs_b ~ t.demo.b
  at theta = 1
  accept chi2 <= 4
  by gaussian_ldlt

scope demo.ordered {
  check check_a
  check check_b after check_a
}
"#;
    let checked = Case::inline("ordered.plumb", src).check();
    checked.assert_blocked_by(
        "check_a",
        RefusalReason::IncompatibleConditioning,
        "ontology.cdm",
    );
    checked.assert_blocked_by("check_b", RefusalReason::BlockedByUpstream, "check_a");
    checked.assert_assumptions("check_b", &["ontology.cdm", "stat.gauss"]);
}

#[test]
fn cli_help_describes_plumbs_verification_role() {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_plumb"))
        .arg("--help")
        .output()
        .unwrap();
    assert!(output.status.success());
    let help = String::from_utf8(output.stdout).unwrap();
    assert_eq!(
        help.lines().next(),
        Some(
            "Strict referee for empirical and theoretical physics — checks comparisons, systematics, and assumption lineage"
        )
    );
}

#[test]
fn cli_formats_report_machine_and_human_results() {
    use std::process::Command;
    let dir = tempdir().unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(dir.path())
            .args(args)
            .output()
            .unwrap()
    };
    let json =
        |o: &std::process::Output| serde_json::from_slice::<serde_json::Value>(&o.stdout).unwrap();
    fs::write(dir.path().join("a.plumb"), "def a=1").unwrap();
    fs::write(dir.path().join("b.plumb"), "def b = 2\n").unwrap();
    let pre = run(&["fmt", "--check", "--json", "a.plumb", "b.plumb"]);
    assert_eq!(pre.status.code(), Some(2));
    assert_eq!(json(&pre)["files"][0]["status"], "needs_formatting");
    assert_eq!(json(&pre)["files"][1]["status"], "unchanged");
    let formatted = run(&["fmt", "--json", "a.plumb"]);
    assert!(formatted.status.success());
    assert_eq!(json(&formatted)["files"][0]["status"], "formatted");
    let check = run(&["fmt", "--check", "--json", "a.plumb"]);
    assert!(check.status.success());
    assert_eq!(json(&check)["files"][0]["status"], "unchanged");

    let human = run(&["show", "lean"]);
    assert!(human.status.success());
    assert!(
        String::from_utf8(human.stdout)
            .unwrap()
            .starts_with("lean [")
    );
    assert_eq!(json(&run(&["show", "lean", "--json"]))["id"], "lean");
}

#[test]
fn cli_emits_structured_json_diagnostics_for_static_refusals() {
    use std::process::Command;
    let dir = tempdir().unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(dir.path())
            .args(args)
            .output()
            .unwrap()
    };

    // 1. P0301 dimension mismatch on `plumb check --json` and `--json --out`.
    fs::write(
        dir.path().join("bad_dim.plumb"),
        "claim bad : 1 m == 1 s by exact_rational\n",
    )
    .unwrap();
    let out_p0301 = dir.path().join("out_p0301");
    let res = run(&[
        "check",
        "--json",
        "--out",
        out_p0301.to_str().unwrap(),
        "bad_dim.plumb",
    ]);
    assert_eq!(res.status.code(), Some(2));
    assert!(
        res.stderr.is_empty(),
        "unexpected stderr under --json: {}",
        String::from_utf8_lossy(&res.stderr)
    );
    let body: serde_json::Value = serde_json::from_slice(&res.stdout).unwrap();
    assert_eq!(body["status"], "error");
    assert_eq!(body["exit_code"], 2);
    let diag = &body["diagnostics"][0];
    assert_eq!(diag["code"], "P0301");
    assert_eq!(diag["severity"], "error");
    assert!(diag["message"].as_str().is_some_and(|m| !m.is_empty()));
    assert!(
        diag["file"]
            .as_str()
            .is_some_and(|f| f.ends_with("bad_dim.plumb"))
    );
    assert_eq!(diag["line"], 1);
    assert!(diag["column"].as_u64().unwrap() >= 1);
    assert!(
        diag["rendered"]
            .as_str()
            .is_some_and(|r| r.contains("P0301"))
    );
    let disk_json: serde_json::Value =
        serde_json::from_slice(&fs::read(out_p0301.join("diagnostics.json")).unwrap()).unwrap();
    assert_eq!(disk_json, body);

    // Non-`--json` still writes human diagnostics to stderr and does not emit JSON on stdout.
    let human = run(&["check", "bad_dim.plumb"]);
    assert_eq!(human.status.code(), Some(2));
    assert!(human.stdout.is_empty());
    assert!(String::from_utf8_lossy(&human.stderr).contains("P0301"));

    // 2. P0342 forbidden candidate item on `plumb audit --json` and `--json --out`.
    let std_dir = dir.path().join("std");
    fs::create_dir_all(&std_dir).unwrap();
    fs::write(
        std_dir.join("referee.plumb"),
        r#"
role demo.x : m
measurement obs : demo.x = 1 +- 0.1 m
scope frozen {
  check main : obs accept chi2 <= 4
}
"#,
    )
    .unwrap();
    plumb::runner::lock_dir(&std_dir).unwrap();
    fs::write(
        dir.path().join("bad_cand.plumb"),
        r#"
role demo.x : m
measurement forged : demo.x = 1 +- 0.1 m
theory proposal {
  x in [0, 2] m
  predict demo.x = x
}
"#,
    )
    .unwrap();
    let out_p0342 = dir.path().join("out_p0342");
    let audit_res = run(&[
        "audit",
        "--json",
        "--std",
        std_dir.to_str().unwrap(),
        "--theory",
        "proposal",
        "--scope",
        "frozen",
        "--out",
        out_p0342.to_str().unwrap(),
        "bad_cand.plumb",
    ]);
    assert_eq!(audit_res.status.code(), Some(2));
    assert!(
        audit_res.stderr.is_empty(),
        "unexpected stderr under --json: {}",
        String::from_utf8_lossy(&audit_res.stderr)
    );
    let audit_body: serde_json::Value = serde_json::from_slice(&audit_res.stdout).unwrap();
    assert_eq!(audit_body["status"], "error");
    assert_eq!(audit_body["exit_code"], 2);
    assert!(
        audit_body["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "P0342"),
        "{audit_body}"
    );
    let audit_disk: serde_json::Value =
        serde_json::from_slice(&fs::read(out_p0342.join("diagnostics.json")).unwrap()).unwrap();
    assert_eq!(audit_disk, audit_body);
}

#[test]
fn cli_lists_modules_and_scopes_and_enforces_deny_statuses() {
    use std::process::Command;
    let dir = tempdir().unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(dir.path())
            .args(args)
            .output()
            .unwrap()
    };

    // 1. `plumb list modules` (plain + JSON)
    let mods_plain = run(&["list", "modules"]);
    assert!(mods_plain.status.success());
    let mods_text = String::from_utf8(mods_plain.stdout).unwrap();
    assert!(mods_text.contains("std.core"), "{mods_text}");
    let mods_json: serde_json::Value =
        serde_json::from_slice(&run(&["list", "modules", "--json"]).stdout).unwrap();
    let mods_arr = mods_json.as_array().unwrap();
    assert!(!mods_arr.is_empty());
    assert!(mods_arr.iter().any(|m| m["module"] == "std.core"));

    // 2. `plumb list scopes` (plain + JSON)
    let scopes_plain = run(&["list", "scopes"]);
    assert!(scopes_plain.status.success());
    let scopes_text = String::from_utf8(scopes_plain.stdout).unwrap();
    assert!(scopes_text.contains("checks="), "{scopes_text}");
    let scopes_json: serde_json::Value =
        serde_json::from_slice(&run(&["list", "scopes", "--json"]).stdout).unwrap();
    let scopes_arr = scopes_json.as_array().unwrap();
    assert!(!scopes_arr.is_empty());
    assert!(
        scopes_arr
            .iter()
            .all(|s| s["scope"].is_string() && s["module"].is_string() && s["checks"].is_u64())
    );

    // 3. `--deny` on `plumb check`: default exits 0; matching `--deny conflict` exits 1; non-matching exits 0.
    fs::write(
        dir.path().join("conflict.plumb"),
        "claim bad : 1 == 2 by exact_rational\n",
    )
    .unwrap();
    assert_eq!(run(&["check", "conflict.plumb"]).status.code(), Some(0));
    assert_eq!(
        run(&["check", "--deny", "blocked", "conflict.plumb"])
            .status
            .code(),
        Some(0)
    );
    let denied_plain = run(&["check", "--deny", "conflict", "conflict.plumb"]);
    assert_eq!(denied_plain.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&denied_plain.stderr).contains("conflict"));
    let denied_json = run(&["check", "--json", "--deny", "conflict", "conflict.plumb"]);
    assert_eq!(denied_json.status.code(), Some(1));
    assert!(denied_json.stderr.is_empty());
    let parsed_json: serde_json::Value = serde_json::from_slice(&denied_json.stdout).unwrap();
    assert_eq!(
        parsed_json["findings"]["bad"]["disposition"]["disposition"],
        "evaluated"
    );

    // 4. `--deny` on `plumb audit`: contradicted matches `--deny contradicted` and `--deny conflict`, not `--deny incomplete`.
    let std_dir = dir.path().join("std");
    fs::create_dir_all(&std_dir).unwrap();
    fs::write(
        std_dir.join("referee.plumb"),
        r#"
role demo.x : m
measurement obs : demo.x = 10 +- 0.5 m
scope frozen {
  check main : obs accept chi2 <= 4
}
"#,
    )
    .unwrap();
    plumb::runner::lock_dir(&std_dir).unwrap();
    fs::write(
        dir.path().join("cand.plumb"),
        r#"
theory proposal {
  x in [0, 2] m
  predict demo.x = x
}
"#,
    )
    .unwrap();
    let audit_args = |extra: &[&str]| {
        let mut args = vec![
            "audit",
            "--std",
            std_dir.to_str().unwrap(),
            "--theory",
            "proposal",
            "--scope",
            "frozen",
        ];
        args.extend_from_slice(extra);
        args.push("cand.plumb");
        run(&args)
    };
    assert_eq!(audit_args(&[]).status.code(), Some(0));
    assert_eq!(audit_args(&["--deny", "incomplete"]).status.code(), Some(0));
    assert_eq!(
        audit_args(&["--deny", "contradicted"]).status.code(),
        Some(1)
    );
    assert_eq!(
        audit_args(&["--deny", "incomplete", "--deny", "contradicted"])
            .status
            .code(),
        Some(1)
    );

    // 5. Subcommand `--help` includes flag descriptions.
    let help = String::from_utf8(run(&["audit", "--help"]).stdout).unwrap();
    assert!(help.contains("--fix") && help.contains("--deny"), "{help}");
}
