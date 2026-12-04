use crate::support::Case;
use plumb::domain::RefusalReason;
use serde_json::Value;
use std::path::Path;

#[test]
fn pure_checker_requires_verified_evidence() {
    let source = r#"claim proof : 1 == 1
  expect blocked backend_unavailable
  by lean "proof.lean"
claim exact : 1 == 1
  by exact_rational
"#;
    let checked = Case::inline("lean.plumb", source)
        .with_blob(b"plain text pretending to be an olean".to_vec())
        .check();
    checked.assert_blocked("proof", RefusalReason::BackendUnavailable);
    checked.assert_class("exact", "conditional_result");
    let retired = Case::inline(
        "old.plumb",
        r#"artifact cert : LeanCertificate from "cert.json"
claim proof : 1 == 1 by lean cert"#,
    )
    .with_blob(b"fake olean".to_vec())
    .check_expecting_diagnostics();
    assert!(retired.report.findings.is_empty());
    assert!(
        retired
            .report
            .diagnostics
            .iter()
            .any(|d| d.severity == plumb::syntax::diag::Severity::Error)
    );
}

fn command(root: &Path) -> std::process::Command {
    let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_plumb"));
    cmd.current_dir(root)
        .env("PLUMB_LEAN_CACHE", root.with_file_name("private-cache"));
    cmd
}

fn lean_status(root: &Path) -> Value {
    let output = command(root)
        .args(["doctor", "--lean", "--json"])
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap()
}

fn lean_test_available(info: &Value, needs_lake: bool, require_lean: Option<&str>) -> bool {
    let backend = &info["backend"];
    let sandboxed = backend["bwrap"].is_string()
        || backend["namespace"].is_string()
        || (cfg!(target_os = "macos") && Path::new("/usr/bin/sandbox-exec").is_file());
    let available =
        info["available"] == true && (!needs_lake || (backend["lake"].is_string() && sandboxed));
    let required = match require_lean.map(|value| value.trim().to_ascii_lowercase()) {
        None => false,
        Some(value) if matches!(value.as_str(), "" | "0" | "false" | "no" | "off") => false,
        Some(value) if matches!(value.as_str(), "1" | "true" | "yes" | "on") => true,
        Some(value) => panic!(
            "unrecognized PLUMB_REQUIRE_LEAN value `{value}` (expected 1/true/yes/on or 0/false/no/off)"
        ),
    };
    assert!(
        !required || (available && backend["mode"] == "lake_comparator"),
        "PLUMB_REQUIRE_LEAN requires Lean 4, Lake comparator, and working bubblewrap. plumb doctor reported {info}"
    );
    available
}

#[test]
fn require_lean_flag_controls_skips() {
    let missing = serde_json::json!({"available": false, "backend": null});
    for value in [None, Some(""), Some("0"), Some("false")] {
        assert!(!lean_test_available(&missing, false, value));
    }
    let fallback = serde_json::json!({
        "available": true, "backend": {"mode": "lean_kernel_check"}
    });
    assert!(lean_test_available(&fallback, false, None));
    assert!(!lean_test_available(&fallback, true, None));
    for value in ["1", "TRUE", " yes ", "on", "2", "required"] {
        for info in [&missing, &fallback] {
            assert!(
                std::panic::catch_unwind(|| lean_test_available(info, false, Some(value))).is_err()
            );
        }
    }
    let sandboxed = serde_json::json!({
        "available": true,
        "backend": {"mode": "lake_comparator", "lake": "lake", "bwrap": "bwrap"}
    });
    assert!(lean_test_available(&sandboxed, true, Some("1")));
}

fn cli_check(root: &Path, disabled: bool) -> Value {
    let mut cmd = command(root);
    if disabled {
        cmd.env("PLUMB_LEAN_DISABLE", "1");
    }
    let output = cmd
        .args(["check", "main.plumb", "--json"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

#[test]
fn sidecar_verification_binds_the_statement_source_and_axioms() {
    use std::fs;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    let root = root.as_path();
    let source = "table charges (q)\n  | a => 1\n  | b => -1\nclaim proof : sum(row in charges, row[\"q\"]) == 0 by lean \"proof.lean\"\nclaim arithmetic : 1 == 1 by exact_rational\n";
    fs::write(root.join("main.plumb"), source).unwrap();
    let path = root.join("proof.lean");
    fs::write(&path, "by decide +kernel").unwrap();
    let disabled = cli_check(root, true);
    assert_eq!(
        disabled["findings"]["proof"]["disposition"]["reason"],
        "backend_unavailable"
    );
    assert_eq!(
        disabled["findings"]["arithmetic"]["disposition"]["outcome"]["outcome"],
        "conditional_result"
    );
    let info = lean_status(root);
    assert_eq!(info["cache_active"], cfg!(unix), "{info}");
    if !lean_test_available(
        &info,
        false,
        std::env::var("PLUMB_REQUIRE_LEAN").ok().as_deref(),
    ) {
        return;
    }
    let verified = cli_check(root, false);
    let text = verified.to_string();
    assert!(text.contains("machine_checked_certificate"), "{verified}");
    assert!(text.contains("statement_sha256"));
    let axioms = verified["findings"]["proof"]["measures"]["axioms"]
        .as_str()
        .unwrap();
    let mut sorted = axioms
        .split(", ")
        .filter(|a| !a.is_empty())
        .collect::<Vec<_>>();
    assert!(
        sorted
            .iter()
            .all(|a| ["Classical.choice", "Quot.sound", "propext"].contains(a))
    );
    sorted.sort();
    sorted.dedup();
    assert_eq!(axioms, sorted.join(", "));
    #[cfg(unix)]
    if info["backend"]["mode"] == "lake_comparator" {
        use std::os::unix::fs::{PermissionsExt, symlink};
        let wrapper = temp.path().join("count-lake");
        symlink(
            info["backend"]["lake"].as_str().unwrap(),
            temp.path().join("count-lake.real"),
        )
        .unwrap();
        fs::write(
            &wrapper,
            "#!/bin/sh\necho called >> \"$0.calls\"\nexec \"$0.real\" \"$@\"\n",
        )
        .unwrap();
        fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o700)).unwrap();
        let run = || {
            command(root)
                .env("PLUMB_LAKE_BIN", &wrapper)
                .args(["check", "main.plumb", "--json"])
                .output()
                .unwrap()
        };
        assert_eq!(
            serde_json::from_slice::<serde_json::Value>(&run().stdout).unwrap(),
            verified
        );
        let calls = temp.path().join("count-lake.calls");
        let cold = fs::read(&calls).unwrap();
        assert!(!cold.is_empty());
        assert_eq!(
            serde_json::from_slice::<serde_json::Value>(&run().stdout).unwrap(),
            verified
        );
        assert_eq!(
            cold,
            fs::read(calls).unwrap(),
            "warm verification spawned Lake"
        );
    }
    assert_eq!(verified, cli_check(root, false));
    let temp_root = std::env::temp_dir();
    let canonical_temp_root = temp_root.canonicalize().unwrap();
    for body in ["True := trivial", "by sorry", "by exact True.intro"] {
        fs::write(&path, body).unwrap();
        let rejected = cli_check(root, false);
        assert!(!rejected.to_string().contains("machine_checked_certificate"));
        // Lean's own error reaches the finding without the private build directory.
        let detail = rejected["findings"]["proof"]["disposition"]["detail"]
            .as_str()
            .unwrap_or_default();
        for temp_path in [&temp_root, &canonical_temp_root] {
            assert!(
                !detail.contains(temp_path.to_string_lossy().as_ref()),
                "{detail}"
            );
        }
    }
    fs::write(&path, "by decide +kernel").unwrap();
    let goal = || {
        command(root)
            .args(["lean", "goal", "main.plumb", "--claim", "proof", "--json"])
            .output()
            .unwrap()
            .stdout
    };
    let before = goal();
    fs::write(
        root.join("main.plumb"),
        source.replace("| b => -1", "| b => 1"),
    )
    .unwrap();
    assert_ne!(before, goal());
    assert!(
        !cli_check(root, false)
            .to_string()
            .contains("machine_checked_certificate")
    );
    assert!(
        command(root)
            .args(["lock", "."])
            .status()
            .unwrap()
            .success()
    );
    fs::write(&path, "by sorry").unwrap();
    let live = cli_check(root, false);
    assert_eq!(
        live["findings"]["proof"]["disposition"]["disposition"],
        "blocked"
    );
    for args in [
        vec!["lock", "--check", "."],
        vec!["check", "--locked", "main.plumb"],
    ] {
        assert_eq!(
            command(root).args(args).output().unwrap().status.code(),
            Some(2)
        );
    }
}

#[test]
fn typed_premises_bind_propositions_and_discharge_graph_edges() {
    use plumb::syntax::diag::Code;
    let source = r#"assumption math.p : MathematicalPremise "An arithmetic fact."
  states 1 == 1
  discharged by supply
claim supply : 1 == 1 by exact_rational
claim use_fact : 2 == 2
  assuming math.p
  by exact_rational
"#;
    let check = |s: &str| Case::inline("premise.plumb", s).check();
    let pass = check(source);
    let f = pass.assert_class("use_fact", "conditional_result");
    assert_eq!(
        f.assumptions.assumptions["math.p"]
            .discharged_by
            .as_ref()
            .unwrap()
            .claim,
        "supply"
    );
    let conflict = check(&source.replace("1 == 1", "1 == 0"));
    conflict.assert_class("supply", "conflict");
    conflict.assert_blocked("use_fact", RefusalReason::BlockedByUpstream);
    check(&source.replace("states 1 == 1", "states 2 == 2")).assert_code(Code::MethodGoalMismatch);
    check(&source.replace("MathematicalPremise", "PhysicalOntology"))
        .assert_code(Code::MethodGoalMismatch);
    check(&source.replace(
        "claim supply : 1 == 1 by",
        "claim supply : 1 == 1 assuming math.p by",
    ))
    .assert_code(Code::DependencyCycle);
}

#[test]
fn lake_theorems_are_rechecked_and_trace_their_actual_axioms() {
    use std::fs;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    let project = root.join("formal");
    fs::create_dir_all(&project).unwrap();
    fs::write(
        project.join("lakefile.toml"),
        "name = \"formal\"\n[[lean_lib]]\nname = \"Demo\"\n",
    )
    .unwrap();
    fs::write(project.join("Demo.lean"),"import Std\nnamespace Demo\ntheorem valid : (1 : Rat) = 1 := by rfl\ntheorem wrong : True := trivial\naxiom rogue : (1 : Rat) = 1\ntheorem tainted : (1 : Rat) = 1 := rogue\nend Demo\n").unwrap();
    let source = r#"claim supply : 1 == 1 by lean theorem Demo.valid from lake "formal" module Demo
assumption math.p : MathematicalPremise
  states 1 == 1
  discharged by supply
claim use_fact : 2 == 2 assuming math.p by exact_rational
"#;
    let path = root.join("main.plumb");
    fs::write(&path, source).unwrap();
    let info = lean_status(&root);
    if !lean_test_available(
        &info,
        true,
        std::env::var("PLUMB_REQUIRE_LEAN").ok().as_deref(),
    ) {
        return;
    }
    let run = command(&root)
        .args(["check", "main.plumb", "--out", "receipt", "--json"])
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let receipt: serde_json::Value =
        serde_json::from_slice(&fs::read(root.join("receipt/receipt.json")).unwrap()).unwrap();
    let f = &receipt["body"]["findings"]["use_fact"];
    let proof = &f["assumptions"]["assumptions"]["math.p"]["discharged_by"];
    assert_eq!(proof["theorem"], "Demo.valid", "{receipt}");
    let expected: Vec<_> = receipt["body"]["findings"]["supply"]["measures"]["axioms"]
        .as_str()
        .unwrap()
        .split(", ")
        .filter(|s| !s.is_empty())
        .collect();
    assert_eq!(proof["axioms"], serde_json::json!(expected));
    let trace = command(&root)
        .args(["trace", "receipt/receipt.json", "use_fact"])
        .output()
        .unwrap();
    assert!(String::from_utf8_lossy(&trace.stdout).contains("discharged by supply via Demo.valid"));
    for theorem in ["wrong", "tainted"] {
        fs::write(
            &path,
            source.replace("Demo.valid", &format!("Demo.{theorem}")),
        )
        .unwrap();
        let result = cli_check(&root, false);
        assert_eq!(
            result["findings"]["supply"]["disposition"]["disposition"], "blocked",
            "{result}"
        );
    }
    assert!(
        command(&root)
            .args(["lock", "."])
            .status()
            .unwrap()
            .success()
    );
    fs::write(project.join("Demo.lean"), "").unwrap();
    let live = cli_check(&root, false);
    assert_eq!(
        live["findings"]["supply"]["disposition"]["disposition"],
        "blocked"
    );
    assert_eq!(
        command(&root)
            .args(["check", "--locked", "main.plumb"])
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );
}

#[test]
fn lean_init_supports_a_new_claim_in_an_already_locked_workspace() {
    use std::fs;
    let root = tempfile::tempdir().unwrap();
    let source = root.path().join("main.plumb");
    fs::write(&source, "claim a : 1 == 1 by exact_rational\n").unwrap();
    assert!(
        command(root.path())
            .args(["lock", "."])
            .output()
            .unwrap()
            .status
            .success()
    );
    fs::write(source, "claim a : 1 == 1 by lean \"proofs/a.lean\"\n").unwrap();
    let init = || {
        command(root.path())
            .args(["lean", "init", "main.plumb", "--claim", "a", "--json"])
            .output()
            .unwrap()
    };
    let created = init();
    assert!(created.status.success());
    let json: serde_json::Value = serde_json::from_slice(&created.stdout).unwrap();
    let expected = root
        .path()
        .canonicalize()
        .unwrap()
        .join("proofs")
        .join("a.lean");
    assert_eq!(Path::new(json["path"].as_str().unwrap()), expected);
    fs::write(&expected, "rfl").unwrap();
    assert_eq!(init().status.code(), Some(2));
    assert_eq!(fs::read_to_string(expected).unwrap(), "rfl");
}

#[test]
fn doctor_selects_lean_details_and_preserves_json_fields() {
    let root = tempfile::tempdir().unwrap();
    let run = |args: &[&str]| {
        let output = command(root.path())
            .env("PLUMB_LEAN_DISABLE", "1")
            .args(args)
            .output()
            .unwrap();
        assert!(output.status.success());
        String::from_utf8(output.stdout).unwrap()
    };
    assert!(run(&["doctor"]).contains("plumb doctor --lean"));
    assert!(run(&["doctor", "--lean"]).contains("Lean disabled"));
    let json = |args: &[&str]| serde_json::from_str::<serde_json::Value>(&run(args)).unwrap();
    let lean = json(&["doctor", "--lean", "--json"]);
    assert_eq!(json(&["doctor", "--json"]), lean);
    assert_eq!(lean["available"], false);
    assert!(lean["detail"].as_str().unwrap().contains("Lean disabled"));
}
