use crate::support::Case;
use plumb::domain::RefusalReason;

#[test]
fn pure_checker_requires_verified_evidence() {
    let source = r#"claim proof : 1 == 1
  expect blocked backend_unavailable
  := by lean "proof.lean"
claim exact : 1 == 1
  := by exact_rational
"#;
    let checked = Case::inline("lean.plumb", source)
        .with_blob(b"plain text pretending to be an olean".to_vec())
        .check();
    checked.assert_blocked("proof", RefusalReason::BackendUnavailable);
    checked.assert_class("exact", "conditional_result");
}

fn command(root: &std::path::Path) -> std::process::Command {
    let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_plumb"));
    cmd.current_dir(root)
        .env("PLUMB_LEAN_CACHE", root.join("../private-cache"));
    cmd
}

fn cli_check(root: &std::path::Path, disabled: bool) -> serde_json::Value {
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
    let source = "table charges (q)\n  | a => 1\n  | b => -1\nclaim proof : sum(row in charges, row[\"q\"]) == 0 := by lean \"proof.lean\"\nclaim arithmetic : 1 == 1 := by exact_rational\n";
    fs::write(root.join("main.plumb"), source).unwrap();
    let path = root.join("proof.lean");
    fs::write(&path, "by decide +kernel").unwrap();
    let disabled = cli_check(root, true);
    assert!(disabled.to_string().contains("backend_unavailable"));
    let status = command(root)
        .args(["doctor", "--lean", "--json"])
        .output()
        .unwrap();
    let info: serde_json::Value = serde_json::from_slice(&status.stdout).unwrap();
    if info["available"] != true {
        return;
    }
    let verified = cli_check(root, false);
    let text = verified.to_string();
    assert!(text.contains("machine_checked_certificate"), "{verified}");
    assert!(text.contains("statement_sha256"));
    assert!(text.contains("axioms"));
    assert_eq!(verified, cli_check(root, false));
    for body in ["True := trivial", "by sorry", "by exact True.intro"] {
        fs::write(&path, body).unwrap();
        assert!(
            !cli_check(root, false)
                .to_string()
                .contains("machine_checked_certificate")
        );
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
    for args in [vec!["lock", "--check", "."], vec!["check", "main.plumb"]] {
        assert_eq!(
            command(root).args(args).output().unwrap().status.code(),
            Some(2)
        );
    }
}
