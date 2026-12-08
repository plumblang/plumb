use crate::support::Case;
use plumb::domain::RefusalReason;
use serde_json::Value;
use std::{fs, path::Path};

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
        || backend["sandbox_exec"].is_string();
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
        "PLUMB_REQUIRE_LEAN requires Lean 4, Lake comparator, and a working sandbox (bubblewrap, or Seatbelt with leanexport). plumb doctor reported {info}"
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

fn assert_exact_refutation(finding: &Value, theorem: &str) {
    assert_eq!(finding["execution"]["state"], "completed", "{finding}");
    assert_eq!(
        finding["premise_admissibility"],
        serde_json::json!({"status": "witnessed", "witness": theorem}),
        "{finding}"
    );
    assert_eq!(
        finding["disposition"]["outcome"],
        serde_json::json!({
            "outcome": "conflict",
            "kind": "exact_witness",
            "method": "machine_checked_certificate",
            "witness": format!("Lean refuted via {theorem}"),
        }),
        "{finding}"
    );
    assert_eq!(finding["measures"]["refutation"], "true", "{finding}");
    for key in [
        "statement_sha256",
        "proof_source_sha256",
        "toolchain",
        "verifier_mode",
    ] {
        assert!(
            finding["measures"][key]
                .as_str()
                .is_some_and(|s| !s.is_empty()),
            "{finding}"
        );
    }
}

fn assert_blocked(finding: &Value, reason: &str) {
    assert_eq!(
        finding["disposition"]["disposition"], "blocked",
        "{finding}"
    );
    assert_eq!(finding["disposition"]["reason"], reason, "{finding}");
}

#[cfg(target_os = "macos")]
#[test]
fn lean_that_fails_inside_seatbelt_is_refused_not_run_unsandboxed() {
    use std::os::unix::fs::PermissionsExt;
    let temp = tempfile::tempdir().unwrap();
    let temp = temp.path().canonicalize().unwrap();
    let launcher = |name: &str, prefix: &Path, otherwise: &str| {
        let path = temp.join(name).join("bin/lean");
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(
            &path,
            format!(
                "#!/bin/sh\ncase \"$1\" in\n--version) echo 'Lean (version 4.36.0)' ;;\n--print-prefix) echo '{}' ;;\n*) {otherwise} ;;\nesac\n",
                prefix.display()
            ),
        )
        .unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
        path
    };
    // Seatbelt refuses to launch this shell-script Lean, which only works unsandboxed.
    let script = launcher(
        "script",
        &temp.join("script"),
        "/bin/cat /etc/hosts > /dev/null",
    );
    assert!(
        std::process::Command::new(&script)
            .arg("Probe.lean")
            .status()
            .unwrap()
            .success()
    );
    // This toolchain's Lean is /usr/bin/false, which Seatbelt starts and which then fails.
    let failing = temp.join("failing");
    fs::create_dir_all(failing.join("bin")).unwrap();
    std::os::unix::fs::symlink("/usr/bin/false", failing.join("bin/lean")).unwrap();
    let starts = launcher("launcher", &failing, "exit 0");
    let root = temp.join("workspace");
    fs::create_dir(&root).unwrap();
    fs::write(
        root.join("main.plumb"),
        "claim proof : 1 == 1 by lean \"proof.lean\"\n",
    )
    .unwrap();
    fs::write(root.join("proof.lean"), "by decide").unwrap();
    for (lean, expected) in [
        (
            &script,
            "the macOS Seatbelt sandbox could not start Lean (sandbox-exec: execvp() of ",
        ),
        (
            &starts,
            "Lean failed inside the macOS Seatbelt sandbox, and Plumb does not check Lean proofs outside it on macOS: exit status: 1",
        ),
    ] {
        let run = |args: &[&str]| -> Value {
            let output = command(&root)
                .env("PLUMB_LEAN_BIN", lean)
                .args(args)
                .output()
                .unwrap();
            serde_json::from_slice(&output.stdout).unwrap()
        };
        let info = run(&["doctor", "--lean", "--json"]);
        assert_eq!(info["available"], false, "{info}");
        let detail = info["detail"].as_str().unwrap();
        assert!(detail.starts_with(expected), "{detail}");
        assert!(!detail.contains("another sandbox"), "{detail}");
        let proof = &run(&["check", "main.plumb", "--json"])["findings"]["proof"];
        assert_eq!(
            proof["disposition"]["reason"], "backend_unavailable",
            "{proof}"
        );
        assert!(
            proof["disposition"]["detail"]
                .as_str()
                .unwrap()
                .contains("macOS Seatbelt sandbox"),
            "{proof}"
        );
    }
}

#[test]
fn sidecar_verification_binds_the_statement_source_and_axioms() {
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
fn sidecar_refutation_checks_negated_target() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();

    let main = root.join("main.plumb");
    let sidecar = root.join("proofs/counter.lean");
    let positive = r#"claim impossible : 1 == 1 by lean "proofs/counter.lean""#;
    let refuted =
        r#"claim impossible : 1 == 0 expect conflict by lean refute "proofs/counter.lean""#;
    fs::write(&main, refuted).unwrap();
    let init = command(&root)
        .args(["lean", "init", "main.plumb", "--claim", "impossible"])
        .output()
        .unwrap();
    assert!(init.status.success(), "{init:?}");
    let goal = || -> Value {
        let output = command(&root)
            .args([
                "lean",
                "goal",
                "main.plumb",
                "--claim",
                "impossible",
                "--json",
            ])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        serde_json::from_slice::<Value>(&output.stdout).unwrap()[0].clone()
    };
    let counter_goal = goal();
    assert_eq!(counter_goal["proposition"], "¬ ((1 : Rat) = (0 : Rat))");
    assert_eq!(
        fs::read_to_string(&sidecar).unwrap(),
        format!(
            "-- Target: {}\nby decide +kernel\n",
            counter_goal["proposition"].as_str().unwrap()
        )
    );
    fs::write(
        &main,
        r#"claim impossible : 1 == 0 < 2 by lean refute "proofs/counter.lean""#,
    )
    .unwrap();
    assert_eq!(
        goal()["proposition"],
        "¬ (((1 : Rat) = (0 : Rat)) ∧ ((0 : Rat) < (2 : Rat)))"
    );
    fs::write(&main, refuted).unwrap();
    let info = lean_status(&root);
    if !lean_test_available(
        &info,
        false,
        std::env::var("PLUMB_REQUIRE_LEAN").ok().as_deref(),
    ) {
        return;
    }
    let counter = cli_check(&root, false);
    let proof = &counter["findings"]["impossible"];
    assert_exact_refutation(proof, "plumb_checked");
    assert_eq!(counter["expectations"]["impossible"], true);
    assert_eq!(
        proof["measures"]["statement_sha256"],
        counter_goal["statement_sha256"]
    );
    assert_eq!(proof["measures"]["axioms"], "Quot.sound, propext");

    if ["bwrap", "namespace", "sandbox_exec"]
        .iter()
        .any(|key| info["backend"][*key].is_string())
    {
        let proposition = counter_goal["proposition"].as_str().unwrap();
        fs::write(
            &sidecar,
            format!("import Std\ntheorem plumb_checked : {proposition} := by decide +kernel\n"),
        )
        .unwrap();
        let report = cli_check(&root, false);
        assert_exact_refutation(&report["findings"]["impossible"], "plumb_checked");
        fs::write(&sidecar, "by decide +kernel\n").unwrap();
    }

    // The same source bytes pass for P. A warm cache must still refuse the request for ¬P.
    fs::write(&main, positive).unwrap();
    let positive_goal = goal();
    let pass = cli_check(&root, false);
    assert_eq!(
        pass["findings"]["impossible"]["disposition"]["outcome"]["method"],
        "machine_checked_certificate",
        "{pass}"
    );
    fs::write(&main, positive.replace("by lean", "by lean refute")).unwrap();
    assert_ne!(
        goal()["statement_sha256"],
        positive_goal["statement_sha256"]
    );
    let rejected = cli_check(&root, false);
    assert_blocked(&rejected["findings"]["impossible"], "domain_violation");
    assert!(pass["ir_sha256"].is_string(), "{pass}");
    assert_ne!(pass["ir_sha256"], rejected["ir_sha256"]);

    fs::write(&main, refuted).unwrap();
    for body in ["by sorry", "by exact True.intro"] {
        fs::write(&sidecar, body).unwrap();
        assert_blocked(
            &cli_check(&root, false)["findings"]["impossible"],
            if ["bwrap", "namespace", "sandbox_exec"]
                .iter()
                .any(|key| info["backend"][*key].is_string())
            {
                "domain_violation"
            } else {
                "backend_unavailable"
            },
        );
    }
    fs::write(&sidecar, "by rfl").unwrap();
    assert_blocked(
        &cli_check(&root, false)["findings"]["impossible"],
        "domain_violation",
    );
}

#[test]
fn refute_is_contextual_and_formats_idempotently() {
    use plumb::syntax::{parser, span::SourceFile};
    let format = |s: &str| {
        let source = SourceFile::new("refute.plumb", s);
        let parsed = parser::parse(&source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        parser::format(&parsed.module, &source)
    };
    let formatted = format(
        r#"claim refute : 1 == 0 by lean refute   "refute.lean"
claim via_lake : 1 == 0 by lean refute theorem Demo.refute from lake "formal" module Demo
"#,
    );
    assert!(
        formatted.contains(r#"by lean refute "refute.lean""#),
        "{formatted}"
    );
    assert!(
        formatted.contains(r#"by lean refute theorem Demo.refute from lake "formal" module Demo"#),
        "{formatted}"
    );
    assert_eq!(format(&formatted), formatted);
}

#[test]
fn typed_premises_bind_propositions_and_discharge_graph_edges() {
    use plumb::syntax::diag::Code;
    let source = r#"assumption math.p : MathematicalPremise "An arithmetic fact."
  states 1 == 1
claim supply : 1 == 1 discharges math.p by exact_rational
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
        "claim supply : 1 == 1 discharges math.p by",
        "claim supply : 1 == 1 discharges math.p assuming math.p by",
    ))
    .assert_code(Code::DependencyCycle);
}

#[test]
fn lake_theorems_are_rechecked_and_trace_their_actual_axioms() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    let project = root.join("formal");
    fs::create_dir_all(&project).unwrap();
    fs::write(
        project.join("lakefile.toml"),
        "name = \"formal\"\n[[lean_lib]]\nname = \"Demo\"\n",
    )
    .unwrap();
    fs::write(
        project.join("Demo.lean"),
        r#"import Std
namespace Demo
theorem valid : (1 : Rat) = 1 := by rfl
theorem wrong : True := trivial
axiom rogue : (1 : Rat) = 1
theorem tainted : (1 : Rat) = 1 := rogue
theorem disproof : ¬ ((1 : Rat) = (0 : Rat)) := by decide +kernel
axiom rogueCounter : ¬ ((1 : Rat) = (0 : Rat))
theorem taintedCounter : ¬ ((1 : Rat) = (0 : Rat)) := rogueCounter
end Demo
"#,
    )
    .unwrap();
    let source = r#"claim supply : 1 == 1 discharges math.p by lean theorem Demo.valid from lake "formal" module Demo
claim impossible : 1 == 0 expect conflict by lean refute theorem Demo.disproof from lake "formal" module Demo
assumption math.p : MathematicalPremise
  states 1 == 1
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
        if info["available"] == true && info["backend"]["lake"].is_string() {
            assert_blocked(
                &cli_check(&root, false)["findings"]["impossible"],
                "backend_unavailable",
            );
        }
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
    let counter = &receipt["body"]["findings"]["impossible"];
    assert_exact_refutation(counter, "Demo.disproof");
    assert_eq!(counter["measures"]["axioms"], "Quot.sound, propext");
    let f = &receipt["body"]["findings"]["use_fact"];
    let proof = &f["assumptions"]["assumptions"]["math.p"]["discharged_by"];
    assert_eq!(proof["theorem"], "Demo.valid", "{receipt}");
    assert_eq!(proof["checker"], "lean", "{receipt}");
    let expected: Vec<_> = receipt["body"]["findings"]["supply"]["measures"]["axioms"]
        .as_str()
        .unwrap()
        .split(", ")
        .filter(|s| !s.is_empty())
        .collect();
    assert_eq!(proof["axioms"], serde_json::json!(expected));
    let trace = command(&root)
        .args(["trace", "receipt/receipt.json", "--obligation", "use_fact"])
        .output()
        .unwrap();
    assert!(
        String::from_utf8_lossy(&trace.stdout)
            .contains("discharged by supply (lean) via Demo.valid")
    );
    let axioms = command(&root)
        .args(["--json", "axioms", "main.plumb", "--obligation", "use_fact"])
        .output()
        .unwrap();
    let axioms: serde_json::Value = serde_json::from_slice(&axioms.stdout).unwrap();
    assert_eq!(axioms["discharged"][0]["id"], "math.p", "{axioms}");
    assert_eq!(axioms["discharged"][0]["discharged_by"], *proof, "{axioms}");
    assert_eq!(axioms["counts"]["open_premises"], 0, "{axioms}");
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
    for theorem in ["wrong", "taintedCounter"] {
        fs::write(
            &path,
            source.replace("Demo.disproof", &format!("Demo.{theorem}")),
        )
        .unwrap();
        assert_blocked(
            &cli_check(&root, false)["findings"]["impossible"],
            "domain_violation",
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
