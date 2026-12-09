mod backend;
mod olean_cache;

#[cfg_attr(not(unix), allow(unused_imports))]
mod tests {
    use plumb::check;
    use plumb::domain::RefusalReason;
    use plumb::runner::lean::*;
    use plumb::syntax::span::SourceFile;
    use std::collections::BTreeMap;
    use std::env;
    use std::fs;
    use std::path::Path;
    use std::process::Command;
    use std::time::Duration;
    use tempfile::tempdir;

    #[test]
    fn lake_package_provenance_tolerates_new_fields_and_partial_entries() {
        let mut metadata = BTreeMap::new();
        record_lake_packages(
            &mut metadata,
            br#"{"packages":[{"name":"physlib","rev":"xyz","extra":true},
                {"name":"mathlib","rev":"abc"},{"name":"path_dep"},{"rev":"unnamed"},null]}"#,
        );
        assert_eq!(
            metadata["lake_packages"],
            "mathlib@abc, path_dep, physlib@xyz"
        );
        for malformed in [
            b"{".as_slice(),
            br#"{"packages":{}}"#,
            br#"{"packages":[],"packages":[{"name":"duplicate"}]}"#,
        ] {
            let mut metadata = BTreeMap::new();
            record_lake_packages(&mut metadata, malformed);
            assert!(metadata.is_empty());
        }
    }

    #[test]
    fn diagnostic_excerpt_removes_windows_style_private_paths() {
        let stage = Path::new(r"C:\Users\physicist\AppData\Local\Temp\.tmpStage");
        let other = env::temp_dir()
            .join(".tmpOther/Verify.lean")
            .to_string_lossy()
            .replace('/', "\\");
        let raw = format!(
            "trace: build\n\\\\?\\{}\\Solution.lean:3:2: error: type mismatch\n  in {other}",
            stage.display(),
        );
        assert_eq!(
            diagnostic_excerpt(raw.as_bytes(), Some(stage)),
            "Solution.lean:3:2: error: type mismatch in Verify.lean"
        );
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn a_seatbelt_that_cannot_start_is_unavailable_not_a_rejection() {
        use plumb::evaluate::lean::LeanFailure;
        let proof = ["/bin/sh", "-c", "echo 'error: bad proof'; exit 1"];
        let blocked = |args: &[&str]| {
            let mut cmd = Command::new(backend::SANDBOX_EXEC);
            cmd.args(args);
            match run(&mut cmd).unwrap_err() {
                LeanFailure::Blocked(reason, detail) => (reason, detail),
                other => panic!("{other:?}"),
            }
        };
        let (reason, detail) = blocked(&[&["-p", "(version 1)(bogus)"], &proof[..]].concat());
        assert_eq!(reason, RefusalReason::BackendUnavailable);
        assert_eq!(
            detail,
            "the macOS Seatbelt sandbox could not start Lean (sandbox-exec: unbound variable: bogus at <input string>, line 1, column 13), and Plumb does not check Lean proofs outside it on macOS."
        );
        let enclosing = [
            "-p",
            "(version 1)(deny default)(allow process*)(allow file-read*)",
            backend::SANDBOX_EXEC,
            "-p",
            "(version 1)(allow default)",
        ];
        let (reason, detail) = blocked(&[&enclosing[..], &proof[..]].concat());
        assert_eq!(reason, RefusalReason::BackendUnavailable);
        assert_eq!(
            detail,
            "the macOS Seatbelt sandbox could not start Lean (sandbox-exec: sandbox_apply: Operation not permitted), and Plumb does not check Lean proofs outside it on macOS. If Plumb itself runs inside another sandbox, run it outside that sandbox."
        );
        let (reason, detail) =
            blocked(&[&["-p", "(version 1)(allow default)"], &proof[..]].concat());
        assert_eq!(reason, RefusalReason::DomainViolation);
        assert!(detail.ends_with("error: bad proof"), "{detail}");
    }

    #[cfg(unix)]
    #[test]
    fn verifier_failures_reach_the_claim_with_distinct_verdicts() {
        use plumb::domain::{
            Disposition, ExecutionState, Outcome, PremiseAdmissibility, UnresolvedReason,
        };
        let source = SourceFile::new(
            "timeouts.plumb",
            "claim weight : 1 == 1 by lean \"proof.lean\"",
        );
        let prepared = check::prepare(
            &[source],
            &BTreeMap::new(),
            &check::MemoryStore::default(),
            None,
        )
        .unwrap();
        let finding = |error| {
            let evidence = BTreeMap::from([("weight".to_string(), Err(error))]);
            check::check_with_lean_evidence(&prepared, &evidence, None)
                .findings
                .remove("weight")
                .unwrap()
        };

        let mut sleeper = Command::new("/bin/sleep");
        sleeper.arg("60");
        let timed_out = finding(run_with_timeout(&mut sleeper, Duration::ZERO, &[]).unwrap_err());
        assert_eq!(timed_out.execution, ExecutionState::Completed);
        assert_eq!(
            timed_out.premise_admissibility,
            PremiseAdmissibility::Unchecked
        );
        assert!(timed_out.measures.is_empty());
        assert!(matches!(
            timed_out.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::Timeout,
                    ..
                }
            }
        ));

        let stage = tempdir().unwrap();
        let mut failing = Command::new("/bin/sh");
        failing.current_dir(stage.path()).args([
            "-c",
            "echo Building Solution; echo \"trace: lean $PWD/Solution.lean\"; \
             echo \"$PWD/Solution.lean:3:2: error: type mismatch\"; \
             echo \"  in $(dirname \"$PWD\")/.tmpOther/Verify.lean\" >&2; exit 1",
        ]);
        let rejected = finding(run(&mut failing).unwrap_err());
        let Disposition::Blocked { reason, detail, .. } = &rejected.disposition else {
            panic!("{rejected:?}");
        };
        assert_eq!(*reason, RefusalReason::DomainViolation);
        assert_eq!(
            detail,
            "Lean rejected the proof, statement, or axiom policy: \
             Solution.lean:3:2: error: type mismatch in Verify.lean"
        );

        let mut quiet = Command::new("/bin/sh");
        quiet.args(["-c", "printf 'x%.0s' $(seq 600); exit 1"]);
        let capped = finding(run(&mut quiet).unwrap_err());
        let Disposition::Blocked { detail, .. } = &capped.disposition else {
            panic!("{capped:?}");
        };
        let excerpt = detail
            .strip_prefix("Lean rejected the proof, statement, or axiom policy: ")
            .unwrap();
        assert_eq!(excerpt, format!("{}…", "x".repeat(MAX_EXCERPT_CHARS)));

        let missing = tempdir().unwrap();
        let mut exit_failure = Command::new("/bin/sh");
        exit_failure.args(["-c", "exit 1"]);
        for (mut cmd, expected) in [
            (exit_failure, RefusalReason::DomainViolation),
            (
                Command::new(missing.path().join("absent")),
                RefusalReason::BackendUnavailable,
            ),
        ] {
            let blocked = finding(run(&mut cmd).unwrap_err());
            assert_eq!(blocked.execution, ExecutionState::NotRun);
            assert!(
                matches!(blocked.disposition, Disposition::Blocked { reason, .. } if reason == expected)
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn diagnostic_excerpt_strips_canonical_prefix_before_symlink_suffix() {
        let root = tempdir().unwrap();
        let canonical_dir = root.path().join("private/stage");
        fs::create_dir_all(&canonical_dir).unwrap();
        let link_dir = root.path().join("stage");
        std::os::unix::fs::symlink(&canonical_dir, &link_dir).unwrap();
        let canonical = canonical_dir.canonicalize().unwrap();
        let raw = format!(
            "{}/Solution.lean:3:2: error: type mismatch in {}/Verify.lean\n",
            canonical.display(),
            link_dir.display()
        );
        assert_eq!(
            diagnostic_excerpt(raw.as_bytes(), Some(&link_dir)),
            "Solution.lean:3:2: error: type mismatch in Verify.lean"
        );
    }
}
