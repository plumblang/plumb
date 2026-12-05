#[cfg(target_os = "linux")]
mod tests {
    use plumb::domain::RefusalReason;
    use plumb::evaluate::lean::LeanFailure;
    use plumb::runner::lean::Project;
    use plumb::runner::lean::backend::Backend;
    use plumb::runner::lean::olean_cache::*;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::path::Path;

    #[test]
    fn import_inspection_is_lazy_and_tool_failures_are_unavailable() {
        let stage = tempfile::tempdir().unwrap();
        let dir = stage.path();
        let lean = dir.join("lean");
        fs::write(&lean, concat!(
            "#!/bin/sh\n",
            "if [ \"$1\" = --deps ]; then\n",
            "  case \"$#:$3\" in\n",
            "    3:*/Demo.lean) echo '{\"imports\":[{\"result\":{\"imports\":[{\"module\":\"Helper\"}]}}]}' ;;\n",
            "    3:*/Helper.lean) echo '{\"imports\":[{\"result\":{\"imports\":[]}}]}' ;;\n",
            "    *) echo 'unsupported option --deps-json' >&2; exit 1 ;;\n",
            "  esac\n",
            "else touch \"$2\"; fi\n",
        )).unwrap();
        fs::set_permissions(&lean, fs::Permissions::from_mode(0o700)).unwrap();
        let backend = Backend {
            lean,
            lake: None,
            bwrap: None,
            namespace: None,
            sandbox_exec: None,
            identity: String::new(),
            version: String::new(),
            mode: String::new(),
        };
        let project = Project {
            relative: "project",
            root: None,
            module: "Demo".into(),
            theorem: String::new(),
            files: ["Demo.lean", "Helper.lean", "Unused.lean"]
                .into_iter()
                .map(|path| (path.into(), b"".as_slice()))
                .collect(),
        };
        let build = compile_project(&backend, dir, &project, &[]).unwrap();
        assert!(build.join("Helper.olean").is_file());
        assert!(build.join("Demo.olean").is_file());
        assert!(!build.join("Unused.olean").exists());
        assert!(matches!(
            source_imports(&backend, dir, "Unused.lean"),
            Err(LeanFailure::Blocked(RefusalReason::BackendUnavailable, _))
        ));
    }

    #[test]
    fn empty_library_directories_do_not_leave_gaps_in_warm_builds() {
        let dir = tempfile::tempdir().unwrap();
        let empty = dir.path().join("empty");
        let lib = dir.path().join("lib");
        fs::create_dir(&empty).unwrap();
        fs::create_dir(&lib).unwrap();
        fs::write(lib.join("Demo.olean"), b"synthetic cache bytes").unwrap();
        let entry = Path::new("builds/key");
        save_build(dir.path(), entry, &[empty, lib], Some("dep")).unwrap();
        let result = warm_build(dir.path(), entry, "Demo").unwrap();
        assert_eq!(result.libraries, [dir.path().join("builds/key/0")]);
        assert_eq!(result.lake_packages.as_deref(), Some("dep"));
    }
}
