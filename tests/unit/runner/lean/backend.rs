mod tests {
    use plumb::runner::lean::backend::*;
    use std::env;
    use std::fs;
    use std::path::Path;
    use std::path::PathBuf;

    #[cfg(unix)]
    #[test]
    fn lake_cache_copy_reports_a_failed_cp() {
        let tmp = tempfile::tempdir().unwrap();
        let source = tmp.path().join("source");
        let destination = tmp.path().join("destination");
        fs::create_dir_all(source.join("build")).unwrap();
        fs::create_dir(&destination).unwrap();
        fs::write(destination.join("build"), "file in place of directory").unwrap();
        let error = snapshot_lake_cache(&source, &destination).unwrap_err();
        assert!(error.contains("cp failed for .lake/build"), "{error}");
    }

    #[test]
    fn native_executable_names_use_the_platform_suffix() {
        for name in ["lean", "lake", "elan", "leanexport"] {
            assert_eq!(
                exe_name(name),
                if cfg!(windows) {
                    format!("{name}.exe")
                } else {
                    name.into()
                }
            );
        }
    }

    #[test]
    fn macos_sandbox_scopes_writes_and_denies_network() {
        let tools = Path::new("/private/var/Lean Toolchain");
        let stage = Path::new("/private/tmp/stage");
        let output = Path::new("/private/tmp/stage/build");
        let exe = Path::new("/private/var/Lean Toolchain/bin/lean");
        let args = macos_sandbox_args(tools, stage, Some(output), exe, &[]);
        assert_eq!(
            args,
            [
                "-D",
                "STAGE=/private/tmp/stage",
                "-D",
                "TOOLS=/private/var/Lean Toolchain",
                "-D",
                "OUTPUT=/private/tmp/stage/build",
                "-D",
                "PROGRAM=/private/var/Lean Toolchain/bin/lean",
                "-D",
                "ANCESTOR0=/private",
                "-D",
                "ANCESTOR1=/private/tmp",
                "-D",
                "ANCESTOR2=/private/var",
                "-p",
                args[15].to_str().unwrap(),
                exe.to_str().unwrap(),
            ]
        );
        let profile = args[15].to_str().unwrap();
        assert!(profile.contains("(deny default)"));
        assert!(profile.contains("(deny network*)"));
        for forbidden in [
            "(allow process*)",
            "(allow mach-lookup)",
            "(allow sysctl-read)",
            "(allow file-read*)",
            "(allow file-read-data)",
            "(allow file-read-metadata)",
            "/private/tmp",
            "/Users",
        ] {
            assert!(!profile.contains(forbidden), "{forbidden}");
        }
        assert!(profile.contains("(allow process-fork)"));
        assert!(profile.contains(
            r#"(allow process-exec (subpath (param "TOOLS")) (literal (param "PROGRAM")))"#
        ));
        assert!(profile.contains(r#"(allow sysctl-read (sysctl-name "hw.ncpu"))"#));
        assert!(profile.contains(r#"(allow file-read-data file-read-metadata (literal "/"))"#));
        assert!(profile.contains(r#"(subpath "/private/var/db/dyld")"#));
        for i in 0..3 {
            assert!(profile.contains(&format!(
                r#"(allow file-read-metadata (literal (param "ANCESTOR{i}")))"#
            )));
        }
        assert_eq!(profile.matches("ANCESTOR").count(), 3);
        assert_eq!(
            profile
                .lines()
                .filter(|line| line.contains("file-write"))
                .collect::<Vec<_>>(),
            [r#"(allow file-write* (subpath (param "OUTPUT")) (literal "/dev/null"))"#]
        );
        let read_only = macos_sandbox_args(tools, stage, None, exe, &[]);
        assert_eq!(read_only[5], "OUTPUT=/dev/null");
        let library = PathBuf::from("/private/var/prebuilt/mathlib");
        let args = macos_sandbox_args(tools, stage, None, exe, &[library]);
        assert_eq!(args[8], "-D");
        assert_eq!(args[9], "OLEAN0=/private/var/prebuilt/mathlib");
        assert_eq!(args[11], "ANCESTOR0=/private");
        let profile = args[args.len() - 2].to_str().unwrap();
        assert_eq!(args[args.len() - 3], "-p");
        assert!(profile.contains(r#"(allow file-read* (subpath (param "OLEAN0")))"#));
        assert_eq!(profile.matches("file-write").count(), 1);
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn macos_sandbox_confines_reads_writes_and_network_at_runtime() {
        use std::process::{Command, Stdio};
        const CODESIGN: &str = "/usr/bin/codesign";
        if !Path::new(SANDBOX_EXEC).is_file() || !Path::new(CODESIGN).is_file() {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().canonicalize().unwrap();
        let tools = root.join("tools");
        let stage = root.join("stage");
        let output = stage.join("build");
        fs::create_dir_all(tools.join("bin")).unwrap();
        fs::create_dir_all(&output).unwrap();
        fs::create_dir_all(stage.join("bin")).unwrap();
        // Copied platform binaries are killed outside system paths unless re-signed.
        for (tool, dir) in [
            ("/bin/cat", &tools),
            ("/bin/cp", &tools),
            ("/bin/ls", &tools),
            ("/usr/bin/nc", &tools),
            ("/bin/bash", &stage),
            ("/bin/cat", &stage),
        ] {
            let copy = dir.join("bin").join(Path::new(tool).file_name().unwrap());
            fs::copy(tool, &copy).unwrap();
            let signed = Command::new(CODESIGN)
                .args(["--force", "--sign", "-"])
                .arg(&copy)
                .output()
                .unwrap();
            assert!(signed.status.success(), "{signed:?}");
        }
        fs::write(stage.join("inside"), "inside").unwrap();
        fs::write(root.join("outside"), "outside").unwrap();
        let sandboxed = |exe: &Path, args: &[&Path]| {
            macos_sandbox_command(
                Path::new(SANDBOX_EXEC),
                &tools,
                &stage,
                Some(&output),
                exe,
                &[],
            )
            .args(args)
            .current_dir(&stage)
            .env_clear()
            .stdin(Stdio::null())
            .output()
            .unwrap()
        };
        let run = |exe: &str, args: &[&Path]| sandboxed(&tools.join("bin").join(exe), args);
        let inside = run("cat", &[&stage.join("inside")]);
        assert!(inside.status.success(), "{inside:?}");
        assert_eq!(inside.stdout, b"inside");
        assert!(!run("cat", &[&root.join("outside")]).status.success());
        assert!(!run("ls", &[&root]).status.success());
        assert!(run("ls", &[&stage]).status.success());
        assert!(
            run("cp", &[&stage.join("inside"), &output.join("copy")])
                .status
                .success()
        );
        assert_eq!(fs::read(output.join("copy")).unwrap(), b"inside");
        assert!(
            !run("cp", &[&stage.join("inside"), &root.join("escaped")])
                .status
                .success()
        );
        assert!(!root.join("escaped").exists());
        // The launched program may live in STAGE, but it cannot exec anything else there.
        let staged = |script: &str| {
            sandboxed(
                &stage.join("bin/bash"),
                &[Path::new("-c"), Path::new(script)],
            )
        };
        let started = staged("echo started");
        assert!(started.status.success(), "{started:?}");
        assert!(!staged("exec ./bin/cat inside").status.success());
        assert!(staged("exec ../tools/bin/cat inside").status.success());
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port().to_string();
        let connect = run(
            "nc",
            &[Path::new("-z"), Path::new("127.0.0.1"), Path::new(&port)],
        );
        assert!(!connect.status.success(), "{connect:?}");
        let control = Command::new(tools.join("bin/nc"))
            .args(["-z", "127.0.0.1", &port])
            .output()
            .unwrap();
        assert!(control.status.success(), "{control:?}");
    }

    #[cfg(unix)]
    #[test]
    fn macos_sandbox_resolves_symlinked_profile_paths() {
        use std::os::unix::fs::symlink;
        let tmp = tempfile::tempdir().unwrap();
        let real = tmp.path().canonicalize().unwrap().join("real");
        let alias = tmp.path().join("alias");
        fs::create_dir_all(real.join("stage/build")).unwrap();
        fs::create_dir(real.join("tools")).unwrap();
        symlink(&real, &alias).unwrap();
        let exe = real.join("tools/bin/lean");
        let cmd = macos_sandbox_command(
            Path::new(SANDBOX_EXEC),
            &alias.join("tools"),
            &alias.join("stage"),
            Some(&alias.join("stage/build")),
            &exe,
            &[],
        );
        assert_eq!(
            cmd.get_args().collect::<Vec<_>>(),
            macos_sandbox_args(
                &real.join("tools"),
                &real.join("stage"),
                Some(&real.join("stage/build")),
                &exe,
                &[],
            )
        );
    }

    #[cfg(windows)]
    #[test]
    fn windows_command_keeps_windows_runtime_environment() {
        let stage = tempfile::tempdir().unwrap();
        let bin = stage.path().join("bin");
        let backend = Backend {
            lean: bin.join("lean.exe"),
            lake: None,
            bwrap: None,
            namespace: None,
            sandbox_exec: None,
            version: String::new(),
            mode: "lean_kernel_check".into(),
            identity: String::new(),
        };
        let cmd = backend.command(&backend.lean, stage.path(), true, None);
        assert_eq!(cmd.get_program(), backend.lean.as_os_str());
        let mut vars = cmd.get_envs().collect::<std::collections::BTreeMap<_, _>>();
        let path = vars.remove(std::ffi::OsStr::new("PATH")).unwrap().unwrap();
        assert_eq!(env::split_paths(path).next(), Some(bin));
        for key in ["SystemRoot", "COMSPEC", "TEMP", "TMP", "PATHEXT", "WINDIR"] {
            assert_eq!(
                vars.remove(std::ffi::OsStr::new(key)).flatten(),
                env::var_os(key).as_deref()
            );
        }
        assert!(vars.is_empty(), "{vars:?}");
    }

    #[cfg(not(unix))]
    #[test]
    fn private_cache_is_refused_without_unix_permissions() {
        let root = tempfile::tempdir().unwrap();
        for create in [false, true] {
            assert_eq!(
                private_cache_status(root.path(), create).unwrap_err(),
                "private Lean cache requires a Unix filesystem"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn cache_paths_refuse_relative_traversal_overlap_and_git_repositories() {
        let tmp = tempfile::tempdir().unwrap();
        let home = env::var_os("HOME").map(PathBuf::from);
        let workspace = tmp.path().join("workspace");
        let repo = tmp.path().join("repo");
        fs::create_dir(&workspace).unwrap();
        fs::create_dir(&repo).unwrap();
        fs::write(repo.join(".git"), "gitdir: elsewhere").unwrap();
        let cache = tmp.path().join("cache");
        for (path, error) in [
            (PathBuf::from("cache"), "must be absolute"),
            (
                workspace.join("../cache"),
                "cannot traverse parent directories",
            ),
            (workspace.join("cache"), "overlaps workspace root"),
            (tmp.path().to_owned(), "overlaps workspace root"),
            (repo.join("cache"), "inside a git repository"),
        ] {
            let e = validate_cache_path(&workspace, &path, home.as_deref(), true).unwrap_err();
            assert!(e.contains(error), "{e}");
        }
        validate_cache_path(&workspace, &cache, home.as_deref(), false).unwrap();
        assert!(!cache.exists());
        let created = validate_cache_path(&workspace, &cache, home.as_deref(), true).unwrap();
        assert_eq!(created, cache.canonicalize().unwrap());
    }

    #[cfg(unix)]
    #[test]
    fn cache_allows_home_dotfiles_git_but_rejects_project_repos_and_open_modes() {
        use std::os::unix::fs::PermissionsExt;
        let tmp = tempfile::tempdir().unwrap();
        let fake_home = tmp.path().join("home");
        let workspace = fake_home.join("Projects/demo");
        let default_cache = fake_home.join(".cache/plumb/lean-cache");
        fs::create_dir_all(fake_home.join(".git")).unwrap();
        fs::create_dir_all(&workspace).unwrap();

        // A dotfiles `.git` in $HOME must not disable ~/.cache/plumb/lean-cache.
        let created =
            validate_cache_path(&workspace, &default_cache, Some(&fake_home), true).unwrap();
        assert_eq!(created, default_cache.canonicalize().unwrap());

        // Using $HOME itself (which owns `.git`) or overlapping the workspace is still refused.
        let home_err =
            validate_cache_path(&workspace, &fake_home, Some(&fake_home), false).unwrap_err();
        assert!(
            home_err.contains("overlaps workspace root") || home_err.contains("git repository"),
            "{home_err}"
        );
        let ws_err = validate_cache_path(
            &workspace,
            &workspace.join("cache"),
            Some(&fake_home),
            false,
        )
        .unwrap_err();
        assert!(ws_err.contains("overlaps workspace root"), "{ws_err}");

        // A nested git repo under $HOME must still be refused.
        let repo = fake_home.join("other-repo");
        fs::create_dir_all(repo.join(".git")).unwrap();
        let repo_err =
            validate_cache_path(&workspace, &repo.join("cache"), Some(&fake_home), false)
                .unwrap_err();
        assert!(repo_err.contains("git repository"), "{repo_err}");

        // A pre-created 0755 directory must be refused with an explicit permissions reason.
        let open_cache = fake_home.join("open-cache");
        fs::create_dir_all(&open_cache).unwrap();
        fs::set_permissions(&open_cache, fs::Permissions::from_mode(0o755)).unwrap();
        let mode_err =
            validate_cache_path(&workspace, &open_cache, Some(&fake_home), false).unwrap_err();
        assert!(
            mode_err.contains("0755") && mode_err.contains("0700"),
            "{mode_err}"
        );
    }
}
