mod tests {
    use crate::support::fixtures::std_artifacts;
    use plumb::domain::ArtifactStore;
    use plumb::domain::json::StrictJsonError;
    use plumb::evidence::sha256_hex;
    use plumb::loader::*;
    use plumb::stdlib::EMBEDDED_STD;
    use plumb::stdlib::EMBEDDED_STD_LOCK;
    use plumb::stdlib::STD_FILE_ID_BASE as STD_FILE_ID;
    use plumb::syntax::span::FileId;
    use std::fmt::Debug;
    use std::fs;
    use std::io;
    use std::path::Path;
    use std::path::PathBuf;
    use std::sync::Arc;
    use tempfile::TempDir;

    const CORE: &[u8] = concat!(
        "-- import ignored\r\n",
        include_str!("../../std/core.plumb")
    )
    .as_bytes();
    const DATA: &[u8] = b"\x00\xff\x0a\x0d";
    const TABLE: &[u8] = br#"{"schema_version":"plumb.table/v1","id":"example","axis_manifest_sha256":"","columns":[],"rows":[]}"#;

    fn write(root: &Path, relative: &str, bytes: &[u8]) -> PathBuf {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, bytes).unwrap();
        path
    }

    #[test]
    fn unused_lean_module_still_requires_its_sidecar_pin() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        write(
            root,
            "core.plumb",
            b"-- artifact-like words and lean in a comment\n",
        );
        write(
            root,
            "proofs.plumb",
            b"claim identity: 1 == 1 by lean \"proof.cert\"\n",
        );
        write(root, "proof.cert", b"-- exact sidecar bytes\n");
        let mut lock = generate_lockfile(root).unwrap();
        write_lock(root, &lock);
        load_and_verify_lockfile(root, STD_LOCK).unwrap();

        lock.modules
            .get_mut("std.proofs")
            .unwrap()
            .artifacts
            .clear();
        lock.artifacts.remove("proof.cert").unwrap();
        write_lock(root, &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root, STD_LOCK)),
            LoaderError::UnpinnedArtifact { module, artifact }
                if module == "std.proofs" && artifact == "proof.cert"
        ));
    }

    #[test]
    fn embedded_lock_pins_every_module_and_artifact() {
        verify_embedded_std_lock().unwrap();
    }

    #[test]
    fn verification_records_every_std_scope() {
        let facts = verify_embedded_std_once().unwrap();
        assert!(facts.scopes.contains("std.cosmology.expansion"));
        let scopes: std::collections::BTreeSet<_> = plumb::runner::doc::list_std_scopes()
            .into_iter()
            .map(|entry| entry.scope)
            .collect();
        assert_eq!(facts.scopes, scopes);
    }

    #[cfg(unix)]
    #[test]
    fn an_uncached_run_verifies_the_std_a_seal_admitted() {
        let tmp = tempfile::tempdir().unwrap();
        let cache = tmp.path().join("cache");
        let workspace = tmp.path().join("ws");
        let entry = write(
            &workspace,
            "one.plumb",
            b"claim one: 1 == 1\n  by exact_rational\n",
        );
        let sealed = std::process::Command::new(env!("CARGO_BIN_EXE_plumb"))
            .args(["check", entry.to_str().unwrap()])
            .env("PLUMB_CACHE_DIR", &cache)
            .output()
            .unwrap();
        assert!(sealed.status.success(), "{sealed:?}");
        // A fresh process, so no other test has verified or trusted the bundle in it.
        let probe = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "loader::tests::sealed_then_uncached_probe",
                "--ignored",
            ])
            .env("PLUMB_CACHE_DIR", &cache)
            .env("PLUMB_SEALED_STD_PROBE", &entry)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&probe.stdout);
        assert!(
            probe.status.success() && stdout.contains("1 passed"),
            "{probe:?}"
        );
    }

    #[test]
    #[ignore = "run in its own process by an_uncached_run_verifies_the_std_a_seal_admitted"]
    fn sealed_then_uncached_probe() {
        use plumb::runner::{RunOptions, modules::CheckCache, run_check_in};
        let entry = PathBuf::from(std::env::var_os("PLUMB_SEALED_STD_PROBE").unwrap());
        let run = |cache| {
            let options = RunOptions {
                cache,
                ..RunOptions::default()
            };
            run_check_in(&entry, options, &mut CheckCache::default()).unwrap();
        };
        run(true);
        assert!(!embedded_std_verified());
        run(false);
        assert!(embedded_std_verified());
    }

    fn embedded_std_copy() -> (TempDir, PathBuf) {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().join("std");
        for &(_, path, text) in EMBEDDED_STD {
            write(dir.path(), path, text.as_bytes());
        }
        for (path, bytes) in std_artifacts() {
            write(&root, &path, &bytes);
        }
        write(&root, STD_LOCK, EMBEDDED_STD_LOCK.as_bytes());
        (dir, root)
    }

    fn json_artifact() -> (String, Vec<u8>) {
        std_artifacts()
            .into_iter()
            .find(|(path, _)| path.ends_with(".table.json"))
            .unwrap()
    }

    #[test]
    fn discovery_checks_the_embedded_axis_index_against_the_pinned_manifests() {
        let (_dir, root) = embedded_std_copy();
        let embedded = discovery::read(None, None, false).unwrap();
        let local = discovery::read(None, Some(&root), false).unwrap();
        assert!(!embedded.axes.is_empty());
        assert_eq!(embedded.axes, local.axes);

        let mut lock: Lockfile = serde_json::from_str(EMBEDDED_STD_LOCK).unwrap();
        let pin = lock
            .artifacts
            .values_mut()
            .find(|a| a.axis_roles.is_some())
            .unwrap();
        pin.axis_roles = Some(vec!["different.role".into()]);
        write(&root, STD_LOCK, &serde_json::to_vec(&lock).unwrap());
        assert!(matches!(
            discovery::read(None, Some(&root), false),
            Err(LoaderError::InvalidDataArtifact { detail, .. }) if detail.contains("role index")
        ));
        assert!(check_lockfile_up_to_date(&root, STD_LOCK, Some("std")).is_err());
    }

    #[test]
    fn repeated_std_loads_share_the_cached_embedded_bundle() {
        let embedded = embedded_std().unwrap();
        let workspace = tempfile::tempdir().unwrap();
        let entry = write(workspace.path(), "main.plumb", b"import std.core\n");
        let first = load_program(&entry, None, None).unwrap();
        let second = load_program(&entry, None, None).unwrap();
        assert_eq!(
            first.std_lock_sha256,
            sha256_hex(EMBEDDED_STD_LOCK.as_bytes())
        );
        assert_eq!(first.std_lock_sha256, second.std_lock_sha256);
        assert_eq!(first.inputs_sha256, second.inputs_sha256);
        assert_eq!(first.store.path_pins(), second.store.path_pins());

        let (_dir, root) = embedded_std_copy();
        let mut disk = load_and_verify_lockfile(&root, STD_LOCK).unwrap();
        assert_eq!(disk.lock_sha256, first.std_lock_sha256);
        assert_eq!(disk.store.path_pins(), embedded.store.path_pins());
        let (mut a, mut b) = (first.parses.clone(), second.parses.clone());
        let mut cached = embedded.parses.clone();
        for (name, source) in &embedded.modules {
            let parsed = cached.get(source);
            assert!(Arc::ptr_eq(&parsed, &a.get(source)), "{name}");
            assert!(Arc::ptr_eq(&parsed, &b.get(source)), "{name}");
            assert!(Arc::ptr_eq(&parsed, &disk.parses.get(&disk.modules[name])));
        }
        // `std.core` needs no data artifacts, so lazy loading keeps blobs empty until used.
        assert!(
            first
                .store
                .path_pins()
                .values()
                .filter(|s| !s.is_empty())
                .all(|s| first.store.shared_bytes(s).is_none())
        );

        // Loading a module with std data artifacts shares the exact verified `Arc<[u8]>` blobs
        // across repeated loads and on-disk std verification.
        let bao_entry = write(
            workspace.path(),
            "bao.plumb",
            b"import std.cosmology.lss.desi_dr2_bao\n",
        );
        let bao_first = load_program(&bao_entry, None, None).unwrap();
        let bao_second = load_program(&bao_entry, None, None).unwrap();
        let disk_after = load_and_verify_lockfile(&root, STD_LOCK).unwrap();
        let desi_sha = embedded
            .store
            .sha256_for_path("std::data/desi_dr2_bao.table.json")
            .unwrap();
        let blob = bao_first.store.shared_bytes(desi_sha).unwrap();
        assert!(bao_first.store.digest_verified(desi_sha));
        for store in [&bao_second.store, &disk_after.store] {
            assert!(Arc::ptr_eq(blob, store.shared_bytes(desi_sha).unwrap()));
            assert!(store.digest_verified(desi_sha));
        }
    }

    #[test]
    fn tampered_on_disk_std_is_never_masked_by_the_embedded_cache() {
        embedded_std().unwrap();
        let (_dir, root) = embedded_std_copy();
        let load = || refusal(load_and_verify_lockfile(&root, STD_LOCK));

        write(&root, STD_LOCK, &EMBEDDED_STD_LOCK.as_bytes()[1..]);
        assert!(matches!(load(), LoaderError::StrictJson(_)));
        let mut lock: Lockfile = serde_json::from_str(EMBEDDED_STD_LOCK).unwrap();
        lock.modules.get_mut("std.core").unwrap().sha256 = sha256_hex(b"");
        write(&root, STD_LOCK, &serde_json::to_vec(&lock).unwrap());
        assert!(matches!(
            load(),
            LoaderError::ModuleHashMismatch { path, .. } if path.ends_with("core.plumb")
        ));
        let (artifact, bytes) = json_artifact();
        let artifact = artifact.as_str();
        let bytes = bytes.as_slice();
        let mut lock: Lockfile = serde_json::from_str(EMBEDDED_STD_LOCK).unwrap();
        lock.artifacts.get_mut(artifact).unwrap().sha256 = sha256_hex(b"");
        write(&root, STD_LOCK, &serde_json::to_vec(&lock).unwrap());
        assert!(matches!(
            load(),
            LoaderError::ArtifactHashMismatch { path, .. } if path.ends_with(artifact)
        ));
        write(&root, STD_LOCK, EMBEDDED_STD_LOCK.as_bytes());

        let core = root.join("core.plumb");
        let core_text = fs::read(&core).unwrap();
        fs::write(&core, [&core_text[..], b"\n"].concat()).unwrap();
        assert!(matches!(
            load(),
            LoaderError::ModuleHashMismatch { path, .. } if path.ends_with("core.plumb")
        ));
        fs::write(&core, &core_text).unwrap();

        write(&root, artifact, &[bytes, b" "].concat());
        assert!(matches!(
            load(),
            LoaderError::ArtifactHashMismatch { path, .. } if path.ends_with(artifact)
        ));
        write(&root, artifact, &bytes[1..]);
        assert!(matches!(
            load(),
            LoaderError::InvalidDataArtifact { path, .. } if path.ends_with(artifact)
        ));
        write(&root, artifact, bytes);

        let stray = write(&root, "astronomy/stray.plumb", b"");
        let expected = stray.canonicalize().unwrap();
        assert!(matches!(load(), LoaderError::UnpinnedModule(path) if path == expected));
        fs::remove_file(stray).unwrap();
        load_and_verify_lockfile(&root, STD_LOCK).unwrap();
    }

    fn write_lock(root: &Path, lock: &Lockfile) -> Vec<u8> {
        let mut bytes = serde_json::to_vec_pretty(lock).unwrap();
        bytes.extend_from_slice(b"\r\n");
        write(root, "lock.json", &bytes);
        bytes
    }

    fn library() -> (TempDir, Lockfile) {
        let dir = tempfile::tempdir().unwrap();
        write(dir.path(), "core.plumb", CORE);
        write(
            dir.path(),
            "astronomy/ladder/parallax.plumb",
            b"-- import comment.ignored\nimport std.core -- a real import\n",
        );
        write(dir.path(), "data/raw.bin", DATA);
        let mut lock = generate_lockfile(dir.path()).unwrap();
        lock.modules.get_mut("std.core").unwrap().artifacts = vec!["observations".into()];
        lock.artifacts.insert(
            "observations".into(),
            LockedArtifact {
                axis_roles: None,
                path: "data/raw.bin".into(),
                sha256: sha256_hex(DATA),
                byte_length: DATA.len() as u64,
            },
        );
        (dir, lock)
    }

    fn refusal<T: Debug>(result: Result<T, LoaderError>) -> LoaderError {
        let error = result.unwrap_err();
        assert_eq!(error.exit_code(), 2, "{error}");
        error
    }

    const LAKE_MANIFEST: &[u8] = br#"{"version":"1.3.0","packages":[]}"#;
    const LEAN_TOOLCHAIN: &[u8] = b"leanprover/lean4:v4.36.0\n";

    fn lake_project() -> TempDir {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        write(root, "main.plumb", b"claim identity : 1 == 1 by lean theorem Demo.identity from lake \"formal\" module Demo\n");
        write(root, "formal/lakefile.toml", b"name = \"formal\"");
        write(
            root,
            "formal/Demo.lean",
            b"theorem Demo.identity : True := trivial",
        );
        write(root, "formal/lake-manifest.json", LAKE_MANIFEST);
        write(root, "formal/lean-toolchain", LEAN_TOOLCHAIN);
        dir
    }

    #[test]
    fn lake_lock_pins_sources_and_metadata_only() {
        let dir = lake_project();
        for file in [
            "formal/.git/hooks/Demo.lean",
            "formal/.lake/build/lib/lean/Demo.olean",
            "formal/.lake/packages/dep/Dep.lean",
            "formal/.lake/packages/dep/lake-manifest.json",
            "formal/sub/.lake/Build.lean",
            "formal/sub/Demo.olean",
            "formal/sub/Demo.ilean",
            "formal/sub/Demo.trace",
            "formal/sub/Demo.c",
            "formal/sub/Demo.o",
            "formal/sub/Demo.hash",
        ] {
            write(dir.path(), file, b"ignored");
        }
        let lock = write_lockfile_atomic(dir.path(), WORKSPACE_LOCK, None).unwrap();
        assert_eq!(
            lock.artifacts
                .keys()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            [
                "formal/Demo.lean",
                "formal/lake-manifest.json",
                "formal/lakefile.toml",
                "formal/lean-toolchain"
            ],
        );
        check_lockfile_up_to_date(dir.path(), WORKSPACE_LOCK, None).unwrap();
        for (file, before, after) in [
            (
                "formal/lake-manifest.json",
                LAKE_MANIFEST,
                br#"{"version":"1.3.1","packages":[]}"#.as_slice(),
            ),
            (
                "formal/lean-toolchain",
                LEAN_TOOLCHAIN,
                b"leanprover/lean4:v4.33.1\n".as_slice(),
            ),
        ] {
            let path = write(dir.path(), file, after).canonicalize().unwrap();
            assert!(matches!(
                refusal(check_lockfile_up_to_date(dir.path(), WORKSPACE_LOCK, None)),
                LoaderError::ArtifactHashMismatch { path: p, .. } if p == path
            ));
            write(dir.path(), file, before);
        }
    }

    #[test]
    fn lake_lock_refuses_invalid_metadata() {
        let dir = lake_project();
        for manifest in [
            r#"{"version":"1.3.0","version":"1.3.1","packages":[]}"#,
            r#"{"version":"1.3.0","packages":null}"#,
            r#"{"version":"1.3.0","packagesDir":"/external","packages":[]}"#,
            r#"{"version":"1.3.0","packages":[{"name":"dep"},{"name":"dep"}]}"#,
            r#"{"version":"1.3.0","packages":[{"name":"dep","dir":"../external"}]}"#,
            r#"{"version":"1.3.0","packages":[{"name":"dep","dir":".git/dep"}]}"#,
            r#"{"version":"1.3.0","packages":[{"name":"dep","dir":"C:\\external"}]}"#,
            r#"{"version":"1.3.0","packages":[{"name":"dep","packagesDir":"nul\u0000byte"}]}"#,
        ] {
            write(dir.path(), "formal/lake-manifest.json", manifest.as_bytes());
            assert!(
                matches!(
                    refusal(write_lockfile_atomic(dir.path(), WORKSPACE_LOCK, None)),
                    LoaderError::InvalidDataArtifact { .. }
                ),
                "{manifest}"
            );
        }
        write(
            dir.path(),
            "formal/lake-manifest.json",
            br#"{"version":"1.3.0","future":true,"packages":[{"name":"dep","future":{}}]}"#,
        );
        write_lockfile_atomic(dir.path(), WORKSPACE_LOCK, None).unwrap();
        for toolchain in [
            b"".as_slice(),
            b"\xff",
            b"../toolchain",
            b"v4.36.0\nv4.33.1",
            b"v4.36.0\0",
        ] {
            write(dir.path(), "formal/lean-toolchain", toolchain);
            assert!(matches!(
                refusal(write_lockfile_atomic(dir.path(), WORKSPACE_LOCK, None)),
                LoaderError::InvalidDataArtifact { .. }
            ));
        }
    }

    #[cfg(unix)]
    #[test]
    fn lake_manifest_refuses_symlinked_package_directory() {
        let dir = lake_project();
        let formal = dir.path().join("formal");
        fs::create_dir(formal.join(".lake")).unwrap();
        std::os::unix::fs::symlink(dir.path(), formal.join(".lake/packages")).unwrap();
        write(
            &formal,
            "lake-manifest.json",
            br#"{"version":"1.3.0","packagesDir":".lake/packages"}"#,
        );
        assert!(matches!(
            refusal(write_lockfile_atomic(dir.path(), WORKSPACE_LOCK, None)),
            LoaderError::InvalidDataArtifact { detail, .. } if detail.contains("symlink")
        ));
    }

    #[test]
    fn verifies_exact_lock_source_and_artifact_bytes() {
        let (root, lock) = library();
        let lock_bytes = write_lock(root.path(), &lock);
        let verified = load_and_verify_lockfile(root.path(), "lock.json").unwrap();

        assert_eq!(verified.lockfile, lock);
        assert_eq!(verified.lock_sha256, sha256_hex(&lock_bytes));
        let core = &verified.modules["std.core"];
        assert_eq!(core.text.as_bytes(), CORE);
        assert_eq!(core.id, FileId(STD_FILE_ID + 1));
        assert_eq!(lock.modules["std.core"].sha256, sha256_hex(CORE));
        assert_eq!(lock.modules["std.core"].byte_length, CORE.len() as u64);
        let parallax = &lock.modules["std.astronomy.ladder.parallax"];
        assert_eq!(parallax.path, "astronomy/ladder/parallax.plumb");
        assert_eq!(parallax.imports, ["std.core"]);
        assert_eq!(parallax.revision, 1);
        assert_eq!(parallax.supersedes, None);
        assert_eq!(verified.store.bytes(&sha256_hex(DATA)), Some(DATA));
    }

    #[test]
    fn refuses_module_and_artifact_bytes_or_lengths_that_disagree_with_pins() {
        let (root, mut lock) = library();
        write_lock(root.path(), &lock);
        let mut changed_core = CORE.to_vec();
        changed_core[3] = b'I';
        write(root.path(), "core.plumb", &changed_core);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::ModuleHashMismatch { .. }
        ));

        write(root.path(), "core.plumb", CORE);
        write(root.path(), "data/raw.bin", b"\xff\x00\x0a\x0d");
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::ArtifactHashMismatch { .. }
        ));

        write(root.path(), "data/raw.bin", DATA);
        lock.modules.get_mut("std.core").unwrap().byte_length -= 1;
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::ModuleHashMismatch { .. }
        ));
        lock.modules.get_mut("std.core").unwrap().byte_length += 1;
        lock.artifacts.get_mut("observations").unwrap().byte_length += 1;
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::ArtifactHashMismatch { .. }
        ));
    }

    #[test]
    fn refuses_unpinned_sources_and_artifact_references() {
        let (root, mut lock) = library();
        write_lock(root.path(), &lock);
        let stray = write(root.path(), "astronomy/stray.plumb", b"");
        let expected = stray.canonicalize().unwrap();
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::UnpinnedModule(path) if path == expected
        ));

        fs::remove_file(stray).unwrap();
        lock.artifacts.clear();
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::UnpinnedArtifact { module, artifact }
                if module == "std.core" && artifact == "observations"
        ));
    }

    #[test]
    fn refuses_duplicate_and_unknown_keys_at_any_lockfile_level() {
        let (root, lock) = library();
        let json = serde_json::to_string(&lock).unwrap();
        let duplicate = json.replacen("\"revision\":1", "\"revision\":1,\"revision\":1", 1);
        write(root.path(), "lock.json", duplicate.as_bytes());
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::StrictJson(StrictJsonError::DuplicateKey { key, .. })
                if key == "revision"
        ));

        for unknown in [
            format!("{{\"unknown\":1,{}", &json[1..]),
            json.replacen("\"revision\":1", "\"revision\":1,\"unknown\":1", 1),
            json.replace("\"data/raw.bin\",", "\"data/raw.bin\",\"unknown\":1,"),
        ] {
            write(root.path(), "lock.json", unknown.as_bytes());
            assert!(matches!(
                refusal(load_and_verify_lockfile(root.path(), "lock.json")),
                LoaderError::StrictJson(StrictJsonError::Syntax { source, .. })
                    if source.to_string().contains("unknown field")
            ));
        }
    }

    #[test]
    fn refuses_unsupported_schema_missing_files_and_invalid_utf8() {
        let (root, mut lock) = library();
        lock.schema_version = "plumb.lock/v99".into();
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::SchemaVersion(_)
        ));

        lock.schema_version = LOCK_SCHEMA.into();
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "missing.json")),
            LoaderError::Io { source, .. } if source.kind() == io::ErrorKind::NotFound
        ));
        fs::remove_file(root.path().join("core.plumb")).unwrap();
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::Io { source, .. } if source.kind() == io::ErrorKind::NotFound
        ));

        write(root.path(), "core.plumb", b"\xff");
        let pin = lock.modules.get_mut("std.core").unwrap();
        pin.sha256 = sha256_hex(b"\xff");
        pin.byte_length = 1;
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::InvalidUtf8 { .. }
        ));
    }

    #[test]
    fn refuses_lock_module_and_artifact_path_traversal() {
        let (root, mut lock) = library();
        for path in [
            "../escape.plumb",
            "astronomy/../core.plumb",
            "/escape.plumb",
            r"C:\escape.plumb",
        ] {
            assert!(matches!(
                refusal(load_and_verify_lockfile(root.path(), path)),
                LoaderError::InvalidPath(_)
            ));
            lock.modules.get_mut("std.core").unwrap().path = path.into();
            write_lock(root.path(), &lock);
            assert!(matches!(
                refusal(load_and_verify_lockfile(root.path(), "lock.json")),
                LoaderError::InvalidPath(_)
            ));
        }
        lock.modules.get_mut("std.core").unwrap().path = "core.plumb".into();
        lock.artifacts.get_mut("observations").unwrap().path = "../escape.bin".into();
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::InvalidPath(_)
        ));
    }

    #[cfg(unix)]
    #[test]
    fn refuses_symlink_escape_even_when_the_target_bytes_match() {
        use std::os::unix::fs::symlink;

        let (root, lock) = library();
        write_lock(root.path(), &lock);
        let outside = tempfile::tempdir().unwrap();
        let outside_source = write(outside.path(), "core.plumb", CORE);
        let source = root.path().join("core.plumb");
        fs::remove_file(&source).unwrap();
        symlink(outside_source, source).unwrap();
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::InvalidPath(_)
        ));
    }

    #[test]
    fn module_names_map_to_one_file_and_reject_invalid_paths() {
        assert_eq!(
            module_path_to_rel_file("std.astronomy.ladder.parallax", Some("std")).unwrap(),
            Path::new("astronomy/ladder").join("parallax.plumb")
        );
        assert_eq!(
            module_path_to_rel_file("std.core", Some("std")).unwrap(),
            Path::new("core.plumb")
        );
        assert_eq!(
            module_path_to_rel_file("policy.grid_2", None).unwrap(),
            Path::new("policy").join("grid_2.plumb")
        );
        for invalid in [
            "", ".", "x..y", "x.y.", "x/y", r"x\y", "x.2y", "x-y", "import.x",
        ] {
            assert!(matches!(
                refusal(module_path_to_rel_file(invalid, None)),
                LoaderError::InvalidPath(_)
            ));
        }
        assert!(matches!(
            refusal(module_path_to_rel_file("std", Some("std"))),
            LoaderError::InvalidPath(_)
        ));
        let root = tempfile::tempdir().unwrap();
        write(root.path(), "a.b.plumb", b"");
        assert!(matches!(
            refusal(generate_lockfile(root.path())),
            LoaderError::InvalidPath(_)
        ));
    }

    #[test]
    fn loads_recursive_imports_with_stable_ids_and_retains_cycles() {
        let (std_root, mut lock) = library();
        write(std_root.path(), "a_unused.plumb", b"");
        lock.modules.insert(
            "std.a_unused".into(),
            generate_lockfile(std_root.path())
                .unwrap()
                .modules
                .remove("std.a_unused")
                .unwrap(),
        );
        // Dependency discovery follows source imports, including with absent lockfile metadata.
        lock.modules
            .get_mut("std.astronomy.ladder.parallax")
            .unwrap()
            .imports
            .clear();
        let lock_bytes = write_lock(std_root.path(), &lock);

        let workspace = tempfile::tempdir().unwrap();
        let entry = write(
            workspace.path(),
            "app/main.plumb",
            b"import z.branch\nimport std.astronomy.ladder.parallax\n",
        );
        write(workspace.path(), "a.plumb", b"import z.branch\n");
        write(
            workspace.path(),
            "z/branch.plumb",
            b"import a\nimport app.main\n",
        );
        let load = || load_program(&entry, Some(workspace.path()), Some(std_root.path())).unwrap();
        let program = load();

        assert_eq!(program.entry_file.id, FileId(0));
        assert_eq!(program.modules["app.main"], program.entry_file);
        assert_eq!(
            program
                .modules
                .iter()
                .map(|(name, file)| (name.as_str(), file.id))
                .collect::<Vec<_>>(),
            [
                ("a", FileId(1)),
                ("app.main", FileId(0)),
                ("std.astronomy.ladder.parallax", FileId(STD_FILE_ID + 1)),
                ("std.core", FileId(STD_FILE_ID + 2)),
                ("z.branch", FileId(2)),
            ]
        );
        assert_eq!(program.store.bytes(&sha256_hex(DATA)), Some(DATA));
        assert_eq!(program.std_lock_sha256, sha256_hex(&lock_bytes));
        assert_eq!(program.inputs_sha256, load().inputs_sha256);

        let report = plumb::check::check_with_modules(
            std::slice::from_ref(&program.entry_file),
            &program.modules,
            &program.store,
        );
        let cycles: Vec<_> = report
            .diagnostics
            .iter()
            .filter(|d| d.code == plumb::syntax::diag::Code::DependencyCycle)
            .collect();
        assert_eq!(cycles.len(), 1, "{:?}", report.diagnostics);
        assert!(
            cycles[0]
                .message
                .contains("module `a` -> module `z.branch`"),
            "{}",
            cycles[0].message
        );
        assert!(report.findings.is_empty() && report.ir_sha256.is_empty());

        write(workspace.path(), "a.plumb", b"import z.branch\r\n");
        assert_ne!(program.inputs_sha256, load().inputs_sha256);
    }

    #[test]
    fn locked_std_entry_keeps_its_entry_id_when_imported() {
        let root = tempfile::tempdir().unwrap();
        let entry = write(root.path(), "core.plumb", b"import std.extra\n");
        write(root.path(), "extra.plumb", b"import std.core\n");
        write_lock(root.path(), &generate_lockfile(root.path()).unwrap());
        let program = load_program(&entry, None, Some(root.path())).unwrap();
        assert_eq!(program.entry_file.id, FileId(0));
        assert_eq!(program.modules["std.core"], program.entry_file);
        assert_eq!(program.modules["std.extra"].id, FileId(STD_FILE_ID + 1));
    }

    #[test]
    fn inputs_hash_binds_sorted_artifact_paths_independently_of_lockfile_keys() {
        let (std_root, mut lock) = library();
        let other = b"other";
        write(std_root.path(), "data/other.bin", other);
        lock.artifacts.insert(
            "aaa".into(),
            LockedArtifact {
                axis_roles: None,
                path: "data/other.bin".into(),
                sha256: sha256_hex(other),
                byte_length: other.len() as u64,
            },
        );
        write_lock(std_root.path(), &lock);
        let workspace = tempfile::tempdir().unwrap();
        let entry_bytes = b"import std.core\n";
        let entry = write(workspace.path(), "main.plumb", entry_bytes);
        let load = || load_program(&entry, None, Some(std_root.path())).unwrap();
        let program = load();

        let manifest = format!(
            " {}\nstd.core {}\nartifact \"std::data/other.bin\" {}\nartifact \"std::data/raw.bin\" {}\n",
            sha256_hex(entry_bytes),
            sha256_hex(CORE),
            sha256_hex(other),
            sha256_hex(DATA)
        );
        assert_eq!(program.inputs_sha256, sha256_hex(manifest.as_bytes()));

        let other_pin = lock.artifacts.remove("aaa").unwrap();
        lock.artifacts.insert("zzz".into(), other_pin);
        write_lock(std_root.path(), &lock);
        let renamed = load();
        assert_eq!(program.inputs_sha256, renamed.inputs_sha256);
        assert_ne!(program.std_lock_sha256, renamed.std_lock_sha256);

        write(std_root.path(), "data/moved.bin", other);
        lock.artifacts.get_mut("zzz").unwrap().path = "data/moved.bin".into();
        write_lock(std_root.path(), &lock);
        assert_ne!(program.inputs_sha256, load().inputs_sha256);
    }

    #[test]
    fn on_disk_std_requires_a_lock_and_pinned_imports() {
        let std_root = tempfile::tempdir().unwrap();
        let workspace = tempfile::tempdir().unwrap();
        let entry = write(
            workspace.path(),
            "main.plumb",
            b"import std.core\nimport sibling\n",
        );
        write(std_root.path(), "core.plumb", CORE);
        write(workspace.path(), "sibling.plumb", b"");
        let missing_lock = std_root.path().canonicalize().unwrap().join("lock.json");
        assert!(matches!(
            refusal(load_program(&entry, None, Some(std_root.path()))),
            LoaderError::MissingStdLock(path) if path == missing_lock
        ));

        fs::remove_file(std_root.path().join("core.plumb")).unwrap();
        let lock = generate_lockfile(std_root.path()).unwrap();
        write_lock(std_root.path(), &lock);
        assert!(matches!(
            refusal(load_program(&entry, None, Some(std_root.path()))),
            LoaderError::UnknownStdImport { name, .. } if name == "std.core"
        ));
    }

    #[test]
    fn locked_workspace_checks_entry_and_import_pins_at_load_time() {
        let workspace = tempfile::tempdir().unwrap();
        let root = workspace.path();
        let entry = write(root, "main.plumb", b"import helper\n");
        let helper = write(root, "helper.plumb", b"-- helper\n");
        load_program(&entry, None, None).unwrap();
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::MissingWorkspaceLock(_)
        ));
        let mut lock = write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
        load_program_with_lock_mode(&entry, None, None, true).unwrap();
        let entry_path = entry.canonicalize().unwrap();
        let helper_path = helper.canonicalize().unwrap();

        write(root, "helper.plumb", b"-- edited\n");
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::ModuleHashMismatch { path, .. } if path == helper_path
        ));
        write(root, "helper.plumb", b"-- helper\n");
        write(root, "main.plumb", b"-- changed\n");
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::ModuleHashMismatch { path, .. } if path == entry_path
        ));
        write(root, "main.plumb", b"import helper\n");

        lock.modules.get_mut("helper").unwrap().byte_length -= 1;
        write(root, WORKSPACE_LOCK, &serde_json::to_vec(&lock).unwrap());
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::ModuleHashMismatch { path, .. } if path == helper_path
        ));
        lock.modules.remove("helper");
        write(root, WORKSPACE_LOCK, &serde_json::to_vec(&lock).unwrap());
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::UnpinnedModule(path) if path == helper_path
        ));
    }

    #[test]
    fn locked_workspace_refuses_unpinned_entries_and_stale_pins_it_does_not_import() {
        let workspace = tempfile::tempdir().unwrap();
        let root = workspace.path();
        let entry = write(root, "main.plumb", b"-- main\n");
        let bystander = write(root, "sub/bystander.plumb", b"-- bystander\n");
        let bystander_path = bystander.canonicalize().unwrap();
        write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
        let program = load_program_with_lock_mode(&entry, None, None, true).unwrap();
        assert!(!program.modules.contains_key("sub.bystander"));

        // A module added after locking cannot be checked until it is pinned.
        let scratch = write(root, "sub/scratch.plumb", b"-- scratch\n");
        let scratch_path = scratch.canonicalize().unwrap();
        assert!(matches!(
            refusal(load_program_with_lock_mode(&scratch, None, None, true)),
            LoaderError::UnpinnedModule(path) if path == scratch_path
        ));
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::UnpinnedModule(path) if path == scratch_path
        ));
        load_program(&entry, None, None).unwrap();
        load_program(&scratch, None, None).unwrap();
        write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
        load_program_with_lock_mode(&scratch, None, None, true).unwrap();

        // A pinned module the entry never imports still has to match its pin.
        write(root, "sub/bystander.plumb", b"-- edited\n");
        assert!(matches!(
            refusal(check_lockfile_up_to_date(root, WORKSPACE_LOCK, None)),
            LoaderError::ModuleHashMismatch { .. }
        ));
        for target in [&entry, &scratch] {
            assert!(matches!(
                refusal(load_program_with_lock_mode(target, None, None, true)),
                LoaderError::ModuleHashMismatch { path, .. } if path == bystander_path
            ));
        }
        fs::remove_file(&bystander).unwrap();
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::Io { path, source }
                if path == bystander_path && source.kind() == io::ErrorKind::NotFound
        ));

        write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
        load_program_with_lock_mode(&entry, None, None, true).unwrap();
    }

    #[test]
    fn locked_workspace_requires_materialized_artifacts_of_unimported_modules() {
        let workspace = tempfile::tempdir().unwrap();
        let root = workspace.path();
        let entry = write(root, "main.plumb", b"-- main\n");
        write(
            root,
            "bystander.plumb",
            br#"artifact t : CSV from "table.csv""#,
        );
        let path = write(root, "table.csv", b"flux\n1\n");
        let artifact_path = path.canonicalize().unwrap();
        write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
        load_program_with_lock_mode(&entry, None, None, true).unwrap();

        fs::write(&path, b"flux\n2\n").unwrap();
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::ArtifactHashMismatch { path, .. } if path == artifact_path
        ));
        fs::write(&path, b"version https://git-lfs.github.com/spec/v1\n").unwrap();
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::InvalidDataArtifact { path, detail }
                if path == artifact_path && detail.contains("git lfs pull")
        ));
    }

    #[cfg(unix)]
    #[test]
    fn locked_workspace_rejects_an_entry_redirected_outside_its_root() {
        use std::os::unix::fs::symlink;

        let workspace = tempfile::tempdir().unwrap();
        let outside = tempfile::tempdir().unwrap();
        let root = workspace.path();
        let entry = write(root, "main.plumb", b"");
        let nested = write(root, "sub/nested.plumb", b"");
        let entry_path = entry.canonicalize().unwrap();
        let nested_path = nested.canonicalize().unwrap();
        write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();

        let replacement = write(outside.path(), "nested.plumb", b"-- unpinned\n");
        write_lockfile_atomic(outside.path(), WORKSPACE_LOCK, None).unwrap();
        fs::remove_file(&entry).unwrap();
        symlink(replacement, &entry).unwrap();
        fs::remove_file(&nested).unwrap();
        fs::remove_dir(root.join("sub")).unwrap();
        symlink(outside.path(), root.join("sub")).unwrap();

        for (target, expected) in [(entry, entry_path), (nested, nested_path)] {
            assert!(matches!(
                refusal(load_program_with_lock_mode(&target, None, None, true)),
                LoaderError::InvalidPath(path) if path == expected
            ));
        }
    }

    #[test]
    fn lock_validate_and_check_reject_invalid_typed_artifacts() {
        let workspace = tempfile::tempdir().unwrap();
        let root = workspace.path();
        let lockfile = root.join(WORKSPACE_LOCK);
        let table = std::str::from_utf8(TABLE).unwrap();

        for (relative, kind, payload, error) in [
            (
                "tbl.json",
                "Table",
                table.replace("\"id\":", "\"surprise\":true,\"id\":"),
                "unknown field `surprise`",
            ),
            (
                "tbl.json",
                "Table",
                table.replace("plumb.table/v1", "plumb.table/v99"),
                "schema_version `plumb.table/v99` is not `plumb.table/v1`",
            ),
            ("tbl.json", "Matrix", table.into(), "expected Matrix"),
            (
                "tbl.dat",
                "Table",
                table.replace("\"id\":", "\"id\":\"duplicate\",\"id\":"),
                "duplicate JSON key `id`",
            ),
            ("tbl.dat", "Table", "{".into(), "invalid JSON"),
            (
                "tbl.json",
                "Table",
                "version https://git-lfs.github.com/spec/v1\n".into(),
                "git lfs pull",
            ),
        ] {
            let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"empty","items":[]}"#;
            write(root, "axes.json", axes);
            let valid = table.replace(
                r#""axis_manifest_sha256":"""#,
                &format!(r#""axis_manifest_sha256":"{}""#, sha256_hex(axes)),
            );
            let source = format!(
                "artifact ax : Axes from \"axes.json\"\nartifact t : Table from \"{relative}\" axes ax\n"
            );
            let entry = write(root, "main.plumb", source.as_bytes());
            let path = write(root, relative, valid.as_bytes());
            let artifact_path = path.canonicalize().unwrap();
            let mut lock = write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
            plumb::runner::validate_dir(root).unwrap();
            let original_lock_bytes = fs::read(&lockfile).unwrap();

            let changed_source = source.replace(": Table", &format!(": {kind}"));
            fs::write(&entry, &changed_source).unwrap();
            fs::write(&path, &payload).unwrap();
            let check_error = |result: LoaderError| match result {
                LoaderError::InvalidDataArtifact {
                    path: artifact,
                    detail,
                } => {
                    assert_eq!(artifact, artifact_path);
                    assert!(detail.contains(error), "{detail}");
                }
                other => panic!("expected invalid artifact JSON, got {other}"),
            };
            check_error(refusal(write_lockfile_atomic(root, WORKSPACE_LOCK, None)));
            assert_eq!(fs::read(&lockfile).unwrap(), original_lock_bytes);

            let pin = lock.modules.get_mut("main").unwrap();
            pin.sha256 = sha256_hex(changed_source.as_bytes());
            pin.byte_length = changed_source.len() as u64;
            let pin = lock.artifacts.get_mut(relative).unwrap();
            pin.sha256 = sha256_hex(payload.as_bytes());
            pin.byte_length = payload.len() as u64;
            write(root, WORKSPACE_LOCK, &serde_json::to_vec(&lock).unwrap());
            check_error(refusal(load_and_verify_lockfile(root, WORKSPACE_LOCK)));
            if error == "git lfs pull" {
                let error = plumb::runner::run_check(
                    &entry,
                    plumb::runner::RunOptions {
                        std_root: plumb::runner::default_std_root().as_deref(),
                        ..Default::default()
                    },
                )
                .unwrap_err();
                assert_eq!(error.exit_code(), 2);
                assert!(error.to_string().contains("P0404"));
            } else {
                check_error(refusal(load_program(&entry, None, None)));
            }
            match plumb::runner::validate_dir(root).unwrap_err() {
                plumb::runner::RunnerError::Loader(error) => check_error(error),
                other => panic!("expected a loader error, got {other}"),
            }
            write(root, WORKSPACE_LOCK, &original_lock_bytes);
        }
    }

    #[test]
    fn conflicting_artifact_kinds_are_rejected_across_modules() {
        let workspace = tempfile::tempdir().unwrap();
        let root = workspace.path();
        let artifact = write(root, "tbl.dat", TABLE).canonicalize().unwrap();
        let entry = write(
            root,
            "main.plumb",
            b"import sibling\nartifact first : Table from \"tbl.dat\"\n",
        );
        let sibling = write(
            root,
            "sibling.plumb",
            b"artifact second : Table from \"tbl.dat\"\n",
        );
        let mut lock = write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
        assert_eq!(lock.artifacts.len(), 1);
        load_program(&entry, None, None).unwrap();

        let changed = b"artifact second : Matrix from \"tbl.dat\"\n";
        fs::write(sibling, changed).unwrap();
        let check_error = |error| {
            assert!(matches!(
                error,
                LoaderError::InvalidDataArtifact { path, detail }
                    if path == artifact && detail == "conflicting declared artifact kinds: Table and Matrix"
            ));
        };
        check_error(refusal(write_lockfile_atomic(root, WORKSPACE_LOCK, None)));

        let pin = lock.modules.get_mut("sibling").unwrap();
        pin.sha256 = sha256_hex(changed);
        pin.byte_length = changed.len() as u64;
        write(root, WORKSPACE_LOCK, &serde_json::to_vec(&lock).unwrap());
        check_error(refusal(load_and_verify_lockfile(root, WORKSPACE_LOCK)));
        check_error(refusal(load_program(&entry, None, None)));
    }

    #[test]
    fn deeply_nested_module_discovers_ancestor_lockfile_and_workspace_root() {
        let workspace = tempfile::tempdir().unwrap();
        write(workspace.path(), "common/helper.plumb", b"-- helper\n");
        write(workspace.path(), "data/obs.json", TABLE);
        let deep = write(
            workspace.path(),
            "a/b/c/deep.plumb",
            b"import common.helper\nartifact obs : Table from \"data/obs.json\"\n",
        );
        // Hidden and target directories must be ignored by `plumb lock`.
        write(workspace.path(), ".git/ignored.plumb", b"not valid plumb\n");
        write(
            workspace.path(),
            "target/ignored.plumb",
            b"not valid plumb\n",
        );

        let lock = write_lockfile_atomic(workspace.path(), "plumb.lock", None).unwrap();
        assert_eq!(lock.modules.len(), 2);
        assert!(lock.artifacts.contains_key("data/obs.json"));
        check_lockfile_up_to_date(workspace.path(), "plumb.lock", None).unwrap();

        let loaded = load_program(&deep, None, None).unwrap();
        assert!(loaded.modules.contains_key("common.helper"));
        assert_eq!(
            loaded.store.sha256_for_path("data/obs.json"),
            Some(sha256_hex(TABLE).as_str())
        );
    }

    #[test]
    fn relocking_preserves_unchanged_revisions_and_bumps_changed_ones() {
        let workspace = tempfile::tempdir().unwrap();
        write(workspace.path(), "stable.plumb", b"-- stable\n");
        write(workspace.path(), "evolving.plumb", b"-- first\n");

        let first = write_lockfile_atomic(workspace.path(), "plumb.lock", None).unwrap();
        assert_eq!(first.modules["stable"].revision, 1);
        assert_eq!(first.modules["stable"].supersedes, None);
        assert_eq!(first.modules["evolving"].revision, 1);
        assert_eq!(first.modules["evolving"].supersedes, None);

        write(workspace.path(), "evolving.plumb", b"-- second\n");
        assert!(matches!(
            refusal(check_lockfile_up_to_date(
                workspace.path(),
                "plumb.lock",
                None
            )),
            LoaderError::ModuleHashMismatch { .. }
        ));

        let second = write_lockfile_atomic(workspace.path(), "plumb.lock", None).unwrap();
        assert_eq!(second.modules["stable"].revision, 1);
        assert_eq!(second.modules["stable"].supersedes, None);
        assert_eq!(second.modules["evolving"].revision, 2);
        assert_eq!(second.modules["evolving"].supersedes, Some(1));

        // Re-locking without changes preserves both revisions cleanly.
        let third = write_lockfile_atomic(workspace.path(), "plumb.lock", None).unwrap();
        assert_eq!(third, second);
        check_lockfile_up_to_date(workspace.path(), "plumb.lock", None).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn refuses_symlinked_workspace_plumb_lock() {
        use std::os::unix::fs::symlink;

        let outside = tempfile::tempdir().unwrap();
        let workspace = tempfile::tempdir().unwrap();
        let entry = write(workspace.path(), "main.plumb", b"-- ok\n");
        let real_lock = write_lockfile_atomic(workspace.path(), "plumb.lock", None).unwrap();
        let outside_lock = outside.path().join("plumb.lock");
        fs::write(
            &outside_lock,
            serde_json::to_vec_pretty(&real_lock).unwrap(),
        )
        .unwrap();
        let ws_lock = workspace.path().join("plumb.lock");
        fs::remove_file(&ws_lock).unwrap();
        symlink(&outside_lock, &ws_lock).unwrap();

        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::InvalidPath(_)
        ));
        load_program(&entry, None, None).unwrap();
    }
}
