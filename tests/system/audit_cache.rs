#[cfg(unix)]
mod unix_cache_tests {
    use plumb::runner::{BUILD_ID, load_receipt, lock_dir};
    use std::fs;
    use std::os::unix::fs::{PermissionsExt, symlink};
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use tempfile::tempdir;

    fn plumb_bin() -> PathBuf {
        PathBuf::from(env!("CARGO_BIN_EXE_plumb"))
    }

    fn write_audit_workspace(root: &Path) -> PathBuf {
        fs::create_dir_all(root).unwrap();
        fs::write(
            root.join("referee.plumb"),
            r#"role cache_demo.x : Dimensionless
role cache_demo.y : Dimensionless

measurement obs_x : cache_demo.x = 10 +- 1
measurement obs_y : cache_demo.y = 20 +- 1

scope cache_demo_scope {
  check check_x : obs_x accept chi2 <= 9
  check check_y : obs_y accept chi2 <= 9
}
"#,
        )
        .unwrap();
        let candidate = root.join("candidate.plumb");
        fs::write(
            &candidate,
            r#"import referee

theory linear_demo {
  param a : Dimensionless in [0, 30]
  param b : Dimensionless in [0, 30]
  predict cache_demo.x = a
  predict cache_demo.y = b
}
"#,
        )
        .unwrap();
        lock_dir(root).unwrap();
        candidate
    }

    fn normalize_receipt_json(path: &Path) -> String {
        let mut value: serde_json::Value =
            serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
        value["envelope"]["timestamp_utc"] = serde_json::Value::String("normalized".into());
        serde_json::to_string_pretty(&value).unwrap()
    }

    fn count_files(dir: &Path) -> usize {
        if !dir.is_dir() {
            return 0;
        }
        fs::read_dir(dir)
            .unwrap()
            .filter_map(Result::ok)
            .filter(|e| e.path().is_file())
            .count()
    }

    #[test]
    fn audit_cache_reuses_identical_receipt_and_report_and_respects_no_cache() {
        let tmp = tempdir().unwrap();
        let root = tmp.path().join("workspace");
        let candidate = write_audit_workspace(&root);
        let cache = tmp.path().join("cache");

        let run = |out_name: &str, extra: &[&str]| {
            let out = tmp.path().join(out_name);
            let output = Command::new(plumb_bin())
                .current_dir(&root)
                .env("PLUMB_CACHE_DIR", &cache)
                .args([
                    "audit",
                    candidate.to_str().unwrap(),
                    "--scope",
                    "cache_demo_scope",
                    "--theory",
                    "linear_demo",
                    "--out",
                    out.to_str().unwrap(),
                ])
                .args(extra)
                .output()
                .unwrap();
            (out, output)
        };

        let (cold_out, cold_res) = run("cold", &[]);
        assert!(
            cold_res.status.success(),
            "{}",
            String::from_utf8_lossy(&cold_res.stderr)
        );
        assert_eq!(count_files(&cache.join("scope-packs")), 1);
        assert_eq!(count_files(&cache.join("audits")), 1);

        let (warm_out, warm_res) = run("warm", &[]);
        assert!(
            warm_res.status.success(),
            "{}",
            String::from_utf8_lossy(&warm_res.stderr)
        );
        assert_eq!(count_files(&cache.join("scope-packs")), 1);
        assert_eq!(count_files(&cache.join("audits")), 1);

        let cold_receipt = load_receipt(&cold_out.join("receipt.json")).unwrap();
        let warm_receipt = load_receipt(&warm_out.join("receipt.json")).unwrap();
        assert_eq!(
            cold_receipt.envelope.attempt_id,
            warm_receipt.envelope.attempt_id
        );
        assert_eq!(
            cold_receipt.envelope.body_sha256,
            warm_receipt.envelope.body_sha256
        );
        assert_eq!(
            cold_receipt.envelope.ir_sha256,
            warm_receipt.envelope.ir_sha256
        );
        assert_eq!(
            normalize_receipt_json(&cold_out.join("receipt.json")),
            normalize_receipt_json(&warm_out.join("receipt.json")),
        );
        assert_eq!(
            fs::read(cold_out.join("report.md")).unwrap(),
            fs::read(warm_out.join("report.md")).unwrap(),
        );

        // Removing scope-packs still hits audits/ after prepare and restores scope-packs/.
        fs::remove_dir_all(cache.join("scope-packs")).unwrap();
        let (repack_out, repack_res) = run("repack", &[]);
        assert!(
            repack_res.status.success(),
            "{}",
            String::from_utf8_lossy(&repack_res.stderr)
        );
        assert_eq!(count_files(&cache.join("scope-packs")), 1);
        assert_eq!(
            normalize_receipt_json(&cold_out.join("receipt.json")),
            normalize_receipt_json(&repack_out.join("receipt.json")),
        );

        // Existing --out without --force is still refused even on a warm cache hit.
        let (_, dup_res) = run("warm", &[]);
        assert_eq!(dup_res.status.code(), Some(2));
        let (_, force_res) = run("warm", &["--force"]);
        assert!(
            force_res.status.success(),
            "{}",
            String::from_utf8_lossy(&force_res.stderr)
        );

        // --no-cache skips both reads and writes into an empty cache dir.
        let empty_cache = tmp.path().join("empty-cache");
        let nocache_out = tmp.path().join("nocache");
        let nocache_res = Command::new(plumb_bin())
            .current_dir(&root)
            .env("PLUMB_CACHE_DIR", &empty_cache)
            .args([
                "audit",
                candidate.to_str().unwrap(),
                "--scope",
                "cache_demo_scope",
                "--theory",
                "linear_demo",
                "--no-cache",
                "--out",
                nocache_out.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            nocache_res.status.success(),
            "{}",
            String::from_utf8_lossy(&nocache_res.stderr)
        );
        for result in [&cold_res, &warm_res, &repack_res, &force_res, &nocache_res] {
            let terminal = String::from_utf8_lossy(&result.stdout);
            assert_eq!(
                terminal.matches("Declared limit   chi2 <= 9").count(),
                2,
                "{terminal}"
            );
        }
        assert!(!empty_cache.exists());
        assert_eq!(
            normalize_receipt_json(&cold_out.join("receipt.json")),
            normalize_receipt_json(&nocache_out.join("receipt.json")),
        );
        assert_eq!(
            fs::read(cold_out.join("report.md")).unwrap(),
            fs::read(nocache_out.join("report.md")).unwrap(),
        );
    }

    #[test]
    fn audit_cache_invalidates_on_input_witness_fix_lock_and_tamper() {
        let tmp = tempdir().unwrap();
        let root = tmp.path().join("workspace");
        let candidate = write_audit_workspace(&root);
        let cache = tmp.path().join("cache");

        let run = |out_name: &str, extra: &[&str]| {
            let out = tmp.path().join(out_name);
            let output = Command::new(plumb_bin())
                .current_dir(&root)
                .env("PLUMB_CACHE_DIR", &cache)
                .args([
                    "audit",
                    candidate.to_str().unwrap(),
                    "--scope",
                    "cache_demo_scope",
                    "--theory",
                    "linear_demo",
                    "--out",
                    out.to_str().unwrap(),
                ])
                .args(extra)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            load_receipt(&out.join("receipt.json")).unwrap()
        };

        let base = run("base", &[]);
        assert_eq!(
            base.body.audit_summary.as_ref().unwrap().status.as_str(),
            "consistent"
        );
        assert_eq!(count_files(&cache.join("audits")), 1);

        // Witness change invalidates cache.
        let witness = root.join("witness.json");
        fs::write(&witness, r#"{"a": "10", "b": "20"}"#).unwrap();
        let w1 = run("w1", &["--witness", witness.to_str().unwrap()]);
        assert_eq!(
            w1.body.audit_summary.as_ref().unwrap().status.as_str(),
            "consistent"
        );
        assert_eq!(count_files(&cache.join("audits")), 2);

        fs::write(&witness, r#"{"a": "0", "b": "0"}"#).unwrap();
        let w2 = run("w2", &["--witness", witness.to_str().unwrap()]);
        assert_ne!(w1.envelope.body_sha256, w2.envelope.body_sha256);
        assert_eq!(count_files(&cache.join("audits")), 3);

        // --fix change invalidates cache.
        let fix = root.join("fix.json");
        fs::write(&fix, r#"{"a": "10"}"#).unwrap();
        let f1 = run("f1", &["--fix", fix.to_str().unwrap()]);
        assert_eq!(
            f1.body.audit_summary.as_ref().unwrap().status.as_str(),
            "consistent"
        );
        fs::write(&fix, r#"{"a": "0"}"#).unwrap();
        let f2 = run("f2", &["--fix", fix.to_str().unwrap()]);
        assert_eq!(
            f2.body.audit_summary.as_ref().unwrap().status.as_str(),
            "contradicted"
        );

        // --locked flag creates a distinct key.
        let before_locked = count_files(&cache.join("audits"));
        let locked = run("locked", &["--locked"]);
        assert_eq!(locked.envelope.body_sha256, base.envelope.body_sha256);
        assert_eq!(count_files(&cache.join("audits")), before_locked + 1);

        // Tampering with both scope-packs and audits files fails MAC and cleanly re-evaluates.
        for bucket in ["scope-packs", "audits"] {
            for entry in fs::read_dir(cache.join(bucket)).unwrap() {
                let path = entry.unwrap().path();
                if path.is_file() {
                    let mut bytes = fs::read(&path).unwrap();
                    if let Some(last) = bytes.last_mut() {
                        *last ^= 0xff;
                    }
                    fs::write(&path, bytes).unwrap();
                }
            }
        }
        let after_tamper = run("after_tamper", &[]);
        assert_eq!(after_tamper.envelope.body_sha256, base.envelope.body_sha256);

        // Editing candidate .plumb invalidates cache and yields the new verdict.
        fs::write(
            &candidate,
            r#"import referee

theory linear_demo {
  param a : Dimensionless in [0, 1]
  param b : Dimensionless in [0, 1]
  predict cache_demo.x = a
  predict cache_demo.y = b
}
"#,
        )
        .unwrap();
        let edited = run("edited", &[]);
        assert_eq!(
            edited.body.audit_summary.as_ref().unwrap().status.as_str(),
            "contradicted"
        );
        assert_ne!(edited.envelope.body_sha256, base.envelope.body_sha256);

        // Relocking workspace updates plumb.lock digest in the cache key.
        lock_dir(&root).unwrap();
        let before_relock = count_files(&cache.join("audits"));
        let relocked = run("relocked", &["--locked"]);
        assert_eq!(relocked.envelope.body_sha256, edited.envelope.body_sha256);
        assert_eq!(count_files(&cache.join("audits")), before_relock + 1);

        // Unsafe cache directory permissions fail closed and still succeed cleanly.
        fs::set_permissions(&cache, fs::Permissions::from_mode(0o770)).unwrap();
        let unsafe_dir = run("unsafe_dir", &[]);
        assert_eq!(unsafe_dir.envelope.body_sha256, edited.envelope.body_sha256);
    }

    #[test]
    fn cache_status_and_clean_cli_manage_buckets_safely() {
        let tmp = tempdir().unwrap();
        let root = tmp.path().join("workspace");
        let candidate = write_audit_workspace(&root);
        let cache = tmp.path().join("cache");

        // Status on an uninitialized cache dir succeeds cleanly.
        let initial = Command::new(plumb_bin())
            .current_dir(&root)
            .env("PLUMB_CACHE_DIR", &cache)
            .args(["cache", "status", "--json"])
            .output()
            .unwrap();
        assert!(
            initial.status.success(),
            "{}",
            String::from_utf8_lossy(&initial.stderr)
        );
        let initial_json: serde_json::Value = serde_json::from_slice(&initial.stdout).unwrap();
        assert_eq!(initial_json["exists"], false);
        assert_eq!(initial_json["total_entries"], 0);
        assert_eq!(initial_json["build_id"], BUILD_ID);

        // Populate cache via an audit run.
        let out = tmp.path().join("run");
        let audit_res = Command::new(plumb_bin())
            .current_dir(&root)
            .env("PLUMB_CACHE_DIR", &cache)
            .args([
                "audit",
                candidate.to_str().unwrap(),
                "--scope",
                "cache_demo_scope",
                "--theory",
                "linear_demo",
                "--out",
                out.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            audit_res.status.success(),
            "{}",
            String::from_utf8_lossy(&audit_res.stderr)
        );

        // Add a simulated lean-cache entry, an unrelated file, and an internal symlink pointing outside.
        fs::create_dir_all(cache.join("lean-cache")).unwrap();
        fs::write(cache.join("lean-cache/proof.json"), b"ok").unwrap();
        fs::write(cache.join("keep-me.txt"), b"preserve").unwrap();
        let external = tmp.path().join("external");
        fs::create_dir_all(&external).unwrap();
        fs::write(external.join("important.txt"), b"do not delete").unwrap();
        symlink(&external, cache.join("audits/escape-link")).unwrap();

        let status = Command::new(plumb_bin())
            .current_dir(&root)
            .env("PLUMB_CACHE_DIR", &cache)
            .args(["cache", "status", "--json"])
            .output()
            .unwrap();
        assert!(status.status.success());
        let status_json: serde_json::Value = serde_json::from_slice(&status.stdout).unwrap();
        assert_eq!(status_json["exists"], true);
        assert!(status_json["total_entries"].as_u64().unwrap() >= 3);

        // Default `plumb cache clean` clears certificates, scope-packs, audits, modules,
        // preserves lean-cache, unrelated files, and never follows symlinks.
        let clean = Command::new(plumb_bin())
            .current_dir(&root)
            .env("PLUMB_CACHE_DIR", &cache)
            .args(["cache", "clean", "--json"])
            .output()
            .unwrap();
        assert!(
            clean.status.success(),
            "{}",
            String::from_utf8_lossy(&clean.stderr)
        );
        let clean_json: serde_json::Value = serde_json::from_slice(&clean.stdout).unwrap();
        let buckets: Vec<_> = clean_json["buckets_cleaned"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap())
            .collect();
        assert_eq!(
            buckets,
            vec!["certificates", "scope-packs", "audits", "modules"]
        );
        assert!(!cache.join("certificates").exists());
        assert!(!cache.join("modules").exists());
        assert!(!cache.join("scope-packs").exists());
        assert!(!cache.join("audits").exists());
        assert!(cache.join("lean-cache/proof.json").is_file());
        assert!(cache.join("keep-me.txt").is_file());
        assert!(external.join("important.txt").is_file());

        // `plumb cache clean --all` also clears lean-cache while keeping unrelated files.
        let clean_all = Command::new(plumb_bin())
            .current_dir(&root)
            .env("PLUMB_CACHE_DIR", &cache)
            .args(["cache", "clean", "--all", "--json"])
            .output()
            .unwrap();
        assert!(clean_all.status.success());
        assert!(!cache.join("lean-cache").exists());
        assert!(cache.join("keep-me.txt").is_file());

        // Refuses symlinked bucket directory.
        symlink(&external, cache.join("audits")).unwrap();
        let refused_symlink = Command::new(plumb_bin())
            .current_dir(&root)
            .env("PLUMB_CACHE_DIR", &cache)
            .args(["cache", "clean"])
            .output()
            .unwrap();
        assert_eq!(refused_symlink.status.code(), Some(2));
        assert!(external.join("important.txt").is_file());
        fs::remove_file(cache.join("audits")).unwrap();

        // Refuses unsafe cache root permissions.
        fs::set_permissions(&cache, fs::Permissions::from_mode(0o770)).unwrap();
        let refused_perms = Command::new(plumb_bin())
            .current_dir(&root)
            .env("PLUMB_CACHE_DIR", &cache)
            .args(["cache", "clean"])
            .output()
            .unwrap();
        assert_eq!(refused_perms.status.code(), Some(2));
    }
}
