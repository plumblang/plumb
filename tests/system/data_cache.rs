use crate::support::fixtures::repo_root;
use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn plumb_bin() -> &'static str {
    env!("CARGO_BIN_EXE_plumb")
}

pub(super) fn file_mirror_url(dir: &Path) -> String {
    let raw = dir.to_string_lossy().replace('\\', "/");
    if raw.starts_with('/') {
        format!("file://{raw}")
    } else {
        format!("file:///{raw}")
    }
}

fn base_cmd(cwd: &Path, cache_dir: &Path) -> Command {
    let mut cmd = Command::new(plumb_bin());
    cmd.current_dir(cwd)
        .env("PLUMB_CACHE_DIR", cache_dir)
        .env("PLUMB_DATA_NO_LOCAL", "1")
        .env_remove("PLUMB_STD_DATA_DIR")
        .env_remove("PLUMB_DATA_MIRROR")
        .env_remove("PLUMB_OFFLINE");
    cmd
}

#[test]
fn std_core_check_works_offline_with_empty_cache() {
    let work = tempdir().unwrap();
    let cache = tempdir().unwrap();
    let entry = work.path().join("simple.plumb");
    fs::write(
        &entry,
        "import std.core\n\nclaim two_plus_two : 2 + 2 == 4\n  by exact_rational\n",
    )
    .unwrap();

    let output = base_cmd(work.path(), cache.path())
        .args(["--offline", "check", "--json"])
        .arg(&entry)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        report["findings"]["two_plus_two"]["disposition"]["disposition"],
        "evaluated"
    );
    assert_eq!(
        report["findings"]["two_plus_two"]["disposition"]["outcome"]["outcome"],
        "conditional_result"
    );
    // Lazy loading should not have downloaded or populated any sha256 blobs.
    let sha_dir = cache.path().join("sha256");
    let count = fs::read_dir(&sha_dir).map_or(0, |rd| rd.count());
    assert_eq!(count, 0);
}

#[test]
fn cargo_tests_find_checkout_data_outside_the_default_target_directory() {
    let work = tempdir().unwrap();
    let cache = tempdir().unwrap();
    let binary = work
        .path()
        .join(format!("plumb{}", std::env::consts::EXE_SUFFIX));
    fs::copy(plumb_bin(), &binary).unwrap();
    fs::copy(
        repo_root().join("examples/cosmology/hubble_tension.plumb"),
        work.path().join("hubble.plumb"),
    )
    .unwrap();
    let output = Command::new(binary)
        .current_dir(work.path())
        .env("PLUMB_CACHE_DIR", cache.path())
        .env_remove("PLUMB_DATA_NO_LOCAL")
        .env_remove("PLUMB_DATA_MIRROR")
        .args(["--offline", "check", "--json", "hubble.plumb"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        fs::read_dir(cache.path().join("sha256")).map_or(0, |rd| rd.count()),
        0
    );
}

#[test]
fn offline_mode_refuses_missing_std_data_with_actionable_command() {
    let work = tempdir().unwrap();
    let cache = tempdir().unwrap();
    let entry = work.path().join("hubble.plumb");
    fs::write(
        &entry,
        fs::read_to_string(repo_root().join("examples/cosmology/hubble_tension.plumb")).unwrap(),
    )
    .unwrap();

    let output = base_cmd(work.path(), cache.path())
        .args(["--offline", "check", "--json"])
        .arg(&entry)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["status"], "error");
    let message = report["message"].as_str().unwrap();
    assert!(
        message.contains("offline mode cannot fetch missing standard-library data"),
        "{message}"
    );
    assert!(message.contains("plumb data fetch"), "{message}");
    assert!(message.contains("sha256"), "{message}");
}

#[test]
fn plaintext_http_mirror_is_refused() {
    let work = tempdir().unwrap();
    let cache = tempdir().unwrap();
    let output = base_cmd(work.path(), cache.path())
        .env("PLUMB_DATA_MIRROR", "http://insecure.example.test")
        .args(["data", "path", "--json"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("plaintext http:// mirrors are refused"),
        "{stderr}"
    );
}

#[test]
fn air_gap_file_mirror_roundtrip_and_integrity_refusal() {
    let mirror = tempdir().unwrap();
    let client_cache = tempdir().unwrap();
    let work = tempdir().unwrap();

    // 1. Build an air-gap mirror directory from the local std checkout via `plumb data fetch`.
    let build_mirror = Command::new(plumb_bin())
        .current_dir(repo_root())
        .env("PLUMB_CACHE_DIR", mirror.path())
        .env_remove("PLUMB_DATA_NO_LOCAL")
        .env_remove("PLUMB_DATA_MIRROR")
        .env_remove("PLUMB_OFFLINE")
        .args(["data", "fetch", "--json", "std.cosmology.expansion"])
        .output()
        .unwrap();
    assert!(
        build_mirror.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build_mirror.stdout),
        String::from_utf8_lossy(&build_mirror.stderr)
    );
    let fetch_report: Value = serde_json::from_slice(&build_mirror.stdout).unwrap();
    let requested = fetch_report["requested"].as_u64().unwrap();
    assert!(
        requested >= 10,
        "expected expansion artifacts: {fetch_report}"
    );
    assert!(mirror.path().join("sha256").is_dir());

    // 2. Check a module offline using ONLY the file:// mirror.
    let entry = work.path().join("hubble.plumb");
    fs::write(
        &entry,
        fs::read_to_string(repo_root().join("examples/cosmology/hubble_tension.plumb")).unwrap(),
    )
    .unwrap();
    // Populate any extra artifacts needed by hubble_tension.plumb into the mirror too.
    let build_all = Command::new(plumb_bin())
        .current_dir(repo_root())
        .env("PLUMB_CACHE_DIR", mirror.path())
        .env_remove("PLUMB_DATA_NO_LOCAL")
        .args(["data", "fetch", "--all", "--json"])
        .output()
        .unwrap();
    assert!(build_all.status.success(), "{build_all:?}");

    let mirror_url = file_mirror_url(mirror.path());
    let run_from_mirror = base_cmd(work.path(), client_cache.path())
        .env("PLUMB_DATA_MIRROR", &mirror_url)
        .args(["--offline", "check", "--json"])
        .arg(&entry)
        .output()
        .unwrap();
    assert!(
        run_from_mirror.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_from_mirror.stdout),
        String::from_utf8_lossy(&run_from_mirror.stderr)
    );
    let report: Value = serde_json::from_slice(&run_from_mirror.stdout).unwrap();
    assert_eq!(
        report["findings"]["planck_vs_shoes_h0"]["disposition"]["outcome"]["outcome"],
        "conflict"
    );

    // A cold study run may reuse verified data, even with no mirror available.
    let results = tempdir().unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(results.path(), fs::Permissions::from_mode(0o700)).unwrap();
    }
    let cold = |args: &[&str]| {
        let output = base_cmd(work.path(), client_cache.path())
            .env("PLUMB_RESULT_CACHE_DIR", results.path())
            .args(["--offline", "--json"])
            .args(args)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        serde_json::from_slice::<Value>(&output.stdout).unwrap()
    };
    let status = cold(&["cache", "status"]);
    assert_eq!(status["total_entries"], 0);
    assert_eq!(
        Path::new(status["cache_dir"].as_str().unwrap())
            .canonicalize()
            .unwrap(),
        results.path().canonicalize().unwrap()
    );
    let before = cold(&["data", "path"]);
    assert!(before["cached_entries"].as_u64().unwrap() > 0);
    let repeat = cold(&["check", "hubble.plumb"]);
    assert_eq!(report["findings"], repeat["findings"]);
    assert!(!results.path().join("sha256").exists());
    cold(&["cache", "clean"]);
    assert_eq!(before, cold(&["data", "path"]));

    // 3. `plumb data path` reports the cached blobs, and `plumb data clean` removes them.
    let path_out = base_cmd(work.path(), client_cache.path())
        .args(["data", "path", "--json"])
        .output()
        .unwrap();
    assert!(path_out.status.success(), "{path_out:?}");
    let path_json: Value = serde_json::from_slice(&path_out.stdout).unwrap();
    assert!(path_json["cached_entries"].as_u64().unwrap() > 0);
    assert!(path_json["total_std_artifacts"].as_u64().unwrap() >= 300);

    let clean_out = base_cmd(work.path(), client_cache.path())
        .args(["data", "clean", "--json"])
        .output()
        .unwrap();
    assert!(clean_out.status.success(), "{clean_out:?}");
    let clean_json: Value = serde_json::from_slice(&clean_out.stdout).unwrap();
    assert!(clean_json["removed_entries"].as_u64().unwrap() > 0);

    // 4. Tampering with a file:// mirror blob is a hard integrity error (no silent fallback).
    let first_blob = fs::read_dir(mirror.path().join("sha256"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .find(|p| p.is_file())
        .unwrap();
    fs::write(&first_blob, b"tampered-bytes").unwrap();
    let tampered = base_cmd(work.path(), client_cache.path())
        .env("PLUMB_DATA_MIRROR", &mirror_url)
        .args(["--offline", "data", "fetch", "--all"])
        .output()
        .unwrap();
    assert_eq!(tampered.status.code(), Some(2), "{tampered:?}");
    let stderr = String::from_utf8_lossy(&tampered.stderr);
    assert!(stderr.contains("failed integrity verification"), "{stderr}");
}
