use plumb::runner::modules::{ModuleCache, ModuleStats};
use plumb::runner::{BUILD_ID, CheckRun, RunOptions, RunPolicy, lock_dir, memo::mac, run_check_in};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::tempdir;

const TOWER: &str = "examples/cosmology/derivation_tower";

fn write_tower(root: &Path) -> PathBuf {
    let dir = root.join("cosmology/derivation_tower");
    fs::create_dir_all(&dir).unwrap();
    for name in ["action", "background", "audit"] {
        let file = format!("{name}.plumb");
        fs::copy(Path::new(TOWER).join(&file), dir.join(&file)).unwrap();
    }
    lock_dir(root).unwrap();
    dir.join("audit.plumb")
}

fn options(cache: bool) -> RunOptions<'static> {
    RunOptions {
        parent: None,
        cache,
        boltzmann: None,
        fix: None,
    }
}

fn check(target: &Path, cache: &mut ModuleCache) -> CheckRun {
    run_check_in(
        target,
        None,
        None,
        options(false),
        RunPolicy::default(),
        cache,
    )
    .unwrap()
}

fn uncached(target: &Path) -> CheckRun {
    check(target, &mut ModuleCache::default())
}

fn edit(path: &Path, from: &str, to: &str) {
    let text = fs::read_to_string(path).unwrap();
    assert!(text.contains(from), "{from:?} not in {}", path.display());
    fs::write(path, text.replacen(from, to, 1)).unwrap();
}

fn stats(reused: usize, checked: usize, seeded: usize) -> ModuleStats {
    ModuleStats {
        reused,
        checked,
        seeded,
    }
}

#[test]
fn module_artifacts_follow_interfaces_and_never_change_results() {
    let tmp = tempdir().unwrap();
    let audit = write_tower(tmp.path());
    let dir = audit.parent().unwrap();
    let mut cache = ModuleCache::in_memory();

    let cold = check(&audit, &mut cache);
    assert_eq!(cold.modules, stats(0, 1, 1));
    assert_eq!(cold.report, uncached(&audit).report);

    let mut step = |label: &str, path: &str, from: &str, to: &str, expected: ModuleStats| {
        edit(&dir.join(path), from, to);
        let run = check(&audit, &mut cache);
        assert_eq!(run.modules, expected, "{label}");
        assert_eq!(run.report, uncached(&audit).report, "{label}");
    };
    step(
        "edited entry",
        "audit.plumb",
        "audit running_vacuum against",
        "-- edited leaf\naudit running_vacuum against",
        stats(1, 0, 1),
    );
    step(
        "comment in an upstream import",
        "action.plumb",
        "-- Eq. 4.5 is normalized",
        "-- (reworded) Eq. 4.5 is normalized",
        stats(1, 0, 1),
    );
    step(
        "reformatted upstream import",
        "action.plumb",
        "def rvm_e2(z, om, nu) = ",
        "def rvm_e2(z, om, nu)   =   ",
        stats(1, 0, 1),
    );
    step(
        "semantic change in an upstream import",
        "action.plumb",
        "forall om in [0.2, 0.4], forall nu in [-0.01, 0.01], rvm_e2(0, om, nu) == 1",
        "forall om in [0.2, 0.41], forall nu in [-0.01, 0.01], rvm_e2(0, om, nu) == 1",
        stats(0, 1, 1),
    );
    step(
        "comment in the artifact's own module",
        "background.plumb",
        "-- Comoving distance",
        "-- The comoving distance",
        stats(0, 1, 1),
    );
}

#[test]
fn failing_upstream_verdicts_are_reused_only_as_failures() {
    let tmp = tempdir().unwrap();
    let audit = write_tower(tmp.path());
    let dir = audit.parent().unwrap();
    // The premise and its quadrature claim no longer hold on the declared box.
    edit(
        &dir.join("action.plumb"),
        "rvm_e2(z, om, nu) > 0",
        "rvm_e2(z, om, nu) > 2",
    );
    edit(
        &dir.join("background.plumb"),
        "rvm_e2(z, om, nu) > 0\n  discharges",
        "rvm_e2(z, om, nu) > 2\n  discharges",
    );
    let mut cache = ModuleCache::in_memory();
    let expected = uncached(&audit).report;
    let summary = expected.audit_summary.as_ref().map(|s| s.status);
    assert_ne!(
        summary,
        uncached_tower_status(),
        "the failing premise must change the audit"
    );
    assert_eq!(check(&audit, &mut cache).report, expected);
    let again = check(&audit, &mut cache);
    assert_eq!(again.modules, stats(1, 0, 1));
    assert_eq!(again.report, expected);
}

fn uncached_tower_status() -> Option<plumb::domain::AuditStatus> {
    let tmp = tempdir().unwrap();
    let audit = write_tower(tmp.path());
    uncached(&audit)
        .report
        .audit_summary
        .as_ref()
        .map(|s| s.status)
}

#[cfg(unix)]
mod disk {
    use super::*;

    fn plumb(root: &Path, cache: &Path, args: &[&str]) -> std::process::Output {
        Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(root)
            .env("PLUMB_CACHE_DIR", cache)
            .args(args)
            .output()
            .unwrap()
    }

    fn stable_receipt(dir: &Path) -> String {
        let mut value: serde_json::Value =
            serde_json::from_slice(&fs::read(dir.join("receipt.json")).unwrap()).unwrap();
        let envelope = value["envelope"].as_object_mut().unwrap();
        envelope.remove("timestamp_utc");
        envelope.remove("certificate_memo_hits");
        serde_json::to_string_pretty(&value).unwrap()
    }

    fn entries(cache: &Path, schema: &str) -> Vec<PathBuf> {
        let mut files: Vec<_> = fs::read_dir(cache.join("modules"))
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| body(path)["schema_version"] == schema)
            .collect();
        files.sort();
        files
    }

    fn artifacts(cache: &Path) -> Vec<PathBuf> {
        entries(cache, "plumb.module_artifact/v1")
    }

    fn body(path: &Path) -> serde_json::Value {
        serde_json::from_slice(&fs::read(path).unwrap()[32..]).unwrap()
    }

    fn forge(cache: &Path, path: &Path, change: impl FnOnce(&mut serde_json::Value)) {
        let key: [u8; 32] = fs::read(cache.join("certificates/key"))
            .unwrap()
            .try_into()
            .unwrap();
        let mut value = body(path);
        change(&mut value);
        let bytes = serde_json::to_vec(&value).unwrap();
        let name = path.file_name().unwrap().to_str().unwrap();
        let mut file = mac(&key, &format!("module-{name}"), &bytes).to_vec();
        file.extend(bytes);
        fs::write(path, file).unwrap();
    }

    type Forgery = fn(&mut serde_json::Value);

    #[test]
    fn module_artifacts_are_authenticated_and_receipts_identical_cold_warm_uncached() {
        let tmp = tempdir().unwrap();
        let root = tmp.path().join("ws");
        let audit = write_tower(&root);
        let cache = tmp.path().join("cache");
        let target = audit.to_str().unwrap();
        let run = |label: &str, extra: &[&str]| {
            let out = tmp.path().join(label);
            let mut args = vec!["check", target, "--out", out.to_str().unwrap()];
            args.extend(extra);
            let output = plumb(&root, &cache, &args);
            assert!(
                output.status.success(),
                "{label}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(output.stderr.is_empty(), "{label}");
            (
                stable_receipt(&out),
                fs::read(out.join("report.md")).unwrap(),
            )
        };

        let cold = run("cold", &[]);
        let [artifact] = artifacts(&cache).try_into().unwrap();
        let stored = fs::read(&artifact).unwrap();
        assert_eq!(body(&artifact)["build_id"], BUILD_ID);
        assert_eq!(run("warm", &[]), cold);
        assert_eq!(fs::read(&artifact).unwrap(), stored);
        let empty = tmp.path().join("unused-cache");
        let output = plumb(
            &root,
            &empty,
            &[
                "check",
                target,
                "--no-cache",
                "--out",
                tmp.path().join("uncached").to_str().unwrap(),
            ],
        );
        assert!(output.status.success());
        assert!(!empty.exists());
        assert_eq!(
            (
                stable_receipt(&tmp.path().join("uncached")),
                fs::read(tmp.path().join("uncached/report.md")).unwrap()
            ),
            cold
        );

        let mut tampered = stored.clone();
        *tampered.last_mut().unwrap() ^= 1;
        fs::write(&artifact, &tampered).unwrap();
        assert_eq!(run("tampered", &[]), cold);
        assert_eq!(fs::read(&artifact).unwrap(), stored);

        fs::write(&artifact, &stored[..stored.len() / 2]).unwrap();
        assert_eq!(run("truncated", &[]), cold);
        assert_eq!(fs::read(&artifact).unwrap(), stored);

        let forgeries: [(&str, Forgery); 4] = [
            ("other-build", |v| v["build_id"] = "0.0.0:other".into()),
            ("other-source", |v| {
                v["source_sha256"] = "0".repeat(64).into()
            }),
            ("unknown-field", |v| {
                let obligations = v["results"]["obligations"].as_object_mut().unwrap();
                let (_, entry) = obligations.iter_mut().next().unwrap();
                entry["finding"]["unexpected"] = true.into();
            }),
            ("other-schema", |v| {
                v["schema_version"] = "plumb.module_artifact/v0".into()
            }),
        ];
        for (label, change) in forgeries {
            forge(&cache, &artifact, change);
            assert_ne!(fs::read(&artifact).unwrap(), stored, "{label}");
            assert_eq!(run(label, &[]), cold, "{label}");
            assert_eq!(fs::read(&artifact).unwrap(), stored, "{label}");
        }

        let status = plumb(&root, &cache, &["--json", "cache", "status"]);
        let status: serde_json::Value = serde_json::from_slice(&status.stdout).unwrap();
        let modules = status["buckets"]
            .as_array()
            .unwrap()
            .iter()
            .find(|b| b["name"] == "modules")
            .unwrap();
        assert_eq!(modules["entries"], 2, "the artifact and the std seal");
        assert!(plumb(&root, &cache, &["cache", "clean"]).status.success());
        assert!(!cache.join("modules").exists());
    }

    #[test]
    fn std_seal_is_written_once_and_never_trusted_unauthenticated() {
        let tmp = tempdir().unwrap();
        let root = tmp.path().join("ws");
        fs::create_dir_all(&root).unwrap();
        fs::write(
            root.join("main.plumb"),
            "import std.cosmology.lcdm\n\nclaim two: 1 + 1 == 2\n  by exact_rational\n",
        )
        .unwrap();
        let cache = tmp.path().join("cache");
        let run = |extra: &[&str]| {
            let mut args = vec!["--json", "check", "main.plumb"];
            args.extend(extra);
            let output = plumb(&root, &cache, &args);
            assert!(output.status.success());
            assert!(output.stderr.is_empty());
            output.stdout
        };
        let first = run(&[]);
        let [seal] = entries(&cache, "plumb.std_seal/v1").try_into().unwrap();
        let stored = fs::read(&seal).unwrap();
        assert_eq!(body(&seal)["build_id"], BUILD_ID);
        assert_eq!(run(&[]), first);
        assert_eq!(fs::read(&seal).unwrap(), stored);
        assert_eq!(run(&["--no-cache"]), first);

        let mut tampered = stored.clone();
        tampered[40] ^= 1;
        fs::write(&seal, &tampered).unwrap();
        assert_eq!(run(&[]), first);
        assert_eq!(fs::read(&seal).unwrap(), stored);

        let key: [u8; 32] = fs::read(cache.join("certificates/key"))
            .unwrap()
            .try_into()
            .unwrap();
        let name = seal.file_name().unwrap().to_str().unwrap();
        for change in [("build_id", "0.0.0:other"), ("std_lock_sha256", "00")] {
            let mut value = body(&seal);
            value[change.0] = change.1.into();
            let bytes = serde_json::to_vec(&value).unwrap();
            let mut file = mac(&key, &format!("std-seal-{name}"), &bytes).to_vec();
            file.extend(bytes);
            fs::write(&seal, file).unwrap();
            assert_eq!(run(&[]), first, "{}", change.0);
            assert_eq!(fs::read(&seal).unwrap(), stored, "{}", change.0);
        }
    }
}
