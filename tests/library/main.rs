use plumb::loader::{WORKSPACE_LOCK, library};
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use tempfile::tempdir;

mod hostile;
mod trust;

fn pilot() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/particle/muon_decay")
}

fn write(root: &Path, file: &str, data: impl AsRef<[u8]>) {
    let path = root.join(file);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, data).unwrap();
}

fn read(root: &Path, file: &str) -> Vec<u8> {
    fs::read(root.join(file)).unwrap()
}

fn run(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(root)
        .env("PLUMB_DATA_NO_LOCAL", "1")
        .env("PLUMB_CACHE_DIR", root.join(".cache"))
        .arg("--offline")
        .args(args)
        .output()
        .unwrap()
}

fn ok(root: &Path, args: &[&str]) -> String {
    let out = run(root, args);
    assert!(out.status.success(), "{args:?}: {out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn refuse(root: &Path, args: &[&str], message: &str) {
    let out = run(root, args);
    assert_eq!(out.status.code(), Some(2), "{args:?}: {out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(message),
        "{args:?}: {out:?}"
    );
}

fn study(root: &Path) {
    for name in ["referee.plumb", "rates.plumb"] {
        write(root, name, read(&pilot(), name));
    }
}

fn install(root: &Path) {
    library::add(root, "mulan", &pilot(), None).unwrap();
    study(root);
    library::lock_reviewed(root).unwrap();
}

#[test]
fn quickstart_shares_an_ordinary_module_between_two_folders() {
    let guide = include_str!("../../guide/02-quickstart.md")
        .split_once("## Share an independent library\n")
        .unwrap()
        .1;
    let mut snippets = guide
        .split("```plumb\n")
        .skip(1)
        .map(|part| part.split_once("```").unwrap().0);
    let tmp = tempdir().unwrap();
    let author = tmp.path().join("author");
    let recipient = tmp.path().join("study");
    write(
        &author,
        "vendor/decay/exponential.plumb",
        snippets.next().unwrap(),
    );
    ok(&author, &["lock"]);
    ok(&author, &["validate", "."]);
    ok(&author, &["library", "pack", "decay"]);
    fs::create_dir(&recipient).unwrap();
    let archive = "../author/decay.tar";
    assert!(ok(&recipient, &["library", "list", "--from", archive]).contains("mean_lifetime"));
    ok(&recipient, &["library", "add", "decay", archive]);
    write(&recipient, "test.plumb", snippets.next().unwrap());
    let checked = ok(&recipient, &["check", "test.plumb"]);
    assert!(checked.contains("conditional_result=1"), "{checked}");
    ok(&recipient, &["lock"]);
    assert_eq!(
        checked,
        ok(&recipient, &["check", "test.plumb", "--locked"])
    );
}

#[test]
fn publishes_a_closed_deterministic_tar_and_replays_without_source_or_cache() {
    let source = tempdir().unwrap();
    let author = source.path();
    install(author);
    assert_eq!(read(author, WORKSPACE_LOCK), read(&pilot(), WORKSPACE_LOCK));
    write(author, "vendor/mulan/install.sh", "exit 1");
    let packed = ok(author, &["--json", "library", "pack", "mulan"]);
    let digest = plumb::evidence::sha256_hex(&read(author, "mulan.tar"));
    let again = ok(author, &["library", "pack", "mulan", "--out", "again.tar"]);
    assert!(again.contains(&digest));
    assert_eq!(read(author, "mulan.tar"), read(author, "again.tar"));
    refuse(author, &["library", "pack", "mulan"], "overwrite");
    let original = ok(
        author,
        &[
            "--json",
            "check",
            "--locked",
            "rates.plumb",
            "--out",
            "before",
        ],
    );
    let original: Value = serde_json::from_str(&original).unwrap();

    let received = tempdir().unwrap();
    let root = received.path();
    write(root, "mulan.tar", read(author, "mulan.tar"));
    source.close().unwrap();
    let listing = ok(root, &["--json", "library", "list", "--from", "mulan.tar"]);
    assert_eq!(packed, listing);
    let mut contents: Value = serde_json::from_str(&listing).unwrap();
    assert_eq!(contents["archive_sha256"], digest);
    assert_eq!(contents["modules"].as_object().unwrap().len(), 3);
    assert_eq!(contents["artifacts"].as_object().unwrap().len(), 2);
    assert!(
        contents["modules"]["vendor.mulan.lifetime"]["description"]
            .as_str()
            .unwrap()
            .contains("Eq. (22)")
    );
    assert!(!root.join("vendor").exists());
    let added = ok(
        root,
        &[
            "--json",
            "library",
            "add",
            "mulan",
            "mulan.tar",
            "--sha256",
            &digest,
        ],
    );
    assert_eq!(added, listing);
    assert!(!root.join("vendor/mulan/install.sh").exists());
    assert!(!root.join("referee.plumb").exists());
    assert!(!root.join("rates.plumb").exists());
    contents.as_object_mut().unwrap().remove("archive_sha256");
    let local = ok(root, &["--json", "library", "list", "mulan"]);
    assert_eq!(serde_json::from_str::<Value>(&local).unwrap(), contents);
    fs::remove_file(root.join("mulan.tar")).unwrap();

    study(root);
    let lock = read(root, WORKSPACE_LOCK);
    refuse(root, &["lock"], "--review-libraries");
    assert_eq!(read(root, WORKSPACE_LOCK), lock);
    refuse(root, &["check", "rates.plumb"], "referee.plumb");
    ok(root, &["lock", "--review-libraries"]);
    assert_eq!(read(root, WORKSPACE_LOCK), read(&pilot(), WORKSPACE_LOCK));
    ok(root, &["lock", "--check"]);
    ok(root, &["validate", "--no-cache", "."]);
    let replay: Value = serde_json::from_str(&ok(
        root,
        &[
            "--json",
            "check",
            "--locked",
            "--no-cache",
            "rates.plumb",
            "--out",
            "after",
        ],
    ))
    .unwrap();
    for field in [
        "std_lock_sha256",
        "inputs_sha256",
        "ir_sha256",
        "body_sha256",
    ] {
        assert!(original["envelope"][field].is_string());
        assert_eq!(original["envelope"][field], replay["envelope"][field]);
    }
    assert_eq!(original["body"], replay["body"]);
}

#[test]
fn the_mulan_budget_tests_fixed_rates_and_requires_the_decay_law() {
    let project = tempdir().unwrap();
    let root = project.path();
    install(root);
    for (theory, status, disposition) in [
        ("near_rate", "consistent", "compared"),
        ("fast_rate", "contradicted", "conflict"),
        ("unspecified_shape", "incomplete", "blocked"),
    ] {
        let run = |locked| {
            let mut args = vec![
                "--json",
                "audit",
                "rates.plumb",
                "--scope",
                "muon.decay",
                "--theory",
                theory,
            ];
            if locked {
                args.push("--locked");
            }
            serde_json::from_str::<Value>(&ok(root, &args)).unwrap()
        };
        let report = run(true);
        assert_eq!(report["audit_summary"]["status"], status);
        assert_eq!(report["coverage"]["counts"][disposition], 1);
        let block = &report["findings"]["muon.decay::lifetime"];
        assert_eq!(block, &run(false)["findings"]["muon.decay::lifetime"]);
        assert_eq!(
            block["observed"][0]["symbol"],
            "vendor.mulan.lifetime.mulan_lifetime"
        );
        match disposition {
            "compared" => assert_eq!(block["measures"]["chi2"], "227384968801/1002749887876"),
            "conflict" => {
                for endpoint in ["lo", "hi"] {
                    assert_eq!(
                        block["measures"]["chi2_min"][endpoint],
                        "95898520542841/6267241874916"
                    );
                }
            }
            _ => {
                assert_eq!(block["disposition"]["reason"], "incompatible_conditioning");
                assert_eq!(
                    block["disposition"]["blocked_by"],
                    "regime.single_exponential"
                );
            }
        }
    }
}

#[test]
fn reuses_an_identical_vendored_dependency_and_rejects_different_contents() {
    let root = tempdir().unwrap();
    let folder = root.path();
    let source = pilot();
    ok(
        folder,
        &["library", "add", "decay", source.to_str().unwrap()],
    );
    assert!(!folder.join("vendor/mulan").exists());
    let mut pins: Value = serde_json::from_slice(&read(folder, WORKSPACE_LOCK)).unwrap();
    pins["modules"]["vendor.decay.observable"]["revision"] = Value::from(7);
    pins["modules"]["vendor.decay.observable"]["supersedes"] = Value::from(6);
    write(
        folder,
        WORKSPACE_LOCK,
        serde_json::to_vec_pretty(&pins).unwrap(),
    );
    let first = read(folder, WORKSPACE_LOCK);
    library::add(folder, "decay", &source, None).unwrap();
    assert_eq!(first, read(folder, WORKSPACE_LOCK));

    let other = tempdir().unwrap();
    library::add(other.path(), "mulan", &source, None).unwrap();
    write(
        other.path(),
        "vendor/decay/exponential.plumb",
        "def bogus = 1\n",
    );
    library::lock_reviewed(other.path()).unwrap();
    refuse(
        folder,
        &["library", "add", "mulan", other.path().to_str().unwrap()],
        "already pinned",
    );
    assert!(!folder.join("vendor/mulan").exists());
    assert_eq!(first, read(folder, WORKSPACE_LOCK));
    library::add(folder, "mulan", &source, None).unwrap();
    let merged: Value = serde_json::from_slice(&read(folder, WORKSPACE_LOCK)).unwrap();
    assert_eq!(
        merged["modules"]["vendor.decay.observable"],
        pins["modules"]["vendor.decay.observable"]
    );
    ok(folder, &["lock", "--check"]);
    let shown = ok(folder, &["library", "list", "mulan"]);
    assert!(shown.contains("import vendor.decay.exponential"));
    assert!(shown.contains("mean_lifetime"));
    assert!(shown.contains("combined.csv"));
}
