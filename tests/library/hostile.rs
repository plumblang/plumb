use super::*;
use plumb::evidence::sha256_hex;
use serde_json::json;

fn author() -> tempfile::TempDir {
    let source = tempdir().unwrap();
    write(
        source.path(),
        "vendor/lab/model.plumb",
        "def calibration = 12\n",
    );
    ok(source.path(), &["lock"]);
    source
}

fn add_archive(pin: &str) -> [&str; 6] {
    ["library", "add", "lab", "lab.tar", "--sha256", pin]
}

fn list_archive(pin: &str) -> [&str; 6] {
    ["library", "list", "--from", "lab.tar", "--sha256", pin]
}

#[test]
fn archive_pin_requires_a_tar_and_a_well_formed_digest() {
    let source = author();
    let folder = source.path().to_str().unwrap();
    let project = tempdir().unwrap();
    let root = project.path();
    library::pack(source.path(), "lab", &root.join("lab.tar")).unwrap();
    let pin = "0".repeat(64);
    for args in [
        &["library", "list", "--sha256", &pin][..],
        &["library", "list", "--from", folder, "--sha256", &pin],
        &["library", "add", "lab", folder, "--sha256", &pin],
    ] {
        refuse(root, args, "--sha256 requires a library tar");
    }
    for bad in [
        "0".repeat(63),
        "0".repeat(65),
        "g".repeat(64),
        format!("sha256:{pin}"),
    ] {
        for args in [list_archive(&bad), add_archive(&bad)] {
            refuse(root, &args, "64 hexadecimal digits");
        }
    }
    assert!(!root.join("vendor").exists());
    assert!(!root.join(WORKSPACE_LOCK).exists());
    let installed = ok(root, &["--json", "library", "add", "lab", folder]);
    let report: Value = serde_json::from_str(&installed).unwrap();
    assert!(report.get("archive_sha256").is_none());
    assert!(!ok(root, &["library", "list"]).contains("Archive SHA-256"));
}

#[test]
fn archive_pin_checks_all_bytes_before_parsing_or_changing_the_recipient() {
    let source = author();
    let project = tempdir().unwrap();
    let root = project.path();
    library::add(root, "decay", &pilot(), None).unwrap();
    let before = read(root, WORKSPACE_LOCK);
    let existing = "vendor/decay/exponential.plumb";
    let module = read(root, existing);
    library::pack(source.path(), "lab", &root.join("lab.tar")).unwrap();
    let mut bytes = read(root, "lab.tar");
    let original = sha256_hex(&bytes);
    refuse(root, &add_archive(&"0".repeat(64)), "SHA-256 mismatch");

    // Extra zero blocks leave the contents valid but change the transport pin.
    bytes.extend([0; 512]);
    write(root, "lab.tar", &bytes);
    let padded = sha256_hex(&bytes);
    refuse(root, &list_archive(&original), "SHA-256 mismatch");
    refuse(root, &add_archive(&original), "SHA-256 mismatch");
    assert!(ok(root, &list_archive(&padded.to_uppercase())).contains(&padded));

    bytes.push(1);
    write(root, "lab.tar", &bytes);
    refuse(root, &add_archive(&padded), "SHA-256 mismatch");
    refuse(
        root,
        &add_archive(&sha256_hex(&bytes)),
        "trailing data after library tar",
    );
    assert_eq!(read(root, WORKSPACE_LOCK), before);
    assert_eq!(read(root, existing), module);
    assert!(!root.join("vendor/lab").exists());

    bytes.pop();
    write(root, "lab.tar", bytes);
    assert!(ok(root, &add_archive(&padded)).contains(&padded));
    assert_eq!(
        read(root, "vendor/lab/model.plumb"),
        b"def calibration = 12\n"
    );
}

fn altered(root: &Path, lock: &Value) {
    write(root, WORKSPACE_LOCK, serde_json::to_vec(lock).unwrap());
    let project = tempdir().unwrap();
    let dest = project.path();
    let error = library::add(dest, "lab", root, None).unwrap_err();
    assert_eq!(error.exit_code(), 2, "{error}");
    assert!(!dest.join(WORKSPACE_LOCK).exists());
    assert!(!dest.join("vendor").exists());
}

#[test]
fn rejects_namespace_aliases_escapes_and_invalid_dependency_metadata() {
    let source = author();
    let dir = source.path();
    let project = tempdir().unwrap();
    for ns in [
        "std",
        "Std",
        "STD",
        "vendor.lab",
        ".",
        "..",
        "aux",
        "com1",
        "target",
        "../lab",
        "/lab",
        "x:y",
        "a\\b",
    ] {
        let err = library::add(project.path(), ns, dir, None).unwrap_err();
        assert_eq!(err.exit_code(), 2, "{ns}: {err}");
    }
    let base: Value = serde_json::from_slice(&read(dir, WORKSPACE_LOCK)).unwrap();
    for path in [
        "../escape.plumb",
        "/absolute.plumb",
        "std/core.plumb",
        "vendor/lab/../escape.plumb",
        "vendor/lab/model.plumb:fork",
        "vendor\\lab\\model.plumb",
        "vendor/lab/./model.plumb",
    ] {
        let mut lock = base.clone();
        lock["modules"]["vendor.lab.model"]["path"] = json!(path);
        altered(dir, &lock);
    }
    for imports in [
        json!(["vendor.absent.input"]),
        json!(["std.core"]),
        json!(["private"]),
    ] {
        let mut lock = base.clone();
        lock["modules"]["vendor.lab.model"]["imports"] = imports;
        altered(dir, &lock);
    }
    let mut unknown = base;
    unknown["postinstall"] = json!("anything");
    altered(dir, &unknown);
    write(
        dir,
        WORKSPACE_LOCK,
        r#"{"schema_version":"plumb.lock/v1","modules":{},"modules":{}}"#,
    );
    let response = run(
        project.path(),
        &["--json", "library", "add", "lab", dir.to_str().unwrap()],
    );
    assert_eq!(response.status.code(), Some(2));
    let err: Value = serde_json::from_slice(&response.stdout).unwrap();
    assert_eq!(err["status"], "error");
    assert!(err["message"].as_str().unwrap().contains("duplicate"));
}

#[test]
fn even_a_correct_digest_does_not_authorize_scopes_workspace_imports_or_code() {
    let source = author();
    let root = source.path();
    let mut lock: Value = serde_json::from_slice(&read(root, WORKSPACE_LOCK)).unwrap();
    for payload in [
        "scope std.fake { open issue \"unchecked\" }",
        "audit theory_name against frozen",
        "claim found: 1 == 1 by lean \"foo.lean\"",
        "def draft = ?",
        "import local_authority\n",
        "artifact bytes: Table from \"vendor/else/data.json\"",
        "artifact bytes: Table from \"vendor/lab/../../data.json\"",
        "artifact bytes: Table from \"vendor/lab/hook.sh\"",
        "artifact bytes: Table from \"vendor/lab/.git/config.json\"",
        "artifact bytes: Table from \"vendor/lab/.\\\\escape.json\"",
        "artifact bytes: Table from \"vendor/lab/NUL.json\"",
        "artifact bytes: Table from \"vendor/lab/con.json\"",
    ] {
        write(root, "vendor/lab/model.plumb", payload);
        let pin = &mut lock["modules"]["vendor.lab.model"];
        pin["sha256"] = json!(sha256_hex(payload.as_bytes()));
        pin["byte_length"] = json!(payload.len());
        altered(root, &lock);
    }
}

#[test]
fn a_standard_import_never_copies_the_publishers_local_std_tree() {
    let source = tempdir().unwrap();
    let root = source.path();
    write(
        root,
        "vendor/lab/model.plumb",
        "import std.core\ndef gain = 4\n",
    );
    ok(root, &["lock"]);
    write(root, "std/core.plumb", "def counterfeit = 4\n");
    ok(root, &["library", "pack", "lab"]);
    for path in [root.to_owned(), root.join("lab.tar")] {
        let project = tempdir().unwrap();
        let installed = library::add(project.path(), "lab", &path, None).unwrap();
        assert_eq!(installed.modules.len(), 1);
        assert_eq!(installed.modules["vendor.lab.model"].imports, ["std.core"]);
        assert!(!project.path().join("std").exists());
        ok(project.path(), &["validate", "."]);
    }
}

// Create adversarial ustar headers without an archiver normalizing the path first.
fn header_change(archive: &[u8], name: &str, kind: u8, executable: bool) -> Vec<u8> {
    let mut result = archive.to_vec();
    let pos = archive
        .as_chunks::<512>()
        .0
        .iter()
        .position(|block| block.starts_with(b"vendor/lab/model.plumb"))
        .unwrap();
    let header = &mut result[pos * 512..(pos + 1) * 512];
    header[..100].fill(0);
    header[..name.len()].copy_from_slice(name.as_bytes());
    header[156] = kind;
    if executable {
        header[100..108].copy_from_slice(b"0000755\0");
    }
    header[148..156].fill(b' ');
    let sum: u32 = header.iter().map(|b| *b as u32).sum();
    header[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
    result
}

#[test]
fn tar_members_are_whitelisted_once_and_never_extracted_by_their_headers() {
    let source = author();
    let archive = source.path().join("lab.tar");
    library::pack(source.path(), "lab", &archive).unwrap();
    let bytes = fs::read(&archive).unwrap();
    let root = tempdir().unwrap();
    for (name, kind) in [
        ("../outside.plumb", b'0'),
        ("/absolute.plumb", b'0'),
        ("vendor/lab/../bad.plumb", b'0'),
        ("vendor/lab/other.plumb", b'0'),
        ("vendor/lab/model.plumb", b'1'),
        ("vendor/lab/model.plumb", b'2'),
        ("vendor/lab/model.plumb", b'5'),
        ("vendor/lab/model.plumb", b'x'),
        ("vendor/lab/model.plumb", b'L'),
    ] {
        fs::write(&archive, header_change(&bytes, name, kind, false)).unwrap();
        let err = library::add(root.path(), "lab", &archive, None).unwrap_err();
        assert_eq!(err.exit_code(), 2, "{name} {kind}: {err}");
    }
    let mut tampered = bytes.clone();
    let source_pos = bytes.windows(4).position(|w| w == b"def ").unwrap();
    tampered[source_pos] = b'f';
    fs::write(&archive, &tampered).unwrap();
    let pin = sha256_hex(&tampered);
    let err = library::add(root.path(), "lab", &archive, Some(&pin)).unwrap_err();
    assert!(matches!(
        err,
        plumb::loader::LoaderError::ModuleHashMismatch { .. }
    ));
    let mut duplicate = bytes.clone();
    duplicate.splice(
        source_pos + 512..source_pos + 512,
        bytes[source_pos - 512..source_pos + 512].iter().copied(),
    );
    let mut garbage = bytes.clone();
    garbage.extend(b"extra");
    for data in [
        tampered,
        duplicate,
        garbage,
        header_change(&bytes, "vendor/lab/model.plumb", b'0', true),
        bytes[..source_pos + 1].to_vec(),
        bytes[..bytes.len() - 512].to_vec(),
        bytes[..bytes.len() - 1].to_vec(),
    ] {
        fs::write(&archive, data).unwrap();
        let err = library::add(root.path(), "lab", &archive, None).unwrap_err();
        assert_eq!(err.exit_code(), 2, "{err}");
    }
    assert_eq!(fs::read_dir(root.path()).unwrap().count(), 0);
}

#[test]
fn refuses_to_overwrite_unpinned_content_or_partially_install_a_dependency() {
    let project = tempdir().unwrap();
    let root = project.path();
    write(root, "vendor/mulan/user.csv", "keep");
    let err = library::add(root, "mulan", &pilot(), None).unwrap_err();
    assert!(err.to_string().contains("overwrite"));
    assert_eq!(read(root, "vendor/mulan/user.csv"), b"keep");
    assert!(!root.join("vendor/decay").exists());
    assert!(!root.join(WORKSPACE_LOCK).exists());
}

#[test]
fn installation_and_review_cannot_write_into_the_standard_library() {
    let project = tempdir().unwrap();
    let root = project.path().join("std");
    let subdir = root.join("physics");
    fs::create_dir_all(&subdir).unwrap();
    write(&root, "lock.json", "untouched");
    for path in [&root, &subdir] {
        let err = library::add(path, "mulan", &pilot(), None).unwrap_err();
        assert!(err.to_string().contains("outside std/"));
        refuse(path, &["lock", "--review-libraries"], "outside std/");
        assert!(!path.join("vendor").exists());
        assert!(!path.join(WORKSPACE_LOCK).exists());
    }
    assert_eq!(read(&root, "lock.json"), b"untouched");
}

#[cfg(unix)]
#[test]
fn rejects_symlinked_source_data_and_destination_even_for_matching_contents() {
    use std::os::unix::fs::symlink;
    let project = tempdir().unwrap();
    let outside = tempdir().unwrap();
    let source = tempdir().unwrap();
    let dest = project.path();
    let root = source.path();
    library::add(root, "mulan", &pilot(), None).unwrap();
    for file in [
        "vendor/decay/exponential.plumb",
        "vendor/mulan/combined.csv",
        WORKSPACE_LOCK,
    ] {
        let path = root.join(file);
        fs::remove_file(&path).unwrap();
        symlink(pilot().join(file), &path).unwrap();
        assert!(library::add(dest, "mulan", root, None).is_err());
        fs::remove_file(&path).unwrap();
        write(root, file, read(&pilot(), file));
    }
    for file in ["vendor", "vendor/mulan", WORKSPACE_LOCK] {
        let path = dest.join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        symlink(outside.path(), &path).unwrap();
        assert!(library::add(dest, "mulan", root, None).is_err());
        fs::remove_file(&path).unwrap();
        assert_eq!(fs::read_dir(outside.path()).unwrap().count(), 0);
        assert!(!dest.join("vendor/decay").exists());
    }
}

#[test]
fn libraries_can_name_a_reduction_but_only_supply_their_own_raw_inputs() {
    let study = tempdir().unwrap();
    let root = study.path();
    let module = "vendor/lab/result.plumb";
    let raw = "count\n2\n";
    let digest = sha256_hex(raw.as_bytes());
    let producer = sha256_hex(b"reducer");
    let source = format!(
        r#"
artifact bins: Axes from "vendor/lab/bins.json"
artifact counts: CSV[Dimensionless] from "vendor/lab/counts.csv" axes bins layout table
  producer "reduce.py" sha256 "{producer}"
  input from "vendor/lab/raw.csv" sha256 "{digest}"
"#
    );
    write(root, module, &source);
    write(
        root,
        "vendor/lab/bins.json",
        r#"{"schema_version":"plumb.axis_manifest/v1","id":"bins","items":[{"id":"a","unit":"Dimensionless","coordinate":"bin=1"}]}"#,
    );
    write(root, "vendor/lab/counts.csv", "count\n3\n");
    for name in ["vendor/lab/raw.csv", "vendor/other/raw.csv"] {
        write(root, name, raw);
    }
    ok(root, &["lock"]);
    let original = read(root, WORKSPACE_LOCK);
    for edited in [
        source.replace("vendor/lab/raw.csv", "vendor/other/raw.csv"),
        source.replace(
            "producer \"reduce.py\"",
            "producer from \"vendor/lab/code.csv\"",
        ),
    ] {
        write(root, module, edited);
        refuse(
            root,
            &["lock", "--review-libraries"],
            "supply only raw inputs",
        );
        assert_eq!(read(root, WORKSPACE_LOCK), original);
    }
}
