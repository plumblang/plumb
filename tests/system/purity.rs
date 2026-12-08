use crate::support::fixtures::{files_with_extension, repo_root};
use serde_json::Value;
use std::fs;
use std::process::Command;

const PURE_CRATES: &[&str] = &[
    "plumb-check",
    "plumb-domain",
    "plumb-evaluate",
    "plumb-report",
    "plumb-stdlib",
    "plumb-syntax",
];

const IO_CRATES: &[&str] = &["plumb-io"];

const PURE_EXTERNAL_DEPS: &[&str] = &[
    "num-bigint",
    "num-rational",
    "num-traits",
    "serde",
    "serde_json",
    "sha2",
    "thiserror",
];

const CLIPPY_BANS: &[&str] = &[
    "std::collections::HashMap",
    "std::collections::HashSet",
    "std::time::Instant",
    "std::time::SystemTime",
    "std::fs::File",
    "std::fs::DirBuilder",
    "std::fs::read",
    "std::fs::exists",
    "std::env::var",
    "std::env::current_exe",
    "std::path::Path::exists",
    "std::process::Command",
    "std::thread::Builder",
    "std::thread::scope",
    "std::thread::spawn",
];

const FORBIDDEN: &[&str] = &[
    "std::fs",
    "std::env",
    "std::net",
    "std::process",
    "std::io",
    "std::os",
    "std::thread",
    "std as ",
    "extern crate",
    "read_dir",
    "SystemTime",
    "Instant::now",
    "HashMap",
    "HashSet",
    "env!",
];

/// Standard library modules a pure crate may not name, including inside `use std::{...}`.
const FORBIDDEN_STD_MODULES: &[&str] = &["fs", "env", "net", "process", "io", "os", "thread"];

/// The first path segment of every item in each `std::{...}` group, nested groups included.
fn std_group_heads(code: &str) -> Vec<String> {
    let compact: String = code.chars().filter(|c| !c.is_whitespace()).collect();
    let mut heads = Vec::new();
    let mut rest = compact.as_str();
    while let Some(start) = rest.find("std::{") {
        let group = &rest[start + "std::{".len()..];
        let mut depth = 0usize;
        let mut item_start = true;
        for (i, c) in group.char_indices() {
            match c {
                '{' => depth += 1,
                '}' if depth == 0 => break,
                '}' => depth -= 1,
                ',' if depth == 0 => item_start = true,
                _ if item_start && depth == 0 => {
                    let head: String = group[i..]
                        .chars()
                        .take_while(|c| c.is_alphanumeric() || *c == '_')
                        .collect();
                    heads.push(head);
                    item_start = false;
                }
                _ => {}
            }
        }
        rest = group;
    }
    heads
}

#[test]
fn std_groups_are_read_item_by_item() {
    assert_eq!(
        std_group_heads("use std::{\n    collections::{BTreeMap, BTreeSet},\n    thread,\n};"),
        ["collections", "thread"]
    );
    assert_eq!(
        std_group_heads("use std::{sync::Arc, fs::File};"),
        ["sync", "fs"]
    );
}

/// Workspace packages with their dependencies and targets, as Cargo itself resolves them.
fn cargo_metadata(root: &std::path::Path) -> Vec<Value> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let output = Command::new(cargo)
        .args([
            "metadata",
            "--no-deps",
            "--format-version",
            "1",
            "--offline",
        ])
        .current_dir(root)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let metadata: Value = serde_json::from_slice(&output.stdout).unwrap();
    metadata["packages"].as_array().unwrap().clone()
}

/// Why `package` may not be a pure crate: a non-library target (such as a build script) or a
/// dependency outside the allowlist, judged by its real package name and dependency kind.
fn impurities(package: &Value) -> Vec<String> {
    let mut found = Vec::new();
    for target in package["targets"].as_array().unwrap() {
        if !target["kind"]
            .as_array()
            .unwrap()
            .iter()
            .all(|k| k == "lib")
        {
            found.push(format!("target {}", target["kind"]));
        }
    }
    for dep in package["dependencies"].as_array().unwrap() {
        // `name` is the real package even when the manifest renames it with `package =`.
        let real = dep["name"].as_str().unwrap();
        if !dep["kind"].is_null() || !dep["target"].is_null() {
            found.push(format!("`{real}` outside [dependencies]"));
        }
        if !PURE_CRATES.contains(&real) && !PURE_EXTERNAL_DEPS.contains(&real) {
            found.push(format!("dependency `{real}`"));
        }
    }
    found
}

#[test]
fn renamed_dependencies_and_build_scripts_are_impure() {
    let tmp = tempfile::tempdir().unwrap();
    fs::create_dir_all(tmp.path().join("src")).unwrap();
    fs::write(tmp.path().join("src/lib.rs"), "").unwrap();
    fs::write(tmp.path().join("gen.rs"), "fn main() {}\n").unwrap();
    fs::write(
        tmp.path().join("Cargo.toml"),
        "[package]\nname = \"probe\"\nversion = \"0.0.0\"\nedition = \"2024\"\nbuild=\"gen.rs\"\n\n[dependencies]\nserde = { package = \"tempfile\", version = \"3\" }\n\n[target.'cfg(unix)'.dependencies]\nsha2 = \"0.10\"\n",
    )
    .unwrap();
    let [probe] = cargo_metadata(tmp.path()).try_into().unwrap();
    assert_eq!(
        impurities(&probe),
        [
            "target [\"custom-build\"]",
            "dependency `tempfile`",
            "`sha2` outside [dependencies]",
        ]
    );
}

fn code_without_line_comments(text: &str) -> String {
    text.lines()
        .map(|l| l.find("//").map_or(l, |i| &l[..i]))
        .collect::<Vec<_>>()
        .join("\n")
}

fn non_test_code(text: &str) -> &str {
    text.split("#[cfg(test)]").next().unwrap_or(text)
}

#[test]
fn pure_crates_depend_only_on_pure_crates_and_allowlisted_libraries() {
    let crates = repo_root().join("crates");
    let mut found = fs::read_dir(&crates)
        .unwrap()
        .map(|entry| entry.unwrap())
        .filter(|entry| entry.file_type().unwrap().is_dir())
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect::<Vec<_>>();
    found.sort();
    let mut declared = PURE_CRATES
        .iter()
        .chain(IO_CRATES)
        .map(|name| name.to_string())
        .collect::<Vec<_>>();
    declared.sort();
    assert_eq!(
        found, declared,
        "classify every workspace crate as pure or I/O in tests/system/purity.rs"
    );

    let bans = fs::read_to_string(crates.join("clippy.toml"))
        .expect("crates/clippy.toml must carry the pure-core clippy bans");
    for ban in CLIPPY_BANS {
        assert!(
            bans.contains(&format!("\"{ban}\"")),
            "crates/clippy.toml must ban `{ban}`"
        );
    }

    for name in PURE_CRATES {
        let dir = crates.join(name);
        assert!(
            !dir.join("clippy.toml").exists() && !dir.join(".clippy.toml").exists(),
            "pure crate {name} must not override crates/clippy.toml"
        );
    }
    let packages = cargo_metadata(&repo_root());
    for name in PURE_CRATES {
        let package = packages
            .iter()
            .find(|p| p["name"] == *name)
            .unwrap_or_else(|| panic!("cargo metadata lists no package {name}"));
        assert_eq!(
            impurities(package),
            Vec::<String>::new(),
            "pure crate {name}"
        );
    }
}

#[test]
fn pure_modules_use_no_io_clocks_or_unordered_maps() {
    let root = repo_root();
    let build_rs = fs::read_to_string(root.join("crates/plumb-io/build.rs"))
        .expect("repository must provide deterministic build.rs for PLUMB_BUILD_ID");
    let build_code = code_without_line_comments(&build_rs);
    for forbidden in [
        "OUT_DIR",
        "fs::write",
        "File::create",
        "OpenOptions",
        "std::process",
        "Command",
        "SystemTime",
        "Instant",
        "HashMap",
        "HashSet",
        "std::net",
        "unsafe",
    ] {
        assert!(
            !build_code.contains(forbidden),
            "build.rs must remain a deterministic read-only build-ID script (found `{forbidden}`)"
        );
    }
    for line in build_code.lines() {
        if let Some((_, rest)) = line.split_once("cargo:") {
            assert!(
                rest.starts_with("rerun-if-changed=")
                    || rest.starts_with("rustc-env=PLUMB_BUILD_ID="),
                "build.rs may only emit rerun-if-changed and PLUMB_BUILD_ID directives: {line}"
            );
        }
    }

    let mut checked = 0;
    let pure_sources = PURE_CRATES
        .iter()
        .flat_map(|name| files_with_extension(&root.join("crates").join(name).join("src"), "rs"));
    for file in pure_sources {
        let rel = file
            .strip_prefix(&root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        let raw = fs::read_to_string(&file).unwrap();
        let code = code_without_line_comments(&raw);
        for word in FORBIDDEN {
            assert!(
                !code.contains(word),
                "pure module {rel} must not use `{word}`"
            );
        }
        for head in std_group_heads(&code) {
            assert!(
                !FORBIDDEN_STD_MODULES.contains(&head.as_str()),
                "pure module {rel} must not use `std::{head}`"
            );
        }
        // Rust also supports out-of-line unit test modules.
        let standalone_tests = file.ends_with("tests.rs")
            && fs::read_to_string(file.with_file_name("mod.rs")).is_ok_and(|parent| {
                let mut prev_cfg_test = false;
                parent.lines().any(|line| {
                    let trimmed = line.trim();
                    if trimmed == "#[cfg(test)]" {
                        prev_cfg_test = true;
                        false
                    } else if prev_cfg_test && trimmed == "mod tests;" {
                        true
                    } else {
                        if !trimmed.is_empty() && !trimmed.starts_with("//") {
                            prev_cfg_test = false;
                        }
                        false
                    }
                })
            });
        let prod = if standalone_tests {
            String::new()
        } else {
            code_without_line_comments(non_test_code(&raw))
        };
        for embed in ["include_str!", "include_bytes!"] {
            if prod.contains(embed) {
                assert!(
                    rel == "crates/plumb-stdlib/src/lib.rs",
                    "pure production code in {rel} must not use `{embed}` (confined to crates/plumb-stdlib/src/lib.rs)"
                );
                for line in prod.lines().filter(|l| l.contains(embed)) {
                    assert!(
                        line.contains("\"../../../std/"),
                        "plumb-stdlib `{embed}` must only reference the workspace `std/`: {line}"
                    );
                }
            }
        }
        checked += 1;
    }
    assert!(checked >= 30, "purity scan found too few files ({checked})");
}
