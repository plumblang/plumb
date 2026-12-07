use crate::support::fixtures::{files_with_extension, repo_root};
use std::fs;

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
    "std::fs::read",
    "std::env::var",
    "std::path::Path::exists",
    "std::process::Command",
];

const FORBIDDEN: &[&str] = &[
    "std::fs",
    "std::env",
    "std::net",
    "std::process",
    "std::io",
    "std::{fs",
    "read_dir",
    "SystemTime",
    "Instant::now",
    "HashMap",
    "HashSet",
    "env!",
];

fn code_without_line_comments(text: &str) -> String {
    text.lines()
        .map(|l| l.find("//").map_or(l, |i| &l[..i]))
        .collect::<Vec<_>>()
        .join("\n")
}

fn non_test_code(text: &str) -> &str {
    text.split("#[cfg(test)]").next().unwrap_or(text)
}

fn manifest_dependencies(manifest: &str) -> Vec<(String, String)> {
    let mut section = String::new();
    let mut deps = Vec::new();
    for line in manifest.lines().map(str::trim) {
        if line.starts_with('[') {
            section = line.trim_matches(['[', ']']).to_string();
            if let Some((table, name)) = section.rsplit_once("dependencies.") {
                deps.push((format!("{table}dependencies"), name.to_string()));
            }
        } else if section.ends_with("dependencies")
            && let Some(name) = line.split(['.', '=', ' ']).next()
            && !name.is_empty()
        {
            deps.push((section.clone(), name.to_string()));
        }
    }
    deps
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
            !dir.join("build.rs").exists(),
            "pure crate {name} must not have a build script"
        );
        assert!(
            !dir.join("clippy.toml").exists() && !dir.join(".clippy.toml").exists(),
            "pure crate {name} must not override crates/clippy.toml"
        );
        let manifest = fs::read_to_string(dir.join("Cargo.toml")).unwrap();
        assert!(
            !manifest.contains("build ="),
            "pure crate {name} must not declare a build script"
        );
        for (section, dep) in manifest_dependencies(&manifest) {
            assert_eq!(
                section, "dependencies",
                "pure crate {name} must not declare [{section}]"
            );
            assert!(
                PURE_CRATES.contains(&dep.as_str()) || PURE_EXTERNAL_DEPS.contains(&dep.as_str()),
                "pure crate {name} must not depend on `{dep}`"
            );
        }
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
        if prod.contains("include_str!") {
            assert!(
                rel == "crates/plumb-stdlib/src/lib.rs",
                "pure production code in {rel} must not use `include_str!` (confined to crates/plumb-stdlib/src/lib.rs)"
            );
            for line in prod.lines().filter(|l| l.contains("include_str!")) {
                assert!(
                    line.contains("\"../../../std/"),
                    "plumb-stdlib `include_str!` must only reference the workspace `std/`: {line}"
                );
            }
        }
        checked += 1;
    }
    assert!(checked >= 30, "purity scan found too few files ({checked})");
}
