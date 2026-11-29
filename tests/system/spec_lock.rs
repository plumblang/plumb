//! `tests/spec.lock.json` freezes the pending specs, their harness, the UI fixtures and the examples.
//! Lines starting with `#[ignore = "spec:` are stripped before hashing, so promoting a spec is
//! hash-neutral while any other edit to a frozen file breaks the lock.

use crate::support::fixtures::{repo_root, sha256_hex};
use plumb::catalogue::parse_json_strict;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

const LOCKED: &[&str] = &["examples", "tests/spec", "tests/support", "tests/ui"];
const PENDING_MARK: &[u8] = b"#[ignore = \"spec:";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SpecLock {
    schema_version: String,
    stripped_line_prefix: String,
    files: BTreeMap<String, String>,
}

pub fn lock_digest(bytes: &[u8]) -> String {
    let kept: Vec<u8> = bytes
        .split_inclusive(|&b| b == b'\n')
        .filter(|line| !line.trim_ascii_start().starts_with(PENDING_MARK))
        .flatten()
        .copied()
        .collect();
    sha256_hex(&kept)
}

fn walk(dir: &Path, root: &Path, out: &mut BTreeMap<String, String>) {
    for entry in fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())) {
        let path = entry.unwrap().path();
        if path.is_dir() {
            walk(&path, root, out);
        } else {
            let rel = path
                .strip_prefix(root)
                .unwrap()
                .to_string_lossy()
                .replace('\\', "/");
            out.insert(rel, lock_digest(&fs::read(&path).unwrap()));
        }
    }
}

pub fn current_digests() -> BTreeMap<String, String> {
    let root = repo_root();
    let mut out = BTreeMap::new();
    for rel in LOCKED {
        walk(&root.join(rel), &root, &mut out);
    }
    out
}

#[test]
fn spec_lock_matches_every_frozen_file() {
    let raw = fs::read(repo_root().join("tests/spec.lock.json")).expect("tests/spec.lock.json");
    let lock: SpecLock = parse_json_strict(&raw, "tests/spec.lock.json").unwrap();
    assert_eq!(lock.schema_version, "plumb.spec_lock/v0");
    assert_eq!(lock.stripped_line_prefix.as_bytes(), PENDING_MARK);
    let current = current_digests();
    let mut problems = Vec::new();
    for (path, digest) in &current {
        match lock.files.get(path) {
            None => problems.push(format!("unlocked file {path} ({digest})")),
            Some(locked) if locked != digest => {
                problems.push(format!("{path} changed: {locked} -> {digest}"))
            }
            Some(_) => {}
        }
    }
    for path in lock.files.keys().filter(|p| !current.contains_key(*p)) {
        problems.push(format!("locked file {path} was deleted"));
    }
    assert!(
        problems.is_empty(),
        "frozen specs changed without review:\n{}",
        problems.join("\n")
    );
}

#[test]
fn spec_lock_promotion_is_hash_neutral_and_edits_are_not() {
    let pending = b"#[test]\n    #[ignore = \"spec: Phase 9 \xe2\x80\x94 demo\"]\nfn demo() {\n    assert!(false);\n}\n";
    let promoted = b"#[test]\nfn demo() {\n    assert!(false);\n}\n";
    let weakened = b"#[test]\nfn demo() {\n    assert!(true);\n}\n";
    assert_eq!(lock_digest(pending), lock_digest(promoted));
    assert_ne!(lock_digest(promoted), lock_digest(weakened));
    assert_ne!(
        lock_digest(b"#[ignore]\nfn x() {}\n"),
        lock_digest(b"fn x() {}\n")
    );
}

fn phase_files() -> Vec<(String, String)> {
    let root = repo_root();
    crate::support::fixtures::files_with_extension(&root.join("tests/spec"), "rs")
        .into_iter()
        .filter(|p| {
            p.components()
                .any(|c| c.as_os_str().to_string_lossy().starts_with("phase"))
        })
        .map(|p| {
            (
                p.strip_prefix(&root).unwrap().display().to_string(),
                fs::read_to_string(&p).unwrap(),
            )
        })
        .collect()
}

const FORBIDDEN: &[&str] = &[
    "should_panic",
    "#[cfg",
    "env::var",
    "todo!",
    "unimplemented!",
    "catch_unwind",
    "std::process",
    "std::fs::write",
    "include_str!",
];
const ALLOWED_USE: &[&str] = &[
    "use crate::support",
    "use plumb::check",
    "use plumb::domain",
    "use plumb::syntax",
    "use std::collections",
    "use std::fs;",
    "mod ",
];

#[test]
fn spec_lock_hygiene_keeps_pending_specs_honest() {
    let files = phase_files();
    assert!(files.len() >= 13, "expected the phase1-4 spec modules");
    let mut tests = 0;
    for (path, text) in &files {
        for word in FORBIDDEN {
            assert!(!text.contains(word), "{path} must not contain `{word}`");
        }
        for line in text.lines().map(str::trim_start) {
            if line.starts_with("use ") || line.starts_with("mod ") || line.starts_with("pub mod ")
            {
                assert!(
                    ALLOWED_USE.iter().any(|a| line.starts_with(a)),
                    "{path}: unauthorised `{line}`"
                );
            }
            if line.starts_with("#[ignore") {
                assert!(
                    line.starts_with("#[ignore = \"spec: Phase "),
                    "{path}: pending specs need a `spec: Phase N` reason: {line}"
                );
            }
        }
        for (i, _) in text.match_indices("plumb::") {
            let rest = &text[i + "plumb::".len()..];
            assert!(
                ["check", "domain", "syntax"]
                    .iter()
                    .any(|m| rest.starts_with(m)),
                "{path}: specs may only reach plumb through check, domain and syntax"
            );
        }
        let lines: Vec<&str> = text.lines().map(str::trim).collect();
        for (i, line) in lines.iter().enumerate() {
            if *line == "#[test]" {
                tests += 1;
                let next = lines.get(i + 1).copied().unwrap_or_default();
                assert!(
                    next.starts_with("#[ignore = \"spec: Phase ") || next.starts_with("fn "),
                    "{path}: `#[test]` must be followed by its pending marker or the function"
                );
            }
        }
    }
    assert!(tests >= 60, "spec suite shrank to {tests} tests");
}
