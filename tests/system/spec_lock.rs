//! `tests/spec.lock.json` freezes the pending specs, their harness, the UI fixtures, the examples, these
//! enforcers and `Cargo.toml`. The only bytes excluded from a digest are pending markers: a whole line
//! inside `tests/spec/phaseN/` that is exactly an `ignore` attribute with the reason
//! `spec: Phase N — <reason>` and whose previous non-blank line is exactly `#[test]`. Promoting a spec
//! is therefore hash-neutral; any other edit to a frozen file, and a `spec:` ignore marker anywhere
//! else (another file, a function body, a line with trailing tokens), fails the lock.

use crate::support::fixtures::{repo_root, sha256_hex};
use plumb::domain::json::parse_json_strict;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

const LOCKED: &[&str] = &[
    "Cargo.toml",
    "examples",
    "tests/spec",
    "tests/support",
    "tests/system",
    "tests/ui",
];
const PENDING_MARK: &str = "#[ignore = \"spec:";
const DASH: &str = " \u{2014} ";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SpecLock {
    schema_version: String,
    stripped_line_prefix: String,
    files: BTreeMap<String, String>,
}

/// `N` when `rel` lives in `tests/spec/phaseN/`.
fn phase_dir(rel: &str) -> Option<&str> {
    let rest = rel.strip_prefix("tests/spec/phase")?;
    let (n, _) = rest.split_once('/')?;
    (!n.is_empty() && n.bytes().all(|b| b.is_ascii_digit())).then_some(n)
}

/// Whether trimmed `line` is exactly the pending marker for `phase` with a non-empty plain reason.
fn is_exact_marker(line: &str, phase: &str) -> bool {
    let Some(rest) = line
        .strip_prefix("#[ignore = \"spec: Phase ")
        .and_then(|r| r.strip_prefix(phase))
        .and_then(|r| r.strip_prefix(DASH))
        .and_then(|r| r.strip_suffix("\"]"))
    else {
        return false;
    };
    !rest.trim().is_empty() && !rest.contains(['"', '\\', ']'])
}

/// Digest of `bytes` as stored at repository path `rel`, with exact pending markers removed.
pub fn lock_digest(rel: &str, bytes: &[u8]) -> Result<String, String> {
    let phase = phase_dir(rel);
    let mut kept: Vec<u8> = Vec::with_capacity(bytes.len());
    let mut previous: Option<&[u8]> = None;
    for (i, line) in bytes.split_inclusive(|&b| b == b'\n').enumerate() {
        let trimmed = line.trim_ascii();
        let marked = trimmed
            .windows(PENDING_MARK.len())
            .any(|w| w == PENDING_MARK.as_bytes());
        if marked {
            let text = std::str::from_utf8(trimmed)
                .map_err(|_| format!("{rel}:{}: pending marker is not UTF-8", i + 1))?;
            let after_test = previous == Some(b"#[test]".as_slice());
            match phase {
                Some(n) if is_exact_marker(text, n) && after_test => continue,
                Some(n) => {
                    return Err(format!(
                        "{rel}:{}: a pending marker must be a whole line `#[ignore = \"spec: Phase {n}{DASH}<reason>\"]` directly under `#[test]`: {text}",
                        i + 1
                    ));
                }
                None => {
                    return Err(format!(
                        "{rel}:{}: `spec:` ignore markers are only allowed in tests/spec/phaseN/",
                        i + 1
                    ));
                }
            }
        }
        if !trimmed.is_empty() {
            previous = Some(trimmed);
        }
        kept.extend_from_slice(line);
    }
    Ok(sha256_hex(&kept))
}

fn digest_file(path: &Path, root: &Path, out: &mut BTreeMap<String, String>) {
    let rel = path
        .strip_prefix(root)
        .unwrap()
        .to_string_lossy()
        .replace('\\', "/");
    let digest = lock_digest(&rel, &fs::read(path).unwrap()).unwrap_or_else(|e| panic!("{e}"));
    out.insert(rel, digest);
}

fn walk(dir: &Path, root: &Path, out: &mut BTreeMap<String, String>) {
    for entry in fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())) {
        let path = entry.unwrap().path();
        if path.is_dir() {
            walk(&path, root, out);
        } else {
            digest_file(&path, root, out);
        }
    }
}

pub fn current_digests() -> BTreeMap<String, String> {
    let root = repo_root();
    let mut out = BTreeMap::new();
    for rel in LOCKED {
        let path = root.join(rel);
        if path.is_dir() {
            walk(&path, &root, &mut out);
        } else {
            digest_file(&path, &root, &mut out);
        }
    }
    out
}

#[test]
fn spec_lock_matches_every_frozen_file() {
    let raw = fs::read(repo_root().join("tests/spec.lock.json")).expect("tests/spec.lock.json");
    let lock: SpecLock = parse_json_strict(&raw, "tests/spec.lock.json").unwrap();
    assert_eq!(lock.schema_version, "plumb.spec_lock/v0");
    assert_eq!(lock.stripped_line_prefix, PENDING_MARK);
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
    let phase = "tests/spec/phase9/demo.rs";
    let digest = |rel: &str, text: &str| lock_digest(rel, text.as_bytes());
    let pending = "#[test]\n#[ignore = \"spec: Phase 9 \u{2014} demo\"]\nfn demo() {\n    assert!(false);\n}\n";
    let promoted = "#[test]\nfn demo() {\n    assert!(false);\n}\n";
    let weakened = "#[test]\nfn demo() {\n    assert!(true);\n}\n";
    assert_eq!(digest(phase, pending), digest(phase, promoted));
    assert!(digest(phase, promoted).unwrap() != digest(phase, weakened).unwrap());
    assert_ne!(
        digest(phase, "#[ignore]\nfn x() {}\n"),
        digest(phase, "fn x() {}\n")
    );
    let indented =
        "    #[test]\n\n    #[ignore = \"spec: Phase 9 \u{2014} demo\"]\n    fn demo() {}\n";
    assert_eq!(
        digest(phase, indented),
        digest(phase, "    #[test]\n\n    fn demo() {}\n")
    );

    let rejected = [
        // Outside a phase directory.
        ("tests/spec/ledger.rs", pending),
        ("tests/support/case.rs", pending),
        // Wrong phase number for the directory.
        (
            phase,
            "#[test]\n#[ignore = \"spec: Phase 8 \u{2014} demo\"]\nfn demo() {}\n",
        ),
        // Trailing tokens on the marker line.
        (
            phase,
            "#[test]\n#[ignore = \"spec: Phase 9 \u{2014} demo\"] fn demo() {}\n",
        ),
        (
            phase,
            "#[test]\n#[ignore = \"spec: Phase 9 \u{2014} demo\"] #[allow(unused)]\nfn demo() {}\n",
        ),
        // Not directly under `#[test]`.
        (
            phase,
            "#[test]\nfn demo() {\n    #[ignore = \"spec: Phase 9 \u{2014} demo\"]\n    assert!(true);\n}\n",
        ),
        (
            phase,
            "#[ignore = \"spec: Phase 9 \u{2014} demo\"]\n#[test]\nfn demo() {}\n",
        ),
        // Empty reason or a missing em dash.
        (
            phase,
            "#[test]\n#[ignore = \"spec: Phase 9 \u{2014} \"]\nfn demo() {}\n",
        ),
        (
            phase,
            "#[test]\n#[ignore = \"spec: Phase 9 - demo\"]\nfn demo() {}\n",
        ),
    ];
    for (rel, text) in rejected {
        assert!(
            digest(rel, text).is_err(),
            "{rel} must reject the marker in:\n{text}"
        );
    }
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

/// Number of phased specs (pending and promoted); the suite may grow but never shrink below it.
const SPEC_FLOOR: usize = 97;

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
    assert!(tests >= SPEC_FLOOR, "spec suite shrank to {tests} tests");
}

/// The ledger runner and the crate root carry no specs: they may never be ignored or made to pass
/// by construction.
#[test]
fn spec_lock_hygiene_covers_the_ledger_and_crate_root() {
    const BANNED: &[&str] = &["#[ignore", "should_panic", "#[cfg", "catch_unwind"];
    let root = repo_root();
    for rel in ["tests/spec/ledger.rs", "tests/spec/main.rs"] {
        let text = fs::read_to_string(root.join(rel)).unwrap_or_else(|e| panic!("{rel}: {e}"));
        for word in BANNED {
            assert!(!text.contains(word), "{rel} must not contain `{word}`");
        }
    }
}
