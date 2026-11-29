//! Live red-spec gate. Denominators are frozen in `ledger.json`; every pending (ignored) spec must
//! fail on plumb's behaviour (`SPEC-RED:`), never on test plumbing (`HARNESS:`). A pending spec that
//! passes must be promoted (its marker line deleted) in the change that made it pass. Specs listed
//! under `promoted` are a ratchet: they may never become pending again.

use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Ledger {
    schema_version: String,
    phases: BTreeMap<String, Phase>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Phase {
    total: usize,
    specs: Vec<String>,
    promoted: Vec<String>,
}

fn run_self(args: &[&str]) -> String {
    let exe = std::env::current_exe().expect("current test binary");
    let out = Command::new(exe)
        .args(args)
        .output()
        .expect("re-run the spec binary");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn listed(args: &[&str]) -> BTreeSet<String> {
    run_self(args)
        .lines()
        .filter_map(|l| l.strip_suffix(": test"))
        .map(str::to_string)
        .collect()
}

fn phase_of(name: &str) -> Option<&str> {
    name.split_once("::")
        .map(|(p, _)| p)
        .filter(|p| p.starts_with("phase"))
}

/// Captured output of each failed test, keyed by test name.
fn failures(run: &str) -> BTreeMap<String, String> {
    let mut out: BTreeMap<String, String> = BTreeMap::new();
    let mut current: Option<String> = None;
    for line in run.lines() {
        if let Some(name) = line
            .strip_prefix("---- ")
            .and_then(|l| l.strip_suffix(" stdout ----"))
        {
            current = Some(name.to_string());
            out.entry(name.to_string()).or_default();
        } else if line == "failures:" || line.starts_with("test result:") {
            current = None;
        } else if let Some(name) = &current {
            let text = out.entry(name.clone()).or_default();
            text.push_str(line);
            text.push('\n');
        }
    }
    out
}

#[test]
fn pending_specs_are_red_for_the_right_reason_and_denominators_are_frozen() {
    let ledger: Ledger =
        serde_json::from_str(include_str!("ledger.json")).expect("ledger.json is strict JSON");
    assert_eq!(ledger.schema_version, "plumb.spec_ledger/v0");

    let all = listed(&["--list"]);
    let pending = listed(&["--list", "--ignored"]);
    for name in &pending {
        assert!(
            phase_of(name).is_some(),
            "`{name}` is ignored but is not a phased spec"
        );
    }

    let mut by_phase: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for name in &all {
        if let Some(phase) = phase_of(name) {
            by_phase.entry(phase).or_default().insert(name.as_str());
        }
    }
    let frozen: BTreeSet<&str> = ledger.phases.keys().map(String::as_str).collect();
    let present: BTreeSet<&str> = by_phase.keys().copied().collect();
    assert_eq!(present, frozen, "spec phases changed");
    for (phase, frozen) in &ledger.phases {
        let have = &by_phase[phase.as_str()];
        let want: BTreeSet<&str> = frozen.specs.iter().map(String::as_str).collect();
        assert_eq!(
            frozen.total,
            frozen.specs.len(),
            "{phase}: ledger total disagrees with its spec list"
        );
        assert_eq!(
            have.len(),
            frozen.total,
            "{phase}: the spec denominator changed"
        );
        assert_eq!(*have, want, "{phase}: specs were added, removed or renamed");
        let promoted: BTreeSet<&str> = frozen.promoted.iter().map(String::as_str).collect();
        assert_eq!(
            promoted.len(),
            frozen.promoted.len(),
            "{phase}: duplicate promoted entries"
        );
        for name in &promoted {
            assert!(
                want.contains(name),
                "{phase}: promoted `{name}` is not one of its specs"
            );
            assert!(
                !pending.contains(*name),
                "{phase}: `{name}` was promoted and is pending again: a promoted spec may never be demoted"
            );
        }
    }

    let run = run_self(&["--ignored", "--test-threads=1"]);
    let failed = failures(&run);
    let mut problems = Vec::new();
    for name in &pending {
        match failed.get(name) {
            None => problems.push(format!(
                "`{name}` passes while pending: delete its marker line to promote it"
            )),
            Some(text) if text.contains("HARNESS:") => {
                problems.push(format!("`{name}` has a broken fixture:\n{text}"))
            }
            Some(text) if !text.contains("SPEC-RED:") => {
                problems.push(format!("`{name}` is red for the wrong reason:\n{text}"))
            }
            Some(_) => {}
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n\n"));

    for (phase, frozen) in &ledger.phases {
        let open = pending
            .iter()
            .filter(|n| phase_of(n) == Some(phase.as_str()))
            .count();
        println!(
            "{phase}: {} specs, {open} pending, {} passing, {} ratcheted",
            frozen.total,
            frozen.total - open,
            frozen.promoted.len()
        );
    }
}
