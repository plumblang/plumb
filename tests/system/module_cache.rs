#![cfg_attr(not(unix), allow(unused_imports))]

use crate::write_tower;
use plumb::runner::modules::{CheckCache, ModuleStats};
use plumb::runner::{
    AuditSelection, BUILD_ID, CheckRun, RunOptions, lock_dir, memo::mac, run_audit_in, run_check_in,
};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::tempdir;

fn check(target: &Path, cache: &mut CheckCache) -> CheckRun {
    let options = RunOptions {
        cache: false,
        ..RunOptions::default()
    };
    run_check_in(target, options, cache).unwrap()
}

fn uncached(target: &Path) -> CheckRun {
    check(target, &mut CheckCache::default())
}

fn edit(path: &Path, from: &str, to: &str) {
    let text = fs::read_to_string(path).unwrap();
    assert!(text.contains(from), "{from:?} not in {}", path.display());
    fs::write(path, text.replacen(from, to, 1)).unwrap();
}

fn stats(reused: usize, checked: usize, obligations_reused: usize) -> ModuleStats {
    ModuleStats {
        reused,
        checked,
        obligations_reused,
        replays_reused: 0,
    }
}

/// The derivation tower audit with a second theory identical to `running_vacuum`.
fn write_twin_tower(root: &Path) -> PathBuf {
    let target = write_tower(root).join("audit.plumb");
    let source = fs::read_to_string(&target).unwrap();
    let theory = &source[source.find("theory running_vacuum {").unwrap()..];
    let theory = &theory[..=theory.find("\n}").unwrap() + 1];
    let twin = theory.replacen("running_vacuum", "running_vacuum_twin", 1);
    fs::write(&target, format!("{source}\n{twin}\n")).unwrap();
    target
}

#[test]
fn checked_modules_follow_interfaces_and_never_change_results() {
    let tmp = tempdir().unwrap();
    let audit = write_tower(tmp.path()).join("audit.plumb");
    let dir = audit.parent().unwrap();
    let mut cache = CheckCache::in_memory();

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
        "upstream premise a claim proves without restating it",
        "action.plumb",
        "rvm_e2(z, om, nu) > 0",
        "rvm_e2(z, om, nu) > 0.5",
        stats(0, 1, 1),
    );
    step(
        "comment in the checked module's own source",
        "background.plumb",
        "-- Comoving distance",
        "-- The comoving distance",
        stats(0, 1, 1),
    );
}

#[test]
fn failing_upstream_verdicts_are_reused_only_as_failures() {
    let tmp = tempdir().unwrap();
    let audit = write_tower(tmp.path()).join("audit.plumb");
    let dir = audit.parent().unwrap();
    // The premise, and so the claim that proves what it states, no longer holds on the box.
    edit(
        &dir.join("action.plumb"),
        "rvm_e2(z, om, nu) > 0",
        "rvm_e2(z, om, nu) > 2",
    );
    let mut cache = CheckCache::in_memory();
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
    let audit = write_tower(tmp.path()).join("audit.plumb");
    uncached(&audit)
        .report
        .audit_summary
        .as_ref()
        .map(|s| s.status)
}

const ASSUMES_Q: &str = "import up\n\nclaim z: 3 == 3\n  assuming math.q\n  by exact_rational\n";

/// Upstream claims and fits whose verdict or ledger depends on declarations the importer adds,
/// each with an importer that leaves them out.
type Workspace = (
    &'static str,
    &'static [(&'static str, &'static str)],
    &'static str,
);

const ADVERSARIAL: &[Workspace] = &[
    (
        "entry scope orders an upstream claim after a failing check",
        &[
            (
                "up.plumb",
                "claim x: 1 + 1 == 2\n  discharges math.q\n  by exact_rational\n\nassumption math.q: MathematicalPremise \"One plus one is two.\"\n  states 1 + 1 == 2\n",
            ),
            (
                "main.plumb",
                "import up\n\nclaim y: 2 == 3\n  by exact_rational\n\nscope s {\n  check y\n  check up.x after y\n}\n\nclaim z: 3 == 3\n  assuming math.q\n  by exact_rational\n",
            ),
        ],
        ASSUMES_Q,
    ),
    (
        "sibling refutes a premise an upstream claim assumes",
        &[
            (
                "up.plumb",
                "assumption math.p: MathematicalPremise \"Two equals three.\"\n  states 2 == 3\n\nclaim x: 1 + 1 == 2\n  discharges math.q\n  assuming math.p\n  by exact_rational\n\nassumption math.q: MathematicalPremise \"One plus one is two.\"\n  states 1 + 1 == 2\n",
            ),
            (
                "side.plumb",
                "import up\n\nclaim y: 2 == 3\n  discharges math.p\n  by exact_rational\n",
            ),
            (
                "main.plumb",
                "import up\nimport side\n\nclaim z: 3 == 3\n  assuming math.q\n  by exact_rational\n",
            ),
        ],
        ASSUMES_Q,
    ),
    (
        "entry refutes a premise an upstream claim assumes",
        &[
            (
                "up.plumb",
                "assumption math.p: MathematicalPremise \"Two equals three.\"\n  states 2 == 3\n\nclaim x: 1 + 1 == 2\n  discharges math.q\n  assuming math.p\n  by exact_rational\n\nassumption math.q: MathematicalPremise \"One plus one is two.\"\n  states 1 + 1 == 2\n",
            ),
            (
                "main.plumb",
                "import up\n\nclaim y: 2 == 3\n  discharges math.p\n  by exact_rational\n\nclaim z: 3 == 3\n  assuming math.q\n  by exact_rational\n",
            ),
        ],
        ASSUMES_Q,
    ),
    (
        "sibling discharger rests on a calibration",
        &[
            (
                "up.plumb",
                "assumption math.p: MathematicalPremise \"Two equals two.\"\n  states 2 == 2\n\nclaim x: 1 + 1 == 2\n  discharges math.q\n  assuming math.p\n  by exact_rational\n\nassumption math.q: MathematicalPremise \"One plus one is two.\"\n  states 1 + 1 == 2\n",
            ),
            (
                "side.plumb",
                "import up\n\nassumption calibration.r: CalibrationAndInstrument \"A calibration the discharging claim rests on.\"\n\nclaim y: 2 == 2\n  discharges math.p\n  assuming calibration.r\n  by exact_rational\n",
            ),
            (
                "main.plumb",
                "import up\nimport side\n\nclaim z: 3 == 3\n  assuming math.q\n  by exact_rational\n",
            ),
        ],
        ASSUMES_Q,
    ),
    (
        "entry correlates the data of two pinned upstream fits",
        &[
            ("up.plumb", PINNED_FITS),
            (
                "main.plumb",
                "import up\n\ncorrelated pair: source.p, later cov 0.5 mag^2\ntheory point { predict phot.magnitude = 2 mag }\ncompare uses: stacked.p ~ point accept chi2 <= 100 by gaussian_ldlt\n",
            ),
        ],
        "import up\n\ntheory point { predict phot.magnitude = 2 mag }\ncompare uses: stacked.p ~ point accept chi2 <= 100 by gaussian_ldlt\n",
    ),
    (
        "entry definition sets the covariance of an upstream joint fit",
        &[
            ("up.plumb", JOINT_FIT),
            (
                "main.plumb",
                "import up\n\ndef k = 0.5 mag^2\ncorrelated pair: prior, later cov k\ntheory point { predict phot.magnitude = 2 mag }\ncompare uses: original.p ~ point accept chi2 <= 100 by gaussian_ldlt\n",
            ),
        ],
        "import up\n\ndef k = -0.5 mag^2\ncorrelated pair: prior, later cov k\ntheory point { predict phot.magnitude = 2 mag }\ncompare uses: original.p ~ point accept chi2 <= 100 by gaussian_ldlt\n",
    ),
];

const JOINT_FIT: &str = r#"role phot.magnitude: mag
artifact params: Axes from "params.json"
artifact joint_rows: Axes from "joint_rows.json"
artifact joint_design: CSV layout matrix from "joint.csv" axes params, joint_rows
measurement prior: phot.magnitude {value 0 mag noise gaussian(sigma = 1 mag)}
measurement later: phot.magnitude {value 4 mag noise gaussian(sigma = 1 mag)}
fit original: prior, later ~ linear(joint_design)
  emit (p: phot.magnitude = q["p"])
  accept chi2 <= 10
  by validated_gls
"#;

const PINNED_FITS: &str = r#"role phot.magnitude: mag
artifact prior_rows: Axes from "prior.json"
artifact later_rows: Axes from "later.json"
artifact params: Axes from "params.json"
artifact prior_design: CSV layout matrix from "prior.csv" axes params, prior_rows
artifact later_design: CSV layout matrix from "later.csv" axes params, later_rows
measurement prior: phot.magnitude {value 0 mag noise gaussian(sigma = 1 mag)}
measurement later: phot.magnitude {value 4 mag noise gaussian(sigma = 1 mag)}
fit source: prior ~ linear(prior_design)
  valid p in [-1 mag, 5 mag]
  emit (p: phot.magnitude = q["p"])
  by validated_gls
fit stacked: later ~ linear(later_design)
  pin p from source.p
  emit (p: phot.magnitude = q["p"])
  accept chi2 <= 8
  by validated_gls
"#;

fn write_workspace(root: &Path, files: &[(&str, &str)], benign: &str) -> PathBuf {
    fs::create_dir_all(root).unwrap();
    let axis = |ids: &[&str]| {
        let items: Vec<_> = ids
            .iter()
            .map(|id| serde_json::json!({"id": id, "role": "phot.magnitude", "unit": "mag", "coordinate": ""}))
            .collect();
        serde_json::json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "manifest",
            "items": items,
        })
        .to_string()
    };
    for (name, ids) in [
        ("prior.json", &["prior"][..]),
        ("later.json", &["later"]),
        ("params.json", &["p"]),
        ("joint_rows.json", &["prior", "later"]),
    ] {
        fs::write(root.join(name), axis(ids)).unwrap();
    }
    fs::write(root.join("prior.csv"), "1\n").unwrap();
    fs::write(root.join("later.csv"), "1\n").unwrap();
    fs::write(root.join("joint.csv"), "1,1\n").unwrap();
    for (name, text) in files {
        fs::write(root.join(name), text).unwrap();
    }
    fs::write(root.join("benign.plumb"), benign).unwrap();
    lock_dir(root).unwrap();
    root.join("main.plumb")
}

#[test]
fn importer_declarations_reach_reused_upstream_results() {
    for (label, files, benign) in ADVERSARIAL {
        let tmp = tempdir().unwrap();
        let main = write_workspace(tmp.path(), files, benign);
        let benign = tmp.path().join("benign.plumb");
        let expected = uncached(&main).report;
        let shared = |report: &plumb::check::Report| {
            let mut findings = report.findings.clone();
            findings.retain(|name, _| name == "z" || name == "uses");
            findings
        };
        assert_ne!(
            shared(&expected),
            shared(&uncached(&benign).report),
            "{label}: the importer's declarations must change a verdict or ledger"
        );
        // Upstream results reused from a benign importer, then from this one, and the reverse.
        let mut cache = CheckCache::in_memory();
        check(&benign, &mut cache);
        assert_eq!(
            check(&main, &mut cache).report,
            expected,
            "{label}: after benign"
        );
        assert_eq!(check(&main, &mut cache).report, expected, "{label}: warm");
        let mut cache = CheckCache::in_memory();
        assert_eq!(check(&main, &mut cache).report, expected, "{label}: cold");
        assert_eq!(
            check(&benign, &mut cache).report,
            uncached(&benign).report,
            "{label}: benign after"
        );
        assert_eq!(
            check(&main, &mut cache).report,
            expected,
            "{label}: rewarmed"
        );
        // The same entry file rewritten in place, then restored.
        let original = fs::read_to_string(&main).unwrap();
        fs::write(&main, fs::read_to_string(&benign).unwrap()).unwrap();
        lock_dir(tmp.path()).unwrap();
        assert_eq!(
            check(&main, &mut cache).report,
            uncached(&main).report,
            "{label}: rewritten"
        );
        fs::write(&main, original).unwrap();
        lock_dir(tmp.path()).unwrap();
        assert_eq!(
            check(&main, &mut cache).report,
            expected,
            "{label}: restored"
        );
    }
}

#[test]
fn entry_claims_and_comparisons_keep_upstream_results() {
    let tmp = tempdir().unwrap();
    let (_, files, benign) = ADVERSARIAL[1];
    let main = write_workspace(tmp.path(), files, benign);
    let mut cache = CheckCache::in_memory();
    assert_eq!(check(&main, &mut cache).report, uncached(&main).report);
    let warm = check(&main, &mut cache);
    assert_eq!(warm.modules.checked, 0);
    assert!(warm.modules.reused > 0);
    edit(
        &main,
        "claim z: 3 == 3",
        "def w(a) = a + 1\n\nclaim z: w(3) == 4",
    );
    let added = check(&main, &mut cache);
    assert!(
        added.modules.checked > 0,
        "a new entry name changes the context"
    );
    assert_eq!(added.report, uncached(&main).report);
    edit(&main, "claim z: w(3) == 4", "claim z: w(3) == 5");
    let edited = check(&main, &mut cache);
    assert_eq!(edited.modules.checked, 0);
    assert_eq!(edited.report, uncached(&main).report);
    edit(&main, "def w(a) = a + 1", "def w(a) = a + 2");
    let redefined = check(&main, &mut cache);
    assert!(
        redefined.modules.checked > 0,
        "an entry definition is part of the context"
    );
    assert_eq!(redefined.report, uncached(&main).report);
    edit(&main, "import side\n", "");
    let unimported = check(&main, &mut cache);
    assert!(
        unimported.modules.checked > 0,
        "dropping a sibling changes the context"
    );
    assert_eq!(unimported.report, uncached(&main).report);
}

#[test]
fn audits_reuse_upstream_results_only_within_their_selection() {
    let tmp = tempdir().unwrap();
    let target = write_twin_tower(tmp.path());
    let file = |name: &str, json: &str| {
        let path = tmp.path().join(name);
        fs::write(&path, json).unwrap();
        path
    };
    let near = file(
        "near.json",
        r#"{"little_h": "0.7", "om": "0.3", "nu": "0"}"#,
    );
    let far = file(
        "far.json",
        r#"{"little_h": "0.7", "om": "0.3", "nu": "0.001"}"#,
    );
    let flat = file("flat.json", r#"{"nu": "0"}"#);
    let tilted = file("tilted.json", r#"{"nu": "0.001"}"#);
    let rest = file("rest.json", r#"{"little_h": "0.7", "om": "0.3"}"#);
    let selections: [(Option<&str>, Option<&Path>, Option<&Path>); 7] = [
        (None, None, None),
        (Some("running_vacuum_twin"), None, None),
        (None, Some(&near), None),
        (None, Some(&far), None),
        (None, None, Some(&flat)),
        (None, None, Some(&tilted)),
        (None, Some(&rest), Some(&flat)),
    ];
    let audit = |(theory, witness, fix): (Option<&str>, Option<&Path>, Option<&Path>),
                 cache: &mut CheckCache| {
        run_audit_in(
            &target,
            AuditSelection {
                theory: Some(theory.unwrap_or("running_vacuum")),
                scope: None,
                witness,
            },
            RunOptions {
                fix,
                cache: false,
                ..RunOptions::default()
            },
            cache,
        )
        .unwrap()
    };
    let mut cache = CheckCache::in_memory();
    let mut expected = Vec::new();
    for selection in selections {
        let cold = audit(selection, &mut cache);
        assert_eq!(cold.modules.reused, 0, "{selection:?} shares a key");
        assert!(cold.modules.checked > 0, "{selection:?}");
        let report = audit(selection, &mut CheckCache::default()).report;
        assert_eq!(cold.report, report, "{selection:?} cold");
        expected.push(report);
    }
    for (selection, report) in selections.into_iter().zip(&expected) {
        let warm = audit(selection, &mut cache);
        assert_eq!(warm.modules.checked, 0, "{selection:?}");
        assert!(warm.modules.obligations_reused > 0, "{selection:?}");
        assert_eq!(&warm.report, report, "{selection:?} warm");
    }
    let checked = check(&target, &mut cache);
    assert!(checked.modules.checked > 0, "a check is another selection");
    assert_eq!(checked.report, uncached(&target).report);
    assert_eq!(audit(selections[0], &mut cache).report, expected[0]);
}

#[test]
fn baseline_replays_are_reused_only_for_an_identical_replay_program() {
    let tmp = tempdir().unwrap();
    let target = write_twin_tower(tmp.path());
    let near = tmp.path().join("near.json");
    fs::write(&near, r#"{"little_h": "0.7", "om": "0.3", "nu": "0"}"#).unwrap();
    let fixed = tmp.path().join("fixed.json");
    fs::write(&fixed, r#"{"nu": "0.001"}"#).unwrap();
    let selections: [(&str, Option<&Path>, Option<&Path>); 4] = [
        ("running_vacuum", None, None),
        ("running_vacuum_twin", None, None),
        ("running_vacuum", Some(&near), None),
        ("running_vacuum", None, Some(&fixed)),
    ];
    let audit = |(theory, witness, fix): (&str, Option<&Path>, Option<&Path>),
                 cache: &mut CheckCache| {
        run_audit_in(
            &target,
            AuditSelection {
                theory: Some(theory),
                scope: None,
                witness,
            },
            RunOptions {
                fix,
                cache: false,
                ..RunOptions::default()
            },
            cache,
        )
        .unwrap()
    };
    let mut cache = CheckCache::in_memory();
    for (index, selection) in selections.into_iter().enumerate() {
        let run = audit(selection, &mut cache);
        assert_eq!(
            run.modules.replays_reused,
            usize::from(index > 0),
            "{selection:?}"
        );
        assert_eq!(
            run.report,
            audit(selection, &mut CheckCache::default()).report,
            "{selection:?}"
        );
    }
    edit(
        &tmp.path().join("cosmology/derivation_tower/audit.plumb"),
        "(1 + rvm_chi(0, zl, om, nu) / rvm_chi(zl, zs, om, nu))",
        "(1 + rvm_chi(0, zl, om, nu) / rvm_chi(zl, zs, om, nu) + 0 * nu)",
    );
    for selection in selections {
        let run = audit(selection, &mut cache);
        assert_eq!(
            run.modules.replays_reused,
            usize::from(selection != selections[0]),
            "an edited candidate definition is part of the replay program: {selection:?}"
        );
        assert_eq!(
            run.report,
            audit(selection, &mut CheckCache::default()).report,
            "{selection:?}"
        );
    }
}

#[test]
fn representative_examples_check_identically_with_shared_checked_modules() {
    use crate::support::fixtures::{REPRESENTATIVE_EXAMPLES, examples_dir};
    let root = examples_dir();
    let targets: Vec<PathBuf> = REPRESENTATIVE_EXAMPLES
        .iter()
        .map(|rel| root.join(rel))
        .collect();
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    let expected: Vec<_> = std::thread::scope(|scope| {
        let handles: Vec<_> = targets
            .chunks(targets.len().div_ceil(workers))
            .map(|chunk| {
                scope.spawn(move || chunk.iter().map(|t| uncached(t).report).collect::<Vec<_>>())
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect()
    });
    let reusing = [
        "cosmology/derivation_tower/audit.plumb",
        "cosmology/cmb_firas_distortions.plumb",
    ];
    let growth = REPRESENTATIVE_EXAMPLES
        .iter()
        .position(|rel| *rel == "cosmology/derivation_tower/growth_audit.plumb")
        .map(|i| &expected[i].findings)
        .unwrap();
    assert!(
        ["growth_desi", "shear_s8"]
            .iter()
            .all(|b| growth.contains_key(&format!("running_vacuum_growth_checks::{b}"))),
        "{:?}",
        growth.keys()
    );
    assert!(
        !growth.contains_key("running_vacuum_growth_checks::global_joint"),
        "without Lean the growth block is blocked, so no joint block is formed"
    );
    let mut cache = CheckCache::in_memory();
    for pass in ["cold", "warm"] {
        for ((rel, target), expected) in REPRESENTATIVE_EXAMPLES.iter().zip(&targets).zip(&expected)
        {
            let run = check(target, &mut cache);
            assert_eq!(&run.report, expected, "{pass}: {rel}");
            if pass == "warm" && reusing.contains(rel) {
                assert!(
                    run.modules.obligations_reused > 0,
                    "{rel}: {:?}",
                    run.modules
                );
            }
        }
    }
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

    fn checked_modules(cache: &Path) -> Vec<PathBuf> {
        entries(cache, "plumb.checked_module/v1")
    }

    fn body(path: &Path) -> serde_json::Value {
        serde_json::from_slice(&fs::read(path).unwrap()[32..]).unwrap()
    }

    fn forge(
        cache: &Path,
        path: &Path,
        purpose: &str,
        change: impl FnOnce(&mut serde_json::Value),
    ) {
        let key: [u8; 32] = fs::read(cache.join("certificates/key"))
            .unwrap()
            .try_into()
            .unwrap();
        let mut value = body(path);
        change(&mut value);
        let bytes = serde_json::to_vec(&value).unwrap();
        let name = path.file_name().unwrap().to_str().unwrap();
        let mut file = mac(&key, &format!("{purpose}-{name}"), &bytes).to_vec();
        file.extend(bytes);
        fs::write(path, file).unwrap();
    }

    type Forgery = fn(&mut serde_json::Value);

    #[test]
    fn checked_modules_are_authenticated_and_receipts_identical_cold_warm_uncached() {
        let tmp = tempdir().unwrap();
        let root = tmp.path().join("ws");
        let audit = write_tower(&root).join("audit.plumb");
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
        let [checked] = checked_modules(&cache).try_into().unwrap();
        let stored = fs::read(&checked).unwrap();
        assert_eq!(body(&checked)["build_id"], BUILD_ID);
        assert_eq!(run("warm", &[]), cold);
        assert_eq!(fs::read(&checked).unwrap(), stored);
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
        fs::write(&checked, &tampered).unwrap();
        assert_eq!(run("tampered", &[]), cold);
        assert_eq!(fs::read(&checked).unwrap(), stored);

        fs::write(&checked, &stored[..stored.len() / 2]).unwrap();
        assert_eq!(run("truncated", &[]), cold);
        assert_eq!(fs::read(&checked).unwrap(), stored);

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
                v["schema_version"] = "plumb.checked_module/v0".into()
            }),
        ];
        for (label, change) in forgeries {
            forge(&cache, &checked, "module", change);
            assert_ne!(fs::read(&checked).unwrap(), stored, "{label}");
            assert_eq!(run(label, &[]), cold, "{label}");
            assert_eq!(fs::read(&checked).unwrap(), stored, "{label}");
        }

        let status = plumb(&root, &cache, &["--json", "cache", "status"]);
        let status: serde_json::Value = serde_json::from_slice(&status.stdout).unwrap();
        let modules = status["buckets"]
            .as_array()
            .unwrap()
            .iter()
            .find(|b| b["name"] == "modules")
            .unwrap();
        assert_eq!(modules["entries"], 2, "the checked module and the std seal");
        assert!(plumb(&root, &cache, &["cache", "clean"]).status.success());
        assert!(!cache.join("modules").exists());
    }

    #[test]
    fn baseline_replays_are_authenticated_and_receipts_identical_to_uncached() {
        use std::os::unix::fs::MetadataExt;
        let tmp = tempdir().unwrap();
        let root = tmp.path().join("ws");
        let audit = write_tower(&root).join("audit.plumb");
        let cache = tmp.path().join("cache");
        let target = audit.to_str().unwrap();
        let mut point = 0;
        // Each run audits a new witness, so no stored audit report answers it.
        let mut run = |label: &str| {
            point += 1;
            let witness = tmp.path().join(format!("{label}.json"));
            fs::write(
                &witness,
                format!(r#"{{"little_h": "0.7", "om": "0.3", "nu": "0.000{point}"}}"#),
            )
            .unwrap();
            let audited = |cache: &Path, out: &str, extra: &[&str]| {
                let out = tmp.path().join(out);
                let mut args = vec![
                    "audit",
                    target,
                    "--witness",
                    witness.to_str().unwrap(),
                    "--out",
                    out.to_str().unwrap(),
                ];
                args.extend(extra);
                let output = plumb(&root, cache, &args);
                (output.status.code(), stable_receipt(&out))
            };
            let uncached = audited(
                &tmp.path().join("unused-cache"),
                &format!("{label}-uncached"),
                &["--no-cache"],
            );
            assert_eq!(audited(&cache, label, &[]), uncached, "{label}");
        };

        run("cold");
        let [replay] = entries(&cache, "plumb.baseline_replay/v1")
            .try_into()
            .unwrap();
        let stored = fs::read(&replay).unwrap();
        let inode = fs::metadata(&replay).unwrap().ino();
        assert_eq!(body(&replay)["build_id"], BUILD_ID);
        run("warm");
        assert_eq!(
            fs::metadata(&replay).unwrap().ino(),
            inode,
            "a reused replay is not written again"
        );

        let mut tampered = stored.clone();
        *tampered.last_mut().unwrap() ^= 1;
        fs::write(&replay, &tampered).unwrap();
        run("tampered");
        assert_eq!(fs::read(&replay).unwrap(), stored);

        fs::write(&replay, &stored[..stored.len() / 2]).unwrap();
        run("truncated");
        assert_eq!(fs::read(&replay).unwrap(), stored);

        let forgeries: [(&str, Forgery); 4] = [
            ("other-build", |v| v["build_id"] = "0.0.0:other".into()),
            ("other-context", |v| {
                v["context_sha256"] = "0".repeat(64).into()
            }),
            ("unknown-field", |v| {
                let findings = v["replay"]["findings"].as_object_mut().unwrap();
                let (_, finding) = findings.iter_mut().next().unwrap();
                finding["unexpected"] = true.into();
            }),
            ("other-schema", |v| {
                v["schema_version"] = "plumb.baseline_replay/v0".into()
            }),
        ];
        for (label, change) in forgeries {
            forge(&cache, &replay, "replay", change);
            assert_ne!(fs::read(&replay).unwrap(), stored, "{label}");
            run(label);
            assert_eq!(fs::read(&replay).unwrap(), stored, "{label}");
        }
        assert!(!tmp.path().join("unused-cache").exists());
    }

    #[test]
    fn adversarial_receipts_and_axioms_are_identical_cold_warm_uncached() {
        for (label, files, benign) in ADVERSARIAL {
            let tmp = tempdir().unwrap();
            let root = tmp.path().join("ws");
            write_workspace(&root, files, benign);
            let cache = tmp.path().join("cache");
            let run = |run: &str, extra: &[&str]| {
                let out = tmp.path().join(run);
                let mut args = vec!["check", "main.plumb", "--out", out.to_str().unwrap()];
                args.extend(extra);
                let check = plumb(&root, &cache, &args);
                let mut args = vec!["--json", "axioms", "main.plumb"];
                args.extend(extra);
                let axioms = plumb(&root, &cache, &args);
                assert!(axioms.status.success(), "{label} {run}: {axioms:?}");
                (
                    check.status.code(),
                    stable_receipt(&out),
                    fs::read(out.join("report.md")).unwrap(),
                    axioms.stdout,
                )
            };
            // Leave checked modules from an importer without the adversarial declarations first.
            assert!(
                plumb(&root, &cache, &["check", "benign.plumb"])
                    .status
                    .success()
            );
            let uncached = run("uncached", &["--no-cache"]);
            assert_eq!(run("cold", &[]), uncached, "{label}: cold");
            assert_eq!(run("warm", &[]), uncached, "{label}: warm");
        }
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
