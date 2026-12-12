use super::cli;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;
use tempfile::tempdir;

const SOURCE: &str = r#"
theory light_time {
  param offset in [-1, 1]
  predict gravity.ppn_gamma_minus_one = offset assuming regime.ppn_metric
}

audit mechanism: light_time against std.gravity.cassini {
  free offset
}

audit null: light_time against std.gravity.cassini {
  fix offset = 0
}

audit independent_null: light_time against std.gravity.cassini {
  fix offset = 0
}

audit excluded: light_time against std.gravity.cassini {
  published fit illustrative_fit
  fix offset = 1e-4
}
"#;

fn run(root: &Path, args: &[&str]) -> Value {
    let output = cli(root, args);
    assert!(
        output.status.success(),
        "{:?}: {} {}",
        args,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

fn refuses(root: &Path, args: &[&str], why: &str) {
    let output = cli(root, args);
    assert!(!output.status.success(), "{args:?}");
    let body = format!(
        "{} {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(body.contains(why), "{body}");
}

#[test]
fn named_file_checks_keep_independent_expectations_outside_the_referee() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("lab.plumb"),
        "role signal\nmeasurement reading: signal = 0 +- 1\nscope lab.test { check left: reading accept chi2 <= 1 }\n").unwrap();
    let source = "theory trial { predict signal = 0 }\nclaim identity: 1 == 2 expect conditional_result by exact_rational\naudit run: trial against lab.test\n";
    let write = |source: &str| {
        fs::write(root.join("trial.plumb"), source).unwrap();
        plumb::runner::lock_dir(root).unwrap();
    };
    write(source);
    let scoped = || {
        run(
            root,
            &[
                "audit",
                "trial.plumb",
                "--case",
                "run",
                "--locked",
                "--json",
            ],
        )
    };
    let control = scoped();
    assert_eq!(control["audit_summary"]["empirical"], "agreement");
    assert!(control["findings"].get("identity").is_none());
    let checked = run(root, &["check", "trial.plumb", "--locked", "--json"]);
    assert_eq!(checked["expectations"]["identity"], false);
    assert_eq!(checked["audit_summary"]["empirical"], "agreement");
    assert_eq!(scoped(), control);
    let denied = cli(
        root,
        &[
            "check",
            "trial.plumb",
            "--locked",
            "--deny",
            "conflict",
            "--json",
        ],
    );
    assert_eq!(denied.status.code(), Some(1));
    refuses(root, &["validate", ".", "--json"], "identity");
    let saved = run(
        root,
        &[
            "check",
            "trial.plumb",
            "--locked",
            "--out",
            "saved",
            "--json",
        ],
    );
    assert_eq!(saved["envelope"]["audit"]["entry_checks"], true);
    let replay = run(
        root,
        &["replay", "saved", "--target", "trial.plumb", "--json"],
    );
    assert_eq!(replay["scientific"], json!([]));
    let many = format!("{source}audit twin: trial against lab.test\n");
    write(&many);
    refuses(root, &["validate", ".", "--json"], "identity");
    write(&many.replace("1 == 2", "1 == 1"));
    run(root, &["validate", ".", "--json"]);
}

#[test]
fn discovery_and_execution_agree_across_cached_cases() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("test.plumb"), SOURCE).unwrap();
    let list = run(root, &["experiments", "test.plumb", "--json"]);
    assert_eq!(list.as_array().unwrap().len(), 4);
    assert_eq!(list[0]["free"], json!(["offset"]));
    assert_eq!(list[1]["fixed"], json!({"offset":"0"}));
    assert_eq!(list[3]["published_fit"], "illustrative_fit");
    refuses(root, &["check", "test.plumb"], "--case");
    refuses(
        root,
        &["audit", "test.plumb", "--case", "missing"],
        "mechanism",
    );
    refuses(
        root,
        &[
            "audit",
            "test.plumb",
            "--case",
            "null",
            "--fix",
            "override.json",
        ],
        "--fix",
    );
    let probe = |case: &str| run(root, &["audit", "test.plumb", "--case", case, "--json"]);
    let point = probe("null");
    let finding = &point["findings"]["std.gravity.cassini::cassini"];
    assert_eq!(
        finding["measures"]["chi2_min"],
        json!({"lo":"441/529","hi":"441/529"})
    );
    assert_eq!(point["audit_summary"]["experiment"]["name"], "null");
    assert_eq!(
        point["audit_summary"]["tested_domain"]["fixed"],
        list[1]["fixed"]
    );
    let other = probe("independent_null");
    assert_eq!(
        other["audit_summary"]["experiment"]["name"],
        "independent_null"
    );
    assert_eq!(point["findings"], other["findings"]);
    assert_eq!(probe("null"), point);
    let excluded = probe("excluded");
    assert_eq!(
        excluded["audit_summary"]["experiment"]["published_fit"],
        "illustrative_fit"
    );
    assert_eq!(
        excluded["findings"]["std.gravity.cassini::cassini"]["disposition"]["outcome"]["outcome"],
        "conflict"
    );
    let mechanism = probe("mechanism");
    assert_eq!(
        mechanism["audit_summary"]["experiment"]["free_parameters"],
        json!(["offset"])
    );
    assert_eq!(
        mechanism["audit_summary"]["tested_domain"]["fixed"],
        json!({})
    );
    for command in ["goals", "axioms"] {
        run(
            root,
            &[command, "test.plumb", "--case", "excluded", "--json"],
        );
    }
}

#[test]
fn witness_is_pinned_and_must_agree_with_fixed_coordinates() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let write = |bytes: &str, path: &str| {
        let hash = format!("{:x}", Sha256::digest(bytes.as_bytes()));
        let body = SOURCE.split("audit mechanism").next().unwrap();
        let text = format!(
            "{body}\naudit at_zero: light_time against std.gravity.cassini {{\n  fix offset = 0\n  witness from \"{path}\" sha256 \"{hash}\"\n}}\n"
        );
        fs::write(root.join("test.plumb"), text).unwrap();
        fs::write(root.join("seed.json"), bytes).unwrap();
        hash
    };
    let hash = write(r#"{"offset":"0"}"#, "seed.json");
    let check = ["check", "test.plumb", "--json"];
    let result = run(root, &check);
    assert_eq!(
        result["audit_summary"]["experiment"]["witness_sha256"],
        hash
    );
    fs::write(root.join("seed.json"), "{}").unwrap();
    refuses(root, &check, "SHA-256");
    write(r#"{"offset":"1e-4"}"#, "seed.json");
    refuses(root, &check, "disagrees");
    write(r#"{"offset":"0","offset":"0"}"#, "seed.json");
    refuses(root, &check, "duplicate");
    write("{}", "../seed.json");
    refuses(root, &check, "seed.json");
}

#[test]
fn experiment_freedom_excludes_singletons_and_explicit_restrictions() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let source = SOURCE.split("audit mechanism").next().unwrap().replace(
        "offset in [-1, 1]",
        "offset in [-1, 1]\n  param zero in [0, 1 - 1]",
    );
    fs::write(
        root.join("test.plumb"),
        format!(
            "{source}\naudit profile: light_time against std.gravity.cassini {{ free offset }}\n\
        audit explicit: light_time against std.gravity.cassini {{ fix offset = 0 }}\n\
        audit bad: light_time against std.gravity.cassini {{ free offset\n free zero }}\n"
        ),
    )
    .unwrap();
    for (name, free) in [("profile", json!(["offset"])), ("explicit", json!([]))] {
        let result = run(root, &["audit", "test.plumb", "--case", name, "--json"]);
        let summary = &result["audit_summary"];
        assert_eq!(summary["experiment"]["free_parameters"], free);
        assert_eq!(summary["tested_domain"]["singletons"]["zero"], "0");
    }
    refuses(
        root,
        &["audit", "test.plumb", "--case", "bad", "--json"],
        "zero",
    );
}

#[test]
fn repeated_witness_coordinates_need_certified_equality_in_compatible_units() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("measure.plumb"),
        "role length: m\nmeasurement distance: length = 1000 +- 1 m\nscope lab.distance { check ruler: distance accept chi2 <= 1 }\n").unwrap();
    let write = |value: &str| {
        let bytes = json!({"distance_param": value}).to_string();
        let hash = format!("{:x}", Sha256::digest(bytes.as_bytes()));
        fs::write(root.join("seed.json"), bytes).unwrap();
        fs::write(root.join("trial.plumb"),format!(
            "theory model {{ param distance_param in [0,2] km predict length = distance_param }}\n\
            audit point: model against lab.distance {{\n  fix distance_param = 1 km\n  witness from \"seed.json\" sha256 \"{hash}\"\n}}\n"
        )).unwrap();
        plumb::runner::lock_dir(root).unwrap();
    };
    let args = [
        "audit",
        "trial.plumb",
        "--case",
        "point",
        "--locked",
        "--json",
    ];
    for equivalent in ["1 km", "1000 m", "(1 + 1) * 500 m"] {
        write(equivalent);
        let summary = &run(root, &args)["audit_summary"];
        assert_eq!(summary["empirical"], "agreement");
        assert_eq!(summary["tested_domain"]["fixed"]["distance_param"], "1 km");
    }
    for invalid in [
        "999 m",
        "1000 s",
        "1 km + 1 s",
        "1 / 0 * 1 km",
        "1000.0000000000000001 m",
    ] {
        write(invalid);
        refuses(root, &args, "disagrees");
    }
}

#[test]
fn invalid_experiments_cannot_silently_change_the_profile() {
    let dir = tempdir().unwrap();
    for (from, to, why) in [
        ("free offset", "free other", "other"),
        ("free offset", "free offset\n  fix offset = 1", "duplicate"),
        ("audit null:", "audit mechanism:", "duplicate audit"),
        (
            "free offset",
            "witness from \"a.json\" sha256 \"unknown\"",
            "digest",
        ),
    ] {
        fs::write(dir.path().join("test.plumb"), SOURCE.replace(from, to)).unwrap();
        refuses(
            dir.path(),
            &["audit", "test.plumb", "--case", "mechanism", "--json"],
            why,
        );
    }
}
