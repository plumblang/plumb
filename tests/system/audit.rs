use crate::support::fixtures::repo_root;
use plumb::catalogue::parse_json_strict;
use plumb::domain::{Disposition, RefusalReason};
use plumb::runner::run_audit;
use serde::Deserialize;
use std::fs;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct BenchmarkManifest {
    schema_version: String,
    cases: Vec<BenchmarkCase>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct BenchmarkCase {
    id: String,
    spec: String,
    obligation: String,
    expected_class: String,
    expected_refusal: Option<RefusalReason>,
}

#[test]
fn benchmark_manifest_matches_every_case_without_silent_skips() {
    let root = repo_root();
    let raw = fs::read(root.join("tests/benchmark/manifest.json")).unwrap();
    let manifest: BenchmarkManifest = parse_json_strict(&raw, "manifest.json").unwrap();
    assert_eq!(manifest.schema_version, "plumb.benchmark_manifest/v0");
    assert!(!manifest.cases.is_empty());

    let mut evaluated = 0usize;
    for case in &manifest.cases {
        let receipt = run_audit(&root.join("catalogue"), &root.join(&case.spec), None)
            .unwrap_or_else(|e| panic!("case `{}` failed to run: {e}", case.id));
        let finding = receipt
            .body
            .findings
            .get(&case.obligation)
            .unwrap_or_else(|| {
                panic!(
                    "case `{}` missing obligation `{}`",
                    case.id, case.obligation
                )
            });
        assert_eq!(
            finding.disposition.class_key(),
            case.expected_class,
            "case `{}`",
            case.id
        );
        if let Some(expected) = case.expected_refusal {
            match &finding.disposition {
                Disposition::Blocked { reason, .. } => {
                    assert_eq!(*reason, expected, "case `{}`", case.id)
                }
                other => panic!("case `{}` expected Blocked, got {other:?}", case.id),
            }
        }
        evaluated += 1;
    }
    assert_eq!(evaluated, manifest.cases.len());
}
