use plumb::check::{MemoryStore, Report, check_with_modules};
use plumb::domain::{Disposition, RefusalReason};
use plumb::syntax::{
    diag::Code,
    span::{FileId, SourceFile},
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

const PRELUDE: &str = "import matrix_data (obs)
import calibration (outside_shift as external_alias)
";

const COMPARISONS: &str = r#"
theory fixed { predict signal = 1 }
compare reference: obs ~ fixed accept chi2 <= 1 by gaussian_ldlt
compare joint_case: obs, probe ~ fixed accept chi2 <= 1 by gaussian_ldlt
"#;

fn pin(store: &mut MemoryStore, path: &str, json: Value) -> String {
    let bytes = json.to_string().into_bytes();
    let sha = format!("{:x}", Sha256::digest(&bytes));
    store.insert_path(path, &sha, bytes);
    sha
}

fn check(includes: &[&str], clause: &str, entry: &str) -> Report {
    let mut store = MemoryStore::default();
    let axes = pin(
        &mut store,
        "axis.json",
        json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "axis",
            "items": [{"id": "row", "role": "signal", "unit": "1", "coordinate": "0"}]
        }),
    );
    pin(
        &mut store,
        "values.json",
        json!({
            "schema_version": "plumb.table/v1",
            "id": "values",
            "axis_manifest_sha256": &axes,
            "columns": ["x"],
            "rows": [{"label": "row", "values": {"x": "1"}}]
        }),
    );
    pin(
        &mut store,
        "cov.json",
        json!({
            "schema_version": "plumb.matrix/v1",
            "id": "cov",
            "axis_manifest_sha256": &axes,
            "labels": ["row"],
            "entries": [["1"]],
            "includes": includes
        }),
    );
    let matrix_data = format!(
        r#"
import calibration (outside_shift as source_alias)
role signal: Dimensionless
assumption stat.local_prior: StatisticalModel
nuisance local_shift: Dimensionless ~ gaussian(sigma = 1) assuming stat.local_prior
nuisance non_gaussian: Dimensionless ~ published_limit(level = 0.95)
nuisance no_sigma: Dimensionless ~ gaussian()
bounded envelope: abs(delta) <= 1
artifact ax: Axes from "axis.json"
artifact values: Table from "values.json" axes ax
artifact cov: Matrix from "cov.json" axes ax {clause}
measurement obs: Vector[ax, Dimensionless] {{
  value values["x"]
  noise gaussian(cov = cov)
}}
"#
    );
    let calibration = r#"
assumption stat.external_prior: StatisticalModel
nuisance outside_shift: Dimensionless ~ gaussian(sigma = 2) assuming stat.external_prior
"#;
    let modules = BTreeMap::from([
        (
            "matrix_data".into(),
            SourceFile::with_id(FileId(1), "matrix_data.plumb", matrix_data),
        ),
        (
            "calibration".into(),
            SourceFile::with_id(FileId(2), "calibration.plumb", calibration),
        ),
    ]);
    check_with_modules(&[SourceFile::new("entry.plumb", entry)], &modules, &store)
}

#[test]
fn json_only_names_feed_joint_overlap_and_assumption_ledger() {
    for (name, imported) in [
        ("local_shift", "import matrix_data (local_shift as reuse)"),
        (
            "calibration.outside_shift",
            "import calibration (outside_shift as reuse)",
        ),
        (
            "source_alias",
            "import calibration (outside_shift as reuse)",
        ),
    ] {
        let entry = format!(
            r#"
import matrix_data (obs, signal)
{imported}
measurement probe: signal = 1 +- 1 {{ shared reuse along 1 }}
{COMPARISONS}
"#
        );
        let report = check(&[name], "", &entry);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let reference = &report.findings["reference"];
        assert_eq!(reference.disposition.class_key(), "compared");
        let premise = if name == "local_shift" {
            "stat.local_prior"
        } else {
            "stat.external_prior"
        };
        assert!(reference.assumptions.assumptions.contains_key(premise));
        let disposition = &report.findings["joint_case"].disposition;
        assert!(
            matches!(disposition, Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence, detail, ..
        } if detail.contains("already includes") && detail.contains("reuse")),
            "{disposition:?}"
        );
    }
}

#[test]
fn json_only_names_refuse_same_observation_sharing_across_aliases() {
    let entry = r#"
import matrix_data (ax, values, cov, local_shift as local_alias)
import calibration (outside_shift as external_alias)

measurement duplicated: Vector[ax, Dimensionless] {
  value values["x"]
  noise gaussian(cov = cov)
  shared local_alias along 1
  shared external_alias along 1
}
"#;
    let report = check(&["local_shift", "calibration.outside_shift"], "", entry);
    assert_eq!(report.diagnostics.len(), 2, "{:?}", report.diagnostics);
    for alias in ["local_alias", "external_alias"] {
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| { d.code == Code::NuisanceDoubleCounted && d.message.contains(alias) }),
            "{:?}",
            report.diagnostics
        );
    }
}

#[test]
fn json_only_local_name_stays_bound_to_the_matrix_module() {
    let entry = format!(
        r#"
import matrix_data (obs, signal)
nuisance local_shift: Dimensionless ~ gaussian(sigma = 1)
measurement probe: signal = 1 +- 1 {{ shared local_shift along 1 }}
{COMPARISONS}
"#
    );
    let report = check(&["matrix_data.local_shift"], "", &entry);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(
        report.findings["joint_case"].disposition.class_key(),
        "compared"
    );
    assert!(
        report.findings["reference"]
            .assumptions
            .assumptions
            .contains_key("stat.local_prior")
    );
}

#[test]
fn json_and_plumb_includes_must_name_the_same_canonical_set() {
    let tags = ["calibration.outside_shift", "local_shift"];
    let report = check(&tags, "includes local_shift, source_alias", PRELUDE);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);

    let report = check(&tags, "includes source_alias", PRELUDE);
    assert_eq!(report.diagnostics.len(), 1, "{:?}", report.diagnostics);
    assert_eq!(report.diagnostics[0].code, Code::CovarianceIncludesMismatch);
}

#[test]
fn matrix_json_names_must_resolve_to_gaussian_nuisances() {
    for (name, code) in [
        ("missing_shift", Code::UnresolvedName),
        ("envelope", Code::BoundedInCovariance),
        ("external_alias", Code::UnresolvedName),
        ("non_gaussian", Code::UnresolvedName),
        ("no_sigma", Code::UnresolvedName),
    ] {
        let report = check(&[name], "", PRELUDE);
        assert_eq!(report.diagnostics.len(), 1, "{:?}", report.diagnostics);
        assert_eq!(report.diagnostics[0].code, code);
        assert!(report.diagnostics[0].message.contains(name));
    }
}
