use plumb::check::{MemoryStore, Report, check};
use plumb::domain::{Disposition, Outcome, RefusalReason};
use plumb::evaluate::num::{Q, q_from_str, q_int, q_rat};
use plumb::syntax::diag::Code;
use plumb::syntax::span::SourceFile;
use serde_json::json;
use sha2::{Digest, Sha256};

const SOURCE: &str = r#"
role signal: Dimensionless
artifact row_axes: Axes from "axes.json"
artifact params: Axes from "params.json"
artifact mask: Table from "mask.json" axes row_axes
artifact p: Matrix from "p.json" axes row_axes
artifact c: Matrix from "c.json" axes row_axes
artifact design: CSV layout matrix from "design.csv" axes params, row_axes
measurement observed: Vector[row_axes, Dimensionless] {
  value 1
  noise gaussian(precision = p)
}
measurement covariance_form: Vector[row_axes, Dimensionless] {
  value 1
  noise gaussian(cov = c)
}
measurement selected: Vector[row_axes, Dimensionless] {
  value 1
  noise gaussian(precision = p)
  select mask covariate mask["keep"] == 1
}
measurement rescaled: Vector[row_axes, Dimensionless] {
  value 1
  noise gaussian(precision = p)
  transform x => -2 * x
}
theory zero { predict signal = 0 }
compare pass: observed ~ zero accept chi2 < 9 by gaussian_ldlt
compare graph_pass: observed ~ zero accept chi2 < 9 by consistency_graph
compare conflict: observed ~ zero accept chi2 < 7 by gaussian_ldlt
compare covariance_parity: covariance_form ~ zero accept chi2 < 9 by gaussian_ldlt
compare mask_marginal: selected ~ zero accept chi2 < 4 by gaussian_ldlt
compare transform_parity: rescaled ~ zero accept chi2 < 9 by gaussian_ldlt
fit summary: observed ~ linear(design) as q
  emit (mean: signal = q["mean"])
  view retained(mean)
  accept chi2 < 1/1000
  by validated_gls
compare factor_parity: summary.retained ~ zero accept chi2 < 9 by gaussian_ldlt
"#;

fn fixture(n: usize, precision: Vec<Vec<String>>) -> MemoryStore {
    let mut store = MemoryStore::default();
    let rows: Vec<_> = (0..n).map(|i| format!("r{i}")).collect();
    let axis = |ids: &[String]| {
        json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "test",
            "items": ids.iter().map(|id| json!({
                "id": id, "role": "signal", "unit": "1", "coordinate": ""
            })).collect::<Vec<_>>(),
        })
    };
    let mut insert = |path: &str, data: Vec<u8>| {
        store.insert_path(path, format!("{:x}", Sha256::digest(&data)), data)
    };
    insert("axes.json", axis(&rows).to_string().into_bytes());
    insert(
        "params.json",
        axis(&["mean".into()]).to_string().into_bytes(),
    );
    let csv = vec!["1"; n].join(",") + "\n";
    insert("design.csv", csv.into_bytes());
    insert("mask.json", json!({
        "schema_version": "plumb.table/v1",
        "id": "mask",
        "columns": ["keep"],
            "rows": (0..n).map(|i| json!({"label": rows[i], "values": {"keep": if i == 0 { "1" } else { "0" }}})).collect::<Vec<_>>()
    }).to_string().into_bytes());
    for (file, entries) in [
        ("p.json", precision),
        ("c.json", matrix(n, [["2/7", "-1/7"], ["-1/7", "4/7"]], "1")),
    ] {
        insert(
            file,
            json!({
                "schema_version": "plumb.matrix/v1",
                "id": file,
                "labels": rows,
                "entries": entries
            })
            .to_string()
            .into_bytes(),
        );
    }
    store
}

fn matrix(n: usize, block: [[&str; 2]; 2], diagonal: &str) -> Vec<Vec<String>> {
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| {
                    if i < 2 && j < 2 {
                        block[i][j]
                    } else if i == j {
                        diagonal
                    } else {
                        "0"
                    }
                    .to_owned()
                })
                .collect()
        })
        .collect()
}

fn checked(source: &str, store: &MemoryStore) -> Report {
    let report = check(&[SourceFile::new("precision.plumb", source)], store);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn score(report: &Report, name: &str, value: Q, expected: &str) {
    let finding = &report.findings[name];
    assert_eq!(
        finding.disposition.class_key(),
        expected,
        "{name}: {finding:?}"
    );
    let score = &finding.measures["chi2"];
    let (lo, hi) = match score {
        plumb::domain::Measure::Interval(bound) => bound.rationals().unwrap(),
        plumb::domain::Measure::Text(s) => {
            let scalar = q_from_str(s).unwrap();
            (scalar.clone(), scalar)
        }
    };
    assert!(
        lo <= value && value <= hi,
        "{name}: [{lo}, {hi}] misses {value}"
    );
    assert!(hi - lo < q_rat(1, 100_000), "{name}: {finding:?}");
}

#[test]
fn automatic_methods_preserve_vector_covariance_precision_and_explicit_graph_checks() {
    let store = fixture(2, matrix(2, [["4", "1"], ["1", "2"]], "1"));
    let implicit = SOURCE.replacen(" by gaussian_ldlt", "", 3);
    let report = checked(&implicit, &store);
    assert_eq!(report, checked(SOURCE, &store));
    for id in ["pass", "conflict", "covariance_parity"] {
        assert_eq!(
            report.findings[id].checker_id.as_deref(),
            Some("gaussian_ldlt")
        );
    }
    assert_eq!(
        report.findings["graph_pass"].checker_id.as_deref(),
        Some("consistency_graph")
    );
}

#[test]
fn precision_scores_and_emits_the_same_likelihood_as_covariance() {
    for n in [2, 66] {
        let source = SOURCE
            .replace("< 9", &format!("< {}", n + 7))
            .replace("< 7", &format!("< {}", n + 5));
        let report = checked(
            &source,
            &fixture(n, matrix(n, [["4", "1"], ["1", "2"]], "1")),
        );
        let full = q_int((n + 6) as i128);
        score(&report, "pass", full.clone(), "compared");
        score(&report, "graph_pass", full.clone(), "compared");
        score(&report, "conflict", full.clone(), "conflict");
        score(&report, "covariance_parity", full.clone(), "compared");
        score(&report, "mask_marginal", q_rat(7, 2), "compared");
        score(&report, "transform_parity", full.clone(), "compared");
        score(&report, "factor_parity", full, "compared");
        assert!(
            report.findings["pass"]
                .measures
                .contains_key("input.observed.precision_sha256")
        );
    }
}

#[test]
fn precision_refuses_indefinite_asymmetric_and_misaligned_matrices() {
    let source = SOURCE
        .split("measurement covariance_form")
        .next()
        .unwrap()
        .to_owned()
        + r#"
theory zero { predict signal = 0 }
compare invalid: observed ~ zero accept chi2 < 9 by gaussian_ldlt
"#;
    for n in [2, 66] {
        for block in [[["1", "2"], ["2", "1"]], [["4", "1"], ["0", "2"]]] {
            let report = checked(&source, &fixture(n, matrix(n, block, "1")));
            assert!(
                matches!(
                    report.findings["invalid"].disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::NonPositiveDefiniteCovariance,
                        ..
                    }
                ),
                "{:?}",
                report.findings["invalid"]
            );
        }
    }
    let source = source.replace("Vector[row_axes, Dimensionless]", "signal");
    let report = checked(
        &source,
        &fixture(2, matrix(2, [["4", "1"], ["1", "2"]], "1")),
    );
    assert!(
        matches!(
            report.findings["invalid"].disposition,
            Disposition::Blocked {
                reason: RefusalReason::AxisMismatch,
                ..
            }
        ),
        "{:?}",
        report.findings["invalid"]
    );
}

#[test]
fn precision_requires_one_matrix_argument() {
    let store = fixture(2, matrix(2, [["4", "1"], ["1", "2"]], "1"));
    for (source, code) in [
        (
            SOURCE.replace("precision = p", "precision = 2"),
            Code::DimensionMismatch,
        ),
        (
            SOURCE.replace("precision = p", "precision = p, sigma = 1"),
            Code::DuplicateClause,
        ),
    ] {
        let report = check(&[SourceFile::new("precision.plumb", source)], &store);
        assert!(
            report.diagnostics.iter().any(|diag| diag.code == code),
            "{:?}",
            report.diagnostics
        );
    }
}

#[test]
fn precision_fit_refuses_an_empty_selection() {
    let source = SOURCE
        .replace("mask[\"keep\"] == 1", "mask[\"keep\"] == -1")
        .replace("fit summary: observed", "fit summary: selected");
    let report = checked(
        &source,
        &fixture(2, matrix(2, [["4", "1"], ["1", "2"]], "1")),
    );
    let fit = &report.findings["summary"];
    assert!(
        matches!(&fit.disposition, Disposition::Evaluated {
            outcome: Outcome::Unresolved { detail, .. },
        } if detail == "empty covariance block"),
        "{fit:?}"
    );
}

#[test]
fn correlated_covariance_requires_certifiable_precision_entries() {
    let mut store = MemoryStore::default();
    let mut put = |path: &str, bytes: Vec<u8>| {
        let sha = format!("{:x}", Sha256::digest(&bytes));
        store.insert_path(path, sha.clone(), bytes);
        sha
    };
    let axes = |ids: &[&str]| {
        json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "test",
            "items": ids.iter().map(|id| json!({
                "id": id, "role": "signal", "unit": "1", "coordinate": ""
            })).collect::<Vec<_>>()
        })
        .to_string()
        .into_bytes()
    };
    put("left.json", axes(&["left"]));
    put("right.json", axes(&["right"]));
    let joint_sha = put("joint.json", axes(&["left", "right"]));
    put(
        "cross.json",
        json!({
            "schema_version": "plumb.matrix/v1", "id": "cross",
            "axis_manifest_sha256": joint_sha, "labels": ["left", "right"],
            "entries": [["10/3", "1/10"], ["1/10", "1"]]
        })
        .to_string()
        .into_bytes(),
    );
    put("p.csv", b"0.3\n".to_vec());
    put(
        "p.json",
        json!({
            "schema_version": "plumb.matrix/v1", "id": "precision",
            "labels": ["left"], "entries": [["3/10"]]
        })
        .to_string()
        .into_bytes(),
    );
    let source = r#"
role signal: Dimensionless
artifact left_axis: Axes from "left.json"
artifact right_axis: Axes from "right.json"
artifact joint_axis: Axes from "joint.json"
artifact cross: Matrix from "cross.json" axes joint_axis
artifact p: CSV layout matrix from "p.csv" axes left_axis, left_axis
measurement a: Vector[left_axis, Dimensionless] { value 0 noise gaussian(precision = p) }
measurement b: Vector[right_axis, Dimensionless] { value 0 noise gaussian(sigma = 1) }
correlated pair: a, b cov cross
theory zero { predict signal = 0 }
compare joint: a, b ~ zero accept chi2 < 1 by gaussian_ldlt
"#;
    let exact = source.replace(
        "CSV layout matrix from \"p.csv\" axes left_axis, left_axis",
        "Matrix from \"p.json\" axes left_axis",
    );
    score(&checked(&exact, &store), "joint", q_int(0), "compared");
    let typed = checked(
        &exact.replace("cross: Matrix from", "cross: Matrix[Dimensionless] from"),
        &store,
    );
    assert!(
        matches!(&typed.findings["joint"].disposition, Disposition::Blocked { reason, .. }
            if *reason == RefusalReason::Unsupported),
        "{:?}",
        typed.findings["joint"]
    );
    let report = checked(source, &store);
    let joint = &report.findings["joint"];
    assert!(
        matches!(&joint.disposition, Disposition::Evaluated {
            outcome: Outcome::Unresolved { detail, .. },
        } if detail.contains("precision block enclosed numerically")),
        "{joint:?}"
    );
}

#[test]
fn typed_precision_uses_the_inverse_square_unit_scale() {
    let mut store = MemoryStore::default();
    let axes = json!({
        "schema_version": "plumb.axis_manifest/v1",
        "id": "scalar",
        "items": [{"id": "a", "role": "distance", "unit": "m", "coordinate": ""}],
    });
    let precision = json!({
        "schema_version": "plumb.matrix/v1",
        "id": "p",
        "labels": ["a"],
        "entries": [["4"]]
    });
    for (path, data) in [("axes.json", axes), ("p.json", precision)] {
        let data = data.to_string().into_bytes();
        store.insert_path(path, format!("{:x}", Sha256::digest(&data)), data);
    }
    let source = r#"
role distance: m
artifact rows_axis: Axes from "axes.json"
artifact p: Matrix[km^-2] from "p.json" axes rows_axis
measurement observed: Vector[rows_axis, m] {
  value 1000 m
  noise gaussian(precision = p)
}

theory zero { predict distance = 0 m }
compare score: observed ~ zero accept chi2 == 4 by gaussian_ldlt
"#;
    let report = checked(source, &store);
    score(&report, "score", q_int(4), "compared");
    let wrong = SourceFile::new("wrong.plumb", source.replace("km^-2", "s^-2"));
    let report = check(&[wrong], &store);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch)
    );
}

#[test]
fn typed_covariance_uses_the_square_unit_scale() {
    let mut store = MemoryStore::default();
    let axes = json!({
        "schema_version": "plumb.axis_manifest/v1",
        "id": "scalar",
        "items": [{"id": "a", "role": "distance", "unit": "m", "coordinate": ""}],
    });
    let covariance = json!({
        "schema_version": "plumb.matrix/v1",
        "id": "c",
        "labels": ["a"],
        "entries": [["4"]]
    });
    for (path, data) in [("axes.json", axes), ("c.json", covariance)] {
        let data = data.to_string().into_bytes();
        store.insert_path(path, format!("{:x}", Sha256::digest(&data)), data);
    }
    let source = r#"
role distance: m
artifact rows_axis: Axes from "axes.json"
artifact c: Matrix[km^2] from "c.json" axes rows_axis
measurement observed: Vector[rows_axis, m] {
  value 1000 m
  noise gaussian(cov = c)
}

theory zero { predict distance = 0 m }
compare score: observed ~ zero accept chi2 == 1/4 by gaussian_ldlt
"#;
    let report = checked(source, &store);
    score(&report, "score", q_rat(1, 4), "compared");
    let wrong = SourceFile::new("wrong.plumb", source.replace("km^2", "km"));
    let report = check(&[wrong], &store);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch)
    );
}

#[test]
fn receipt_distinguishes_the_same_matrix_used_as_covariance_and_precision() {
    let store = fixture(2, matrix(2, [["4", "1"], ["1", "2"]], "1"));
    let report = checked(&SOURCE.replace("cov = c", "cov = p"), &store);
    let noise_identity = |name: &str| {
        let Disposition::Evaluated {
            outcome: Outcome::Compared { record },
        } = &report.findings[name].disposition
        else {
            panic!("{:?}", report.findings[name]);
        };
        record.covariance_sha256.as_deref().unwrap()
    };
    assert_ne!(noise_identity("pass"), noise_identity("covariance_parity"));
    assert_eq!(noise_identity("pass"), noise_identity("graph_pass"));
    assert_ne!(noise_identity("pass"), noise_identity("mask_marginal"));
}
