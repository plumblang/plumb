use crate::support::fixtures::{files_with_extension, read_example, repo_root, sha256_hex};
use plumb::domain::json::parse_json_strict;
use plumb::loader::{LoaderError, generate_lockfile_with_prefix};
use plumb::syntax::ir::{AxesArtifact, MatrixArtifact, TableArtifact};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::{fs, process::Command};

const AXES: &str = r#"{"schema_version":"plumb.axis_manifest/v1","id":"axes","items":[{"id":"a","role":"demo.reading","unit":"Dimensionless","coordinate":"x=1"}]}"#;
const LOOKUP_AXES: &str = r#"{"schema_version":"plumb.axis_manifest/v1","id":"axes","items":[{"id":"a","unit":"Dimensionless","coordinate":"x=1"}]}"#;
const TABLE: &str = r#"{"schema_version":"plumb.table/v1","id":"table","axis_manifest_sha256":"","columns":["reading"],"rows":[{"label":"a","values":{"reading":"1"}}]}"#;
const MATRIX: &str = r#"{"schema_version":"plumb.matrix/v1","id":"matrix","axis_manifest_sha256":"","labels":["a"],"includes":["calibration"],"entries":[["1"]]}"#;

fn read(path: &str) -> Value {
    parse_json_strict(&fs::read(repo_root().join(path)).unwrap(), path).unwrap()
}

fn data_schema(name: &str) -> Value {
    read(&format!("schemas/v1/{name}.schema.json"))
}

pub(super) fn rational_syntax(text: &str) -> bool {
    let natural =
        |s: &str| !s.is_empty() && !s.starts_with('0') && s.bytes().all(|b| b.is_ascii_digit());
    if text == "0" {
        return true;
    }
    let magnitude = text.strip_prefix('-').unwrap_or(text);
    match magnitude.split_once('/') {
        Some((n, d)) => natural(n) && natural(d) && d != "1",
        None => natural(magnitude),
    }
}

// Interpret only the keywords used by these tests. Fail on a new
// keyword or pattern so future constraints cannot silently go untested.
fn matches(value: &Value, schema: &Value, root: &Value) -> bool {
    if let Some(allowed) = schema.as_bool() {
        return allowed;
    }
    let has_type = |ty: &Value| match ty.as_str().unwrap() {
        "object" => value.is_object(),
        "array" => value.is_array(),
        "string" => value.is_string(),
        "number" => value.is_number(),
        "integer" => value.is_i64() || value.is_u64(),
        "null" => value.is_null(),
        other => panic!("unsupported type {other}"),
    };
    schema
        .as_object()
        .unwrap()
        .iter()
        .all(|(key, rule)| match key.as_str() {
            "$schema" | "$id" | "title" | "description" | "$defs" => true,
            "$ref" => {
                let pointer = rule.as_str().unwrap().strip_prefix('#').unwrap();
                matches(value, root.pointer(pointer).unwrap(), root)
            }
            "type" => match rule.as_array() {
                Some(types) => types.iter().any(has_type),
                None => has_type(rule),
            },
            "oneOf" => {
                rule.as_array()
                    .unwrap()
                    .iter()
                    .filter(|branch| matches(value, branch, root))
                    .count()
                    == 1
            }
            "const" => value == rule,
            "enum" => rule.as_array().unwrap().contains(value),
            "required" => rule
                .as_array()
                .unwrap()
                .iter()
                .all(|k| value.get(k.as_str().unwrap()).is_some()),
            "properties" => rule
                .as_object()
                .unwrap()
                .iter()
                .all(|(k, sub)| value.get(k).is_none_or(|v| matches(v, sub, root))),
            "additionalProperties" => value.as_object().is_none_or(|fields| {
                fields
                    .iter()
                    .all(|(k, v)| schema["properties"].get(k).is_some() || matches(v, rule, root))
            }),
            "items" => value
                .as_array()
                .is_none_or(|a| a.iter().all(|v| matches(v, rule, root))),
            "uniqueItems" => {
                !rule.as_bool().unwrap()
                    || value
                        .as_array()
                        .is_none_or(|a| a.iter().enumerate().all(|(i, v)| !a[..i].contains(v)))
            }
            "minItems" => value
                .as_array()
                .is_none_or(|a| a.len() as u64 >= rule.as_u64().unwrap()),
            "minimum" => {
                !value.is_number() || value.as_u64().is_some_and(|n| n >= rule.as_u64().unwrap())
            }
            "maximum" => {
                !value.is_number() || value.as_u64().is_some_and(|n| n <= rule.as_u64().unwrap())
            }
            "pattern" if rule == "^(0|-?[1-9][0-9]*(/([2-9]|[1-9][0-9]+))?)$" => {
                value.as_str().is_some_and(rational_syntax)
            }
            "pattern" => {
                assert_eq!(rule, "^[a-f0-9]{64}$");
                value.as_str().is_some_and(|s| {
                    s.len() == 64
                        && s.bytes()
                            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
                })
            }
            other => panic!("unsupported schema keyword {other}"),
        })
}

#[test]
fn shipped_data_artifacts_match_schemas() {
    let mut schemas = BTreeMap::new();
    for name in ["axis_manifest", "table", "matrix"] {
        let schema = data_schema(name);
        schemas.insert(format!("plumb.{name}/v1"), (schema, 0));
    }
    for dir in ["std/data", "examples"] {
        for path in files_with_extension(&repo_root().join(dir), "json") {
            let label = path.to_string_lossy();
            let artifact = read(&label);
            let version = artifact["schema_version"].as_str();
            // The workspace loader validates Lake manifests separately from numeric data.
            if version.is_none() && path.ends_with("lake-manifest.json") {
                continue;
            }
            let (schema, count) = version
                .and_then(|version| schemas.get_mut(version))
                .unwrap_or_else(|| panic!("{label}: unrecognized data artifact schema"));
            assert!(matches(&artifact, schema, schema), "{label}");
            *count += 1;
        }
    }
    for (name, (_, count)) in schemas {
        assert!(count > 0, "no shipped {name} artifacts were validated");
    }
}

#[test]
fn data_artifact_schema_metadata_round_trips() {
    fn check<T: serde::Serialize + for<'de> serde::Deserialize<'de>>(name: &str, bytes: &str) {
        let schema = data_schema(name);
        let artifact: T = parse_json_strict(bytes.as_bytes(), name).unwrap();
        assert_eq!(serde_json::to_string(&artifact).unwrap(), bytes);

        let mut tagged = serde_json::to_value(&artifact).unwrap();
        tagged["$schema"] = schema["$id"].clone();
        assert!(matches(&tagged, &schema, &schema), "{name}");
        let tagged_bytes = serde_json::to_vec(&tagged).unwrap();
        let artifact: T = parse_json_strict(&tagged_bytes, name).unwrap();
        assert_eq!(serde_json::to_value(&artifact).unwrap(), tagged);
    }

    check::<AxesArtifact>("axis_manifest", AXES);
    check::<AxesArtifact>("axis_manifest", LOOKUP_AXES);
    check::<TableArtifact>("table", TABLE);
    check::<MatrixArtifact>("matrix", MATRIX);
}

#[test]
fn data_artifact_deserializers_require_objects_even_when_called_directly() {
    use plumb::loader::Lockfile;
    use serde::Deserialize;
    let lock = json!({"schema_version":"plumb.lock/v1","modules":{}});
    assert!(Lockfile::deserialize(lock).is_ok());
    assert!(Lockfile::deserialize(json!(["plumb.lock/v1", {}, {}])).is_err());
    assert!(AxesArtifact::deserialize(json!(["plumb.axis_manifest/v1", "axes", []])).is_err());
}

#[test]
fn numeric_artifacts_preserve_raw_digits_and_array_order() {
    let number = "9007199254740993.00000000000000001e-12";
    let axes: AxesArtifact =
        parse_json_strict(LOOKUP_AXES.replace(r#""x=1""#, number).as_bytes(), "axes").unwrap();
    assert_eq!(axes.items[0].coordinate, number);
    let table: TableArtifact =
        parse_json_strict(TABLE.replace(r#""1""#, number).as_bytes(), "table").unwrap();
    assert_eq!(table.rows[0].values["reading"], number);
    let raw = format!(
        r#"{{
        "schema_version":"plumb.matrix/v1","id":"cov","labels":["a","b"],
        "entries":[[{number},"1/3"],[0,2]]
    }}"#
    );
    let matrix: MatrixArtifact = parse_json_strict(raw.as_bytes(), "matrix").unwrap();
    assert_eq!(matrix.entries, [[number, "1/3"], ["0", "2"]]);
}

#[test]
fn plumb_checks_data_artifacts_with_schema_metadata() {
    let dir = tempfile::tempdir().unwrap();
    let data = dir.path().join("data");
    fs::create_dir(&data).unwrap();
    let entry = dir.path().join("desi_bao.plumb");
    fs::write(&entry, read_example("cosmology/desi_bao.plumb")).unwrap();
    let mut axis_sha = String::new();
    for (file, name) in [
        ("desi_bao.axes.json", "axis_manifest"),
        ("desi_bao.table.json", "table"),
        ("desi_bao.cov.json", "matrix"),
        ("desi_bao.template.json", "table"),
    ] {
        let schema = data_schema(name);
        let mut artifact = read(&format!("examples/data/{file}"));
        artifact["$schema"] = schema["$id"].clone();
        if name == "axis_manifest" {
            artifact["items"][0]["object"] = Value::Null;
        } else {
            artifact["axis_manifest_sha256"] = json!(axis_sha);
        }
        assert!(matches(&artifact, &schema, &schema), "{file}");
        let bytes = serde_json::to_vec(&artifact).unwrap();
        if name == "axis_manifest" {
            axis_sha = sha256_hex(&bytes);
        }
        fs::write(data.join(file), bytes).unwrap();
    }
    plumb::runner::lock_dir(dir.path()).unwrap();
    let run = plumb::runner::run_check(&entry, plumb::runner::RunOptions::default()).unwrap();
    assert_eq!(
        run.report.findings["desi_vs_synthetic_template"]
            .disposition
            .class_key(),
        "compared"
    );
}

#[test]
fn data_artifact_schemas_and_loader_agree_on_fields() {
    let dir = tempfile::tempdir().unwrap();
    let root = &dir.path().canonicalize().unwrap();
    fs::write(
        root.join("main.plumb"),
        r#"artifact ax : Axes from "axis_manifest.json"
artifact tab : Table from "table.json" axes ax
artifact mat : Matrix from "matrix.json" axes ax
"#,
    )
    .unwrap();
    let fixtures = [
        (
            "axis_manifest",
            AXES,
            Some("/items/0"),
            "/items/0/coordinate",
            &["/items/0/role"][..],
            &["/items/0/role", "/items/0/object"][..],
        ),
        (
            "table",
            TABLE,
            Some("/rows/0"),
            "/rows/0/values/reading",
            &["/axis_manifest_sha256"][..],
            &["/axis_manifest_sha256", "/columns/0"][..],
        ),
        (
            "matrix",
            MATRIX,
            None,
            "/entries/0/0",
            &["/axis_manifest_sha256", "/includes"][..],
            &[
                "/axis_manifest_sha256",
                "/labels/0",
                "/includes",
                "/includes/0",
            ][..],
        ),
    ];
    for (name, raw, ..) in fixtures {
        fs::write(root.join(format!("{name}.json")), raw).unwrap();
    }
    // The loader accepts empty digest strings. Manifest checks use the pinned bytes.
    assert_eq!(
        generate_lockfile_with_prefix(root, None)
            .unwrap()
            .artifacts
            .len(),
        fixtures.len()
    );

    for (name, raw, nested, numeric, optional, wrong_types) in fixtures {
        let schema = data_schema(name);
        let path = root.join(format!("{name}.json"));
        let check_loader = |bytes: &[u8], expected: &str| {
            fs::write(&path, bytes).unwrap();
            let error = generate_lockfile_with_prefix(root, None).unwrap_err();
            assert!(
                matches!(&error, LoaderError::InvalidDataArtifact { path: bad, detail }
                    if bad == &path && detail.contains(expected)),
                "{name}: expected {expected}, got {error}"
            );
        };
        let check = |invalid: &Value, expected: &str| {
            assert!(!matches(invalid, &schema, &schema), "{name}: {invalid}");
            check_loader(&serde_json::to_vec(invalid).unwrap(), expected);
        };
        let valid: Value = parse_json_strict(raw.as_bytes(), name).unwrap();
        assert!(matches(&valid, &schema, &schema), "{name}");

        let mut flexible = valid.clone();
        *flexible.pointer_mut(numeric).unwrap() = json!(0.125);
        for pointer in optional {
            let (parent, key) = pointer.rsplit_once('/').unwrap();
            flexible
                .pointer_mut(parent)
                .unwrap()
                .as_object_mut()
                .unwrap()
                .remove(key);
        }
        assert!(matches(&flexible, &schema, &schema), "{name}: {flexible}");
        fs::write(&path, serde_json::to_vec(&flexible).unwrap()).unwrap();
        assert_eq!(
            generate_lockfile_with_prefix(root, None)
                .unwrap()
                .artifacts
                .len(),
            fixtures.len()
        );

        let mut invalid_value = valid.clone();
        *invalid_value.pointer_mut(numeric).unwrap() = json!(false);
        check(
            &invalid_value,
            "expected a JSON number or quoted exact value",
        );

        let mut wrong_version = valid.clone();
        wrong_version["schema_version"] = json!("plumb.unknown/v1");
        check(&wrong_version, "schema_version");

        for pointer in std::iter::once("").chain(nested) {
            let object = valid.pointer(pointer).unwrap().as_object().unwrap();
            // Serde's positional order, including fields that may be omitted at the end.
            let order: &[&str] = match (name, pointer) {
                ("axis_manifest", "") => &["schema_version", "id", "items"],
                ("axis_manifest", "/items/0") => &["id", "role", "unit", "coordinate"],
                ("table", "") => &[
                    "schema_version",
                    "id",
                    "axis_manifest_sha256",
                    "columns",
                    "rows",
                ],
                ("table", "/rows/0") => &["label", "values"],
                ("matrix", "") => &[
                    "schema_version",
                    "id",
                    "axis_manifest_sha256",
                    "labels",
                    "includes",
                    "entries",
                ],
                _ => unreachable!(),
            };
            let mut positional = valid.clone();
            *positional.pointer_mut(pointer).unwrap() =
                Value::Array(order.iter().map(|&field| object[field].clone()).collect());
            check(&positional, "expected a JSON object");
            for key in object.keys() {
                let field_pointer = format!("{pointer}/{key}");
                if optional.contains(&field_pointer.as_str()) {
                    continue;
                }
                let mut missing = valid.clone();
                missing
                    .pointer_mut(pointer)
                    .unwrap()
                    .as_object_mut()
                    .unwrap()
                    .remove(key);
                check(&missing, &format!("missing field `{key}`"));
            }
            let mut unknown = valid.clone();
            unknown.pointer_mut(pointer).unwrap()["surprise"] = json!(1);
            check(&unknown, "unknown field `surprise`");
        }

        for pointer in wrong_types.iter().copied().chain(["/$schema"]) {
            let (parent, key) = pointer.rsplit_once('/').unwrap();
            let mut wrong_type = valid.clone();
            let field = wrong_type.pointer_mut(parent).unwrap();
            if field.is_array() {
                field[key.parse::<usize>().unwrap()] = json!(123);
            } else {
                field[key] = json!(123);
            }
            check(&wrong_type, "invalid type");
        }
        let mut null_metadata = valid.clone();
        null_metadata["$schema"] = Value::Null;
        check(&null_metadata, "invalid type");
        if name == "axis_manifest" {
            let mut null_role = valid;
            null_role["items"][0]["role"] = Value::Null;
            check(&null_role, "invalid type");
        }

        // Inspect duplicate keys before decoding to the JSON Schema data model.
        let duplicate = format!(r#"{{"$schema":"first","$schema":"second",{}"#, &raw[1..]);
        check_loader(duplicate.as_bytes(), "duplicate JSON key `$schema`");
        fs::write(path, raw).unwrap();
    }
}

#[test]
fn shipped_lockfiles_match_schema() {
    let schema = read("schemas/v1/lock.schema.json");
    for path in [
        "std/lock.json",
        "examples/plumb.lock",
        "examples/slow/plumb.lock",
    ] {
        let mut lock = read(path);
        assert!(matches(&lock, &schema, &schema), "{path}");
        let module = lock["modules"]
            .as_object_mut()
            .unwrap()
            .values_mut()
            .next()
            .unwrap();
        module["sha256"] = json!("A".repeat(64));
        assert!(!matches(&lock, &schema, &schema), "{path}: malformed hash");
    }
}

#[test]
fn lock_schema_rejects_repeated_axis_roles() {
    let schema = read("schemas/v1/lock.schema.json");
    let mut lock = read("std/lock.json");
    let roles = lock["artifacts"]
        .as_object_mut()
        .unwrap()
        .values_mut()
        .filter_map(|pin| pin.get_mut("axis_roles")?.as_array_mut())
        .find(|roles| !roles.is_empty())
        .unwrap();
    roles.push(roles[0].clone());
    assert!(!matches(&lock, &schema, &schema));
}

#[test]
fn parity_keeps_a_profiled_lower_bound_separate_from_the_cutoff() {
    use plumb::evaluate::num::q_int;
    use plumb::runner::{ParityReport, lock_dir, run_parity};
    let dir = tempfile::tempdir().unwrap();
    let candidate = dir.path().join("candidate.plumb");
    let points = dir.path().join("points.json");
    fs::write(
        dir.path().join("referee.plumb"),
        r#"role r
bounded b: abs(delta) <= inf
measurement positive: r { value 10 noise gaussian(sigma = 1) shared b along 1 }
measurement negative: r { value -10 noise gaussian(sigma = 1) shared b along 1 }
scope frozen {
    alpha 0.05
    check probe: positive, negative accept chi2 <= alpha
}
"#,
    )
    .unwrap();
    fs::write(
        &candidate,
        "import referee\ntheory proposal { predict r = 0 }\n",
    )
    .unwrap();
    lock_dir(dir.path()).unwrap();
    fs::write(&points, "{}").unwrap();
    let report = run_parity(&candidate, None, "proposal", "frozen", &points).unwrap();
    let block = &report.points[0].blocks["frozen::probe"];
    assert_eq!(block.disposition, "conflict");
    assert_eq!(block.chi2_profiled_lo.as_deref(), Some("200"));
    assert!(block.chi2.is_none() && block.log_likelihood.is_none());
    assert!(block.chi2_hi.is_none() && block.log_likelihood_lo.is_none());
    let (lo, hi) = block.chi2_cutoff.as_ref().unwrap().rationals().unwrap();
    assert!(q_int(5) < lo && lo <= hi && hi < q_int(6));
    let json = serde_json::to_value(&report).unwrap();
    let schema = read("schemas/v1/parity.schema.json");
    assert!(matches(&json, &schema, &schema));
    assert_eq!(
        serde_json::from_value::<ParityReport>(json).unwrap(),
        report
    );
}

#[test]
fn live_parity_report_matches_schema() {
    use plumb::evaluate::num::q_rat;
    use plumb::runner::ParityReport;
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("referee.plumb"),
        r#"role demo.reading : Dimensionless
role demo.approx : Dimensionless
measurement obs : demo.reading = 1 +- 1
measurement band : demo.approx = 0 +- 1 {
  bounded offset: abs(delta) <= 1 along 1
}
role demo.edge : m
measurement edge : demo.edge {
  value 2 m
  noise published_limit(confidence = 0.95)
  bounded edge_shift: abs(delta) <= 1 m along 1
}
scope calibration {
  check limit: edge by exclusion_contour
  check reading: obs accept chi2 <= 1
  check bounded_score: band accept chi2 <= 9
  open unmeasured "No observation"
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("candidate.plumb"),
        r#"import referee
theory model {
  param x in [0, 10]
  predict demo.edge = x * 2 m
  predict demo.reading = x
  predict demo.approx = sqrt(2) * x
}
"#,
    )
    .unwrap();
    plumb::runner::lock_dir(dir.path()).unwrap();
    fs::write(dir.path().join("points.json"), r#"[{"x":"1"},{"x":"5"}]"#).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(dir.path())
        .args([
            "parity",
            "candidate.plumb",
            "--json",
            "--theory",
            "model",
            "--scope",
            "calibration",
            "--points",
            "points.json",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut report: Value = parse_json_strict(&output.stdout, "parity stdout").unwrap();
    let schema = read("schemas/v1/parity.schema.json");
    assert!(matches(&report, &schema, &schema), "{report}");
    let typed: ParityReport = parse_json_strict(&output.stdout, "parity stdout").unwrap();
    assert_eq!(serde_json::to_value(&typed).unwrap(), report);
    let bounded = &typed.points[0].blocks["calibration::bounded_score"];
    let bounds = |quantity: &Option<plumb::domain::Measure>| {
        quantity
            .as_ref()
            .unwrap()
            .as_interval()
            .unwrap()
            .rationals()
            .unwrap()
    };
    let (lo, hi) = bounds(&bounded.chi2);
    assert!(lo < hi);
    assert_eq!(
        bounds(&bounded.log_likelihood),
        (hi * q_rat(-1, 2), lo * q_rat(-1, 2))
    );
    let (lo, hi) = bounds(&bounded.predicted);
    assert!(lo < hi);
    assert_eq!(bounds(&bounded.residual), (-hi, -lo));
    assert!(bounded.chi2_hi.is_none() && bounded.log_likelihood_lo.is_none());
    for (point, outcome, lo, hi) in [
        (0, "systematics_limited", "-1", "1"),
        (1, "conflict", "7", "9"),
    ] {
        let contour = &report["points"][point]["blocks"]["calibration::limit"];
        assert_eq!(contour["disposition"], outcome);
        assert_eq!(contour["contour_unit"], "m");
        assert_eq!(contour["excess"], json!({"lo":lo, "hi":hi}));
        assert_eq!(contour["confidence"], "19/20");
        assert!(contour.get("chi2").is_none());
    }
    let block = "/points/1/blocks/calibration::reading";
    assert_eq!(report.pointer(block).unwrap()["disposition"], "conflict");
    for (field, invalid) in [
        ("chi2", json!(16)),
        ("chi2", json!("[1, 2]")),
        ("chi2", json!({"lo":"1","hi":"2","unknown":true})),
        ("chi2_lo", json!("1")),
        ("log_likelihood_hi", json!("-1/2")),
        ("chi2_hi", json!("1.0")),
        ("chi2_cutoff", json!("[5, 6]")),
        ("chi2_profiled_lo", json!({"lo":"1","hi":"2"})),
        ("chi2_no_sys_lo", json!(400)),
        ("chi2_with_sys_hi", json!(null)),
        ("log_likelihood", json!({"lo":"-1"})),
        ("predicted", json!({"lo":"1", "hi":null})),
        ("residual", json!({"lo":0,"hi":1})),
        ("disposition", json!("unknown")),
        ("unexpected", json!(true)),
    ] {
        let mut changed = report.clone();
        changed.pointer_mut(block).unwrap()[field] = invalid;
        assert!(!matches(&changed, &schema, &schema), "{field}");
        if field != "disposition" {
            assert!(
                serde_json::from_value::<ParityReport>(changed).is_err(),
                "{field}"
            );
        }
    }
    report["points"][0].as_object_mut().unwrap().remove("index");
    assert!(!matches(&report, &schema, &schema));
}

#[test]
fn shipped_covariances_are_symmetric_positive_definite() {
    use crate::support::fixtures::std_artifacts;
    use plumb::evaluate::num::{ldlt_factor, q_from_str};
    use plumb::syntax::ir::MatrixArtifact;

    let mut checked = 0;
    let root = repo_root();
    for file in files_with_extension(&root.join("examples/data"), "json") {
        let name = file.file_name().unwrap().to_string_lossy();
        let bytes = fs::read(&file).unwrap();
        let value: Value = parse_json_strict(&bytes, &name).unwrap();
        if value.get("schema_version").and_then(Value::as_str) == Some("plumb.matrix/v1") {
            let matrix: MatrixArtifact = parse_json_strict(&bytes, &name).unwrap();
            let entries: Vec<Vec<_>> = matrix
                .entries
                .iter()
                .map(|row| row.iter().map(|cell| q_from_str(cell).unwrap()).collect())
                .collect();
            assert!(ldlt_factor(&entries).is_some(), "{name} must be SPD");
            checked += 1;
        }
    }
    assert!(checked >= 2);

    let artifacts = std_artifacts();
    for (i, count) in [10, 9, 10, 6, 10, 9, 8, 7].into_iter().enumerate() {
        let path = format!("data/reion_hera_phase2_spw{:02}.cov.json", i + 1);
        let covariance: MatrixArtifact = parse_json_strict(&artifacts[&path], &path).unwrap();
        assert_eq!(covariance.labels.len(), count, "{path}");
        let entries: Vec<Vec<_>> = covariance
            .entries
            .iter()
            .map(|row| row.iter().map(|cell| q_from_str(cell).unwrap()).collect())
            .collect();
        assert!(ldlt_factor(&entries).is_some(), "{path}");
    }
}
