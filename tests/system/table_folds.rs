use crate::support::fixtures::sha256_hex;
use plumb::check::{MemoryStore, Report, check, check_with_modules};
use plumb::runner::{RunOptions, default_std_root, lock_dir, run_check};
use plumb::syntax::diag::{Code, Severity};
use plumb::syntax::parser::{format, parse};
use plumb::syntax::span::SourceFile;
use serde_json::{Value, json};
use std::fs;
use std::process::Command;
use tempfile::TempDir;

const SOURCE: &str = r#"
role demo.reading: Dimensionless
artifact bins: Axes from "bins.json" rows 60
artifact readings: Table[Dimensionless, Dimensionless] from "readings.json" axes bins rows 60

claim checksum: sum(r in readings, r["v"]) == 1830
  expect conditional_result
  by exact_rational
claim wrong_checksum: sum(r in readings, r["v"]) == 1831
  expect conflict exact_witness
  by exact_rational
claim product: prod(r in readings, r["v"] / r["v"]) == 1
  expect conditional_result
  by exact_rational
claim pair_sum: sum(r in readings, sum(s in readings, r["v"] * s["v"])) == 3348900
  expect conditional_result
  by exact_rational
"#;

struct Fixture {
    dir: TempDir,
    axes: Vec<u8>,
    table: Value,
}

impl Fixture {
    fn new() -> Self {
        let axes = serde_json::to_vec(&json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "synthetic_60",
            "items": (1..=60).map(|i| json!({
                "id": format!("r{i}"), "role": "demo.reading", "unit": "Dimensionless",
                "coordinate": format!("z={i}")
            })).collect::<Vec<_>>()
        }))
        .unwrap();
        let table = json!({
            "schema_version": "plumb.table/v1", "id": "synthetic_60_values",
            "axis_manifest_sha256": sha256_hex(&axes), "columns": ["z", "v"],
            "rows": (1..=60).map(|i| json!({
                "label": format!("r{i}"), "values": {"z": i.to_string(), "v": i.to_string()}
            })).collect::<Vec<_>>()
        });
        let fixture = Self {
            dir: tempfile::tempdir().unwrap(),
            axes,
            table,
        };
        fixture.write(SOURCE);
        fixture
    }

    fn write(&self, source: &str) {
        fs::write(self.dir.path().join("folds.plumb"), source).unwrap();
        fs::write(self.dir.path().join("bins.json"), &self.axes).unwrap();
        fs::write(
            self.dir.path().join("readings.json"),
            serde_json::to_vec(&self.table).unwrap(),
        )
        .unwrap();
    }

    fn store(&self) -> MemoryStore {
        let mut store = MemoryStore::default();
        store.insert_path("bins.json", sha256_hex(&self.axes), self.axes.clone());
        let table = serde_json::to_vec(&self.table).unwrap();
        store.insert_path("readings.json", sha256_hex(&table), table);
        store
    }

    fn check(&self, source: &str) -> Report {
        check(&[SourceFile::new("folds.plumb", source)], &self.store())
    }
}

#[test]
fn artifact_folds_agree_across_pure_library_loaded_cli_and_format() {
    let fixture = Fixture::new();
    let pure = fixture.check(SOURCE);
    assert!(pure.diagnostics.is_empty(), "{:?}", pure.diagnostics);
    assert_eq!(pure.findings.len(), 4);
    for name in ["checksum", "product", "pair_sum"] {
        assert_eq!(
            pure.findings[name].disposition.class_key(),
            "conditional_result"
        );
    }
    assert_eq!(
        pure.findings["wrong_checksum"].disposition.class_key(),
        "conflict"
    );
    assert!(pure.expectations.values().all(|passed| *passed));

    let header = SOURCE.split_once("claim checksum:").unwrap().0;
    let mut library = plumb::syntax::resolve::std_modules();
    library.insert(
        "numeric_data".into(),
        SourceFile::new("numeric_data.plumb", header),
    );
    let entry = SOURCE.replacen(header, "import numeric_data (readings)\n", 1);
    let imported = check_with_modules(
        &[SourceFile::new("entry.plumb", entry)],
        &library,
        &fixture.store(),
    );
    assert!(
        imported.diagnostics.is_empty(),
        "{:?}",
        imported.diagnostics
    );
    assert_eq!(imported.findings, pure.findings);

    lock_dir(fixture.dir.path()).unwrap();
    let path = fixture.dir.path().join("folds.plumb");
    let loaded = run_check(
        &path,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert_eq!(loaded.findings, pure.findings);
    let cli = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .args(["--json", "check"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(
        cli.status.success(),
        "{}",
        String::from_utf8_lossy(&cli.stderr)
    );
    let cli: Report = serde_json::from_slice(&cli.stdout).unwrap();
    assert_eq!(cli.findings, loaded.findings);
    assert_eq!(cli.ir_sha256, loaded.ir_sha256);

    let file = SourceFile::new("folds.plumb", SOURCE);
    let formatted = format(&parse(&file).module, &file);
    fixture.write(&formatted);
    lock_dir(fixture.dir.path()).unwrap();
    let after = run_check(
        &path,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert_eq!(loaded.findings, after.findings);
    assert_eq!(loaded.ir_sha256, after.ir_sha256);
    let docs = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .args(["doc", "language"])
        .output()
        .unwrap();
    assert!(docs.status.success());
    assert!(
        String::from_utf8(docs.stdout)
            .unwrap()
            .contains("Table[Dimensionless, mag]")
    );
    let repeated = run_check(
        &path,
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert_eq!(after.findings, repeated.findings);
    assert_eq!(after.ir_sha256, repeated.ir_sha256);
}

#[test]
fn artifact_fold_bytes_and_pins_are_required_on_every_attempt() {
    let fixture = Fixture::new();
    let mut store = fixture.store();
    store.remove_path("readings.json");
    let report = check(&[SourceFile::new("folds.plumb", SOURCE)], &store);
    assert!(report.findings.is_empty());
    assert!(report.diagnostics.iter().any(|diagnostic| {
        diagnostic.code == Code::InvalidFoldTable
            && diagnostic.severity == Severity::Error
            && diagnostic
                .message
                .contains("requires the pinned table bytes")
    }));
    let mut store = fixture.store();
    let table_sha = store.path_pins()["readings.json"].clone();
    store.remove_bytes(&table_sha);
    let report = check(&[SourceFile::new("folds.plumb", SOURCE)], &store);
    assert!(report.findings.is_empty());
    assert!(report.diagnostics.iter().any(|diagnostic| {
        diagnostic.code == Code::InvalidFoldTable
            && diagnostic.severity == Severity::Error
            && diagnostic
                .message
                .contains("requires the pinned table bytes")
    }));

    lock_dir(fixture.dir.path()).unwrap();
    let path = fixture.dir.path().join("folds.plumb");
    assert!(
        run_check(
            &path,
            RunOptions {
                std_root: default_std_root().as_deref(),
                ..RunOptions::default()
            }
        )
        .is_ok()
    );
    fs::write(fixture.dir.path().join("readings.json"), b"{}").unwrap();
    assert_eq!(
        run_check(
            &path,
            RunOptions {
                std_root: default_std_root().as_deref(),
                ..RunOptions::default()
            }
        )
        .unwrap_err()
        .exit_code(),
        2
    );
    fixture.write(SOURCE);
    assert_eq!(
        run_check(
            &path,
            RunOptions {
                std_root: default_std_root().as_deref(),
                ..RunOptions::default()
            }
        )
        .unwrap()
        .report
        .findings["checksum"]
            .disposition
            .class_key(),
        "conditional_result"
    );
}

#[test]
fn repinning_an_artifact_cannot_hide_row_permutation_or_malformed_columns() {
    let mut fixture = Fixture::new();
    let valid = fixture.table.clone();
    let mut malformed = Vec::new();
    let mut permutation = valid.clone();
    permutation["rows"].as_array_mut().unwrap().swap(0, 1);
    malformed.push(permutation);
    let mut stale_axis = valid.clone();
    stale_axis["axis_manifest_sha256"] = "0".repeat(64).into();
    malformed.push(stale_axis);
    let mut missing = valid.clone();
    missing["rows"][0]["values"]
        .as_object_mut()
        .unwrap()
        .remove("v");
    malformed.push(missing);
    let mut extra = valid.clone();
    extra["rows"][0]["values"]["unexpected"] = "1".into();
    malformed.push(extra);
    let mut duplicate = valid.clone();
    duplicate["columns"] = json!(["v", "v"]);
    malformed.push(duplicate);
    let mut nonnumeric = valid;
    nonnumeric["rows"][59]["values"]["z"] = "NaN".into();
    malformed.push(nonnumeric);
    let mut oversized = fixture.table.clone();
    oversized["rows"][0]["values"]["z"] = "1".repeat(1025).into();
    malformed.push(oversized);
    for table in malformed {
        fixture.table = table;
        let report = fixture.check(SOURCE);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.severity == Severity::Error),
            "{:?}",
            report
        );
        assert!(report.findings.is_empty());
    }
    let inactive = format!(
        "{}\nclaim inactive: (if 1 == 0 then sum(r in readings, r[\"v\"]) else 0) == 0\n  by exact_rational\n",
        SOURCE.split("claim checksum:").next().unwrap()
    );
    let report = fixture.check(&inactive);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == Code::InvalidFoldTable)
    );
    assert!(report.findings.is_empty());
}

#[test]
fn artifact_fold_columns_have_fixed_units_and_preserve_scale() {
    let mut fixture = Fixture::new();
    let source = SOURCE.split("claim checksum:").next().unwrap().replace(
        "Table[Dimensionless, Dimensionless]",
        "Table[km, Dimensionless]",
    );
    let length = format!(
        "{source}\nclaim length: sum(r in readings, r[\"z\"]) == 1830 km\n  by exact_rational\n"
    );
    let report = fixture.check(&length);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(
        report.findings["length"].disposition.class_key(),
        "conditional_result"
    );
    let wrong_scale = fixture.check(&length.replace("1830 km", "1830 m"));
    assert_eq!(
        wrong_scale.findings["length"].disposition.class_key(),
        "conflict"
    );
    let mixed = fixture.check(&length.replace("r[\"z\"]", "r[\"z\"] + r[\"v\"]"));
    assert!(
        mixed
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == Code::DimensionMismatch)
    );
    assert!(mixed.findings.is_empty());

    fixture.table["columns"] = json!(["v", "z"]);
    let mismatched_header = fixture.check(&length);
    assert!(
        mismatched_header
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == Code::DimensionMismatch)
    );
    let reordered =
        fixture.check(&length.replace("Table[km, Dimensionless]", "Table[Dimensionless, km]"));
    assert!(
        reordered.diagnostics.is_empty(),
        "{:?}",
        reordered.diagnostics
    );
    assert_eq!(reordered.findings, report.findings);
}

#[test]
fn empty_typed_table_refuses_even_an_identity_fold() {
    let mut fixture = Fixture::new();
    let mut axes: Value = serde_json::from_slice(&fixture.axes).unwrap();
    axes["items"] = json!([]);
    fixture.axes = serde_json::to_vec(&axes).unwrap();
    fixture.table["rows"] = json!([]);
    fixture.table["axis_manifest_sha256"] = sha256_hex(&fixture.axes).into();
    let report = fixture.check(&SOURCE.replace("rows 60", "rows 0"));
    assert!(report.findings.is_empty());
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.message.contains("requires nonempty rows"))
    );
}

#[test]
fn nested_artifact_folds_share_one_claim_budget() {
    let fixture = Fixture::new();
    let header = SOURCE.split_once("claim checksum:").unwrap().0;
    // 60^4 terms would exceed the per-claim limit, including for a constant body.
    let source = format!(
        "{header}claim too_large: sum(a in readings, sum(b in readings, sum(c in readings, sum(d in readings, 1)))) == 12960000\n  by exact_rational\n"
    );
    for method in ["exact_rational", "interval_enclosure"] {
        let report = fixture.check(&source.replace("exact_rational", method));
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(
            report.findings["too_large"].disposition.class_key(),
            "unresolved"
        );
    }
}

#[test]
fn selectively_imported_fold_uses_its_module_table_and_current_pin() {
    use plumb::check::check_with_modules;
    use plumb::syntax::span::FileId;

    let mut fixture = Fixture::new();
    let module = SourceFile::with_id(FileId(1), "lab.plumb", SOURCE);
    let mut library = plumb::syntax::resolve::std_modules();
    library.insert("lab".to_owned(), module);
    let entry = SourceFile::new(
        "entry.plumb",
        "import lab (checksum as verify)\ntable readings(v)\n  | local_row => 1830\nclaim downstream: 1 == 1 by exact_rational\nscope ordered { check downstream after verify }\n",
    );
    let check_current = |fixture: &Fixture| {
        check_with_modules(std::slice::from_ref(&entry), &library, &fixture.store())
    };
    let first = check_current(&fixture);
    assert!(first.diagnostics.is_empty(), "{:?}", first.diagnostics);
    assert_eq!(
        first.findings["downstream"].disposition.class_key(),
        "conditional_result"
    );
    fixture.table["rows"][0]["values"]["v"] = "2".into();
    let revised = check_current(&fixture);
    assert!(revised.diagnostics.is_empty(), "{:?}", revised.diagnostics);
    assert_ne!(first.ir_sha256, revised.ir_sha256);
    assert_eq!(
        revised.findings["downstream"].disposition.class_key(),
        "blocked"
    );
}

#[test]
fn typed_rows_reject_mixed_axis_units_and_duplicate_row_identity() {
    for duplicate in [false, true] {
        let mut fixture = Fixture::new();
        let mut axis: Value = serde_json::from_slice(&fixture.axes).unwrap();
        let detail = if duplicate {
            axis["items"][1]["id"] = "r1".into();
            fixture.table["rows"][1]["label"] = "r1".into();
            "row labels must be unique"
        } else {
            axis["items"][1]["unit"] = "km".into();
            "row-dependent axis units"
        };
        fixture.axes = serde_json::to_vec(&axis).unwrap();
        fixture.table["axis_manifest_sha256"] = sha256_hex(&fixture.axes).into();
        let report = fixture.check(SOURCE);
        assert!(report.findings.is_empty());
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::InvalidFoldTable && d.message.contains(detail))
        );
    }
}

#[test]
fn sixty_bin_interval_fold_encloses_an_independent_directed_reference() {
    use plumb::evaluate::num::q_from_str;
    let fixture = Fixture::new();
    let header = SOURCE.split_once("claim checksum:").unwrap().0;
    let source = format!(
        r#"{header}
def kernel(x: Dimensionless) = ln(x + 1) + sqrt(x) / pi
claim lower: sum(r in readings, kernel(r["v"])) > 292.53210721381807388 by interval_enclosure
claim upper: sum(r in readings, kernel(r["v"])) < 292.53210721381807389 by interval_enclosure
claim shifted: sum(r in readings, kernel(r["v"])) > 292.53210721381807389 by interval_enclosure
claim domain: sum(r in readings, ln(r["v"] - 1)) > 0 by interval_enclosure
"#
    );
    let report = fixture.check(&source);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for name in ["lower", "upper"] {
        assert_eq!(
            report.findings[name].disposition.class_key(),
            "conditional_result"
        );
    }
    assert_eq!(
        report.findings["shifted"].disposition.class_key(),
        "conflict"
    );
    assert_eq!(
        report.findings["domain"].disposition.class_key(),
        "unresolved"
    );

    // MPFR 4.2.2, 384 bits: round ln(v+1), sqrt(v), additions and accumulation
    // toward each endpoint. Divide by pi rounded in the opposite direction.
    let reference_lo = q_from_str("292.5321072138180738862329941888714714359288179934526944016365569401552087372887884955193399658376896").unwrap();
    let reference_hi = q_from_str("292.5321072138180738862329941888714714359288179934526944016365569401552087372887884955193399658376897").unwrap();
    let measures = &report.findings["lower"].measures;
    let (lo, hi) = measures["value"]
        .as_interval()
        .unwrap()
        .rationals()
        .unwrap();
    assert!(lo <= reference_lo && reference_hi <= hi);
    assert!(hi - lo < q_from_str("0.000000001").unwrap());
}

#[test]
fn interval_fold_type_and_materialization_checks_include_inactive_branches() {
    let mut fixture = Fixture::new();
    let header = SOURCE.split_once("claim checksum:").unwrap().0;
    let source = format!(
        r#"{header}
claim inactive: (if 1 == 0 then sum(r in readings, ln(r["v"])) else 0) == 0 by interval_enclosure
"#
    );
    let mixed = fixture.check(&source.replace(
        "Table[Dimensionless, Dimensionless]",
        "Table[Dimensionless, km]",
    ));
    assert!(mixed.findings.is_empty());
    assert!(
        mixed
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch)
    );
    fixture.table["rows"][59]["values"]["z"] = "1/0".into();
    let malformed = fixture.check(&source);
    assert!(malformed.findings.is_empty());
    assert!(
        malformed
            .diagnostics
            .iter()
            .any(|d| d.code == Code::InvalidFoldTable)
    );
}

#[test]
fn typed_vector_limit_and_guard_use_physical_column_units() {
    let mut fixture = Fixture::new();
    let mut axes: Value = serde_json::from_slice(&fixture.axes).unwrap();
    axes["items"].as_array_mut().unwrap().truncate(1);
    axes["items"][0]["unit"] = "m".into();
    fixture.axes = serde_json::to_vec(&axes).unwrap();
    fixture.table["rows"].as_array_mut().unwrap().truncate(1);
    fixture.table["axis_manifest_sha256"] = sha256_hex(&fixture.axes).into();
    let source = r#"
role demo.reading: m
role demo.input: m
artifact bins: Axes from "bins.json" rows 1
artifact readings: Table[Dimensionless, km] from "readings.json" axes bins rows 1
measurement edge: Vector[bins, m] {
  value readings["v"]
  bounded rounding: abs(delta) <= 1 m along 1
  noise published_limit(confidence = 0.90)
}
rule nonnegative: (demo.input) -> demo.reading
  valid when input >= 0 m
  = input
theory candidate {
  param x: m
  predict demo.input = x
}
compare inside: edge ~ candidate
  at x = 999 m
  by exclusion_contour
compare outside: edge ~ candidate
  at x = 1002 m
  by exclusion_contour
compare crossing: edge ~ candidate
  at x = 1000 m
  by exclusion_contour
compare bad_domain: edge ~ candidate
  at x = -1 m
  by exclusion_contour
"#;
    let report = fixture.check(source);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for (name, class) in [
        ("inside", "compared"),
        ("outside", "conflict"),
        ("crossing", "systematics_limited"),
        ("bad_domain", "blocked"),
    ] {
        let finding = &report.findings[name];
        assert_eq!(finding.disposition.class_key(), class, "{finding:?}");
    }
    let limit = &report.findings["inside"].measures;
    assert_eq!(
        (
            &limit["limit"].as_interval().unwrap().lo[..],
            &limit["limit"].as_interval().unwrap().hi[..]
        ),
        ("999", "1001")
    );
    assert!(matches!(
        &report.findings["bad_domain"].disposition,
        plumb::domain::Disposition::Blocked {
            reason: plumb::domain::RefusalReason::DomainViolation,
            ..
        }
    ));
    let mismatched = fixture.check(&source.replace("Dimensionless, km", "Dimensionless, s"));
    assert!(mismatched.findings.is_empty());
    assert!(
        mismatched
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch)
    );
    let mut other_axis = axes;
    other_axis["id"] = "different_revision".into();
    let alternate = serde_json::to_vec(&other_axis).unwrap();
    let mut store = fixture.store();
    store.insert_path("other.json", sha256_hex(&alternate), alternate);
    let wrong_axis = source.replace(
        "measurement edge: Vector[bins, m]",
        "artifact other: Axes from \"other.json\" rows 1\nmeasurement edge: Vector[other, m]",
    );
    let misaligned = check(&[SourceFile::new("axes.plumb", wrong_axis)], &store);
    assert!(misaligned.findings.is_empty());
    assert!(
        misaligned
            .diagnostics
            .iter()
            .any(|d| d.code == Code::InvalidFoldTable && d.message.contains("same pinned axis"))
    );
}

const MASK_SOURCE: &str = r#"
role demo.reading: Dimensionless
assumption stat.tabulated_ordinate: StatisticalModel "Use each synthetic profile ordinate as the fixed value tabulated at its scan coordinate."
artifact bins: Axes from "bins.json" rows 60
artifact scan: Table[km, Dimensionless] from "readings.json" axes bins rows 60
artifact alias: Table[km, Dimensionless] from "alias.json" axes bins rows 60
inference profile: Vector[bins, Dimensionless] {
  value scan["v"]
  noise none assuming stat.tabulated_ordinate
  derived from benchmark.scan
}
measurement cutoff: Vector[bins, Dimensionless] {
  value 2
  select mask covariate alias["z"] == point
  noise published_limit(confidence = 0.95)
}
compare inside: cutoff ~ profile at point = 1000 m by exclusion_contour
compare outside: cutoff ~ profile at point = 3 km by exclusion_contour
"#;

#[test]
fn typed_covariate_masks_respect_column_units_and_both_observable_operands() {
    let fixture = Fixture::new();
    let mut store = fixture.store();
    let digest = store.path_pins()["readings.json"].clone();
    store.pin_path("alias.json", digest);
    let check_src = |source: &str| check(&[SourceFile::new("scan.plumb", source)], &store);
    let first = check_src(MASK_SOURCE);
    assert!(first.diagnostics.is_empty(), "{:?}", first.diagnostics);
    for (name, class, q) in [("inside", "compared", "1"), ("outside", "conflict", "3")] {
        let f = &first.findings[name];
        assert_eq!(f.disposition.class_key(), class, "{f:?}");
        assert_eq!(f.measures["n_selected"], "1");
        assert_eq!(f.measures["predicted"], q);
    }
    let unspecified =
        check_src(&MASK_SOURCE.replace("  noise none assuming stat.tabulated_ordinate\n", ""));
    assert!(
        unspecified.diagnostics.is_empty(),
        "{:?}",
        unspecified.diagnostics
    );
    for name in ["inside", "outside"] {
        let finding = &unspecified.findings[name];
        assert!(
            matches!(&finding.disposition, plumb::domain::Disposition::Blocked {
            reason: plumb::domain::RefusalReason::UnspecifiedUncertainty, blocked_by: Some(source), ..
        } if source == "profile"),
            "{finding:?}"
        );
    }
    for pred in [
        "alias[\"z\"] == point and alias[\"v\"] > 0",
        "alias[\"z\"] == point and (1 == 1 or alias[\"v\"] < 0)",
        "alias[\"z\"] == point and scan[\"v\"] > 100",
    ] {
        let source = MASK_SOURCE.replace("alias[\"z\"] == point", pred);
        let report = check_src(&source);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for f in report.findings.values() {
            assert!(
                matches!(&f.disposition, plumb::domain::Disposition::Blocked {reason: plumb::domain::RefusalReason::UnconsumedBias, blocked_by:Some(who),..} if who=="cutoff.select"),
                "{f:?}"
            );
        }
    }
    let bare_alias = MASK_SOURCE
        .replace(
            "artifact alias: Table[km, Dimensionless]",
            "artifact alias: Table",
        )
        .replace("alias[\"z\"] == point", "alias[\"v\"] > 100");
    let report = check_src(&bare_alias);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(matches!(
        report.findings["inside"].disposition,
        plumb::domain::Disposition::Blocked {
            reason: plumb::domain::RefusalReason::UnconsumedBias,
            ..
        }
    ));

    let own = MASK_SOURCE
        .replace("value 2", "value scan[\"v\"]")
        .replace("alias[\"z\"] == point", "alias[\"v\"] == 1")
        .replace("cutoff ~ profile", "cutoff ~ flat")
        + "\ntheory flat { predict demo.reading = 0 }\n";
    let report = check_src(&own);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(matches!(
        report.findings["inside"].disposition,
        plumb::domain::Disposition::Blocked {
            reason: plumb::domain::RefusalReason::UnconsumedBias,
            ..
        }
    ));
    for (from, to) in [
        ("1000 m", "1000 s"),
        (
            "alias[\"z\"] == point",
            "alias[\"z\"] == point and (1 == 1 or alias[\"z\"] > 2 s)",
        ),
        (
            "alias[\"z\"] == point",
            "alias[\"z\"] == point and (1 == 1 or alias[\"unknown\"] > 0)",
        ),
    ] {
        let report = check_src(&MASK_SOURCE.replace(from, to));
        assert!(report.findings.is_empty(), "{report:?}");
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::DimensionMismatch),
            "{:?}",
            report.diagnostics
        );
    }
    let mut axis: Value = serde_json::from_slice(&fixture.axes).unwrap();
    axis["id"] = "different scan".into();
    let alternate = serde_json::to_vec(&axis).unwrap();
    store.insert_path("other.json", sha256_hex(&alternate), alternate);
    let source = MASK_SOURCE.replace("measurement cutoff: Vector[bins, Dimensionless]", "artifact other: Axes from \"other.json\" rows 60\nmeasurement cutoff: Vector[other, Dimensionless]");
    let wrong_axis = check(&[SourceFile::new("scan.plumb", source)], &store);
    assert!(wrong_axis.findings.is_empty());
    assert!(
        wrong_axis
            .diagnostics
            .iter()
            .any(|d| d.code == Code::InvalidFoldTable)
    );
}

const MODEL_SCAN: &str = r#"
role demo.reading: Dimensionless
role demo.distance: m
artifact bins: Axes from "bins.json" rows 60
artifact scan: Table[km, Dimensionless] from "readings.json" axes bins rows 60
measurement edge: Vector[bins, Dimensionless] {
  value scan["v"]
  select model coordinate scan["z"] == demo.distance
  noise published_limit(confidence = 0.90)
}
theory base {
  param my_length: m
  predict demo.distance = my_length
  predict demo.reading = 20
}
theory child extends base {
  override predict demo.distance = 9000 m
}
compare matches_request: edge ~ base at my_length = 40 km by exclusion_contour
compare overridden: edge ~ child at my_length = 40 km by exclusion_contour
"#;

#[test]
fn model_coordinate_selects_the_physical_role_even_after_an_override() {
    let fixture = Fixture::new();
    let report = fixture.check(MODEL_SCAN);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for (name, class, distance, limit) in [
        ("matches_request", "compared", "40000", "40"),
        ("overridden", "conflict", "9000", "9"),
    ] {
        let f = &report.findings[name];
        assert_eq!(f.disposition.class_key(), class, "{f:?}");
        assert_eq!(f.measures["limit"], limit);
        assert_eq!(f.measures["n_selected"], "1");
        assert_eq!(f.measures["coordinate.demo.distance"], distance);
        assert_eq!(f.measures["coordinate.demo.distance.unit"], "m");
    }
    let file = SourceFile::new("scan.plumb", MODEL_SCAN);
    let formatted = format(&parse(&file).module, &file);
    assert_eq!(fixture.check(&formatted).findings, report.findings);
    let wrong = fixture.check(&MODEL_SCAN.replace("Table[km,", "Table[s,"));
    assert!(wrong.findings.is_empty());
    assert!(
        wrong
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch)
    );
    for selector in [
        "missing_role",
        "my_length",
        "demo.distance + 0 m",
        "demo.distance and 1 == 1",
    ] {
        let malformed =
            fixture.check(&MODEL_SCAN.replace("== demo.distance", &format!("== {selector}")));
        assert!(malformed.findings.is_empty(), "{selector}: {malformed:?}");
    }
    let off_grid = fixture.check(&MODEL_SCAN.replace("9000 m", "9500 m"));
    let f = &off_grid.findings["overridden"];
    assert_eq!(f.disposition.class_key(), "unassessed", "{f:?}");
    assert_eq!(f.measures["n_selected"], "0");
    let no_role = fixture.check(
        &MODEL_SCAN
            .replace("  predict demo.distance = my_length\n", "")
            .replace("override predict demo.distance", "predict demo.distance"),
    );
    assert!(matches!(
        no_role.findings["matches_request"].disposition,
        plumb::domain::Disposition::Blocked {
            reason: plumb::domain::RefusalReason::MissingBridge,
            ..
        }
    ));
}

#[test]
fn model_coordinate_checks_box_domains_rule_guards_and_endpoint_premises() {
    let fixture = Fixture::new();
    let gaussian = MODEL_SCAN
        .split_once("compare matches_request")
        .unwrap()
        .0
        .replace("published_limit(confidence = 0.90)", "gaussian(sigma = 1)");
    let sweep = format!(
        "{gaussian}\ncompare varying: edge ~ base at my_length in [9 km, 40 km] witness my_length = 20 km accept chi2 <= 1 by consistency_graph\n"
    );
    let report = fixture.check(&sweep);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let f = &report.findings["varying"];
    assert!(
        matches!(&f.disposition, plumb::domain::Disposition::Blocked {reason: plumb::domain::RefusalReason::DomainViolation, blocked_by: Some(role),..} if role=="demo.distance"),
        "{f:?}"
    );
    assert!(!f.measures.contains_key("chi2"));

    let guarded = MODEL_SCAN.replace("role demo.distance: m","role demo.distance: m\nrole demo.input: m\nrule distance_rule: (demo.input) -> demo.distance valid when input <= 10 km = input").replace("predict demo.distance = my_length","predict demo.input = my_length").replace("override predict demo.distance", "predict demo.distance");
    let report = fixture.check(&guarded);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let f = &report.findings["matches_request"];
    assert!(
        matches!(&f.disposition, plumb::domain::Disposition::Blocked {reason: plumb::domain::RefusalReason::DomainViolation,blocked_by:Some(rule), ..} if rule=="distance_rule"),
        "{f:?}"
    );

    let condition = MODEL_SCAN.replace("role demo.distance: m", "role demo.distance: m\nassumption regime.reviewed: RegimeApproximation \"This endpoint needs a reviewed calibration.\"").replace("  value scan", "  conditioned on calibration_model requires regime.reviewed\n  value scan").replace("predict demo.distance = my_length","predict demo.distance = my_length assuming regime.reviewed");
    let report = fixture.check(&condition);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let f = &report.findings["matches_request"];
    assert!(
        matches!(&f.disposition, plumb::domain::Disposition::Blocked {reason: plumb::domain::RefusalReason::IncompatibleConditioning,blocked_by:Some(req), ..} if req=="regime.reviewed"),
        "{f:?}"
    );
    assert!(f.assumptions.assumptions.contains_key("regime.reviewed"));
}

#[test]
fn model_coordinate_refuses_a_same_hash_alias_of_the_response() {
    let fixture = Fixture::new();
    let mut store = fixture.store();
    store.pin_path("alias.json", store.path_pins()["readings.json"].clone());
    let leaked = MODEL_SCAN
        .replace(
            "measurement edge",
            "artifact alias: Table[km, m] from \"alias.json\" axes bins rows 60\nmeasurement edge",
        )
        .replace("coordinate scan[\"z\"]", "coordinate alias[\"v\"]");
    let report = check(&[SourceFile::new("scan.plumb", &leaked)], &store);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for f in report.findings.values() {
        assert!(
            matches!(
                &f.disposition,
                plumb::domain::Disposition::Blocked {
                    reason: plumb::domain::RefusalReason::UnconsumedBias,
                    ..
                }
            ),
            "{f:?}"
        );
    }
}

#[test]
fn model_coordinate_requires_scope_authority_for_its_own_reduction() {
    let fixture = Fixture::new();
    let (declarations, _) = MODEL_SCAN.split_once("theory base").unwrap();
    let referee = format!("{declarations}\nrole demo.input: m\nassumption regime.reviewed: RegimeApproximation\nrule scale_distance: (demo.input) -> demo.distance requires regime.reviewed = input\nscope frozen {{ check selected: edge accept chi2 <= 1 }}")
        .replace("published_limit(confidence = 0.90)", "gaussian(sigma = 1)");
    let candidate = SourceFile::new(
        "entry.plumb",
        r#"
theory proposal {
  param knob: m in [9000 m, 9000 m]
  predict demo.input = knob assuming regime.reviewed
  predict demo.reading = 9
}
"#,
    );
    for authorized in [false, true] {
        let source = if authorized {
            referee.replace("scope frozen {", "scope frozen { allow regime.reviewed")
        } else {
            referee.clone()
        };
        let modules = std::collections::BTreeMap::from([(
            "std.referee".into(),
            SourceFile::with_id(plumb::syntax::span::FileId(1), "std/referee.plumb", &source),
        )]);
        let report = plumb::check::audit_with_modules(
            std::slice::from_ref(&candidate),
            &modules,
            &fixture.store(),
            "proposal",
            "frozen",
            None,
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let f = &report.findings["frozen::selected"];
        if authorized {
            assert_eq!(f.disposition.class_key(), "compared", "{f:?}");
            assert_eq!(f.measures["coordinate.demo.distance"], "9000");
            assert_eq!(f.measures["n_selected"], "1");
        } else {
            assert!(
                matches!(&f.disposition, plumb::domain::Disposition::Blocked {reason: plumb::domain::RefusalReason::IncompatibleConditioning,blocked_by:Some(req), ..} if req=="regime.reviewed"),
                "{f:?}"
            );
        }
    }
}

#[test]
fn inline_and_artifact_table_folds_evaluate_inside_predictions() {
    let source = r#"
role demo.energy : GeV
role demo.scale : Dimensionless
table weights(w, shift)
  | a => 1, 2
  | b => 3, 4
measurement obs_e : demo.energy = 10 +- 0.5 GeV
measurement obs_s : demo.scale = 8 +- 0.2
theory folded {
  param g in [0, 3] GeV
  param s in [0.5, 2]
  def weighted_sum(x : GeV) : GeV = sum(r in weights, r["w"] * x + r["shift"] * 1 GeV)
  def weighted_prod(y : Dimensionless) : Dimensionless = prod(r in weights, y * r["shift"])
  predict demo.energy = weighted_sum(g)
  predict demo.scale = weighted_prod(s)
}
compare pt_ok : obs_e, obs_s ~ folded
  at g = 1 GeV, s = 1
  accept chi2 <= 1
  by gaussian_ldlt
compare pt_bad : obs_e ~ folded
  at g = 0 GeV
  accept chi2 <= 1
  by gaussian_ldlt
compare box_ok : obs_e, obs_s ~ folded
  at g in [0.5, 1.5] GeV, s in [0.5, 1.5]
  accept chi2 <= 1
  by consistency_graph
compare box_bad : obs_e ~ folded
  at g in [2, 3] GeV
  accept chi2 <= 1
  by consistency_graph
"#;
    let file = SourceFile::new("pred_folds.plumb", source);
    let report = check(&[file], &MemoryStore::default());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.findings["pt_ok"].disposition.class_key(), "compared");
    assert_eq!(
        report.findings["pt_bad"].disposition.class_key(),
        "conflict"
    );
    assert_eq!(
        report.findings["box_ok"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        report.findings["box_bad"].disposition.class_key(),
        "conflict"
    );

    // Refusal 1: prod body must be dimensionless (P0301).
    let bad_prod = source.replace(
        "def weighted_prod(y : Dimensionless) : Dimensionless = prod(r in weights, y * r[\"shift\"])",
        "def weighted_prod(y : Dimensionless) : Dimensionless = prod(r in weights, y * r[\"shift\"] * 1 GeV)",
    );
    let bad_prod_report = check(
        &[SourceFile::new("bad_prod.plumb", &bad_prod)],
        &MemoryStore::default(),
    );
    assert!(
        bad_prod_report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch),
        "{:?}",
        bad_prod_report.diagnostics
    );

    // Refusal 2: unknown column in inline table fold (P0301).
    let bad_col = source.replace("r[\"shift\"]", "r[\"missing\"]");
    let bad_col_report = check(
        &[SourceFile::new("bad_col.plumb", &bad_col)],
        &MemoryStore::default(),
    );
    assert!(
        bad_col_report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch),
        "{:?}",
        bad_col_report.diagnostics
    );

    // A typed artifact fold can supply a prediction through a definition.
    let axes = serde_json::to_vec(&json!({
        "schema_version": "plumb.axis_manifest/v1",
        "id": "spec_axes",
        "items": [
            {"id": "a", "role": "demo.total", "unit": "GeV", "coordinate": "i=1"},
            {"id": "b", "role": "demo.total", "unit": "GeV", "coordinate": "i=2"}
        ]
    }))
    .unwrap();
    let table_bytes = serde_json::to_vec(&json!({
        "schema_version": "plumb.table/v1",
        "id": "spec_table",
        "axis_manifest_sha256": sha256_hex(&axes),
        "columns": ["w", "e"],
        "rows": [
            {"label": "a", "values": {"w": "2", "e": "3"}},
            {"label": "b", "values": {"w": "1", "e": "4"}}
        ]
    }))
    .unwrap();
    let mut store = MemoryStore::default();
    store.insert_path("spec.axes.json", sha256_hex(&axes), axes);
    store.insert_path("spec.table.json", sha256_hex(&table_bytes), table_bytes);
    let artifact_src = r#"
artifact spec_axes : Axes from "spec.axes.json" rows 2
artifact spec : Table[Dimensionless, GeV] from "spec.table.json" axes spec_axes rows 2
role demo.total : GeV
theory spectral {
  def total_energy : GeV = sum(r in spec, r["w"] * r["e"])
  predict demo.total = total_energy
}
measurement observed: demo.total = 10 +- 1 GeV
compare check_prediction: observed ~ spectral accept chi2 <= 1
  expect compared by gaussian_ldlt
"#;
    let art_report = check(&[SourceFile::new("art_folds.plumb", artifact_src)], &store);
    assert!(
        art_report.diagnostics.is_empty(),
        "{:?}",
        art_report.diagnostics
    );
    assert_eq!(
        art_report.findings["check_prediction"]
            .disposition
            .class_key(),
        "compared"
    );
    let bare = artifact_src.replace("Table[Dimensionless, GeV]", "Table");
    let report = check(&[SourceFile::new("bare_table.plumb", bare)], &store);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch)
    );
}
