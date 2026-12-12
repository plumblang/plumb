use plumb::check::{MemoryStore, Report, audit_with_modules, check_with_modules};
use plumb::domain::{AuditStatus, Disposition, Finding, RefusalReason};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

const SENSOR: &str = r#"
role lab.signal: Dimensionless
artifact calibration_axis: Axes from "cal.json"
artifact samples: Table[Dimensionless,Dimensionless] from "samples.json" axes calibration_axis
artifact mirror: Table[Dimensionless,Dimensionless] from "copy.json" axes calibration_axis
assumption ontology.instrument: PhysicalOntology "Sensor law."
assumption stat.fit: StatisticalModel "Reported uncertainty."
def reading = sum(r in samples, r["v"])
inference anchor: lab.signal = reading +- 10 {
  assuming stat.fit
  conditioned on physical_model requires ontology.instrument
}
"#;

fn store() -> MemoryStore {
    let mut store = MemoryStore::default();
    for (name, ids) in [
        ("cal.json", &["a", "b"][..]),
        ("rows.json", &["raw"][..]),
        ("next.json", &["later"][..]),
        ("params.json", &["p"][..]),
    ] {
        let items = ids
            .iter()
            .map(|id| {
                serde_json::json!({
                    "id": id, "role": "lab.signal", "unit": "1", "coordinate": ""
                })
            })
            .collect::<Vec<_>>();
        let axis = serde_json::json!({
            "schema_version": "plumb.axis_manifest/v1", "id": name, "items": items
        });
        store.insert_hashed(name, serde_json::to_vec(&axis).unwrap());
    }
    let digest = store.insert_hashed(
        "samples.json",
        br#"{
        "schema_version":"plumb.table/v1","id":"instrument","columns":["v","z"],
        "rows":[{"label":"a","values":{"v":"1","z":"2"}},
                {"label":"b","values":{"v":"3","z":"2"}}]
    }"#
        .as_slice(),
    );
    store.pin_path("copy.json", digest);
    store.insert_hashed("design.csv", b"1\n".as_slice());
    store.insert_hashed("next.csv", b"1\n".as_slice());
    store
}

fn modules(sensor: &str) -> BTreeMap<String, SourceFile> {
    BTreeMap::from([(
        "sensor".into(),
        SourceFile::with_id(FileId(1), "sensor.plumb", sensor),
    )])
}

fn audit(referee: &str, prediction: i32) -> Report {
    let mut library = modules(SENSOR);
    library.insert(
        "referee".into(),
        SourceFile::with_id(FileId(2), "referee.plumb", referee),
    );
    let candidate =
        format!("theory trial {{ predict lab.signal = {prediction} }}\naudit trial against frozen");
    let report = audit_with_modules(
        &[SourceFile::new("candidate.plumb", candidate)],
        &library,
        &store(),
        "trial",
        "frozen",
        None,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn refused(f: &Finding, expected: RefusalReason, by: &str) {
    assert!(
        matches!(&f.disposition, Disposition::Blocked { reason, blocked_by: Some(owner), .. }
        if *reason == expected && owner == by),
        "{f:?}"
    );
    assert!(f.assumptions.contains("ontology.instrument"));
    assert!(f.assumptions.contains("stat.fit"));
    assert!(!f.measures.keys().any(|key| key.starts_with("chi2")));
}

#[test]
fn inline_repetitions_retain_the_same_calibration_as_an_explicit_import() {
    for (table, value) in [
        ("samples", r#"sum(s in data, s["v"])"#),
        ("mirror", r#"sum(s in data, s["v"])"#),
        ("mirror", r#"relay(sum(s in data, s["v"]))"#),
        ("mirror", r#"sum(s in data, relay(s["v"]))"#),
    ] {
        for owner in ["", ", anchor"] {
            let referee = format!(
                r#"
import sensor (lab.signal, {table} as data{owner})
def identity(x) = x
def relay(y) = let t = identity(y) in (2*t + 1 - 1)/2
inference datum: lab.signal = {value} +- 1
scope frozen {{ check result: datum accept chi2 <= 9 }}
"#
            );
            for prediction in [0, 4] {
                let report = audit(&referee, prediction);
                refused(
                    &report.findings["frozen::result"],
                    RefusalReason::CircularCalibration,
                    "anchor",
                );
                assert_eq!(
                    report.audit_summary.unwrap().status,
                    AuditStatus::Incomplete
                );
            }
        }
    }
}

#[test]
fn selecting_a_report_also_finds_an_inline_owner_in_its_own_module() {
    let sensor = r#"
role lab.signal: Dimensionless
table cells(v)
  | first => 1
  | second => 3
assumption ontology.instrument: PhysicalOntology "Sensor law."
assumption stat.fit: StatisticalModel "Reported uncertainty."
def relay(x) = (x + x) / 2
inference anchor: lab.signal = relay(sum(r in cells, r["v"])) +- 10 {
  assuming stat.fit
  conditioned on physical_model requires ontology.instrument
}
measurement reported: lab.signal = sum(s in cells, s["v"]) +- 1
"#;
    let entry = SourceFile::new(
        "entry.plumb",
        "import sensor (lab.signal, reported as datum)
theory trial { predict lab.signal = 0 }
compare result: datum ~ trial accept chi2 <= 9 by gaussian_ldlt",
    );
    let report = check_with_modules(&[entry], &modules(sensor), &MemoryStore::default());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    refused(
        &report.findings["result"],
        RefusalReason::CircularCalibration,
        "anchor",
    );
}

#[test]
fn either_published_endpoint_can_own_or_repeat_an_inline_statistic() {
    for bounds in [
        r#"lower = sum(s in mirror, s["v"]), upper = 6"#,
        r#"lower = 2, upper = sum(s in mirror, s["v"])"#,
    ] {
        let interval = format!("noise published_interval({bounds}, level = 0.9)");
        for (sensor, value, method, reason) in [
            (
                SENSOR.to_owned(),
                interval.clone(),
                "by exclusion_contour",
                RefusalReason::UnspecifiedUncertainty,
            ),
            (
                SENSOR.replace("= reading +- 10 {", &format!("{{ {interval}")),
                r#"value sum(t in samples, t["v"]) noise gaussian(sigma = 1)"#.to_owned(),
                "accept chi2 <= 9 by gaussian_ldlt",
                RefusalReason::CircularCalibration,
            ),
        ] {
            let entry = format!(
                r#"
import sensor (lab.signal, samples, mirror)
assumption stat.local: StatisticalModel "Local uncertainty."
inference datum: lab.signal {{ {value} assuming stat.local }}
theory trial {{ predict lab.signal = 4 }}
compare result: datum ~ trial {method}
"#
            );
            let report = check_with_modules(
                &[SourceFile::new("entry.plumb", entry)],
                &modules(&sensor),
                &store(),
            );
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            refused(&report.findings["result"], reason, "anchor");
        }
    }
}

#[test]
fn other_statistics_and_equal_totals_do_not_inherit_the_calibration() {
    for (value, class, score) in [
        (r#"sum(s in mirror, s["z"])"#, "conflict", "16"),
        (r#"sum(s in mirror, s["v"]) / 4"#, "compared", "1"),
        (r#"sum(s in mirror, s["v"]^2) * 2/5"#, "conflict", "16"),
        (r#"prod(s in mirror, s["v"]) + 1"#, "conflict", "16"),
    ] {
        let entry = format!(
            r#"
import sensor (lab.signal, mirror)
measurement datum: lab.signal = {value} +- 1
theory trial {{ predict lab.signal = 0 }}
compare result: datum ~ trial accept chi2 <= 9 by gaussian_ldlt
"#
        );
        let report = check_with_modules(
            &[SourceFile::new("entry.plumb", entry)],
            &modules(SENSOR),
            &store(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let f = &report.findings["result"];
        assert_eq!(f.disposition.class_key(), class, "{f:?}");
        assert_eq!(f.measures["chi2"], score);
        assert!(f.assumptions.assumptions.is_empty());
    }
}

#[test]
fn pins_alone_keep_possible_matches_before_elaboration() {
    use plumb::syntax::{elab::ArtifactLookup, parser::parse, resolve::resolve_with_witness};
    let mut store = store();
    store.remove_bytes(&store.path_pins()["samples.json"].clone());
    let indexed = SENSOR.replace(r#"sum(r in samples, r["v"])"#, r#"samples[0]["v"]"#);
    for (sensor, value, expected) in [
        (SENSOR, r#"sum(s in mirror, 2 * s["v"]) / 2"#, true),
        (SENSOR, r#"sum(s in mirror, 0.25 * s["v"])"#, false),
        (SENSOR, r#"sum(s in mirror, s["v"]^2) * 2/5"#, false),
        (SENSOR, r#"prod(s in mirror, s["v"]) + 1"#, false),
        (SENSOR, r#"sum(s in mirror, s["v"]) + 1 - 1"#, true),
        (SENSOR, r#"sum(s in mirror, s["z"])"#, false),
        (&indexed, r#"mirror[0]["v"]"#, true),
        (&indexed, r#"mirror[1]["v"]"#, false),
        (
            &SENSOR.replace(
                "mirror: Table[Dimensionless",
                "mirror: Table[4 Dimensionless",
            ),
            r#"sum(s in mirror, s["v"]) / 4"#,
            true,
        ),
    ] {
        let parsed = |file: &SourceFile| {
            let parsed = parse(file);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            parsed.module
        };
        let library = modules(sensor)
            .into_iter()
            .map(|(name, file)| (name, parsed(&file)))
            .collect();
        let entry = SourceFile::new(
            "entry.plumb",
            format!(
                r#"
import sensor (lab.signal, mirror)
measurement datum: lab.signal = {value} +- 1
"#
            ),
        );
        let (p, diagnostics) = resolve_with_witness(
            &[parsed(&entry)],
            &library,
            &Default::default(),
            &mut BTreeMap::new(),
            None,
            ArtifactLookup {
                store: Some(&store),
                sources: &[],
            },
            &Default::default(),
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(p.observables.contains_key("anchor"), expected, "{value}");
        assert_eq!(p.assumptions.contains_key("stat.fit"), expected, "{value}");
    }
}

#[test]
fn a_hidden_repeated_sum_blocks_both_stages_of_a_pinned_fit() {
    for (owner, column) in [("", "v"), (", anchor", "v"), ("", "z")] {
        let referee = format!(
            r#"
import sensor (lab.signal, mirror{owner})
artifact rows_axis: Axes from "rows.json"
artifact params: Axes from "params.json"
artifact design: CSV layout matrix from "design.csv" axes params, rows_axis
inference raw: lab.signal = sum(s in mirror, s["{column}"]) +- 1
fit estimate: raw ~ linear(design)
  emit (out: lab.signal = q["p"])
  by validated_gls
artifact next_rows: Axes from "next.json"
artifact next_design: CSV layout matrix from "next.csv" axes params, next_rows
measurement later: lab.signal = 1 +- 1
fit update: later ~ linear(next_design)
  pin p from estimate.out
  emit (value_out: lab.signal = q["p"])
  by validated_gls
scope frozen {{ check result: update.value_out accept chi2 <= 9 }}
"#
        );
        let report = audit(&referee, 0);
        let f = &report.findings["frozen::result"];
        if column == "v" {
            refused(f, RefusalReason::BlockedByUpstream, "update");
            assert!(report.emitted.is_empty());
        } else {
            assert_eq!(f.disposition.class_key(), "conflict", "{f:?}");
            assert!(f.assumptions.assumptions.is_empty());
            let score = f.measures["chi2"].as_interval().unwrap();
            assert_eq!(score.lo, "25/2");
            assert_eq!(score.hi, "25/2");
            assert_eq!(report.emitted.len(), 4);
            for (key, mean, variance) in [
                ("estimate", "4", "1"),
                ("estimate.out", "4", "1"),
                ("update", "5/2", "1/2"),
                ("update.value_out", "5/2", "1/2"),
            ] {
                let factor = &report.emitted[key];
                assert_eq!(factor.mean[0].lo, mean);
                assert_eq!(factor.mean[0].hi, mean);
                assert_eq!(factor.cov_stat[0][0].lo, variance);
                assert_eq!(factor.cov_stat[0][0].hi, variance);
            }
        }
    }
}
