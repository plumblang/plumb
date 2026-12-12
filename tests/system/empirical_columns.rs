use plumb::check::{MemoryStore, Report, audit_with_modules, check_with_modules, prepare};
use plumb::domain::{Disposition, Finding, RefusalReason};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

const CALIBRATION: &str = r#"
role lab.signal: Dimensionless
artifact rows_axis: Axes from "rows.json"
artifact samples: Table[Dimensionless,Dimensionless] from "values.json" axes rows_axis
artifact mirror: Table[Dimensionless,Dimensionless] from "mirror.json" axes rows_axis
def reading = sum(row in samples, row["v"])
def duplicate = sum(row in samples, row["v"])
def copied = sum(row in mirror, row["v"])
def independent = sum(row in samples, row["z"])
assumption ontology.instrument: PhysicalOntology "Sensor law."
assumption stat.fit: StatisticalModel "Independent calibration noise."
inference anchor: lab.signal = reading +- 10 {
  assuming stat.fit
  conditioned on physical_model requires ontology.instrument
}
"#;

const VALUES: &str = r#"{"schema_version":"plumb.table/v1","id":"sample","columns":["v","z"],
"rows":[{"label":"raw","values":{"v":"4","z":"4"}}]}"#;

fn axis(id: &str) -> String {
    format!(
        r#"{{"schema_version":"plumb.axis_manifest/v1","id":"rows","items":[{{"id":"{id}","role":"lab.signal","unit":"1","coordinate":""}}]}}"#
    )
}

fn store() -> MemoryStore {
    let mut store = MemoryStore::default();
    store.insert_hashed("rows.json", axis("raw").into_bytes());
    let digest = store.insert_hashed("values.json", VALUES.as_bytes());
    store.pin_path("mirror.json", digest);
    store
}

fn modules(sources: &[(&str, &str)]) -> BTreeMap<String, SourceFile> {
    sources
        .iter()
        .enumerate()
        .map(|(i, &(name, source))| {
            (
                name.to_owned(),
                SourceFile::with_id(FileId(i as u32 + 1), format!("{name}.plumb"), source),
            )
        })
        .collect()
}

fn probe(imports: &str, prediction: &str) -> SourceFile {
    SourceFile::new(
        "probe.plumb",
        format!(
            r#"
import calibration (lab.signal, {imports})
measurement raw: lab.signal = 0 +- 1
theory trial {{ predict lab.signal = {prediction} }}
compare result: raw ~ trial accept chi2 <= 9 by gaussian_ldlt
"#
        ),
    )
}

fn checked(mut report: Report) -> Finding {
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report.findings.remove("result").unwrap()
}

fn blocked(f: &Finding, expected: RefusalReason, by: &str) {
    assert!(
        matches!(&f.disposition, Disposition::Blocked { reason, blocked_by: Some(owner), .. }
        if *reason == expected && owner == by),
        "{f:?}"
    );
    assert!(f.assumptions.contains("ontology.instrument"), "{f:?}");
    assert!(f.assumptions.contains("stat.fit"), "{f:?}");
    assert!(
        !f.measures.keys().any(|key| key.starts_with("chi2")),
        "{f:?}"
    );
}

#[test]
fn the_same_column_keeps_its_owner_through_reductions_and_qualified_aliases() {
    let library = modules(&[("calibration", CALIBRATION)]);
    for (imports, prediction) in [
        ("duplicate", "duplicate"),
        ("copied as sample", "sample"),
        ("samples as source", r#"sum(r in source, r["v"])"#),
        ("mirror as source", r#"source[0]["v"]"#),
        ("rows_axis", r#"calibration.mirror[0]["v"]"#),
        (
            "samples",
            r#"lookup(r in samples where r["z"] == 4, r["v"])"#,
        ),
    ] {
        for selected in [imports.to_owned(), format!("{imports}, anchor")] {
            let f = checked(check_with_modules(
                &[probe(&selected, prediction)],
                &library,
                &store(),
            ));
            blocked(&f, RefusalReason::UnspecifiedUncertainty, "anchor");
        }
    }
}

#[test]
fn a_new_artifact_in_the_consumer_reaches_the_owner_by_content_alone() {
    let source = CALIBRATION.replace(
        r#"artifact mirror: Table[Dimensionless,Dimensionless] from "mirror.json" axes rows_axis"#,
        "",
    ).replace(r#"def copied = sum(row in mirror, row["v"])"#, "");
    let library = modules(&[("calibration", &source)]);
    for (column, owned) in [("v", true), ("z", false)] {
        let entry = SourceFile::new(
            "probe.plumb",
            format!(
                r#"
import calibration (lab.signal)
artifact local_axis: Axes from "rows.json"
artifact unrelated_name: Table[Dimensionless,Dimensionless] from "mirror.json" axes local_axis
measurement raw: lab.signal = 0 +- 1
theory trial {{ predict lab.signal = sum(r in unrelated_name, r["{column}"]) }}
compare result: raw ~ trial accept chi2 <= 9 by gaussian_ldlt
"#
            ),
        );
        let f = checked(check_with_modules(&[entry], &library, &store()));
        if owned {
            blocked(&f, RefusalReason::UnspecifiedUncertainty, "anchor");
        } else {
            assert_eq!(f.measures["chi2"], "16");
            assert!(!f.assumptions.contains("ontology.instrument"));
        }
    }
}

#[test]
fn equal_values_in_another_column_or_file_do_not_import_the_hidden_owner() {
    let mut store = store();
    store.insert_hashed(
        "mirror.json",
        VALUES.replace("sample", "other").into_bytes(),
    );
    let source = CALIBRATION.replace("+- 10", "+- missing");
    let library = modules(&[("calibration", &source)]);
    for (imports, prediction, status, score) in [
        ("independent", "independent", "conflict", "16"),
        ("samples", r#"samples[0]["z"] / 4"#, "compared", "1"),
        ("copied", "copied", "conflict", "16"),
        ("samples", "len(samples)", "compared", "1"),
    ] {
        let entry = probe(imports, prediction);
        let prepared = prepare(std::slice::from_ref(&entry), &library, &store, None).unwrap();
        let p = &prepared.program.resolved;
        assert!(!p.observables.contains_key("anchor"));
        assert!(!p.assumptions.contains_key("stat.fit"));
        if imports == "copied" {
            assert!(!p.artifacts.contains_key("samples"));
        }
        let f = checked(check_with_modules(&[entry], &library, &store));
        assert_eq!(f.disposition.class_key(), status, "{f:?}");
        assert_eq!(f.measures["chi2"], score);
    }
}

const FIT: &str = r#"
import calibration (lab.signal, rows_axis, copied)
artifact parameters: Axes from "params.json"
artifact design: CSV layout matrix from "design.csv" axes parameters, rows_axis
measurement raw: lab.signal = 0 +- 1
fit multi: raw ~ linear(design) as q
  emit (suspect: lab.signal = q["p"] + copied, clean: lab.signal = q["p"])
  view alias(suspect)
  view good(clean)
  by validated_gls
scope frozen { check result: multi.alias accept chi2 <= 9 }
"#;

const MASK: &str = r#"
import calibration (lab.signal, duplicate)
artifact selection_axis: Axes from "axes.json"
artifact series: CSV[Dimensionless,Dimensionless] layout table labels "id" from "vals.csv" axes selection_axis
def x = duplicate
inference selected: Vector[selection_axis, Dimensionless] {
  value series["reading"]
  select mask covariate series["mask"] > x
  noise gaussian(sigma = 1)
}
scope frozen { check result: selected accept chi2 <= 9 }
"#;

const CANDIDATE: &str = "theory trial { predict lab.signal = 0 }\naudit trial against frozen";

#[test]
fn a_selective_import_cannot_clear_a_mask_or_authorize_a_fit_emission() {
    let mut store = store();
    store.insert_hashed("params.json", axis("p").into_bytes());
    store.insert_hashed("design.csv", b"1\n".as_slice());
    store.insert_hashed("axes.json", axis("a").into_bytes());
    store.insert_hashed("vals.csv", b"id,reading,mask\na,1,5\n".as_slice());
    for (referee, reason, by) in [
        (MASK, RefusalReason::UnspecifiedUncertainty, "anchor"),
        (FIT, RefusalReason::BlockedByUpstream, "multi"),
    ] {
        for selected in [referee.to_owned(), referee.replacen(')', ", anchor)", 1)] {
            let report = audit_with_modules(
                &[SourceFile::new("candidate.plumb", CANDIDATE)],
                &modules(&[("calibration", CALIBRATION), ("referee", &selected)]),
                &store,
                "trial",
                "frozen",
                None,
            );
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            blocked(&report.findings["frozen::result"], reason, by);
            if referee == FIT {
                assert_eq!(
                    report
                        .emitted
                        .keys()
                        .map(String::as_str)
                        .collect::<Vec<_>>(),
                    ["multi.clean", "multi.good"]
                );
            }
        }
    }
}

#[test]
fn an_imported_helper_remains_bound_across_reexports_and_inherited_receivers() {
    let source = CALIBRATION.replace("= reading +-", "= child.estimate +-")
        + r#"
def read(x) = let offset = x in sum(r in samples, r["v"]) + offset
theory base {
  def reduce(x) = x
  def estimate = reduce(0)
}
theory child extends base {
  override def reduce(x) = read(x)
}
"#;
    let relay = r#"
import calibration (mirror as hidden)
def reduce(x) = x + hidden[0]["v"]
theory provider {
  def estimate = reduce(0)
  def spare = hidden[0]["z"]
}
theory inherited extends provider {}
def forwarded = inherited.estimate
"#;
    let library = modules(&[("calibration", &source), ("relay", relay)]);
    let read = |imports: &str, prediction: &str| {
        let entry = probe("rows_axis", prediction);
        SourceFile::new(
            "probe.plumb",
            format!("import relay ({imports})\n{}", entry.text),
        )
    };
    for (imports, prediction) in [
        ("forwarded as out", "out"),
        ("inherited as remote", "remote.estimate"),
    ] {
        let entry = read(imports, prediction);
        let f = checked(check_with_modules(&[entry], &library, &store()));
        blocked(&f, RefusalReason::UnspecifiedUncertainty, "anchor");
    }
    let source = source.replace("+- 10", "+- missing");
    let entry = read("inherited as remote", "remote.spare");
    let library = modules(&[("calibration", &source), ("relay", relay)]);
    let f = checked(check_with_modules(&[entry], &library, &store()));
    assert_eq!(f.measures["chi2"], "16");
}

#[test]
fn selecting_a_different_reduction_does_not_make_its_shared_helper_a_reading() {
    for (body, score) in [("x", "16"), ("x + 1", "25"), ("x / 4", "1")] {
        let source = CALIBRATION.replace("= reading +- 10", "= convert(reading) +- missing")
            + &format!("def convert(x) = {body}\ndef other = convert(independent)\n");
        let library = modules(&[("calibration", &source)]);
        let f = checked(check_with_modules(
            &[probe("other", "other")],
            &library,
            &store(),
        ));
        assert_eq!(f.measures["chi2"], score);
    }
}

#[test]
fn an_ignored_or_cancelled_argument_cannot_hide_a_constant_reading() {
    for body in ["4", "x * 0 + 4", "x - x + 4"] {
        let source = CALIBRATION.replace("= reading +- 10", "= sample(1) +- 10")
            + &format!("def sample(x) = {body}\n");
        let library = modules(&[("calibration", &source)]);
        let f = checked(check_with_modules(
            &[probe("sample", "sample(2)")],
            &library,
            &store(),
        ));
        blocked(&f, RefusalReason::UnspecifiedUncertainty, "anchor");
    }
}

#[test]
fn another_stochastic_reduction_of_the_column_does_not_project_the_hidden_owner() {
    let source = CALIBRATION.replace("+- 10", "+- missing")
        + r#"
measurement other: lab.signal = sum(row in mirror, row["v"]) / 4 +- 1
"#;
    let library = modules(&[("calibration", &source)]);
    let entry = SourceFile::new(
        "probe.plumb",
        "import calibration (lab.signal, other)
theory trial { predict lab.signal = 0 }
compare result: other ~ trial accept chi2 <= 9 by gaussian_ldlt",
    );
    let f = checked(check_with_modules(&[entry], &library, &store()));
    assert_eq!(f.measures["chi2"], "1");
    assert!(!f.assumptions.contains("ontology.instrument"));
}

#[test]
fn interval_endpoints_own_columns_but_noise_scales_and_derived_values_do_not() {
    for bounds in ["lower = reading, upper = 6", "lower = 2, upper = reading"] {
        let source = CALIBRATION.replace(
            "= reading +- 10 {",
            &format!("{{ noise published_interval({bounds}, level = 0.9)"),
        );
        let library = modules(&[("calibration", &source)]);
        let f = checked(check_with_modules(
            &[probe("copied", "copied")],
            &library,
            &store(),
        ));
        blocked(&f, RefusalReason::UnspecifiedUncertainty, "anchor");
    }
    for replacement in ["1 +- reading", "primary + reading +- 1"] {
        let source = CALIBRATION.replace("reading +- 10", replacement)
            + "measurement primary: lab.signal = 0 +- 1\n";
        let library = modules(&[("calibration", &source)]);
        let entry = probe("copied", "copied");
        let prepared = prepare(std::slice::from_ref(&entry), &library, &store(), None).unwrap();
        assert!(!prepared.program.resolved.observables.contains_key("anchor"));
        let f = checked(check_with_modules(&[entry], &library, &store()));
        assert_eq!(f.measures["chi2"], "16");
    }
}

#[test]
fn inline_table_cells_are_followed_by_column_and_grids_are_not_ordinates() {
    let source = CALIBRATION.replace(
        "= reading +- 10",
        r#"= interp_linear(series, "time", "level", 1) +- 10"#,
    ) + r#"
table series(time, level, spare)
  | initial => 0, reading, independent
  | final => 1, reading, independent
def linked = series[0]["level"]
def sibling = series[0]["spare"]
def grid = sum(row in series, row["time"])
"#;
    let library = modules(&[("calibration", &source)]);
    for name in ["linked", "copied"] {
        let f = checked(check_with_modules(&[probe(name, name)], &library, &store()));
        blocked(&f, RefusalReason::UnspecifiedUncertainty, "anchor");
    }
    for (name, score) in [("sibling", "16"), ("grid", "1")] {
        let prepared = prepare(&[probe(name, name)], &library, &store(), None).unwrap();
        assert!(!prepared.program.resolved.observables.contains_key("anchor"));
        let f = checked(check_with_modules(&[probe(name, name)], &library, &store()));
        assert_eq!(f.measures["chi2"], score);
    }
    let entry = probe("series", "sum(row in series, 1)");
    let prepared = prepare(&[entry], &library, &store(), None).unwrap();
    assert!(!prepared.program.resolved.observables.contains_key("anchor"));
}

#[test]
fn fits_aliases_resolve_the_extension_before_comparing_columns() {
    let mut file = crate::data_formats::empty_primary();
    for hdu in ["OPTICAL", "RADIO"] {
        crate::data_formats::extend_flux_table(&mut file, hdu, [2., 2.], b"south    ");
    }
    let mut store = MemoryStore::default();
    store.insert_hashed("observations.fits", file);
    store.insert_hashed("axes.json", crate::data_formats::axes());
    let source = r#"
role lab.signal: Dimensionless
role sample.flux: Dimensionless
catalogue sky: "Objects"
release run: "Observations" objects sky
artifact ax: Axes from "axes.json" release run
artifact samples: FITS[Dimensionless] from "observations.fits" hdu "OPTICAL" axes ax labels "id" objects "object"
artifact copy: FITS[Dimensionless] from "observations.fits" hdu 2 axes ax labels "id" objects "object"
artifact other: FITS[Dimensionless] from "observations.fits" hdu 3 axes ax labels "id" objects "object"
assumption ontology.instrument: PhysicalOntology "Sensor law."
assumption stat.fit: StatisticalModel "Independent calibration noise."
inference anchor: lab.signal = sum(row in samples, row["flux"]) +- 10 {
  assuming stat.fit
  conditioned on physical_model requires ontology.instrument
}
"#;
    let library = modules(&[("calibration", source)]);
    let read = |key| probe(key, &format!(r#"sum(r in {key}, r["flux"])"#));
    let f = checked(check_with_modules(&[read("copy")], &library, &store));
    blocked(&f, RefusalReason::UnspecifiedUncertainty, "anchor");
    let prepared = prepare(&[read("other")], &library, &store, None).unwrap();
    assert!(!prepared.program.resolved.observables.contains_key("anchor"));
    let f = checked(check_with_modules(&[read("other")], &library, &store));
    assert_eq!(f.measures["chi2"], "16");
}

#[test]
fn pin_only_resolution_keeps_mirrors_and_their_premises_without_loading_cells() {
    use plumb::syntax::{elab::ArtifactLookup, parser::parse, resolve::resolve_with_witness};
    let mut store = store();
    store.remove_bytes(&store.path_pins()["values.json"].clone());
    let files = modules(&[("calibration", CALIBRATION)]);
    let library = files
        .iter()
        .map(|(name, file)| (name.clone(), parse(file).module))
        .collect();
    for (name, expected) in [
        ("copied", true),
        ("duplicate", true),
        ("independent", false),
    ] {
        let entry = probe(name, name);
        let (p, diagnostics) = resolve_with_witness(
            &[parse(&entry).module],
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
        assert_eq!(p.observables.contains_key("anchor"), expected);
        assert_eq!(p.assumptions.contains_key("stat.fit"), expected);
    }
}

#[test]
fn source_only_resolution_tracks_repeated_paths_without_assuming_distinct_paths_match() {
    use plumb::syntax::{parser::parse, resolve::resolve_program};
    for (path, expected) in [("values.json", true), ("mirror.json", false)] {
        let file = SourceFile::with_id(
            FileId(1),
            "calibration.plumb",
            CALIBRATION.replace("mirror.json", path),
        );
        let library = BTreeMap::from([("calibration".to_owned(), parse(&file).module)]);
        let (p, diagnostics) = resolve_program(
            &[parse(&probe("copied", "copied")).module],
            &library,
            &Default::default(),
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(p.observables.contains_key("anchor"), expected);
    }
}

#[test]
fn warm_locked_audits_follow_the_current_pin_for_the_mirrored_column() {
    use plumb::runner::{AuditSelection, RunOptions, lock_dir, modules::CheckCache, run_audit_in};
    use std::fs;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let referee = FIT.replace(
        "scope frozen {",
        r#"
assumption math.identity: MathematicalPremise "Identity." states 1 == 1
claim identity_proof: 1 == 1 discharges math.identity by exact_rational
theory reference { predict lab.signal = 0 }
scope frozen { baseline reference
"#,
    );
    for (path, text) in [
        ("calibration.plumb", CALIBRATION),
        ("referee.plumb", referee.as_str()),
        ("candidate.plumb", CANDIDATE),
        ("values.json", VALUES),
        ("design.csv", "1\n"),
        ("rows.json", &axis("raw")),
        ("params.json", &axis("p")),
    ] {
        fs::write(root.join(path), text).unwrap();
    }
    let mut cache = CheckCache::in_memory();
    let run = |cache: &mut CheckCache| {
        run_audit_in(
            &root.join("candidate.plumb"),
            AuditSelection {
                theory: None,
                scope: None,
                witness: None,
            },
            RunOptions {
                cache: false,
                locked: true,
                offline: true,
                ..RunOptions::default()
            },
            cache,
        )
        .unwrap()
    };
    for identical in [true, false, true] {
        let bytes = if identical {
            VALUES.to_owned()
        } else {
            VALUES.replace("sample", "unique")
        };
        fs::write(root.join("mirror.json"), bytes).unwrap();
        lock_dir(root).unwrap();
        let cold = run(&mut CheckCache::default());
        let first = run(&mut cache);
        let warm = run(&mut cache);
        assert_eq!(cold.report, first.report);
        assert_eq!(cold.report, warm.report);
        assert!(warm.modules.reused > 0, "{:?}", warm.modules);
        assert!(
            warm.modules.baseline_replays_reused > 0,
            "{:?}",
            warm.modules
        );
        let f = &warm.report.findings["frozen::result"];
        if identical {
            blocked(f, RefusalReason::BlockedByUpstream, "multi");
        } else {
            assert_eq!(f.disposition.class_key(), "conflict", "{f:?}");
            assert!(warm.report.emitted.contains_key("multi.alias"));
        }
    }
}
