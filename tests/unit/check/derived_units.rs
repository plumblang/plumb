use plumb::check::{MemoryStore, ParseCache, ParsedProgram, Report, check, check_with_modules};
use plumb::syntax::diag::Code;
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

const CORE: &str = include_str!("../../../std/core.plumb");
const LENGTH: &str = r#"unit furlong "test length": m = 201.168 m "example""#;
const SPEED: &str = r#"unit pace "test speed": m/s = 1 furlong/s "example""#;

fn library(extra: &str) -> BTreeMap<String, SourceFile> {
    let core = SourceFile::with_id(FileId(1), "std/core.plumb", format!("{CORE}\n{extra}\n"));
    BTreeMap::from([("std.core".to_owned(), core)])
}

fn run(extra: &str, entry: &str) -> Report {
    check_with_modules(
        &[SourceFile::new("entry.plumb", entry)],
        &library(extra),
        &MemoryStore::default(),
    )
}

#[test]
fn derived_units_resolve_out_of_order_and_keep_exact_factors() {
    let entry = r#"
def furlong = 99
claim speed : 1 pace * 1 s == 201.168 m by exact_rational
claim wrong : 1 furlong == 200 m by exact_rational
claim lap_length : 1 lap == 402.336 m by exact_rational
claim variable : 2 * furlong == 198 by exact_rational
claim ratio : 1 ppm == 1e-6 by exact_rational
"#;
    let via_pi = r#"
unit lap "test lap": m = track / pi "example"
unit ppm "test fraction": 1 = 1e-6 "example"
convention track: m = 2 * pi * 1 furlong "example"
"#;
    let report = run(&format!("{SPEED}\n{via_pi}\n{LENGTH}"), entry);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for name in ["speed", "lap_length", "variable", "ratio"] {
        assert_eq!(
            report.findings[name].disposition.class_key(),
            "conditional_result",
            "{name}: {:?}",
            report.findings[name]
        );
    }
    assert_eq!(report.findings["wrong"].disposition.class_key(), "conflict");
    let reordered = run(&format!("{LENGTH}\n{via_pi}\n{SPEED}"), entry);
    assert_eq!(report.ir_sha256, reordered.ir_sha256);
    assert_eq!(report.findings, reordered.findings);
    let mismatch = run(LENGTH, "claim wrong : 1 furlong == 1 s by exact_rational");
    assert!(
        mismatch
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch),
        "{:?}",
        mismatch.diagnostics
    );
}

#[test]
fn derived_units_refuse_invalid_signatures_scales_and_cycles() {
    for (extra, code) in [
        (
            r#"unit m "metre": m = 1 m "example""#,
            Code::DuplicateDefinition,
        ),
        (
            r#"unit furlong "": m = 1 m "example""#,
            Code::InvalidUnitDeclaration,
        ),
        (
            r#"unit furlong "test": m = 1 m " ""#,
            Code::InvalidUnitDeclaration,
        ),
        (
            r#"unit furlong "test": km = 1 m "example""#,
            Code::InvalidUnitDeclaration,
        ),
        (
            r#"unit furlong "test": unknown = 1 m "example""#,
            Code::UnknownUnit,
        ),
        (
            r#"unit furlong "test": m = 1 wrong "example""#,
            Code::UnknownUnit,
        ),
        (
            r#"unit furlong "test": m = 1 s "example""#,
            Code::DimensionMismatch,
        ),
        (
            r#"unit furlong "test": m = 0 m "example""#,
            Code::InvalidUnitDeclaration,
        ),
        (
            r#"unit furlong "test": m = 1 m / 0 "example""#,
            Code::InvalidUnitDeclaration,
        ),
        (
            r#"unit furlong "test": m = 2^(-2147483648) * 1 m "example""#,
            Code::InvalidUnitDeclaration,
        ),
        (
            r#"unit huge "large": 1 = 1e1000 ^ 64 "example"
unit enormous "larger": 1 = (1 huge)^64 "example""#,
            Code::InvalidUnitDeclaration,
        ),
        (
            r#"unit furlong "test": m = 1 furlong "example""#,
            Code::DependencyCycle,
        ),
        (
            r#"unit furlong "test": m = track "example"
convention track: m = 1 furlong"#,
            Code::DependencyCycle,
        ),
        (
            r#"unit furlong "test": m = track "example"
convention track: s = 1 m"#,
            Code::DimensionMismatch,
        ),
    ] {
        let report = run(extra, "");
        assert!(
            report.diagnostics.iter().any(|d| d.code == code),
            "{extra}: {:?}",
            report.diagnostics
        );
        assert!(report.findings.is_empty());
    }
    for name in [
        "_bad",
        "e",
        "E",
        "pi",
        "sin",
        "e5",
        "from",
        "Dimensionless",
        "unit",
        "within",
    ] {
        let report = run(&LENGTH.replace("furlong", name), "");
        assert!(!report.diagnostics.is_empty(), "{name}");
    }
    let mut edited = library("");
    let core = edited.get_mut("std.core").unwrap();
    core.text = core
        .text
        .replace("km \"kilometre\": m = 1e3 m", "km \"kilometre\": s = 1e3 s");
    let report = check_with_modules(
        &[SourceFile::new("entry", "")],
        &edited,
        &MemoryStore::default(),
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn derived_units_are_scoped_to_the_selected_core_including_cached_parses() {
    let mut cache = ParseCache::default();
    let files = [SourceFile::new(
        "std/core.plumb",
        "def track: m = 1 furlong",
    )];
    let extended = library(LENGTH);
    let standard = library("");
    for _ in 0..2 {
        assert!(ParsedProgram::read(&files, &extended, false, &mut cache).is_ok());
        let err = ParsedProgram::read(&files, &standard, false, &mut cache)
            .err()
            .unwrap();
        assert_eq!(err[0].code, Code::UnknownUnit);
    }
    let parsed = plumb::syntax::parser::UnitSymbols::for_core(Some(&extended["std.core"]))
        .parse(&files[0])
        .module;
    let (_, diagnostics) =
        plumb::syntax::resolve::resolve_program(&[parsed], &BTreeMap::new(), &Default::default());
    assert_eq!(diagnostics[0].code, Code::UnknownUnit);
    for name in ["std/core.plumb", "std.core", "candidate.plumb"] {
        let report = check(&[SourceFile::new(name, LENGTH)], &MemoryStore::default());
        assert_eq!(report.diagnostics[0].code, Code::InvalidUnitDeclaration);
    }
    let shadow = run(LENGTH, &LENGTH.replace("201.168", "200"));
    assert_eq!(shadow.diagnostics[0].code, Code::InvalidUnitDeclaration);
    let mut mods = standard;
    mods.insert(
        "helper".into(),
        SourceFile::with_id(FileId(2), "helper.plumb", LENGTH),
    );
    let report = check_with_modules(
        &[SourceFile::new("entry", "import helper")],
        &mods,
        &MemoryStore::default(),
    );
    assert_eq!(report.diagnostics[0].code, Code::InvalidUnitDeclaration);
}

#[test]
fn derived_units_resolve_deep_chains_without_observing_the_call_stack() {
    use std::fmt::Write;
    let mut extra = String::new();
    for i in 0..1500 {
        writeln!(
            extra,
            "unit link{i:04} \"length\": m = 1 link{:04} \"example\"",
            i + 1
        )
        .unwrap();
    }
    let entry = "claim length : 1 link0000 == 1 m by exact_rational";
    let resolved = run(
        &format!("{extra}unit link1500 \"length\": m = 1 m \"example\""),
        entry,
    );
    assert!(
        resolved.diagnostics.is_empty(),
        "{:?}",
        resolved.diagnostics
    );
    assert_eq!(
        resolved.findings["length"].disposition.class_key(),
        "conditional_result"
    );
    let cyclic = run(
        &format!("{extra}unit link1500 \"length\": m = 1 link0000 \"example\""),
        entry,
    );
    assert!(
        cyclic
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DependencyCycle)
    );
}

#[test]
fn derived_unit_ir_pins_the_dimension_and_name_even_for_equal_numeric_scales() {
    let source = r#"unit test_u "test length": m = 1 m "example""#;
    let original = run(source, "");
    assert!(original.diagnostics.is_empty());
    for change in [
        source.replace(": m = 1 m", ": s = 1 s"),
        source.replace("test length", "length"),
    ] {
        let edited = run(&change, "");
        assert!(edited.diagnostics.is_empty());
        assert_ne!(original.ir_sha256, edited.ir_sha256);
    }
}

#[test]
fn derived_units_in_manifest_coordinates_use_the_same_dimensions_and_pi_powers() {
    use plumb::evaluate::compare::forward::parse_coordinate;
    use plumb::syntax::ir::DimRatVec;

    let core = format!(
        "{LENGTH}\nunit loopLen \"test circumference\": m = 2 * pi * 1 furlong \"example\""
    );
    let claim = "claim length : 1 loopLen / pi == 402.336 m by exact_rational";
    let report = run(&core, claim);
    assert_eq!(
        report.findings["length"].disposition.class_key(),
        "conditional_result"
    );
    let prepared = plumb::check::prepare(
        &[SourceFile::new("entry", claim)],
        &library(&core),
        &MemoryStore::default(),
        None,
    )
    .unwrap();
    let units = &prepared.program.resolved.units;
    let coord = parse_coordinate(units, "x=1 loopLen/s").unwrap().remove(0);
    assert_eq!(coord.unit_scale.pi_pow, 1);
    assert_eq!(coord.unit_scale.exact.to_string(), "50292/125");
    assert_eq!(
        DimRatVec::from_unit_text(units, "loopLen/s"),
        DimRatVec::LENGTH.checked_sub(DimRatVec::TIME)
    );
    assert!(parse_coordinate(units, "x=1 looplen/s").is_err());
}
