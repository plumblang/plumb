use plumb::check::{MemoryStore, Report, audit_with_modules, check_with_modules};
use plumb::domain::{Disposition, Finding, RefusalReason};
use plumb::runner::{RunOptions, lock_dir, run_check};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;
use std::fs;

const CALIBRATION: &str = r#"
role lab.signal: Dimensionless
assumption ontology.instrument: ontology "Sensor law."
assumption stat.fit: statistical "Published calibration."
def reading = 4
def spare = 4
def scale = 10
def confidence = 0.9
def offset(x) = x + reading
theory provider {
  def convert(x) = offset(x)
  def estimate = convert(0)
  def unrelated = spare
}
theory child extends provider {}
def alias = child.estimate
"#;

fn calibration(value: &str) -> String {
    format!(
        r#"{CALIBRATION}
inference anchor: lab.signal {{
  {value}
  derived from benchmark.analysis
  assuming stat.fit
  conditioned on instrument requires ontology.instrument
}}
"#
    )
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

fn finding(mut report: Report, name: &str) -> Finding {
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report.findings.remove(name).unwrap()
}

fn blocked_without_score(f: &Finding, expected: RefusalReason) {
    assert!(
        matches!(&f.disposition, Disposition::Blocked { reason, .. } if *reason == expected),
        "{f:?}"
    );
    assert!(
        !f.measures.keys().any(|key| key.starts_with("chi2")),
        "{f:?}"
    );
}

fn refused(f: &Finding, expected: RefusalReason) {
    blocked_without_score(f, expected);
    assert!(f.assumptions.contains("ontology.instrument"), "{f:?}");
    assert!(f.assumptions.contains("stat.fit"), "{f:?}");
}

fn check(library: &str, imports: &str, prediction: &str) -> Finding {
    let source = format!(
        "import calibration (lab.signal, {imports})
measurement raw: lab.signal = 0 +- 1
theory trial {{ predict lab.signal = {prediction} }}
compare result: raw ~ trial accept chi2 <= 9 by gaussian_ldlt"
    );
    finding(
        check_with_modules(
            &[SourceFile::new("probe.plumb", source)],
            &modules(&[("calibration", library)]),
            &MemoryStore::default(),
        ),
        "result",
    )
}

#[test]
fn selective_centres_and_both_endpoints_keep_the_same_owner_as_an_explicit_import() {
    for value in [
        "value provider.estimate noise gaussian(sigma = scale)",
        "value alias noise gaussian(sigma = scale)",
        "noise published_interval(lower = child.estimate, upper = 6, level = confidence)",
        "noise published_interval(lower = 2, upper = alias, level = confidence)",
    ] {
        let library = calibration(value);
        for (imports, prediction) in [
            ("reading as input", "input"),
            ("reading as input, anchor", "input"),
            ("provider as instrument", "instrument.estimate"),
            ("child as instrument", "instrument.estimate"),
            ("offset as convert", "convert(0)"),
            ("alias as sample", "sample"),
            ("spare", "calibration.reading"),
        ] {
            let f = check(&library, imports, prediction);
            refused(&f, RefusalReason::UnspecifiedUncertainty);
        }
        for (imports, prediction, status, score) in [
            ("spare", "spare", "conflict", "16"),
            ("provider", "provider.unrelated", "conflict", "16"),
            ("scale", "scale / 10", "compared", "1"),
            ("confidence", "confidence", "compared", "81/100"),
        ] {
            let f = check(&library, imports, prediction);
            assert_eq!(f.disposition.class_key(), status, "{f:?}");
            assert_eq!(f.measures["chi2"], score);
            assert!(!f.assumptions.contains("ontology.instrument"));
            assert!(!f.assumptions.contains("stat.fit"));
        }
    }
}

#[test]
fn an_aliased_global_in_an_inherited_member_keeps_shared_audit_lineage() {
    let library = modules(&[
        (
            "calibration",
            &calibration("value child.estimate noise gaussian(sigma = scale)"),
        ),
        (
            "referee",
            "import calibration (lab.signal)
inference raw: lab.signal = 5 +- 1 { derived from benchmark.analysis }
scope frozen { check result: raw accept chi2 <= 9 }",
        ),
    ]);
    for imports in ["reading as input", "reading as input, anchor"] {
        let candidate = format!(
            "import calibration ({imports})
theory trial {{ predict lab.signal = input }}"
        );
        let f = finding(
            audit_with_modules(
                &[SourceFile::new("candidate.plumb", candidate)],
                &library,
                &MemoryStore::default(),
                "trial",
                "frozen",
                None,
            ),
            "frozen::result",
        );
        refused(&f, RefusalReason::CircularCalibration);
    }
}

#[test]
fn inherited_members_use_the_child_override_and_the_declaring_modules_globals() {
    let library = calibration("value child.estimate noise gaussian(sigma = scale)")
        .replace(
            "def estimate = convert(0)",
            "def estimate = convert(0) + reading",
        )
        .replace(
            "extends provider {}",
            "extends provider { override def convert(x) = x + spare def reading = 7 }",
        );
    for selected in ["reading", "spare"] {
        refused(
            &check(&library, selected, selected),
            RefusalReason::UnspecifiedUncertainty,
        );
    }
    let f = check(&library, "child", "child.reading");
    assert_eq!(f.measures["chi2"], "49", "{f:?}");
}

#[test]
fn unrelated_members_and_shadowed_names_do_not_activate_an_unused_observation() {
    let library = calibration("value child.estimate noise gaussian(sigma = missing)").replace(
        "def convert(x) = offset(x)",
        "def convert(spare) = let spare = spare in reading + spare",
    );
    for (imports, prediction) in [("spare", "spare"), ("child", "child.unrelated")] {
        let f = check(&library, imports, prediction);
        assert_eq!(f.measures["chi2"], "16", "{f:?}");
    }
}

#[test]
fn a_locked_reexport_keeps_the_lexical_binding_through_two_aliased_imports() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for (file, source) in [
        (
            "calibration.plumb",
            calibration("value child.estimate noise gaussian(sigma = scale)"),
        ),
        (
            "relay.plumb",
            "import calibration (reading as original)\ndef exported = original".to_owned(),
        ),
        (
            "probe.plumb",
            "import calibration (lab.signal)
import relay (exported as sample)
def reading = 4
measurement raw: lab.signal = 0 +- 1
theory trial { predict lab.signal = sample }
theory control { predict lab.signal = reading }
compare result: raw ~ trial accept chi2 <= 9 by gaussian_ldlt
compare independent: raw ~ control accept chi2 <= 9 by gaussian_ldlt"
                .to_owned(),
        ),
    ] {
        fs::write(root.join(file), source).unwrap();
    }
    lock_dir(root).unwrap();
    let report = run_check(
        &root.join("probe.plumb"),
        RunOptions {
            locked: true,
            offline: true,
            cache: false,
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    refused(
        &report.findings["result"],
        RefusalReason::UnspecifiedUncertainty,
    );
    assert_eq!(report.findings["independent"].measures["chi2"], "16");
}

#[test]
fn predicted_members_follow_inheritance_and_mixin_bindings() {
    for model in [
        "theory base { def estimate = 1 predict lab.signal = estimate }
         theory model extends base { override def estimate = reading }",
        "theory base { def estimate = reading }
         theory model extends base { predict lab.signal = estimate }",
        "mixin sensor { def estimate = reading predict lab.signal = estimate }
         theory model { include sensor }",
        "mixin sensor { def estimate = reading }
         theory model { include sensor predict lab.signal = estimate }",
    ] {
        let library = calibration("value reading noise gaussian(sigma = scale)") + model;
        let f = finding(
            check_with_modules(
                &[SourceFile::new(
                    "probe.plumb",
                    "import calibration (lab.signal, model as chosen)
measurement raw: lab.signal = 0 +- 1
compare result: raw ~ chosen accept chi2 <= 9 by gaussian_ldlt",
                )],
                &modules(&[("calibration", &library)]),
                &MemoryStore::default(),
            ),
            "result",
        );
        refused(&f, RefusalReason::UnspecifiedUncertainty);
    }
}

#[test]
fn a_mixin_member_is_bound_where_the_mixin_was_declared() {
    let source = "import instrument (reading as input)
import calibration (lab.signal)
theory trial { predict lab.signal = input }
measurement raw: lab.signal = 0 +- 1
compare result: raw ~ trial accept chi2 <= 9 by gaussian_ldlt";
    let library = calibration("value child.estimate noise gaussian(sigma = scale)")
        .replace("def estimate = convert(0)", "include sensor")
        .replace(
            "role lab.signal",
            "import instrument (sensor)\nrole lab.signal",
        );
    let f = finding(
        check_with_modules(
            &[SourceFile::new("probe.plumb", source)],
            &modules(&[
                (
                    "instrument",
                    "def reading = 4\nmixin sensor { def estimate = reading }",
                ),
                ("calibration", &library),
            ]),
            &MemoryStore::default(),
        ),
        "result",
    );
    refused(&f, RefusalReason::UnspecifiedUncertainty);
}

#[test]
fn explicit_qualification_survives_a_binding_sharing_the_module_name() {
    for value in ["child.estimate", "calibration.reading"] {
        let library = calibration(&format!(
            "value (let calibration = 0 in {value}) noise gaussian(sigma = scale)"
        ))
        .replace(
            "def estimate = convert(0)",
            "def estimate = let calibration = 0 in calibration.reading",
        );
        for imports in ["reading, anchor", "reading"] {
            refused(
                &check(&library, imports, "reading"),
                RefusalReason::UnspecifiedUncertainty,
            );
        }
    }
}

#[test]
fn selective_models_keep_the_calibration_supplied_for_an_ancestor_parameter() {
    for expression in ["root.limit", "root.forwarded", "relay()", "root.limit + 0"] {
        let library = calibration("value reading noise gaussian(sigma = scale)")
            + &format!(
                r#"
def relay() = root.limit
theory root {{
  param limit in [0,5]
  def forwarded = limit
  def stable = 4
  predict lab.signal = {expression}
}}
theory parent extends root {{ override def limit = spare }}
theory model extends parent {{ override def limit = reading }}
theory control extends parent {{
  override def stable = reading
  override predict lab.signal = root.stable
}}
"#
            );
        for owner in ["", ", anchor"] {
            let report = check_with_modules(
                &[SourceFile::new(
                    "probe.plumb",
                    format!(
                        "import calibration (lab.signal, model as chosen, control{owner})
measurement raw: lab.signal = 0 +- 1
measurement other: lab.signal = 5 +- 1
compare check_input: raw ~ chosen accept chi2 <= 9 by consistency_graph
compare consistent_control: other ~ control accept chi2 <= 9 by consistency_graph
compare conflict_control: raw ~ control accept chi2 <= 9 by consistency_graph"
                    ),
                )],
                &modules(&[("calibration", &library)]),
                &MemoryStore::default(),
            );
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            refused(
                &report.findings["check_input"],
                RefusalReason::UnspecifiedUncertainty,
            );
            for (id, score) in [("consistent_control", "1"), ("conflict_control", "16")] {
                let f = &report.findings[id];
                assert_eq!(
                    f.measures["chi2_min"].as_interval().unwrap().lo,
                    score,
                    "{f:?}"
                );
                assert!(!f.assumptions.contains("stat.fit"));
            }
        }
    }
}

#[test]
fn shared_ancestor_calls_read_the_siblings_own_replacement() {
    for value in ["sibling.read", "deriv(z, z * sibling.read)"] {
        for via in ["root.helper", "relay()"] {
            for (cap, other) in [("reading", "4"), ("4", "reading"), ("4", "7")] {
                let library = calibration("value reading noise gaussian(sigma = scale)")
                    + &format!(
                        r#"
theory root {{ param limit in [0,10] def helper = limit }}
def relay() = root.helper
theory sibling extends root {{
  override def limit = {other}
  def read = {via}
}}
theory model extends root {{
  param z in [1,1]
  override def limit = {cap}
  predict lab.signal = {value}
}}
"#
                    );
                for imported in ["", ", anchor"] {
                    let report = check_with_modules(
                        &[SourceFile::new(
                            "probe.plumb",
                            format!(
                                "import calibration (lab.signal, model{imported})
measurement raw: lab.signal = 5 +- 1
compare point: raw ~ model at z = 1 accept chi2 <= 1 by gaussian_ldlt
compare bound: raw ~ model at z = 1 accept chi2 <= 1 by bounded_gaussian
compare graph: raw ~ model accept chi2 <= 1 by consistency_graph"
                            ),
                        )],
                        &modules(&[("calibration", &library)]),
                        &MemoryStore::default(),
                    );
                    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
                    for f in report.findings.values() {
                        if other == "reading" {
                            refused(f, RefusalReason::UnspecifiedUncertainty);
                        } else {
                            let score = if other == "4" { "1" } else { "4" };
                            assert!(!f.assumptions.contains("stat.fit"), "{value}: {f:?}");
                            if let Some(chi2) = f.measures.get("chi2") {
                                assert_eq!(chi2, score, "{value}: {f:?}");
                            } else {
                                assert_eq!(
                                    f.measures
                                        .get("chi2_min")
                                        .and_then(|v| v.as_interval())
                                        .map(|b| b.lo.as_str()),
                                    Some(score),
                                    "{value}: {f:?}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

fn nested_inputs(
    gains: (&str, &str, &str),
    pick: &str,
    prediction: &str,
    own: bool,
) -> (SourceFile, BTreeMap<String, SourceFile>) {
    let (base, side, model) = gains;
    let sensor = format!(
        r#"
role lab.signal
assumption stat.hold: statistical "Treat the reported value as fixed."
def reading = 7
measurement anchor: lab.signal = reading +- 1
def nominal = reading fixed from anchor assuming stat.hold
theory root {{ param gain in [0,9] def helper = gain }}
def relay() = root.helper
theory base extends root {{ override def gain = {base} def extract = relay() }}
theory live extends base {{}}
theory side extends base {{
  override def gain = {side}
  override def extract = nominal
  def pick = {pick}
}}
theory model extends live {{
  override def gain = {model}
  predict lab.signal = {prediction}
}}
"#
    );
    let (imports, target) = if own {
        (", anchor as own", "own")
    } else {
        ("", "external")
    };
    let entry = format!(
        "import sensor (lab.signal, model as trial{imports})
measurement external: lab.signal = 5 +- 0.5
compare point: {target} ~ trial accept chi2 <= 1 by gaussian_ldlt
compare bound: {target} ~ trial accept chi2 <= 1 by bounded_gaussian
compare graph: {target} ~ trial accept chi2 <= 1 by consistency_graph"
    );
    (
        SourceFile::new("probe.plumb", entry),
        modules(&[("sensor", &sensor)]),
    )
}

fn nested_calibration(
    gains: (&str, &str, &str),
    pick: &str,
    prediction: &str,
    own: bool,
) -> Report {
    let (entry, library) = nested_inputs(gains, pick, prediction, own);
    let report = check_with_modules(&[entry], &library, &MemoryStore::default());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.findings.len(), 3);
    report
}

#[test]
fn lexical_helpers_do_not_reintroduce_a_replaced_hold() {
    for (side, model, pick) in [
        ("5", "nominal", "base.extract"),
        ("nominal", "5", "live.extract"),
    ] {
        for own in [false, true] {
            let report = nested_calibration(("nominal", side, model), pick, "side.pick", own);
            for f in report.findings.values() {
                let (status, score) = if own {
                    ("conflict", "4")
                } else {
                    ("compared", "0")
                };
                assert_eq!(f.disposition.class_key(), status, "{pick}: {f:?}");
                assert!(!f.assumptions.contains("stat.hold"), "{pick}: {f:?}");
                if let Some(chi2) = f.measures.get("chi2") {
                    assert_eq!(chi2, score, "{pick}: {f:?}");
                    if f.obligation_id != "graph" {
                        assert_eq!(f.measures["predicted"], "5");
                    }
                } else {
                    assert_eq!(f.measures["chi2_min"].as_interval().unwrap().lo, score);
                }
            }
        }
    }
}

#[test]
fn inherited_constraints_follow_the_instance_and_explicit_definitions_stay_lexical() {
    for (owner, clause, held) in [
        ("base", "gain", false),
        ("root", "gain", false),
        ("base", "base.gain", true),
    ] {
        let (entry, library) =
            nested_inputs(("nominal", "5", "5"), "base.extract", "side.pick", true);
        let member = if owner == "base" {
            "def extract = relay()"
        } else {
            "def helper = gain"
        };
        let sensor = library["sensor"]
            .text
            .replace(member, &format!("{member} where {clause} > 0"));
        let report = check_with_modules(
            &[entry],
            &modules(&[("sensor", &sensor)]),
            &MemoryStore::default(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(report.findings.len(), 3);
        for f in report.findings.values() {
            assert!(
                f.assumptions.contains(&format!("{owner}::where.1")),
                "{f:?}"
            );
            assert_eq!(f.assumptions.contains("stat.hold"), held, "{f:?}");
            if held {
                blocked_without_score(f, RefusalReason::CircularCalibration);
            } else {
                assert_eq!(f.disposition.class_key(), "conflict", "{f:?}");
            }
        }
    }
}

#[test]
fn a_real_hold_on_either_call_to_the_same_helper_remains_circular() {
    let check = |gains, pick, prediction| {
        let report = nested_calibration(gains, pick, prediction, true);
        for f in report.findings.values() {
            blocked_without_score(f, RefusalReason::CircularCalibration);
            assert!(f.assumptions.contains("stat.hold"), "{prediction}: {f:?}");
        }
    };
    for prediction in ["side.pick + base.extract", "base.extract + side.pick"] {
        check(("1", "5", "nominal"), "base.extract", prediction);
        check(("1", "nominal", "5"), "base.extract", prediction);
    }
    check(("nominal", "5", "5"), "base.gain", "side.pick");
    check(("1", "5", "5"), "extract", "side.pick");
}

#[test]
fn returning_to_the_selected_branch_retains_the_uncertainty_of_a_hidden_reading() {
    let report = nested_calibration(
        ("nominal", "5", "reading"),
        "live.extract",
        "side.pick",
        false,
    );
    for f in report.findings.values() {
        blocked_without_score(f, RefusalReason::UnspecifiedUncertainty);
        assert!(!f.assumptions.contains("stat.hold"), "{f:?}");
    }
}

#[test]
fn impact_distinguishes_the_helper_declaration_from_the_callers_gain() {
    use plumb::check::{
        ParseCache, ParsedProgram,
        inspect::{Index, Snapshot},
    };
    for (pick, gain, unused) in [
        ("base.extract", "side.gain", "model.gain"),
        ("live.extract", "model.gain", "side.gain"),
    ] {
        let (entry, library) = nested_inputs(("nominal", "5", "5"), pick, "side.pick", false);
        let parsed =
            ParsedProgram::read(&[entry], &library, None, &mut ParseCache::default()).unwrap();
        let store = MemoryStore::default();
        let mut index = Index::default();
        index.add(Snapshot::prepare(&parsed, &store, None).unwrap(), None, &[]);
        let affected = |symbol: &str| {
            index
                .clone()
                .impact("probe.plumb".into(), &format!("sensor.{symbol}"))
                .unwrap()
                .impact
                .unwrap()
                .obligations
        };
        for symbol in [
            "stat.hold",
            "base.gain",
            "root.gain",
            "side.extract",
            unused,
        ] {
            assert!(affected(symbol).is_empty(), "{pick}: {symbol}");
        }
        for symbol in ["base.extract", "relay", "root.helper", "side.pick", gain] {
            assert_eq!(affected(symbol).len(), 3, "{pick}: {symbol}");
        }
    }
}
