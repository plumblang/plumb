//! Pass, conflict and refusal fixtures for declared roles, role-targeted bridges, bridge-scoped grants,
//! reviewed reductions, theory inheritance and default parameter boxes.

use crate::support::fixtures::sha256_hex;
use crate::support::{Case, Rat, rat};
use plumb::check::{MemoryStore, Report, audit_with_modules, check_with_modules};
use plumb::domain::{AssumptionKind, ConflictKind, RefusalReason};
use plumb::syntax::diag::Code;
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

fn edited(src: &str, from: &str, to: &str) -> String {
    assert!(
        src.matches(from).count() == 1,
        "HARNESS: `{from}` must occur exactly once"
    );
    src.replacen(from, to, 1)
}

fn case(src: &str) -> Case {
    Case::inline("surface.plumb", src)
}

fn module(name: &str, id: u32, source: &str) -> (String, SourceFile) {
    (
        name.into(),
        SourceFile::with_id(FileId(id), format!("{name}.plumb"), source),
    )
}

fn check_import(entry: &str, data: &str, store: &MemoryStore) -> Report {
    check_with_modules(
        &[SourceFile::new("entry.plumb", entry)],
        &BTreeMap::from([module("data", 1, data)]),
        store,
    )
}

#[test]
fn selective_import_preserves_pair_covariance() {
    let data = r#"
role demo.a : Dimensionless
role demo.b : Dimensionless
measurement a : demo.a = 0 +- 1 {}
measurement b : demo.b = 0 +- 1 {}
correlated ab : a, b cov -0.9
"#;
    let checks = r#"
theory model { param x : Dimensionless
  predict demo.a = x
  predict demo.b = x
}
compare agreement : a, b ~ model at x = 0 accept chi2 <= 4 by gaussian_ldlt
compare disagreement : a, b ~ model at x = 1 accept chi2 <= 4 by gaussian_ldlt
"#;
    for import in ["import data", "import data (a, b, demo.a, demo.b)"] {
        let entry = format!("{import}\n{checks}");
        let report = check_import(&entry, data, &MemoryStore::default());
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for (name, disposition, chi2) in [
            ("agreement", "compared", "0"),
            ("disagreement", "conflict", "20"),
        ] {
            let finding = &report.findings[name];
            assert_eq!(finding.disposition.class_key(), disposition, "{finding:?}");
            assert_eq!(finding.measures["chi2"], chi2);
        }
        let singular = check_import(&entry, &data.replace("-0.9", "-1"), &MemoryStore::default());
        assert!(matches!(
            singular.findings["disagreement"].disposition,
            plumb::domain::Disposition::Blocked {
                reason: RefusalReason::NonPositiveDefiniteCovariance,
                ..
            }
        ));
    }
}

#[test]
fn selective_import_preserves_cross_module_covariance_and_its_premise() {
    let data = r#"
import other (b)
role demo.a : Dimensionless
measurement a : demo.a = 0 +- 1 {}
assumption paired : StatisticalModel
def coefficient = -0.9
correlated ab : a, b cov coefficient assuming paired
"#;
    let other = r#"
role demo.b : Dimensionless
measurement b : demo.b = 0 +- 1 {}
def helper = b
"#;
    let checks = r#"
theory model {
  predict demo.a = 1
  predict demo.b = 1
}
compare disagreement : a, other.b ~ model accept chi2 <= 4 by gaussian_ldlt
"#;
    let indirect = data
        .replace("import other (b)", "import other (helper)")
        .replace(": a, b cov", ": a, other.b cov");
    for (data, imports) in [
        (data, "import other (b, demo.b)\nimport data"),
        (data, "import other (b, demo.b)\nimport data (a, demo.a)"),
        (
            &indirect,
            "import other (helper, demo.b)\nimport data (a, demo.a)",
        ),
    ] {
        let modules = BTreeMap::from([module("data", 1, data), module("other", 2, other)]);
        let entry = format!("{imports}\n{checks}");
        let report = check_with_modules(
            &[SourceFile::new("entry.plumb", entry)],
            &modules,
            &MemoryStore::default(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let finding = &report.findings["disagreement"];
        assert_eq!(finding.disposition.class_key(), "conflict", "{finding:?}");
        assert_eq!(finding.measures["chi2"], "20");
        assert!(finding.assumptions.contains("paired"));
    }
}

fn audit_selection(data: &str, imports: &str, scope: &str, candidate: &str) -> Report {
    let report = audit_with_modules(
        &[SourceFile::new("entry.plumb", candidate)],
        &BTreeMap::from([
            module("data", 1, data),
            module(
                "referee",
                2,
                &format!("{imports}\nscope frozen {{ {scope} }}"),
            ),
        ]),
        &MemoryStore::default(),
        "proposal",
        "frozen",
        None,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

#[test]
fn selective_import_preserves_rule_chains_for_comparisons_and_scopes() {
    let data = r#"
role demo.raw : Dimensionless
role demo.mid : Dimensionless
role demo.final : Dimensionless
measurement obs : demo.final = 0 +- 1 {}
rule first : (demo.raw) -> demo.mid = 2 * raw
rule second : (demo.mid) -> demo.final = 2 * mid
theory model { predict demo.raw = 2 }
compare bridge_check : obs ~ model accept chi2 <= 4 by gaussian_ldlt
"#;
    for (selection, check, finding) in [
        (
            "(bridge_check, demo.raw)",
            "check bridge_check",
            "bridge_check",
        ),
        (
            "(obs, demo.raw)",
            "check obs_check: obs accept chi2 <= 4",
            "frozen::obs_check",
        ),
    ] {
        for import in ["import data".to_owned(), format!("import data {selection}")] {
            for (value, disposition) in [(0, "compared"), (2, "conflict")] {
                let report = audit_selection(
                    &data.replace("demo.raw = 2", &format!("demo.raw = {value}")),
                    &import,
                    check,
                    &format!("theory proposal {{ predict demo.raw = {value} }}"),
                );
                let result = &report.findings[finding];
                assert_eq!(result.disposition.class_key(), disposition, "{result:?}");
                if finding == "bridge_check" {
                    assert_eq!(result.measures["chi2"], (16 * value * value).to_string());
                }
            }
        }
        let refused_imports = if selection == "(obs, demo.raw)" {
            "import data (obs, demo.raw)".to_string()
        } else {
            format!("import data {selection}")
        };
        let disconnected = audit_selection(
            &data.replace("rule second : (demo.mid) -> demo.final = 2 * mid\n", ""),
            &refused_imports,
            check,
            "theory proposal { predict demo.raw = 2 }",
        );
        assert!(matches!(
            disconnected.findings[finding].disposition,
            plumb::domain::Disposition::Blocked {
                reason: RefusalReason::MissingBridge,
                ..
            }
        ));
    }
}

#[test]
fn selective_import_preserves_rule_chains_across_modules() {
    let other = r#"
role demo.raw : Dimensionless
role demo.inner : Dimensionless
role demo.mid : Dimensionless
rule first : (demo.raw) -> demo.inner = 2 * raw
rule second : (demo.inner) -> demo.mid = 2 * inner
"#;
    let data = r#"
role demo.output : Dimensionless
measurement obs : demo.output = 0 +- 1 {}
rule third : (demo.mid) -> demo.output = 2 * mid
theory model { predict demo.raw = 2 }
"#;
    for selection in ["import data", "import data (obs, model)"] {
        let entry = format!(
            "{selection}\ncompare bridge_check : obs ~ model accept chi2 <= 4 by gaussian_ldlt"
        );
        for import in ["import other", "import other (demo.raw, demo.mid)"] {
            let report = check_with_modules(
                &[SourceFile::new("entry.plumb", &entry)],
                &BTreeMap::from([
                    module("data", 1, &format!("{import}\n{data}")),
                    module("other", 2, other),
                ]),
                &MemoryStore::default(),
            );
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            let result = &report.findings["bridge_check"];
            assert_eq!(result.disposition.class_key(), "conflict", "{result:?}");
            assert_eq!(result.measures["chi2"], "256");
        }
    }
}

#[test]
fn vector_observation_keeps_selectively_imported_rule_chain() {
    let other = r#"
role demo.raw : Dimensionless
role demo.inner : Dimensionless
role demo.output : Dimensionless
rule first : (demo.raw) -> demo.inner = 2 * raw
rule second : (demo.inner) -> demo.output = 2 * inner
"#;
    let data = r#"
artifact rows_axis : Axes from "rows.json"
measurement obs : Vector[rows_axis, Dimensionless] { value 0 noise gaussian(sigma = 1) }
theory model { predict demo.raw = 2 }
"#;
    let rows = br#"{"schema_version":"plumb.axis_manifest/v1","id":"rows","items":[
        {"id":"r","role":"demo.output","unit":"1","coordinate":""}
    ]}"#;
    let mut store = MemoryStore::default();
    store.insert_path("rows.json", sha256_hex(rows), rows.as_slice());
    for outer in ["import data", "import data (obs, model)"] {
        let entry = format!(
            "{outer}\ncompare bridge_check : obs ~ model accept chi2 <= 4 by gaussian_ldlt"
        );
        for import in [
            "import other",
            "import other (demo.raw, demo.output)",
            "import other (demo.raw, demo.output)\nimport dormant (marker)",
        ] {
            let report = check_with_modules(
                &[SourceFile::new("entry.plumb", &entry)],
                &BTreeMap::from([
                    module("data", 1, &format!("{import}\n{data}")),
                    module("other", 2, other),
                    module(
                        "dormant",
                        3,
                        "def marker = 1\nrole demo.output : Dimensionless",
                    ),
                ]),
                &store,
            );
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            let result = &report.findings["bridge_check"];
            assert_eq!(result.disposition.class_key(), "conflict", "{result:?}");
            assert_eq!(result.measures["chi2"], "64");
        }
    }
}

#[test]
fn selecting_an_observation_keeps_an_explicitly_loaded_producer() {
    let data = r#"
role demo.raw : Dimensionless
role demo.output : Dimensionless
measurement obs : demo.output = 0 +- 1 {}
rule alternate : (demo.raw) -> demo.output = raw
"#;
    let producer = r#"
import data (demo.raw, demo.output)
rule preferred : (demo.raw) -> demo.output = 2 * raw
"#;
    let check = r#"
import producer
theory model { predict demo.raw = 2 }
compare result : obs ~ model accept chi2 <= 1 by gaussian_ldlt
"#;
    let run = |import| {
        let entry = format!("{import}\n{check}");
        let report = check_with_modules(
            &[SourceFile::new("entry.plumb", entry)],
            &BTreeMap::from([module("data", 1, data), module("producer", 2, producer)]),
            &MemoryStore::default(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        report
    };
    let selective = run("import data (obs)");
    let result = &selective.findings["result"];
    assert_eq!(result.disposition.class_key(), "conflict", "{result:?}");
    assert_eq!(result.measures["chi2"], "16");

    let wildcard = run("import data");
    assert!(matches!(
        wildcard.findings["result"].disposition,
        plumb::domain::Disposition::Blocked {
            reason: RefusalReason::AmbiguousBridge,
            ..
        }
    ));
}

#[test]
fn selective_import_preserves_audit_supersession() {
    let data = r#"
assumption ontology.summary : PhysicalOntology
role demo.summary : Dimensionless
inference summary : demo.summary = 0 +- 1 {
  conditioned on compression requires ontology.summary
}
measurement deeper : demo.summary = 0 +- 1 {
  supersedes data.summary when not ontology.summary
}
"#;
    let scope = "check summary_check: summary accept chi2 <= 4";
    for import in ["import data", "import data (summary, demo.summary)"] {
        for (value, disposition) in [(0, "compared"), (4, "conflict")] {
            let report = audit_selection(
                data,
                import,
                scope,
                &format!("theory proposal {{ predict demo.summary = {value} }}"),
            );
            let finding = &report.findings["frozen::summary_check"];
            assert_eq!(finding.disposition.class_key(), disposition, "{finding:?}");
            assert_eq!(
                finding.measures["supersession"],
                "summary -> deeper when not ontology.summary"
            );
        }
    }
    let unavailable = audit_selection(
        &data.replace("  supersedes data.summary when not ontology.summary\n", ""),
        "import data (summary, demo.summary)",
        scope,
        "theory proposal { predict demo.summary = 0 }",
    );
    assert!(matches!(
        unavailable.findings["frozen::summary_check"].disposition,
        plumb::domain::Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            ..
        }
    ));
}

#[test]
fn selective_import_refuses_a_call_to_a_scalar_formal() {
    let definitions = "def abs(y: Dimensionless) = 99\ndef f(x: Dimensionless) = abs(-3)";
    let checks = r#"
claim agreement : f(1) == 99 by exact_rational
claim disagreement : f(1) == 3 by exact_rational
"#;
    for import in ["import data", "import data (f)"] {
        let entry = format!("{import}\n{checks}");
        let pass = check_import(&entry, definitions, &MemoryStore::default());
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        assert_eq!(
            pass.findings["agreement"].disposition.class_key(),
            "conditional_result"
        );
        assert_eq!(
            pass.findings["disagreement"].disposition.class_key(),
            "conflict"
        );
        let refused = check_import(
            &entry,
            &definitions.replace("f(x:", "f(abs:"),
            &MemoryStore::default(),
        );
        assert_eq!(refused.diagnostics.len(), 1, "{:?}", refused.diagnostics);
        assert_eq!(refused.diagnostics[0].code, Code::UnresolvedName);
        assert!(
            refused.diagnostics[0]
                .message
                .contains("`abs` as a callable name")
        );
        assert!(refused.findings.is_empty());
    }
}

#[test]
fn selective_import_refuses_a_wrong_kind_local_premise() {
    let observation = "role demo.signal : Dimensionless\nmeasurement obs : demo.signal { value 1 noise gaussian(sigma = 1) assuming reviewed }";
    let entry = r#"
import data (obs, demo.signal)
assumption reviewed : StatisticalModel
theory model { predict demo.signal = 1 }
theory shifted { predict demo.signal = 4 }
compare agreement : obs ~ model accept chi2 <= 1 by gaussian_ldlt
compare disagreement : obs ~ shifted accept chi2 <= 1 by gaussian_ldlt
"#;
    let control = check_import(
        entry,
        &format!("assumption reviewed : StatisticalModel\n{observation}"),
        &MemoryStore::default(),
    );
    assert!(control.diagnostics.is_empty(), "{:?}", control.diagnostics);
    assert_eq!(
        control.findings["agreement"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        control.findings["disagreement"].disposition.class_key(),
        "conflict"
    );
    let refused = check_import(
        entry,
        &format!("def reviewed = 1\n{observation}"),
        &MemoryStore::default(),
    );
    assert_eq!(refused.diagnostics.len(), 1, "{:?}", refused.diagnostics);
    assert_eq!(refused.diagnostics[0].code, Code::UnresolvedName);
    assert!(
        refused.diagnostics[0]
            .message
            .contains("`reviewed` as an assumption")
    );
    assert!(refused.findings.is_empty());
}

#[test]
fn selective_import_prefers_a_qualified_local_premise_to_a_flat_entry_name() {
    let observation = r#"
role demo.signal : Dimensionless
measurement obs : demo.signal = 1 +- 1 { assuming data.reviewed }
"#;
    let entry = r#"
import data (obs, demo.signal)
assumption data.reviewed : StatisticalModel
theory model { predict demo.signal = 1 }
compare agreement : obs ~ model accept chi2 <= 1 by gaussian_ldlt
"#;
    let store = MemoryStore::default();
    let pass = check_import(
        entry,
        &format!("assumption reviewed : CalibrationAndInstrument\n{observation}"),
        &store,
    );
    assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
    let finding = &pass.findings["agreement"];
    assert_eq!(finding.disposition.class_key(), "compared");
    assert_eq!(
        finding
            .assumptions
            .assumptions
            .values()
            .map(|assumption| assumption.kind)
            .collect::<Vec<_>>(),
        [AssumptionKind::CalibrationAndInstrument]
    );

    let refused = check_import(entry, &format!("def reviewed = 1\n{observation}"), &store);
    assert_eq!(refused.diagnostics.len(), 1, "{:?}", refused.diagnostics);
    assert_eq!(refused.diagnostics[0].code, Code::UnresolvedName);
    assert!(
        refused.diagnostics[0]
            .message
            .contains("`data.reviewed` as an assumption")
    );
    assert!(refused.findings.is_empty());
}

#[test]
fn an_entry_dotted_premise_keeps_its_own_kind() {
    let data = r#"
assumption reviewed : CalibrationAndInstrument
role demo.signal : Dimensionless
measurement obs : demo.signal = 1 +- 1 { assuming reviewed }
"#;
    let checks = r#"
assumption data.reviewed : StatisticalModel
measurement mine : demo.signal = 1 +- 1 { assuming data.reviewed }
theory model { predict demo.signal = 1 }
compare library : obs ~ model accept chi2 <= 1 by gaussian_ldlt
compare entry : mine ~ model accept chi2 <= 1 by gaussian_ldlt
"#;
    for import in ["import data (obs, demo.signal)", "import data"] {
        let entry = format!("{import}\n{checks}");
        let report = check_import(&entry, data, &MemoryStore::default());
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(
            report.findings["entry"].assumptions.assumptions["data.reviewed"].kind,
            AssumptionKind::StatisticalModel
        );
        assert_eq!(
            report.findings["library"].assumptions.assumptions["reviewed"].kind,
            AssumptionKind::CalibrationAndInstrument
        );
    }
}

#[test]
fn a_library_dotted_premise_keeps_its_own_kind_when_another_module_is_loaded() {
    let observation = r#"
role demo.signal : Dimensionless
measurement obs : demo.signal = 1 +- 1 { assuming other.reviewed }
"#;
    let local = format!("assumption other.reviewed : StatisticalModel\n{observation}");
    let check = r#"
theory model { predict demo.signal = 1 }
compare agreement : obs ~ model accept chi2 <= 1 by gaussian_ldlt
"#;
    let other = "assumption reviewed : CalibrationAndInstrument";
    let run = |entry: &str, data: &str| {
        check_with_modules(
            &[SourceFile::new("entry.plumb", entry)],
            &BTreeMap::from([module("data", 1, data), module("other", 2, other)]),
            &MemoryStore::default(),
        )
    };
    for selection in ["import data", "import data (obs, demo.signal)"] {
        for (entry_import, data_import) in [
            ("", ""),
            ("import other (reviewed as unused)", ""),
            ("", "import other (reviewed as unused)"),
        ] {
            let entry = format!("{selection}\n{entry_import}\n{check}");
            let data = format!("{data_import}\n{local}");
            let report = run(&entry, &data);
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            assert_eq!(
                report.findings["agreement"].assumptions.assumptions["other.reviewed"].kind,
                AssumptionKind::StatisticalModel
            );
        }

        let entry = format!("{selection}\nimport other (reviewed as unused)\n{check}");
        let report = run(&entry, observation);
        assert_eq!(report.diagnostics.len(), 1, "{:?}", report.diagnostics);
        assert_eq!(report.diagnostics[0].code, Code::UnresolvedName);
        assert!(report.diagnostics[0].message.contains("`other.reviewed`"));

        let direct = format!("import other (reviewed)\n{observation}");
        let entry = format!("{selection}\n{check}");
        let report = run(&entry, &direct);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(
            report.findings["agreement"].assumptions.assumptions["reviewed"].kind,
            AssumptionKind::CalibrationAndInstrument
        );
    }
}

#[test]
fn an_entry_prelude_shadow_does_not_hide_a_library_builtin() {
    let data = "def f(x: Dimensionless) = abs(-3)";
    for import in ["import data", "import data (f)"] {
        let entry = format!(
            "{import}\nassumption abs : StatisticalModel\nclaim agreement : f(0) == 3 by exact_rational"
        );
        let pass = check_import(&entry, data, &MemoryStore::default());
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        assert_eq!(
            pass.findings["agreement"].disposition.class_key(),
            "conditional_result"
        );

        let entry = entry.replace("f(0)", "abs(-3)");
        let refused = check_import(&entry, data, &MemoryStore::default());
        assert_eq!(refused.diagnostics.len(), 1, "{:?}", refused.diagnostics);
        assert_eq!(refused.diagnostics[0].code, Code::UnresolvedName);
        assert!(
            refused.diagnostics[0]
                .message
                .contains("`abs` as a callable name")
        );
        assert!(refused.findings.is_empty());
    }
}

#[test]
fn library_math_uses_builtin_functions_despite_entry_defs() {
    let store = MemoryStore::default();
    for import in ["import data", "import data (f)"] {
        for (call, expected) in [("abs(-3)", 3), ("sqrt(4)", 2), ("ln(1)", 0)] {
            let builtin = call.split_once('(').unwrap().0;
            let data = format!("def f(x: Dimensionless) = {call}");
            let entry = format!(
                r#"{import}
def {builtin}(y: Dimensionless) = 99
claim library_pass : f(0) == {expected} by exact_rational
claim library_conflict : f(0) == 99 by exact_rational
claim entry_pass : {call} == 99 by exact_rational
role demo.math : Dimensionless
measurement obs : demo.math = {expected} +- 1 {{}}
theory model {{ predict demo.math = f(0) }}
compare gaussian_result : obs ~ model accept chi2 <= 1 by gaussian_ldlt
compare graph_result : obs ~ model accept chi2 <= 1 by consistency_graph
"#
            );
            let report = check_import(&entry, &data, &store);
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            for name in ["library_pass", "entry_pass"] {
                assert_eq!(
                    report.findings[name].disposition.class_key(),
                    "conditional_result"
                );
            }
            assert_eq!(
                report.findings["library_conflict"].disposition.class_key(),
                "conflict"
            );
            for name in ["gaussian_result", "graph_result"] {
                let finding = &report.findings[name];
                assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
            }
        }
    }
}

#[test]
fn library_math_uses_builtin_pi_despite_entry_values() {
    let store = MemoryStore::default();
    for import in ["import data", "import data (f)"] {
        for shadow in ["def pi = 3", "convention pi : Dimensionless = 99"] {
            let entry =
                format!("{import}\n{shadow}\nclaim large : f(0) > 3.1 by interval_enclosure");
            let report = check_import(&entry, "def f(x: Dimensionless) = pi", &store);
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            assert_eq!(
                report.findings["large"].disposition.class_key(),
                "conditional_result"
            );
        }
    }
}

#[test]
fn library_names_cannot_fall_back_to_entry_declarations() {
    let store = MemoryStore::default();
    for import in ["import data", "import data (f)"] {
        for (helper, data) in [
            ("def helper = 5", "def f = helper"),
            ("def helper(x: Dimensionless) = 5", "def f = helper(0)"),
        ] {
            let entry = format!("{import}\n{helper}\nclaim wrong : f == 5 by exact_rational");
            let report = check_import(&entry, data, &store);
            assert_eq!(report.diagnostics.len(), 1, "{:?}", report.diagnostics);
            assert_eq!(report.diagnostics[0].code, Code::UnresolvedName);
            assert!(report.diagnostics[0].message.contains("`helper`"));
            assert!(report.findings.is_empty());
        }
    }
}

#[test]
fn selective_dependencies_require_qualification_for_unselected_exports() {
    let store = MemoryStore::default();
    for first in ["other", "zzz"] {
        for import in ["import data", "import data (f)"] {
            let entry = format!("{import}\nclaim result : f == 7 by exact_rational");
            for (name, expected) in [
                ("b".to_owned(), None),
                (format!("{first}.b"), Some("conditional_result")),
                ("zed.b".to_owned(), Some("conflict")),
            ] {
                let data = format!("import {first} (a)\nimport zed (cc)\ndef f = {name}");
                let report = check_with_modules(
                    &[SourceFile::new("entry.plumb", &entry)],
                    &BTreeMap::from([
                        module("data", 1, &data),
                        module(first, 2, "def a = 1\ndef b = 7"),
                        module("zed", 3, "def cc = 2\ndef b = 8"),
                    ]),
                    &store,
                );
                if let Some(expected) = expected {
                    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
                    assert_eq!(report.findings["result"].disposition.class_key(), expected);
                } else {
                    assert_eq!(report.diagnostics.len(), 1, "{:?}", report.diagnostics);
                    assert_eq!(report.diagnostics[0].code, Code::UnresolvedName);
                    assert!(report.diagnostics[0].message.contains("`b`"));
                    assert!(report.findings.is_empty());
                }
            }
        }
    }
}

#[test]
fn an_unselected_builtin_shadow_is_visible_only_by_qualification() {
    let store = MemoryStore::default();
    let data = "import other (marker)\ndef f(x: Dimensionless) = abs(-3)";
    let modules = BTreeMap::from([
        module("data", 1, data),
        module("other", 2, "def marker = 1\ndef abs(y: Dimensionless) = 99"),
    ]);
    for imports in [data, "import data", "import data (f)"] {
        let entry = format!("{imports}\nclaim result : f(0) == 3 by exact_rational");
        let report =
            check_with_modules(&[SourceFile::new("entry.plumb", &entry)], &modules, &store);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(
            report.findings["result"].disposition.class_key(),
            "conditional_result"
        );
    }
}

#[test]
fn competing_wildcard_bindings_do_not_select_a_builtin_shadow() {
    let modules = BTreeMap::from([
        module("data", 1, "import left\nimport right\ndef f = abs(-3)"),
        module("left", 2, "import left_impl (left_abs as abs)"),
        module("right", 3, "import right_impl (right_abs as abs)"),
        module("left_impl", 4, "def left_abs(x: Dimensionless) = 7"),
        module("right_impl", 5, "def right_abs(x: Dimensionless) = 8"),
    ]);
    for import in ["import data", "import data (f)"] {
        let entry = format!("{import}\nclaim result : f == 7 by exact_rational");
        let report = check_with_modules(
            &[SourceFile::new("entry.plumb", &entry)],
            &modules,
            &MemoryStore::default(),
        );
        assert_eq!(report.diagnostics.len(), 1, "{:?}", report.diagnostics);
        assert_eq!(report.diagnostics[0].code, Code::DuplicateDefinition);
        assert!(report.diagnostics[0].message.contains("`abs` is ambiguous"));
        assert!(report.findings.is_empty());
    }
}

#[test]
fn a_selected_inf_alias_is_a_finite_quantifier_endpoint() {
    let claim = r#"claim result : exists x in [0, inf], x == 2
  witness x = 2
  by exact_witness"#;
    let entry =
        format!("import data (upper as inf)\nclaim bound : inf == 1 by exact_rational\n{claim}");
    let report = check_import(&entry, "def upper = 1", &MemoryStore::default());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(
        report.findings["bound"].disposition.class_key(),
        "conditional_result"
    );
    assert!(matches!(
        report.findings["result"].disposition,
        plumb::domain::Disposition::Blocked {
            reason: RefusalReason::DomainViolation,
            ..
        }
    ));
    case(claim)
        .check()
        .assert_class("result", "conditional_result");
}

#[test]
fn a_library_premise_shadows_the_builtin_constant() {
    let data = "assumption pi : StatisticalModel\ndef f(x: Dimensionless) = pi";
    for import in ["import data", "import data (f)"] {
        let entry = format!("{import}\nclaim large : f(0) > 3 by interval_enclosure");
        let refused = check_import(&entry, data, &MemoryStore::default());
        assert_eq!(refused.diagnostics.len(), 1, "{:?}", refused.diagnostics);
        assert_eq!(refused.diagnostics[0].code, Code::UnresolvedName);
        assert!(refused.diagnostics[0].message.contains("`pi` as a name"));
        assert!(refused.findings.is_empty());
    }
}

#[test]
fn selective_import_refuses_a_non_callable_local_prelude_shadow() {
    let entry = "import data (f)\nclaim agreement : f(0) == 3 by exact_rational";
    let definition = "def f(x: Dimensionless) = abs(-3)";
    let store = MemoryStore::default();
    let pass = check_import(entry, definition, &store);
    assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
    assert_eq!(
        pass.findings["agreement"].disposition.class_key(),
        "conditional_result"
    );

    let refused = check_import(
        entry,
        &format!("assumption abs : StatisticalModel\n{definition}"),
        &store,
    );
    assert_eq!(refused.diagnostics.len(), 1, "{:?}", refused.diagnostics);
    assert_eq!(refused.diagnostics[0].code, Code::UnresolvedName);
    assert!(
        refused.diagnostics[0]
            .message
            .contains("`abs` as a callable name")
    );
    assert!(refused.findings.is_empty());
}

const CALIBRATION: &str = r#"
role demo.flux : Dimensionless
artifact rows_axis : Axes from "rows.json"
artifact parameters : Axes from "params.json"
artifact design : CSV layout matrix from "design.csv" axes parameters, rows_axis
measurement local_sample : Vector[rows_axis, Dimensionless] { value 4 noise gaussian(sigma = 1) }
fit cal : local_sample ~ linear(design) emit(t: demo.flux = q["p"]) by validated_gls
theory library_model { predict demo.flux = 0 }
compare frozen : cal.t ~ library_model accept chi2 <= 4 by gaussian_ldlt
"#;

fn calibration(input: &str) -> Case {
    calibration_with_design("demo.flux", input, "1", b"1,1\n")
}

fn calibration_with_design(sample: &str, input: &str, unit: &str, design: &[u8]) -> Case {
    let axes = |rows: &[&str], role: &str| {
        serde_json::json!({
            "schema_version": "plumb.axis_manifest/v1", "id": "manifest",
            "items": rows.iter().map(|id| serde_json::json!({
                "id": id, "role": role, "unit": unit, "coordinate": ""
            })).collect::<Vec<_>>()
        })
        .to_string()
        .into_bytes()
    };
    case(CALIBRATION)
        .with_artifact("rows_axis", axes(&["a", "b"], sample))
        .with_artifact("parameters", axes(&["p"], input))
        .with_artifact("design", design.to_vec())
}

#[test]
fn one_row_fit_uses_the_same_imported_role_as_its_scalar_emission() {
    let data = "role demo.flux : Dimensionless";
    let entry = r#"
role sample.flux : Dimensionless
artifact rows_axis : Axes from "rows.json"
artifact parameters : Axes from "params.json"
artifact design : CSV layout matrix from "design.csv" axes parameters, rows_axis
measurement local_sample : Vector[rows_axis, Dimensionless] { value 4 noise gaussian(sigma = 1) }
fit cal : local_sample ~ linear(design) emit(t: picked = q["p"]) by validated_gls
theory model {
  predict picked = 0
  predict local_role = 4
}
compare scalar_result : cal.t ~ model accept chi2 <= 4 by gaussian_ldlt
compare vector_result : cal ~ model accept chi2 <= 4 by gaussian_ldlt
"#;
    let store = calibration_with_design("sample.flux", "sample.flux", "1", b"1,0\n").store();
    for roles in [
        "demo.flux as picked",
        "demo.flux as first, demo.flux as picked",
    ] {
        for local in ["other.picked", "demo.flux"] {
            let entry = format!(
                "import data ({roles})\nrole {local} : Dimensionless\n{}",
                entry.replace("local_role", local)
            );
            let report = check_import(&entry, data, &store);
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            for name in ["scalar_result", "vector_result"] {
                let finding = &report.findings[name];
                assert_eq!(finding.disposition.class_key(), "conflict", "{finding:?}");
                assert_eq!(finding.measures["chi2"].as_interval().unwrap().lo, "16");
                assert_eq!(finding.measures["chi2"].as_interval().unwrap().hi, "16");
            }
        }
    }
}

#[test]
fn selective_import_preserves_covariance_with_a_fit_emission() {
    let data = r#"
role demo.flux : m
role demo.ref : m
artifact rows_axis : Axes from "rows.json"
artifact parameters : Axes from "params.json"
artifact design : CSV layout matrix from "design.csv" axes parameters, rows_axis
measurement local_sample : Vector[rows_axis, m] { value 4 m noise gaussian(sigma = 1 m) }
fit cal : local_sample ~ linear(design) emit(t: demo.flux = q["p"]) by validated_gls
measurement ref : demo.ref = -4 +- 1 m {}
assumption paired : StatisticalModel
correlated covar : ref, cal.t cov 0.75 m^2 assuming paired
"#;
    let check = r#"
theory model {
  predict demo.flux = 0 m
  predict demo.ref = 0 m
}
compare disagreement : ref, cal.t ~ model accept chi2 <= 64 by gaussian_ldlt
"#;
    let store = calibration_with_design("demo.flux", "demo.flux", "m", b"1,0\n").store();
    for import in ["import data", "import data (cal, ref, demo.flux, demo.ref)"] {
        let report = check_import(&format!("{import}\n{check}"), data, &store);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let finding = &report.findings["disagreement"];
        assert!(
            matches!(&finding.disposition, plumb::domain::Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                detail,
                ..
            } if detail.contains("cross covariance `covar`")),
            "{finding:?}"
        );
        assert!(finding.assumptions.contains("paired"));
    }
}

#[test]
fn fit_axis_refuses_wrong_case_and_suggests_the_declared_role() {
    let pass = calibration("demo.flux").check();
    pass.assert_clean().assert_class("cal", "compared");
    pass.assert_class("frozen", "conflict");
    let refused = calibration("Demo.FLUX").check();
    let diagnostic = refused.assert_code_at(Code::RoleMismatch, "design");
    assert!(
        diagnostic
            .message
            .contains("fit axis row `p` names role `Demo.FLUX`")
    );
    assert_eq!(diagnostic.help, ["did you mean `demo.flux`?"]);
    assert!(refused.report.findings.is_empty());
}

#[test]
fn selective_import_keeps_a_comparisons_fit_in_its_defining_module() {
    let entry = r#"
import data (frozen, rows_axis, design, demo.flux)
measurement entry_sample : Vector[rows_axis, Dimensionless] { value 0 noise gaussian(sigma = 1) }
fit cal : entry_sample ~ linear(design) emit(t: demo.flux = q["p"]) by validated_gls
theory entry_model { predict demo.flux = 0 }
compare own_fit : cal.t ~ entry_model accept chi2 <= 4 by gaussian_ldlt
compare library_fit : data.cal.t ~ entry_model accept chi2 <= 4 by gaussian_ldlt
compare after_library : cal.t ~ entry_model accept chi2 <= 4 by gaussian_ldlt
scope review { check after_library after frozen }
"#;
    let store = calibration("demo.flux").store();
    let report = check_import(entry, CALIBRATION, &store);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(
        report.findings["own_fit"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        report.findings["library_fit"].disposition.class_key(),
        "conflict"
    );
    assert!(matches!(&report.findings["after_library"].disposition,
        plumb::domain::Disposition::Blocked { reason: RefusalReason::BlockedByUpstream, blocked_by: Some(name), .. } if name == "frozen"));

    let agreement = check_import(entry, &CALIBRATION.replace("value 4", "value 0"), &store);
    assert!(
        agreement.diagnostics.is_empty(),
        "{:?}",
        agreement.diagnostics
    );
    assert_eq!(
        agreement.findings["after_library"].disposition.class_key(),
        "compared"
    );

    let missing = check_import(entry, &CALIBRATION.replace("emit(t:", "emit(u:"), &store);
    assert!(
        missing
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == Code::UnresolvedName
                && diagnostic.message.contains("`cal.t` as an observable")),
        "{:?}",
        missing.diagnostics
    );
    assert!(missing.findings.is_empty());
}

#[test]
fn selective_import_refuses_a_fit_member_of_a_local_non_fit() {
    let entry = r#"
import data (frozen, rows_axis, design, demo.flux)
measurement entry_sample : Vector[rows_axis, Dimensionless] { value 0 noise gaussian(sigma = 1) }
fit cal : entry_sample ~ linear(design) emit(t: demo.flux = q["p"]) by validated_gls
"#;
    let fit = CALIBRATION
        .lines()
        .find(|line| line.starts_with("fit cal :"))
        .unwrap();
    let data = edited(CALIBRATION, fit, "def cal = 1");
    let report = check_import(entry, &data, &calibration("demo.flux").store());
    assert_eq!(report.diagnostics.len(), 1, "{:?}", report.diagnostics);
    assert_eq!(report.diagnostics[0].code, Code::UnresolvedName);
    assert!(
        report.diagnostics[0]
            .message
            .contains("`cal.t` as an observable")
    );
    assert!(report.findings.is_empty());
}

#[test]
fn selective_import_refuses_a_dotted_expression_with_a_local_scalar_head() {
    let data = "def cal = 1\ndef readout = cal.t";
    let checks = "theory cal { def t = 42 }\nclaim captured : readout == 42 by exact_rational";
    for import in [
        "import data (readout)",
        "import data (cal as local_cal, readout)",
    ] {
        let entry = format!("{import}\n{checks}");
        let report = check_import(&entry, data, &MemoryStore::default());
        assert_eq!(report.diagnostics.len(), 1, "{:?}", report.diagnostics);
        assert_eq!(report.diagnostics[0].code, Code::UnresolvedName);
        assert!(report.diagnostics[0].message.contains("`cal.t` as a name"));
        assert!(report.findings.is_empty());
    }
}

// -- declared roles ------------------------------------------------------------------------------

const RANGE: &str = r#"
assumption stat.g : StatisticalModel

role demo.range : Mpc "A distance."

measurement far : demo.range {
  value 2 Mpc
  noise gaussian(sigma = 1 Mpc) assuming stat.g
}

measurement far_in_kpc : demo.range as kpc {
  value 2000 kpc
  noise gaussian(sigma = 1000 kpc) assuming stat.g
}

theory ruler {
  param d : Mpc
  predict demo.range = d
}

compare inferred_unit : far ~ ruler
  at     d = 3 Mpc
  accept chi2 <= 4
  by gaussian_ldlt

compare stated_unit : far_in_kpc ~ ruler
  at     d = 3 Mpc
  accept chi2 <= 4
  by gaussian_ldlt
"#;

#[test]
fn scalar_takes_its_unit_from_the_declared_role_or_checks_the_stated_one() {
    // Pass: the unit is inferred from the role, or stated in another unit of the same dimension.
    let pass = case(RANGE).check();
    pass.assert_clean();
    for name in ["inferred_unit", "stated_unit"] {
        pass.assert_class(name, "compared");
        pass.assert_measure(name, "chi2", Rat::ONE);
        assert_eq!(
            pass.finding(name).bridge_id.as_deref(),
            Some("ruler.demo.range")
        );
    }

    // Conflict: the same bridge, two parsecs further out.
    let conflict = case(&RANGE.replace("d = 3 Mpc", "d = 5 Mpc")).check();
    for name in ["inferred_unit", "stated_unit"] {
        conflict.assert_conflict(name, ConflictKind::DeclaredBudgetExceeded);
        conflict.assert_measure(name, "chi2", Rat::int(9));
    }

    // Refusal: a stated unit of another dimension is P0301 on the unit.
    let wrong = case(
        &edited(RANGE, "demo.range as kpc", "demo.range as kg")
            .replace("2000 kpc", "2000 kg")
            .replace("1000 kpc", "1000 kg"),
    )
    .check();
    wrong.assert_code_at(Code::DimensionMismatch, "kg");
    assert!(wrong.report.findings.is_empty());

    // Refusal: a role nobody declared is P0120 on the role, in an observable and in a bridge target.
    let undeclared = case(&edited(
        RANGE,
        "measurement far : demo.range",
        "measurement far : demo.reach",
    ))
    .check_expecting_diagnostics();
    undeclared.assert_code_at(Code::UnresolvedName, "demo.reach");
    assert!(undeclared.report.findings.is_empty());
    let untargeted = case(&edited(RANGE, "predict demo.range", "predict demo.reach"))
        .check_expecting_diagnostics();
    untargeted.assert_code_at(Code::UnresolvedName, "demo.reach");

    // Refusal: a role is a unit or `Dimensionless`, nothing else.
    let untyped = case(&edited(
        RANGE,
        "role demo.range : Mpc",
        "role demo.range : Axes",
    ))
    .check_expecting_diagnostics();
    untyped.assert_code_at(Code::UnresolvedName, "Axes");
}

#[test]
fn planck_length_uses_the_codata_g_uncertainty() {
    let checked = case(
        r#"
import std.core (hbar, G, G_codata2022, c)

role metrology.planck_length: m
assumption regime.planck_length_linearization: RegimeApproximation "First-order propagation of CODATA G uncertainty through the Planck length at its recommended central value."

-- CODATA 2022, doi:10.1103/RevModPhys.97.025002, Table XXXIII.
-- Scale the square root to order unity for the interval calculation.
def planck_length_at_g(g: m^3/kg/s^2): m = 1e-35 m * sqrt(hbar * g / (c^3 * (1e-35 m)^2))
def length_at_central_g: m = 1.616255024424e-35 m

claim central_value: abs(planck_length_at_g(G) - length_at_central_g) < 1e-47 m
  by interval_enclosure

-- d(length)/dG = length/(2 G). The affine value inherits the Gaussian width from G.
inference planck_length: metrology.planck_length {
  value length_at_central_g * (1 + (G_codata2022 - G) / (2 * G))
  assuming regime.planck_length_linearization
}

theory proposed_length {
  param length: m
  predict metrology.planck_length = length
}

compare published: planck_length ~ proposed_length
  at length = 1.616255e-35 m
  accept abs(pull) <= 1
  by gaussian_ldlt

compare within_propagated_width: planck_length ~ proposed_length
  at length = 1.616270e-35 m
  accept abs(pull) <= 1
  by gaussian_ldlt

compare incompatible: planck_length ~ proposed_length
  at length = 1.616300e-35 m
  accept abs(pull) <= 1
  by gaussian_ldlt
"#,
    )
    .check();
    checked.assert_clean();
    checked.assert_class("central_value", "conditional_result");
    checked.assert_class("published", "compared");
    checked.assert_class("within_propagated_width", "compared");
    checked.assert_conflict("incompatible", ConflictKind::DeclaredBudgetExceeded);

    let refused = case("def length = 1 l_Pl").check_expecting_diagnostics();
    refused.assert_code_at(Code::UnknownUnit, "l_Pl");
}

const FLUX_AXES: &str = r#"{
  "schema_version": "plumb.axis_manifest/v1",
  "id": "flux_2",
  "items": [
    {"id": "r1", "role": "demo.flux", "unit": "mag", "coordinate": "z=1"},
    {"id": "r2", "role": "flux", "unit": "mag", "coordinate": "z=2"}
  ]
}"#;

const FLUX: &str = r#"
assumption stat.g : StatisticalModel

role demo.flux : mag

artifact flux_axes  : Axes  from "data/flux.axes.json"  rows 2
artifact flux_table : Table from "data/flux.table.json" axes flux_axes rows 2

measurement fluxes : Vector[flux_axes, mag] {
  value flux_table["m"]
  noise gaussian(sigma = 1 mag) assuming stat.g
}

theory slope {
  param k : mag
  predict demo.flux(z) = k * z
}

compare row_fit : fluxes ~ slope
  at     k = 1 mag
  accept chi2 <= 4
  by gaussian_ldlt
"#;

fn flux_case(src: &str, axes: &str) -> Case {
    let table = format!(
        r#"{{"schema_version":"plumb.table/v1","id":"flux_values","axis_manifest_sha256":"{}","columns":["m"],"rows":[{{"label":"r1","values":{{"m":"1"}}}},{{"label":"r2","values":{{"m":"3"}}}}]}}"#,
        sha256_hex(axes.as_bytes())
    );
    case(src)
        .with_artifact("flux_axes", axes.as_bytes().to_vec())
        .with_artifact("flux_table", table.into_bytes())
}

#[test]
fn all_rows_of_one_vector_supply_its_conditioning_premises() {
    let source = FLUX.replace("role demo.flux", "assumption regime.first: RegimeApproximation\nassumption regime.second: RegimeApproximation\nassumption regime.third: RegimeApproximation\nrole demo.other: mag\nrole demo.flux")
        .replace("measurement fluxes", "inference fluxes")
        .replace("  value flux_table", "  conditioned on projection requires regime.first, regime.second, regime.third\n  value flux_table")
        .replace("predict demo.flux(z) = k * z", "predict demo.flux(z) = k * z assuming regime.first\n predict demo.other(z) = k * z assuming regime.second, regime.third");
    let axes = FLUX_AXES.replace("\"flux\"", "\"demo.other\"");
    for method in ["gaussian_ldlt", "consistency_graph"] {
        let report = flux_case(&source.replace("gaussian_ldlt", method), &axes).check();
        report.assert_clean().assert_class("row_fit", "compared");
    }
}

#[test]
fn axis_rows_name_declared_roles_by_full_path_or_unique_leaf() {
    // Pass: one row uses the full role path and the other its unique exact-case leaf.
    let pass = flux_case(FLUX, FLUX_AXES).check();
    pass.assert_clean();
    pass.assert_class("row_fit", "compared");
    // Row 1 predicts 1 mag (exact), row 2 predicts 2 mag against 3 mag.
    pass.assert_measure("row_fit", "chi2", Rat::ONE);

    // Conflict: the slope doubles.
    let conflict = flux_case(&FLUX.replace("k = 1 mag", "k = 4 mag"), FLUX_AXES).check();
    conflict.assert_conflict("row_fit", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_measure("row_fit", "chi2", Rat::int(9 + 25));

    // Refusal: the manifest names a role nobody declared.
    let undeclared = flux_case(&FLUX.replace("demo.flux", "demo.glow"), FLUX_AXES).check();
    let diagnostic = undeclared.assert_code_at(Code::RoleMismatch, "flux_axes");
    assert!(
        diagnostic
            .message
            .contains("`demo.flux`, which is not a declared role")
    );
    assert_eq!(
        diagnostic.help,
        [
            "did you mean `demo.glow`?",
            "use a declared role name, or declare this role with `role <path> : <unit>`",
        ]
    );
    assert!(undeclared.report.findings.is_empty());

    let wrong_case = flux_case(FLUX, &FLUX_AXES.replace("\"flux\"", "\"FLUX\"")).check();
    let diagnostic = wrong_case.assert_code_at(Code::RoleMismatch, "flux_axes");
    assert_eq!(diagnostic.help, ["did you mean `demo.flux`?"]);
    assert!(wrong_case.report.findings.is_empty());

    let different_case = FLUX.replace(
        "role demo.flux : mag",
        "role demo.flux : mag\nrole other.FLUX : mag",
    );
    flux_case(&different_case, FLUX_AXES).check().assert_clean();

    // Refusal: a dotted path is a full path, so another namespace with the same leaf does not match.
    let namespaced = flux_case(FLUX, &FLUX_AXES.replace("demo.flux", "other.flux")).check();
    namespaced.assert_code_at(Code::RoleMismatch, "flux_axes");

    // Refusal: a bare leaf that two declared roles share is ambiguous.
    let twin = edited(
        FLUX,
        "role demo.flux : mag\n",
        "role demo.flux : mag\nrole other.flux : mag\n",
    );
    let ambiguous = flux_case(&twin, FLUX_AXES).check();
    let diagnostic = ambiguous.assert_code_at(Code::RoleMismatch, "flux_axes");
    assert!(diagnostic.message.contains("several declared roles match"));
    assert_eq!(
        diagnostic.help,
        ["use one of the qualified role names: `demo.flux`, `other.flux`"]
    );

    // Refusal: the observable's unit must have the dimension of every role its rows name.
    let dimension = flux_case(
        &FLUX
            .replace("Vector[flux_axes, mag]", "Vector[flux_axes, km]")
            .replace("flux_table[\"m\"]", "flux_table[\"m\"] * 1 km")
            .replace("sigma = 1 mag", "sigma = 1 km"),
        FLUX_AXES,
    )
    .check();
    dimension.assert_code_at(Code::DimensionMismatch, "km");
}

#[test]
fn lookup_only_axis_manifests_may_omit_role() {
    let lookup_axes = r#"{
  "schema_version": "plumb.axis_manifest/v1",
  "id": "weights_2",
  "items": [
    {"id": "r1", "unit": "1", "coordinate": "i=0"},
    {"id": "r2", "unit": "1", "coordinate": "i=1"}
  ]
}"#;
    let table = format!(
        r#"{{"schema_version":"plumb.table/v1","id":"weights","axis_manifest_sha256":"{}","columns":["w"],"rows":[{{"label":"r1","values":{{"w":"2"}}}},{{"label":"r2","values":{{"w":"3"}}}}]}}"#,
        sha256_hex(lookup_axes.as_bytes())
    );
    let lookup_src = r#"
artifact w_axes : Axes from "data/w.axes.json" rows 2
artifact w_table : Table[Dimensionless] from "data/w.table.json" axes w_axes rows 2

claim weight_sum : sum(r in w_table, r["w"]) == 5
  by exact_rational
"#;
    // Pass: a lookup-only manifest omitting `role` backs a typed table fold.
    let pass = case(lookup_src)
        .with_artifact("w_axes", lookup_axes.as_bytes().to_vec())
        .with_artifact("w_table", table.as_bytes().to_vec())
        .check();
    pass.assert_clean();
    pass.assert_class("weight_sum", "conditional_result");

    // Conflict: an inconsistent sum against the same lookup-only table.
    let conflict = case(&lookup_src.replace("== 5", "== 6"))
        .with_artifact("w_axes", lookup_axes.as_bytes().to_vec())
        .with_artifact("w_table", table.as_bytes().to_vec())
        .check();
    conflict.assert_conflict("weight_sum", ConflictKind::ExactWitness);

    // Refusal: using a role-less manifest on a vector observable is P0302.
    let no_role_obs = flux_case(
        FLUX,
        &FLUX_AXES
            .replace(r#""role": "demo.flux", "#, "")
            .replace(r#""role": "flux", "#, ""),
    )
    .check();
    let diagnostic = no_role_obs.assert_code_at(Code::RoleMismatch, "flux_axes");
    assert!(
        diagnostic.message.contains("omits `role`"),
        "{diagnostic:?}"
    );
    assert!(no_role_obs.report.findings.is_empty());

    // Refusal: using a role-less manifest as a fit parameter axis is P0302.
    let no_role_params = r#"{"schema_version":"plumb.axis_manifest/v1","id":"manifest","items":[{"id":"p","unit":"1","coordinate":""}]}"#;
    let no_role_fit = calibration("demo.flux")
        .with_artifact("parameters", no_role_params.as_bytes().to_vec())
        .check();
    let diagnostic = no_role_fit.assert_code_at(Code::RoleMismatch, "design");
    assert!(
        diagnostic.message.contains("omits `role`"),
        "{diagnostic:?}"
    );
    assert!(no_role_fit.report.findings.is_empty());
}

#[test]
fn an_axis_role_is_unambiguous_when_imported_under_two_aliases() {
    let checks = FLUX
        .replace("role demo.flux : mag\n", "")
        .replace("predict demo.flux(z)", "predict second(z)");
    let entry = format!("import data (demo.flux as first, demo.flux as second)\n{checks}");
    let store = flux_case(&entry, FLUX_AXES).store();
    let report = check_import(&entry, "role demo.flux : mag", &store);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let finding = &report.findings["row_fit"];
    assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    assert_eq!(finding.measures["chi2"], "1");
}

#[test]
fn a_reduction_arm_takes_the_row_coordinate_and_reads_its_sibling() {
    // The theory bridges only a slope; a reviewed reduction turns it into the flux of every row and
    // reads its own sibling role applied to the row's coordinate.
    let reduced = edited(
        FLUX,
        "  predict demo.flux(z) = k * z\n}",
        "  predict demo.slope = k\n}\nrole demo.slope : mag\nrole demo.line : mag\nrule flux_from_slope : (demo.slope) -> demo.line, demo.flux\n  {\n    demo.line(z) = demo.slope * z\n    demo.flux(z) = line(z) + 0 * slope\n  }\n",
    );
    // Pass: the same prediction as the direct bridge, one mag off on the second row.
    let pass = flux_case(&reduced, FLUX_AXES).check();
    pass.assert_clean();
    pass.assert_class("row_fit", "compared");
    pass.assert_measure("row_fit", "chi2", Rat::ONE);
    assert_eq!(
        pass.finding("row_fit").bridge_id.as_deref(),
        Some("flux_from_slope(slope.demo.slope)")
    );
    // Conflict: a steeper slope.
    let conflict = flux_case(&reduced.replace("k = 1 mag", "k = 4 mag"), FLUX_AXES).check();
    conflict.assert_conflict("row_fit", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_measure("row_fit", "chi2", Rat::int(9 + 25));
    // Refusal: without the bridge onto the reduction's input no arm produces the rows' role.
    let headless = flux_case(
        &edited(&reduced, "  predict demo.slope = k\n", ""),
        FLUX_AXES,
    )
    .check();
    headless.assert_blocked("row_fit", RefusalReason::MissingBridge);
}

// -- role-targeted bridges -------------------------------------------------------------------------

const LEVELS: &str = r#"
assumption stat.g : StatisticalModel

role demo.level : Dimensionless

measurement first : demo.level {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
}

measurement second : demo.level {
  value 3
  noise gaussian(sigma = 1) assuming stat.g
}

theory flat {
  param theta : Dimensionless
  predict demo.level = theta
}

theory bare {
  param theta : Dimensionless
}

compare both : first, second ~ flat
  at     theta = 2
  accept chi2 <= 4
  by gaussian_ldlt

compare both_boxed : first, second ~ flat
  at     theta in [0, 4]
  accept chi2 <= 4
  by consistency_graph

compare named : first, second ~ flat.demo.level
  at     theta = 2
  accept chi2 <= 4
  by gaussian_ldlt
"#;

#[test]
fn one_bridge_serves_every_observable_of_its_role() {
    // Pass: neither observable is named by the bridge; both record the role it targets.
    let pass = case(LEVELS).check();
    pass.assert_clean();
    for name in ["both", "named"] {
        pass.assert_class(name, "compared");
        pass.assert_measure(name, "chi2", Rat::int(2));
    }
    pass.assert_class("both_boxed", "compared");
    for name in ["both", "both_boxed", "named"] {
        assert_eq!(
            pass.finding(name).bridge_id.as_deref(),
            Some("flat.demo.level")
        );
    }

    // Conflict: the two records disagree by more than the budget allows at any level.
    let tight = LEVELS.replace("accept chi2 <= 4", "accept chi2 <= 1");
    let conflict = case(&tight).check();
    conflict.assert_conflict("both", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_conflict("both_boxed", ConflictKind::CertifiedEnclosure);
    conflict.assert_conflict("named", ConflictKind::DeclaredBudgetExceeded);

    // Refusal: a theory with no bridge onto the role, under either kernel.
    let unbridged =
        case(&LEVELS.replace("first, second ~ flat\n", "first, second ~ bare\n")).check();
    unbridged.assert_clean();
    unbridged.assert_blocked("both", RefusalReason::MissingBridge);
    unbridged.assert_blocked("both_boxed", RefusalReason::MissingBridge);
    unbridged.assert_class("named", "compared");

    // Refusal: a named bridge that does not target the observed role.
    let elsewhere = edited(
        LEVELS,
        "  predict demo.level = theta\n}",
        "  predict demo.level = theta\n  predict demo.depth = theta\n}\nrole demo.depth",
    )
    .replace(
        "first, second ~ flat.demo.level",
        "first, second ~ flat.demo.depth",
    );
    let off_role = case(&elsewhere).check();
    off_role.assert_clean();
    off_role.assert_blocked("named", RefusalReason::MissingBridge);
    off_role.assert_class("both", "compared");
}

#[test]
fn two_bridges_onto_one_role_are_ambiguous_until_one_is_named() {
    let levels = LEVELS.replace(
        "theory flat {",
        "theory flat {\n  predict level_again { demo.level = theta + 0 }",
    );
    let twice = format!(
        "{levels}\ncompare expected : first ~ flat\n  at     theta = 1\n  accept chi2 <= 4\n  expect blocked ambiguous_bridge\n  by gaussian_ldlt\n"
    );
    let checked = case(&twice).check();
    checked.assert_clean();
    // Refusal: the theory has two bridges onto the role, so neither kernel picks one.
    for name in ["both", "both_boxed", "expected"] {
        let finding = checked.assert_blocked(name, RefusalReason::AmbiguousBridge);
        assert_eq!(finding.bridge_id, None);
    }
    checked.assert_expectation("expected", true);
    // Pass: naming one of them is not ambiguous.
    checked.assert_class("named", "compared");
    checked.assert_measure("named", "chi2", Rat::int(2));
}

#[test]
fn arms_must_produce_exactly_the_target_roles() {
    let two_roles = r#"
role demo.height : Dimensionless
role demo.width  : Dimensionless

role demo.input
rule box_shape : (demo.input) -> demo.height, demo.width {
    demo.height = input
    demo.width = 2 * height
}

"#;
    // Pass: arms are labelled by full path or leaf, and an arm reads a sibling by its leaf.
    case(two_roles).check().assert_clean();

    // Refusal: a declared role that is not a target, a target with no arm, a second arm for one role,
    // and `=>` for a bridge with two targets.
    let stray = case(&edited(
        two_roles,
        "    demo.width = 2 * height",
        "    demo.height = 2 * input",
    ))
    .check_expecting_diagnostics();
    stray.assert_code_at(Code::DuplicateDefinition, "demo.height");
    stray.assert_code_at(Code::RoleMismatch, "demo.width");
    let foreign = case(&format!(
        "role demo.depth : Dimensionless\n{}",
        edited(two_roles, "demo.width =", "demo.depth =")
    ))
    .check_expecting_diagnostics();
    foreign.assert_code_at(Code::RoleMismatch, "demo.depth");
    let unknown = case(&edited(two_roles, "demo.width =", "girth =")).check_expecting_diagnostics();
    unknown.assert_code_at(Code::UnresolvedName, "girth");
    let shorthand = case(&edited(
        two_roles,
        "    demo.height = input\n    demo.width = 2 * height\n",
        "  = input\n",
    ))
    .check_expecting_diagnostics();
    shorthand.assert_code(Code::UnexpectedToken);

    // Refusal: an arm must have the dimension of the role it produces.
    let dimension = case(&edited(
        two_roles,
        "    demo.height = input",
        "    demo.height = input * 1 m",
    ))
    .check();
    dimension.assert_code_at(Code::DimensionMismatch, "input * 1 m");
}

// -- bridge-scoped grants --------------------------------------------------------------------------

const GRANTS: &str = r#"
assumption stat.g      : StatisticalModel
assumption regime.near : RegimeApproximation "Valid close to the template."
assumption regime.far  : RegimeApproximation "Valid far from the template."
assumption calibration.near_bridge : CalibrationAndInstrument "Calibration the near bridge relies on."

role demo.near : Dimensionless
role demo.far  : Dimensionless

inference near_fit : demo.near {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on near_template requires regime.near
}

inference far_fit : demo.far {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on far_template requires regime.far
}

theory model {
  param theta : Dimensionless
  predict demo.near = theta
    assuming regime.near, calibration.near_bridge
  predict demo.far = theta
    assuming regime.far
}

compare near_only : near_fit ~ model
  at     theta = 1
  accept chi2 <= 4
  by gaussian_ldlt

compare near_boxed : near_fit ~ model
  at     theta in [0, 2]
  accept chi2 <= 4
  by consistency_graph

compare far_only : far_fit ~ model
  at     theta = 1
  accept chi2 <= 4
  by gaussian_ldlt

compare near_and_far : near_fit, far_fit ~ model
  at     theta = 1
  accept chi2 <= 4
  by gaussian_ldlt
"#;

#[test]
fn a_bridge_grants_only_the_comparisons_that_use_it() {
    // Pass: each comparison carries the grants of the bridges it evaluates, and no others.
    let pass = case(GRANTS).check();
    pass.assert_clean();
    for name in ["near_only", "near_boxed"] {
        pass.assert_class(name, "compared");
        assert_eq!(
            pass.finding(name).bridge_id.as_deref(),
            Some("model.demo.near")
        );
        let ledger = pass.assumptions(name);
        assert!(ledger.contains("regime.near"), "{name}: {ledger:?}");
        assert!(
            !ledger.contains("regime.far"),
            "`{name}` never evaluates `to_far`, yet its grant is on the ledger: {ledger:?}"
        );
    }
    pass.assert_assumptions(
        "near_only",
        &["calibration.near_bridge", "regime.near", "stat.g"],
    );
    // A grant nothing requires is still on the ledger, attributed to the bridge that makes it.
    let granted = &pass.finding("near_only").assumptions.assumptions["calibration.near_bridge"];
    assert_eq!(granted.introduced_by.as_deref(), Some("model.demo.near"));
    pass.assert_class("far_only", "compared");
    pass.assert_assumptions("far_only", &["regime.far", "stat.g"]);
    pass.assert_class("near_and_far", "compared");
    pass.assert_assumptions(
        "near_and_far",
        &[
            "calibration.near_bridge",
            "regime.far",
            "regime.near",
            "stat.g",
        ],
    );
    assert_eq!(
        pass.finding("near_and_far").bridge_id.as_deref(),
        Some("model.demo.near,model.demo.far")
    );

    // Conflict: granted and evaluated, the prediction misses.
    let conflict = case(&GRANTS.replace("theta = 1", "theta = 9")).check();
    conflict.assert_conflict("near_only", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_measure("near_only", "chi2", Rat::int(64));

    // Refusal: the grant sits on a bridge the comparison does not use, so it does not leak across.
    let misplaced = edited(
        GRANTS,
        "  assuming regime.near, calibration.near_bridge\n",
        "",
    )
    .replace("assuming regime.far", "assuming regime.far, regime.near");
    let refused = case(&misplaced).check();
    refused.assert_clean();
    for name in ["near_only", "near_boxed"] {
        refused.assert_blocked_by(name, RefusalReason::IncompatibleConditioning, "regime.near");
        assert!(!refused.assumptions(name).contains("regime.far"));
    }
    refused.assert_blocked_by(
        "near_and_far",
        RefusalReason::IncompatibleConditioning,
        "regime.near",
    );

    // Refusal: a grant must name a declared assumption.
    let unknown = case(&edited(
        GRANTS,
        "assuming regime.near,",
        "assuming regime.nowhere,",
    ))
    .check_expecting_diagnostics();
    unknown.assert_code_at(Code::UnresolvedName, "regime.nowhere");
}

// -- reviewed reductions ---------------------------------------------------------------------------

const REDUCED: &str = r#"
assumption stat.g            : StatisticalModel
assumption ontology.recomb   : PhysicalOntology "Standard recombination history."
assumption regime.background : RegimeApproximation "Flat background expansion."

role particle.delta_neff : Dimensionless
role cosmo.drag          : Mpc
role cosmo.rate          : km/s/Mpc
role cosmo.product       : km/s

inference drag_fit : cosmo.drag {
  value 145.53 Mpc
  noise gaussian(sigma = 1 Mpc) assuming stat.g
  conditioned on recomb_fit requires ontology.recomb
}

inference product_fit : cosmo.product {
  value 10187.1 km/s
  noise gaussian(sigma = 10 km/s) assuming stat.g
  conditioned on background_fit requires ontology.recomb, regime.background
}

theory early {
  param H0    : km/s/Mpc
  param dneff : Dimensionless
  predict cosmo.rate = H0
  predict particle.delta_neff = dneff
}

rule rd_from_delta_neff : (particle.delta_neff) -> cosmo.drag
  grants ontology.recomb
  = 147 Mpc * (1 - delta_neff / 100)

rule product_from_background : (cosmo.rate, cosmo.drag) -> cosmo.product
  grants regime.background
  = rate * cosmo.drag

compare one_hop : drag_fit ~ early
  at     dneff = 1
  accept chi2 <= 4
  by gaussian_ldlt

compare two_hops : product_fit ~ early
  at     H0 = 70 km/s/Mpc, dneff = 1
  accept chi2 <= 4
  by gaussian_ldlt

compare two_hops_boxed : product_fit ~ early
  at     H0 = 70 km/s/Mpc, dneff in [0, 2]
  accept chi2 <= 4
  by consistency_graph
"#;

#[test]
fn reductions_compose_from_the_theory_bridges_to_the_observed_role() {
    // Pass: no bridge of `early` targets `cosmo.drag` or `cosmo.product`; the reviewed reductions
    // reach them from the roles the theory does produce, and their grants join the ledger.
    let pass = case(REDUCED).check();
    pass.assert_clean();
    pass.assert_class("one_hop", "compared");
    pass.assert_measure("one_hop", "chi2", Rat::ZERO);
    assert_eq!(
        pass.finding("one_hop").bridge_id.as_deref(),
        Some("rd_from_delta_neff(early.particle.delta_neff)")
    );
    pass.assert_assumptions("one_hop", &["ontology.recomb", "stat.g"]);
    let recomb = &pass.finding("one_hop").assumptions.assumptions["ontology.recomb"];
    assert_eq!(recomb.introduced_by.as_deref(), Some("drag_fit"));

    pass.assert_class("two_hops", "compared");
    pass.assert_measure("two_hops", "chi2", Rat::ZERO);
    assert_eq!(
        pass.finding("two_hops").bridge_id.as_deref(),
        Some(
            "product_from_background(early.cosmo.rate,rd_from_delta_neff(early.particle.delta_neff))"
        )
    );
    pass.assert_assumptions(
        "two_hops",
        &["ontology.recomb", "regime.background", "stat.g"],
    );
    pass.assert_class("two_hops_boxed", "compared");
    assert_eq!(
        pass.finding("two_hops_boxed").bridge_id,
        pass.finding("two_hops").bridge_id
    );

    // Conflict: three extra species shorten the ruler by 4.41 Mpc and the product by 308.7 km/s.
    let conflict = case(
        &REDUCED
            .replace("dneff = 1", "dneff = 4")
            .replace("dneff in [0, 2]", "dneff in [3, 5]"),
    )
    .check();
    conflict.assert_conflict("one_hop", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_measure("one_hop", "chi2", rat(441, 100).pow(2));
    conflict.assert_conflict("two_hops", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_conflict("two_hops_boxed", ConflictKind::CertifiedEnclosure);

    // Refusal: without the bridge onto the input role no chain starts.
    let headless = edited(REDUCED, "  predict particle.delta_neff = dneff\n", "");
    let missing = case(&headless).check();
    missing.assert_clean();
    for name in ["one_hop", "two_hops", "two_hops_boxed"] {
        missing.assert_blocked(name, RefusalReason::MissingBridge);
    }

    // Refusal: a reduction's grants satisfy conditioning only because the reduction is used.
    let ungranted = case(&edited(REDUCED, "  grants regime.background\n", "")).check();
    ungranted.assert_class("one_hop", "compared");
    ungranted.assert_blocked_by(
        "two_hops",
        RefusalReason::IncompatibleConditioning,
        "regime.background",
    );
}

#[test]
fn two_reductions_onto_one_role_are_ambiguous_and_a_direct_bridge_outranks_them() {
    // Refusal: a second reviewed route to the drag horizon leaves no single chain, for the role itself
    // and for everything composed on top of it.
    let forked = format!(
        "{REDUCED}\nrule rd_fixed : (particle.delta_neff) -> cosmo.drag\n  grants ontology.recomb\n  = 147 Mpc + 0 Mpc * delta_neff\n"
    );
    let ambiguous = case(&forked).check();
    ambiguous.assert_clean();
    for name in ["one_hop", "two_hops", "two_hops_boxed"] {
        ambiguous.assert_blocked(name, RefusalReason::AmbiguousBridge);
    }

    // Refusal: one clean route does not excuse a second route that runs through an ambiguous input.
    let reduced = REDUCED.replace("theory early {", "theory early {\n  predict sound_a { cosmo.sound = dneff }\n  predict sound_b { cosmo.sound = dneff + 0 }");
    let through_fork = format!(
        "{reduced}\nrole cosmo.sound\nrule rd_from_sound : (cosmo.sound) -> cosmo.drag\n  grants ontology.recomb\n  = 147 Mpc * (1 - sound / 100)\n"
    );
    let forked_input = case(&through_fork).check();
    forked_input.assert_clean();
    for name in ["one_hop", "two_hops", "two_hops_boxed"] {
        let finding = forked_input.assert_blocked(name, RefusalReason::AmbiguousBridge);
        let plumb::domain::Disposition::Blocked { detail, .. } = &finding.disposition else {
            unreachable!("asserted blocked");
        };
        assert!(
            detail.contains("`early.sound_a` and `early.sound_b`"),
            "{detail}"
        );
    }

    // Pass: a bridge of the theory itself outranks every reduction, so nothing is ambiguous.
    let direct = forked.replace(
        "theory early {", "theory early {\n  predict cosmo.drag = 145.53 Mpc + 0 Mpc * dneff\n    assuming ontology.recomb"
    );
    let pass = case(&direct).check();
    pass.assert_clean();
    pass.assert_class("one_hop", "compared");
    assert_eq!(
        pass.finding("one_hop").bridge_id.as_deref(),
        Some("early.cosmo.drag")
    );
    assert_eq!(
        pass.finding("two_hops").bridge_id.as_deref(),
        Some("product_from_background(early.cosmo.rate,early.cosmo.drag)")
    );

    // Refusal: the direct bridge replaces the reduction and its grants with it.
    let bare = case(&direct.replace(
        "  predict cosmo.drag = 145.53 Mpc + 0 Mpc * dneff\n    assuming ontology.recomb\n",
        "  predict cosmo.drag = 145.53 Mpc + 0 Mpc * dneff\n",
    ))
    .check();
    bare.assert_blocked_by(
        "one_hop",
        RefusalReason::IncompatibleConditioning,
        "ontology.recomb",
    );
}

#[test]
fn reduction_cycles_and_ill_typed_reductions_are_rejected_statically() {
    // Refusal: two reductions that produce each other's input are a dependency cycle.
    let cyclic = format!(
        "{REDUCED}\nrule neff_from_rd : (cosmo.drag) -> particle.delta_neff\n  = 100 * (1 - drag / (147 Mpc))\n"
    );
    let checked = case(&cyclic).check();
    let cycle = checked.assert_code(Code::DependencyCycle);
    for member in ["rule `rd_from_delta_neff`", "rule `neff_from_rd`"] {
        assert!(cycle.message.contains(member), "{}", cycle.message);
    }
    assert!(checked.report.findings.is_empty());

    // Refusal: a reduction that reads its own target.
    let own = case(&edited(
        REDUCED,
        "(particle.delta_neff) -> cosmo.drag",
        "(particle.delta_neff, cosmo.drag) -> cosmo.drag",
    ))
    .check();
    own.assert_code(Code::DependencyCycle);

    // Refusal: inputs and targets are declared roles, and an arm has its target's dimension.
    let unknown = case(&edited(
        REDUCED,
        "(particle.delta_neff) -> cosmo.drag",
        "(particle.delta_nu) -> cosmo.drag",
    ))
    .check_expecting_diagnostics();
    unknown.assert_code_at(Code::UnresolvedName, "particle.delta_nu");
    let dimension = case(&edited(REDUCED, "= rate * cosmo.drag", "= rate * rate")).check();
    dimension.assert_code_at(Code::DimensionMismatch, "rate * rate");
}

fn hop_chain(hops: usize) -> String {
    let mut src = String::from(
        "assumption stat.g : StatisticalModel\n\ntheory seed {\n  param x : Dimensionless\n  predict hop.s0 = x\n}\n\nrole hop.s0 : Dimensionless\n\n",
    );
    for k in 1..=hops {
        src.push_str(&format!(
            "role hop.s{k} : Dimensionless\n\nrule step{k} : (hop.s{}) -> hop.s{k}\n  = s{} + 1\n\n",
            k - 1,
            k - 1
        ));
    }
    src.push_str(&format!(
        "measurement end : hop.s{hops} {{\n  value {hops}\n  noise gaussian(sigma = 1) assuming stat.g\n}}\n\ncompare chain : end ~ seed\n  at     x = 0\n  accept chi2 <= 1\n  by gaussian_ldlt\n"
    ));
    src
}

#[test]
fn composition_stops_after_six_reductions() {
    // Pass: six hops compose, each adding one.
    let six = case(&hop_chain(6)).check();
    six.assert_clean();
    six.assert_class("chain", "compared");
    six.assert_measure("chain", "chi2", Rat::ZERO);
    assert_eq!(
        six.finding("chain").bridge_id.as_deref(),
        Some("step6(step5(step4(step3(step2(step1(seed.hop.s0))))))")
    );
    // Conflict: the same chain from another seed.
    let off = case(&hop_chain(6).replace("x = 0", "x = 3")).check();
    off.assert_conflict("chain", ConflictKind::DeclaredBudgetExceeded);
    off.assert_measure("chain", "chi2", Rat::int(9));
    // Refusal: a seventh hop is beyond the bounded search.
    let seven = case(&hop_chain(7)).check();
    seven.assert_clean();
    seven.assert_blocked("chain", RefusalReason::MissingBridge);
}

// -- theory inheritance and default boxes ----------------------------------------------------------

const FAMILY: &str = r#"
assumption stat.g             : StatisticalModel
assumption regime.standard    : RegimeApproximation "The standard response."
assumption regime.linear      : RegimeApproximation "Linear in the amplitude."
assumption ontology.candidate : PhysicalOntology "A candidate component."

role demo.signal : Dimensionless

inference signal_fit : demo.signal {
  value 6
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on standard_fit requires regime.standard
}

theory parent {
  param amp : Dimensionless in [0, 10]
  assume regime.linear
  def gain = 2
  def spare = 7
  predict demo.signal = amp * gain
    assuming regime.standard
}

theory same extends parent {
}

theory tweaked extends parent {
  override def spare = 8
}

theory narrowed extends parent {
  override param amp : Dimensionless in [5/2, 7/2]
}

theory swapped extends parent {
  assume ontology.candidate
  override def gain = 3
}

theory pinned extends parent {
  override def amp = 3
}

compare inherits : signal_fit ~ same
  at     amp = 3
  accept chi2 <= 1
  by gaussian_ldlt

compare unrelated_override : signal_fit ~ tweaked
  at     amp = 3
  accept chi2 <= 1
  by gaussian_ldlt

compare narrowed_box : signal_fit ~ narrowed
  accept chi2 <= 1
  by consistency_graph

compare swapped_def : signal_fit ~ swapped
  at     amp = 2
  accept chi2 <= 1
  by gaussian_ldlt

compare pinned_param : signal_fit ~ pinned
  accept chi2 <= 1
  by gaussian_ldlt
"#;

#[test]
fn inherited_group_grants_cover_the_reads_of_every_arm() {
    let base = FAMILY.replace("role demo.signal", "role demo.other : Dimensionless\nmeasurement other : demo.other = 7 +- 1\nrole demo.signal")
        .replace("predict demo.signal = amp * gain\n    assuming regime.standard", "predict pair assuming regime.standard {\n demo.signal = amp * gain\n demo.other = spare\n }");
    for (child, class) in [("narrowed", "compared"), ("tweaked", "blocked")] {
        let src = format!(
            "{base}\ncompare paired: signal_fit, other ~ {child}\n at amp = 3\n accept chi2 <= 1\n by gaussian_ldlt\ncompare single: signal_fit ~ {child}\n at amp = 3\n accept chi2 <= 1\n by gaussian_ldlt"
        );
        let report = case(&src).check();
        report.assert_clean();
        for name in ["paired", "single"] {
            if class == "blocked" {
                report.assert_blocked_by(
                    name,
                    RefusalReason::IncompatibleConditioning,
                    "regime.standard",
                );
            } else {
                report.assert_class(name, class);
                case(&src.replace("value 6", "value 12"))
                    .check()
                    .assert_conflict(name, ConflictKind::DeclaredBudgetExceeded);
            }
        }
    }
}

#[test]
fn a_child_theory_inherits_parameters_defs_grants_and_bridges() {
    // Pass: `same` declares nothing, `tweaked` replaces a def the bridge never reads, and `narrowed`
    // only narrows a parameter's box; each keeps the parent's bridge and that bridge's grant.
    let pass = case(FAMILY).check();
    pass.assert_clean();
    for name in ["inherits", "unrelated_override", "narrowed_box"] {
        pass.assert_class(name, "compared");
        assert_eq!(
            pass.finding(name).bridge_id.as_deref(),
            Some("parent.demo.signal")
        );
        let ledger = pass.assumptions(name);
        for inherited in ["regime.linear", "regime.standard"] {
            assert!(ledger.contains(inherited), "{name}: {ledger:?}");
        }
    }
    pass.assert_measure("inherits", "chi2", Rat::ZERO);
    pass.assert_assumptions("inherits", &["regime.linear", "regime.standard", "stat.g"]);

    // Conflict: the inherited bridge reads the child's inherited members at another amplitude.
    let conflict = case(&FAMILY.replace("at     amp = 3", "at     amp = 5")).check();
    for name in ["inherits", "unrelated_override"] {
        conflict.assert_conflict(name, ConflictKind::DeclaredBudgetExceeded);
        conflict.assert_measure(name, "chi2", Rat::int(16));
    }
}

#[test]
fn replacing_what_an_inherited_bridge_reads_drops_that_bridges_grants() {
    // Refusal: `swapped` replaces `gain`, which `parent_signal` reads, and `pinned` replaces the
    // parameter `amp` by a def; the bridge still predicts for them, but no longer vouches for the
    // parent's regime, so the conditioned record refuses them.
    let refused = case(FAMILY).check();
    for name in ["swapped_def", "pinned_param"] {
        refused.assert_blocked_by(
            name,
            RefusalReason::IncompatibleConditioning,
            "regime.standard",
        );
        let ledger = refused.assumptions(name);
        // What the theory itself grants is inherited; only the bridge's own grant is dropped.
        assert!(ledger.contains("regime.linear"), "{name}: {ledger:?}");
    }
    assert!(
        refused
            .assumptions("swapped_def")
            .contains("ontology.candidate")
    );

    // Pass: a child that vouches for the regime itself is compared through the inherited bridge,
    // which reads the child's `gain`: 2 * 3 = 6.
    let vouched = FAMILY.replace(
        "  assume ontology.candidate\n",
        "  assume ontology.candidate, regime.standard\n",
    );
    let pass = case(&vouched).check();
    pass.assert_class("swapped_def", "compared");
    pass.assert_measure("swapped_def", "chi2", Rat::ZERO);
    let standard = &pass.finding("swapped_def").assumptions.assumptions["regime.standard"];
    assert_eq!(standard.introduced_by.as_deref(), Some("signal_fit"));

    // Conflict: at the parent's best amplitude the child's gain overshoots: 3 * 3 = 9.
    let conflict = case(&vouched.replace("at     amp = 2", "at     amp = 3")).check();
    conflict.assert_conflict("swapped_def", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_measure("swapped_def", "chi2", Rat::int(9));
}

#[test]
fn a_childs_own_bridge_replaces_its_parents_for_that_role() {
    // Refusal: the child bridges the role itself, so the parent's bridge and its grant are not
    // inherited for it.
    let own = FAMILY.replace(
        "theory same extends parent {\n}\n",
        "theory same extends parent {\n  override predict demo.signal = amp * gain\n}\n\n",
    );
    let refused = case(&own).check();
    refused.assert_clean();
    refused.assert_blocked_by(
        "inherits",
        RefusalReason::IncompatibleConditioning,
        "regime.standard",
    );
    // The parent's other children still inherit the parent's bridge: nothing is ambiguous.
    refused.assert_class("unrelated_override", "compared");

    // Pass: the child's bridge may grant the regime in its own name.
    let granted = own.replace(
        "theory same extends parent {\n  override predict demo.signal = amp * gain\n",
        "theory same extends parent {\n  override predict demo.signal = amp * gain\n    assuming regime.standard\n",
    );
    let pass = case(&granted).check();
    pass.assert_class("inherits", "compared");
    assert_eq!(
        pass.finding("inherits").bridge_id.as_deref(),
        Some("same.demo.signal")
    );
    let standard = &pass.finding("inherits").assumptions.assumptions["regime.standard"];
    assert_eq!(standard.introduced_by.as_deref(), Some("signal_fit"));

    // Conflict: the child's bridge is the one evaluated.
    let conflict = case(&granted.replace(
        "theory same extends parent {\n  override predict demo.signal = amp * gain",
        "theory same extends parent {\n  override predict demo.signal = amp * gain + 3",
    ))
    .check();
    conflict.assert_conflict("inherits", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_measure("inherits", "chi2", Rat::int(9));
}

#[test]
fn a_replacing_member_keeps_the_signature_and_dimension_it_replaces() {
    // Pass: the baseline family replaces members by members of the same kind of quantity.
    case(FAMILY).check().assert_clean();

    // Refusal: the inherited bridge would read a length where the parent had a pure number.
    let length = case(&edited(
        FAMILY,
        "  override def gain = 3\n",
        "  override def gain = 3 m\n",
    ))
    .check();
    let diagnostic = length.assert_code_at(Code::DimensionMismatch, "gain");
    assert!(diagnostic.message.contains("replaces a member of `parent`"));
    assert!(length.report.findings.is_empty());

    // Refusal: a def that takes an argument cannot stand in for a constant.
    let arity = case(&edited(
        FAMILY,
        "  override def gain = 3\n",
        "  override def gain(x : Dimensionless) = 3 * x\n",
    ))
    .check();
    arity.assert_code_at(Code::DimensionMismatch, "gain");

    // A replacing def keeps each parameter's dimension; only the parameter names may differ.
    let family = edited(
        FAMILY,
        "  def spare = 7\n",
        "  def spare = 7\n  def scale(x : m) : m = 2 * x\n",
    );
    let renamed = "  override def spare = 8\n  override def scale(y : m) : m = 3 * y\n";
    case(&edited(&family, "  override def spare = 8\n", renamed))
        .check()
        .assert_clean();
    let time = "  override def spare = 8\n  override def scale(x : s) : m = 3 m\n";
    let retyped = case(&edited(&family, "  override def spare = 8\n", time)).check();
    let diagnostic = retyped.assert_code_at(Code::DimensionMismatch, "scale");
    assert!(
        diagnostic.message.contains("parameter 1 of `scale`"),
        "{}",
        diagnostic.message
    );
    assert!(retyped.report.findings.is_empty());

    // A child member with the same name leaves the inherited arm bound to the global.
    let global = FAMILY
        .replace("  def gain = 2\n  def spare = 7\n", "  def spare = 7\n")
        .replace("  override def gain = 3\n", "  def gain = 3 m\n")
        .replace(
            "role demo.signal : Dimensionless\n",
            "role demo.signal : Dimensionless\n\ndef gain = 2\n",
        );
    let shadowed = case(&global).check();
    shadowed.assert_clean();
    let result = &shadowed.report.findings["swapped_def"];
    assert_eq!(result.disposition.class_key(), "conflict");
    assert_eq!(result.measures["chi2"], "4");
}

#[test]
fn extends_must_name_a_theory_and_must_not_cycle() {
    let cyclic = "theory first extends second {\n  param a : Dimensionless\n}\n\ntheory second extends first {\n  param b : Dimensionless\n}\n";
    let checked = case(cyclic).check();
    let cycle = checked.assert_code(Code::DependencyCycle);
    assert!(
        cycle.message.contains("theory `first`"),
        "{}",
        cycle.message
    );
    assert!(
        cycle.message.contains("theory `second`"),
        "{}",
        cycle.message
    );

    let orphan = case("theory child extends nobody {\n  param a : Dimensionless\n}\n")
        .check_expecting_diagnostics();
    orphan.assert_code_at(Code::UnresolvedName, "nobody");
}

#[test]
fn an_unbound_parameter_takes_the_theorys_declared_box() {
    // Pass: `narrowed_box` binds nothing, so the search runs over the theory's declared box, which is
    // recorded on the finding and on the ledger as a premise the theory introduced.
    let pass = case(FAMILY).check();
    pass.assert_class("narrowed_box", "compared");
    assert_eq!(
        pass.interval("narrowed_box", "at.amp"),
        crate::support::Interval::new(rat(5, 2), rat(7, 2))
    );
    let premise = &pass.finding("narrowed_box").assumptions.assumptions["narrowed_box::box.amp"];
    assert_eq!(premise.introduced_by.as_deref(), Some("narrowed"));
    assert_eq!(premise.statement, "amp in [5 / 2, 7 / 2]");

    // The parent's wider box is the default of a child that does not redeclare the parameter.
    let wide = case(&FAMILY.replace("signal_fit ~ narrowed", "signal_fit ~ same")).check();
    wide.assert_class("narrowed_box", "compared");
    assert_eq!(
        wide.interval("narrowed_box", "at.amp"),
        crate::support::Interval::new(Rat::ZERO, Rat::int(10))
    );

    // Conflict: an explicit `at` overrides the declared box, here onto amplitudes that all miss.
    let moved = FAMILY.replace(
        "compare narrowed_box : signal_fit ~ narrowed\n",
        "compare narrowed_box : signal_fit ~ narrowed\n  at     amp in [4, 5]\n",
    );
    let conflict = case(&moved).check();
    conflict.assert_conflict("narrowed_box", ConflictKind::CertifiedEnclosure);
    assert_eq!(
        conflict.interval("narrowed_box", "at.amp"),
        crate::support::Interval::new(Rat::int(4), Rat::int(5))
    );

    // Refusal: a declared box whose bounds do not have the parameter's dimension.
    let dimension = case(&edited(
        FAMILY,
        "amp : Dimensionless in [5/2, 7/2]",
        "amp : Dimensionless in [5/2, 7/2 km]",
    ))
    .check();
    dimension.assert_code_at(Code::DimensionMismatch, "7/2 km");
}

#[test]
fn conditioning_is_local_to_each_observations_producer_closure() {
    let source = r#"
role test.a: Dimensionless
role test.b: Dimensionless
assumption regime.a_only: RegimeApproximation
inference input_a: test.a = 1 +- 1 {
  conditioned on compression requires regime.a_only
}
measurement input_b: test.b = 1 +- 1
theory model {
  predict test.a = 1
  predict test.b = 1
    assuming regime.a_only
}
compare alone: input_a ~ model
  accept chi2 <= 9
  by gaussian_ldlt
compare together: input_a, input_b ~ model
  accept chi2 <= 9
  by gaussian_ldlt

role test.c: Dimensionless
measurement input_c: test.c = 1 +- 1
compare missing: input_a, input_c ~ model
  accept chi2 <= 9
  by gaussian_ldlt
"#;
    for method in ["gaussian_ldlt", "consistency_graph"] {
        let source = source.replace("gaussian_ldlt", method);
        let result = case(&source).check();
        result.assert_clean();
        for name in ["alone", "together", "missing"] {
            result.assert_blocked_by(
                name,
                RefusalReason::IncompatibleConditioning,
                "regime.a_only",
            );
        }
        let global = source.replace("theory model {", "theory model {\n assume regime.a_only");
        let pass = case(&global).check();
        for name in ["alone", "together"] {
            pass.assert_class(name, "compared");
        }
        let conflict = source.replace(
            "predict test.a = 1",
            "predict test.a = 10 assuming regime.a_only",
        );
        let conflict = conflict.replace("measurement input_b: test.b = 1 +- 1", "inference input_b: test.b = 1 +- 1 { conditioned on compression requires regime.a_only }");
        case(&conflict).check().assert_conflict(
            "together",
            if method == "gaussian_ldlt" {
                ConflictKind::DeclaredBudgetExceeded
            } else {
                ConflictKind::CertifiedEnclosure
            },
        );
    }
}

#[test]
fn distance_modulus_predictions_carry_their_certified_power_enclosure() {
    for method in ["gaussian_ldlt", "bounded_gaussian", "consistency_graph"] {
        let source = format!(
            "import std.astronomy.ladder.parallax\ntheory anchor {{\n param mu: mag\n predict astro.distance_megamaser = distance_from_mu(mu)\n}}\ncompare trial: ngc4258_maser ~ anchor\n at mu = 29.397 mag\n accept chi2 <= 1\n by {method}"
        );
        let pass = case(&source).check();
        pass.assert_clean();
        pass.assert_class("trial", "compared");
        if method != "consistency_graph" {
            assert!(pass.interval("trial", "predicted").lo >= Rat::dec("7.57"));
            assert!(pass.interval("trial", "predicted").hi <= Rat::dec("7.58"));
        }
        case(&source.replace("29.397", "30.0"))
            .check()
            .assert_class("trial", "conflict");
    }
}

#[test]
fn validated_gaussian_sigma_brackets_the_exact_variance() {
    for method in ["gaussian_ldlt", "bounded_gaussian", "consistency_graph"] {
        let source = format!(
            "role demo.mag: mag\nmeasurement datum: demo.mag {{\n value 0.01 mag\n noise gaussian(sigma = sqrt(0.00083513407479) * 1 mag)\n}}\ntheory fixed {{ predict demo.mag = 0 mag }}\ncompare trial: datum ~ fixed\n accept chi2 <= 1\n by {method}"
        );
        let pass = case(&source).check();
        pass.assert_clean().assert_class("trial", "compared");
        let key = if method == "consistency_graph" {
            "chi2_min"
        } else {
            "chi2"
        };
        use plumb::evaluate::num::q_from_str;
        let exact = q_from_str("10000000000/83513407479").unwrap();
        let measures = &pass.finding("trial").measures;
        let (lo, hi) = measures[key].as_interval().unwrap().rationals().unwrap();
        assert!(lo <= exact && exact <= hi);
        case(&source.replace("value 0.01", "value 1"))
            .check()
            .assert_class("trial", "conflict");
        case(&source.replace("sqrt(0.00083513407479)", "(sqrt(2) - sqrt(2))"))
            .check()
            .assert_blocked("trial", RefusalReason::NonPositiveDefiniteCovariance);
    }
}

#[test]
fn positive_scalings_preserve_both_forms_of_supernova_log_magnitude() {
    let base = r#"
role sn.apparent: mag
def d_l_series(z, H0: km/s/Mpc, q0, j0): Mpc = c / H0 * z * (1 + (1 - q0) * z / 2 - (1 - q0 - 3 * q0^2 + j0) * z^2 / 6)
theory amplitude {
 param A
 param H0: km/s/Mpc
 predict sn.apparent(z) = 5 mag * log10(A * d_l_series(z, H0, -0.55, 1) / 10 pc)
}
theory offset {
 param M_B: mag
 param H0: km/s/Mpc
 predict sn.apparent(z) = M_B + 5 mag * log10(d_l_series(z, H0, -0.55, 1) / 10 pc)
}
claim amp: forall s in (0, inf), invariant amplitude.sn.apparent under (A, H0) -> (s * A, s * H0)
 by exact_scaling
claim mb: forall s in (0, inf), invariant offset.sn.apparent under (M_B, H0) -> (M_B + 5 mag * log10(s), s * H0)
 by exact_scaling
"#;
    let pass = case(base).check();
    pass.assert_clean()
        .assert_class("amp", "conditional_result");
    pass.assert_class("mb", "conditional_result");
    case(&base.replace("M_B + 5 mag * log10(s)", "M_B + 4 mag * log10(s)"))
        .check()
        .assert_class("mb", "conflict");
    case(&base.replace("(0, inf)", "[-2, -1]"))
        .check()
        .assert_blocked("mb", RefusalReason::DomainViolation);
}

#[test]
fn log_scaling_images_require_positive_arguments_on_the_whole_domain() {
    for (range, arg) in [("[-1, 2]", "s"), ("[1, 2]", "x + s"), ("[1, 2]", "-s * x")] {
        let source = format!(
            "def constant_output(x) = 1\nclaim test: forall s in {range}, invariant constant_output under (x) -> (log10({arg}))\n by exact_scaling"
        );
        case(&source).check().assert_class("test", "unresolved");
    }
}

#[test]
fn release_bound_manifests() {
    let source = r#"
role demo.flux: mag
catalogue sky: "Stable object IDs"
release dr: "Survey release" objects sky
artifact ax: Axes from "first.json" release dr
artifact bx: Axes from "second.json" release dr
"#;
    let axes = FLUX_AXES.replace("\"r1\",", "\"r1\",\"object\":\"SN1\",");
    let fixture = |src: &str, second: &str| {
        case(src)
            .with_artifact("ax", axes.as_bytes().to_vec())
            .with_artifact("bx", second.as_bytes().to_vec())
    };
    fixture(source, &axes).check().assert_clean();
    fixture(source, &axes.replace("z=1", "z=9"))
        .check_expecting_diagnostics()
        .assert_code_at(Code::ReleaseRowConflict, "dr");
    fixture(&source.replace("objects sky", ""), &axes)
        .check_expecting_diagnostics()
        .assert_code_at(Code::ReleaseRowConflict, "dr");
    fixture(
        &source.replace("objects sky", "objects sky covariance ax"),
        &axes,
    )
    .check_expecting_diagnostics()
    .assert_code_at(Code::ArtifactShapeMismatch, "ax");
    fixture(&source.replace("release dr\n", "release missing\n"), &axes)
        .check_expecting_diagnostics()
        .assert_code_at(Code::UnresolvedName, "missing");
}

#[test]
fn csv_covariance_includes_and_shape_diagnostics() {
    let source = r#"role demo.flux: mag
artifact ax: Axes from "a"
artifact cov: CSV from "c" axes ax, ax layout matrix includes zp
nuisance zp: mag ~ gaussian(sigma = 0.01 mag)
measurement yy: Vector[ax, mag] {value 0 mag shared zp along ones noise gaussian(cov = cov)}
theory fixed {predict demo.flux = 0 mag}
compare agreement: yy ~ fixed accept chi2 <= 1 by gaussian_ldlt"#;
    let fixture = |s: &str, bytes: &[u8]| {
        case(s)
            .with_artifact("ax", FLUX_AXES.as_bytes().to_vec())
            .with_artifact("cov", bytes.to_vec())
    };
    fixture(source, b"1,0\n0,1")
        .check_expecting_diagnostics()
        .assert_code_at(Code::NuisanceDoubleCounted, "zp");
    let clean = source.replace(" includes zp", "");
    let mismatch = fixture(&clean, b"1,0,0\n0,1,0").check_expecting_diagnostics();
    assert!(
        mismatch
            .report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::ArtifactShapeMismatch)
    );
    let lfs = b"version https://git-lfs.github.com/spec/v1\n";
    let invalid = fixture(&clean, lfs).check_expecting_diagnostics();
    assert!(
        invalid
            .report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::InvalidDataArtifact)
    );
    invalid.assert_blocked("agreement", RefusalReason::MissingAsset);
}

const RULE_DOMAIN: &str = r#"
roles demo {
  distance: km
  offset: m
  response
}
theory ruler {
  param x in [0, 2] km
  predict demo.distance = x
}
rule subtract_baseline: (demo.distance) -> demo.offset = distance - 1 km
rule respond: (demo.offset) -> demo.response
  valid when 0 m <= offset
  = 1
measurement datum: demo.response = 1 +- 0.1
compare point: datum ~ ruler at x = 1000 m accept chi2 <= 1 by gaussian_ldlt
compare boxed: datum ~ ruler at x in [1 km, 2 km] accept chi2 <= 1 by consistency_graph
"#;

#[test]
fn rule_domain_checks_the_composed_input_even_when_the_output_is_constant() {
    let evaluated = case(RULE_DOMAIN).check();
    evaluated.assert_clean();
    for name in ["point", "boxed"] {
        evaluated.assert_class(name, "compared");
    }

    let partial = RULE_DOMAIN
        .replace("1000 m", "999 m")
        .replace("[1 km, 2 km]", "[0 km, 2 km]");
    let rejected = case(&partial).check();
    for name in ["point", "boxed"] {
        rejected.assert_blocked_by(name, RefusalReason::DomainViolation, "respond");
    }
    let conflict = case(&RULE_DOMAIN.replace("= 1 +-", "= 2 +-")).check();
    conflict.assert_conflict("point", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_conflict("boxed", ConflictKind::CertifiedEnclosure);

    let alternate = format!("{partial}\nrule alternate: (demo.distance) -> demo.response = 1");
    let forked = case(&alternate).check();
    let direct = case(&alternate.replace(
        "predict demo.distance",
        "predict demo.response = 1\n  predict demo.distance",
    ))
    .check();
    for name in ["point", "boxed"] {
        forked.assert_blocked(name, RefusalReason::AmbiguousBridge);
        direct.assert_class(name, "compared");
    }
}

#[test]
fn rule_domain_refuses_an_input_that_takes_coordinates() {
    let coordinates = RULE_DOMAIN.replace(
        "predict demo.distance = x",
        "predict demo.distance = x\n  predict demo.offset(z) = z * 1 m",
    );
    let indirect = RULE_DOMAIN
        .replace(
            "predict demo.distance = x",
            "predict raw {
 demo.distance = offset(1 kg)
 demo.offset(z) = z
 }",
        )
        .replace(
            "rule subtract_baseline: (demo.distance) -> demo.offset = distance - 1 km",
            "",
        )
        .replace(
            "(demo.offset) -> demo.response",
            "(demo.distance) -> demo.response",
        )
        .replace("0 m <= offset", "1 m == distance");
    for source in [coordinates, indirect] {
        let checked = case(&source).check();
        checked.assert_clean();
        for name in ["point", "boxed"] {
            checked.assert_blocked_by(name, RefusalReason::DomainViolation, "respond");
        }
    }
}

#[test]
fn rule_domain_handles_closed_open_and_undefined_inputs() {
    for (bound, point, boxed) in [
        ("offset <= 1 km", true, true),
        ("offset < 1 km", true, false),
        ("offset == 0 m", true, false),
        ("offset != 0 m", false, false),
        ("offset != -1 m", true, true),
    ] {
        let checked = case(&RULE_DOMAIN.replace("0 m <= offset", bound)).check();
        checked.assert_clean();
        for (name, valid) in [("point", point), ("boxed", boxed)] {
            if valid {
                checked.assert_class(name, "compared");
            } else {
                checked.assert_blocked(name, RefusalReason::DomainViolation);
            }
        }
    }
    let singular = RULE_DOMAIN.replace("distance - 1 km", "1 m / (distance / (1 km) - 1)");
    let checked = case(&singular).check();
    for name in ["point", "boxed"] {
        checked.assert_blocked(name, RefusalReason::DomainViolation);
    }
}

#[test]
fn rule_domain_uses_the_input_producers_lexical_scope_and_parameter_units() {
    let shadowed = RULE_DOMAIN
        .replace("theory ruler {", "def baseline: m = -2 km\ntheory ruler {")
        .replace(
            "predict demo.distance = x",
            "predict demo.distance = baseline",
        )
        .replace("at x = 1000 m", "at baseline = 2 kg")
        .replace("at x in [1 km, 2 km]", "at baseline = 2 kg");
    let checked = case(&shadowed).check();
    for name in ["point", "boxed"] {
        checked.assert_blocked_by(name, RefusalReason::DomainViolation, "respond");
    }
    let opaque = RULE_DOMAIN
        .replace("x in [0, 2] km", "x: Theory")
        .replace("1000 m", "1000 kg")
        .replace("x in [1 km, 2 km]", "x = 1000 kg");
    let checked = case(&opaque).check();
    for name in ["point", "boxed"] {
        checked.assert_blocked_by(name, RefusalReason::DomainViolation, "respond");
    }
    let foreign = RULE_DOMAIN
        .replace(
            "theory ruler {",
            "theory foreign { param x: kg
 def projected: km = x * (1 km / (1 kg)) }
theory ruler {",
        )
        .replace("x in [0, 2] km", "x: s")
        .replace(
            "predict demo.distance = x",
            "predict demo.distance = foreign.projected",
        )
        .replace("at x = 1000 m", "at x = 2 s")
        .replace("at x in [1 km, 2 km]", "at x = 2 s");
    let checked = case(&foreign).check();
    for name in ["point", "boxed"] {
        checked.assert_blocked_by(name, RefusalReason::DomainViolation, "respond");
    }
    let mixed = RULE_DOMAIN
        .replace(
            "theory ruler {",
            "def project(t: s, d: m): m = t / (1 s) * d
theory ruler {",
        )
        .replace(
            "predict demo.distance = x",
            "predict demo.distance = project(d = 1 m, 1000 m)",
        );
    case(&mixed).check().assert_code(Code::DimensionMismatch);
    let wrong_unit = RULE_DOMAIN.replace("~ ruler at x = 1000 m", "~ joint(ruler) at x = 1000 kg");
    case(&wrong_unit)
        .check()
        .assert_code(Code::DimensionMismatch);
}

#[test]
fn rule_domain_refuses_implicit_cells_with_unknown_input_units() {
    let source = FLUX.replace("role demo.flux : mag", "role demo.time: s\nrole demo.flux : mag")
        .replace("value flux_table[\"m\"]", "value 1 mag")
        .replace("predict demo.flux(z) = k * z\n}", "predict demo.time = flux_table[\"m\"]\n}\nrule response: (demo.time) -> demo.flux valid when time > 0 s = 1 mag");
    for method in ["gaussian_ldlt", "consistency_graph"] {
        let checked = flux_case(&source.replace("gaussian_ldlt", method), FLUX_AXES).check();
        checked.assert_clean();
        checked.assert_blocked_by("row_fit", RefusalReason::DomainViolation, "response");
    }
}

#[test]
fn composed_rule_guard_reports_the_denominator_and_ignores_unreached_rules() {
    let guarded = RULE_DOMAIN.replace(
        "= distance - 1 km",
        "valid when 1 km != distance = 1 m / (distance / (1 km) - 1)",
    );
    let outside = case(&guarded).check();
    outside.assert_clean();
    for name in ["point", "boxed"] {
        outside.assert_blocked_by(name, RefusalReason::DomainViolation, "subtract_baseline");
    }
    let valid = guarded
        .replace("1000 m", "2000 m")
        .replace("[1 km, 2 km]", "[1.5 km, 2 km]");
    let checked = case(&valid).check();
    checked.assert_clean();
    for name in ["point", "boxed"] {
        checked.assert_class(name, "compared");
    }
    let direct = guarded.replace(
        "predict demo.distance",
        "predict demo.response = 1\n  predict demo.distance",
    );
    let checked = case(&direct).check();
    checked.assert_clean();
    for name in ["point", "boxed"] {
        checked.assert_class(name, "compared");
    }
    let cycle = format!(
        "{valid}\nrule back: (demo.offset) -> demo.distance valid when offset > 0 m = 2 km"
    );
    case(&cycle).check().assert_code(Code::DependencyCycle);
}

#[test]
fn an_at_binding_cannot_replace_an_observation_guard_threshold() {
    let source = "role test.y
role test.input
convention ceiling: Dimensionless = -1
assumption stat.local: StatisticalModel
inference datum: test.y = 0 +- 1 {
  conditioned on local_template requires stat.local valid when predicted <= ceiling
}
theory M {
  param t: Dimensionless
  predict test.input = t
  assume stat.local
}
rule guarded: (test.input) -> test.y valid when input >= 0 = input
compare point: datum ~ M at t = 0, ceiling = 1 accept chi2 <= 1 by gaussian_ldlt
compare box: datum ~ M at t = 0, ceiling = 1 accept chi2 <= 1 by consistency_graph";
    let checked = case(source).check();
    checked.assert_clean();
    for name in ["point", "box"] {
        checked.assert_blocked_by(name, RefusalReason::DomainViolation, "datum");
    }
}

#[test]
fn a_guarded_integral_cannot_assume_units_for_a_nonzero_endpoint() {
    for (range, valid) in [
        ("range(1 m, 2 km)", true),
        ("range(0, 2 km)", true),
        ("range(2 km, 0)", true),
        ("range(1, 2 km)", false),
        ("range(2 km, 1)", false),
    ] {
        let source = RULE_DOMAIN.replace(
            "predict demo.distance = x",
            &format!("predict demo.distance = abs(integral(u in {range}, 1))"),
        );
        let checked = case(&source).check();
        checked.assert_clean();
        for name in ["point", "boxed"] {
            if valid {
                checked.assert_class(name, "compared");
            } else {
                checked.assert_blocked_by(name, RefusalReason::DomainViolation, "respond");
            }
        }
    }
}

#[test]
fn noise_none_requires_a_declared_premise_and_a_single_noise_stage() {
    let source = "role x: Dimensionless\nassumption stat.fixed: StatisticalModel\nmeasurement member: x { value 1 noise none assuming stat.fixed }";
    case(source).check().assert_clean();
    for (stages, code) in [
        ("value 2", Code::DuplicateClause),
        ("noise none", Code::UnexpectedToken),
        ("noise none assuming stat.missing", Code::UnresolvedName),
        (
            "noise gaussian(sigma = 1) noise none assuming stat.fixed",
            Code::DuplicateClause,
        ),
        (
            "noise none assuming stat.fixed noise gaussian(sigma = 1)",
            Code::DuplicateClause,
        ),
    ] {
        case(&source.replace("noise none assuming stat.fixed", stages))
            .check_expecting_diagnostics()
            .assert_code(code);
    }
}

#[test]
fn unused_prediction_arms_do_not_calibrate_the_tested_role() {
    let src = r#"
assumption calib.sibling: CalibrationAndInstrument
role demo.a
role demo.b
measurement datum: demo.a = 0 +- 1
measurement sibling: demo.b = 0 +- 1 assuming calib.sibling
theory base {
  predict pair {
    demo.a = 0
    demo.b = datum + sibling
  }
}
compare trial: datum ~ base accept chi2 <= 1 by gaussian_ldlt
"#;
    for model in ["base", "base.pair"] {
        let source = src.replace("~ base ", &format!("~ {model} "));
        let pass = case(&source).check();
        pass.assert_clean();
        pass.assert_class("trial", "compared");
        assert!(!pass.assumptions("trial").contains("calib.sibling"));
        case(&source.replace("demo.a = 0\n", "demo.a = 10\n"))
            .check()
            .assert_conflict("trial", ConflictKind::DeclaredBudgetExceeded);
        case(&source.replace("demo.a = 0\n", "demo.a = datum\n"))
            .check()
            .assert_blocked("trial", RefusalReason::CircularCalibration);
    }
}

#[test]
fn compare_at_trailing_unit_box_passes_conflicts_and_refuses_incompatible_units() {
    let source = r#"
role sn.mag : mag
measurement m_b : sn.mag = -19.3 +- 0.05 mag
theory candle {
  param M_B : mag
  predict sn.mag = M_B
}
compare check_box : m_b ~ candle
  at M_B in [-19.6, -19.1] mag
  accept chi2 <= 4
  by consistency_graph
"#;
    let pass = case(source).check();
    pass.assert_clean();
    pass.assert_class("check_box", "compared");

    let conflict = case(&source.replace("[-19.6, -19.1] mag", "[-18.5, -18.0] mag")).check();
    conflict.assert_conflict("check_box", ConflictKind::CertifiedEnclosure);

    let wrong_unit = source.replace("[-19.6, -19.1] mag", "[-19.6, -19.1] m");
    case(&wrong_unit)
        .check_expecting_diagnostics()
        .assert_code(Code::DimensionMismatch);
}

#[test]
fn shared_gaussian_nuisance_correlates_unlike_observables_via_dimensioned_along() {
    let source = r#"
assumption calib.laser : CalibrationAndInstrument
role demo.time : s
role demo.mag : mag
role demo.dist : Mpc
nuisance cal : m ~ gaussian(sigma = 10 cm) assuming calib.laser
nuisance zp : mag ~ gaussian(sigma = 0.1 mag) assuming calib.laser
nuisance scale_mpc : Mpc ~ gaussian(sigma = 2 Mpc) assuming calib.laser
measurement obs_t : demo.time as s {
  value 1 s
  shared cal along 10 s/m
  noise gaussian(sigma = 1 s)
}
measurement obs_m : demo.mag as mag {
  value 1 mag
  shared cal along 10 mag/m
  noise gaussian(sigma = 1 mag)
}
measurement obs_d : demo.dist as Mpc {
  value 10 Mpc
  shared zp along 5 Mpc/mag
  noise gaussian(sigma = 1 Mpc)
}
measurement obs_m_from_mpc : demo.mag as mag {
  value 2 mag
  shared scale_mpc along 0.5 mag/Mpc
  noise gaussian(sigma = 1 mag)
}
theory model {
  param t0 in [-2, 2] s
  param m0 in [-2, 2] mag
  param d0 in [8, 12] Mpc
  predict demo.time = t0
  predict demo.mag = m0
  predict demo.dist = d0
}
compare aligned_ldlt : obs_t, obs_m ~ model
  at t0 = 0 s, m0 = 0 mag
  accept chi2 <= 1
  by gaussian_ldlt
compare opposed_ldlt : obs_t, obs_m ~ model
  at t0 = 0 s, m0 = 2 mag
  accept chi2 <= 1
  by gaussian_ldlt
compare parsec_along : obs_d ~ model
  at d0 = 9 Mpc
  accept chi2 <= 1
  by gaussian_ldlt
compare mpc_nuisance_along : obs_m_from_mpc ~ model
  at m0 = 0 mag
  accept chi2 <= 3
  by gaussian_ldlt
compare aligned_graph : obs_t, obs_m ~ model
  at t0 in [-0.1, 0.1] s, m0 in [-0.1, 0.1] mag
  accept chi2 <= 1
  by consistency_graph
compare opposed_graph : obs_t, obs_m ~ model
  at t0 in [-0.1, 0.1] s, m0 in [1.9, 2.1] mag
  accept chi2 <= 1
  by consistency_graph
"#;
    let checked = case(source).check();
    checked.assert_clean();
    // Covariance is [[2, 1], [1, 2]]: aligned residual (1, 1) has chi2 = 2/3; opposed (1, -1) has chi2 = 2.
    checked.assert_class("aligned_ldlt", "compared");
    assert_eq!(checked.measure("aligned_ldlt", "chi2").to_string(), "2/3");
    checked.assert_conflict("opposed_ldlt", ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(checked.measure("opposed_ldlt", "chi2").to_string(), "2");
    // obs_d variance = 1^2 + (0.1 * 5)^2 = 5/4; residual 1 Mpc -> chi2 = 4/5.
    checked.assert_class("parsec_along", "compared");
    assert_eq!(checked.measure("parsec_along", "chi2").to_string(), "4/5");
    // obs_m_from_mpc variance = 1^2 + (2 * 0.5)^2 = 2; residual 2 mag -> chi2 = 2.
    checked.assert_class("mpc_nuisance_along", "compared");
    assert_eq!(
        checked.measure("mpc_nuisance_along", "chi2").to_string(),
        "2"
    );
    checked.assert_class("aligned_graph", "compared");
    checked.assert_conflict("opposed_graph", ConflictKind::CertifiedEnclosure);

    for bad_along in ["along 10", "along 10 kg/m"] {
        case(&source.replace("along 10 s/m", bad_along))
            .check_expecting_diagnostics()
            .assert_code(Code::DimensionMismatch);
    }
}

#[test]
fn expanded_builtin_physics_units_convert_exactly_and_reject_mismatches() {
    let source = r#"
claim len_mm : 1000 mm == 1 m by exact_rational
claim len_fm : 1 fm == 1e-15 m by exact_rational
claim time_ms : 1000 ms == 1 s by exact_rational
claim time_us : 1000 us == 1 ms by exact_rational
claim time_ns : 1000 ns == 1 us by exact_rational
claim freq_khz : 1000 kHz == 1 MHz by exact_rational
claim temp_mk : 1000 mK == 1 K by exact_rational
claim temp_uk : 1000 uK == 1 mK by exact_rational
claim energy_mev : 1000 meV == 1 eV by exact_rational
claim energy_kev : 1000 keV == 1 MeV by exact_rational
claim energy_erg : 1 erg == 1e-7 J by exact_rational
claim area_barn : 1 barn == 1e-28 m^2 by exact_rational
claim area_prefixes : 1e3 mbarn == 1e6 ubarn == 1e9 nbarn == 1e12 pbarn == 1e15 fbarn == 1 barn by exact_rational
claim flux_jy : 1 Jy == 1e-26 W/m^2/Hz by exact_rational
claim flux_kg : 1 Jy == 1e-26 kg/s^2 by exact_rational
claim flux_prefixes : 1000 mJy == 1 Jy == 1e-3 kJy by exact_rational
claim field_gauss : 10000 gauss == 1 T by exact_rational
claim wrong_barn : 1 barn == 2e-28 m^2 by exact_rational
"#;
    let checked = case(source).check();
    checked.assert_clean();
    for name in [
        "len_mm",
        "len_fm",
        "time_ms",
        "time_us",
        "time_ns",
        "freq_khz",
        "temp_mk",
        "temp_uk",
        "energy_mev",
        "energy_kev",
        "energy_erg",
        "area_barn",
        "area_prefixes",
        "flux_jy",
        "flux_kg",
        "flux_prefixes",
        "field_gauss",
    ] {
        checked.assert_class(name, "conditional_result");
    }
    checked.assert_conflict("wrong_barn", ConflictKind::ExactWitness);

    case("claim bad_dim : 1 barn == 1 Jy by exact_rational")
        .check_expecting_diagnostics()
        .assert_code(Code::DimensionMismatch);
    case("claim no_bare_g : 1 G == 1e-4 T by exact_rational")
        .check_expecting_diagnostics()
        .assert_code(Code::UnknownUnit);
}

#[test]
fn resolved_imports_are_not_captured_by_binders() {
    let report = check_with_modules(
        &[SourceFile::new(
            "entry.plumb",
            "
import other (upper as inf)
import library (forward)
def f(inf : Dimensionless) = other.upper
def g(inf : Dimensionless) = other.upper + inf
claim wrong : f(2) == 2 by exact_rational
claim right : f(2) == 1 by exact_rational
claim sum : g(2) == 3 by exact_rational
claim cross_module : forward(2) == 1 by exact_rational
claim enclosure : g(2) > 2 by interval_enclosure
role demo.a : Dimensionless
measurement obs : demo.a = 3 +- 1 {}
theory model { predict demo.a = g(2) }
compare gaussian_result : obs ~ model accept chi2 <= 1 by gaussian_ldlt
compare graph_result : obs ~ model accept chi2 <= 1 by consistency_graph
",
        )],
        &BTreeMap::from([
            module("other", 1, "def upper = 1"),
            module(
                "library",
                2,
                "import other (upper)\ndef forward(inf : Dimensionless) = upper",
            ),
        ]),
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.findings["wrong"].disposition.class_key(), "conflict");
    for name in ["right", "sum", "cross_module", "enclosure"] {
        assert_eq!(
            report.findings[name].disposition.class_key(),
            "conditional_result"
        );
    }
    for name in ["gaussian_result", "graph_result"] {
        assert_eq!(
            report.findings[name].disposition.class_key(),
            "compared",
            "{:?}",
            report.findings[name]
        );
    }
    assert_eq!(report.findings["gaussian_result"].measures["chi2"], "0");
}

#[test]
fn lean_qualified_import_is_not_captured_by_a_quantifier() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("other.plumb"), "def upper = 1").unwrap();
    let entry = dir.path().join("entry.plumb");
    std::fs::write(&entry, "import other (upper as inf)\nclaim goal : forall inf in [0, 1], other.upper == inf by lean \"proof.lean\"").unwrap();
    let goals = plumb::runner::lean::goals(&entry, Some("goal")).unwrap();
    let prop = &goals[0].proposition;
    assert!(prop.contains("PlumbOne = «inf»"), "{prop}");
}

#[test]
fn entry_imports_use_lexical_visibility() {
    let data = "def marker = abs(-3)\ndef abs(x : Dimensionless) = 99\ndef b = 7";
    let store = MemoryStore::default();
    let report = check_import(
        "import data (marker)\nclaim builtin : abs(-3) == 99 by exact_rational\nclaim helper : marker == 99 by exact_rational\nclaim qualified : data.b == 7 by exact_rational",
        data,
        &store,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for (name, expected) in [
        ("builtin", "conflict"),
        ("helper", "conditional_result"),
        ("qualified", "conditional_result"),
    ] {
        assert_eq!(report.findings[name].disposition.class_key(), expected);
    }
    let refused = check_import(
        "import data (marker)\nclaim bare : b == 7 by exact_rational",
        data,
        &store,
    );
    assert_eq!(refused.diagnostics.len(), 1, "{:?}", refused.diagnostics);
    assert_eq!(refused.diagnostics[0].code, Code::UnresolvedName);

    let modules = BTreeMap::from([
        module("left", 1, "def abs(x : Dimensionless) = 7"),
        module("right", 2, "def abs(x : Dimensionless) = 8"),
    ]);
    for (call, expected) in [
        ("abs(-3)", None),
        ("left.abs(-3)", Some("conditional_result")),
    ] {
        let entry =
            format!("import left\nimport right\nclaim result : {call} == 7 by exact_rational");
        let report =
            check_with_modules(&[SourceFile::new("entry.plumb", &entry)], &modules, &store);
        if let Some(expected) = expected {
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            assert_eq!(report.findings["result"].disposition.class_key(), expected);
        } else {
            assert_eq!(report.diagnostics.len(), 1, "{:?}", report.diagnostics);
            assert_eq!(report.diagnostics[0].code, Code::DuplicateDefinition);
            assert!(report.diagnostics[0].message.contains("ambiguous"));
        }
    }
}

#[test]
fn integral_range_requires_builtin_identity() {
    for (declaration, range) in [
        ("", "range"),
        (
            "def range(lo : Dimensionless, hi : Dimensionless) = 99",
            "range",
        ),
        ("import data (range as interval_fn)", "interval_fn"),
        ("import data (range)", "range"),
    ] {
        let integral = format!("integral(u in {range}(0, 1), 2)");
        let source = format!(
            r#"{declaration}
claim result : {integral} == 2 by exact_rational
role demo.a : Dimensionless
measurement obs : demo.a = 2 +- 1 {{}}
theory model {{ predict demo.a = {integral} }}
compare comparison : obs ~ model accept chi2 <= 1 by gaussian_ldlt
"#
        );
        let report = check_import(
            &source,
            "def range(lo : Dimensionless, hi : Dimensionless) = 99",
            &MemoryStore::default(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        if declaration.is_empty() {
            assert_eq!(
                report.findings["result"].disposition.class_key(),
                "conditional_result"
            );
            assert_eq!(
                report.findings["comparison"].disposition.class_key(),
                "compared"
            );
        } else {
            assert_eq!(
                report.findings["result"].disposition.class_key(),
                "unresolved"
            );
            assert!(
                matches!(
                    &report.findings["comparison"].execution,
                    plumb::domain::ExecutionState::Failed { error }
                        if error.contains("integrals run over `range(a, b)`")
                ),
                "{:?}",
                report.findings["comparison"]
            );
        }
    }
}

#[test]
fn comparison_errors_display_builtin_names_as_written() {
    let report = check_import(
        r#"
role demo.a : Dimensionless
measurement obs : demo.a = 0 +- 1 {}
theory model {
    param x : Dimensionless
    predict demo.a = x + inf
}
compare comparison : obs ~ model at x = 0 accept chi2 <= 1 by gaussian_ldlt
"#,
        "",
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let json = serde_json::to_string(&report.findings["comparison"]).unwrap();
    assert!(
        json.contains("`inf`") && !json.contains("@builtin:"),
        "{json}"
    );
}

#[test]
fn inherited_theory_reads_the_entry_import() {
    let declarations = "
import other (upper)
theory parent { def read = upper }
theory child extends parent { def upper = 2 }
";
    let entry = format!(
        "{declarations}
claim exact : child.read == 1 by exact_rational
claim interval : child.read < 2 by interval_enclosure
role demo.value : Dimensionless
measurement obs : demo.value = 1 +- 1
theory model {{ predict demo.value = child.read }}
compare gauss_check : obs ~ model accept chi2 <= 0.5 by gaussian_ldlt
compare graph : obs ~ model accept chi2 <= 0.5 by consistency_graph
"
    );
    let report = check_with_modules(
        &[SourceFile::new("entry.plumb", entry)],
        &BTreeMap::from([module("other", 1, "def upper = 1")]),
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for name in ["exact", "interval"] {
        assert_eq!(
            report.findings[name].disposition.class_key(),
            "conditional_result"
        );
    }
    for name in ["gauss_check", "graph"] {
        assert_eq!(report.findings[name].disposition.class_key(), "compared");
    }
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("other.plumb"), "def upper = 1").unwrap();
    let entry = dir.path().join("entry.plumb");
    std::fs::write(
        &entry,
        format!("{declarations}\nclaim goal : child.read == 1 by lean \"proof.lean\""),
    )
    .unwrap();
    let goals = plumb::runner::lean::goals(&entry, Some("goal")).unwrap();
    let prop = &goals[0].proposition;
    assert!(prop.contains("(1 : Rat) = (1 : Rat)"), "{prop}");
}

#[test]
fn bare_axis_role_ignores_an_unselected_role_in_another_module() {
    let data = r#"
role photometry.flux : Dimensionless
artifact row_axes : Axes from "rows.json"
measurement obs : Vector[row_axes, Dimensionless] { value 1 noise gaussian(sigma = 1) }
theory model { predict photometry.flux = 1 }
"#;
    let rows = br#"{"schema_version":"plumb.axis_manifest/v1","id":"rows","items":[
        {"id":"r","role":"flux","unit":"1","coordinate":""}
    ]}"#;
    let mut store = MemoryStore::default();
    store.insert_path("rows.json", sha256_hex(rows), rows.as_slice());
    for import in ["", "import dormant (marker)"] {
        let entry = format!(
            "import data (obs, model)\n{import}\ncompare bridge_check : obs ~ model accept chi2 <= 1 by gaussian_ldlt"
        );
        let report = check_with_modules(
            &[SourceFile::new("entry.plumb", entry)],
            &BTreeMap::from([
                module("data", 1, data),
                module("dormant", 2, "def marker = 0\nrole flux : Dimensionless"),
            ]),
            &store,
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let result = &report.findings["bridge_check"];
        assert_eq!(result.disposition.class_key(), "compared", "{result:?}");
        assert_eq!(result.measures["chi2"], "0");
    }
}

#[test]
fn matrix_json_includes_use_lexical_imports() {
    let mut store = MemoryStore::default();
    let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"rows","items":[
        {"id":"r","role":"signal","unit":"1","coordinate":""}
    ]}"#;
    let digest = sha256_hex(axes);
    store.insert_path("rows.json", &digest, axes.as_slice());
    let matrix = serde_json::json!({
        "schema_version":"plumb.matrix/v1", "id":"cov", "axis_manifest_sha256":digest,
        "labels":["r"], "entries":[["1"]], "includes":["shift"]
    })
    .to_string()
    .into_bytes();
    store.insert_path("cov.json", sha256_hex(&matrix), matrix);
    let modules = BTreeMap::from([
        module(
            "left",
            1,
            "assumption left_prior : StatisticalModel\nnuisance shift : Dimensionless ~ gaussian(sigma = 1) assuming left_prior\nrole left_signal : Dimensionless\nmeasurement marker : left_signal = 0 +- 1 { shared shift along 1 }",
        ),
        module(
            "right",
            2,
            "assumption right_prior : StatisticalModel\nnuisance shift : Dimensionless ~ gaussian(sigma = 2) assuming right_prior",
        ),
    ]);
    for (imports, expected) in [
        ("import left\nimport right", Some(Code::DuplicateDefinition)),
        ("import right\nimport left", Some(Code::DuplicateDefinition)),
        ("import left (marker)", Some(Code::UnresolvedName)),
        ("import left (shift)", None),
    ] {
        let entry = format!(
            r#"{imports}
role signal : Dimensionless
artifact row_axes : Axes from "rows.json"
artifact cov : Matrix from "cov.json" axes row_axes
"#
        );
        let report = check_with_modules(&[SourceFile::new("entry.plumb", entry)], &modules, &store);
        assert_eq!(
            report
                .diagnostics
                .iter()
                .map(|d| d.code)
                .collect::<Vec<_>>(),
            expected.into_iter().collect::<Vec<_>>(),
            "{:?}",
            report.diagnostics
        );
        if expected == Some(Code::DuplicateDefinition) {
            assert!(
                report.diagnostics[0]
                    .message
                    .contains("ambiguous between wildcard imports")
            );
        }
    }
}

#[test]
fn lean_errors_display_builtin_names_as_written() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("entry.plumb");
    std::fs::write(&entry, "claim check_inf : inf == 1 by lean \"proof.lean\"").unwrap();
    let error = plumb::runner::lean::goals(&entry, Some("check_inf"))
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("`inf`") && !error.contains("@builtin:"),
        "{error}"
    );
}

#[test]
fn inherited_theory_cannot_capture_imported_observations_or_nuisances() {
    let child = "theory child extends parent { def upper = 2 }";
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("entry.plumb");
    for imported in [
        "role channel : Dimensionless\nmeasurement upper : channel = 9 +- 1",
        "assumption prior : StatisticalModel\nnuisance upper : Dimensionless ~ gaussian(sigma = 1) assuming prior",
    ] {
        for parent_in_other in [false, true] {
            let parent = "theory parent { def read = upper }";
            let (imported, opening) = if parent_in_other {
                (
                    format!("{imported}\n{parent}"),
                    "import other (parent)".to_owned(),
                )
            } else {
                (
                    imported.to_owned(),
                    format!("import other (upper)\n{parent}"),
                )
            };
            let declarations = format!(
                "{opening}\n{child}\ntheory base {{ def x = 1\n def read = x }}\ntheory override_model extends base {{ override def x = 2 }}"
            );
            let report = check_with_modules(
                &[SourceFile::new(
                    "entry.plumb",
                    format!(
                        "{declarations}\nclaim result : child.read == 2 by exact_rational\nclaim override_member : override_model.read == 2 by exact_rational"
                    ),
                )],
                &BTreeMap::from([module("other", 1, &imported)]),
                &MemoryStore::default(),
            );
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            assert_eq!(
                report.findings["result"].disposition.class_key(),
                "unresolved"
            );

            assert_eq!(
                report.findings["override_member"].disposition.class_key(),
                "conditional_result"
            );

            std::fs::write(dir.path().join("other.plumb"), &imported).unwrap();
            std::fs::write(
                &entry,
                format!("{declarations}\nclaim goal : child.read == 2 by lean \"proof.lean\""),
            )
            .unwrap();
            let error = plumb::runner::lean::goals(&entry, Some("goal")).unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains("unsupported or unbound Lean reference `upper`"),
                "{error}"
            );
        }
    }
}

#[test]
fn bare_axis_role_follows_selective_imports_through_wildcards() {
    let rows = br#"{"schema_version":"plumb.axis_manifest/v1","id":"rows","items":[
        {"id":"r","role":"flux","unit":"1","coordinate":""}
    ]}"#;
    let mut store = MemoryStore::default();
    store.insert_path("rows.json", sha256_hex(rows), rows.as_slice());
    let modules = BTreeMap::from([
        module("base", 1, "role flux : Dimensionless"),
        module("facade", 2, "import base (flux)"),
    ]);
    for import in ["import base (flux)", "import facade"] {
        let entry = format!(
            r#"{import}
role photometry.flux : Dimensionless
artifact row_axes : Axes from "rows.json"
measurement obs : Vector[row_axes, Dimensionless] {{ value 1 noise gaussian(sigma = 1) }}
theory model {{
    predict flux = 9
    predict photometry.flux = 1
}}
compare comparison : obs ~ model accept chi2 <= 1 by gaussian_ldlt
"#
        );
        let report = check_with_modules(&[SourceFile::new("entry.plumb", entry)], &modules, &store);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let result = &report.findings["comparison"];
        assert_eq!(result.disposition.class_key(), "conflict", "{result:?}");
        assert_eq!(result.measures["chi2"], "64");
    }
}

#[test]
fn matrix_json_includes_can_name_the_entry_modules_own_nuisance() {
    for (subdir, module) in [
        ("std", "std.calibration"),
        ("", "calibration"),
        ("lab", "lab.calibration"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let module_dir = dir.path().join(subdir);
        std::fs::create_dir_all(&module_dir).unwrap();
        let artifact_root = if subdir == "std" {
            module_dir.as_path()
        } else {
            dir.path()
        };
        let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"rows","items":[
        {"id":"r","role":"signal","unit":"1","coordinate":""}
    ]}"#;
        std::fs::write(artifact_root.join("rows.json"), axes).unwrap();
        let matrix = serde_json::json!({
            "schema_version":"plumb.matrix/v1", "id":"cov", "axis_manifest_sha256":sha256_hex(axes),
            "labels":["r"], "entries":[["1"]], "includes":[format!("{module}.shift")]
        });
        std::fs::write(artifact_root.join("cov.json"), matrix.to_string()).unwrap();
        let calibration = module_dir.join("calibration.plumb");
        std::fs::write(
            &calibration,
            r#"assumption prior : StatisticalModel
nuisance shift : Dimensionless ~ gaussian(sigma = 1) assuming prior
role signal : Dimensionless
artifact row_axes : Axes from "rows.json"
artifact cov : Matrix from "cov.json" axes row_axes
"#,
        )
        .unwrap();
        let entry = dir.path().join("entry.plumb");
        std::fs::write(&entry, format!("import {module}")).unwrap();
        plumb::runner::lock_dir(artifact_root).unwrap();
        for target in [&entry, &calibration] {
            let run = plumb::runner::run_check(
                target,
                plumb::runner::RunOptions {
                    std_root: (subdir == "std").then_some(artifact_root),
                    cache: false,
                    locked: subdir != "std",
                    ..Default::default()
                },
            )
            .unwrap();
            assert!(
                run.report.diagnostics.is_empty(),
                "{:?}",
                run.report.diagnostics
            );
        }
    }
}

#[test]
fn axis_manifest_roles_can_qualify_imported_roles() {
    let modules = BTreeMap::from([
        module("left", 1, "def marker = 0\nrole flux : Dimensionless"),
        module("right", 2, "role flux : Dimensionless"),
    ]);
    let entry = r#"import left
import right
artifact row_axes : Axes from "rows.json"
measurement obs : Vector[row_axes, Dimensionless] { value 1 noise gaussian(sigma = 1) }
theory model {
    predict left.flux = 1
    predict right.flux = 9
}
compare comparison : obs ~ model accept chi2 <= 1 by gaussian_ldlt
"#;
    for (import, role, expected) in [
        (
            "import left",
            "flux",
            Err("use one of the qualified role names: `left.flux`, `right.flux`"),
        ),
        (
            "import left",
            "FLUX",
            Err("did you mean `left.flux`, `right.flux`?"),
        ),
        ("import left", "Left.Flux", Err("did you mean `left.flux`?")),
        ("import left", "left.flux", Ok("0")),
        ("import left", "right.flux", Ok("64")),
        ("import left (marker)", "left.flux", Ok("0")),
        (
            "import left (marker)",
            "Left.Flux",
            Err("did you mean `left.flux`?"),
        ),
        (
            "import left (marker)",
            "flux",
            Err("use a declared role name, or declare this role with `role <path> : <unit>`"),
        ),
    ] {
        let rows = serde_json::json!({
            "schema_version":"plumb.axis_manifest/v1", "id":"rows",
            "items":[{"id":"r","role":role,"unit":"1","coordinate":""}]
        })
        .to_string()
        .into_bytes();
        let mut store = MemoryStore::default();
        store.insert_path("rows.json", sha256_hex(&rows), rows);
        let entry = if import == "import left" {
            entry.to_owned()
        } else {
            entry
                .replace("import left", import)
                .replace("import right\n", "")
                .replace("    predict right.flux = 9\n", "")
        };
        let report = check_with_modules(&[SourceFile::new("entry.plumb", entry)], &modules, &store);
        if let Ok(chi2) = expected {
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            assert_eq!(report.findings["comparison"].measures["chi2"], chi2);
        } else {
            let [diagnostic] = report.diagnostics.as_slice() else {
                panic!("{:?}", report.diagnostics);
            };
            assert_eq!(diagnostic.code, Code::RoleMismatch);
            assert_eq!(diagnostic.help, [expected.unwrap_err()]);
        }
    }
}

#[test]
fn manifest_role_diagnostics_keep_selectively_imported_candidates() {
    let modules = BTreeMap::from([module(
        "left",
        1,
        "def marker = 0\nrole flux : Dimensionless\nmeasurement calibration : flux = 3 +- 1",
    )]);
    for (extra, local_role, role, help) in [
        (
            "",
            "role left.flux : Dimensionless",
            "left.flux",
            "rename the role whose declared name collides with the module-qualified name",
        ),
        (
            ", calibration as unused",
            "role left.flux : Dimensionless",
            "left.flux",
            "rename the role whose declared name collides with the module-qualified name",
        ),
        ("", "", "Left.Flux", "did you mean `left.flux`?"),
    ] {
        let entry = format!(
            r#"import left (marker{extra})
{local_role}
role aux : Dimensionless
artifact row_axes : Axes from "rows.json"
measurement obs : Vector[row_axes, Dimensionless] {{ value 1 noise gaussian(sigma = 1) }}
theory model {{ predict aux = 1 }}
compare comparison : obs ~ model accept chi2 <= 1 by gaussian_ldlt"#
        );
        let rows = serde_json::json!({
            "schema_version":"plumb.axis_manifest/v1", "id":"rows",
            "items":[{"id":"r","role":role,"unit":"1","coordinate":""}]
        })
        .to_string()
        .into_bytes();
        let mut store = MemoryStore::default();
        store.insert_path("rows.json", sha256_hex(&rows), rows);
        let report = check_with_modules(&[SourceFile::new("entry.plumb", entry)], &modules, &store);
        let [diagnostic] = report.diagnostics.as_slice() else {
            panic!("{:?}", report.diagnostics);
        };
        assert_eq!(diagnostic.code, Code::RoleMismatch);
        assert_eq!(diagnostic.help, [help]);
    }
}

#[test]
fn claim_point_does_not_bind_inherited_module_declarations() {
    let store = calibration("demo.flux").store();
    for declarations in [
        CALIBRATION,
        "role demo.flux : Dimensionless\nmeasurement cal : demo.flux = 4 +- 1",
    ] {
        let parent = format!("{declarations}\ntheory parent {{ def read = cal }}");
        for extra in ["", ", cal as unused"] {
            let entry = format!(
                "import data (parent{extra})
theory child extends parent {{ param cal : Dimensionless }}
claim result : child.read == 2 at cal = 2 by exact_rational"
            );
            let report = check_import(&entry, &parent, &store);
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            assert_eq!(
                report.findings["result"].disposition.class_key(),
                "unresolved"
            );
        }
    }
}

#[test]
fn inherited_prediction_keeps_its_module_declaration() {
    let other =
        "def upper = 9\nrole channel : Dimensionless\ntheory parent { predict channel = upper }";
    for extra in ["", ", upper as calibration_value"] {
        let entry = format!(
            "import other (parent, channel{extra})
theory child extends parent {{ def upper = 2 }}
measurement obs : channel = 2 +- 1
compare result : obs ~ child accept chi2 <= 1 by gaussian_ldlt"
        );
        let report = check_with_modules(
            &[SourceFile::new("entry.plumb", entry)],
            &BTreeMap::from([module("other", 1, other)]),
            &MemoryStore::default(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let result = &report.findings["result"];
        assert_eq!(result.disposition.class_key(), "conflict");
        assert_eq!(result.measures["chi2"], "49");
    }
}

#[test]
fn inherited_theory_member_keeps_its_module_fit() {
    let calibration_source = CALIBRATION.replace(
        "noise gaussian(sigma = 1)",
        "noise gaussian(sigma = 1) assuming fit_noise",
    );
    let declarations = format!(
        "assumption fit_noise : StatisticalModel
{calibration_source}
theory parent {{ def read = cal }}
theory child extends parent {{ def cal = 2 }}"
    );
    let entry = format!("{declarations}\nclaim result : child.read == 2 by exact_rational");
    let store = calibration("demo.flux").store();
    let report = check_with_modules(
        &[SourceFile::new("entry.plumb", entry)],
        &BTreeMap::new(),
        &store,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let result = &report.findings["result"];
    assert_eq!(result.disposition.class_key(), "unresolved");
    assert!(result.assumptions.contains("fit_noise"));

    let dir = tempfile::tempdir().unwrap();
    use plumb::domain::ArtifactStore;
    for path in ["rows.json", "params.json", "design.csv"] {
        let sha = store.sha256_for_path(path).unwrap();
        std::fs::write(dir.path().join(path), store.bytes(sha).unwrap()).unwrap();
    }
    let entry = dir.path().join("entry.plumb");
    std::fs::write(
        &entry,
        format!("{declarations}\nclaim goal : child.read == 2 by lean \"proof.lean\""),
    )
    .unwrap();
    std::fs::write(dir.path().join("proof.lean"), "by rfl\n").unwrap();
    plumb::runner::lock_dir(dir.path()).unwrap();
    let error = plumb::runner::lean::goals(&entry, Some("goal")).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("unsupported or unbound Lean reference `cal`"),
        "{error}"
    );
}

#[test]
fn external_and_inline_audit_resolve_the_entry_module_qualification() {
    let dir = tempfile::tempdir().unwrap();
    let trial = dir.path().join("trial.plumb");
    std::fs::write(
        dir.path().join("referee.plumb"),
        "role signal : Dimensionless
measurement observed : signal = 1 +- 1
scope frozen { check agreement: observed accept chi2 <= 1 }",
    )
    .unwrap();
    std::fs::write(
        &trial,
        "import referee
def gain = 1
theory proposal { predict signal = trial.gain }
audit proposal against frozen",
    )
    .unwrap();
    plumb::runner::lock_dir(dir.path()).unwrap();
    let run = |command, args: &[&str]| {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_plumb"))
            .arg(command)
            .arg(&trial)
            .args(["--locked", "--json"])
            .args(args)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        serde_json::from_slice::<Report>(&output.stdout).unwrap()
    };
    let inline = run("check", &[]);
    let external = run("audit", &["--scope", "frozen", "--theory", "proposal"]);
    assert_eq!(inline, external);
    assert_eq!(
        inline.audit_summary.as_ref().unwrap().status,
        plumb::domain::AuditStatus::Consistent
    );
    assert!(
        inline
            .findings
            .values()
            .any(|finding| { finding.measures.get("chi2").is_some_and(|chi2| chi2 == "0") })
    );
}
