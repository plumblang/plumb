use plumb::check::{MemoryStore, check};
use plumb::domain::AssumptionKind;
use plumb::syntax::ast::{ItemKind, Layer};
use plumb::syntax::diag::Code;
use plumb::syntax::parser::{dump, format, parse};
use plumb::syntax::span::SourceFile;

#[test]
fn single_and_grouped_kinds_preserve_the_receipt_classification() {
    for (word, tag) in [
        ("ontology", "physical_ontology"),
        ("regime", "regime_approximation"),
        ("numerical", "numerical_approximation"),
        ("calibration", "calibration_and_instrument"),
        ("statistical", "statistical_model"),
        ("mathematical", "mathematical_premise"),
    ] {
        let file = SourceFile::new(
            "kinds.plumb",
            format!(
                "assumption single: {word}\nassumptions {word} {{ {word}.entry }}\nassumptions {word} = single, {word}.entry"
            ),
        );
        let parsed = parse(&file);
        assert!(
            parsed.diagnostics.is_empty(),
            "{word}: {:?}",
            parsed.diagnostics
        );
        let [first, second, bundle] = parsed.module.items.as_slice() else {
            panic!("{parsed:?}")
        };
        for item in [first, second] {
            let ItemKind::Assumption { kind, .. } = &item.kind else {
                panic!("{item:?}")
            };
            assert_eq!(file.slice(kind.span), word);
            assert_eq!(serde_json::to_value(kind.node).unwrap(), tag);
        }
        assert!(
            matches!(&bundle.kind, ItemKind::AssumptionBundle { name, .. } if name.dotted() == word)
        );
        let formatted = SourceFile::new("formatted.plumb", format(&parsed.module, &file));
        let reparsed = parse(&formatted);
        assert!(reparsed.diagnostics.is_empty());
        assert_eq!(dump(&parsed.module), dump(&reparsed.module));
    }
}

#[test]
fn kind_spellings_are_closed_even_in_empty_groups() {
    for kind in AssumptionKind::DECLARABLE
        .into_iter()
        .chain([AssumptionKind::ParameterDomain])
    {
        for word in [
            format!("{kind:?}"),
            kind.as_str().into(),
            kind.label().replace(' ', "_").to_uppercase(),
        ] {
            for source in [
                format!("assumption x: {word}"),
                format!("assumptions {word} {{ x }}"),
                format!("assumptions {word} {{}}"),
            ] {
                let file = SourceFile::new("invalid.plumb", source);
                let parsed = parse(&file);
                assert_eq!(parsed.diagnostics.len(), 1, "{file:?}: {parsed:?}");
                let error = &parsed.diagnostics[0];
                assert_eq!(error.code, Code::UnknownAssumptionKind, "{file:?}");
                assert_eq!(file.slice(error.primary.span), word);
            }
        }
    }
}

#[test]
fn benchmark_is_contextual_at_item_boundaries_and_during_recovery() {
    for previous in [
        "def benchmark = 2",
        "measurement x: r = 2 +- 1",
        "import benchmark.lab",
    ] {
        let file = SourceFile::new(
            "items.plumb",
            format!(
                "{previous} benchmark prediction: benchmark.role {{ value benchmark derived from benchmark.tag }}"
            ),
        );
        let parsed = parse(&file);
        assert!(
            parsed.diagnostics.is_empty(),
            "{previous}: {:?}",
            parsed.diagnostics
        );
        let formatted = format(&parsed.module, &file);
        assert!(formatted.contains("benchmark prediction: benchmark.role"));
        assert!(formatted.contains("derived from benchmark.tag"));
        let reparsed = parse(&SourceFile::new("formatted.plumb", formatted));
        assert!(reparsed.diagnostics.is_empty());
        assert_eq!(dump(&parsed.module), dump(&reparsed.module));
    }
    let retired = "prediction";
    let file = SourceFile::new(
        "invalid.plumb",
        format!(
            "{retired} x: r {{ value 1 derived from benchmark.x }}\nbenchmark y: r {{ value 1 derived from benchmark.y }}"
        ),
    );
    let parsed = parse(&file);
    assert_eq!(parsed.diagnostics.len(), 1);
    assert_eq!(parsed.diagnostics[0].code, Code::ExpectedItem);
    assert_eq!(file.slice(parsed.diagnostics[0].primary.span), retired);
    assert!(matches!(&parsed.module.items[1].kind,
        ItemKind::Observable { name, layer: Layer::Prediction, .. } if name.text == "y"));
}

#[test]
fn benchmarks_respect_lineage_without_granting_extra_premises() {
    let source = r#"
role benchmark.signal
assumption stat.lab: statistical
def benchmark = 2
measurement reading: benchmark.signal = 2 +- 1 assuming stat.lab
benchmark reference: benchmark.signal { value benchmark derived from benchmark.reference }
benchmark distant: benchmark.signal { value 7 derived from benchmark.other }
benchmark copied: benchmark.signal { value 2 derived from reading }
theory fixed { predict benchmark.signal = benchmark }
compare agrees: reading ~ reference accept chi2 <= 1 expect compared by gaussian_ldlt
compare differs: reading ~ distant accept chi2 <= 1 expect conflict declared_budget_exceeded by gaussian_ldlt
compare circular: reading ~ copied accept chi2 <= 1 expect blocked circular_calibration by gaussian_ldlt
compare mapped: reading ~ fixed accept chi2 <= 1 expect compared by gaussian_ldlt
"#;
    let run = |source: &str| {
        check(
            &[SourceFile::new("compare.plumb", source)],
            &MemoryStore::default(),
        )
    };
    let report = run(source);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.expectations.len(), 4);
    assert!(
        report.expectations.values().all(|ok| *ok),
        "{:?}",
        report.findings
    );
    for finding in report.findings.values() {
        let ledger = &finding.assumptions.assumptions;
        assert_eq!(ledger.len(), 1);
        assert_eq!(ledger["stat.lab"].kind, AssumptionKind::StatisticalModel);
    }
    let missing = run(&source.replace("derived from benchmark.reference", ""));
    assert!(
        missing
            .diagnostics
            .iter()
            .any(|d| d.code == Code::PredictionWithoutLineage && d.message.contains("benchmark"))
    );
    let ontology = run(&source.replace("stat.lab: statistical", "stat.lab: ontology"));
    assert!(
        ontology
            .diagnostics
            .iter()
            .any(|d| d.code == Code::OntologyInMeasurement)
    );
}
