use plumb::syntax::ast::{ExprKind, ItemKind};
use plumb::syntax::diag::Code;
use plumb::syntax::parser::{dump, format, parse, parse_expr};
use plumb::syntax::span::SourceFile;

#[test]
fn common_declaration_errors_show_a_concrete_repair() {
    for (bad, token, code, repair, good) in [
        ("# source", "#", Code::UnexpectedChar, "`--`", "-- source"),
        (
            "theory ruler: lab.length { predict lab.length = 5 m }",
            ":",
            Code::UnexpectedToken,
            "`theory ruler { predict lab.length = 5 m }`",
            "theory ruler { predict lab.length = 5 m }",
        ),
        (
            "theory ruler { param length: m = 5 m }",
            "=",
            Code::UnexpectedToken,
            "`def length = 5 m`",
            "theory ruler { def length = 5 m predict lab.length = length }",
        ),
        (
            "theory ruler { param length = 5 }",
            "=",
            Code::UnexpectedToken,
            "`at length = 5 m`",
            "theory ruler { param length: m predict lab.length = length }",
        ),
    ] {
        let file = SourceFile::new("repair.plumb", format!("{bad}\ndef kept = 1"));
        let parsed = parse(&file);
        let first = &parsed.diagnostics[0];
        assert_eq!(first.code, code);
        assert_eq!(file.slice(first.primary.span), token);
        assert!(first.help.iter().any(|h| h.contains(repair)), "{first:?}");
        assert!(matches!(&parsed.module.items.last().unwrap().kind,
            ItemKind::Def(def) if def.name.text == "kept"));
        let corrected = parse(&SourceFile::new("fixed.plumb", good));
        assert!(
            corrected.diagnostics.is_empty(),
            "{:?}",
            corrected.diagnostics
        );
    }
}

#[test]
fn recovery_reports_two_errors_and_keeps_surrounding_items() {
    let text = "def a = 1\nclaim wrong : x by ?\n-- recovery\nunknown noise\nformula junk\ncompare bad : y ~ a < b > c by meth\nclaim ok : x == 0 by proof\n";
    let file = SourceFile::new("recover.plumb", text);
    let parsed = parse(&file);
    assert_eq!(
        parsed
            .diagnostics
            .iter()
            .map(|d| d.code)
            .collect::<Vec<_>>(),
        [Code::UnexpectedToken, Code::MixedChain]
    );
    let [a, first_error, second_error, ok] = &parsed.module.items[..] else {
        panic!("expected four items, got {}", dump(&parsed.module));
    };
    assert!(matches!(&a.kind, ItemKind::Def(def) if def.name.text == "a"));
    assert!(matches!(first_error.kind, ItemKind::Error));
    assert!(matches!(second_error.kind, ItemKind::Error));
    assert!(matches!(&ok.kind, ItemKind::Claim { name, .. } if name.text == "ok"));
    assert_eq!(
        &text[first_error.span.start as usize..first_error.span.end as usize],
        "claim wrong : x by ?\n-- recovery\nunknown noise\nformula junk"
    );
    assert_eq!(parsed.module.comments.len(), 1);
    assert_eq!(format(&parsed.module, &file), text);
}

#[test]
fn missing_closing_delimiter_keeps_following_declaration() {
    let text = "def unfinished = f(1\nclaim kept: x == 0 by proof";
    let parsed = parse(&SourceFile::new("recover.plumb", text));
    let [error] = &parsed.diagnostics[..] else {
        panic!("{:?}", parsed.diagnostics)
    };
    assert_eq!(error.code, Code::UnclosedDelimiter);
    let start = error.primary.span.start as usize;
    assert_eq!(&text[start..start + 1], "(");
    assert!(matches!(parsed.module.items[0].kind, ItemKind::Error));
    assert!(matches!(
        parsed.module.items[1].kind,
        ItemKind::Claim { .. }
    ));
}

#[test]
fn optional_method_ends_at_the_next_item_and_round_trips() {
    let text = "claim first: 1 == 1 -- closed\nclaim second: x == 0\n  discharges math.zero\n  expect conditional_result -- keep\ncompare point: obs ~ model\n  accept chi2 <= 9\ndef kept = 0\nclaim last discharges math.zero\n";
    let file = SourceFile::new("optional-method.plumb", text);
    let parsed = parse(&file);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    assert_eq!(parsed.module.items.len(), 5);
    for (i, item) in parsed.module.items.iter().enumerate() {
        assert!(match &item.kind {
            ItemKind::Claim { method: None, .. } | ItemKind::Compare { method: None, .. } => true,
            ItemKind::Def(d) => i == 3 && d.name.text == "kept",
            _ => false,
        });
    }
    let formatted = format(&parsed.module, &file);
    assert!(!formatted.contains("by "));
    assert!(formatted.contains("-- closed") && formatted.contains("-- keep"));
    let again = SourceFile::new("optional-method.plumb", &formatted);
    let reparsed = parse(&again);
    assert!(reparsed.diagnostics.is_empty());
    assert_eq!(dump(&parsed.module), dump(&reparsed.module));
    assert_eq!(format(&reparsed.module, &again), formatted);
}

#[test]
fn method_argument_does_not_consume_a_stray_line() {
    for stray in ["std.kernel", r#""external note""#] {
        let text = format!("claim checked: x == 0 by proof -- note\r\n{stray}\r\ndef kept = 0");
        let parsed = parse(&SourceFile::new("stray-method-argument.plumb", &text));
        let [error] = &parsed.diagnostics[..] else {
            panic!("{:?}", parsed.diagnostics);
        };
        assert_eq!(error.code, Code::ExpectedItem);
        assert_eq!(error.primary.span.start as usize, text.find(stray).unwrap());
        assert!(
            matches!(&parsed.module.items[1].kind, ItemKind::Def(def) if def.name.text == "kept")
        );
    }
}

#[test]
fn expect_detail_does_not_consume_a_stray_line() {
    let parsed = parse(&SourceFile::new(
        "stray-expect-detail.plumb",
        "claim invalid: x == 0\n  expect blocked -- note\n  missing_asset\n  by proof\ndef kept = 0",
    ));
    let [error] = &parsed.diagnostics[..] else {
        panic!("{:?}", parsed.diagnostics);
    };
    assert_eq!(error.code, Code::MissingClause);
    assert!(matches!(&parsed.module.items[1].kind, ItemKind::Def(def) if def.name.text == "kept"));
}

#[test]
fn mixed_chain_labels_first_and_conflicting_operators() {
    let text = "a ≤ b == c ≥ d";
    let (expr, errors) = parse_expr(&SourceFile::new("chain.plumb", text));
    assert!(matches!(expr.kind, ExprKind::Error));
    let [error] = &errors[..] else {
        panic!("{errors:?}")
    };
    assert_eq!(error.code, Code::MixedChain);
    let primary = error.primary.span;
    let secondary = error.secondary[0].span;
    assert_eq!(&text[primary.start as usize..primary.end as usize], "≥");
    assert_eq!(&text[secondary.start as usize..secondary.end as usize], "≤");
}

#[test]
fn lexical_error_does_not_duplicate_the_diagnostic() {
    for (source, code) in [
        ("def bad = @", Code::UnexpectedChar),
        ("def bad = \"unclosed", Code::UnterminatedString),
        (r#"def bad = "bad\r""#, Code::UnexpectedChar),
        ("def bad = 1e+", Code::MalformedNumber),
        ("artifact bad: Table rows 1e+", Code::MalformedNumber),
        ("def bad = 1 m^1e+", Code::MalformedNumber),
    ] {
        let source = format!("{source}\ndef kept = 0");
        let parsed = parse(&SourceFile::new("lexical.plumb", source));
        assert_eq!(
            parsed
                .diagnostics
                .iter()
                .map(|d| d.code)
                .collect::<Vec<_>>(),
            [code]
        );
        assert!(matches!(parsed.module.items[0].kind, ItemKind::Error));
        assert!(
            matches!(&parsed.module.items[1].kind, ItemKind::Def(def) if def.name.text == "kept")
        );
    }
}

#[test]
fn malformed_item_variants_report_actionable_diagnostics() {
    for (text, code) in [
        ("x + 2", Code::ExpectedItem),
        ("theory value {\n}", Code::ReservedWord),
        (
            "artifact data: Table from \"a\" from \"b\"",
            Code::DuplicateClause,
        ),
        ("claim missing: x == 0 by", Code::UnexpectedToken),
        ("fit missing: obs ~ theory_name", Code::MissingClause),
        (
            "claim malformed: x + 1 supports c(1) by proof",
            Code::MalformedGoal,
        ),
        (
            "measurement x: demo { select trim observed x }",
            Code::UnknownWord,
        ),
        ("table x(a, b) | pair => 1", Code::UnexpectedToken),
        (
            "condition p = invariant t under (x) -> (x, y)",
            Code::UnexpectedToken,
        ),
        ("def a = 1\nimport late.module", Code::ExpectedItem),
    ] {
        let parsed = parse(&SourceFile::new("invalid.plumb", text));
        let [diag] = &parsed.diagnostics[..] else {
            panic!("{text}: {:?}", parsed.diagnostics)
        };
        assert_eq!(diag.code, code, "{text}");
        assert!(!diag.help.is_empty(), "{text}");
        assert!(matches!(
            parsed.module.items.last().map(|i| &i.kind),
            Some(ItemKind::Error)
        ));
    }
}

#[test]
fn bad_trailing_or_incomplete_expression_is_an_error() {
    for text in ["a b", "a +", "f(1,)", "(1, 2)", "a[\"b\"", "f()()", ""] {
        let (expr, diagnostics) = parse_expr(&SourceFile::new("invalid expression", text));
        assert!(matches!(expr.kind, ExprKind::Error), "{text}");
        assert!(!diagnostics.is_empty(), "{text}");
    }
}

#[test]
fn deeply_nested_and_long_left_associative_expressions_recover() {
    for expr in [
        format!("{}1{}", "(".repeat(4096), ")".repeat(4096)),
        format!("{}1", "1^".repeat(4096)),
        format!("{}1", "1 + ".repeat(4096)),
        format!("a{}", "[\"b\"]".repeat(4096)),
    ] {
        let parsed = parse(&SourceFile::new(
            "depth.plumb",
            format!("def deep = {expr}\ndef ok = 0"),
        ));
        assert!(parsed.diagnostics[0].message.contains("nesting limit"));
        assert!(matches!(parsed.module.items[0].kind, ItemKind::Error));
        assert!(
            matches!(&parsed.module.items[1].kind, ItemKind::Def(def) if def.name.text == "ok")
        );
    }
}

#[test]
fn mathematical_names_stop_at_module_and_lean_path_boundaries() {
    for source in [
        "import lib.Ω",
        "import Ω.lib",
        "claim test: 1 == 1 by lean theorem Ω.x from lake \"project\" module Demo",
        "claim test: 1 == 1 by lean theorem Demo.x from lake \"project\" module Demo.Ω",
    ] {
        let file = SourceFile::new("path", format!("{source}\ndef ρ = 2"));
        let parsed = parse(&file);
        assert!(parsed.module.imports.is_empty());
        let [diagnostic] = &parsed.diagnostics[..] else {
            panic!("{:?}", parsed.diagnostics)
        };
        assert_eq!(diagnostic.code, Code::UnexpectedChar);
        assert_eq!(file.slice(diagnostic.primary.span), "Ω");
        assert!(diagnostic.message.contains("ASCII"));
        assert!(matches!(&parsed.module.items[1].kind, ItemKind::Def(def) if def.name.text == "ρ"));
    }
}

#[test]
fn arbitrary_unicode_sources_are_total_and_deterministic() {
    let alphabet = [
        'a', '3', 'e', '\r', '\n', ' ', '\t', '₀', '💫', '≤', '∃', '∞', ')', '[', '/', '-', '*',
        ':', '"', '\\', '\0', 'Ω', 'α', '_', '\u{301}', '\u{200d}',
    ];
    let mut state = 1234567u32;
    for size in 0..256 {
        let text: String = (0..size)
            .map(|_| {
                state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                alphabet[(state >> 16) as usize % alphabet.len()]
            })
            .collect();
        let file = SourceFile::new("generated.plumb", text);
        let parsed = parse(&file);
        assert_eq!(parse(&file), parsed);
        let _ = format(&parsed.module, &file);
        let _ = parse_expr(&file);
    }
}
