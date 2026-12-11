use plumb::syntax::diag::{Code, Diagnostic, Fix, Label, Severity, render};
use plumb::syntax::parser::parse;
use plumb::syntax::span::{FileId, SourceFile, Span};

#[test]
fn all_diagnostic_codes_have_wire_names_and_explanations() {
    let expected = [
        "P0001", "P0002", "P0003", "P0101", "P0102", "P0103", "P0104", "P0105", "P0106", "P0107",
        "P0108", "P0109", "P0110", "P0111", "P0112", "P0120", "P0121", "P0122", "P0123", "P0124",
        "P0125", "P0207", "P0301", "P0302", "P0303", "P0304", "P0312", "P0315", "P0316", "P0317",
        "P0318", "P0321", "P0322", "P0323", "P0324", "P0325", "P0330", "P0341", "P0342", "P0343",
        "P0401", "P0402", "P0403", "P0404", "P0405", "P0406", "P0407", "P0408",
    ];
    assert_eq!(
        Code::ALL
            .iter()
            .map(|code| code.as_str())
            .collect::<Vec<_>>(),
        expected
    );
    for (&code, wire_name) in Code::ALL.iter().zip(expected) {
        let explanation = code.explanation();
        assert!(!explanation.trim().is_empty(), "{wire_name}");
        assert!(!explanation.contains("docs/"), "{wire_name}: {explanation}");
        let json = serde_json::to_value(code).unwrap();
        assert_eq!(json, wire_name);
        assert_eq!(serde_json::from_value::<Code>(json).unwrap(), code);
    }
    assert!(serde_json::from_str::<Code>(r#""MalformedNumber""#).is_err());
}

#[test]
fn rustc_style_output_marks_primary_help_and_suggested_fix() {
    let file = SourceFile::new("example.plumb", "def x = 2 sqrt(2)\n");
    let parsed = parse(&file);
    let diagnostic = &parsed.diagnostics[0];
    assert_eq!(
        render(diagnostic, &[file]),
        "error[P0107]: a number cannot be followed directly by a function application\n  --> example.plumb:1:11\n   |\n 1 | def x = 2 sqrt(2)\n   |           ^^^^ a number cannot be followed directly by a function application\n   = help: insert `*` between the number and the call\n   = fix: ` * `\n"
    );
}

#[test]
fn rejected_format_controls_are_visible_and_keep_the_original_column() {
    let file = SourceFile::new("hidden.plumb", "def ρ = α\u{202e} + \u{200d}θ");
    let diagnostics = parse(&file).diagnostics;
    let rendered = render(&diagnostics[1], &[file]);
    assert!(rendered.contains("hidden.plumb:1:14"), "{rendered}");
    assert!(
        rendered.contains("def ρ = α\\u{202e} + \\u{200d}θ\n   |                     ^^^^^^^^"),
        "{rendered}"
    );
    assert!(!rendered.contains(['\u{202e}', '\u{200d}']));
}

#[test]
fn secondary_label_renders_with_its_own_location() {
    let source = SourceFile::with_id(FileId(8), "chain.plumb", "def x = a ≤ b ≥ c\n");
    let parsed = parse(&source);
    let rendered = render(&parsed.diagnostics[0], &[source]);
    assert!(rendered.contains("  --> chain.plumb:1:15"));
    assert!(rendered.contains("   |               ^ comparison chain changes direction"));
    assert!(rendered.contains("  ::: chain.plumb:1:11"));
    assert!(rendered.contains("   |           - direction established here"));
}

#[test]
fn span_offsets_use_character_columns_and_normalize_line_endings() {
    let source = SourceFile::new("lines.plumb", "αβ\r\nγ\rδ\nε");
    assert_eq!(source.line_col(0), (1, 1));
    assert_eq!(source.line_col(1), (1, 1));
    assert_eq!(source.line_col(2), (1, 2));
    assert_eq!(source.line_col(6), (2, 1));
    assert_eq!(source.line_col(9), (3, 1));
    assert_eq!(source.line_col(u32::MAX), (4, 2));
    assert_eq!(source.line_text(0), "");
    assert_eq!(source.line_text(1), "αβ");
    assert_eq!(source.line_text(2), "γ");
    assert_eq!(source.line_text(3), "δ");
    assert_eq!(source.line_text(4), "ε");
    assert_eq!(source.line_text(5), "");
}

#[test]
fn multiline_spans_are_clipped_to_the_displayed_line() {
    let source = SourceFile::with_id(
        FileId(5),
        "long.plumb",
        format!("{}\tαβ\nlater", "\n".repeat(109)),
    );
    let diagnostic = Diagnostic {
        code: Code::UnexpectedToken,
        severity: Severity::Warning,
        message: "example".into(),
        primary: Label {
            span: Span::new(source.id, 110, 118),
            text: "here".into(),
        },
        secondary: vec![],
        help: vec![],
        hole: None,
        fix: Some(Fix {
            span: Span::new(source.id, 110, 112),
            replacement: "\n".into(),
            machine_applicable: false,
        }),
    };
    let output = render(&diagnostic, &[source]);
    assert!(output.starts_with("warning[P0102]: example\n   --> long.plumb:110:2\n"));
    assert!(output.contains("110 | \tαβ\n    | \t^^ here\n"));
    assert!(output.ends_with("   = fix: `\\n`\n"));
}

#[test]
fn eof_and_missing_file_render_without_panicking() {
    let file = SourceFile::new("empty.plumb", "def a =\n");
    let parsed = parse(&file);
    let diagnostic = &parsed.diagnostics[0];
    let with_file = render(diagnostic, &[file]);
    assert!(with_file.contains("empty.plumb:2:1"));
    assert!(with_file.contains("   | ^ expected an expression, found end of input"));
    let without_file = render(diagnostic, &[]);
    assert!(without_file.starts_with("error[P0102]:"));
    assert!(without_file.contains("= help:"));
    assert!(!without_file.contains("-->"));
}
