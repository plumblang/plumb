use plumb::check::{MemoryStore, check};
use plumb::syntax::diag::Code;
use plumb::syntax::parser::{format, parse};
use plumb::syntax::span::SourceFile;

const COSMOLOGY: &str = "0.674, 0.0224, 0.12, 3.044, 1.0146666666666666, 0.000644866570625114, 0.245, 2.1e-9, 0.965, 0.054";

fn source(binding: &str) -> String {
    format!(
        "role demo.reading : Dimensionless
measurement observed : demo.reading = 1 +- 1
theory proposal {{
  param {binding}
  predict demo.reading = (tt(577) + tt(579)) / 2
}}
compare reading : observed ~ proposal accept chi2 <= 1 by consistency_graph
"
    )
}

#[test]
fn range_binding_formats_and_needs_backend_evidence_once() {
    let text = source(&format!(
        "tt(l in range(576, 580)) : Dimensionless from camb.lensed_tt({COSMOLOGY}, l, 1e-18)"
    ));
    let file = SourceFile::new("proposal.plumb", &text);
    let parsed = parse(&file);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let formatted = format(&parsed.module, &file);
    assert!(
        formatted.contains(
            "  param tt(l in range(576, 580)) from camb.lensed_tt(\n\
             \x20     0.674,\n\
             \x20     0.0224,\n\
             \x20     0.12,\n\
             \x20     3.044,\n\
             \x20     1.0146666666666666,\n\
             \x20     0.000644866570625114,\n\
             \x20     0.245,\n\
             \x20     2.1e-9,\n\
             \x20     0.965,\n\
             \x20     0.054,\n\
             \x20     l,\n\
             \x20     1e-18\n\
             \x20 )\n"
        ),
        "unexpected formatted output:\n{formatted}"
    );
    let report = check(&[file], &MemoryStore::default());
    let [diagnostic] = report.diagnostics.as_slice() else {
        panic!("{:?}", report.diagnostics);
    };
    assert_eq!(diagnostic.code, Code::MissingClause);
    assert_eq!(
        diagnostic.message,
        "parameter `tt` requires pinned backend evidence"
    );
    assert_eq!(
        diagnostic.help,
        ["run plumb audit with --camb and --camb-sha256"]
    );
}

#[test]
fn unpinned_backend_bindings_name_their_solver_options() {
    for (solver, help) in [
        ("class", "--class and --class-sha256"),
        ("class_ede", "--class and --class-sha256"),
        ("camb", "--camb and --camb-sha256"),
    ] {
        let text = source(&format!(
            "tt : Dimensionless from {solver}.drag_horizon({COSMOLOGY}, 1e-18)"
        ))
        .replace("(tt(577) + tt(579)) / 2", "tt");
        let report = check(
            &[SourceFile::new("proposal.plumb", &text)],
            &MemoryStore::default(),
        );
        let [diagnostic] = report.diagnostics.as_slice() else {
            panic!("{:?}", report.diagnostics);
        };
        assert_eq!(diagnostic.code, Code::MissingClause);
        assert_eq!(diagnostic.help, [format!("run plumb audit with {help}")]);
    }
}

#[test]
fn malformed_range_bindings_are_refused_at_the_offending_token() {
    let call = |args: &str| format!("from camb.lensed_tt({COSMOLOGY}, {args})");
    for (binding, marked, message) in [
        (
            format!("tt(l in range(576, 576)) {}", call("l, 1e-18")),
            "range(576, 576)",
            "`range(576, 576)` contains no multipole",
        ),
        (
            format!("tt(l in range(580, 576)) {}", call("l, 1e-18")),
            "range(580, 576)",
            "`range(580, 576)` contains no multipole",
        ),
        (
            format!("tt(l in range(576 + 0, 580)) {}", call("l, 1e-18")),
            "576 + 0",
            "a multipole bound must be an integer literal",
        ),
        (
            format!("tt(l in range(576, 580.5)) {}", call("l, 1e-18")),
            "580.5",
            "a multipole bound must be an integer literal",
        ),
        (
            format!("tt(l in range(1, 580)) {}", call("l, 1e-18")),
            "1",
            "`range(1, 580)` reaches outside the multipoles 2 to 9000 that `camb.lensed_tt` reports",
        ),
        (
            format!(
                "tt(l in range(576, 99999999999999999999)) {}",
                call("l, 1e-18")
            ),
            "99999999999999999999",
            "`range(576, 99999999999999999999)` reaches outside the multipoles 2 to 9000 that `camb.lensed_tt` reports",
        ),
        (
            format!(
                "tt(l in range(-9223372036854775808, 580)) {}",
                call("l, 1e-18")
            ),
            "-9223372036854775808",
            "`range(-9223372036854775808, 580)` reaches outside the multipoles 2 to 9000 that `camb.lensed_tt` reports",
        ),
        (
            format!("tt(l in 576) {}", call("l, 1e-18")),
            "576",
            "a multipole binder ranges over `range(lo, hi)`",
        ),
        (
            format!("tt(l in range(576)) {}", call("l, 1e-18")),
            "range(576)",
            "a multipole range takes two bounds",
        ),
        (
            format!(
                "tt(l in range(576, 580)) : Mpc from camb.drag_horizon({COSMOLOGY}, l, 0.1 Mpc)"
            ),
            "camb.drag_horizon",
            "`camb.drag_horizon` has no multipole axis",
        ),
        (
            format!("tt(l in range(576, 580)) {}", call("576, 1e-18")),
            "",
            "`camb.lensed_tt` does not read the multipole `l`",
        ),
        (
            format!("tt(l in range(576, 580)) {}", call("l, l * 1e-18")),
            "l * 1e-18",
            "`l` may appear only as the multipole argument",
        ),
    ] {
        let text = source(&binding);
        let report = check(
            &[SourceFile::new("proposal.plumb", &text)],
            &MemoryStore::default(),
        );
        let [diagnostic] = report.diagnostics.as_slice() else {
            panic!("{binding}: {:?}", report.diagnostics);
        };
        assert_eq!(diagnostic.code, Code::InvalidBackendRange, "{binding}");
        assert_eq!(diagnostic.message, message, "{binding}");
        let span = diagnostic.primary.span;
        let shown = &text[span.start as usize..span.end as usize];
        if marked.is_empty() {
            assert!(shown.starts_with("camb.lensed_tt("), "{binding}: {shown}");
        } else {
            assert_eq!(shown, marked, "{binding}");
        }
    }
}

#[test]
fn range_binders_stay_in_theories_and_require_a_backend() {
    let binding = format!("tt(l in range(576, 580)) from camb.lensed_tt({COSMOLOGY}, l, 1e-18)");
    let report = check(
        &[SourceFile::new(
            "proposal.plumb",
            format!("mixin spectra {{\n  param {binding}\n}}\n"),
        )],
        &MemoryStore::default(),
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::InvalidBackendRange
                && d.message == "mixin member `tt` binds a multipole range"),
        "{:?}",
        report.diagnostics
    );
    for text in [
        "theory proposal {\n  param tt(l in range(576, 580)) : Dimensionless\n}\n".to_owned(),
        "theory base {\n  param x in [0, 1]\n}\ntheory proposal extends base {\n  override param x(l in range(576, 580)) in [0, 1]\n}\n".to_owned(),
    ] {
        let parsed = parse(&SourceFile::new("proposal.plumb", &text));
        assert!(!parsed.diagnostics.is_empty(), "{text}");
    }
}
