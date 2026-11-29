use crate::support::fixtures::{files_with_extension, overlaps, repo_root, ui_expectation};
use plumb::syntax::parser::parse;
use plumb::syntax::span::SourceFile;
use std::fs;

#[test]
fn syntax_fixtures_report_their_declared_code_on_the_anchor() {
    let files = files_with_extension(&repo_root().join("tests/ui/syntax"), "plumb");
    assert!(files.len() >= 12, "too few syntax UI fixtures");
    let mut misses = Vec::new();
    for path in files {
        let text = fs::read_to_string(&path).unwrap();
        let (code, anchor) = ui_expectation(&text);
        let file = SourceFile::new(path.display().to_string(), text.clone());
        let diags = parse(&file).diagnostics;
        let hit = diags.iter().any(|d| {
            d.code.as_str() == code
                && overlaps(
                    (d.primary.span.start as usize, d.primary.span.end as usize),
                    &anchor,
                )
        });
        if !hit {
            let got: Vec<_> = diags
                .iter()
                .map(|d| (d.code.as_str(), d.primary.span.start, d.primary.span.end))
                .collect();
            misses.push(format!(
                "{}: expected {code} on `{}` at {anchor:?}, got {got:?}",
                path.display(),
                &text[anchor.clone()]
            ));
        }
    }
    assert!(misses.is_empty(), "{}", misses.join("\n"));
}

#[test]
fn typed_fixtures_are_syntactically_valid() {
    let files = files_with_extension(&repo_root().join("tests/ui/typed"), "plumb");
    assert!(files.len() >= 8, "too few typed UI fixtures");
    for path in files {
        let text = fs::read_to_string(&path).unwrap();
        ui_expectation(&text);
        let diags = parse(&SourceFile::new(path.display().to_string(), text)).diagnostics;
        assert!(
            diags.is_empty(),
            "{}: a typed fixture must parse cleanly, got {diags:?}",
            path.display()
        );
    }
}
