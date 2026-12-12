mod tests {
    use plumb::runner::doc::*;
    use plumb::runner::{RunOptions, run_check};
    use plumb::syntax::diag::Severity;
    use std::fs;
    use std::path::Path;

    fn plumb_blocks(markdown: &str) -> Vec<(usize, String, bool)> {
        let mut blocks = Vec::new();
        let mut lines = markdown.lines().enumerate();
        let mut check = false;
        while let Some((i, line)) = lines.next() {
            if line.trim() == "<!-- plumb:check -->" {
                check = true;
                continue;
            }
            if line.trim().is_empty() {
                continue;
            }
            if line.trim() != "```plumb" {
                assert!(!check, "expected a Plumb example at line {}", i + 1);
                continue;
            }
            let mut code = String::new();
            loop {
                let (_, content) = lines.next().expect("unclosed Plumb example");
                if content.trim() == "```" {
                    break;
                }
                code.push_str(content);
                code.push('\n');
            }
            blocks.push((i + 2, code, check));
            check = false;
        }
        assert!(!check, "missing final Plumb example");
        blocks
    }

    #[test]
    fn embedded_guide_matches_disk_files_and_indices() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        assert_eq!(
            LLMS_TXT,
            fs::read_to_string(root.join("llms.txt")).unwrap(),
            "embedded llms.txt differs from on-disk llms.txt"
        );
        assert_eq!(
            SUMMARY_MD,
            fs::read_to_string(root.join("guide/SUMMARY.md")).unwrap(),
            "embedded guide/SUMMARY.md differs from on-disk guide/SUMMARY.md"
        );
        for page in DOC_PAGES {
            let disk = fs::read_to_string(root.join(page.path)).unwrap();
            assert_eq!(
                page.content, disk,
                "embedded {} differs from on-disk file",
                page.path
            );
            let filename = page.path.strip_prefix("guide/").unwrap();
            assert!(
                SUMMARY_MD.contains(filename),
                "guide/SUMMARY.md must list {filename}"
            );
            assert!(
                LLMS_TXT.contains(page.path),
                "llms.txt must link {}",
                page.path
            );
        }
    }

    #[test]
    fn find_page_and_search_cover_aliases_and_keywords() {
        assert_eq!(find_page("syntax").unwrap().slug, "language");
        assert_eq!(find_page("3").unwrap().slug, "language");
        assert_eq!(find_page("04-biases-and-errors.md").unwrap().slug, "biases");
        assert_eq!(find_page("mus").unwrap().slug, "ladders");
        assert_eq!(find_page("stdlib").unwrap().slug, "std");
        assert_eq!(find_page("lean").unwrap().slug, "checkers");
        assert_eq!(find_page("parity").unwrap().slug, "verdicts");
        for topic in ["compare", "diff", "replay"] {
            let page = find_page(topic).unwrap();
            assert_eq!(page.slug, "verdicts");
            assert!(page.content.contains(&format!("plumb {topic}")));
        }
        assert!(find_page("nonexistent-topic").is_none());
        assert_eq!(
            find_std_module("std.astronomy.ladder.cepheids")
                .unwrap()
                .path,
            "std/astronomy/ladder/cepheids.plumb"
        );
        assert!(find_std_module("std.does_not_exist").is_none());

        let hits = search_docs("P0312");
        assert!(hits.iter().any(|h| h.slug == "biases"));
        assert!(hits.iter().any(|h| h.slug == "checkers"));

        let lean_hits = search_docs("plumb lean");
        assert!(lean_hits.iter().any(|h| h.slug == "checkers"));
        assert!(lean_hits.iter().any(|h| h.slug == "verdicts"));

        let parity_hits = search_docs("plumb parity");
        assert!(parity_hits.iter().any(|h| h.slug == "mental-model"));
        assert!(parity_hits.iter().any(|h| h.slug == "verdicts"));
    }

    #[test]
    fn all_guide_examples_parse_and_marked_examples_check_cleanly() {
        let mut total = 0usize;
        let workspace = tempfile::tempdir().unwrap();
        let entry = workspace.path().join("example.plumb");
        for page in DOC_PAGES {
            for (line, code, check) in plumb_blocks(page.content) {
                if !check {
                    let source = plumb::syntax::span::SourceFile::new(page.path, code);
                    let parsed = plumb::syntax::parser::parse(&source);
                    assert!(
                        parsed.diagnostics.is_empty(),
                        "guide example {}:{line}: {:?}",
                        page.path,
                        parsed.diagnostics
                    );
                    continue;
                }
                total += 1;
                fs::write(&entry, code).unwrap();
                let report = run_check(&entry, RunOptions::default())
                    .unwrap_or_else(|err| panic!("guide example {}:{line}: {err}", page.path))
                    .report;
                assert!(
                    !report
                        .diagnostics
                        .iter()
                        .any(|d| d.severity == Severity::Error),
                    "guide example {}:{line} had diagnostics: {:?}",
                    page.path,
                    report.diagnostics
                );
                for (name, holds) in &report.expectations {
                    assert!(
                        *holds,
                        "guide example {}:{line} expectation `{name}` failed: {:?}",
                        page.path,
                        report.findings.get(name)
                    );
                }
            }
        }
        assert!(
            total >= 4,
            "expected at least 4 runnable guide examples, found {total}"
        );
    }
}
