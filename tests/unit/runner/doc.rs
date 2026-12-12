mod tests {
    use plumb::runner::doc::*;
    use plumb::runner::{RunOptions, run_check};
    use plumb::syntax::diag::Severity;
    use std::fs;
    use std::path::Path;

    fn extract_checked_plumb_blocks(markdown: &str) -> Vec<(usize, String)> {
        let mut blocks = Vec::new();
        let lines: Vec<&str> = markdown.lines().collect();
        let mut i = 0;
        while i < lines.len() {
            if lines[i].trim() == "<!-- plumb:check -->" {
                i += 1;
                while i < lines.len() && lines[i].trim().is_empty() {
                    i += 1;
                }
                assert!(
                    i < lines.len() && lines[i].trim() == "```plumb",
                    "expected ```plumb block after <!-- plumb:check --> at line {}",
                    i + 1
                );
                let start_line = i + 2;
                i += 1;
                let mut code = String::new();
                while i < lines.len() && lines[i].trim() != "```" {
                    code.push_str(lines[i]);
                    code.push('\n');
                    i += 1;
                }
                blocks.push((start_line, code));
            }
            i += 1;
        }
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
    fn all_marked_plumb_guide_examples_check_cleanly() {
        let mut total = 0usize;
        let workspace = tempfile::tempdir().unwrap();
        let entry = workspace.path().join("example.plumb");
        for page in DOC_PAGES {
            for (line, code) in extract_checked_plumb_blocks(page.content) {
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
