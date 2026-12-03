use crate::stdlib::EMBEDDED_STD;
use crate::syntax::ast::{ItemKind, ScopeEntry};
use crate::syntax::parser::parse;
use crate::syntax::span::SourceFile;
use serde::Serialize;

#[derive(Debug, Clone, Serialize)]
pub struct StdModuleDoc {
    pub module: &'static str,
    pub path: &'static str,
    pub content: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StdModuleEntry {
    pub module: &'static str,
    pub path: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StdScopeEntry {
    pub scope: String,
    pub module: &'static str,
    pub path: &'static str,
    pub checks: usize,
    pub open: usize,
}

pub fn list_std_modules() -> Vec<StdModuleEntry> {
    EMBEDDED_STD
        .iter()
        .map(|&(module, path, _)| StdModuleEntry { module, path })
        .collect()
}

pub fn list_std_scopes() -> Vec<StdScopeEntry> {
    let mut scopes = Vec::new();
    for &(module, path, content) in EMBEDDED_STD {
        let file = SourceFile::new(path, content);
        let parsed = parse(&file);
        for item in &parsed.module.items {
            if let ItemKind::Scope { name, entries } = &item.kind {
                let mut checks = 0;
                let mut open = 0;
                for entry in entries {
                    match &entry.node {
                        ScopeEntry::AuditBlock { .. } | ScopeEntry::Obligation { .. } => {
                            checks += 1;
                        }
                        ScopeEntry::Open { .. } => {
                            open += 1;
                        }
                        ScopeEntry::Policy(_) => {}
                    }
                }
                scopes.push(StdScopeEntry {
                    scope: name.dotted(),
                    module,
                    path,
                    checks,
                    open,
                });
            }
        }
    }
    scopes.sort_by(|a, b| a.scope.cmp(&b.scope).then(a.module.cmp(b.module)));
    scopes
}

pub fn find_std_module(query: &str) -> Option<StdModuleDoc> {
    let norm = query.trim();
    EMBEDDED_STD
        .iter()
        .find(|&&(name, path, _)| name == norm || path == norm)
        .map(|&(module, path, content)| StdModuleDoc {
            module,
            path,
            content,
        })
}

#[derive(Debug, Clone, Serialize)]
pub struct DocPage {
    pub slug: &'static str,
    pub aliases: &'static [&'static str],
    pub path: &'static str,
    pub title: &'static str,
    pub summary: &'static str,
    pub content: &'static str,
}

#[derive(Debug, Clone, Serialize)]
pub struct DocTopicSummary {
    pub slug: &'static str,
    pub aliases: &'static [&'static str],
    pub path: &'static str,
    pub title: &'static str,
    pub summary: &'static str,
}

#[derive(Debug, Clone, Serialize)]
pub struct DocSearchHit {
    pub slug: &'static str,
    pub title: &'static str,
    pub heading: String,
    pub line: usize,
    pub snippet: String,
}

pub const LLMS_TXT: &str = include_str!("../../llms.txt");
pub const SUMMARY_MD: &str = include_str!("../../guide/SUMMARY.md");

pub const DOC_PAGES: &[DocPage] = &[
    DocPage {
        slug: "mental-model",
        aliases: &["1", "01", "overview", "intro", "principles", "big-idea"],
        path: "guide/01-mental-model.md",
        title: "Mental Model: How Plumb Thinks",
        summary: "Core philosophy, .plumb vs raw JSON vs lockfiles, built-in checkers vs. Lean 4 and external MCMC/fitters, and the four non-negotiable rules.",
        content: include_str!("../../guide/01-mental-model.md"),
    },
    DocPage {
        slug: "quickstart",
        aliases: &["2", "02", "start", "tutorial", "workflow"],
        path: "guide/02-quickstart.md",
        title: "Quickstart & Everyday Workflow",
        summary: "First runnable .plumb file and day-to-day commands (check, fmt, lock, trace, compare, validate).",
        content: include_str!("../../guide/02-quickstart.md"),
    },
    DocPage {
        slug: "language",
        aliases: &[
            "3",
            "03",
            "syntax",
            "units",
            "artifacts",
            "json",
            "schemas",
            "reference",
        ],
        path: "guide/03-language.md",
        title: "The .plumb Language Reference",
        summary: "Syntax, built-in units, JSON data formats, roles, observables, theories, predictions, rules, checks, and audits.",
        content: include_str!("../../guide/03-language.md"),
    },
    DocPage {
        slug: "biases",
        aliases: &["4", "04", "errors", "systematics", "selection", "nuisance"],
        path: "guide/04-biases-and-errors.md",
        title: "Uncertainties, Biases & Selection",
        summary: "Statistical covariance vs deterministic bounded systematics, shared bias pooling vs exact cancellation, includes rules, and covariate masks vs truncation.",
        content: include_str!("../../guide/04-biases-and-errors.md"),
    },
    DocPage {
        slug: "ladders",
        aliases: &[
            "5",
            "05",
            "composition",
            "stacking",
            "cycles",
            "mus",
            "consistency",
            "lineage",
        ],
        path: "guide/05-composition-and-ladders.md",
        title: "Stacking Modules, Lineage & Indirect Contradictions",
        summary: "Module composition, prediction inheritance, rule chains, data lineage, conditioning, and minimal conflict cores.",
        content: include_str!("../../guide/05-composition-and-ladders.md"),
    },
    DocPage {
        slug: "verdicts",
        aliases: &[
            "6",
            "06",
            "receipts",
            "cli",
            "expect",
            "refusals",
            "exit-codes",
            "parity",
            "mcmc",
        ],
        path: "guide/06-verdicts-and-receipts.md",
        title: "Verdicts, Receipts & CLI Reference",
        summary: "Every Disposition and RefusalReason, expect syntax, receipt.json structure, plumb parity for MCMC/fitters, CLI commands, and exit codes.",
        content: include_str!("../../guide/06-verdicts-and-receipts.md"),
    },
    DocPage {
        slug: "checkers",
        aliases: &[
            "7",
            "07",
            "methods",
            "diagnostics",
            "troubleshooting",
            "codes",
            "lean",
        ],
        path: "guide/07-checkers-and-diagnostics.md",
        title: "Built-In Checkers & Diagnostics",
        summary: "All claim and compare verification methods, Lean 4 proofs (`by lean`), and troubleshooting table for P0xxx diagnostic codes.",
        content: include_str!("../../guide/07-checkers-and-diagnostics.md"),
    },
    DocPage {
        slug: "std",
        aliases: &["8", "08", "stdlib", "standard-library", "hubble", "ladder"],
        path: "guide/08-std-reference.md",
        title: "Standard Library (std/) Reference",
        summary: "Standard-library modules, including the astronomical and cosmological distance ladder.",
        content: include_str!("../../guide/08-std-reference.md"),
    },
];

pub fn topic_summaries() -> Vec<DocTopicSummary> {
    DOC_PAGES
        .iter()
        .map(|p| DocTopicSummary {
            slug: p.slug,
            aliases: p.aliases,
            path: p.path,
            title: p.title,
            summary: p.summary,
        })
        .collect()
}

pub fn find_page(query: &str) -> Option<&'static DocPage> {
    let norm = query.trim().to_ascii_lowercase();
    let stripped = norm
        .strip_prefix("guide/")
        .unwrap_or(&norm)
        .strip_suffix(".md")
        .unwrap_or(norm.strip_prefix("guide/").unwrap_or(&norm));
    DOC_PAGES.iter().find(|p| {
        let file_stem = p
            .path
            .strip_prefix("guide/")
            .unwrap_or(p.path)
            .strip_suffix(".md")
            .unwrap_or(p.path);
        p.slug == stripped || file_stem == stripped || p.aliases.contains(&stripped)
    })
}

pub fn render_index() -> String {
    let mut out = String::new();
    out.push_str("Plumb User Guide (built-in offline documentation)\n\n");
    out.push_str("Topics:\n");
    for page in DOC_PAGES {
        out.push_str(&format!(
            "  {:<15} {} — {}\n",
            page.slug, page.title, page.summary
        ));
    }
    out.push_str("\nUsage:\n");
    out.push_str(
        "  plumb doc <topic>          Read a specific topic (e.g. `plumb doc language`)\n",
    );
    out.push_str(
        "  plumb doc std.<module>     Print any built-in std module source verbatim (e.g. `plumb doc std.astronomy.ladder.cepheids`)\n",
    );
    out.push_str(
        "  plumb doc --all            Export the entire user guide as one Markdown stream\n",
    );
    out.push_str(
        "  plumb doc --llms           Print the concise AI-agent index & cheatsheet (llms.txt)\n",
    );
    out.push_str("  plumb doc --search <term>  Search all guide pages\n");
    out.push_str("  plumb doc --json           Export structured JSON for tools and agents\n");
    out
}

pub fn render_all() -> String {
    let mut out = String::new();
    for (idx, page) in DOC_PAGES.iter().enumerate() {
        if idx > 0 {
            out.push_str("\n---\n\n");
        }
        out.push_str(page.content);
        if !page.content.ends_with('\n') {
            out.push('\n');
        }
    }
    out
}

pub fn search_docs(query: &str) -> Vec<DocSearchHit> {
    let needle = query.trim().to_ascii_lowercase();
    if needle.is_empty() {
        return Vec::new();
    }
    let mut hits = Vec::new();
    for page in DOC_PAGES {
        let mut current_heading = page.title.to_string();
        for (idx, line) in page.content.lines().enumerate() {
            let trimmed = line.trim();
            if let Some(h) = trimmed.strip_prefix('#') {
                let heading = h.trim_start_matches('#').trim();
                if !heading.is_empty() {
                    current_heading = heading.to_string();
                }
            }
            if trimmed.to_ascii_lowercase().contains(&needle) {
                hits.push(DocSearchHit {
                    slug: page.slug,
                    title: page.title,
                    heading: current_heading.clone(),
                    line: idx + 1,
                    snippet: trimmed.to_string(),
                });
            }
        }
    }
    hits
}

pub fn render_search(query: &str, hits: &[DocSearchHit]) -> String {
    if hits.is_empty() {
        return format!(
            "No matches for `{query}` in the Plumb guide.\nRun `plumb doc` to list topics or `plumb doc --all` to read everything.\n"
        );
    }
    let mut out = format!("{} match(es) for `{query}`:\n\n", hits.len());
    for hit in hits {
        out.push_str(&format!(
            "[{}] {} (line {})\n  {}\n",
            hit.slug, hit.heading, hit.line, hit.snippet
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runner::run_check_with_std;
    use crate::syntax::diag::Severity;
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
                let report = run_check_with_std(&entry, None, None)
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
