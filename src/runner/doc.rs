use crate::domain::units::{Dimension, KNOWN_UNITS};
use crate::loader::embedded_std;
pub use crate::loader::suggestion;
use crate::stdlib::EMBEDDED_STD;
use crate::syntax::ast::{ItemKind, ScopeEntry};
use crate::syntax::ir::ObservableShape;
use crate::syntax::parser::{parse, type_text};
use crate::syntax::span::SourceFile;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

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

#[derive(Debug, Serialize)]
pub struct UnitEntry {
    pub symbol: &'static str,
    pub description: &'static str,
}

pub fn list_units(filter: &str) -> BTreeMap<Dimension, Vec<UnitEntry>> {
    let mut units = BTreeMap::<_, Vec<_>>::new();
    for unit in KNOWN_UNITS {
        let dimension = format!("{:?}", unit.dimension).to_lowercase();
        if contains_filter(filter, &[unit.symbol, unit.description, &dimension]) {
            units.entry(unit.dimension).or_default().push(UnitEntry {
                symbol: unit.symbol,
                description: unit.description,
            });
        }
    }
    units
}

#[derive(Debug, Serialize)]
pub struct StdRoleEntry {
    pub role: String,
    pub unit: String,
    pub module: &'static str,
}

pub fn list_std_roles() -> Vec<StdRoleEntry> {
    let mut roles = Vec::new();
    for &(module, path, content) in EMBEDDED_STD {
        for item in parse(&SourceFile::new(path, content)).module.items {
            if let ItemKind::Role { name, ty, .. } = item.kind {
                roles.push(StdRoleEntry {
                    role: name.dotted(),
                    unit: type_text(&ty),
                    module,
                });
            }
        }
    }
    roles.sort_by(|a, b| a.role.cmp(&b.role).then(a.module.cmp(b.module)));
    roles
}

pub fn contains_filter(filter: &str, fields: &[&str]) -> bool {
    fields
        .iter()
        .any(|field| field.to_lowercase().contains(filter))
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
                        ScopeEntry::Policy(_) | ScopeEntry::Note { .. } => {}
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

impl StdScopeEntry {
    pub fn short_name(&self) -> &str {
        self.scope.rsplit('.').next().unwrap_or(&self.scope)
    }

    pub fn qualified_name(&self) -> String {
        format!("{}.{}", self.module, self.short_name())
    }
}

pub fn discovery_suggestion<'a>(
    query: &str,
    candidates: impl IntoIterator<Item = &'a str>,
) -> String {
    let candidates: Vec<_> = candidates.into_iter().collect();
    let query_lower = query.to_lowercase();
    if !query_lower.is_empty()
        && !candidates
            .iter()
            .any(|name| name.to_lowercase().contains(&query_lower))
    {
        // Module descriptions include search terms that do not appear in module names.
        let names = DOC_PAGES
            .iter()
            .filter(|page| page.slug == "std")
            .flat_map(|page| page.content.lines())
            .filter_map(|line| line.strip_prefix("| `")?.split_once("` |"))
            .filter(|(name, description)| {
                candidates.contains(name) && description.to_lowercase().contains(&query_lower)
            })
            .map(|(name, _)| format!("`{name}`"))
            .take(3)
            .collect::<Vec<_>>();
        if !names.is_empty() {
            return format!("\nhelp: did you mean {}?", names.join(" or "));
        }
    }
    suggestion(query, candidates)
}

#[derive(Debug, Serialize)]
pub struct ScopeCheck {
    pub name: String,
    pub observations: Vec<String>,
    pub accept: Vec<String>,
    pub after: Vec<String>,
}

#[derive(Debug, Serialize)]
pub struct ScopeOpen {
    pub name: String,
    pub phenomenon: String,
}

#[derive(Debug, Serialize)]
pub struct StdScopeDoc {
    pub scope: String,
    pub module: &'static str,
    pub path: &'static str,
    pub checks: Vec<ScopeCheck>,
    pub open: Vec<ScopeOpen>,
    pub required_roles: BTreeSet<String>,
}

pub fn show_std_scope(entry: &StdScopeEntry) -> Result<StdScopeDoc, super::RunnerError> {
    let embedded = embedded_std()?;
    let mut parses = embedded.parses.clone();
    let library = embedded
        .modules
        .iter()
        .map(|(name, source)| (name.clone(), parses.get(source).module.clone()))
        .collect();
    let synthetic = SourceFile::new("scope discovery", format!("import {}\n", entry.module));
    let (resolved, diagnostics) = crate::syntax::resolve::resolve_program(
        &[parse(&synthetic).module],
        &library,
        &BTreeSet::new(),
    );
    if let Some(error) = diagnostics
        .iter()
        .find(|d| d.severity == crate::syntax::diag::Severity::Error)
    {
        return Err(super::RunnerError::Validation(error.message.clone()));
    }
    let sources: Vec<_> = embedded.modules.values().cloned().collect();
    let (program, _) = crate::syntax::elab::elaborate(resolved, &sources, &embedded.store);
    let resolved = &program.resolved;
    let scope = resolved.scopes.get(&entry.scope).ok_or_else(|| {
        super::RunnerError::Validation(format!("could not resolve scope `{}`", entry.scope))
    })?;
    let written_name = |name: &str| {
        resolved
            .symbol_origins
            .get(name)
            .map_or_else(|| name.to_owned(), |(_, name)| name.clone())
    };
    let mut result = StdScopeDoc {
        scope: entry.scope.clone(),
        module: entry.module,
        path: entry.path,
        checks: Vec::new(),
        open: Vec::new(),
        required_roles: BTreeSet::new(),
    };
    for item in &scope.entries {
        let (name, observations, accept, after) = match &item.node {
            ScopeEntry::AuditBlock {
                name,
                observed,
                accept,
                after,
                ..
            } => (
                name.text.clone(),
                Some(observed.as_slice()),
                accept.as_slice(),
                after,
            ),
            ScopeEntry::Obligation { target, after } => {
                let name = target.dotted();
                let observed = resolved
                    .compares
                    .get(&name)
                    .map(|compare| compare.observed.as_slice());
                (written_name(&name), observed, &[][..], after)
            }
            ScopeEntry::Open { name, phenomenon } => {
                result.open.push(ScopeOpen {
                    name: name.dotted(),
                    phenomenon: phenomenon.value.clone(),
                });
                continue;
            }
            ScopeEntry::Policy(_) | ScopeEntry::Note { .. } => continue,
        };
        let observations: Vec<_> = observations
            .into_iter()
            .flatten()
            .map(|path| path.dotted())
            .collect();
        for observation in &observations {
            match program.observable_shapes.get(observation) {
                Some(ObservableShape::Scalar { role, .. }) => {
                    result.required_roles.insert(written_name(role));
                }
                Some(ObservableShape::Vector { axes, .. }) => {
                    result.required_roles.extend(
                        program
                            .axes_roles
                            .get(axes)
                            .into_iter()
                            .flatten()
                            .flatten()
                            .map(|role| written_name(role)),
                    );
                }
                None => {}
            }
        }
        result.checks.push(ScopeCheck {
            name,
            observations: observations.iter().map(|name| written_name(name)).collect(),
            accept: accept
                .iter()
                .filter_map(|expr| {
                    let file = sources.iter().find(|file| file.id == expr.span.file)?;
                    Some(file.slice(expr.span).to_owned())
                })
                .collect(),
            after: after
                .iter()
                .map(|path| written_name(&path.dotted()))
                .collect(),
        });
    }
    Ok(result)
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
