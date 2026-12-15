use crate::loader::embedded_std;
pub use crate::loader::suggestion;
use plumb_stdlib::EMBEDDED_STD;
use plumb_syntax::ast::{ItemKind, ScopeEntry};
use plumb_syntax::ir::{Dim, DimRatVec, ObservableShape};
use plumb_syntax::parser::{coordinates_text, expr_text, parse, type_text};
use plumb_syntax::resolve::std_units;
use plumb_syntax::span::SourceFile;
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

// Familiar headings for discovery only. Every other dimension prints in full.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Dimension {
    Dimensionless,
    Length,
    Time,
    Mass,
    Energy,
    Frequency,
    Magnitude,
    Temperature,
    Angle,
    Current,
    Charge,
    Amount,
    Force,
    Power,
    Pressure,
    Area,
    SpectralFluxDensity,
    ElectricPotential,
    Resistance,
    MagneticFluxDensity,
    #[serde(untagged)]
    Compound(String),
}

impl Dimension {
    pub(crate) fn of(dim: DimRatVec) -> Self {
        match dim {
            DimRatVec::ZERO => Self::Dimensionless,
            DimRatVec::LENGTH => Self::Length,
            DimRatVec::TIME => Self::Time,
            DimRatVec::MASS => Self::Mass,
            DimRatVec::ENERGY => Self::Energy,
            DimRatVec::FREQUENCY => Self::Frequency,
            DimRatVec::MAGNITUDE => Self::Magnitude,
            DimRatVec::TEMPERATURE => Self::Temperature,
            DimRatVec::ANGLE => Self::Angle,
            DimRatVec::CURRENT => Self::Current,
            DimRatVec::CHARGE => Self::Charge,
            DimRatVec::AMOUNT => Self::Amount,
            DimRatVec::FORCE => Self::Force,
            DimRatVec::POWER => Self::Power,
            DimRatVec::PRESSURE => Self::Pressure,
            DimRatVec::AREA => Self::Area,
            DimRatVec::SPECTRAL_FLUX_DENSITY => Self::SpectralFluxDensity,
            DimRatVec::ELECTRIC_POTENTIAL => Self::ElectricPotential,
            DimRatVec::RESISTANCE => Self::Resistance,
            DimRatVec::MAGNETIC_FLUX_DENSITY => Self::MagneticFluxDensity,
            _ => Self::Compound(plumb_syntax::elab::dim_text(&Dim::from_vec(dim))),
        }
    }

    pub(crate) fn label(&self) -> String {
        match self {
            Self::Compound(text) => text.clone(),
            _ => format!("{self:?}"),
        }
    }
}

#[derive(Debug, Serialize)]
pub struct UnitEntry {
    pub symbol: String,
    pub name: String,
    pub base: bool,
    /// The std.core scale expression; `None` for a base unit and for `1`.
    pub scale: Option<String>,
    /// The authority std.core cites for the scale; `None` only for `1`.
    pub authority: Option<String>,
}

pub fn list_units(filter: &str) -> BTreeMap<Dimension, Vec<UnitEntry>> {
    let mut declared: Vec<_> = std_units().into_values().collect();
    declared.sort_by_key(|unit| unit.span);
    let mut units = BTreeMap::<_, Vec<_>>::new();
    let unity = UnitEntry {
        symbol: "1".into(),
        name: "dimensionless unity".into(),
        base: false,
        scale: None,
        authority: None,
    };
    let entries = declared.into_iter().map(|unit| {
        let entry = UnitEntry {
            symbol: unit.symbol,
            name: unit.name,
            base: unit.scale.is_none(),
            scale: unit.scale.as_ref().map(|expr| expr_text(expr, 0)),
            authority: Some(unit.authority),
        };
        (Dimension::of(unit.dimension), entry)
    });
    for (dimension, entry) in std::iter::once((Dimension::Dimensionless, unity)).chain(entries) {
        let fields = [
            entry.symbol.as_str(),
            entry.name.as_str(),
            &dimension.label(),
            if entry.base { "base unit" } else { "" },
            entry.scale.as_deref().unwrap_or_default(),
            entry.authority.as_deref().unwrap_or_default(),
        ];
        if contains_filter(filter, &fields) {
            units.entry(dimension).or_default().push(entry);
        }
    }
    units
}

#[derive(Debug, Serialize)]
pub struct StdRoleEntry {
    pub role: String,
    #[serde(skip_serializing_if = "String::is_empty")]
    pub coordinates: String,
    pub unit: String,
    pub module: &'static str,
}

pub fn render_units(units: &BTreeMap<Dimension, Vec<UnitEntry>>) -> String {
    let mut out = String::new();
    for (dimension, entries) in units {
        out.push_str(&format!("{}\n", dimension.label()));
        for entry in entries {
            let scale = match &entry.scale {
                Some(scale) => format!("= {scale}"),
                None if entry.base => "base unit".into(),
                None => String::new(),
            };
            let line = format!("  {:<8} {:<26} {scale}", entry.symbol, entry.name);
            out.push_str(line.trim_end());
            out.push('\n');
            if let Some(authority) = &entry.authority {
                out.push_str(&format!("  {:<8} {authority}\n", ""));
            }
        }
    }
    out
}

pub fn is_units_topic(query: &str) -> bool {
    query.trim().eq_ignore_ascii_case("units")
}

pub fn render_units_doc() -> String {
    format!(
        "Units declared in std.core\n\n\
         Every unit symbol has one exact scale, a rational times a power of pi, and the\n\
         authority it follows. Base units have scale 1. Run `plumb doc std.core` for the\n\
         declarations and `plumb doc language` for unit syntax, including printed column\n\
         scales such as `Table[Dimensionless, 1e-8 erg/cm^2/s]`.\n\n{}",
        render_units(&list_units(""))
    )
}

pub fn list_std_roles() -> Vec<StdRoleEntry> {
    let mut roles = Vec::new();
    for &(module, path, content) in EMBEDDED_STD {
        for item in parse(&SourceFile::new(path, content)).module.items {
            if let ItemKind::Role {
                name,
                coordinates,
                ty,
                ..
            } = item.kind
            {
                roles.push(StdRoleEntry {
                    role: name.dotted(),
                    coordinates: coordinates_text(&coordinates),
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
    let (resolved, diagnostics) = plumb_syntax::resolve::resolve_program(
        &[parse(&synthetic).module],
        &library,
        &BTreeSet::new(),
    );
    if let Some(error) = diagnostics
        .iter()
        .find(|d| d.severity == plumb_syntax::diag::Severity::Error)
    {
        return Err(super::RunnerError::Validation(error.message.clone()));
    }
    let sources: Vec<_> = embedded.modules.values().cloned().collect();
    let (program, _) = plumb_check::elaborate(resolved, &sources, &embedded.store);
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
            ScopeEntry::Open {
                name, phenomenon, ..
            } => {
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

pub const LLMS_TXT: &str = include_str!("../../../../llms.txt");
pub const AGENT_SKILL: &str = include_str!("../../../../skills/plumb/SKILL.md");
pub const STUDY_SKILL: &str = include_str!("../../../../skills/plumb-study/SKILL.md");
pub const SUMMARY_MD: &str = include_str!("../../../../guide/SUMMARY.md");

pub const DOC_PAGES: &[DocPage] = &[
    DocPage {
        slug: "mental-model",
        aliases: &["1", "01", "overview", "intro", "principles"],
        path: "guide/01-mental-model.md",
        title: "What Plumb Checks",
        summary: "What a comparison establishes, separating random noise from worst-case bounds, shared inputs, joint agreement, and where inputs live.",
        content: include_str!("../../../../guide/01-mental-model.md"),
    },
    DocPage {
        slug: "quickstart",
        aliases: &["2", "02", "start", "tutorial", "workflow"],
        path: "guide/02-quickstart.md",
        title: "Quickstart & Everyday Workflow",
        summary: "First runnable .plumb file and day-to-day commands (check, fmt, lock, trace, compare, validate).",
        content: include_str!("../../../../guide/02-quickstart.md"),
    },
    DocPage {
        slug: "language",
        aliases: &[
            "3",
            "03",
            "syntax",
            "artifacts",
            "json",
            "schemas",
            "reference",
        ],
        path: "guide/03-language.md",
        title: "The .plumb Language Reference",
        summary: "Syntax, built-in units, JSON data formats, roles, observables, theories, predictions, rules, checks, and audits.",
        content: include_str!("../../../../guide/03-language.md"),
    },
    DocPage {
        slug: "biases",
        aliases: &["4", "04", "errors", "systematics", "selection", "nuisance"],
        path: "guide/04-biases-and-errors.md",
        title: "Uncertainties, Biases & Selection",
        summary: "Statistical covariance vs deterministic bounded systematics, shared bias pooling vs exact cancellation, includes rules, and covariate masks vs truncation.",
        content: include_str!("../../../../guide/04-biases-and-errors.md"),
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
        content: include_str!("../../../../guide/05-composition-and-ladders.md"),
    },
    DocPage {
        slug: "verdicts",
        aliases: &[
            "6",
            "06",
            "receipts",
            "compare",
            "diff",
            "replay",
            "cli",
            "expect",
            "refusals",
            "exit-codes",
            "parity",
            "mcmc",
            "goals",
            "discover",
            "coverage",
            "forecast",
            "axioms",
            "serve",
        ],
        path: "guide/06-verdicts-and-receipts.md",
        title: "Verdicts, Receipts & CLI Reference",
        summary: "Verdicts and refusal reasons, expect syntax, receipt.json structure, plumb compare, diff and replay, observation discovery, coverage, forecasts, open goals (plumb goals), assumption groups (plumb axioms), plumb parity for MCMC/fitters, plumb serve for agents, CLI commands, and exit codes.",
        content: include_str!("../../../../guide/06-verdicts-and-receipts.md"),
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
            "ode",
            "ode_residual",
            "surrogate",
            "ode_enclosure",
        ],
        path: "guide/07-checkers-and-diagnostics.md",
        title: "Built-In Checkers & Diagnostics",
        summary: "All claim and compare verification methods, certified ODE surrogates (`ode_residual`, `ode_enclosure`), Lean 4 proofs (`by lean`), and troubleshooting table for P0xxx diagnostic codes.",
        content: include_str!("../../../../guide/07-checkers-and-diagnostics.md"),
    },
    DocPage {
        slug: "std",
        aliases: &["8", "08", "stdlib", "standard-library", "hubble", "ladder"],
        path: "guide/08-std-reference.md",
        title: "Standard Library (std/) Reference",
        summary: "Standard-library modules, including the astronomical and cosmological distance ladder.",
        content: include_str!("../../../../guide/08-std-reference.md"),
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
        "  plumb doc units            List every unit with its std.core scale and authority\n",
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
    out.push_str("  plumb doc --skill          Print the general Plumb agent skill (SKILL.md)\n");
    out.push_str("  plumb doc --skill study    Print the skill for a locked study (SKILL.md)\n");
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
