//! An inspection is a projection of elaborated programs. A named experiment adds
//! its own scope blocks to the graph, sharing the underlying declarations.
mod model;
mod obligations;
mod quantities;
mod theories;

use super::{ParsedProgram, Prepared, audit::Audit};
pub use model::*;
use plumb_domain::{ArtifactStore, Disposition};
use plumb_evaluate::graph::{self, Lexical, Target};
use plumb_syntax::ast::{self, Expr, ExprKind, NameUse, Path, Prop, Type, TypeArg};
use plumb_syntax::diag::Diagnostic;
use plumb_syntax::ir::{ElaboratedProgram, ResolvedProgram, ResolvedTheory, symbol_id};
use plumb_syntax::parser::{expr_text, type_text};
use plumb_syntax::resolve::ENTRY;
use plumb_syntax::span::{FileId, SourceFile, Span};
pub use quantities::coordinate_roles;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Default)]
pub struct Index {
    nodes: BTreeMap<Id, Node>,
    edges: BTreeSet<Edge>,
    theories: BTreeMap<Id, Theory>,
    bindings: BTreeMap<String, BTreeSet<Id>>,
    missing_backend_evidence: Vec<BackendRequirement>,
}

/// A structurally elaborated program is never exposed as a checkable Prepared
/// when its external solver bindings have no evidence.
pub struct Snapshot<'a> {
    parsed: &'a ParsedProgram,
    prepared: Prepared,
    store: &'a dyn ArtifactStore,
    audit: Option<&'a Audit<'a>>,
    gaps: Vec<Diagnostic>,
}

impl<'a> Snapshot<'a> {
    pub fn prepare(
        parsed: &'a ParsedProgram,
        store: &'a dyn ArtifactStore,
        audit: Option<&'a Audit<'a>>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut gaps = Vec::new();
        let prepared =
            parsed.elaborate_program(store, audit, None, audit.is_some(), Some(&mut gaps))?;
        if super::has_errors(&prepared.diagnostics) {
            return Err(prepared.diagnostics);
        }
        Ok(Self {
            parsed,
            prepared,
            store,
            audit,
            gaps,
        })
    }

    pub fn prepared(&self) -> &Prepared {
        &self.prepared
    }
}

struct Build<'a> {
    index: &'a mut Index,
    prepared: &'a Prepared,
    program: &'a ElaboratedProgram,
    p: &'a ResolvedProgram,
    sources: BTreeMap<FileId, &'a SourceFile>,
    source_modules: BTreeMap<FileId, &'a str>,
    templates: BTreeMap<(Option<&'a str>, Span), Id>,
    rebound: BTreeMap<Id, &'a ResolvedTheory>,
    active_scopes: BTreeSet<&'a str>,
    store: &'a dyn ArtifactStore,
    lake_sources: &'a [&'a str],
    case: Option<&'a str>,
}

impl Index {
    pub fn add(&mut self, snapshot: Snapshot<'_>, case: Option<&str>, lake_sources: &[&str]) {
        let Snapshot {
            parsed,
            prepared,
            store,
            audit,
            gaps,
        } = snapshot;
        // Instance-specific helper edges from another case are already resolved.
        let mut previous = std::mem::take(&mut self.edges);
        let mut build = Build {
            index: self,
            prepared: &prepared,
            program: &prepared.program,
            p: &prepared.program.resolved,
            sources: parsed.all_sources.iter().map(|s| (s.id, s)).collect(),
            source_modules: parsed
                .library_modules
                .iter()
                .filter_map(|(name, m)| {
                    let span = m
                        .items
                        .first()
                        .map(|i| i.span)
                        .or_else(|| m.imports.first().map(|i| i.span))?;
                    Some((span.file, name.as_str()))
                })
                .collect(),
            templates: BTreeMap::new(),
            rebound: BTreeMap::new(),
            active_scopes: prepared
                .program
                .resolved
                .active_scopes()
                .map(|s| s.name.as_str())
                .collect(),
            store,
            lake_sources,
            case,
        };
        build.modules(parsed);
        build.templates();
        build.quantities();
        build.theories();
        build.obligations(parsed, audit, gaps.is_empty());
        build.rebind_helpers();
        build.index.edges.append(&mut previous);
        for gap in gaps {
            let location = build.location(gap.primary.span);
            build
                .index
                .missing_backend_evidence
                .push(BackendRequirement {
                    case: case.map(str::to_owned),
                    message: gap.message,
                    location,
                });
        }
    }

    fn select(&self, name: &str, theory: bool) -> Result<Id, String> {
        let kind = if theory { "theory" } else { "symbol" };
        let eligible = |id: &Id| !theory || self.theories.contains_key(id);
        if let Some((id, _)) = self.nodes.get_key_value(name)
            && eligible(id)
        {
            return Ok(id.clone());
        }
        let mut ids = self
            .bindings
            .get(name)
            .into_iter()
            .flatten()
            .filter(|id| eligible(id))
            .collect::<BTreeSet<_>>();
        if ids.is_empty() {
            ids.extend(
                self.nodes
                    .values()
                    .filter(|n| eligible(&n.id) && (n.aliases.contains(name) || n.name == name))
                    .map(|n| &n.id),
            );
        }
        match ids.len() {
            0 => Err(format!(
                "unknown {kind} `{name}`. Run `plumb expand` on this file to list resolved names."
            )),
            1 => Ok(ids.pop_first().unwrap().clone()),
            _ => Err(format!(
                "ambiguous {kind} `{name}`. Choose one of {}.",
                ids.into_iter().cloned().collect::<Vec<_>>().join(", ")
            )),
        }
    }

    pub fn expand(mut self, entry: String, theory: Option<&str>) -> Result<Inspection, String> {
        if let Some(name) = theory {
            let selected = self.select(name, true)?;
            self.theories.retain(|id, _| *id == selected);
        }
        self.retain_visible(None);
        self.premises();
        Ok(self.finish(entry, None))
    }

    fn retain_visible(&mut self, root: Option<&str>) {
        // Implicit prelude symbols stay queryable without obscuring a small experiment.
        let mut keep: BTreeSet<_> = self
            .nodes
            .values()
            .filter(|n| {
                !n.id.starts_with("std.core::")
                    && !matches!(n.detail, Detail::Unit { .. } | Detail::Benchmark)
            })
            .map(|n| n.id.clone())
            .collect();
        let mut todo: Vec<_> = keep.iter().cloned().collect();
        let mut edges = BTreeMap::<_, Vec<_>>::new();
        for edge in &self.edges {
            if edge.kind != Relation::Contains {
                edges.entry(&edge.from).or_default().push(&edge.to);
            }
        }
        while let Some(node) = todo.pop() {
            for &dep in edges.get(&node).into_iter().flatten() {
                if keep.insert(dep.clone()) {
                    todo.push(dep.clone());
                }
            }
        }
        self.nodes
            .retain(|id, _| keep.contains(id) || root == Some(id));
    }

    fn premises(&mut self) {
        let mut edges = BTreeMap::<_, Vec<_>>::new();
        for edge in &self.edges {
            if edge.dependency && edge.kind != Relation::Discharge {
                edges.entry(&edge.from).or_default().push(&edge.to);
            }
        }
        for theory in self.theories.values_mut() {
            let mut todo = vec![&theory.id];
            todo.extend(
                theory
                    .parameters
                    .iter()
                    .chain(&theory.definitions)
                    .chain(&theory.predictions)
                    .map(|m| &m.node),
            );
            let mut seen = BTreeSet::new();
            while let Some(id) = todo.pop() {
                if !seen.insert(id) {
                    continue;
                }
                if self
                    .nodes
                    .get(id)
                    .is_some_and(|n| matches!(n.detail, Detail::Assumption { .. }))
                {
                    theory.premises.insert(id.clone());
                }
                todo.extend(edges.get(id).into_iter().flatten().copied());
            }
        }
    }

    pub fn impact(mut self, entry: String, name: &str) -> Result<Inspection, String> {
        let symbol = self.select(name, false)?;
        self.retain_visible(Some(&symbol));
        let whole_theory = self.theories.contains_key(&symbol);
        let mut reverse = BTreeMap::<_, Vec<_>>::new();
        for edge in &self.edges {
            if edge.dependency
                || edge.kind.declaration_link()
                || (whole_theory && edge.kind == Relation::Extends)
            {
                reverse.entry(&edge.to).or_default().push(edge);
            }
        }
        let mut seen = BTreeSet::from([symbol.clone()]);
        let mut queue = VecDeque::from([(symbol.clone(), 0)]);
        let mut impact = Impact {
            symbol: symbol.clone(),
            possible: Vec::new(),
            obligations: Vec::new(),
            currently_evaluated: Vec::new(),
            change_evaluated: false,
        };
        while let Some((via, distance)) = queue.pop_front() {
            for edge in reverse.get(&via).into_iter().flatten() {
                // A copy rebinds its reads. A proof targets the stated proposition
                // without assuming it. Only a direct declaration edit crosses these links.
                if edge.kind.declaration_link() && via != symbol {
                    continue;
                }
                let id = &edge.from;
                let Some(node) = self.nodes.get(id) else {
                    continue;
                };
                if !seen.insert(id.clone()) {
                    continue;
                }
                impact.possible.push(Dependent {
                    id: id.clone(),
                    distance: distance + 1,
                    via: via.clone(),
                });
                if node.detail.is_obligation() {
                    impact.obligations.push(id.clone());
                    if node
                        .finding
                        .as_ref()
                        .is_some_and(|f| matches!(f.disposition, Disposition::Evaluated { .. }))
                    {
                        impact.currently_evaluated.push(id.clone());
                    }
                }
                queue.push_back((id.clone(), distance + 1));
            }
        }
        self.theories.clear();
        self.nodes.retain(|id, _| seen.contains(id));
        Ok(self.finish(entry, Some(impact)))
    }

    fn finish(self, entry: String, impact: Option<Impact>) -> Inspection {
        let edges = self
            .edges
            .into_iter()
            .filter(|e| self.nodes.contains_key(&e.from) && self.nodes.contains_key(&e.to))
            .collect();
        Inspection {
            entry,
            missing_backend_evidence: self.missing_backend_evidence,
            theories: self.theories.into_values().collect(),
            graph: Graph {
                nodes: self.nodes.into_values().collect(),
                edges,
            },
            impact,
        }
    }
}

fn text(e: &Expr) -> String {
    expr_text(e, 0)
}

fn unit_id(symbol: &str) -> Id {
    format!("unit:{symbol}")
}

impl<'a> Build<'a> {
    fn case_for(&self, key: &str) -> Option<&'a str> {
        let (scope, _) = key.rsplit_once("::")?;
        self.case.filter(|_| self.active_scopes.contains(scope))
    }

    fn id(&self, name: &str) -> Id {
        if let Some(tag) = name.strip_prefix("benchmark.")
            && !self.p.symbol_origins.contains_key(name)
        {
            return format!("benchmark:{tag}");
        }
        if !self.p.artifacts.contains_key(name)
            && let Some(plumb_syntax::ir::LoadedArtifact::Axes(axis, _)) =
                self.program.artifacts.get(name)
            && self.p.fit_target(&axis.id).is_some()
        {
            return format!("{}/axes", self.id(&axis.id));
        }
        if let Some((fit, _, Some(label))) = self.p.fit_target(name) {
            return format!("{}/output/{label}", self.id(fit));
        }
        if let Some((scope, block)) = name.rsplit_once("::")
            && self.p.scopes.contains_key(scope)
        {
            let id = format!("{}/block/{block}", self.id(scope));
            return match self.case_for(name) {
                Some(case) => format!("{id}/case/{case}"),
                None => id,
            };
        }
        let (module, original) = symbol_id(self.p, name);
        format!("{module}::{original}")
    }

    fn member(&self, theory: &str, name: &str) -> Id {
        format!("{}/member/{name}", self.id(theory))
    }

    fn ids(&self, paths: &[Path]) -> Vec<Id> {
        paths.iter().map(|path| self.id(&path.dotted())).collect()
    }

    fn location(&self, span: Span) -> Option<Location> {
        let source = self.sources.get(&span.file)?;
        if span.end as usize > source.text.len() || span.start > span.end {
            return None;
        }
        let (line, column) = source.line_col(span.start);
        let (end_line, end_column) = source.line_col(span.end);
        Some(Location {
            file: source.name.clone(),
            start_byte: span.start,
            end_byte: span.end,
            line,
            column,
            end_line,
            end_column,
        })
    }

    fn source(&self, span: Span) -> Option<String> {
        let source = self.sources.get(&span.file)?.slice(span);
        (!source.is_empty()).then(|| source.to_owned())
    }

    fn node(
        &mut self,
        id: &str,
        name: &str,
        span: Option<Span>,
        detail: Detail,
        quantity: Option<Quantity>,
    ) {
        let location = span.and_then(|s| self.location(s));
        let case = match detail {
            Detail::Audit { .. } => self.case,
            _ => self.case_for(name),
        }
        .map(str::to_owned);
        let n = self
            .index
            .nodes
            .entry(id.to_owned())
            .or_insert_with(|| Node {
                id: id.to_owned(),
                name: name.to_owned(),
                case,
                aliases: BTreeSet::new(),
                location,
                detail,
                quantity,
                finding: None,
                factor: None,
            });
        if n.name != name {
            n.aliases.insert(name.to_owned());
        }
    }

    fn bind(&mut self, id: &str, name: &str) {
        self.index
            .bindings
            .entry(name.to_owned())
            .or_default()
            .insert(id.to_owned());
        if let Some(node) = self.index.nodes.get_mut(id)
            && name != node.name
        {
            node.aliases.insert(name.to_owned());
        }
    }

    fn declare(&mut self, key: &str, span: Span, detail: Detail, quantity: Option<Quantity>) -> Id {
        let id = self.id(key);
        let (module, original) = symbol_id(self.p, key);
        self.node(&id, &original, Some(span), detail, quantity);
        self.bind(&id, key);
        if module != ENTRY {
            self.bind(&id, &format!("{module}.{original}"));
        }
        let origin = if module == ENTRY {
            self.entry_module()
        } else {
            &module
        };
        self.edge(
            &format!("module:{origin}"),
            &id,
            Relation::Contains,
            Some(span),
        );
        id
    }

    fn entry_module(&self) -> &str {
        self.sources
            .get(&FileId(0))
            .and_then(|f| f.module())
            .unwrap_or(ENTRY)
    }

    fn edge(&mut self, from: &str, to: &str, kind: Relation, span: Option<Span>) {
        let location = span.and_then(|s| self.location(s));
        self.index.edges.insert(Edge {
            from: from.to_owned(),
            to: to.to_owned(),
            kind,
            location,
            dependency: kind.dependency(),
        });
    }

    fn path(&mut self, from: &str, path: &Path, kind: Relation) -> Id {
        let to = self.id(&path.dotted());
        if self.p.assumptions.contains_key(&path.dotted())
            && let Some(bundle) = self.p.bundle_sites.get(&path.span)
        {
            let link = if kind.dependency() {
                Relation::Includes
            } else {
                kind
            };
            self.edge(from, &self.id(bundle), link, Some(path.span));
        }
        self.edge(from, &to, kind, Some(path.span));
        to
    }

    fn paths(&mut self, from: &str, paths: &[Path], kind: Relation) -> Vec<Id> {
        paths.iter().map(|p| self.path(from, p, kind)).collect()
    }

    fn modules(&mut self, parsed: &ParsedProgram) {
        for (module, imports) in &self.p.module_imports {
            let id = format!("module:{module}");
            let source = self.sources.values().find(|f| {
                f.module() == Some(module)
                    || (f.id == FileId(0) && module == self.entry_module())
                    || self.source_modules.get(&f.id).copied() == Some(module)
            });
            self.node(
                &id,
                module,
                source.map(|f| Span::new(f.id, 0, 0)),
                Detail::Module,
                None,
            );
            for (target, span) in imports {
                self.edge(
                    &id,
                    &format!("module:{target}"),
                    Relation::Imports,
                    Some(*span),
                );
            }
            let parsed_module = if module == self.entry_module() {
                parsed.entry_modules.first()
            } else {
                parsed.library_modules.get(module)
            };
            for import in parsed_module.into_iter().flat_map(|m| &m.imports) {
                for item in &import.items {
                    self.edge(
                        &id,
                        &format!("{}::{}", import.path.dotted(), item.name.text),
                        Relation::Imports,
                        Some(item.span),
                    );
                }
            }
        }
        for (name, mixin) in &self.p.mixins {
            let id = self.declare(name, mixin.span, Detail::Mixin, None);
            if let ast::ItemKind::Mixin { members, .. } = &mixin.kind {
                for member in members {
                    if let ast::Member::Include(m) = &member.node {
                        self.path(&id, m, Relation::Includes);
                    }
                }
            }
        }
        for (kind, key, _) in self.p.declared_items() {
            if !matches!(kind, "assumption_bundle" | "catalogue") {
                continue;
            }
            let (module, original) = symbol_id(self.p, key);
            let owner = if module == ENTRY {
                parsed.entry_modules.first()
            } else {
                parsed.library_modules.get(&module)
            };
            let Some(item) = owner.and_then(|m| {
                m.items
                    .iter()
                    .find(|i| plumb_syntax::resolve::item_name(i).as_ref() == Some(&original))
            }) else {
                continue;
            };
            let detail = match self.p.catalogues.get(key) {
                Some(statement) => Detail::Catalogue {
                    statement: statement.clone(),
                },
                None => Detail::AssumptionBundle,
            };
            let id = self.declare(key, item.span, detail, None);
            if let Some(paths) = self.p.assumption_bundle(key) {
                // Consumers link directly to the effective grants. Following
                // every bundle member here would restore withdrawn grants.
                for path in paths {
                    let kind = if self.p.assumption_bundle(&path.dotted()).is_some() {
                        Relation::Includes
                    } else {
                        Relation::Contains
                    };
                    self.path(&id, path, kind);
                }
            }
        }
    }
}

impl Build<'_> {
    fn column(&self, name: &str, column: &str) -> Id {
        format!("{}/column/{column}", self.id(name))
    }

    fn reference(
        &mut self,
        from: &str,
        lex: Lexical<'_>,
        path: &Path,
        usage: NameUse<'_>,
        relation: Relation,
    ) {
        use graph::Node as N;
        let mut kind = if usage == NameUse::Call && relation == Relation::Reads {
            Relation::Calls
        } else {
            relation
        };
        let to = if let Some(role) = path.role_ref() {
            kind = Relation::Role;
            self.id(role)
        } else if let Some(read) = self.p.certified_state(path) {
            kind = Relation::Evidence;
            self.id(&read.premise.name)
        } else {
            match graph::resolve(self.p, lex, path, usage) {
                Some(Target::Node(N::TheoryDef(t, d) | N::TheoryParam(t, d))) => {
                    if path.segments.len() == 2 {
                        self.edge(from, &self.id(&t), Relation::Model, Some(path.span));
                    }
                    self.member(&t, &d)
                }
                Some(Target::Node(N::BridgeArm(b, role))) => {
                    let bridge = &self.p.bridges[&b];
                    let Some(owner) = graph::bridge_theory(self.p, bridge) else {
                        return;
                    };
                    self.prediction_id(owner, bridge, &role)
                }
                Some(Target::Node(
                    N::Def(key) | N::Convention(key) | N::Observable(key) | N::Obligation(key),
                )) => self.id(&key),
                Some(Target::Node(N::Fit(_))) => self.id(&path.dotted()),
                Some(
                    Target::InlineTable(name, _)
                    | Target::InlineRows(name)
                    | Target::Artifact(name),
                ) => {
                    if let Some(column) = usage.column() {
                        let id = self.column(name, column);
                        if !self.index.nodes.contains_key(&id) {
                            self.node(&id, &format!("{name}.{column}"), None, Detail::Column, None);
                            self.edge(&id, &self.id(name), Relation::Column, None);
                        }
                        id
                    } else {
                        self.id(name)
                    }
                }
                Some(Target::Theory(t)) => self.id(&t.name),
                Some(Target::Bridge(b)) => self.id(&b.name),
                Some(Target::Reduction(r)) => self.id(&r.name),
                Some(Target::Condition(k) | Target::Shared(k) | Target::Release(k)) => self.id(k),
                _ => return,
            }
        };
        self.edge(from, &to, kind, Some(path.span));
    }

    fn expr(&mut self, from: &str, expr: &Expr, lex: Lexical<'_>, locals: &[&str], kind: Relation) {
        if let Some(t) = lex.theory
            && plumb_evaluate::roles::rebinds_parameters(self.p, t, expr, locals)
        {
            self.rebound
                .insert(from.to_owned(), &self.p.theories[&t.name]);
        }
        ast::walk_expression_names(
            expr,
            &mut locals.to_vec(),
            false,
            Some(&|path| self.p.is_table_name(path, lex.theory)),
            &mut |path, usage| self.reference(from, lex, path, usage, kind),
        );
        // The empirical walk omits shape-only reads such as len(table).
        let p = self.p;
        ast::expression_names(expr, &mut locals.to_vec(), false, &mut |path, usage| {
            if usage == NameUse::Value && p.is_table_name(path, lex.theory) {
                self.path(from, path, kind);
            }
        });
        self.expression_units(from, expr);
    }

    // A helper's source is shared. Only a direct edit crosses the declaration
    // link to a copy, whose parameter dependencies belong to its own call.
    fn rebind_helpers(&mut self) {
        if self.rebound.is_empty() {
            return;
        }
        let mut members = BTreeMap::new();
        let mut owners = BTreeMap::new();
        for t in self.p.theories.values() {
            owners.insert(self.id(&t.name), t);
            for name in t.defs.keys().chain(t.params.iter().map(|p| &p.name.text)) {
                members.insert(self.member(&t.name, name), (t, name));
            }
        }
        let original = std::mem::take(&mut self.index.edges);
        let mut outgoing = BTreeMap::<_, Vec<_>>::new();
        for edge in &original {
            outgoing.entry(&edge.from).or_default().push(edge);
        }
        let roots = std::mem::take(&mut self.rebound);
        let mut pending = roots
            .iter()
            .map(|(id, &t)| (id.clone(), id.clone(), t, t))
            .collect::<Vec<_>>();
        while let Some((id, template, current, selected)) = pending.pop() {
            for &edge in outgoing.get(&template).into_iter().flatten() {
                let mut effective = edge.clone();
                effective.from.clone_from(&id);
                match edge.kind {
                    Relation::Model
                        if owners.get(&edge.to).is_some_and(|owner| {
                            self.p
                                .member_instance(Some(current), Some(selected), owner)
                                .name
                                != owner.name
                        }) =>
                    {
                        continue;
                    }
                    Relation::Reads
                    | Relation::Calls
                    | Relation::Validity
                    | Relation::Evidence
                    | Relation::Column => {
                        let mut instance = current;
                        let mut local = false;
                        if let Some(&(owner, name)) = members.get(&edge.to) {
                            let (lexical, next) = graph::member_binding(
                                self.p,
                                Some(current),
                                Some(selected),
                                owner,
                                name,
                            );
                            instance = next;
                            effective.to = self.member(&lexical.name, name);
                            local = lexical.name == selected.name && instance.name == selected.name;
                        }
                        if !local
                            && let Some((copy, source)) =
                                self.helper_copy(&mut effective.to, instance, selected)
                        {
                            pending.push((copy, source, instance, selected));
                        }
                    }
                    _ => {}
                }
                self.index.edges.insert(effective);
            }
        }
        self.index.edges.extend(
            original
                .into_iter()
                .filter(|e| !roots.contains_key(&e.from)),
        );
    }

    fn helper_copy(
        &mut self,
        target: &mut Id,
        instance: &ResolvedTheory,
        selected: &ResolvedTheory,
    ) -> Option<(Id, Id)> {
        let helper = self.index.nodes.get(target)?;
        if !matches!(
            helper.detail,
            Detail::Definition { .. }
                | Detail::Convention { .. }
                | Detail::Table { .. }
                | Detail::Column
        ) {
            return None;
        }
        let id = format!(
            "{target}/on/{}/in/{}",
            self.id(&instance.name),
            self.id(&selected.name)
        );
        let template = std::mem::replace(target, id.clone());
        if self.index.nodes.contains_key(&id) {
            return None;
        }
        let mut copy = helper.clone();
        copy.id.clone_from(&id);
        let current = symbol_id(self.p, &instance.name).1;
        let model = symbol_id(self.p, &selected.name).1;
        copy.name = format!("{} on {current}", copy.name);
        if current != model {
            copy.name.push_str(&format!(" in {model}"));
        }
        copy.aliases.clear();
        if let Some(q) = &mut copy.quantity {
            q.coherent_value = None;
        }
        self.index.nodes.insert(id.clone(), copy);
        self.edge(&id, &template, Relation::Inherits, None);
        Some((id, template))
    }

    fn expression_units(&mut self, from: &str, expr: &Expr) {
        let units = std::cell::RefCell::new(Vec::new());
        expr.any_subexpression(&|e| {
            if let ExprKind::Quantity { unit, .. } = &e.kind {
                units
                    .borrow_mut()
                    .extend(unit.factors.iter().map(|(i, _)| (i.text.clone(), i.span)));
            }
            false
        });
        for (symbol, span) in units.into_inner() {
            self.edge(from, &unit_id(&symbol), Relation::UsesUnit, Some(span));
        }
    }

    fn global(&mut self, from: &str, expr: &Expr, kind: Relation) {
        self.expr(from, expr, Lexical::default(), &[], kind);
    }

    fn prop<'p>(&mut self, from: &str, prop: &'p Prop, mut locals: Vec<&'p str>) {
        let p = self.p;
        ast::proposition_names(
            prop,
            &mut locals,
            Some(&|path| p.is_table_name(path, None)),
            &mut |path, usage| {
                self.reference(from, Lexical::default(), path, usage, Relation::Reads)
            },
        );
        ast::proposition_names(prop, &mut locals, None, &mut |path, usage| {
            if matches!(usage, NameUse::Value | NameUse::FoldSource) && p.is_table_name(path, None)
            {
                self.path(from, path, Relation::Reads);
            }
        });
        ast::prop_exprs(prop, &mut locals, &mut |expr, _| {
            self.expression_units(from, expr)
        });
    }

    fn units(&mut self, from: &str, ty: &Type) {
        let mut connect = |unit: &ast::UnitExpr| {
            for (ident, _) in &unit.factors {
                self.edge(
                    from,
                    &unit_id(&ident.text),
                    Relation::UsesUnit,
                    Some(ident.span),
                );
            }
        };
        match ty {
            Type::Unit(unit) => connect(unit),
            Type::Named { args, .. } => {
                for arg in args {
                    match arg {
                        TypeArg::Unit(unit) => connect(unit),
                        TypeArg::Scaled(s) => {
                            if let Some(unit) = &s.unit {
                                connect(unit);
                            }
                        }
                        TypeArg::Name(_) => {}
                    }
                }
            }
        }
    }
}
