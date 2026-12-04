use super::{Disposition, ElaboratedProgram, Finding, resolve_program};
use crate::domain::{
    EvidenceMethod, ExecutionState, ObligationId, Outcome, PremiseAdmissibility, RefusalReason,
};
use crate::evaluate::consistency::evaluate_joint_blocks;
use crate::evaluate::graph::{audit_observation, detect_aliased_data_leaves};
use crate::stdlib::is_std_module;
use crate::syntax::ast::{
    Binding, BindingValue, Expr, ExprKind, Ident, Import, ItemKind, Judge, Member, Method, Module,
    Path, ReplacementBudget, ScopeEntry, Stage,
};
use crate::syntax::diag::{Code, Diagnostic};
use crate::syntax::ir::{ObservableShape, ResolvedCompare, ResolvedProgram};
use crate::syntax::parser::{parse_expr, replacement_budget_text};
use crate::syntax::resolve::item_name;
use crate::syntax::span::{FileId, SourceFile, Span, Spanned};
use std::collections::{BTreeMap, BTreeSet};

/// Scope blocks evaluated against superseding observations instead of their declared ones.
pub(crate) type Routed = BTreeMap<String, ResolvedCompare>;

/// The comparison a scope block was finally evaluated as.
pub(super) fn block<'a>(
    p: &'a ResolvedProgram,
    routed: &'a Routed,
    id: &str,
) -> &'a ResolvedCompare {
    routed.get(id).unwrap_or(&p.compares[id])
}

fn replacement_budgets<'a>(p: &'a ResolvedProgram, id: &str) -> Option<&'a [ReplacementBudget]> {
    let scope = p.scopes.get(p.audit_scope.as_ref()?)?;
    scope.entries.iter().find_map(|entry| match &entry.node {
        ScopeEntry::AuditBlock {
            name, replacements, ..
        } if scope.block_id(&name.text) == id => Some(replacements.as_slice()),
        _ => None,
    })
}

/// Modules reached from the module that declares the frozen scope.
fn referee_modules(p: &ResolvedProgram) -> BTreeSet<&str> {
    let mut reached = BTreeSet::new();
    let owner = p
        .audit_scope
        .as_ref()
        .and_then(|scope| p.symbol_origins.get(scope));
    let mut todo: Vec<&str> = owner
        .map(|(module, _)| module.as_str())
        .into_iter()
        .collect();
    while let Some(module) = todo.pop() {
        if reached.insert(module) {
            todo.extend(
                p.module_imports
                    .get(module)
                    .into_iter()
                    .flatten()
                    .map(|(target, _)| target.as_str()),
            );
        }
    }
    reached
}

/// Referee-owned tier transitions indexed by the compressed observation.
type Routes<'p> = BTreeMap<String, Vec<(&'p str, &'p [Path])>>;

fn routes(p: &ResolvedProgram) -> Routes<'_> {
    let mut routes = Routes::new();
    if p.audit_scope.is_none() {
        return routes;
    }
    let referee = referee_modules(p);
    for obs in p.observables.values().filter(|o| {
        !p.candidate_files.contains(&o.span.file)
            && p.symbol_origins
                .get(&o.name)
                .is_some_and(|(module, _)| referee.contains(module.as_str()))
    }) {
        for stage in &obs.stages {
            if let Stage::SupersedesFor { target, unless } = &stage.node {
                routes
                    .entry(target.dotted())
                    .or_default()
                    .push((&obs.name, unless));
            }
        }
    }
    routes
}

fn route_dependencies(program: &ElaboratedProgram, cmp: &ResolvedCompare) -> BTreeSet<String> {
    let mut deps = crate::evaluate::graph::compare_upstreams(program, cmp);
    if program
        .resolved
        .assumptions
        .values()
        .any(|a| a.discharge.is_some())
    {
        deps.extend(
            crate::evaluate::ledger::collect_compare_ledger(program, cmp)
                .assumptions
                .keys()
                .filter_map(|name| {
                    Some(
                        program
                            .resolved
                            .assumptions
                            .get(name)?
                            .discharge
                            .as_ref()?
                            .claim
                            .dotted(),
                    )
                }),
        );
    }
    deps
}

pub(super) fn route_predecessors(
    program: &ElaboratedProgram,
) -> BTreeMap<String, BTreeSet<String>> {
    let p = &program.resolved;
    let routes = routes(p);
    let mut predecessors = BTreeMap::new();
    if routes.is_empty() {
        return predecessors;
    }
    for cmp in p
        .compares
        .values()
        .filter(|c| replacement_budgets(p, &c.name).is_some())
    {
        let mut todo: Vec<_> = cmp.observed.iter().map(Path::dotted).collect();
        let mut seen = BTreeSet::new();
        while let Some(name) = todo.pop() {
            for &(replacement, _) in routes.get(&name).into_iter().flatten() {
                if seen.insert(replacement) {
                    todo.push(replacement.to_owned());
                    let mut single = cmp.clone();
                    single.observed = vec![Path::named(replacement, cmp.span)];
                    predecessors
                        .entry(cmp.name.clone())
                        .or_insert_with(BTreeSet::new)
                        .extend(route_dependencies(program, &single));
                }
            }
        }
    }
    predecessors
}

fn select_replacement_budget<'a>(
    budgets: &'a [ReplacementBudget],
    observed: &[Path],
) -> Result<&'a ReplacementBudget, String> {
    let names: BTreeSet<_> = observed.iter().map(Path::dotted).collect();
    let mut applicable = budgets
        .iter()
        .filter(|b| b.observed.iter().all(|p| names.contains(&p.dotted())));
    let group = names.iter().cloned().collect::<Vec<_>>().join(", ");
    let budget = applicable.next().ok_or_else(|| {
        format!("the referee scope must supply a replacement budget for the routed block [{group}]")
    })?;
    if applicable.next().is_some() {
        return Err(format!("competing replacement budgets apply to [{group}]"));
    }
    if budget.observed.len() != names.len() {
        return Err(format!(
            "the replacement budget must cover the complete routed block [{group}]"
        ));
    }
    Ok(budget)
}

/// Replaces each observation of `compare` whose conditioning requirements the candidate does not
/// meet with the referee observations declaring `supersedes_for` it, once per observation.
fn supersede(
    program: &ElaboratedProgram,
    budgets: &[ReplacementBudget],
    compare: &ResolvedCompare,
    finding: &Finding,
    replaced: &mut BTreeSet<String>,
) -> Result<Option<(ResolvedCompare, Vec<String>)>, String> {
    let p = &program.resolved;
    let alternatives = routes(p);
    let mut observed: Vec<Path> = Vec::new();
    let mut notes = Vec::new();
    let mut needs_budget = false;
    for path in &compare.observed {
        let target = path.dotted();
        let Some(missing) = finding
            .measures
            .get(&format!("conditioning.missing.{target}"))
        else {
            observed.push(path.clone());
            continue;
        };
        let mut by_requirement = BTreeMap::<&str, BTreeSet<&str>>::new();
        for &(name, unless) in alternatives.get(&target).into_iter().flatten() {
            for req in missing
                .split(',')
                .filter(|r| unless.iter().any(|u| u.dotted() == *r))
            {
                by_requirement.entry(req).or_default().insert(name);
            }
        }
        let by: BTreeSet<_> = by_requirement.values().flatten().copied().collect();
        needs_budget |= by_requirement.values().any(|group| *group != by);
        if by.is_empty() || !replaced.insert(target.clone()) {
            observed.push(path.clone());
            continue;
        }
        needs_budget |= p.backend_point && (compare.observed.len() != 1 || by.len() != 1);
        let mut roles = BTreeSet::new();
        needs_budget |= !matches!(
            program.observable_shapes.get(&target),
            Some(ObservableShape::Scalar { .. })
        ) || !by.iter().all(|name| {
            matches!(program.observable_shapes.get(*name),
                Some(ObservableShape::Scalar { role, .. }) if roles.insert(role))
        });
        notes.push(format!(
            "{target} -> {} when not {}",
            by.iter().copied().collect::<Vec<_>>().join(","),
            by_requirement.keys().copied().collect::<Vec<_>>().join(",")
        ));
        for name in by {
            if !compare
                .observed
                .iter()
                .chain(&observed)
                .any(|o| o.dotted() == name)
            {
                observed.push(Path::named(name, path.span));
            }
        }
    }
    if notes.is_empty() {
        return Ok(None);
    }
    let mut next = compare.clone();
    next.observed = observed;
    if needs_budget || !budgets.is_empty() {
        let budget = select_replacement_budget(budgets, &next.observed)?;
        notes.push(replacement_budget_text(budget));
        next.judges
            .retain(|judge| !matches!(judge.node, Judge::Accept(_)));
        next.judges.push(Spanned {
            node: Judge::Accept(budget.accept.clone()),
            span: budget.accept.span,
        });
    }
    Ok(Some((next, notes)))
}

/// Evaluates an obligation's comparison. A frozen scope block that the candidate cannot face
/// because it misses an observation's conditioning requirement faces the referee's superseding
/// deeper-tier observations instead.
pub(super) fn evaluate_block(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    findings: &BTreeMap<String, Finding>,
    memo: &crate::evaluate::compare::ComparisonMemo,
    factors: &crate::evaluate::compare::Factors,
    routed: &mut Routed,
) -> Finding {
    let p = &program.resolved;
    let evaluate = |c: &ResolvedCompare| {
        super::evaluate_with_discharged_premises(program, c, findings, memo, factors)
    };
    let mut finding = evaluate(compare);
    let Some(budgets) = replacement_budgets(p, &compare.name) else {
        return finding;
    };
    let mut current = compare.clone();
    let mut replaced = BTreeSet::new();
    let mut notes = Vec::new();
    while let Disposition::Blocked {
        reason: RefusalReason::IncompatibleConditioning,
        blocked_by: Some(missing),
        ..
    } = &finding.disposition
    {
        let (next, note) = match supersede(program, budgets, &current, &finding, &mut replaced) {
            Ok(Some(route)) => route,
            Ok(None) => break,
            Err(detail) => {
                finding.disposition = Disposition::Blocked {
                    reason: RefusalReason::IncompatibleConditioning,
                    blocked_by: Some(missing.clone()),
                    detail,
                };
                break;
            }
        };
        notes.extend(note);
        let deps = route_dependencies(program, &next);
        let (upstream, blocker) = super::upstream_evidence(&deps, findings);
        finding = if let Some(blocker) = blocker {
            let ledger = crate::evaluate::ledger::collect_compare_ledger(program, &next);
            super::blocked_upstream(&next.name, ledger, blocker)
        } else {
            evaluate(&next)
        };
        finding.assumptions.extend_from(&upstream);
        current = next;
    }
    if p.backend_point
        && matches!(finding.disposition, Disposition::Evaluated { .. })
        && let Some(Ok(plan)) =
            crate::evaluate::roles::compare_plan(p, Some(&program.axes_roles), &current)
        && let Some(theory) = plan.theory
    {
        let read = plan.parameters_read();
        let quantities: Vec<_> = theory
            .params
            .iter()
            .filter(|p| p.backend.is_some() && read.contains(p.name.text.as_str()))
            .map(|p| p.name.text.as_str())
            .collect();
        if !quantities.is_empty() {
            finding
                .measures
                .insert("backend.bindings".into(), quantities.join(","));
            finding
                .measures
                .insert("trust".into(), "backend_evaluated".into());
            finding.measures.insert("tier".into(), "T3".into());
        }
    }
    if !notes.is_empty() {
        finding
            .measures
            .insert("supersession".into(), notes.join("; "));
        routed.insert(compare.name.clone(), current);
    }
    finding
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum AuditMode {
    Search,
    Parity,
    BackendPoint,
}

pub(crate) struct Audit<'a> {
    pub theory: &'a str,
    pub scope: &'a str,
    pub witness: Option<&'a BTreeMap<String, String>>,
    pub fixed: Option<&'a BTreeMap<String, String>>,
    pub mode: AuditMode,
}

fn diagnostic(code: Code, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::syntax_error(code, span, message, code.explanation())
}

fn reachable(
    roots: impl Iterator<Item = String>,
    library: &BTreeMap<String, Module>,
) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let mut todo: Vec<_> = roots.collect();
    while let Some(name) = todo.pop() {
        if names.insert(name.clone())
            && let Some(module) = library.get(&name)
        {
            todo.extend(module.imports.iter().map(|i| i.path.dotted()));
        }
    }
    names
}

impl Audit<'_> {
    pub(super) fn prepare(
        &self,
        entries: &mut [Module],
        library: &BTreeMap<String, Module>,
        candidate_files: &mut BTreeSet<FileId>,
        candidate_grants: &mut BTreeMap<Span, String>,
        witness: &mut BTreeMap<String, Expr>,
        fixed: &mut BTreeMap<String, Expr>,
    ) -> Vec<Diagnostic> {
        let span = Span::new(FileId(0), 0, 0);
        let mut diags = Vec::new();
        let refs: Vec<_> = library
            .iter()
            .filter_map(|(owner, module)| {
                let has_scope = module.items.iter().any(|it| {
                matches!(&it.kind, ItemKind::Scope { name, .. } if name.dotted() == self.scope)
            });
                has_scope.then(|| owner.clone())
            })
            .collect();
        let mut trusted = reachable(refs.iter().cloned(), library);
        for missing in trusted.iter().filter(|name| !library.contains_key(*name)) {
            diags.push(diagnostic(
                Code::UnknownImport,
                span,
                format!("missing referee dependency `{missing}`"),
            ));
        }
        trusted.extend(library.keys().filter(|s| is_std_module(s)).cloned());
        let mut protected = BTreeSet::new();
        for name in &trusted {
            if let Some(module) = library.get(name) {
                for item in &module.items {
                    if let Some(symbol) = item_name(item) {
                        protected.insert(format!("{name}.{symbol}"));
                        protected.insert(symbol);
                    }
                    if let ItemKind::Scope { entries, .. } = &item.kind {
                        protected.extend(entries.iter().filter_map(|entry| match &entry.node {
                            ScopeEntry::Open { name, .. } => Some(name.dotted()),
                            _ => None,
                        }));
                    }
                }
            }
        }
        let imports = reachable(
            entries
                .iter()
                .flat_map(|m| m.imports.iter().map(|i| i.path.dotted())),
            library,
        );
        candidate_files.insert(FileId(0));
        for module in entries.iter().chain(
            imports
                .difference(&trusted)
                .filter_map(|name| library.get(name)),
        ) {
            candidate_files.extend(module.imports.iter().map(|i| i.span.file));
            candidate_files.extend(module.groups.iter().map(|g| g.span.file));
            for item in &module.items {
                candidate_files.insert(item.span.file);
                let name = item_name(item).unwrap_or_default();
                if let ItemKind::Assumption { name: path, .. } = &item.kind
                    && (path.segments.len() < 3 || path.segments[1].text != "cand")
                {
                    diags.push(diagnostic(Code::CandidateAssumptionNamespace, path.span,
                        format!("candidate assumption `{name}` must be declared in the `*.cand.*` namespace (e.g. `<family>.cand.<rest>`)")));
                }
                let mut record = |paths: &[Path]| {
                    candidate_grants.extend(paths.iter().map(|p| (p.span, name.clone())));
                };
                match &item.kind {
                    ItemKind::Predict {
                        grants: Some(g), ..
                    } => record(&g.node),
                    ItemKind::Theory { members, .. } => {
                        for member in members {
                            if let Member::Assume(paths) = &member.node {
                                record(paths);
                            }
                        }
                    }
                    _ => {}
                }
                if !matches!(
                    item.kind,
                    ItemKind::Assumption { .. }
                        | ItemKind::Theory { .. }
                        | ItemKind::Def(_)
                        | ItemKind::Predict { .. }
                        | ItemKind::Audit { .. }
                        | ItemKind::Claim { .. }
                ) {
                    diags.push(diagnostic(
                        Code::CandidateForbiddenItem,
                        item.span,
                        format!("candidate declaration `{name}` is forbidden in audit mode"),
                    ));
                } else if protected.contains(&name)
                    || crate::syntax::resolve::is_prelude_symbol(&name)
                {
                    diags.push(diagnostic(
                        Code::CandidateShadowing,
                        item.span,
                        format!("candidate shadows referee symbol `{name}`"),
                    ));
                }
            }
            for import in &module.imports {
                for selection in &import.items {
                    if let Some(alias) = &selection.alias
                        && alias.text != selection.name.text
                        && (protected.contains(&alias.text)
                            || crate::syntax::resolve::is_prelude_symbol(&alias.text))
                    {
                        diags.push(diagnostic(
                            Code::CandidateShadowing,
                            alias.span,
                            format!("candidate import shadows referee symbol `{}`", alias.text),
                        ));
                    }
                }
            }
        }
        if !diags.is_empty() {
            return diags;
        }
        let [owner] = refs.as_slice() else {
            return vec![diagnostic(
                Code::UnresolvedName,
                span,
                format!(
                    "expected one library scope named `{}`, found {}",
                    self.scope,
                    refs.len()
                ),
            )];
        };
        let import = Import {
            path: Path::named(owner, span),
            items: vec![],
            span,
        };
        // Resolve the referee independently so a candidate can never supply a missing premise or declaration.
        let referee = Module {
            groups: Vec::new(),
            imports: vec![import.clone()],
            items: vec![],
            comments: vec![],
        };
        let (_, diags) = resolve_program(&[referee], library, &BTreeSet::new());
        if !diags.is_empty() {
            return diags;
        }
        let Some(entry) = entries.first_mut() else {
            return vec![diagnostic(
                Code::ExpectedItem,
                span,
                "expected a candidate module",
            )];
        };
        entry.imports.push(import);
        let mut diags = self.parse_witness(witness);
        diags.extend(self.parse_fixed(fixed, witness.len()));
        for name in fixed.keys() {
            if witness.contains_key(name) {
                diags.push(diagnostic(
                    Code::DuplicateDefinition,
                    fixed[name].span,
                    format!("parameter `{name}` cannot be passed in both --fix and --witness"),
                ));
            }
        }
        diags
    }

    pub(super) fn parse_witness(&self, witness: &mut BTreeMap<String, Expr>) -> Vec<Diagnostic> {
        let mut diags = Vec::new();
        for (index, (name, text)) in self.witness.into_iter().flatten().enumerate() {
            let file = SourceFile::with_id(
                FileId(u32::MAX - index as u32),
                format!("witness.{name}"),
                text,
            );
            let (body, errors) = parse_expr(&file);
            diags.extend(errors);
            witness.insert(name.clone(), body);
        }
        diags
    }

    pub(super) fn parse_fixed(
        &self,
        fixed: &mut BTreeMap<String, Expr>,
        offset: usize,
    ) -> Vec<Diagnostic> {
        let mut diags = Vec::new();
        for (index, (name, text)) in self.fixed.into_iter().flatten().enumerate() {
            let file = SourceFile::with_id(
                FileId(u32::MAX - (offset + index) as u32),
                format!("fix.{name}"),
                text,
            );
            let (body, errors) = parse_expr(&file);
            diags.extend(errors);
            fixed.insert(name.clone(), body);
        }
        diags
    }

    pub(super) fn instantiate(
        &self,
        p: &mut ResolvedProgram,
        witness: &BTreeMap<String, Expr>,
        fixed: &BTreeMap<String, Expr>,
    ) -> Vec<Diagnostic> {
        p.audit_scope = Some(self.scope.to_owned());
        let scope = &p.scopes[self.scope];
        let Some(theory) = p.theories.get(self.theory) else {
            return vec![diagnostic(
                Code::UnresolvedName,
                scope.name_span,
                format!("unknown audit theory `{}`", self.theory),
            )];
        };
        let mut judges = Vec::new();
        if self.mode == AuditMode::BackendPoint {
            p.backend_point = true;
            let mut bindings = Vec::new();
            for param in &theory.params {
                let Some((lo, hi)) = &param.bounds else {
                    return vec![diagnostic(
                        Code::MissingClause,
                        param.name.span,
                        format!(
                            "backend point requires a fixed value for `{}`",
                            param.name.text
                        ),
                    )];
                };
                bindings.push(Binding {
                    name: param.name.clone(),
                    value: BindingValue::Interval {
                        lo: lo.clone(),
                        hi: hi.clone(),
                    },
                });
            }
            judges.push(Spanned {
                node: Judge::At(bindings),
                span: scope.span,
            });
        } else if self.witness.is_some() || self.fixed.is_some() {
            let mut bindings = Vec::new();
            let mut boxes = Vec::new();
            for (name, expr) in fixed {
                let span = expr.span;
                let Some(param) = theory.params.iter().find(|param| param.name.text == *name)
                else {
                    return vec![diagnostic(
                        Code::UnresolvedName,
                        span,
                        format!("unknown fixed parameter `{name}`"),
                    )];
                };
                boxes.push(Binding {
                    name: param.name.clone(),
                    value: BindingValue::Interval {
                        lo: expr.clone(),
                        hi: expr.clone(),
                    },
                });
            }
            for (name, expr) in witness {
                let span = expr.span;
                let Some(param) = theory.params.iter().find(|param| param.name.text == *name)
                else {
                    return vec![diagnostic(
                        Code::UnresolvedName,
                        span,
                        format!("unknown witness parameter `{name}`"),
                    )];
                };
                if self.mode == AuditMode::Search
                    && !fixed.contains_key(name)
                    && let Some((lo, hi)) = &param.bounds
                {
                    boxes.push(Binding {
                        name: param.name.clone(),
                        value: BindingValue::Interval {
                            lo: lo.clone(),
                            hi: hi.clone(),
                        },
                    });
                }
                bindings.push(Binding {
                    name: param.name.clone(),
                    value: BindingValue::Exact(expr.clone()),
                });
            }
            if self.mode != AuditMode::Search {
                let missing: Vec<_> = theory
                    .params
                    .iter()
                    .filter(|param| !witness.contains_key(&param.name.text))
                    .map(|param| param.name.text.as_str())
                    .collect();
                if !missing.is_empty() {
                    return vec![diagnostic(
                        Code::MissingClause,
                        scope.name_span,
                        format!(
                            "fixed-point parity for theory `{}` is missing parameter(s): {}",
                            self.theory,
                            missing.join(", ")
                        ),
                    )];
                }
                if !bindings.is_empty() {
                    judges.push(Spanned {
                        node: Judge::At(bindings),
                        span: scope.span,
                    });
                }
            } else {
                if !boxes.is_empty() {
                    judges.push(Spanned {
                        node: Judge::At(boxes),
                        span: scope.span,
                    });
                }
                if self.witness.is_some() {
                    judges.push(Spanned {
                        node: Judge::Witness(bindings),
                        span: scope.span,
                    });
                }
            }
        }
        p.entry_obligations.clear();
        for entry in &scope.entries {
            let name = match &entry.node {
                ScopeEntry::Policy(_) => continue,
                ScopeEntry::AuditBlock {
                    name,
                    observed,
                    accept,
                    ..
                } => {
                    let id = scope.block_id(&name.text);
                    let span = entry.span;
                    let mut judges = judges.clone();
                    judges.extend(accept.iter().map(|expr| Spanned {
                        node: Judge::Accept(expr.clone()),
                        span: expr.span,
                    }));
                    let method_name = if accept.is_empty() {
                        "exclusion_contour"
                    } else if self.mode != AuditMode::Search {
                        "bounded_gaussian"
                    } else {
                        "consistency_graph"
                    };
                    p.compares.insert(
                        id.clone(),
                        ResolvedCompare {
                            name: id.clone(),
                            observed: observed.clone(),
                            model: Expr {
                                kind: ExprKind::Name(Path::named(self.theory, span)),
                                span,
                            },
                            method: Method {
                                name: Ident {
                                    text: method_name.into(),
                                    span,
                                },
                                arg: None,
                                span,
                            },
                            judges,
                            span,
                            name_span: name.span,
                        },
                    );
                    id
                }
                ScopeEntry::Open { name, .. } => name.dotted(),
                ScopeEntry::Obligation { target, .. } => target.dotted(),
            };
            p.entry_obligations.insert(name);
        }
        Vec::new()
    }

    pub(super) fn finish(
        &self,
        program: &ElaboratedProgram,
        findings: &mut BTreeMap<String, Finding>,
        routed: &Routed,
        memo: &crate::evaluate::compare::ComparisonMemo,
        factors: &crate::evaluate::compare::Factors,
    ) -> Vec<ObligationId> {
        let p = &program.resolved;
        let scope = &p.scopes[self.scope];
        for (id, finding) in findings.iter_mut() {
            // The scheduler may have stopped this obligation before any checker saw it.
            if finding.checker_id.is_none() {
                continue;
            }
            if let Some(compare) = routed.get(id).or_else(|| p.compares.get(id)) {
                finding.observed = compare
                    .observed
                    .iter()
                    .map(|path| audit_observation(program, path))
                    .collect();
            } else if let Some(fit) = p.fits.get(id) {
                finding.observed = fit
                    .decl
                    .observations_with_pins()
                    .map(|path| audit_observation(program, path))
                    .collect();
            }
        }
        let mut covered = Vec::new();
        let mut endpoints = Vec::new();
        for entry in &scope.entries {
            if let ScopeEntry::AuditBlock { name, .. } = &entry.node {
                let id = scope.block_id(&name.text);
                let cmp = block(p, routed, &id);
                if matches!(findings[&id].disposition, Disposition::Evaluated { .. }) {
                    if cmp.method.name.text == "exclusion_contour" {
                        endpoints.push(id);
                    } else {
                        covered.push(cmp);
                    }
                }
            }
        }
        if self.mode == AuditMode::BackendPoint {
            return Vec::new();
        }
        let joint_id = scope.block_id("global_joint");
        let (mut joint, excluded) = if covered.len() >= 2 {
            global_joint(
                program,
                &joint_id,
                &covered,
                findings,
                self.mode != AuditMode::Search,
                memo,
                factors,
            )
        } else if endpoints.is_empty() || self.mode != AuditMode::Search {
            return Vec::new();
        } else {
            (
                Finding {
                    obligation_id: joint_id.clone(),
                    observed: Vec::new(),
                    execution: ExecutionState::Completed,
                    premise_admissibility: PremiseAdmissibility::Unchecked,
                    disposition: Disposition::Evaluated {
                        outcome: Outcome::ConditionalResult {
                            method: EvidenceMethod::StatisticalComparison,
                            detail: "Published endpoints were evaluated individually.".into(),
                        },
                    },
                    assumptions: Default::default(),
                    active_biases: Vec::new(),
                    checker_id: None,
                    bridge_id: None,
                    measures: BTreeMap::new(),
                },
                Vec::new(),
            )
        };
        if !endpoints.is_empty() {
            joint
                .measures
                .insert("joint.endpoints".into(), endpoints.join(","));
        }
        findings.insert(joint_id, joint);
        excluded
    }
}

pub(super) fn global_joint(
    program: &ElaboratedProgram,
    name: &str,
    covered: &[&ResolvedCompare],
    findings: &BTreeMap<String, Finding>,
    fixed_point: bool,
    memo: &crate::evaluate::compare::ComparisonMemo,
    factors: &crate::evaluate::compare::Factors,
) -> (Finding, Vec<ObligationId>) {
    let mut joint = covered[0].clone();
    joint.name = name.into();
    joint.observed.clear();
    joint.judges.retain(|j| !matches!(j.node, Judge::Accept(_)));
    // In scope order, seed with the first independent pair, then greedily extend it
    // to a maximal independent subset. A composite probe may overlap both members.
    let mut pair = None;
    'pairs: for (i, a) in covered.iter().enumerate() {
        for (j, b) in covered.iter().enumerate().skip(i + 1) {
            joint.observed.clone_from(&a.observed);
            joint.observed.extend_from_slice(&b.observed);
            if detect_aliased_data_leaves(program, &joint).is_none() {
                pair = Some((i, j));
                break 'pairs;
            }
        }
    }
    joint.observed.clear();
    let mut blocks = Vec::new();
    let mut skipped = Vec::new();
    if let Some((i, j)) = pair {
        for block in [covered[i], covered[j]] {
            joint.observed.extend_from_slice(&block.observed);
            blocks.push(block);
        }
        for (k, &block) in covered.iter().enumerate() {
            if k == i || k == j {
                continue;
            }
            let before = joint.observed.len();
            joint.observed.extend_from_slice(&block.observed);
            if let Some(detail) = detect_aliased_data_leaves(program, &joint) {
                skipped.push((&block.name, detail.detail));
                joint.observed.truncate(before);
            } else {
                blocks.push(block);
            }
        }
    } else {
        // With no independent pair the kernel records its usual shared-data refusal.
        for &block in covered {
            joint.observed.extend_from_slice(&block.observed);
            blocks.push(block);
        }
    }
    let discharged: BTreeMap<_, _> = blocks
        .iter()
        .flat_map(|b| findings[&b.name].assumptions.assumptions.values())
        .filter(|a| super::referee_math_premise(&program.resolved, &a.id).is_some())
        .filter_map(|a| Some((&a.id, a.discharged_by.as_ref()?)))
        .collect();
    if !discharged.is_empty() {
        joint.judges.push(Spanned {
            node: Judge::Assuming(
                discharged
                    .keys()
                    .map(|id| Path::named(id, joint.span))
                    .collect(),
            ),
            span: joint.span,
        });
    }
    let mut finding = if fixed_point {
        crate::evaluate::compare::evaluate_compare_with_memo(program, &joint, memo, factors)
    } else {
        evaluate_joint_blocks(program, &joint, &blocks, findings, memo, factors)
    };
    finding.measures.insert(
        "joint.blocks".into(),
        blocks
            .iter()
            .map(|b| b.name.as_str())
            .collect::<Vec<_>>()
            .join(","),
    );
    if !skipped.is_empty() {
        finding.measures.insert(
            "joint.excluded".into(),
            skipped
                .iter()
                .map(|(id, reason)| format!("{id}: {reason}"))
                .collect::<Vec<_>>()
                .join("; "),
        );
    }
    for block in blocks {
        finding
            .observed
            .extend_from_slice(&findings[&block.name].observed);
        finding
            .assumptions
            .extend_from(&findings[&block.name].assumptions);
    }
    for (id, proof) in discharged {
        if let Some(a) = finding.assumptions.assumptions.get_mut(id) {
            a.discharged_by = Some(proof.clone());
        }
    }
    (
        finding,
        skipped.into_iter().map(|(id, _)| id.clone()).collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::{MemoryStore, audit_with_modules};
    use crate::domain::{AuditStatus, ConflictKind, Outcome, RefusalReason};
    use crate::syntax::parser::{format, parse};

    const CONTOUR_SCOPE: &str = r#"
role demo.shift: Dimensionless
assumption stat.published: StatisticalModel
assumption regime.fit: RegimeApproximation
inference contour: demo.shift {
  noise published_interval(lower = -1, upper = 1, level = 0.9) assuming stat.published
  conditioned on published_fit requires regime.fit
}
scope frozen {
  allow regime.fit
  check region: contour by exclusion_contour
}
"#;

    #[test]
    fn scope_contours_certify_the_admitted_box_without_a_gaussian_score() {
        let limit_scope = CONTOUR_SCOPE.replace(
            "noise published_interval(lower = -1, upper = 1, level = 0.9)",
            "value 1\n  noise published_limit(confidence = 0.9)",
        );
        for library in [CONTOUR_SCOPE, &limit_scope] {
            let library_file = SourceFile::with_id(FileId(1), "referee.plumb", library);
            let canonical = format(&parse(&library_file).module, &library_file);
            assert!(canonical.contains("check region: contour by exclusion_contour\n"));
            let libraries = BTreeMap::from([("referee".into(), library_file)]);
            for (bounds, grant, expected) in [
                ("in [0, 1]", "assume regime.fit", "compared"),
                ("in [2, 3]", "assume regime.fit", "conflict"),
                ("in [0, 2]", "assume regime.fit", "unresolved"),
                ("in [0, 1]", "", "blocked"),
                ("", "assume regime.fit", "blocked"),
            ] {
                let candidate =
                    format!("theory proposal {{ x {bounds}\n {grant}\n predict demo.shift = x }}");
                let report = audit_with_modules(
                    &[SourceFile::new("candidate.plumb", &candidate)],
                    &libraries,
                    &MemoryStore::default(),
                    "proposal",
                    "frozen",
                    None,
                );
                assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
                let finding = &report.findings["frozen::region"];
                assert_eq!(finding.disposition.class_key(), expected, "{finding:?}");
                assert!(!finding.measures.contains_key("chi2"));
            }
        }
    }

    #[test]
    fn scope_contour_without_accept_rejects_replacement_budgets() {
        let library = CONTOUR_SCOPE.replace(
            "check region: contour by exclusion_contour",
            "check region: contour by exclusion_contour when contour accept chi2 <= 4",
        );
        let parsed = parse(&SourceFile::with_id(FileId(1), "referee.plumb", &library));
        assert!(
            parsed
                .diagnostics
                .iter()
                .any(|d| d.code == Code::UnexpectedToken),
            "expected UnexpectedToken, got {:?}",
            parsed.diagnostics
        );
    }

    fn audit_endpoint_scope(library: &str, candidate: &str) -> crate::check::Report {
        let report = audit_with_modules(
            &[SourceFile::new("candidate.plumb", candidate)],
            &BTreeMap::from([(
                "referee".into(),
                SourceFile::with_id(FileId(1), "referee.plumb", library),
            )]),
            &MemoryStore::default(),
            "proposal",
            "frozen",
            None,
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        report
    }

    const ENDPOINT_SCOPE_DATA: &str = r#"
role test.first: Dimensionless
role test.second: Dimensionless
role test.signal: Dimensionless
measurement data_a: test.first = 0 +- 1
measurement data_b: test.second = 4 +- 1
measurement edge: test.signal {
  value 1
  noise published_limit(confidence = 0.95)
}
"#;

    #[test]
    fn evaluated_endpoints_leave_passing_audits_covered() {
        let gaussian_checks = [
            "check first: data_a accept chi2 <= 1",
            "check second: data_b accept chi2 <= 1",
        ];
        for count in 0..=gaussian_checks.len() {
            let gaussian = gaussian_checks[..count].join("\n");
            let report = audit_endpoint_scope(
                &format!(
                    "{ENDPOINT_SCOPE_DATA}\nscope frozen {{\ncheck endpoint: edge by exclusion_contour\n{gaussian}\n}}"
                ),
                "theory proposal { predict test.first = 0 predict test.second = 4 predict test.signal = 1 }",
            );
            let summary = report.audit_summary.unwrap();
            assert_eq!(summary.status, AuditStatus::NotContradicted, "{count}");
            assert!(summary.secondary_statuses.is_empty());
            assert_eq!(report.coverage.uncovered, Some(0));
            assert!(report.coverage.joint_excluded.is_empty());
            let endpoint = &report.findings["frozen::endpoint"];
            assert_eq!(endpoint.disposition.class_key(), "compared");
            let joint = &report.findings["frozen::global_joint"];
            assert_eq!(joint.measures["joint.endpoints"], "frozen::endpoint");
            assert!(!joint.measures.contains_key("joint.excluded"));
            if count == 2 {
                assert_eq!(joint.disposition.class_key(), "compared");
                assert_eq!(
                    joint.measures["joint.blocks"],
                    "frozen::first,frozen::second"
                );
            } else {
                assert_eq!(joint.disposition.class_key(), "conditional_result");
                assert!(!joint.measures.contains_key("joint.blocks"));
            }
        }
    }

    #[test]
    fn endpoint_scope_block_refuses_gaussian_data() {
        let report = audit_endpoint_scope(
            &format!(
                "{ENDPOINT_SCOPE_DATA}\nscope frozen {{ check endpoint: data_a by exclusion_contour }}"
            ),
            "theory proposal { predict test.first = 0 }",
        );
        assert_eq!(report.audit_summary.unwrap().status, AuditStatus::Uncovered);
        assert_eq!(report.coverage.uncovered, Some(1));
        assert!(report.coverage.joint_excluded.is_empty());
        assert!(matches!(
            &report.findings["frozen::endpoint"].disposition,
            Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(name), detail }
                if name == "data_a" && detail.contains("requires a published upper limit or scalar interval")
        ));
        assert!(!report.findings.contains_key("frozen::global_joint"));
    }

    #[test]
    fn endpoint_conflicts_are_evidence_alongside_gaussian_conflict_cores() {
        let scope = r#"
theory reference {
  x in [0, 4]
  predict test.first = x
  predict test.second = x
  predict test.signal = 2
}
scope frozen {
  baseline reference
  check endpoint: edge by exclusion_contour
  check first: data_a accept chi2 <= 1
  check second: data_b accept chi2 <= 1
}
"#;
        let library = format!("{ENDPOINT_SCOPE_DATA}{scope}");
        let report = audit_endpoint_scope(
            &library,
            "theory proposal extends reference { predict test.second = 4 }",
        );
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.status, AuditStatus::Contradicted);
        assert!(summary.secondary_statuses.is_empty());
        assert!(matches!(
            report.findings["frozen::endpoint"].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::DeclaredBudgetExceeded,
                    ..
                }
            }
        ));
        let joint = &report.findings["frozen::global_joint"];
        assert_eq!(joint.disposition.class_key(), "compared");
        assert_eq!(joint.measures["joint.endpoints"], "frozen::endpoint");
        assert!(report.coverage.joint_excluded.is_empty());

        let accommodated = audit_endpoint_scope(
            &library,
            r#"theory proposal extends reference {
  step in [0, 4]
  predict test.second = x + step
  predict test.signal = 1
}"#,
        );
        let summary = accommodated.audit_summary.unwrap();
        assert_eq!(summary.status, AuditStatus::Accommodation, "{summary:?}");
        let evidence = summary.accommodation.unwrap();
        assert_eq!(evidence.parameters, ["step"]);
        assert_eq!(evidence.conflict_core, ["data_a", "data_b", "edge"]);
    }

    #[test]
    fn global_joint_checks_conditioning_with_each_blocks_own_role_plan() {
        let library = SourceFile::with_id(
            FileId(1),
            "referee.plumb",
            r#"
role test.a: Dimensionless
role test.b: Dimensionless
assumption regime.first: RegimeApproximation
inference data_a: test.a = 1 +- 1 { conditioned on compression requires regime.first }
measurement data_b: test.b = 1 +- 1
theory base {
 predict test.a = 1
 predict test.b = 1 assuming regime.first
}
scope frozen {
 check a: data_a accept chi2 <= 1
 check b: data_b accept chi2 <= 1
}"#,
        );
        let entry = SourceFile::new("entry.plumb", "theory proposal extends base {}");
        let libraries = BTreeMap::from([("referee".into(), library)]);
        for fixed_point in [false, true] {
            let audit = Audit {
                theory: "proposal",
                scope: "frozen",
                witness: None,
                fixed: None,
                mode: if fixed_point {
                    AuditMode::Parity
                } else {
                    AuditMode::Search
                },
            };
            let prepared = crate::check::prepare(
                std::slice::from_ref(&entry),
                &libraries,
                &MemoryStore::default(),
                Some(&audit),
            )
            .unwrap();
            let program = &prepared.program;
            let blocks = ["frozen::a", "frozen::b"].map(|name| &program.resolved.compares[name]);
            let findings = blocks
                .iter()
                .map(|cmp| {
                    (
                        cmp.name.clone(),
                        crate::evaluate::compare::evaluate_compare(program, cmp),
                    )
                })
                .collect();
            let (joint, _) = global_joint(
                program,
                "frozen::global_joint",
                &blocks,
                &findings,
                fixed_point,
                &crate::evaluate::compare::ComparisonMemo::new(&Default::default()),
                &Default::default(),
            );
            assert!(
                matches!(joint.disposition, Disposition::Blocked {reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(ref req), ..} if req == "regime.first"),
                "{joint:?}"
            );
        }
    }

    #[test]
    fn only_observations_the_referee_reaches_can_supersede() {
        let base = r#"
assumption ontology.early : PhysicalOntology
role cosmo.rd : Dimensionless
role cosmo.theta : Dimensionless
inference rd_summary : cosmo.rd = 147 +- 1 {
  conditioned on early_fit requires ontology.early
}"#;
        let referee =
            "import std.base\nscope frozen {\n  check rd_block: rd_summary accept chi2 <= 4\n}";
        let deeper = "import std.base\nmeasurement theta : cosmo.theta = 1 +- 1 {\n  supersedes_for rd_summary when not ontology.early\n}";
        let run = |referee: &str, candidate: &str| {
            let report = audit_with_modules(
                &[SourceFile::new("candidate.plumb", candidate)],
                &BTreeMap::from([
                    (
                        "referee".into(),
                        SourceFile::with_id(FileId(1), "referee.plumb", referee),
                    ),
                    (
                        "std.base".into(),
                        SourceFile::with_id(FileId(2), "std/base.plumb", base),
                    ),
                    (
                        "std.deeper".into(),
                        SourceFile::with_id(FileId(3), "std/deeper.plumb", deeper),
                    ),
                ]),
                &MemoryStore::default(),
                "proposal",
                "frozen",
                None,
            );
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            report.findings["frozen::rd_block"].clone()
        };
        let theory = "theory proposal {\n  rd in [140, 155]\n  predict cosmo.rd = rd\n  predict cosmo.theta = rd / 147\n}";
        let ignored = run(referee, &format!("import std.deeper\n{theory}"));
        assert!(
            matches!(&ignored.disposition, Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), .. } if req == "ontology.early"),
            "{ignored:?}"
        );
        let reached = run(&format!("import std.deeper\n{referee}"), theory);
        assert_eq!(reached.disposition.class_key(), "compared", "{reached:?}");
        assert_eq!(
            reached.measures["supersession"],
            "rd_summary -> theta when not ontology.early"
        );
    }

    #[test]
    fn audit_records_the_selected_release_rows_and_objects_under_their_defining_names() {
        let library = r#"
role signal: Dimensionless
catalogue sky: "Shared catalogue"
release survey: "Published survey" objects sky
artifact mask: Axes from "rows" release survey
measurement sample: Vector[mask, Dimensionless] { value 0 noise gaussian(sigma = 1) }
"#;
        let referee =
            "import data (sample as subset)\nscope frozen { check block: subset accept chi2 <= 1 }";
        let axes = serde_json::json!({
            "schema_version": "plumb.axis_manifest/v1", "id": "selection",
            "items": [
                {"id": "visit-b", "role": "signal", "unit": "1", "coordinate": "", "object": "star"},
                {"id": "visit-a", "role": "signal", "unit": "1", "coordinate": "", "object": "star"}
            ]
        }).to_string().into_bytes();
        let mut store = MemoryStore::default();
        use sha2::{Digest, Sha256};
        store.insert_path("rows", format!("{:x}", Sha256::digest(&axes)), axes);
        let report = audit_with_modules(
            &[SourceFile::new(
                "entry.plumb",
                "theory proposal { predict signal = 0 }",
            )],
            &BTreeMap::from([
                (
                    "data".into(),
                    SourceFile::with_id(FileId(1), "data.plumb", library),
                ),
                (
                    "referee".into(),
                    SourceFile::with_id(FileId(2), "referee.plumb", referee),
                ),
            ]),
            &store,
            "proposal",
            "frozen",
            None,
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let finding = &report.findings["frozen::block"];
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        assert_eq!(finding.observed.len(), 1);
        let obs = &finding.observed[0];
        assert_eq!(obs.symbol, "data.sample");
        assert_eq!(
            serde_json::to_value(&obs.lineage).unwrap(),
            serde_json::json!({
                "origins": [], "tags": [], "releases": {"data.survey": ["visit-a", "visit-b"]},
                "objects": {"data.sky": ["star"]}
            })
        );
    }

    #[test]
    fn audit_requires_upstream_premises_for_the_resolved_reduction() {
        let library = r#"assumption regime.unscreened : RegimeApproximation
role native.omega : Dimensionless
role measured.gamma : Dimensionless
rule ppn : (native.omega) -> measured.gamma
  requires regime.unscreened
  = -1 / (2 + omega)
measurement solar : measured.gamma {
  value 0
  noise gaussian(sigma = 1)
}
scope referee {
  check solar_fit: solar accept chi2 <= 1
}
"#;
        let candidate = "theory proposal {\n  omega : Dimensionless in [0, 1]\n  predict native.omega = omega\n}";
        let file = SourceFile::with_id(FileId(1), "referee.plumb", library);
        let canonical = format(&parse(&file).module, &file);
        let file = SourceFile::with_id(FileId(1), "referee.plumb", canonical.clone());
        assert_eq!(format(&parse(&file).module, &file), canonical);
        let run = |library: &str, candidate: &str| {
            let report = audit_with_modules(
                &[SourceFile::new("candidate.plumb", candidate)],
                &BTreeMap::from([(
                    "referee".into(),
                    SourceFile::with_id(FileId(1), "referee.plumb", library),
                )]),
                &MemoryStore::default(),
                "proposal",
                "referee",
                None,
            );
            assert!(
                report
                    .diagnostics
                    .iter()
                    .all(|d| d.severity != crate::syntax::diag::Severity::Error),
                "{:?}",
                report.diagnostics
            );
            report
        };
        let family = format!(
            "{canonical}\ntheory trusted_base {{\n omega: Dimensionless in [0, 2]\n assume regime.unscreened\n def gain = 1\n predict native.omega = gain * omega\n}}"
        );
        let child = "theory proposal extends trusted_base {\n omega: Dimensionless in [0, 1]\n predict extra.role = omega\n}";
        let family = format!("role extra.role: Dimensionless\n{family}");
        assert_eq!(
            run(&family, child).findings["referee::solar_fit"]
                .disposition
                .class_key(),
            "compared"
        );
        assert_eq!(
            run(&family.replace("value 0", "value 20"), child).findings["referee::solar_fit"]
                .disposition
                .class_key(),
            "conflict"
        );
        for changed in ["def gain = 2", "predict native.omega = omega"] {
            let child = child.replace("predict extra.role = omega", changed);
            assert!(
                matches!(&run(&family, &child).findings["referee::solar_fit"].disposition,
                Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), .. } if req == "regime.unscreened")
            );
        }
        // Widening a trusted parameter box revokes inherited theory-wide grants.
        let widened = child.replace("in [0, 1]", "in [-100, 100]");
        assert!(
            matches!(&run(&family, &widened).findings["referee::solar_fit"].disposition,
            Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), .. } if req == "regime.unscreened")
        );
        // Overriding a role reached via a trusted rule revokes inherited theory-wide grants,
        // and a candidate bridge for a new role cannot borrow the ancestor's theory-wide grants.
        let conditioned_family = format!(
            "{family}\ninference solar_cond: measured.gamma = 0 +- 1 {{\n  conditioned on compression requires regime.unscreened\n}}\ninference extra_data: extra.role = 0 +- 1 {{\n  conditioned on extra_model requires regime.unscreened\n}}\nscope cond_referee {{\n  check cond_fit: solar_cond accept chi2 <= 4\n  check extra_fit: extra_data accept chi2 <= 4\n}}"
        );
        let run_cond = |cand: &str| {
            audit_with_modules(
                &[SourceFile::new("candidate.plumb", cand)],
                &BTreeMap::from([(
                    "referee".into(),
                    SourceFile::with_id(FileId(1), "referee.plumb", &conditioned_family),
                )]),
                &MemoryStore::default(),
                "proposal",
                "cond_referee",
                None,
            )
        };
        let baseline = run_cond(child);
        assert_eq!(
            baseline.findings["cond_referee::cond_fit"]
                .disposition
                .class_key(),
            "compared"
        );
        assert!(
            matches!(&baseline.findings["cond_referee::extra_fit"].disposition,
            Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), .. } if req == "regime.unscreened"),
            "{:?}",
            baseline.findings["cond_referee::extra_fit"].disposition
        );
        let bypass_rule =
            run_cond("theory proposal extends trusted_base {\n  predict measured.gamma = 0\n}");
        assert!(
            matches!(&bypass_rule.findings["cond_referee::cond_fit"].disposition,
            Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), .. } if req == "regime.unscreened"),
            "{:?}",
            bypass_rule.findings["cond_referee::cond_fit"].disposition
        );
        let blocked = run(&canonical, candidate);
        let finding = &blocked.findings["referee::solar_fit"];
        assert!(matches!(&finding.disposition, Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(missing), ..
        } if missing == "regime.unscreened"));
        assert_eq!(
            finding.bridge_id.as_deref(),
            Some("ppn(proposal.native.omega)")
        );
        assert!(finding.assumptions.contains("regime.unscreened"));
        let unrestricted = run(
            &canonical.replace("  requires regime.unscreened\n", ""),
            candidate,
        );
        assert_ne!(blocked.ir_sha256, unrestricted.ir_sha256);
        for who in [
            candidate.replace(
                "  predict native.omega",
                "  assume regime.unscreened\n  predict native.omega",
            ),
            candidate.replace(
                "predict native.omega = omega",
                "predict native.omega = omega assuming regime.unscreened",
            ),
        ] {
            let report = run(&canonical, &who);
            assert!(matches!(&report.findings["referee::solar_fit"].disposition,
                Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), detail }
                if req == "regime.unscreened" && detail.contains("candidate grants carry no authority")));
        }
    }
}

#[cfg(test)]
mod backend_point_tests {
    use super::*;
    use crate::check::MemoryStore;
    use crate::domain::Disposition;

    #[test]
    fn numerical_discrepancy_is_not_a_parameter_to_fit() {
        let library = SourceFile::with_id(
            FileId(1),
            "lab.plumb",
            r#"
assumption regime.compressed : RegimeApproximation
role sample.summary : Dimensionless
role sample.direct : Dimensionless
inference summary : sample.summary = 1 +- 1 {
  conditioned on fit_model requires regime.compressed
}
measurement direct : sample.direct = 10 +- 1 {
  supersedes_for summary when not regime.compressed
}
scope laboratory {
  backend solver
  check probe: summary accept chi2 <= 4
}"#,
        );
        let modules = BTreeMap::from([("lab".into(), library)]);
        let audit = Audit {
            theory: "point",
            scope: "laboratory",
            witness: None,
            fixed: None,
            mode: AuditMode::BackendPoint,
        };
        for (range, outcome) in [
            ("[9,11]", "compared"),
            ("[1,2]", "conflict"),
            ("[1,11]", "unresolved"),
        ] {
            let file = SourceFile::new(
                "point.plumb",
                format!(
                    "theory point {{ r in {range}\n predict sample.direct = r\n predict sample.summary = 1 }}"
                ),
            );
            let prepared =
                crate::check::prepare(&[file], &modules, &MemoryStore::default(), Some(&audit))
                    .unwrap();
            let report = crate::check::check_with_lean_evidence(
                &prepared,
                &Default::default(),
                Some(&audit),
            );
            let finding = &report.findings["laboratory::probe"];
            assert_eq!(finding.disposition.class_key(), outcome, "{finding:?}");
            assert!(finding.measures.contains_key("supersession"));
            assert!(report.audit_summary.is_none());
        }

        let mut ambiguous = modules.clone();
        let src = ambiguous.get_mut("lab").unwrap();
        src.text.push_str("\nmeasurement other : sample.direct = 10 +- 1 {\n supersedes_for summary when not regime.compressed\n}");
        let file = SourceFile::new(
            "point.plumb",
            "theory point { r in [9,11]\n predict sample.direct = r\n predict sample.summary = 1 }",
        );
        let prepared =
            crate::check::prepare(&[file], &ambiguous, &MemoryStore::default(), Some(&audit))
                .unwrap();
        let report =
            crate::check::check_with_lean_evidence(&prepared, &Default::default(), Some(&audit));
        assert!(matches!(
            report.findings["laboratory::probe"].disposition,
            Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning,
                ..
            }
        ));
    }
}
