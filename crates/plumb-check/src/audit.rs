mod calibration;
mod contours;
mod controls;

use super::{ArtifactLookup, DeclaredJudges, Disposition, ElaboratedProgram, Finding};
use plumb_domain::{
    AssumptionLedger, ComparisonRecord, ConflictKind, EvidenceMethod, ExecutionState, ObligationId,
    Outcome, PremiseAdmissibility, RefusalReason, UnresolvedReason,
};
use plumb_evaluate::compare::consistency::free_parameters;
use plumb_evaluate::compare::{ComparisonMemo, Factors, combined_inputs, include_condition};
use plumb_evaluate::consistency::readers::{ReaderDomain, ReaderGoal, Reads};
use plumb_evaluate::consistency::{evaluate_joint_blocks, evaluate_joint_likelihood};
use plumb_evaluate::graph::{
    audit_observation, detect_aliased_data_leaves, observable_nuisance_sets, pin_overlap,
};
use plumb_evaluate::num::{q_canonical, q_from_str};
use plumb_evaluate::roles::{compare_plan, comparison_theory, constraint_parameters};
use plumb_stdlib::is_std_module;
use plumb_syntax::ast::{
    Binding, BindingValue, CmpOp, Expr, ExprKind, Ident, Import, ItemKind, Judge, Method, Module,
    Path, ReplacementBudget, ScopeEntry, Stage, is_alpha_cut, visit_names,
};
use plumb_syntax::diag::{Code, Diagnostic};
pub use plumb_syntax::ir::AuditMode;
use plumb_syntax::ir::{
    ObservableShape, ResolvedCompare, ResolvedProgram, ResolvedScope, SymbolId, symbol_id,
};
use plumb_syntax::parser::{UnitSymbols, replacement_budget_text};
use plumb_syntax::resolve::item_name;
use plumb_syntax::span::{FileId, SourceFile, Span, Spanned};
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

#[derive(Clone, Default)]
struct CheckInputs {
    paths: BTreeSet<String>,
    observations: BTreeSet<String>,
    nuisances: BTreeSet<SymbolId>,
    theory: Option<SymbolId>,
    constrained_parameters: BTreeSet<Span>,
    parameters: BTreeSet<Span>,
    variable_parameters: BTreeSet<Span>,
}

impl CheckInputs {
    fn observe(&mut self, program: &ElaboratedProgram, path: &Path) {
        let name = path.dotted();
        if self.paths.insert(name.clone()) {
            let observation = audit_observation(program, path);
            // Bounded terms are keyed by their declaring observation and local stage name.
            self.observations.insert(observation.symbol);
            self.observations.extend(observation.lineage.origins);
            let (included, shared) = observable_nuisance_sets(program, &name);
            self.nuisances.extend(included.into_keys());
            self.nuisances.extend(shared.into_keys());
        }
    }

    fn use_theory(
        &mut self,
        audit: &Audit<'_>,
        program: &ElaboratedProgram,
        compare: &ResolvedCompare,
        memo: &ComparisonMemo<'_>,
    ) {
        let p = &program.resolved;
        let Some(theory) = comparison_theory(p, compare) else {
            return;
        };
        self.theory = Some(symbol_id(p, &theory.name));
        if !p.bounded.is_empty()
            && let Some(Ok(plan)) = compare_plan(p, Some(program), compare)
        {
            for arm in plan
                .owners()
                .into_iter()
                .flat_map(|owner| plan.arms_of(owner))
            {
                self.nuisances.extend(
                    arm.shared
                        .iter()
                        .map(|s| symbol_id(p, &s.systematic.dotted())),
                );
            }
        }
        let all_parameters = || {
            theory
                .params
                .iter()
                .map(|param| param.name.text.clone())
                .collect()
        };
        let mut read = if compare.method.name.text == "exclusion_contour"
            && p.audit_comparisons.contains(&compare.name)
            && let [path] = compare.observed.as_slice()
            && p.observables.contains_key(&path.dotted())
            && let Some(Ok(plan)) = compare_plan(p, Some(program), compare)
            && plan.theory.is_some()
        {
            // An unproved prerequisite can stop an endpoint before the execution
            // footprint is recorded. Keep every possible dependency of its plan.
            let wanted = theory
                .params
                .iter()
                .map(|param| param.name.text.as_str())
                .collect();
            let fixed = BTreeMap::new();
            let domain = ReaderDomain::new(program, theory, &fixed, &wanted);
            let reads = Reads::for_observation(
                program,
                &plan,
                compare,
                memo,
                domain.as_ref(),
                ReaderGoal::Activity(&wanted),
            );
            if reads.deferred {
                reads.mentioned
            } else {
                reads.confirmed.union(&reads.uncertain).cloned().collect()
            }
        } else {
            memo.parameters_read(&compare.name)
                .unwrap_or_else(all_parameters)
        };
        let mut free = free_parameters(program, theory);
        if audit.mode == AuditMode::Search && audit.selects(p, compare) {
            if let Some(fixed) = audit.fixed {
                read.extend(fixed.keys().cloned());
                free.retain(|name| !fixed.contains_key(*name));
            }
        } else {
            // A standalone control can override even a singleton with its own `at` point.
            for binding in at_bindings(compare) {
                read.insert(binding.name.text.clone());
                free.insert(&binding.name.text);
            }
        }
        if let Some(local) = scalar_coordinates(program, compare) {
            read.retain(|name| !local.contains(name.as_str()));
        }
        let mut groups = constraint_parameters(p, theory);
        for group in &mut groups {
            group.retain(|name| free.contains(*name));
        }
        loop {
            let before = read.len();
            for group in &groups {
                if group.iter().any(|name| read.contains(*name)) {
                    read.extend(group.iter().map(|name| (*name).to_owned()));
                }
            }
            if read.len() == before {
                break;
            }
        }
        for param in &theory.params {
            let name = param.name.text.as_str();
            if groups.iter().any(|group| group.contains(name)) {
                self.constrained_parameters.insert(param.name.span);
            }
            if read.contains(name) {
                self.parameters.insert(param.name.span);
                if free.contains(name) {
                    self.variable_parameters.insert(param.name.span);
                }
            }
        }
    }

    fn overlaps(&self, program: &ElaboratedProgram, other: &Self) -> bool {
        !self.observations.is_disjoint(&other.observations)
            || !self.nuisances.is_disjoint(&other.nuisances)
            || !self.variable_parameters.is_disjoint(&other.parameters)
            || !self.parameters.is_disjoint(&other.variable_parameters)
            // Different descendants can restrict the same inherited coordinate differently.
            || (self.theory != other.theory
                && (!self.constrained_parameters.is_disjoint(&other.constrained_parameters)
                    || !self.constrained_parameters.is_disjoint(&other.parameters)
                    || !other.constrained_parameters.is_disjoint(&self.parameters)))
            || self.paths.iter().any(|left| {
                other.paths.iter().any(|right| {
                    pin_overlap(program, left, right).is_some()
                        || plumb_evaluate::graph::cross_covariance_source(program, left, right)
                            .is_some()
                })
            })
    }
}

fn at_bindings(compare: &ResolvedCompare) -> impl Iterator<Item = &Binding> {
    compare
        .judges
        .iter()
        .filter_map(|j| match &j.node {
            Judge::At(bindings) => Some(bindings),
            _ => None,
        })
        .flatten()
}

fn scalar_coordinates<'p>(
    program: &'p ElaboratedProgram,
    compare: &ResolvedCompare,
) -> Option<BTreeSet<&'p str>> {
    if at_bindings(compare).next().is_none() {
        return Some(BTreeSet::new());
    }
    let plan = compare_plan(&program.resolved, Some(program), compare)?.ok()?;
    Some(plan.scalar_coordinates())
}

fn bind_named_check(
    compare: &mut ResolvedCompare,
    judges: &[Spanned<Judge>],
    fixed: &BTreeMap<String, Expr>,
    mode: AuditMode,
) {
    let graph = compare.method.name.text == "consistency_graph";
    // Frozen bindings must agree with the audit. Keep them for the dimensional and domain checks.
    let bound: BTreeSet<_> = at_bindings(compare).map(|b| b.name.text.clone()).collect();
    for mut judge in judges.iter().cloned() {
        match &mut judge.node {
            Judge::At(bindings) => {
                bindings.retain_mut(|binding| {
                    if bound.contains(&binding.name.text) {
                        return false;
                    }
                    if mode == AuditMode::Search && !graph {
                        let Some(value) = fixed.get(&binding.name.text) else {
                            return false;
                        };
                        binding.value = BindingValue::Exact(value.clone());
                    }
                    true
                });
                if bindings.is_empty() {
                    continue;
                }
            }
            Judge::Witness(_) if graph => {}
            _ => continue,
        }
        compare.judges.push(judge);
    }
}

fn replacement_budgets<'a>(p: &'a ResolvedProgram, id: &str) -> Option<&'a [ReplacementBudget]> {
    let (scope, _) = id.rsplit_once("::")?;
    let scope = p.scopes.get(scope)?;
    scope.entries.iter().find_map(|entry| match &entry.node {
        ScopeEntry::AuditBlock {
            name, replacements, ..
        } if scope.block_id(&name.text) == id => Some(replacements.as_slice()),
        _ => None,
    })
}

/// The obligation a frozen scope entry instantiates.
fn scope_obligation(scope: &ResolvedScope, entry: &ScopeEntry) -> Option<String> {
    match entry {
        ScopeEntry::Policy(_) | ScopeEntry::Note { .. } => None,
        ScopeEntry::AuditBlock { name, .. } => Some(scope.block_id(&name.text)),
        ScopeEntry::Open { name, .. } | ScopeEntry::Obligation { target: name, .. } => {
            Some(name.dotted())
        }
    }
}

/// Every obligation the active scopes instantiate.
pub(super) fn scope_obligations(p: &ResolvedProgram) -> BTreeSet<String> {
    p.active_scopes()
        .flat_map(|scope| {
            scope
                .entries
                .iter()
                .filter_map(move |entry| scope_obligation(scope, &entry.node))
        })
        .collect()
}

/// Modules reached from the module that declares the frozen scope.
fn referee_modules<'a>(p: &'a ResolvedProgram, scope: &str) -> BTreeSet<&'a str> {
    let mut reached = BTreeSet::new();
    let owner = p.symbol_origins.get(scope);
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

/// Tier transitions indexed by the compressed observation.
type Routes<'p> = BTreeMap<SymbolId, BTreeMap<SymbolId, (&'p str, BTreeSet<SymbolId>)>>;

/// The referee-owned routes of `scope` under an audit, or every declared route without a scope.
fn routes<'a>(p: &'a ResolvedProgram, scope: Option<&str>) -> Routes<'a> {
    let mut routes = Routes::new();
    let referee = match scope {
        Some(_) if p.audit_scope.is_none() => return routes,
        Some(scope) => Some(referee_modules(p, scope)),
        None => None,
    };
    for obs in p.observables.values().filter(|o| {
        referee.as_ref().is_none_or(|referee| {
            !p.candidate_files.contains(&o.span.file)
                && p.symbol_origins
                    .get(&o.name)
                    .is_some_and(|(module, _)| referee.contains(module.as_str()))
        })
    }) {
        for stage in &obs.stages {
            if let Stage::Supersedes { target, unless } = &stage.node {
                let key = symbol_id(p, &obs.name);
                let (name, requirements) = routes
                    .entry(symbol_id(p, &target.dotted()))
                    .or_default()
                    .entry(key.clone())
                    .or_insert_with(|| (&obs.name, BTreeSet::new()));
                if obs.name == key.1 {
                    *name = &obs.name;
                }
                requirements.extend(
                    unless
                        .iter()
                        .map(|assumption| symbol_id(p, &assumption.dotted())),
                );
            }
        }
    }
    routes
}

pub(super) fn routing_premises(
    program: &ElaboratedProgram,
    scope: &str,
    roots: &[&str],
) -> Vec<BTreeSet<String>> {
    use plumb_evaluate::graph::{Node, Target, lineage};

    let p = &program.resolved;
    let routes = routes(p, Some(scope));
    let assumptions: BTreeMap<_, _> = p
        .assumptions
        .keys()
        .map(|name| (symbol_id(p, name), name))
        .collect();
    // A supersedable root may be replaced jointly with its dependents, which then carry its
    // ontology just as the routed check does; only a root that stays observed is direct.
    let fixed: Vec<_> = roots
        .iter()
        .copied()
        .filter(|root| !routes.contains_key(&symbol_id(p, root)))
        .collect();
    let mut pending = roots.to_vec();
    let mut seen = BTreeSet::new();
    let mut groups = Vec::new();
    while let Some(root) = pending.pop() {
        if !seen.insert(root) {
            continue;
        }
        let mut premises = BTreeSet::new();
        let mut direct = fixed.clone();
        direct.push(root);
        for target in lineage(program, &[root]) {
            let (_, carried) = plumb_evaluate::compare::carried_ontology(p, &direct, &target);
            premises.extend(carried.into_iter().map(|path| path.dotted()));
            let Target::Node(Node::Observable(name)) = target else {
                continue;
            };
            let id = symbol_id(p, &name);
            for stage in &p.observables[&name].stages {
                if let Stage::Conditioned { requires, .. } = &stage.node {
                    premises.extend(requires.iter().map(|path| path.dotted()));
                }
            }
            for (replacement, unless) in routes.get(&id).into_iter().flat_map(|c| c.values()) {
                pending.push(replacement);
                premises.extend(
                    unless
                        .iter()
                        .filter_map(|id| assumptions.get(id))
                        .cloned()
                        .cloned(),
                );
            }
        }
        if !premises.is_empty() {
            groups.push(premises);
        }
    }
    groups
}

/// Several observations supersede `from` for the revoked premises without a replacement budget
/// that runs them together, so the promotion stops there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AmbiguousPromotion {
    pub from: String,
    pub targets: Vec<String>,
}

impl AmbiguousPromotion {
    pub fn detail(&self) -> String {
        format!(
            "ambiguous promotion from `{}` to `{}`",
            self.from,
            self.targets.join("`, `")
        )
    }
}

/// How a model that revokes premises is promoted through `supersedes`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Promotion {
    /// The observations faced at each tier after the starting observation. A tier holds every
    /// observation that replaces the previous one jointly, as the audit router would.
    pub tiers: Vec<Vec<String>>,
    /// The first hop's targets, each with the revoked premises it routes around.
    pub first: Vec<(String, Vec<String>)>,
    pub ambiguous: Option<AmbiguousPromotion>,
}

/// Whether a scope declares a replacement budget naming every observation of `step`, so the
/// referee intends them to run together.
fn budgeted_anywhere(p: &ResolvedProgram, step: &Transition) -> bool {
    p.scopes
        .values()
        .flat_map(|scope| &scope.entries)
        .any(|entry| {
            let ScopeEntry::AuditBlock { replacements, .. } = &entry.node else {
                return false;
            };
            replacements.iter().any(|budget| {
                let members: BTreeSet<_> = budget
                    .observed
                    .iter()
                    .map(|path| symbol_id(p, &path.dotted()))
                    .collect();
                step.replacements.keys().all(|id| members.contains(id))
            })
        })
}

fn required_premises(program: &ElaboratedProgram, observations: &[String]) -> BTreeSet<SymbolId> {
    use plumb_evaluate::graph::{Node, Target, lineage};
    let p = &program.resolved;
    let roots: Vec<&str> = observations.iter().map(String::as_str).collect();
    lineage(program, &roots)
        .into_iter()
        .filter_map(|target| match target {
            Target::Node(Node::Observable(name)) => Some(name),
            _ => None,
        })
        .flat_map(|name| &p.observables[&name].stages)
        .flat_map(|stage| match &stage.node {
            Stage::Conditioned { requires, .. } => requires.as_slice(),
            _ => &[],
        })
        .map(|path| symbol_id(p, &path.dotted()))
        .collect()
}

/// The tiers a model that revokes `premises` at `observation` of `block` is promoted through by
/// `supersedes`, ending where no revoked premise is required or no deeper tier exists. Each hop
/// replaces an observation exactly as the audit router would; under an audit only the referee's
/// routes and the block's replacement budgets count.
pub fn promotion_chain(
    program: &ElaboratedProgram,
    scope: Option<&str>,
    block: &str,
    observation: &str,
    premises: &[String],
) -> Promotion {
    let p = &program.resolved;
    let routes = routes(p, scope);
    let budgets = scope.and_then(|_| replacement_budgets(p, block));
    let mut promotion = Promotion::default();
    let mut tier = vec![observation.to_owned()];
    let mut missing: BTreeMap<String, Vec<&str>> = BTreeMap::from([(
        observation.to_owned(),
        premises.iter().map(String::as_str).collect(),
    )]);
    loop {
        let mut next = Vec::new();
        let mut moved = false;
        for member in &tier {
            let step = missing.get(member).and_then(|revoked| {
                Transition::of(
                    p,
                    routes.get(&symbol_id(p, member)),
                    revoked.iter().copied(),
                )
            });
            let Some(step) = step else {
                next.push(member.clone());
                continue;
            };
            let targets = step.targets();
            if promotion.first.is_empty() {
                promotion.first = targets
                    .iter()
                    .map(|(name, revoked)| {
                        (
                            name.clone(),
                            revoked.iter().map(|r| (*r).to_owned()).collect(),
                        )
                    })
                    .collect();
            }
            let budgeted = match budgets {
                Some(budgets) => !budgets.is_empty(),
                None => budgeted_anywhere(p, &step),
            };
            if step.ambiguous(budgeted) {
                promotion.ambiguous = Some(AmbiguousPromotion {
                    from: member.clone(),
                    targets: targets.into_iter().map(|(name, _)| name).collect(),
                });
                return promotion;
            }
            moved = true;
            next.extend(targets.into_iter().map(|(name, _)| name));
        }
        next.sort_unstable();
        next.dedup();
        // Preflight (P0330) refuses supersession cycles; a repeated tier still ends the walk.
        if !moved || promotion.tiers.contains(&next) {
            return promotion;
        }
        let revoked: BTreeSet<&str> = missing.values().flatten().copied().collect();
        missing = next
            .iter()
            .map(|member| {
                let required = required_premises(program, std::slice::from_ref(member));
                let still: Vec<&str> = revoked
                    .iter()
                    .copied()
                    .filter(|premise| required.contains(&symbol_id(p, premise)))
                    .collect();
                (member.clone(), still)
            })
            .filter(|(_, still)| !still.is_empty())
            .collect();
        tier = next.clone();
        promotion.tiers.push(next);
        if missing.is_empty() {
            return promotion;
        }
    }
}

pub(super) fn supersedable_observations(p: &ResolvedProgram, scope: &str) -> BTreeSet<SymbolId> {
    routes(p, Some(scope)).into_keys().collect()
}

fn route_dependencies(program: &ElaboratedProgram, cmp: &ResolvedCompare) -> BTreeSet<String> {
    let mut deps = plumb_evaluate::graph::compare_upstreams(program, cmp);
    if program
        .resolved
        .assumptions
        .values()
        .any(|a| a.discharging_claim().is_some())
    {
        deps.extend(
            plumb_evaluate::ledger::collect_compare_ledger(program, cmp)
                .assumptions
                .keys()
                .filter_map(|name| {
                    Some(
                        program
                            .resolved
                            .assumptions
                            .get(name)?
                            .discharging_claim()?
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
    let mut predecessors = BTreeMap::new();
    let mut scope_routes = BTreeMap::new();
    for cmp in p
        .compares
        .values()
        .filter(|c| replacement_budgets(p, &c.name).is_some())
    {
        let (scope, _) = cmp
            .name
            .rsplit_once("::")
            .expect("audit block names include the scope");
        let routes = scope_routes
            .entry(scope)
            .or_insert_with(|| routes(p, Some(scope)));
        let mut todo: Vec<_> = cmp.observed.iter().map(Path::dotted).collect();
        let mut seen = BTreeSet::new();
        while let Some(name) = todo.pop() {
            for (replacement, _) in routes
                .get(&symbol_id(p, &name))
                .into_iter()
                .flat_map(|choices| choices.values())
            {
                let replacement = *replacement;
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
    p: &ResolvedProgram,
    budgets: &'a [ReplacementBudget],
    observed: &[Path],
) -> Result<&'a ReplacementBudget, String> {
    let names: BTreeSet<_> = observed
        .iter()
        .map(|path| symbol_id(p, &path.dotted()))
        .collect();
    let mut applicable = budgets
        .iter()
        .map(|budget| {
            let members: BTreeSet<_> = budget
                .observed
                .iter()
                .map(|path| symbol_id(p, &path.dotted()))
                .collect();
            (budget, members)
        })
        .filter(|(_, members)| members.is_subset(&names));
    let group = observed
        .iter()
        .map(Path::dotted)
        .collect::<Vec<_>>()
        .join(", ");
    let (budget, members) = applicable.next().ok_or_else(|| {
        format!("the referee scope must supply a replacement budget for the routed block [{group}]")
    })?;
    if applicable.next().is_some() {
        return Err(format!("competing replacement budgets apply to [{group}]"));
    }
    if budget.observed.len() != members.len() {
        return Err(format!(
            "the replacement budget repeats an observation in [{group}]"
        ));
    }
    if members != names {
        return Err(format!(
            "the replacement budget must cover the complete routed block [{group}]"
        ));
    }
    Ok(budget)
}

fn chi2_cut(expr: &Expr) -> Option<(&Path, CmpOp, &Expr)> {
    let ExprKind::Chain { first, links } = &expr.kind else {
        return None;
    };
    let [(op, rhs)] = links.as_slice() else {
        return None;
    };
    let (statistic, op, bound) = match op {
        CmpOp::Le | CmpOp::Lt => (first.as_ref(), *op, rhs),
        CmpOp::Ge => (rhs, CmpOp::Le, first.as_ref()),
        CmpOp::Gt => (rhs, CmpOp::Lt, first.as_ref()),
        CmpOp::Eq | CmpOp::Ne => return None,
    };
    let ExprKind::Name(statistic) = &statistic.kind else {
        return None;
    };
    let is_chi2 = |path: &Path| {
        let name = path.dotted();
        name == "chi2" || name.ends_with(".chi2")
    };
    let mut statistic_bound = false;
    visit_names(bound, &mut |path| statistic_bound |= is_chi2(path));
    (is_chi2(statistic) && !statistic_bound).then_some((statistic, op, bound))
}

fn named_cut<'a>(
    p: &ResolvedProgram,
    observed: &[Path],
    judge: &'a Judge,
) -> Option<(SymbolId, CmpOp, &'a Expr)> {
    let Judge::Accept(expr) = judge else {
        return None;
    };
    let (statistic, op, bound) = chi2_cut(expr)?;
    let id = symbol_id(p, statistic.dotted().strip_suffix(".chi2")?);
    observed
        .iter()
        .any(|path| symbol_id(p, &path.dotted()) == id)
        .then_some((id, op, bound))
}

fn statistic_cut(statistic: Path, op: CmpOp, bound: &Expr, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Chain {
            first: Box::new(Expr {
                span: statistic.span,
                kind: ExprKind::Name(statistic),
            }),
            links: vec![(op, bound.clone())],
        },
        span,
    }
}

fn evaluate_scope_compare(
    p: &ResolvedProgram,
    compare: &ResolvedCompare,
    evaluate: impl Fn(&ResolvedCompare) -> Finding,
) -> Finding {
    let named = |judge| named_cut(p, &compare.observed, judge);
    let point_graph =
        p.is_point_comparison(&compare.name) && compare.method.name.text == "consistency_graph";
    if (!point_graph && compare.method.name.text != "bounded_gaussian")
        || !compare
            .judges
            .iter()
            .any(|judge| named(&judge.node).is_some())
    {
        return evaluate(compare);
    }
    if p.audit_mode != AuditMode::BackendPoint {
        let mut likelihood = compare.clone();
        likelihood.method.name.text = "bounded_gaussian".into();
        likelihood.scope_alpha = None;
        likelihood
            .judges
            .retain(|judge| !matches!(judge.node, Judge::Accept(_)));
        if point_graph {
            // A refused declaration cannot supply a likelihood with its cuts stripped.
            let certified = evaluate(compare);
            if !matches!(certified.disposition, Disposition::Evaluated { .. }) {
                return certified;
            }
            return with_fixed_likelihood(evaluate(&likelihood), || certified);
        }
        let mut certified = compare.clone();
        certified.method.name.text = "consistency_graph".into();
        return with_fixed_likelihood(evaluate(&likelihood), || evaluate(&certified));
    }
    let mut joint = compare.clone();
    joint
        .judges
        .retain(|judge| named_cut(p, &compare.observed, &judge.node).is_none());
    let mut finding = evaluate(&joint);
    if !matches!(finding.disposition, Disposition::Evaluated { .. }) {
        return finding;
    }
    let rank = |disposition: &Disposition| match disposition {
        Disposition::Evaluated {
            outcome: Outcome::Conflict { .. },
        } => 4,
        Disposition::Blocked { .. } | Disposition::Unassessed { .. } => 3,
        Disposition::Evaluated {
            outcome: Outcome::Unresolved { .. } | Outcome::NonIdentifiable { .. },
        } => 2,
        Disposition::Evaluated {
            outcome: Outcome::SystematicsLimited { .. },
        } => 1,
        _ => 0,
    };
    let mut limited = usize::from(rank(&finding.disposition) == 1);
    for observed in &compare.observed {
        let name = observed.dotted();
        let id = symbol_id(p, &name);
        let cuts = compare
            .judges
            .iter()
            .filter_map(|judge| {
                let (target, op, bound) = named(&judge.node)?;
                if target != id {
                    return None;
                }
                Some(Spanned {
                    span: judge.span,
                    node: Judge::Accept(statistic_cut(
                        Path::named("chi2", judge.span),
                        op,
                        bound,
                        judge.span,
                    )),
                })
            })
            .collect::<Vec<_>>();
        if cuts.is_empty() {
            continue;
        }
        let mut single = joint.clone();
        single.method.name.text = "bounded_gaussian".into();
        single.scope_alpha = None;
        single.observed = vec![observed.clone()];
        single
            .judges
            .retain(|judge| !matches!(judge.node, Judge::Accept(_)));
        single.judges.extend(cuts);
        let cut = evaluate(&single);
        if let (Some(inputs), Some(extra)) =
            (&mut finding.comparison_inputs, &cut.comparison_inputs)
        {
            include_condition(inputs, &name, &extra.conditions_sha256);
        }
        if let Some(value) = cut.measures.get("chi2") {
            finding
                .measures
                .insert(format!("{name}.chi2"), value.clone());
        }
        let cut_rank = rank(&cut.disposition);
        limited += usize::from(cut_rank == 1);
        if cut_rank > rank(&finding.disposition) {
            finding.assumptions.extend_from(&cut.assumptions);
            finding.execution = cut.execution;
            finding.disposition = cut.disposition;
        }
    }
    // Separate marginal checks cannot supply a common nuisance point.
    let shared = compare.observed.len() > 1
        && finding
            .active_biases
            .iter()
            .any(|bias| bias.contains(".shared."));
    if rank(&finding.disposition) <= 1 && (limited > 1 || shared) {
        finding.disposition = Disposition::Evaluated {
            outcome: Outcome::Unresolved {
                reason: UnresolvedReason::BoundTooLoose,
                detail:
                    "cannot certify a common point for the backend block's named and joint cuts"
                        .into(),
            },
        };
    }
    finding
}

/// One supersession hop: the observations that replace one observation whose model withholds some
/// premises, each with the withheld premises it routes around.
struct Transition<'a, 'm> {
    replacements: BTreeMap<SymbolId, (&'a str, Vec<&'m str>)>,
    premises: Vec<&'m str>,
    /// Some withheld premise is routed around by only part of the replacements.
    competing: bool,
}

impl<'a, 'm> Transition<'a, 'm> {
    fn of(
        p: &ResolvedProgram,
        alternatives: Option<&BTreeMap<SymbolId, (&'a str, BTreeSet<SymbolId>)>>,
        missing: impl IntoIterator<Item = &'m str>,
    ) -> Option<Self> {
        let missing: Vec<&'m str> = missing.into_iter().collect();
        let mut by_requirement = BTreeMap::<&'m str, BTreeSet<SymbolId>>::new();
        let mut replacements = BTreeMap::new();
        for (replacement, (name, unless)) in alternatives.into_iter().flatten() {
            let revoked: Vec<&'m str> = missing
                .iter()
                .copied()
                .filter(|req| unless.contains(&symbol_id(p, req)))
                .collect();
            for req in &revoked {
                by_requirement
                    .entry(req)
                    .or_default()
                    .insert(replacement.clone());
            }
            if !revoked.is_empty() {
                replacements.insert(replacement.clone(), (*name, revoked));
            }
        }
        if replacements.is_empty() {
            return None;
        }
        let competing = by_requirement
            .values()
            .any(|group| group.len() != replacements.len());
        Some(Self {
            replacements,
            premises: by_requirement.into_keys().collect(),
            competing,
        })
    }

    /// Without a replacement budget, a hop is ambiguous when its replacements compete or when
    /// several observations would have to run together.
    fn ambiguous(&self, budgeted: bool) -> bool {
        !budgeted && (self.competing || self.replacements.len() > 1)
    }

    fn names(&self) -> Vec<&'a str> {
        let mut names: Vec<_> = self.replacements.values().map(|(name, _)| *name).collect();
        names.sort_unstable();
        names
    }

    fn targets(&self) -> Vec<(String, Vec<&'m str>)> {
        let mut targets: Vec<_> = self
            .replacements
            .values()
            .map(|(name, revoked)| ((*name).to_owned(), revoked.clone()))
            .collect();
        targets.sort();
        targets
    }
}

/// Replaces each observation of `compare` whose conditioning requirements the candidate does not
/// meet with the referee observations declaring `supersedes` it.
fn supersede(
    program: &ElaboratedProgram,
    budgets: &[ReplacementBudget],
    compare: &ResolvedCompare,
    finding: &Finding,
    applied: &mut BTreeMap<SymbolId, BTreeSet<SymbolId>>,
) -> Result<Option<(ResolvedCompare, Vec<String>)>, String> {
    let p = &program.resolved;
    let (scope, _) = compare.name.rsplit_once("::").expect("scope block name");
    let alternatives = routes(p, Some(scope));
    let calibrated_only = compare.scope_alpha.is_some()
        && !compare
            .judges
            .iter()
            .any(|j| matches!(j.node, Judge::Accept(_)));
    let mut transitions = BTreeMap::new();
    for path in &compare.observed {
        let target = path.dotted();
        let Some(missing) = finding
            .measures
            .get(&format!("conditioning.missing.{target}"))
            .and_then(plumb_domain::Measure::as_str)
        else {
            continue;
        };
        let id = symbol_id(p, &target);
        if let Some(step) = Transition::of(p, alternatives.get(&id), missing.split(',')) {
            transitions.insert(id, step);
        }
    }
    if transitions.is_empty() {
        return Ok(None);
    }
    // Keep a target introduced by this hop live so its intermediate group faces its own cut.
    let incoming: BTreeSet<_> = transitions
        .values()
        .flat_map(|step| step.replacements.keys().cloned())
        .collect();
    transitions.retain(|target, _| !incoming.contains(target));
    if transitions.is_empty() {
        return Err("supersession cycle among the routed observations".into());
    }
    let mut seen: BTreeSet<_> = compare
        .observed
        .iter()
        .map(|path| symbol_id(p, &path.dotted()))
        .filter(|id| !transitions.contains_key(id))
        .collect();
    let mut observed = Vec::new();
    let mut notes = Vec::new();
    let mut needs_budget = false;
    for path in &compare.observed {
        let target = path.dotted();
        let id = symbol_id(p, &target);
        let Some(step) = transitions.get(&id) else {
            observed.push(path.clone());
            continue;
        };
        let mut pending: Vec<_> = step.replacements.keys().collect();
        let mut visited = BTreeSet::new();
        while let Some(next) = pending.pop() {
            if *next == id {
                return Err(format!(
                    "supersession cycle returns to observation `{target}`"
                ));
            }
            if visited.insert(next) {
                pending.extend(applied.get(next).into_iter().flatten());
            }
        }
        applied
            .entry(id)
            .or_default()
            .extend(step.replacements.keys().cloned());
        needs_budget |= step.ambiguous(false);
        needs_budget |= !calibrated_only
            && !matches!(
                program.observable_shapes.get(&target),
                Some(ObservableShape::Scalar { .. })
            );
        let names = step.names();
        notes.push(format!(
            "{target} -> {} when not {}",
            names.join(","),
            step.premises.join(","),
        ));
        for name in names {
            if seen.insert(symbol_id(p, name)) {
                observed.push(Path::named(name, path.span));
            } else {
                needs_budget = true;
            }
        }
    }
    needs_budget |= p.audit_mode == AuditMode::BackendPoint
        && (compare.observed.len() != 1 || observed.len() != 1);
    let mut roles = BTreeSet::new();
    needs_budget |= !calibrated_only && observed.iter().any(|path| {
        !matches!(program.observable_shapes.get(&path.dotted()),
            Some(ObservableShape::Scalar { role, .. }) if roles.insert(p.canonical_role(role).unwrap_or(role)))
    });
    let named = |judge| named_cut(p, &compare.observed, judge);
    needs_budget |= compare
        .judges
        .iter()
        .any(|j| named(&j.node).is_some_and(|(id, _, _)| transitions.contains_key(&id)));
    let mut next = compare.clone();
    next.observed = observed;
    if let Some((target, _)) = transitions
        .iter()
        .find(|(_, step)| step.ambiguous(!budgets.is_empty()))
    {
        let target = &target.1;
        return Err(format!(
            "ambiguous supersession for `{target}`: declare one replacement budget for the complete group if the observations are intended to run together"
        ));
    }
    if needs_budget || !budgets.is_empty() {
        let budget = select_replacement_budget(p, budgets, &next.observed)?;
        if compare.judges.iter().any(|judge| {
            matches!(&judge.node, Judge::Accept(expr)
                if !chi2_cut(expr).is_some_and(|(statistic, _, _)| statistic.dotted() == "chi2")
                    && named(&judge.node).is_none())
        }) {
            return Err(
                "cannot replace the budget of a block with an unrecognized acceptance cut".into(),
            );
        }
        notes.push(replacement_budget_text(budget));
        next.scope_alpha = None;
        next.judges.retain(|judge| {
            !matches!(judge.node, Judge::Accept(_))
                || named_cut(p, &compare.observed, &judge.node)
                    .is_some_and(|(id, _, _)| !transitions.contains_key(&id))
        });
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
    memo: &ComparisonMemo,
    factors: &Factors,
    routed: &mut Routed,
) -> Finding {
    let p = &program.resolved;
    let evaluate = |c: &ResolvedCompare| {
        super::evaluate_with_discharged_premises(program, c, findings, memo, factors)
    };
    let budgets = replacement_budgets(p, &compare.name);
    if budgets.is_none() && !p.is_point_comparison(&compare.name) {
        return evaluate(compare);
    }
    let mut finding = evaluate_scope_compare(p, compare, evaluate);
    let mut current = compare.clone();
    let mut applied = BTreeMap::new();
    let mut notes = Vec::new();
    while let Some(budgets) = budgets
        && let Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(missing),
            ..
        } = &finding.disposition
    {
        let (next, note) = match supersede(program, budgets, &current, &finding, &mut applied) {
            Ok(Some(route)) => route,
            Ok(None) => break,
            Err(detail) => {
                finding
                    .measures
                    .insert("supersession.refused".into(), detail.clone().into());
                finding.disposition = Disposition::Blocked {
                    reason: RefusalReason::IncompatibleConditioning,
                    blocked_by: Some(missing.clone()),
                    detail,
                };
                break;
            }
        };
        notes.extend(note);
        finding = evaluate_routed_block(program, &next, findings, memo, factors);
        current = next;
    }
    if p.audit_mode == AuditMode::BackendPoint
        && matches!(finding.disposition, Disposition::Evaluated { .. })
        && let Some(Ok(plan)) = plumb_evaluate::roles::compare_plan(p, Some(program), &current)
        && let Some(theory) = plan.theory
    {
        let read = plan.parameters_read();
        let mut quantities: Vec<_> = theory
            .params
            .iter()
            .filter(|p| p.backend.is_some() && read.contains(p.name.text.as_str()))
            .map(|p| plumb_syntax::lower::declared_binding(&p.name.text))
            .collect();
        quantities.dedup();
        if !quantities.is_empty() {
            finding
                .measures
                .insert("backend.bindings".into(), quantities.join(",").into());
            finding
                .measures
                .insert("trust".into(), "backend_evaluated".into());
            finding.measures.insert("tier".into(), "T3".into());
        }
    }
    if !notes.is_empty() {
        finding
            .measures
            .insert("supersession".into(), notes.join("; ").into());
        routed.insert(compare.name.clone(), current);
    }
    finding
}

pub(super) fn evaluate_routed_block(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    findings: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo,
    factors: &Factors,
) -> Finding {
    let deps = route_dependencies(program, compare);
    let (upstream, blocker) = super::upstream_evidence(
        program,
        &compare.name,
        Some(compare),
        factors,
        &deps,
        findings,
    );
    let mut finding = if let Some(blocker) = blocker {
        let ledger = plumb_evaluate::ledger::collect_compare_ledger(program, compare);
        super::blocked_upstream(&compare.name, ledger, blocker)
    } else {
        evaluate_scope_compare(&program.resolved, compare, |c| {
            super::evaluate_with_discharged_premises(program, c, findings, memo, factors)
        })
    };
    finding.assumptions.extend_from(&upstream);
    finding
}

fn with_fixed_likelihood(likelihood: Finding, certify: impl FnOnce() -> Finding) -> Finding {
    if !matches!(likelihood.disposition, Disposition::Evaluated { .. }) {
        return likelihood;
    }
    let mut certified = certify();
    if certified.disposition.class_key() == "compared" {
        certified.disposition = likelihood.disposition;
    }
    for key in ["chi2", "chi2.hi"] {
        certified.measures.remove(key);
    }
    certified.measures.extend(likelihood.measures);
    certified
}

#[doc(hidden)]
pub struct Audit<'a> {
    pub theory: &'a str,
    pub scope: &'a str,
    pub witness: Option<&'a BTreeMap<String, String>>,
    pub fixed: Option<&'a BTreeMap<String, String>>,
    pub mode: AuditMode,
}

fn diagnostic(code: Code, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::syntax_error(code, span, message, code.explanation())
}

pub(super) fn resolve_referee(
    library: &BTreeMap<String, Module>,
    import: Import,
    artifacts: ArtifactLookup<'_>,
) -> (ResolvedProgram, Vec<Diagnostic>) {
    let referee = Module {
        study: None,
        groups: Vec::new(),
        imports: vec![import],
        items: vec![],
        comments: vec![],
        unit_uses: vec![],
        holes: vec![],
    };
    plumb_syntax::resolve::resolve_with_witness(
        &[referee],
        library,
        &BTreeSet::new(),
        &mut BTreeMap::new(),
        None,
        artifacts,
        &BTreeSet::new(),
    )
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

pub(super) fn scope_owners(library: &BTreeMap<String, Module>, scope: &str) -> Vec<String> {
    library
        .iter()
        .filter(|(_, module)| {
            module.items.iter().any(
                |it| matches!(&it.kind, ItemKind::Scope { name, .. } if name.dotted() == scope),
            )
        })
        .map(|(owner, _)| owner.clone())
        .collect()
}

impl Audit<'_> {
    // The full domain belongs to each theory, including independent controls
    // and counterfactual baselines. Projecting out unused parameters is sound
    // only after every declared interval has been checked.
    pub(super) fn check_required_domains(
        &self,
        program: &ElaboratedProgram,
        obligations: &[String],
    ) -> Result<(), Vec<Diagnostic>> {
        let p = &program.resolved;
        let controls = obligations
            .iter()
            .filter_map(|id| p.compares.get(id))
            .filter_map(|compare| comparison_theory(p, compare));
        let baselines = p
            .active_scopes()
            .filter_map(|scope| super::audit_summary::scope_baseline(p, scope));
        let mut checked = BTreeSet::from([symbol_id(p, self.theory)]);
        for theory in controls.chain(baselines) {
            if !checked.insert(symbol_id(p, &theory.name)) {
                continue;
            }
            plumb_evaluate::consistency::check_parameter_bounds(
                program,
                &theory.name,
                &BTreeMap::new(),
            )
            .map_err(|error| vec![*error])?;
        }
        Ok(())
    }

    pub(super) fn selects(&self, p: &ResolvedProgram, compare: &ResolvedCompare) -> bool {
        comparison_theory(p, compare)
            .is_some_and(|t| symbol_id(p, &t.name) == symbol_id(p, self.theory))
    }

    // The joint kernel uses one model and one set of bindings. check_domain has
    // matched every selected parameter binding to the audit, but a named prediction
    // or an observation's scalar coordinate can change just that comparison.
    fn search_block(&self, program: &ElaboratedProgram, compare: &ResolvedCompare) -> bool {
        let p = &program.resolved;
        self.mode == AuditMode::Search
            && compare.method.name.text == "consistency_graph"
            && matches!(&compare.model.kind, ExprKind::Name(path) if p.theories.contains_key(&path.dotted()))
            && scalar_coordinates(program, compare).is_some_and(|local| local.is_empty())
            && at_bindings(compare).all(|binding| {
                p.theories[self.theory]
                    .params
                    .iter()
                    .any(|param| param.name.text == binding.name.text)
            })
    }

    // Independent minima can establish feasibility without certifying a proposed
    // joint assignment. The names alone do not identify inherited coordinates.
    pub(super) fn matches_control_points(
        &self,
        p: &ResolvedProgram,
        source: &Finding,
        findings: &BTreeMap<String, Finding>,
    ) -> bool {
        let candidate = &p.theories[self.theory];
        p.audit_obligation_scopes.keys().all(|id| {
            if p.audit_comparisons.contains(id) {
                return true;
            }
            let Some(control) = p.compares.get(id).and_then(|cmp| comparison_theory(p, cmp)) else {
                return true;
            };
            candidate.params.iter().all(|param| {
                let Some(shared) = control
                    .params
                    .iter()
                    .find(|other| other.name.span == param.name.span)
                else {
                    return true;
                };
                let Some(control) = findings.get(id) else {
                    return false;
                };
                let here = format!("witness.{}", param.name.text);
                let there = format!("witness.{}", shared.name.text);
                match (source.measures.get(&here), control.measures.get(&there)) {
                    (None, None) => true,
                    (Some(a), Some(b)) if a == b => source
                        .measures
                        .get(&format!("{here}.unit"))
                        .is_some_and(|unit| {
                            control.measures.get(&format!("{there}.unit")) == Some(unit)
                        }),
                    _ => false,
                }
            })
        })
    }

    // A passing contour removes its predicate from the search. Its certificate still
    // assumes the candidate's box, fixed coordinates and restrictions.
    fn control_restricts_domain(
        &self,
        program: &ElaboratedProgram,
        id: &str,
        inputs: &CheckInputs,
    ) -> bool {
        let p = &program.resolved;
        if self.mode != AuditMode::Search
            || p.audit_comparisons.is_empty()
            || p.audit_comparisons.contains(id)
        {
            return false;
        }
        let Some(compare) = p.compares.get(id) else {
            return false;
        };
        let Some(control) = comparison_theory(p, compare) else {
            return false;
        };
        let candidate = &p.theories[self.theory];
        let restrictions = constraint_parameters(p, candidate);
        candidate.params.iter().any(|param| {
            let span = param.name.span;
            let name = param.name.text.as_str();
            if !inputs.parameters.contains(&span) && !inputs.constrained_parameters.contains(&span)
            {
                return false;
            }
            self.fixed.is_some_and(|fixed| fixed.contains_key(name))
                || restrictions.iter().any(|group| group.contains(name))
                || at_bindings(compare).any(|binding| {
                    if !control.params.iter().any(|other| {
                        other.name.span == span && other.name.text == binding.name.text
                    }) {
                        return false;
                    }
                    // A standalone point may lie outside its inherited box. If the
                    // candidate leaves this coordinate free, a certified interior
                    // or boundary point supplies a feasible value for it.
                    let BindingValue::Exact(point) = &binding.value else {
                        return true;
                    };
                    param.bounds.is_none()
                        || plumb_evaluate::consistency::check_parameter_bounds(
                            program,
                            self.theory,
                            &BTreeMap::from([(name.to_owned(), point.clone())]),
                        )
                        .is_err()
                })
        })
    }

    pub(super) fn prepare(
        &self,
        entries: &mut [Module],
        library: &BTreeMap<String, Module>,
        candidate_files: &mut BTreeSet<FileId>,
        referee_symbols: &mut BTreeSet<SymbolId>,
        (witness, fixed): (&mut BTreeMap<String, Expr>, &mut BTreeMap<String, Expr>),
        artifacts: ArtifactLookup<'_>,
    ) -> Vec<Diagnostic> {
        let span = Span::new(FileId(0), 0, 0);
        let mut diags = Vec::new();
        let refs = scope_owners(library, self.scope);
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
                    let corrected = match name.split_once('.') {
                        Some((family, "cand")) => format!("{family}.cand.premise"),
                        Some((family, rest)) => format!("{family}.cand.{rest}"),
                        None => format!("candidate.cand.{name}"),
                    };
                    diags.push(Diagnostic::syntax_error(
                        Code::CandidateAssumptionNamespace,
                        path.span,
                        format!(
                            "candidate assumption `{name}` needs a `<family>.cand.<name>` path"
                        ),
                        format!(
                            "rename `{name}` to `{corrected}` in the declaration and its references"
                        ),
                    ));
                }
                if !matches!(
                    item.kind,
                    ItemKind::Assumption { .. }
                        | ItemKind::AssumptionBundle { .. }
                        | ItemKind::Mixin { .. }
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
                    || plumb_syntax::resolve::is_prelude_symbol(&name)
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
                            || plumb_syntax::resolve::is_prelude_symbol(&alias.text))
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
        let (referee, diags) = resolve_referee(library, import.clone(), artifacts);
        if !diags.is_empty() {
            return diags;
        }
        referee_symbols.extend(referee.symbol_origins.into_values());
        let Some(entry) = entries.first_mut() else {
            return vec![diagnostic(
                Code::ExpectedItem,
                span,
                "expected a candidate module",
            )];
        };
        entry.imports.push(import);
        let symbols = UnitSymbols::from_units(&referee.units);
        let mut diags = self.parse_inputs(&symbols, witness, fixed);
        for name in fixed.keys() {
            if witness.contains_key(name) {
                diags.push(Diagnostic::syntax_error(
                    Code::DuplicateDefinition,
                    fixed[name].span,
                    format!("parameter `{name}` cannot be passed in both --fix and --witness"),
                    "Keep the parameter in `--fix` to hold it at that value, or in `--witness` to start the search there.",
                ));
            }
        }
        diags
    }

    fn inputs(&self) -> impl Iterator<Item = (bool, &str, SourceFile)> {
        let entries = self
            .witness
            .into_iter()
            .flatten()
            .map(|pair| (false, pair))
            .chain(self.fixed.into_iter().flatten().map(|pair| (true, pair)));
        entries.enumerate().map(|(index, (fixed, (name, text)))| {
            let prefix = if fixed { "fix" } else { "witness" };
            let file = SourceFile::with_id(
                FileId(u32::MAX - index as u32),
                format!("{prefix}.{name}"),
                text,
            );
            (fixed, name.as_str(), file)
        })
    }

    /// The expression strings inside the witness and fixed-value maps are separate sources.
    pub fn input_sources(&self) -> impl Iterator<Item = SourceFile> {
        self.inputs().map(|(_, _, file)| file)
    }

    pub(super) fn parse_inputs(
        &self,
        symbols: &UnitSymbols,
        witness: &mut BTreeMap<String, Expr>,
        fixed: &mut BTreeMap<String, Expr>,
    ) -> Vec<Diagnostic> {
        let mut diags = Vec::new();
        for (is_fixed, name, file) in self.inputs() {
            let (body, errors) = symbols.parse_complete_expr(&file);
            diags.extend(errors);
            let values = if is_fixed { &mut *fixed } else { &mut *witness };
            values.insert(name.to_owned(), body);
        }
        diags
    }

    pub(super) fn instantiate(
        &self,
        p: &mut ResolvedProgram,
        witness: &BTreeMap<String, Expr>,
        fixed: &BTreeMap<String, Expr>,
        mut declared_judges: Option<&mut DeclaredJudges>,
    ) -> Vec<Diagnostic> {
        p.audit_mode = self.mode;
        p.audit_scope = Some(self.scope.to_owned());
        p.audit_theory = Some(self.theory.to_owned());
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
        } else if self.mode == AuditMode::Parity || self.witness.is_some() || self.fixed.is_some() {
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
        let scopes: Vec<_> = p
            .scope_closure(self.scope)
            .into_iter()
            .map(|name| p.scopes[name].clone())
            .collect();
        p.entry_obligations.clear();
        p.audit_comparisons.clear();
        p.audit_obligation_scopes.clear();
        for scope in scopes {
            for entry in &scope.entries {
                let Some(id) = scope_obligation(&scope, &entry.node) else {
                    continue;
                };
                match &entry.node {
                    ScopeEntry::Policy(_) | ScopeEntry::Note { .. } => {}
                    ScopeEntry::AuditBlock {
                        name,
                        observed,
                        accept,
                        ..
                    } => {
                        let span = entry.span;
                        let mut judges = judges.clone();
                        judges.extend(accept.iter().filter(|e| !is_alpha_cut(e)).map(|expr| {
                            let cut = chi2_cut(expr).map_or_else(
                                || expr.clone(),
                                |(statistic, op, bound)| {
                                    statistic_cut(statistic.clone(), op, bound, expr.span)
                                },
                            );
                            Spanned {
                                node: Judge::Accept(cut),
                                span: expr.span,
                            }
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
                                scope_alpha: scope
                                    .alpha()
                                    .filter(|_| accept.iter().any(is_alpha_cut))
                                    .map(str::to_owned),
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
                    }
                    ScopeEntry::Open { .. } | ScopeEntry::Obligation { .. } => {
                        p.audit_obligation_scopes
                            .entry(id.clone())
                            .or_default()
                            .insert(scope.name.clone());
                    }
                }
                if matches!(entry.node, ScopeEntry::AuditBlock { .. })
                    || p.compares.get(&id).is_some_and(|cmp| self.selects(p, cmp))
                {
                    p.audit_comparisons.insert(id.clone());
                }
                p.entry_obligations.insert(id);
            }
        }
        if !judges.is_empty() || declared_judges.is_some() {
            for id in p.audit_obligation_scopes.keys() {
                if p.audit_comparisons.contains(id) {
                    let compare = p.compares.get_mut(id).unwrap();
                    // A reused point replaces only the suffix supplied by the previous point.
                    if let Some(declared) = declared_judges.as_deref_mut() {
                        let source = declared
                            .entry(id.clone())
                            .or_insert_with(|| compare.judges.clone());
                        compare.judges.truncate(source.len());
                    }
                    bind_named_check(compare, &judges, fixed, self.mode);
                }
            }
        }
        Vec::new()
    }

    pub(super) fn check_domain(
        &self,
        program: &ElaboratedProgram,
        fixed: &BTreeMap<String, Expr>,
        witness: &BTreeMap<String, Expr>,
    ) -> Result<(), Vec<Diagnostic>> {
        let p = &program.resolved;
        let theory = &p.theories[self.theory];
        let controls_only = p.audit_comparisons.is_empty();
        let check_seed = self.mode == AuditMode::Search
            && !witness.is_empty()
            && !p.audit_comparisons.iter().any(|id| {
                let compare = &p.compares[id];
                compare.method.name.text == "consistency_graph"
                    && scalar_coordinates(program, compare).is_some_and(|local| local.is_empty())
            });
        let fixed = if self.mode == AuditMode::Parity {
            witness
        } else {
            fixed
        };
        let supplied;
        let point = if check_seed {
            supplied = fixed
                .iter()
                .chain(witness)
                .map(|(name, expr)| (name.clone(), expr.clone()))
                .collect();
            &supplied
        } else {
            fixed
        };
        plumb_evaluate::consistency::check_parameter_bounds(program, self.theory, point)
            .map_err(|diag| vec![*diag])?;
        // Keep the checker's DomainViolation when it sees the whole point.
        // A scalar role coordinate can hide a namesake model axis from a graph.
        if (controls_only || check_seed)
            && let Some(constraint) = theory.constraints.first()
            && let result @ (Ok(false) | Err(_)) =
                plumb_evaluate::consistency::domain_witnessed(program, theory, point)
        {
            let message = result.err().map(|(_, detail)| detail).unwrap_or_else(|| {
                "cannot certify a point satisfying the theory's `where` clauses".into()
            });
            return Err(vec![Diagnostic::syntax_error(
                Code::UnexpectedToken,
                constraint.predicate.span,
                message,
                "Check the declared domain and any supplied parameter values.",
            )]);
        }
        for id in p
            .audit_obligation_scopes
            .keys()
            .filter(|id| p.audit_comparisons.contains(*id))
        {
            let compare = &p.compares[id];
            let local = scalar_coordinates(program, compare).unwrap_or_default();
            for binding in at_bindings(compare) {
                let name = &binding.name.text;
                if local.contains(name.as_str()) {
                    continue;
                }
                let Some(param) = theory.params.iter().find(|param| param.name.text == *name)
                else {
                    // A scalar role coordinate need not be a theory parameter.
                    continue;
                };
                let domain = fixed
                    .get(name)
                    .map(|v| (v, v))
                    .or_else(|| param.bounds.as_ref().map(|(lo, hi)| (lo, hi)));
                if !domain.is_some_and(|(lo, hi)| {
                    plumb_evaluate::consistency::matches_domain(program, &binding.value, lo, hi)
                }) {
                    return Err(vec![Diagnostic::syntax_error(
                        Code::UnexpectedToken,
                        binding.name.span,
                        format!(
                            "named check `{}` binds `{name}` to a different domain from the audit of `{}`",
                            compare.name, theory.name
                        ),
                        "Use the same fixed value or declared box, or leave this parameter unbound in the named check.",
                    )]);
                }
            }
        }
        Ok(())
    }

    pub(super) fn finish(
        &self,
        program: &ElaboratedProgram,
        findings: &mut BTreeMap<String, Finding>,
        routed: &Routed,
        memo: &ComparisonMemo,
        factors: &Factors,
    ) -> Vec<ObligationId> {
        let p = &program.resolved;
        for (id, finding) in findings.iter_mut() {
            // The scheduler may have stopped this obligation before any checker saw it.
            if !p.entry_obligations.contains(id) || finding.checker_id.is_none() {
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
        let mut excluded = Vec::new();
        let scopes = p.scope_closure(self.scope);
        let mut projected = Vec::new();
        // Only selected comparisons can supply candidate likelihoods. Unsupported
        // checks still go through the overlap and prerequisite gates below.
        let named_search: BTreeSet<_> = p
            .audit_obligation_scopes
            .keys()
            .filter(|id| {
                p.audit_comparisons.contains(*id)
                    && self.search_block(program, &p.compares[*id])
                    && can_test_joint_exclusion(&findings[*id])
            })
            .map(String::as_str)
            .collect();
        let is_block = |entry: &ScopeEntry, id: &str| {
            matches!(entry, ScopeEntry::AuditBlock { .. })
                || named_search.contains(id)
                || (p.audit_comparisons.contains(id)
                    && p.compares[id].method.name.text == "exclusion_contour")
        };
        let add_inputs = |inputs: &mut CheckInputs, compare: &ResolvedCompare| {
            inputs.use_theory(self, program, compare, memo);
            for path in &compare.observed {
                inputs.observe(program, path);
            }
        };
        let mut blocks = Vec::new();
        let mut block_ids = BTreeSet::new();
        let mut named_inputs = BTreeMap::new();
        for &name in &scopes {
            let scope = &p.scopes[name];
            for entry in &scope.entries {
                let Some(id) = scope.obligation_id(&entry.node) else {
                    continue;
                };
                if is_block(&entry.node, &id) {
                    if !block_ids.insert(id.clone()) {
                        continue;
                    }
                    let cmp = block(p, routed, &id);
                    if cmp.method.name.text != "exclusion_contour"
                        || findings[&id].disposition.class_key() != "compared"
                    {
                        blocks.push(cmp);
                    }
                } else if let Some(compare) = p.compares.get(&id) {
                    let inputs: &mut CheckInputs = named_inputs.entry(id).or_default();
                    add_inputs(inputs, compare);
                    visit_names(&compare.model, &mut |path| {
                        if p.observables.contains_key(&path.dotted())
                            || p.fit_target(&path.dotted()).is_some()
                        {
                            inputs.observe(program, path);
                        }
                    });
                } else if let Some(fit) = p.fits.get(&id) {
                    let inputs: &mut CheckInputs = named_inputs.entry(id).or_default();
                    inputs.observe(
                        program,
                        &Path::named(&fit.decl.name.text, fit.decl.name.span),
                    );
                }
            }
        }
        let calibration = calibration::check(
            program,
            &scopes,
            routed,
            findings,
            &named_inputs,
            &block_ids,
        );
        if calibration.shared.is_none() {
            self.reconcile_fixes(program, findings, &mut named_inputs);
        }
        let mut block_inputs = CheckInputs::default();
        if !named_inputs.is_empty() {
            for compare in &blocks {
                add_inputs(&mut block_inputs, compare);
            }
        }
        let mut control_joint = if calibration.shared.is_none()
            && scopes
                .iter()
                .all(|name| p.scopes[*name].q_dmap_limit().is_none())
        {
            if let Some(tied) =
                self.tied_control_witness(program, &blocks, &named_inputs, findings, memo, factors)
            {
                findings.insert(tied.obligation_id.clone(), tied);
            }
            self.reconcile_control(
                program,
                &blocks,
                &block_inputs,
                &mut named_inputs,
                findings,
                |proposal| {
                    let gate = if scopes.len() > 1 {
                        "shared_witness"
                    } else {
                        "global_joint"
                    };
                    global_joint(
                        program,
                        &p.scopes[self.scope].block_id(gate),
                        &[proposal],
                        findings,
                        false,
                        memo,
                        factors,
                    )
                    .0
                },
            )
        } else {
            None
        };
        let mut shared = Vec::new();
        let mut shared_ids = BTreeSet::new();
        let mut shared_endpoints = Vec::new();
        let mut shared_premises = AssumptionLedger::default();
        let mut incomplete_shared = false;
        for &name in &scopes {
            let scope = &p.scopes[name];
            let mut covered = Vec::new();
            let mut endpoints = Vec::new();
            let first = projected.len();
            let mut scope_premises = AssumptionLedger::default();
            let mut partition_complete = true;
            let mut other_obligations_complete = true;
            let likelihood = std::cell::OnceCell::new();
            let affects_score = |extra: &CheckInputs| {
                scope.q_dmap_limit().is_some()
                    && extra.overlaps(
                        program,
                        likelihood.get_or_init(|| {
                            let mut inputs = CheckInputs::default();
                            for item in &scope.entries {
                                if let Some(key) = scope.obligation_id(&item.node)
                                    && is_block(&item.node, &key)
                                {
                                    let cmp = block(p, routed, &key);
                                    if cmp.method.name.text != "exclusion_contour" {
                                        add_inputs(&mut inputs, cmp);
                                    }
                                }
                            }
                            inputs
                        }),
                    )
            };
            let mut has_route = false;
            let mut coupled_check = false;
            for entry in &scope.entries {
                let Some(id) = scope.obligation_id(&entry.node) else {
                    continue;
                };
                let finding = &findings[&id];
                if self.mode == AuditMode::Search
                    && p.audit_comparisons.contains(&id)
                    && finding.measures.keys().any(|key| key.starts_with("param."))
                {
                    let cmp = block(p, routed, &id);
                    if cmp.name == id && self.selects(p, cmp) {
                        projected.push(cmp);
                    }
                }
                if !is_block(&entry.node, &id) {
                    let coupled = named_inputs.get(&id).is_some_and(|inputs| {
                        self.control_restricts_domain(program, &id, inputs)
                            || inputs.overlaps(program, &block_inputs)
                            || named_inputs.iter().any(|(other_id, other)| {
                                other_id != &id && inputs.overlaps(program, other)
                            })
                    });
                    coupled_check |= coupled;
                    let certified = match &finding.disposition {
                        Disposition::Evaluated {
                            outcome: Outcome::ConditionalResult { .. },
                        } => p.claims.contains_key(&id),
                        Disposition::Evaluated {
                            outcome: Outcome::Compared { .. } | Outcome::SystematicsLimited { .. },
                        } => !coupled && named_inputs.contains_key(&id),
                        _ => false,
                    };
                    // An independent control gates the whole audit. Its failure
                    // cannot change the minima of the candidate likelihoods.
                    other_obligations_complete &= certified;
                    if !certified
                        && (p.audit_comparisons.contains(&id)
                            || named_inputs.get(&id).is_some_and(affects_score))
                    {
                        partition_complete = false;
                    }
                    if certified {
                        scope_premises.extend_from(&finding.assumptions);
                    }
                    continue;
                }
                let cmp = block(p, routed, &id);
                has_route |= routed.contains_key(&id)
                    || finding.measures.contains_key("supersession.refused");
                if cmp.method.name.text == "exclusion_contour" {
                    // This is a separate whole-domain obligation. Sharing a parameter
                    // does not insert a likelihood or restrict either q_dmap minimum.
                    let certified = finding.disposition.class_key() == "compared";
                    other_obligations_complete &= certified;
                    if certified {
                        scope_premises.extend_from(&finding.assumptions);
                    }
                    if matches!(finding.disposition, Disposition::Evaluated { .. }) {
                        endpoints.push(id);
                    }
                } else {
                    if matches!(finding.disposition, Disposition::Evaluated { .. }) {
                        covered.push(cmp);
                    } else {
                        partition_complete = false;
                    }
                    if can_test_joint_exclusion(finding) && shared_ids.insert(&cmp.name) {
                        shared.push(cmp);
                    }
                    incomplete_shared |= !jointly_eligible(finding);
                }
            }
            shared_premises.extend_from(&scope_premises);
            let complete = partition_complete && other_obligations_complete;
            incomplete_shared |= !complete;
            let joint_id = scope.block_id("global_joint");
            let mut joint = None;
            if self.mode != AuditMode::BackendPoint && covered.len() >= 2 {
                let (mut finding, skipped) = global_joint(
                    program,
                    &joint_id,
                    &covered,
                    findings,
                    self.mode != AuditMode::Search,
                    memo,
                    factors,
                );
                if coupled_check
                    || (has_route && (!complete || !skipped.is_empty()))
                    || ((!partition_complete || !skipped.is_empty())
                        && covered
                            .iter()
                            .any(|b| named_search.contains(b.name.as_str())))
                {
                    withhold_partial_witness(&mut finding);
                }
                partition_complete &= skipped.is_empty();
                excluded.extend(skipped);
                joint = Some(finding);
            } else if scopes.len() == 1 && control_joint.is_some() {
                joint = control_joint.take();
            } else if self.mode == AuditMode::Search && !endpoints.is_empty() {
                joint = Some(conditional_gate(
                    joint_id.clone(),
                    "Published endpoints were evaluated individually.",
                ));
            }
            if coupled_check
                && joint
                    .as_ref()
                    .is_none_or(|finding| finding.disposition.class_key() == "conditional_result")
            {
                joint = Some(unresolved_gate(
                    joint_id.clone(),
                    "global_joint",
                    "a coupled named check was evaluated outside the joint constraints",
                ));
            }
            if let Some(reuse) = calibration.local.get(name) {
                joint = Some(reuse.refusal(joint_id.clone(), "global_joint", findings));
                partition_complete = false;
                incomplete_shared = true;
            }
            if let Some(mut joint) = joint {
                joint.assumptions.extend_from(&scope_premises);
                if !endpoints.is_empty() {
                    joint
                        .measures
                        .insert("joint.endpoints".into(), endpoints.join(",").into());
                }
                findings.insert(joint_id.clone(), joint);
            }
            if self.mode == AuditMode::Search
                && let Some(limit) = scope.q_dmap_limit()
            {
                let finding = q_dmap_gate(
                    scope.block_id("q_dmap"),
                    limit,
                    findings.get(&joint_id).filter(|_| partition_complete),
                );
                incomplete_shared |= finding.measures["q_dmap.result"] != "passed";
                findings.insert(finding.obligation_id.clone(), finding);
            }
            if projected[first..].len() >= 2
                && !endpoints.is_empty()
                && let Some(mut joint) = findings.remove(&joint_id)
            {
                contours::check_shared_support(program, &projected[first..], findings, &mut joint);
                findings.insert(joint_id, joint);
            }
            shared_endpoints.extend(endpoints);
        }
        if scopes.len() > 1 && self.mode != AuditMode::BackendPoint {
            let id = p.scopes[self.scope].block_id("shared_witness");
            let named: Vec<_> = named_inputs
                .keys()
                .filter(|id| p.compares.get(*id).is_some_and(|c| self.selects(p, c)))
                .map(|id| &findings[id])
                .collect();
            let mut joint = if let Some(reuse) = &calibration.shared {
                reuse.refusal(id, "shared_witness", findings)
            } else if !shared.is_empty() {
                let (mut joint, skipped) = if let Some(certified) = control_joint {
                    (certified, Vec::new())
                } else {
                    global_joint(
                        program,
                        &id,
                        &shared,
                        findings,
                        self.mode != AuditMode::Search,
                        memo,
                        factors,
                    )
                };
                if incomplete_shared || !skipped.is_empty() {
                    withhold_partial_witness(&mut joint);
                } else if named.iter().any(|other| !records_assignment(&joint, other))
                    || !self.matches_control_points(p, &joint, findings)
                {
                    // This independent fit is valid, but its seed is not a shared assignment.
                    joint.measures.retain(|key, _| !key.starts_with("witness."));
                }
                excluded.extend(skipped);
                joint
            } else if !incomplete_shared && !shared_endpoints.is_empty() && named_inputs.is_empty()
            {
                contour_witness(id, &shared_endpoints, findings)
            } else if !incomplete_shared && !shared_endpoints.is_empty() {
                conditional_gate(
                    id,
                    "Only the published contours cover the entire admitted domain. The independent named checks apply at their own verified points.",
                )
            } else if !incomplete_shared && self.mode == AuditMode::Search && !named.is_empty() {
                conditional_gate(
                    id,
                    "The named comparisons have independent observations, free parameters and shifts.",
                )
            } else {
                unresolved_gate(
                    id,
                    "shared_witness",
                    "the linked scopes lack a complete set of certified observation checks",
                )
            };
            joint.assumptions.extend_from(&shared_premises);
            if !shared_endpoints.is_empty() {
                contours::check_shared_support(program, &projected, findings, &mut joint);
                joint
                    .measures
                    .insert("joint.endpoints".into(), shared_endpoints.join(",").into());
            }
            joint.measures.insert(
                "joint.scopes".into(),
                scopes.into_iter().collect::<Vec<_>>().join(",").into(),
            );
            findings.insert(joint.obligation_id.clone(), joint);
        }
        let mut seen = BTreeSet::new();
        excluded.retain(|id| seen.insert(id.clone()));
        excluded
    }
}

// A shift with no finite bound can still be excluded by incompatible
// blocks. Its independent fit cannot certify a complete assignment.
fn can_test_joint_exclusion(finding: &Finding) -> bool {
    jointly_eligible(finding)
        || matches!(
            &finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::NonIdentifiable {
                    direction: plumb_domain::Degeneracy::UnboundedSystematics(_),
                    ..
                },
            }
        )
}

pub(super) fn jointly_eligible(finding: &Finding) -> bool {
    matches!(
        finding.disposition,
        Disposition::Evaluated {
            outcome: Outcome::Compared { .. }
                | Outcome::Conflict { .. }
                | Outcome::SystematicsLimited { .. },
        }
    )
}

fn contour_witness(
    id: String,
    endpoints: &[String],
    findings: &BTreeMap<String, Finding>,
) -> Finding {
    let Some(endpoints): Option<Vec<_>> = endpoints
        .iter()
        .map(|id| {
            let finding = findings.get(id)?;
            let Disposition::Evaluated {
                outcome: Outcome::Compared { record },
            } = &finding.disposition
            else {
                return None;
            };
            Some((finding, record))
        })
        .collect()
    else {
        return unresolved_gate(
            id,
            "shared_witness",
            "the contour witness requires passing endpoint checks",
        );
    };
    let join = |field: fn(&ComparisonRecord) -> &str| {
        endpoints
            .iter()
            .map(|(_, record)| field(record))
            .collect::<Vec<_>>()
            .join(";")
    };
    Finding {
        obligation_id: id,
        comparison_inputs: combined_inputs(endpoints.iter().map(|(finding, _)| *finding)),
        observed: endpoints
            .iter()
            .flat_map(|(f, _)| f.observed.clone())
            .collect(),
        execution: ExecutionState::Completed,
        premise_admissibility: PremiseAdmissibility::Unchecked,
        disposition: Disposition::Evaluated {
            outcome: Outcome::Compared {
                record: ComparisonRecord {
                    metric: "published_contour_membership".into(),
                    conditioning: join(|record| &record.conditioning),
                    observation_sha256: join(|record| &record.observation_sha256),
                    prediction_sha256: join(|record| &record.prediction_sha256),
                    covariance_sha256: None,
                    axis_sha256: join(|record| &record.axis_sha256),
                    value: "entire admitted box".into(),
                    unit: String::new(),
                },
            },
        },
        assumptions: Default::default(),
        active_biases: endpoints.iter().flat_map(|(f, _)| &f.active_biases).fold(
            Vec::new(),
            |mut biases, bias| {
                if !biases.contains(bias) {
                    biases.push(bias.clone());
                }
                biases
            },
        ),
        checker_id: Some("shared_witness".into()),
        bridge_id: None,
        measures: BTreeMap::new(),
        assumption_hitting_sets: None,
    }
}

fn unresolved(detail: impl Into<String>) -> Disposition {
    Disposition::Evaluated {
        outcome: Outcome::Unresolved {
            reason: UnresolvedReason::BoundTooLoose,
            detail: detail.into(),
        },
    }
}

fn withhold_partial_witness(finding: &mut Finding) {
    if matches!(
        finding.disposition,
        Disposition::Evaluated {
            outcome: Outcome::Compared { .. } | Outcome::SystematicsLimited { .. },
        }
    ) {
        finding.disposition = unresolved(
            "the joint result omits active scope obligations and cannot certify a complete shared witness",
        );
    }
    finding.measures.remove("chi2_with_sys.hi");
    finding
        .measures
        .retain(|key, _| !key.starts_with("witness."));
}

pub(super) fn records_assignment(source: &Finding, other: &Finding) -> bool {
    other
        .measures
        .iter()
        .filter(|(key, _)| key.starts_with("witness."))
        .all(|(key, value)| source.measures.get(key) == Some(value))
}

fn unresolved_gate(id: String, checker: &str, detail: &str) -> Finding {
    Finding {
        obligation_id: id,
        observed: Vec::new(),
        comparison_inputs: None,
        execution: ExecutionState::Completed,
        premise_admissibility: PremiseAdmissibility::Unchecked,
        disposition: unresolved(detail),
        assumptions: Default::default(),
        active_biases: Vec::new(),
        checker_id: Some(checker.into()),
        bridge_id: None,
        measures: BTreeMap::new(),
        assumption_hitting_sets: None,
    }
}

fn conditional_gate(id: String, detail: &str) -> Finding {
    Finding {
        obligation_id: id,
        observed: Vec::new(),
        comparison_inputs: None,
        execution: ExecutionState::Completed,
        premise_admissibility: PremiseAdmissibility::Unchecked,
        disposition: Disposition::Evaluated {
            outcome: Outcome::ConditionalResult {
                method: EvidenceMethod::StatisticalComparison,
                detail: detail.into(),
            },
        },
        assumptions: Default::default(),
        active_biases: Vec::new(),
        checker_id: None,
        bridge_id: None,
        measures: BTreeMap::new(),
        assumption_hitting_sets: None,
    }
}

pub(super) fn q_dmap_gate(id: String, limit: &str, joint: Option<&Finding>) -> Finding {
    let mut finding = unresolved_gate(
        id,
        "q_dmap",
        "q_dmap requires certified minima for a complete, independent partition of the scope",
    );
    finding
        .measures
        .insert("q_dmap.threshold".into(), limit.into());
    if let Some(joint) = joint {
        finding.observed.clone_from(&joint.observed);
        finding
            .comparison_inputs
            .clone_from(&joint.comparison_inputs);
        if let Some(inputs) = &mut finding.comparison_inputs {
            include_condition(inputs, "q_dmap.threshold", limit);
        }
        finding.assumptions.clone_from(&joint.assumptions);
        finding.active_biases.clone_from(&joint.active_biases);
        finding.bridge_id.clone_from(&joint.bridge_id);
        if let Some(value) = joint
            .measures
            .get("q_dmap")
            .and_then(plumb_domain::Measure::as_interval)
            && let (Some((lo, hi)), Some(limit)) = (value.rationals(), q_from_str(limit))
        {
            finding
                .measures
                .insert("q_dmap".into(), value.clone().into());
            finding.disposition = if lo > limit {
                Disposition::Evaluated {
                    outcome: Outcome::Conflict {
                        kind: ConflictKind::CertifiedEnclosure,
                        method: EvidenceMethod::StatisticalComparison,
                        witness: format!(
                            "q_dmap lower bound {} exceeds the declared threshold {}",
                            q_canonical(&lo),
                            q_canonical(&limit)
                        ),
                    },
                }
            } else if hi <= limit {
                let outcome = match &joint.disposition {
                    Disposition::Evaluated {
                        outcome: Outcome::Compared { record },
                    } => {
                        let mut record = record.clone();
                        record.metric = "q_dmap".into();
                        record.value = value.clone().into();
                        Outcome::Compared { record }
                    }
                    _ => Outcome::ConditionalResult {
                        method: EvidenceMethod::StatisticalComparison,
                        detail: format!(
                            "q_dmap enclosure {value} is within the declared threshold {}",
                            q_canonical(&limit)
                        ),
                    },
                };
                Disposition::Evaluated { outcome }
            } else {
                unresolved(format!(
                    "q_dmap enclosure {value} straddles the declared threshold {}",
                    q_canonical(&limit)
                ))
            };
        }
    }
    let result = match finding.disposition.class_key() {
        "compared" | "conditional_result" => "passed",
        other => other,
    };
    finding
        .measures
        .insert("q_dmap.result".into(), result.into());
    finding
}

// The joint kernel has one binding environment. An explicit full-domain binding
// can occur on just one block. Never borrow a local coordinate from another block.
fn joint_bindings(
    program: &ElaboratedProgram,
    blocks: &[&ResolvedCompare],
) -> Option<Vec<Binding>> {
    let p = &program.resolved;
    let theory = comparison_theory(p, blocks[0])?;
    let owner = symbol_id(p, &theory.name);
    if !blocks
        .iter()
        .all(|block| comparison_theory(p, block).is_some_and(|t| symbol_id(p, &t.name) == owner))
    {
        return None;
    }
    // Preserve the audit's axis order when the same generated point or box was
    // supplied everywhere. Each block has already checked its own coordinates.
    if at_bindings(blocks[0]).all(|b| theory.params.iter().any(|p| p.name == b.name))
        && blocks[1..]
            .iter()
            .all(|b| at_bindings(b).eq(at_bindings(blocks[0])))
    {
        return Some(at_bindings(blocks[0]).cloned().collect());
    }
    let mut bindings = BTreeMap::<&str, &Binding>::new();
    for block in blocks {
        if !scalar_coordinates(program, block)?.is_empty() {
            return None;
        }
        for binding in at_bindings(block) {
            let name = binding.name.text.as_str();
            if !theory.params.iter().any(|param| param.name.text == name) {
                return None;
            }
            if let Some(previous) = bindings.get(name) {
                let (lo, hi) = match &previous.value {
                    BindingValue::Exact(v) => (v, v),
                    BindingValue::Interval { lo, hi } => (lo, hi),
                };
                if !plumb_evaluate::consistency::matches_domain(program, &binding.value, lo, hi) {
                    return None;
                }
                if previous.name.span <= binding.name.span {
                    continue;
                }
            }
            bindings.insert(name, binding);
        }
    }
    Some(bindings.into_values().cloned().collect())
}

#[doc(hidden)]
pub fn global_joint(
    program: &ElaboratedProgram,
    name: &str,
    covered: &[&ResolvedCompare],
    findings: &BTreeMap<String, Finding>,
    fixed_point: bool,
    memo: &ComparisonMemo,
    factors: &Factors,
) -> (Finding, Vec<ObligationId>) {
    let p = &program.resolved;
    let append = |joint: &mut ResolvedCompare, block: &ResolvedCompare| {
        // Keep every block budget while giving a canonically identical row one likelihood.
        let mut seen: BTreeSet<_> = joint
            .observed
            .iter()
            .map(|o| symbol_id(p, &o.dotted()))
            .collect();
        joint.observed.extend(
            block
                .observed
                .iter()
                .filter(|o| seen.insert(symbol_id(p, &o.dotted())))
                .cloned(),
        );
    };
    // A named view of the same data must not displace a direct block and
    // erase its exclusion. Keep declaration order for a complete likelihood.
    let named = |block: &&ResolvedCompare| p.audit_obligation_scopes.contains_key(&block.name);
    let mut ordered;
    let mut joint = covered[0].clone();
    joint.observed.clear();
    let mut covered = covered;
    if covered.len() > 2 && !covered.is_sorted_by_key(named) {
        for block in covered {
            append(&mut joint, block);
        }
        if detect_aliased_data_leaves(program, &joint).is_some() {
            ordered = covered.to_vec();
            ordered.sort_by_key(named);
            covered = &ordered;
        }
    }
    let extend = |joint: &mut ResolvedCompare, seed: &[usize], rest: &[usize]| {
        joint.observed.clear();
        for &i in seed {
            append(joint, covered[i]);
        }
        if detect_aliased_data_leaves(program, joint).is_some() {
            return None;
        }
        let mut blocks: Vec<_> = seed.iter().map(|&i| covered[i]).collect();
        let mut skipped = Vec::new();
        for &i in rest {
            if seed.contains(&i) {
                continue;
            }
            let block = covered[i];
            let before = joint.observed.len();
            append(joint, block);
            if let Some(detail) = detect_aliased_data_leaves(program, joint) {
                skipped.push((&block.name, detail.detail));
                joint.observed.truncate(before);
            } else {
                blocks.push(block);
            }
        }
        Some((blocks, skipped))
    };
    let check =
        |subset| evaluate_joint_subset(program, name, subset, findings, fixed_point, memo, factors);
    let all: Vec<_> = (0..covered.len()).collect();
    // Start with the first independent pair. A composite probe may overlap both members.
    let (blocks, skipped) = all
        .iter()
        .find_map(|&i| (i + 1..covered.len()).find_map(|j| extend(&mut joint, &[i, j], &all)))
        .unwrap_or_else(|| {
            // With no independent pair the kernel records its usual shared-data refusal.
            joint.observed.clear();
            for block in covered {
                append(&mut joint, block);
            }
            (covered.to_vec(), Vec::new())
        });
    let conflict = |finding: &Finding| {
        matches!(
            finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict { .. }
            }
        )
    };
    let primary = check(JointSubset {
        joint,
        blocks,
        skipped,
    });
    if primary.1.is_empty() || conflict(&primary.0) {
        return primary;
    }

    // Only a certified exclusion can replace the original partial result. Seed
    // with an omitted block or pair, then add compatible originals first.
    const MAX_ALTERNATIVE_SEEDS: usize = 16;
    let excluded: BTreeSet<_> = primary.1.iter().collect();
    let (mut omitted, mut rest): (Vec<_>, Vec<_>) = all
        .into_iter()
        .partition(|&i| excluded.contains(&covered[i].name));
    omitted.sort_by_key(|&i| &covered[i].name);
    rest.extend_from_slice(&omitted);
    let singles = omitted.iter().map(|&i| vec![i]);
    let pairs = omitted
        .iter()
        .enumerate()
        .flat_map(|(k, &i)| omitted[..k].iter().map(move |&j| vec![j, i]));
    let mut tried = BTreeSet::new();
    for seed in singles.chain(pairs).take(MAX_ALTERNATIVE_SEEDS) {
        let mut joint = covered[seed[0]].clone();
        let Some((blocks, skipped)) = extend(&mut joint, &seed, &rest) else {
            continue;
        };
        if blocks.len() < 2 || skipped.is_empty() {
            continue;
        }
        let omissions: Vec<_> = skipped.iter().map(|(id, _)| *id).collect();
        if tried.insert(omissions) {
            let alternative = check(JointSubset {
                joint,
                blocks,
                skipped,
            });
            if conflict(&alternative.0) {
                return alternative;
            }
        }
    }
    primary
}

struct JointSubset<'a> {
    joint: ResolvedCompare,
    blocks: Vec<&'a ResolvedCompare>,
    skipped: Vec<(&'a ObligationId, String)>,
}

fn evaluate_joint_subset(
    program: &ElaboratedProgram,
    name: &str,
    subset: JointSubset<'_>,
    findings: &BTreeMap<String, Finding>,
    fixed_point: bool,
    memo: &ComparisonMemo,
    factors: &Factors,
) -> (Finding, Vec<ObligationId>) {
    let JointSubset {
        mut joint,
        blocks,
        skipped,
    } = subset;
    if blocks[0].name != joint.name {
        joint = ResolvedCompare {
            observed: joint.observed,
            ..blocks[0].clone()
        };
    }
    joint.name = name.into();
    joint.scope_alpha = None;
    joint.judges.retain(|judge| match judge.node {
        // Audit seeds are copied to every block. A local search hint need
        // not supply the coordinates of the other observations.
        Judge::Witness(_) => blocks.iter().all(|block| block.judges.contains(judge)),
        // Each block supplies its own cuts and conditioning premises.
        _ => false,
    });
    let bindings = joint_bindings(program, &blocks);
    let distinct_domains = bindings.is_none();
    if let Some(bindings) = bindings
        && !bindings.is_empty()
    {
        joint.judges.push(Spanned {
            node: Judge::At(bindings),
            span: joint.span,
        });
    }
    let discharged: BTreeMap<_, _> = blocks
        .iter()
        .flat_map(|b| findings[&b.name].assumptions.assumptions.values())
        .filter(|a| super::referee_math_premise(&program.resolved, &a.id).is_some())
        .filter_map(|a| Some((&a.id, a.discharged_by.as_ref()?)))
        .collect();
    let proved_premises: Vec<_> = discharged.keys().map(|&id| id.clone()).collect();
    let mut finding = if distinct_domains {
        unresolved_gate(
            name.into(),
            "global_joint",
            "the joint checks require distinct coordinate bindings or parameter domains",
        )
    } else if fixed_point {
        let likelihood = evaluate_joint_likelihood(
            program,
            &joint,
            &blocks,
            findings,
            memo,
            factors,
            &proved_premises,
        );
        // Report the fixed-point likelihood while certifying all cuts with shared nuisances.
        with_fixed_likelihood(likelihood, || {
            joint.method.name.text = "consistency_graph".into();
            evaluate_joint_blocks(
                program,
                &joint,
                &blocks,
                findings,
                memo,
                factors,
                &proved_premises,
            )
        })
    } else {
        evaluate_joint_blocks(
            program,
            &joint,
            &blocks,
            findings,
            memo,
            factors,
            &proved_premises,
        )
    };
    finding.measures.insert(
        "joint.blocks".into(),
        blocks
            .iter()
            .map(|b| b.name.as_str())
            .collect::<Vec<_>>()
            .join(",")
            .into(),
    );
    if !skipped.is_empty() {
        finding.measures.insert(
            "joint.excluded".into(),
            skipped
                .iter()
                .map(|(id, reason)| format!("{id}: {reason}"))
                .collect::<Vec<_>>()
                .join("; ")
                .into(),
        );
    }
    finding.observed = joint
        .observed
        .iter()
        .map(|path| audit_observation(program, path))
        .collect();
    for block in blocks {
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
