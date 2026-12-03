use super::{Disposition, ElaboratedProgram, Finding, resolve_program};
use crate::domain::{
    AssumptionLedger, ComparisonRecord, ConflictKind, EvidenceMethod, ExecutionState, ObligationId,
    Outcome, PremiseAdmissibility, RefusalReason, UnresolvedReason,
};
use crate::evaluate::compare::consistency::free_parameters;
use crate::evaluate::compare::{ComparisonMemo, Factors};
use crate::evaluate::consistency::{evaluate_joint_blocks, evaluate_joint_likelihood};
use crate::evaluate::graph::{
    audit_observation, bridge_theory, detect_aliased_data_leaves, observable_nuisance_sets,
    pin_overlap,
};
use crate::evaluate::num::{q_canonical, q_from_str};
use crate::evaluate::roles::{ModelRef, model_ref};
use crate::stdlib::is_std_module;
use crate::syntax::ast::{
    Binding, BindingValue, CmpOp, Expr, ExprKind, Ident, Import, ItemKind, Judge, Method, Module,
    Path, ReplacementBudget, ScopeEntry, Stage, is_alpha_cut, visit_names,
};
use crate::syntax::diag::{Code, Diagnostic};
use crate::syntax::ir::{
    ObservableShape, ResolvedCompare, ResolvedProgram, ResolvedTheory, SymbolId, symbol_id,
};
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

#[derive(Default)]
struct CheckInputs {
    paths: BTreeSet<String>,
    observations: BTreeSet<String>,
    nuisances: BTreeSet<SymbolId>,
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
        program: &ElaboratedProgram,
        compare: &ResolvedCompare,
        memo: &ComparisonMemo<'_>,
    ) {
        let p = &program.resolved;
        let Some(theory) = comparison_theory(p, compare) else {
            return;
        };
        let read = memo.parameters_read(&compare.name);
        let bound: BTreeSet<_> = compare
            .judges
            .iter()
            .filter_map(|judge| match &judge.node {
                Judge::At(bindings) => Some(bindings),
                _ => None,
            })
            .flatten()
            .map(|binding| binding.name.text.as_str())
            .collect();
        let free = free_parameters(program, theory);
        for param in &theory.params {
            let name = param.name.text.as_str();
            if bound.contains(name) || read.as_ref().is_none_or(|read| read.contains(name)) {
                self.parameters.insert(param.name.span);
                if bound.contains(name) || free.contains(name) {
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
            || self.paths.iter().any(|left| {
                other.paths.iter().any(|right| {
                    pin_overlap(program, left, right).is_some()
                        || crate::evaluate::graph::cross_covariance_source(program, left, right)
                            .is_some()
                })
            })
    }
}

fn comparison_theory<'a>(
    p: &'a ResolvedProgram,
    compare: &ResolvedCompare,
) -> Option<&'a ResolvedTheory> {
    match model_ref(p, compare)? {
        ModelRef::Theory(theory) => Some(theory),
        ModelRef::Bridge(bridge) => bridge_theory(p, bridge),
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

/// Referee-owned tier transitions indexed by the compressed observation.
type Routes<'p> = BTreeMap<SymbolId, BTreeMap<SymbolId, (&'p str, BTreeSet<SymbolId>)>>;

fn routes<'a>(p: &'a ResolvedProgram, scope: &str) -> Routes<'a> {
    let mut routes = Routes::new();
    if p.audit_scope.is_none() {
        return routes;
    }
    let referee = referee_modules(p, scope);
    for obs in p.observables.values().filter(|o| {
        !p.candidate_files.contains(&o.span.file)
            && p.symbol_origins
                .get(&o.name)
                .is_some_and(|(module, _)| referee.contains(module.as_str()))
    }) {
        for stage in &obs.stages {
            if let Stage::SupersedesFor { target, unless } = &stage.node {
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
    use crate::evaluate::graph::{Node, Target, lineage};

    let p = &program.resolved;
    let routes = routes(p, scope);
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
            let (_, carried) = crate::evaluate::compare::carried_ontology(p, &direct, &target);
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

pub(super) fn supersedable_observations(p: &ResolvedProgram, scope: &str) -> BTreeSet<SymbolId> {
    routes(p, scope).into_keys().collect()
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
            .or_insert_with(|| routes(p, scope));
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
    if compare.method.name.text != "bounded_gaussian"
        || !compare
            .judges
            .iter()
            .any(|judge| named(&judge.node).is_some())
    {
        return evaluate(compare);
    }
    if !p.backend_point {
        let mut certified = compare.clone();
        certified.method.name.text = "consistency_graph".into();
        let mut likelihood = compare.clone();
        likelihood.scope_alpha = None;
        likelihood
            .judges
            .retain(|judge| !matches!(judge.node, Judge::Accept(_)));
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
        single.scope_alpha = None;
        single.observed = vec![observed.clone()];
        single
            .judges
            .retain(|judge| !matches!(judge.node, Judge::Accept(_)));
        single.judges.extend(cuts);
        let cut = evaluate(&single);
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

struct Transition<'a> {
    replacements: BTreeMap<SymbolId, &'a str>,
    premises: Vec<&'a str>,
    competing: bool,
}

/// Replaces each observation of `compare` whose conditioning requirements the candidate does not
/// meet with the referee observations declaring `supersedes_for` it.
fn supersede(
    program: &ElaboratedProgram,
    budgets: &[ReplacementBudget],
    compare: &ResolvedCompare,
    finding: &Finding,
    applied: &mut BTreeMap<SymbolId, BTreeSet<SymbolId>>,
) -> Result<Option<(ResolvedCompare, Vec<String>)>, String> {
    let p = &program.resolved;
    let (scope, _) = compare.name.rsplit_once("::").expect("scope block name");
    let alternatives = routes(p, scope);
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
        else {
            continue;
        };
        let id = symbol_id(p, &target);
        let mut by_requirement = BTreeMap::<_, BTreeSet<_>>::new();
        let mut replacements = BTreeMap::new();
        for (replacement, (name, unless)) in alternatives.get(&id).into_iter().flatten() {
            for req in missing
                .split(',')
                .filter(|req| unless.contains(&symbol_id(p, req)))
            {
                by_requirement
                    .entry(req)
                    .or_default()
                    .insert(replacement.clone());
                replacements.insert(replacement.clone(), *name);
            }
        }
        if replacements.is_empty() {
            continue;
        }
        let competing = by_requirement
            .values()
            .any(|group| group.len() != replacements.len());
        transitions.insert(
            id,
            Transition {
                replacements,
                premises: by_requirement.into_keys().collect(),
                competing,
            },
        );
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
        needs_budget |= step.competing || step.replacements.len() > 1;
        needs_budget |= !calibrated_only
            && !matches!(
                program.observable_shapes.get(&target),
                Some(ObservableShape::Scalar { .. })
            );
        let mut names = step.replacements.values().copied().collect::<Vec<_>>();
        names.sort_unstable();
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
    needs_budget |= p.backend_point && (compare.observed.len() != 1 || observed.len() != 1);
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
        .find(|(_, step)| budgets.is_empty() && (step.competing || step.replacements.len() > 1))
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
    let Some(budgets) = replacement_budgets(p, &compare.name) else {
        return evaluate(compare);
    };
    let mut finding = evaluate_scope_compare(p, compare, evaluate);
    let mut current = compare.clone();
    let mut applied = BTreeMap::new();
    let mut notes = Vec::new();
    while let Disposition::Blocked {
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
                    .insert("supersession.refused".into(), detail.clone());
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
    if p.backend_point
        && matches!(finding.disposition, Disposition::Evaluated { .. })
        && let Some(Ok(plan)) = crate::evaluate::roles::compare_plan(p, Some(program), &current)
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

pub(super) fn evaluate_routed_block(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    findings: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo,
    factors: &Factors,
) -> Finding {
    let deps = route_dependencies(program, compare);
    let (upstream, blocker) = super::upstream_evidence(&deps, findings);
    let mut finding = if let Some(blocker) = blocker {
        let ledger = crate::evaluate::ledger::collect_compare_ledger(program, compare);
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
    for key in ["chi2", "chi2.lo", "chi2.hi"] {
        certified.measures.remove(key);
    }
    certified.measures.extend(likelihood.measures);
    certified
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

pub(super) fn resolve_referee(
    library: &BTreeMap<String, Module>,
    import: Import,
) -> (ResolvedProgram, Vec<Diagnostic>) {
    let referee = Module {
        groups: Vec::new(),
        imports: vec![import],
        items: vec![],
        comments: vec![],
    };
    resolve_program(&[referee], library, &BTreeSet::new())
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
        let (_, diags) = resolve_referee(library, import.clone());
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
        let scopes: Vec<_> = p
            .scope_closure(self.scope)
            .into_iter()
            .map(|name| p.scopes[name].clone())
            .collect();
        p.entry_obligations.clear();
        for scope in scopes {
            for entry in &scope.entries {
                let name = match &entry.node {
                    ScopeEntry::Policy(_) | ScopeEntry::Note { .. } => continue,
                    ScopeEntry::AuditBlock {
                        name,
                        observed,
                        accept,
                        ..
                    } => {
                        let id = scope.block_id(&name.text);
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
                        id
                    }
                    ScopeEntry::Open { name, .. } | ScopeEntry::Obligation { target: name, .. } => {
                        let id = name.dotted();
                        p.audit_obligation_scopes
                            .entry(id.clone())
                            .or_default()
                            .insert(scope.name.clone());
                        id
                    }
                };
                p.entry_obligations.insert(name);
            }
        }
        Vec::new()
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
        let mut blocks = Vec::new();
        let mut named_inputs = BTreeMap::new();
        for &name in &scopes {
            let scope = &p.scopes[name];
            for entry in &scope.entries {
                let Some(id) = scope.obligation_id(&entry.node) else {
                    continue;
                };
                if matches!(entry.node, ScopeEntry::AuditBlock { .. }) {
                    blocks.push(block(p, routed, &id));
                } else if let Some(compare) = p.compares.get(&id) {
                    let inputs: &mut CheckInputs = named_inputs.entry(id).or_default();
                    inputs.use_theory(program, compare, memo);
                    for path in &compare.observed {
                        inputs.observe(program, path);
                    }
                    visit_names(&compare.model, &mut |path| {
                        if p.observables.contains_key(&path.dotted())
                            || p.fit_target(&path.dotted()).is_some()
                        {
                            inputs.observe(program, path);
                        }
                    });
                } else if let Some(fit) = p.fits.get(&id) {
                    let inputs: &mut CheckInputs = named_inputs.entry(id).or_default();
                    for path in fit.decl.observations_with_pins() {
                        inputs.observe(program, path);
                    }
                }
            }
        }
        let mut block_inputs = CheckInputs::default();
        if !named_inputs.is_empty() {
            for compare in blocks {
                block_inputs.use_theory(program, compare, memo);
                for path in &compare.observed {
                    block_inputs.observe(program, path);
                }
            }
        }
        let mut shared = Vec::new();
        let mut shared_endpoints = Vec::new();
        let mut shared_premises = AssumptionLedger::default();
        let mut incomplete_shared = false;
        for &name in &scopes {
            let scope = &p.scopes[name];
            let mut covered = Vec::new();
            let mut endpoints = Vec::new();
            let mut scope_premises = AssumptionLedger::default();
            let mut complete = true;
            let mut has_route = false;
            let mut coupled_check = false;
            for entry in &scope.entries {
                let Some(id) = scope.obligation_id(&entry.node) else {
                    continue;
                };
                let finding = &findings[&id];
                if !matches!(entry.node, ScopeEntry::AuditBlock { .. }) {
                    let coupled = named_inputs.get(&id).is_some_and(|inputs| {
                        inputs.overlaps(program, &block_inputs)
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
                    complete &= certified;
                    if certified {
                        scope_premises.extend_from(&finding.assumptions);
                    }
                    continue;
                }
                let cmp = block(p, routed, &id);
                has_route |= routed.contains_key(&id)
                    || finding.measures.contains_key("supersession.refused");
                if cmp.method.name.text == "exclusion_contour" {
                    // Only a pass encloses the whole admitted box.
                    let certified = finding.disposition.class_key() == "compared";
                    complete &= certified;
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
                        complete = false;
                    }
                    if jointly_eligible(finding) {
                        shared.push(cmp);
                    } else {
                        incomplete_shared = true;
                    }
                }
            }
            shared_premises.extend_from(&scope_premises);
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
                if coupled_check || (has_route && (!complete || !skipped.is_empty())) {
                    withhold_partial_witness(&mut finding);
                }
                complete &= skipped.is_empty();
                excluded.extend(skipped);
                joint = Some(finding);
            } else if self.mode == AuditMode::Search && !endpoints.is_empty() {
                joint = Some(Finding {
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
                    assumption_hitting_sets: None,
                });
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
            if let Some(mut joint) = joint {
                joint.assumptions.extend_from(&scope_premises);
                if !endpoints.is_empty() {
                    joint
                        .measures
                        .insert("joint.endpoints".into(), endpoints.join(","));
                }
                findings.insert(joint_id.clone(), joint);
            }
            shared_endpoints.extend(endpoints);
            if self.mode == AuditMode::Search
                && let Some(limit) = scope.q_dmap_limit()
            {
                let finding = q_dmap_gate(
                    scope.block_id("q_dmap"),
                    limit,
                    findings.get(&joint_id).filter(|_| complete),
                );
                incomplete_shared |= finding.measures["q_dmap.result"] != "passed";
                findings.insert(finding.obligation_id.clone(), finding);
            }
        }
        if scopes.len() > 1 && self.mode != AuditMode::BackendPoint {
            let id = p.scopes[self.scope].block_id("shared_witness");
            let mut joint = if !shared.is_empty() {
                let (mut joint, skipped) = global_joint(
                    program,
                    &id,
                    &shared,
                    findings,
                    self.mode != AuditMode::Search,
                    memo,
                    factors,
                );
                if incomplete_shared || !skipped.is_empty() {
                    withhold_partial_witness(&mut joint);
                }
                excluded.extend(skipped);
                joint
            } else if !incomplete_shared && !shared_endpoints.is_empty() {
                contour_witness(id, &shared_endpoints, findings)
            } else {
                unresolved_gate(
                    id,
                    "shared_witness",
                    "the linked scopes lack a complete set of certified observation checks",
                )
            };
            joint.assumptions.extend_from(&shared_premises);
            if !shared_endpoints.is_empty() {
                joint
                    .measures
                    .insert("joint.endpoints".into(), shared_endpoints.join(","));
            }
            joint.measures.insert(
                "joint.scopes".into(),
                scopes.into_iter().collect::<Vec<_>>().join(","),
            );
            findings.insert(joint.obligation_id.clone(), joint);
        }
        let mut seen = BTreeSet::new();
        excluded.retain(|id| seen.insert(id.clone()));
        excluded
    }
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
        active_biases: endpoints
            .iter()
            .flat_map(|(f, _)| f.active_biases.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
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

fn unresolved_gate(id: String, checker: &str, detail: &str) -> Finding {
    Finding {
        obligation_id: id,
        observed: Vec::new(),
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
        finding.assumptions.clone_from(&joint.assumptions);
        finding.active_biases.clone_from(&joint.active_biases);
        finding.bridge_id.clone_from(&joint.bridge_id);
        let bound = |key| q_from_str(joint.measures.get(key)?);
        if let (Some(lo), Some(hi), Some(limit)) =
            (bound("q_dmap.lo"), bound("q_dmap.hi"), q_from_str(limit))
        {
            let value = format!("[{}, {}]", q_canonical(&lo), q_canonical(&hi));
            finding
                .measures
                .insert("q_dmap.lo".into(), q_canonical(&lo));
            finding
                .measures
                .insert("q_dmap.hi".into(), q_canonical(&hi));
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
                        record.value = value;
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

pub(super) fn global_joint(
    program: &ElaboratedProgram,
    name: &str,
    covered: &[&ResolvedCompare],
    findings: &BTreeMap<String, Finding>,
    fixed_point: bool,
    memo: &ComparisonMemo,
    factors: &Factors,
) -> (Finding, Vec<ObligationId>) {
    let mut joint = covered[0].clone();
    joint.name = name.into();
    joint.scope_alpha = None;
    joint.observed.clear();
    joint.judges.retain(|j| !matches!(j.node, Judge::Accept(_)));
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
    // In scope order, seed with the first independent pair, then greedily extend it
    // to a maximal independent subset. A composite probe may overlap both members.
    let mut pair = None;
    'pairs: for (i, left) in covered.iter().enumerate() {
        for (j, right) in covered.iter().enumerate().skip(i + 1) {
            joint.observed.clear();
            append(&mut joint, left);
            append(&mut joint, right);
            if detect_aliased_data_leaves(program, &joint).is_none() {
                pair = Some((i, j));
                break 'pairs;
            }
        }
    }
    joint.observed.clear();
    let mut included = Vec::new();
    let mut skipped = Vec::new();
    if let Some((i, j)) = pair {
        for k in [i, j] {
            append(&mut joint, covered[k]);
            included.push(k);
        }
        for (k, block) in covered.iter().enumerate() {
            if k == i || k == j {
                continue;
            }
            let before = joint.observed.len();
            append(&mut joint, block);
            if let Some(detail) = detect_aliased_data_leaves(program, &joint) {
                skipped.push((&block.name, detail.detail));
                joint.observed.truncate(before);
            } else {
                included.push(k);
            }
        }
    } else {
        // With no independent pair the kernel records its usual shared-data refusal.
        for (k, block) in covered.iter().enumerate() {
            append(&mut joint, block);
            included.push(k);
        }
    }
    let blocks: Vec<_> = included.into_iter().map(|i| covered[i]).collect();
    let discharged: BTreeMap<_, _> = blocks
        .iter()
        .flat_map(|b| findings[&b.name].assumptions.assumptions.values())
        .filter(|a| super::referee_math_premise(&program.resolved, &a.id).is_some())
        .filter_map(|a| Some((&a.id, a.discharged_by.as_ref()?)))
        .collect();
    let proved_premises: Vec<_> = discharged.keys().map(|&id| id.clone()).collect();
    let mut finding = if fixed_point {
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
    fn named_companion_obligations_use_only_their_declaring_scopes() {
        use crate::evaluate::roles::{authority_scopes, has_authority};

        let library = r#"
assumption calibration.p: RegimeApproximation
claim primary_only: 1 == 1 by exact_rational
claim companion_only: 1 == 1 by exact_rational
claim common: 1 == 1 by exact_rational
scope frozen {
    allow calibration.p
    share witness with companion
    check primary_only
    check common
}
scope companion {
    check companion_only
    check common
}
"#;
        let entry = SourceFile::new("entry.plumb", "theory proposal { assume calibration.p }");
        let audit = Audit {
            theory: "proposal",
            scope: "frozen",
            witness: None,
            fixed: None,
            mode: AuditMode::Search,
        };
        for (allow, expected) in [
            ("", [true, false, false]),
            ("allow calibration.p", [true, true, true]),
        ] {
            let source =
                library.replace("scope companion {", &format!("scope companion {{ {allow}"));
            let modules = BTreeMap::from([(
                "referee".into(),
                SourceFile::with_id(FileId(1), "referee.plumb", &source),
            )]);
            let prepared = super::super::prepare(
                std::slice::from_ref(&entry),
                &modules,
                &MemoryStore::default(),
                Some(&audit),
            )
            .unwrap();
            let p = &prepared.program.resolved;
            let grant = &p.theories["proposal"].grants[0];
            for (name, permitted) in ["primary_only", "companion_only", "common"]
                .into_iter()
                .zip(expected)
            {
                assert_eq!(
                    has_authority(p, &authority_scopes(p, name), grant),
                    permitted,
                    "{name}"
                );
            }
        }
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
                "import data (signal)\ntheory proposal { predict signal = 0 }",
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
                if req == "regime.unscreened" && detail.contains("the scope's `allow` policy does not list")));
        }
    }
}

#[cfg(test)]
mod backend_point_tests {
    use super::*;
    use crate::check::MemoryStore;
    use crate::domain::Disposition;

    fn backend_point(library: &str, source: &str) -> super::super::Report {
        let library = SourceFile::with_id(FileId(1), "lab.plumb", library);
        let modules = BTreeMap::from([("lab".into(), library)]);
        let audit = Audit {
            theory: "point",
            scope: "laboratory",
            witness: None,
            fixed: None,
            mode: AuditMode::BackendPoint,
        };
        let source = SourceFile::new("point.plumb", source);
        let prepared =
            crate::check::prepare(&[source], &modules, &MemoryStore::default(), Some(&audit))
                .unwrap();
        crate::check::check_with_lean_evidence(&prepared, &Default::default(), Some(&audit))
    }

    fn needs_common_point(finding: &Finding) {
        assert!(
            matches!(&finding.disposition, Disposition::Evaluated {
            outcome: Outcome::Unresolved { reason: UnresolvedReason::BoundTooLoose, detail }
        } if detail.contains("cannot certify a common point")),
            "{finding:#?}"
        );
    }

    #[test]
    fn backend_named_cuts_need_a_common_point_with_a_shared_nuisance() {
        let library = r#"
role sample.left
role sample.right
nuisance calibration : Dimensionless ~ gaussian(sigma = 1)
measurement left : sample.left = 0 +- 1 { shared calibration along ones }
measurement right : sample.right = 0 +- 1 { shared calibration along ones }
scope laboratory {
  backend solver
  check pair: left, right accept chi2 <= 1, left.chi2 <= 1
}"#;
        let source = "theory point { predict sample.left = 0 predict sample.right = 0 }";
        let report = backend_point(library, source);
        needs_common_point(&report.findings["laboratory::pair"]);

        let independent = library.replace(" { shared calibration along ones }", "");
        let report = backend_point(&independent, source);
        assert_eq!(
            report.findings["laboratory::pair"].disposition.class_key(),
            "compared"
        );
    }

    #[test]
    fn backend_named_cuts_can_each_be_limited_by_the_same_bounded_offset() {
        let library = r#"
role sample.left
role sample.right
bounded offset : abs(delta) <= 2
measurement left : sample.left = 2 +- 1 { shared offset along ones }
measurement right : sample.right = -2 +- 1 { shared offset along ones }
scope laboratory {
  backend solver
  check pair: left, right accept chi2 <= 20, left.chi2 <= 1, right.chi2 <= 1
  check left_only: left accept chi2 <= 1
  check right_only: right accept chi2 <= 1
}"#;
        let source = "theory point { predict sample.left = 0 predict sample.right = 0 }";
        let report = backend_point(library, source);
        for id in ["laboratory::left_only", "laboratory::right_only"] {
            let finding = &report.findings[id];
            assert!(
                matches!(&finding.disposition, Disposition::Evaluated {
                outcome: Outcome::SystematicsLimited { limited_by, .. }
            } if limited_by == &["offset"]),
                "{finding:#?}"
            );
        }
        needs_common_point(&report.findings["laboratory::pair"]);

        let single = library.replace(
            "check pair: left, right accept chi2 <= 20, left.chi2 <= 1, right.chi2 <= 1",
            "check pair: left accept chi2 <= 1, left.chi2 <= 2",
        );
        let report = backend_point(&single, source);
        needs_common_point(&report.findings["laboratory::pair"]);
    }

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

        let library = &modules["lab"].text;
        let source = "theory point { r in [1,11]\n predict sample.direct = r }";
        for (observed, supersession) in [
            ("direct", None),
            (
                "summary",
                Some("summary -> direct when not regime.compressed"),
            ),
        ] {
            let library =
                library.replace("check probe: summary", &format!("check probe: {observed}"));
            let report = backend_point(&library, source);
            let finding = &report.findings["laboratory::probe"];
            assert!(
                matches!(
                    finding.disposition,
                    Disposition::Evaluated {
                        outcome: Outcome::Unresolved {
                            reason: UnresolvedReason::BoundTooLoose,
                            ..
                        }
                    }
                ),
                "{finding:#?}"
            );
            assert_eq!(
                finding.measures.get("supersession").map(String::as_str),
                supersession
            );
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

    #[test]
    fn backend_groups_require_complete_budgets_and_keep_named_cuts() {
        let library = r#"
assumption regime.compressed : RegimeApproximation
role sample.summary
role sample.direct
role sample.retained
inference summary : sample.summary = 1 +- 1 {
  conditioned on fit_model requires regime.compressed
}
measurement direct : sample.direct = 10 +- 1 {
  supersedes_for summary when not regime.compressed
}
measurement retained : sample.retained = 0 +- 1
scope laboratory {
  backend solver
  check probe: summary, retained accept chi2 <= 9, retained.chi2 RETAINED_CUT
  REPLACEMENT
}"#;
        let audit = Audit {
            theory: "point",
            scope: "laboratory",
            witness: None,
            fixed: None,
            mode: AuditMode::BackendPoint,
        };
        for (budget, retained, expected) in [
            ("", "<= 1", "supply a replacement budget"),
            (
                "when direct accept chi2 <= 2",
                "<= 1",
                "complete routed block",
            ),
            ("when direct, retained accept chi2 <= 2", "<= 1", "compared"),
            ("when direct, retained accept chi2 < 2", "<= 1", "conflict"),
            ("when direct, retained accept chi2 <= 2", "< 1", "conflict"),
        ] {
            let modules = BTreeMap::from([(
                "lab".into(),
                SourceFile::with_id(
                    FileId(1),
                    "lab.plumb",
                    library
                        .replace("REPLACEMENT", budget)
                        .replace("RETAINED_CUT", retained),
                ),
            )]);
            let source = SourceFile::new(
                "point.plumb",
                "theory point { r in [9,9]\n predict sample.direct = r\n predict sample.retained = 1\n predict sample.summary = 1 }",
            );
            let prepared =
                crate::check::prepare(&[source], &modules, &MemoryStore::default(), Some(&audit))
                    .unwrap();
            let report = crate::check::check_with_lean_evidence(
                &prepared,
                &Default::default(),
                Some(&audit),
            );
            let finding = &report.findings["laboratory::probe"];
            if let Disposition::Blocked { reason, detail, .. } = &finding.disposition {
                assert_eq!(*reason, RefusalReason::IncompatibleConditioning);
                assert!(detail.contains(expected), "{finding:?}");
            } else {
                assert_eq!(finding.disposition.class_key(), expected, "{finding:?}");
            }
        }
    }
}
