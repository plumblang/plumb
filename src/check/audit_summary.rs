use super::audit::{Audit, Routed, block, evaluate_routed_block, global_joint};
use crate::domain::{
    Accommodation, AuditStatus, AuditSummary, Complexity, Disposition, Finding, NextAction,
    Outcome, RefusalReason,
};
use crate::evaluate::claims::{collect_non_structural_terms, effective_parameters};
use crate::evaluate::compare::{ComparisonMemo, ConstVal, Factors, box_narrowed, eval_const_expr};
use crate::evaluate::consistency::free_parameters;
use crate::evaluate::graph::{Lexical, Node, Target, resolve};
use crate::evaluate::ledger::collect_compare_ledger;
use crate::evaluate::roles::{Owner, Plan, bridges_of, compare_plan, has_theory_authority};
use crate::syntax::ast::{
    BinOp, Expr, ExprKind, Judge, Path, ScopeEntry, ScopePolicy, UnOp, free_names,
};
use crate::syntax::ir::{ElaboratedProgram, ResolvedCompare, ResolvedProgram, ResolvedTheory};
use crate::syntax::span::Span;
use std::collections::{BTreeMap, BTreeSet};

fn resolve_candidate_const_def<'p>(
    p: &'p ResolvedProgram,
    owner: Option<&'p ResolvedTheory>,
    path: &Path,
    locals: &BTreeSet<&str>,
) -> Option<Span> {
    if let [seg] = path.segments.as_slice()
        && locals.contains(seg.text.as_str())
    {
        return None;
    }
    let def = match resolve(
        p,
        Lexical {
            theory: owner,
            owner: None,
        },
        path,
    ) {
        Some(Target::Node(Node::Def(name))) => &p.defs[&name].def,
        Some(Target::Node(Node::TheoryDef(t_name, member))) => &p.theories[&t_name].defs[&member],
        _ => return None,
    };
    (def.params.is_empty() && p.candidate_files.contains(&def.body.span.file))
        .then_some(def.body.span)
}

fn flatten_add<'a>(expr: &'a Expr, neg: bool, out: &mut Vec<(bool, &'a Expr)>) {
    match &expr.kind {
        ExprKind::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            flatten_add(lhs, neg, out);
            flatten_add(rhs, neg, out);
        }
        ExprKind::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            flatten_add(lhs, neg, out);
            flatten_add(rhs, !neg, out);
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            operand,
        } => flatten_add(operand, !neg, out),
        _ => out.push((neg, expr)),
    }
}

fn flatten_mul<'a>(expr: &'a Expr, div: bool, out: &mut Vec<(bool, &'a Expr)>) {
    match &expr.kind {
        ExprKind::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            flatten_mul(lhs, div, out);
            flatten_mul(rhs, div, out);
        }
        ExprKind::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => {
            flatten_mul(lhs, div, out);
            flatten_mul(rhs, !div, out);
        }
        _ => out.push((div, expr)),
    }
}

struct LiteralPricer<'a> {
    program: &'a ElaboratedProgram,
    inlined: BTreeSet<Span>,
    charged_const_defs: BTreeSet<Span>,
}

impl<'a> LiteralPricer<'a> {
    fn price_const_value(
        &mut self,
        owner: Option<&ResolvedTheory>,
        expr: &Expr,
        locals: &BTreeSet<&str>,
        val: &ConstVal,
    ) -> usize {
        if let ExprKind::Name(path) = &expr.kind
            && let Some(def_span) =
                resolve_candidate_const_def(&self.program.resolved, owner, path, locals)
            && !self.charged_const_defs.insert(def_span)
        {
            return 0;
        }
        usize::from(!val.is_structural())
    }

    fn count(
        &mut self,
        expr: &Expr,
        owner: Option<&ResolvedTheory>,
        locals: &BTreeSet<&str>,
    ) -> usize {
        if let Some(val) = eval_const_expr(self.program, owner, expr, locals, &mut self.inlined) {
            return self.price_const_value(owner, expr, locals, &val);
        }
        use ExprKind::*;
        match &expr.kind {
            Binary {
                op: BinOp::Add | BinOp::Sub,
                ..
            } => {
                let mut terms = Vec::new();
                flatten_add(expr, false, &mut terms);
                let mut combined: Option<ConstVal> = None;
                let mut count = 0;
                for (neg, term) in terms {
                    if let Some(val) =
                        eval_const_expr(self.program, owner, term, locals, &mut self.inlined)
                    {
                        let signed = if neg { val.neg() } else { val };
                        combined = match combined {
                            None => Some(signed),
                            Some(acc) => match acc.add(&signed) {
                                Some(sum) => Some(sum),
                                None => {
                                    count += usize::from(!acc.is_structural());
                                    Some(signed)
                                }
                            },
                        };
                    } else {
                        count += self.count(term, owner, locals);
                    }
                }
                if let Some(acc) = combined {
                    count += usize::from(!acc.is_structural());
                }
                count
            }
            Binary {
                op: BinOp::Mul | BinOp::Div,
                ..
            } => {
                let mut factors = Vec::new();
                flatten_mul(expr, false, &mut factors);
                let mut combined: Option<ConstVal> = None;
                let mut count = 0;
                for (div, factor) in factors {
                    if let Some(val) =
                        eval_const_expr(self.program, owner, factor, locals, &mut self.inlined)
                    {
                        let acc = combined.take().unwrap_or_else(ConstVal::one);
                        combined = match if div { acc.div(&val) } else { acc.mul(&val) } {
                            Some(prod) => Some(prod),
                            None => {
                                count += usize::from(!acc.is_structural())
                                    + usize::from(!val.is_structural());
                                None
                            }
                        };
                    } else {
                        count += self.count(factor, owner, locals);
                    }
                }
                if let Some(acc) = combined {
                    count += usize::from(!acc.is_structural());
                }
                count
            }
            Binary { lhs, rhs, .. } => {
                self.count(lhs, owner, locals) + self.count(rhs, owner, locals)
            }
            Unary { operand, .. } | Index { base: operand, .. } | Deriv { body: operand, .. } => {
                self.count(operand, owner, locals)
            }
            Let { var, value, body } => {
                let c_val = self.count(value, owner, locals);
                let mut next = locals.clone();
                next.insert(var.text.as_str());
                c_val + self.count(body, owner, &next)
            }
            Fold {
                var, over, body, ..
            } => {
                let c_over = self.count(over, owner, locals);
                let mut next = locals.clone();
                next.insert(var.text.as_str());
                c_over + self.count(body, owner, &next)
            }
            Chain { first, links } => {
                self.count(first, owner, locals)
                    + links
                        .iter()
                        .map(|(_, e)| self.count(e, owner, locals))
                        .sum::<usize>()
            }
            Call { args, .. } => args
                .iter()
                .map(|a| self.count(&a.value, owner, locals))
                .sum(),
            If { guard, yes, no } => {
                self.count(guard, owner, locals)
                    + self.count(yes, owner, locals)
                    + self.count(no, owner, locals)
            }
            Number(_) | Quantity { .. } => 1,
            Name(_) | Str(_) | Error => 0,
        }
    }
}

fn numeric_literals(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
    free: &BTreeSet<&str>,
) -> usize {
    let p = &program.resolved;
    let mut roots = Vec::new();
    let mut deferred_const_defs = Vec::new();
    for param in &theory.params {
        // Free parameter boxes are already priced in `free_parameters`. Only degenerate
        // point-pinned boxes (`lo == hi`) can smuggle fitted constants, and only one endpoint
        // should be charged.
        if !free.contains(param.name.text.as_str())
            && let Some((lo, _)) = &param.bounds
        {
            roots.push((lo, None, Vec::new()));
        }
    }
    let definition = |d: &'_ crate::syntax::ast::Def| {
        d.params
            .iter()
            .map(|p| p.name.text.clone())
            .collect::<Vec<_>>()
    };
    for d in theory.defs.values() {
        if d.params.is_empty() && p.candidate_files.contains(&d.body.span.file) {
            deferred_const_defs.push((&d.body, Some(theory), Vec::new()));
        } else {
            roots.push((&d.body, Some(theory), definition(d)));
        }
    }
    let mut roles = BTreeSet::new();
    for ancestor in p.theory_chain(theory) {
        for bridge in bridges_of(p, ancestor) {
            for arm in &bridge.arms {
                if roles.insert(arm.label.dotted()) {
                    roots.push((
                        &arm.body,
                        Some(theory),
                        arm.binders.iter().map(|b| b.text.clone()).collect(),
                    ));
                }
            }
        }
    }
    fn visit_roots<'a>(
        p: &'a ResolvedProgram,
        roots: &mut Vec<(&'a Expr, Option<&'a ResolvedTheory>, Vec<String>)>,
        seen: &mut BTreeSet<Span>,
        pricer: &mut LiteralPricer<'a>,
        normal_terms: &mut BTreeSet<String>,
    ) -> usize {
        let definition = |d: &'_ crate::syntax::ast::Def| {
            d.params
                .iter()
                .map(|p| p.name.text.clone())
                .collect::<Vec<_>>()
        };
        let mut count = 0;
        while let Some((expr, owner, binders)) = roots.pop() {
            if !seen.insert(expr.span) {
                continue;
            }
            let local_set: BTreeSet<&str> = binders.iter().map(String::as_str).collect();
            if p.candidate_files.contains(&expr.span.file) {
                count += pricer.count(expr, owner, &local_set);
                collect_non_structural_terms(
                    p,
                    owner.map(|t| t.name.as_str()),
                    expr,
                    binders.iter().cloned(),
                    normal_terms,
                );
            }
            let mut locals: Vec<&str> = binders.iter().map(String::as_str).collect();
            free_names(expr, &mut locals, &mut |path, _| match resolve(
                p,
                Lexical {
                    theory: owner,
                    owner: None,
                },
                path,
            ) {
                Some(Target::Node(Node::Def(name))) => {
                    let d = &p.defs[&name].def;
                    if !pricer.inlined.contains(&d.body.span) {
                        roots.push((&d.body, None, definition(d)));
                    }
                }
                Some(Target::Node(Node::TheoryDef(name, member))) => {
                    let t = &p.theories[&name];
                    let d = &t.defs[&member];
                    if !pricer.inlined.contains(&d.body.span) {
                        roots.push((&d.body, Some(t), definition(d)));
                    }
                }
                _ => {}
            });
        }
        count
    }

    let mut pricer = LiteralPricer {
        program,
        inlined: BTreeSet::new(),
        charged_const_defs: BTreeSet::new(),
    };
    let mut seen = BTreeSet::<Span>::new();
    let mut normal_terms = BTreeSet::new();
    let mut count = visit_roots(p, &mut roots, &mut seen, &mut pricer, &mut normal_terms);
    deferred_const_defs.retain(|(expr, _, _)| !pricer.inlined.contains(&expr.span));
    count += visit_roots(
        p,
        &mut deferred_const_defs,
        &mut seen,
        &mut pricer,
        &mut normal_terms,
    );
    count.max(normal_terms.len())
}

fn plan_effective_parameters(
    p: &ResolvedProgram,
    theory: &ResolvedTheory,
    plan: &Plan<'_>,
) -> BTreeSet<String> {
    let mut read = BTreeSet::new();
    let mut fallback = false;
    for owner in plan.owners() {
        let Owner::Bridge(_) = owner else {
            continue;
        };
        for arm in plan.arms_of(owner) {
            match effective_parameters(
                p,
                &theory.name,
                &arm.body,
                arm.binders.iter().map(|b| b.text.clone()),
            ) {
                Some(used) => read.extend(used),
                None => fallback = true,
            }
        }
    }
    if fallback {
        read.extend(plan.parameters_read().into_iter().map(str::to_owned));
    }
    read
}

#[derive(Default)]
struct CoreMembership {
    proved: BTreeSet<String>,
    possible: BTreeSet<String>,
}

impl CoreMembership {
    fn record(&mut self, finding: &Finding, blocks: &[&ResolvedCompare]) {
        let observations: BTreeSet<_> = blocks
            .iter()
            .flat_map(|b| b.observed.iter().map(Path::dotted))
            .collect();
        if observations.len() == 1 {
            self.proved.extend(observations);
            return;
        }
        if let Some(cores) = finding.measures.get("conflict_cores") {
            self.proved.extend(
                cores
                    .split(';')
                    .flat_map(|core| core.split(','))
                    .map(str::trim)
                    .filter(|name| !name.is_empty())
                    .map(str::to_owned),
            );
        }
        if !finding
            .measures
            .get("conflict_cores.complete")
            .is_some_and(|v| v == "true")
        {
            self.possible.extend(observations);
        }
    }
}

/// Baseline conflict cores, when the refit covers the blocks the candidate evaluated.
fn baseline_conflict_core(
    program: &ElaboratedProgram,
    routed: &Routed,
    scope: &crate::syntax::ir::ResolvedScope,
    baseline: &ResolvedTheory,
    findings: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo,
    factors: &Factors,
) -> Option<CoreMembership> {
    let p = &program.resolved;
    let mut blocks = Vec::new();
    let mut evaluated = BTreeMap::new();
    for entry in &scope.entries {
        let ScopeEntry::AuditBlock { name, .. } = &entry.node else {
            continue;
        };
        let id = scope.block_id(&name.text);
        if !matches!(findings[&id].disposition, Disposition::Evaluated { .. }) {
            continue;
        }
        let block = block(p, routed, &id);
        let mut compare = block.clone();
        compare.model.kind = ExprKind::Name(Path::named(&baseline.name, block.span));
        compare
            .judges
            .retain(|judge| matches!(judge.node, Judge::Accept(_)));
        let finding = evaluate_routed_block(program, &compare, findings, memo, factors);
        if !matches!(
            finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Compared { .. }
                    | Outcome::Conflict { .. }
                    | Outcome::SystematicsLimited { .. },
            }
        ) {
            return None;
        }
        evaluated.insert(compare.name.clone(), finding);
        blocks.push(compare);
    }
    let conflict = |f: &Finding| {
        matches!(
            f.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict { .. }
            }
        )
    };
    let mut core = CoreMembership::default();
    for block in &blocks {
        if conflict(&evaluated[&block.name]) {
            core.record(&evaluated[&block.name], &[block]);
        }
    }
    let covered: Vec<_> = blocks
        .iter()
        .filter(|b| b.method.name.text != "exclusion_contour")
        .collect();
    if covered.len() >= 2 {
        let (joint, _) = global_joint(
            program,
            &scope.block_id("global_joint"),
            &covered,
            &evaluated,
            false,
            memo,
            factors,
        );
        if !matches!(
            joint.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Compared { .. }
                    | Outcome::Conflict { .. }
                    | Outcome::SystematicsLimited { .. },
            }
        ) {
            return None;
        }
        if conflict(&joint) {
            let included: BTreeSet<_> = joint.measures["joint.blocks"].split(',').collect();
            let included = covered
                .into_iter()
                .filter(|b| included.contains(b.name.as_str()))
                .collect::<Vec<_>>();
            core.record(&joint, &included);
        }
    }
    Some(core)
}

enum PredictiveSurplus {
    Clear,
    Unresolved,
    Accommodation(Accommodation),
}

/// The predictive-surplus gate: candidate-added parameters that no observation outside the
/// baseline's conflict cores reads.
#[allow(clippy::too_many_arguments)]
fn accommodation(
    program: &ElaboratedProgram,
    routed: &Routed,
    scope: &crate::syntax::ir::ResolvedScope,
    theory: &ResolvedTheory,
    baseline: &ResolvedTheory,
    added: &BTreeSet<&str>,
    findings: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo,
    factors: &Factors,
) -> PredictiveSurplus {
    let p = &program.resolved;
    let mut readers: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut paths = BTreeMap::new();
    let mut template = None;
    for entry in &scope.entries {
        let ScopeEntry::AuditBlock { name, .. } = &entry.node else {
            continue;
        };
        let block = block(p, routed, &scope.block_id(&name.text));
        template.get_or_insert(block);
        for observed in &block.observed {
            paths.insert(observed.dotted(), observed.clone());
            let mut single = block.clone();
            single.observed = vec![observed.clone()];
            if let Some(Ok(plan)) = compare_plan(p, Some(&program.axes_roles), &single) {
                for param in plan_effective_parameters(p, theory, &plan) {
                    readers.entry(param).or_default().insert(observed.dotted());
                }
            }
        }
    }
    let Some(core) =
        baseline_conflict_core(program, routed, scope, baseline, findings, memo, factors)
    else {
        return PredictiveSurplus::Unresolved;
    };
    let mut touched = BTreeSet::new();
    let parameters: Vec<_> = added
        .iter()
        .filter(|param| {
            readers
                .get(**param)
                .is_some_and(|obs| !obs.is_empty() && obs.is_subset(&core.proved))
        })
        .map(|param| {
            touched.extend(readers[*param].iter().cloned());
            (*param).to_owned()
        })
        .collect();
    if parameters.is_empty() {
        let uncertain = added
            .iter()
            .filter_map(|param| readers.get(*param))
            .any(|obs| {
                !obs.is_empty()
                    && obs
                        .iter()
                        .all(|name| core.proved.contains(name) || core.possible.contains(name))
            });
        return if uncertain {
            PredictiveSurplus::Unresolved
        } else {
            PredictiveSurplus::Clear
        };
    }
    let mut reduced = template
        .expect("a parameter reader has a scope block")
        .clone();
    reduced.observed = touched.iter().map(|name| paths[name].clone()).collect();
    reduced.model.kind = ExprKind::Name(Path::named(&baseline.name, reduced.span));
    PredictiveSurplus::Accommodation(Accommodation {
        parameters,
        conflict_core: core.proved.into_iter().collect(),
        relabeled_assumptions: collect_compare_ledger(program, &reduced)
            .assumptions
            .into_keys()
            .filter(|id| p.assumptions.contains_key(id))
            .collect(),
    })
}

pub(super) fn summarize(
    audit: &Audit<'_>,
    program: &ElaboratedProgram,
    findings: &BTreeMap<String, Finding>,
    routed: &Routed,
    memo: &ComparisonMemo,
    factors: &Factors,
    has_joint_excluded: bool,
) -> AuditSummary {
    let p = &program.resolved;
    let theory = &p.theories[audit.theory];
    let scope = &p.scopes[audit.scope];
    let policies: Vec<_> = scope
        .entries
        .iter()
        .filter_map(|e| match &e.node {
            ScopeEntry::Policy(policy) => Some(policy),
            _ => None,
        })
        .collect();
    let baseline = policies.iter().find_map(|policy| match policy {
        ScopePolicy::Baseline(name) => p.theories.get(&name.dotted()),
        _ => None,
    });
    let free = free_parameters(program, theory);
    let common_baseline = baseline.and_then(|base| {
        let reference = p.theory_chain(base);
        p.theory_chain(theory)
            .into_iter()
            .find(|t| reference.iter().any(|r| r.name == t.name))
    });
    let inherited = common_baseline
        .map(|base| free_parameters(program, base))
        .unwrap_or_default();
    let added: BTreeSet<_> = free.difference(&inherited).copied().collect();
    let priced_free_parameters = added.len();
    let mut read = BTreeSet::new();
    let mut mentioned = BTreeSet::new();
    let mut assessed = Vec::new();
    let mut candidate = BTreeSet::new();
    let mut grants = |t: &ResolvedTheory, selected: bool| {
        let mut grants = BTreeSet::new();
        let mut record = |path: &Path, authorized: bool| {
            if let Some(a) = p.assumptions.get(&path.dotted()) {
                if selected && p.candidate_grants.contains_key(&path.span) {
                    candidate.insert(a.name.clone());
                }
                if authorized {
                    grants.insert(a.name.clone());
                }
            }
        };
        let theory_auth = has_theory_authority(p, t, |c, a| box_narrowed(program, c, a));
        t.grants.iter().for_each(|g| {
            record(
                g,
                crate::evaluate::roles::theory_grant_authorized(p, g, theory_auth),
            )
        });
        for entry in &scope.entries {
            let id = match &entry.node {
                ScopeEntry::AuditBlock { name, .. } => scope.block_id(&name.text),
                ScopeEntry::Open { name, .. } => name.dotted(),
                ScopeEntry::Obligation { target, .. } => target.dotted(),
                ScopeEntry::Policy(_) => continue,
            };
            if selected {
                assessed.push(&findings[&id]);
            }
            if !matches!(entry.node, ScopeEntry::AuditBlock { .. }) {
                continue;
            }
            // Baseline grants are read on the declared observations, so a premise the candidate
            // dropped still counts as dropped after its block is routed to a deeper tier.
            let block = if selected {
                block(p, routed, &id)
            } else {
                &p.compares[&id]
            };
            let mut compare = block.clone();
            compare.model.kind = ExprKind::Name(Path::named(&t.name, block.span));
            if let Some(Ok(plan)) = compare_plan(p, Some(&program.axes_roles), &compare) {
                if selected && !added.is_empty() {
                    mentioned.extend(plan.parameters_read());
                    if !added.is_disjoint(&plan.parameters_read()) {
                        read.extend(plan_effective_parameters(p, t, &plan));
                    }
                }
                plan.grants()
                    .into_iter()
                    .for_each(|(g, _)| record(g, crate::evaluate::roles::has_authority(p, g)));
            }
        }
        grants
    };
    let current = grants(theory, true);
    let dropped_assumptions = baseline
        .map(|base| grants(base, false).difference(&current).count())
        .unwrap_or(0);
    let numeric_literals = numeric_literals(program, theory, &free);
    let complexity = Complexity {
        free_parameters: priced_free_parameters,
        numeric_literals,
        dropped_assumptions,
        candidate_assumptions: candidate.len(),
        price: priced_free_parameters + numeric_literals + dropped_assumptions,
    };
    let exceeded_limits: Vec<_> = policies
        .into_iter()
        .filter(|policy| match policy {
            ScopePolicy::Price(max) => complexity.price > *max,
            ScopePolicy::FreeParameters(max) => priced_free_parameters > *max,
            _ => false,
        })
        .map(ScopePolicy::text)
        .collect();
    let mut unused: BTreeSet<_> = added
        .iter()
        .copied()
        .filter(|name| !read.contains(*name))
        .collect();
    // A parameter measured by a different frozen scope may be absent from this probe.
    // A knob mentioned here but cancelled algebraically still counts as unused.
    if common_baseline.is_some()
        && unused.iter().any(|name| !mentioned.contains(name))
        && let Some(template) = scope.entries.iter().find_map(|e| match &e.node {
            ScopeEntry::AuditBlock { name, .. } => p.compares.get(&scope.block_id(&name.text)),
            _ => None,
        })
    {
        for other in p.scopes.values().filter(|other| {
            other.name != scope.name && !p.candidate_files.contains(&other.span.file)
        }) {
            for entry in &other.entries {
                let ScopeEntry::AuditBlock { observed, .. } = &entry.node else {
                    continue;
                };
                let mut compare = template.clone();
                compare.observed.clone_from(observed);
                if let Some(Ok(plan)) = compare_plan(p, Some(&program.axes_roles), &compare)
                    && plan
                        .parameters_read()
                        .iter()
                        .any(|n| unused.contains(n) && !mentioned.contains(n))
                {
                    let measured = plan_effective_parameters(p, theory, &plan);
                    unused.retain(|n| mentioned.contains(n) || !measured.contains(*n));
                }
            }
        }
    }
    let unused_parameters: Vec<_> = unused.into_iter().map(str::to_owned).collect();
    if let Some(joint) = findings.get(&scope.block_id("global_joint")) {
        assessed.push(joint);
    }
    let has = |key| assessed.iter().any(|f| f.disposition.class_key() == key);
    let uncovered = has("blocked")
        || has("unassessed")
        || has("out_of_scope")
        || assessed.is_empty()
        || has_joint_excluded;
    let vacuous = !exceeded_limits.is_empty()
        || has("non_identifiable")
        || (!unused_parameters.is_empty() && has("compared"));
    // TODO: derive per-block chi2 cuts from the scope's `alpha` and each block's dof; until then
    // `alpha` is hashed scope metadata and the `accept` budgets alone judge each block.
    let mut statuses = [
        (has("conflict"), AuditStatus::Contradicted),
        (uncovered, AuditStatus::Uncovered),
        (vacuous, AuditStatus::Vacuous),
        (has("unresolved"), AuditStatus::Unresolved),
        (has("systematics_limited"), AuditStatus::SystematicsLimited),
    ]
    .into_iter()
    .filter_map(|(present, status)| present.then_some(status));
    let mut status = statuses.next().unwrap_or(AuditStatus::NotContradicted);
    let secondary_statuses: Vec<_> = statuses.collect();
    let mut next_action = match status {
        AuditStatus::Contradicted => NextAction::Retire,
        AuditStatus::Uncovered => {
            let missing = assessed.iter().any(|f| {
                matches!(
                    f.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::MissingBridge,
                        ..
                    }
                )
            });
            if missing {
                NextAction::ProvideBridge
            } else {
                NextAction::EscalateTier
            }
        }
        AuditStatus::Vacuous => NextAction::ReduceFreedom,
        AuditStatus::Unresolved => NextAction::SupplyWitness,
        AuditStatus::SystematicsLimited => NextAction::TightenOrJustify,
        AuditStatus::NotContradicted | AuditStatus::Accommodation => NextAction::HoldForPromotion,
    };
    let mut accommodation = None;
    if let Some(base) =
        baseline.filter(|_| status == AuditStatus::NotContradicted && !added.is_empty())
    {
        match self::accommodation(
            program, routed, scope, theory, base, &added, findings, memo, factors,
        ) {
            PredictiveSurplus::Accommodation(evidence) => {
                accommodation = Some(evidence);
                (status, next_action) = (AuditStatus::Accommodation, NextAction::ReduceFreedom);
            }
            PredictiveSurplus::Unresolved => {
                (status, next_action) = (AuditStatus::Unresolved, NextAction::EscalateTier);
            }
            PredictiveSurplus::Clear => {}
        }
    }
    let unsatisfied_conditioning = assessed
        .iter()
        .filter_map(|f| match &f.disposition {
            Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning,
                blocked_by: Some(missing),
                ..
            } => Some(missing.clone()),
            _ => None,
        })
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    AuditSummary {
        status,
        secondary_statuses,
        next_action,
        complexity,
        unused_parameters,
        exceeded_limits,
        unsatisfied_conditioning,
        fixed_parameters: audit.fixed.cloned().unwrap_or_default(),
        accommodation,
    }
}
