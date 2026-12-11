use super::audit::{
    Audit, Routed, block, evaluate_routed_block, global_joint, jointly_eligible, q_dmap_gate,
    route_predecessors, routing_premises, supersedable_observations,
};
use crate::module_cache::ReplaySession;
use plumb_domain::{
    Accommodation, AuditStatus, AuditSummary, Complexity, Disposition, Finding, LimitMetric,
    NextAction, Outcome, RefusalReason, StudyAdmission, StudyLimit,
};
use plumb_evaluate::claims::{collect_non_structural_terms, effective_parameters};
use plumb_evaluate::compare::{
    ComparisonMemo, ConstVal, Factors, LiteralSite, box_narrowed, conditioning_premises,
    eval_const_expr, literal_site,
};
use plumb_evaluate::consistency::{free_parameters, theory_parameter_ranges};
use plumb_evaluate::graph::{Lexical, Node, Target, resolve};
use plumb_evaluate::lean::LeanEvidence;
use plumb_evaluate::ledger::collect_compare_ledger;
use plumb_evaluate::roles::{
    Owner, Plan, bridges_of, compare_plan, has_authority, has_theory_authority,
    routing_rule_grants, surviving_compare_grants, theory_bridge_grants, theory_grant_authorized,
};
use plumb_syntax::ast::{
    BinOp, Expr, ExprKind, Judge, Path, ScopeEntry, ScopePolicy, UnOp, expression_names,
};
use plumb_syntax::ir::{
    ElaboratedProgram, ResolvedCompare, ResolvedProgram, ResolvedScope, ResolvedTheory, symbol_id,
};
use std::collections::{BTreeMap, BTreeSet};

fn resolve_candidate_const_def<'p>(
    p: &'p ResolvedProgram,
    owner: Option<&'p ResolvedTheory>,
    path: &Path,
    locals: &BTreeSet<&str>,
) -> Option<LiteralSite> {
    if let [seg] = path.segments.as_slice()
        && locals.contains(seg.text.as_str())
    {
        return None;
    }
    let (def, owner, mixed) = match resolve(
        p,
        Lexical {
            theory: owner,
            owner: None,
        },
        path,
        plumb_syntax::ast::NameUse::Value,
    ) {
        Some(Target::Node(Node::Def(name))) => (&p.defs[&name].def, None, false),
        Some(Target::Node(Node::TheoryDef(t_name, member))) => {
            let t = &p.theories[&t_name];
            (
                &t.defs[&member],
                Some(t),
                p.candidate_mixin_member(t, &member),
            )
        }
        _ => return None,
    };
    (def.guard.is_none()
        && def.params.is_empty()
        && (mixed || p.candidate_files.contains(&def.body.span.file)))
    .then(|| literal_site(&def.body, owner))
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
    ranges: BTreeMap<String, BTreeMap<String, plumb_evaluate::num::Interval>>,
    inlined: BTreeSet<LiteralSite>,
    charged_const_defs: BTreeSet<LiteralSite>,
    where_literals: usize,
}

impl<'a> LiteralPricer<'a> {
    fn normalized_terms(
        &mut self,
        owner: Option<&ResolvedTheory>,
        expr: &Expr,
        binders: &[String],
        out: &mut BTreeSet<String>,
    ) -> bool {
        let ranges = owner.map(|t| {
            &*self
                .ranges
                .entry(t.name.clone())
                .or_insert_with(|| theory_parameter_ranges(self.program, t))
        });
        collect_non_structural_terms(
            &self.program.resolved,
            owner.map(|t| t.name.as_str()),
            expr,
            binders.iter().cloned(),
            ranges,
            out,
        )
    }

    fn count_where(&mut self, expr: &Expr, theory: &ResolvedTheory) -> usize {
        let mut pending = vec![expr];
        let mut count = 0;
        while let Some(expr) = pending.pop() {
            match &expr.kind {
                ExprKind::Binary {
                    op: BinOp::And | BinOp::Or,
                    lhs,
                    rhs,
                } => {
                    pending.extend([rhs.as_ref(), lhs.as_ref()]);
                }
                ExprKind::Unary {
                    op: UnOp::Not,
                    operand,
                } => pending.push(operand),
                ExprKind::Chain { first, links } => {
                    pending.extend(links.iter().rev().map(|(_, operand)| operand));
                    pending.push(first);
                }
                _ => {
                    let mut terms = BTreeSet::new();
                    let normalized = self.normalized_terms(Some(theory), expr, &[], &mut terms);
                    let syntactic = self.count(expr, Some(theory), &BTreeSet::new());
                    count += if normalized {
                        terms.len()
                    } else {
                        syntactic.max(terms.len())
                    };
                }
            }
        }
        count
    }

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
            Lookup {
                var,
                table,
                predicate,
                body,
            } => {
                let c_table = self.count(table, owner, locals);
                let mut next = locals.clone();
                next.insert(var.text.as_str());
                c_table + self.count(predicate, owner, &next) + self.count(body, owner, &next)
            }
            RowIndex { table, index } => {
                self.count(table, owner, locals) + self.count(index, owner, locals)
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
            Array(items) => items
                .iter()
                .map(|item| self.count(item, owner, locals))
                .sum(),
            Subscript { base, index } => {
                self.count(base, owner, locals) + self.count(index, owner, locals)
            }
            Number(_) | Quantity { .. } => 1,
            Name(_) | Str(_) | Error => 0,
        }
    }
}

struct LiteralRoot<'a> {
    expr: &'a Expr,
    theory: Option<&'a ResolvedTheory>,
    binders: Vec<String>,
    from_candidate_mixin: bool,
}

impl<'a> LiteralRoot<'a> {
    fn def(
        def: &'a plumb_syntax::ast::Def,
        theory: Option<&'a ResolvedTheory>,
        mixed: bool,
    ) -> Self {
        Self {
            expr: &def.body,
            theory,
            binders: def.params.iter().map(|p| p.name.text.clone()).collect(),
            from_candidate_mixin: mixed,
        }
    }

    fn def_expressions(
        def: &'a plumb_syntax::ast::Def,
        theory: Option<&'a ResolvedTheory>,
        mixed: bool,
    ) -> impl Iterator<Item = Self> {
        let binders: Vec<String> = def.params.iter().map(|p| p.name.text.clone()).collect();
        def.expressions().map(move |expr| Self {
            expr,
            theory,
            binders: binders.clone(),
            from_candidate_mixin: mixed,
        })
    }

    fn is_candidate(&self, p: &ResolvedProgram) -> bool {
        self.from_candidate_mixin || p.candidate_files.contains(&self.expr.span.file)
    }
}

fn price_expression(
    pricer: &mut LiteralPricer<'_>,
    owner: Option<&ResolvedTheory>,
    expr: &Expr,
    binders: &[String],
    locals: &BTreeSet<&str>,
    terms: &mut BTreeSet<String>,
) -> usize {
    fn price_operand(
        pricer: &mut LiteralPricer<'_>,
        owner: Option<&ResolvedTheory>,
        operand: &Expr,
        binders: &[String],
        locals: &BTreeSet<&str>,
        terms: &mut BTreeSet<String>,
    ) -> usize {
        let mut normal = BTreeSet::new();
        pricer.normalized_terms(owner, operand, binders, &mut normal);
        let count = pricer.count(operand, owner, locals).max(normal.len());
        terms.extend(normal);
        count
    }

    match &expr.kind {
        ExprKind::Chain { first, links } => std::iter::once(first.as_ref())
            .chain(links.iter().map(|(_, rhs)| rhs))
            .map(|operand| price_operand(pricer, owner, operand, binders, locals, terms))
            .sum(),
        ExprKind::Binary {
            op: BinOp::And | BinOp::Or,
            lhs,
            rhs,
        } => {
            price_expression(pricer, owner, lhs, binders, locals, terms)
                + price_expression(pricer, owner, rhs, binders, locals, terms)
        }
        ExprKind::Unary {
            op: UnOp::Not,
            operand,
        } => price_expression(pricer, owner, operand, binders, locals, terms),
        _ => {
            pricer.normalized_terms(owner, expr, binders, terms);
            pricer.count(expr, owner, locals)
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
    let where_clauses: BTreeSet<_> = theory
        .constraints
        .iter()
        .map(|constraint| constraint.predicate.span)
        .collect();
    roots.extend(theory.constraints.iter().map(|constraint| LiteralRoot {
        expr: &constraint.predicate,
        theory: Some(theory),
        binders: Vec::new(),
        from_candidate_mixin: false,
    }));
    for param in &theory.params {
        // Free parameter boxes are already priced in `free_parameters`. Only degenerate
        // point-pinned boxes (`lo == hi`) can smuggle fitted constants, and only one endpoint
        // should be charged.
        if !free.contains(param.name.text.as_str())
            && let Some((lo, _)) = &param.bounds
        {
            roots.push(LiteralRoot {
                expr: lo,
                theory: None,
                binders: Vec::new(),
                from_candidate_mixin: p.candidate_mixin_member(theory, &param.name.text),
            });
        }
    }
    for (name, def) in &theory.defs {
        let mixed = p.candidate_mixin_member(theory, name);
        let root = LiteralRoot::def(def, Some(theory), mixed);
        if def.guard.is_none() && def.params.is_empty() && root.is_candidate(p) {
            deferred_const_defs.push(root);
        } else {
            roots.extend(LiteralRoot::def_expressions(def, Some(theory), mixed));
        }
    }
    let mut roles = BTreeSet::new();
    for ancestor in p.theory_chain(theory) {
        for bridge in bridges_of(p, ancestor) {
            for arm in &bridge.arms {
                if roles.insert(arm.label.dotted()) {
                    roots.push(LiteralRoot {
                        expr: &arm.body,
                        theory: Some(theory),
                        binders: arm
                            .binders
                            .iter()
                            .map(|b| b.text.clone())
                            .chain(bridge.targets.iter().map(|target| {
                                format!(
                                    "{}.{role}",
                                    plumb_syntax::ast::ROLE_REF,
                                    role = target.dotted()
                                )
                            }))
                            .collect(),
                        from_candidate_mixin: bridge.mixin.is_some()
                            && p.candidate_files.contains(&bridge.span.file),
                    });
                }
            }
        }
    }
    fn visit_roots<'a>(
        p: &'a ResolvedProgram,
        roots: &mut Vec<LiteralRoot<'a>>,
        seen: &mut BTreeSet<LiteralSite>,
        pricer: &mut LiteralPricer<'a>,
        normal_terms: &mut BTreeSet<String>,
        where_clauses: &BTreeSet<plumb_syntax::span::Span>,
    ) -> usize {
        let mut count = 0;
        while let Some(root) = roots.pop() {
            let expr = root.expr;
            let owner = root.theory;
            if !seen.insert(literal_site(expr, owner)) {
                continue;
            }
            let binders = &root.binders;
            let local_set: BTreeSet<&str> = binders.iter().map(String::as_str).collect();
            if root.is_candidate(p) {
                if let Some(theory) = owner.filter(|_| where_clauses.contains(&expr.span)) {
                    pricer.where_literals += pricer.count_where(expr, theory);
                } else {
                    count +=
                        price_expression(pricer, owner, expr, binders, &local_set, normal_terms);
                }
            }
            let mut locals: Vec<&str> = binders.iter().map(String::as_str).collect();
            expression_names(expr, &mut locals, false, &mut |path, call| match resolve(
                p,
                Lexical {
                    theory: owner,
                    owner: None,
                },
                path,
                call,
            ) {
                Some(Target::Node(Node::Def(name))) => {
                    let d = &p.defs[&name].def;
                    if !pricer.inlined.contains(&literal_site(&d.body, None)) {
                        roots.extend(LiteralRoot::def_expressions(d, None, false));
                    }
                }
                Some(Target::Node(Node::TheoryDef(name, member))) => {
                    let t = &p.theories[&name];
                    let d = &t.defs[&member];
                    if !pricer.inlined.contains(&literal_site(&d.body, Some(t))) {
                        roots.extend(LiteralRoot::def_expressions(
                            d,
                            Some(t),
                            p.candidate_mixin_member(t, &member),
                        ));
                    }
                }
                _ => {}
            });
        }
        count
    }

    let mut pricer = LiteralPricer {
        program,
        ranges: BTreeMap::new(),
        inlined: BTreeSet::new(),
        charged_const_defs: BTreeSet::new(),
        where_literals: 0,
    };
    let mut seen = BTreeSet::new();
    let mut normal_terms = BTreeSet::new();
    let mut count = visit_roots(
        p,
        &mut roots,
        &mut seen,
        &mut pricer,
        &mut normal_terms,
        &where_clauses,
    );
    deferred_const_defs.retain(|root| {
        !pricer
            .inlined
            .contains(&literal_site(root.expr, root.theory))
    });
    count += visit_roots(
        p,
        &mut deferred_const_defs,
        &mut seen,
        &mut pricer,
        &mut normal_terms,
        &where_clauses,
    );
    count.max(normal_terms.len()) + pricer.where_literals
}

fn plan_effective_parameters(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
    plan: &Plan<'_>,
) -> BTreeSet<String> {
    let p = &program.resolved;
    let ranges = theory_parameter_ranges(program, theory);
    let mut read = BTreeSet::new();
    let mut fallback = false;
    for owner in plan.owners() {
        let Owner::Bridge(_) = owner else {
            continue;
        };
        for arm in plan.arms_of(owner) {
            for locals in plan.arm_locals(arm) {
                match effective_parameters(
                    p,
                    &theory.name,
                    &arm.body,
                    locals.into_iter().map(str::to_owned),
                    &ranges,
                ) {
                    Some(used) => read.extend(used),
                    None => fallback = true,
                }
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
    fn mark_possible(&mut self, blocks: &[&ResolvedCompare]) {
        self.possible.extend(
            blocks
                .iter()
                .flat_map(|block| block.observed.iter().map(Path::dotted)),
        );
    }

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

    fn record_joint(&mut self, finding: &Finding, blocks: &[&ResolvedCompare]) {
        let included: BTreeSet<_> = finding.measures["joint.blocks"].split(',').collect();
        let included = blocks
            .iter()
            .copied()
            .filter(|b| included.contains(b.name.as_str()))
            .collect::<Vec<_>>();
        self.record(finding, &included);
    }
}

fn record_q_dmap_cores(
    core: &mut CoreMembership,
    blocks: &[&ResolvedCompare],
    partition: Disposition,
    test: impl Fn(&[&ResolvedCompare]) -> Disposition,
) {
    // For independent blocks, adding nonnegative excess chi2 cannot lower the partition tension.
    if matches!(
        partition,
        Disposition::Evaluated {
            outcome: Outcome::Compared { .. } | Outcome::ConditionalResult { .. },
        }
    ) {
        return;
    }
    const MAX_SUBSET_EVALUATIONS: usize = 256;
    let mut blocks = blocks.to_vec();
    blocks.sort_unstable_by_key(|block| block.name.as_str());
    let mut budget = MAX_SUBSET_EVALUATIONS;
    let mut incomplete = false;
    // Single blocks have no partition tension. At each larger size, only extend
    // subsets whose immediate predecessors all passed.
    let mut passed: BTreeSet<_> = (0..blocks.len()).map(|i| vec![i]).collect();
    'sizes: while !passed.is_empty() {
        let mut next_passed = BTreeSet::new();
        for prefix in &passed {
            for last in prefix[prefix.len() - 1] + 1..blocks.len() {
                let mut indices = prefix.clone();
                indices.push(last);
                if (0..prefix.len()).any(|omit| {
                    let mut predecessor = indices.clone();
                    predecessor.remove(omit);
                    !passed.contains(&predecessor)
                }) {
                    continue;
                }
                if budget == 0 {
                    incomplete = true;
                    break 'sizes;
                }
                budget -= 1;
                let subset: Vec<_> = indices.iter().map(|&i| blocks[i]).collect();
                let disposition = if subset.len() == blocks.len() {
                    partition.clone()
                } else {
                    test(&subset)
                };
                match disposition {
                    Disposition::Evaluated {
                        outcome: Outcome::Compared { .. } | Outcome::ConditionalResult { .. },
                    } => {
                        next_passed.insert(indices);
                    }
                    Disposition::Evaluated {
                        outcome: Outcome::Conflict { .. },
                    } => {
                        let membership = if subset.iter().all(|b| b.observed.len() == 1) {
                            &mut core.proved
                        } else {
                            &mut core.possible
                        };
                        membership.extend(
                            subset
                                .iter()
                                .flat_map(|b| b.observed.iter().map(Path::dotted)),
                        );
                    }
                    _ => incomplete = true,
                }
            }
        }
        passed = next_passed;
    }
    if incomplete {
        core.mark_possible(&blocks);
    }
}

fn scope_blocks(scope: &ResolvedScope) -> impl Iterator<Item = String> {
    scope.entries.iter().filter_map(|entry| match &entry.node {
        ScopeEntry::AuditBlock { name, .. } => Some(scope.block_id(&name.text)),
        _ => None,
    })
}

fn scope_baseline<'p>(p: &'p ResolvedProgram, scope: &ResolvedScope) -> Option<&'p ResolvedTheory> {
    scope.entries.iter().find_map(|entry| match &entry.node {
        ScopeEntry::Policy(ScopePolicy::Baseline(name)) => p.theories.get(&name.dotted()),
        _ => None,
    })
}

fn baseline_block(block: &ResolvedCompare, baseline: &ResolvedTheory) -> ResolvedCompare {
    let mut compare = block.clone();
    compare.model.kind = ExprKind::Name(Path::named(&baseline.name, block.span));
    compare
        .judges
        .retain(|judge| matches!(judge.node, Judge::Accept(_)));
    compare
}

/// Observations of the certified conflict cores of the baseline against the active scope blocks.
fn baseline_conflict_core(
    program: &ElaboratedProgram,
    routed: &Routed,
    scope: &ResolvedScope,
    baseline: &ResolvedTheory,
    findings: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo,
    factors: &Factors,
) -> CoreMembership {
    let mut replay = program.clone();
    let p = &mut replay.resolved;
    let block_ids: BTreeSet<_> = p.active_scopes().flat_map(scope_blocks).collect();
    for id in &block_ids {
        // Refit the baseline on the same observations and cuts the candidate faced.
        let compare = p.compares.get_mut(id).expect("scope block");
        if let Some(routed) = routed.get(id) {
            compare.clone_from(routed);
        }
        compare.model.kind = ExprKind::Name(Path::named(&baseline.name, compare.span));
        compare
            .judges
            .retain(|judge| matches!(judge.node, Judge::Accept(_)));
    }
    let program = &replay;
    let p = &program.resolved;
    let (order, deps) = super::obligation_plan(program);
    let mut blocks = BTreeMap::new();
    let mut evaluated = BTreeMap::new();
    let mut core = CoreMembership::default();
    for id in order {
        let (upstream, blocker) =
            super::upstream_evidence(program, &id, None, factors, &deps[&id], &evaluated);
        if let Some(blocker) = blocker {
            if block_ids.contains(&id) {
                core.mark_possible(&[&p.compares[&id]]);
            }
            evaluated.insert(id.clone(), super::blocked_upstream(&id, upstream, blocker));
            continue;
        }
        if !block_ids.contains(&id) {
            if let Some(finding) = findings.get(&id) {
                let mut finding = finding.clone();
                finding.assumptions.extend_from(&upstream);
                evaluated.insert(id, finding);
            }
            continue;
        }
        let compare = &p.compares[&id];
        let mut finding = evaluate_routed_block(program, compare, &evaluated, memo, factors);
        if jointly_eligible(&finding) {
            blocks.insert(id.clone(), compare);
        } else {
            core.mark_possible(&[compare]);
        }
        finding.assumptions.extend_from(&upstream);
        evaluated.insert(id, finding);
    }
    let conflict = |f: &Finding| {
        matches!(
            f.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict { .. }
            }
        )
    };
    for &block in blocks.values() {
        if conflict(&evaluated[&block.name]) {
            core.record(&evaluated[&block.name], &[block]);
        }
    }
    let mut shared = Vec::new();
    let mut scopes_with_likelihoods = 0;
    let mut incomplete_shared = false;
    for member in p.active_scopes() {
        let mut complete = true;
        let covered: Vec<_> = scope_blocks(member)
            .filter(|id| p.compares[id].method.name.text != "exclusion_contour")
            .filter_map(|id| {
                let block = blocks.get(&id).copied();
                complete &= block.is_some();
                block
            })
            .collect();
        incomplete_shared |= !complete;
        let limit = member.q_dmap_limit();
        if covered.len() >= 2 {
            let joint_id = member.block_id("global_joint");
            let (joint, skipped) = global_joint(
                program, &joint_id, &covered, &evaluated, false, memo, factors,
            );
            complete &= skipped.is_empty() && jointly_eligible(&joint);
            if conflict(&joint) {
                core.record_joint(&joint, &covered);
            }
            if let Some(limit) = limit {
                let tension_id = member.block_id("q_dmap");
                let partition = q_dmap_gate(
                    tension_id.clone(),
                    limit,
                    skipped.is_empty().then_some(&joint),
                )
                .disposition;
                record_q_dmap_cores(&mut core, &covered, partition, |subset| {
                    let (joint, skipped) =
                        global_joint(program, &joint_id, subset, &evaluated, false, memo, factors);
                    q_dmap_gate(
                        tension_id.clone(),
                        limit,
                        skipped.is_empty().then_some(&joint),
                    )
                    .disposition
                });
            }
        }
        if !complete {
            // An omitted block could form a core with any of the covered blocks.
            core.mark_possible(&covered);
        }
        scopes_with_likelihoods += usize::from(!complete || !covered.is_empty());
        shared.extend(covered);
    }
    if scopes_with_likelihoods > 1 {
        if shared.len() >= 2 {
            let (joint, skipped) = global_joint(
                program,
                &scope.block_id("shared_witness"),
                &shared,
                &evaluated,
                false,
                memo,
                factors,
            );
            incomplete_shared |= !skipped.is_empty() || !jointly_eligible(&joint);
            if conflict(&joint) {
                core.record_joint(&joint, &shared);
            }
        }
        if incomplete_shared {
            core.mark_possible(&shared);
        }
    }
    core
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
    scope: &ResolvedScope,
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
    for id in p.active_scopes().flat_map(scope_blocks) {
        let block = block(p, routed, &id);
        template.get_or_insert(block);
        for observed in &block.observed {
            paths.insert(observed.dotted(), observed.clone());
            let mut single = block.clone();
            single.observed = vec![observed.clone()];
            if let Some(Ok(plan)) = compare_plan(p, Some(program), &single) {
                for param in plan_effective_parameters(program, theory, &plan) {
                    readers.entry(param).or_default().insert(observed.dotted());
                }
            }
        }
    }
    let core = baseline_conflict_core(program, routed, scope, baseline, findings, memo, factors);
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

#[allow(clippy::too_many_arguments)]
pub(super) fn summarize(
    audit: &Audit<'_>,
    program: &ElaboratedProgram,
    findings: &BTreeMap<String, Finding>,
    routed: &Routed,
    memo: &ComparisonMemo,
    factors: &Factors,
    evidence: &LeanEvidence,
    seeds: &crate::module_cache::Seeds,
    replays: &ReplaySession,
    has_joint_excluded: bool,
) -> AuditSummary {
    let p = &program.resolved;
    let theory = &p.theories[audit.theory];
    let scope = &p.scopes[audit.scope];
    let baseline = scope_baseline(p, scope);
    let free = free_parameters(program, theory);
    let common_ancestor = |base: &ResolvedTheory| {
        let reference: BTreeSet<_> = p
            .theory_chain(base)
            .into_iter()
            .map(|t| symbol_id(p, &t.name))
            .collect();
        p.theory_chain(theory)
            .into_iter()
            .find(|t| reference.contains(&symbol_id(p, &t.name)))
    };
    let added_parameters = |base: Option<&ResolvedTheory>| {
        let mut inherited = base
            .and_then(common_ancestor)
            .map(|ancestor| free_parameters(program, ancestor))
            .unwrap_or_default();
        if let Some(base) = base {
            let baseline_free = free_parameters(program, base);
            inherited.retain(|name| baseline_free.contains(name));
        }
        free.difference(&inherited)
            .copied()
            .collect::<BTreeSet<_>>()
    };
    let priced_free_parameters = |base: Option<&ResolvedTheory>, added: &BTreeSet<&str>| {
        let widened = base
            .into_iter()
            .flat_map(|base| {
                theory.params.iter().filter(move |param| {
                    let name = &param.name.text;
                    base.params.iter().any(|prior| {
                        prior.name.text == *name && !box_narrowed(program, param, prior)
                    })
                })
            })
            .map(|param| param.name.text.as_str())
            .collect::<BTreeSet<_>>();
        added.union(&widened).count()
    };
    let baselines = || {
        p.active_scopes()
            .filter_map(|member| scope_baseline(p, member))
    };
    let mut added = added_parameters(baseline);
    let primary_free_parameters = priced_free_parameters(baseline, &added);
    added.extend(
        p.active_scopes()
            .filter(|member| member.name != scope.name)
            .flat_map(|member| added_parameters(scope_baseline(p, member))),
    );
    let mut read = BTreeSet::new();
    let mut mentioned = BTreeSet::new();
    let withdrawals: BTreeSet<_> = p
        .theory_chain(theory)
        .into_iter()
        .flat_map(|level| &level.without)
        .map(|grant| symbol_id(p, &grant.dotted()))
        .collect();
    let routing_by_block: BTreeMap<_, _> = p
        .active_scopes()
        .flat_map(|member| {
            member.entries.iter().filter_map(move |entry| {
                let ScopeEntry::AuditBlock { name, observed, .. } = &entry.node else {
                    return None;
                };
                let roots: Vec<_> = observed.iter().map(Path::dotted).collect();
                let roots: Vec<_> = roots.iter().map(String::as_str).collect();
                Some((
                    member.block_id(&name.text),
                    routing_premises(program, &member.name, &roots),
                ))
            })
        })
        .collect();
    // Baseline grants priced on a replay that discharges premises and routes the baseline itself.
    let baseline_replays: BTreeMap<_, _> = baselines()
        .filter(|base| base.name != theory.name)
        .filter(|_| {
            p.assumptions
                .values()
                .any(|a| a.discharging_claim().is_some())
                || p.active_scopes()
                    .any(|member| !supersedable_observations(p, &member.name).is_empty())
        })
        .map(|base| {
            let mut replay = program.clone();
            for id in p.active_scopes().flat_map(scope_blocks) {
                let compare = baseline_block(&p.compares[&id], base);
                replay.resolved.compares.insert(id, compare);
            }
            let plan = super::plan_for(&replay, &super::audit::scope_obligations(&replay.resolved));
            // Pricing reads only the routes and the discharging claims, so a block no scheduled
            // obligation consumes stops at its supersession decision.
            let predecessors = route_predecessors(&replay);
            let consumed: BTreeSet<_> = plan
                .0
                .iter()
                .flat_map(|id| {
                    plan.1
                        .get(id)
                        .into_iter()
                        .flatten()
                        .chain(predecessors.get(id).into_iter().flatten())
                })
                .cloned()
                .collect();
            let routing_only: BTreeSet<_> = replay
                .resolved
                .active_scopes()
                .flat_map(scope_blocks)
                .filter(|id| !replay.resolved.backend_point && !consumed.contains(id))
                .collect();
            let (replayed, routes) = replays.replay(
                &replay,
                &plan,
                &routing_only,
                &base.name,
                memo,
                seeds,
                |program, memo, seeds| {
                    let mut routes = Routed::new();
                    let findings = memo.routing_only(routing_only.clone(), || {
                        super::evaluate_obligations(
                            program,
                            evidence,
                            &plan,
                            memo,
                            &mut Factors::new(),
                            &mut routes,
                            seeds,
                            None,
                        )
                    });
                    (findings, routes)
                },
            );
            (base.name.clone(), (replay, replayed, routes))
        })
        .collect();
    let mut grants = |scope: &ResolvedScope, t: &ResolvedTheory, selected: bool| {
        let mut grants = BTreeSet::new();
        let mut candidate = BTreeSet::new();
        let routing: BTreeSet<_> = scope_blocks(scope)
            .flat_map(|id| routing_by_block[&id].iter().flatten())
            .map(|name| symbol_id(p, name))
            .collect();
        let mut record = |path: &Path, authorized: bool| {
            let name = path.dotted();
            if p.assumptions.contains_key(&name) {
                let id = symbol_id(p, &name);
                if selected && p.candidate_grants.contains_key(&path.span) {
                    candidate.insert(id.clone());
                }
                if authorized {
                    grants.insert(id);
                }
            }
        };
        let theory_auth = has_theory_authority(program, t);
        for grant in &t.grants {
            record(
                grant,
                theory_grant_authorized(p, &[scope], grant, theory_auth),
            );
        }
        if selected || !withdrawals.is_empty() || !routing.is_empty() {
            for grant in theory_bridge_grants(program, t) {
                let id = symbol_id(p, &grant.dotted());
                record(
                    grant,
                    (routing.contains(&id) || withdrawals.contains(&id))
                        && has_authority(p, &[scope], grant),
                );
            }
        }
        let mut rule_grants = BTreeSet::new();
        for id in scope_blocks(scope) {
            // Price a baseline premise even when dropping it routes the candidate to another tier.
            let unplayed;
            let (pricing_program, compare, proof_findings) = if selected || t.name == theory.name {
                (program, block(p, routed, &id), Some(findings))
            } else if let Some((replay, replayed, routes)) = baseline_replays.get(&t.name) {
                (
                    replay,
                    block(&replay.resolved, routes, &id),
                    Some(&replayed.findings),
                )
            } else {
                unplayed = baseline_block(&p.compares[&id], t);
                (program, &unplayed, None)
            };
            let plan = compare_plan(&pricing_program.resolved, Some(pricing_program), compare);
            if let Some(Ok(plan)) = &plan
                && selected
                && !added.is_empty()
            {
                let parameters = plan.parameters_read();
                mentioned.extend(parameters.iter().copied());
                if !added.is_disjoint(&parameters) {
                    read.extend(plan_effective_parameters(pricing_program, t, plan));
                }
            }
            let with_proofs = proof_findings.map_or_else(
                || std::borrow::Cow::Borrowed(compare),
                |findings| super::with_discharged_premises(pricing_program, compare, findings),
            );
            let premises = conditioning_premises(pricing_program, &with_proofs);
            for required in &routing_by_block[&id] {
                rule_grants.extend(routing_rule_grants(
                    pricing_program,
                    t,
                    &with_proofs,
                    &premises,
                    required,
                ));
            }
            if let Some(Ok(plan)) = &plan
                && premises.missing_rule(plan).is_none()
                && plan.domains_hold(pricing_program, &with_proofs)
            {
                for (g, _) in plan.grants() {
                    record(g, has_authority(p, &[scope], g));
                }
            } else if plan.is_some() {
                for grant in surviving_compare_grants(pricing_program, compare, &premises) {
                    record(grant, true);
                }
            }
        }
        grants.extend(rule_grants);
        (grants, candidate.len())
    };
    let numeric_literals = numeric_literals(program, theory, &free);
    let mut price = |scope: &ResolvedScope, baseline: Option<&ResolvedTheory>, free_parameters| {
        let (current, candidate_assumptions) = grants(scope, theory, true);
        let relaxed = |t: &ResolvedTheory| {
            t.relaxed
                .iter()
                .map(|name| symbol_id(p, name))
                .collect::<BTreeSet<_>>()
        };
        let dropped_assumptions = if let Some(base) = baseline {
            let (base_grants, _) = grants(scope, base, false);
            base_grants
                .difference(&current)
                .chain(
                    relaxed(theory)
                        .difference(&relaxed(base))
                        .filter(|id| !current.contains(*id)),
                )
                .cloned()
                .collect::<BTreeSet<_>>()
                .len()
        } else {
            relaxed(theory).difference(&current).count()
        };
        Complexity {
            free_parameters,
            numeric_literals,
            dropped_assumptions,
            candidate_assumptions,
            price: free_parameters + numeric_literals + dropped_assumptions,
        }
    };
    let complexity = price(scope, baseline, primary_free_parameters);
    let mut assessed = Vec::new();
    let mut limits = Vec::new();
    for member in p.active_scopes() {
        let primary = member.name == scope.name;
        let companion_complexity;
        let own_complexity = if primary {
            &complexity
        } else {
            let baseline = scope_baseline(p, member);
            let companion_added = added_parameters(baseline);
            companion_complexity = price(
                member,
                baseline,
                priced_free_parameters(baseline, &companion_added),
            );
            &companion_complexity
        };
        for entry in &member.entries {
            if let Some(id) = member.obligation_id(&entry.node) {
                assessed.push(&findings[&id]);
            } else if let ScopeEntry::Policy(policy) = &entry.node {
                let (metric, maximum, actual) = match policy {
                    ScopePolicy::Price(max) => (LimitMetric::Price, *max, own_complexity.price),
                    ScopePolicy::FreeParameters(max) => (
                        LimitMetric::FreeParameters,
                        *max,
                        own_complexity.free_parameters,
                    ),
                    _ => continue,
                };
                limits.push(StudyLimit {
                    scope: member.name.clone(),
                    metric,
                    maximum,
                    actual,
                });
            }
        }
        for gate in ["global_joint", "q_dmap", "shared_witness"] {
            assessed.extend(findings.get(&member.block_id(gate)));
        }
    }
    let mut unused: BTreeSet<_> = added
        .iter()
        .copied()
        .filter(|name| !read.contains(*name))
        .collect();
    // A parameter measured by a different frozen scope may be absent from this probe.
    // A knob mentioned here but cancelled algebraically still counts as unused.
    if unused.iter().any(|name| !mentioned.contains(name))
        && baselines().any(|base| common_ancestor(base).is_some())
        && let Some(template) = p
            .active_scopes()
            .flat_map(scope_blocks)
            .find_map(|id| p.compares.get(&id))
    {
        let active = p.scope_closure(audit.scope);
        for other in p.scopes.values().filter(|other| {
            !active.contains(other.name.as_str()) && !p.candidate_files.contains(&other.span.file)
        }) {
            for entry in &other.entries {
                let ScopeEntry::AuditBlock { observed, .. } = &entry.node else {
                    continue;
                };
                let mut compare = template.clone();
                compare.observed.clone_from(observed);
                if let Some(Ok(plan)) = compare_plan(p, Some(program), &compare)
                    && plan
                        .parameters_read()
                        .iter()
                        .any(|n| unused.contains(n) && !mentioned.contains(n))
                {
                    let measured = plan_effective_parameters(program, theory, &plan);
                    unused.retain(|n| mentioned.contains(n) || !measured.contains(*n));
                }
            }
        }
    }
    let unused_parameters: Vec<_> = unused.into_iter().map(str::to_owned).collect();
    let has = |key| assessed.iter().any(|f| f.disposition.class_key() == key);
    let incomplete = has("blocked")
        || has("unassessed")
        || has("out_of_scope")
        || assessed.is_empty()
        || has_joint_excluded;
    let unaffected = has("non_identifiable") || (!unused_parameters.is_empty() && has("compared"));
    let mut statuses = [
        (has("conflict"), AuditStatus::Contradicted),
        (incomplete, AuditStatus::Incomplete),
        (unaffected, AuditStatus::Unaffected),
        (has("unresolved"), AuditStatus::Unresolved),
        (has("systematics_limited"), AuditStatus::SystematicsLimited),
    ]
    .into_iter()
    .filter_map(|(present, status)| present.then_some(status));
    let mut status = statuses.next().unwrap_or(AuditStatus::Consistent);
    let secondary_statuses: Vec<_> = statuses.collect();
    let mut next_action = match status {
        AuditStatus::Contradicted => NextAction::Retire,
        AuditStatus::Incomplete => {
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
        AuditStatus::Unaffected => NextAction::ReduceFreedom,
        AuditStatus::Unresolved => NextAction::SupplyWitness,
        AuditStatus::SystematicsLimited => NextAction::TightenOrJustify,
        AuditStatus::Consistent | AuditStatus::Accommodation => NextAction::HoldForPromotion,
    };
    let mut accommodation = None;
    if status == AuditStatus::Consistent && !free.is_empty() {
        let mut checked = BTreeSet::new();
        let mut parameters = BTreeSet::new();
        let mut conflict_core = BTreeSet::new();
        let mut relabeled_assumptions = BTreeSet::new();
        let mut unresolved = false;
        for base in baselines() {
            if !checked.insert(&base.name) {
                continue;
            }
            let added = added_parameters(common_ancestor(base));
            if added.is_empty() {
                continue;
            }
            match self::accommodation(
                program, routed, scope, theory, base, &added, findings, memo, factors,
            ) {
                PredictiveSurplus::Accommodation(evidence) => {
                    parameters.extend(evidence.parameters);
                    conflict_core.extend(evidence.conflict_core);
                    relabeled_assumptions.extend(evidence.relabeled_assumptions);
                }
                PredictiveSurplus::Unresolved => unresolved = true,
                PredictiveSurplus::Clear => {}
            }
        }
        if !parameters.is_empty() {
            accommodation = Some(Accommodation {
                parameters: parameters.into_iter().collect(),
                conflict_core: conflict_core.into_iter().collect(),
                relabeled_assumptions: relabeled_assumptions.into_iter().collect(),
            });
            (status, next_action) = (AuditStatus::Accommodation, NextAction::ReduceFreedom);
        } else if unresolved {
            (status, next_action) = (AuditStatus::Unresolved, NextAction::EscalateTier);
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
        experiment: None,
        status,
        secondary_statuses,
        next_action,
        complexity,
        unused_parameters,
        study_admission: StudyAdmission::assess(limits),
        unsatisfied_conditioning,
        fixed_parameters: audit.fixed.cloned().unwrap_or_default(),
        accommodation,
    }
}
