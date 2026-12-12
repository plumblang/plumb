mod controls;
mod evidence;
mod surplus;

use super::audit::{
    Audit, AuditMode, Routed, block, evaluate_routed_block, global_joint, jointly_eligible,
    q_dmap_gate, route_predecessors, routing_premises, supersedable_observations,
};
use crate::module_cache::ReplaySession;
use plumb_domain::{
    AuditSummary, Complexity, Disposition, EmpiricalResult, Finding, LimitMetric, Outcome,
    StudyAdmission, StudyLimit, SystematicsEvidence,
};
use plumb_evaluate::claims::collect_non_structural_terms;
use plumb_evaluate::compare::{
    ComparisonMemo, ConstVal, Factors, LiteralSite, box_narrowed, conditioning_premises,
    eval_const_expr, literal_site,
};
use plumb_evaluate::consistency::{
    free_parameters,
    readers::{ReaderDomain, ReaderGoal},
    theory_parameter_ranges,
};
use plumb_evaluate::graph::{Lexical, Node, Target, resolve};
use plumb_evaluate::lean::LeanEvidence;
use plumb_evaluate::roles::{
    bridges_of, compare_plan, has_authority, has_theory_authority, routing_rule_grants,
    surviving_compare_grants, theory_bridge_grants, theory_grant_authorized,
};
use plumb_syntax::ast::{
    BinOp, Binding, Expr, ExprKind, Ident, Judge, Method, Path, ScopeEntry, ScopePolicy, UnOp,
    expression_names,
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
            Hole(_) => unreachable!("an unfinished program has no audit price"),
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
        if let Some(cores) = finding
            .measures
            .get("conflict_cores")
            .and_then(plumb_domain::Measure::as_str)
        {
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
        let included: BTreeSet<_> = finding.measures["joint.blocks"]
            .as_str()
            .expect("joint block names")
            .split(',')
            .collect();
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

// One named comparison can be required by more than one linked scope.
struct SelectedComparisons<'a> {
    theory: &'a ResolvedTheory,
    by_scope: BTreeMap<&'a str, Vec<&'a str>>,
    effective: BTreeMap<&'a str, &'a ResolvedCompare>,
}

impl<'a> SelectedComparisons<'a> {
    fn new(audit: &Audit<'_>, p: &'a ResolvedProgram, routed: &'a Routed) -> Self {
        let effective = p
            .audit_comparisons
            .iter()
            .map(|id| (id.as_str(), block(p, routed, id)))
            .collect();
        let by_scope = p
            .active_scopes()
            .map(|scope| {
                let ids = scope
                    .entries
                    .iter()
                    .filter_map(|entry| scope.obligation_id(&entry.node))
                    .filter_map(|id| p.audit_comparisons.get(&id).map(String::as_str))
                    .collect();
                (scope.name.as_str(), ids)
            })
            .collect();
        Self {
            theory: &p.theories[audit.theory],
            by_scope,
            effective,
        }
    }

    fn in_scope(&self, scope: &ResolvedScope) -> impl Iterator<Item = &'a str> {
        self.by_scope[scope.name.as_str()].iter().copied()
    }

    fn unlinked(
        audit: &Audit<'_>,
        p: &'a ResolvedProgram,
        scope: &ResolvedScope,
        entry: &plumb_syntax::span::Spanned<ScopeEntry>,
    ) -> Option<ResolvedCompare> {
        let ScopeEntry::AuditBlock {
            name,
            observed,
            accept,
            ..
        } = &entry.node
        else {
            let compare = p.compares.get(&scope.obligation_id(&entry.node)?)?;
            return audit.selects(p, compare).then(|| compare.clone());
        };
        // Direct blocks outside the active scopes have no instantiated comparison. Build
        // only the reader plan, without borrowing another check's model, bindings or rows.
        let span = entry.span;
        Some(ResolvedCompare {
            name: scope.block_id(&name.text),
            scope_alpha: None,
            observed: observed.clone(),
            model: Expr {
                kind: ExprKind::Name(Path::named(audit.theory, span)),
                span,
            },
            method: Method {
                name: Ident {
                    text: if accept.is_empty() {
                        "exclusion_contour"
                    } else {
                        "consistency_graph"
                    }
                    .into(),
                    span,
                },
                arg: None,
                span,
            },
            judges: Vec::new(),
            span,
            name_span: name.span,
        })
    }
}

pub(super) fn scope_baseline<'p>(
    p: &'p ResolvedProgram,
    scope: &ResolvedScope,
) -> Option<&'p ResolvedTheory> {
    scope.entries.iter().find_map(|entry| match &entry.node {
        ScopeEntry::Policy(ScopePolicy::Baseline(name)) => p.theories.get(&name.dotted()),
        _ => None,
    })
}

fn baseline_block(
    block: &ResolvedCompare,
    candidate: &ResolvedTheory,
    baseline: &ResolvedTheory,
) -> ResolvedCompare {
    let mut compare = block.clone();
    compare.model.kind = ExprKind::Name(Path::named(&baseline.name, block.span));
    compare.judges.retain_mut(|judge| match &mut judge.node {
        Judge::Accept(_) | Judge::Assuming(_) => true,
        Judge::At(bindings) => {
            // A named check can also bind a scalar role coordinate. Only the candidate's
            // parameter bindings and search seed are superseded by the baseline domain.
            bindings.retain(|b| !candidate.params.iter().any(|p| p.name.text == b.name.text));
            !bindings.is_empty()
        }
        Judge::Witness(_) | Judge::Expect { .. } => false,
    });
    compare
}

fn refit_coordinates(compare: &ResolvedCompare) -> impl Iterator<Item = &Binding> {
    compare.judges.iter().flat_map(|judge| match &judge.node {
        Judge::At(bindings) => bindings.as_slice(),
        _ => &[],
    })
}

// The joint kernel takes a single set of scalar coordinates from its first block.
fn common_coordinates(blocks: &[&ResolvedCompare]) -> bool {
    let mut coordinates = blocks.iter().map(|block| {
        refit_coordinates(block)
            .map(plumb_syntax::parser::dump_binding)
            .collect::<BTreeSet<_>>()
    });
    let first = coordinates.next().unwrap_or_default();
    coordinates.all(|other| other == first)
}

fn refit_eligible(finding: &Finding) -> bool {
    jointly_eligible(finding)
        && !matches!(
            finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::SystematicsLimited {
                    evidence: SystematicsEvidence::CutoffCrossing,
                    ..
                }
            }
        )
}

/// Observations of the certified conflict cores of the baseline against the active scope blocks.
fn baseline_conflict_core(
    program: &ElaboratedProgram,
    selected: &SelectedComparisons<'_>,
    scope: &ResolvedScope,
    baseline: &ResolvedTheory,
    findings: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo,
) -> CoreMembership {
    let mut replay = program.clone();
    let p = &mut replay.resolved;
    p.audit_theory = Some(baseline.name.clone());
    for (&id, compare) in &selected.effective {
        *p.compares.get_mut(id).expect("selected comparison") =
            baseline_block(compare, selected.theory, baseline);
    }
    let plan = super::obligation_plan(&replay);
    super::assign_fit_scopes(&mut replay.resolved, &plan);
    let program = &replay;
    let p = &program.resolved;
    let controls = controls::required(program, baseline);
    let (order, deps) = plan;
    let mut blocks = BTreeMap::new();
    let mut evaluated = BTreeMap::new();
    let mut core = CoreMembership::default();
    // Fit eligibility can depend on a grant the baseline and the candidate do not share.
    let mut factors = Factors::new();
    for id in order {
        let (upstream, blocker) =
            super::upstream_evidence(program, &id, None, &factors, &deps[&id], &evaluated);
        if let Some(blocker) = blocker {
            if selected.effective.contains_key(id.as_str()) {
                core.mark_possible(&[&p.compares[&id]]);
            }
            evaluated.insert(id.clone(), super::blocked_upstream(&id, upstream, blocker));
            continue;
        }
        if let Some(fit) = p.fits.get(&id) {
            let mut finding = super::evaluate_fit_with_discharged_premises(
                program,
                fit,
                &evaluated,
                memo,
                &mut factors,
            );
            finding.assumptions.extend_from(&upstream);
            super::record_discharges(program, &evaluated, &mut finding.assumptions);
            super::record_fit_evidence(program, &fit.decl, &evaluated, &upstream, &mut factors);
            evaluated.insert(id, finding);
            continue;
        }
        if !selected.effective.contains_key(id.as_str()) {
            if let Some(control) = controls.get(id.as_str()) {
                let mut finding = super::evaluate_with_discharged_premises(
                    program,
                    control.compare,
                    &evaluated,
                    memo,
                    &factors,
                );
                finding.assumptions.extend_from(&upstream);
                super::record_discharges(program, &evaluated, &mut finding.assumptions);
                evaluated.insert(id, finding);
            } else if let Some(finding) = findings.get(&id) {
                let mut finding = finding.clone();
                finding.assumptions.extend_from(&upstream);
                evaluated.insert(id, finding);
            }
            continue;
        }
        let compare = &p.compares[&id];
        if refit_coordinates(compare)
            .any(|b| baseline.params.iter().any(|p| p.name.text == b.name.text))
        {
            // A role coordinate must never pin an unrelated parameter of the reference.
            core.mark_possible(&[compare]);
            continue;
        }
        let mut finding = evaluate_routed_block(program, compare, &evaluated, memo, &factors);
        if refit_eligible(&finding) {
            blocks.insert(id.clone(), compare);
        } else {
            core.mark_possible(&[compare]);
        }
        finding.assumptions.extend_from(&upstream);
        evaluated.insert(id, finding);
    }
    let factors = &factors;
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
    let mut shared_ids = BTreeSet::new();
    let mut scopes_with_likelihoods = 0;
    let mut incomplete_shared = false;
    for member in p.active_scopes() {
        let mut complete = true;
        let covered: Vec<_> = selected
            .in_scope(member)
            .filter(|id| p.compares[*id].method.name.text != "exclusion_contour")
            .filter_map(|id| {
                let block = blocks.get(id).copied();
                complete &= block.is_some();
                block
            })
            .collect();
        incomplete_shared |= !complete;
        let limit = member.q_dmap_limit();
        if !common_coordinates(&covered) {
            complete = false;
        } else if covered.len() >= 2 {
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
        shared.extend(covered.into_iter().filter(|b| shared_ids.insert(&b.name)));
    }
    if scopes_with_likelihoods > 1 {
        if !common_coordinates(&shared) {
            incomplete_shared = true;
        } else if shared.len() >= 2 {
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
    // Controls constrain the common assignment without becoming likelihoods in the
    // selected partition or readers of the candidate's parameters.
    if !controls.is_empty() {
        controls::check(
            program, &mut core, &blocks, &controls, &evaluated, memo, factors,
        );
    }
    core
}

#[allow(clippy::too_many_arguments)]
pub(super) fn summarize(
    audit: &Audit<'_>,
    program: &ElaboratedProgram,
    fixed: &BTreeMap<String, Expr>,
    findings: &BTreeMap<String, Finding>,
    routed: &Routed,
    memo: &ComparisonMemo,
    evidence: &LeanEvidence,
    seeds: &crate::module_cache::Seeds,
    replays: &ReplaySession,
    has_joint_excluded: bool,
) -> AuditSummary {
    let p = &program.resolved;
    let selected = SelectedComparisons::new(audit, p, routed);
    let theory = selected.theory;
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
        let Some((base, ancestor)) = base.zip(base.and_then(common_ancestor)) else {
            return added.len();
        };
        // Moving an inherited coordinate outside the reference box is a relaxation
        // even at a point. Independently introduced names share no such restriction.
        let widened = theory
            .params
            .iter()
            .filter(|param| {
                let name = &param.name.text;
                !added.contains(name.as_str())
                    && ancestor.params.iter().any(|p| p.name.text == *name)
                    && base.params.iter().any(|prior| {
                        prior.name.text == *name && !box_narrowed(program, param, prior)
                    })
            })
            .count();
        added.len() + widened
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
    let domain = (!added.is_empty())
        .then(|| ReaderDomain::new(program, theory, fixed, &added))
        .flatten();
    let withdrawals: BTreeSet<_> = p
        .theory_chain(theory)
        .into_iter()
        .flat_map(|level| &level.without)
        .map(|grant| symbol_id(p, &grant.dotted()))
        .collect();
    let routing_by_scope: BTreeMap<_, _> = p
        .active_scopes()
        .map(|member| {
            let by_block: BTreeMap<_, _> = selected
                .in_scope(member)
                .map(|id| {
                    let roots: Vec<_> = p.compares[id].observed.iter().map(Path::dotted).collect();
                    let roots: Vec<_> = roots.iter().map(String::as_str).collect();
                    (id, routing_premises(program, &member.name, &roots))
                })
                .collect();
            (member.name.as_str(), by_block)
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
            replay.resolved.audit_theory = Some(base.name.clone());
            for &id in selected.effective.keys() {
                let compare = baseline_block(&p.compares[id], theory, base);
                replay.resolved.compares.insert(id.to_owned(), compare);
            }
            let plan = super::plan_for(&replay, &super::audit::scope_obligations(&replay.resolved));
            super::assign_fit_scopes(&mut replay.resolved, &plan);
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
            let routing_only: BTreeSet<_> = selected
                .effective
                .keys()
                .copied()
                .filter(|id| {
                    replay.resolved.audit_mode != AuditMode::BackendPoint && !consumed.contains(*id)
                })
                .map(str::to_owned)
                .collect();
            let fresh = crate::module_cache::Seeds::default();
            let seeds = if plan.0.iter().any(|id| p.fits.contains_key(id)) {
                &fresh
            } else {
                seeds
            };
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
    let grants = |scope: &ResolvedScope, t: &ResolvedTheory, is_candidate: bool| {
        let mut grants = BTreeSet::new();
        let mut candidate = BTreeSet::new();
        let routing_by_block = &routing_by_scope[scope.name.as_str()];
        let routing: BTreeSet<_> = routing_by_block
            .values()
            .flatten()
            .flatten()
            .map(|name| symbol_id(p, name))
            .collect();
        let mut record = |path: &Path, authorized: bool| {
            let name = path.dotted();
            if p.assumptions.contains_key(&name) {
                let id = symbol_id(p, &name);
                if is_candidate && p.candidate_grants.contains_key(&path.span) {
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
        if is_candidate || !withdrawals.is_empty() || !routing.is_empty() {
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
        for id in selected.in_scope(scope) {
            // Price a baseline premise even when dropping it routes the candidate to another tier.
            let unplayed;
            let (pricing_program, compare, proof_findings) =
                if is_candidate || t.name == theory.name {
                    (program, selected.effective[id], Some(findings))
                } else if let Some((replay, replayed, routes)) = baseline_replays.get(&t.name) {
                    (
                        replay,
                        block(&replay.resolved, routes, id),
                        Some(&replayed.findings),
                    )
                } else {
                    unplayed = baseline_block(&p.compares[id], theory, t);
                    (program, &unplayed, None)
                };
            let plan = compare_plan(&pricing_program.resolved, Some(pricing_program), compare);
            let with_proofs = proof_findings.map_or_else(
                || std::borrow::Cow::Borrowed(compare),
                |findings| super::with_discharged_premises(pricing_program, compare, findings),
            );
            let premises = conditioning_premises(pricing_program, &with_proofs);
            for required in &routing_by_block[id] {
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
    let price = |scope: &ResolvedScope, baseline: Option<&ResolvedTheory>, free_parameters| {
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
    let mut candidate: BTreeSet<_> = selected
        .effective
        .keys()
        .map(|id| (*id).to_owned())
        .collect();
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
            if let Some(finding) = findings.get(&member.block_id(gate)) {
                candidate.insert(finding.obligation_id.clone());
                assessed.push(finding);
            }
        }
    }
    let observed = evidence::Evidence::assess(&assessed, &candidate, has_joint_excluded);
    let goal = if observed.empirical == EmpiricalResult::Agreement && baselines().next().is_some() {
        ReaderGoal::Surplus(&added)
    } else {
        ReaderGoal::Activity(&added)
    };
    let readers = surplus::Readers::collect(
        program,
        &selected,
        selected.effective.values().copied(),
        domain.as_ref(),
        memo,
        goal,
    );
    let mentioned = &readers.mentioned;
    let mut unused: BTreeSet<_> = added
        .iter()
        .copied()
        .filter(|name| !readers.may_read(name))
        .collect();
    // A parameter measured by a different frozen scope may be absent from this probe.
    // A knob mentioned here but cancelled algebraically still counts as unused.
    let absent: BTreeSet<_> = unused
        .iter()
        .copied()
        .filter(|n| !mentioned.contains(*n))
        .collect();
    if !absent.is_empty()
        && baselines().any(|base| common_ancestor(base).is_some())
        && !selected.effective.is_empty()
    {
        let active: BTreeSet<_> = p.active_scopes().map(|s| symbol_id(p, &s.name)).collect();
        let other: Vec<_> =
            p.scopes
                .values()
                .filter(|other| {
                    let id = symbol_id(p, &other.name);
                    !active.contains(&id)
                        && p.referee_symbols.contains(&id)
                        && !p.candidate_files.contains(&other.span.file)
                })
                .flat_map(|scope| {
                    scope.entries.iter().filter_map(move |entry| {
                        SelectedComparisons::unlinked(audit, p, scope, entry)
                    })
                })
                .collect();
        let elsewhere = surplus::Readers::collect(
            program,
            &selected,
            other.iter(),
            domain.as_ref(),
            memo,
            ReaderGoal::Activity(&absent),
        );
        unused.retain(|name| mentioned.contains(*name) || !elsewhere.may_read(name));
    }
    let unused_parameters: Vec<_> = unused.into_iter().map(str::to_owned).collect();
    let tested_domain =
        evidence::tested_domain(audit, p, &free, &candidate, findings, observed.empirical);
    let (predictive_surplus, accommodation) = surplus::assess(
        observed.empirical,
        program,
        &readers,
        baselines().map(|base| (base, added_parameters(Some(base)))),
        |base| baseline_conflict_core(program, &selected, scope, base, findings, memo),
    );
    let unused = !unused_parameters.is_empty() && observed.compared;
    let (status, secondary_statuses) = observed.statuses(
        unused,
        accommodation.is_some(),
        predictive_surplus.inconclusive(),
    );
    let unsatisfied_conditioning = super::goals::unsatisfied_conditioning(p, findings, &assessed);
    let next_action = observed.next_action(
        status,
        tested_domain.kind,
        &assessed,
        has_joint_excluded,
        !unsatisfied_conditioning.is_empty(),
    );
    AuditSummary {
        experiment: None,
        empirical: observed.empirical,
        coverage: observed.coverage,
        tested_domain,
        conflicts: observed.conflicts,
        uncertainty: observed.uncertainty,
        non_identifiable: observed.non_identifiable,
        status,
        secondary_statuses,
        next_action,
        complexity,
        unused_parameters,
        study_admission: StudyAdmission::assess(limits),
        unsatisfied_conditioning,
        predictive_surplus,
        accommodation,
    }
}
