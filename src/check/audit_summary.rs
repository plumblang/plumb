use super::audit::Audit;
use crate::domain::{
    AuditStatus, AuditSummary, Complexity, Disposition, Finding, NextAction, RefusalReason,
};
use crate::evaluate::consistency::free_parameters;
use crate::evaluate::graph::{Lexical, Node, Target, resolve};
use crate::evaluate::roles::{bridges_of, compare_plan};
use crate::syntax::ast::{
    Decimal, Expr, ExprKind, Path, ScopeEntry, ScopePolicy, UnOp, free_names,
};
use crate::syntax::ir::{ElaboratedProgram, ResolvedProgram, ResolvedTheory};
use crate::syntax::span::Span;
use std::collections::{BTreeMap, BTreeSet};

fn literal_cost(value: &Decimal, negative: bool) -> usize {
    let structural = match (value.digits.as_str(), value.exp10) {
        ("0" | "1", 0) => true,
        ("2", 0) | ("5", -1) => !negative,
        _ => false,
    };
    usize::from(!structural)
}

fn literals(expr: &Expr) -> usize {
    use ExprKind::*;
    match &expr.kind {
        Number(d) | Quantity { value: d, .. } => literal_cost(d, false),
        Unary {
            op: UnOp::Neg,
            operand,
        } => match &operand.kind {
            Number(d) | Quantity { value: d, .. } => literal_cost(d, true),
            _ => literals(operand),
        },
        Binary { lhs, rhs, .. }
        | Fold {
            over: lhs,
            body: rhs,
            ..
        }
        | Let {
            value: lhs,
            body: rhs,
            ..
        } => literals(lhs) + literals(rhs),
        Chain { first, links } => {
            literals(first) + links.iter().map(|(_, e)| literals(e)).sum::<usize>()
        }
        Call { args, .. } => args.iter().map(|a| literals(&a.value)).sum(),
        Index { base: body, .. } | Deriv { body, .. } | Unary { operand: body, .. } => {
            literals(body)
        }
        If { guard, yes, no } => literals(guard) + literals(yes) + literals(no),
        Name(_) | Str(_) | Error => 0,
    }
}

fn numeric_literals(p: &ResolvedProgram, theory: &ResolvedTheory) -> usize {
    let mut roots = Vec::new();
    for param in &theory.params {
        if let Some((lo, hi)) = &param.bounds {
            roots.extend([lo, hi].map(|e| (e, None, Vec::new())));
        }
    }
    let definition = |d: &'_ crate::syntax::ast::Def| {
        d.params
            .iter()
            .map(|p| p.name.text.clone())
            .collect::<Vec<_>>()
    };
    for d in theory.defs.values() {
        roots.push((&d.body, Some(theory), definition(d)));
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
    let mut seen = BTreeSet::<Span>::new();
    let mut count = 0;
    while let Some((expr, owner, binders)) = roots.pop() {
        if !seen.insert(expr.span) {
            continue;
        }
        if p.candidate_files.contains(&expr.span.file) {
            count += literals(expr);
        }
        let mut locals = binders.iter().map(String::as_str).collect();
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
                roots.push((&d.body, None, definition(d)));
            }
            Some(Target::Node(Node::TheoryDef(name, member))) => {
                let t = &p.theories[&name];
                let d = &t.defs[&member];
                roots.push((&d.body, Some(t), definition(d)));
            }
            _ => {}
        });
    }
    count
}

pub(super) fn summarize(
    audit: &Audit<'_>,
    program: &ElaboratedProgram,
    findings: &BTreeMap<String, Finding>,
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
    let free = free_parameters(program, theory);
    let mut read = BTreeSet::new();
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
        t.grants.iter().for_each(|g| {
            record(
                g,
                crate::evaluate::roles::theory_grant_authorized(p, t, g, |c, a| {
                    crate::evaluate::compare::box_narrowed(program, c, a)
                }),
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
            let Some(block) = p.compares.get(&id) else {
                continue;
            };
            if !matches!(entry.node, ScopeEntry::AuditBlock { .. }) {
                continue;
            }
            let mut compare = block.clone();
            compare.model.kind = ExprKind::Name(Path::named(&t.name, block.span));
            if let Some(Ok(plan)) = compare_plan(p, Some(&program.axes_roles), &compare) {
                if selected && matches!(findings[&id].disposition, Disposition::Evaluated { .. }) {
                    read.extend(plan.parameters_read().into_iter().map(str::to_owned));
                }
                plan.grants()
                    .into_iter()
                    .for_each(|(g, _)| record(g, crate::evaluate::roles::has_authority(p, g)));
            }
        }
        grants
    };
    let current = grants(theory, true);
    let dropped_assumptions = policies
        .iter()
        .find_map(|policy| match policy {
            ScopePolicy::Baseline(name) => Some(
                grants(&p.theories[&name.dotted()], false)
                    .difference(&current)
                    .count(),
            ),
            _ => None,
        })
        .unwrap_or(0);
    let numeric_literals = numeric_literals(p, theory);
    let complexity = Complexity {
        free_parameters: free.len(),
        numeric_literals,
        dropped_assumptions,
        candidate_assumptions: candidate.len(),
        price: free.len() + numeric_literals + dropped_assumptions,
    };
    let exceeded_limits: Vec<_> = policies
        .into_iter()
        .filter(|policy| match policy {
            ScopePolicy::Price(max) => complexity.price > *max,
            ScopePolicy::FreeParameters(max) => free.len() > *max,
            _ => false,
        })
        .map(ScopePolicy::text)
        .collect();
    let unused_parameters: Vec<_> = free
        .into_iter()
        .filter(|name| !read.contains(*name))
        .map(str::to_owned)
        .collect();
    if let Some(joint) = findings.get(&scope.block_id("global_joint")) {
        assessed.push(joint);
    }
    let has = |key| assessed.iter().any(|f| f.disposition.class_key() == key);
    let (status, next_action) = if has("conflict") {
        (AuditStatus::Contradicted, NextAction::Retire)
    } else if !exceeded_limits.is_empty()
        || has("non_identifiable")
        || !unused_parameters.is_empty() && has("compared")
    {
        (AuditStatus::Vacuous, NextAction::ReduceFreedom)
    } else if has("blocked") || has("unassessed") || has("out_of_scope") || assessed.is_empty() {
        let missing = assessed.iter().any(|f| {
            matches!(
                f.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::MissingBridge,
                    ..
                }
            )
        });
        (
            AuditStatus::Uncovered,
            if missing {
                NextAction::ProvideBridge
            } else {
                NextAction::EscalateTier
            },
        )
    } else if has("unresolved")
        || assessed
            .iter()
            .any(|f| f.measures.contains_key("joint.excluded"))
    {
        (AuditStatus::Unresolved, NextAction::SupplyWitness)
    } else if has("systematics_limited") {
        (
            AuditStatus::SystematicsLimited,
            NextAction::TightenOrJustify,
        )
    } else {
        (AuditStatus::NotContradicted, NextAction::HoldForPromotion)
    };
    AuditSummary {
        status,
        next_action,
        complexity,
        unused_parameters,
        exceeded_limits,
    }
}
