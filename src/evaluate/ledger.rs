use crate::domain::{Assumption, AssumptionLedger};
use crate::syntax::ast::{Domain, Expr, ExprKind, Goal, Judge, Path, Prop, Stage};
use crate::syntax::ir::{ResolvedClaim, ResolvedCompare, ResolvedProgram};
use std::collections::BTreeSet;

fn insert_assumption(ledger: &mut AssumptionLedger, p: &ResolvedProgram, id: &str, by: &str) {
    if let Some(a) = p.assumptions.get(id) {
        ledger.insert(Assumption {
            id: a.name.clone(),
            kind: a.kind,
            statement: a.statement.clone(),
            introduced_by: Some(by.to_string()),
        });
    }
}

fn insert_paths(ledger: &mut AssumptionLedger, p: &ResolvedProgram, paths: &[Path], by: &str) {
    for path in paths {
        insert_assumption(ledger, p, &path.dotted(), by);
    }
}

fn collect_theory_grants(
    ledger: &mut AssumptionLedger,
    p: &ResolvedProgram,
    theory_name: &str,
    visited: &mut BTreeSet<String>,
) {
    if !visited.insert(format!("theory:{theory_name}")) {
        return;
    }
    if let Some(t) = p.theories.get(theory_name) {
        insert_paths(ledger, p, &t.grants, theory_name);
    }
}

fn collect_observable_assumptions(
    ledger: &mut AssumptionLedger,
    p: &ResolvedProgram,
    obs_name: &str,
    visited: &mut BTreeSet<String>,
) {
    if !visited.insert(format!("obs:{obs_name}")) {
        return;
    }
    let Some(obs) = p.observables.get(obs_name) else {
        return;
    };
    for stage in &obs.stages {
        match &stage.node {
            Stage::Assuming(paths) => insert_paths(ledger, p, paths, obs_name),
            Stage::Noise { assuming, .. } => insert_paths(ledger, p, assuming, obs_name),
            Stage::Conditioned { requires, .. } => insert_paths(ledger, p, requires, obs_name),
            Stage::Shared { nuisance, .. } => {
                let nname = nuisance.dotted();
                if let Some(n) = p.nuisances.get(&nname) {
                    insert_paths(ledger, p, &n.assuming, &nname);
                }
                if let Some(b) = p.bounded.get(&nname) {
                    insert_paths(ledger, p, &b.assuming, &nname);
                }
            }
            Stage::Value(expr) => collect_expr_refs(ledger, p, expr, visited),
            _ => {}
        }
    }
}

fn collect_expr_refs(
    ledger: &mut AssumptionLedger,
    p: &ResolvedProgram,
    expr: &Expr,
    visited: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Name(path) => collect_path_refs(ledger, p, path, visited),
        ExprKind::Call { callee, args } => {
            collect_path_refs(ledger, p, callee, visited);
            for arg in args {
                collect_expr_refs(ledger, p, &arg.value, visited);
            }
        }
        ExprKind::Unary { operand, .. } => collect_expr_refs(ledger, p, operand, visited),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_refs(ledger, p, lhs, visited);
            collect_expr_refs(ledger, p, rhs, visited);
        }
        ExprKind::Chain { first, links } => {
            collect_expr_refs(ledger, p, first, visited);
            for (_, rhs) in links {
                collect_expr_refs(ledger, p, rhs, visited);
            }
        }
        ExprKind::Fold { over, body, .. } => {
            collect_expr_refs(ledger, p, over, visited);
            collect_expr_refs(ledger, p, body, visited);
        }
        ExprKind::Index { base, .. } => collect_expr_refs(ledger, p, base, visited),
        ExprKind::Number(_) | ExprKind::Quantity { .. } | ExprKind::Str(_) | ExprKind::Error => {}
    }
}

fn collect_path_refs(
    ledger: &mut AssumptionLedger,
    p: &ResolvedProgram,
    path: &Path,
    visited: &mut BTreeSet<String>,
) {
    let dotted = path.dotted();
    if p.theories.contains_key(&dotted) {
        collect_theory_grants(ledger, p, &dotted, visited);
    } else if let Some(b) = p.bridges.get(&dotted) {
        collect_theory_grants(ledger, p, &b.theory, visited);
    } else if p.observables.contains_key(&dotted) {
        collect_observable_assumptions(ledger, p, &dotted, visited);
    } else if let Some(d) = p.defs.get(&dotted) {
        if visited.insert(format!("def:{dotted}")) {
            collect_expr_refs(ledger, p, &d.def.body, visited);
        }
    } else if let Some(c) = p.conventions.get(&dotted) {
        if visited.insert(format!("convention:{dotted}")) {
            collect_expr_refs(ledger, p, &c.value, visited);
        }
    } else if let Some(first) = path.segments.first()
        && p.theories.contains_key(&first.text)
    {
        collect_theory_grants(ledger, p, &first.text, visited);
    }
}

fn collect_prop_refs(
    ledger: &mut AssumptionLedger,
    p: &ResolvedProgram,
    prop: &Prop,
    visited: &mut BTreeSet<String>,
) {
    match prop {
        Prop::Forall { domain, body, .. } | Prop::Exists { domain, body, .. } => {
            if let Domain::Interval { lo, hi, .. } = domain {
                collect_expr_refs(ledger, p, lo, visited);
                collect_expr_refs(ledger, p, hi, visited);
            }
            collect_prop_refs(ledger, p, body, visited);
        }
        Prop::Limit { to, lhs, rhs, .. } => {
            collect_expr_refs(ledger, p, to, visited);
            collect_expr_refs(ledger, p, lhs, visited);
            collect_expr_refs(ledger, p, rhs, visited);
        }
        Prop::Invariant { target, images, .. } => {
            collect_path_refs(ledger, p, target, visited);
            for img in images {
                collect_expr_refs(ledger, p, img, visited);
            }
        }
        Prop::Holds(expr) => collect_expr_refs(ledger, p, expr, visited),
    }
}

pub fn collect_claim_ledger(p: &ResolvedProgram, claim: &ResolvedClaim) -> AssumptionLedger {
    let mut ledger = AssumptionLedger::default();
    let mut visited = BTreeSet::new();
    match &claim.goal {
        Goal::Relation {
            subject, condition, ..
        } => {
            collect_expr_refs(&mut ledger, p, subject, &mut visited);
            collect_expr_refs(&mut ledger, p, condition, &mut visited);
        }
        Goal::Prop(prop) => collect_prop_refs(&mut ledger, p, prop, &mut visited),
    }
    for judge in &claim.judges {
        if let Judge::Assuming(paths) = &judge.node {
            insert_paths(&mut ledger, p, paths, &claim.name);
        }
    }
    ledger
}

pub fn collect_compare_ledger(p: &ResolvedProgram, compare: &ResolvedCompare) -> AssumptionLedger {
    let mut ledger = AssumptionLedger::default();
    let mut visited = BTreeSet::new();
    for obs in &compare.observed {
        collect_observable_assumptions(&mut ledger, p, &obs.dotted(), &mut visited);
    }
    collect_expr_refs(&mut ledger, p, &compare.model, &mut visited);
    for judge in &compare.judges {
        if let Judge::Assuming(paths) = &judge.node {
            insert_paths(&mut ledger, p, paths, &compare.name);
        }
    }
    ledger
}
