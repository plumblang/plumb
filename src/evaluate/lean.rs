use crate::check::ArtifactStore;
use crate::domain::{
    Disposition, EvidenceMethod, ExecutionState, Finding, Outcome, PremiseAdmissibility,
    RefusalReason,
};
use crate::evaluate::ledger::collect_claim_ledger;
use crate::syntax::ast::{
    Binding, BindingValue, Domain, Expr, ExprKind, Goal, Judge, MethodArg, Path, Prop,
};
use crate::syntax::ir::{ElaboratedProgram, LoadedArtifact, ResolvedClaim, ResolvedProgram};
use crate::syntax::parser::dump_expr;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

pub fn claim_goal_sha256(program: &ElaboratedProgram, claim: &ResolvedClaim) -> String {
    let cert_name = match &claim.method.arg {
        Some(MethodArg::Path(path)) => Some(path.dotted()),
        _ => None,
    };
    let mut deps: BTreeSet<String> = BTreeSet::new();
    collect_goal_deps(
        &program.resolved,
        &claim.goal,
        cert_name.as_deref(),
        &mut deps,
    );
    for judge in &claim.judges {
        match &judge.node {
            Judge::At(bindings) | Judge::Witness(bindings) => {
                for expr in bindings.iter().flat_map(|b| b.value.exprs()) {
                    collect_expr_deps(&program.resolved, expr, cert_name.as_deref(), &mut deps);
                }
            }
            Judge::Accept(expr) => {
                collect_expr_deps(&program.resolved, expr, cert_name.as_deref(), &mut deps)
            }
            Judge::Assuming(paths) => {
                for path in paths {
                    collect_path_deps(&program.resolved, path, cert_name.as_deref(), &mut deps);
                }
            }
            Judge::Expect { .. } => {}
        }
    }

    let mut hasher = Sha256::new();
    hasher.update(b"plumb.lean_goal/v0\n");
    hasher.update(claim.name.as_bytes());
    hasher.update(b"\n");
    hasher.update(canonical_goal(&claim.goal).as_bytes());
    hasher.update(b"\n");
    for judge in &claim.judges {
        if let Some(text) = canonical_judge(&judge.node) {
            hasher.update(text.as_bytes());
            hasher.update(b"\n");
        }
    }
    for key in &deps {
        if let Some(text) = program.canonical_items.get(key) {
            hasher.update(key.as_bytes());
            hasher.update(b"=");
            hasher.update(text.as_bytes());
            hasher.update(b"\n");
        }
    }
    format!("{:x}", hasher.finalize())
}

pub fn evaluate_lean_claim(
    program: &ElaboratedProgram,
    claim: &ResolvedClaim,
    store: &dyn ArtifactStore,
) -> Finding {
    let assumptions = collect_claim_ledger(&program.resolved, claim);
    let cert_name = match &claim.method.arg {
        Some(MethodArg::Path(path)) => path.dotted(),
        _ => {
            return blocked(
                claim,
                assumptions,
                RefusalReason::MissingAsset,
                None,
                format!(
                    "claim `{}` with `by lean` requires a LeanCertificate artifact",
                    claim.name
                ),
            );
        }
    };

    let cert = match program.artifacts.get(&cert_name) {
        Some(LoadedArtifact::LeanCertificate(cert, _)) => cert,
        Some(LoadedArtifact::MissingBytes { .. } | LoadedArtifact::HashHole) | None => {
            return blocked(
                claim,
                assumptions,
                RefusalReason::MissingAsset,
                Some(cert_name.clone()),
                format!("Lean certificate artifact `{cert_name}` bytes are not available"),
            );
        }
        Some(LoadedArtifact::InvalidJson { error }) => {
            return blocked(
                claim,
                assumptions,
                RefusalReason::DomainViolation,
                Some(cert_name.clone()),
                format!("Lean certificate `{cert_name}` is malformed: {error}"),
            );
        }
        _ => {
            return blocked(
                claim,
                assumptions,
                RefusalReason::DomainViolation,
                Some(cert_name.clone()),
                format!("artifact `{cert_name}` is not a LeanCertificate"),
            );
        }
    };

    let required_goal = claim_goal_sha256(program, claim);
    if cert.goal_sha256 != required_goal {
        return blocked(
            claim,
            assumptions,
            RefusalReason::DomainViolation,
            Some(cert_name.clone()),
            format!(
                "Lean certificate `{cert_name}` does not match claim `{}`; required goal digest {required_goal}",
                claim.name
            ),
        );
    }

    let Some(olean_bytes) = store.bytes(&cert.olean_sha256) else {
        return blocked(
            claim,
            assumptions,
            RefusalReason::MissingAsset,
            Some(cert_name.clone()),
            format!(
                "compiled .olean bytes for Lean certificate `{cert_name}` ({}) are absent from the store",
                cert.theorem
            ),
        );
    };

    let actual_olean = sha256_hex(olean_bytes);
    if actual_olean != cert.olean_sha256 {
        return blocked(
            claim,
            assumptions,
            RefusalReason::MissingAsset,
            Some(cert_name.clone()),
            format!("compiled .olean bytes for `{cert_name}` failed digest verification"),
        );
    }

    Finding {
        obligation_id: claim.name.clone(),
        execution: ExecutionState::Completed,
        premise_admissibility: PremiseAdmissibility::Witnessed {
            witness: cert.theorem.clone(),
        },
        disposition: Disposition::Evaluated {
            outcome: Outcome::ConditionalResult {
                method: EvidenceMethod::MachineCheckedCertificate,
                detail: format!(
                    "Verified bound Lean certificate `{}` ({})",
                    cert.theorem, cert.toolchain
                ),
            },
        },
        assumptions,
        active_biases: Vec::new(),
        checker_id: Some("lean".to_string()),
        bridge_id: None,
        measures: BTreeMap::new(),
    }
}

fn blocked(
    claim: &ResolvedClaim,
    assumptions: crate::domain::AssumptionLedger,
    reason: RefusalReason,
    blocked_by: Option<String>,
    detail: String,
) -> Finding {
    Finding {
        obligation_id: claim.name.clone(),
        execution: ExecutionState::NotRun,
        premise_admissibility: PremiseAdmissibility::Unchecked,
        disposition: Disposition::Blocked {
            reason,
            blocked_by,
            detail,
        },
        assumptions,
        active_biases: Vec::new(),
        checker_id: Some("lean".to_string()),
        bridge_id: None,
        measures: BTreeMap::new(),
    }
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    format!("{:x}", hasher.finalize())
}

fn canonical_goal(goal: &Goal) -> String {
    match goal {
        Goal::Relation {
            subject,
            verb,
            condition,
        } => format!(
            "(relation {:?} {} {})",
            verb,
            dump_expr(subject),
            dump_expr(condition)
        ),
        Goal::Prop(prop) => canonical_prop(prop),
    }
}

fn canonical_prop(prop: &Prop) -> String {
    match prop {
        Prop::Forall { var, domain, body } => format!(
            "(forall {} {} {})",
            var.text,
            canonical_domain(domain),
            canonical_prop(body)
        ),
        Prop::Exists { var, domain, body } => format!(
            "(exists {} {} {})",
            var.text,
            canonical_domain(domain),
            canonical_prop(body)
        ),
        Prop::Limit { var, to, lhs, rhs } => format!(
            "(limit {} {} {} {})",
            var.text,
            dump_expr(to),
            dump_expr(lhs),
            dump_expr(rhs)
        ),
        Prop::Invariant {
            target,
            vars,
            images,
        } => {
            let v = vars
                .iter()
                .map(|i| i.text.as_str())
                .collect::<Vec<_>>()
                .join(" ");
            let im = images.iter().map(dump_expr).collect::<Vec<_>>().join(" ");
            format!("(invariant {} ({v}) ({im}))", target.dotted())
        }
        Prop::Holds(expr) => format!("(holds {})", dump_expr(expr)),
    }
}

fn canonical_domain(domain: &Domain) -> String {
    match domain {
        Domain::Interval {
            lo,
            lo_closed,
            hi,
            hi_closed,
        } => format!(
            "(interval {} {} {} {})",
            if *lo_closed { "[" } else { "(" },
            dump_expr(lo),
            dump_expr(hi),
            if *hi_closed { "]" } else { ")" }
        ),
        Domain::Family(path) => format!("(family {})", path.dotted()),
    }
}

fn canonical_binding(binding: &Binding) -> String {
    match &binding.value {
        BindingValue::Exact(value) => format!("({} {})", binding.name.text, dump_expr(value)),
        BindingValue::Interval { lo, hi } => format!(
            "({} (in {} {}))",
            binding.name.text,
            dump_expr(lo),
            dump_expr(hi)
        ),
    }
}

fn canonical_judge(judge: &Judge) -> Option<String> {
    match judge {
        Judge::At(bindings) => {
            let mut entries: Vec<String> = bindings.iter().map(canonical_binding).collect();
            entries.sort();
            Some(format!("(at {})", entries.join(" ")))
        }
        Judge::Witness(bindings) => {
            let mut entries: Vec<String> = bindings.iter().map(canonical_binding).collect();
            entries.sort();
            Some(format!("(witness {})", entries.join(" ")))
        }
        Judge::Accept(expr) => Some(format!("(accept {})", dump_expr(expr))),
        Judge::Assuming(paths) => {
            let mut names: Vec<String> = paths.iter().map(Path::dotted).collect();
            names.sort();
            names.dedup();
            Some(format!("(assuming {})", names.join(" ")))
        }
        Judge::Expect { .. } => None,
    }
}

fn collect_goal_deps(
    p: &ResolvedProgram,
    goal: &Goal,
    exclude_cert: Option<&str>,
    deps: &mut BTreeSet<String>,
) {
    match goal {
        Goal::Relation {
            subject, condition, ..
        } => {
            collect_expr_deps(p, subject, exclude_cert, deps);
            collect_expr_deps(p, condition, exclude_cert, deps);
        }
        Goal::Prop(prop) => collect_prop_deps(p, prop, exclude_cert, deps),
    }
}

fn collect_prop_deps(
    p: &ResolvedProgram,
    prop: &Prop,
    exclude_cert: Option<&str>,
    deps: &mut BTreeSet<String>,
) {
    match prop {
        Prop::Forall { domain, body, .. } | Prop::Exists { domain, body, .. } => {
            match domain {
                Domain::Interval { lo, hi, .. } => {
                    collect_expr_deps(p, lo, exclude_cert, deps);
                    collect_expr_deps(p, hi, exclude_cert, deps);
                }
                Domain::Family(path) => collect_path_deps(p, path, exclude_cert, deps),
            }
            collect_prop_deps(p, body, exclude_cert, deps);
        }
        Prop::Limit { to, lhs, rhs, .. } => {
            collect_expr_deps(p, to, exclude_cert, deps);
            collect_expr_deps(p, lhs, exclude_cert, deps);
            collect_expr_deps(p, rhs, exclude_cert, deps);
        }
        Prop::Invariant { target, images, .. } => {
            collect_path_deps(p, target, exclude_cert, deps);
            for img in images {
                collect_expr_deps(p, img, exclude_cert, deps);
            }
        }
        Prop::Holds(expr) => collect_expr_deps(p, expr, exclude_cert, deps),
    }
}

fn collect_expr_deps(
    p: &ResolvedProgram,
    expr: &Expr,
    exclude_cert: Option<&str>,
    deps: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Name(path) => collect_path_deps(p, path, exclude_cert, deps),
        ExprKind::Call { callee, args } => {
            collect_path_deps(p, callee, exclude_cert, deps);
            for arg in args {
                collect_expr_deps(p, &arg.value, exclude_cert, deps);
            }
        }
        ExprKind::Unary { operand, .. } => collect_expr_deps(p, operand, exclude_cert, deps),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_deps(p, lhs, exclude_cert, deps);
            collect_expr_deps(p, rhs, exclude_cert, deps);
        }
        ExprKind::Chain { first, links } => {
            collect_expr_deps(p, first, exclude_cert, deps);
            for (_, rhs) in links {
                collect_expr_deps(p, rhs, exclude_cert, deps);
            }
        }
        ExprKind::Fold { over, body, .. } => {
            collect_expr_deps(p, over, exclude_cert, deps);
            collect_expr_deps(p, body, exclude_cert, deps);
        }
        ExprKind::Index { base, .. } => collect_expr_deps(p, base, exclude_cert, deps),
        ExprKind::Number(_) | ExprKind::Quantity { .. } | ExprKind::Str(_) | ExprKind::Error => {}
    }
}

fn collect_path_deps(
    p: &ResolvedProgram,
    path: &Path,
    exclude_cert: Option<&str>,
    deps: &mut BTreeSet<String>,
) {
    let dotted = path.dotted();
    collect_name_deps(p, &dotted, exclude_cert, deps);
    if let Some(first) = path.segments.first()
        && first.text != dotted
    {
        collect_name_deps(p, &first.text, exclude_cert, deps);
    }
}

fn collect_name_deps(
    p: &ResolvedProgram,
    name: &str,
    exclude_cert: Option<&str>,
    deps: &mut BTreeSet<String>,
) {
    use crate::syntax::ast::{Stage, Type, TypeArg};
    if let Some(a) = p.assumptions.get(name) {
        deps.insert(format!("assumption:{}", a.name));
    }
    if let Some(art) = p.artifacts.get(name)
        && exclude_cert != Some(art.name.as_str())
        && deps.insert(format!("artifact:{}", art.name))
    {
        if let Some(axes) = &art.axes {
            collect_path_deps(p, axes, exclude_cert, deps);
        }
        for inc in &art.includes {
            collect_path_deps(p, inc, exclude_cert, deps);
        }
    }
    if let Some(t) = p.tables.get(name)
        && deps.insert(format!("table:{}", t.name))
    {
        for cell in t.rows.iter().flat_map(|r| &r.cells) {
            collect_expr_deps(p, cell, exclude_cert, deps);
        }
    }
    if let Some(n) = p.nuisances.get(name)
        && deps.insert(format!("nuisance:{}", n.name))
    {
        collect_expr_deps(p, &n.prior, exclude_cert, deps);
        for a in &n.assuming {
            collect_path_deps(p, a, exclude_cert, deps);
        }
    }
    if let Some(c) = p.conventions.get(name)
        && deps.insert(format!("convention:{}", c.name))
    {
        collect_expr_deps(p, &c.value, exclude_cert, deps);
    }
    if let Some(b) = p.bounded.get(name)
        && deps.insert(format!("bounded:{}", b.name))
    {
        collect_expr_deps(p, &b.bound, exclude_cert, deps);
        for a in &b.assuming {
            collect_path_deps(p, a, exclude_cert, deps);
        }
    }
    if let Some(obs) = p.observables.get(name)
        && deps.insert(format!("observable:{}", obs.name))
    {
        if let Type::Named { args, .. } = &obs.ty {
            for arg in args {
                if let TypeArg::Name(path) = arg {
                    collect_path_deps(p, path, exclude_cert, deps);
                }
            }
        }
        for stage in &obs.stages {
            match &stage.node {
                Stage::Value(e) => collect_expr_deps(p, e, exclude_cert, deps),
                Stage::Transform { body, .. } => collect_expr_deps(p, body, exclude_cert, deps),
                Stage::Shared { nuisance, along } => {
                    collect_path_deps(p, nuisance, exclude_cert, deps);
                    collect_expr_deps(p, along, exclude_cert, deps);
                }
                Stage::Bounded { bound, along, .. } => {
                    collect_expr_deps(p, bound, exclude_cert, deps);
                    collect_expr_deps(p, along, exclude_cert, deps);
                }
                Stage::Noise { model, assuming } => {
                    collect_expr_deps(p, model, exclude_cert, deps);
                    for a in assuming {
                        collect_path_deps(p, a, exclude_cert, deps);
                    }
                }
                Stage::Select { predicate, .. } => {
                    collect_expr_deps(p, predicate, exclude_cert, deps);
                }
                Stage::Conditioned {
                    requires,
                    valid_when,
                    ..
                } => {
                    for a in requires {
                        collect_path_deps(p, a, exclude_cert, deps);
                    }
                    if let Some(e) = valid_when {
                        collect_expr_deps(p, e, exclude_cert, deps);
                    }
                }
                Stage::Assuming(paths) => {
                    for a in paths {
                        collect_path_deps(p, a, exclude_cert, deps);
                    }
                }
                Stage::DerivedFrom(_) => {}
            }
        }
    }
    if let Some(d) = p.defs.get(name)
        && deps.insert(format!("def:{name}"))
    {
        collect_expr_deps(p, &d.def.body, exclude_cert, deps);
    }
    if let Some(th) = p.theories.get(name)
        && deps.insert(format!("theory:{}", th.name))
    {
        for g in &th.grants {
            collect_path_deps(p, g, exclude_cert, deps);
        }
        for def in th.defs.values() {
            collect_expr_deps(p, &def.body, exclude_cert, deps);
        }
    }
    if let Some(c) = p.conditions.get(name)
        && deps.insert(format!("condition:{}", c.name))
    {
        collect_prop_deps(p, &c.body, exclude_cert, deps);
    }
    if let Some(b) = p.bridges.get(name)
        && deps.insert(format!("bridge:{}", b.name))
    {
        collect_name_deps(p, &b.theory, exclude_cert, deps);
        for g in &b.grants {
            collect_path_deps(p, g, exclude_cert, deps);
        }
        for arm in &b.arms {
            collect_expr_deps(p, &arm.body, exclude_cert, deps);
        }
    }
    if let Some(r) = p.reductions.get(name)
        && deps.insert(format!("reduction:{}", r.name))
    {
        for premise in r.requires.iter().chain(&r.grants) {
            collect_path_deps(p, premise, exclude_cert, deps);
        }
        for arm in &r.arms {
            collect_expr_deps(p, &arm.body, exclude_cert, deps);
        }
    }
}
