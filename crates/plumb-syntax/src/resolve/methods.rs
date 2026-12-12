//! Select from declaration structure alone. A checker that refuses or cannot
//! decide is final, just as if the author had written its name.
use crate::ast::{
    BinOp, CmpOp, Expr, ExprKind, Goal, Ident, Judge, Layer, Method, Prop, Stage, Type, UnOp,
};
use crate::diag::{Code, Diagnostic};
use crate::ir::{
    ArtifactKind, ResolvedClaim, ResolvedCompare, ResolvedObservable, ResolvedProgram,
};
use crate::span::Span;
use std::collections::BTreeSet;

// Resolution needs an obligation before it can rewrite the names in its goal.
// No source identifier can spell this intermediate key.
const PENDING: &str = "@pending";

impl Method {
    pub(crate) fn is_pending(&self) -> bool {
        self.name.text == PENDING
    }
}

pub(super) fn collect(method: Option<&Method>, span: Span) -> Method {
    method.cloned().unwrap_or_else(|| Method {
        name: Ident {
            text: PENDING.into(),
            span,
        },
        arg: None,
        span,
    })
}

pub(super) fn select(p: &mut ResolvedProgram, diagnostics: &mut Vec<Diagnostic>) {
    let mut selected = Vec::new();
    for (id, claim) in p.claims.iter().filter(|(_, c)| c.method.is_pending()) {
        if exact_claim(p, claim) {
            selected.push(id.clone());
        } else {
            diagnostics.push(Diagnostic::syntax_error(
                Code::MissingClause,
                claim.name_span,
                format!("claim `{}` needs an explicit `by` method", claim.name),
                claim_help(claim),
            ));
        }
    }
    for id in selected.drain(..) {
        p.claims.get_mut(&id).unwrap().method.name.text = "exact_rational".into();
    }
    for (id, cmp) in p.compares.iter().filter(|(_, c)| c.method.is_pending()) {
        match gaussian_point(p, cmp) {
            Ok(()) => selected.push(id.clone()),
            Err(help) => diagnostics.push(Diagnostic::syntax_error(
                Code::MissingClause,
                cmp.name_span,
                format!("comparison `{}` needs an explicit `by` method", cmp.name),
                help,
            )),
        }
    }
    for id in selected {
        p.compares.get_mut(&id).unwrap().method.name.text = "gaussian_ldlt".into();
    }
}

fn claim_help(claim: &ResolvedClaim) -> String {
    if claim
        .judges
        .iter()
        .any(|j| matches!(j.node, Judge::Witness(_)))
    {
        return "choose an explicit witness checker such as `by exact_witness`".into();
    }
    if let Goal::Prop(Prop::Holds(expr)) = &claim.goal {
        if expr.any_subexpression(&|e| matches!(e.kind, ExprKind::Fold { .. })) {
            return "choose `by exact_rational` for finite arithmetic, `by exact_quadrature` for polynomial integrals or `by certified_quadrature` for integral bounds".into();
        }
        return "only closed rational comparisons select `exact_rational` automatically. Choose a proof such as `by exact_symbolic` for an identity or `by interval_enclosure` for a bound".into();
    }
    crate::elab::claim_method_help(&claim.goal)
}

fn exact_claim(p: &ResolvedProgram, claim: &ResolvedClaim) -> bool {
    matches!(&claim.goal, Goal::Prop(Prop::Holds(expr)) if predicate(p, expr))
        && claim
            .judges
            .iter()
            .all(|j| matches!(j.node, Judge::Assuming(_) | Judge::Expect { .. }))
}

fn predicate(p: &ResolvedProgram, e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Chain { first, links } => {
            closed(p, first) && links.iter().all(|(_, rhs)| closed(p, rhs))
        }
        ExprKind::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => predicate(p, lhs) && predicate(p, rhs),
        _ => false,
    }
}

// Follow definitions once per expression, without recursing down import or
// definition chains. The normal cycle checker still rejects recursive definitions.
fn closed(p: &ResolvedProgram, e: &Expr) -> bool {
    let mut walk = Rational {
        p,
        seen: BTreeSet::new(),
        pending: vec![(e, Vec::new())],
    };
    while let Some((expr, mut locals)) = walk.pending.pop() {
        if !walk.scalar(expr, &mut locals) {
            return false;
        }
    }
    true
}

struct Rational<'a> {
    p: &'a ResolvedProgram,
    seen: BTreeSet<String>,
    pending: Vec<(&'a Expr, Vec<&'a str>)>,
}

impl Rational<'_> {
    fn scalar<'e>(&mut self, e: &'e Expr, locals: &mut Vec<&'e str>) -> bool {
        match &e.kind {
            ExprKind::Number(_) => true,
            ExprKind::Quantity { unit, .. } => unit.factors.iter().all(|(u, _)| {
                self.p
                    .units
                    .get(&u.text)
                    .is_some_and(|scale| scale.pi_pow == 0)
            }),
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => self.scalar(operand, locals),
            ExprKind::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div,
                lhs,
                rhs,
            } => self.scalar(lhs, locals) && self.scalar(rhs, locals),
            ExprKind::Binary {
                op: BinOp::Pow,
                lhs,
                rhs,
            } => crate::lower::integer(rhs).is_some() && self.scalar(lhs, locals),
            ExprKind::Let { var, value, body } => {
                if !self.scalar(value, locals) {
                    return false;
                }
                locals.push(&var.text);
                let result = self.scalar(body, locals);
                locals.pop();
                result
            }
            ExprKind::Name(path) => {
                let name = path.dotted();
                (!path.declaration && locals.contains(&name.as_str())) || self.definition(name, 0)
            }
            ExprKind::Call { callee, args } => {
                args.iter()
                    .all(|arg| arg.name.is_none() && self.scalar(&arg.value, locals))
                    && match callee.builtin_ref() {
                        Some("abs") => args.len() == 1,
                        Some("min" | "max" | "mod") => args.len() == 2,
                        Some(_) => false,
                        None => self.definition(callee.dotted(), args.len()),
                    }
            }
            _ => false,
        }
    }

    fn definition(&mut self, name: String, arity: usize) -> bool {
        let (body, locals) = if let Some(d) = self.p.defs.get(&name) {
            let def = &d.def;
            if def.params.len() != arity
                || def.guard.is_some()
                || def.params.iter().any(|p| p.ty.is_function())
            {
                return false;
            }
            (
                &def.body,
                def.params.iter().map(|p| p.name.text.as_str()).collect(),
            )
        } else if let Some(c) = self.p.conventions.get(&name)
            && arity == 0
        {
            (&c.value, Vec::new())
        } else {
            return false;
        };
        if self.seen.insert(name) {
            self.pending.push((body, locals));
        }
        true
    }
}

fn gaussian_point(p: &ResolvedProgram, cmp: &ResolvedCompare) -> Result<(), &'static str> {
    let [observed] = cmp.observed.as_slice() else {
        return Err(
            "choose `by gaussian_ldlt` for a joint Gaussian point or `by consistency_graph` for a parameter search",
        );
    };
    let Some(obs) = p.observables.get(&observed.dotted()) else {
        return Err("choose the checker for the supplied observation or fit explicitly");
    };
    plain_measurement(p, obs)?;
    let ExprKind::Name(path) = &cmp.model.kind else {
        return Err(
            "choose the checker for the model explicitly, such as `by gaussian_bound` for a Gaussian condition bound",
        );
    };
    let model = path.dotted();
    let owner = p.bridges.get(&model).map_or(&model, |b| &b.theory);
    let Some(theory) = p.theories.get(owner) else {
        return Err(
            "automatic Gaussian checks compare one measurement with a theory. For two Gaussian readings, write `by gaussian_ldlt`",
        );
    };
    let mut fixed = BTreeSet::new();
    let mut budget = false;
    const POINT: &str = "supply one fixed `at` value for each theory parameter, or choose `by consistency_graph` for a parameter search";
    let scalar = matches!(&obs.ty, Type::Named { name, .. } if name.text == "Scalar");
    const BUDGET: &str = "supply a fixed upper cut such as `accept chi2 <= B` with your own budget B, or write `by gaussian_ldlt` for a point score";
    for j in &cmp.judges {
        match &j.node {
            Judge::Assuming(_) | Judge::Expect { .. } => {}
            Judge::At(bindings) => {
                for b in bindings {
                    if !fixed.insert(b.name.text.as_str())
                        || !b.value.exact().is_some_and(|e| closed(p, e))
                    {
                        return Err(POINT);
                    }
                }
            }
            Judge::Witness(_) => return Err(POINT),
            Judge::Accept(expr) if expr.any_subexpression(&|e| {
                matches!(&e.kind, ExprKind::Name(path) if !path.declaration && path.dotted().ends_with(".chi2"))
            }) => return Err("per-observation chi2 cuts require `by consistency_graph`"),
            Judge::Accept(expr) if !budget && upper_cut(p, cmp, expr, scalar) => budget = true,
            Judge::Accept(_) => return Err(BUDGET),
        }
    }
    if fixed.len() != theory.params.len()
        || theory
            .params
            .iter()
            .any(|p| p.backend.is_some() || !fixed.contains(p.name.text.as_str()))
    {
        return Err(POINT);
    }
    if !budget {
        return Err(BUDGET);
    }
    for bridge in p.bridges.values().filter(|b| {
        p.theories
            .get(&b.theory)
            .is_some_and(|t| p.theory_chain_contains(theory, t))
    }) {
        if bridge.arms.iter().any(|arm| !arm.shared.is_empty()) {
            return Err(
                "the theory has bounded prediction shifts. Choose `by bounded_gaussian` or `by consistency_graph` explicitly",
            );
        }
        if bridge.arms.iter().any(|arm| !arm.binders.is_empty()) {
            return Err(
                "coordinate-dependent predictions require an explicit checker such as `by gaussian_ldlt` at a fixed point",
            );
        }
    }
    Ok(())
}

fn upper_cut(p: &ResolvedProgram, cmp: &ResolvedCompare, expr: &Expr, scalar: bool) -> bool {
    let ExprKind::Chain { first, links } = &expr.kind else {
        return false;
    };
    let [(op, rhs)] = links.as_slice() else {
        return false;
    };
    let (metric, bound) = match op {
        CmpOp::Lt | CmpOp::Le => (first.as_ref(), rhs),
        CmpOp::Gt | CmpOp::Ge => (rhs, first.as_ref()),
        _ => return false,
    };
    let statistic = |e: &Expr, name: &str| matches!(&e.kind, ExprKind::Name(p) if !p.declaration && p.dotted() == name);
    let absolute_pull = scalar
        && matches!(&metric.kind, ExprKind::Call { callee, args }
        if callee.builtin_ref() == Some("abs")
            && matches!(args.as_slice(), [arg] if arg.name.is_none() && statistic(&arg.value, "pull")));
    (statistic(metric, "chi2") || absolute_pull)
        && !cmp
            .accept_statistic_names()
            .iter()
            .any(|stat| bound.reads(stat))
        && closed(p, bound)
}

fn datum(p: &ResolvedProgram, expr: &Expr) -> bool {
    if let ExprKind::Index { base, .. } = &expr.kind
        && let ExprKind::Name(path) = &base.kind
    {
        return p.is_table_name(path, None);
    }
    closed(p, expr)
}

const NOISE: &str = "automatic point checks require one explicit `noise gaussian(sigma = ...)`, covariance or precision matrix. Choose the method for the declared noise model";

fn gaussian_noise(p: &ResolvedProgram, model: &Expr) -> Result<(), &'static str> {
    let ExprKind::Call { callee, args } = &model.kind else {
        return Err(NOISE);
    };
    match callee.builtin_ref() {
        Some("published_limit" | "published_interval") => {
            return Err("for a published limit or interval, write `by exclusion_contour`");
        }
        Some("published_null") => {
            return Err("for a published null test, write `by published_null_test`");
        }
        Some("gaussian") => {}
        _ => return Err(NOISE),
    }
    let [arg] = args.as_slice() else {
        return Err(NOISE);
    };
    match arg.name.as_ref().map(|n| n.text.as_str()) {
        Some("sigma") if datum(p, &arg.value) => Ok(()),
        Some("cov" | "precision") => {
            let ExprKind::Name(matrix) = &arg.value.kind else {
                return Err(NOISE);
            };
            p.artifacts
                .get(&matrix.dotted())
                .filter(|a| {
                    matches!(
                        a.kind,
                        ArtifactKind::Matrix | ArtifactKind::Csv | ArtifactKind::Fits
                    ) && !a.is_table()
                })
                .map(|_| ())
                .ok_or(NOISE)
        }
        _ => Err(NOISE),
    }
}

fn plain_measurement(p: &ResolvedProgram, obs: &ResolvedObservable) -> Result<(), &'static str> {
    if obs.layer != Layer::Measurement {
        return Err("inferences and predictions require an explicit comparison method");
    }
    let mut noise = false;
    let mut value = false;
    for stage in &obs.stages {
        match &stage.node {
            Stage::Value(expr) if !value && datum(p, expr) => value = true,
            Stage::Noise { model, .. } if !noise => {
                gaussian_noise(p, model)?;
                noise = true;
            }
            Stage::Assuming(_) => {}
            Stage::Shared { .. } | Stage::Bounded { .. } => {
                return Err(
                    "choose `by gaussian_ldlt` for shared Gaussian noise or `by bounded_gaussian` for deterministic bounds",
                );
            }
            Stage::Select { .. } => {
                return Err(
                    "choose a method that handles the selection explicitly, such as `by postselected_bound` for a coincidence bound",
                );
            }
            Stage::NoNoise(_) => return Err(NOISE),
            _ => {
                return Err(
                    "automatic checks require direct values or table columns without extra stages. Choose the comparison method explicitly",
                );
            }
        }
    }
    (value && noise).then_some(()).ok_or(NOISE)
}
