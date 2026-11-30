use super::{
    BJet, Ctx, Env, Ev, Field, Halt, Kernel, Ldlt, MAX_EVAL_NESTING, MAX_EVAL_STEPS, MAX_EXPONENT,
    MPoly, Model, Noise, ObsRun, Real, Run, V, bounded_limit, congruence, covariance_block, dot,
    evaluate_with_kernel, gate_primitive_spd, left_null_basis, pick_arm, visit_names,
};
use crate::domain::{
    ConflictKind, EvidenceMethod, Finding, Outcome, RefusalReason, UnresolvedReason,
};
use crate::evaluate::graph::{bridge_maps, bridge_targets, bridge_theory};
use crate::evaluate::ledger::collect_compare_ledger;
use crate::evaluate::num::{
    Interval, Jet6, Q, UnitScale, ldlt_factor, q_canonical, q_int, q_one, q_rat, q_zero,
};
use crate::syntax::ast::{
    Arg, Arm, BinOp, BindingValue, CmpOp, Expr, ExprKind, Judge, Path, Stage, UnOp,
};
use crate::syntax::ir::{
    DimRatVec, ElaboratedProgram, ResolvedBridge, ResolvedCompare, ResolvedObservable,
    ResolvedProgram, ResolvedTheory,
};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

const MAX_BB_NODES: usize = 4096;
const MAX_SWEEPS: usize = 96;

pub fn evaluate_consistency_graph(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
) -> Finding {
    evaluate_with_kernel(program, compare, evaluate)
}

fn blocked(reason: RefusalReason, detail: impl Into<String>) -> Halt {
    Halt::Blocked(reason, None, detail.into())
}

fn incompatible(detail: impl Into<String>) -> Halt {
    blocked(RefusalReason::IncompatibleConditioning, detail)
}

struct Cutoff {
    value: Interval,
    strict: bool,
}

struct Budget(Vec<Cutoff>);

impl Budget {
    fn accepts(&self, upper: &Q) -> bool {
        self.0
            .iter()
            .all(|c| upper < &c.value.lo || (!c.strict && upper == &c.value.lo))
    }

    fn rejects(&self, lower: &Q) -> bool {
        self.0
            .iter()
            .any(|c| lower > &c.value.hi || (c.strict && lower == &c.value.hi))
    }

    fn read(kernel: &Kernel<'_>, ev: &Ev<'_>) -> Run<Self> {
        let mut cutoffs = Vec::new();
        for accept in kernel.accepts() {
            let mut p_value = false;
            visit_names(accept, &mut |p| p_value |= p.dotted() == "p_value");
            if p_value {
                return Err(incompatible(
                    "a p_value threshold changes with the subset's degrees of freedom",
                ));
            }
            let ExprKind::Chain { first, links } = &accept.kind else {
                return Err(incompatible(
                    "consistency_graph needs a fixed absolute chi2 upper budget",
                ));
            };
            let [(op @ (CmpOp::Le | CmpOp::Lt), rhs)] = links.as_slice() else {
                return Err(incompatible(
                    "consistency_graph needs a fixed absolute chi2 upper budget",
                ));
            };
            if !matches!(&first.kind, ExprKind::Name(p) if p.dotted() == "chi2") {
                return Err(incompatible(
                    "consistency_graph needs a fixed absolute chi2 upper budget",
                ));
            }
            if has_dimensional_literal(rhs) {
                return Err(incompatible("the chi2 budget must be dimensionless"));
            }
            let value = ev
                .real(rhs, &Env::new())
                .map_err(|err| incompatible(format!("chi2 budget is not a constant real: {err}")))?
                .iv();
            if value.lo.is_negative() {
                return Err(incompatible("the chi2 budget must be nonnegative"));
            }
            cutoffs.push(Cutoff {
                value,
                strict: *op == CmpOp::Lt,
            });
        }
        if cutoffs.is_empty() {
            return Err(incompatible(
                "consistency_graph needs a fixed absolute chi2 upper budget",
            ));
        }
        Ok(Self(cutoffs))
    }
}

fn has_dimensional_literal(e: &Expr) -> bool {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Quantity { unit, .. } => {
                if DimRatVec::from_unit_expr(unit) != Some(DimRatVec::ZERO) {
                    return true;
                }
            }
            ExprKind::Unary { operand, .. } => stack.push(operand),
            ExprKind::Binary { lhs, rhs, .. } => stack.extend([&**lhs, &**rhs]),
            ExprKind::Chain { first, links } => {
                stack.push(first);
                stack.extend(links.iter().map(|(_, e)| e));
            }
            ExprKind::Call { args, .. } => stack.extend(args.iter().map(|a| &a.value)),
            ExprKind::Fold { over, body, .. } => stack.extend([&**over, &**body]),
            ExprKind::Index { base, .. } => stack.push(base),
            ExprKind::Number(_) | ExprKind::Str(_) | ExprKind::Name(_) | ExprKind::Error => {}
        }
    }
    false
}

/// Free parameters live in the coordinates of their parsec power `pc`: a box `[60, 80] km/s/Mpc` is the
/// exact box `[3/50, 2/25]` of coefficients of `pc^-1` (SI otherwise).
struct Parameters {
    fixed: BTreeMap<String, Real>,
    names: Vec<String>,
    pc: Vec<i32>,
    outer: Vec<Interval>,
    inner: Vec<Interval>,
}

impl Parameters {
    fn read(compare: &ResolvedCompare, ev: &Ev<'_>) -> Run<Self> {
        let mut params = Self {
            fixed: BTreeMap::new(),
            names: Vec::new(),
            pc: Vec::new(),
            outer: Vec::new(),
            inner: Vec::new(),
        };
        let mut seen = BTreeSet::new();
        for judge in &compare.judges {
            let Judge::At(bindings) = &judge.node else {
                continue;
            };
            for binding in bindings {
                let name = &binding.name.text;
                if !seen.insert(name) {
                    return Err(incompatible(format!("parameter `{name}` is bound twice")));
                }
                let value = |e| {
                    ev.real(e, &Env::new())
                        .map_err(|err| incompatible(format!("parameter `{name}`: {err}")))
                };
                match &binding.value {
                    BindingValue::Exact(e) => {
                        params.fixed.insert(name.clone(), value(e)?);
                    }
                    BindingValue::Interval { lo, hi } => {
                        let (lo, hi) = (value(lo)?, value(hi)?);
                        let (a, b, pc) = match (lo.parts(), hi.parts()) {
                            (Some((a, p)), Some((b, r))) if p == r => {
                                (Interval::point(a.clone()), Interval::point(b.clone()), p)
                            }
                            _ => (lo.iv(), hi.iv(), 0),
                        };
                        if a.hi > b.lo {
                            return Err(incompatible(format!(
                                "cannot certify ordered bounds for `{name}`"
                            )));
                        }
                        if a.lo == b.hi {
                            params.fixed.insert(name.clone(), Real::tracked(a.lo, pc));
                        } else {
                            params.names.push(name.clone());
                            params.pc.push(pc);
                            params.outer.push(Interval::new(a.lo, b.hi));
                            params.inner.push(Interval::new(a.hi, b.lo));
                        }
                    }
                }
            }
        }
        Ok(params)
    }
}

type SymbolId = (String, String);

fn symbol(p: &ResolvedProgram, name: &str) -> SymbolId {
    p.symbol_origins
        .get(name)
        .cloned()
        .unwrap_or_else(|| (String::new(), name.to_owned()))
}

fn resolve_bridges<'a>(
    p: &'a ResolvedProgram,
    compare: &ResolvedCompare,
    observations: &[&ResolvedObservable],
) -> Run<Vec<&'a ResolvedBridge>> {
    let missing = |detail| blocked(RefusalReason::MissingBridge, detail);
    let ExprKind::Name(path) = &compare.model.kind else {
        return Err(missing(
            "consistency_graph requires a theory or a bridge".to_owned(),
        ));
    };
    let name = path.dotted();
    if let Some(bridge) = p.bridges.get(&name) {
        if let [obs] = observations
            && bridge_targets(p, bridge, &obs.name)
        {
            return Ok(vec![bridge]);
        }
        return Err(missing(format!(
            "bridge `{name}` must target the single observed item"
        )));
    }
    if !p.theories.contains_key(&name) {
        return Err(missing(format!("`{name}` is not a theory or bridge")));
    }
    observations
        .iter()
        .map(|obs| {
            let mut seen = BTreeSet::new();
            let mut hits = p.bridges.values().filter(|b| {
                bridge_maps(p, b, &name)
                    && bridge_targets(p, b, &obs.name)
                    && seen.insert(symbol(p, &b.name))
            });
            match (hits.next(), hits.next()) {
                (Some(b), None) => Ok(b),
                (None, _) => Err(missing(format!(
                    "no bridge maps theory `{name}` onto `{}`",
                    obs.name
                ))),
                _ => Err(missing(format!(
                    "several bridges map theory `{name}` onto `{}`",
                    obs.name
                ))),
            }
        })
        .collect()
}

struct Prediction<'a> {
    run: &'a ObsRun,
    row: usize,
    bridge: &'a ResolvedBridge,
    arm: &'a Arm,
}

impl Prediction<'_> {
    fn evaluate<T: Field>(&self, ctx: &Ctx<'_>, globals: &Env<T>) -> Result<T, String> {
        let row = &self.run.rows[self.row];
        let binders = self
            .arm
            .binders
            .iter()
            .map(|b| {
                let value = match &row.coord {
                    Some(c) if c.name == b.text || self.arm.binders.len() == 1 => {
                        T::lift(&c.value_si)
                    }
                    _ => globals.get(&b.text).cloned(),
                };
                value
                    .map(|v| (b.text.clone(), v))
                    .ok_or_else(|| format!("arm binder `{}` has no value", b.text))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let scale = T::lift(&Real::unit(&self.run.scale)).ok_or("inexact row scale")?;
        let ev = Ev {
            bridge: Some(self.bridge),
            theory: bridge_theory(ctx.p, self.bridge),
            ..Ev::root(ctx, Some(row), &self.run.scale)
        };
        GraphEval { ev, globals }
            .eval(&self.arm.body, &binders.into_iter().collect())?
            .div(&scale)
            .ok_or_else(|| "cannot scale bridge prediction".to_owned())
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum BoxKey {
    Shared(SymbolId),
    Private(SymbolId, String),
}

fn bounded_declaration<'a>(p: &'a ResolvedProgram, label: &str) -> Option<(BoxKey, &'a Expr)> {
    if let Some(spec) = p.bounded.get(label) {
        return Some((BoxKey::Shared(symbol(p, label)), &spec.bound));
    }
    let (owner, name) = label.rsplit_once('.')?;
    let obs = p.observables.get(owner)?;
    obs.stages.iter().find_map(|stage| match &stage.node {
        Stage::Bounded {
            name: local, bound, ..
        } if local.text == name => {
            Some((BoxKey::Private(symbol(p, owner), name.to_owned()), bound))
        }
        _ => None,
    })
}

struct BoxColumn {
    label: String,
    bound: Option<Q>,
    strict: bool,
    weights: Vec<Q>,
    pc_pow: i32,
}

fn covariance_refusal() -> Halt {
    blocked(
        RefusalReason::NonPositiveDefiniteCovariance,
        "the joint covariance has no LDL^T factorisation with a positive diagonal",
    )
}

struct Joint<'a> {
    program: &'a ElaboratedProgram,
    parameters: Parameters,
    groups: Vec<Range<usize>>,
    rows: Vec<Prediction<'a>>,
    covariance: Vec<Vec<Q>>,
    boxes: Vec<BoxColumn>,
}

impl<'a> Joint<'a> {
    fn assemble(
        program: &'a ElaboratedProgram,
        parameters: Parameters,
        runs: &'a [ObsRun],
        bridges: &[&'a ResolvedBridge],
    ) -> Run<Self> {
        let total = runs.iter().map(|r| r.selected.len()).sum();
        if total == 0 {
            return Err(blocked(
                RefusalReason::AxisMismatch,
                "no rows survive selection",
            ));
        }
        let p = &program.resolved;
        let mut covariance = vec![vec![q_zero(); total]; total];
        let mut shared: BTreeMap<String, Vec<Q>> = BTreeMap::new();
        let mut box_columns = Vec::<BoxColumn>::new();
        let mut box_indices = BTreeMap::<BoxKey, usize>::new();
        let mut groups = Vec::new();
        let mut rows = Vec::new();
        let one = UnitScale::one();
        let ctx = Ctx::new(p, &program.artifacts);
        let ev = Ev::root(&ctx, None, &one);
        for (run, bridge) in runs.iter().zip(bridges) {
            let start = rows.len();
            for &i in &run.selected {
                let role = run.rows[i].role.as_deref();
                let arm = pick_arm(bridge, role).ok_or_else(|| {
                    blocked(
                        RefusalReason::MissingBridge,
                        format!(
                            "bridge `{}` has no arm for role `{}`",
                            bridge.name,
                            role.unwrap_or("?")
                        ),
                    )
                })?;
                rows.push(Prediction {
                    run,
                    row: i,
                    bridge,
                    arm,
                });
            }
            groups.push(start..rows.len());
            if run.selected.is_empty() {
                continue;
            }
            if let Noise::Sigma(sigmas) = &run.noise
                && run.selected.iter().any(|&i| sigmas[i].lo().is_negative())
            {
                return Err(covariance_refusal());
            }
            let block = covariance_block(&run.noise, &run.selected, &q_one())?
                .ok_or_else(|| incompatible(format!("`{}` has no Gaussian noise", run.name)))?;
            gate_primitive_spd(run)?;
            for (i, row) in block.into_iter().enumerate() {
                for (j, value) in row.into_iter().enumerate() {
                    covariance[start + i][start + j] = value;
                }
            }
            for (key, weights) in &run.shared {
                let col = shared
                    .entry(key.clone())
                    .or_insert_with(|| vec![q_zero(); total]);
                for (i, &row) in run.selected.iter().enumerate() {
                    col[start + i] += &weights[row];
                }
            }

            for term in &run.boxes {
                let (key, bound) = bounded_declaration(p, &term.label).ok_or_else(|| {
                    incompatible(format!(
                        "cannot identify the declaration of `{}`",
                        term.label
                    ))
                })?;
                let at = match box_indices.entry(key) {
                    std::collections::btree_map::Entry::Occupied(entry) => *entry.get(),
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        let strict = matches!(&bound.kind, ExprKind::Chain { links, .. }
                            if matches!(links.as_slice(), [(CmpOp::Lt, _)]));
                        let coordinate = UnitScale {
                            exact: q_one(),
                            pc_pow: run.scale.pc_pow,
                        };
                        let bound = bounded_limit(bound)?.map(|e| {
                            ev.real(e, &Env::new())?.unscale_unit(&coordinate).as_ref().and_then(Real::exact).cloned()
                                .filter(|q| !q.is_negative() && !(strict && q.is_zero()))
                                .ok_or_else(|| incompatible(format!(
                                    "`{}` requires an exact nonnegative half-width and a nonempty domain",
                                    term.label
                                )))
                        }).transpose()?;
                        let at = box_columns.len();
                        box_columns.push(BoxColumn {
                            label: term.label.clone(),
                            bound,
                            strict,
                            weights: vec![q_zero(); total],
                            pc_pow: run.scale.pc_pow,
                        });
                        *entry.insert(at)
                    }
                };
                // A shared coordinate is in SI, parsec powers exact, even when the receiving rows use
                // different units.
                if box_columns[at].pc_pow != run.scale.pc_pow {
                    return Err(incompatible(format!(
                        "`{}` pools rows whose units differ by a transcendental parsec factor",
                        term.label
                    )));
                }
                for (i, &row) in run.selected.iter().enumerate() {
                    box_columns[at].weights[start + i] += &term.weights[row] / &run.scale.exact;
                }
            }
        }
        for column in shared.values() {
            for (i, row) in covariance.iter_mut().enumerate() {
                for (value, w) in row.iter_mut().zip(column) {
                    *value += &column[i] * w;
                }
            }
        }
        ldlt_factor(&covariance).ok_or_else(covariance_refusal)?;
        box_columns.retain(|col| {
            !col.bound.as_ref().is_some_and(Zero::is_zero)
                && col.weights.iter().any(|w| !w.is_zero())
        });
        Ok(Self {
            program,
            parameters,
            groups,
            rows,
            covariance,
            boxes: box_columns,
        })
    }

    fn predict(&self, rows: &[usize], values: &[Interval]) -> Result<Vec<Real>, String> {
        let ctx = Ctx::new(&self.program.resolved, &self.program.artifacts);
        let globals = self
            .parameters
            .fixed
            .iter()
            .map(|(k, v)| (k.clone(), V::new(v.clone())))
            .chain(self.parameters.names.iter().cloned().zip(
                values.iter().zip(&self.parameters.pc).map(|(v, &pc)| {
                    let unit = Real::unit(&UnitScale {
                        exact: q_one(),
                        pc_pow: pc,
                    });
                    V::new(Real::from_interval(v.clone()).mul(&unit))
                }),
            ))
            .collect();
        rows.iter()
            .map(|&i| self.rows[i].evaluate::<V>(&ctx, &globals).map(|v| v.x))
            .collect()
    }

    fn affine(&self, rows: &[usize]) -> Option<(Vec<Real>, Vec<Vec<Q>>)> {
        let ctx = Ctx::new(&self.program.resolved, &self.program.artifacts);
        let mut globals = Env::new();
        for (name, value) in &self.parameters.fixed {
            if let Some(value) = MPoly::lift(value) {
                globals.insert(name.clone(), value);
            }
        }
        let dims = self.parameters.names.len();
        for (id, (name, &pc)) in self
            .parameters
            .names
            .iter()
            .zip(&self.parameters.pc)
            .enumerate()
        {
            let id = u64::try_from(id).ok()?;
            globals.insert(name.clone(), MPoly::var_pc(id, pc));
        }
        ctx.fresh.set(dims as u64);
        let mut residual = Vec::new();
        let mut columns = vec![Vec::new(); dims];
        for &i in rows {
            let row = &self.rows[i];
            let mut base = row.run.vals[row.row].clone();
            let MPoly(poly, pc) = row.evaluate(&ctx, &globals).ok()?;
            if pc != 0 && !poly.is_empty() {
                return None;
            }
            let mut coeffs = vec![q_zero(); dims];
            for (monomial, coeff) in poly {
                match monomial.as_slice() {
                    [] => base = base.sub(&Real::Exact(coeff)),
                    [(id, 1)] => *coeffs.get_mut(*id as usize)? = -coeff,
                    _ => return None,
                }
            }
            residual.push(base);
            for (col, coeff) in columns.iter_mut().zip(coeffs) {
                col.push(coeff);
            }
        }
        Some((residual, columns))
    }
}

// Bridges need typed free parameters inside definitions as well as lexical arguments.
struct GraphEval<'a, T> {
    ev: Ev<'a>,
    globals: &'a Env<T>,
}

impl<'a, T: Field> GraphEval<'a, T> {
    fn eval(&self, expr: &Expr, env: &Env<T>) -> Result<T, String> {
        let ctx = self.ev.cx;
        let steps = ctx.steps.get() + 1;
        let nesting = ctx.nesting.get();
        if steps > MAX_EVAL_STEPS || nesting >= MAX_EVAL_NESTING {
            return Err("bridge expression exceeded its evaluation work limit".into());
        }
        ctx.steps.set(steps);
        ctx.nesting.set(nesting + 1);
        let result = self.node(expr, env);
        ctx.nesting.set(nesting);
        result
    }

    fn node(&self, expr: &Expr, env: &Env<T>) -> Result<T, String> {
        match &expr.kind {
            ExprKind::Name(path) => {
                if let [id] = path.segments.as_slice() {
                    if let Some(value) = env.get(&id.text) {
                        return Ok(value.clone());
                    }
                    if self.ev.theory.is_some_and(|theory| {
                        theory.params.iter().any(|param| param.name.text == id.text)
                    }) {
                        return self
                            .globals
                            .get(&id.text)
                            .cloned()
                            .ok_or_else(|| format!("parameter `{}` has no value", id.text));
                    }
                }
                self.call(path, &[], env, false)
            }
            ExprKind::Call { callee, args } => self.call(callee, args, env, true),
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => self.eval(operand, env)?.neg().ok_or_else(super::domain),
            ExprKind::Binary { op, lhs, rhs } => {
                let a = self.eval(lhs, env)?;
                let b = self.eval(rhs, env)?;
                match op {
                    BinOp::Add => a.add(&b),
                    BinOp::Sub => a.sub(&b),
                    BinOp::Mul => a.mul(&b),
                    BinOp::Div => a.div(&b),
                    BinOp::Pow => power(&a, &b),
                    _ => None,
                }
                .ok_or_else(super::domain)
            }
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } if op.dotted() == "integral" => self.integral(&var.text, over, body, env),
            _ => self.ev.eval(expr, env),
        }
    }

    fn body(
        &self,
        body: &Expr,
        theory: Option<&'a ResolvedTheory>,
        bridge: Option<&'a ResolvedBridge>,
        args: &Env<T>,
    ) -> Result<T, String> {
        Self {
            ev: Ev {
                theory,
                bridge,
                depth: self.ev.deeper()?,
                ..self.ev
            },
            globals: self.globals,
        }
        .eval(body, args)
    }

    fn call(&self, path: &Path, args: &[Arg], env: &Env<T>, explicit: bool) -> Result<T, String> {
        let ev = &self.ev;
        let p = ev.cx.p;
        if let [name] = path.segments.as_slice() {
            let name = &name.text;
            let arm = ev.bridge.and_then(|b| {
                b.arms
                    .iter()
                    .find(|a| a.label.text == *name)
                    .map(|a| (b, a))
            });
            let theory_def = ev.theory.and_then(|t| t.defs.get(name));
            if let Some((bridge, arm)) = arm
                && (explicit || theory_def.is_none())
            {
                let bound = if explicit {
                    self.arguments(arm.binders.iter().map(|b| b.text.as_str()), args, env)?
                } else {
                    Env::new()
                };
                return self.body(&arm.body, ev.theory, Some(bridge), &bound);
            }
            let definition = theory_def
                .map(|d| (d, ev.theory))
                .or_else(|| p.defs.get(name).map(|d| (&d.def, None)));
            if let Some((def, theory)) = definition {
                let bound =
                    self.arguments(def.params.iter().map(|p| p.name.text.as_str()), args, env)?;
                return self.body(&def.body, theory, None, &bound);
            }
            if explicit {
                let values = args
                    .iter()
                    .map(|a| self.eval(&a.value, env))
                    .collect::<Result<_, _>>()?;
                return ev.builtin(name, values);
            }
            if let Some(c) = p.conventions.get(name) {
                return self.body(&c.value, None, None, &Env::new());
            }
        } else if let [theory, name] = path.segments.as_slice()
            && let Some(theory) = p.theories.get(&theory.text)
            && let Some(def) = theory.defs.get(&name.text)
        {
            let bound =
                self.arguments(def.params.iter().map(|p| p.name.text.as_str()), args, env)?;
            return self.body(&def.body, Some(theory), None, &bound);
        }
        ev.name(path, env)
    }

    fn arguments<'b>(
        &self,
        names: impl Iterator<Item = &'b str>,
        args: &[Arg],
        env: &Env<T>,
    ) -> Result<Env<T>, String> {
        let mut unused: Vec<_> = names.collect();
        if unused.len() != args.len() {
            return Err("argument count does not match the parameters".into());
        }
        let mut bound = Env::new();
        for arg in args {
            let i = match &arg.name {
                Some(name) => unused
                    .iter()
                    .position(|&n| n == name.text)
                    .ok_or_else(|| format!("unknown or repeated argument `{}`", name.text))?,
                None => 0,
            };
            bound.insert(unused.remove(i).to_owned(), self.eval(&arg.value, env)?);
        }
        Ok(bound)
    }

    fn integral(&self, var: &str, over: &Expr, body: &Expr, env: &Env<T>) -> Result<T, String> {
        let ExprKind::Call { callee, args } = &over.kind else {
            return Err("integrals run over `range(a, b)`".into());
        };
        let [lo, hi] = args.as_slice() else {
            return Err("integrals run over `range(a, b)`".into());
        };
        if callee.dotted() != "range" {
            return Err("integrals run over `range(a, b)`".into());
        }
        let a = self.eval(&lo.value, env)?;
        let b = self.eval(&hi.value, env)?;
        let span = b.sub(&a).ok_or_else(super::domain)?;
        if let Some(exact) = self.polynomial_integral(var, body, env, &a, &span) {
            return Ok(exact);
        }
        let a = a.constant().ok_or_else(super::domain)?;
        let span = span.constant().ok_or_else(super::domain)?;
        if span.iv().is_zero() {
            return T::lift(&span).ok_or_else(super::domain);
        }
        let globals = map_env(self.globals, T::constant).ok_or_else(super::domain)?;
        let locals = map_env(env, T::constant).ok_or_else(super::domain)?;
        let value = self.quadrature(var, body, &globals, &locals, &a, &span)?;
        T::lift(&value).ok_or_else(super::domain)
    }

    fn polynomial_integral(
        &self,
        var: &str,
        body: &Expr,
        env: &Env<T>,
        a: &T,
        span: &T,
    ) -> Option<T> {
        let id = self.ev.cx.fresh_var();
        let a = a.as_mpoly()?;
        let span = span.as_mpoly()?;
        let globals = map_env(self.globals, T::as_mpoly)?;
        let mut locals = map_env(env, T::as_mpoly)?;
        locals.insert(var.to_owned(), a.add(&span.mul(&MPoly::var(id))?)?);
        let eval = GraphEval {
            ev: self.ev,
            globals: &globals,
        };
        let integrand = eval.eval(body, &locals).ok()?;
        T::from_mpoly(integrand.mul(&span)?.integrate(id, &q_zero(), &q_one())?)
    }

    fn quadrature(
        &self,
        var: &str,
        body: &Expr,
        globals: &Env<Real>,
        locals: &Env<Real>,
        a: &Real,
        span: &Real,
    ) -> Result<Real, String> {
        let over = |t: Interval| {
            let globals = map_env(globals, V::lift)?;
            let mut env = map_env(locals, V::lift)?;
            let x = a.add(&span.mul(&Real::from_interval(t)));
            env.insert(var.to_owned(), V::new(x));
            GraphEval {
                ev: self.ev,
                globals: &globals,
            }
            .eval(body, &env)
            .ok()
            .map(|v| v.x.iv())
        };
        let globals = map_env(globals, BJet::lift).ok_or_else(super::domain)?;
        let locals = map_env(locals, BJet::lift).ok_or_else(super::domain)?;
        let jets = GraphEval {
            ev: self.ev,
            globals: &globals,
        };
        let a_jet = Jet6::constant(a.iv());
        let span_jet = Jet6::constant(span.iv());
        let jet = |t: Interval| {
            let mut env = locals.clone();
            env.insert(
                var.to_owned(),
                Box::new(a_jet.add(&span_jet.mul(&Jet6::var(t)))),
            );
            jets.eval(body, &env).ok()
        };
        let mut sum = Interval::from_int(0);
        let step = q_rat(1, 8);
        for i in 0..8 {
            let lo = q_int(i) * &step;
            let hi = &lo + &step;
            let panel = Interval::new(lo, hi);
            let enclosure = taylor_panel(&panel, &jet)
                .or_else(|| over(panel).map(|iv| iv.mul(&Interval::point(step.clone()))))
                .ok_or_else(super::domain)?;
            sum = super::iv_add(&sum, &enclosure);
        }
        Ok(Real::from_interval(sum).mul(span))
    }
}

fn taylor_panel(panel: &Interval, jet: &impl Fn(Interval) -> Option<BJet>) -> Option<Interval> {
    let h = panel.width();
    let center = jet(Interval::point(midpoint(panel)))?;
    let derivative = jet(panel.clone())?;
    // Integrate the even Taylor terms at the midpoint and bound the sixth-order remainder
    // with the derivative enclosure on the entire panel. Jet coefficients already divide by k!.
    let term = |coeff: &Interval, exponent, denominator| {
        let weight = h.pow(exponent) / q_int(denominator);
        super::iv_mul(coeff, &Interval::point(weight))
    };
    let remainder = term(&derivative.c[6], 7, 448);
    Some(
        [
            term(&center.c[0], 1, 1),
            term(&center.c[2], 3, 12),
            term(&center.c[4], 5, 80),
            remainder,
        ]
        .into_iter()
        .reduce(|a, b| super::iv_add(&a, &b))
        .expect("Taylor terms"),
    )
}

fn map_env<T, U>(env: &Env<T>, f: impl Fn(&T) -> Option<U>) -> Option<Env<U>> {
    env.iter().map(|(k, v)| Some((k.clone(), f(v)?))).collect()
}

fn power<T: Field>(base: &T, exponent: &T) -> Option<T> {
    if let Some(c) = exponent.constant()
        && let Some(q) = c.exact()
    {
        let num = q
            .numer()
            .to_i64()
            .filter(|n| n.unsigned_abs() <= u64::from(MAX_EXPONENT))?;
        let den = q
            .denom()
            .to_i64()
            .filter(|d| *d <= i64::from(MAX_EXPONENT))?;
        return if den == 1 {
            base.pow_int(i32::try_from(num).ok()?)
        } else {
            base.pow_rat(num, den)
        };
    }
    base.ln()?.mul(exponent)?.exp()
}

fn midpoint(iv: &Interval) -> Q {
    (&iv.lo + &iv.hi) / q_int(2)
}

fn residual_centers(residual: &[Real]) -> Vec<Q> {
    residual
        .iter()
        .map(|r| match r {
            Real::Exact(q) => q.clone(),
            other => midpoint(&other.iv()),
        })
        .collect()
}

struct Minimum {
    point: Vec<Q>,
    lo: Q,
    hi: Q,
}

fn projected_step(value: Q, bounds: &Interval) -> Q {
    if value <= bounds.lo {
        return bounds.lo.clone();
    }
    if value >= bounds.hi {
        return bounds.hi.clone();
    }
    if value.numer().bits() + value.denom().bits() <= 192 {
        return value;
    }
    let width = bounds.width();
    let grid = BigInt::one() << 64u32;
    let bucket = (((value - &bounds.lo) / &width) * &grid)
        .round()
        .to_integer();
    &bounds.lo + width * Q::new(bucket, grid)
}

fn minimize(
    factor: &Ldlt,
    base: &[Q],
    columns: &[Vec<Q>],
    outer: &[Interval],
    inner: &[Interval],
    budget: Option<&Budget>,
) -> Minimum {
    let forward = |r: &[Q]| {
        factor
            .forward(&r.iter().cloned().map(Real::Exact).collect::<Vec<_>>())
            .into_iter()
            .map(|v| match v {
                Real::Exact(q) => q,
                _ => unreachable!("the factor and residual are exact"),
            })
            .collect::<Vec<_>>()
    };
    let mut residual = forward(base);
    let cols: Vec<_> = columns.iter().map(|c| forward(c)).collect();
    let weighted = |r: &[Q]| {
        r.iter()
            .zip(&factor.d)
            .map(|(v, d)| v / d)
            .collect::<Vec<_>>()
    };
    let dual_cols: Vec<_> = cols.iter().map(|c| weighted(c)).collect();
    let curvature: Vec<_> = cols
        .iter()
        .zip(&dual_cols)
        .map(|(c, d)| dot(c, d))
        .collect();
    let mut point: Vec<_> = inner.iter().map(midpoint).collect();
    let update = |residual: &mut [Q], col: &[Q], step: &Q| {
        if !step.is_zero() {
            for (r, v) in residual.iter_mut().zip(col).filter(|(_, v)| !v.is_zero()) {
                *r += step * v;
            }
        }
    };
    for (c, z) in cols.iter().zip(&point) {
        update(&mut residual, c, z);
    }
    let mut changed = true;
    for sweep in 0..=MAX_SWEEPS {
        let hi = dot(&residual, &weighted(&residual));
        // Convexity makes the tangent a global minorant. Its minimum over the box is separable.
        let lo = outer
            .iter()
            .zip(&point)
            .zip(&dual_cols)
            .fold(hi.clone(), |total, ((bound, z), col)| {
                let slope = q_int(2) * dot(col, &residual);
                let end = if slope.is_negative() {
                    &bound.hi
                } else {
                    &bound.lo
                };
                total + slope * (end - z)
            })
            .max(q_zero());
        if sweep == MAX_SWEEPS
            || !changed
            || lo == hi
            || budget.is_some_and(|b| b.accepts(&hi) || b.rejects(&lo))
        {
            return Minimum { point, lo, hi };
        }
        changed = false;
        for j in 0..point.len() {
            if curvature[j].is_zero() || inner[j].is_point() {
                continue;
            }
            let next = projected_step(
                &point[j] - dot(&dual_cols[j], &residual) / &curvature[j],
                &inner[j],
            );
            let step = &next - &point[j];
            changed |= !step.is_zero();
            update(&mut residual, &cols[j], &step);
            point[j] = next;
        }
    }
    unreachable!()
}

struct Systematics<'a> {
    /// Residual responses `-W` to each bounded shift: the forward model is `x = mu + W delta`.
    columns: Vec<Vec<Q>>,
    outer: Vec<Interval>,
    inner: Vec<Interval>,
    labels: Vec<&'a str>,
    /// Responses to unbounded shifts, profiled out exactly rather than enumerated.
    free: Vec<Vec<Q>>,
}

impl<'a> Systematics<'a> {
    fn restricted(boxes: &'a [BoxColumn], rows: &[usize], include: bool) -> Self {
        let mut out = Self {
            columns: Vec::new(),
            outer: Vec::new(),
            inner: Vec::new(),
            labels: Vec::new(),
            free: Vec::new(),
        };
        if include {
            for col in boxes {
                let weights: Vec<_> = rows.iter().map(|&i| col.weights[i].clone()).collect();
                if weights.iter().all(Zero::is_zero) {
                    continue;
                }
                let Some(b) = col.bound.as_ref() else {
                    out.free.push(weights);
                    continue;
                };
                out.columns.push(weights.iter().map(|w| -w).collect());
                out.outer.push(Interval::new(-b, b.clone()));
                // A rational inset provides witnesses for strict systematic bounds.
                let inner = if col.strict {
                    b - b / (BigInt::one() << 64)
                } else {
                    b.clone()
                };
                out.inner.push(Interval::new(-&inner, inner));
                out.labels.push(&col.label);
            }
        }
        out
    }
}

#[derive(Clone)]
struct Fit {
    parameters: Vec<Q>,
    systematics: Vec<Q>,
    chi2: Real,
}

#[derive(Clone)]
enum Decision {
    Feasible(Fit),
    Infeasible(Q),
    Inconclusive,
}

struct Subset<'a> {
    joint: &'a Joint<'a>,
    budget: &'a Budget,
    rows: Vec<usize>,
    /// Factor of `T V T^T`, or of `V` when nothing is profiled out.
    factor: Ldlt,
    /// Rows `T` spanning the complement of the unbounded responses: profiling an unbounded shift `u`
    /// out of `(r - U u)^T V^-1 (r - U u)` leaves exactly `(T r)^T (T V T^T)^-1 (T r)`.
    projection: Option<Vec<Vec<Q>>>,
    systematics: Systematics<'a>,
}

impl<'a> Subset<'a> {
    fn project(&self, v: &[Q]) -> Vec<Q> {
        match &self.projection {
            None => v.to_vec(),
            Some(t) => t.iter().map(|row| dot(row, v)).collect(),
        }
    }

    fn project_real(&self, v: &[Real]) -> Vec<Real> {
        match &self.projection {
            None => v.to_vec(),
            Some(t) => t
                .iter()
                .map(|row| {
                    row.iter()
                        .zip(v)
                        .filter(|(w, _)| !w.is_zero())
                        .fold(Real::int(0), |acc, (w, x)| acc.add(&x.scale(w)))
                })
                .collect(),
        }
    }

    fn minimize(
        &self,
        base: &[Q],
        columns: &[Vec<Q>],
        outer: &[Interval],
        inner: &[Interval],
        budget: Option<&Budget>,
    ) -> Minimum {
        let columns: Vec<_> = columns.iter().map(|c| self.project(c)).collect();
        minimize(
            &self.factor,
            &self.project(base),
            &columns,
            outer,
            inner,
            budget,
        )
    }

    fn residual(&self, at: &[Interval]) -> Result<Vec<Real>, String> {
        let preds = self.joint.predict(&self.rows, at)?;
        Ok(self
            .rows
            .iter()
            .zip(preds)
            .map(|(&i, prediction)| {
                let row = &self.joint.rows[i];
                row.run.vals[row.row].sub(&prediction)
            })
            .collect())
    }

    fn solve_affine(&self, residual: Vec<Real>, mut cols: Vec<Vec<Q>>) -> Decision {
        cols.extend_from_slice(&self.systematics.columns);
        let p = &self.joint.parameters;
        let n = p.names.len();
        let outer = [p.outer.as_slice(), &self.systematics.outer].concat();
        let inner = [p.inner.as_slice(), &self.systematics.inner].concat();
        let exact = residual.iter().all(|r| r.exact().is_some());
        let centers = residual_centers(&residual);
        let min = self.minimize(
            &centers,
            &cols,
            &outer,
            &inner,
            exact.then_some(self.budget),
        );
        let chi2 = if exact {
            Real::Exact(min.hi)
        } else {
            self.chi2_at(&residual, &cols, &min.point)
        };
        if self.budget.accepts(&chi2.hi()) {
            let mut parameters = min.point;
            let systematics = parameters.split_off(n);
            return Decision::Feasible(Fit {
                parameters,
                systematics,
                chi2,
            });
        }
        let lower = if exact {
            min.lo
        } else {
            self.relaxed_lower(&residual, cols, outer)
        };
        if self.budget.rejects(&lower) {
            Decision::Infeasible(lower)
        } else {
            Decision::Inconclusive
        }
    }

    fn chi2_at(&self, residual: &[Real], cols: &[Vec<Q>], point: &[Q]) -> Real {
        let mut shifted = residual.to_vec();
        for (col, offset) in cols.iter().zip(point) {
            for (r, w) in shifted.iter_mut().zip(col).filter(|(_, w)| !w.is_zero()) {
                *r = r.add(&Real::Exact(w * offset));
            }
        }
        self.factor.quad(&self.project_real(&shifted))
    }

    fn witness_at(&self, parameters: Vec<Q>) -> Option<Fit> {
        let values: Vec<_> = parameters.iter().cloned().map(Interval::point).collect();
        let residual = self.residual(&values).ok()?;
        let sys = &self.systematics;
        let systematics = if sys.columns.is_empty() {
            Vec::new()
        } else {
            self.minimize(
                &residual_centers(&residual),
                &sys.columns,
                &sys.outer,
                &sys.inner,
                None,
            )
            .point
        };
        let chi2 = self.chi2_at(&residual, &sys.columns, &systematics);
        self.budget.accepts(&chi2.hi()).then_some(Fit {
            parameters,
            systematics,
            chi2,
        })
    }

    fn lower_bound(&self, at: &[Interval]) -> Q {
        self.residual(at).map_or_else(
            |_| q_zero(),
            |residual| {
                self.relaxed_lower(
                    &residual,
                    self.systematics.columns.clone(),
                    self.systematics.outer.clone(),
                )
            },
        )
    }

    fn relaxed_lower(
        &self,
        residual: &[Real],
        mut cols: Vec<Vec<Q>>,
        mut bounds: Vec<Interval>,
    ) -> Q {
        let centers = residual_centers(residual);
        for (i, (real, center)) in residual.iter().zip(&centers).enumerate() {
            let iv = real.iv();
            if !iv.is_point() {
                let mut unit = vec![q_zero(); residual.len()];
                unit[i] = q_one();
                cols.push(unit);
                bounds.push(Interval::new(&iv.lo - center, &iv.hi - center));
            }
        }
        // Independent residual intervals are a relaxation. Shared box coordinates stay coupled.
        self.minimize(&centers, &cols, &bounds, &bounds, Some(self.budget))
            .lo
    }

    fn solve_nonlinear(&self, max_nodes: usize) -> Decision {
        let params = &self.joint.parameters;
        let widths: Vec<_> = params.outer.iter().map(Interval::width).collect();
        if let Some(fit) = self.witness_at(params.inner.iter().map(midpoint).collect()) {
            return Decision::Feasible(fit);
        }
        let first_lower = self.lower_bound(&params.outer);
        let mut queue = BTreeMap::from([((first_lower, 0), params.outer.clone())]);
        let mut next_id = 1;
        let mut pruned = None::<Q>;
        while let Some(((lower, id), at)) = queue.pop_first() {
            if self.budget.rejects(&lower) {
                pruned =
                    Some(pruned.map_or_else(|| lower.clone(), |prior| prior.min(lower.clone())));
                continue;
            }
            let witness_point = at
                .iter()
                .zip(&params.inner)
                .map(|(a, b)| {
                    let lo = a.lo.clone().max(b.lo.clone());
                    let hi = a.hi.clone().min(b.hi.clone());
                    (lo <= hi).then(|| (lo + hi) / q_int(2))
                })
                .collect::<Option<Vec<Q>>>();
            if id != 0
                && let Some(point) = witness_point
                && let Some(fit) = self.witness_at(point)
            {
                return Decision::Feasible(fit);
            }
            let Some((split, _)) = at
                .iter()
                .zip(&widths)
                .enumerate()
                .filter(|(_, (axis, _))| !axis.is_point())
                .map(|(i, (axis, initial))| (i, axis.width() / initial))
                .max_by(|(i, a), (j, b)| a.cmp(b).then_with(|| j.cmp(i)))
            else {
                return Decision::Inconclusive;
            };
            if next_id + 2 > max_nodes {
                return Decision::Inconclusive;
            }
            let mid = midpoint(&at[split]);
            let mut right = at.clone();
            let mut left = at;
            left[split].hi = mid.clone();
            right[split].lo = mid;
            for child in [left, right] {
                let bound = self.lower_bound(&child).max(lower.clone());
                queue.insert((bound, next_id), child);
                next_id += 1;
            }
        }
        pruned.map_or(Decision::Inconclusive, Decision::Infeasible)
    }
}

impl Joint<'_> {
    fn solve(&self, groups: &[usize], budget: &Budget, include_systematics: bool) -> Decision {
        let rows: Vec<_> = groups
            .iter()
            .flat_map(|&i| self.groups[i].clone())
            .collect();
        let systematics = Systematics::restricted(&self.boxes, &rows, include_systematics);
        let projection =
            (!systematics.free.is_empty()).then(|| left_null_basis(&systematics.free, rows.len()));
        if rows.is_empty() || projection.as_ref().is_some_and(Vec::is_empty) {
            return if budget.accepts(&q_zero()) {
                Decision::Feasible(Fit {
                    parameters: self.parameters.inner.iter().map(midpoint).collect(),
                    systematics: Vec::new(),
                    chi2: Real::int(0),
                })
            } else if budget.rejects(&q_zero()) {
                Decision::Infeasible(q_zero())
            } else {
                Decision::Inconclusive
            };
        }
        // Gaussian marginalization selects a principal covariance submatrix before factoring.
        let cov: Vec<Vec<_>> = rows
            .iter()
            .map(|&i| {
                rows.iter()
                    .map(|&j| self.covariance[i][j].clone())
                    .collect()
            })
            .collect();
        let cov = match &projection {
            None => cov,
            Some(t) => congruence(t, &cov),
        };
        let (l, d) = ldlt_factor(&cov)
            .expect("a full-row-rank congruence of a principal submatrix of an SPD matrix is SPD");
        let subset = Subset {
            joint: self,
            budget,
            rows,
            factor: Ldlt { l, d },
            projection,
            systematics,
        };
        match self.affine(&subset.rows) {
            Some((base, columns)) => subset.solve_affine(base, columns),
            None => subset.solve_nonlinear(MAX_BB_NODES),
        }
    }
}

fn conflict_core(kernel: &mut Kernel<'_>, joint: &Joint<'_>, budget: &Budget, lower: Q) -> Outcome {
    fn without(core: &[usize], i: usize) -> Vec<usize> {
        core.iter().copied().filter(|&k| k != i).collect()
    }

    let mut core: Vec<_> = (0..joint.groups.len()).collect();
    let mut core_lower = lower.clone();
    let mut cache = BTreeMap::new();
    for i in 0..joint.groups.len() {
        if core.len() <= 1 {
            break;
        }
        let trial = without(&core, i);
        let decision = joint.solve(&trial, budget, true);
        if let Decision::Infeasible(lb) = &decision {
            core = trial.clone();
            core_lower = lb.clone();
        }
        cache.insert(trial, decision);
    }
    let mut minimal = true;
    for &i in &core {
        let trial = without(&core, i);
        minimal &= matches!(
            cache
                .entry(trial.clone())
                .or_insert_with(|| joint.solve(&trial, budget, true)),
            Decision::Feasible(_)
        );
    }
    let mut reduced = kernel.cmp.clone();
    reduced.observed = core
        .iter()
        .map(|&i| kernel.cmp.observed[i].clone())
        .collect();
    let names = reduced
        .observed
        .iter()
        .map(Path::dotted)
        .collect::<Vec<_>>()
        .join(",");
    let ledger = collect_compare_ledger(kernel.p, &reduced);
    kernel.measures.extend([
        ("chi2_min.lo".to_owned(), q_canonical(&lower)),
        ("core.chi2_min.lo".to_owned(), q_canonical(&core_lower)),
        ("conflict_core".to_owned(), names.clone()),
        ("conflict_core.size".to_owned(), core.len().to_string()),
        (
            "conflict_core.minimal".to_owned(),
            if minimal { "proved" } else { "unproved" }.into(),
        ),
        (
            "conflict_core.assumptions".to_owned(),
            ledger
                .assumptions
                .keys()
                .cloned()
                .collect::<Vec<_>>()
                .join(","),
        ),
    ]);
    Outcome::Conflict {
        kind: ConflictKind::CertifiedEnclosure,
        method: EvidenceMethod::StatisticalComparison,
        witness: format!(
            "core [{names}] has chi2 >= {} outside the declared budget",
            q_canonical(&core_lower)
        ),
    }
}

fn add_witness(
    kernel: &mut Kernel<'_>,
    params: &Parameters,
    systematics: &[(&str, i32)],
    fit: &Fit,
) {
    let display = |value: &Real| match value {
        Real::Exact(q) => q_canonical(q),
        other => {
            let iv = other.iv();
            format!("[{}, {}]", q_canonical(&iv.lo), q_canonical(&iv.hi))
        }
    };
    for ((name, value), &pc) in params.names.iter().zip(&fit.parameters).zip(&params.pc) {
        kernel.measures.insert(
            format!("witness.{name}"),
            display(&Real::tracked(value.clone(), pc)),
        );
    }
    for (name, value) in &params.fixed {
        kernel
            .measures
            .insert(format!("witness.{name}"), display(value));
    }
    for ((name, pc), value) in systematics.iter().zip(&fit.systematics) {
        kernel.measures.insert(
            format!("witness.systematic.{name}"),
            display(&Real::tracked(value.clone(), *pc)),
        );
    }
}

fn unresolved() -> Outcome {
    Outcome::Unresolved {
        reason: UnresolvedReason::OptimizerInconclusive,
        detail: "certified bounds and feasible witnesses did not decide the fixed chi2 budget within the search limits".into(),
    }
}

fn evaluate(kernel: &mut Kernel<'_>) -> Run<Outcome> {
    let observed = kernel
        .cmp
        .observed
        .iter()
        .map(|path| {
            let name = path.dotted();
            kernel.p.observables.get(&name).ok_or_else(|| {
                blocked(
                    RefusalReason::MissingBridge,
                    format!("`{name}` is not an observable"),
                )
            })
        })
        .collect::<Run<Vec<_>>>()?;
    let mut seen = BTreeSet::new();
    if observed
        .iter()
        .any(|o| !seen.insert(symbol(kernel.p, &o.name)))
    {
        return Err(blocked(
            RefusalReason::UnknownDatasetDependence,
            "an observable occurs more than once in the joint comparison",
        ));
    }
    let one = UnitScale::one();
    let ctx = Ctx::new(kernel.p, &kernel.prog.artifacts);
    let ev = Ev::root(&ctx, None, &one);
    let budget = Budget::read(kernel, &ev)?;
    let parameters = Parameters::read(kernel.cmp, &ev)?;
    let bridges = resolve_bridges(kernel.p, kernel.cmp, &observed)?;
    kernel.gate_assets(&observed)?;
    if let Some(detail) = super::detect_circular_calibration(kernel.prog, kernel.cmp) {
        return Err(blocked(RefusalReason::CircularCalibration, detail));
    }
    if let Some(detail) = super::detect_aliased_data_leaves(kernel.prog, kernel.cmp) {
        return Err(blocked(RefusalReason::UnknownDatasetDependence, detail));
    }
    kernel.gate_conditioning(&observed)?;
    kernel.bridge_id = Some(
        bridges
            .iter()
            .map(|b| b.name.as_str())
            .collect::<Vec<_>>()
            .join(","),
    );
    let model = Model::Bridges(bridges.clone());
    for obs in &observed {
        kernel.gate_axes(&[*obs], &model)?;
    }
    let runs: Vec<_> = observed
        .iter()
        .map(|obs| kernel.forward(&ctx, obs, true))
        .collect::<Run<_>>()?;
    kernel.gate_selection(&observed, &runs)?;
    let joint = Joint::assemble(kernel.prog, parameters, &runs, &bridges)?;
    for (index, (obs, run)) in observed.iter().zip(&runs).enumerate() {
        if kernel.has_validity_premises(obs) {
            let rows: Vec<_> = joint.groups[index].clone().collect();
            let preds = joint
                .predict(&rows, &joint.parameters.outer)
                .map_err(|err| {
                    Halt::Blocked(
                        RefusalReason::DomainViolation,
                        Some(run.name.clone()),
                        format!(
                            "cannot certify the validity domain of `{}`: {err}",
                            run.name
                        ),
                    )
                })?;
            kernel.gate_validity(&ctx, run, Some(&preds))?;
        }
    }
    if let Some(unbounded) = joint.boxes.iter().find(|col| col.bound.is_none()) {
        let rows: Vec<_> = (0..joint.rows.len()).collect();
        joint
            .predict(&rows, &joint.parameters.outer)
            .map_err(|err| {
                blocked(
                    RefusalReason::DomainViolation,
                    format!("the model is undefined on its parameter box: {err}"),
                )
            })?;
        let groups: Vec<_> = (0..observed.len()).collect();
        if let Decision::Infeasible(lower) = joint.solve(&groups, &budget, true) {
            return Ok(conflict_core(kernel, &joint, &budget, lower));
        }
        return Ok(Outcome::NonIdentifiable {
            method: EvidenceMethod::StatisticalComparison,
            degeneracy_witness: format!(
                "`{}` is unbounded along a nonzero response",
                unbounded.label
            ),
        });
    }
    let groups: Vec<_> = (0..observed.len()).collect();
    match joint.solve(&groups, &budget, false) {
        Decision::Feasible(fit) => {
            add_witness(kernel, &joint.parameters, &[], &fit);
            let (key, value) = match &fit.chi2 {
                Real::Exact(q) => ("chi2", q_canonical(q)),
                other => ("chi2.hi", q_canonical(&other.hi())),
            };
            kernel.measures.insert(key.into(), value.clone());
            let cov = runs
                .iter()
                .filter_map(|r| match &r.noise {
                    Noise::Cov(_, sha) => Some(sha.as_str()),
                    _ => None,
                })
                .collect::<Vec<_>>();
            Ok(Outcome::Compared {
                record: kernel.record(
                    &runs,
                    &model,
                    key,
                    value,
                    "dimensionless",
                    (!cov.is_empty()).then(|| cov.join(";")),
                ),
            })
        }
        Decision::Infeasible(lower) if joint.boxes.is_empty() => {
            Ok(conflict_core(kernel, &joint, &budget, lower))
        }
        Decision::Infeasible(zero_lower) => match joint.solve(&groups, &budget, true) {
            Decision::Feasible(fit) => {
                let sys_meta: Vec<_> = joint
                    .boxes
                    .iter()
                    .map(|col| (col.label.as_str(), col.pc_pow))
                    .collect();
                add_witness(kernel, &joint.parameters, &sys_meta, &fit);
                let hi = q_canonical(&fit.chi2.hi());
                let lo = q_canonical(&zero_lower);
                kernel.measures.insert("chi2_no_sys.lo".into(), lo.clone());
                kernel
                    .measures
                    .insert("chi2_with_sys.hi".into(), hi.clone());
                Ok(Outcome::SystematicsLimited {
                    limited_by: sys_meta
                        .into_iter()
                        .zip(&fit.systematics)
                        .filter(|(_, q)| !q.is_zero())
                        .map(|((label, _), _)| label.to_owned())
                        .collect(),
                    enclosure: format!(
                        "chi2 without systematics >= {lo}, feasible chi2 with systematics <= {hi}"
                    ),
                })
            }
            Decision::Infeasible(lower) => Ok(conflict_core(kernel, &joint, &budget, lower)),
            Decision::Inconclusive => Ok(unresolved()),
        },
        Decision::Inconclusive => Ok(unresolved()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::{MemoryStore, check, check_with_modules};
    use crate::domain::Disposition;
    use crate::syntax::diag::Severity;
    use crate::syntax::span::SourceFile;
    use sha2::{Digest, Sha256};

    const AFFINE: &str = r#"
assumption a.x : CalibrationAndInstrument
assumption a.y : CalibrationAndInstrument
assumption a.sum : StatisticalModel
assumption a.unrelated : CalibrationAndInstrument
assumption t.linearity : MathematicalPremise
assumption stat.judgment : StatisticalModel

measurement obs_x : Scalar[x, Dimensionless]
  value 0
  noise gaussian(sigma := 1) assuming a.x
measurement obs_y : Scalar[y, Dimensionless]
  value 0
  noise gaussian(sigma := 1) assuming a.y
measurement obs_sum : Scalar[sum_role, Dimensionless]
  value 6
  noise gaussian(sigma := 1) assuming a.sum
measurement obs_anchor : Scalar[anchor, Dimensionless]
  value 0
  noise gaussian(sigma := 1) assuming a.unrelated

theory network
  param x : Dimensionless
  param y : Dimensionless
  param scale : Dimensionless
  def linear_sum := scale * (x + y)
  grants t.linearity
bridge predict_x : network -> obs_x
  | x_role => x
bridge predict_y : network -> obs_y
  | y_role => y
bridge predict_sum : network -> obs_sum
  | sum_role => linear_sum
bridge predict_anchor : network -> obs_anchor
  | anchor => 0

compare fit : obs_x, obs_y, obs_sum, obs_anchor ~ network
  at x in [-2, 6], y in [-2, 6], scale := 1
  accept chi2 <= 1
  assuming stat.judgment
  := by consistency_graph
"#;

    const SINGLE: &str = r#"
measurement obs : Scalar[demo, Dimensionless]
  value 3
  noise gaussian(sigma := 1)
theory model
  param theta : Dimensionless
bridge pred : model -> obs
  | demo => theta
compare fit : obs ~ pred
  at theta := 0
  accept chi2 <= 1
  := by consistency_graph
"#;

    const NONLINEAR: &str = r#"
measurement obs_h : Scalar[h, km/s/Mpc]
  value 1 km/s/Mpc
  noise gaussian(sigma := 0.1 km/s/Mpc)
measurement obs_rd : Scalar[rd, Mpc]
  value 1 Mpc
  noise gaussian(sigma := 0.1 Mpc)
measurement obs_product : Scalar[product, km/s]
  value 3 km/s
  noise gaussian(sigma := 0.1 km/s)
measurement obs_anchor : Scalar[anchor, Dimensionless]
  value 0
  noise gaussian(sigma := 1)

def times (x : km/s/Mpc) (y : Mpc) : km/s := x * y
theory network
  param H0 : km/s/Mpc
  param r_d : Mpc
  def model_product := times(H0, r_d)
bridge predict_h : network -> obs_h
  | h => H0
bridge predict_rd : network -> obs_rd
  | rd => r_d
bridge predict_product : network -> obs_product
  | product => model_product
bridge predict_anchor : network -> obs_anchor
  | anchor => 0

compare fit : obs_h, obs_rd, obs_product, obs_anchor ~ network
  at H0 in [0 km/s/Mpc, 4 km/s/Mpc], r_d in [0 Mpc, 4 Mpc]
  accept chi2 <= 1
  := by consistency_graph
"#;

    fn checked_finding(report: crate::check::Report) -> Finding {
        let errors: Vec<_> = report
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        assert!(errors.is_empty(), "{errors:#?}");
        report.findings.get("fit").unwrap().clone()
    }

    fn run(src: &str) -> Finding {
        checked_finding(check(
            &[SourceFile::new("network.plumb", src)],
            &MemoryStore::default(),
        ))
    }

    fn number(finding: &Finding, key: &str) -> Q {
        crate::evaluate::num::q_from_str(&finding.measures[key]).unwrap()
    }

    fn assert_core(finding: &Finding, names: &str, size: usize) {
        assert!(
            matches!(
                finding.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Conflict {
                        kind: ConflictKind::CertifiedEnclosure,
                        method: EvidenceMethod::StatisticalComparison,
                        ..
                    },
                }
            ),
            "{:?}",
            finding.disposition
        );
        assert_eq!(finding.measures["conflict_core"], names);
        assert_eq!(finding.measures["conflict_core.size"], size.to_string());
        assert_eq!(finding.measures["conflict_core.minimal"], "proved");
    }

    #[test]
    fn affine_witness_checks_fixed_and_box_bindings() {
        let finding = run(&AFFINE.replace("value 6", "value 1"));
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        let x = number(&finding, "witness.x");
        let y = number(&finding, "witness.y");
        assert_eq!(number(&finding, "witness.scale"), q_one());
        let r = q_one() - &x - &y;
        let chi2 = &x * &x + &y * &y + &r * &r;
        assert!(chi2 <= q_one());
        assert_eq!(number(&finding, "chi2"), chi2);
    }

    #[test]
    fn affine_indirect_conflict_core_follows_declaration_order_and_carries_assumptions() {
        for (src, expected) in [
            (AFFINE.to_owned(), "obs_x,obs_y,obs_sum"),
            (
                AFFINE
                    .replace("obs_x", "zeta")
                    .replace("obs_y", "alpha")
                    .replace("obs_sum", "mu")
                    .replace("obs_anchor", "beta"),
                "zeta,alpha,mu",
            ),
        ] {
            let finding = run(&src);
            assert_core(&finding, expected, 3);
            for key in ["chi2_min.lo", "core.chi2_min.lo"] {
                let lower = number(&finding, key);
                assert!(q_one() < lower && lower <= q_int(12));
            }
            assert_eq!(
                finding.measures["conflict_core.assumptions"],
                "a.sum,a.x,a.y,stat.judgment,t.linearity"
            );
        }
    }

    #[test]
    fn affine_solver_profiles_fifteen_bounded_directions() {
        let stages = (0..15)
            .map(|i| format!("  bounded b{i} : abs(delta) <= 1 along ones\n"))
            .collect::<String>();
        let src = SINGLE
            .replace("  noise", &format!("{stages}  noise"))
            .replace("chi2 <= 1", "chi2 <= 0");
        let fits = run(&src.replace("value 3", "value 15"));
        let Disposition::Evaluated {
            outcome: Outcome::SystematicsLimited { limited_by, .. },
        } = &fits.disposition
        else {
            panic!("{fits:?}")
        };
        assert_eq!(limited_by.len(), 15);
        assert_eq!(number(&fits, "chi2_no_sys.lo"), q_int(225));
        assert_eq!(number(&fits, "chi2_with_sys.hi"), q_zero());

        let conflicts = run(&src.replace("value 3", "value 16"));
        assert_core(&conflicts, "obs", 1);
        assert_eq!(number(&conflicts, "chi2_min.lo"), q_one());
    }

    #[test]
    fn nonlinear_indirect_conflict_prunes_boxes_and_removes_anchor() {
        let finding = run(NONLINEAR);
        assert_core(&finding, "obs_h,obs_rd,obs_product", 3);
        assert!(number(&finding, "core.chi2_min.lo") > q_one());
    }

    #[test]
    fn bounded_reconciliation_respects_inclusive_and_strict_budgets() {
        let src = SINGLE.replace(
            "  noise",
            "  bounded local : abs(delta) <= 2 along ones\n  noise",
        );
        let fits = run(&src);
        assert_eq!(
            fits.disposition.class_key(),
            "systematics_limited",
            "{fits:?}"
        );
        assert_eq!(number(&fits, "chi2_no_sys.lo"), q_int(9));
        assert_eq!(number(&fits, "chi2_with_sys.hi"), q_one());
        assert_eq!(number(&fits, "witness.systematic.obs.local"), q_int(2));
        let conflicts = run(&src.replace("chi2 <= 1", "chi2 < 1"));
        assert_core(&conflicts, "obs", 1);
        assert_eq!(number(&conflicts, "chi2_min.lo"), q_one());

        let strict = run(&src.replace("delta) <= 2", "delta) < 2"));
        assert!(matches!(
            strict.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::OptimizerInconclusive,
                    ..
                },
            }
        ));
    }

    #[test]
    fn tight_overlap_is_inconclusive() {
        let src = AFFINE
            .replace("  value 6", "  value 1")
            .replace("  | x_role => x", "  | x_role => x - y/2")
            .replace("obs_x, obs_y, obs_sum, obs_anchor ~", "obs_x, obs_sum ~")
            .replace("x in [-2, 6], y in [-2, 6]", "x in [0, 2], y in [-2, 2]")
            .replace("chi2 <= 1", "chi2 <= 0");
        let finding = run(&src);
        assert!(
            matches!(
                finding.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: UnresolvedReason::OptimizerInconclusive,
                        ..
                    },
                }
            ),
            "{finding:?}"
        );
        assert!(!finding.measures.contains_key("conflict_core"));
    }

    #[test]
    fn fixed_budget_refuses_p_values_missing_budgets_and_reverse_boxes() {
        for src in [
            SINGLE.replace("chi2 <= 1", "p_value >= 0.05"),
            SINGLE.replace("  accept chi2 <= 1\n", ""),
            SINGLE.replace("chi2 <= 1", "chi2 <= -1"),
            SINGLE.replace("theta := 0", "theta in [1, 0]"),
        ] {
            let finding = run(&src);
            assert!(
                matches!(
                    finding.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::IncompatibleConditioning,
                        blocked_by: None,
                        ..
                    }
                ),
                "{finding:?}"
            );
        }
    }

    const ALIASES: &str = r#"
import shared_bias (offset as offset_b, offset as offset_a)

measurement first : Scalar[first_role, Dimensionless]
  value 1
  shared offset_a along ones
  noise gaussian(sigma := 1)
measurement second : Scalar[second_role, Dimensionless]
  value -1
  shared offset_b along ones
  noise gaussian(sigma := 1)
theory model
  param x : Dimensionless
bridge first_prediction : model -> first
  | first_role => x
bridge second_prediction : model -> second
  | second_role => x
compare fit : first, second ~ model
  at x := 0
  accept chi2 <= 3/5
  := by consistency_graph
"#;

    fn aliases(src: &str, shared: &str) -> Finding {
        let library = BTreeMap::from([(
            "shared_bias".into(),
            SourceFile::new("shared_bias.plumb", shared),
        )]);
        checked_finding(check_with_modules(
            &[SourceFile::new("network.plumb", src)],
            &library,
            &MemoryStore::default(),
        ))
    }

    #[test]
    fn shared_gaussian_aliases_pool_and_mus_marginalizes_covariance() {
        let source = "nuisance offset : Dimensionless ~ gaussian(sigma := 1)\n";
        let finding = aliases(ALIASES, source);
        // V = [[2, 1], [1, 2]]: the marginal singleton chi2 is 1/2, and its precision slice gives 2/3.
        assert_core(&finding, "first,second", 2);
        assert_eq!(number(&finding, "chi2_min.lo"), q_int(2));
        for name in ["first", "second"] {
            let single = aliases(
                &ALIASES.replace("first, second ~", &format!("{name} ~")),
                source,
            );
            assert_eq!(single.disposition.class_key(), "compared", "{single:?}");
            assert_eq!(number(&single, "chi2"), q_rat(1, 2));
        }
    }

    #[test]
    fn shared_bounded_aliases_keep_the_same_coordinate() {
        let finding = aliases(ALIASES, "bounded offset : abs(delta) <= 1\n");
        assert_core(&finding, "first,second", 2);
        assert_eq!(number(&finding, "chi2_min.lo"), q_int(2));
    }

    #[test]
    fn affine_transforms_propagate_noise_and_bounded_effects_and_masks_drop_rows() {
        let src = SINGLE.replace(
            "  noise gaussian(sigma := 1)",
            r#"  bounded local : abs(delta) <= 2 along ones
  noise gaussian(sigma := 1)
  transform x => 2 * x"#,
        );
        let finding = run(&src);
        assert_eq!(
            finding.disposition.class_key(),
            "systematics_limited",
            "{finding:?}"
        );
        assert_eq!(number(&finding, "chi2_no_sys.lo"), q_int(9));
        assert_eq!(number(&finding, "chi2_with_sys.hi"), q_one());
        let masked =
            run(&AFFINE.replace("  value 6\n", "  value 6\n  select mask covariate 0 > 1\n"));
        assert_eq!(masked.disposition.class_key(), "compared", "{masked:?}");
    }

    #[test]
    fn comparator_gates_guard_model_selection_and_covariance() {
        for (src, reason) in [
            (
                AFFINE.replace("bridge predict_y : network -> obs_y\n  | y_role => y\n", ""),
                RefusalReason::MissingBridge,
            ),
            (
                SINGLE
                    .replace("compare fit : obs ~ pred", "compare fit : obs ~ model")
                    .replace(
                        "compare fit",
                        "bridge duplicate : model -> obs\n  | demo => theta\ncompare fit",
                    ),
                RefusalReason::MissingBridge,
            ),
            (
                SINGLE.replace("sigma := 1", "sigma := 0"),
                RefusalReason::NonPositiveDefiniteCovariance,
            ),
            (
                SINGLE.replace("  noise", "  select truncate observed x < 5\n  noise"),
                RefusalReason::UnconsumedBias,
            ),
            (
                SINGLE
                    .replace(
                        "measurement obs",
                        "assumption o.model : PhysicalOntology\ninference obs",
                    )
                    .replace(
                        "  noise gaussian(sigma := 1)",
                        "  noise gaussian(sigma := 1)\n  conditioned on model requires o.model",
                    ),
                RefusalReason::IncompatibleConditioning,
            ),
        ] {
            let finding = run(&src);
            assert!(
                matches!(finding.disposition, Disposition::Blocked {
                reason: actual, .. } if actual == reason),
                "{finding:?}"
            );
        }
        let free = run(&SINGLE.replace(
            "  noise",
            "  bounded free : abs(delta) <= inf along ones\n  noise",
        ));
        assert_eq!(free.disposition.class_key(), "non_identifiable");
        let inactive = run(&SINGLE.replace(
            "  noise",
            "  bounded free : abs(delta) <= inf along 0\n  noise",
        ));
        assert_core(&inactive, "obs", 1);
    }

    #[test]
    fn bounded_witness_follows_the_forward_model_sign() {
        let src = SINGLE
            .replace("value 3", "value 1")
            .replace("chi2 <= 1", "chi2 <= 1/2")
            .replace(
                "  noise",
                "  bounded local : abs(delta) <= 2 along ones\n  noise",
            );
        let fits = run(&src);
        assert_eq!(
            fits.disposition.class_key(),
            "systematics_limited",
            "{fits:?}"
        );
        let delta = number(&fits, "witness.systematic.obs.local");
        assert_eq!(delta, q_int(1));
        assert_eq!(number(&fits, "chi2_with_sys.hi"), q_zero());
        let replay = run(&SINGLE.replace(
            "value 3",
            &format!("value {}", q_canonical(&(q_one() - &delta))),
        ));
        assert_eq!(replay.disposition.class_key(), "compared", "{replay:?}");
        assert_eq!(number(&replay, "chi2"), q_zero());
    }

    #[test]
    fn unbounded_directions_are_profiled_before_declaring_non_identifiability() {
        let src = r#"
measurement obs_a : Scalar[a, Dimensionless]
  value 0
  bounded free : abs(delta) <= inf along ones
  noise gaussian(sigma := 1)
measurement obs_b : Scalar[b, Dimensionless]
  value 10
  noise gaussian(sigma := 1)
theory model
  param theta : Dimensionless
bridge pred_a : model -> obs_a
  | a => theta
bridge pred_b : model -> obs_b
  | b => theta
compare fit : obs_a, obs_b ~ model
  at theta := 0
  accept chi2 <= 4
  := by consistency_graph
"#;
        let conflict = run(src);
        assert_core(&conflict, "obs_b", 1);
        assert_eq!(number(&conflict, "chi2_min.lo"), q_int(100));
        let absorbed = run(&src.replace("value 10", "value 1"));
        assert_eq!(
            absorbed.disposition.class_key(),
            "non_identifiable",
            "{absorbed:?}"
        );
        let both = run(&src.replace(
            "  value 10\n",
            "  value 10\n  bounded twin : abs(delta) <= inf along 2\n",
        ));
        assert_eq!(both.disposition.class_key(), "non_identifiable", "{both:?}");
    }

    #[test]
    fn bounded_gaussian_profiles_unbounded_shifts_against_the_budget() {
        let src = r#"
measurement obs_a : Scalar[a, Dimensionless]
  value 0
  bounded free : abs(delta) <= inf along ones
  noise gaussian(sigma := 1)
measurement obs_b : Scalar[a, Dimensionless]
  value 10
  noise gaussian(sigma := 1)
theory model
  param theta : Dimensionless
bridge pred_a : model -> obs_a
  | a => theta
bridge pred_b : model -> obs_b
  | a => theta
compare fit : obs_a, obs_b ~ model
  at theta := 0
  accept chi2 <= 1
  := by bounded_gaussian
"#;
        let conflict = run(src);
        assert!(
            matches!(
                conflict.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Conflict {
                        kind: ConflictKind::DeclaredBudgetExceeded,
                        ..
                    }
                }
            ),
            "{conflict:?}"
        );
        assert_eq!(number(&conflict, "chi2_profiled.lo"), q_int(100));
        let absorbed = run(&src
            .replace("value 0", "value 99")
            .replace("value 10", "value 0")
            .replace("value 99", "value 10"));
        assert_eq!(
            absorbed.disposition.class_key(),
            "non_identifiable",
            "{absorbed:?}"
        );
        let boxed = run(&src.replace(
            "  value 10\n",
            "  value 10\n  bounded drift : abs(delta) <= 9.5 along ones\n",
        ));
        assert_eq!(number(&boxed, "chi2_profiled.lo"), q_rat(1, 4));
        assert_eq!(boxed.disposition.class_key(), "non_identifiable");
    }

    #[test]
    fn undefined_models_are_refused_before_non_identifiability() {
        let src = SINGLE
            .replace(
                "  noise",
                "  bounded free : abs(delta) <= inf along ones\n  noise",
            )
            .replace("| demo => theta", "| demo => 1 / theta");
        let undefined = run(&src);
        assert!(
            matches!(
                undefined.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ..
                }
            ),
            "{undefined:?}"
        );
        let defined = run(&src.replace("theta := 0", "theta := 1"));
        assert_eq!(
            defined.disposition.class_key(),
            "non_identifiable",
            "{defined:?}"
        );
    }

    #[test]
    fn dimensional_budgets_are_refused_by_the_kernel() {
        let src = SINGLE.replace("chi2 <= 1", "chi2 <= 1 km");
        let file = SourceFile::new("network.plumb", src);
        let parsed = crate::syntax::parser::parse(&file);
        let (resolved, _) = crate::syntax::resolve::resolve_modules(&[parsed.module]);
        let (elab, diags) = crate::syntax::elab::elaborate(
            resolved,
            std::slice::from_ref(&file),
            &MemoryStore::default(),
        );
        assert!(
            diags
                .iter()
                .any(|d| d.code == crate::syntax::diag::Code::DimensionMismatch)
        );
        let finding = evaluate_consistency_graph(&elab, &elab.resolved.compares["fit"]);
        assert!(
            matches!(&finding.disposition, Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning, detail, .. } if detail.contains("dimensionless")),
            "{finding:?}"
        );
    }

    #[test]
    fn raw_artifact_and_covariance_shape_refusals_are_distinct() {
        let src = SINGLE
            .replace(
                "measurement obs",
                r#"artifact obs_axes : Axes from "axes.json" rows 2
artifact cov : Matrix from "cov.json" axes obs_axes
measurement obs"#,
            )
            .replace("sigma := 1", "cov := cov");
        let missing = run(&src);
        assert!(
            matches!(
                missing.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::MissingAsset,
                    ..
                }
            ),
            "{missing:?}"
        );
        let axes =
            br#"{"schema_version":"plumb.axes/v0","id":"axes","items":[{"id":"a","role":"demo","unit":"Dimensionless","coordinate":"z=0"},{"id":"b","role":"demo","unit":"Dimensionless","coordinate":"z=1"}]}"#;
        let axis_sha = format!("{:x}", Sha256::digest(axes));
        let cov = format!(
            r#"{{"schema_version":"plumb.matrix/v0","id":"cov","axis_manifest_sha256":"{axis_sha}","labels":["a","b"],"includes":[],"entries":[["1","0"],["0","1"]]}}"#
        );
        let mut store = MemoryStore::default();
        store.insert_path("axes.json", axis_sha, axes.to_vec());
        store.insert_path(
            "cov.json",
            format!("{:x}", Sha256::digest(cov.as_bytes())),
            cov.into_bytes(),
        );
        let mismatch = checked_finding(check(&[SourceFile::new("network.plumb", &src)], &store));
        assert!(
            matches!(
                mismatch.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::AxisMismatch,
                    ..
                }
            ),
            "{mismatch:?}"
        );
    }

    #[test]
    fn interval_expression_evaluation_handles_functions_and_variable_integral_limits() {
        let src = SINGLE
            .replace(
                "  | demo => theta",
                "  | demo => integral(z in range(0, theta), exp(z))",
            )
            .replace("value 3", "value 1.7")
            .replace("theta := 0", "theta in [0, 2]")
            .replace("chi2 <= 1", "chi2 <= 1/100");
        let finding = run(&src);
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        assert!(number(&finding, "chi2.hi") <= q_rat(1, 100));

        let conflict = run(&src
            .replace("theta in [0, 2]", "theta in [1, 2]")
            .replace("value 1.7", "value 1"));
        assert_core(&conflict, "obs", 1);
        assert!(number(&conflict, "chi2_min.lo") > q_rat(1, 100));

        let powered = run(&SINGLE
            .replace(
                "  | demo => theta",
                "  | demo => sqrt(4) + ln(exp(0)) + log10(100) - abs(-1) + 10^theta - 1",
            )
            .replace("theta := 0", "theta in [-1, 1]")
            .replace("chi2 <= 1", "chi2 <= 1/100"));
        assert_eq!(powered.disposition.class_key(), "compared", "{powered:?}");

        let flrw = run(&format!(
            "import std.cosmology\n{}",
            SINGLE
                .replace("  | demo => theta", "  | demo => I_flat(theta, 0.3)")
                .replace("value 3", "value 0.77")
                .replace("theta := 0", "theta in [0, 2]")
                .replace("chi2 <= 1", "chi2 <= 1/10000")
        ));
        assert_eq!(flrw.disposition.class_key(), "compared", "{flrw:?}");
    }

    #[test]
    fn refuses_circular_calibration_and_aliased_derived_leaves() {
        let circular = run(r#"
theory M
  param theta : Dimensionless
measurement anchor : Scalar[a, Dimensionless]
  value 10
  noise gaussian(sigma := 1)
bridge b : M -> anchor
  | a => theta + anchor - anchor
compare fit : anchor ~ M
  at theta in [0, 20]
  accept chi2 <= 4
  := by consistency_graph
"#);
        assert!(
            matches!(
                circular.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::CircularCalibration,
                    ..
                }
            ),
            "{circular:?}"
        );

        let aliased = run(r#"
theory M
  param theta : Dimensionless
measurement base : Scalar[a, Dimensionless]
  value 10
  noise gaussian(sigma := 1)
measurement shifted : Scalar[b, Dimensionless]
  value base + 1
bridge b1 : M -> base
  | a => theta
bridge b2 : M -> shifted
  | b => theta + 1
compare fit : base, shifted ~ M
  at theta in [0, 20]
  accept chi2 <= 4
  := by consistency_graph
"#);
        assert!(
            matches!(
                aliased.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::UnknownDatasetDependence,
                    ..
                }
            ),
            "{aliased:?}"
        );
    }

    #[test]
    fn parsec_residual_interval_enclosure_and_si_systematic_witness() {
        // 2 pc observed vs 1 pc model with sigma = 1e16 m: exact chi2 ~= 9.521406136954...
        // Using a budget inside the parsec enclosure interval must never certify a false Conflict.
        let pc_iv = crate::evaluate::num::pc_si_interval();
        let sigma = q_int(10_000_000_000_000_000);
        let lo_chi2 = (&pc_iv.lo / &sigma) * (&pc_iv.lo / &sigma);
        let hi_chi2 = (&pc_iv.hi / &sigma) * (&pc_iv.hi / &sigma);
        let mid_budget = (&lo_chi2 + &hi_chi2) / q_int(2);
        let budget_str = q_canonical(&mid_budget);
        let tight = format!(
            r#"
theory M
  param d : m
measurement obs : Scalar[dist, m]
  value 2 pc
  noise gaussian(sigma := 1e16 m)
bridge b : M -> obs
  | dist => d
compare fit : obs ~ M
  at d := 1 pc
  accept chi2 <= {budget_str}
  := by consistency_graph
"#
        );
        let finding = run(&tight);
        assert_ne!(
            finding.disposition.class_key(),
            "conflict",
            "parsec enclosure straddling the budget must not certify a false conflict: {finding:?}"
        );

        // A 2 Mpc systematic shift witness must be reported in SI meters, matching parameter witnesses.
        let sys_src = r#"
theory M
  param d : Mpc
measurement obs : Scalar[dist, Mpc]
  value   2 Mpc
  noise   gaussian(sigma := 0.1 Mpc)
  bounded local : abs(delta) <= 3 Mpc along 1
bridge b : M -> obs
  | dist => d
compare fit : obs ~ M
  at d := 0 Mpc
  accept chi2 <= 1
  := by consistency_graph
"#;
        let sys_finding = run(sys_src);
        assert_eq!(
            sys_finding.disposition.class_key(),
            "systematics_limited",
            "{sys_finding:?}"
        );
        let witness = sys_finding
            .measures
            .get("witness.systematic.obs.local")
            .expect("systematic witness must be recorded");
        assert!(
            witness.starts_with('[') && witness.ends_with(']'),
            "parsec systematic witness must be converted to SI interval meters, got {witness}"
        );
    }
}
