use crate::domain::AssumptionKind;
use crate::domain::{
    ComparisonRecord, ConflictKind, Disposition, EvidenceMethod, ExecutionState, Finding, Outcome,
    PremiseAdmissibility, RefusalReason, UnassessedReason, UnresolvedReason,
};
use crate::evaluate::graph::{
    Node, Target, bridge_theory, detect_aliased_data_leaves, detect_circular_calibration,
    expr_data_leaves, free_names, lineage, resolve_global, symbol_id,
};
use crate::evaluate::ledger::planned_compare_ledger;
use crate::evaluate::num::{
    Elementary, Interval, Jet6, Q, QuadTolerance, UnitScale, ldlt_factor, q_canonical,
    q_from_decimal, q_from_str, q_int, q_mod, q_one, q_pow_i32, q_zero, quadrature, unit_scale,
    unit_symbol_scale,
};
use crate::evaluate::roles::{
    ModelRef, Owner, Plan, PlanError, bridges_of, compare_plan, model_ref,
};
use crate::syntax::ast::{
    Arg, Arm, BinOp, CmpOp, Def, Expr, ExprKind, Judge, Layer, Param, Path, Prop, SelectMode,
    Stage, Type, TypeArg, UnOp,
};
use crate::syntax::ir::{
    AxesItem, DimRatVec, ElaboratedProgram, LoadedArtifact, ResolvedCompare, ResolvedCondition,
    ResolvedObservable, ResolvedProgram, ResolvedTheory,
};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};

#[path = "consistency.rs"]
pub mod consistency;

const MAX_BOX_DIMENSIONS: usize = 10;
const MAX_CALL_DEPTH: u32 = 40;
const MAX_EVAL_NESTING: u32 = 128;
const MAX_EVAL_STEPS: u64 = 200_000;
const MAX_EXPONENT: u32 = 4_096;
const MAX_POLY_TERMS: usize = 4_096;
const MAX_POLY_DEGREE: u32 = 64;
const REPORT_BITS: usize = 64;

pub fn evaluate_compare(program: &ElaboratedProgram, compare: &ResolvedCompare) -> Finding {
    if compare.method.name.text == "consistency_graph" {
        return crate::evaluate::consistency::evaluate_consistency_graph(program, compare);
    }
    evaluate_with_kernel(program, compare, |kernel, planned| kernel.run(planned))
}

/// The plan of a comparison against a theory or a bridge; `None` for any other model.
type Planned<'a> = Option<Result<Plan<'a>, PlanError>>;

fn evaluate_with_kernel(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    run: impl for<'k> FnOnce(&mut Kernel<'k>, &'k Planned<'k>) -> Run<Outcome>,
) -> Finding {
    let planned = compare_plan(&program.resolved, Some(&program.axes_roles), compare);
    let mut kernel = Kernel {
        prog: program,
        p: &program.resolved,
        cmp: compare,
        measures: BTreeMap::new(),
        bridge_id: None,
    };
    let result = run(&mut kernel, &planned);
    if matches!(
        &result,
        Err(Halt::Blocked(RefusalReason::IncompatibleConditioning, ..))
    ) {
        kernel.bridge_id = planned.as_ref().and_then(|p| p.as_ref().ok()).map(Plan::id);
    }
    let (execution, disposition) = match result {
        Ok(outcome) => (
            ExecutionState::Completed,
            Disposition::Evaluated { outcome },
        ),
        Err(Halt::Blocked(reason, blocked_by, detail)) => (
            ExecutionState::NotRun,
            Disposition::Blocked {
                reason,
                blocked_by,
                detail,
            },
        ),
        Err(Halt::Failed(error)) => (
            ExecutionState::Failed { error },
            Disposition::Unassessed {
                reason: UnassessedReason::NoApplicableChecker,
            },
        ),
    };
    let Kernel {
        bridge_id,
        measures,
        ..
    } = kernel;
    Finding {
        obligation_id: compare.name.clone(),
        execution,
        premise_admissibility: PremiseAdmissibility::Unchecked,
        disposition,
        assumptions: planned_compare_ledger(program, compare, planned.and_then(Result::ok)),
        active_biases: active_biases(&program.resolved, compare),
        checker_id: Some(compare.method.name.text.clone()),
        bridge_id,
        measures,
    }
}

fn active_biases(p: &ResolvedProgram, compare: &ResolvedCompare) -> Vec<String> {
    let mut out = Vec::new();
    for path in &compare.observed {
        let name = path.dotted();
        let Some(obs) = p.observables.get(&name) else {
            continue;
        };
        for stage in &obs.stages {
            let tag = match &stage.node {
                Stage::Transform { .. } => "transform",
                Stage::Shared { nuisance, .. } => {
                    out.push(format!("{name}.shared.{}", nuisance.dotted()));
                    continue;
                }
                Stage::Bounded { name: b, .. } => b.text.as_str(),
                Stage::Noise { .. } => "noise",
                Stage::Select { .. } => "select",
                _ => continue,
            };
            out.push(format!("{name}.{tag}"));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Exact-or-enclosed reals
// ---------------------------------------------------------------------------

/// An exact rational SI value, an exact rational times a nonzero power of the parsec (kept symbolic so
/// parsec powers cancel exactly), or a certified SI enclosure.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Real {
    Exact(Q),
    Parsec(Q, i32),
    Approx(Interval),
}

impl Real {
    fn int(n: i128) -> Self {
        Real::Exact(q_int(n))
    }

    fn tracked(q: Q, pc_pow: i32) -> Self {
        if pc_pow == 0 || q.is_zero() {
            Real::Exact(q)
        } else {
            Real::Parsec(q, pc_pow)
        }
    }

    fn unit(s: &UnitScale) -> Self {
        Real::tracked(s.exact.clone(), s.pc_pow)
    }

    fn from_interval(iv: Interval) -> Self {
        if iv.is_point() {
            Real::Exact(iv.lo)
        } else {
            Real::Approx(iv)
        }
    }

    /// The exact rational and parsec power, unless the value is only enclosed.
    fn parts(&self) -> Option<(&Q, i32)> {
        match self {
            Real::Exact(q) => Some((q, 0)),
            Real::Parsec(q, p) => Some((q, *p)),
            Real::Approx(_) => None,
        }
    }

    fn iv(&self) -> Interval {
        match self {
            Real::Exact(q) => Interval::point(q.clone()),
            Real::Parsec(q, p) => round_rel(
                UnitScale {
                    exact: q.clone(),
                    pc_pow: *p,
                }
                .si_interval()
                .expect("parsec powers stay within the exponent limit"),
            ),
            Real::Approx(iv) => iv.clone(),
        }
    }

    fn exact(&self) -> Option<&Q> {
        match self {
            Real::Exact(q) => Some(q),
            Real::Parsec(..) | Real::Approx(_) => None,
        }
    }

    fn lo(&self) -> Q {
        match self {
            Real::Exact(q) => q.clone(),
            other => other.iv().lo,
        }
    }

    fn hi(&self) -> Q {
        match self {
            Real::Exact(q) => q.clone(),
            other => other.iv().hi,
        }
    }

    fn add(&self, o: &Self) -> Self {
        match (self.parts(), o.parts()) {
            (Some((a, p)), Some((b, r))) if p == r => Real::tracked(a + b, p),
            _ => Real::from_interval(iv_add(&self.iv(), &o.iv())),
        }
    }

    fn sub(&self, o: &Self) -> Self {
        match (self.parts(), o.parts()) {
            (Some((a, p)), Some((b, r))) if p == r => Real::tracked(a - b, p),
            _ => Real::from_interval(iv_sub(&self.iv(), &o.iv())),
        }
    }

    fn mul(&self, o: &Self) -> Self {
        if let (Some((a, p)), Some((b, r))) = (self.parts(), o.parts())
            && let Some(pc) = p.checked_add(r)
        {
            return Real::tracked(a * b, pc);
        }
        Real::from_interval(iv_mul(&self.iv(), &o.iv()))
    }

    fn sq(&self) -> Self {
        self.mul(self)
    }

    fn div(&self, o: &Self) -> Option<Self> {
        if let (Some((a, p)), Some((b, r))) = (self.parts(), o.parts())
            && let Some(pc) = p.checked_sub(r)
        {
            return (!b.is_zero()).then(|| Real::tracked(a / b, pc));
        }
        iv_div(&self.iv(), &o.iv()).map(Real::from_interval)
    }

    fn neg(&self) -> Self {
        match self {
            Real::Exact(a) => Real::Exact(-a),
            Real::Parsec(a, p) => Real::Parsec(-a, *p),
            Real::Approx(iv) => Real::Approx(iv.neg()),
        }
    }

    fn pow_int(&self, n: i32) -> Option<Self> {
        match self.parts() {
            Some((a, p)) => Some(Real::tracked(q_pow_i32(a, n)?, p.checked_mul(n)?)),
            None => iv_pow_int(&self.iv(), n).map(Real::from_interval),
        }
    }

    fn pow_rat(&self, num: i64, den: i64) -> Option<Self> {
        if den == 1 {
            return self.pow_int(i32::try_from(num).ok()?);
        }
        if let Some((a, p)) = self.parts()
            && i64::from(p) % den == 0
            && let Some(root) = exact_root(a, den)
        {
            let p = i32::try_from(i64::from(p) / den).ok()?;
            return Real::tracked(root, p).pow_int(i32::try_from(num).ok()?);
        }
        iv_pow_rat(&self.iv(), num, den).map(Real::from_interval)
    }

    fn exp(&self) -> Option<Self> {
        match self {
            Real::Exact(a) if a.is_zero() => Some(Real::Exact(q_one())),
            _ => self.iv().try_exp().map(Real::from_interval),
        }
    }

    fn ln(&self) -> Option<Self> {
        match self {
            Real::Exact(a) if a.is_one() => Some(Real::Exact(q_zero())),
            _ => self.iv().ln().map(Real::from_interval),
        }
    }

    fn abs(&self) -> Self {
        match self {
            Real::Exact(a) => Real::Exact(a.abs()),
            Real::Parsec(a, p) => Real::Parsec(a.abs(), *p),
            Real::Approx(iv) => Real::from_interval(iv.abs()),
        }
    }

    fn min(&self, o: &Self) -> Self {
        match (self.parts(), o.parts()) {
            (Some((a, p)), Some((b, r))) if p == r => {
                if a <= b {
                    self.clone()
                } else {
                    o.clone()
                }
            }
            _ => Real::from_interval(self.iv().min(&o.iv())),
        }
    }

    fn max(&self, o: &Self) -> Self {
        match (self.parts(), o.parts()) {
            (Some((a, p)), Some((b, r))) if p == r => {
                if a >= b {
                    self.clone()
                } else {
                    o.clone()
                }
            }
            _ => Real::from_interval(self.iv().max(&o.iv())),
        }
    }

    fn scale(&self, q: &Q) -> Self {
        self.mul(&Real::Exact(q.clone()))
    }

    fn unscale(&self, q: &Q) -> Option<Self> {
        self.div(&Real::Exact(q.clone()))
    }

    fn scale_unit(&self, s: &UnitScale) -> Self {
        self.mul(&Real::unit(s))
    }

    fn unscale_unit(&self, s: &UnitScale) -> Option<Self> {
        self.div(&Real::unit(s))
    }
}

const REL_BITS: u64 = 128;

/// Outward rounding to `REL_BITS` significant bits. `Interval` rounds on a fixed absolute grid, which
/// would destroy relative precision for SI magnitudes such as H0 ~ 1e-18 / s.
fn round_rel(iv: Interval) -> Interval {
    Interval::new(round_q(&iv.lo, false), round_q(&iv.hi, true))
}

fn round_q(q: &Q, up: bool) -> Q {
    if q.is_zero() || q.numer().bits() + q.denom().bits() <= 3 * REL_BITS {
        return q.clone();
    }
    let g = q.numer().bits() as i64 - q.denom().bits() as i64 - REL_BITS as i64;
    let pow = |e: i64| Q::from_integer(BigInt::one() << e.unsigned_abs());
    let scaled = if g >= 0 { q / pow(g) } else { q * pow(g) };
    let n = Q::from_integer(if up { scaled.ceil() } else { scaled.floor() }.to_integer());
    if g >= 0 { n * pow(g) } else { n / pow(g) }
}

fn iv_add(a: &Interval, b: &Interval) -> Interval {
    round_rel(Interval::new(&a.lo + &b.lo, &a.hi + &b.hi))
}

fn iv_sub(a: &Interval, b: &Interval) -> Interval {
    round_rel(Interval::new(&a.lo - &b.hi, &a.hi - &b.lo))
}

fn iv_mul(a: &Interval, b: &Interval) -> Interval {
    let p = [&a.lo * &b.lo, &a.lo * &b.hi, &a.hi * &b.lo, &a.hi * &b.hi];
    let lo = p.iter().min().cloned().unwrap_or_else(q_zero);
    let hi = p.iter().max().cloned().unwrap_or_else(q_zero);
    round_rel(Interval::new(lo, hi))
}

fn iv_sq(a: &Interval) -> Interval {
    let (x, y) = (&a.lo * &a.lo, &a.hi * &a.hi);
    let hi = if x >= y { x.clone() } else { y.clone() };
    let lo = if a.contains_zero() {
        q_zero()
    } else if x <= y {
        x
    } else {
        y
    };
    round_rel(Interval::new(lo, hi))
}

fn iv_div(a: &Interval, b: &Interval) -> Option<Interval> {
    if b.contains_zero() {
        return None;
    }
    Some(iv_mul(a, &Interval::new(b.hi.recip(), b.lo.recip())))
}

fn iv_pow_int(a: &Interval, n: i32) -> Option<Interval> {
    if n < 0 {
        let p = iv_pow_int(a, n.checked_neg()?)?;
        return iv_div(&Interval::point(q_one()), &p);
    }
    let mut acc = Interval::point(q_one());
    let mut base = a.clone();
    let mut e = n as u32;
    let mut first = true;
    while e > 0 {
        if e & 1 == 1 {
            acc = if first {
                base.clone()
            } else {
                iv_mul(&acc, &base)
            };
            first = false;
        }
        e >>= 1;
        if e > 0 {
            base = iv_sq(&base);
        }
    }
    Some(acc)
}

/// `a^(num/den)` with the power-of-two scale of `a` taken out exactly, so the transcendental step
/// runs on an argument of order one.
fn iv_pow_rat(a: &Interval, num: i64, den: i64) -> Option<Interval> {
    if den <= 0 {
        return None;
    }
    if !a.lo.is_positive() {
        return a.pow_rat(num, den);
    }
    let e = a.lo.numer().bits() as i64 - a.lo.denom().bits() as i64;
    let k = e.div_euclid(den);
    let shift = k.checked_mul(den)?;
    let pow = |e: i64| Q::from_integer(BigInt::one() << e.unsigned_abs());
    let unshift = |q: &Q| {
        if shift >= 0 {
            q / pow(shift)
        } else {
            q * pow(shift)
        }
    };
    let m = Interval::new(unshift(&a.lo), unshift(&a.hi));
    let r = m.pow_rat(num, den)?;
    let out_shift = k.checked_mul(num)?;
    let f = if out_shift >= 0 {
        pow(out_shift)
    } else {
        pow(out_shift).recip()
    };
    Some(round_rel(Interval::new(&r.lo * &f, &r.hi * &f)))
}

fn exact_root(a: &Q, n: i64) -> Option<Q> {
    if a.is_negative() {
        return None;
    }
    let n = u32::try_from(n).ok().filter(|n| *n > 0)?;
    let num = a.numer().nth_root(n);
    let den = a.denom().nth_root(n);
    (num.pow(n) == *a.numer() && den.pow(n) == *a.denom()).then(|| Q::new(num, den))
}

fn cmp3(op: CmpOp, a: &Real, b: &Real) -> Option<bool> {
    if let (Some((x, p)), Some((y, r))) = (a.parts(), b.parts())
        && p == r
    {
        return Some(match op {
            CmpOp::Eq => x == y,
            CmpOp::Ne => x != y,
            CmpOp::Lt => x < y,
            CmpOp::Le => x <= y,
            CmpOp::Gt => x > y,
            CmpOp::Ge => x >= y,
        });
    }
    let (x, y) = (a.iv(), b.iv());
    match op {
        CmpOp::Lt => decide(x.hi < y.lo, x.lo >= y.hi),
        CmpOp::Le => decide(x.hi <= y.lo, x.lo > y.hi),
        CmpOp::Gt => decide(x.lo > y.hi, x.hi <= y.lo),
        CmpOp::Ge => decide(x.lo >= y.hi, x.hi < y.lo),
        CmpOp::Eq => decide(false, x.hi < y.lo || y.hi < x.lo),
        CmpOp::Ne => decide(x.hi < y.lo || y.hi < x.lo, false),
    }
}

fn decide(yes: bool, no: bool) -> Option<bool> {
    if yes {
        Some(true)
    } else if no {
        Some(false)
    } else {
        None
    }
}

fn eval_calculus<T: Field>(
    ev: &Ev<'_>,
    expr: &Expr,
    env: &Env<T>,
    globals: Option<&Env<T>>,
) -> EvalResult<T> {
    let term = crate::evaluate::claims::calculus(
        ev.cx.p,
        ev.theory.map(|t| t.name.as_str()),
        expr,
        env.keys().cloned(),
    )
    .ok_or_else(domain)?;
    let lookup = |n: &str| {
        if let Some(global) = n.strip_prefix("@global:") {
            match globals {
                Some(g) => g.get(global).cloned(),
                None => ev.cx.globals.get(global).and_then(T::lift),
            }
        } else {
            env.get(n).cloned()
        }
    };
    calculus_value(&term, &lookup, ev).ok_or_else(domain)
}

fn calculus_value<T: Field>(
    e: &crate::evaluate::claims::Scalar,
    lookup: &impl Fn(&str) -> Option<T>,
    ev: &Ev<'_>,
) -> Option<T> {
    use crate::evaluate::claims::{Function as F, Scalar as S};
    let steps = ev.cx.steps.get() + 1;
    if steps > MAX_EVAL_STEPS {
        return None;
    }
    ev.cx.steps.set(steps);
    let v = |e: &S| calculus_value(e, lookup, ev);
    match e {
        S::Number(q) => T::lift(&Real::Exact(q.clone())),
        S::Variable(n) => lookup(n),
        S::Sum(a, b) => v(a)?.add(&v(b)?),
        S::Difference(a, b) => v(a)?.sub(&v(b)?),
        S::Product(a, b) => v(a)?.mul(&v(b)?),
        S::Quotient(a, b) => v(a)?.div(&v(b)?),
        S::Power(a, b) => consistency::power(&v(a)?, &v(b)?),
        S::Call(f, args) => match (f, args.as_slice()) {
            (F::Elementary(op), [a]) => v(a)?.elementary(*op),
            (F::Pi, []) => T::lift(&Real::from_interval(Interval::pi())),
            (F::Parsec, []) => T::lift(&Real::tracked(q_one(), 1)),
            (F::Choice, [g, a, b]) => {
                let guard = v(g)?.guard_range()?.iv();
                if guard.is_point() {
                    v(if guard.is_zero() { b } else { a })
                } else if T::smooth() {
                    None
                } else {
                    v(a)?.hull(&v(b)?)
                }
            }
            (F::Compare(op), [a, b]) => {
                let (a, b) = (v(a)?.guard_range()?, v(b)?.guard_range()?);
                if T::smooth() && a.iv().compare(CmpOp::Ne, &b.iv()) != Some(true) {
                    return None;
                }
                let t = match cmp3(*op, &a, &b) {
                    Some(t) => Real::int(i128::from(t)),
                    None => Real::from_interval(Interval::new(q_zero(), q_one())),
                };
                T::lift(&t)
            }
            (F::And | F::Or, [a, b]) => {
                let (a, b) = (v(a)?.guard_range()?, v(b)?.guard_range()?);
                T::lift(&if *f == F::And { a.min(&b) } else { a.max(&b) })
            }
            (F::Not, [a]) => T::lift(&Real::int(1))?.sub(&v(a)?),
            _ => {
                let name = match f {
                    F::Exp => "exp",
                    F::Ln => "ln",
                    F::Log10 => "log10",
                    F::Sqrt => "sqrt",
                    F::Abs => "abs",
                    F::Min => "min",
                    F::Max => "max",
                    F::Mod => "mod",
                    _ => return None,
                };
                ev.builtin(name, args.iter().map(v).collect::<Option<_>>()?)
                    .ok()
            }
        },
        S::Integral {
            variable,
            lo,
            hi,
            body,
        } => v(&crate::evaluate::claims::polynomial_integral(
            variable, lo, hi, body,
        )?),
        S::Unsupported => None,
    }
}

fn guard_truth<T: Field>(
    guard: &Expr,
    eval: &impl Fn(&Expr) -> EvalResult<T>,
) -> EvalResult<Option<bool>> {
    match &guard.kind {
        ExprKind::Chain { first, links } => {
            let mut a = eval(first)?.guard_range().ok_or_else(domain)?;
            let mut result = Some(true);
            for (op, rhs) in links {
                let b = eval(rhs)?.guard_range().ok_or_else(domain)?;
                let t = if T::smooth() && a.iv().compare(CmpOp::Ne, &b.iv()) != Some(true) {
                    None
                } else {
                    cmp3(*op, &a, &b)
                };
                result = and3(result, t);
                a = b;
            }
            Ok(result)
        }
        ExprKind::Unary {
            op: UnOp::Not,
            operand,
        } => Ok(guard_truth(operand, eval)?.map(|t| !t)),
        ExprKind::Binary {
            op: op @ (BinOp::And | BinOp::Or),
            lhs,
            rhs,
        } => {
            let (a, b) = (guard_truth(lhs, eval)?, guard_truth(rhs, eval)?);
            Ok(if *op == BinOp::And {
                and3(a, b)
            } else {
                or3(a, b)
            })
        }
        _ => Err(domain()),
    }
}

fn piecewise<T: Field>(
    guard: &Expr,
    yes: &Expr,
    no: &Expr,
    env: &Env<T>,
    eval: impl Fn(&Expr, &Env<T>) -> EvalResult<T>,
) -> EvalResult<T> {
    if let Some(t) = guard_truth(guard, &|e| eval(e, env))? {
        return eval(if t { yes } else { no }, env);
    }
    if T::smooth() {
        return Err(domain());
    }
    let arm = |e: &Expr, yes| {
        let mut inner = env.clone();
        if let ExprKind::Chain { first, links } = &guard.kind
            && let ExprKind::Name(p) = &first.kind
            && let [id] = p.segments.as_slice()
            && let [(op, rhs)] = links.as_slice()
            && let Some(v) = eval(first, env)?.constant()
            && let Some(k) = eval(rhs, env)?.constant().and_then(|v| v.exact().cloned())
        {
            let narrowed = v.iv().restrict(*op, &k, yes);
            inner.insert(id.text.clone(), lift(Real::from_interval(narrowed))?);
        }
        eval(e, &inner)
    };
    arm(yes, true)?.hull(&arm(no, false)?).ok_or_else(domain)
}

// Cancel a literal radian factor before lifting a coefficient to an interval or jet.
fn radian_literal<T: Field>(
    name: &str,
    args: &[Arg],
    eval: impl Fn(&Expr) -> EvalResult<T>,
) -> Option<EvalResult<T>> {
    let op = Elementary::named(name)?;
    if !op.circular() {
        return None;
    }
    let [arg] = args else { return None };
    let ratio = |e: &Expr| {
        let ExprKind::Quantity { value, unit } = &e.kind else {
            return None;
        };
        Some(q_from_decimal(value)? * unit_scale(unit)?.ratio(&unit_symbol_scale("rad")?)?)
    };
    let (q, other) = match &arg.value.kind {
        ExprKind::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } if let Some(q) = ratio(lhs) => (q, Some(rhs)),
        ExprKind::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } if let Some(q) = ratio(rhs) => (q, Some(lhs)),
        _ => (ratio(&arg.value)?, None),
    };
    Some((|| {
        let mut value: T = lift(Real::Exact(q))?;
        if let Some(other) = other {
            value = value.mul(&eval(other)?).ok_or_else(domain)?;
        }
        value.elementary(op).ok_or_else(domain)
    })())
}

fn and3(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    match (a, b) {
        (Some(false), _) | (_, Some(false)) => Some(false),
        (Some(true), Some(true)) => Some(true),
        _ => None,
    }
}

fn or3(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    match (a, b) {
        (Some(true), _) | (_, Some(true)) => Some(true),
        (Some(false), Some(false)) => Some(false),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Evaluation domains: keyed reals, Taylor jets (certified quadrature), exact polynomials
// ---------------------------------------------------------------------------

trait Field: Clone {
    fn lift(x: &Real) -> Option<Self>;
    fn constant(&self) -> Option<Real>;
    fn add(&self, o: &Self) -> Option<Self>;
    fn sub(&self, o: &Self) -> Option<Self>;
    fn mul(&self, o: &Self) -> Option<Self>;
    fn div(&self, o: &Self) -> Option<Self>;
    fn neg(&self) -> Option<Self>;
    fn pow_int(&self, n: i32) -> Option<Self>;
    fn pow_rat(&self, num: i64, den: i64) -> Option<Self>;
    fn abs(&self) -> Option<Self> {
        Self::lift(&self.constant()?.abs())
    }
    fn guard_range(&self) -> Option<Real> {
        self.constant()
    }
    fn smooth() -> bool {
        false
    }
    fn hull(&self, _other: &Self) -> Option<Self> {
        None
    }
    fn elementary(&self, op: Elementary) -> Option<Self> {
        Self::lift(&Real::from_interval(op.interval(&self.constant()?.iv())?))
    }
    fn exp(&self) -> Option<Self>;
    fn ln(&self) -> Option<Self>;
    fn key(&self) -> Option<&str> {
        None
    }
    fn with_key(self, _key: String) -> Self {
        self
    }
    fn recall(_cx: &Ctx<'_>, _key: &str) -> Option<Self> {
        None
    }
    fn remember(&self, _cx: &Ctx<'_>, _key: String) {}
    fn as_mpoly(&self) -> Option<MPoly> {
        MPoly::lift(&self.constant()?)
    }
    fn from_mpoly(m: MPoly) -> Option<Self> {
        Self::lift(&m.constant()?)
    }
}

/// A real value; `key` names a pure call with exact arguments, so equal keys denote equal values.
#[derive(Debug, Clone)]
struct V {
    x: Real,
    key: Option<String>,
}

impl V {
    fn new(x: Real) -> Self {
        Self { x, key: None }
    }
}

impl Field for V {
    fn hull(&self, b: &Self) -> Option<Self> {
        Some(V::new(Real::from_interval(self.x.iv().hull(&b.x.iv()))))
    }
    fn lift(x: &Real) -> Option<Self> {
        Some(V::new(x.clone()))
    }
    fn constant(&self) -> Option<Real> {
        Some(self.x.clone())
    }
    fn add(&self, o: &Self) -> Option<Self> {
        Some(V::new(self.x.add(&o.x)))
    }
    fn sub(&self, o: &Self) -> Option<Self> {
        Some(V::new(self.x.sub(&o.x)))
    }
    fn mul(&self, o: &Self) -> Option<Self> {
        Some(V::new(self.x.mul(&o.x)))
    }
    fn div(&self, o: &Self) -> Option<Self> {
        self.x.div(&o.x).map(V::new)
    }
    fn neg(&self) -> Option<Self> {
        Some(V::new(self.x.neg()))
    }
    fn pow_int(&self, n: i32) -> Option<Self> {
        self.x.pow_int(n).map(V::new)
    }
    fn pow_rat(&self, num: i64, den: i64) -> Option<Self> {
        self.x.pow_rat(num, den).map(V::new)
    }
    fn exp(&self) -> Option<Self> {
        self.x.exp().map(V::new)
    }
    fn ln(&self) -> Option<Self> {
        self.x.ln().map(V::new)
    }
    fn key(&self) -> Option<&str> {
        self.key.as_deref()
    }
    fn with_key(mut self, key: String) -> Self {
        self.key = Some(key);
        self
    }
    fn recall(cx: &Ctx<'_>, key: &str) -> Option<Self> {
        cx.memo.borrow().get(key).cloned()
    }
    fn remember(&self, cx: &Ctx<'_>, key: String) {
        cx.memo.borrow_mut().insert(key, self.clone());
    }
}

/// Taylor jets are evaluated boxed: a `Jet6` held by value in every recursive frame would exhaust a
/// small thread stack long before the nesting limit.
type BJet = Box<Jet6>;

impl Field for BJet {
    fn abs(&self) -> Option<Self> {
        Jet6::abs(self).map(Box::new)
    }
    fn guard_range(&self) -> Option<Real> {
        Some(Real::from_interval(self.c[0].clone()))
    }
    fn smooth() -> bool {
        true
    }
    fn elementary(&self, op: Elementary) -> Option<Self> {
        op.jet(self).map(Box::new)
    }
    fn lift(x: &Real) -> Option<Self> {
        Some(Box::new(Jet6::constant(x.iv())))
    }
    fn constant(&self) -> Option<Real> {
        self.c[1..]
            .iter()
            .all(|c| c.lo.is_zero() && c.hi.is_zero())
            .then(|| Real::from_interval(self.c[0].clone()))
    }
    fn add(&self, o: &Self) -> Option<Self> {
        Some(Box::new(Jet6::add(self, o)))
    }
    fn sub(&self, o: &Self) -> Option<Self> {
        Some(Box::new(Jet6::sub(self, o)))
    }
    fn mul(&self, o: &Self) -> Option<Self> {
        Some(Box::new(Jet6::mul(self, o)))
    }
    fn div(&self, o: &Self) -> Option<Self> {
        Jet6::div(self, o).map(Box::new)
    }
    fn neg(&self) -> Option<Self> {
        Some(Box::new(Jet6::neg(self)))
    }
    fn pow_int(&self, n: i32) -> Option<Self> {
        Jet6::pow_int(self, n).map(Box::new)
    }
    fn pow_rat(&self, num: i64, den: i64) -> Option<Self> {
        Jet6::pow_rat(self, num, den).map(Box::new)
    }
    fn exp(&self) -> Option<Self> {
        self.c[0].try_exp()?;
        Some(Box::new(Jet6::exp(self)))
    }
    fn ln(&self) -> Option<Self> {
        Jet6::ln(self).map(Box::new)
    }
}

type Monomial = Vec<(u64, u32)>;

/// Exact multivariate polynomial over integration variables (keyed by fresh ids, so nested integrals
/// never confuse an inner binder with an outer one); integrals of polynomial integrands are exact.
/// Every term carries the same parsec power, the second field, so its coefficients stay rational.
#[derive(Debug, Clone)]
struct MPoly(BTreeMap<Monomial, Q>, i32);

impl MPoly {
    fn var(id: u64) -> Self {
        MPoly(BTreeMap::from([(vec![(id, 1)], q_one())]), 0)
    }

    /// A variable standing for the rational coefficient of `pc^pc_pow`.
    fn var_pc(id: u64, pc_pow: i32) -> Self {
        MPoly(BTreeMap::from([(vec![(id, 1)], q_one())]), pc_pow)
    }

    /// The parsec power of the value, `None` for zero, which has every power.
    fn pc(&self) -> Option<i32> {
        (!self.0.is_empty()).then_some(self.1)
    }

    fn from_terms(terms: impl IntoIterator<Item = (Monomial, Q)>, pc_pow: i32) -> Option<Self> {
        let mut out: BTreeMap<Monomial, Q> = BTreeMap::new();
        for (m, c) in terms {
            if c.is_zero() {
                continue;
            }
            let slot = out.entry(m).or_insert_with(q_zero);
            *slot += c;
        }
        out.retain(|_, c| !c.is_zero());
        (out.len() <= MAX_POLY_TERMS).then_some(MPoly(out, pc_pow))
    }

    fn mono_mul(a: &Monomial, b: &Monomial) -> Option<Monomial> {
        let mut acc: BTreeMap<u64, u32> = a.iter().copied().collect();
        for &(v, e) in b {
            let slot = acc.entry(v).or_insert(0);
            *slot = slot.checked_add(e).filter(|d| *d <= MAX_POLY_DEGREE)?;
        }
        Some(acc.into_iter().collect())
    }

    fn integrate(&self, id: u64, a: &Q, b: &Q) -> Option<MPoly> {
        let mut terms = Vec::with_capacity(self.0.len());
        for (m, c) in &self.0 {
            let k = m.iter().find(|(v, _)| *v == id).map_or(0, |(_, e)| *e);
            let rest: Monomial = m.iter().copied().filter(|(v, _)| *v != id).collect();
            let k1 = i32::try_from(k).ok()?.checked_add(1)?;
            let span = q_pow_i32(b, k1)? - q_pow_i32(a, k1)?;
            terms.push((rest, c * span / q_int(i128::from(k1))));
        }
        MPoly::from_terms(terms, self.1)
    }

    /// `(c0, [c_k])` when the polynomial is `c0 + sum_k c_k * var(ids[k])` and depends on nothing else.
    fn affine_terms(&self, ids: &[u64]) -> Option<(Q, Vec<Q>)> {
        let mut c0 = q_zero();
        let mut cs = vec![q_zero(); ids.len()];
        for (m, c) in &self.0 {
            match m.as_slice() {
                [] => c0 = c.clone(),
                [(v, 1)] => cs[ids.iter().position(|id| id == v)?] = c.clone(),
                _ => return None,
            }
        }
        Some((c0, cs))
    }

    /// `(c0, c1)` when the polynomial is `c0 + c1 * var(id)` and depends on nothing else.
    fn affine_in(&self, id: u64) -> Option<(Q, Q)> {
        let (mut c0, mut c1) = (q_zero(), q_zero());
        for (m, c) in &self.0 {
            match m.as_slice() {
                [] => c0 = c.clone(),
                [(v, 1)] if *v == id => c1 = c.clone(),
                _ => return None,
            }
        }
        Some((c0, c1))
    }

    fn via_constant(&self, f: impl FnOnce(Real) -> Option<Real>) -> Option<Self> {
        MPoly::lift(&f(self.constant()?)?)
    }
}

impl Field for MPoly {
    fn lift(x: &Real) -> Option<Self> {
        let (q, pc) = x.parts()?;
        MPoly::from_terms([(Vec::new(), q.clone())], pc)
    }
    fn constant(&self) -> Option<Real> {
        match self.0.len() {
            0 => Some(Real::int(0)),
            1 => self
                .0
                .get(&Vec::new())
                .map(|c| Real::tracked(c.clone(), self.1)),
            _ => None,
        }
    }
    fn add(&self, o: &Self) -> Option<Self> {
        let pc = match (self.pc(), o.pc()) {
            (Some(a), Some(b)) if a != b => return None,
            (a, b) => a.or(b).unwrap_or(0),
        };
        MPoly::from_terms(
            self.0
                .iter()
                .chain(&o.0)
                .map(|(m, c)| (m.clone(), c.clone())),
            pc,
        )
    }
    fn sub(&self, o: &Self) -> Option<Self> {
        self.add(&o.neg()?)
    }
    fn mul(&self, o: &Self) -> Option<Self> {
        if self.0.len().saturating_mul(o.0.len()) > MAX_POLY_TERMS * 4 {
            return None;
        }
        let mut terms = Vec::new();
        for (ma, ca) in &self.0 {
            for (mb, cb) in &o.0 {
                terms.push((MPoly::mono_mul(ma, mb)?, ca * cb));
            }
        }
        MPoly::from_terms(terms, self.1.checked_add(o.1)?)
    }
    fn div(&self, o: &Self) -> Option<Self> {
        let d = o.constant()?;
        let (d, pc) = d.parts()?;
        if d.is_zero() {
            return None;
        }
        MPoly::from_terms(
            self.0.iter().map(|(m, c)| (m.clone(), c / d)),
            self.1.checked_sub(pc)?,
        )
    }
    fn neg(&self) -> Option<Self> {
        Some(MPoly(
            self.0.iter().map(|(m, c)| (m.clone(), -c)).collect(),
            self.1,
        ))
    }
    fn pow_int(&self, n: i32) -> Option<Self> {
        if n < 0 || self.constant().is_some() {
            return self.via_constant(|c| c.pow_int(n));
        }
        if n.unsigned_abs() > MAX_POLY_DEGREE {
            return None;
        }
        let mut acc = MPoly::lift(&Real::int(1))?;
        for _ in 0..n {
            acc = acc.mul(self)?;
        }
        Some(acc)
    }
    fn pow_rat(&self, num: i64, den: i64) -> Option<Self> {
        self.via_constant(|c| c.pow_rat(num, den))
    }
    fn exp(&self) -> Option<Self> {
        self.via_constant(|c| c.exp())
    }
    fn ln(&self) -> Option<Self> {
        self.via_constant(|c| c.ln())
    }
    fn as_mpoly(&self) -> Option<MPoly> {
        Some(self.clone())
    }
    fn from_mpoly(m: MPoly) -> Option<Self> {
        Some(m)
    }
}

// ---------------------------------------------------------------------------
// Expression evaluator (SI units throughout)
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct Env<'a, T> {
    values: BTreeMap<String, T>,
    delayed: BTreeMap<String, std::rc::Rc<Deferred<'a, T>>>,
}

struct Deferred<'a, T> {
    compute: Box<dyn Fn() -> EvalResult<T> + 'a>,
    value: std::cell::OnceCell<EvalResult<T>>,
}

impl<T> Deferred<'_, T> {
    fn get(&self) -> EvalResult<&T> {
        self.value
            .get_or_init(&self.compute)
            .as_ref()
            .map_err(Clone::clone)
    }
}

impl<'a, T> Env<'a, T> {
    fn new() -> Self {
        Self {
            values: BTreeMap::new(),
            delayed: BTreeMap::new(),
        }
    }

    fn insert(&mut self, n: String, v: T) {
        self.delayed.remove(&n);
        self.values.insert(n, v);
    }
    fn defer(&mut self, n: String, f: impl Fn() -> EvalResult<T> + 'a) {
        self.values.remove(&n);
        self.delayed.insert(
            n,
            std::rc::Rc::new(Deferred {
                compute: Box::new(f),
                value: Default::default(),
            }),
        );
    }
    fn lookup(&self, n: &str) -> EvalResult<Option<&T>> {
        match self.delayed.get(n) {
            Some(thunk) => thunk.get().map(Some),
            None => Ok(self.values.get(n)),
        }
    }
    fn get(&self, n: &str) -> Option<&T> {
        self.lookup(n).ok().flatten()
    }
    fn keys(&self) -> impl Iterator<Item = &String> {
        self.values.keys().chain(self.delayed.keys())
    }

    fn map<'b, U>(&'b self, f: impl Fn(&T) -> Option<U> + Copy + 'b) -> Option<Env<'b, U>> {
        let mut out: Env<U> = self
            .values
            .iter()
            .map(|(k, v)| Some((k.clone(), f(v)?)))
            .collect::<Option<_>>()?;
        for (k, thunk) in &self.delayed {
            out.defer(k.clone(), move || f(thunk.get()?).ok_or_else(domain));
        }
        Some(out)
    }
}

impl<T> FromIterator<(String, T)> for Env<'_, T> {
    fn from_iter<I: IntoIterator<Item = (String, T)>>(values: I) -> Self {
        Self {
            values: values.into_iter().collect(),
            delayed: BTreeMap::new(),
        }
    }
}

impl<T, const N: usize> From<[(String, T); N]> for Env<'_, T> {
    fn from(values: [(String, T); N]) -> Self {
        values.into_iter().collect()
    }
}

type IntegralKey = (crate::syntax::span::Span, Vec<(String, String)>, String);
type IntegralCache = BTreeMap<IntegralKey, BTreeMap<Q, Interval>>;

struct Ctx<'a> {
    p: &'a ResolvedProgram,
    arts: &'a BTreeMap<String, LoadedArtifact>,
    globals: BTreeMap<String, Real>,
    integrals: RefCell<IntegralCache>,
    memo: RefCell<BTreeMap<String, V>>,
    row_reads: Cell<u64>,
    steps: Cell<u64>,
    nesting: Cell<u32>,
    fresh: Cell<u64>,
}

impl Ctx<'_> {
    fn new<'a>(p: &'a ResolvedProgram, arts: &'a BTreeMap<String, LoadedArtifact>) -> Ctx<'a> {
        Ctx {
            p,
            arts,
            globals: BTreeMap::new(),
            integrals: RefCell::new(BTreeMap::new()),
            memo: RefCell::new(BTreeMap::new()),
            row_reads: Cell::new(0),
            steps: Cell::new(0),
            nesting: Cell::new(0),
            fresh: Cell::new(0),
        }
    }

    fn fresh_var(&self) -> u64 {
        let id = self.fresh.get();
        self.fresh.set(id + 1);
        id
    }
}

#[derive(Debug, Clone)]
struct RowCtx {
    index: Option<usize>,
    role: Option<String>,
    coord: Option<Coord>,
}

#[derive(Debug, Clone)]
struct Coord {
    name: String,
    unit_scale: UnitScale,
    value_si: Real,
}

#[derive(Clone, Copy)]
struct Ev<'e> {
    cx: &'e Ctx<'e>,
    theory: Option<&'e ResolvedTheory>,
    /// The bridge or reduction whose arm is being evaluated.
    owner: Option<Owner<'e>>,
    /// Which arm produces each role the comparison reads, and for which theory.
    plan: Option<&'e Plan<'e>>,
    row: Option<&'e RowCtx>,
    cell_scale: &'e UnitScale,
    depth: u32,
}

type EvalResult<T> = Result<T, String>;

impl<'e> Ev<'e> {
    fn root(cx: &'e Ctx<'e>, row: Option<&'e RowCtx>, cell_scale: &'e UnitScale) -> Self {
        Self {
            cx,
            theory: None,
            owner: None,
            plan: None,
            row,
            cell_scale,
            depth: 0,
        }
    }

    fn real(&self, e: &Expr, env: &Env<V>) -> EvalResult<Real> {
        Ok(self.eval::<V>(e, env)?.x)
    }

    fn eval<T: Field>(&self, e: &Expr, env: &Env<T>) -> EvalResult<T> {
        let cx = self.cx;
        let steps = cx.steps.get() + 1;
        cx.steps.set(steps);
        if steps > MAX_EVAL_STEPS {
            return Err("evaluation step budget exhausted".to_string());
        }
        let nesting = cx.nesting.get();
        if nesting >= MAX_EVAL_NESTING {
            return Err("expression nesting too deep to evaluate".to_string());
        }
        cx.nesting.set(nesting + 1);
        let out = self.eval_node(e, env);
        cx.nesting.set(nesting);
        out
    }

    fn eval_node<T: Field>(&self, e: &Expr, env: &Env<T>) -> EvalResult<T> {
        match &e.kind {
            ExprKind::Number(d) => lift(Real::Exact(
                q_from_decimal(d).ok_or("malformed decimal literal")?,
            )),
            ExprKind::Quantity { value, unit } => {
                let v = q_from_decimal(value).ok_or("malformed decimal literal")?;
                let s = unit_scale(unit).ok_or("unit has no SI scale")?;
                lift(Real::Exact(v).scale_unit(&s))
            }
            ExprKind::Name(path) => self.name(path, env),
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => self.eval(operand, env)?.neg().ok_or_else(domain),
            ExprKind::Binary { op, lhs, rhs } => self.binary(*op, lhs, rhs, env),
            ExprKind::Call { callee, args } => self.call(callee, args, env),
            ExprKind::Deriv { .. } | ExprKind::Let { .. } if e.contains_derivative() => {
                eval_calculus(self, e, env, None)
            }
            ExprKind::If { guard, yes, no } => {
                piecewise(guard, yes, no, env, |e, inner| self.eval(e, inner))
            }
            ExprKind::Let { var, value, body } => {
                if !body.reads(&var.text) {
                    return self.eval(body, env);
                }
                let mut inner = env.clone();
                inner.defer(var.text.clone(), || self.eval(value, env));
                self.eval(body, &inner)
            }
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } => self.fold(op, &var.text, over, body, env),
            ExprKind::Index { base, column } => lift(self.cell(base, &column.value)?),
            _ => Err("expression is not a real-valued term".to_string()),
        }
    }

    fn binary<T: Field>(&self, op: BinOp, lhs: &Expr, rhs: &Expr, env: &Env<T>) -> EvalResult<T> {
        if op == BinOp::Pow {
            let base = self.eval(lhs, env)?;
            let exp = self.eval(rhs, env)?;
            let q = exp
                .constant()
                .and_then(|c| c.exact().cloned())
                .ok_or("exponent must be an exact rational constant")?;
            let small = |b: &BigInt| b.magnitude().to_u32().is_some_and(|m| m <= MAX_EXPONENT);
            if !small(q.numer()) || !small(q.denom()) {
                return Err("exponent too large to evaluate".to_string());
            }
            let out = if q.denom().is_one() {
                base.pow_int(q.numer().to_i32().ok_or("exponent overflow")?)
            } else {
                base.pow_rat(
                    q.numer().to_i64().ok_or("exponent overflow")?,
                    q.denom().to_i64().ok_or("exponent overflow")?,
                )
            };
            return out.ok_or_else(domain);
        }
        let a = self.eval(lhs, env)?;
        let b = self.eval(rhs, env)?;
        let out = match op {
            BinOp::Add => a.add(&b),
            BinOp::Sub => {
                if a.key().is_some() && a.key() == b.key() {
                    return lift(Real::int(0));
                }
                a.sub(&b)
            }
            BinOp::Mul => a.mul(&b),
            BinOp::Div => a.div(&b),
            _ => return Err("logical operator in a real-valued term".to_string()),
        };
        out.ok_or_else(domain)
    }

    fn name<T: Field>(&self, path: &Path, env: &Env<T>) -> EvalResult<T> {
        let p = self.cx.p;
        if let Some(role) = path.role_ref() {
            let (owner, arm) = self.role_arm(role)?;
            return self.call_arm(owner, arm, Vec::new());
        }
        if let [seg] = path.segments.as_slice() {
            let n = seg.text.as_str();
            if let Some(v) = env.lookup(n)? {
                return Ok(v.clone());
            }
            if let Some(v) = self.cx.globals.get(n) {
                return lift(v.clone());
            }
            if let Some(t) = self.theory
                && let Some(def) = t.defs.get(n)
            {
                return self.call_def(def, Some(t), Vec::new());
            }
            if let Some(d) = p.defs.get(n) {
                return self.call_def(&d.def, None, Vec::new());
            }
            if let Some(c) = p.conventions.get(n) {
                let ev = Ev {
                    theory: None,
                    owner: None,
                    depth: self.deeper()?,
                    ..*self
                };
                return ev.eval(&c.value, &Env::new());
            }
            if n == "ones" {
                return lift(Real::int(1));
            }
            if n == "pi" {
                return lift(Real::from_interval(Interval::pi()));
            }
        } else if let [t, d] = path.segments.as_slice()
            && let Some(theory) = p.theories.get(&t.text)
            && let Some(def) = theory.defs.get(&d.text)
        {
            return self.call_def(def, Some(theory), Vec::new());
        }
        Err(format!("`{}` {UNBOUND}", path.dotted()))
    }

    fn call<T: Field>(&self, callee: &Path, args: &[Arg], env: &Env<T>) -> EvalResult<T> {
        let p = self.cx.p;
        if let Some(role) = callee.role_ref() {
            let (owner, arm) = self.role_arm(role)?;
            let names: Vec<String> = arm.binders.iter().map(|b| b.text.clone()).collect();
            let vals = self.bind_positional(&names, args, env)?;
            return self.call_arm(owner, arm, vals);
        }
        if let [seg] = callee.segments.as_slice() {
            let n = seg.text.as_str();
            if let Some(t) = self.theory
                && let Some(def) = t.defs.get(n)
            {
                let vals = self.bind_params(&def.params, args, env)?;
                return self.call_def(def, Some(t), vals);
            }
            if let Some(d) = p.defs.get(n) {
                let vals = self.bind_params(&d.def.params, args, env)?;
                return self.call_def(&d.def, None, vals);
            }
            if let Some(value) = radian_literal(n, args, |e| self.eval(e, env)) {
                return value;
            }
            let vals = args
                .iter()
                .map(|a| self.eval(&a.value, env))
                .collect::<EvalResult<Vec<T>>>()?;
            return self.builtin(n, vals);
        }
        if let [t, d] = callee.segments.as_slice()
            && let Some(theory) = p.theories.get(&t.text)
            && let Some(def) = theory.defs.get(&d.text)
        {
            let vals = self.bind_params(&def.params, args, env)?;
            return self.call_def(def, Some(theory), vals);
        }
        Err(format!("`{}` is not callable here", callee.dotted()))
    }

    fn bind_params<T: Field>(
        &self,
        params: &[Param],
        args: &[Arg],
        env: &Env<T>,
    ) -> EvalResult<Vec<(String, T)>> {
        let names: Vec<String> = params.iter().map(|p| p.name.text.clone()).collect();
        self.bind_positional(&names, args, env)
    }

    fn bind_positional<T: Field>(
        &self,
        names: &[String],
        args: &[Arg],
        env: &Env<T>,
    ) -> EvalResult<Vec<(String, T)>> {
        if args.len() != names.len() {
            return Err("argument count does not match the parameters".to_string());
        }
        let mut slots: Vec<Option<T>> = vec![None; names.len()];
        let mut next = 0;
        for arg in args {
            let idx = match &arg.name {
                Some(n) => names
                    .iter()
                    .position(|p| *p == n.text)
                    .ok_or_else(|| format!("no parameter named `{}`", n.text))?,
                None => {
                    while next < slots.len() && slots[next].is_some() {
                        next += 1;
                    }
                    next
                }
            };
            if idx >= slots.len() || slots[idx].is_some() {
                return Err("argument bound twice".to_string());
            }
            slots[idx] = Some(self.eval(&arg.value, env)?);
        }
        Ok(names
            .iter()
            .cloned()
            .zip(slots.into_iter().flatten())
            .collect())
    }

    fn call_key<T: Field>(qual: &str, vals: &[(String, T)]) -> Option<String> {
        let args = vals
            .iter()
            .map(|(_, v)| v.constant().and_then(|c| c.exact().map(q_canonical)))
            .collect::<Option<Vec<String>>>()?;
        Some(format!("{qual}({})", args.join(",")))
    }

    fn deeper(&self) -> EvalResult<u32> {
        if self.depth >= MAX_CALL_DEPTH {
            return Err("call depth exceeded".to_string());
        }
        Ok(self.depth + 1)
    }

    fn call_def<T: Field>(
        &self,
        def: &'e Def,
        theory: Option<&'e ResolvedTheory>,
        vals: Vec<(String, T)>,
    ) -> EvalResult<T> {
        let qual = match theory {
            Some(t) => format!("{}.{}", t.name, def.name.text),
            None => def.name.text.clone(),
        };
        let ev = Ev {
            theory,
            owner: None,
            depth: self.deeper()?,
            ..*self
        };
        ev.keyed_eval(&def.body, Self::call_key(&qual, &vals), vals)
    }

    // Row/cell access is the only implicit row input. Tracking it through nested calls also
    // covers data-dependent branches and failed speculative polynomial evaluations.
    fn keyed_eval<T: Field>(
        &self,
        body: &Expr,
        key: Option<String>,
        vals: Vec<(String, T)>,
    ) -> EvalResult<T> {
        let key = key.map(|k| format!("{k}|{:?}|{}", body.span, self.plan.is_some()));
        if let Some(k) = &key
            && let Some(hit) = T::recall(self.cx, k)
        {
            return Ok(hit);
        }
        let reads = self.cx.row_reads.get();
        let mut out = self.eval(body, &vals.into_iter().collect())?;
        if let Some(k) = key {
            if reads == self.cx.row_reads.get() {
                if out.key().is_none() {
                    out = out.with_key(k.clone());
                }
                out.remember(self.cx, k);
            } else if out.key().is_none() {
                // Keep exact self-cancellation (e.g. f(x) - f(x)) within a single row without sharing across rows.
                out = out.with_key(format!("{k}|row:{:?}", self.row.map(|r| r.index)));
            }
        }
        Ok(out)
    }

    /// The arm that produces a role read in an arm body: the plan's, which lets a theory replace a
    /// role its parent's bridge reads, else the sibling arm of the same bridge or reduction.
    fn role_arm(&self, role: &str) -> EvalResult<(Owner<'e>, &'e Arm)> {
        self.plan
            .and_then(|plan| plan.producer(role))
            .map(|producer| (producer.owner, producer.arm))
            .or_else(|| {
                let owner = self.owner?;
                Some((owner, owner.arm(role)?))
            })
            .ok_or_else(|| format!("role `{role}` has no producer here"))
    }

    /// A bridge arm reads the parameters and defs of the compared theory, which may extend the theory
    /// the bridge was declared for; a reduction arm reads roles only.
    fn call_arm<T: Field>(
        &self,
        owner: Owner<'e>,
        arm: &'e Arm,
        vals: Vec<(String, T)>,
    ) -> EvalResult<T> {
        let key = Self::call_key(&format!("{}.{}", owner.name(), arm.label.dotted()), &vals);
        let ev = Ev {
            theory: self.arm_theory(owner),
            owner: Some(owner),
            depth: self.deeper()?,
            ..*self
        };
        ev.keyed_eval(&arm.body, key, vals)
    }

    fn arm_theory(&self, owner: Owner<'e>) -> Option<&'e ResolvedTheory> {
        match owner {
            Owner::Bridge(bridge) => self
                .plan
                .and_then(|plan| plan.theory)
                .or_else(|| bridge_theory(self.cx.p, bridge)),
            Owner::Reduction(_) => None,
        }
    }

    fn builtin<T: Field>(&self, name: &str, vals: Vec<T>) -> EvalResult<T> {
        let consts = || {
            vals.iter()
                .map(Field::constant)
                .collect::<Option<Vec<Real>>>()
                .ok_or_else(|| format!("`{name}` needs constant arguments"))
        };
        let out = match (name, vals.as_slice()) {
            (name, [x]) if Elementary::named(name).is_some() => {
                let op = Elementary::named(name).expect("elementary function");
                if let Some(q) = x.constant().and_then(|v| op.exact_value(v.exact()?)) {
                    return lift(Real::Exact(q));
                }
                let rad = Real::int(1).scale_unit(&unit_symbol_scale("rad").expect("radian scale"));
                if op.inverse() {
                    x.elementary(op).and_then(|v| v.mul(&T::lift(&rad)?))
                } else if !op.circular() {
                    x.elementary(op)
                } else {
                    x.div(&T::lift(&rad).ok_or_else(domain)?)
                        .and_then(|v| v.elementary(op))
                }
            }
            ("sqrt", [x]) => x.pow_rat(1, 2),
            ("exp", [x]) => x.exp(),
            ("ln", [x]) => x.ln(),
            ("log10", [x]) => {
                let ten = T::lift(&Real::int(10)).ok_or_else(domain)?;
                x.ln().and_then(|l| l.div(&ten.ln()?))
            }
            ("abs", [x]) => x.abs(),
            ("min", [_, _]) => {
                let c = consts()?;
                T::lift(&c[0].min(&c[1]))
            }
            ("max", [_, _]) => {
                let c = consts()?;
                T::lift(&c[0].max(&c[1]))
            }
            ("mod", [_, _]) => {
                let c = consts()?;
                match (c[0].exact(), c[1].exact()) {
                    (Some(a), Some(m)) => q_mod(a, m).and_then(|r| T::lift(&Real::Exact(r))),
                    _ => None,
                }
            }
            _ => return Err(format!("`{name}` is not an evaluable function")),
        };
        out.ok_or_else(domain)
    }

    fn fold<T: Field>(
        &self,
        op: &Path,
        var: &str,
        over: &Expr,
        body: &Expr,
        env: &Env<T>,
    ) -> EvalResult<T> {
        if op.dotted() != "integral" {
            return Err(format!("`{}` folds are not evaluable here", op.dotted()));
        }
        let ExprKind::Call { callee, args } = &over.kind else {
            return Err("integrals run over `range(a, b)`".to_string());
        };
        let [a, b] = args.as_slice() else {
            return Err("integrals run over `range(a, b)`".to_string());
        };
        if callee.dotted() != "range" {
            return Err("integrals run over `range(a, b)`".to_string());
        }
        let bound = |e: &Expr| {
            self.eval(e, env)?
                .constant()
                .and_then(|c| c.exact().cloned())
                .ok_or_else(|| "integration limits must be exact".to_string())
        };
        let (lo, hi) = (bound(&a.value)?, bound(&b.value)?);

        let id = self.cx.fresh_var();
        let menv = env.map(Field::as_mpoly);
        if let Some(mut menv) = menv {
            menv.insert(var.to_string(), MPoly::var(id));
            if let Ok(poly) = self.eval::<MPoly>(body, &menv)
                && let Some(out) = poly.integrate(id, &lo, &hi).and_then(T::from_mpoly)
            {
                return Ok(out);
            }
        }

        let jenv = env
            .map(|v| BJet::lift(&v.constant()?))
            .ok_or("a nested integral depends non-polynomially on an outer variable")?;
        let scalar_env = env
            .map(|v| Some(V::new(v.constant()?)))
            .ok_or_else(domain)?;
        let target = QuadTolerance::standard();
        let ev = *self;
        let integrate_seg = |a_pt: &Q, b_pt: &Q| {
            quadrature(
                a_pt,
                b_pt,
                8,
                &target,
                &|x| {
                    let mut e = scalar_env.clone();
                    e.insert(var.to_string(), V::new(Real::from_interval(x)));
                    ev.real(body, &e).ok().map(|v| v.iv())
                },
                &|j| {
                    let mut e = jenv.clone();
                    e.insert(var.to_string(), Box::new(j));
                    ev.eval::<BJet>(body, &e).ok().map(|b| *b)
                },
            )
            .ok_or_else(|| "certified quadrature failed".to_string())
        };

        // Reuse cumulative segments `[0, hi]` when `lo == 0` and `hi >= 0` with exact captured bindings.
        let bindings = (lo.is_zero() && !hi.is_negative() && env.delayed.is_empty())
            .then(|| {
                env.values
                    .iter()
                    .filter(|(k, _)| k.as_str() != var && body.reads(k))
                    .map(|(k, v)| Some((k.clone(), q_canonical(v.constant()?.exact()?))))
                    .collect::<Option<Vec<_>>>()
            })
            .flatten();
        let iv = if let Some(bindings) = bindings {
            let context = format!(
                "{:?}|{:?}|{}|{}|{}",
                self.theory.map(|t| &t.name),
                self.owner.map(|o| o.name()),
                self.plan.is_some(),
                var,
                crate::syntax::parser::dump_expr(body)
            );
            let key = (body.span, bindings, context);
            let previous = self
                .cx
                .integrals
                .borrow()
                .get(&key)
                .and_then(|t| t.range(..=&hi).next_back())
                .map(|(z, v)| (z.clone(), v.clone()));
            let (start, prefix) = previous.unwrap_or_else(|| (q_zero(), Interval::from_int(0)));
            if start == hi {
                prefix
            } else {
                let reads = self.cx.row_reads.get();
                let sum = prefix.add(&integrate_seg(&start, &hi)?);
                if reads == self.cx.row_reads.get() {
                    self.cx
                        .integrals
                        .borrow_mut()
                        .entry(key)
                        .or_default()
                        .insert(hi, sum.clone());
                }
                sum
            }
        } else {
            integrate_seg(&lo, &hi)?
        };
        lift(Real::from_interval(iv))
    }

    fn cell(&self, base: &Expr, column: &str) -> EvalResult<Real> {
        self.cx.row_reads.set(self.cx.row_reads.get() + 1);
        let ExprKind::Name(path) = &base.kind else {
            return Err("only artifact columns can be indexed".to_string());
        };
        let name = path.dotted();
        let Some(LoadedArtifact::Table(table, _)) = self.cx.arts.get(&name) else {
            return Err(format!("`{name}` {UNBOUND}"));
        };
        let Some(row) = self.row else {
            return Err(format!("`{name}[\"{column}\"]` {NO_ROW}"));
        };
        let index = row
            .index
            .ok_or_else(|| format!("`{name}[\"{column}\"]` {NO_ROW}"))?;
        let raw = table
            .rows
            .get(index)
            .and_then(|r| r.values.get(column))
            .ok_or_else(|| format!("`{name}` has no cell `{column}` in row {index}"))?;
        let q = q_from_str(raw).ok_or_else(|| format!("cell `{raw}` is not a number"))?;
        let scale = match &row.coord {
            Some(c) if c.name == column => &c.unit_scale,
            _ => self.cell_scale,
        };
        Ok(Real::Exact(q).scale_unit(scale))
    }

    fn truth(&self, e: &Expr, env: &Env<V>) -> EvalResult<Option<bool>> {
        match &e.kind {
            ExprKind::Chain { first, links } => {
                let mut lhs = self.real(first, env)?;
                let mut acc = Some(true);
                for (op, rhs) in links {
                    let r = self.real(rhs, env)?;
                    acc = and3(acc, cmp3(*op, &lhs, &r));
                    lhs = r;
                }
                Ok(acc)
            }
            ExprKind::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } => Ok(and3(self.truth(lhs, env)?, self.truth(rhs, env)?)),
            ExprKind::Binary {
                op: BinOp::Or,
                lhs,
                rhs,
            } => Ok(or3(self.truth(lhs, env)?, self.truth(rhs, env)?)),
            ExprKind::Unary {
                op: UnOp::Not,
                operand,
            } => Ok(self.truth(operand, env)?.map(|b| !b)),
            _ => Err("expression is not a predicate".to_string()),
        }
    }
}

/// Exact per-row slope of an affine transform `var => body`, or `None` when the body is not affine.
fn transform_slope(ev: &Ev<'_>, var: &str, body: &Expr) -> Option<Q> {
    let id = ev.cx.fresh_var();
    let pc = ev.cell_scale.pc_pow;
    let env = Env::from([(var.to_string(), MPoly::var_pc(id, pc))]);
    let poly = ev.eval::<MPoly>(body, &env).ok()?;
    if poly.pc().is_some_and(|p| p != pc) {
        return None;
    }
    poly.affine_in(id).map(|(_, slope)| slope)
}

fn lift<T: Field>(x: Real) -> EvalResult<T> {
    T::lift(&x).ok_or_else(domain)
}

const UNBOUND: &str = "has no value in this comparison";
const NO_ROW: &str = "needs a vector row of a table";

/// An evaluation error that only says a name or table cell is outside this record, not a domain failure.
fn is_unbound(err: &str) -> bool {
    err.ends_with(UNBOUND) || err.ends_with(NO_ROW)
}

fn domain() -> String {
    "operation outside its domain in this evaluation".to_string()
}

// ---------------------------------------------------------------------------
// Observables, units, coordinates
// ---------------------------------------------------------------------------

fn type_args(ty: &Type) -> Option<(&str, &TypeArg, &TypeArg)> {
    let Type::Named { name, args, .. } = ty else {
        return None;
    };
    let [first, unit] = args.as_slice() else {
        return None;
    };
    Some((name.text.as_str(), first, unit))
}

fn vector_axes(obs: &ResolvedObservable) -> Option<String> {
    match type_args(&obs.ty)? {
        ("Vector", TypeArg::Name(axes), _) => Some(axes.dotted()),
        _ => None,
    }
}

fn scalar_role(obs: &ResolvedObservable) -> Option<String> {
    match type_args(&obs.ty)? {
        ("Scalar", TypeArg::Name(role), _) => Some(role.dotted()),
        _ => None,
    }
}

fn type_arg_dim(arg: &TypeArg) -> Option<DimRatVec> {
    match arg {
        TypeArg::Unit(u) => DimRatVec::from_unit_expr(u),
        TypeArg::Name(p) if p.dotted() == "Dimensionless" => Some(DimRatVec::ZERO),
        TypeArg::Name(_) => None,
    }
}

fn observable_unit(obs: &ResolvedObservable) -> Result<(UnitScale, String), String> {
    match type_args(&obs.ty).map(|(_, _, u)| u) {
        Some(TypeArg::Unit(u)) => {
            let scale = unit_scale(u).ok_or("observable unit has no SI scale")?;
            let mut num = Vec::new();
            let mut den = Vec::new();
            for (id, e) in &u.factors {
                let side = if *e < 0 { &mut den } else { &mut num };
                let p = e.unsigned_abs();
                side.push(if p == 1 {
                    id.text.clone()
                } else {
                    format!("{}^{p}", id.text)
                });
            }
            let mut text = if num.is_empty() {
                "1".to_string()
            } else {
                num.join("*")
            };
            for d in den {
                text.push('/');
                text.push_str(&d);
            }
            Ok((scale, text))
        }
        _ => Ok((UnitScale::one(), "1".to_string())),
    }
}

fn parse_unit_text(text: &str) -> Option<UnitScale> {
    let text = text.trim();
    if text.is_empty() || text == "1" {
        return Some(UnitScale::one());
    }
    let mut acc = UnitScale::one();
    for (i, part) in text.split('/').enumerate() {
        for factor in part.split('*') {
            let (sym, exp) = match factor.split_once('^') {
                Some((s, e)) => (
                    s.trim(),
                    e.trim()
                        .parse::<i32>()
                        .ok()
                        .filter(|e| e.unsigned_abs() <= MAX_EXPONENT)?,
                ),
                None => (factor.trim(), 1),
            };
            if sym == "1" {
                continue;
            }
            let s = unit_symbol_scale(sym)?.pow(if i == 0 { exp } else { -exp })?;
            acc = acc.mul(&s)?;
        }
    }
    Some(acc)
}

fn parse_coordinate(text: &str) -> Option<Coord> {
    let (name, rest) = text.split_once('=')?;
    let rest = rest.trim();
    let bytes = rest.as_bytes();
    let mut end = 0;
    while end < bytes.len() {
        let c = bytes[end];
        let exp_start = (c == b'e' || c == b'E')
            && bytes
                .get(end + 1)
                .is_some_and(|n| n.is_ascii_digit() || *n == b'-' || *n == b'+');
        if c.is_ascii_digit() || c == b'.' || ((c == b'-' || c == b'+') && end == 0) {
            end += 1;
        } else if exp_start {
            end += 2;
        } else {
            break;
        }
    }
    let value = q_from_str(&rest[..end])?;
    let unit_scale = parse_unit_text(&rest[end..])?;
    Some(Coord {
        name: name.trim().to_string(),
        value_si: Real::Exact(value).scale_unit(&unit_scale),
        unit_scale,
    })
}

fn visit_names<'x>(e: &'x Expr, f: &mut impl FnMut(&'x Path)) {
    crate::syntax::ast::free_names(e, &mut Vec::new(), &mut |path, _| f(path));
}

fn named_arg<'x>(args: &'x [Arg], name: &str) -> Option<&'x Expr> {
    args.iter()
        .find(|a| a.name.as_ref().is_some_and(|n| n.text == name))
        .map(|a| &a.value)
}

/// `abs(delta) <= B` (or `< B`): returns `None` for an unbounded `B = inf`.
fn bounded_limit(bound: &Expr) -> Result<Option<&Expr>, String> {
    let ExprKind::Chain { first, links } = &bound.kind else {
        return Err("bounded stages declare `abs(delta) <= bound`".to_string());
    };
    let is_abs_delta = matches!(&first.kind, ExprKind::Call { callee, args }
        if callee.dotted() == "abs"
            && matches!(args.as_slice(), [a] if matches!(&a.value.kind, ExprKind::Name(p) if p.dotted() == "delta")));
    match links.as_slice() {
        [(CmpOp::Le | CmpOp::Lt, rhs)] if is_abs_delta => {
            if matches!(&rhs.kind, ExprKind::Name(p) if p.dotted() == "inf") {
                Ok(None)
            } else {
                Ok(Some(rhs))
            }
        }
        _ => Err("bounded stages declare `abs(delta) <= bound`".to_string()),
    }
}

fn report(q: &Q, up: bool) -> String {
    if q.denom().bits() <= REPORT_BITS as u64 && q.numer().bits() <= 96 {
        return q_canonical(q);
    }
    let scale = BigInt::one() << REPORT_BITS;
    let s = q * Q::from_integer(scale.clone());
    let n = if up { s.ceil() } else { s.floor() }.to_integer();
    q_canonical(&Q::new(n, scale))
}

/// `a / b` exactly: units that differ by a power of the parsec are related only transcendentally.
fn unit_ratio(a: &UnitScale, b: &UnitScale) -> Run<Q> {
    a.ratio(b).ok_or_else(|| {
        Halt::Failed(
            "the units differ by a transcendental parsec factor and cannot be converted exactly"
                .to_string(),
        )
    })
}

fn real_text(x: &Real) -> String {
    match x {
        Real::Exact(q) => q_canonical(q),
        other => {
            let iv = other.iv();
            format!("[{}, {}]", report(&iv.lo, false), report(&iv.hi, true))
        }
    }
}

// ---------------------------------------------------------------------------
// Kernel
// ---------------------------------------------------------------------------

enum Halt {
    Blocked(RefusalReason, Option<String>, String),
    Failed(String),
}

type Run<T> = Result<T, Halt>;

impl From<String> for Halt {
    fn from(s: String) -> Self {
        Halt::Failed(s)
    }
}

fn failed<T>(msg: impl Into<String>) -> Run<T> {
    Err(Halt::Failed(msg.into()))
}

enum Model<'a> {
    Observable(&'a ResolvedObservable),
    /// A theory or a bridge, read through the arm its plan gives every role.
    Plan(&'a Plan<'a>),
    Bound {
        cond: &'a ResolvedCondition,
        args: &'a [Arg],
    },
}

enum Noise {
    Absent,
    Sigma(Vec<Real>),
    Cov(Vec<Vec<Q>>, String),
    Null { p_value: Real },
    Limit,
}

struct BoxTerm {
    /// Canonical pooling symbol: `module::name` for a shared systematic, private to one observable otherwise.
    key: String,
    label: String,
    bound: Option<Q>,
    weights: Vec<Q>,
}

struct ObsRun {
    name: String,
    scale: UnitScale,
    unit: String,
    rows: Vec<RowCtx>,
    axis_sha: Option<String>,
    value_sha: Option<String>,
    conditioning: Vec<String>,
    vals: Vec<Real>,
    selected: Vec<usize>,
    noise: Noise,
    /// Per canonical nuisance, the response of every row to one prior standard deviation, in row units.
    shared: Vec<(String, Vec<Q>)>,
    boxes: Vec<BoxTerm>,
    pending: Vec<(SelectMode, Expr)>,
    /// Per primitive noisy observable, the loadings of every row on its noise and that noise's covariance.
    prims: BTreeMap<String, Primitive>,
}

#[derive(Clone)]
struct Primitive {
    loadings: Vec<Vec<Q>>,
    cov: Vec<Vec<Q>>,
}

/// A model's prediction on every row of an observation, with the model's own systematics in row units.
struct Prediction {
    vals: Vec<Real>,
    cov: Vec<Vec<Q>>,
    shared: Vec<(String, Vec<Q>)>,
    boxes: Vec<BoxTerm>,
}

impl ObsRun {
    /// Pushes earlier systematic responses and noise through an affine transform with per-row slopes.
    fn rescale(&mut self, slopes: &[Q]) -> Run<()> {
        for bx in &mut self.boxes {
            for (w, a) in bx.weights.iter_mut().zip(slopes) {
                *w *= a;
            }
        }
        for (_, col) in &mut self.shared {
            for (w, a) in col.iter_mut().zip(slopes) {
                *w *= a;
            }
        }
        for prim in self.prims.values_mut() {
            for (row, a) in prim.loadings.iter_mut().zip(slopes) {
                for w in row {
                    *w *= a;
                }
            }
        }
        match &mut self.noise {
            Noise::Absent => {}
            Noise::Sigma(sig) => {
                for (s, a) in sig.iter_mut().zip(slopes) {
                    *s = s.scale(&a.abs());
                }
            }
            Noise::Cov(entries, _) => {
                for (row, a) in entries.iter_mut().zip(slopes) {
                    for (c, b) in row.iter_mut().zip(slopes) {
                        *c *= a * b;
                    }
                }
            }
            Noise::Null { .. } | Noise::Limit => {
                if slopes.iter().any(|a| !a.is_one()) {
                    return failed(format!(
                        "the published test on `{}` cannot be pushed through a rescaling transform",
                        self.name
                    ));
                }
            }
        }
        Ok(())
    }

    fn active_box(&self) -> Option<&BoxTerm> {
        self.boxes.iter().find(|b| {
            !b.bound.as_ref().is_some_and(Zero::is_zero)
                && self.selected.iter().any(|&i| !b.weights[i].is_zero())
        })
    }
}

struct Chi2 {
    value: Real,
    systematics: Option<Vec<String>>,
}

struct Kernel<'a> {
    prog: &'a ElaboratedProgram,
    p: &'a ResolvedProgram,
    cmp: &'a ResolvedCompare,
    measures: BTreeMap<String, String>,
    bridge_id: Option<String>,
}

impl<'a> Kernel<'a> {
    /// The pooling key of a top-level symbol: its defining module and original name, so an
    /// imported alias pools with the symbol it renames.
    fn canonical(&self, name: &str) -> String {
        match self.p.symbol_origins.get(name) {
            Some((module, orig)) => format!("{module}::{orig}"),
            None => name.to_string(),
        }
    }

    /// Observables an observable's `value` reads, transitively.
    fn upstream_closure(&self, obs: &ResolvedObservable) -> Vec<&'a ResolvedObservable> {
        let mut out: Vec<&'a ResolvedObservable> = Vec::new();
        let mut todo = vec![obs.name.clone()];
        let mut seen = BTreeSet::new();
        while let Some(name) = todo.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let Some(o) = self.p.observables.get(&name) else {
                continue;
            };
            if o.name != obs.name {
                out.push(o);
            }
            for stage in &o.stages {
                if let Stage::Value(e) = &stage.node {
                    todo.extend(self.value_upstreams(e).iter().map(|u| u.name.clone()));
                }
            }
        }
        out
    }

    /// Observables an observable descends from through `value`, `derived from`, `def`, `convention`,
    /// `theory`, `bridge`, `claim`, or `compare`, transitively.
    fn lineage_closure(&self, obs: &ResolvedObservable) -> Vec<&'a ResolvedObservable> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for target in lineage(self.p, Some(&self.prog.axes_roles), &[&obs.name]) {
            if let Target::Node(Node::Observable(name)) = target
                && name != obs.name
                && seen.insert(name.clone())
                && let Some(o) = self.p.observables.get(&name)
            {
                out.push(o);
            }
        }
        out
    }

    fn validity_premises(obs: &ResolvedObservable) -> Vec<&Expr> {
        obs.stages
            .iter()
            .filter_map(|s| match &s.node {
                Stage::Conditioned {
                    valid_when: Some(e),
                    ..
                } => Some(e),
                _ => None,
            })
            .collect()
    }

    /// Whether the observable or any observable it stacks or descends from declares a `valid when` premise.
    fn has_validity_premises(&self, obs: &ResolvedObservable) -> bool {
        std::iter::once(obs)
            .chain(self.lineage_closure(obs))
            .any(|o| !Self::validity_premises(o).is_empty())
    }

    /// Whether a covariate mask reads the measured outcome: `x`, or any table column (or whole table)
    /// that the observable's `value`, or any `value` it stacks, also reads (including through defs or
    /// second artifact declarations pinned to the same bytes). Such a selection is not ignorable.
    fn masks_on_outcome(&self, obs: &ResolvedObservable, predicate: &Expr) -> bool {
        let p = self.p;
        let mut reads_x = false;
        free_names(predicate, &mut Vec::new(), &mut |path, _| {
            if resolve_global(p, &path.dotted()).is_none() && path.dotted() == "x" {
                reads_x = true;
            }
        });
        if reads_x {
            return true;
        }
        let masked = expr_data_leaves(self.prog, predicate, &[]);
        if masked.is_empty() {
            return false;
        }
        let mut measured = BTreeSet::new();
        for o in std::iter::once(obs).chain(self.upstream_closure(obs)) {
            for stage in &o.stages {
                if let Stage::Value(e) = &stage.node {
                    measured.extend(expr_data_leaves(self.prog, e, &[]).into_keys());
                }
            }
        }
        masked
            .keys()
            .any(|m| measured.iter().any(|v| m.overlaps(v)))
    }

    fn value_upstreams(&self, e: &Expr) -> Vec<&'a ResolvedObservable> {
        let p = self.p;
        let mut out: Vec<&'a ResolvedObservable> = Vec::new();
        free_names(e, &mut Vec::new(), &mut |path, _| {
            if let [seg] = path.segments.as_slice()
                && let Some(o) = p.observables.get(&seg.text)
                && !out.iter().any(|x| x.name == o.name)
            {
                out.push(o);
            }
        });
        out
    }
    fn method(&self) -> &str {
        self.cmp.method.name.text.as_str()
    }

    fn put(&mut self, key: &str, x: &Real) {
        match x {
            Real::Exact(q) => {
                self.measures.insert(key.to_string(), q_canonical(q));
            }
            other => {
                let iv = other.iv();
                self.measures
                    .insert(format!("{key}.lo"), report(&iv.lo, false));
                self.measures
                    .insert(format!("{key}.hi"), report(&iv.hi, true));
            }
        }
    }

    fn accepts(&self) -> Vec<&'a Expr> {
        self.cmp
            .judges
            .iter()
            .filter_map(|j| match &j.node {
                Judge::Accept(e) => Some(e),
                _ => None,
            })
            .collect()
    }

    /// Assumptions the observations and the model already carry on their own.
    fn own_assumptions(
        &self,
        observed: &[&ResolvedObservable],
        planned: &Planned<'_>,
    ) -> BTreeSet<String> {
        let mut own = self.model_premises();
        self.add_plan_grants(planned, &mut own);
        for obs in observed {
            for stage in &obs.stages {
                match &stage.node {
                    Stage::Noise { assuming, .. } => own.extend(assuming.iter().map(Path::dotted)),
                    Stage::Assuming(paths) => own.extend(paths.iter().map(Path::dotted)),
                    Stage::Conditioned { requires, .. } => {
                        own.extend(requires.iter().map(Path::dotted));
                    }
                    Stage::Shared { nuisance, .. } => {
                        if let Some(n) = self.p.nuisances.get(&nuisance.dotted()) {
                            own.extend(n.assuming.iter().map(Path::dotted));
                        }
                        if let Some(b) = self.p.bounded.get(&nuisance.dotted()) {
                            own.extend(b.assuming.iter().map(Path::dotted));
                        }
                    }
                    _ => {}
                }
            }
        }
        own
    }

    /// A latent truncation is ignorable for a plain Gaussian bound only under a statistical premise the
    /// comparison itself adds on top of everything the observation and model already assume.
    fn declares_ignorable_selection(
        &self,
        observed: &[&ResolvedObservable],
        planned: &Planned<'_>,
    ) -> bool {
        let own = self.own_assumptions(observed, planned);
        self.cmp.judges.iter().any(|j| match &j.node {
            Judge::Assuming(paths) => paths.iter().any(|path| {
                let id = path.dotted();
                !own.contains(&id)
                    && self
                        .p
                        .assumptions
                        .get(&id)
                        .is_some_and(|a| a.kind == AssumptionKind::StatisticalModel)
            }),
            _ => false,
        })
    }

    fn run(&mut self, planned: &'a Planned<'a>) -> Run<Outcome> {
        let observed = self
            .cmp
            .observed
            .iter()
            .map(|path| {
                self.p.observables.get(&path.dotted()).ok_or_else(|| {
                    Halt::Failed(format!("`{}` is not an observable", path.dotted()))
                })
            })
            .collect::<Run<Vec<_>>>()?;
        self.gate_assets(&observed, planned)?;
        self.gate_joint()?;
        if let Some(detail) = detect_circular_calibration(self.prog, self.cmp) {
            return Err(Halt::Blocked(
                RefusalReason::CircularCalibration,
                None,
                detail,
            ));
        }
        if let Some(detail) = detect_aliased_data_leaves(self.prog, self.cmp) {
            return Err(Halt::Blocked(
                RefusalReason::UnknownDatasetDependence,
                None,
                detail,
            ));
        }
        self.gate_conditioning(&observed, planned)?;
        let model = self.resolve_model(&observed, planned)?;
        let ctx = self.context()?;
        self.gate_axes(&observed, &model)?;
        let runs = observed
            .iter()
            .map(|obs| self.forward(&ctx, obs, true))
            .collect::<Run<Vec<_>>>()?;
        self.gate_selection(&observed, &runs, planned)?;
        match self.method() {
            "gaussian_ldlt" | "bounded_gaussian" => self.gaussian(&ctx, &runs, &model),
            "gaussian_bound" | "postselected_bound" | "published_null_test" => {
                self.bound(&ctx, &runs, &model)
            }
            "exclusion_contour" => self.exclusion(&ctx, &runs, &model),
            other => failed(format!("`{other}` is not a comparison kernel")),
        }
    }

    // -- gates ---------------------------------------------------------------

    fn model_observables(&self) -> Vec<&'a ResolvedObservable> {
        let mut out = Vec::new();
        let mut push = |e: &Expr| {
            if let ExprKind::Name(p) = &e.kind
                && let Some(o) = self.p.observables.get(&p.dotted())
            {
                out.push(o);
            }
        };
        match &self.cmp.model.kind {
            ExprKind::Call { callee, args } if callee.dotted() == "joint" => {
                args.iter().for_each(|a| push(&a.value));
            }
            _ => push(&self.cmp.model),
        }
        out
    }

    fn observable_artifacts(&self, obs: &ResolvedObservable, out: &mut Vec<String>) {
        let p = self.p;
        if let Some(axes) = vector_axes(obs) {
            out.push(axes);
        }
        let refs = |e: &Expr, out: &mut Vec<String>| {
            visit_names(e, &mut |path| {
                let n = path.dotted();
                if p.artifacts.contains_key(&n) {
                    out.push(n);
                }
            });
        };
        let order = |s: &Stage| match s {
            Stage::Value(_) => 0,
            Stage::Noise { .. } => 1,
            _ => 2,
        };
        let mut stages: Vec<&Stage> = obs.stages.iter().map(|s| &s.node).collect();
        stages.sort_by_key(|s| order(s));
        for stage in stages {
            match stage {
                Stage::Value(e) => refs(e, out),
                Stage::Noise { model, .. } => refs(model, out),
                Stage::Transform { body, .. } => refs(body, out),
                Stage::Shared { along, .. } => refs(along, out),
                Stage::Bounded { bound, along, .. } => {
                    refs(bound, out);
                    refs(along, out);
                }
                Stage::Select { predicate, .. } => refs(predicate, out),
                _ => {}
            }
        }
    }

    /// Artifacts reached from `e` through the defs and theory defs it calls, in the order a
    /// depth-first walk meets them, found on an explicit stack. A role an arm reads is produced by
    /// another arm of the plan, which is walked in its own right.
    fn expr_artifacts<'x>(
        &self,
        e: &'x Expr,
        theory: Option<&'x ResolvedTheory>,
        seen: &mut BTreeSet<String>,
        out: &mut Vec<String>,
    ) where
        'a: 'x,
    {
        enum Work<'x> {
            Expr(&'x Expr, Option<&'x ResolvedTheory>),
            Artifact(String),
            Body(String, &'x Expr, Option<&'x ResolvedTheory>),
        }
        let p = self.p;
        let mut stack = vec![Work::Expr(e, theory)];
        while let Some(work) = stack.pop() {
            let (e, theory) = match work {
                Work::Artifact(name) => {
                    out.push(name);
                    continue;
                }
                Work::Body(key, body, theory) => {
                    if seen.insert(key) {
                        stack.push(Work::Expr(body, theory));
                    }
                    continue;
                }
                Work::Expr(e, theory) => (e, theory),
            };
            let mut paths: Vec<&'x Path> = Vec::new();
            visit_names(e, &mut |path| paths.push(path));
            let mut next = Vec::new();
            for path in paths {
                let d = path.dotted();
                if p.artifacts.contains_key(&d) {
                    next.push(Work::Artifact(d));
                    continue;
                }
                match path.segments.as_slice() {
                    [seg] => {
                        let n = seg.text.as_str();
                        if let Some(t) = theory
                            && let Some(def) = t.defs.get(n)
                        {
                            next.push(Work::Body(format!("{}.{n}", t.name), &def.body, Some(t)));
                        } else if let Some(def) = p.defs.get(n) {
                            next.push(Work::Body(n.to_string(), &def.def.body, None));
                        }
                    }
                    [t, d] => {
                        if let Some(theory) = p.theories.get(&t.text)
                            && let Some(def) = theory.defs.get(&d.text)
                        {
                            let key = format!("{}.{}", t.text, d.text);
                            next.push(Work::Body(key, &def.body, Some(theory)));
                        }
                    }
                    _ => {}
                }
            }
            stack.extend(next.into_iter().rev());
        }
    }

    fn gate_assets(&self, observed: &[&'a ResolvedObservable], planned: &Planned<'_>) -> Run<()> {
        let mut names = Vec::new();
        let fiducials = observed.iter().filter_map(|o| self.fiducial_of(o));
        let direct: Vec<&'a ResolvedObservable> = observed
            .iter()
            .copied()
            .chain(self.model_observables())
            .chain(fiducials)
            .collect();
        let upstream: Vec<&'a ResolvedObservable> = direct
            .iter()
            .flat_map(|o| self.upstream_closure(o))
            .collect();
        for obs in direct.iter().chain(&upstream) {
            self.observable_artifacts(obs, &mut names);
        }
        let mut seen = BTreeSet::new();
        if let Some(Ok(plan)) = planned {
            for owner in plan.owners() {
                let theory = match owner {
                    Owner::Bridge(_) => plan.theory,
                    Owner::Reduction(_) => None,
                };
                for arm in plan.arms_of(owner) {
                    self.expr_artifacts(&arm.body, theory, &mut seen, &mut names);
                }
            }
        }
        self.expr_artifacts(&self.cmp.model, None, &mut seen, &mut names);
        let mut seen = BTreeSet::new();
        for name in names {
            if !seen.insert(name.clone()) {
                continue;
            }
            let usable = matches!(
                self.prog.artifacts.get(&name),
                Some(
                    LoadedArtifact::Axes(..)
                        | LoadedArtifact::Table(..)
                        | LoadedArtifact::Matrix(..)
                )
            );
            if !usable {
                let state = match self.prog.artifacts.get(&name) {
                    Some(LoadedArtifact::HashHole) => "is not pinned in the lockfile",
                    Some(LoadedArtifact::MissingBytes { .. }) => {
                        "is pinned but its bytes are absent"
                    }
                    Some(_) => "did not load",
                    None => "has no pinned bytes",
                };
                return Err(Halt::Blocked(
                    RefusalReason::MissingAsset,
                    Some(name.clone()),
                    format!("artifact `{name}` {state}"),
                ));
            }
        }
        Ok(())
    }

    fn gate_joint(&self) -> Run<()> {
        if let ExprKind::Call { callee, args } = &self.cmp.model.kind
            && callee.dotted() == "joint"
            && args.len() >= 2
        {
            return Err(Halt::Blocked(
                RefusalReason::UnknownDatasetDependence,
                None,
                format!(
                    "{} alternative models share one observation and no cross-dependence is declared",
                    args.len()
                ),
            ));
        }
        Ok(())
    }

    fn model_premises(&self) -> BTreeSet<String> {
        let p = self.p;
        let mut out = BTreeSet::new();
        let theory = |name: &str, out: &mut BTreeSet<String>| {
            if let Some(t) = p.theories.get(name) {
                out.extend(t.grants.iter().map(Path::dotted));
            }
        };
        visit_names(&self.cmp.model, &mut |path| {
            let d = path.dotted();
            if let Some(b) = p.bridges.get(&d) {
                if let Some(t) = bridge_theory(p, b) {
                    out.extend(t.grants.iter().map(Path::dotted));
                }
            } else if p.theories.contains_key(&d) {
                theory(&d, &mut out);
            } else if let Some(o) = p.observables.get(&d) {
                for s in &o.stages {
                    match &s.node {
                        Stage::Conditioned { requires, .. } => {
                            out.extend(requires.iter().map(Path::dotted));
                        }
                        Stage::Assuming(paths) => out.extend(paths.iter().map(Path::dotted)),
                        _ => {}
                    }
                }
            } else if let Some(first) = path.segments.first() {
                theory(&first.text, &mut out);
            }
        });
        out
    }

    fn add_plan_grants(&self, planned: &Planned<'_>, out: &mut BTreeSet<String>) {
        let p = self.p;
        match planned {
            Some(Ok(plan)) => out.extend(plan.grants().into_iter().map(|(g, _)| g.dotted())),
            // The comparison is refused for its bridge; conditioning is refused first only when no
            // bridge of the theory and no reduction could have granted the requirement.
            Some(Err(_)) => match model_ref(p, self.cmp) {
                Some(ModelRef::Theory(t)) => {
                    for level in p.theory_chain(t) {
                        for b in bridges_of(p, level) {
                            out.extend(b.grants.iter().map(Path::dotted));
                        }
                    }
                    for r in p.reductions.values() {
                        out.extend(r.grants.iter().map(Path::dotted));
                    }
                }
                Some(ModelRef::Bridge(b)) => out.extend(b.grants.iter().map(Path::dotted)),
                None => {}
            },
            None => {}
        }
    }

    fn gate_conditioning(
        &self,
        observed: &[&'a ResolvedObservable],
        planned: &Planned<'_>,
    ) -> Run<()> {
        let p = self.p;
        let mut granted = self.model_premises();
        for j in &self.cmp.judges {
            if let Judge::Assuming(paths) = &j.node {
                granted.extend(paths.iter().map(Path::dotted));
            }
        }
        if let Some(Ok(plan)) = planned
            && let Some((rule, missing)) = plan.missing_requirement(&granted)
        {
            return Err(Halt::Blocked(
                RefusalReason::IncompatibleConditioning,
                Some(missing.clone()),
                format!(
                    "rule `{rule}` requires `{missing}` from its inputs, the theory, or the comparison"
                ),
            ));
        }
        self.add_plan_grants(planned, &mut granted);
        let ontology = |path: &&Path| {
            p.assumptions
                .get(&path.dotted())
                .is_some_and(|a| a.kind == AssumptionKind::PhysicalOntology)
        };
        let judged = |judges: &'a [crate::syntax::span::Spanned<Judge>]| -> Vec<&'a Path> {
            judges
                .iter()
                .flat_map(|j| match &j.node {
                    Judge::Assuming(paths) => paths.as_slice(),
                    _ => &[],
                })
                .filter(ontology)
                .collect()
        };
        let roots: Vec<&str> = observed.iter().map(|o| o.name.as_str()).collect();
        for target in lineage(p, Some(&self.prog.axes_roles), &roots) {
            let (what, carried): (String, Vec<&Path>) = match &target {
                Target::Node(Node::Observable(name)) => {
                    let obs = &p.observables[name];
                    for stage in &obs.stages {
                        let Stage::Conditioned { on, requires, .. } = &stage.node else {
                            continue;
                        };
                        if let Some(req) = requires.iter().find(|r| !granted.contains(&r.dotted()))
                        {
                            let req = req.dotted();
                            return Err(Halt::Blocked(
                                RefusalReason::IncompatibleConditioning,
                                Some(req.clone()),
                                format!(
                                    "`{}` is conditioned on `{}` requiring `{req}`, which the model does not grant",
                                    obs.name, on.text
                                ),
                            ));
                        }
                    }
                    if roots.contains(&name.as_str()) {
                        continue;
                    }
                    let carried = obs
                        .stages
                        .iter()
                        .flat_map(|stage| match &stage.node {
                            Stage::Assuming(paths)
                            | Stage::Noise {
                                assuming: paths, ..
                            } => paths.iter().collect::<Vec<_>>(),
                            Stage::Shared { nuisance, .. } => p
                                .nuisances
                                .get(&nuisance.dotted())
                                .map(|n| n.assuming.as_slice())
                                .or_else(|| {
                                    p.bounded
                                        .get(&nuisance.dotted())
                                        .map(|b| b.assuming.as_slice())
                                })
                                .unwrap_or_default()
                                .iter()
                                .collect(),
                            _ => Vec::new(),
                        })
                        .filter(ontology)
                        .collect();
                    (format!("observable `{name}`"), carried)
                }
                Target::Theory(t) => (
                    format!("theory `{}`", t.name),
                    t.grants.iter().filter(ontology).collect(),
                ),
                Target::Bridge(b) => (
                    format!("prediction `{}`", b.name),
                    b.grants.iter().filter(ontology).collect(),
                ),
                Target::Reduction(r) => (
                    format!("rule `{}`", r.name),
                    r.requires
                        .iter()
                        .chain(&r.grants)
                        .filter(ontology)
                        .collect(),
                ),
                Target::Node(Node::Obligation(o)) => {
                    let judges = match (p.claims.get(o), p.compares.get(o)) {
                        (Some(claim), _) => judged(&claim.judges),
                        (None, Some(cmp)) => judged(&cmp.judges),
                        (None, None) => Vec::new(),
                    };
                    (format!("obligation `{o}`"), judges)
                }
                Target::Shared(name) => {
                    let assuming = p
                        .nuisances
                        .get(*name)
                        .map(|n| n.assuming.as_slice())
                        .or_else(|| p.bounded.get(*name).map(|b| b.assuming.as_slice()))
                        .unwrap_or_default();
                    (
                        format!("systematic `{name}`"),
                        assuming.iter().filter(ontology).collect(),
                    )
                }
                _ => continue,
            };
            if let Some(req) = carried.iter().find(|r| !granted.contains(&r.dotted())) {
                let req = req.dotted();
                return Err(Halt::Blocked(
                    RefusalReason::IncompatibleConditioning,
                    Some(req.clone()),
                    format!(
                        "the lineage of `{}` carries the physical ontology `{req}` through {what}, which the model does not grant",
                        roots.join("`, `")
                    ),
                ));
            }
        }
        Ok(())
    }

    fn resolve_model(
        &mut self,
        observed: &[&'a ResolvedObservable],
        planned: &'a Planned<'a>,
    ) -> Run<Model<'a>> {
        let p = self.p;
        let mut model = &self.cmp.model;
        if let ExprKind::Call { callee, args } = &model.kind
            && callee.dotted() == "joint"
            && let [only] = args.as_slice()
        {
            model = &only.value;
        }
        let missing =
            |detail: String| Err(Halt::Blocked(RefusalReason::MissingBridge, None, detail));
        match &model.kind {
            ExprKind::Name(path) => {
                let name = path.dotted();
                if let Some(o) = p.observables.get(&name) {
                    if observed.len() != 1 {
                        return failed("an observable model compares against one observation");
                    }
                    return Ok(Model::Observable(o));
                }
                match planned {
                    Some(Ok(plan)) => {
                        self.bridge_id = Some(plan.id());
                        Ok(Model::Plan(plan))
                    }
                    Some(Err(PlanError::Missing(detail))) => missing(detail.clone()),
                    Some(Err(PlanError::Ambiguous(detail))) => Err(Halt::Blocked(
                        RefusalReason::AmbiguousBridge,
                        None,
                        detail.clone(),
                    )),
                    None => missing(format!(
                        "`{name}` is not a prediction, theory or observable"
                    )),
                }
            }
            ExprKind::Call { callee, args } => match p.conditions.get(&callee.dotted()) {
                Some(cond) => Ok(Model::Bound { cond, args }),
                None => missing(format!("`{}` is not a declared condition", callee.dotted())),
            },
            _ => missing(
                "the model is not a prediction, theory, observable or condition".to_string(),
            ),
        }
    }

    fn context(&self) -> Run<Ctx<'a>> {
        let mut cx = Ctx::new(self.p, &self.prog.artifacts);
        let one = UnitScale::one();
        let mut globals = BTreeMap::new();
        {
            let ev = Ev::root(&cx, None, &one);
            for j in &self.cmp.judges {
                if let Judge::At(bindings) = &j.node {
                    for b in bindings {
                        let Some(value) = b.value.exact() else {
                            return failed(format!(
                                "`{}` is bound to an interval box; `{}` needs exact `at` bindings",
                                b.name.text, self.cmp.method.name.text
                            ));
                        };
                        let v = ev
                            .real(value, &Env::new())
                            .map_err(|e| format!("`{}`: {e}", b.name.text))?;
                        globals.insert(b.name.text.clone(), v);
                    }
                }
            }
        }
        cx.memo.get_mut().clear();
        cx.integrals.get_mut().clear();
        cx.globals = globals;
        Ok(cx)
    }

    fn axes_of(&self, obs: &ResolvedObservable) -> Run<Option<(Vec<AxesItem>, String)>> {
        let Some(axes) = vector_axes(obs) else {
            return Ok(None);
        };
        match self.prog.artifacts.get(&axes) {
            Some(LoadedArtifact::Axes(a, sha)) => Ok(Some((a.items.clone(), sha.clone()))),
            _ => failed(format!("`{axes}` is not a loaded axis manifest")),
        }
    }

    /// An observable model must have the observation's shape and physical dimension.
    fn gate_model_shape(&self, obs: &ResolvedObservable, model: &ResolvedObservable) -> Run<()> {
        let refuse = |what: &str| {
            Err(Halt::Blocked(
                RefusalReason::AxisMismatch,
                None,
                format!("`{}` {what} `{}`", model.name, obs.name),
            ))
        };
        let (Some((ko, _, uo)), Some((km, _, um))) = (type_args(&obs.ty), type_args(&model.ty))
        else {
            return refuse("has no observable shape comparable with");
        };
        if ko != km || (ko == "Scalar" && scalar_role(obs) != scalar_role(model)) {
            return refuse("has a different shape or role from");
        }
        if type_arg_dim(uo).is_none_or(|d| Some(d) != type_arg_dim(um)) {
            return refuse("has a different physical dimension from");
        }
        Ok(())
    }

    fn gate_axes(&self, observed: &[&'a ResolvedObservable], model: &Model<'_>) -> Run<()> {
        let reference = match observed.first() {
            Some(o) => self.axes_of(o)?,
            None => None,
        };
        let mut model_obs = match model {
            Model::Observable(o) => vec![*o],
            _ => Vec::new(),
        };
        if let (Some(first), Model::Observable(m)) = (observed.first(), model) {
            self.gate_model_shape(first, m)?;
        }
        model_obs.extend(observed.iter().filter_map(|o| self.fiducial_of(o)));
        for obs in observed.iter().chain(model_obs.iter()) {
            let Some((items, sha)) = self.axes_of(obs)? else {
                continue;
            };
            let labels: Vec<String> = items.iter().map(|i| i.id.clone()).collect();
            if model_obs.iter().any(|m| std::ptr::eq(*m, *obs))
                && let Some((ref_items, _)) = &reference
                && *ref_items != items
            {
                return Err(Halt::Blocked(
                    RefusalReason::AxisMismatch,
                    None,
                    format!("`{}` is not on the observation's row order", obs.name),
                ));
            }
            let mut arts = Vec::new();
            self.observable_artifacts(obs, &mut arts);
            for name in arts {
                let mismatch = |what: &str| -> Run<()> {
                    Err(Halt::Blocked(
                        RefusalReason::AxisMismatch,
                        None,
                        format!("`{name}` {what} the axis manifest of `{}`", obs.name),
                    ))
                };
                match self.prog.artifacts.get(&name) {
                    Some(LoadedArtifact::Table(t, _)) => {
                        if t.axis_manifest_sha256 != sha {
                            return mismatch("is pinned to a different revision of");
                        }
                        if !t.rows.iter().map(|r| &r.label).eq(labels.iter()) {
                            return mismatch("has rows out of the order of");
                        }
                    }
                    Some(LoadedArtifact::Matrix(m, _)) => {
                        if m.axis_manifest_sha256 != sha {
                            return mismatch("is pinned to a different revision of");
                        }
                        if m.labels != labels {
                            return mismatch("has labels out of the order of");
                        }
                        let n = labels.len();
                        if m.entries.len() != n || m.entries.iter().any(|r| r.len() != n) {
                            return mismatch("is not square on");
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    fn gate_selection(
        &self,
        observed: &[&ResolvedObservable],
        runs: &[ObsRun],
        planned: &Planned<'_>,
    ) -> Run<()> {
        for run in runs {
            for (mode, _) in &run.pending {
                let consumed = match (self.method(), mode) {
                    // Checked against Larsson's bound inside the kernel, where the model bound is known.
                    ("postselected_bound", SelectMode::TruncateLatent) => true,
                    ("gaussian_bound", SelectMode::TruncateLatent) => {
                        self.declares_ignorable_selection(observed, planned)
                    }
                    _ => false,
                };
                if !consumed {
                    return Err(Halt::Blocked(
                        RefusalReason::UnconsumedBias,
                        Some(format!("{}.select", run.name)),
                        format!(
                            "`{}` cannot consume the {mode:?} selection on `{}`",
                            self.method(),
                            run.name
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    // -- forward model --------------------------------------------------------

    fn rows_of(&self, obs: &ResolvedObservable) -> Run<Vec<RowCtx>> {
        let Some(axes) = vector_axes(obs) else {
            return Ok(vec![RowCtx {
                index: None,
                role: scalar_role(obs),
                coord: None,
            }]);
        };
        let Some(LoadedArtifact::Axes(a, _)) = self.prog.artifacts.get(&axes) else {
            return failed(format!("`{axes}` is not a loaded axis manifest"));
        };
        let roles = self.prog.axes_roles.get(&axes);
        Ok(a.items
            .iter()
            .enumerate()
            .map(|(i, item)| RowCtx {
                index: Some(i),
                role: roles.and_then(|rows| rows.get(i).cloned().flatten()),
                coord: parse_coordinate(&item.coordinate),
            })
            .collect())
    }

    fn n_selected_key(&self, obs: &str) -> String {
        if self.cmp.observed.len() == 1 {
            "n_selected".to_string()
        } else {
            format!("{obs}.n_selected")
        }
    }

    fn stacked_inputs(&self, obs: &ResolvedObservable) -> Vec<&'a ResolvedObservable> {
        let mut out: Vec<&'a ResolvedObservable> = Vec::new();
        for stage in &obs.stages {
            if let Stage::Value(e) = &stage.node {
                for u in self.value_upstreams(e) {
                    if !out.iter().any(|x| x.name == u.name) {
                        out.push(u);
                    }
                }
            }
        }
        out
    }

    /// Every observable stacked into `root`, inputs before the observables that stack them, found on
    /// an explicit stack so arbitrarily long `value` chains never recurse.
    fn stack_order(&self, root: &ResolvedObservable) -> Run<Vec<&'a ResolvedObservable>> {
        let mut order = Vec::new();
        let mut done = BTreeSet::new();
        let mut path = BTreeSet::from([root.name.clone()]);
        let mut stack = vec![(root.name.clone(), self.stacked_inputs(root), 0usize)];
        while let Some((parent, inputs, next)) = stack.last_mut() {
            if let Some(&u) = inputs.get(*next) {
                *next += 1;
                if u.stages
                    .iter()
                    .any(|s| matches!(s.node, Stage::Select { .. }))
                {
                    return failed(format!(
                        "`{parent}` stacks `{}`, whose selection cannot be carried into a derived value",
                        u.name
                    ));
                }
                if done.contains(&u.name) {
                    continue;
                }
                if !path.insert(u.name.clone()) {
                    return failed(format!("`{}` depends on its own value", u.name));
                }
                stack.push((u.name.clone(), self.stacked_inputs(u), 0));
                continue;
            }
            let Some((name, ..)) = stack.pop() else {
                break;
            };
            path.remove(&name);
            if name != root.name
                && let Some(o) = self.p.observables.get(&name)
            {
                order.push(o);
            }
            done.insert(name);
        }
        Ok(order)
    }

    fn forward(&mut self, ctx: &Ctx<'_>, obs: &ResolvedObservable, observed: bool) -> Run<ObsRun> {
        let mut done: BTreeMap<String, ObsRun> = BTreeMap::new();
        for u in self.stack_order(obs)? {
            let run = self.forward_stages(ctx, u, observed, &done)?;
            done.insert(u.name.clone(), run);
        }
        self.forward_stages(ctx, obs, observed, &done)
    }

    fn forward_stages(
        &mut self,
        ctx: &Ctx<'_>,
        obs: &ResolvedObservable,
        observed: bool,
        done: &BTreeMap<String, ObsRun>,
    ) -> Run<ObsRun> {
        let (scale, unit) = observable_unit(obs)?;
        let rows = self.rows_of(obs)?;
        let one = UnitScale::one();
        let mut run = ObsRun {
            name: obs.name.clone(),
            scale: scale.clone(),
            unit,
            axis_sha: self.axes_of(obs)?.map(|(_, sha)| sha),
            value_sha: None,
            conditioning: Vec::new(),
            vals: Vec::new(),
            selected: (0..rows.len()).collect(),
            noise: Noise::Absent,
            shared: Vec::new(),
            boxes: Vec::new(),
            pending: Vec::new(),
            prims: BTreeMap::new(),
            rows: Vec::new(),
        };
        let per_row = |e: &Expr, cell: &UnitScale| -> Run<Vec<Real>> {
            rows.iter()
                .map(|row| {
                    Ok(Ev::root(ctx, Some(row), cell)
                        .real(e, &Env::new())
                        .map_err(|m| format!("`{}`: {m}", obs.name))?)
                })
                .collect()
        };
        let to_unit = |x: Real| -> Run<Real> {
            x.unscale_unit(&scale)
                .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))
        };
        let exact = |x: Real, what: &str| -> Run<Q> {
            x.exact()
                .cloned()
                .ok_or_else(|| Halt::Failed(format!("{what} of `{}` must be exact", obs.name)))
        };
        for stage in &obs.stages {
            if !observed && matches!(stage.node, Stage::Select { .. }) {
                return failed(format!(
                    "model observable `{}` declares a selection",
                    obs.name
                ));
            }
            match &stage.node {
                Stage::Value(e) if !self.value_upstreams(e).is_empty() => {
                    let ups = self.value_upstreams(e);
                    self.stack_value(ctx, obs, e, &ups, &rows, &scale, done, &mut run)?;
                }
                Stage::Value(e) => {
                    run.vals = per_row(e, &scale)?
                        .into_iter()
                        .map(to_unit)
                        .collect::<Run<_>>()?;
                    let mut first_table = None;
                    visit_names(e, &mut |p| {
                        if first_table.is_none()
                            && let Some(LoadedArtifact::Table(_, sha)) =
                                self.prog.artifacts.get(&p.dotted())
                        {
                            first_table = Some(sha.clone());
                        }
                    });
                    run.value_sha = first_table;
                }
                Stage::Transform { var, body } => {
                    if run.vals.len() != rows.len() {
                        return failed(format!("`{}` transforms before its value", obs.name));
                    }
                    let propagate = !run.boxes.is_empty()
                        || !run.shared.is_empty()
                        || !matches!(run.noise, Noise::Absent);
                    let mut slopes = vec![q_one(); rows.len()];
                    for &i in &run.selected {
                        let ev = Ev::root(ctx, Some(&rows[i]), &scale);
                        if propagate {
                            slopes[i] = transform_slope(&ev, &var.text, body).ok_or_else(|| {
                                Halt::Failed(format!(
                                    "`{}` transforms an earlier systematic or noise term non-affinely",
                                    obs.name
                                ))
                            })?;
                        }
                        let env =
                            Env::from([(var.text.clone(), V::new(run.vals[i].scale_unit(&scale)))]);
                        let x = ev.real(body, &env)?;
                        run.vals[i] = to_unit(x)?;
                    }
                    if propagate {
                        run.rescale(&slopes)?;
                    }
                }
                Stage::Shared { nuisance, along }
                    if self.p.bounded.contains_key(&nuisance.dotted()) =>
                {
                    let systematic = &self.p.bounded[&nuisance.dotted()];
                    let limit = match bounded_limit(&systematic.bound)? {
                        None => None,
                        Some(e) => {
                            let b = to_unit(Ev::root(ctx, None, &scale).real(e, &Env::new())?)?;
                            if b.lo().is_negative() {
                                return failed(format!(
                                    "`{}` has a negative bound",
                                    systematic.name
                                ));
                            }
                            Some(b.hi())
                        }
                    };
                    let w = per_row(along, &one)?
                        .into_iter()
                        .map(|x| exact(x, "a shared bounded response"))
                        .collect::<Run<Vec<_>>>()?;
                    run.boxes.push(BoxTerm {
                        key: self.canonical(&systematic.name),
                        label: systematic.name.clone(),
                        bound: limit,
                        weights: w,
                    });
                }
                Stage::Shared { nuisance, along } => {
                    let n = self.p.nuisances.get(&nuisance.dotted()).ok_or_else(|| {
                        Halt::Failed(format!("`{}` is not a nuisance", nuisance.dotted()))
                    })?;
                    let sigma = match &n.prior.kind {
                        ExprKind::Call { callee, args } if callee.dotted() == "gaussian" => {
                            named_arg(args, "sigma").ok_or_else(|| {
                                Halt::Failed("shared nuisances need a Gaussian sigma".to_string())
                            })?
                        }
                        _ => return failed("shared nuisances need a Gaussian prior"),
                    };
                    let s = Ev::root(ctx, None, &scale).real(sigma, &Env::new())?;
                    let s = exact(to_unit(s)?, "the shared nuisance sigma")?;
                    if !s.is_positive() {
                        return Err(Halt::Blocked(
                            RefusalReason::NonPositiveDefiniteCovariance,
                            Some(n.name.clone()),
                            format!(
                                "the prior sigma of shared nuisance `{}` is not positive",
                                n.name
                            ),
                        ));
                    }
                    let col = per_row(along, &one)?
                        .into_iter()
                        .map(|x| Ok(&s * exact(x, "a shared response")?))
                        .collect::<Run<Vec<_>>>()?;
                    run.shared.push((self.canonical(&n.name), col));
                }
                Stage::Bounded { name, bound, along } => {
                    let limit = match bounded_limit(bound)? {
                        None => None,
                        Some(e) => {
                            let b = to_unit(Ev::root(ctx, None, &scale).real(e, &Env::new())?)?;
                            if b.lo().is_negative() {
                                return failed(format!(
                                    "`{}.{}` has a negative bound",
                                    obs.name, name.text
                                ));
                            }
                            Some(b.hi())
                        }
                    };
                    let w = per_row(along, &one)?
                        .into_iter()
                        .map(|x| exact(x, "a bounded response"))
                        .collect::<Run<Vec<_>>>()?;
                    run.boxes.push(BoxTerm {
                        key: format!("{}.{}", self.canonical(&obs.name), name.text),
                        label: format!("{}.{}", obs.name, name.text),
                        bound: limit,
                        weights: w,
                    });
                }
                Stage::Noise { model, .. } => {
                    if !run.prims.is_empty() {
                        return failed(format!(
                            "`{}` declares noise on top of the noise it stacks from its inputs",
                            obs.name
                        ));
                    }
                    run.noise = self.noise(ctx, obs, model, &rows, &scale)?;
                }
                Stage::Select { mode, predicate } => {
                    if *mode == SelectMode::TruncateLatent {
                        run.pending.push((*mode, predicate.clone()));
                        continue;
                    }
                    if *mode != SelectMode::MaskCovariate && run.vals.len() != rows.len() {
                        return failed(format!("`{}` selects before its value", obs.name));
                    }
                    let scalar_mask =
                        *mode == SelectMode::MaskCovariate && vector_axes(obs).is_none();
                    let mut kept = Vec::new();
                    for &i in &run.selected {
                        let env = match mode {
                            SelectMode::MaskCovariate => Env::new(),
                            _ => Env::from([(
                                "x".to_string(),
                                V::new(run.vals[i].scale_unit(&scale)),
                            )]),
                        };
                        let truth = Ev::root(ctx, Some(&rows[i]), &scale).truth(predicate, &env);
                        // A scalar record's covariate mask may name a covariate outside the record; only a
                        // predicate that evaluates here can drop the row.
                        let truth = match truth {
                            Err(e) if scalar_mask && is_unbound(&e) => Some(true),
                            other => other?,
                        };
                        match truth {
                            Some(true) => kept.push(i),
                            Some(false) => {}
                            None => {
                                return failed(format!(
                                    "selection on `{}` is undecidable for row {i}",
                                    obs.name
                                ));
                            }
                        }
                    }
                    run.selected = kept;
                    if *mode != SelectMode::MaskCovariate || self.masks_on_outcome(obs, predicate) {
                        run.pending.push((*mode, predicate.clone()));
                    }
                    if scalar_mask {
                        continue;
                    }
                    let key = self.n_selected_key(&obs.name);
                    self.measures
                        .insert(key, q_canonical(&q_int(run.selected.len() as i128)));
                }
                Stage::Conditioned { on, requires, .. } => {
                    let reqs: Vec<String> = requires.iter().map(Path::dotted).collect();
                    run.conditioning
                        .push(format!("{}({})", on.text, reqs.join(",")));
                }
                Stage::DerivedFrom(_) | Stage::Assuming(_) => {}
            }
        }
        if run.vals.len() != rows.len() {
            return failed(format!("`{}` has no value", obs.name));
        }
        run.rows = rows;
        Ok(run)
    }

    /// Primitive noise sources of a run: those it stacked, or its own Gaussian noise as one source.
    fn primitives(
        &self,
        run: &ObsRun,
        obs: &ResolvedObservable,
    ) -> Run<BTreeMap<String, Primitive>> {
        if !run.prims.is_empty() {
            return Ok(run.prims.clone());
        }
        let n = run.vals.len();
        let all: Vec<usize> = (0..n).collect();
        let cov = match &run.noise {
            Noise::Absent => return Ok(BTreeMap::new()),
            Noise::Null { .. } | Noise::Limit => {
                return failed(format!(
                    "the published test on `{}` cannot be stacked into a derived value",
                    obs.name
                ));
            }
            noise => covariance_block(noise, &all, &q_one())?.unwrap_or_default(),
        };
        let loadings = (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| if i == j { q_one() } else { q_zero() })
                    .collect()
            })
            .collect();
        Ok(BTreeMap::from([(
            self.canonical(&obs.name),
            Primitive { loadings, cov },
        )]))
    }

    /// `x = c + sum_k L_k x_k`: pushes the noise loadings, shared nuisance responses and bounded
    /// responses of every upstream observable through the exact affine weights, so a symbol shared
    /// by two inputs cancels or adds coherently by its canonical key.
    #[allow(clippy::too_many_arguments)]
    fn stack_value(
        &mut self,
        ctx: &Ctx<'_>,
        obs: &ResolvedObservable,
        e: &Expr,
        ups: &[&'a ResolvedObservable],
        rows: &[RowCtx],
        scale: &UnitScale,
        done: &BTreeMap<String, ObsRun>,
        run: &mut ObsRun,
    ) -> Run<()> {
        if !matches!(run.noise, Noise::Absent) || !run.vals.is_empty() {
            return failed(format!(
                "`{}` stacks its inputs after declaring its own value or noise",
                obs.name
            ));
        }
        let n = rows.len();
        let mut upruns: Vec<&ObsRun> = Vec::with_capacity(ups.len());
        for u in ups {
            let ur = done.get(&u.name).ok_or_else(|| {
                Halt::Failed(format!(
                    "`{}` was not evaluated before `{}`",
                    u.name, obs.name
                ))
            })?;
            let m = ur.vals.len();
            let aligned = m == 1 || (m == n && (n == 1 || ur.axis_sha == run.axis_sha));
            if !aligned {
                return Err(Halt::Blocked(
                    RefusalReason::AxisMismatch,
                    Some(u.name.clone()),
                    format!(
                        "`{}` is not on the rows of `{}` and cannot be stacked into it",
                        u.name, obs.name
                    ),
                ));
            }
            upruns.push(ur);
        }
        let at = |ur: &ObsRun, i: usize| if ur.vals.len() == 1 { 0 } else { i };
        let to_unit = |x: Real| -> Run<Real> {
            x.unscale_unit(scale)
                .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))
        };

        let ids: Vec<u64> = ups.iter().map(|_| ctx.fresh_var()).collect();
        let mut affine: Option<Vec<(Q, Vec<Q>)>> = Some(Vec::with_capacity(n));
        for row in rows {
            // Each input stands for the rational coefficient of its parsec power, so `c0` and the `l_k`
            // are in this observable's parsec power.
            let env: Env<MPoly> = ups
                .iter()
                .zip(&ids)
                .zip(&upruns)
                .map(|((u, id), ur)| (u.name.clone(), MPoly::var_pc(*id, ur.scale.pc_pow)))
                .collect();
            let terms = Ev::root(ctx, Some(row), scale)
                .eval::<MPoly>(e, &env)
                .ok()
                .filter(|poly| poly.pc().is_none_or(|p| p == scale.pc_pow))
                .and_then(|poly| poly.affine_terms(&ids));
            match (terms, affine.as_mut()) {
                (Some(t), Some(acc)) => acc.push(t),
                _ => {
                    affine = None;
                    break;
                }
            }
        }

        let Some(affine) = affine else {
            if let Some((u, _)) = ups.iter().zip(&upruns).find(|(_, ur)| {
                !matches!(ur.noise, Noise::Absent) || !ur.shared.is_empty() || !ur.boxes.is_empty()
            }) {
                return Err(Halt::Blocked(
                    RefusalReason::DomainViolation,
                    Some(obs.name.clone()),
                    format!(
                        "`{}` is not an exact affine function of `{}`, whose noise or systematics cannot be propagated through it",
                        obs.name, u.name
                    ),
                ));
            }
            for (i, row) in rows.iter().enumerate() {
                let env: Env<V> = ups
                    .iter()
                    .zip(&upruns)
                    .map(|(u, ur)| {
                        (
                            u.name.clone(),
                            V::new(ur.vals[at(ur, i)].scale_unit(&ur.scale)),
                        )
                    })
                    .collect();
                let x = Ev::root(ctx, Some(row), scale)
                    .real(e, &env)
                    .map_err(|m| format!("`{}`: {m}", obs.name))?;
                run.vals.push(to_unit(x)?);
            }
            for ur in &upruns {
                run.conditioning.extend(ur.conditioning.iter().cloned());
            }
            return Ok(());
        };

        let mut shared: BTreeMap<String, Vec<Q>> = BTreeMap::new();
        let mut prims: BTreeMap<String, Primitive> = BTreeMap::new();
        for (k, (u, ur)) in ups.iter().zip(&upruns).enumerate() {
            // m_k converts the upstream's row units into this observable's row units.
            if scale.exact.is_zero() {
                return failed("unit scale is zero");
            }
            let ratio = &ur.scale.exact / &scale.exact;
            if ur.scale.pc_pow != scale.pc_pow && !ur.boxes.is_empty() {
                return failed(format!(
                    "the bounded systematics of `{}` cannot be pooled across a transcendental parsec factor",
                    u.name
                ));
            }
            let m: Vec<Q> = affine.iter().map(|(_, l)| &l[k] * &ratio).collect();
            for (key, col) in &ur.shared {
                let acc = shared
                    .entry(key.clone())
                    .or_insert_with(|| vec![q_zero(); n]);
                for (i, (slot, mi)) in acc.iter_mut().zip(&m).enumerate() {
                    *slot += mi * &col[at(ur, i)];
                }
            }
            for bx in &ur.boxes {
                let slot = match run.boxes.iter().position(|b| b.key == bx.key) {
                    Some(slot) => slot,
                    None => {
                        run.boxes.push(BoxTerm {
                            key: bx.key.clone(),
                            label: bx.label.clone(),
                            bound: bx.bound.as_ref().map(|b| b * &ratio),
                            weights: vec![q_zero(); n],
                        });
                        run.boxes.len() - 1
                    }
                };
                for (i, (w, (_, l))) in run.boxes[slot].weights.iter_mut().zip(&affine).enumerate()
                {
                    *w += &l[k] * &bx.weights[at(ur, i)];
                }
            }
            for (key, prim) in self.primitives(ur, u)? {
                let width = prim.cov.len();
                let entry = prims.entry(key).or_insert_with(|| Primitive {
                    loadings: vec![vec![q_zero(); width]; n],
                    cov: prim.cov.clone(),
                });
                for (i, (row, mi)) in entry.loadings.iter_mut().zip(&m).enumerate() {
                    for (acc, w) in row.iter_mut().zip(&prim.loadings[at(ur, i)]) {
                        *acc += mi * w;
                    }
                }
            }
            run.conditioning.extend(ur.conditioning.iter().cloned());
        }
        for (i, (c0, l)) in affine.iter().enumerate() {
            let mut x = Real::Exact(c0.clone());
            for (ur, lk) in upruns.iter().zip(l) {
                x = x.add(&ur.vals[at(ur, i)].scale(&(lk * &ur.scale.exact)));
            }
            run.vals.push(
                x.unscale(&scale.exact)
                    .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))?,
            );
        }
        run.shared = shared.into_iter().collect();
        if !prims.is_empty() {
            let mut cov = vec![vec![q_zero(); n]; n];
            for prim in prims.values() {
                let a = &prim.loadings;
                for i in 0..n {
                    let ac: Vec<Q> = (0..prim.cov.len())
                        .map(|b| {
                            a[i].iter()
                                .zip(&prim.cov)
                                .fold(q_zero(), |acc, (w, row)| acc + w * &row[b])
                        })
                        .collect();
                    for j in 0..n {
                        let v = ac
                            .iter()
                            .zip(&a[j])
                            .fold(q_zero(), |acc, (x, y)| acc + x * y);
                        cov[i][j] += v;
                    }
                }
            }
            run.noise = Noise::Cov(cov, format!("derived:{}", obs.name));
            run.prims = prims;
        }
        Ok(())
    }

    fn noise(
        &self,
        ctx: &Ctx<'_>,
        obs: &ResolvedObservable,
        model: &Expr,
        rows: &[RowCtx],
        scale: &UnitScale,
    ) -> Run<Noise> {
        let ExprKind::Call { callee, args } = &model.kind else {
            return failed(format!("noise of `{}` is not a declared model", obs.name));
        };
        match callee.dotted().as_str() {
            "gaussian" => {
                if let Some(e) = named_arg(args, "sigma") {
                    let sig = rows
                        .iter()
                        .map(|row| {
                            let x = Ev::root(ctx, Some(row), scale).real(e, &Env::new())?;
                            x.unscale_unit(scale)
                                .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))
                        })
                        .collect::<Run<Vec<_>>>()?;
                    return Ok(Noise::Sigma(sig));
                }
                if let Some(ExprKind::Name(path)) = named_arg(args, "cov").map(|e| &e.kind) {
                    let Some(LoadedArtifact::Matrix(m, sha)) =
                        self.prog.artifacts.get(&path.dotted())
                    else {
                        return failed(format!("`{}` is not a loaded matrix", path.dotted()));
                    };
                    let entries = m
                        .entries
                        .iter()
                        .map(|row| {
                            row.iter()
                                .map(|c| {
                                    q_from_str(c).ok_or_else(|| {
                                        Halt::Failed(format!("matrix entry `{c}` is not a number"))
                                    })
                                })
                                .collect::<Run<Vec<_>>>()
                        })
                        .collect::<Run<Vec<_>>>()?;
                    let n = rows.len();
                    if entries.len() != n || entries.iter().any(|r| r.len() != n) {
                        return Err(Halt::Blocked(
                            RefusalReason::AxisMismatch,
                            Some(path.dotted()),
                            format!(
                                "`{}` is not a {n} x {n} covariance for the rows of `{}`",
                                path.dotted(),
                                obs.name
                            ),
                        ));
                    }
                    return Ok(Noise::Cov(entries, sha.clone()));
                }
                failed("gaussian noise needs `sigma` or `cov`")
            }
            "published_null" => {
                let p = named_arg(args, "p_value")
                    .ok_or_else(|| Halt::Failed("published_null needs `p_value`".to_string()))?;
                let one = UnitScale::one();
                let p_value = Ev::root(ctx, None, &one).real(p, &Env::new())?;
                Ok(Noise::Null { p_value })
            }
            "published_limit" => Ok(Noise::Limit),
            other => failed(format!("`{other}` is not a supported noise model")),
        }
    }

    // -- predictions ----------------------------------------------------------

    fn predictions(&mut self, ctx: &Ctx<'_>, run: &ObsRun, model: &Model<'a>) -> Run<Prediction> {
        let m = run.selected.len();
        match model {
            Model::Observable(o) => {
                let mrun = self.forward(ctx, o, false)?;
                gate_primitive_spd(&mrun)?;
                if mrun.vals.len() != run.vals.len() {
                    return Err(Halt::Blocked(
                        RefusalReason::AxisMismatch,
                        None,
                        format!("`{}` and `{}` have different lengths", o.name, run.name),
                    ));
                }
                let scale = unit_ratio(&mrun.scale, &run.scale)?;
                let preds = run
                    .selected
                    .iter()
                    .map(|&i| mrun.vals[i].scale(&scale))
                    .collect();
                let cov = covariance_block(&mrun.noise, &run.selected, &(&scale * &scale))?
                    .unwrap_or_else(|| vec![vec![q_zero(); m]; m]);
                // The model's own systematics, in the observation's row units: a shared nuisance response
                // rescales with the units, a bounded response keeps its weight on the rescaled bound.
                let shared = mrun
                    .shared
                    .iter()
                    .map(|(key, col)| (key.clone(), col.iter().map(|w| w * &scale).collect()))
                    .collect();
                let boxes = mrun
                    .boxes
                    .into_iter()
                    .map(|bx| BoxTerm {
                        bound: bx.bound.map(|b| b * &scale),
                        ..bx
                    })
                    .collect();
                Ok(Prediction {
                    vals: preds,
                    cov,
                    shared,
                    boxes,
                })
            }
            Model::Plan(plan) => {
                let mut preds = Vec::with_capacity(m);
                for &i in &run.selected {
                    let row = &run.rows[i];
                    let role = row.role.as_deref().unwrap_or("?");
                    let producer = plan.producer(role).ok_or_else(|| {
                        Halt::Blocked(
                            RefusalReason::MissingBridge,
                            None,
                            format!("no arm produces role `{role}` for `{}`", run.name),
                        )
                    })?;
                    let (owner, arm) = (producer.owner, producer.arm);
                    let mut vals = Vec::new();
                    for b in &arm.binders {
                        let v = match &row.coord {
                            Some(c) if c.name == b.text || arm.binders.len() == 1 => {
                                c.value_si.clone()
                            }
                            _ => ctx.globals.get(&b.text).cloned().ok_or_else(|| {
                                Halt::Failed(format!("arm binder `{}` has no value", b.text))
                            })?,
                        };
                        vals.push((b.text.clone(), V::new(v)));
                    }
                    let ev = Ev {
                        plan: Some(plan),
                        ..Ev::root(ctx, Some(row), &run.scale)
                    };
                    let x = ev
                        .call_arm(owner, arm, vals)
                        .map_err(|e| format!("{} `{}`: {e}", owner.kind(), owner.name()))?
                        .x;
                    preds.push(
                        x.unscale_unit(&run.scale)
                            .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))?,
                    );
                }
                Ok(Prediction {
                    vals: preds,
                    cov: vec![vec![q_zero(); m]; m],
                    shared: Vec::new(),
                    boxes: Vec::new(),
                })
            }
            Model::Bound { .. } => failed(format!(
                "`{}` compares against a model, not a condition",
                self.method()
            )),
        }
    }

    // -- kernels ----------------------------------------------------------------

    fn gaussian(&mut self, ctx: &Ctx<'_>, runs: &[ObsRun], model: &Model<'a>) -> Run<Outcome> {
        let total: usize = runs.iter().map(|r| r.selected.len()).sum();
        if total == 0 {
            return failed("no rows survive the selection");
        }
        let mut r: Vec<Real> = Vec::with_capacity(total);
        let mut cov = vec![vec![q_zero(); total]; total];
        let mut boxes: Vec<(String, String, Option<Q>, Vec<Q>)> = Vec::new();
        let mut box_pc: Vec<i32> = Vec::new();
        let mut shared: BTreeMap<String, Vec<Q>> = BTreeMap::new();
        let mut single = None;
        let mut offset = 0;
        if let Model::Observable(o) = model {
            let mrun = self.forward(ctx, o, false)?;
            self.check_validity(ctx, o, &mrun, None, true)?;
            self.gate_upstream_validity(ctx, o)?;
        }
        for run in runs {
            let pred = self.predictions(ctx, run, model)?;
            let (preds, mcov) = (&pred.vals, &pred.cov);
            self.gate_validity(ctx, run, Some(preds))?;
            let sel = &run.selected;
            let m = sel.len();
            for (a, &i) in sel.iter().enumerate() {
                r.push(run.vals[i].sub(&preds[a]));
            }
            let ocov = covariance_block(&run.noise, sel, &q_one())?
                .ok_or_else(|| Halt::Failed(format!("`{}` has no Gaussian noise", run.name)))?;
            gate_primitive_spd(run)?;
            for a in 0..m {
                for b in 0..m {
                    cov[offset + a][offset + b] = &ocov[a][b] + &mcov[a][b];
                }
            }
            // The residual is observation minus model, so the model's own systematics enter negated.
            let signed_shared = run
                .shared
                .iter()
                .map(|(key, col)| (key, col, false))
                .chain(pred.shared.iter().map(|(key, col)| (key, col, true)));
            for (key, col, negate) in signed_shared {
                let joint = shared
                    .entry(key.clone())
                    .or_insert_with(|| vec![q_zero(); total]);
                for (a, &i) in sel.iter().enumerate() {
                    if negate {
                        joint[offset + a] -= &col[i];
                    } else {
                        joint[offset + a] += &col[i];
                    }
                }
            }
            let signed_boxes = run
                .boxes
                .iter()
                .map(|bx| (bx, false))
                .chain(pred.boxes.iter().map(|bx| (bx, true)));
            for (bx, negate) in signed_boxes {
                // A shared bounded systematic pools by canonical symbol: one box coordinate across terms,
                // in SI (parsec powers kept exact) so rows in different units shift by the same amount.
                let at = match boxes.iter().position(|(key, ..)| *key == bx.key) {
                    Some(at) => at,
                    None => {
                        boxes.push((
                            bx.key.clone(),
                            bx.label.clone(),
                            bx.bound.as_ref().map(|b| b * &run.scale.exact),
                            vec![q_zero(); total],
                        ));
                        box_pc.push(run.scale.pc_pow);
                        boxes.len() - 1
                    }
                };
                if run.scale.exact.is_zero() {
                    return failed("unit scale is zero");
                }
                if box_pc[at] != run.scale.pc_pow {
                    return failed(format!(
                        "`{}` pools rows whose units differ by a transcendental parsec factor",
                        bx.label
                    ));
                }
                for (a, &i) in sel.iter().enumerate() {
                    let w = &bx.weights[i] / &run.scale.exact;
                    if negate {
                        boxes[at].3[offset + a] -= w;
                    } else {
                        boxes[at].3[offset + a] += w;
                    }
                }
            }
            if runs.len() == 1 && run.rows.len() == 1 && m == 1 {
                single = Some((preds[0].clone(), r[0].clone()));
            }
            offset += m;
        }
        for a in shared.values() {
            for (x, ax) in a.iter().enumerate() {
                if ax.is_zero() {
                    continue;
                }
                for (y, ay) in a.iter().enumerate() {
                    cov[x][y] += ax * ay;
                }
            }
        }
        let single = single.map(|(pred, res)| (pred, res, cov[0][0].clone()));
        if let Some((pred, res, _)) = &single {
            self.put("predicted", pred);
            self.put("residual", res);
        }
        let Some((l, d)) = ldlt_factor(&cov) else {
            return Err(Halt::Blocked(
                RefusalReason::NonPositiveDefiniteCovariance,
                None,
                "the covariance has no LDL^T factorisation with a positive diagonal".to_string(),
            ));
        };
        let f = Ldlt { l, d };

        let mut active = Vec::new();
        let mut free = Vec::new();
        let mut free_label = None;
        for (_, label, bound, w) in boxes {
            if w.iter().all(Zero::is_zero) {
                continue;
            }
            match bound {
                None => {
                    free_label.get_or_insert(label);
                    free.push(w);
                }
                Some(b) if b.is_zero() => {}
                Some(b) => active.push((label, b, w)),
            }
        }
        if active.len() > MAX_BOX_DIMENSIONS {
            return failed("too many bounded systematics for vertex enumeration");
        }
        if let Some(label) = free_label {
            return self.profiled(ctx, &cov, &r, &free, &active, &label);
        }

        let chi2 = if active.is_empty() {
            let q = f.quad(&r);
            self.put("chi2", &q);
            Chi2 {
                value: q,
                systematics: None,
            }
        } else {
            let (lo, hi) = box_chi2(&f, &r, &active);
            self.put_bound("chi2.lo", &lo, false);
            self.put_bound("chi2.hi", &hi, true);
            Chi2 {
                value: if lo == hi {
                    Real::Exact(lo)
                } else {
                    Real::Approx(Interval::new(lo, hi))
                },
                systematics: Some(active.iter().map(|(l, _, _)| l.clone()).collect()),
            }
        };

        let pull = match &single {
            Some((_, res, var)) if chi2.systematics.is_none() => Real::Exact(var.clone())
                .pow_rat(1, 2)
                .and_then(|s| res.div(&s)),
            _ => chi2.value.pow_rat(1, 2),
        };
        let mut locals = Env::from([("chi2".to_string(), V::new(chi2.value.clone()))]);
        if let Some(p) = pull {
            locals.insert("pull".to_string(), V::new(p));
        }
        let cov_sha = runs.iter().find_map(|r| match &r.noise {
            Noise::Cov(_, sha) => Some(sha.clone()),
            _ => None,
        });
        let record = self.record(runs, model, "chi2", real_text(&chi2.value), "1", cov_sha);
        self.verdict(ctx, &locals, "chi2", &chi2.value, chi2.systematics, record)
    }

    /// Profiles unbounded shifts `U` out exactly, `chi2 = (T r)^T (T V T^T)^-1 (T r)` for rows `T` spanning
    /// the complement of `U`, minimised over the finite boxes. A residual the shifts cannot absorb that
    /// already exceeds a declared chi2 budget is a conflict; otherwise the shifts leave it non-identifiable.
    fn profiled(
        &mut self,
        ctx: &Ctx<'_>,
        cov: &[Vec<Q>],
        r: &[Real],
        free: &[Vec<Q>],
        active: &[(String, Q, Vec<Q>)],
        label: &str,
    ) -> Run<Outcome> {
        let degenerate = Outcome::NonIdentifiable {
            method: EvidenceMethod::StatisticalComparison,
            degeneracy_witness: format!(
                "`{label}` is unbounded along a non-zero response, so it absorbs any residual along that direction"
            ),
        };
        let t = left_null_basis(free, r.len());
        if t.is_empty() {
            return Ok(degenerate);
        }
        let (l, d) = ldlt_factor(&congruence(&t, cov)).ok_or_else(|| {
            Halt::Failed("the profiled covariance lost positive definiteness".to_string())
        })?;
        let f = Ldlt { l, d };
        let rt: Vec<Real> = t
            .iter()
            .map(|row| {
                row.iter()
                    .zip(r)
                    .filter(|(w, _)| !w.is_zero())
                    .fold(Real::int(0), |acc, (w, x)| acc.add(&x.scale(w)))
            })
            .collect();
        let boxes: Vec<(String, Q, Vec<Q>)> = active
            .iter()
            .map(|(label, b, w)| {
                let wt = t.iter().map(|row| dot(row, w)).collect();
                (label.clone(), b.clone(), wt)
            })
            .collect();
        let lo = if boxes.is_empty() {
            f.quad(&rt).lo()
        } else {
            box_chi2(&f, &rt, &boxes).0
        };
        self.put_bound("chi2_profiled.lo", &lo, false);
        if self.budget_rejects(ctx, &lo)? {
            return Ok(Outcome::Conflict {
                kind: ConflictKind::DeclaredBudgetExceeded,
                method: EvidenceMethod::StatisticalComparison,
                witness: format!(
                    "chi2 >= {} for every value of the unbounded `{label}`, outside the declared acceptance budget",
                    report(&lo, false)
                ),
            });
        }
        Ok(degenerate)
    }

    /// Whether some `accept chi2 <= B` / `< B` (or reversed `B >= chi2` / `B > chi2`) clause fails
    /// for every chi2 of at least `lower`.
    fn budget_rejects(&self, ctx: &Ctx<'_>, lower: &Q) -> Run<bool> {
        let one = UnitScale::one();
        let ev = Ev::root(ctx, None, &one);
        let is_chi2 = |e: &Expr| matches!(&e.kind, ExprKind::Name(p) if p.dotted() == "chi2");
        for accept in self.accepts() {
            let ExprKind::Chain { first, links } = &accept.kind else {
                continue;
            };
            let [(op, rhs)] = links.as_slice() else {
                continue;
            };
            let (strict, bound_expr) = match op {
                CmpOp::Le if is_chi2(first) => (false, rhs),
                CmpOp::Lt if is_chi2(first) => (true, rhs),
                CmpOp::Ge if is_chi2(rhs) => (false, first.as_ref()),
                CmpOp::Gt if is_chi2(rhs) => (true, first.as_ref()),
                _ => continue,
            };
            let Ok(budget) = ev.real(bound_expr, &Env::new()) else {
                continue;
            };
            let hi = budget.hi();
            if *lower > hi || (strict && *lower == hi) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn put_bound(&mut self, key: &str, q: &Q, up: bool) {
        self.measures.insert(key.to_string(), report(q, up));
    }

    fn bound(&mut self, ctx: &Ctx<'_>, runs: &[ObsRun], model: &Model<'a>) -> Run<Outcome> {
        let Model::Bound { cond, args } = model else {
            return failed(format!(
                "`{}` compares against a condition bound",
                self.method()
            ));
        };
        let [run] = runs else {
            return failed("bound comparisons take one observation");
        };
        let [i] = run.selected.as_slice() else {
            return failed("bound comparisons take one scalar observation");
        };
        if let Some(bx) = run.active_box() {
            return Err(Halt::Blocked(
                RefusalReason::UnconsumedBias,
                Some(bx.label.clone()),
                format!(
                    "`{}` has no term for the bounded systematic `{}`",
                    self.method(),
                    bx.label
                ),
            ));
        }
        if run
            .shared
            .iter()
            .any(|(_, col)| col.iter().any(|w| !w.is_zero()))
        {
            return Err(Halt::Blocked(
                RefusalReason::UnconsumedBias,
                Some(format!("{}.shared", run.name)),
                format!(
                    "`{}` has no term for the shared nuisance on `{}`",
                    self.method(),
                    run.name
                ),
            ));
        }
        self.gate_validity(ctx, run, None)?;
        let s_si = run.vals[*i].scale_unit(&run.scale);
        let Some((first, rest)) = cond.params.split_first() else {
            return failed(format!("condition `{}` has no parameters", cond.name));
        };
        let one = UnitScale::one();
        let ev = Ev::root(ctx, None, &one);
        let names: Vec<String> = rest.iter().map(|p| p.name.text.clone()).collect();
        let mut env: Env<V> = ev
            .bind_positional(&names, args, &Env::new())?
            .into_iter()
            .collect();
        env.insert(first.name.text.clone(), V::new(s_si));
        let Prop::Holds(body) = &cond.body else {
            return failed(format!("condition `{}` is not a closed bound", cond.name));
        };
        let ExprKind::Chain { first: lhs, links } = &body.kind else {
            return failed(format!("condition `{}` is not an inequality", cond.name));
        };
        let [(op, rhs)] = links.as_slice() else {
            return failed(format!(
                "condition `{}` is not a single inequality",
                cond.name
            ));
        };
        let f = ev.real(lhs, &env)?;
        let b = ev.real(rhs, &env)?;
        let gap = match op {
            CmpOp::Le | CmpOp::Lt => f.sub(&b),
            CmpOp::Ge | CmpOp::Gt => b.sub(&f),
            _ => {
                return failed(format!(
                    "condition `{}` is not an upper or lower bound",
                    cond.name
                ));
            }
        };
        let bound = b
            .unscale_unit(&run.scale)
            .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))?;
        if self.method() == "postselected_bound" {
            self.gate_postselection(ctx, run, *op, &bound)?;
        }
        self.put("bound", &bound);
        let prediction = format!("condition:{}", cond.name);
        if self.method() == "published_null_test" {
            let Noise::Null { p_value } = &run.noise else {
                return failed(format!("`{}` has no published null test", run.name));
            };
            self.put("p_value", p_value);
            let record =
                self.record_with(runs, &prediction, "p_value", real_text(p_value), "1", None);
            return match cmp3(CmpOp::Gt, &gap, &Real::int(0)) {
                Some(true) => {
                    let locals = Env::from([("p_value".to_string(), V::new(p_value.clone()))]);
                    self.verdict(ctx, &locals, "p_value", p_value, None, record)
                }
                Some(false) => Ok(Outcome::Compared { record }),
                None => Ok(Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    detail: format!(
                        "`{}` is not resolved against the tested bound {}",
                        run.name,
                        real_text(&bound)
                    ),
                }),
            };
        }
        let Noise::Sigma(sig) = &run.noise else {
            return failed(format!("`{}` has no Gaussian sigma", run.name));
        };
        let sigma = sig
            .get(*i)
            .ok_or_else(|| Halt::Failed(format!("`{}` has no sigma for its row", run.name)))?;
        if cmp3(CmpOp::Gt, sigma, &Real::int(0)) != Some(true) {
            return Err(Halt::Blocked(
                RefusalReason::NonPositiveDefiniteCovariance,
                None,
                format!("`{}` has a non-positive Gaussian sigma", run.name),
            ));
        }
        let sigma_si = sigma.scale_unit(&run.scale);
        let excess = gap
            .div(&sigma_si)
            .ok_or_else(|| Halt::Failed("zero sigma".to_string()))?;
        self.put("excess", &excess);
        let locals = Env::from([("excess".to_string(), V::new(excess.clone()))]);
        let record = self.record_with(runs, &prediction, "excess", real_text(&excess), "1", None);
        self.verdict(ctx, &locals, "excess", &excess, None, record)
    }

    /// Larsson: coincidence-conditioned correlations at efficiency `eta` admit local models up to
    /// `min(4, 4 / eta - 2)`, so the compared bound must be at least that large.
    fn gate_postselection(&self, ctx: &Ctx<'_>, run: &ObsRun, op: CmpOp, bound: &Real) -> Run<()> {
        let label = format!("{}.select", run.name);
        let refuse = |reason: RefusalReason, detail: String| {
            Err(Halt::Blocked(reason, Some(label.clone()), detail))
        };
        for (mode, predicate) in &run.pending {
            if *mode != SelectMode::TruncateLatent {
                continue;
            }
            let eta = match &predicate.kind {
                ExprKind::Call { callee, args } if callee.dotted() == "coincidence" => {
                    named_arg(args, "efficiency")
                }
                _ => None,
            };
            let Some(eta) = eta else {
                return refuse(
                    RefusalReason::UnconsumedBias,
                    format!(
                        "the latent selection on `{}` is not a coincidence efficiency",
                        run.name
                    ),
                );
            };
            if !matches!(op, CmpOp::Le | CmpOp::Lt) {
                return refuse(
                    RefusalReason::UnconsumedBias,
                    "Larsson's bound only relaxes an upper bound".to_string(),
                );
            }
            let one = UnitScale::one();
            let eta = Ev::root(ctx, None, &one).real(eta, &Env::new())?;
            let zero = Real::int(0);
            if cmp3(CmpOp::Gt, &eta, &zero) != Some(true)
                || cmp3(CmpOp::Le, &eta, &Real::int(1)) != Some(true)
            {
                return refuse(
                    RefusalReason::DomainViolation,
                    format!(
                        "coincidence efficiency {} is not in (0, 1]",
                        real_text(&eta)
                    ),
                );
            }
            let larsson = Real::int(4)
                .div(&eta)
                .map(|x| x.sub(&Real::int(2)).min(&Real::int(4)))
                .ok_or_else(|| Halt::Failed("zero efficiency".to_string()))?;
            if cmp3(CmpOp::Ge, bound, &larsson) != Some(true) {
                return refuse(
                    RefusalReason::UnconsumedBias,
                    format!(
                        "the compared bound {} is below Larsson's postselected local bound {} at efficiency {}",
                        real_text(bound),
                        real_text(&larsson),
                        real_text(&eta)
                    ),
                );
            }
        }
        Ok(())
    }

    /// The fiducial template an observation is conditioned on: another observable in the same
    /// defining module conditioned on the same name.
    fn fiducial_of(&self, obs: &ResolvedObservable) -> Option<&'a ResolvedObservable> {
        let on = obs.stages.iter().find_map(|s| match &s.node {
            Stage::Conditioned {
                on,
                valid_when: Some(_),
                ..
            } => Some(on.text.as_str()),
            _ => None,
        })?;
        let obs_sym = symbol_id(self.p, &obs.name);
        let mut seen = BTreeSet::new();
        let peers: Vec<&'a ResolvedObservable> = self
            .p
            .observables
            .values()
            .filter(|o| {
                let sym = symbol_id(self.p, &o.name);
                sym.0 == obs_sym.0
                    && sym != obs_sym
                    && o.stages.iter().any(|s| {
                        matches!(&s.node, Stage::Conditioned { on: other, .. } if other.text == on)
                    })
                    && seen.insert(sym)
            })
            .collect();
        match peers.as_slice() {
            [only] => Some(*only),
            many => {
                let preds: Vec<&'a ResolvedObservable> = many
                    .iter()
                    .copied()
                    .filter(|o| o.layer == Layer::Prediction)
                    .collect();
                (preds.len() == 1).then(|| preds[0])
            }
        }
    }

    /// Evaluates every `valid when` premise row by row, the observation's own and those of every
    /// observable it stacks or descends from; `preds` are the model predictions on the selected rows.
    fn gate_validity(&mut self, ctx: &Ctx<'_>, run: &ObsRun, preds: Option<&[Real]>) -> Run<()> {
        let Some(obs) = self.p.observables.get(&run.name) else {
            return Ok(());
        };
        self.check_validity(ctx, obs, run, preds, false)?;
        self.gate_upstream_validity(ctx, obs)
    }

    fn gate_upstream_validity(&mut self, ctx: &Ctx<'_>, obs: &ResolvedObservable) -> Run<()> {
        for upstream in self.lineage_closure(obs) {
            if Self::validity_premises(upstream).is_empty() {
                continue;
            }
            let urun = self.forward(ctx, upstream, true)?;
            self.check_validity(ctx, upstream, &urun, None, true)?;
        }
        Ok(())
    }

    fn check_validity(
        &mut self,
        ctx: &Ctx<'_>,
        obs: &'a ResolvedObservable,
        run: &ObsRun,
        preds: Option<&[Real]>,
        stacked: bool,
    ) -> Run<()> {
        let conds = Self::validity_premises(obs);
        if conds.is_empty() {
            return Ok(());
        }
        let fiducial = match self.fiducial_of(obs) {
            Some(f) => {
                let frun = self.forward(ctx, f, false)?;
                if frun.vals.len() != run.vals.len() {
                    return Err(Halt::Blocked(
                        RefusalReason::AxisMismatch,
                        Some(f.name.clone()),
                        format!("`{}` and `{}` have different lengths", f.name, run.name),
                    ));
                }
                frun.vals
                    .iter()
                    .map(|v| v.scale_unit(&frun.scale))
                    .collect()
            }
            None => run
                .vals
                .iter()
                .map(|v| v.scale_unit(&run.scale))
                .collect::<Vec<_>>(),
        };
        for (a, &i) in run.selected.iter().enumerate() {
            let mut env = Env::from([
                (
                    "observed".to_string(),
                    V::new(run.vals[i].scale_unit(&run.scale)),
                ),
                ("fiducial".to_string(), V::new(fiducial[i].clone())),
            ]);
            if let Some(p) = preds.and_then(|p| p.get(a)) {
                env.insert("predicted".to_string(), V::new(p.scale_unit(&run.scale)));
            }
            let ev = Ev::root(ctx, Some(&run.rows[i]), &run.scale);
            for cond in &conds {
                let holds = match ev.truth(cond, &env) {
                    Ok(holds) => holds,
                    // A stacked input has no model prediction of its own to certify the premise against.
                    Err(_) if stacked => None,
                    Err(e) => return failed(format!("`{}` validity premise: {e}", run.name)),
                };
                if holds != Some(true) {
                    let how = if holds.is_none() {
                        "cannot be certified"
                    } else {
                        "fails"
                    };
                    return Err(Halt::Blocked(
                        RefusalReason::DomainViolation,
                        Some(run.name.clone()),
                        format!("the validity premise of `{}` {how} on row {i}", run.name),
                    ));
                }
            }
        }
        Ok(())
    }

    fn exclusion(&mut self, ctx: &Ctx<'_>, runs: &[ObsRun], model: &Model<'a>) -> Run<Outcome> {
        let [run] = runs else {
            return failed("exclusion contours take one observation");
        };
        let [i] = run.selected.as_slice() else {
            return failed("exclusion contours take one scalar limit");
        };
        let preds = self.predictions(ctx, run, model)?.vals;
        self.gate_validity(ctx, run, Some(&preds))?;
        let limit = run.vals[*i].clone();
        self.put("predicted", &preds[0]);
        self.put("limit", &limit);
        let record = self.record(
            runs,
            model,
            "predicted",
            real_text(&preds[0]),
            &run.unit,
            None,
        );
        let detail = format!(
            "predicted {} {} against the published limit {} {}",
            real_text(&preds[0]),
            run.unit,
            real_text(&limit),
            run.unit
        );
        Ok(match cmp3(CmpOp::Le, &preds[0], &limit) {
            Some(true) => Outcome::Compared { record },
            Some(false) => Outcome::Conflict {
                kind: ConflictKind::DeclaredBudgetExceeded,
                method: EvidenceMethod::StatisticalComparison,
                witness: detail,
            },
            None => Outcome::Unresolved {
                reason: UnresolvedReason::BoundTooLoose,
                detail,
            },
        })
    }

    fn verdict(
        &self,
        ctx: &Ctx<'_>,
        locals: &Env<V>,
        metric: &str,
        value: &Real,
        systematics: Option<Vec<String>>,
        record: ComparisonRecord,
    ) -> Run<Outcome> {
        let accepts = self.accepts();
        if accepts.is_empty() {
            return Ok(Outcome::Compared { record });
        }
        let one = UnitScale::one();
        let ev = Ev::root(ctx, None, &one);
        let mut truth = Some(true);
        for accept in accepts {
            truth = and3(truth, ev.truth(accept, locals)?);
        }
        let text = real_text(value);
        Ok(match truth {
            Some(true) => Outcome::Compared { record },
            Some(false) => Outcome::Conflict {
                kind: ConflictKind::DeclaredBudgetExceeded,
                method: EvidenceMethod::StatisticalComparison,
                witness: format!("{metric} = {text} lies outside the declared acceptance budget"),
            },
            None => match systematics {
                Some(limited_by) => Outcome::SystematicsLimited {
                    limited_by,
                    enclosure: text,
                },
                None => Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    detail: format!("{metric} enclosure {text} straddles the acceptance budget"),
                },
            },
        })
    }

    fn record(
        &self,
        runs: &[ObsRun],
        model: &Model<'a>,
        metric: &str,
        value: String,
        unit: &str,
        cov: Option<String>,
    ) -> ComparisonRecord {
        let prediction = match model {
            Model::Observable(o) => self
                .observable_tables(o)
                .into_iter()
                .next()
                .unwrap_or_else(|| format!("observable:{}", o.name)),
            Model::Plan(plan) => format!("bridge:{}", plan.id()),
            Model::Bound { cond, .. } => format!("condition:{}", cond.name),
        };
        self.record_with(runs, &prediction, metric, value, unit, cov)
    }

    fn observable_tables(&self, obs: &ResolvedObservable) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for s in &obs.stages {
            if let Stage::Value(e) = &s.node {
                visit_names(e, &mut |p| {
                    if let Some(LoadedArtifact::Table(_, sha)) =
                        self.prog.artifacts.get(&p.dotted())
                    {
                        out.insert(sha.clone());
                    }
                });
            }
        }
        out
    }

    fn record_with(
        &self,
        runs: &[ObsRun],
        prediction: &str,
        metric: &str,
        value: String,
        unit: &str,
        cov: Option<String>,
    ) -> ComparisonRecord {
        let join = |f: &dyn Fn(&ObsRun) -> String| runs.iter().map(f).collect::<Vec<_>>().join(";");
        let conditioning = join(&|r| {
            if r.conditioning.is_empty() {
                "unconditioned".to_string()
            } else {
                r.conditioning.join(";")
            }
        });
        ComparisonRecord {
            metric: metric.to_string(),
            conditioning,
            observation_sha256: join(&|r| {
                r.value_sha
                    .clone()
                    .unwrap_or_else(|| format!("inline:{}", r.name))
            }),
            prediction_sha256: prediction.to_string(),
            covariance_sha256: cov,
            axis_sha256: join(&|r| r.axis_sha.clone().unwrap_or_default()),
            value,
            unit: unit.to_string(),
        }
    }
}

/// Covariance block of a noise model on the selected rows, scaled by `factor` (a squared unit ratio).
fn covariance_block(noise: &Noise, sel: &[usize], factor: &Q) -> Run<Option<Vec<Vec<Q>>>> {
    let m = sel.len();
    Ok(match noise {
        Noise::Absent => None,
        Noise::Sigma(s) => {
            let mut c = vec![vec![q_zero(); m]; m];
            for (a, &i) in sel.iter().enumerate() {
                if s.get(i).is_some_and(|sig| !sig.lo().is_positive()) {
                    return Err(Halt::Blocked(
                        RefusalReason::NonPositiveDefiniteCovariance,
                        None,
                        format!("Gaussian sigma on row {i} is not positive"),
                    ));
                }
                let sig = s
                    .get(i)
                    .and_then(Real::exact)
                    .ok_or_else(|| Halt::Failed("Gaussian sigma must be exact".to_string()))?;
                c[a][a] = sig * sig * factor;
            }
            Some(c)
        }
        Noise::Cov(entries, _) => {
            let cell = |i: usize, j: usize| {
                entries
                    .get(i)
                    .and_then(|r| r.get(j))
                    .map(|c| c * factor)
                    .ok_or_else(|| {
                        Halt::Blocked(
                            RefusalReason::AxisMismatch,
                            None,
                            "the covariance does not cover the selected rows".to_string(),
                        )
                    })
            };
            Some(
                sel.iter()
                    .map(|&i| sel.iter().map(|&j| cell(i, j)).collect::<Run<Vec<_>>>())
                    .collect::<Run<Vec<_>>>()?,
            )
        }
        Noise::Null { .. } | Noise::Limit => {
            return failed("published tests carry no Gaussian covariance");
        }
    })
}

fn column(m: &[Vec<Q>], j: usize) -> Vec<Q> {
    m.iter().map(|row| row[j].clone()).collect()
}

/// A basis of the length-`m` row vectors orthogonal to every column in `columns`, by exact elimination,
/// so linearly dependent columns cost nothing.
fn left_null_basis(columns: &[Vec<Q>], m: usize) -> Vec<Vec<Q>> {
    let mut a: Vec<Vec<Q>> = columns.to_vec();
    let mut pivots: Vec<usize> = Vec::new();
    for c in 0..m {
        let r = pivots.len();
        let Some(found) = (r..a.len()).find(|&i| !a[i][c].is_zero()) else {
            continue;
        };
        a.swap(r, found);
        let inv = a[r][c].recip();
        for x in &mut a[r] {
            *x *= &inv;
        }
        let pivot = a[r].clone();
        for (i, row) in a.iter_mut().enumerate() {
            if i != r && !row[c].is_zero() {
                let f = row[c].clone();
                for (x, p) in row.iter_mut().zip(&pivot) {
                    *x -= &f * p;
                }
            }
        }
        pivots.push(c);
        if pivots.len() == a.len() {
            break;
        }
    }
    (0..m)
        .filter(|c| !pivots.contains(c))
        .map(|free| {
            let mut t = vec![q_zero(); m];
            t[free] = q_one();
            for (row, &pc) in pivots.iter().enumerate() {
                t[pc] = -a[row][free].clone();
            }
            t
        })
        .collect()
}

fn dot(a: &[Q], b: &[Q]) -> Q {
    a.iter()
        .zip(b)
        .filter(|(x, y)| !x.is_zero() && !y.is_zero())
        .map(|(x, y)| x * y)
        .sum()
}

/// `T V T^T`.
fn congruence(t: &[Vec<Q>], v: &[Vec<Q>]) -> Vec<Vec<Q>> {
    let tv: Vec<Vec<Q>> = t
        .iter()
        .map(|row| (0..v.len()).map(|j| dot(row, &column(v, j))).collect())
        .collect();
    tv.iter()
        .map(|a| t.iter().map(|b| dot(a, b)).collect())
        .collect()
}

/// Every primitive noise block must be positive definite on its own: a shared nuisance's rank-one term
/// added afterwards cannot repair an indefinite statistical covariance.
fn gate_primitive_spd(run: &ObsRun) -> Run<()> {
    check_primitive_blocks(run, |block| ldlt_factor(block).is_some())
}

fn check_primitive_blocks(run: &ObsRun, mut positive: impl FnMut(&[Vec<Q>]) -> bool) -> Run<()> {
    let mut valid = |block: &[Vec<Q>]| block.is_empty() || positive(block);
    let ok = if run.prims.is_empty() {
        match &run.noise {
            // Selection must never hide an indefinite primitive covariance.
            Noise::Cov(entries, _) => valid(entries),
            _ => covariance_block(&run.noise, &run.selected, &q_one())?
                .as_deref()
                .is_none_or(valid),
        }
    } else {
        run.prims.values().all(|p| valid(&p.cov))
    };
    if !ok {
        return Err(Halt::Blocked(
            RefusalReason::NonPositiveDefiniteCovariance,
            Some(run.name.clone()),
            format!(
                "the statistical covariance of `{}` is not positive definite on its own",
                run.name
            ),
        ));
    }
    Ok(())
}

struct Ldlt {
    l: Vec<Vec<Q>>,
    d: Vec<Q>,
}

impl Ldlt {
    fn forward(&self, v: &[Real]) -> Vec<Real> {
        let mut y: Vec<Real> = Vec::with_capacity(v.len());
        for (i, vi) in v.iter().enumerate() {
            let mut s = vi.clone();
            for (j, yj) in y.iter().enumerate() {
                if !self.l[i][j].is_zero() {
                    s = s.sub(&yj.scale(&self.l[i][j]));
                }
            }
            y.push(s);
        }
        y
    }

    fn quad(&self, v: &[Real]) -> Real {
        let y = self.forward(v);
        y.iter().zip(&self.d).fold(Real::int(0), |acc, (yi, di)| {
            acc.add(&yi.sq().unscale(di).expect("positive pivot"))
        })
    }

    fn bilin(&self, u: &[Real], v: &[Real]) -> Real {
        let (yu, yv) = (self.forward(u), self.forward(v));
        yu.iter()
            .zip(&yv)
            .zip(&self.d)
            .fold(Real::int(0), |acc, ((a, b), di)| {
                acc.add(&a.mul(b).unscale(di).expect("positive pivot"))
            })
    }
}

/// Range of `q(delta) = (r - A delta)^T C^-1 (r - A delta)` over the box `|delta_j| <= b_j`: the convex
/// maximum sits at a vertex; the minimum is at a vertex or at the unconstrained optimum.
fn box_chi2(f: &Ldlt, r: &[Real], boxes: &[(String, Q, Vec<Q>)]) -> (Q, Q) {
    let k = boxes.len();
    let mut hi: Option<Q> = None;
    let mut lo_cands: Vec<Q> = Vec::new();
    for mask in 0..(1usize << k) {
        let rv: Vec<Real> = r
            .iter()
            .enumerate()
            .map(|(i, ri)| {
                let shift = boxes
                    .iter()
                    .enumerate()
                    .fold(q_zero(), |acc, (j, (_, b, w))| {
                        let sign = if (mask >> j) & 1 == 1 {
                            q_one()
                        } else {
                            -q_one()
                        };
                        acc + sign * b * &w[i]
                    });
                ri.sub(&Real::Exact(shift))
            })
            .collect();
        let q = f.quad(&rv);
        let qh = q.hi();
        if hi.as_ref().is_none_or(|h| qh > *h) {
            hi = Some(qh);
        }
        lo_cands.push(q.lo());
    }
    let a: Vec<Vec<Real>> = boxes
        .iter()
        .map(|(_, _, w)| w.iter().map(|x| Real::Exact(x.clone())).collect())
        .collect();
    let q0 = f.quad(r);
    let alpha: Vec<Real> = a.iter().map(|aj| f.bilin(aj, r)).collect();
    let gram: Vec<Vec<Q>> = a
        .iter()
        .map(|aj| {
            a.iter()
                .map(|al| f.bilin(aj, al).exact().cloned().unwrap_or_else(q_zero))
                .collect()
        })
        .collect();
    if k == 1 {
        let beta = &gram[0][0];
        if beta.is_positive() {
            let beta = Real::Exact(beta.clone());
            let b = &boxes[0].1;
            if let Some(star) = alpha[0].div(&beta)
                && star.lo() <= *b
                && star.hi() >= -b
                && let Some(drop) = alpha[0].sq().div(&beta)
            {
                lo_cands.push(q0.sub(&drop).lo());
            }
        }
    } else {
        match ldlt_factor(&gram) {
            Some((l, d)) => lo_cands.push(q0.sub(&Ldlt { l, d }.quad(&alpha)).lo()),
            None => lo_cands.push(q_zero()),
        }
    }
    let lo = lo_cands
        .into_iter()
        .reduce(|x, y| if y < x { y } else { x })
        .unwrap_or_else(q_zero);
    let lo = if lo.is_negative() { q_zero() } else { lo };
    (lo, hi.unwrap_or_else(q_zero))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::MemoryStore;
    use crate::syntax::diag::Severity;
    use crate::syntax::elab::elaborate;
    use crate::syntax::parser::parse;
    use crate::syntax::resolve::resolve_modules;
    use crate::syntax::span::{FileId, SourceFile};
    use sha2::{Digest, Sha256};

    const DATA: &[(&str, &[u8])] = &[
        (
            "desi_bao.axes.json",
            include_bytes!("../../examples/data/desi_bao.axes.json"),
        ),
        (
            "desi_bao.cov.json",
            include_bytes!("../../examples/data/desi_bao.cov.json"),
        ),
        (
            "desi_bao.table.json",
            include_bytes!("../../examples/data/desi_bao.table.json"),
        ),
        (
            "desi_bao.template.json",
            include_bytes!("../../examples/data/desi_bao.template.json"),
        ),
        (
            "ngc3198.axes.json",
            include_bytes!("../../examples/data/ngc3198.axes.json"),
        ),
        (
            "ngc3198.table.json",
            include_bytes!("../../examples/data/ngc3198.table.json"),
        ),
        (
            "sn.axes.json",
            include_bytes!("../../examples/data/sn.axes.json"),
        ),
        (
            "sn.cov_stat.json",
            include_bytes!("../../examples/data/sn.cov_stat.json"),
        ),
        (
            "sn.table.json",
            include_bytes!("../../examples/data/sn.table.json"),
        ),
    ];

    const DESI: &str = include_str!("../../examples/cosmology/desi_bao.plumb");
    const JOINT: &str = include_str!("../../examples/cosmology/joint_mean.plumb");
    const ROTATION: &str = include_str!("../../examples/cosmology/rotation_curve.plumb");
    const SN: &str = include_str!("../../examples/cosmology/sn_photometry.plumb");
    const LIV: &str = include_str!("../../examples/gravity/lorentz_violation.plumb");
    const STATIC: &str = include_str!("../../examples/gravity/static_support.plumb");
    const MUON: &str = include_str!("../../examples/particle/muon_g2.plumb");
    const BELL: &str = include_str!("../../examples/quantum/bell_chsh.plumb");
    const LAMB: &str = include_str!("../../examples/quantum/lamb_shift.plumb");

    fn sha(bytes: &[u8]) -> String {
        Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }

    fn data(name: &str) -> serde_json::Value {
        let bytes = DATA.iter().find(|(n, _)| *n == name).unwrap().1;
        serde_json::from_slice(bytes).unwrap()
    }

    #[derive(Clone)]
    struct Case {
        src: String,
        paths: BTreeMap<String, String>,
        blobs: BTreeMap<String, Vec<u8>>,
    }

    impl Case {
        fn new(src: &str) -> Self {
            let mut paths = BTreeMap::new();
            let mut blobs = BTreeMap::new();
            for (name, bytes) in DATA {
                let digest = sha(bytes);
                paths.insert(format!("data/{name}"), digest.clone());
                blobs.insert(digest, bytes.to_vec());
            }
            Self {
                src: src.to_string(),
                paths,
                blobs,
            }
        }

        fn edit(mut self, from: &str, to: &str) -> Self {
            assert!(self.src.contains(from), "edit anchor `{from}` missing");
            self.src = self.src.replacen(from, to, 1);
            self
        }

        /// Replace the bytes of the artifact `original` (`"desi_bao.table.json"`).
        fn artifact(mut self, original: &str, value: &serde_json::Value) -> Self {
            let bytes = serde_json::to_vec_pretty(value).unwrap();
            let digest = sha(&bytes);
            self.paths
                .insert(format!("data/{original}"), digest.clone());
            self.blobs.insert(digest, bytes);
            self
        }

        fn without(mut self, original: &str) -> Self {
            if let Some(digest) = self.paths.get(&format!("data/{original}")).cloned() {
                self.blobs.remove(&digest);
            }
            self
        }

        fn edit_all(mut self, from: &str, to: &str) -> Self {
            assert!(self.src.contains(from), "edit anchor `{from}` missing");
            self.src = self.src.replace(from, to);
            self
        }

        fn blob(mut self, path: &str, bytes: Vec<u8>) -> Self {
            let digest = sha(&bytes);
            self.paths.insert(path.to_string(), digest.clone());
            self.blobs.insert(digest, bytes);
            self
        }

        fn run(&self) -> BTreeMap<String, Finding> {
            self.run_with(true)
        }

        /// Evaluates even when the elaborator reports errors, to exercise the kernel's own gates.
        fn run_lenient(&self) -> BTreeMap<String, Finding> {
            self.run_with(false)
        }

        fn run_with(&self, strict: bool) -> BTreeMap<String, Finding> {
            let mut store = MemoryStore::default();
            for (path, digest) in &self.paths {
                store.pin_path(path.clone(), digest.clone());
            }
            for (digest, bytes) in &self.blobs {
                store.insert(digest.clone(), bytes.clone());
            }
            let file = SourceFile::with_id(FileId(0), "case.plumb", self.src.clone());
            let parsed = parse(&file);
            let (resolved, mut diags) = resolve_modules(&[parsed.module]);
            diags.extend(parsed.diagnostics);
            let (elab, more) = elaborate(resolved, std::slice::from_ref(&file), &store);
            diags.extend(more);
            let errors: Vec<_> = diags
                .iter()
                .filter(|d| d.severity == Severity::Error)
                .map(|d| d.message.clone())
                .collect();
            assert!(!strict || errors.is_empty(), "diagnostics: {errors:?}");
            elab.resolved
                .compares
                .values()
                .map(|c| (c.name.clone(), evaluate_compare(&elab, c)))
                .collect()
        }
    }

    fn q(s: &str) -> Q {
        q_from_str(s).unwrap()
    }

    fn measure(f: &Finding, key: &str) -> Q {
        let raw = f
            .measures
            .get(key)
            .unwrap_or_else(|| panic!("`{}` lacks `{key}`: {:?}", f.obligation_id, f.measures));
        q(raw)
    }

    fn class(f: &Finding) -> &'static str {
        f.disposition.class_key()
    }

    fn blocked(f: &Finding) -> (RefusalReason, Option<String>) {
        match &f.disposition {
            Disposition::Blocked {
                reason, blocked_by, ..
            } => (*reason, blocked_by.clone()),
            other => panic!("`{}` not blocked: {other:?}", f.obligation_id),
        }
    }

    fn conflict_kind(f: &Finding) -> ConflictKind {
        match &f.disposition {
            Disposition::Evaluated {
                outcome: Outcome::Conflict { kind, .. },
            } => *kind,
            other => panic!("`{}` not a conflict: {other:?}", f.obligation_id),
        }
    }

    fn assert_canonical(f: &Finding) {
        for (k, v) in &f.measures {
            assert!(
                !v.contains('.') && !v.contains('e'),
                "`{}`.{k} = {v} is not a canonical rational",
                f.obligation_id
            );
        }
    }

    #[test]
    fn joint_mean_sums_independent_anchors() {
        let out = Case::new(JOINT).run();
        for name in ["anchor_1_alone", "anchor_2_alone"] {
            assert_eq!(class(&out[name]), "compared");
            assert_eq!(measure(&out[name], "chi2"), q_zero());
        }
        let joint = &out["joint_anchors"];
        assert_eq!(conflict_kind(joint), ConflictKind::DeclaredBudgetExceeded);
        assert_eq!(measure(joint, "chi2"), q_int(200));
        assert_eq!(
            joint.bridge_id.as_deref(),
            Some("shared_mean.statistics.shared_mean")
        );
        assert_eq!(joint.active_biases, ["anchor_1.noise", "anchor_2.noise"]);

        let shifted = Case::new(JOINT)
            .edit("= 2 +-", "= 3/10 +-")
            .edit("at theta = 1\n", "at theta = 1 / 10\n")
            .run();
        assert_eq!(
            class(&shifted["joint_anchors"]),
            "compared",
            "{:?}",
            shifted["joint_anchors"]
        );
        assert_eq!(measure(&shifted["joint_anchors"], "chi2"), q_int(5));

        let cut = Case::new(JOINT)
            .edit(
                "= 0 +- 1 / 10\n  assuming stat.independent_gaussian_anchors",
                "= 0 +- 1 / 10 {\n  assuming stat.independent_gaussian_anchors\n  select truncate observed x < 1\n}",
            )
            .run();
        assert_eq!(
            blocked(&cut["anchor_1_alone"]),
            (
                RefusalReason::UnconsumedBias,
                Some("anchor_1.select".to_string())
            )
        );
    }

    #[test]
    fn muon_branches_and_joint_refusal() {
        let out = Case::new(MUON).run();
        let old = &out["muon_vs_dispersive_2020"];
        assert_eq!(conflict_kind(old), ConflictKind::DeclaredBudgetExceeded);
        assert_eq!(measure(old, "residual"), q("523/2"));
        let chi2_old = q("261.5") * q("261.5") / (q("14.5") * q("14.5") + q_int(43 * 43));
        assert_eq!(measure(old, "chi2"), chi2_old);
        let new = &out["muon_vs_lattice_2025"];
        assert_eq!(class(new), "compared");
        assert_eq!(measure(new, "residual"), q("77/2"));
        assert_eq!(
            blocked(&out["muon_vs_both_branches"]),
            (RefusalReason::UnknownDatasetDependence, None)
        );
        let single = Case::new(MUON)
            .edit("joint(a_mu_sm_2020, a_mu_sm_2025)", "a_mu_sm_2025")
            .run();
        assert_eq!(class(&single["muon_vs_both_branches"]), "compared");
        for f in out.values() {
            assert_canonical(f);
        }
    }

    #[test]
    fn desi_template_chi2_is_exact() {
        let out = Case::new(DESI).run();
        let t = &out["desi_vs_synthetic_template"];
        assert_eq!(class(t), "compared");
        assert_eq!(measure(t, "chi2"), q("3229/2100"));
        assert_eq!(
            blocked(&out["desi_without_cdm"]),
            (
                RefusalReason::IncompatibleConditioning,
                Some("ontology.cold_dark_matter".to_string())
            )
        );
    }

    #[test]
    fn desi_cdm_bridge_encloses_the_reference_chi2() {
        let out = Case::new(DESI).run();
        let f = &out["desi_with_cdm"];
        assert_eq!(class(f), "compared");
        assert_eq!(
            f.bridge_id.as_deref(),
            Some("flat_flrw_free_ruler.bao_ratios")
        );
        let (lo, hi) = (measure(f, "chi2.lo"), measure(f, "chi2.hi"));
        assert!(
            lo <= q("11.229058808") && q("11.229058807") <= hi,
            "[{lo}, {hi}]"
        );
        assert!(
            &hi - &lo < q("1e-6"),
            "width {}",
            (&hi - &lo).to_f64().unwrap_or(0.0)
        );
        assert_canonical(f);

        let shifted = Case::new(DESI)
            .edit(
                "Omega_m = 0.2975\n  accept chi2 <= 22.362\n  by",
                "Omega_m = 0.3100\n  accept chi2 <= 22.362\n  by",
            )
            .run();
        let s = &shifted["desi_with_cdm"];
        assert_eq!(conflict_kind(s), ConflictKind::DeclaredBudgetExceeded);
        let (lo, hi) = (measure(s, "chi2.lo"), measure(s, "chi2.hi"));
        assert!(
            lo <= q("24.892352208") && q("24.892352206") <= hi,
            "[{lo}, {hi}]"
        );
    }

    fn swap_rows(v: &serde_json::Value, key: &str, i: usize, j: usize) -> serde_json::Value {
        let mut v = v.clone();
        v[key].as_array_mut().unwrap().swap(i, j);
        v
    }

    #[test]
    fn desi_axis_gates() {
        let table = data("desi_bao.table.json");
        let swapped = Case::new(DESI)
            .artifact("desi_bao.table.json", &swap_rows(&table, "rows", 11, 12))
            .run();
        assert_eq!(
            blocked(&swapped["desi_vs_synthetic_template"]).0,
            RefusalReason::AxisMismatch
        );

        let axes = swap_rows(&data("desi_bao.axes.json"), "items", 11, 12);
        let ax_sha = sha(&serde_json::to_vec_pretty(&axes).unwrap());
        let with_sha = |mut v: serde_json::Value| {
            v["axis_manifest_sha256"] = serde_json::Value::String(ax_sha.clone());
            v
        };
        let mut cov = data("desi_bao.cov.json");
        cov["labels"].as_array_mut().unwrap().swap(11, 12);
        let entries = cov["entries"].as_array_mut().unwrap();
        entries.swap(11, 12);
        for row in entries.iter_mut() {
            row.as_array_mut().unwrap().swap(11, 12);
        }
        let permuted = Case::new(DESI)
            .artifact("desi_bao.axes.json", &axes)
            .artifact(
                "desi_bao.table.json",
                &with_sha(swap_rows(&table, "rows", 11, 12)),
            )
            .artifact(
                "desi_bao.template.json",
                &with_sha(swap_rows(&data("desi_bao.template.json"), "rows", 11, 12)),
            )
            .artifact("desi_bao.cov.json", &with_sha(cov))
            .run();
        let t = &permuted["desi_vs_synthetic_template"];
        assert_eq!(measure(t, "chi2"), q("3229/2100"));
        assert_eq!(class(&permuted["desi_with_cdm"]), "compared");
    }

    #[test]
    fn desi_covariance_and_asset_gates() {
        let cov = data("desi_bao.cov.json");
        for (i, j, v) in [(1, 2, "-0.064"), (0, 0, "-0.0064")] {
            let mut bad = cov.clone();
            bad["entries"][i][j] = serde_json::Value::String(v.to_string());
            bad["entries"][j][i] = serde_json::Value::String(v.to_string());
            let out = Case::new(DESI).artifact("desi_bao.cov.json", &bad).run();
            assert_eq!(
                blocked(&out["desi_vs_synthetic_template"]).0,
                RefusalReason::NonPositiveDefiniteCovariance
            );
        }
        let missing = Case::new(DESI).without("desi_bao.cov.json").run();
        for name in ["desi_vs_synthetic_template", "desi_with_cdm"] {
            assert_eq!(
                blocked(&missing[name]),
                (RefusalReason::MissingAsset, Some("desi_cov".to_string()))
            );
        }
        let no_values = Case::new(DESI).without("desi_bao.table.json").run();
        for name in ["desi_vs_synthetic_template", "desi_with_cdm"] {
            assert_eq!(
                blocked(&no_values[name]),
                (RefusalReason::MissingAsset, Some("desi_values".to_string()))
            );
        }
        let mut hole_case = Case::new(DESI);
        hole_case.paths.remove("data/desi_bao.cov.json");
        let hole = hole_case.run();
        assert_eq!(
            blocked(&hole["desi_vs_synthetic_template"]).0,
            RefusalReason::MissingAsset
        );
    }

    fn with_eta(eta: &str) -> BTreeMap<String, Finding> {
        Case::new(BELL)
            .edit("def eta_weihs = 1 / 20", &format!("def eta_weihs = {eta}"))
            .run()
    }

    #[test]
    fn bell_null_tests_and_larsson_sweep() {
        let out = Case::new(BELL).run();
        let five = &out["hensen_excludes_local_at_5pct"];
        assert_eq!(conflict_kind(five), ConflictKind::DeclaredBudgetExceeded);
        assert_eq!(measure(five, "p_value"), q("39/1000"));
        assert_eq!(class(&out["hensen_excludes_local_at_1pct"]), "compared");
        assert_eq!(
            blocked(&out["weihs_naive"]),
            (
                RefusalReason::UnconsumedBias,
                Some("weihs_1998.select".to_string())
            )
        );
        let fair = &out["weihs_fair_sampling"];
        assert_eq!(conflict_kind(fair), ConflictKind::DeclaredBudgetExceeded);
        assert_eq!(measure(fair, "excess"), q("73/2"));

        for (eta, bound, excess, conflicts) in [
            ("1/20", "4", "-127/2", false),
            ("400/473", "273/100", "0", false),
            ("401/473", "1090/401", "473/802", false),
            ("401/463", "1050/401", "4473/802", true),
        ] {
            let out = with_eta(eta);
            let f = &out["weihs_efficiency_aware"];
            assert_eq!(measure(f, "bound"), q(bound), "eta = {eta}");
            assert_eq!(measure(f, "excess"), q(excess), "eta = {eta}");
            assert_eq!(class(f), if conflicts { "conflict" } else { "compared" });
            assert_eq!(
                blocked(&out["weihs_naive"]).0,
                RefusalReason::UnconsumedBias
            );
        }
        let dropped = Case::new(BELL)
            .edit(
                "  assuming stat.fair_sampling\n  accept excess",
                "  accept excess",
            )
            .run();
        assert_eq!(
            blocked(&dropped["weihs_fair_sampling"]).1.as_deref(),
            Some("weihs_1998.select")
        );
    }

    #[test]
    fn static_support_conditioning_and_bridges() {
        let out = Case::new(STATIC).run();
        let gr = &out["gr_vs_cassini"];
        assert_eq!(class(gr), "compared");
        assert_eq!(measure(gr, "chi2"), q("441/529"));
        let lapse = &out["lapse_vs_cassini"];
        assert_eq!(conflict_kind(lapse), ConflictKind::DeclaredBudgetExceeded);
        assert_eq!(measure(lapse, "predicted"), q_int(-1));
        let r = q("2.1e-5") + q_one();
        assert_eq!(
            measure(lapse, "chi2"),
            &r * &r / (q("2.3e-5") * q("2.3e-5"))
        );
        assert_eq!(
            blocked(&out["yukawa_vs_cassini"]),
            (
                RefusalReason::IncompatibleConditioning,
                Some("regime.ppn_expandable".to_string())
            )
        );
        assert_eq!(
            blocked(&out["yukawa_vs_torsion_balance"]).0,
            RefusalReason::MissingBridge
        );

        let granted = Case::new(STATIC)
            .edit(
                "assume regime.static_spherical_vacuum\n  def support_ratio(x) = 1 + alpha",
                "assume regime.static_spherical_vacuum, regime.ppn_expandable, ontology.universal_metric_coupling\n  def support_ratio(x) = 1 + alpha",
            )
            .run();
        assert_eq!(
            blocked(&granted["yukawa_vs_cassini"]).0,
            RefusalReason::MissingBridge
        );

        let bridged = Case::new(STATIC)
            .edit(
                "compare yukawa_vs_torsion_balance: lee_2020_yukawa_range ~ yukawa_point_mass\n  at alpha = 1 / 10",
                "compare yukawa_vs_torsion_balance: lee_2020_yukawa_range ~ yukawa_point_mass\n  at alpha = 1",
            );
        let src = format!(
            "{}\ndef r_g_lab = 1e-25 um\n",
            bridged.src.replace("theory yukawa_point_mass {", "theory yukawa_point_mass {\n  predict gravity.yukawa_range_limit_unit_strength = lambda_rg * r_g_lab")
        );
        let out = Case::new(&src).run();
        let f = &out["yukawa_vs_torsion_balance"];
        assert_eq!(class(f), "compared", "{:?}", f);
        assert_eq!(measure(f, "predicted"), q("2e-23"));
        assert_eq!(
            f.bridge_id.as_deref(),
            Some("yukawa_point_mass.gravity.yukawa_range_limit_unit_strength")
        );
    }

    fn liv_residual() -> Q {
        q("-1.20") - q("-299/183")
    }

    fn with_tau(tau: &str) -> BTreeMap<String, Finding> {
        Case::new(LIV).edit("= 0.25 s", &format!("= {tau} s")).run()
    }

    #[test]
    fn lorentz_violation_bounded_source_lag() {
        let r = liv_residual();
        assert_eq!(r, q("397/915"));
        let sigma2 = q("1/100");
        let range = |b: Q| {
            let near = (r.abs() - &b).max(q_zero());
            (
                &near * &near / &sigma2,
                (r.abs() + &b) * (r.abs() + &b) / &sigma2,
            )
        };

        let base = Case::new(LIV).run();
        let f = &base["grb_vs_liv"];
        assert_eq!(measure(f, "predicted"), q("-299/183"));
        assert_eq!(measure(f, "residual"), r);
        let (lo, hi) = range(q("1/2"));
        assert_eq!((measure(f, "chi2.lo"), measure(f, "chi2.hi")), (lo, hi));
        match &f.disposition {
            Disposition::Evaluated {
                outcome: Outcome::SystematicsLimited { limited_by, .. },
            } => assert_eq!(limited_by, &["grb_synthetic_lag.source_lag"]),
            other => panic!("{other:?}"),
        }

        let zero = &with_tau("0")["grb_vs_liv"];
        assert_eq!(class(zero), "conflict");
        assert_eq!(measure(zero, "chi2"), &r * &r / &sigma2);

        let small = &with_tau("0.01")["grb_vs_liv"];
        assert_eq!(conflict_kind(small), ConflictKind::DeclaredBudgetExceeded);
        let (lo, hi) = range(q("1/50"));
        assert_eq!(
            (measure(small, "chi2.lo"), measure(small, "chi2.hi")),
            (lo, hi)
        );

        let huge = &with_tau("25")["grb_vs_liv"];
        assert_eq!(class(huge), "systematics_limited");
        let (lo, hi) = range(q_int(50));
        assert_eq!(
            (measure(huge, "chi2.lo"), measure(huge, "chi2.hi")),
            (lo, hi)
        );

        let free = Case::new(LIV)
            .edit(
                "abs(delta) <= (1 + z_burst) * tau_src_max",
                "abs(delta) <= inf",
            )
            .run();
        assert_eq!(class(&free["grb_vs_liv"]), "non_identifiable");

        let tenfold = Case::new(LIV)
            .edit("E_QG = 1.22e19 GeV, H0", "E_QG = 1.22e20 GeV, H0")
            .run();
        assert_eq!(measure(&tenfold["grb_vs_liv"], "predicted"), q("-299/1830"));
        let equal = Case::new(LIV)
            .edit(
                "delay_prop(30 GeV, 0.1 GeV, z_burst)",
                "delay_prop(30 GeV, 30 GeV, z_burst)",
            )
            .run();
        assert_eq!(measure(&equal["grb_vs_liv"], "predicted"), q_zero());
    }

    #[test]
    fn lamb_interval_is_exactly_zero() {
        let out = Case::new(LAMB).run();
        let f = &out["lamb_vs_dirac"];
        assert_eq!(conflict_kind(f), ConflictKind::DeclaredBudgetExceeded);
        assert_eq!(measure(f, "predicted"), q_zero());
        assert_eq!(measure(f, "residual"), q("1057.845"));
        assert_eq!(
            measure(f, "chi2"),
            q("1057.845") * q("1057.845") / (q("0.009") * q("0.009"))
        );
        let wide = Case::new(LAMB).edit("+- 0.009 MHz", "+- 300 MHz").run();
        assert_eq!(class(&wide["lamb_vs_dirac"]), "compared");
    }

    #[test]
    fn sn_selection_order_and_bias_stack() {
        let out = Case::new(SN).run();
        let f = &out["sn_vs_lcdm"];
        assert_eq!(measure(f, "n_selected"), q_int(7));
        assert_eq!(
            blocked(f),
            (
                RefusalReason::UnconsumedBias,
                Some("sn_mag.select".to_string())
            )
        );
        assert_eq!(
            f.active_biases,
            [
                "sn_mag.transform",
                "sn_mag.shared.zp_cal",
                "sn_mag.host_dust",
                "sn_mag.noise",
                "sn_mag.select"
            ]
        );

        let moved = Case::new(SN)
            .edit("  transform x => x - 0.012 mag\n", "")
            .edit(
                "  select truncate observed x < 24.5 mag\n",
                "  select truncate observed x < 24.5 mag\n  transform x => x - 0.012 mag\n",
            )
            .run();
        let m = &moved["sn_vs_lcdm"];
        assert_eq!(measure(m, "n_selected"), q_int(6));
        assert_eq!(blocked(m).1.as_deref(), Some("sn_mag.select"));
        assert_eq!(
            m.active_biases.last().map(String::as_str),
            Some("sn_mag.transform")
        );

        let shifted = Case::new(SN).edit("x - 0.012 mag", "x + 0.300 mag").run();
        assert_eq!(measure(&shifted["sn_vs_lcdm"], "n_selected"), q_int(4));

        let untruncated = Case::new(SN)
            .edit("  select truncate observed x < 24.5 mag\n", "")
            .run();
        let u = &untruncated["sn_vs_lcdm"];
        assert_eq!(class(u), "compared", "{:?}", u.disposition);
        assert!(measure(u, "chi2.hi") < q_one());

        let unwired = Case::new(SN)
            .edit("  select truncate observed x < 24.5 mag\n", "")
            .edit(
                "  predict photometry.peak_mag_b(z) = M + 5 * log10((1 + z) * c * I_flat(z, Omega_m) / (H0 * 10 pc))\n",
                "",
            )
            .edit("sn_mag ~ lcdm_mag.photometry.peak_mag_b", "sn_mag ~ lcdm_mag")
            .run();
        assert_eq!(
            blocked(&unwired["sn_vs_lcdm"]).0,
            RefusalReason::MissingBridge
        );
    }

    #[test]
    fn rotation_curve_beam_smearing_vertices() {
        let out = Case::new(ROTATION).run();
        for (name, lo, hi, cls) in [
            ("ngc3198_baryons", "1782.13494", "1825.49071", "conflict"),
            ("ngc3198_mond", "0.617534", "3.345253", "compared"),
            ("ngc3198_nfw", "0.474975", "1.730674", "compared"),
        ] {
            let f = &out[name];
            assert_eq!(class(f), cls, "{name}: {:?}", f.disposition);
            assert_eq!(measure(f, "n_selected"), q_int(7));
            let tol = q("1e-5");
            let (l, h) = (measure(f, "chi2.lo"), measure(f, "chi2.hi"));
            assert!(
                (&l - q(lo)).abs() < tol && (&h - q(hi)).abs() < tol,
                "{name}: [{l}, {h}]"
            );
            assert_canonical(f);
        }
        let latent = Case::new(ROTATION)
            .edit("select mask covariate", "select truncate latent")
            .run();
        assert_eq!(
            blocked(&latent["ngc3198_baryons"]).1.as_deref(),
            Some("ngc3198_vlos.select")
        );
        let missing = Case::new(ROTATION).without("ngc3198.table.json").run();
        for name in ["ngc3198_baryons", "ngc3198_mond", "ngc3198_nfw"] {
            assert_eq!(
                blocked(&missing[name]),
                (RefusalReason::MissingAsset, Some("ngc3198".to_string()))
            );
        }
    }

    const TOY: &str = "import std.statistics

assumption stat.toy_gaussian : StatisticalModel

role demo.x : Dimensionless
measurement toy : demo.x as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming stat.toy_gaussian
}

theory toy_model {
  theta : Dimensionless
  predict demo.x = theta
}

compare toy_vs_model : toy ~ toy_model.demo.x
  at     theta = 0
  accept chi2 <= 1000
  by bounded_gaussian
";

    fn unassessed(f: &Finding) {
        assert_eq!(class(f), "unassessed", "{:?}", f.disposition);
        assert!(matches!(f.execution, ExecutionState::Failed { .. }));
    }

    #[test]
    fn select_before_value_is_refused_without_panicking() {
        let out = Case::new(TOY)
            .edit(
                "  value 0\n",
                "  select truncate observed x < 1\n  value 0\n",
            )
            .run();
        unassessed(&out["toy_vs_model"]);
        let masked = Case::new(TOY)
            .edit("  value 0\n", "  select mask covariate 1 > 0\n  value 0\n")
            .run();
        assert_eq!(class(&masked["toy_vs_model"]), "compared");
    }

    #[test]
    fn scalar_mask_with_a_false_constant_predicate_drops_the_row() {
        let out = Case::new(TOY)
            .edit("  value 0\n", "  value 0\n  select mask covariate 0 > 1\n")
            .run();
        unassessed(&out["toy_vs_model"]);
    }

    #[test]
    fn scalar_with_a_non_unit_covariance_is_an_axis_mismatch() {
        let axes = DATA[0].1;
        for entries in [
            serde_json::json!([]),
            serde_json::json!([["1", "0"], ["0", "1"]]),
        ] {
            let labels: Vec<String> = (0..entries.as_array().unwrap().len())
                .map(|i| format!("r{i}"))
                .collect();
            let matrix = serde_json::to_vec_pretty(&serde_json::json!({
                "schema_version": "plumb.matrix/v0",
                "id": "toy_cov",
                "axis_manifest_sha256": sha(axes),
                "labels": labels,
                "includes": [],
                "entries": entries,
            }))
            .unwrap();
            let src = Case::new(TOY)
                .edit(
                    "measurement toy",
                    "artifact desi_axes : Axes from \"data/desi_bao.axes.json\" rows 13\n\nartifact toy_cov : Matrix from \"data/toy_cov.json\" axes desi_axes\n\nmeasurement toy",
                )
                .edit("gaussian(sigma = 1)", "gaussian(cov = toy_cov)")
                .blob("data/toy_cov.json", matrix);
            let out = src.run();
            assert_eq!(
                blocked(&out["toy_vs_model"]),
                (RefusalReason::AxisMismatch, Some("toy_cov".to_string()))
            );
        }
    }

    #[test]
    fn fair_sampling_is_recognised_by_kind_not_name() {
        let renamed = Case::new(BELL)
            .edit_all("stat.fair_sampling", "stat.my_sampling")
            .run();
        assert_eq!(
            blocked(&renamed["weihs_naive"]),
            (
                RefusalReason::UnconsumedBias,
                Some("weihs_1998.select".to_string())
            )
        );
        let fair = &renamed["weihs_fair_sampling"];
        assert_eq!(conflict_kind(fair), ConflictKind::DeclaredBudgetExceeded);
        assert_eq!(measure(fair, "excess"), q("73/2"));

        let calibration = Case::new(BELL)
            .edit(
                "  stat.fair_sampling \"",
                "}\nassumptions CalibrationAndInstrument {\n  stat.fair_sampling \"",
            )
            .run();
        assert_eq!(
            blocked(&calibration["weihs_fair_sampling"]),
            (
                RefusalReason::UnconsumedBias,
                Some("weihs_1998.select".to_string())
            )
        );

        let restated = Case::new(BELL)
            .edit(
                "  assuming stat.fair_sampling\n  accept excess",
                "  assuming stat.gaussian_chsh\n  accept excess",
            )
            .run();
        assert_eq!(
            blocked(&restated["weihs_fair_sampling"]).0,
            RefusalReason::UnconsumedBias
        );
    }

    #[test]
    fn postselected_bound_requires_the_larsson_bound() {
        let naive = Case::new(BELL)
            .edit(
                "chsh_bound(local_hidden_variables.chsh_max_postselected(eta_weihs))",
                "chsh_bound(local_hidden_variables.chsh_max)",
            )
            .run();
        assert_eq!(
            blocked(&naive["weihs_efficiency_aware"]),
            (
                RefusalReason::UnconsumedBias,
                Some("weihs_1998.select".to_string())
            )
        );
        let out = with_eta("2");
        assert_eq!(
            blocked(&out["weihs_efficiency_aware"]),
            (
                RefusalReason::DomainViolation,
                Some("weihs_1998.select".to_string())
            )
        );
        let opaque = Case::new(BELL)
            .edit(
                "select truncate latent coincidence(efficiency = eta_weihs)",
                "select truncate latent x > 0",
            )
            .run();
        assert_eq!(
            blocked(&opaque["weihs_efficiency_aware"]).0,
            RefusalReason::UnconsumedBias
        );
    }

    #[test]
    fn gaussian_bound_refuses_bad_sigma_and_unconsumed_systematics() {
        for sigma in ["0", "-0.02"] {
            let out = Case::new(BELL)
                .edit("+- 0.02", &format!("+- {sigma}"))
                .run();
            assert_eq!(
                blocked(&out["weihs_fair_sampling"]).0,
                RefusalReason::NonPositiveDefiniteCovariance
            );
        }
        let drift = Case::new(BELL)
            .edit(
                "2.73 +- 0.02 {\n",
                "2.73 +- 0.02 {\n  bounded drift : abs(delta) <= 0.01 along ones\n",
            )
            .run();
        for name in ["weihs_fair_sampling", "weihs_efficiency_aware"] {
            assert_eq!(
                blocked(&drift[name]),
                (
                    RefusalReason::UnconsumedBias,
                    Some("weihs_1998.drift".to_string())
                )
            );
        }
    }

    #[test]
    fn published_null_inside_the_tested_bound_is_not_rejected() {
        let out = Case::new(BELL)
            .edit_all(
                "hensen_2015 ~ chsh_bound(local_hidden_variables.chsh_max)",
                "hensen_2015 ~ chsh_bound(4)",
            )
            .run();
        assert_eq!(
            class(&out["hensen_excludes_local_at_5pct"]),
            "compared",
            "{:?}",
            out["hensen_excludes_local_at_5pct"].disposition
        );
        assert_eq!(
            measure(&out["hensen_excludes_local_at_5pct"], "bound"),
            q_int(4)
        );
    }

    #[test]
    fn joint_shared_nuisance_is_one_cross_covariance() {
        let out = Case::new(JOINT)
            .edit(
                "\nmeasurement anchor_1",
                "\nassumption calibration.common_offset : CalibrationAndInstrument\n\nnuisance common_offset : Dimensionless ~ gaussian(sigma = 1)\n  assuming calibration.common_offset\n\nmeasurement anchor_1",
            )
            .edit_all(
                "+- 1 / 10\n  assuming stat.independent_gaussian_anchors",
                "+- 1 / 10 {\n  assuming stat.independent_gaussian_anchors\n  shared common_offset along ones\n}",
            )
            .run();
        let joint = &out["joint_anchors"];
        assert_eq!(
            measure(joint, "chi2"),
            q_int(200),
            "{:?}",
            joint.disposition
        );
        assert_eq!(measure(&out["anchor_1_alone"], "chi2"), q_zero());
    }

    #[test]
    fn valid_when_premises_are_evaluated() {
        let out = Case::new(DESI).run();
        assert_eq!(class(&out["desi_with_cdm"]), "compared");
        for premise in [
            "0 == 1",
            "1 < 0",
            "abs(predicted / fiducial - 1) <= 0.000001",
        ] {
            let out = Case::new(DESI)
                .edit("abs(predicted / fiducial - 1) <= 0.1", premise)
                .run();
            assert_eq!(
                blocked(&out["desi_with_cdm"]),
                (RefusalReason::DomainViolation, Some("desi_bao".to_string())),
                "{premise}"
            );
        }
        let out = Case::new(DESI)
            .edit("abs(predicted / fiducial - 1) <= 0.1", "0 == 1")
            .run();
        assert_eq!(
            blocked(&out["desi_vs_synthetic_template"]).0,
            RefusalReason::DomainViolation
        );
    }

    #[test]
    fn bounded_systematic_is_propagated_through_a_later_transform() {
        let out = Case::new(TOY)
            .edit(
                "  value 0\n",
                "  value 1\n  bounded lag : abs(delta) <= 1 along ones\n  transform x => 10 * x\n",
            )
            .run();
        let f = &out["toy_vs_model"];
        assert_eq!(measure(f, "residual"), q_int(10));
        assert_eq!(
            (measure(f, "chi2.lo"), measure(f, "chi2.hi")),
            (q_zero(), q_int(400))
        );
        let curved = Case::new(TOY)
            .edit(
                "  value 0\n",
                "  value 1\n  bounded lag : abs(delta) <= 1 along ones\n  transform x => x * x\n",
            )
            .run();
        unassessed(&curved["toy_vs_model"]);
    }

    #[test]
    fn nested_integrals_keep_the_outer_binder() {
        let out = Case::new(TOY)
            .edit(
                "  value 0\n",
                "  value integral(u in range(0, 1), integral(v in range(0, 1), u))\n",
            )
            .edit("\ntheory toy_model {", "\ndef u = 2\n\ntheory toy_model {")
            .run();
        assert_eq!(measure(&out["toy_vs_model"], "residual"), q("1/2"));
    }

    #[test]
    fn missing_table_read_by_a_bridge_arm_is_a_missing_asset() {
        let src = Case::new(DESI)
            .edit(" valid when abs(predicted / fiducial - 1) <= 0.1", "")
            .edit(
                "    bao.d_m_over_r_d(z) = c * I_flat(z, Omega_m) / (H0 * r_d)",
                "    bao.d_m_over_r_d(z) = dm_template",
            )
            .edit(
                "\ntheory flat_flrw_free_ruler {",
                "\ndef dm_template = desi_lcdm_template[\"value\"]\n\ntheory flat_flrw_free_ruler {",
            );
        let out = src.clone().without("desi_bao.template.json").run();
        assert_eq!(
            blocked(&out["desi_with_cdm"]),
            (
                RefusalReason::MissingAsset,
                Some("desi_lcdm_template".to_string())
            )
        );
    }

    #[test]
    fn every_accept_clause_must_hold() {
        let both = Case::new(JOINT)
            .edit(
                "  at theta = 0\n  accept chi2 <= 9\n",
                "  at theta = 0\n  accept chi2 <= 9\n  accept chi2 >= 1\n",
            )
            .run();
        assert_eq!(
            conflict_kind(&both["anchor_1_alone"]),
            ConflictKind::DeclaredBudgetExceeded
        );
        let consistent = Case::new(JOINT)
            .edit(
                "  at theta = 0\n  accept chi2 <= 9\n",
                "  at theta = 0\n  accept chi2 <= 9\n  accept chi2 >= 0\n",
            )
            .run();
        assert_eq!(class(&consistent["anchor_1_alone"]), "compared");
    }

    #[test]
    fn observable_models_must_share_shape_dimension_and_axes() {
        let src = "import std.statistics

assumption stat.toy_gaussian : StatisticalModel

role demo.t : s
measurement lag_s : demo.t as s {
  value 1 s
  noise gaussian(sigma = 1 s) assuming stat.toy_gaussian
}

prediction lag_m : demo.t as m {
  value 1 m
}

compare seconds_vs_metres : lag_s ~ joint(lag_m)
  by gaussian_ldlt
";
        // The elaborator flags this pair too; the kernel must refuse it on its own.
        let out = Case::new(src).run_lenient();
        assert_eq!(
            blocked(&out["seconds_vs_metres"]).0,
            RefusalReason::AxisMismatch
        );

        let mut axes = data("desi_bao.axes.json");
        axes["id"] = serde_json::Value::String("desi_bao_shifted".to_string());
        axes["items"][0]["coordinate"] = serde_json::Value::String("z=0.300".to_string());
        let ax_bytes = serde_json::to_vec_pretty(&axes).unwrap();
        let mut template = data("desi_bao.template.json");
        template["axis_manifest_sha256"] = serde_json::Value::String(sha(&ax_bytes));
        let t_bytes = serde_json::to_vec_pretty(&template).unwrap();
        let src = format!(
            "{DESI}\nartifact shifted_axes : Axes from \"data/shifted.axes.json\" rows 13\n\nartifact shifted_template : Table from \"data/shifted.template.json\" axes shifted_axes rows 13\n\nprediction shifted_lcdm : Vector[shifted_axes, Dimensionless] {{\n  value shifted_template[\"value\"]\n  derived from benchmark.synthetic_flat_lcdm_template\n  conditioned on fiducial_lcdm_template requires ontology.cold_dark_matter, regime.template_near_fiducial\n}}\n\ncompare desi_vs_shifted : desi_bao ~ shifted_lcdm\n  by gaussian_ldlt\n"
        );
        let out = Case::new(&src)
            .blob("data/shifted.axes.json", ax_bytes)
            .blob("data/shifted.template.json", t_bytes)
            .run();
        assert_eq!(
            blocked(&out["desi_vs_shifted"]).0,
            RefusalReason::AxisMismatch
        );
    }

    const STACK: &str = "import std.statistics

assumption stat.g    : StatisticalModel
assumption calib.zp  : CalibrationAndInstrument
assumption calib.sys : CalibrationAndInstrument

nuisance zp : mag ~ gaussian(sigma = 0.3 mag)
  assuming calib.zp

bounded sys : abs(delta) <= 0.2 mag
  assuming calib.sys

role demo.m : mag
measurement obs_a : demo.m as mag {
  value 10 mag
  shared zp along ones
  shared sys along ones
  noise gaussian(sigma = 0.3 mag) assuming stat.g
}

measurement obs_b : demo.m as mag {
  value 9.5 mag
  shared zp along ones
  shared sys along ones
  noise gaussian(sigma = 0.4 mag) assuming stat.g
}

role demo.d : mag
measurement stacked : demo.d as mag {
  value obs_a - obs_b
}

theory offset {
  mu : mag
  predict demo.d = mu
}

compare stacked_check : stacked ~ offset.demo.d
  at     mu = 0.25 mag
  accept chi2 <= 4
  by bounded_gaussian
";

    fn exact_chi2(f: &Finding) -> Q {
        assert!(
            !f.measures.contains_key("chi2.lo"),
            "`{}` is systematics-limited: {:?}",
            f.obligation_id,
            f.measures
        );
        measure(f, "chi2")
    }

    #[test]
    fn stacked_difference_cancels_shared_nuisance_and_bounded_systematic_exactly() {
        let out = Case::new(STACK).run();
        let f = &out["stacked_check"];
        assert_eq!(class(f), "compared", "{f:?}");
        // Only the independent statistical noise survives: 0.25^2 / (0.3^2 + 0.4^2).
        assert_eq!(exact_chi2(f), q("1/4"));
        for id in ["calib.zp", "calib.sys", "stat.g"] {
            assert!(f.assumptions.contains(id), "ledger lost `{id}`");
        }

        let conflict = Case::new(STACK)
            .edit("  at     mu = 0.25 mag", "  at     mu = 2.5 mag")
            .run();
        assert_eq!(
            conflict_kind(&conflict["stacked_check"]),
            ConflictKind::DeclaredBudgetExceeded
        );
    }

    #[test]
    fn stacked_sum_adds_shared_terms_coherently() {
        let out = Case::new(STACK)
            .edit("  value obs_a - obs_b", "  value obs_a + obs_b")
            .edit("  at     mu = 0.25 mag", "  at     mu = 19 mag")
            .run();
        let f = &out["stacked_check"];
        // Variance 0.3^2 + 0.4^2 + (2 * 0.3)^2 = 0.61; residual 0.5 shifted by 2 * delta, |delta| <= 0.2.
        assert_eq!(measure(f, "chi2.hi"), q("81/61"));
        assert_eq!(measure(f, "chi2.lo"), q("1/61"));
        for id in ["calib.zp", "calib.sys", "stat.g"] {
            assert!(f.assumptions.contains(id), "ledger lost `{id}`");
        }
    }

    #[test]
    fn repeated_references_to_one_input_share_one_noise_draw() {
        let out = Case::new(STACK)
            .edit("  value obs_a - obs_b", "  value 2 * obs_a - obs_a / 2")
            .edit("  at     mu = 0.25 mag", "  at     mu = 14 mag")
            .run();
        let f = &out["stacked_check"];
        // Weight 3/2 on one draw of obs_a: residual 1, variance (3/2)^2 * (0.3^2 + 0.3^2), box 3/2 * 0.2.
        assert_eq!(measure(f, "chi2.hi"), q("1.3") * q("1.3") / q("0.405"));
        assert_eq!(measure(f, "chi2.lo"), q("0.7") * q("0.7") / q("0.405"));
    }

    #[test]
    fn stacked_inputs_convert_units_and_broadcast_scalars() {
        let src = "import std.statistics
assumption stat.g : StatisticalModel
role demo.l : m
measurement metres : demo.l as m {
  value 1500 m
  noise gaussian(sigma = 300 m) assuming stat.g
}
measurement kilometres : demo.l as km {
  value metres + 0.5 km
}
theory length {
  ell : km
  predict demo.l = ell
}
compare km_check : kilometres ~ length.demo.l
  at     ell = 1.7 km
  accept chi2 <= 4
  by gaussian_ldlt
";
        let out = Case::new(src).run();
        // (2 - 1.7)^2 / 0.3^2 in kilometres.
        assert_eq!(exact_chi2(&out["km_check"]), q("1"));
    }

    #[test]
    fn nonlinear_stacking_refuses_noisy_inputs_and_evaluates_exact_ones() {
        let src = "import std.statistics
assumption stat.g : StatisticalModel
role demo.x : Dimensionless
measurement noisy : demo.x as Dimensionless {
  value 3
  noise gaussian(sigma = 1) assuming stat.g
}
prediction exact_input : demo.x as Dimensionless {
  value 3
  derived from benchmark.toy
}
role demo.y : Dimensionless
measurement squared : demo.y as Dimensionless {
  value 9
  noise gaussian(sigma = 1) assuming stat.g
}
prediction squared_noisy : demo.y as Dimensionless {
  value noisy * noisy
  derived from noisy
}
prediction squared_exact : demo.y as Dimensionless {
  value exact_input * exact_input
  derived from exact_input
}
compare via_noisy : squared ~ squared_noisy
  by gaussian_ldlt
compare via_exact : squared ~ squared_exact
  by gaussian_ldlt
";
        let out = Case::new(src).run();
        assert_eq!(
            blocked(&out["via_noisy"]),
            (
                RefusalReason::DomainViolation,
                Some("squared_noisy".to_string())
            )
        );
        assert_eq!(exact_chi2(&out["via_exact"]), q("0"));
    }

    #[test]
    fn observable_models_subtract_their_shared_systematics() {
        let src = STACK.replace(
            "compare stacked_check",
            "compare pair : obs_a ~ obs_b\n  accept chi2 <= 4\n  by bounded_gaussian\n\ncompare stacked_check",
        );
        let out = Case::new(&src).run();
        let f = &out["pair"];
        assert_eq!(class(f), "compared", "{f:?}");
        // Both shared terms cancel: 0.5^2 / (0.3^2 + 0.4^2).
        assert_eq!(exact_chi2(f), q("1"));
        for id in ["calib.zp", "calib.sys", "stat.g"] {
            assert!(f.assumptions.contains(id), "ledger lost `{id}`");
        }

        let tight = Case::new(&src.replace(
            "compare pair : obs_a ~ obs_b\n  accept chi2 <= 4",
            "compare pair : obs_a ~ obs_b\n  accept chi2 <= 1/2",
        ))
        .run();
        assert_eq!(
            conflict_kind(&tight["pair"]),
            ConflictKind::DeclaredBudgetExceeded
        );

        // A response of 2 on the model leaves -0.3 of zp and -1 of sys after the subtraction.
        let lopsided = Case::new(&src.replacen(
            "  value 9.5 mag\n  shared zp along ones\n  shared sys along ones",
            "  value 9.5 mag\n  shared zp along 2\n  shared sys along 2",
            1,
        ))
        .run();
        let f = &lopsided["pair"];
        assert_eq!(measure(f, "chi2.hi"), q("0.49") / q("0.34"));
        assert_eq!(measure(f, "chi2.lo"), q("0.09") / q("0.34"));
    }

    #[test]
    fn model_side_reading_the_observation_is_circular() {
        let at_binding = Case::new(STACK)
            .edit("  at     mu = 0.25 mag", "  at     mu = stacked")
            .run_lenient();
        assert_eq!(
            blocked(&at_binding["stacked_check"]).0,
            RefusalReason::CircularCalibration
        );
        let self_model = STACK.replace(
            "compare stacked_check",
            "compare against_input : obs_a ~ stacked\n  by gaussian_ldlt\n\ncompare stacked_check",
        );
        let out = Case::new(&self_model).run_lenient();
        assert_eq!(
            blocked(&out["against_input"]).0,
            RefusalReason::CircularCalibration
        );

        let echo = format!(
            "{DESI}\nprediction desi_echo : Vector[desi_axes, Dimensionless] {{\n  value desi_values[\"value\"]\n  derived from benchmark.echo\n  conditioned on fiducial_lcdm_template requires ontology.cold_dark_matter, regime.template_near_fiducial\n}}\n\ncompare desi_vs_echo : desi_bao ~ desi_echo\n  by gaussian_ldlt\n"
        );
        let out = Case::new(&echo).run();
        assert_eq!(
            blocked(&out["desi_vs_echo"]).0,
            RefusalReason::CircularCalibration
        );
        // A shared axis manifest is not shared data.
        assert_eq!(class(&out["desi_with_cdm"]), "compared");
        assert_eq!(class(&out["desi_vs_synthetic_template"]), "compared");
    }

    #[test]
    fn joint_observations_must_not_alias_primitive_data() {
        let derived = JOINT.replace(
            "compare joint_anchors",
            "measurement anchor_3 : statistics.shared_mean {\n  value anchor_1 + 0\n}\n\ncompare aliased_anchors : anchor_1, anchor_3 ~ shared_mean\n  at     theta = 1\n  by gaussian_ldlt\n\ncompare joint_anchors",
        );
        let out = Case::new(&derived).run();
        assert_eq!(
            blocked(&out["aliased_anchors"]).0,
            RefusalReason::UnknownDatasetDependence
        );
        assert_eq!(
            conflict_kind(&out["joint_anchors"]),
            ConflictKind::DeclaredBudgetExceeded
        );

        let copy = format!(
            "{DESI}\ninference desi_copy : Vector[desi_axes, Dimensionless] {{\n  value desi_values[\"value\"]\n  noise gaussian(cov = desi_cov) assuming stat.gaussian_compressed\n  conditioned on fiducial_lcdm_template requires ontology.cold_dark_matter, regime.template_near_fiducial\n}}\n\ncompare desi_twice : desi_bao, desi_copy ~ flat_lcdm_conditioned\n  at     H0 = 69.03 km/s/Mpc, r_d = 147.09 Mpc, Omega_m = 0.2975\n  by gaussian_ldlt\n"
        );
        let out = Case::new(&copy).run();
        assert_eq!(
            blocked(&out["desi_twice"]).0,
            RefusalReason::UnknownDatasetDependence
        );
    }

    #[test]
    fn runaway_evaluations_return_cleanly_on_a_small_stack() {
        let mut deep = String::from("def d0 = 1\n");
        for k in 1..63 {
            let mut e = format!("d{}", k - 1);
            for _ in 0..60 {
                e = format!("({e} + 0)");
            }
            deep.push_str(&format!("def d{k} = {e}\n"));
        }
        let mut doubling = String::from("def a0 = 1\n");
        for k in 1..61 {
            doubling.push_str(&format!("def a{k} = a{} + a{}\n", k - 1, k - 1));
        }
        let cases = [
            Case::new(TOY).edit("  value 0\n", "  value d62\n").edit(
                "\ntheory toy_model {",
                &format!("\n{deep}\ntheory toy_model {{"),
            ),
            Case::new(TOY)
                .edit(
                    "  value 0\n",
                    "  value integral(u in range(0, 1), a60 * u)\n",
                )
                .edit(
                    "\ntheory toy_model {",
                    &format!("\n{doubling}\ntheory toy_model {{"),
                ),
            Case::new(TOY).edit("  value 0\n", "  value exp(1000000000)\n"),
        ];
        let handle = std::thread::Builder::new()
            .stack_size(2 << 20)
            .spawn(move || {
                cases
                    .iter()
                    .map(|c| class(&c.run()["toy_vs_model"]))
                    .collect::<Vec<_>>()
            })
            .unwrap();
        assert_eq!(handle.join().unwrap(), ["unassessed"; 3]);
        assert!(parse_coordinate("z=1Mpc^2000000000").is_none());
        assert!(Real::int(1_000_000_000).exp().is_none());
    }

    const SN_LEAVES: &str = "import std.statistics
import std.photometry

assumption stat.g : StatisticalModel

artifact sn_axes  : Axes  from \"data/sn.axes.json\"  rows 8
artifact sn_table : Table from \"data/sn.table.json\" axes sn_axes  rows 8

";

    fn sn_case(body: &str) -> Case {
        Case::new(&format!("{SN_LEAVES}\n{body}"))
    }

    #[test]
    fn independent_rows_share_calls_and_integral_prefixes() {
        let program = ResolvedProgram::default();
        let artifacts = BTreeMap::new();
        let ctx = Ctx::new(&program, &artifacts);
        let unit = UnitScale::one();
        let source = SourceFile::new("integral.plumb", "integral(t in range(0,z), omega / (1+t))");
        let (body, errors) = crate::syntax::parser::parse_expr(&source);
        assert!(errors.is_empty());
        let eval = |index, z, omega| {
            let row = RowCtx {
                index: Some(index),
                role: Some(format!("row{index}")),
                coord: None,
            };
            let ev = Ev::root(&ctx, Some(&row), &unit);
            let vals = vec![
                ("z".into(), V::new(Real::int(z))),
                ("omega".into(), V::new(Real::int(omega))),
            ];
            ev.keyed_eval(&body, Ev::call_key("distance", &vals), vals)
                .unwrap()
                .x
                .iv()
        };
        let first = eval(0, 1, 1);
        let steps = ctx.steps.get();
        assert_eq!(eval(1, 1, 1), first);
        assert_eq!(ctx.steps.get(), steps);
        let second = eval(2, 2, 1);
        let reference = Interval::from_int(3).ln().unwrap();
        assert!(second.lo <= reference.lo && reference.hi <= second.hi);
        assert_eq!(ctx.integrals.borrow().len(), 1);
        assert_eq!(ctx.integrals.borrow().values().next().unwrap().len(), 2);
        let changed = eval(3, 2, 2);
        assert!(changed.lo > second.hi);
        assert_eq!(ctx.integrals.borrow().len(), 2);
    }

    #[test]
    fn quadrature_cache_is_keyed_by_row() {
        let src = "measurement lookback : Vector[sn_axes, mag] {
  value integral(t in range(0, 1), sn_table[\"z\"] / (1 + t)) * 1 mag
  noise gaussian(sigma = 0.001 mag) assuming stat.g
}

theory level {
  M : mag
  k
  predict photometry.peak_mag_b(z) = k * z * ln(2) * 1 mag
}

compare lookback_check : lookback ~ level.photometry.peak_mag_b
  at     M = 0 mag, k = 1
  accept chi2 <= 1/1000000
  by gaussian_ldlt
";
        let out = sn_case(src).run();
        let f = &out["lookback_check"];
        assert_eq!(class(f), "compared", "{f:?}");
        assert!(measure(f, "chi2.hi") < q("1/1000000"), "{:?}", f.measures);

        let out = sn_case(&src.replace("k = 1", "k = 2")).run();
        let f = &out["lookback_check"];
        assert_eq!(class(f), "conflict", "{f:?}");
        let expected: f64 = data("sn.table.json")["rows"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| {
                let z: f64 = row["values"]["z"].as_str().unwrap().parse().unwrap();
                (z * std::f64::consts::LN_2 / 0.001).powi(2)
            })
            .sum();
        for key in ["chi2.lo", "chi2.hi"] {
            let got = measure(f, key).to_f64().unwrap();
            assert!(
                (got - expected).abs() <= expected * 1e-9,
                "{key}: {got} vs {expected}"
            );
        }
    }

    #[test]
    fn transformed_values_are_data_leaves() {
        let out = sn_case(
            "measurement direct : Vector[sn_axes, mag] {
  value sn_table[\"m_B\"]
  noise gaussian(sigma = 0.1 mag) assuming stat.g
}

measurement shifted : Vector[sn_axes, mag] {
  value 0 mag
  transform x => x + sn_table[\"m_B\"]
  noise gaussian(sigma = 0.1 mag) assuming stat.g
}

theory level {
  M : mag
  k
  predict photometry.peak_mag_b = M
}

compare joint_reads : direct, shifted ~ level
  at     M = 23 mag, k = 1
  accept chi2 <= 1000000
  by gaussian_ldlt
",
        )
        .run();
        assert_eq!(
            blocked(&out["joint_reads"]).0,
            RefusalReason::UnknownDatasetDependence
        );
    }

    #[test]
    fn stacking_two_inputs_that_read_one_column_is_aliasing() {
        let out = sn_case(
            "measurement twin_a : Vector[sn_axes, mag] {
  value sn_table[\"m_B\"]
  noise gaussian(sigma = 0.1 mag) assuming stat.g
}

measurement twin_b : Vector[sn_axes, mag] {
  value sn_table[\"m_B\"]
  noise gaussian(sigma = 0.1 mag) assuming stat.g
}

measurement summed : Vector[sn_axes, mag] {
  value twin_a + twin_b
}

measurement rescaled : Vector[sn_axes, mag] {
  value 2 * twin_a - twin_a / 2
}

theory level {
  M : mag
  k
  predict photometry.peak_mag_b = M
}

compare summed_check : summed ~ level.photometry.peak_mag_b
  at     M = 46 mag, k = 1
  accept chi2 <= 1000000000000
  by gaussian_ldlt

compare rescaled_check : rescaled ~ level.photometry.peak_mag_b
  at     M = 35 mag, k = 1
  accept chi2 <= 1000000000000
  by gaussian_ldlt
",
        )
        .run();
        let (reason, _) = blocked(&out["summed_check"]);
        assert_eq!(reason, RefusalReason::UnknownDatasetDependence);
        assert_eq!(class(&out["rescaled_check"]), "compared");
    }

    #[test]
    fn unused_theory_defs_are_not_the_model_side() {
        let src = "measurement direct : Vector[sn_axes, mag] {
  value sn_table[\"m_B\"]
  noise gaussian(sigma = 0.1 mag) assuming stat.g
}

theory leaky {
  M : mag
  def leak = sn_table[\"m_B\"]
  predict photometry.peak_mag_b = M
}

compare leaky_check : direct ~ leaky
  at     M = 23 mag
  accept chi2 <= 1000000000
  by consistency_graph
";
        let out = sn_case(src).run();
        assert_ne!(
            class(&out["leaky_check"]),
            "blocked",
            "{:?}",
            out["leaky_check"]
        );
        let out = sn_case(&src.replace(
            "predict photometry.peak_mag_b = M",
            "predict photometry.peak_mag_b = leak",
        ))
        .run();
        assert_eq!(
            blocked(&out["leaky_check"]).0,
            RefusalReason::CircularCalibration
        );
    }

    #[test]
    fn shared_bounded_systematics_pool_in_si_across_units() {
        let src = "import std.statistics

assumption stat.g   : StatisticalModel
assumption calib.off : CalibrationAndInstrument

bounded off : abs(delta) <= 1 km
  assuming calib.off

role demo.offset : km
measurement far : demo.offset as km {
  value 0.5 km
  shared off along ones
  noise gaussian(sigma = 1 km) assuming stat.g
}

measurement near : demo.offset as m {
  value 500 m
  shared off along ones
  noise gaussian(sigma = 1000 m) assuming stat.g
}

theory zero {
  d : km
  predict demo.offset = d
}

compare offsets : far, near ~ zero
  at     d = 0 km
  accept chi2 <= 4
  by bounded_gaussian
";
        let out = Case::new(src).run();
        let f = &out["offsets"];
        assert_eq!(measure(f, "chi2.lo"), q("0"), "{f:?}");
        assert_eq!(measure(f, "chi2.hi"), q("9/2"), "{f:?}");
    }

    #[test]
    fn stacked_inputs_carry_their_validity_premises() {
        let src = TOY
            .replace(
                "role demo.x : Dimensionless\nmeasurement toy : demo.x as Dimensionless {\n  value 0\n  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n}\n",
                "assumption regime.base : RegimeApproximation\n\nrole demo.x : Dimensionless\ninference base : demo.x as Dimensionless {\n  value 0\n  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n  conditioned on base_fit requires regime.base valid when 0 < 1\n}\n\ninference toy : demo.x as Dimensionless {\n  value base\n}\n",
            )
            .replace("  theta : Dimensionless\n", "  theta : Dimensionless\n  assume regime.base\n");
        let out = Case::new(&src).run();
        assert_eq!(class(&out["toy_vs_model"]), "compared");
        for method in ["bounded_gaussian", "consistency_graph"] {
            let out = Case::new(
                &src.replace("valid when 0 < 1", "valid when 1 < 0")
                    .replace("bounded_gaussian", method),
            )
            .run();
            assert_eq!(
                blocked(&out["toy_vs_model"]),
                (RefusalReason::DomainViolation, Some("base".to_string())),
                "{method}"
            );
        }
    }

    #[test]
    fn scalar_masks_only_skip_covariates_outside_the_record() {
        let toy = format!(
            "{TOY}\nartifact sn_axes  : Axes  from \"data/sn.axes.json\"  rows 8\nartifact sn_table : Table from \"data/sn.table.json\" axes sn_axes  rows 8\n"
        );
        let outside = Case::new(&toy)
            .edit(
                "  value 0\n",
                "  value 0\n  select mask covariate sn_table[\"z\"] > 1\n",
            )
            .run();
        assert_eq!(class(&outside["toy_vs_model"]), "compared");
        let undefined = Case::new(TOY)
            .edit(
                "  value 0\n",
                "  value 0\n  select mask covariate 1 / 0 > 0\n",
            )
            .run();
        unassessed(&undefined["toy_vs_model"]);
    }

    const PREMISED: &str = "assumption regime.base : RegimeApproximation\n\nrole demo.x : Dimensionless\ninference base : demo.x as Dimensionless {\n  value 0\n  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n  conditioned on base_fit requires regime.base valid when 0 < 1\n}\n\n";

    #[test]
    fn validity_premises_follow_derived_from_and_the_model_observable() {
        let derived = TOY
            .replace(
                "role demo.x : Dimensionless\nmeasurement toy : demo.x as Dimensionless {\n",
                &format!("{PREMISED}measurement toy : demo.x as Dimensionless {{\n"),
            )
            .replace(
                "  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n}\n\ntheory",
                "  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n  derived from base\n}\n\ntheory",
            )
            .replace(
                "  theta : Dimensionless\n",
                "  theta : Dimensionless\n  assume regime.base\n",
            );
        let out = Case::new(&derived).run();
        assert_eq!(class(&out["toy_vs_model"]), "compared");
        for method in ["gaussian_ldlt", "bounded_gaussian", "consistency_graph"] {
            let out = Case::new(
                &derived
                    .replace("valid when 0 < 1", "valid when 1 < 0")
                    .replace("bounded_gaussian", method),
            )
            .run();
            assert_eq!(
                blocked(&out["toy_vs_model"]),
                (RefusalReason::DomainViolation, Some("base".to_string())),
                "{method}"
            );
        }
        let model_side = TOY
            .replace(
                "role demo.x : Dimensionless\nmeasurement toy : demo.x as Dimensionless {\n",
                &format!("{PREMISED}measurement toy : demo.x as Dimensionless {{\n"),
            )
            .replace(
                "toy ~ toy_model.demo.x\n  at     theta = 0\n",
                "toy ~ base\n",
            )
            .replace("bounded_gaussian", "gaussian_ldlt");
        let out = Case::new(&model_side).run();
        assert_eq!(class(&out["toy_vs_model"]), "compared");
        let out = Case::new(&model_side.replace("valid when 0 < 1", "valid when 1 < 0")).run();
        assert_eq!(
            blocked(&out["toy_vs_model"]),
            (RefusalReason::DomainViolation, Some("base".to_string()))
        );
    }

    fn sn_cov(c12: &str) -> serde_json::Value {
        let mut cov = data("sn.cov_stat.json");
        for i in 0..8 {
            for j in 0..8 {
                let entry = match (i, j) {
                    (0, 1) | (1, 0) => c12,
                    _ if i == j => "1",
                    _ => "0",
                };
                cov["entries"][i][j] = entry.into();
            }
        }
        cov
    }

    #[test]
    fn primitive_covariance_blocks_must_be_positive_definite_before_pooling() {
        let base = Case::new(SN)
            .edit("  select truncate observed x < 24.5 mag\n", "")
            .edit("gaussian(sigma = 0.01 mag)", "gaussian(sigma = 1 mag)");
        let spd = base
            .clone()
            .artifact("sn.cov_stat.json", &sn_cov("-0.99"))
            .run();
        assert_eq!(class(&spd["sn_vs_lcdm"]), "compared");
        for method in ["gaussian_ldlt", "consistency_graph"] {
            let case = base.clone().edit_all("gaussian_ldlt", method);
            let indefinite = case.artifact("sn.cov_stat.json", &sn_cov("-1.01")).run();
            assert_eq!(
                blocked(&indefinite["sn_vs_lcdm"]),
                (
                    RefusalReason::NonPositiveDefiniteCovariance,
                    Some("sn_mag".to_string())
                ),
                "{method}"
            );
        }
    }

    #[test]
    fn shared_nuisance_sigma_must_be_positive() {
        let src = TOY
            .replace(
                "measurement toy",
                "nuisance zp : Dimensionless ~ gaussian(sigma = 1)\n  assuming stat.toy_gaussian\n\nmeasurement toy",
            )
            .replace(
                "  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n}\n\ntheory",
                "  shared zp along ones\n  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n}\n\ntheory",
            );
        for method in ["gaussian_ldlt", "bounded_gaussian", "consistency_graph"] {
            let src = src.replace("bounded_gaussian", method);
            assert_eq!(class(&Case::new(&src).run()["toy_vs_model"]), "compared");
            for sigma in ["0", "-1"] {
                let out = Case::new(&src)
                    .edit(
                        "zp : Dimensionless ~ gaussian(sigma = 1)",
                        &format!("zp : Dimensionless ~ gaussian(sigma = {sigma})"),
                    )
                    .run_lenient();
                assert_eq!(
                    blocked(&out["toy_vs_model"]),
                    (
                        RefusalReason::NonPositiveDefiniteCovariance,
                        Some("zp".to_string())
                    ),
                    "{method} sigma {sigma}"
                );
            }
        }
    }

    #[test]
    fn covariate_masks_on_the_measured_outcome_are_not_ignorable() {
        let base = Case::new(SN).edit("  select truncate observed x < 24.5 mag\n", "");
        let covariate = base
            .clone()
            .edit(
                "  assuming calibration.host_dust_bound\n",
                "  assuming calibration.host_dust_bound\n  select mask covariate sn_table[\"z\"] < 0.9\n",
            )
            .run();
        let f = &covariate["sn_vs_lcdm"];
        assert_eq!(class(f), "compared", "{:?}", f.disposition);
        assert_eq!(measure(f, "n_selected"), q_int(7));
        for predicate in [
            "sn_table[\"m_B\"] == 22.104 mag",
            "sn_table[\"z\"] < 0.9 and sn_table[\"m_B\"] < 24 mag",
        ] {
            let outcome = base
                .clone()
                .edit(
                    "  assuming calibration.host_dust_bound\n",
                    &format!(
                        "  assuming calibration.host_dust_bound\n  select mask covariate {predicate}\n"
                    ),
                )
                .run_lenient();
            assert_eq!(
                blocked(&outcome["sn_vs_lcdm"]),
                (
                    RefusalReason::UnconsumedBias,
                    Some("sn_mag.select".to_string())
                ),
                "{predicate}"
            );
        }
    }

    const DISTANCE: &str = "import std.statistics

assumption stat.g : StatisticalModel

role demo.d : Mpc
measurement dist : demo.d as Mpc {
  value 7.576 Mpc
  noise gaussian(sigma = 82 kpc) assuming stat.g
}

theory geo {
  D : Mpc
  predict demo.d = D
}

compare dist_check : dist ~ geo.demo.d
  at     D = 7576 kpc
  by gaussian_ldlt
";

    #[test]
    fn parsec_powers_cancel_exactly_and_meet_the_metre_by_enclosure() {
        let exact = Case::new(DISTANCE).run();
        assert_eq!(measure(&exact["dist_check"], "chi2"), q_zero());
        let pulled = Case::new(DISTANCE)
            .edit("D = 7576 kpc", "D = 7.494 Mpc")
            .run();
        assert_eq!(measure(&pulled["dist_check"], "chi2"), q_one());
        let metres = Case::new(DISTANCE)
            .edit("demo.d as Mpc", "demo.d as m")
            .edit("value 7.576 Mpc", "value 30856775814913673 m")
            .edit("sigma = 82 kpc", "sigma = 1 m")
            .edit("D = 7576 kpc", "D = 1 pc")
            .edit("D : Mpc", "D : m")
            .run();
        let f = &metres["dist_check"];
        assert!(!f.measures.contains_key("chi2"), "{:?}", f.measures);
        let (lo, hi) = (measure(f, "chi2.lo"), measure(f, "chi2.hi"));
        assert!(
            crate::evaluate::num::q_rat(1, 25) < lo && hi < crate::evaluate::num::q_rat(1, 20),
            "[{lo}, {hi}]"
        );
    }

    #[test]
    fn non_positive_sigma_is_refused_before_squaring() {
        for sigma in ["0", "-1"] {
            for method in ["gaussian_ldlt", "bounded_gaussian"] {
                let out = Case::new(&TOY.replace("bounded_gaussian", method))
                    .edit("sigma = 1)", &format!("sigma = {sigma})"))
                    .run_lenient();
                assert_eq!(
                    blocked(&out["toy_vs_model"]).0,
                    RefusalReason::NonPositiveDefiniteCovariance,
                    "{method} sigma {sigma}"
                );
            }
            let out = Case::new(STACK)
                .edit(
                    "sigma = 0.3 mag) assuming",
                    &format!("sigma = {sigma} mag) assuming"),
                )
                .run_lenient();
            assert_eq!(
                blocked(&out["stacked_check"]).0,
                RefusalReason::NonPositiveDefiniteCovariance,
                "stacked sigma {sigma}"
            );
        }
    }

    fn elaborated(src: String) -> ElaboratedProgram {
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(move || {
                let file = SourceFile::with_id(FileId(0), "deep.plumb", src);
                let parsed = parse(&file);
                let (resolved, mut diags) = resolve_modules(&[parsed.module]);
                diags.extend(crate::evaluate::graph::check_cycles(&resolved));
                let (elab, more) = elaborate(
                    resolved,
                    std::slice::from_ref(&file),
                    &MemoryStore::default(),
                );
                diags.extend(more);
                assert!(
                    diags.iter().all(|d| d.severity != Severity::Error),
                    "{diags:?}"
                );
                elab
            })
            .unwrap()
            .join()
            .unwrap()
    }

    fn on_small_stack(elab: ElaboratedProgram) -> (Finding, BTreeSet<String>) {
        std::thread::Builder::new()
            .stack_size(256 << 10)
            .spawn(move || {
                let compare = &elab.resolved.compares["deep"];
                (
                    evaluate_compare(&elab, compare),
                    crate::evaluate::graph::derived_upstreams(&elab, "deep"),
                )
            })
            .unwrap()
            .join()
            .unwrap()
    }

    const DEEP_HEAD: &str = "assumption stat.g : StatisticalModel\nassumption calib.root : CalibrationAndInstrument\n\nrole demo.x : Dimensionless\n\ntheory t {\n  theta : Dimensionless\n  predict anchor_bridge {\n    demo.x = theta\n  }\n}\n\ncompare anchor_check : o0 ~ t.anchor_bridge\n  at     theta = 1\n  accept chi2 <= 1\n  by gaussian_ldlt\n\n";

    #[test]
    fn deep_value_chains_evaluate_on_a_small_stack() {
        let n = 2000;
        let mut src = format!(
            "{DEEP_HEAD}measurement o0 : demo.x as Dimensionless {{\n  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  assuming calib.root\n}}\n"
        );
        for k in 1..=n {
            src.push_str(&format!(
                "measurement o{k} : demo.x as Dimensionless {{\n  value o{} + 0\n}}\n",
                k - 1
            ));
        }
        src.push_str(&format!(
            "theory trial extends t {{\n  predict demo.x = theta\n}}\n\ncompare deep : o{n} ~ trial.demo.x\n  at     theta = 1\n  accept chi2 <= 1\n  by gaussian_ldlt\n"
        ));
        let (f, upstreams) = on_small_stack(elaborated(src));
        assert_eq!(class(&f), "compared", "{f:?}");
        assert_eq!(exact_chi2(&f), q("0"));
        assert!(f.assumptions.contains("calib.root"));
        assert!(upstreams.is_empty());
    }

    #[test]
    fn deep_def_chains_are_walked_on_a_small_stack() {
        let n = 20000;
        let mut src = format!(
            "{DEEP_HEAD}measurement o0 : demo.x as Dimensionless {{\n  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n}}\n\ndef d0 = 0 * o0\n"
        );
        for k in 1..=n {
            src.push_str(&format!("def d{k} = d{}\n", k - 1));
        }
        src.push_str(&format!(
            "theory trial extends t {{\n  predict demo.x = theta + d{n}\n}}\n\ncompare deep : o0 ~ trial.demo.x\n  at     theta = 1\n  accept chi2 <= 1\n  by gaussian_ldlt\n"
        ));
        let (f, _) = on_small_stack(elaborated(src));
        assert_eq!(blocked(&f).0, RefusalReason::CircularCalibration);
    }

    #[test]
    fn deep_lineage_chains_gate_on_a_small_stack() {
        let n = 20000;
        let mut src = format!(
            "{DEEP_HEAD}assumption ontology.x : PhysicalOntology\n\ninference o0 : demo.x as Dimensionless {{\n  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  conditioned on fid requires ontology.x\n}}\n"
        );
        for k in 1..=n {
            src.push_str(&format!(
                "inference o{k} : demo.x as Dimensionless {{\n  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  derived from o{}\n}}\n",
                k - 1
            ));
        }
        src.push_str(&format!(
            "theory trial extends t {{\n  predict demo.x = theta\n}}\n\ncompare deep : o{n} ~ trial.demo.x\n  at     theta = 1\n  accept chi2 <= 1\n  by gaussian_ldlt\n"
        ));
        let (f, upstreams) = on_small_stack(elaborated(src));
        assert_eq!(
            blocked(&f),
            (
                RefusalReason::IncompatibleConditioning,
                Some("ontology.x".to_string())
            )
        );
        assert!(f.assumptions.contains("ontology.x"));
        assert!(upstreams.is_empty());
    }

    fn check_finding(src: &str, store: &MemoryStore) -> Finding {
        let report = crate::check::check(&[SourceFile::new("test.plumb", src)], store);
        assert!(
            report
                .diagnostics
                .iter()
                .all(|d| d.severity != crate::syntax::diag::Severity::Error),
            "{:?}",
            report.diagnostics
        );
        report.findings["fit"].clone()
    }

    #[test]
    fn invariant_claim_and_shared_systematic_ontology_lineage_block() {
        let base_inv = r#"
assumption ontology.unseen : PhysicalOntology
assumption stat.g : StatisticalModel

theory granting {
  theta : Dimensionless
  phi   : Dimensionless
  assume ontology.unseen
  predict demo.a = theta * phi
}

theory clean {
  y : Dimensionless
  predict demo.b = y
}

role demo.a : Dimensionless
measurement anchor : demo.a as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
}

claim scaling : forall s in (0, inf), invariant granting.demo.a under (theta, phi) -> (s * theta, phi / s)
  by exact_scaling

role demo.b : Dimensionless
inference downstream : demo.b as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  derived from scaling
}

compare fit : downstream ~ clean.demo.b
  at     y = 1
  accept chi2 <= 1
  by gaussian_ldlt
"#;
        let f = check_finding(base_inv, &MemoryStore::default());
        assert_eq!(
            blocked(&f),
            (
                RefusalReason::IncompatibleConditioning,
                Some("ontology.unseen".to_string())
            ),
            "{f:?}"
        );

        let nuis_inf = r#"
assumption ontology.unseen : PhysicalOntology
assumption stat.g : StatisticalModel

nuisance zp_ont : Dimensionless ~ gaussian(sigma = 1)
  assuming ontology.unseen

theory clean {
  y : Dimensionless
  predict demo.b = y
}

role demo.b : Dimensionless
inference downstream : demo.b as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  derived from zp_ont
}

compare fit : downstream ~ clean.demo.b
  at     y = 1
  accept chi2 <= 1
  by gaussian_ldlt
"#;
        let f = check_finding(nuis_inf, &MemoryStore::default());
        assert_eq!(
            blocked(&f),
            (
                RefusalReason::IncompatibleConditioning,
                Some("ontology.unseen".to_string())
            ),
            "{f:?}"
        );

        let nuis_meas = nuis_inf.replace("inference downstream", "measurement downstream");
        let report = crate::check::check(
            &[SourceFile::new("nuis_meas.plumb", &nuis_meas)],
            &MemoryStore::default(),
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == crate::syntax::diag::Code::OntologyInMeasurement),
            "{:?}",
            report.diagnostics
        );
    }

    #[test]
    fn aliased_stack_on_model_side_is_refused() {
        let src = r#"
assumption stat.g : StatisticalModel

role demo.o : Dimensionless
measurement origin : demo.o as Dimensionless {
  value 10
  noise gaussian(sigma = 1) assuming stat.g
}

role demo.x : Dimensionless
inference m1 : demo.x as Dimensionless {
  value 10
  noise gaussian(sigma = 1) assuming stat.g
  derived from origin
}

inference m2 : demo.x as Dimensionless {
  value 10
  noise gaussian(sigma = 1) assuming stat.g
  derived from origin
}

inference stacked_model : demo.x as Dimensionless {
  value m1 + m2
}

measurement obs : demo.x as Dimensionless {
  value 20
  noise gaussian(sigma = 1) assuming stat.g
}

compare fit : obs ~ stacked_model
  accept chi2 <= 4
  by gaussian_ldlt
"#;
        let f = check_finding(src, &MemoryStore::default());
        assert_eq!(
            blocked(&f).0,
            RefusalReason::UnknownDatasetDependence,
            "{f:?}"
        );
    }

    #[test]
    fn validity_lineage_follows_def_wrappers() {
        let src = r#"
assumption stat.g : StatisticalModel
assumption regime.r : RegimeApproximation

role demo.x : Dimensionless
inference base : demo.x as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on fid requires regime.r
    valid when 1 < 0
}

def wrapped_base = base

inference child : demo.x as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  derived from wrapped_base
}

theory m {
  y : Dimensionless
  assume regime.r
  predict demo.x = y
}

compare fit : child ~ m.demo.x
  at     y = 1
  accept chi2 <= 1
  by gaussian_ldlt
"#;
        let f = check_finding(src, &MemoryStore::default());
        assert_eq!(blocked(&f).0, RefusalReason::DomainViolation, "{f:?}");
    }

    #[test]
    fn full_primitive_covariance_is_checked_before_row_masking() {
        use sha2::{Digest, Sha256};

        let axes = br#"{"schema_version":"plumb.axis_manifest/v0","id":"a2","items":[{"id":"r1","role":"demo.v","unit":"1","coordinate":"z=0.5"},{"id":"r2","role":"demo.v","unit":"1","coordinate":"z=1.5"}]}"#;
        let axis_sha = format!("{:x}", Sha256::digest(axes));
        let tbl = format!(
            r#"{{"schema_version":"plumb.table/v0","id":"t2","axis_manifest_sha256":"{axis_sha}","columns":["z","v"],"rows":[{{"label":"r1","values":{{"z":"0.5","v":"1"}}}},{{"label":"r2","values":{{"z":"1.5","v":"1"}}}}]}}"#
        );
        let cov = format!(
            r#"{{"schema_version":"plumb.matrix/v0","id":"c2","axis_manifest_sha256":"{axis_sha}","labels":["r1","r2"],"includes":[],"entries":[["1","-1.01"],["-1.01","1"]]}}"#
        );
        let mut store = MemoryStore::default();
        store.insert_path("a.json", axis_sha, axes.to_vec());
        store.insert_path(
            "t.json",
            format!("{:x}", Sha256::digest(tbl.as_bytes())),
            tbl.into_bytes(),
        );
        store.insert_path(
            "c.json",
            format!("{:x}", Sha256::digest(cov.as_bytes())),
            cov.into_bytes(),
        );
        let src = r#"
assumption stat.g : StatisticalModel
artifact a : Axes from "a.json" rows 2
artifact t : Table from "t.json" axes a rows 2
artifact cov_mat : Matrix from "c.json" axes a

measurement obs : Vector[a, Dimensionless] {
  value  t["v"]
  noise  gaussian(cov = cov_mat) assuming stat.g
  select mask covariate t["z"] < 0.9
}

role demo.v : Dimensionless

theory m {
  y : Dimensionless
  predict demo.v(z) = y
}

compare fit : obs ~ m.demo.v
  at     y = 1
  accept chi2 <= 4
  by gaussian_ldlt
"#;
        let f = check_finding(src, &store);
        assert_eq!(
            blocked(&f).0,
            RefusalReason::NonPositiveDefiniteCovariance,
            "{f:?}"
        );
    }

    #[test]
    fn outcome_mask_via_def_or_aliased_artifact_is_refused() {
        use sha2::{Digest, Sha256};

        let axes = br#"{"schema_version":"plumb.axis_manifest/v0","id":"a2","items":[{"id":"r1","role":"demo.v","unit":"1","coordinate":"z=0.5"},{"id":"r2","role":"demo.v","unit":"1","coordinate":"z=1.5"}]}"#;
        let axis_sha = format!("{:x}", Sha256::digest(axes));
        let tbl = format!(
            r#"{{"schema_version":"plumb.table/v0","id":"t2","axis_manifest_sha256":"{axis_sha}","columns":["z","v"],"rows":[{{"label":"r1","values":{{"z":"0.5","v":"1"}}}},{{"label":"r2","values":{{"z":"1.5","v":"9"}}}}]}}"#
        );
        let tbl_sha = format!("{:x}", Sha256::digest(tbl.as_bytes()));
        let mut store = MemoryStore::default();
        store.insert_path("a.json", axis_sha, axes.to_vec());
        store.insert_path("t.json", tbl_sha.clone(), tbl.as_bytes().to_vec());
        store.insert_path("t_copy.json", tbl_sha, tbl.into_bytes());

        let via_def = r#"
assumption stat.g : StatisticalModel
artifact a : Axes from "a.json" rows 2
artifact t : Table from "t.json" axes a rows 2
def hidden_v = t["v"]

measurement obs : Vector[a, Dimensionless] {
  value  t["v"]
  noise  gaussian(sigma = 1) assuming stat.g
  select mask covariate hidden_v == 1
}

role demo.v : Dimensionless

theory m {
  y : Dimensionless
  predict demo.v(z) = y
}

compare fit : obs ~ m.demo.v
  at     y = 1
  accept chi2 <= 4
  by gaussian_ldlt
"#;
        let f = check_finding(via_def, &store);
        assert_eq!(blocked(&f).0, RefusalReason::UnconsumedBias, "{f:?}");

        let via_alias = via_def
            .replace(
                "def hidden_v = t[\"v\"]",
                "artifact t2 : Table from \"t_copy.json\" axes a rows 2",
            )
            .replace("hidden_v == 1", "t2[\"v\"] == 1");
        let f = check_finding(&via_alias, &store);
        assert_eq!(blocked(&f).0, RefusalReason::UnconsumedBias, "{f:?}");
    }

    #[test]
    fn reversed_budget_profiles_unbounded_shifts_identically() {
        let src = r#"
assumption stat.g : StatisticalModel
bounded free_shift : abs(delta) <= inf

role demo.x : Dimensionless
measurement obs_a : demo.x as Dimensionless {
  value  0
  noise  gaussian(sigma = 1) assuming stat.g
  shared free_shift along 1
}

measurement obs_b : demo.x as Dimensionless {
  value  10
  noise  gaussian(sigma = 1) assuming stat.g
}

theory m {
  y : Dimensionless
  predict demo.x = y
}

compare fit : obs_a, obs_b ~ m
  at     y = 0
  accept 1 >= chi2
  by bounded_gaussian
"#;
        let f = check_finding(src, &MemoryStore::default());
        assert_eq!(class(&f), "conflict", "{f:?}");
    }

    #[test]
    fn cross_observable_included_nuisance_is_refused_in_joint_stacked_and_direct_compares() {
        use sha2::{Digest, Sha256};

        let axes = br#"{"schema_version":"plumb.axis_manifest/v0","id":"a1","items":[{"id":"r1","role":"demo.v","unit":"1","coordinate":"z=1"}]}"#;
        let axis_sha = format!("{:x}", Sha256::digest(axes));
        let tbl_a = format!(
            r#"{{"schema_version":"plumb.table/v0","id":"ta","axis_manifest_sha256":"{axis_sha}","columns":["v"],"rows":[{{"label":"r1","values":{{"v":"1"}}}}]}}"#
        );
        let tbl_b = format!(
            r#"{{"schema_version":"plumb.table/v0","id":"tb","axis_manifest_sha256":"{axis_sha}","columns":["v"],"rows":[{{"label":"r1","values":{{"v":"1"}}}}]}}"#
        );
        let cov_with_zp = format!(
            r#"{{"schema_version":"plumb.matrix/v0","id":"ca","axis_manifest_sha256":"{axis_sha}","labels":["r1"],"includes":["zp"],"entries":[["2"]]}}"#
        );
        let cov_stat = format!(
            r#"{{"schema_version":"plumb.matrix/v0","id":"cb","axis_manifest_sha256":"{axis_sha}","labels":["r1"],"includes":[],"entries":[["1"]]}}"#
        );

        let mut store = MemoryStore::default();
        store.insert_path("a.json", axis_sha, axes.to_vec());
        store.insert_path(
            "ta.json",
            format!("{:x}", Sha256::digest(tbl_a.as_bytes())),
            tbl_a.into_bytes(),
        );
        store.insert_path(
            "tb.json",
            format!("{:x}", Sha256::digest(tbl_b.as_bytes())),
            tbl_b.into_bytes(),
        );
        store.insert_path(
            "ca.json",
            format!("{:x}", Sha256::digest(cov_with_zp.as_bytes())),
            cov_with_zp.into_bytes(),
        );
        store.insert_path(
            "cb.json",
            format!("{:x}", Sha256::digest(cov_stat.as_bytes())),
            cov_stat.into_bytes(),
        );

        let header = r#"
assumption stat.g : StatisticalModel
assumption cal.zp : CalibrationAndInstrument

artifact a   : Axes   from "a.json"  rows 1
artifact ta  : Table  from "ta.json" axes a rows 1
artifact tb  : Table  from "tb.json" axes a rows 1
artifact ca  : Matrix from "ca.json" axes a includes zp
artifact cb  : Matrix from "cb.json" axes a

nuisance zp : Dimensionless ~ gaussian(sigma = 1) assuming cal.zp

measurement obs_inc : Vector[a, Dimensionless] {
  value ta["v"]
  noise gaussian(cov = ca) assuming stat.g
}

measurement obs_shared : Vector[a, Dimensionless] {
  value  tb["v"]
  noise  gaussian(cov = cb) assuming stat.g
  shared zp along 1
}

measurement obs_inc_b : Vector[a, Dimensionless] {
  value tb["v"]
  noise gaussian(cov = ca) assuming stat.g
}

measurement obs_shared_a : Vector[a, Dimensionless] {
  value  ta["v"]
  noise  gaussian(cov = cb) assuming stat.g
  shared zp along 1
}

role demo.v : Dimensionless

theory m {
  y : Dimensionless
  predict demo.v(z) = y
}
"#;

        // 1) Joint gaussian_ldlt: includes zp + shared zp -> refused.
        let joint_ldlt = format!(
            "{header}\ncompare fit : obs_inc, obs_shared ~ m\n  at y = 1\n  accept chi2 <= 4\n  by gaussian_ldlt\n"
        );
        let f = check_finding(&joint_ldlt, &store);
        assert_eq!(
            blocked(&f).0,
            RefusalReason::UnknownDatasetDependence,
            "{f:?}"
        );

        // 2) Joint consistency_graph: includes zp + shared zp -> refused.
        let joint_cg = format!(
            "{header}\ncompare fit : obs_inc, obs_shared ~ m\n  at y in [0, 2]\n  accept chi2 <= 4\n  by consistency_graph\n"
        );
        let f = check_finding(&joint_cg, &store);
        assert_eq!(
            blocked(&f).0,
            RefusalReason::UnknownDatasetDependence,
            "{f:?}"
        );

        // 3) Joint includes zp + includes zp -> refused.
        let joint_both_inc = format!(
            "{header}\ncompare fit : obs_inc, obs_inc_b ~ m\n  at y = 1\n  accept chi2 <= 4\n  by gaussian_ldlt\n"
        );
        let f = check_finding(&joint_both_inc, &store);
        assert_eq!(
            blocked(&f).0,
            RefusalReason::UnknownDatasetDependence,
            "{f:?}"
        );

        // 4) Stacked affine difference: includes zp - shared zp -> refused.
        let stacked = format!(
            "{header}\ninference diff : Vector[a, Dimensionless] {{\n  value obs_inc - obs_shared\n}}\ncompare fit : diff ~ m.demo.v\n  at y = 0\n  accept chi2 <= 4\n  by gaussian_ldlt\n"
        );
        let f = check_finding(&stacked, &store);
        assert_eq!(
            blocked(&f).0,
            RefusalReason::UnknownDatasetDependence,
            "{f:?}"
        );

        // 5) Direct observable-to-observable comparison: includes zp ~ shared zp -> refused.
        let direct = format!(
            "{header}\ncompare fit : obs_inc ~ obs_shared\n  accept chi2 <= 4\n  by gaussian_ldlt\n"
        );
        let f = check_finding(&direct, &store);
        assert_eq!(
            blocked(&f).0,
            RefusalReason::UnknownDatasetDependence,
            "{f:?}"
        );

        // 6) Control pass: explicit shared zp on both observables pools cleanly.
        let explicit_shared = format!(
            "{header}\ncompare fit : obs_shared_a, obs_shared ~ m\n  at y = 1\n  accept chi2 <= 4\n  by gaussian_ldlt\n"
        );
        let f = check_finding(&explicit_shared, &store);
        assert_eq!(class(&f), "compared", "{f:?}");

        // 7) The covariance bytes name their own module's `zp`, even behind an entry nuisance `zp`.
        let library = BTreeMap::from([(
            "lib".to_string(),
            SourceFile::with_id(
                crate::syntax::span::FileId(1),
                "lib.plumb",
                header.replace("includes zp", ""),
            ),
        )]);
        let imported = |observed: &str| {
            let entry = format!(
                "import lib (obs_inc, obs_shared, obs_shared_a, m)\nnuisance zp : Dimensionless ~ gaussian(sigma = 1)\ncompare fit : {observed} ~ m\n  at y = 1\n  accept chi2 <= 4\n  by gaussian_ldlt\n"
            );
            let report = crate::check::check_with_modules(
                &[SourceFile::new("entry.plumb", entry)],
                &library,
                &store,
            );
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            report.findings["fit"].clone()
        };
        let f = imported("obs_inc, obs_shared");
        assert_eq!(
            blocked(&f).0,
            RefusalReason::UnknownDatasetDependence,
            "{f:?}"
        );
        let f = imported("obs_shared_a, obs_shared");
        assert_eq!(class(&f), "compared", "{f:?}");
    }

    #[test]
    fn fiducial_of_does_not_hijack_observable_from_imported_module() {
        use crate::check::check_with_modules;
        use crate::syntax::span::{FileId, SourceFile};

        let mut libs = BTreeMap::new();
        libs.insert(
            "other".to_string(),
            SourceFile::with_id(
                FileId(1),
                "other.plumb",
                r#"
assumption regime.other : RegimeApproximation

-- Value 1000 would make abs(predicted / fiducial - 1) <= 0.1 fail if hijacked.
role demo.x : Dimensionless
prediction aaa_foreign_fiducial : demo.x as Dimensionless {
  value 1000
  derived from benchmark.foreign
  conditioned on shared_fit requires regime.other
}
"#,
            ),
        );
        let main = SourceFile::with_id(
            FileId(0),
            "main.plumb",
            r#"
import other

assumption regime.local : RegimeApproximation
assumption stat.g : StatisticalModel

inference obs : demo.x as Dimensionless {
  value 10
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on shared_fit requires regime.local
    valid when abs(predicted / fiducial - 1) <= 0.1
}

theory m {
  y : Dimensionless
  assume regime.local
  predict demo.x = y
}

compare fit : obs ~ m.demo.x
  at     y = 10
  accept chi2 <= 4
  by gaussian_ldlt
"#,
        );
        let report = check_with_modules(&[main], &libs, &MemoryStore::default());
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(
            class(&report.findings["fit"]),
            "compared",
            "{:?}",
            report.findings["fit"]
        );
    }

    #[test]
    fn joint_bounded_gaussian_allows_distinct_scalar_roles_under_theory() {
        let src = r#"
import std.astronomy.cepheids

role ceph.anchor_mag : mag
measurement anchor_ceph: ceph.anchor_mag as mag {
  value 12.583 mag
  noise gaussian(sigma = 0.01 mag) assuming stat.gaussian_cepheid
  shared zp_phot along 1
  shared ceph_metal_sys along 1
}

role ceph.host_mag : mag
measurement host_ceph: ceph.host_mag as mag {
  value 22.583 mag
  noise gaussian(sigma = 0.01 mag) assuming stat.gaussian_cepheid
  shared zp_phot along 1
  shared ceph_metal_sys along 1
}

theory ceph_model {
  mu_anchor: mag
  mu_host: mag
  M_W: mag
  predict anchor_bridge {
    ceph.anchor_mag = mu_anchor + M_W
  }
  predict ceph.host_mag = mu_host + M_W
}

compare fit: anchor_ceph, host_ceph ~ ceph_model
  at mu_anchor = 18.477 mag, mu_host = 28.477 mag, M_W = -5.894 mag
  accept chi2 <= 2
  by bounded_gaussian
"#;
        let f = check_finding(src, &MemoryStore::default());
        assert_eq!(class(&f), "compared", "{f:?}");
    }
}
