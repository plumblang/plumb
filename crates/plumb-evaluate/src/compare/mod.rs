use crate::graph::{
    Node, Target, bridge_theory, detect_aliased_data_leaves, detect_circular_calibration,
    expr_data_leaves, free_names, lineage, resolve_global, symbol_id,
};
use crate::ledger::planned_compare_ledger;
use crate::num::{
    Elementary, Interval, Jet6, Q, QuadTolerance, TaylorModel, UnitScale, Units, interval_add_rel,
    interval_div_rel, interval_mul_rel, interval_sq_rel, interval_sub_rel, ldlt_factor,
    q_canonical, q_cmp, q_eq, q_from_decimal, q_from_str, q_int, q_mod, q_one, q_pow_i32, q_rat,
    q_scale_pow2, q_zero, quadrature, round_q_rel, type_arg_scale, unit_scale, unit_symbol_scale,
};
use crate::roles::{ModelRef, Owner, Plan, PlanError, compare_plan, model_ref};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use plumb_domain::AssumptionKind;
use plumb_domain::{
    AssumptionHittingSets, ComparisonRecord, ConflictKind, Disposition, EvidenceMethod,
    ExecutionState, Finding, IntervalBound, Measure, Measures, Outcome, PremiseAdmissibility,
    RefusalReason, UnassessedReason, UnresolvedReason,
};
use plumb_syntax::ast::{
    Arg, Arm, BinOp, CmpOp, Def, Expr, ExprKind, Judge, Layer, Param, Path, Prop, SelectMode,
    Stage, Type, TypeArg, UnOp, visit_names,
};
use plumb_syntax::ir::{
    AxesItem, DimRatVec, ElaboratedProgram, LoadedArtifact, ResolvedCompare, ResolvedCondition,
    ResolvedObservable, ResolvedProgram, ResolvedTheory,
};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};

use crate::linalg::CertificateSession;
#[doc(hidden)]
pub mod chi_square;
pub mod consistency;
#[doc(hidden)]
pub mod factors;
mod fit;
pub use fit::{check_emissions, evaluate_fit};
mod correlated;
#[doc(hidden)]
pub mod eval;
mod exclusion;
pub mod forecast;
#[doc(hidden)]
pub mod forward;
mod identity;
pub(crate) use identity::selection_predicate;
pub use identity::{combined_inputs, include_condition};
mod kernels;
mod precision;
pub mod revision;
mod rule_validity;
mod systematics;
#[doc(hidden)]
pub mod validated;
use eval::*;
pub use eval::{ConstVal, LiteralSite, eval_const_expr, literal_site};
use forward::*;
pub use forward::{box_narrowed, carried_ontology, conditioning_premises, row_coordinate_names};
use kernels::*;

#[doc(hidden)]
pub const MAX_BOX_DIMENSIONS: usize = 10;

fn canonical(p: &ResolvedProgram, name: &str) -> String {
    let (module, symbol) = symbol_id(p, name);
    format!("{module}::{symbol}")
}

const MAX_CALL_DEPTH: u32 = 40;
const MAX_EVAL_NESTING: u32 = 128;
#[doc(hidden)]
pub const MAX_EVAL_STEPS: u64 = 200_000;
const MAX_EXPONENT: u32 = 4_096;
const MAX_POLY_TERMS: usize = 4_096;
const MAX_POLY_DEGREE: u32 = 64;
const REPORT_BITS: usize = 64;

pub type Factors = BTreeMap<String, std::sync::Arc<plumb_domain::Factor>>;

#[doc(hidden)]
pub struct ComparisonMemo<'a> {
    pub certificates: &'a CertificateSession<'a>,
    integrals: consistency::IntegralMemo,
    selected_parameters: RefCell<BTreeMap<String, BTreeSet<String>>>,
    reader_rows: RefCell<consistency::readers::SelectedRows>,
    routing_only: RefCell<BTreeSet<String>>,
}

impl<'a> ComparisonMemo<'a> {
    #[doc(hidden)]
    pub fn new(certificates: &'a CertificateSession<'a>) -> Self {
        Self {
            certificates,
            integrals: Default::default(),
            selected_parameters: Default::default(),
            reader_rows: Default::default(),
            routing_only: Default::default(),
        }
    }

    #[doc(hidden)]
    pub fn without_integral_memo(mut self) -> Self {
        self.integrals = consistency::IntegralMemo::disabled();
        self
    }

    /// Runs `run` with the named comparisons stopped once their observations are forwarded, after
    /// every conditioning gate and parameter record: their findings then settle only supersession.
    pub fn routing_only<R>(&self, comparisons: BTreeSet<String>, run: impl FnOnce() -> R) -> R {
        let saved = self.routing_only.replace(comparisons);
        let out = run();
        self.routing_only.replace(saved);
        out
    }

    fn stop_after_routing(&self, comparison: &str) -> Run<()> {
        if self.routing_only.borrow().contains(comparison) {
            return Err(Halt::Unresolved("evaluated for supersession only".into()));
        }
        Ok(())
    }

    pub fn parameters_read(&self, comparison: &str) -> Option<BTreeSet<String>> {
        self.selected_parameters.borrow().get(comparison).cloned()
    }

    fn record_parameters(
        &self,
        kernel: &Kernel<'_>,
        plan: &Plan<'_>,
        observed: &[&ResolvedObservable],
        runs: &[ObsRun],
    ) {
        if kernel.p.audit_scope.is_none() {
            return;
        }
        if kernel.p.audit_comparisons.contains(&kernel.cmp.name)
            && let Some(theory) = plan.theory
        {
            self.reader_rows
                .borrow_mut()
                .record(&kernel.cmp.name, theory, runs);
        }
        // One obligation may be evaluated jointly and then once per named cut.
        let mut by_comparison = self.selected_parameters.borrow_mut();
        let read = by_comparison.entry(kernel.cmp.name.clone()).or_default();
        let mut roles = BTreeSet::new();
        let mut fallback_binders = BTreeSet::new();
        for (obs, run) in observed.iter().zip(runs) {
            roles.extend(obs.stages.iter().filter_map(|stage| {
                stage
                    .node
                    .model_coordinate()
                    .map(|(_, _, role)| role.dotted())
            }));
            for &index in &run.selected {
                let row = &run.rows[index];
                let Some((role, producer)) =
                    row.role.as_ref().and_then(|r| Some((r, plan.producer(r)?)))
                else {
                    read.extend(
                        plan.theory
                            .into_iter()
                            .flat_map(|t| &t.params)
                            .map(|p| p.name.text.clone()),
                    );
                    return;
                };
                roles.insert(role.clone());
                fallback_binders.extend(
                    producer
                        .arm
                        .binders
                        .iter()
                        .filter(|b| row.binder_coordinate(producer.arm, &b.text).is_none())
                        .map(|b| b.span),
                );
            }
        }
        let selected = plan.parameters_read_for_selection(roles, fallback_binders);
        read.extend(selected.into_iter().map(str::to_owned));
    }
}

pub fn evaluate_compare(program: &ElaboratedProgram, compare: &ResolvedCompare) -> Finding {
    evaluate_compare_with_memo(
        program,
        compare,
        &ComparisonMemo::new(&CertificateSession::default()),
        &Factors::new(),
        None,
        &[],
    )
}
pub fn evaluate_compare_with_memo(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    memo: &ComparisonMemo<'_>,
    factors: &Factors,
    findings: Option<&BTreeMap<String, Finding>>,
    proved_premises: &[String],
) -> Finding {
    if compare.method.name.text == "consistency_graph" {
        return consistency::evaluate_with_memo(
            program,
            compare,
            memo,
            factors,
            findings,
            proved_premises,
        );
    }
    evaluate_with_kernel(
        program,
        compare,
        memo.certificates,
        factors,
        ComparisonEvidence {
            proved_premises,
            ..Default::default()
        },
        |kernel, planned| kernel.run(planned, memo, Kernel::gate_conditioning),
    )
}

#[derive(Clone, Copy, Default)]
struct ComparisonEvidence<'a> {
    blocks: &'a [&'a ResolvedCompare],
    findings: Option<&'a BTreeMap<String, Finding>>,
    proved_premises: &'a [String],
}

/// The plan of a comparison against a theory or a bridge; `None` for any other model.
type Planned<'a> = Option<Result<Plan<'a>, PlanError>>;

// A named scalar check can only verify the model axes it reads. Project the
// generated audit point, never the check's own bindings or named witnesses.
fn project_audit_point(
    p: &ResolvedProgram,
    compare: &ResolvedCompare,
    plan: &Plan<'_>,
) -> Option<ResolvedCompare> {
    let theory = plan.theory?;
    let scope = p.scopes.get(p.audit_scope.as_ref()?)?;
    if p.audit_mode != plumb_syntax::ir::AuditMode::Search
        || !p.audit_comparisons.contains(&compare.name)
        || !p.audit_obligation_scopes.contains_key(&compare.name)
        || theory.params.is_empty()
        || !compare.judges.iter().any(|judge| judge.span == scope.span)
    {
        return None;
    }
    let local = plan.scalar_coordinates();
    if local.is_empty() {
        return None;
    }
    let mut read = plan.parameters_read();
    read.retain(|name| !local.contains(name));
    read.extend(crate::roles::domain_parameters_read(p, theory));
    let mut projected = compare.clone();
    projected.judges.retain_mut(|judge| {
        if judge.span == scope.span
            && let Judge::At(bindings) | Judge::Witness(bindings) = &mut judge.node
        {
            bindings.retain(|binding| read.contains(binding.name.text.as_str()));
            return !read.is_empty();
        }
        true
    });
    Some(projected)
}

fn evaluate_with_kernel(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    memo: &CertificateSession<'_>,
    factors: &Factors,
    evidence: ComparisonEvidence<'_>,
    run: impl for<'k> FnOnce(&mut Kernel<'k>, &'k Planned<'k>) -> Run<Outcome>,
) -> Finding {
    let planned = compare_plan(&program.resolved, Some(program), compare);
    let projected = planned
        .as_ref()
        .and_then(|plan| project_audit_point(&program.resolved, compare, plan.as_ref().ok()?));
    let compare = projected.as_ref().unwrap_or(compare);
    let mut kernel = Kernel {
        evidence,
        ..Kernel::for_plan(program, compare, memo, factors)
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
        Err(Halt::DefGuard(DefGuardFailure {
            violated: true,
            detail,
            ..
        })) => (
            ExecutionState::NotRun,
            Disposition::Blocked {
                reason: RefusalReason::DomainViolation,
                blocked_by: None,
                detail,
            },
        ),
        Err(
            Halt::Unresolved(detail)
            | Halt::DefGuard(DefGuardFailure {
                violated: false,
                detail,
                ..
            }),
        ) => (
            ExecutionState::Completed,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    detail,
                },
            },
        ),
        Err(Halt::WorkLimit(detail)) => (
            ExecutionState::Completed,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::WorkLimit,
                    detail,
                },
            },
        ),
        Err(Halt::Failed(error)) => (
            ExecutionState::Failed { error },
            Disposition::Unassessed {
                reason: UnassessedReason::NoApplicableChecker,
            },
        ),
    };
    let plan = planned.as_ref().and_then(|plan| plan.as_ref().ok());
    let active_biases = kernel.active_biases(plan);
    let comparison_inputs = kernel.comparison_inputs(plan);
    if let Some(plan) = plan {
        record_coordinate_measures(plan, &mut kernel.measures);
    }
    let Kernel {
        bridge_id,
        measures,
        assumption_hitting_sets,
        ..
    } = kernel;
    let conflict = matches!(
        disposition,
        Disposition::Evaluated {
            outcome: Outcome::Conflict { .. }
        }
    );
    let fixed = conflict.then(|| plan.map(Plan::scalar_coordinates).unwrap_or_default());
    let mut assumptions = planned_compare_ledger(program, compare, planned.and_then(Result::ok));
    if let Some(local) = fixed {
        super::ledger::record_bindings(
            &compare.name,
            &compare.judges,
            &local,
            true,
            &mut assumptions,
        );
    }
    Finding {
        obligation_id: compare.name.clone(),
        observed: Vec::new(),
        comparison_inputs,
        execution,
        premise_admissibility: PremiseAdmissibility::Unchecked,
        disposition,
        assumptions,
        active_biases,
        checker_id: Some(compare.method.name.text.clone()),
        bridge_id,
        measures,
        assumption_hitting_sets,
    }
}

// A local coordinate can be profiled, but its optimum is not a model witness.
fn record_coordinate_measures(plan: &Plan<'_>, measures: &mut Measures) {
    for (binder, role) in plan.fallback_binders() {
        let Some(role) = role else { continue };
        let name = &binder.text;
        let axis = format!("coordinate.{}[{name}]", role.name);
        for (source, suffix, target) in [
            ("at", "", "box"),
            ("at", ".fixed", "fixed"),
            ("param", "", "support"),
            ("witness", "", "witness"),
        ] {
            let key = format!("{source}.{name}");
            if let Some(value) = measures.remove(&format!("{key}{suffix}")) {
                measures.insert(format!("{axis}.{target}"), value);
                if let Some(unit) = measures.remove(&format!("{key}.unit")) {
                    measures.insert(format!("{axis}.{target}.unit"), unit);
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Exact-or-enclosed reals
// ---------------------------------------------------------------------------

/// An exact rational value in coherent units, an exact rational times a nonzero power of pi (kept
/// symbolic so the pi in unit scales such as the parsec and the radian cancels exactly), or a certified
/// enclosure in coherent units.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
#[doc(hidden)]
pub enum Real {
    Exact(Q),
    PiPower(Q, i32),
    Approx(Interval),
}

impl Real {
    #[doc(hidden)]
    pub fn int(n: i128) -> Self {
        Real::Exact(q_int(n))
    }

    fn tracked(q: Q, pi_pow: i32) -> Self {
        if pi_pow == 0 || q.is_zero() {
            Real::Exact(q)
        } else {
            Real::PiPower(q, pi_pow)
        }
    }

    fn unit(s: &UnitScale) -> Self {
        Real::tracked(s.exact.clone(), s.pi_pow)
    }

    #[doc(hidden)]
    pub fn from_interval(iv: Interval) -> Self {
        if iv.is_point() {
            Real::Exact(iv.lo)
        } else {
            Real::Approx(iv)
        }
    }

    /// The exact rational and power of pi, unless the value is only enclosed.
    fn parts(&self) -> Option<(&Q, i32)> {
        match self {
            Real::Exact(q) => Some((q, 0)),
            Real::PiPower(q, p) => Some((q, *p)),
            Real::Approx(_) => None,
        }
    }

    #[doc(hidden)]
    pub fn iv(&self) -> Interval {
        match self {
            Real::Exact(q) => Interval::point(q.clone()),
            Real::PiPower(q, p) => round_rel(
                UnitScale {
                    exact: q.clone(),
                    pi_pow: *p,
                }
                .interval()
                .expect("powers of pi stay within the exponent limit"),
            ),
            Real::Approx(iv) => iv.clone(),
        }
    }

    #[doc(hidden)]
    pub fn exact(&self) -> Option<&Q> {
        match self {
            Real::Exact(q) => Some(q),
            Real::PiPower(..) | Real::Approx(_) => None,
        }
    }

    #[doc(hidden)]
    pub fn lo(&self) -> Q {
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
            && let Some(pi_pow) = p.checked_add(r)
        {
            return Real::tracked(a * b, pi_pow);
        }
        Real::from_interval(iv_mul(&self.iv(), &o.iv()))
    }

    fn sq(&self) -> Self {
        if let Some((a, p)) = self.parts()
            && let Some(pi_pow) = p.checked_add(p)
        {
            return Real::tracked(a * a, pi_pow);
        }
        Real::from_interval(iv_sq(&self.iv()))
    }

    fn div(&self, o: &Self) -> Option<Self> {
        if let (Some((a, p)), Some((b, r))) = (self.parts(), o.parts())
            && let Some(pi_pow) = p.checked_sub(r)
        {
            return (!b.is_zero()).then(|| Real::tracked(a / b, pi_pow));
        }
        iv_div(&self.iv(), &o.iv()).map(Real::from_interval)
    }

    fn neg(&self) -> Self {
        match self {
            Real::Exact(a) => Real::Exact(-a),
            Real::PiPower(a, p) => Real::PiPower(-a, *p),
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

    #[doc(hidden)]
    pub fn exp(&self) -> Option<Self> {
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
            Real::PiPower(a, p) => Real::PiPower(a.abs(), *p),
            Real::Approx(iv) => Real::from_interval(iv.abs()),
        }
    }

    fn min(&self, o: &Self) -> Self {
        match (self.parts(), o.parts()) {
            (Some((a, p)), Some((b, r))) if p == r => {
                if q_cmp(a, b).is_le() {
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
                if q_cmp(a, b).is_ge() {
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
    Interval::new(
        round_q_rel(&iv.lo, REL_BITS, false),
        round_q_rel(&iv.hi, REL_BITS, true),
    )
}

fn iv_add(a: &Interval, b: &Interval) -> Interval {
    interval_add_rel(a, b, REL_BITS)
}

fn iv_sub(a: &Interval, b: &Interval) -> Interval {
    interval_sub_rel(a, b, REL_BITS)
}

fn iv_mul(a: &Interval, b: &Interval) -> Interval {
    interval_mul_rel(a, b, REL_BITS)
}

fn iv_sq(a: &Interval) -> Interval {
    interval_sq_rel(a, REL_BITS)
}

fn iv_div(a: &Interval, b: &Interval) -> Option<Interval> {
    interval_div_rel(a, b, REL_BITS)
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
    let m = Interval::new(q_scale_pow2(&a.lo, -shift), q_scale_pow2(&a.hi, -shift));
    let r = m.pow_rat(num, den)?;
    let out_shift = k.checked_mul(num)?;
    Some(round_rel(Interval::new(
        q_scale_pow2(&r.lo, out_shift),
        q_scale_pow2(&r.hi, out_shift),
    )))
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
            CmpOp::Eq => q_eq(x, y),
            CmpOp::Ne => !q_eq(x, y),
            CmpOp::Lt => q_cmp(x, y).is_lt(),
            CmpOp::Le => q_cmp(x, y).is_le(),
            CmpOp::Gt => q_cmp(x, y).is_gt(),
            CmpOp::Ge => q_cmp(x, y).is_ge(),
        });
    }
    let (x, y) = (a.iv(), b.iv());
    match op {
        CmpOp::Lt => decide(q_cmp(&x.hi, &y.lo).is_lt(), q_cmp(&x.lo, &y.hi).is_ge()),
        CmpOp::Le => decide(q_cmp(&x.hi, &y.lo).is_le(), q_cmp(&x.lo, &y.hi).is_gt()),
        CmpOp::Gt => decide(q_cmp(&x.lo, &y.hi).is_gt(), q_cmp(&x.hi, &y.lo).is_le()),
        CmpOp::Ge => decide(q_cmp(&x.lo, &y.hi).is_ge(), q_cmp(&x.hi, &y.lo).is_lt()),
        CmpOp::Eq => decide(
            false,
            q_cmp(&x.hi, &y.lo).is_lt() || q_cmp(&y.hi, &x.lo).is_lt(),
        ),
        CmpOp::Ne => decide(
            q_cmp(&x.hi, &y.lo).is_lt() || q_cmp(&y.hi, &x.lo).is_lt(),
            false,
        ),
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

fn report(q: &Q, up: bool) -> String {
    if q.denom().bits() <= REPORT_BITS as u64 && q.numer().bits() <= 96 {
        return q_canonical(q);
    }
    let scale = BigInt::one() << REPORT_BITS;
    let s = q * Q::from_integer(scale.clone());
    let n = if up { s.ceil() } else { s.floor() }.to_integer();
    q_canonical(&Q::new(n, scale))
}

/// `a / b` exactly: units that differ by a power of pi are related only transcendentally.
fn unit_ratio(a: &UnitScale, b: &UnitScale) -> Run<Q> {
    a.ratio(b).ok_or_else(|| {
        Halt::Failed(
            "the units differ by a transcendental factor of pi and cannot be converted exactly"
                .to_string(),
        )
    })
}

fn reported_interval(lo: &Q, hi: &Q) -> IntervalBound {
    IntervalBound {
        lo: report(lo, false),
        hi: report(hi, true),
    }
}

fn real_value(x: &Real) -> Measure {
    match x {
        Real::Exact(q) => q_canonical(q).into(),
        other => {
            let iv = other.iv();
            reported_interval(&iv.lo, &iv.hi).into()
        }
    }
}

// ---------------------------------------------------------------------------
// Kernel
// ---------------------------------------------------------------------------

#[doc(hidden)]
pub enum Halt {
    DefGuard(DefGuardFailure),
    Unresolved(String),
    Blocked(RefusalReason, Option<String>, String),
    Failed(String),
    WorkLimit(String),
}

#[doc(hidden)]
pub type Run<T> = Result<T, Halt>;

impl From<String> for Halt {
    fn from(detail: String) -> Self {
        Self::Failed(detail)
    }
}

impl Halt {
    fn evaluation(error: EvalError, fallback: impl FnOnce(String) -> Self) -> Self {
        match Self::from(error) {
            Self::Failed(detail) => fallback(detail),
            other => other,
        }
    }
}

impl From<EvalError> for Halt {
    fn from(error: EvalError) -> Self {
        error.halt_with(Halt::Failed)
    }
}

fn failed<T>(msg: impl Into<String>) -> Run<T> {
    Err(Halt::Failed(msg.into()))
}

fn too_many_boxes(count: usize, limit: usize) -> Halt {
    Halt::WorkLimit(format!(
        "too many bounded systematics ({count} exceeds max_box_dimensions {limit})"
    ))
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

#[doc(hidden)]
pub type Matrix = Vec<Vec<Q>>;

#[derive(Clone, Default, serde::Serialize)]
#[doc(hidden)]
pub struct CovSandwich {
    lo: Matrix,
    hi: Option<Matrix>,
}

impl CovSandwich {
    fn exact(lo: Matrix) -> Self {
        Self { lo, hi: None }
    }
    fn zeros(n: usize) -> Self {
        Self::exact(vec![vec![q_zero(); n]; n])
    }
    fn upper(&self) -> &Matrix {
        self.hi.as_ref().unwrap_or(&self.lo)
    }

    fn add_block(&mut self, block: &Self, start: usize) {
        if block.hi.is_some() && self.hi.is_none() {
            self.hi = Some(self.lo.clone());
        }
        let add = |matrix: &mut Matrix, values: &Matrix| {
            for (i, row) in values.iter().enumerate() {
                for (j, v) in row.iter().enumerate() {
                    matrix[start + i][start + j] += v;
                }
            }
        };
        add(&mut self.lo, &block.lo);
        if let Some(hi) = &mut self.hi {
            add(hi, block.upper());
        }
    }

    fn add_outer(&mut self, response: &[Q]) {
        for (i, a) in response.iter().enumerate().filter(|(_, a)| !a.is_zero()) {
            for (j, b) in response.iter().enumerate().filter(|(_, b)| !b.is_zero()) {
                let covariance = a * b;
                for matrix in self.endpoints_mut() {
                    matrix[i][j] += &covariance;
                }
            }
        }
    }

    fn endpoints_mut(&mut self) -> impl Iterator<Item = &mut Matrix> {
        std::iter::once(&mut self.lo).chain(&mut self.hi)
    }
}

#[derive(Clone)]
#[doc(hidden)]
pub enum Noise {
    Dense(std::sync::Arc<plumb_domain::data::DenseArtifact>, String),
    Absent,
    Sigma(Vec<Real>),
    Cov(CovSandwich, String),
    Precision(precision::PrecisionNoise, String),
    Null { p_value: Real },
    Limit { confidence: Real },
    PublishedInterval(Box<PublishedInterval>),
}

#[derive(Clone, serde::Serialize)]
#[doc(hidden)]
pub struct PublishedInterval {
    lower: Q,
    upper: Q,
    level: Q,
    construction: String,
}

#[derive(Clone, serde::Serialize)]
#[doc(hidden)]
pub struct BoxTerm {
    /// Canonical pooling symbol: `module::name` for a shared systematic, private to one observable otherwise.
    pub key: String,
    #[serde(skip)]
    pub label: String,
    pub bound: Option<Q>,
    pub strict: bool,
    /// Certified lower / upper half-width ratio. A strict bound excludes its endpoints.
    pub inner_fraction: Q,
    pub weights: Vec<Q>,
}

#[derive(Clone)]
#[doc(hidden)]
pub struct ObsRun {
    pub row_units: Vec<UnitScale>,
    pub response_radii: BTreeMap<String, Vec<Q>>,
    pub residual_constrained: BTreeSet<String>,
    pub validated_noise: bool,
    /// First empirical value source without a declared uncertainty model.
    pub unspecified_uncertainty: Option<String>,
    pub rescaled: bool,
    pub name: String,
    pub scale: UnitScale,
    pub unit: String,
    pub rows: Vec<RowCtx>,
    pub axis_sha: Option<String>,
    pub value_sha: Option<String>,
    pub conditioning: Vec<String>,
    pub vals: Vec<Real>,
    pub selected: Vec<usize>,
    pub noise: Noise,
    /// Per canonical nuisance, the response of every row to one prior standard deviation, in row units.
    pub shared: Vec<(String, Vec<Q>)>,
    pub boxes: Vec<BoxTerm>,
    pub pending: Vec<(SelectMode, Expr)>,
    /// Per primitive noisy observable, the loadings of every row on its noise and that noise's covariance.
    pub prims: BTreeMap<String, Primitive>,
}

#[derive(Clone, serde::Serialize)]
#[doc(hidden)]
pub struct Primitive {
    loadings: Vec<Vec<Q>>,
    cov: CovSandwich,
}

/// A model's prediction on every row of an observation, with the model's own systematics in row units.
struct Prediction {
    unspecified_uncertainty: Option<String>,
    vals: Vec<Real>,
    cov: CovSandwich,
    shared: Vec<(String, Vec<Q>)>,
    boxes: Vec<BoxTerm>,
}

fn gate_empirical_inputs(program: &ElaboratedProgram, cmp: &ResolvedCompare) -> Run<()> {
    if let Some((reason, owner, detail)) =
        crate::graph::empirical::discarded_uncertainty(program, cmp)
    {
        return Err(Halt::Blocked(reason, Some(owner), detail));
    }
    Ok(())
}

fn require_uncertainty(unspecified: &Option<String>) -> Run<()> {
    if let Some(source) = unspecified {
        return Err(Halt::Blocked(
            RefusalReason::UnspecifiedUncertainty,
            Some(source.clone()),
            format!(
                "empirical source `{source}` has no declared uncertainty model for this comparison"
            ),
        ));
    }
    Ok(())
}

/// Exclusive Gaussian sources that can supply a missing or projected local covariance.
fn local_gaussian_sources(runs: &[ObsRun]) -> BTreeSet<&String> {
    let mut owners = BTreeMap::<&String, Option<usize>>::new();
    for (i, run) in runs.iter().enumerate() {
        for (key, w) in &run.shared {
            if run.selected.iter().any(|&j| !w[j].is_zero()) {
                let owner = owners.entry(key).or_insert(Some(i));
                if *owner != Some(i) {
                    *owner = None;
                }
            }
        }
    }
    owners
        .into_iter()
        .filter_map(|(key, owner)| {
            owner
                .filter(|&i| matches!(runs[i].noise, Noise::Absent) || !runs[i].prims.is_empty())
                .map(|_| key)
        })
        .collect()
}

impl ObsRun {
    fn row_unit(&self, i: usize) -> &UnitScale {
        self.row_units.get(i).unwrap_or(&self.scale)
    }

    /// The residual is observation minus prediction, so a prediction's bounded shifts enter
    /// negated and pool with the observation's shifts of the same systematic. A systematic that
    /// cancels exactly on every selected row leaves no term.
    fn subtract_prediction_shifts(&mut self, shifts: Vec<BoxTerm>) {
        for shift in shifts {
            let negated: Vec<Q> = shift.weights.iter().map(|w| -w).collect();
            let at = self.boxes.iter().position(|b| {
                b.key == shift.key
                    && (b.bound == shift.bound || (b.bound.is_some() && shift.bound.is_some()))
            });
            let Some(at) = at else {
                self.boxes.push(BoxTerm {
                    weights: negated,
                    ..shift
                });
                continue;
            };
            let term = &mut self.boxes[at];
            term.strict |= shift.strict;
            if shift.inner_fraction < term.inner_fraction {
                term.inner_fraction = shift.inner_fraction;
            }
            if term.bound == shift.bound {
                for (w, n) in term.weights.iter_mut().zip(negated) {
                    *w += n;
                }
            } else if let (Some(tb), Some(sb)) = (term.bound.clone(), shift.bound.clone()) {
                for (w, n) in term.weights.iter_mut().zip(negated) {
                    *w = &*w * &tb + n * &sb;
                }
                term.bound = Some(q_one());
            }
            if !self.response_radii.contains_key(&term.key)
                && self.selected.iter().all(|&i| term.weights[i].is_zero())
            {
                self.boxes.remove(at);
            }
        }
    }

    /// Pushes earlier systematic responses and noise through an affine transform with per-row slopes.
    fn rescale(&mut self, slopes: &[Q]) -> Run<()> {
        if slopes.iter().any(|s| !s.is_one()) {
            self.rescaled = true;
        }
        for column in self.response_radii.values_mut() {
            for (x, s) in column.iter_mut().zip(slopes) {
                *x *= s.abs();
            }
        }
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
        if let Noise::Dense(_, sha) = &self.noise
            && slopes.iter().any(|v| !v.is_one())
        {
            let cov = covariance_block(
                &self.noise,
                &(0..slopes.len()).collect::<Vec<_>>(),
                &q_one(),
            )?
            .expect("dense covariance");
            self.noise = Noise::Cov(cov, sha.clone());
        }
        match &mut self.noise {
            Noise::Dense(..) => {}
            Noise::Absent => {}
            Noise::Sigma(sig) => {
                for (s, a) in sig.iter_mut().zip(slopes) {
                    *s = s.scale(&a.abs());
                }
            }
            Noise::Cov(entries, _) => {
                for endpoint in entries.endpoints_mut() {
                    for (row, a) in endpoint.iter_mut().zip(slopes) {
                        for (c, b) in row.iter_mut().zip(slopes) {
                            *c *= a * b;
                        }
                    }
                }
            }
            Noise::Precision(precision, _) => precision.rescale(slopes)?,
            Noise::PublishedInterval(_) => {
                return Err(Halt::Blocked(RefusalReason::IncompatibleConditioning, Some(self.name.clone()),
                    "declare the published interval in the final observable coordinate, after any transform".into()));
            }
            Noise::Null { .. } | Noise::Limit { .. } => {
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

struct Kernel<'a> {
    inputs: identity::Inputs,
    factors: &'a Factors,
    memo: &'a CertificateSession<'a>,
    prog: &'a ElaboratedProgram,
    p: &'a ResolvedProgram,
    cmp: &'a ResolvedCompare,
    evidence: ComparisonEvidence<'a>,
    measures: Measures,
    assumption_hitting_sets: Option<AssumptionHittingSets>,
    bridge_id: Option<String>,
    evaluated_model: Option<&'a ResolvedObservable>,
}

pub(crate) fn rule_domains_hold(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    plan: &Plan<'_>,
    roles: &[String],
) -> bool {
    rule_domains(program, compare, plan, roles).is_ok()
}

fn rule_domains(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    plan: &Plan<'_>,
    roles: &[String],
) -> Run<()> {
    if !rule_validity::needed(plan) {
        return Ok(());
    }
    let certificates = CertificateSession::default();
    let factors = Factors::new();
    let kernel = Kernel::for_plan(program, compare, &certificates, &factors);
    let ctx = kernel.context_over(Some(plan), true)?;
    rule_validity::check_roles(&ctx, compare, plan, roles)
}

impl<'a> Kernel<'a> {
    fn for_plan(
        program: &'a ElaboratedProgram,
        compare: &'a ResolvedCompare,
        memo: &'a CertificateSession<'a>,
        factors: &'a Factors,
    ) -> Self {
        Self {
            inputs: identity::Inputs::default(),
            factors,
            memo,
            prog: program,
            p: &program.resolved,
            cmp: compare,
            evidence: ComparisonEvidence::default(),
            measures: BTreeMap::new(),
            assumption_hitting_sets: None,
            bridge_id: None,
            evaluated_model: None,
        }
    }

    fn forward_observations(
        &mut self,
        ctx: &Ctx<'_>,
        observed: &[&ResolvedObservable],
        model: &Model<'_>,
        memo: &ComparisonMemo<'_>,
    ) -> Run<Vec<ObsRun>> {
        let runs = observed
            .iter()
            .map(|obs| self.forward(ctx, obs, true))
            .collect::<Run<Vec<_>>>()?;
        if let Model::Plan(plan) = model {
            self.gate_coordinate_bindings(&runs, plan)?;
            if let Some(name) = plan.ambiguous_coordinate(self.cmp) {
                return Err(Halt::Blocked(
                    RefusalReason::AxisMismatch,
                    Some(name.to_owned()),
                    format!(
                        "the scalar coordinate `{name}` and the theory parameter `{name}` need separate bindings. Give the coordinate a distinct name"
                    ),
                ));
            }
            memo.record_parameters(self, plan, observed, &runs);
        }
        Ok(runs)
    }

    fn run(
        &mut self,
        planned: &'a Planned<'a>,
        memo: &ComparisonMemo,
        check_conditioning: impl FnOnce(&mut Self, &[&'a ResolvedObservable], &Planned<'_>) -> Run<()>,
    ) -> Run<Outcome> {
        let observed = self
            .cmp
            .observed
            .iter()
            .map(|path| {
                self.p.observables.get(&path.dotted()).ok_or_else(|| {
                    Halt::Failed(format!("`{}` is not an observable", path.display_name()))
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
            self.measures.extend(detail.measures);
            return Err(Halt::Blocked(
                RefusalReason::UnknownDatasetDependence,
                None,
                detail.detail,
            ));
        }
        check_conditioning(self, &observed, planned)?;
        let model = self.resolve_model(&observed, planned)?;
        let mut ctx = self.context(match &model {
            Model::Plan(plan) => Some(plan),
            _ => None,
        })?;
        ctx.graph_integrals = memo.integrals.clone();
        if let Model::Plan(plan) = &model {
            consistency::require_domain_point(&ctx, plan.theory, || {
                ctx.globals().clone().into_iter()
            })?;
        }
        self.gate_axes(&observed, &model)?;
        self.gate_covariate_masks(&observed, Some(&model))?;
        gate_empirical_inputs(self.prog, self.cmp)?;
        ctx.model_coordinates = self.model_coordinates(&observed, &model, |cmp, plan, role| {
            rule_validity::check_model_coordinate(&ctx, cmp, plan, role)?;
            rule_validity::model_coordinate(&ctx, plan, role)
        })?;
        let runs = self.forward_observations(&ctx, &observed, &model, memo)?;
        memo.stop_after_routing(&self.cmp.name)?;
        if let Model::Plan(plan) = &model {
            self.inputs
                .scalar_coordinates(self.p, ctx.globals(), &runs, plan);
        }
        systematics::gate(&runs)?;
        self.gate_forward_models(&observed, &runs, planned)?;
        if let Model::Plan(plan) = &model
            && rule_validity::needed(plan)
        {
            rule_validity::check(&ctx, self.cmp, &runs, plan, |ev, expr| {
                ev.real(expr, &Env::new())
            })?;
        }
        match self.method() {
            "gaussian_ldlt" | "bounded_gaussian" | "consistency_graph" => {
                self.gaussian(&ctx, &runs, &model)
            }
            "gaussian_bound" | "postselected_bound" | "published_null_test" => {
                self.bound(&ctx, &runs, &model)
            }
            "exclusion_contour" => self.exclusion(&ctx, &runs, &model),
            other => failed(format!("`{other}` is not a comparison kernel")),
        }
    }
}
