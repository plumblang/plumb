mod ellipsoid;
mod proposal;
use super::validated::{Blocks, BoxConstraint, BoxFeasibility};
use super::{
    BJet, ComparisonMemo, Ctx, Env, Ev, EvalError, EvalResult, Field, Halt, Kernel, Ldlt,
    MAX_EVAL_NESTING, MPoly, Model, Noise, ObsRun, Planned, Real, Run, V, bounded_limit,
    check_primitive_blocks, congruence, covariance_block, dot, evaluate_with_kernel,
    left_null_basis, power, require_uncertainty, visit_names,
};
use super::{CovSandwich, GuardScan, Matrix};
use crate::domain::{
    AssumptionHittingSets, ConflictKind, EvidenceMethod, Finding, Outcome, RefusalReason,
    UnresolvedReason,
};
use crate::evaluate::ledger::{collect_compare_ledger, default_boxes};
use crate::evaluate::num::{
    Interval, Q, QuadTolerance, UnitScale, ldlt_factor, q_canonical, q_cmp, q_dyadic, q_eq, q_int,
    q_one, q_zero,
};
use crate::evaluate::roles::{Owner, Plan, PlanError, domain_parameters_read};
use crate::syntax::ast::{
    Arg, Arm, BinOp, BindingValue, CmpOp, Def, Expr, ExprKind, Judge, NameUse, Path, Stage, UnOp,
    expression_names,
};
use crate::syntax::ir::{
    DimRatVec, ElaboratedProgram, ResolvedCompare, ResolvedProgram, ResolvedTheory,
};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ops::Range;
use std::rc::Rc;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SearchCap {
    BbNodes,
    ValidatedBoxes,
    ConflictCores,
    MarcoSolves,
    MarcoSeeds,
    MarcoUnexploredSteps,
    MarcoSubsetNodes,
    MarcoBbNodes,
    Sweeps,
    BoxDimensions,
    ExactPairs,
}

impl SearchCap {
    const ALL: [Self; 11] = [
        Self::BbNodes,
        Self::ValidatedBoxes,
        Self::ConflictCores,
        Self::MarcoSolves,
        Self::MarcoSeeds,
        Self::MarcoUnexploredSteps,
        Self::MarcoSubsetNodes,
        Self::MarcoBbNodes,
        Self::Sweeps,
        Self::BoxDimensions,
        Self::ExactPairs,
    ];

    const fn spec(self) -> (&'static str, usize) {
        match self {
            Self::BbNodes => ("max_bb_nodes", 4096),
            Self::ValidatedBoxes => ("max_validated_boxes", 64),
            Self::ConflictCores => ("max_conflict_cores", 20),
            Self::MarcoSolves => ("max_marco_solves", 512),
            Self::MarcoSeeds => ("max_marco_seeds", 128),
            Self::MarcoUnexploredSteps => ("max_marco_unexplored_steps", 4096),
            Self::MarcoSubsetNodes => ("max_marco_subset_nodes", 512),
            Self::MarcoBbNodes => ("max_marco_bb_nodes", 4096),
            Self::Sweeps => ("max_sweeps", 96),
            Self::BoxDimensions => ("max_box_dimensions", super::MAX_BOX_DIMENSIONS),
            Self::ExactPairs => ("max_exact_pairs", 12),
        }
    }

    pub const fn name(self) -> &'static str {
        self.spec().0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("search limit `{}` must be positive", .0.name())]
pub struct InvalidSearchBudget(pub SearchCap);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchBudget {
    limits: [usize; SearchCap::ALL.len()],
}

impl Default for SearchBudget {
    fn default() -> Self {
        Self {
            limits: SearchCap::ALL.map(|cap| cap.spec().1),
        }
    }
}

impl SearchBudget {
    pub fn limit(&self, cap: SearchCap) -> usize {
        self.limits[cap as usize]
    }

    pub fn with_limit(mut self, cap: SearchCap, limit: usize) -> Result<Self, InvalidSearchBudget> {
        self.limits[cap as usize] = limit;
        self.validate()?;
        Ok(self)
    }

    pub fn validate(&self) -> Result<(), InvalidSearchBudget> {
        for cap in SearchCap::ALL {
            if self.limit(cap) == 0 {
                return Err(InvalidSearchBudget(cap));
            }
        }
        Ok(())
    }

    fn record(&self, measures: &mut BTreeMap<String, String>) {
        for cap in SearchCap::ALL {
            let value = self.limit(cap);
            if value != cap.spec().1 {
                measures.insert(format!("search.budget.{}", cap.name()), value.to_string());
            }
        }
    }

    fn exhausted(&self, cap: SearchCap, progress: usize) -> Exhaustion {
        Exhaustion {
            cap,
            limit: self.limit(cap),
            progress,
        }
    }
}

#[derive(Clone, Copy)]
struct Exhaustion {
    cap: SearchCap,
    limit: usize,
    progress: usize,
}

impl Exhaustion {
    fn record(self, measures: &mut BTreeMap<String, String>, prefix: &str) {
        measures.extend([
            (format!("{prefix}.exhausted_cap"), self.cap.name().into()),
            (format!("{prefix}.exhausted_limit"), self.limit.to_string()),
            (
                format!("{prefix}.exhausted_progress"),
                self.progress.to_string(),
            ),
        ]);
    }

    fn detail(self) -> String {
        format!(
            "consistency search reached {} (progress {}, limit {})",
            self.cap.name(),
            self.progress,
            self.limit
        )
    }
}
const MAX_HITTING_SETS: usize = 32;
const MAX_HITTING_SET_STEPS: usize = 4096;

pub fn evaluate_consistency_graph(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
) -> Finding {
    evaluate_consistency_graph_with_budget(program, compare, &SearchBudget::default())
}

pub fn evaluate_consistency_graph_with_budget(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    search: &SearchBudget,
) -> Finding {
    evaluate_graph(
        program,
        compare,
        super::ComparisonEvidence::default(),
        &ComparisonMemo::new(&Default::default()),
        &Default::default(),
        search,
    )
}
pub(super) fn evaluate_with_memo(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    memo: &ComparisonMemo<'_>,
    factors: &super::Factors,
    findings: Option<&BTreeMap<String, Finding>>,
    proved_premises: &[String],
) -> Finding {
    evaluate_graph(
        program,
        compare,
        super::ComparisonEvidence {
            blocks: &[],
            findings,
            proved_premises,
        },
        memo,
        factors,
        &SearchBudget::default(),
    )
}

pub(crate) fn evaluate_joint_blocks(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    blocks: &[&ResolvedCompare],
    findings: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo<'_>,
    factors: &super::Factors,
    proved_premises: &[String],
) -> Finding {
    evaluate_graph(
        program,
        compare,
        super::ComparisonEvidence {
            blocks,
            findings: Some(findings),
            proved_premises,
        },
        memo,
        factors,
        &SearchBudget::default(),
    )
}

pub(crate) fn evaluate_joint_likelihood(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    blocks: &[&ResolvedCompare],
    findings: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo<'_>,
    factors: &super::Factors,
    proved_premises: &[crate::domain::AssumptionId],
) -> Finding {
    evaluate_with_kernel(
        program,
        compare,
        memo.certificates,
        factors,
        super::ComparisonEvidence {
            blocks,
            findings: Some(findings),
            proved_premises,
        },
        |kernel, planned| {
            kernel.run(planned, memo, |kernel, _, _| {
                check_scoped_conditioning(kernel, blocks, findings)
            })
        },
    )
}

fn evaluate_graph(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    evidence: super::ComparisonEvidence<'_>,
    memo: &ComparisonMemo<'_>,
    factors: &super::Factors,
    search: &SearchBudget,
) -> Finding {
    evaluate_with_kernel(
        program,
        compare,
        memo.certificates,
        factors,
        evidence,
        |kernel, planned| {
            search.record(&mut kernel.measures);
            evaluate(kernel, planned, memo, search)
        },
    )
}

pub(crate) fn check_witness_values(
    program: &ElaboratedProgram,
    witness: &BTreeMap<String, Expr>,
) -> Result<(), Box<crate::syntax::diag::Diagnostic>> {
    use crate::syntax::diag::{Code, Diagnostic};
    if witness.is_empty() {
        return Ok(());
    }
    let context = Ctx::new(program);
    let unit = UnitScale::one();
    let evaluator = Ev::root(&context, None, &unit);
    for (name, expr) in witness {
        evaluator.real(expr, &Env::new()).map_err(|error| {
            Box::new(Diagnostic::syntax_error(
                Code::UnexpectedToken,
                expr.span,
                format!("witness `{name}` must be a constant real quantity: {error}"),
                "supply a number or quantity expression for this parameter",
            ))
        })?;
    }
    Ok(())
}

pub(crate) fn free_parameters<'a>(
    program: &ElaboratedProgram,
    theory: &'a ResolvedTheory,
) -> BTreeSet<&'a str> {
    let ctx = Ctx::new(program);
    let one = UnitScale::one();
    let ev = Ev::root(&ctx, None, &one);
    theory
        .params
        .iter()
        .filter(|p| {
            !p.bounds.as_ref().is_some_and(|(lo, hi)| {
                matches!((ev.real(lo, &Env::new()), ev.real(hi, &Env::new())),
                     (Ok(a), Ok(b)) if a.sub(&b).iv().is_zero())
            })
        })
        .map(|p| p.name.text.as_str())
        .collect()
}

pub(crate) fn theory_parameter_ranges(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
) -> BTreeMap<String, Interval> {
    let context = Ctx::new(program);
    let unit = UnitScale::one();
    let evaluator = Ev::root(&context, None, &unit);
    let env = Env::new();
    theory
        .params
        .iter()
        .filter_map(|param| {
            let (lo, hi) = param.bounds.as_ref()?;
            let lo = evaluator.real(lo, &env).ok()?.iv().lo;
            let hi = evaluator.real(hi, &env).ok()?.iv().hi;
            (lo <= hi).then(|| (param.name.text.clone(), Interval::new(lo, hi)))
        })
        .collect()
}

pub(crate) fn check_fixed_point_bounds(
    program: &ElaboratedProgram,
    theory_name: &str,
    witness: &BTreeMap<String, Expr>,
) -> Result<(), Box<crate::syntax::diag::Diagnostic>> {
    use crate::syntax::diag::{Code, Diagnostic};
    let Some(theory) = program.resolved.theories.get(theory_name) else {
        return Ok(());
    };
    let context = Ctx::new(program);
    let unit = UnitScale::one();
    let evaluator = Ev::root(&context, None, &unit);
    for param in &theory.params {
        let Some((lo, hi)) = &param.bounds else {
            continue;
        };
        let name = &param.name.text;
        let Some(expr) = witness.get(name) else {
            continue;
        };
        let eval = |e: &Expr, label: &str| {
            evaluator.real(e, &Env::new()).map_err(|error| {
                Box::new(Diagnostic::syntax_error(
                    Code::UnexpectedToken,
                    e.span,
                    format!("{label} for `{name}` must be a constant real quantity: {error}"),
                    "supply a constant real number or quantity expression",
                ))
            })
        };
        let (lo_val, hi_val) = (eval(lo, "lower bound")?, eval(hi, "upper bound")?);
        let (a, b, pc) = match (lo_val.parts(), hi_val.parts()) {
            (Some((a, p)), Some((b, r))) if p == r || a.is_zero() || b.is_zero() => {
                let p = if a.is_zero() { r } else { p };
                (Interval::point(a.clone()), Interval::point(b.clone()), p)
            }
            _ => (lo_val.iv(), hi_val.iv(), 0),
        };
        if a.hi > b.lo {
            return Err(Box::new(Diagnostic::syntax_error(
                Code::UnexpectedToken,
                param.name.span,
                format!("cannot certify ordered bounds for `{name}`"),
                "ensure the declared lower bound does not exceed the upper bound",
            )));
        }
        let inner = Interval::new(a.hi, b.lo);
        let coordinate = UnitScale {
            exact: q_one(),
            pc_pow: pc,
        };
        let value = eval(expr, "fixed-point parameter")?;
        let inside = value
            .unscale_unit(&coordinate)
            .map(|v| v.iv())
            .is_some_and(|v| inner.lo <= v.lo && v.hi <= inner.hi);
        if !inside {
            return Err(Box::new(Diagnostic::syntax_error(
                Code::UnexpectedToken,
                expr.span,
                format!(
                    "fixed-point parameter `{name}` must give a certified point in its declared box"
                ),
                "supply a value inside the theory's declared [lo, hi] bounds",
            )));
        }
    }
    Ok(())
}

fn blocked(reason: RefusalReason, detail: impl Into<String>) -> Halt {
    Halt::Blocked(reason, None, detail.into())
}

fn incompatible(detail: impl Into<String>) -> Halt {
    blocked(RefusalReason::IncompatibleConditioning, detail)
}

pub(super) fn scan_accept_guards(
    ctx: &Ctx<'_>,
    compare: &ResolvedCompare,
    accepts: &[&Expr],
) -> Run<()> {
    let mut scan = Ctx::new(ctx.program);
    scan.globals.clone_from(&ctx.globals);
    scan.guard_scan = true;
    let one = UnitScale::one();
    let globals = ctx
        .globals
        .iter()
        .map(|(name, value)| (name.clone(), V::new(value.clone())))
        .collect();
    let eval = GraphEval::new(Ev::root(&scan, None, &one), None, &globals);
    let env = Env::<V>::new().with_unavailable_statistics(compare);
    let mut errors = GuardScan::new(true);
    for accept in accepts {
        errors.visit(super::guard_truth(accept, false, true, &|expr| {
            eval.eval(expr, &env)
        }))?;
    }
    match errors.finish(Ok(())) {
        Err(error @ EvalError::DefGuard(_)) => Err(error.into()),
        _ => Ok(()),
    }
}

fn certify_def_domains(
    program: &ElaboratedProgram,
    params: &Parameters,
    rows: &[Prediction<'_>],
) -> Run<()> {
    let scan = |values: &[Interval]| {
        let mut cx = Ctx::new(program).with_rows(rows.len());
        cx.guard_scan = true;
        let globals = params
            .values(values)
            .map(|(name, value)| (name, V::new(value)))
            .collect();
        let mut errors = GuardScan::new(true);
        for row in rows {
            errors.visit(row.evaluate::<V>(&cx, &globals))?;
        }
        match errors.finish(Ok(())) {
            Err(error @ EvalError::DefGuard(_)) => Err(error),
            _ => Ok(()),
        }
    };
    if let Some(witness) = &params.witness {
        scan(witness)?;
    }
    let mut pending = VecDeque::from([params.outer.clone()]);
    let mut inconclusive = None;
    let mut splits = 0;
    while let Some(panel) = pending.pop_front() {
        match scan(&panel) {
            Ok(()) => {}
            Err(EvalError::DefGuard(failure)) if !failure.violated => {
                // Start refining when arithmetic failed to produce an enclosure.
                // A narrower enclosure can still be too loose to decide the predicate.
                if (failure.retry || splits > 0)
                    && splits < SearchCap::ValidatedBoxes.spec().1
                    && let Some(children) = split_box(&panel, &params.outer)
                {
                    pending.extend(children);
                    splits += 1;
                } else {
                    inconclusive.get_or_insert(failure);
                }
            }
            Err(EvalError::DefGuard(failure)) if splits > 0 => {
                return Err(Halt::Unresolved(format!(
                    "{} in a subbox of the outer domain",
                    failure.detail
                )));
            }
            Err(error) => return Err(error.into()),
        }
    }
    match inconclusive {
        Some(failure) => Err(Halt::DefGuard(failure)),
        None => Ok(()),
    }
}

#[derive(Clone)]
struct Cutoff {
    value: Interval,
    strict: bool,
}

#[derive(Default, Clone)]
struct Budget(Vec<Cutoff>);

#[derive(Default)]
struct Budgets(BTreeMap<Option<Vec<usize>>, Budget>);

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
}

impl Budgets {
    fn read(kernel: &Kernel<'_>, ev: &Ev<'_>, blocks: &[&ResolvedCompare]) -> Run<Self> {
        let mut budgets = Self::default();
        let mut calibrated = false;
        for block in Self::blocks(kernel.cmp, blocks) {
            calibrated |= block.scope_alpha.is_some();
            budgets.add(kernel, ev, block, !blocks.is_empty())?;
        }
        if budgets.0.is_empty() && !calibrated {
            return Err(incompatible(
                "consistency_graph needs a fixed absolute chi2 upper budget",
            ));
        }
        Ok(budgets)
    }

    fn blocks<'a>(
        compare: &'a ResolvedCompare,
        blocks: &'a [&'a ResolvedCompare],
    ) -> impl Iterator<Item = &'a ResolvedCompare> {
        blocks
            .is_empty()
            .then_some(compare)
            .into_iter()
            .chain(blocks.iter().copied())
    }

    fn add_calibrated(
        &mut self,
        kernel: &mut Kernel<'_>,
        blocks: &[&ResolvedCompare],
        runs: &[ObsRun],
    ) -> Run<()> {
        for block in Self::blocks(kernel.cmp, blocks) {
            let Some(alpha) = &block.scope_alpha else {
                continue;
            };
            let group = if blocks.is_empty() {
                None
            } else {
                Some(block_indices(kernel, block)?)
            };
            let dof = group.as_ref().map_or_else(
                || runs.iter().map(|r| r.selected.len()).sum(),
                |group| group.iter().map(|&i| runs[i].selected.len()).sum(),
            );
            let prefix = if blocks.is_empty() {
                "chi2".into()
            } else {
                format!("{}.chi2", block.name)
            };
            let value = super::chi_square::read_cutoff(&mut kernel.measures, &prefix, alpha, dof)?;
            self.0.entry(group).or_default().0.push(Cutoff {
                value,
                strict: false,
            });
        }
        Ok(())
    }

    fn add(
        &mut self,
        kernel: &Kernel<'_>,
        ev: &Ev<'_>,
        block: &ResolvedCompare,
        scoped: bool,
    ) -> Run<()> {
        let block_group = scoped.then(|| block_indices(kernel, block)).transpose()?;
        let statistics = block.accept_statistic_names();
        let env = Env::new().with_unavailable_statistics(block);
        for accept in block.judges.iter().filter_map(|j| match &j.node {
            Judge::Accept(e) => Some(e),
            _ => None,
        }) {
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
            let ExprKind::Name(path) = &first.kind else {
                return Err(incompatible("expected chi2 or <observed>.chi2"));
            };
            let name = path.dotted();
            let group = if name == "chi2" {
                block_group.clone()
            } else {
                let obs = name
                    .strip_suffix(".chi2")
                    .ok_or_else(|| incompatible("expected chi2 or <observed>.chi2"))?;
                let path = block
                    .observed
                    .iter()
                    .find(|p| p.dotted() == obs)
                    .ok_or_else(|| {
                        incompatible(format!("block `{obs}` is absent from this comparison"))
                    })?;
                Some(vec![observation_index(kernel, path)?])
            };
            if has_dimensional_literal(rhs) {
                return Err(incompatible("the chi2 budget must be dimensionless"));
            }
            let mut statistic = None;
            expression_names(rhs, &mut Vec::new(), false, &mut |path, use_kind| {
                let name = path.dotted();
                if !path.declaration
                    && !matches!(
                        use_kind,
                        NameUse::Call | NameUse::FoldSource | NameUse::FoldShape
                    )
                    && statistics.contains(&name)
                {
                    statistic.get_or_insert(name);
                }
            });
            if let Some(name) = statistic {
                return Err(incompatible(format!(
                    "the chi2 budget must be fixed and cannot read statistic `{name}`"
                )));
            }
            let value = ev
                .real(rhs, &env)
                .map_err(|err| {
                    err.halt_with(|detail| {
                        incompatible(format!("chi2 budget is not a constant real: {detail}"))
                    })
                })?
                .iv();
            if value.lo.is_negative() {
                return Err(incompatible("the chi2 budget must be nonnegative"));
            }
            if group.is_none() && *op == CmpOp::Lt && value.lo.is_zero() {
                return Err(incompatible(
                    "a strict joint chi2 budget must be certified positive",
                ));
            }
            self.0.entry(group).or_default().0.push(Cutoff {
                value,
                strict: *op == CmpOp::Lt,
            });
        }
        Ok(())
    }
}

fn observation_index(kernel: &Kernel<'_>, path: &Path) -> Run<usize> {
    let name = path.dotted();
    let id = symbol(kernel.p, &name);
    kernel
        .cmp
        .observed
        .iter()
        .position(|q| symbol(kernel.p, &q.dotted()) == id)
        .ok_or_else(|| {
            incompatible(format!(
                "observation `{name}` is absent from this comparison"
            ))
        })
}

fn block_indices(kernel: &Kernel<'_>, block: &ResolvedCompare) -> Run<Vec<usize>> {
    let mut group = block
        .observed
        .iter()
        .map(|path| observation_index(kernel, path))
        .collect::<Run<Vec<_>>>()?;
    group.sort_unstable();
    Ok(group)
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
            ExprKind::Deriv { body, .. } => stack.push(body),
            ExprKind::If { guard, yes, no } => stack.extend([&**guard, &**yes, &**no]),
            ExprKind::Let {
                value: over, body, ..
            }
            | ExprKind::Fold { over, body, .. } => stack.extend([&**over, &**body]),
            ExprKind::Index { base, .. } => stack.push(base),
            ExprKind::Array(items) => stack.extend(items),
            ExprKind::Subscript { base, index } => stack.extend([&**base, &**index]),
            ExprKind::RowIndex { table, index } => stack.extend([&**table, &**index]),
            ExprKind::Lookup {
                table,
                predicate,
                body,
                ..
            } => {
                stack.extend([&**table, &**predicate, &**body]);
            }

            ExprKind::Number(_) | ExprKind::Str(_) | ExprKind::Name(_) | ExprKind::Error => {}
        }
    }
    false
}

/// Free parameters live in the coordinates of their parsec power `pc`: a box `[60, 80] km/s/Mpc` is the
/// exact box `[3/50, 2/25]` of coefficients of `pc^-1` (SI otherwise).
#[derive(Clone)]
struct Parameters {
    units: BTreeMap<String, (String, UnitScale)>,
    fixed: BTreeMap<String, Real>,
    names: Vec<String>,
    pc: Vec<i32>,
    outer: Vec<Interval>,
    inner: Vec<Interval>,
    witness: Option<Vec<Interval>>,
}

impl Parameters {
    fn values<'a>(&'a self, domain: &'a [Interval]) -> impl Iterator<Item = (String, Real)> + 'a {
        self.fixed.clone().into_iter().chain(
            self.names.iter().cloned().zip(
                domain.iter().zip(&self.pc).map(|(iv, &pc)| {
                    Real::from_interval(iv.clone()).mul(&Real::tracked(q_one(), pc))
                }),
            ),
        )
    }

    fn domain_truth(
        &self,
        ctx: &Ctx<'_>,
        theory: Option<&ResolvedTheory>,
        domain: &[Interval],
    ) -> Option<bool> {
        theory_truth(ctx, theory, || self.values(domain))
    }

    /// Keep a closed enclosure of the domain, including the endpoints of strict bounds.
    fn domain_enclosure(
        &self,
        ctx: &Ctx<'_>,
        theory: Option<&ResolvedTheory>,
    ) -> Run<Vec<Interval>> {
        let mut domain = self.outer.clone();
        let Some(theory) = theory.filter(|t| !t.constraints.is_empty()) else {
            return Ok(domain);
        };
        let globals = self
            .fixed
            .iter()
            .map(|(k, v)| (k.clone(), V::new(v.clone())))
            .collect();
        let unit = UnitScale::one();
        let ev = Ev {
            theory: Some(theory),
            ..Ev::root(ctx, None, &unit)
        };
        let graph = GraphEval::new(ev, Some(theory), &globals);
        let env = Env::new();
        for constraint in &theory.constraints {
            let mut pending = vec![&constraint.predicate];
            while let Some(predicate) = pending.pop() {
                match &predicate.kind {
                    ExprKind::Binary {
                        op: BinOp::And,
                        lhs,
                        rhs,
                    } => pending.extend([lhs.as_ref(), rhs.as_ref()]),
                    ExprKind::Chain { first, links } => {
                        let mut left = first.as_ref();
                        for (op, right) in links {
                            use CmpOp::*;
                            let reverse = match op {
                                Ge => Le,
                                Gt => Lt,
                                Le => Ge,
                                Lt => Gt,
                                Eq => Eq,
                                Ne => Ne,
                            };
                            self.enclose_bound(&mut domain, left, right, *op, &graph, &env);
                            self.enclose_bound(&mut domain, right, left, reverse, &graph, &env);
                            left = right;
                        }
                    }
                    _ => {}
                }
            }
        }
        if domain.iter().any(|iv| iv.lo > iv.hi) {
            return Err(domain_violation(
                Some(theory),
                "the feasible domain is empty",
            ));
        }
        Ok(domain)
    }

    fn enclose_bound(
        &self,
        domain: &mut [Interval],
        parameter: &Expr,
        limit: &Expr,
        op: CmpOp,
        graph: &GraphEval<'_, V>,
        env: &Env<V>,
    ) {
        let ExprKind::Name(path) = &parameter.kind else {
            return;
        };
        let [name] = path.segments.as_slice() else {
            return;
        };
        if op == CmpOp::Ne
            || !graph.ev.theory.is_some_and(|theory| {
                theory
                    .params
                    .iter()
                    .any(|param| param.name.text == name.text)
            })
        {
            return;
        }
        let Some(index) = self.names.iter().position(|n| n == &name.text) else {
            return;
        };
        let scale = UnitScale {
            exact: q_one(),
            pc_pow: self.pc[index],
        };
        let Some(bound) = graph
            .eval(limit, env)
            .and_then(V::into_real)
            .ok()
            .and_then(|x| x.unscale_unit(&scale))
        else {
            return;
        };
        let iv = &mut domain[index];
        if matches!(op, CmpOp::Ge | CmpOp::Gt | CmpOp::Eq) {
            iv.lo = iv.lo.clone().max(bound.lo());
        }
        if matches!(op, CmpOp::Le | CmpOp::Lt | CmpOp::Eq) {
            iv.hi = iv.hi.clone().min(bound.hi());
        }
    }

    fn check_validity_domain(
        &self,
        ctx: &Ctx<'_>,
        theory: Option<&ResolvedTheory>,
        outer: &[Interval],
        search: &SearchBudget,
        validity: &str,
        mut check: impl FnMut(&[Interval]) -> Run<()>,
    ) -> Run<()> {
        if !restricted(theory) {
            return check(outer);
        }
        if let Some(point) = &self.witness {
            check(point)?;
        }
        let mut pending = VecDeque::from([outer.to_vec()]);
        let mut indeterminate = false;
        for _ in 0..search.limit(SearchCap::BbNodes) {
            let Some(at) = pending.pop_front() else { break };
            let truth = self.domain_truth(ctx, theory, &at);
            if truth == Some(false) {
                continue;
            }
            match check(&at) {
                Ok(()) => continue,
                Err(Halt::Blocked(RefusalReason::DomainViolation, ..) | Halt::Unresolved(_)) => {
                    if let Some(inner) = self.inner_box(&at) {
                        // A pole can lie on a closed boundary that midpoint sampling never reaches.
                        for sample in [
                            midpoint,
                            |iv: &Interval| iv.lo.clone(),
                            |iv: &Interval| iv.hi.clone(),
                        ] {
                            let point: Vec<_> =
                                inner.iter().map(|iv| Interval::point(sample(iv))).collect();
                            if self.domain_truth(ctx, theory, &point) == Some(true) {
                                match check(&point) {
                                    Ok(()) | Err(Halt::Unresolved(_)) => (),
                                    Err(err) => return Err(err),
                                }
                            }
                        }
                    }
                    if let Some(children) = split_box(&at, &self.outer) {
                        pending.extend(children);
                    } else {
                        indeterminate = true;
                    }
                }
                Err(err) => return Err(err),
            }
        }
        if pending.is_empty() && !indeterminate {
            Ok(())
        } else {
            Err(Halt::Unresolved(format!(
                "cannot certify {validity} over the feasible theory domain within the search limits"
            )))
        }
    }

    fn inner_box(&self, at: &[Interval]) -> Option<Vec<Interval>> {
        at.iter()
            .zip(&self.inner)
            .map(|(at, inner)| {
                let lo = at.lo.clone().max(inner.lo.clone());
                let hi = at.hi.clone().min(inner.hi.clone());
                (lo <= hi).then(|| Interval::new(lo, hi))
            })
            .collect()
    }

    /// Certify that the domain contains a point before reporting an empirical exclusion.
    fn certify_nonempty(
        &self,
        ctx: &Ctx<'_>,
        theory: Option<&ResolvedTheory>,
        search: &SearchBudget,
    ) -> Run<()> {
        if !restricted(theory)
            || self
                .witness
                .as_ref()
                .is_some_and(|point| self.domain_truth(ctx, theory, point) == Some(true))
        {
            return Ok(());
        }
        let mut pending = VecDeque::from([self.domain_enclosure(ctx, theory)?]);
        let mut indeterminate = false;
        for _ in 0..search.limit(SearchCap::BbNodes) {
            let Some(at) = pending.pop_front() else { break };
            if self.domain_truth(ctx, theory, &at) == Some(false) {
                continue;
            }
            if self.inner_box(&at).is_some_and(|inner| {
                [
                    midpoint,
                    |iv: &Interval| iv.lo.clone(),
                    |iv: &Interval| iv.hi.clone(),
                ]
                .into_iter()
                .any(|sample| {
                    let point: Vec<_> =
                        inner.iter().map(|iv| Interval::point(sample(iv))).collect();
                    self.domain_truth(ctx, theory, &point) == Some(true)
                })
            }) {
                return Ok(());
            }
            if let Some(children) = split_box(&at, &self.outer) {
                pending.extend(children);
            } else {
                indeterminate = true;
            }
        }
        if pending.is_empty() && !indeterminate {
            Err(domain_violation(theory, "the feasible domain is empty"))
        } else {
            Err(Halt::Unresolved("cannot certify a point satisfying the theory's `where` clauses within the search limits".into()))
        }
    }

    /// Reads `at` bindings and default boxes for unbound parameters used by the plan or domain.
    fn read(compare: &ResolvedCompare, ev: &Ev<'_>, plan: &Plan<'_>) -> Run<Self> {
        let defaults = default_boxes(&ev.cx.program.resolved, compare, plan);
        let declared = compare
            .judges
            .iter()
            .filter_map(|judge| match &judge.node {
                Judge::At(bindings) => Some(bindings),
                _ => None,
            })
            .flatten()
            .map(|binding| (binding.name.text.as_str(), binding.value.clone()));
        let declared: Vec<_> = declared.collect();
        if let Some(theory) = plan.theory
            && let Some((name, _)) = declared.iter().find(|(name, _)| {
                theory.defs.contains_key(*name)
                    && !theory.params.iter().any(|p| p.name.text == *name)
                    && ev
                        .cx
                        .program
                        .resolved
                        .theory_chain(theory)
                        .iter()
                        .any(|t| t.params.iter().any(|p| p.name.text == *name))
            })
        {
            return Err(incompatible(format!(
                "`at {name}` binds no parameter: `{}` replaces `{name}` with a definition",
                theory.name
            )));
        }
        let inherited = defaults.iter().map(|(name, lo, hi)| {
            let value = BindingValue::Interval {
                lo: (*lo).clone(),
                hi: (*hi).clone(),
            };
            (*name, value)
        });
        let mut params =
            Self::read_bindings(ev, plan.theory, declared.into_iter().chain(inherited))?;
        let mut proposed = BTreeMap::new();
        for judge in &compare.judges {
            if let Judge::Witness(bindings) = &judge.node {
                for binding in bindings {
                    let name = &binding.name.text;
                    let invalid = |why: &str| {
                        blocked(
                            RefusalReason::DomainViolation,
                            format!("witness `{name}` {why}"),
                        )
                    };
                    let BindingValue::Exact(e) = &binding.value else {
                        return Err(invalid("must be a point"));
                    };
                    let value = ev
                        .real(e, &Env::new())
                        .map_err(|err| Halt::evaluation(err, |detail| invalid(&detail)))?;
                    if !(params.fixed.contains_key(name) || params.names.contains(name))
                        || proposed.insert(name.clone(), value.clone()).is_some()
                    {
                        return Err(invalid("has no unique at binding"));
                    }
                    if let Some(fixed) = params.fixed.get(name)
                        && value.sub(fixed).iv() != Interval::from_int(0)
                    {
                        return Err(invalid("disagrees with the fixed at binding"));
                    }
                }
            }
        }
        if compare
            .judges
            .iter()
            .any(|j| matches!(j.node, Judge::Witness(_)))
        {
            let mut point = Vec::new();
            for ((name, &pc_pow), domain) in params.names.iter().zip(&params.pc).zip(&params.inner)
            {
                let coordinate = UnitScale {
                    exact: q_one(),
                    pc_pow,
                };
                let value = proposed.get(name)
                    .and_then(|v| v.unscale_unit(&coordinate))
                    .map(|v| v.iv())
                    .filter(|v| domain.lo <= v.lo && v.hi <= domain.hi)
                    .ok_or_else(|| blocked(RefusalReason::DomainViolation,
                        format!("witness must give a certified point in the declared box for `{name}`")))?;
                point.push(value);
            }
            params.witness = Some(point);
        }
        if let Some(point) = &params.witness {
            require_domain_point(ev.cx, plan.theory, || params.values(point))?;
        }
        let truth = params.domain_truth(ev.cx, plan.theory, &params.outer);
        if truth == Some(false) {
            return Err(domain_violation(
                plan.theory,
                "the feasible domain is empty under the supplied bindings",
            ));
        }
        if params.outer.is_empty() && truth != Some(true) {
            return Err(domain_violation(
                plan.theory,
                "cannot certify the fixed point satisfies its domain",
            ));
        }
        Ok(params)
    }

    fn read_bindings<'a>(
        ev: &Ev<'_>,
        theory: Option<&ResolvedTheory>,
        bindings: impl IntoIterator<Item = (&'a str, BindingValue)>,
    ) -> Run<Self> {
        let mut params = Self {
            units: theory
                .into_iter()
                .flat_map(|t| &t.params)
                .filter_map(|p| {
                    let scale = match &p.ty {
                        crate::syntax::ast::Type::Unit(unit) => super::unit_scale(unit)?,
                        crate::syntax::ast::Type::Named { name, .. }
                            if name.text == "Dimensionless" =>
                        {
                            UnitScale::one()
                        }
                        _ => return None,
                    };
                    Some((
                        p.name.text.clone(),
                        (crate::syntax::parser::type_text(&p.ty), scale),
                    ))
                })
                .collect(),
            fixed: BTreeMap::new(),
            names: Vec::new(),
            pc: Vec::new(),
            outer: Vec::new(),
            inner: Vec::new(),
            witness: None,
        };
        let mut seen = BTreeSet::new();
        for (name, bound) in bindings {
            let name = &name.to_string();
            if !seen.insert(name.clone()) {
                return Err(incompatible(format!("parameter `{name}` is bound twice")));
            }
            let value = |e| {
                ev.real(e, &Env::new()).map_err(|err| {
                    Halt::evaluation(err, |detail| {
                        incompatible(format!("parameter `{name}`: {detail}"))
                    })
                })
            };
            match &bound {
                BindingValue::Exact(e) => {
                    params.fixed.insert(name.clone(), value(e)?);
                }
                BindingValue::Interval { lo, hi } => {
                    let (lo, hi) = (value(lo)?, value(hi)?);
                    let (a, b, pc) = match (lo.parts(), hi.parts()) {
                        (Some((a, p)), Some((b, r))) if p == r || a.is_zero() || b.is_zero() => {
                            let p = if a.is_zero() { r } else { p };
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
        if let Some(theory) = theory
            && let Some(name) = domain_parameters_read(&ev.cx.program.resolved, theory)
                .into_iter()
                .find(|name| !seen.contains(*name))
        {
            return Err(domain_violation(
                Some(theory),
                format!("parameter `{name}` needs an `at` binding or a declared box"),
            ));
        }
        Ok(params)
    }
}

pub(crate) fn lean_domain_witnessed(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
) -> Result<bool, (RefusalReason, String)> {
    let ctx = Ctx::new(program);
    let unit = UnitScale::one();
    let ev = Ev::root(&ctx, None, &unit);
    let reads = domain_parameters_read(&ctx.program.resolved, theory);
    let bindings = theory
        .params
        .iter()
        .filter(|param| reads.contains(param.name.text.as_str()))
        .map(|param| {
            let (lo, hi) = param.bounds.as_ref()?;
            Some((
                param.name.text.as_str(),
                BindingValue::Interval {
                    lo: lo.clone(),
                    hi: hi.clone(),
                },
            ))
        });
    let Some(bindings) = bindings.collect::<Option<Vec<_>>>() else {
        return Ok(false);
    };
    let Ok(params) = Parameters::read_bindings(&ev, Some(theory), bindings) else {
        return Ok(false);
    };
    match params.certify_nonempty(&ctx, Some(theory), &SearchBudget::default()) {
        Ok(()) => Ok(true),
        Err(Halt::Blocked(RefusalReason::DomainViolation, _, detail)) => {
            Err((RefusalReason::DomainViolation, detail))
        }
        Err(_) => Ok(false),
    }
}

fn restricted(theory: Option<&ResolvedTheory>) -> bool {
    theory.is_some_and(|t| !t.constraints.is_empty())
}

fn domain_violation(theory: Option<&ResolvedTheory>, detail: impl std::fmt::Display) -> Halt {
    Halt::Blocked(
        RefusalReason::DomainViolation,
        theory.map(|t| t.name.clone()),
        format!("theory `where` clauses: {detail}"),
    )
}

fn theory_truth<I: Iterator<Item = (String, Real)>>(
    ctx: &Ctx<'_>,
    theory: Option<&ResolvedTheory>,
    values: impl FnOnce() -> I,
) -> Option<bool> {
    let Some(theory) = theory.filter(|t| !t.constraints.is_empty()) else {
        return Some(true);
    };
    let globals = values()
        .map(|(name, value)| (name, V::new(value)))
        .collect();
    let unit = UnitScale::one();
    let ev = Ev {
        theory: Some(theory),
        ..Ev::root(ctx, None, &unit)
    };
    let graph = GraphEval::new(ev, ev.theory, &globals);
    let env = Env::new();
    let mut truth = Some(true);
    for constraint in &theory.constraints {
        match super::eval::guard_truth(&constraint.predicate, true, false, &|e| graph.eval(e, &env))
            .ok()
            .flatten()
        {
            Some(false) => return Some(false),
            None => truth = None,
            Some(true) => {}
        }
    }
    truth
}

pub(super) fn require_domain_point<I: Iterator<Item = (String, Real)>>(
    ctx: &Ctx<'_>,
    theory: Option<&ResolvedTheory>,
    values: impl FnOnce() -> I,
) -> Run<()> {
    let Some(theory) = theory.filter(|t| !t.constraints.is_empty()) else {
        return Ok(());
    };
    let values: BTreeMap<_, _> = values().collect();
    if let Some(name) = domain_parameters_read(&ctx.program.resolved, theory)
        .into_iter()
        .find(|name| !values.contains_key(*name))
    {
        return Err(domain_violation(
            Some(theory),
            format!("parameter `{name}` needs an exact `at {name} = ...` binding"),
        ));
    }
    match theory_truth(ctx, Some(theory), || values.into_iter()) {
        Some(true) => Ok(()),
        Some(false) => Err(domain_violation(
            Some(theory),
            "the point is outside the feasible domain",
        )),
        None => Err(domain_violation(
            Some(theory),
            "cannot certify the point satisfies its domain",
        )),
    }
}

type SymbolId = (String, String);

fn symbol(p: &ResolvedProgram, name: &str) -> SymbolId {
    p.symbol_origins
        .get(name)
        .cloned()
        .unwrap_or_else(|| (String::new(), name.to_owned()))
}

fn resolve_plan<'a>(compare: &ResolvedCompare, planned: &'a Planned<'a>) -> Run<&'a Plan<'a>> {
    let missing = |detail| blocked(RefusalReason::MissingBridge, detail);
    let ExprKind::Name(path) = &compare.model.kind else {
        return Err(missing(
            "consistency_graph requires a theory or a prediction".to_owned(),
        ));
    };
    match planned {
        Some(Ok(plan)) => Ok(plan),
        Some(Err(PlanError::Missing(detail))) => Err(missing(detail.clone())),
        Some(Err(PlanError::Ambiguous { detail, .. })) => {
            Err(blocked(RefusalReason::AmbiguousBridge, detail.clone()))
        }
        None => Err(missing(format!(
            "`{}` is not a theory or prediction",
            path.dotted()
        ))),
    }
}

struct Prediction<'a> {
    run: &'a ObsRun,
    row: usize,
    plan: &'a Plan<'a>,
    owner: Owner<'a>,
    arm: &'a Arm,
}

impl<'a> Prediction<'a> {
    fn for_row(run: &'a ObsRun, row: usize, plan: &'a Plan<'a>) -> Run<Self> {
        let role = run.rows[row].role.as_deref().unwrap_or("?");
        let producer = plan.producer(role).ok_or_else(|| {
            blocked(
                RefusalReason::MissingBridge,
                format!("no arm produces role `{role}` for `{}`", run.name),
            )
        })?;
        Ok(Self {
            run,
            row,
            plan,
            owner: producer.owner,
            arm: producer.arm,
        })
    }

    fn evaluate<T: Field>(&self, ctx: &Ctx<'_>, globals: &Env<T>) -> EvalResult<T> {
        let row = &self.run.rows[self.row];
        let mut binders = Env::new();
        let mut errors = GuardScan::new(ctx.guard_scan);
        let coordinates = row.coordinate_binders(self.arm)?;
        for (index, b) in self.arm.binders.iter().enumerate() {
            let value = match coordinates.get(index).copied().flatten() {
                Some(c) => T::lift(&c.value_si),
                None => globals.get(&b.text).cloned(),
            };
            errors.bind(
                &mut binders,
                b.text.clone(),
                value.ok_or_else(|| format!("arm binder `{}` has no value", b.text).into()),
            )?;
        }
        let root = Ev {
            plan: Some(self.plan),
            ..Ev::root(ctx, Some(row), self.run.row_unit(self.row))
        };
        let ev = Ev {
            owner: Some(self.owner),
            theory: root.arm_theory(self.owner),
            ..root
        };
        let result = GraphEval::new(ev, self.plan.theory.or(ev.theory), globals)
            .eval(&self.arm.body, &binders)
            .and_then(|value| {
                let scale =
                    T::lift(&Real::unit(self.run.row_unit(self.row))).ok_or("inexact row scale")?;
                value
                    .div(&scale)
                    .ok_or_else(|| "cannot scale prediction".into())
            });
        errors.finish(result)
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

#[derive(Default)]
struct FactorCache(VecDeque<(Vec<Vec<Q>>, Rc<Ldlt>)>);

impl FactorCache {
    fn get(&mut self, matrix: &[Vec<Q>]) -> Option<Rc<Ldlt>> {
        if let Some((_, factor)) = self.0.iter().find(|(m, _)| m == matrix) {
            return Some(Rc::clone(factor));
        }
        let (l, d) = ldlt_factor(matrix)?;
        let factor = Rc::new(Ldlt { l, d });
        if self.0.len() == 8 {
            self.0.pop_front();
        }
        self.0.push_back((matrix.to_vec(), Rc::clone(&factor)));
        Some(factor)
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum IntegralValue {
    Exact(Q, i32),
    Enclosed(Q, Q),
    Array(Vec<Self>),
}

impl From<&Real> for IntegralValue {
    fn from(value: &Real) -> Self {
        match value {
            Real::Exact(q) => Self::Exact(q.clone(), 0),
            Real::Parsec(q, p) => Self::Exact(q.clone(), *p),
            Real::Approx(iv) => Self::Enclosed(iv.lo.clone(), iv.hi.clone()),
        }
    }
}

impl From<&V> for IntegralValue {
    fn from(value: &V) -> Self {
        match value.items() {
            Some(items) => Self::Array(items.iter().map(Self::from).collect()),
            None => Self::from(value.scalar().expect("scalar value")),
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct IntegralInput {
    evaluator: IntegralEvaluator,
    integrand: String,
    variable: String,
    theory: Option<String>,
    roles: BTreeSet<(
        crate::syntax::span::Span,
        crate::syntax::span::Span,
        Option<String>,
    )>,
    lo: IntegralValue,
    hi: IntegralValue,
    tolerance: QuadTolerance,
    bindings: Vec<(String, IntegralValue)>,
    parameters: Vec<(String, IntegralValue)>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum IntegralEvaluator {
    Graph,
    Comparison,
}

impl IntegralInput {
    pub(super) fn new(
        evaluator: IntegralEvaluator,
        ev: Ev<'_>,
        (var, body): (&str, &Expr),
        (a, b): (&Real, &Real),
        (globals, locals): (&Env<V>, &Env<V>),
        tolerance: &QuadTolerance,
    ) -> Option<Self> {
        let (dependencies, cacheable) = evaluation_dependencies(ev, body, vec![var], locals, false);
        if !cacheable {
            return None;
        }
        let values = |names: BTreeSet<String>, env: &Env<V>| {
            names
                .into_iter()
                .map(|name| {
                    let value = IntegralValue::from(env.lookup(&name).ok()??);
                    Some((name, value))
                })
                .collect::<Option<Vec<_>>>()
        };
        Some(Self {
            evaluator,
            integrand: crate::syntax::parser::dump_expr(body),
            variable: var.to_owned(),
            theory: ev.theory.map(|t| t.name.clone()),
            roles: dependencies.roles,
            lo: a.into(),
            hi: b.into(),
            tolerance: tolerance.clone(),
            bindings: values(dependencies.bindings, locals)?,
            parameters: values(dependencies.parameters, globals)?,
        })
    }
}

#[derive(Default)]
struct IntegralCache {
    entries: BTreeMap<IntegralInput, (u64, Real)>,
    access: u64,
}

#[derive(Clone, Default)]
pub(super) struct IntegralMemo(Rc<RefCell<IntegralCache>>);

impl IntegralMemo {
    pub(super) fn enclosure(
        &self,
        cx: &Ctx<'_>,
        input: Option<IntegralInput>,
        compute: impl FnOnce() -> EvalResult<(Real, bool)>,
    ) -> EvalResult<Real> {
        if let Some(key) = &input
            && let Some(hit) = self.get(key)
        {
            return Ok(hit);
        }
        let reads = cx.row_reads.get();
        let interpolations = cx.uncertain_interpolations.get();
        let (value, settled) = compute()?;
        if let Some(key) = input
            && settled
            && cx.row_reads.get() == reads
            && cx.uncertain_interpolations.get() == interpolations
        {
            self.insert(key, value.clone());
        }
        Ok(value)
    }

    fn get(&self, input: &IntegralInput) -> Option<Real> {
        let mut memo = self.0.borrow_mut();
        memo.access += 1;
        let access = memo.access;
        let (last, value) = memo.entries.get_mut(input)?;
        *last = access;
        Some(value.clone())
    }

    fn insert(&self, input: IntegralInput, value: Real) {
        let mut memo = self.0.borrow_mut();
        if memo.entries.len() >= 256
            && let Some(oldest) = memo.entries.iter().min_by_key(|(_, (last, _))| *last)
        {
            let key = oldest.0.clone();
            memo.entries.remove(&key);
        }
        memo.access += 1;
        let access = memo.access;
        memo.entries.insert(input, (access, value));
    }
}

#[derive(Default)]
struct IntegralDependencies {
    bindings: BTreeSet<String>,
    parameters: BTreeSet<String>,
    roles: BTreeSet<(
        crate::syntax::span::Span,
        crate::syntax::span::Span,
        Option<String>,
    )>,
}

// Resolve names in the same theory and role context in which each body is evaluated.
fn evaluation_dependencies<'a>(
    ev: Ev<'a>,
    expr: &'a Expr,
    binders: Vec<&'a str>,
    locals: &Env<'_, V>,
    detect_discrete_access: bool,
) -> (IntegralDependencies, bool) {
    let program = &ev.cx.program.resolved;
    let mut dependencies = IntegralDependencies::default();
    let mut pending = vec![(ev, expr, binders, true)];
    let mut seen = BTreeSet::new();
    let mut cacheable = true;
    while let Some((ev, expr, mut bound, outer)) = pending.pop() {
        if detect_discrete_access && expr.has_discrete_access() {
            return (dependencies, true);
        }
        let mut reference = |path: &'a Path, usage: NameUse<'a>| {
            let column = usage.column();
            let call = matches!(usage, NameUse::Call);
            if usage == NameUse::FoldShape {
                return;
            }
            let name = path.dotted();
            if usage == NameUse::FoldSource
                || program.artifacts.contains_key(&name)
                || (column.is_some() && !program.tables.contains_key(&name))
            {
                cacheable = false;
                if !detect_discrete_access {
                    return;
                }
            }
            if !path.declaration && !call && outer && locals.keys().any(|local| local == &name) {
                dependencies.bindings.insert(name);
                return;
            }
            let target = if let Some(role) = path.role_ref() {
                ev.role_arm(role).ok().map(|(owner, arm)| {
                    let theory = ev.arm_theory(owner);
                    dependencies.roles.insert((
                        path.span,
                        arm.body.span,
                        theory.map(|t| t.name.clone()),
                    ));
                    (
                        Ev {
                            owner: Some(owner),
                            theory,
                            ..ev
                        },
                        &arm.body,
                        None,
                        if call {
                            arm.binders.iter().map(|b| b.text.as_str()).collect()
                        } else {
                            Vec::new()
                        },
                    )
                })
            } else if let [id] = path.segments.as_slice() {
                if !path.declaration
                    && let Some(theory) = ev.theory
                    && program.reads_parameter(theory, &id.text, call)
                {
                    if ev.binds_parameter(theory, &id.text) {
                        dependencies.parameters.insert(name);
                    }
                    return;
                }
                ev.theory
                    .filter(|_| !path.declaration)
                    .and_then(|t| t.defs.get(&name).map(|d| (d, Some(t))))
                    .or_else(|| program.defs.get(&name).map(|d| (&d.def, None)))
                    .map(|(def, theory)| {
                        (
                            Ev {
                                owner: None,
                                theory,
                                ..ev
                            },
                            &def.body,
                            def.guard.as_ref(),
                            def.params.iter().map(|p| p.name.text.as_str()).collect(),
                        )
                    })
                    .or_else(|| {
                        program.conventions.get(&name).map(|c| {
                            (
                                Ev {
                                    owner: None,
                                    theory: None,
                                    ..ev
                                },
                                &c.value,
                                None,
                                Vec::new(),
                            )
                        })
                    })
            } else if let [theory, member] = path.segments.as_slice() {
                let theory = qualified_theory(program, ev.theory, &theory.text);
                if let Some(t) = theory
                    && program.reads_parameter(t, &member.text, call)
                {
                    if ev.binds_parameter(t, &member.text) {
                        dependencies.parameters.insert(member.text.clone());
                    }
                    return;
                }
                theory.and_then(|theory| {
                    let def = theory.defs.get(&member.text)?;
                    Some((
                        Ev {
                            owner: None,
                            theory: Some(theory),
                            ..ev
                        },
                        &def.body,
                        def.guard.as_ref(),
                        def.params.iter().map(|p| p.name.text.as_str()).collect(),
                    ))
                })
            } else {
                None
            };
            if target.is_none()
                && !call
                && let Some(table) = program.tables.get(&name)
            {
                for cell in table.cells(column) {
                    if seen.insert((cell.span, None, Vec::new())) {
                        pending.push((
                            Ev {
                                owner: None,
                                theory: None,
                                parameter_theory: ev.parameter_theory(),
                                plan: None,
                                ..ev
                            },
                            cell,
                            Vec::new(),
                            false,
                        ));
                    }
                }
                return;
            }
            if target.is_none() && !call && ev.plan.is_none() && ev.cx.globals.contains_key(&name) {
                cacheable = false;
            }
            if let Some((callee, body, guard, params)) = target
                && seen.insert((body.span, callee.theory.map(|t| &t.name), params.clone()))
            {
                if let Some(guard) = guard {
                    pending.push((callee, guard, params.clone(), false));
                }
                pending.push((callee, body, params, false));
            }
        };
        let is_table = |path: &Path| program.is_table_name(path, ev.theory);
        crate::syntax::ast::walk_expression_names(
            expr,
            &mut bound,
            true,
            detect_discrete_access.then_some(&is_table),
            &mut reference,
        );
        if !cacheable && !detect_discrete_access {
            break;
        }
    }
    (dependencies, !detect_discrete_access && cacheable)
}

type PredictionCache = VecDeque<(Vec<Interval>, BTreeMap<usize, Real>)>;

struct Joint<'a> {
    program: &'a ElaboratedProgram,
    theory: Option<&'a ResolvedTheory>,
    parameters: Parameters,
    groups: Vec<Range<usize>>,
    rows: Vec<Prediction<'a>>,
    covariance: CovSandwich,
    factors: RefCell<FactorCache>,
    predictions: RefCell<PredictionCache>,
    integrals: IntegralMemo,
    noise: CovSandwich,
    gaussian: BTreeMap<String, Vec<Q>>,
    boxes: Vec<BoxColumn>,
}

impl<'a> Joint<'a> {
    fn assemble(
        program: &'a ElaboratedProgram,
        parameters: Parameters,
        runs: &'a [ObsRun],
        plan: &'a Plan<'a>,
        joint: Option<CovSandwich>,
        integrals: &IntegralMemo,
    ) -> Run<Self> {
        let total = runs.iter().map(|r| r.selected.len()).sum();
        if total == 0 {
            return Err(blocked(
                RefusalReason::AxisMismatch,
                "no rows survive selection",
            ));
        }
        let p = &program.resolved;
        let correlated = joint.is_some();
        let mut covariance = joint.unwrap_or_else(|| CovSandwich::zeros(total));
        let mut shared: BTreeMap<String, Vec<Q>> = BTreeMap::new();
        let mut box_columns = Vec::<BoxColumn>::new();
        let mut box_indices = BTreeMap::<BoxKey, usize>::new();
        let mut groups = Vec::new();
        let mut factors = FactorCache::default();
        let mut rows = Vec::new();
        let one = UnitScale::one();
        let ctx = Ctx::new(program).with_rows(total);
        let ev = Ev::root(&ctx, None, &one);
        for run in runs {
            let start = rows.len();
            for &row in &run.selected {
                rows.push(Prediction::for_row(run, row, plan)?);
            }
            groups.push(start..rows.len());
            if run.selected.is_empty() {
                continue;
            }
            check_primitive_blocks(run, |m| factors.get(m).is_some())?;
            if let Some(block) = covariance_block(&run.noise, &run.selected, &q_one())? {
                if !correlated {
                    covariance.add_block(&block, start);
                }
            } else {
                require_uncertainty(&run.unspecified_uncertainty)?;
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
        if correlated {
            factors.get(&covariance.lo).ok_or_else(covariance_refusal)?;
        }
        for key in super::local_gaussian_sources(runs) {
            if let Some(col) = shared.remove(key) {
                covariance.add_outer(&col);
            }
        }
        let noise = covariance.clone();
        for column in shared.values() {
            covariance.add_outer(column);
        }
        factors.get(&covariance.lo).ok_or_else(covariance_refusal)?;
        box_columns.retain(|col| {
            !col.bound.as_ref().is_some_and(Zero::is_zero)
                && col.weights.iter().any(|w| !w.is_zero())
        });
        Ok(Self {
            program,
            theory: plan.theory,
            parameters,
            groups,
            rows,
            covariance,
            factors: RefCell::new(factors),
            predictions: Default::default(),
            integrals: integrals.clone(),
            noise,
            gaussian: shared,
            boxes: box_columns,
        })
    }

    fn domain_truth(&self, at: &[Interval]) -> Option<bool> {
        if !restricted(self.theory) {
            return Some(true);
        }
        let mut ctx = Ctx::new(self.program);
        ctx.graph_integrals = self.integrals.clone();
        self.parameters.domain_truth(&ctx, self.theory, at)
    }

    fn certify_nonempty(&self, search: &SearchBudget) -> Run<()> {
        let mut ctx = Ctx::new(self.program);
        ctx.graph_integrals = self.integrals.clone();
        self.parameters.certify_nonempty(&ctx, self.theory, search)
    }

    fn predict(&self, rows: &[usize], values: &[Interval]) -> EvalResult<Vec<Real>> {
        // A joint fixes the program, plan, rows, and non-varying parameters. Cache a
        // few recent parameter boxes for repeated witness, bound, and core evaluations.
        let mut cache = self.predictions.borrow_mut();
        let index = cache
            .iter()
            .position(|(at, _)| at == values)
            .unwrap_or_else(|| {
                if cache.len() == 8 {
                    cache.pop_front();
                }
                cache.push_back((values.to_vec(), BTreeMap::new()));
                cache.len() - 1
            });
        let cached = &mut cache[index].1;
        if rows.iter().all(|row| cached.contains_key(row)) {
            return Ok(rows.iter().map(|i| cached[i].clone()).collect());
        }
        let mut ctx = Ctx::new(self.program).with_rows(self.rows.len());
        ctx.graph_integrals = self.integrals.clone();
        let globals = self
            .parameters
            .values(values)
            .map(|(name, value)| (name, V::new(value)))
            .collect();
        rows.iter()
            .map(|&i| {
                if let Some(hit) = cached.get(&i) {
                    return Ok(hit.clone());
                }
                let value = self.rows[i].evaluate::<V>(&ctx, &globals)?.into_real()?;
                cached.insert(i, value.clone());
                Ok(value)
            })
            .collect()
    }

    fn affine(&self, rows: &[usize]) -> Option<(Vec<Real>, Vec<Vec<Q>>)> {
        let ctx = Ctx::new(self.program).with_rows(self.rows.len());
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

/// The theory a member qualifier names, preferring one on `scope`'s own chain.
fn qualified_theory<'p>(
    p: &'p ResolvedProgram,
    scope: Option<&'p ResolvedTheory>,
    owner: &str,
) -> Option<&'p ResolvedTheory> {
    let id = crate::syntax::ir::symbol_id(p, owner);
    scope
        .and_then(|scope| {
            p.theory_chain(scope)
                .into_iter()
                .find(|theory| crate::syntax::ir::symbol_id(p, &theory.name) == id)
        })
        .or_else(|| p.theories.get(owner))
}

// Bridges need typed free parameters inside definitions as well as lexical arguments.
struct GraphEval<'a, T> {
    ev: Ev<'a>,
    /// The comparison theory whose parameter bindings `globals` holds.
    root: Option<&'a ResolvedTheory>,
    /// The theory whose parameters the current body reads; only the root's are bound.
    instance: Option<&'a ResolvedTheory>,
    globals: &'a Env<'a, T>,
}

impl<'a, T: Field> GraphEval<'a, T> {
    fn new(ev: Ev<'a>, root: Option<&'a ResolvedTheory>, globals: &'a Env<'a, T>) -> Self {
        let mut graph = Self {
            ev,
            root,
            instance: root,
            globals,
        };
        graph.instance = graph.enter(ev.theory);
        graph
    }

    fn with<'b, U>(&self, globals: &'b Env<'b, U>) -> GraphEval<'b, U>
    where
        'a: 'b,
    {
        GraphEval {
            ev: self.ev,
            root: self.root,
            instance: self.instance,
            globals,
        }
    }

    /// A member of the current instance's own chain stays on that instance, one of the root's
    /// chain reads the root, and any other theory's member reads its own, unbound, instance.
    fn enter(&self, theory: Option<&'a ResolvedTheory>) -> Option<&'a ResolvedTheory> {
        let Some(theory) = theory else {
            return self.instance;
        };
        let p = &self.ev.cx.program.resolved;
        [self.instance, self.root]
            .into_iter()
            .flatten()
            .find(|scope| p.theory_chain(scope).iter().any(|t| t.name == theory.name))
            .or(Some(theory))
    }

    fn qualifier(&self, owner: &str) -> Option<&'a ResolvedTheory> {
        qualified_theory(&self.ev.cx.program.resolved, self.instance, owner)
    }

    /// The theory naming a member, the instance it reads, and the member name.
    fn member<'p>(
        &self,
        path: &'p Path,
    ) -> Option<(&'a ResolvedTheory, Option<&'a ResolvedTheory>, &'p str)> {
        match path.segments.as_slice() {
            [name] if !path.declaration => self
                .ev
                .theory
                .map(|theory| (theory, self.instance, name.text.as_str())),
            [owner, name] => self
                .qualifier(&owner.text)
                .map(|theory| (theory, self.enter(Some(theory)), name.text.as_str())),
            _ => None,
        }
    }

    fn parameter(
        &self,
        instance: Option<&'a ResolvedTheory>,
        name: &str,
        env: &Env<T>,
    ) -> EvalResult<T> {
        let unbound = || EvalError::Unbound(format!("parameter `{name}` has no value"));
        let Some(root) = self
            .root
            .filter(|root| instance.is_some_and(|instance| instance.name == root.name))
        else {
            return Err(unbound());
        };
        if root.params.iter().any(|param| param.name.text == name) {
            return self.globals.get(name).cloned().ok_or_else(unbound);
        }
        // A descendant can replace an inherited parameter with a definition.
        let def = root.defs.get(name).ok_or_else(unbound)?;
        let mut errors = GuardScan::new(self.ev.cx.guard_scan);
        let bound = self.arguments(
            def.params.iter().map(|param| param.name.text.as_str()),
            &[],
            env,
            &mut errors,
        )?;
        errors.finish(self.definition(def, Some(root), &bound))
    }

    /// Foreign instances read no comparison binding, so neither their integrals nor their
    /// derivatives may see one.
    fn reads_root(&self) -> bool {
        self.instance.map(|t| &t.name) == self.root.map(|t| &t.name)
    }

    fn calculus_globals<'b>(&'b self, unbound: &'b Env<'b, T>) -> &'b Env<'b, T> {
        if self.reads_root() {
            self.globals
        } else {
            unbound
        }
    }

    fn at<'b>(&self, ev: Ev<'b>) -> GraphEval<'b, T>
    where
        'a: 'b,
    {
        GraphEval {
            ev,
            root: self.root,
            instance: self.instance,
            globals: self.globals,
        }
    }

    fn eval(&self, expr: &Expr, env: &Env<T>) -> EvalResult<T> {
        let ctx = self.ev.cx;
        let steps = ctx.steps.get() + 1;
        let nesting = ctx.nesting.get();
        if steps > ctx.step_limit || nesting >= MAX_EVAL_NESTING {
            return Err(ctx.work_limit("prediction expression exceeded its evaluation work limit"));
        }
        ctx.steps.set(steps);
        ctx.nesting.set(nesting + 1);
        let result = self.node(expr, env);
        ctx.nesting.set(nesting);
        result
    }

    fn node(&self, expr: &Expr, env: &Env<T>) -> EvalResult<T> {
        match &expr.kind {
            ExprKind::Name(path) if path.role_ref().is_some() => self.call(path, &[], env, false),
            ExprKind::Name(path) => {
                if !path.declaration
                    && let Some(value) = env.lookup(&path.dotted())?
                {
                    return Ok(value.clone());
                }
                if let Some((theory, instance, name)) = self.member(path)
                    && self
                        .ev
                        .cx
                        .program
                        .resolved
                        .reads_parameter(theory, name, false)
                {
                    return self.parameter(instance, name, env);
                }
                self.call(path, &[], env, false)
            }
            ExprKind::Call { callee, args } => self.call(callee, args, env, true),
            ExprKind::Array(_) | ExprKind::Subscript { .. } => {
                self.ev
                    .collection(expr, env, |ev, e, env| self.at(*ev).eval(e, env))
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => self.eval(operand, env)?.neg().ok_or_else(super::domain),
            ExprKind::Binary { op, lhs, rhs } => {
                let (a, b) =
                    GuardScan::operands(self.ev.cx.guard_scan, self.eval(lhs, env), || {
                        self.eval(rhs, env)
                    })?;
                match op {
                    BinOp::Add => a.add(&b),
                    BinOp::Sub => a.sub(&b),
                    BinOp::Mul => a.mul(&b),
                    BinOp::Div => return super::divide(&a, &b),
                    BinOp::Pow => return power(&a, &b),
                    _ => None,
                }
                .ok_or_else(super::domain)
            }
            ExprKind::Deriv { body, .. } if self.ev.cx.guard_scan => {
                let mut errors = GuardScan::new(true);
                errors.visit(self.eval(body, env))?;
                errors.finish(super::eval_calculus(
                    &self.ev,
                    expr,
                    env,
                    Some(self.calculus_globals(&Env::new())),
                ))
            }
            ExprKind::Deriv { .. } => super::eval_calculus(
                &self.ev,
                expr,
                env,
                Some(self.calculus_globals(&Env::new())),
            ),
            ExprKind::If { guard, yes, no } => super::piecewise(
                self.ev.cx,
                guard,
                yes,
                no,
                env,
                self.ev.cx.guard_scan,
                |e, inner| self.eval_refined(e, inner),
            ),
            ExprKind::Let { var, value, body } => {
                let fallback = || {
                    let mut inner = env.clone();
                    if body.reads(&var.text) {
                        inner.defer_let(
                            var.text.clone(),
                            value,
                            env,
                            self.ev.cx.uncertain_interpolations.clone(),
                            |scope| self.eval_refined(value, scope),
                        );
                    }
                    self.eval(body, &inner)
                };
                if !expr.contains_derivative() {
                    return fallback();
                }
                let result = super::eval_calculus(
                    &self.ev,
                    expr,
                    env,
                    Some(self.calculus_globals(&Env::new())),
                );
                if !self.ev.cx.guard_scan {
                    return result;
                }
                match result {
                    Err(error @ EvalError::Failed(_)) => {
                        let mut errors = GuardScan::new(true);
                        errors.visit::<T>(Err(error))?;
                        errors.finish(fallback())
                    }
                    Err(EvalError::DefGuard(failure))
                        if !failure.violated && env.has_unavailable_statistic() =>
                    {
                        match fallback() {
                            Err(error @ EvalError::UnavailableStatistic(_)) => Err(error),
                            Err(
                                error @ EvalError::DefGuard(super::DefGuardFailure {
                                    violated: true,
                                    ..
                                }),
                            ) => Err(error),
                            _ => Err(EvalError::DefGuard(failure)),
                        }
                    }
                    result => result,
                }
            }
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } if matches!(op.dotted().as_str(), "sum" | "prod") => super::table_fold(
                &self.ev,
                &op.dotted(),
                &var.text,
                over,
                body,
                env,
                |ev, e, inner| self.at(*ev).eval(e, inner),
            ),
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } if self.ev.cx.guard_scan
                && matches!(op.dotted().as_str(), "integral" | "certified_root") =>
            {
                self.scan_range(op.dotted() == "integral", &var.text, over, body, env)
            }
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } if op.dotted() == "certified_root" => self.root(&var.text, over, body, env),
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } if op.dotted() == "integral" => self.integral(&var.text, over, body, env),
            ExprKind::Lookup { .. } => {
                super::lookup_table(&self.ev, &expr.kind, env, |ev, e, inner| {
                    self.at(*ev).eval(e, inner)
                })
            }
            ExprKind::Index { base, column } => {
                super::column_value(&self.ev, base, &column.value, env, |ev, e, inner| {
                    self.at(*ev).eval(e, inner)
                })
            }
            _ => self.ev.eval(expr, env),
        }
    }

    fn nested(
        &self,
        theory: Option<&'a ResolvedTheory>,
        owner: Option<Owner<'a>>,
    ) -> EvalResult<Self> {
        Ok(Self {
            ev: Ev {
                theory,
                owner,
                depth: self.ev.deeper()?,
                ..self.ev
            },
            root: self.root,
            instance: self.enter(theory),
            globals: self.globals,
        })
    }

    fn eval_refined(&self, expr: &Expr, env: &Env<T>) -> EvalResult<T> {
        let mut parameters = env.refined_parameters(self.ev.theory).peekable();
        if parameters.peek().is_none() {
            return self.eval(expr, env);
        }
        let mut globals = self.globals.clone();
        for (name, value) in parameters {
            globals.insert(name.clone(), value.clone());
        }
        self.with(&globals).eval(expr, env)
    }

    fn definition(
        &self,
        def: &Def,
        theory: Option<&'a ResolvedTheory>,
        args: &Env<T>,
    ) -> EvalResult<T> {
        let inner = self.nested(theory, None)?;
        super::check_def_guard(def, self.ev.cx.guard_scan, |expr| inner.eval(expr, args))?;
        inner.eval(&def.body, args)
    }

    fn call(&self, path: &Path, args: &[Arg], env: &Env<T>, explicit: bool) -> EvalResult<T> {
        let ev = &self.ev;
        let p = &ev.cx.program.resolved;
        let mut errors = GuardScan::new(ev.cx.guard_scan);
        if let Some(role) = path.role_ref() {
            let (owner, arm) = ev.role_arm(role)?;
            let bound = if explicit {
                self.arguments(
                    arm.binders.iter().map(|b| b.text.as_str()),
                    args,
                    env,
                    &mut errors,
                )?
            } else {
                Env::new()
            };
            return errors.finish(
                self.nested(ev.arm_theory(owner), Some(owner))?
                    .eval(&arm.body, &bound),
            );
        }
        if let [name] = path.segments.as_slice() {
            let name = &name.text;
            let callable = !explicit
                || path.declaration
                || errors.visit(ev.check_call_binding(name, env))?.is_some();
            if let Some(theory) = ev.theory.filter(|_| !path.declaration)
                && p.variant_parameter(theory, name)
                && args.is_empty()
            {
                return self.parameter(self.instance, name, env);
            }
            let theory_def = ev
                .theory
                .filter(|_| !path.declaration)
                .and_then(|t| t.defs.get(name));
            let definition = theory_def
                .map(|d| (d, ev.theory))
                .or_else(|| p.defs.get(name).map(|d| (&d.def, None)));
            if let Some((def, theory)) = definition
                && callable
            {
                let bound = self.arguments(
                    def.params.iter().map(|p| p.name.text.as_str()),
                    args,
                    env,
                    &mut errors,
                )?;
                return errors.finish(self.definition(def, theory, &bound));
            }
            if explicit && let Some(name) = path.builtin_ref() {
                if name == "len"
                    && let Some(value) = super::table_length(ev, args, env)
                {
                    return value;
                }
                if let Some(call) = crate::syntax::ast::InterpolationCall::parse(name, args) {
                    return ev.interpolation(
                        &call,
                        |e| self.eval(e, env),
                        |ev, cell| self.at(*ev).eval(cell, &Env::new()),
                    );
                }
                if let Some(value) = super::radian_literal(name, args, |e| self.eval(e, env)) {
                    return value;
                }
                let values = GuardScan::values(
                    ev.cx.guard_scan,
                    args.iter().map(|arg| self.eval(&arg.value, env)),
                );
                return errors
                    .finish(values)
                    .and_then(|values| ev.builtin(name, values));
            }
            if let Some(c) = p.conventions.get(name) {
                return self.nested(None, None)?.eval(&c.value, &Env::new());
            }
        } else if let [theory, name] = path.segments.as_slice()
            && let Some(theory) = self.qualifier(&theory.text)
        {
            if (explicit && args.is_empty() && p.variant_parameter(theory, &name.text))
                || (!explicit && p.reads_parameter(theory, &name.text, false))
            {
                return self.parameter(self.enter(Some(theory)), &name.text, env);
            }
            if let Some(def) = theory.defs.get(&name.text) {
                let bound = self.arguments(
                    def.params.iter().map(|p| p.name.text.as_str()),
                    args,
                    env,
                    &mut errors,
                )?;
                return errors.finish(self.definition(def, Some(theory), &bound));
            }
            if explicit {
                return Err(format!("`{}` is not callable here", path.display_name()).into());
            }
        }
        ev.name(path, env)
    }

    fn arguments<'b>(
        &self,
        names: impl Iterator<Item = &'b str>,
        args: &[Arg],
        env: &Env<T>,
        errors: &mut GuardScan,
    ) -> EvalResult<Env<'static, T>> {
        let mut unused: Vec<_> = names.collect();
        if unused.len() != args.len() {
            return Err("argument count does not match the parameters".into());
        }
        let mut bound = Env::new();
        let evaluated = args
            .iter()
            .map(|arg| self.ev.eval_argument(arg, |e| self.eval(e, env)));
        let values = if self.ev.cx.guard_scan {
            evaluated.collect()
        } else {
            super::strict_values(evaluated)?
                .into_iter()
                .map(Ok)
                .collect::<Vec<_>>()
        };
        for (arg, value) in args.iter().zip(values) {
            let uncertain = value.as_ref().is_ok_and(|(_, uncertain)| *uncertain);
            let i = match &arg.name {
                Some(name) => unused
                    .iter()
                    .position(|&n| n == name.text)
                    .ok_or_else(|| format!("unknown or repeated argument `{}`", name.text))?,
                None => 0,
            };
            let key = unused.remove(i).to_owned();
            errors.bind(&mut bound, key.clone(), value.map(|(v, _)| v))?;
            if uncertain {
                bound.mark_uncertain(key, self.ev.cx);
            }
        }
        Ok(bound)
    }

    fn scan_range(
        &self,
        integral: bool,
        var: &str,
        over: &Expr,
        body: &Expr,
        env: &Env<T>,
    ) -> EvalResult<T> {
        let (lo, hi) = super::range_bounds(over).ok_or("expected range(lo, hi)")?;
        let mut errors = GuardScan::new(true);
        let lo = errors.visit(self.eval(lo, env))?;
        let hi = errors.visit(self.eval(hi, env))?;
        let mut inner = env.clone();
        let a = lo.as_ref().and_then(T::constant);
        let b = hi.as_ref().and_then(T::constant);
        let range = a
            .as_ref()
            .zip(b.as_ref())
            .and_then(|(a, b)| T::lift(&Real::from_interval(a.iv().hull(&b.iv()))));
        let span = lo.zip(hi).and_then(|(lo, hi)| hi.sub(&lo));
        if integral
            && span
                .as_ref()
                .and_then(T::constant)
                .is_some_and(|span| span.iv().is_zero())
        {
            return T::lift(&Real::int(0)).ok_or_else(super::domain);
        }
        errors.bind(
            &mut inner,
            var.to_owned(),
            range.clone().ok_or_else(super::domain),
        )?;
        let value = errors.visit(self.eval(body, &inner))?;
        // A rectangle encloses the integral, and a certified root lies inside its bracket.
        let result = if integral {
            value.zip(span).and_then(|(value, span)| value.mul(&span))
        } else {
            range
        };
        errors.finish(result.ok_or_else(super::domain))
    }

    fn root(&self, var: &str, over: &Expr, body: &Expr, env: &Env<T>) -> EvalResult<T> {
        let (lo, hi) = super::range_bounds(over)
            .ok_or_else(|| EvalError::Domain("certified_root needs range(lo, hi)".into()))?;
        let unsupported = || EvalError::Domain("certified_root needs scalar parameters".into());
        let scalar_globals = self
            .globals
            .map(|v| V::lift(&v.constant()?))
            .ok_or_else(unsupported)?;
        let jet_globals = self
            .globals
            .map(|v| BJet::lift(&v.constant()?))
            .ok_or_else(unsupported)?;
        let scalar = self.with(&scalar_globals);
        let jet = self.with(&jet_globals);
        let (lo, hi) = super::strict_operands(self.eval(lo, env), || self.eval(hi, env))?;
        super::root_value(
            var,
            (&lo, &hi),
            env,
            self.globals.has_interval(),
            |inner| scalar.eval(body, inner),
            |inner| jet.eval(body, inner),
        )
    }

    fn integral(&self, var: &str, over: &Expr, body: &Expr, env: &Env<T>) -> EvalResult<T> {
        let (lo, hi) = super::range_bounds(over).ok_or("integrals run over `range(a, b)`")?;
        let (a, b) = super::strict_operands(self.eval(lo, env), || self.eval(hi, env))?;
        let span = b.sub(&a).ok_or_else(super::domain)?;
        let captured = env.captured(body, var);
        let env = &captured;
        if let Some(exact) = self.polynomial_integral(var, body, env, &a, &span) {
            return Ok(exact);
        }
        let a = a.constant().ok_or_else(super::domain)?;
        let b = b.constant().ok_or_else(super::domain)?;
        if span.constant().is_some_and(|s| s.iv().is_zero()) {
            return T::lift(&Real::int(0)).ok_or_else(super::domain);
        }
        let globals = self.globals.map(Field::rebind).ok_or_else(super::domain)?;
        let locals = env.map(Field::rebind).ok_or_else(super::domain)?;
        let tolerance = super::graph_quad_tolerance();
        let input = self
            .reads_root()
            .then(|| {
                IntegralInput::new(
                    IntegralEvaluator::Graph,
                    self.ev,
                    (var, body),
                    (&a, &b),
                    (&globals, &locals),
                    &tolerance,
                )
            })
            .flatten();
        let value = self
            .ev
            .cx
            .graph_integrals
            .enclosure(self.ev.cx, input, || {
                self.quadrature(var, body, &globals, &locals, (&a, &b), &tolerance)
            })?;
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
        let eval = self.with(&globals);
        let integrand = eval.eval(body, &locals).ok()?;
        T::from_mpoly(integrand.mul(&span)?.integrate(id, &q_zero(), &q_one())?)
    }

    fn quadrature(
        &self,
        var: &str,
        body: &Expr,
        globals: &Env<V>,
        locals: &Env<V>,
        limits: (&Real, &Real),
        tolerance: &QuadTolerance,
    ) -> EvalResult<(Real, bool)> {
        let scalar = self.with(globals);
        let over = |x| {
            let mut env = locals.clone();
            env.insert(var.to_owned(), V::new(Real::from_interval(x)));
            scalar.eval(body, &env)?.into_real().map(|v| v.iv())
        };
        let globals = globals.map(Field::rebind).ok_or_else(super::domain)?;
        let locals = locals.map(Field::rebind).ok_or_else(super::domain)?;
        let jets = self.with(&globals);
        let jet = |x| {
            let mut env = locals.clone();
            env.insert(var.to_owned(), BJet::new(x));
            jets.eval(body, &env)
                .and_then(|v| v.into_scalar().ok_or_else(super::domain))
        };
        super::box_quadrature(self.ev.cx, limits, tolerance, over, jet)
    }
}

fn map_env<'b, T, U>(
    env: &'b Env<'_, T>,
    f: impl Fn(&T) -> Option<U> + Copy + 'b,
) -> Option<Env<'b, U>> {
    env.map(f)
}

fn split_box(at: &[Interval], outer: &[Interval]) -> Option<[Vec<Interval>; 2]> {
    let (i, _) = at
        .iter()
        .zip(outer)
        .enumerate()
        .filter(|(_, (a, _))| !a.is_point())
        .map(|(i, (a, b))| (i, a.width() / b.width()))
        .max_by(|(i, a), (j, b)| a.cmp(b).then_with(|| j.cmp(i)))?;
    let mut left = at.to_vec();
    let mut right = left.clone();
    let mid = midpoint(&at[i]);
    left[i].hi = mid.clone();
    right[i].lo = mid;
    Some([left, right])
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
}

fn projected_step(value: Q, bounds: &Interval) -> Q {
    if q_cmp(&value, &bounds.lo).is_le() {
        return bounds.lo.clone();
    }
    if q_cmp(&value, &bounds.hi).is_ge() {
        return bounds.hi.clone();
    }
    if value.numer().bits() + value.denom().bits() <= 192 {
        return value;
    }
    let width = bounds.width();
    // Compute `round(((value - lo) / width) * 2^64)` directly in integer arithmetic
    // without running intermediate BigInt GCDs on high-precision rational iterates.
    let diff_n = value.numer() * bounds.lo.denom() - bounds.lo.numer() * value.denom();
    let diff_d = value.denom() * bounds.lo.denom();
    let num = (diff_n * width.denom()) << 64u32;
    let den = diff_d * width.numer();
    let mut bucket = &num / &den;
    let rem = num - &bucket * &den;
    if (&rem << 1u32) >= den {
        bucket += 1u8;
    }
    &bounds.lo + width * q_dyadic(bucket, 64)
}

struct Sweeps {
    limit: usize,
    exhausted: Cell<bool>,
}

impl Sweeps {
    fn exhaustion(&self) -> Option<Exhaustion> {
        self.exhausted.get().then_some(Exhaustion {
            cap: SearchCap::Sweeps,
            limit: self.limit,
            progress: self.limit,
        })
    }
}

fn minimize(
    factor: &Ldlt,
    base: &[Q],
    columns: &[Vec<Q>],
    outer: &[Interval],
    inner: &[Interval],
    sweeps: &Sweeps,
) -> Minimum {
    let forward = |r: &[Q]| {
        let mut y: Vec<Q> = Vec::with_capacity(r.len());
        for (row, rhs) in factor.l.iter().zip(r) {
            let value = row
                .iter()
                .zip(&y)
                .filter(|(l, _)| !l.is_zero())
                .fold(rhs.clone(), |sum, (l, v)| sum - l * v);
            y.push(value);
        }
        y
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
    for sweep in 0..=sweeps.limit {
        let hi: Q = residual
            .iter()
            .zip(&factor.d)
            .filter(|(v, _)| !v.is_zero())
            .map(|(v, d)| v * v / d)
            .sum();
        // Convexity makes the tangent a global minorant. Its minimum over the box is separable.
        let lo = outer.iter().zip(&point).zip(&dual_cols).fold(
            hi.clone(),
            |total, ((bound, z), col)| {
                let slope = q_int(2) * dot(col, &residual);
                let end = if slope.is_negative() {
                    &bound.hi
                } else {
                    &bound.lo
                };
                total + slope * (end - z)
            },
        );
        let lo = if lo.is_negative() { q_zero() } else { lo };
        if !changed || q_eq(&lo, &hi) {
            return Minimum { point, lo };
        }
        if sweep == sweeps.limit {
            sweeps.exhausted.set(true);
            return Minimum { point, lo };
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

#[derive(Clone)]
struct Fit {
    parameters: Vec<Interval>,
    offsets: Vec<Q>,
    scores: Vec<Real>,
}

enum Decision {
    Feasible(Fit, Frontier),
    Infeasible(Q),
    Inconclusive(Option<Exhaustion>),
}

struct Frontier {
    // Every point is in one of these closed boxes or in a box with a certified budget violation.
    pending: VecDeque<(Vec<Interval>, Q)>,
    excluded_min: Option<Q>,
}

impl Frontier {
    fn root(outer: &[Interval]) -> Self {
        Self {
            pending: VecDeque::from([(outer.to_vec(), q_zero())]),
            excluded_min: None,
        }
    }

    fn exclude(&mut self, lower: Q) {
        self.excluded_min = Some(
            self.excluded_min
                .take()
                .map_or(lower.clone(), |old| old.min(lower)),
        );
    }
}

/// A joint score and its blocks use the same bridge evaluations at this parameter box.
struct Residuals<'a> {
    joint: &'a Joint<'a>,
    at: &'a [Interval],
    values: BTreeMap<usize, Real>,
}

impl<'a> Residuals<'a> {
    fn new(joint: &'a Joint<'a>, at: &'a [Interval]) -> Self {
        Self {
            joint,
            at,
            values: BTreeMap::new(),
        }
    }

    fn rows(&mut self, rows: &[usize]) -> Option<Vec<Real>> {
        let missing: Vec<_> = rows
            .iter()
            .copied()
            .filter(|i| !self.values.contains_key(i))
            .collect();
        if !missing.is_empty() {
            let predictions = self.joint.predict(&missing, self.at).ok()?;
            for (i, prediction) in missing.into_iter().zip(predictions) {
                let row = &self.joint.rows[i];
                self.values
                    .insert(i, row.run.vals[row.row].sub(&prediction));
            }
        }
        Some(rows.iter().map(|i| self.values[i].clone()).collect())
    }
}

/// All metrics share the coordinate order: theory parameters, bounded offsets, then standard
/// normal pulls. Each Gaussian prior appears once in the joint score and once in each block it affects.
struct Metric<'a> {
    group: Option<&'a [usize]>,
    budget: Option<&'a Budget>,
    rows: Vec<usize>,
    factor_lower: Rc<Ldlt>,
    factor_upper: Rc<Ldlt>,
    projection: Option<Vec<Vec<Q>>>,
    columns: Vec<Vec<Q>>,
    affine: Option<(Vec<Real>, Vec<Vec<Q>>)>,
    priors: usize,
}

impl Metric<'_> {
    fn project(&self, values: &[Real]) -> Vec<Real> {
        match &self.projection {
            None => values.to_vec(),
            Some(t) => t
                .iter()
                .map(|row| {
                    row.iter()
                        .zip(values)
                        .filter(|(w, _)| !w.is_zero())
                        .fold(Real::int(0), |s, (w, x)| s.add(&x.scale(w)))
                })
                .collect(),
        }
    }

    fn residual(&self, eval: &mut Residuals<'_>) -> Option<Vec<Real>> {
        let mut base = eval.rows(&self.rows)?;
        base.resize(base.len() + self.priors, Real::int(0));
        Some(self.project(&base))
    }

    fn score(&self, base: &[Real], columns: &[Vec<Q>], point: &[Q]) -> Real {
        let mut shifted = base.to_vec();
        for (col, offset) in columns.iter().zip(point) {
            for (r, w) in shifted.iter_mut().zip(col).filter(|(_, w)| !w.is_zero()) {
                *r = r.add(&Real::Exact(w * offset));
            }
        }
        let upper = self.factor_upper.quad(&shifted);
        if Rc::ptr_eq(&self.factor_upper, &self.factor_lower) {
            upper
        } else {
            Real::from_interval(Interval::new(
                self.factor_lower.quad(&shifted).lo(),
                upper.hi(),
            ))
        }
    }

    fn point_score(&self, eval: &mut Residuals<'_>, point: &[Q]) -> Option<Real> {
        if let Some((base, cols)) = &self.affine {
            return Some(self.score(base, cols, point));
        }
        let offsets = &point[eval.at.len()..];
        Some(self.score(&self.residual(eval)?, &self.columns, offsets))
    }

    fn lower(&self, eval: &mut Residuals<'_>, at: &[Interval], sweeps: &Sweeps) -> Q {
        if let Some((base, cols)) = &self.affine {
            let centers = residual_centers(base);
            let mut cols = cols.clone();
            let mut bounds = at.to_vec();
            // Relax inexact constant residuals to independent row intervals.
            for (i, (r, c)) in base.iter().zip(&centers).enumerate() {
                let v = r.iv();
                if !v.is_point() {
                    let mut col = vec![q_zero(); base.len()];
                    col[i] = q_one();
                    cols.push(col);
                    bounds.push(Interval::new(v.lo - c, v.hi - c));
                }
            }
            return minimize(
                &self.factor_lower,
                &centers,
                &cols,
                &bounds,
                &bounds,
                sweeps,
            )
            .lo;
        }
        let n = eval.at.len();
        let Some(mut residual) = self.residual(eval) else {
            return q_zero();
        };
        for (col, bound) in self.columns.iter().zip(&at[n..]) {
            for (r, w) in residual.iter_mut().zip(col).filter(|(_, w)| !w.is_zero()) {
                *r = r.add(&Real::from_interval(bound.clone()).scale(w));
            }
        }
        self.factor_lower.quad(&residual).lo().max(q_zero())
    }

    fn candidate(&self, joint: &Joint<'_>, inner: &[Interval], sweeps: &Sweeps) -> Option<Vec<Q>> {
        if let Some((base, cols)) = &self.affine {
            return Some(
                minimize(
                    &self.factor_lower,
                    &residual_centers(base),
                    cols,
                    inner,
                    inner,
                    sweeps,
                )
                .point,
            );
        }
        let n = joint.parameters.names.len();
        let mut point: Vec<_> = inner[..n].iter().map(midpoint).collect();
        let offsets = &inner[n..];
        if offsets.is_empty() {
            return Some(point);
        }
        let at: Vec<_> = point.iter().cloned().map(Interval::point).collect();
        let base = self.residual(&mut Residuals::new(joint, &at))?;
        point.extend(
            minimize(
                &self.factor_lower,
                &residual_centers(&base),
                &self.columns,
                offsets,
                offsets,
                sweeps,
            )
            .point,
        );
        Some(point)
    }
}

struct Problem<'a> {
    joint: &'a Joint<'a>,
    search: &'a SearchBudget,
    sweeps: Sweeps,
    metrics: Vec<Metric<'a>>,
    offsets: Vec<&'a BoxColumn>,
    normals: Vec<(&'a String, &'a Vec<Q>)>,
    outer: Vec<Interval>,
    inner: Vec<Interval>,
    /// Outside the Gaussian search box the joint prior alone supplies this lower bound.
    exterior: Option<Q>,
}

impl<'a> Problem<'a> {
    fn new(
        joint: &'a Joint<'a>,
        groups: &[usize],
        budgets: &'a Budgets,
        include_systematics: bool,
        search: &'a SearchBudget,
    ) -> Self {
        let rows: Vec<_> = groups
            .iter()
            .flat_map(|&i| joint.groups[i].clone())
            .collect();
        let offsets: Vec<_> = joint
            .boxes
            .iter()
            .filter(|b| {
                include_systematics
                    && b.bound.is_some()
                    && rows.iter().any(|&i| !b.weights[i].is_zero())
            })
            .collect();
        let free: Vec<_> = joint
            .boxes
            .iter()
            .filter(|b| include_systematics && b.bound.is_none())
            .collect();
        let active = || {
            budgets.0.iter().filter_map(|(key, budget)| {
                key.as_ref()
                    .filter(|ids| ids.iter().any(|i| groups.contains(i)))
                    .map(|ids| (ids.as_slice(), budget))
            })
        };
        let named = active().next().is_some();
        let normals: Vec<_> = joint
            .gaussian
            .iter()
            .filter(|(_, col)| named && rows.iter().any(|&i| !col[i].is_zero()))
            .collect();
        let mut outer = joint.parameters.outer.clone();
        let mut inner = joint.parameters.inner.clone();
        for col in &offsets {
            let b = col.bound.as_ref().unwrap();
            outer.push(Interval::new(-b, b.clone()));
            let inset = if col.strict {
                b - b / (BigInt::one() << 64)
            } else {
                b.clone()
            };
            inner.push(Interval::new(-&inset, inset));
        }
        let exterior = if normals.is_empty() {
            None
        } else {
            let largest = budgets
                .0
                .values()
                .flat_map(|b| &b.0)
                .map(|c| &c.value.hi)
                .max()
                .unwrap();
            let radius = Interval::point(largest.clone())
                .sqrt()
                .unwrap()
                .hi
                .max(q_one());
            for _ in &normals {
                outer.push(Interval::new(-&radius, radius.clone()));
                inner.push(outer.last().unwrap().clone());
            }
            Some(&radius * &radius)
        };
        let metric = |group: Option<&'a [usize]>, budget, rows: Vec<usize>| {
            let priors: Vec<_> = normals
                .iter()
                .enumerate()
                .filter(|(_, (_, col))| rows.iter().any(|&i| !col[i].is_zero()))
                .map(|(i, _)| i)
                .collect();
            let dim = rows.len() + priors.len();
            let covariance = if normals.is_empty() {
                &joint.covariance
            } else {
                &joint.noise
            };
            let response = |weights: &[Q]| {
                let mut v: Vec<_> = rows.iter().map(|&i| -&weights[i]).collect();
                v.resize(dim, q_zero());
                v
            };
            let free: Vec<_> = free
                .iter()
                .map(|c| response(&c.weights))
                .filter(|v| v.iter().any(|q| !q.is_zero()))
                .collect();
            let projection = (!free.is_empty()).then(|| left_null_basis(&free, dim));
            let factor =
                |covariance: &Matrix| {
                    let mut cov = vec![vec![q_zero(); dim]; dim];
                    for (i, &a) in rows.iter().enumerate() {
                        for (j, &b) in rows.iter().enumerate() {
                            cov[i][j] = covariance[a][b].clone();
                        }
                    }
                    for (i, row) in cov.iter_mut().enumerate().skip(rows.len()) {
                        row[i] = q_one();
                    }
                    if let Some(t) = &projection {
                        cov = congruence(t, &cov);
                    }
                    if cov.is_empty() {
                        Rc::new(Ldlt {
                            l: vec![],
                            d: vec![],
                        })
                    } else {
                        joint.factors.borrow_mut().get(&cov).expect(
                            "positive definite principal covariance and full rank projection",
                        )
                    }
                };
            let factor_upper = factor(&covariance.lo);
            let factor_lower = covariance
                .hi
                .as_ref()
                .map(factor)
                .unwrap_or_else(|| factor_upper.clone());
            let project = |v: Vec<Q>| match &projection {
                None => v,
                Some(t) => t.iter().map(|r| dot(r, &v)).collect(),
            };
            let mut columns: Vec<_> = offsets
                .iter()
                .map(|c| project(response(&c.weights)))
                .collect();
            for (i, (_, col)) in normals.iter().enumerate() {
                let mut v = response(col);
                if let Some(j) = priors.iter().position(|&j| i == j) {
                    v[rows.len() + j] = q_one();
                }
                columns.push(project(v));
            }
            let mut m = Metric {
                group,
                budget,
                rows,
                factor_lower,
                factor_upper,
                projection,
                columns,
                affine: None,
                priors: priors.len(),
            };
            m.affine = joint.affine(&m.rows).map(|(mut base, cols)| {
                base.resize(dim, Real::int(0));
                let mut cols: Vec<_> = cols
                    .into_iter()
                    .map(|mut c| {
                        c.resize(dim, q_zero());
                        match &m.projection {
                            None => c,
                            Some(t) => t.iter().map(|r| dot(r, &c)).collect(),
                        }
                    })
                    .collect();
                cols.extend_from_slice(&m.columns);
                (m.project(&base), cols)
            });
            m
        };
        let mut metrics = vec![metric(None, budgets.0.get(&None), rows)];
        for (ids, budget) in active() {
            // A conflict-core trial marginalizes the removed observations in every block's score.
            let rows = ids
                .iter()
                .filter(|i| groups.contains(i))
                .flat_map(|&i| joint.groups[i].clone())
                .collect();
            metrics.push(metric(Some(ids), Some(budget), rows));
        }
        Self {
            joint,
            search,
            sweeps: Sweeps {
                limit: search.limit(SearchCap::Sweeps),
                exhausted: Cell::new(false),
            },
            metrics,
            offsets,
            normals,
            outer,
            inner,
            exterior,
        }
    }

    fn accepts(&self, scores: &[Real]) -> bool {
        self.metrics
            .iter()
            .zip(scores)
            .all(|(m, score)| m.budget.is_none_or(|b| b.accepts(&score.hi())))
    }

    fn scores(&self, mut point: Vec<Q>) -> Option<Fit> {
        let at: Vec<_> = point[..self.joint.parameters.names.len()]
            .iter()
            .cloned()
            .map(Interval::point)
            .collect();
        if self.joint.domain_truth(&at) != Some(true) {
            return None;
        }
        let mut eval = Residuals::new(self.joint, &at);
        let scores = self
            .metrics
            .iter()
            .map(|m| m.point_score(&mut eval, &point))
            .collect::<Option<Vec<_>>>()?;
        let offsets = point.split_off(self.joint.parameters.names.len());
        self.accepts(&scores).then_some(Fit {
            parameters: at,
            offsets,
            scores,
        })
    }

    fn declared_witness(&self, parameters: &[Interval]) -> Option<Fit> {
        if self.joint.domain_truth(parameters) != Some(true) {
            return None;
        }
        let mut eval = Residuals::new(self.joint, parameters);
        let bases = self
            .metrics
            .iter()
            .map(|m| m.residual(&mut eval))
            .collect::<Option<Vec<_>>>()?;
        let bounds = &self.inner[parameters.len()..];
        let mut proposals = BTreeSet::new();
        for (m, base) in self.metrics.iter().zip(&bases) {
            let offsets = if bounds.is_empty() {
                Vec::new()
            } else {
                minimize(
                    &m.factor_lower,
                    &residual_centers(base),
                    &m.columns,
                    bounds,
                    bounds,
                    &self.sweeps,
                )
                .point
            };
            if proposals.insert(offsets.clone()) {
                let scores: Vec<_> = self
                    .metrics
                    .iter()
                    .zip(&bases)
                    .map(|(m, base)| m.score(base, &m.columns, &offsets))
                    .collect();
                if self.accepts(&scores) {
                    return Some(Fit {
                        parameters: parameters.to_vec(),
                        offsets,
                        scores,
                    });
                }
            }
        }
        None
    }

    /// A local linearization proposes a point for a small nonlinear budget. Only scores()
    /// on the original nonlinear expressions can admit it.
    fn linearized_witness(&self) -> Option<Fit> {
        let dims = self.joint.parameters.names.len();
        if dims == 1 && self.joint.parameters.witness.is_none() {
            return None;
        }
        if dims == 0 || dims > 12 || self.inner.len() != dims || self.metrics[0].rows.len() > 6 {
            return None;
        }
        let start: Vec<_> = self
            .joint
            .parameters
            .witness
            .as_ref()
            .map(|w| w.iter().map(midpoint).collect())
            .unwrap_or_else(|| self.inner.iter().map(midpoint).collect());
        for metric in self
            .metrics
            .iter()
            .filter(|m| m.budget.is_some() && m.affine.is_none())
        {
            let eval = |q: &[Q]| {
                let at: Vec<_> = q.iter().cloned().map(Interval::point).collect();
                Some(residual_centers(
                    &metric.residual(&mut Residuals::new(self.joint, &at))?,
                ))
            };
            let mut point = start.clone();
            for _ in 0..3 {
                let base = eval(&point)?;
                let mut columns = Vec::new();
                for (j, bound) in self.inner.iter().enumerate() {
                    let mut sample = point.clone();
                    let step = bound.width() / q_int(256);
                    if step.is_zero() {
                        columns.push(vec![q_zero(); base.len()]);
                        continue;
                    }
                    let step = if &point[j] + &step <= bound.hi {
                        step
                    } else {
                        -step
                    };
                    sample[j] += &step;
                    columns.push(
                        eval(&sample)?
                            .into_iter()
                            .zip(&base)
                            .map(|(v, b)| (v - b) / &step)
                            .collect(),
                    );
                }
                let bounds: Vec<_> = self
                    .inner
                    .iter()
                    .zip(&point)
                    .map(|(b, c)| Interval::new(&b.lo - c, &b.hi - c))
                    .collect();
                let step = minimize(
                    &metric.factor_lower,
                    &base,
                    &columns,
                    &bounds,
                    &bounds,
                    &self.sweeps,
                )
                .point;
                if step.iter().all(Zero::is_zero) {
                    break;
                }
                for (x, delta) in point.iter_mut().zip(step) {
                    *x += delta;
                }
                if let Some(fit) = self.scores(point.clone()) {
                    return Some(fit);
                }
            }
        }
        None
    }

    fn candidate(&self, at: &[Interval]) -> Option<Fit> {
        let inner = at
            .iter()
            .zip(&self.inner)
            .map(|(a, b)| {
                let lo = a.lo.clone().max(b.lo.clone());
                let hi = a.hi.clone().min(b.hi.clone());
                (lo <= hi).then(|| Interval::new(lo, hi))
            })
            .collect::<Option<Vec<_>>>()?;
        let mut seen = BTreeSet::new();
        self.metrics
            .iter()
            .filter_map(|m| m.candidate(self.joint, &inner, &self.sweeps))
            .chain(restricted(self.joint.theory).then(|| inner.iter().map(midpoint).collect()))
            .filter(|p| seen.insert(p.clone()))
            .find_map(|p| self.scores(p))
    }

    fn lower(&self, at: &[Interval]) -> (Q, bool) {
        let mut joint = q_zero();
        let mut excluded = false;
        let mut eval = Residuals::new(self.joint, &at[..self.joint.parameters.names.len()]);
        for m in &self.metrics {
            let lower = m.lower(&mut eval, at, &self.sweeps);
            excluded |= m.budget.is_some_and(|b| b.rejects(&lower));
            if m.group.is_none() {
                joint = lower;
            }
        }
        (joint, excluded)
    }

    fn global_lower(&self, lo: Q) -> Q {
        self.exterior
            .as_ref()
            .map_or(lo.clone(), |outside| lo.min(outside.clone()))
    }

    fn split(&self, at: &[Interval]) -> Option<[Vec<Interval>; 2]> {
        split_box(at, &self.outer)
    }

    fn feasible(&self, fit: Fit, frontier: Frontier) -> Decision {
        if self.metrics.len() > 1 && self.metrics.iter().any(|m| m.projection.is_some()) {
            // Independent projections relax the common unbounded offset. They certify exclusions only.
            Decision::Inconclusive(None)
        } else {
            Decision::Feasible(fit, frontier)
        }
    }

    fn objective_upper(&self) -> Option<Q> {
        let metric = &self.metrics[0];
        let point = metric.candidate(self.joint, &self.inner, &self.sweeps)?;
        let params: Vec<_> = point[..self.joint.parameters.names.len()]
            .iter()
            .cloned()
            .map(Interval::point)
            .collect();
        if self.joint.domain_truth(&params) != Some(true) {
            return None;
        }
        Some(
            metric
                .point_score(&mut Residuals::new(self.joint, &params), &point)?
                .hi(),
        )
    }

    fn solve(&self) -> Decision {
        self.solve_nodes(SearchCap::BbNodes, self.search.limit(SearchCap::BbNodes))
            .0
    }

    fn solve_nodes(&self, cap: SearchCap, max_nodes: usize) -> (Decision, usize) {
        let mut frontier = Frontier::root(&self.outer);
        if let Some(witness) = &self.joint.parameters.witness
            && let Some(fit) = self.declared_witness(witness)
        {
            return (self.feasible(fit, frontier), 0);
        }
        let mut nodes_used = 0usize;
        for visited in 0..max_nodes {
            let Some((at, parent_lower)) = frontier.pending.pop_front() else {
                return (self.exhausted(frontier), nodes_used);
            };
            nodes_used += 1;
            let domain = self.joint.domain_truth(&at);
            if domain == Some(false) {
                continue;
            }
            if visited == 0
                && let Some(fit) = self.candidate(&at).or_else(|| {
                    (cap == SearchCap::BbNodes)
                        .then(|| self.linearized_witness())
                        .flatten()
                })
            {
                frontier.pending.push_back((at, parent_lower));
                return (self.feasible(fit, frontier), nodes_used);
            }
            let (lo, excluded) = self.lower(&at);
            let lo = lo.max(parent_lower);
            if excluded {
                frontier.exclude(lo);
                continue;
            }
            if visited != 0
                && let Some(fit) = self.candidate(&at)
            {
                frontier.pending.push_back((at, lo));
                return (self.feasible(fit, frontier), nodes_used);
            }
            // A single affine metric has already been optimized over the entire box.
            if self.metrics.len() == 1
                && self.metrics[0].affine.is_some()
                && !restricted(self.joint.theory)
            {
                return (Decision::Inconclusive(self.sweeps.exhaustion()), nodes_used);
            }
            let Some(children) = self.split(&at) else {
                return (Decision::Inconclusive(self.sweeps.exhaustion()), nodes_used);
            };
            frontier
                .pending
                .extend(children.into_iter().map(|c| (c, lo.clone())));
        }
        let decision = if frontier.pending.is_empty() {
            self.exhausted(frontier)
        } else {
            Decision::Inconclusive(Some(Exhaustion {
                cap,
                limit: max_nodes,
                progress: nodes_used,
            }))
        };
        (decision, nodes_used)
    }

    fn exhausted(&self, frontier: Frontier) -> Decision {
        frontier
            .excluded_min
            .map_or(Decision::Inconclusive(self.sweeps.exhaustion()), |lo| {
                Decision::Infeasible(self.global_lower(lo))
            })
    }

    fn refine_parameter_hull(&self, hull: &mut [Interval], witness: &[Interval]) {
        // Keep every offset free. Only a rejected slab, across all the other coordinates,
        // can move an outer endpoint, even when the feasible set is disconnected.
        let mut slab = self.outer.clone();
        let steps = (128 / self.joint.rows.len()).clamp(1, 32);
        for axis in 0..hull.len() {
            for high in [false, true] {
                slab[..hull.len()].clone_from_slice(hull);
                let mut edge = if high { &hull[axis].hi } else { &hull[axis].lo }.clone();
                let anchor = if high {
                    &witness[axis].hi
                } else {
                    &witness[axis].lo
                };
                let mut inner = anchor.clone();
                slab[axis] = Interval::point(edge.clone());
                if edge == inner || !self.rejects(&slab) {
                    continue;
                }
                for _ in 0..steps {
                    let mid = (&edge + &inner) / q_int(2);
                    slab[axis] = if high {
                        Interval::new(mid.clone(), edge.clone())
                    } else {
                        Interval::new(edge.clone(), mid.clone())
                    };
                    if self.rejects(&slab) {
                        edge = mid;
                    } else {
                        inner = mid;
                    }
                    // Resolve the boundary to a thousandth of its distance from the witness.
                    if (&inner - &edge).abs() * q_int(1024) <= (anchor - &edge).abs() {
                        break;
                    }
                }
                if high {
                    hull[axis].hi = edge;
                } else {
                    hull[axis].lo = edge;
                }
            }
        }
    }

    fn rejects(&self, at: &[Interval]) -> bool {
        self.joint.domain_truth(at) == Some(false) || self.lower(at).1
    }

    fn certificate(&self, kernel: &mut Kernel<'_>, fit: &Fit, mut frontier: Frontier) {
        let n = self.joint.parameters.names.len();
        let mut upper = fit.scores[0].hi();
        let joint = &self.metrics[0];
        if joint.affine.is_some()
            && let Some(candidate) = self.objective_upper()
        {
            upper = upper.min(candidate);
        }
        // Bound receipt refinement separately from existence search. Large nonlinear blocks may
        // contain certified quadratures for every row, so visit only the first split.
        let refinements = match (&joint.affine, joint.rows.len()) {
            _ if n == 0 => 1,
            (Some(_), _) => 63,
            (None, 0..=4) => 7,
            _ => 3,
        };
        for _ in 0..refinements {
            let Some((at, parent_lower)) = frontier.pending.pop_front() else {
                break;
            };
            if self.joint.domain_truth(&at) == Some(false) {
                continue;
            }
            let (lo, excluded) = self.lower(&at);
            let lo = lo.max(parent_lower);
            if joint.affine.is_none() && !upper.is_zero() {
                // A point need only be in the declared domain to bound the unconstrained minimum.
                let point: Vec<_> = at.iter().map(midpoint).collect();
                if point
                    .iter()
                    .zip(&self.inner)
                    .all(|(q, b)| b.lo <= *q && *q <= b.hi)
                {
                    let params: Vec<_> = point[..n].iter().cloned().map(Interval::point).collect();
                    if self.joint.domain_truth(&params) == Some(true)
                        && let Some(score) =
                            joint.point_score(&mut Residuals::new(self.joint, &params), &point)
                    {
                        upper = upper.min(score.hi());
                    }
                }
            }
            if excluded {
                frontier.exclude(lo);
            } else if let Some(children) = self.split(&at) {
                frontier
                    .pending
                    .extend(children.into_iter().map(|c| (c, lo.clone())));
            } else {
                frontier.pending.push_back((at, lo));
                break;
            }
        }
        // Include every pending leaf, even one whose only bound was inherited from its parent.
        // Budget-pruned leaves also count toward the unconstrained minimum.
        let lower = frontier
            .pending
            .iter()
            .map(|(_, lo)| lo)
            .chain(frontier.excluded_min.iter())
            .min()
            .unwrap()
            .clone();
        let mut leaves = frontier.pending.into_iter().map(|(at, _)| at);
        let mut hull = leaves
            .next()
            .expect("a certified witness belongs to a surviving leaf");
        hull.truncate(n);
        for at in leaves {
            for (axis, other) in hull.iter_mut().zip(at) {
                *axis = axis.hull(&other);
            }
        }
        if joint.affine.is_none() && (1..=2).contains(&n) {
            self.refine_parameter_hull(&mut hull, &fit.parameters);
        }
        kernel
            .measures
            .insert("chi2_min.lo".into(), q_canonical(&self.global_lower(lower)));
        kernel
            .measures
            .insert("chi2_min.hi".into(), q_canonical(&upper));
        for ((name, &pc), iv) in self
            .joint
            .parameters
            .names
            .iter()
            .zip(&self.joint.parameters.pc)
            .zip(hull)
        {
            record_interval(
                kernel,
                &format!("param.{name}"),
                &iv,
                pc,
                self.joint.parameters.units.get(name),
            );
        }
    }
}
/// Branch on an uncovered core. A set is minimal exactly when every member is the
/// sole hit of at least one core.
fn assumption_hitting_sets(cores: &[BTreeSet<String>]) -> AssumptionHittingSets {
    if cores.iter().any(BTreeSet::is_empty) {
        return AssumptionHittingSets {
            sets: Vec::new(),
            complete: true,
        };
    }
    // Scan sorted cores for shared singletons before spending the search budget.
    let mut singletons: Vec<_> = cores
        .iter()
        .min_by_key(|core| core.len())
        .into_iter()
        .flatten()
        .collect();
    for core in cores {
        let mut names = core.iter().peekable();
        singletons.retain(|id| {
            while names.next_if(|name| name < id).is_some() {}
            names.next_if_eq(id).is_some()
        });
    }
    if singletons.len() > MAX_HITTING_SETS {
        return AssumptionHittingSets {
            sets: singletons
                .into_iter()
                .take(MAX_HITTING_SETS)
                .map(|id| vec![id.clone()])
                .collect(),
            complete: false,
        };
    }
    let mut sets: Vec<_> = singletons
        .iter()
        .map(|&id| BTreeSet::from([id.clone()]))
        .collect();
    let mut seen = BTreeSet::from([BTreeSet::new()]);
    let mut todo = VecDeque::from([BTreeSet::new()]);
    let mut complete = true;
    // Each branch adds one assumption, so the queue visits smaller sets first.
    while let Some(set) = todo.pop_front() {
        if sets.iter().any(|old: &BTreeSet<_>| old.is_subset(&set)) {
            continue;
        }
        if let Some(core) = cores
            .iter()
            .filter(|core| core.is_disjoint(&set))
            .min_by_key(|core| core.len())
        {
            for assumption in core {
                if singletons.binary_search(&assumption).is_ok() {
                    continue;
                }
                let mut next = set.clone();
                next.insert(assumption.clone());
                if !seen.contains(&next) {
                    if seen.len() == MAX_HITTING_SET_STEPS {
                        complete = false;
                        break;
                    }
                    seen.insert(next.clone());
                    todo.push_back(next);
                }
            }
        } else if set.iter().all(|assumption| {
            cores.iter().any(|core| {
                let mut shared = core.intersection(&set);
                shared.next() == Some(assumption) && shared.next().is_none()
            })
        }) {
            if sets.len() == MAX_HITTING_SETS {
                complete = false;
                break;
            }
            sets.push(set);
        }
    }
    let mut sets: Vec<Vec<_>> = sets
        .into_iter()
        .map(|set| set.into_iter().collect())
        .collect();
    sets.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    AssumptionHittingSets { sets, complete }
}

fn core_assumptions(kernel: &Kernel<'_>, core: &[usize]) -> BTreeSet<String> {
    let program = kernel.prog;
    let mut reduced = kernel.cmp.clone();
    reduced.observed = core
        .iter()
        .map(|&i| kernel.cmp.observed[i].clone())
        .collect();
    if let Some(Ok(plan)) = super::compare_plan(kernel.p, Some(program), &reduced) {
        let read = plan.parameters_read();
        for judge in &mut reduced.judges {
            if let Judge::At(bindings) = &mut judge.node {
                bindings.retain(|binding| read.contains(binding.name.text.as_str()));
            }
        }
    }
    let mut ledger = collect_compare_ledger(program, &reduced);
    crate::evaluate::ledger::record_conflict_bindings(&reduced.name, &reduced.judges, &mut ledger);
    let mut assumptions: BTreeSet<_> = ledger.assumptions.into_keys().collect();
    if let Some(findings) = kernel.evidence.findings {
        let mut deps = crate::evaluate::graph::compare_upstreams(program, &reduced);
        let contributing_blocks: BTreeSet<_> = kernel
            .evidence
            .blocks
            .iter()
            .filter(|block| {
                block.observed.iter().any(|obs| {
                    reduced
                        .observed
                        .iter()
                        .any(|path| path.dotted() == obs.dotted())
                })
            })
            .map(|block| block.name.as_str())
            .collect();
        for (name, after) in kernel
            .p
            .active_scopes()
            .flat_map(|scope| scope.dependencies())
        {
            if name == reduced.name || contributing_blocks.contains(name.as_str()) {
                deps.extend(after.iter().map(Path::dotted));
            }
        }
        deps.extend(assumptions.iter().filter_map(|id| {
            Some(
                kernel
                    .p
                    .assumptions
                    .get(id)?
                    .discharge
                    .as_ref()?
                    .claim
                    .dotted(),
            )
        }));
        for finding in deps.iter().filter_map(|dep| findings.get(dep)) {
            assumptions.extend(finding.assumptions.assumptions.keys().cloned());
        }
    }
    assumptions
}

fn conflict_core(
    kernel: &mut Kernel<'_>,
    joint: &Joint<'_>,
    budget: &Budgets,
    lower: Q,
    search: &SearchBudget,
) -> Outcome {
    let mut bb_nodes = 0;
    let cores = enumerate_cores(
        kernel,
        (0..joint.groups.len()).collect(),
        lower.clone(),
        search,
        |subset| decide_exact_subset(joint, subset, budget, search, &mut bb_nodes),
    );
    let core_lower = record_cores(kernel, cores);
    kernel.measures.extend([
        ("chi2_min.lo".into(), q_canonical(&lower)),
        ("core.chi2_min.lo".into(), q_canonical(&core_lower)),
    ]);
    Outcome::Conflict {
        kind: ConflictKind::CertifiedEnclosure,
        method: EvidenceMethod::StatisticalComparison,
        witness: format!(
            "no shared assignment satisfies the declared budgets for core [{}]; joint chi2 >= {}",
            kernel.measures["conflict_core"],
            q_canonical(&core_lower)
        ),
    }
}

#[derive(Clone)]
enum SubsetDecision<T> {
    Feasible,
    Infeasible(T),
    Inconclusive(Option<Exhaustion>),
    BudgetExceeded(Exhaustion),
}

fn decide_exact_subset(
    joint: &Joint<'_>,
    subset: &[usize],
    budgets: &Budgets,
    search: &SearchBudget,
    bb_nodes: &mut usize,
) -> SubsetDecision<Q> {
    let remaining = search.limit(SearchCap::MarcoBbNodes) - *bb_nodes;
    if remaining == 0 {
        return SubsetDecision::BudgetExceeded(
            search.exhausted(SearchCap::MarcoBbNodes, *bb_nodes),
        );
    }
    let subset_limit = search.limit(SearchCap::MarcoSubsetNodes);
    let (cap, limit) = if remaining <= subset_limit {
        (SearchCap::MarcoBbNodes, remaining)
    } else {
        (SearchCap::MarcoSubsetNodes, subset_limit)
    };
    let (decision, used) =
        Problem::new(joint, subset, budgets, true, search).solve_nodes(cap, limit);
    *bb_nodes += used;
    match decision {
        Decision::Feasible(..) => SubsetDecision::Feasible,
        Decision::Infeasible(lower) => SubsetDecision::Infeasible(lower),
        Decision::Inconclusive(Some(exhausted)) if exhausted.cap == SearchCap::MarcoBbNodes => {
            SubsetDecision::BudgetExceeded(search.exhausted(SearchCap::MarcoBbNodes, *bb_nodes))
        }
        Decision::Inconclusive(exhausted) => SubsetDecision::Inconclusive(exhausted),
    }
}

type Core<T> = (Vec<usize>, T);

struct CoreSearch<T> {
    cores: BTreeMap<String, Core<T>>,
    fallback: Option<Core<T>>,
    complete: bool,
    exhaustion: Option<Exhaustion>,
}

fn enumerate_cores<T: Clone>(
    kernel: &Kernel<'_>,
    mut seed: Vec<usize>,
    proof: T,
    search: &SearchBudget,
    mut solve: impl FnMut(&[usize]) -> SubsetDecision<T>,
) -> CoreSearch<T> {
    fn without(core: &[usize], i: usize) -> Vec<usize> {
        core.iter().copied().filter(|&k| k != i).collect()
    }

    fn is_subset(subset: &[usize], superset: &[usize]) -> bool {
        subset.iter().all(|i| superset.contains(i))
    }

    fn known_feasible(subset: &[usize], feasible: &[Vec<usize>]) -> bool {
        subset.is_empty() || feasible.iter().any(|known| is_subset(subset, known))
    }

    fn try_add_feasible(
        feasible: &mut Vec<Vec<usize>>,
        inconclusive: &[Vec<usize>],
        subset: Vec<usize>,
        search: &SearchBudget,
        seed_limit: usize,
    ) -> Result<(), Exhaustion> {
        if known_feasible(&subset, feasible) {
            return Ok(());
        }
        let retained = feasible
            .iter()
            .filter(|known| !is_subset(known, &subset))
            .count();
        if retained + 1 + inconclusive.len() > seed_limit {
            return Err(
                search.exhausted(SearchCap::MarcoSeeds, feasible.len() + inconclusive.len())
            );
        }
        feasible.retain(|known| !is_subset(known, &subset));
        feasible.push(subset);
        Ok(())
    }

    let names = |core: &[usize]| {
        core.iter()
            .map(|&i| kernel.cmp.observed[i].dotted())
            .collect::<Vec<_>>()
            .join(",")
    };
    let mut all: Vec<_> = (0..kernel.cmp.observed.len()).collect();
    all.sort_by_key(|&i| kernel.cmp.observed[i].dotted());
    seed.sort_by_key(|&i| kernel.cmp.observed[i].dotted());
    let mut decisions = BTreeMap::from([(seed.clone(), SubsetDecision::Infeasible(proof))]);
    let mut solves = 0;
    let mut decide = |subset: &[usize]| {
        if let Some(hit) = decisions.get(subset) {
            return hit.clone();
        }
        if solves == search.limit(SearchCap::MarcoSolves) {
            return SubsetDecision::BudgetExceeded(
                search.exhausted(SearchCap::MarcoSolves, solves),
            );
        }
        solves += 1;
        let outcome = solve(subset);
        decisions.insert(subset.to_vec(), outcome.clone());
        outcome
    };
    enum SeedSearch {
        Found(Vec<usize>),
        Exhausted,
        BudgetExceeded,
    }
    // Split around known conflicts and inconclusive seeds so only proved feasible
    // subsets allow their entire downward cone to be skipped.
    fn unexplored(
        seed: Vec<usize>,
        conflicts: &[Vec<usize>],
        feasible: &[Vec<usize>],
        inconclusive: &[Vec<usize>],
        steps: &mut usize,
        limit: usize,
    ) -> SeedSearch {
        let mut pending = vec![seed];
        let mut visited = BTreeSet::new();
        while let Some(seed) = pending.pop() {
            if !visited.insert(seed.clone()) {
                continue;
            }
            if *steps == limit {
                return SeedSearch::BudgetExceeded;
            }
            *steps += 1;
            if known_feasible(&seed, feasible) {
                continue;
            }
            let split = conflicts
                .iter()
                .find(|core| is_subset(core, &seed))
                .or_else(|| inconclusive.iter().find(|unknown| *unknown == &seed));
            if let Some(remove) = split {
                pending.extend(remove.iter().map(|&i| without(&seed, i)));
            } else {
                return SeedSearch::Found(seed);
            }
        }
        SeedSearch::Exhausted
    }
    let mut conflicts = Vec::new();
    let mut feasible = Vec::new();
    let mut inconclusive = Vec::new();
    let mut cores = BTreeMap::new();
    let mut unproved = Vec::new();
    let mut unexplored_steps = 1; // The initial conflict seed is already decided.
    let mut initial = Some(seed);
    let mut exhaustion = None;
    let mut subset_exhaustion = None;
    let seed_limit = search.limit(SearchCap::MarcoSeeds);
    let core_limit = search.limit(SearchCap::ConflictCores);
    while exhaustion.is_none() {
        let mut core = if let Some(seed) = initial.take() {
            seed
        } else {
            match unexplored(
                all.clone(),
                &conflicts,
                &feasible,
                &inconclusive,
                &mut unexplored_steps,
                search.limit(SearchCap::MarcoUnexploredSteps),
            ) {
                SeedSearch::Found(seed) => seed,
                SeedSearch::Exhausted => break,
                SeedSearch::BudgetExceeded => {
                    exhaustion =
                        Some(search.exhausted(SearchCap::MarcoUnexploredSteps, unexplored_steps));
                    break;
                }
            }
        };
        let mut lower = match decide(&core) {
            SubsetDecision::Infeasible(lower) => lower,
            SubsetDecision::Feasible => {
                if let Err(cause) =
                    try_add_feasible(&mut feasible, &inconclusive, core, search, seed_limit)
                {
                    exhaustion = Some(cause);
                    break;
                }
                continue;
            }
            SubsetDecision::Inconclusive(cause) => {
                subset_exhaustion = subset_exhaustion.or(cause);
                let stored = feasible.len() + inconclusive.len();
                if stored >= seed_limit {
                    exhaustion = Some(search.exhausted(SearchCap::MarcoSeeds, stored));
                    break;
                }
                inconclusive.push(core);
                continue;
            }
            SubsetDecision::BudgetExceeded(cause) => {
                exhaustion = Some(cause);
                break;
            }
        };
        let minimal = 'shrink: loop {
            let mut all_feasible = true;
            for &i in core.iter().rev() {
                let trial = without(&core, i);
                if known_feasible(&trial, &feasible) {
                    continue;
                }
                match decide(&trial) {
                    SubsetDecision::Infeasible(bound) => {
                        core = trial;
                        lower = bound;
                        continue 'shrink;
                    }
                    SubsetDecision::BudgetExceeded(cause) => {
                        exhaustion = Some(cause);
                        break 'shrink false;
                    }
                    SubsetDecision::Feasible => {
                        if let Err(cause) = try_add_feasible(
                            &mut feasible,
                            &inconclusive,
                            trial,
                            search,
                            seed_limit,
                        ) {
                            exhaustion = Some(cause);
                            break 'shrink false;
                        }
                    }
                    SubsetDecision::Inconclusive(cause) => {
                        subset_exhaustion = subset_exhaustion.or(cause);
                        all_feasible = false;
                    }
                }
            }
            break all_feasible;
        };
        if minimal {
            if cores.len() == core_limit {
                exhaustion = Some(search.exhausted(SearchCap::ConflictCores, core_limit));
                break;
            }
            cores.insert(names(&core), (core.clone(), lower));
        } else {
            unproved.push((core.clone(), lower));
        }
        conflicts.push(core);
    }
    let mut unresolved_cores = Vec::new();
    for (core, proof) in unproved {
        if core
            .iter()
            .all(|&i| known_feasible(&without(&core, i), &feasible))
        {
            if cores.len() < core_limit {
                cores.insert(names(&core), (core, proof));
                continue;
            }
            exhaustion =
                exhaustion.or_else(|| Some(search.exhausted(SearchCap::ConflictCores, core_limit)));
        }
        unresolved_cores.push((core, proof));
    }
    let fallback = unresolved_cores
        .into_iter()
        .find(|(core, _)| !cores.values().any(|(known, _)| is_subset(known, core)));
    let complete = exhaustion.is_none()
        && fallback.is_none()
        && inconclusive.iter().all(|seed| {
            cores.values().any(|(core, _)| is_subset(core, seed)) || known_feasible(seed, &feasible)
        });
    CoreSearch {
        cores,
        fallback,
        complete,
        exhaustion: if complete {
            None
        } else {
            exhaustion.or(subset_exhaustion)
        },
    }
}

fn record_cores<T>(kernel: &mut Kernel<'_>, search: CoreSearch<T>) -> T {
    let CoreSearch {
        cores,
        fallback,
        complete,
        exhaustion,
    } = search;
    if let Some(exhausted) = exhaustion {
        exhausted.record(&mut kernel.measures, "conflict_core");
    }
    kernel.measures.insert(
        "conflict_cores".into(),
        cores.keys().cloned().collect::<Vec<_>>().join("; "),
    );
    kernel
        .measures
        .insert("conflict_cores.complete".into(), complete.to_string());
    let minimal = !cores.is_empty();
    let assumptions: Vec<_> = cores
        .values()
        .map(|(core, _)| core_assumptions(kernel, core))
        .collect();
    if minimal {
        kernel.assumption_hitting_sets = Some(assumption_hitting_sets(&assumptions));
    }
    let (names, size, proof, assumptions) =
        if let Some((names, (core, proof))) = cores.into_iter().next() {
            (
                names,
                core.len(),
                proof,
                assumptions.into_iter().next().unwrap(),
            )
        } else {
            let (core, proof) = fallback.expect("joint conflict");
            let mut names: Vec<_> = core
                .iter()
                .map(|&i| kernel.cmp.observed[i].dotted())
                .collect();
            names.sort();
            (
                names.join(","),
                core.len(),
                proof,
                core_assumptions(kernel, &core),
            )
        };
    kernel.measures.extend([
        ("conflict_core".to_owned(), names.clone()),
        ("conflict_core.size".to_owned(), size.to_string()),
        (
            "conflict_core.minimal".to_owned(),
            if minimal { "proved" } else { "unproved" }.into(),
        ),
        (
            "conflict_core.assumptions".to_owned(),
            assumptions.into_iter().collect::<Vec<_>>().join(","),
        ),
    ]);
    proof
}

fn display_value(value: &Real) -> String {
    match value {
        Real::Exact(q) => q_canonical(q),
        other => {
            let iv = other.iv();
            format!("[{}, {}]", q_canonical(&iv.lo), q_canonical(&iv.hi))
        }
    }
}

fn in_unit(value: Real, unit: Option<&(String, UnitScale)>) -> Real {
    match unit {
        Some((_, scale)) => value.unscale_unit(scale).expect("nonzero declared unit"),
        None => value,
    }
}

fn unit_name(unit: Option<&(String, UnitScale)>) -> String {
    unit.map_or("SI", |(name, _)| name).to_owned()
}

fn record_interval(
    kernel: &mut Kernel<'_>,
    prefix: &str,
    interval: &Interval,
    pc: i32,
    unit: Option<&(String, UnitScale)>,
) {
    let lo = in_unit(Real::tracked(interval.lo.clone(), pc), unit).lo();
    let hi = in_unit(Real::tracked(interval.hi.clone(), pc), unit).hi();
    kernel.measures.extend([
        (format!("{prefix}.lo"), q_canonical(&lo)),
        (format!("{prefix}.hi"), q_canonical(&hi)),
        (format!("{prefix}.unit"), unit_name(unit)),
    ]);
}

fn add_witness(kernel: &mut Kernel<'_>, problem: &Problem<'_>, fit: &Fit) {
    let params = &problem.joint.parameters;
    let free = params
        .names
        .iter()
        .zip(&fit.parameters)
        .zip(&params.pc)
        .map(|((name, q), &pc)| {
            (
                name,
                Real::from_interval(q.clone()).scale_unit(&UnitScale {
                    exact: q_one(),
                    pc_pow: pc,
                }),
            )
        });
    for (name, value) in free.chain(params.fixed.iter().map(|(name, v)| (name, v.clone()))) {
        let unit = params.units.get(name);
        kernel.measures.insert(
            format!("witness.{name}"),
            display_value(&in_unit(value, unit)),
        );
        kernel
            .measures
            .insert(format!("witness.{name}.unit"), unit_name(unit));
    }
    let offsets = &fit.offsets;
    for (col, q) in problem.offsets.iter().zip(offsets) {
        kernel.measures.insert(
            format!("witness.systematic.{}", col.label),
            display_value(&Real::tracked(q.clone(), col.pc_pow)),
        );
    }
    for ((name, _), q) in problem
        .normals
        .iter()
        .zip(&offsets[problem.offsets.len()..])
    {
        kernel
            .measures
            .insert(format!("witness.gaussian.{name}"), q_canonical(q));
    }
    for (metric, score) in problem.metrics.iter().zip(&fit.scores) {
        if let Some(ids) = metric.group {
            let name = ids
                .iter()
                .map(|&i| kernel.cmp.observed[i].dotted())
                .collect::<Vec<_>>()
                .join(",");
            kernel
                .measures
                .insert(format!("{name}.chi2.hi"), q_canonical(&score.hi()));
        }
    }
}

fn systematics_limited(
    kernel: &mut Kernel<'_>,
    full: &Problem<'_>,
    fit: &Fit,
    zero_lower: &Q,
) -> Outcome {
    add_witness(kernel, full, fit);
    let hi = q_canonical(&fit.scores[0].hi());
    let lo = q_canonical(zero_lower);
    kernel.measures.insert("chi2_no_sys.lo".into(), lo.clone());
    kernel
        .measures
        .insert("chi2_with_sys.hi".into(), hi.clone());
    Outcome::SystematicsLimited {
        limited_by: full
            .offsets
            .iter()
            .zip(&fit.offsets)
            .filter(|(_, q)| !q.is_zero())
            .map(|(col, _)| col.label.clone())
            .collect(),
        enclosure: format!(
            "chi2 without systematics >= {lo}, feasible chi2 with systematics <= {hi}"
        ),
    }
}

fn unresolved(kernel: &mut Kernel<'_>, exhausted: Option<Exhaustion>) -> Outcome {
    Outcome::Unresolved {
        reason: UnresolvedReason::OptimizerInconclusive,
        detail: if let Some(exhausted) = exhausted {
            exhausted.record(&mut kernel.measures, "search");
            exhausted.detail()
        } else {
            "certified bounds and feasible witnesses did not decide the fixed chi2 budget".into()
        },
    }
}

/// A full-domain exclusion for two marginal budgets is also an exclusion for the conjunction.
/// Use the full role plan and parameter box. Skip correlated noise and nontrivial response
/// columns here: their shared coordinates must be carried through a projected solve.
fn exact_pair_conflict<'a>(
    kernel: &mut Kernel<'a>,
    runs: &[ObsRun],
    plan: &'a Plan<'a>,
    params: &Parameters,
    budgets: &Budgets,
    integrals: &IntegralMemo,
    search: &SearchBudget,
) -> Result<Option<Outcome>, Exhaustion> {
    let mut eligible: Vec<_> = runs
        .iter()
        .enumerate()
        .filter(|(i, run)| {
            run.selected.len() <= 4
                && run.shared.is_empty()
                && run.boxes.is_empty()
                && !super::validated::needed(std::slice::from_ref(run))
                && budgets.0.contains_key(&Some(vec![*i]))
        })
        .map(|(i, _)| i)
        .collect();
    eligible.sort_by_key(|&i| std::cmp::Reverse(runs[i].selected.len()));
    let mut pairs = eligible
        .iter()
        .enumerate()
        .flat_map(|(i, &a)| eligible[i + 1..].iter().map(move |&b| [a, b]));
    let limit = search.limit(SearchCap::ExactPairs);
    let mut exhaustion = None;
    for ids in pairs.by_ref().take(limit) {
        let mut reduced = kernel.cmp.clone();
        reduced.observed = ids.map(|i| kernel.cmp.observed[i].clone()).to_vec();
        let Some(Ok(subplan)) = super::compare_plan(kernel.p, Some(kernel.prog), &reduced) else {
            continue;
        };
        let read = subplan.parameters_read();
        let individual_reads = ids.map(|i| {
            let mut single = reduced.clone();
            single.observed = vec![kernel.cmp.observed[i].clone()];
            super::compare_plan(kernel.p, Some(kernel.prog), &single)
                .and_then(Result::ok)
                .map(|plan| plan.parameters_read())
        });
        if let [Some(left), Some(right)] = individual_reads
            && left.is_disjoint(&right)
        {
            continue;
        }

        let mut coordinates = params.clone();
        for i in (0..coordinates.names.len()).rev() {
            if !read.contains(coordinates.names[i].as_str()) {
                let scale = UnitScale {
                    exact: q_one(),
                    pc_pow: coordinates.pc.remove(i),
                };
                let value = Real::from_interval(coordinates.outer.remove(i)).scale_unit(&scale);
                coordinates.fixed.insert(coordinates.names.remove(i), value);
                coordinates.inner.remove(i);
                if let Some(witness) = &mut coordinates.witness {
                    witness.remove(i);
                }
            }
        }
        let subruns = ids.map(|i| runs[i].clone());
        let Ok(joint) = Joint::assemble(kernel.prog, coordinates, &subruns, plan, None, integrals)
        else {
            continue;
        };
        // Deleting other observations marginalizes every applicable cut, including the
        // joint cut. A singleton can violate that cut while passing its named budget.
        let mut budget = Budgets::default();
        for (group, cuts) in &budgets.0 {
            let subset = group.as_ref().map(|group| {
                ids.iter()
                    .enumerate()
                    .filter(|(_, id)| group.contains(id))
                    .map(|(index, _)| index)
                    .collect::<Vec<_>>()
            });
            if !subset.as_ref().is_some_and(Vec::is_empty) {
                budget
                    .0
                    .entry(subset)
                    .or_default()
                    .0
                    .extend_from_slice(&cuts.0);
            }
        }
        let problem = Problem::new(&joint, &[0, 1], &budget, true, search);
        if !problem.metrics.iter().skip(1).any(|m| m.affine.is_some()) {
            continue;
        }
        let decision = problem.solve();
        if let Decision::Infeasible(lower) = decision {
            if let Some(outcome) = ellipsoid::conflict(
                kernel,
                runs,
                plan,
                params,
                budgets,
                ellipsoid::Seed::ExactPair(ids, lower.clone()),
                integrals,
                search,
            ) {
                return Ok(Some(outcome));
            }
            let mut projected = Kernel {
                cmp: &reduced,
                measures: BTreeMap::new(),
                assumption_hitting_sets: None,
                bridge_id: kernel.bridge_id.clone(),
                ..*kernel
            };
            let outcome = conflict_core(&mut projected, &joint, &budget, lower, search);
            kernel.assumption_hitting_sets = projected.assumption_hitting_sets;
            kernel.measures.extend(
                projected
                    .measures
                    .into_iter()
                    .filter(|(k, _)| k.starts_with("core.") || k.starts_with("conflict_core")),
            );
            if runs.len() > ids.len() {
                kernel
                    .measures
                    .insert("conflict_cores.complete".into(), "false".into());
            }
            return Ok(Some(outcome));
        }
        if let Decision::Inconclusive(cause) = decision {
            exhaustion = exhaustion.or(cause);
        }
    }
    if pairs.next().is_some() {
        return Err(search.exhausted(SearchCap::ExactPairs, limit));
    }
    exhaustion.map_or(Ok(None), Err)
}

struct RowPredictionCache {
    axes: Vec<usize>,
    recent: VecDeque<(Vec<Interval>, Vec<Real>)>,
}

impl RowPredictionCache {
    fn new(kernel: &Kernel<'_>, run: &ObsRun, index: usize, params: &Parameters) -> Self {
        let mut single = kernel.cmp.clone();
        single.observed = vec![single.observed[index].clone()];
        let plan = super::compare_plan(kernel.p, Some(kernel.prog), &single).and_then(Result::ok);
        let axes = match plan {
            Some(p) if run.selected.len() <= 64 => {
                let read = p.parameters_read();
                params
                    .names
                    .iter()
                    .enumerate()
                    .filter(|(_, n)| read.contains(n.as_str()))
                    .map(|(i, _)| i)
                    .collect()
            }
            _ => (0..params.names.len()).collect(),
        };
        Self {
            axes,
            recent: VecDeque::new(),
        }
    }

    fn predictions<'a>(
        &mut self,
        kernel: &Kernel<'a>,
        ctx: &mut Ctx<'_>,
        plan: &Plan<'a>,
        run: &ObsRun,
        params: &Parameters,
        values: &[Interval],
    ) -> Run<Vec<Real>> {
        if self.axes.len() == values.len() {
            return kernel.plan_predictions(ctx, run, plan);
        }
        let key: Vec<_> = self.axes.iter().map(|&i| values[i].clone()).collect();
        if let Some((_, v)) = self.recent.iter().find(|(k, _)| k == &key) {
            return Ok(v.clone());
        }
        // Enclose omitted coordinates over their full domain. Even a missed dependency in
        // the proposed cache key cannot turn a point evaluation into a universal bound.
        let mut domain = params.outer.clone();
        for (&i, v) in self.axes.iter().zip(&key) {
            domain[i] = v.clone();
        }
        let saved = std::mem::replace(&mut ctx.globals, params.values(&domain).collect());
        ctx.memo.get_mut().clear();
        let result = kernel.plan_predictions(ctx, run, plan);
        ctx.globals = saved;
        ctx.memo.get_mut().clear();
        let Ok(result) = result else {
            return kernel.plan_predictions(ctx, run, plan);
        };
        if self.recent.len() == 16 {
            self.recent.pop_front();
        }
        self.recent.push_back((key, result.clone()));
        Ok(result)
    }
}

fn discrete_preflight_error(error: Halt) -> Halt {
    match error {
        Halt::Failed(detail) => Halt::Unresolved(format!(
            "cannot certify table access over the parameter box: {detail}"
        )),
        other => other,
    }
}

fn prediction_domain_error(err: &Halt) -> bool {
    match err {
        Halt::Blocked(RefusalReason::DomainViolation, ..) => true,
        Halt::Failed(detail) => {
            detail.ends_with(&super::domain().to_string())
                || detail.contains("power:")
                || detail.contains("divisor enclosure contains zero")
                || detail.contains("quadrature: integrand is not defined")
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn validated_consistency<'a>(
    kernel: &mut Kernel<'a>,
    runs: &[ObsRun],
    plan: &'a Plan<'a>,
    params: &Parameters,
    budgets: &Budgets,
    joint: Option<CovSandwich>,
    (integrals, discrete_access): (&IntegralMemo, bool),
    search: &SearchBudget,
) -> Run<Outcome> {
    let independent_noise = joint.is_none();
    let defects = runs
        .iter()
        .map(|run| kernel.factor_defect(run, runs.iter()))
        .collect::<Run<Vec<_>>>()?;
    let joint_defect = defects.iter().sum::<Q>();
    let dimension_cap = SearchCap::BoxDimensions;
    let blocks = Blocks::prepare_with_box_limit(
        kernel.memo,
        runs,
        joint,
        budgets.0.keys().flatten().cloned(),
        search.limit(dimension_cap),
    )
    .map_err(|halt| match halt {
        Halt::Unresolved(detail) if detail.contains(dimension_cap.name()) => {
            let dimensions = runs
                .iter()
                .flat_map(|r| r.boxes.iter().map(|b| &b.key))
                .collect::<BTreeSet<_>>()
                .len();
            let exhausted = search.exhausted(dimension_cap, dimensions);
            exhausted.record(&mut kernel.measures, "search");
            Halt::Unresolved(exhausted.detail())
        }
        other => other,
    })?;
    let mut predictions: Vec<_> = runs
        .iter()
        .enumerate()
        .map(|(i, r)| RowPredictionCache::new(kernel, r, i, params))
        .collect();
    let scoped = budgets.0.len() > 1;
    let mut boxes = VecDeque::from([params.outer.clone()]);
    let mut checked = 0;
    let mut root_score = None;
    let mut lower: Option<Q> = None;
    let mut upper: Option<Q> = None;
    let mut cx = kernel.comparison_context();
    cx.use_graph_quadrature(integrals);
    let mut local_proposal = None;
    let mut screening_exhaustion = None;
    let mut shared_box_node_limit = None;
    let mut exhaustion = None;
    let mut indivisible = false;
    let box_limit = search.limit(SearchCap::ValidatedBoxes);
    let all: Vec<_> = (0..runs.len()).collect();
    let cuts: BTreeMap<_, _> = budgets
        .0
        .iter()
        .map(|(group, budget)| {
            let group = group.as_deref();
            let defect = group
                .map(|ids| ids.iter().map(|&i| &defects[i]).sum::<Q>())
                .unwrap_or_else(|| joint_defect.clone());
            (group, (budget, defect))
        })
        .collect();
    let box_budgets = blocks.has_boxes().then(|| {
        cuts.iter()
            .flat_map(|(group, (budget, defect))| {
                budget.0.iter().map(move |cut| {
                    // A defect at either endpoint shifts the required bound on the surrogate.
                    (
                        *group,
                        defect,
                        super::factors::with_defect(cut.value.clone(), defect),
                        cut.strict,
                    )
                })
            })
            .collect::<Vec<_>>()
    });
    let box_cuts = box_budgets.as_ref().map(|budgets| {
        let witness: Vec<_> = budgets
            .iter()
            .map(|(group, _, cutoff, strict)| BoxConstraint {
                groups: group.unwrap_or(&all),
                cutoff,
                strict: *strict,
                marginalize: !scoped,
            })
            .collect();
        let domain: Vec<_> = witness
            .iter()
            .map(|cut| BoxConstraint {
                marginalize: true,
                ..*cut
            })
            .collect();
        (budgets, witness, domain)
    });
    let mut shared_exclusion = false;
    let fixed = params.outer.iter().all(Interval::is_point);
    if discrete_access && !params.outer.iter().all(Interval::is_point) {
        cx.globals = params.values(&params.outer).collect();
        for run in runs {
            if let Err(error) = kernel.plan_predictions(&cx, run, plan) {
                return Err(discrete_preflight_error(error));
            }
        }
    }
    while let Some(domain) = boxes.pop_front() {
        checked += 1;
        if params.domain_truth(&cx, plan.theory, &domain) == Some(false) {
            continue;
        }
        let point = if checked == 1 {
            params.witness.clone()
        } else {
            local_proposal.take()
        }
        .unwrap_or_else(|| {
            domain
                .iter()
                .map(|v| Interval::point(midpoint(v)))
                .collect()
        });
        let mut excluded = false;
        let mut domain_node_limit = None;
        let mut split_axes = vec![false; params.names.len()];
        'evaluate: for (witness, values) in [(true, &point), (false, &domain)] {
            if witness
                && (values
                    .iter()
                    .zip(&params.inner)
                    .any(|(x, bound)| x.lo < bound.lo || x.hi > bound.hi)
                    || params.domain_truth(&cx, plan.theory, values) != Some(true))
            {
                continue;
            }
            cx.memo.get_mut().clear();
            cx.globals = params.values(values).collect();
            let splittable = domain.iter().any(|v| !v.is_point());
            let residuals = predictions
                .iter_mut()
                .zip(runs)
                .map(|(cache, run)| {
                    let predicted =
                        cache.predictions(kernel, &mut cx, plan, run, params, values)?;
                    Ok(predicted
                        .iter()
                        .zip(&run.selected)
                        .map(|(p, &i)| run.vals[i].sub(p))
                        .collect())
                })
                .collect::<Run<Vec<_>>>();
            let residuals = match residuals {
                Ok(residuals) => residuals,
                Err(err) if restricted(plan.theory) && prediction_domain_error(&err) => {
                    if (witness && checked == 1 && params.witness.is_some())
                        || (!witness && domain.iter().all(Interval::is_point))
                    {
                        return Err(match err {
                            Halt::Failed(detail) => blocked(RefusalReason::DomainViolation, detail),
                            other => other,
                        });
                    }
                    if witness {
                        continue;
                    }
                    // The enclosure may cross a pole excluded by the feasible theory domain.
                    break;
                }
                Err(Halt::Failed(_)) if splittable => continue,
                Err(Halt::Unresolved(_)) => continue 'evaluate,
                Err(Halt::Blocked(RefusalReason::DomainViolation, _, _)) if !fixed => {
                    continue 'evaluate;
                }
                Err(err) => return Err(err),
            };
            let grams = blocks.grams(residuals)?;
            let mut group_scores = Vec::new();
            let joint = if witness && let Some((budgets, cuts, _)) = &box_cuts {
                let (offsets, scores, joint) =
                    match blocks.check_shared_box_feasibility(&grams, cuts, &all, true)? {
                        BoxFeasibility::Feasible {
                            offsets,
                            scores,
                            joint,
                        } => (offsets, scores, joint),
                        BoxFeasibility::Inconclusive { node_limit } => {
                            domain_node_limit = node_limit;
                            continue;
                        }
                        BoxFeasibility::Infeasible => continue,
                    };
                group_scores.extend(budgets.iter().zip(scores).filter_map(
                    |((group, defect, _, _), score)| group.map(|ids| (ids, score.hi + *defect)),
                ));
                // The solver adds its coordinates to the residual. A forward shift subtracts them.
                for (key, offset) in offsets {
                    kernel.measures.insert(
                        format!("witness.systematic_fraction.{key}"),
                        q_canonical(&-offset),
                    );
                }
                joint
            } else {
                let mut accepted = true;
                // A rejected named cut can discard a witness before computing the joint score.
                for (group, (budget, defect)) in cuts
                    .iter()
                    .filter(|(group, _)| group.is_some())
                    .chain(cuts.get_key_value(&None))
                {
                    let ids = group.unwrap_or(&all);
                    // Scoped budgets must admit one common Gaussian pull. Zero is a shared feasible proposal.
                    let iv = super::factors::with_defect(
                        blocks.range(&grams, ids.iter().copied(), !witness || !scoped)?,
                        defect,
                    );
                    accepted &= budget.accepts(&iv.hi);
                    if witness {
                        if !accepted {
                            break;
                        }
                        if group.is_some() {
                            group_scores.push((ids, iv.hi));
                        }
                    } else if budget.rejects(&iv.lo) {
                        excluded = true;
                    } else if group.is_some() && !budget.accepts(&iv.hi) {
                        for &axis in ids.iter().flat_map(|&i| &predictions[i].axes) {
                            split_axes[axis] = true;
                        }
                    }
                }
                if witness && !accepted {
                    continue;
                }
                if !witness
                    && !excluded
                    && let Some((_, _, cuts)) = &box_cuts
                {
                    match blocks.check_shared_box_feasibility(&grams, cuts, &all, true)? {
                        BoxFeasibility::Infeasible => {
                            excluded = true;
                            shared_exclusion = true;
                        }
                        BoxFeasibility::Inconclusive { node_limit } => {
                            domain_node_limit = domain_node_limit.or(node_limit);
                        }
                        BoxFeasibility::Feasible { .. } => {}
                    }
                }
                blocks.range(&grams, 0..runs.len(), true)?
            };
            let joint = super::factors::with_defect(joint, &joint_defect);
            if witness {
                for (ids, score) in group_scores {
                    let name = ids
                        .iter()
                        .map(|&i| kernel.cmp.observed[i].dotted())
                        .collect::<Vec<_>>()
                        .join(",");
                    kernel
                        .measures
                        .insert(format!("{name}.chi2.hi"), q_canonical(&score));
                }
                kernel.put_bound("chi2.lo", &joint.lo, false);
                kernel.put_bound("chi2.hi", &joint.hi, true);
                for (name, x) in &cx.globals {
                    let unit = params.units.get(name);
                    kernel.measures.insert(
                        format!("witness.{name}"),
                        display_value(&in_unit(x.clone(), unit)),
                    );
                    kernel
                        .measures
                        .insert(format!("witness.{name}.unit"), unit_name(unit));
                }
                let hashes = runs
                    .iter()
                    .filter_map(|r| match &r.noise {
                        Noise::Dense(_, s) | Noise::Cov(_, s) => Some(s.as_str()),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                return Ok(Outcome::Compared {
                    record: kernel.record(
                        runs,
                        &Model::Plan(plan),
                        "chi2",
                        super::real_text(&Real::from_interval(joint)),
                        "1",
                        Some(hashes.join(";")),
                    ),
                });
            }
            if !witness && checked == 1 {
                root_score = Some(joint.clone());
            }
            if !witness && excluded {
                lower = Some(lower.map_or(joint.lo.clone(), |v| v.min(joint.lo)));
                upper = Some(upper.map_or(joint.hi.clone(), |v| v.max(joint.hi)));
            }
        }
        if excluded {
            continue;
        }
        shared_box_node_limit = shared_box_node_limit.or(domain_node_limit);
        if checked == 1 && joint_defect.is_zero() && !restricted(plan.theory) {
            if let Some(conflict) = ellipsoid::conflict(
                kernel,
                runs,
                plan,
                params,
                budgets,
                ellipsoid::Seed::Projected(None),
                integrals,
                search,
            ) {
                return Ok(conflict);
            }
            if independent_noise {
                match exact_pair_conflict(kernel, runs, plan, params, budgets, integrals, search) {
                    Ok(Some(conflict)) => return Ok(conflict),
                    Ok(None) => {}
                    Err(cause) => screening_exhaustion = Some(cause),
                }
            }
        }
        if checked == 1 && checked < box_limit && !domain.iter().all(Interval::is_point) {
            local_proposal = proposal::point(kernel, runs, plan, params, budgets, integrals);
            if local_proposal.is_some() {
                boxes.push_front(domain);
                continue;
            }
        }
        let Some((at, v)) = domain
            .iter()
            .enumerate()
            .filter(|(_, v)| !v.is_point())
            .max_by_key(|(i, v)| (v.width() / params.outer[*i].width(), split_axes[*i]))
        else {
            indivisible = true;
            continue;
        };
        // The cap stops refinement, not validation: boxes already queued are still
        // certified, so a partition reached within the budget can exclude the domain.
        if checked >= box_limit {
            exhaustion = Some(search.exhausted(SearchCap::ValidatedBoxes, checked));
            break;
        }
        let mid = midpoint(v);
        let mut lhs = domain.clone();
        let mut rhs = domain;
        lhs[at].hi = mid.clone();
        rhs[at].lo = mid;
        boxes.push_back(lhs);
        boxes.push_back(rhs);
    }
    if indivisible || exhaustion.is_some() {
        if let Err(err @ Halt::Blocked(..)) = params.certify_nonempty(&cx, plan.theory, search) {
            return Err(err);
        }
        if let Some(root) = &root_score {
            kernel.put_bound("chi2.lo", &root.lo, false);
            kernel.put_bound("chi2.hi", &root.hi, true);
        }
        if let Some(screening) = screening_exhaustion {
            screening.record(&mut kernel.measures, "search.screening");
        }
        if let Some(limit) = shared_box_node_limit {
            kernel.measures.extend([
                (
                    "search.shared_box.exhausted_cap".into(),
                    "max_shared_box_nodes".into(),
                ),
                (
                    "search.shared_box.exhausted_limit".into(),
                    limit.to_string(),
                ),
                (
                    "search.shared_box.exhausted_progress".into(),
                    limit.to_string(),
                ),
            ]);
        }
        let detail = if let Some(exhausted) = exhaustion {
            exhausted.record(&mut kernel.measures, "search");
            exhausted.detail()
        } else if let Some(limit) = shared_box_node_limit {
            format!(
                "shared bounded-offset search reached max_shared_box_nodes (progress {limit}, limit {limit}) at an indivisible parameter point"
            )
        } else {
            "validated enclosures straddle a block budget at an indivisible point".into()
        };
        return Err(Halt::Unresolved(detail));
    }
    params.certify_nonempty(&cx, plan.theory, search)?;
    if let (Some(lo), Some(hi)) = (lower, upper) {
        kernel.put_bound("chi2.lo", &lo, false);
        kernel.put_bound("chi2.hi", &hi, true);
    }
    kernel.measures.extend([
        ("conflict_core.minimal".into(), "unproved".into()),
        ("conflict_cores.complete".into(), "false".into()),
    ]);
    Ok(Outcome::Conflict {
        kind: ConflictKind::CertifiedEnclosure,
        method: EvidenceMethod::StatisticalComparison,
        witness: if shared_exclusion {
            "certified block budgets admit no shared bounded offsets anywhere in the parameter domain"
        } else {
            "a certified block lower bound exceeds its budget throughout the parameter domain"
        }
        .into(),
    })
}

fn check_scoped_conditioning(
    kernel: &Kernel<'_>,
    blocks: &[&ResolvedCompare],
    findings: &BTreeMap<String, Finding>,
) -> Run<()> {
    let discharged: Vec<_> = kernel
        .cmp
        .judges
        .iter()
        .flat_map(|judge| match &judge.node {
            Judge::Assuming(paths) => paths.as_slice(),
            _ => &[],
        })
        .collect();
    for cmp in blocks {
        let planned = crate::evaluate::roles::compare_plan(kernel.p, Some(kernel.prog), cmp);
        let observed: Vec<_> = cmp
            .observed
            .iter()
            .map(|o| &kernel.p.observables[&o.dotted()])
            .collect();
        let ledger = &findings[&cmp.name].assumptions.assumptions;
        let mut scoped = (*cmp).clone();
        let proved: Vec<_> = discharged
            .iter()
            .filter(|p| {
                ledger
                    .get(&p.dotted())
                    .is_some_and(|a| a.discharged_by.is_some())
            })
            .map(|p| (**p).clone())
            .collect();
        if !proved.is_empty() {
            scoped.judges.push(crate::syntax::span::Spanned {
                node: Judge::Assuming(proved),
                span: cmp.span,
            });
        }
        let mut scoped_kernel = Kernel {
            cmp: &scoped,
            measures: BTreeMap::new(),
            bridge_id: None,
            assumption_hitting_sets: None,
            ..*kernel
        };
        scoped_kernel.gate_conditioning(&observed, &planned)?;
    }
    Ok(())
}

fn plan_has_discrete_access<'a>(ev: Ev<'a>, plan: &'a Plan<'a>) -> bool {
    let ev = Ev {
        plan: Some(plan),
        ..ev
    };
    plan.owners().into_iter().any(|owner| {
        let ev = Ev {
            owner: Some(owner),
            theory: ev.arm_theory(owner),
            ..ev
        };
        plan.arms_of(owner).into_iter().any(|arm| {
            evaluation_dependencies(
                ev,
                &arm.body,
                arm.binders
                    .iter()
                    .map(|binder| binder.text.as_str())
                    .collect(),
                &Env::new(),
                true,
            )
            .1
        })
    })
}

fn observation_domain_error(run: &ObsRun, detail: &str) -> Halt {
    Halt::Blocked(
        RefusalReason::DomainViolation,
        Some(run.name.clone()),
        format!(
            "cannot certify the validity domain of `{}`: {detail}",
            run.name
        ),
    )
}

fn evaluate<'k>(
    kernel: &mut Kernel<'k>,
    planned: &'k Planned<'k>,
    memo: &ComparisonMemo,
    search: &SearchBudget,
) -> Run<Outcome> {
    let super::ComparisonEvidence {
        blocks, findings, ..
    } = kernel.evidence;
    let integrals = &memo.integrals;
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
    let mut ctx = kernel.comparison_context();
    ctx.graph_integrals = integrals.clone();
    let ev = Ev::root(&ctx, None, &one);
    let mut budget = Budgets::read(kernel, &ev, blocks)?;
    let check_conditioning = |kernel: &mut Kernel<'k>| match findings.filter(|_| !blocks.is_empty())
    {
        Some(findings) => check_scoped_conditioning(kernel, blocks, findings),
        None => kernel.gate_conditioning(&observed, planned),
    };
    if matches!(planned, Some(Err(_))) {
        check_conditioning(kernel)?;
    }
    let plan = resolve_plan(kernel.cmp, planned)?;
    let guarded = crate::evaluate::graph::prediction_guard(kernel.p, plan).is_some();
    let parameters = Parameters::read(kernel.cmp, &ev, plan)?;
    let discrete_access = plan_has_discrete_access(ev, plan);
    for ((name, iv), &pc) in parameters
        .names
        .iter()
        .zip(&parameters.outer)
        .zip(&parameters.pc)
    {
        record_interval(
            kernel,
            &format!("at.{name}"),
            iv,
            pc,
            parameters.units.get(name),
        );
    }
    for (name, value) in &parameters.fixed {
        kernel.measures.insert(
            format!("at.{name}.fixed"),
            display_value(&in_unit(value.clone(), parameters.units.get(name))),
        );
        kernel.measures.insert(
            format!("at.{name}.unit"),
            unit_name(parameters.units.get(name)),
        );
    }
    kernel.gate_assets(&observed, planned)?;
    if let Some(detail) = super::detect_circular_calibration(kernel.prog, kernel.cmp) {
        return Err(blocked(RefusalReason::CircularCalibration, detail));
    }
    if let Some(detail) = super::detect_aliased_data_leaves(kernel.prog, kernel.cmp) {
        kernel.measures.extend(detail.measures);
        return Err(blocked(
            RefusalReason::UnknownDatasetDependence,
            detail.detail,
        ));
    }
    check_conditioning(kernel)?;
    kernel.bridge_id = Some(plan.id());
    let model = Model::Plan(plan);
    kernel.gate_covariate_masks(&observed, Some(&model))?;
    for obs in &observed {
        kernel.gate_axes(&[*obs], &model)?;
    }
    let mut domain = kernel.comparison_context();
    let domain_outer = parameters.domain_enclosure(&ctx, plan.theory)?;
    let coordinates = kernel.model_coordinates(&observed, &model, |compare, plan, role| {
        parameters.check_validity_domain(
            &ctx,
            plan.theory,
            &domain_outer,
            search,
            "rule validity",
            |at| {
                domain.globals = parameters.values(at).collect();
                domain.memo.get_mut().clear();
                super::rule_validity::check_model_coordinate(&domain, compare, plan, role)
            },
        )?;
        domain.globals = parameters.values(&domain_outer).collect();
        domain.memo.get_mut().clear();
        super::rule_validity::model_coordinate(&domain, plan, role)
    })?;
    ctx.model_coordinates = coordinates;
    let runs = kernel.forward_observations(&ctx, &observed, &model, memo)?;
    budget.add_calibrated(kernel, blocks, &runs)?;
    super::systematics::gate(&runs)?;
    kernel.gate_forward_models(&observed, &runs, planned)?;
    let structured_predictions = super::super::graph::has_structured_predictions(kernel.p, plan);
    let joint = super::correlated::assemble(kernel.prog, &ctx, &runs)?;
    let fixed = parameters.outer.iter().all(Interval::is_point);
    if guarded {
        let rows = runs
            .iter()
            .flat_map(|run| {
                run.selected
                    .iter()
                    .map(|&row| Prediction::for_row(run, row, plan))
            })
            .collect::<Run<Vec<_>>>()?;
        certify_def_domains(kernel.prog, &parameters, &rows)?;
    }
    let validated = super::validated::needed(&runs)
        || (joint.is_some() && runs.iter().map(|r| r.selected.len()).sum::<usize>() > 64);
    if validated {
        domain.use_graph_quadrature(integrals);
    }
    if super::rule_validity::needed(plan) {
        parameters.check_validity_domain(
            &ctx,
            plan.theory,
            &domain_outer,
            search,
            "rule validity",
            |at| {
                if validated {
                    domain.globals = parameters.values(at).collect();
                    domain.memo.get_mut().clear();
                    super::rule_validity::check(&domain, kernel.cmp, &runs, plan, |ev, expr| {
                        ev.real(expr, &Env::new())
                    })
                } else {
                    let globals = parameters
                        .values(at)
                        .map(|(name, value)| (name, V::new(value)))
                        .collect();
                    super::rule_validity::check(&ctx, kernel.cmp, &runs, plan, |ev, expr| {
                        GraphEval::new(*ev, plan.theory.or(ev.theory), &globals)
                            .eval(expr, &Env::new())
                            .and_then(V::into_real)
                    })
                }
            },
        )?;
    }
    let parameters = Parameters {
        outer: domain_outer,
        ..parameters
    };
    if validated {
        for (obs, run) in observed.iter().zip(&runs) {
            let bounded_factor = kernel
                .factors
                .get(&run.name)
                .is_some_and(|f| !f.validity_domain.is_empty());
            if bounded_factor || kernel.has_validity_premises(obs) {
                parameters.check_validity_domain(
                    &ctx,
                    plan.theory,
                    &parameters.outer,
                    search,
                    "observation validity",
                    |at| {
                        domain.globals = parameters.values(at).collect();
                        domain.memo.get_mut().clear();
                        let preds =
                            kernel.plan_predictions(&domain, run, plan).map_err(
                                |err| match err {
                                    Halt::Failed(detail) => observation_domain_error(run, &detail),
                                    other => other,
                                },
                            )?;
                        kernel.check_factor_predictions(run, &preds)?;
                        kernel.gate_validity(&ctx, run, Some(&preds))
                    },
                )?;
            } else if fixed || structured_predictions {
                domain.globals = parameters.values(&parameters.outer).collect();
                domain.memo.get_mut().clear();
                match kernel.plan_predictions(&domain, run, plan) {
                    Ok(_) | Err(Halt::Failed(_)) => {}
                    Err(Halt::Unresolved(_)) if !fixed => {}
                    Err(halt) => return Err(halt),
                }
            }
        }
        return validated_consistency(
            kernel,
            &runs,
            plan,
            &parameters,
            &budget,
            joint,
            (integrals, discrete_access),
            search,
        );
    }
    let independent_noise = joint.is_none();
    let mut joint = Joint::assemble(kernel.prog, parameters, &runs, plan, joint, integrals)?;
    if budget.0.keys().any(Option::is_some)
        && !joint.gaussian.is_empty()
        && joint.factors.borrow_mut().get(&joint.noise.lo).is_none()
    {
        return Err(Halt::Unresolved("named budgets require a positive conditional covariance after separating cross-block Gaussian nuisances".into()));
    }
    if fixed || structured_predictions || discrete_access {
        let rows: Vec<_> = (0..joint.rows.len()).collect();
        if let Err(error) = joint.predict(&rows, &joint.parameters.outer) {
            if matches!(error, EvalError::DefGuard(_)) {
                return Err(error.into());
            }
            if discrete_access && !fixed {
                return Err(discrete_preflight_error(error.into()));
            }
            match error {
                EvalError::PartialDomain(detail) if fixed => {
                    return Err(blocked(RefusalReason::DomainViolation, detail));
                }
                EvalError::Unresolved(_) if !fixed => {}
                error => match Halt::from(error) {
                    Halt::Failed(_) => {}
                    halt => return Err(halt),
                },
            }
        }
    }
    for (index, (obs, run)) in observed.iter().zip(&runs).enumerate() {
        if kernel.has_validity_premises(obs) {
            let rows: Vec<_> = joint.groups[index].clone().collect();
            joint.parameters.check_validity_domain(
                &ctx,
                plan.theory,
                &joint.parameters.outer,
                search,
                "observation validity",
                |at| {
                    let preds = joint.predict(&rows, at).map_err(|err| match err {
                        EvalError::DefGuard(failure) => Halt::DefGuard(failure),
                        EvalError::Unresolved(_) => Halt::Unresolved(format!(
                            "cannot certify the validity domain of `{}`: {err}",
                            run.name
                        )),
                        err => observation_domain_error(run, &err.to_string()),
                    })?;
                    kernel.gate_validity(&ctx, run, Some(&preds))
                },
            )?;
        }
    }
    for run in &runs {
        require_uncertainty(&run.unspecified_uncertainty)?;
    }
    if !blocks.is_empty()
        && !restricted(plan.theory)
        && joint.rows.len() > 16
        && let Some(conflict) = ellipsoid::conflict(
            kernel,
            &runs,
            plan,
            &joint.parameters,
            &budget,
            ellipsoid::Seed::Projected(Some(&joint)),
            integrals,
            search,
        )
    {
        return Ok(conflict);
    }
    if independent_noise && joint.parameters.witness.is_none() && joint.rows.len() >= 12 {
        joint.parameters.witness =
            proposal::point(kernel, &runs, plan, &joint.parameters, &budget, integrals);
    }
    let outcome = solve_joint(kernel, &joint, &budget, &runs, &model, search)?;
    if matches!(outcome, Outcome::Conflict { .. }) {
        let groups: Vec<_> = (0..joint.groups.len()).collect();
        if let Some(upper) =
            Problem::new(&joint, &groups, &Budgets::default(), true, search).objective_upper()
        {
            kernel
                .measures
                .insert("chi2_min.hi".into(), q_canonical(&upper));
        }
    }
    if let Some(tension) = partition_tension(kernel, &joint, blocks, findings, search) {
        kernel
            .measures
            .insert("q_dmap.lo".into(), q_canonical(&tension.lo));
        kernel
            .measures
            .insert("q_dmap.hi".into(), q_canonical(&tension.hi));
    }
    Ok(outcome)
}

fn minimum(measures: &BTreeMap<String, String>) -> Option<Interval> {
    let get = |key| super::q_from_str(measures.get(key)?);
    Some(Interval::new(get("chi2_min.lo")?, get("chi2_min.hi")?))
}

fn partition_tension(
    kernel: &Kernel<'_>,
    joint: &Joint<'_>,
    blocks: &[&ResolvedCompare],
    findings: Option<&BTreeMap<String, Finding>>,
    search: &SearchBudget,
) -> Option<Interval> {
    let total = minimum(&kernel.measures)?;
    let partitions: Vec<Vec<usize>> = if blocks.is_empty() {
        (0..joint.groups.len()).map(|i| vec![i]).collect()
    } else {
        blocks
            .iter()
            .map(|b| {
                b.observed
                    .iter()
                    .map(|o| {
                        kernel.cmp.observed.iter().position(|p| {
                            symbol(kernel.p, &p.dotted()) == symbol(kernel.p, &o.dotted())
                        })
                    })
                    .collect::<Option<Vec<_>>>()
            })
            .collect::<Option<_>>()?
    };
    let mut used = BTreeSet::new();
    if partitions.len() < 2 || partitions.iter().flatten().any(|index| !used.insert(index)) {
        return None;
    }
    for (i, groups) in partitions.iter().enumerate() {
        for other in &partitions[..i] {
            if groups.iter().any(|&a| {
                other.iter().any(|&b| {
                    kernel
                        .p
                        .correlation(
                            &kernel.cmp.observed[a].dotted(),
                            &kernel.cmp.observed[b].dotted(),
                        )
                        .is_some()
                })
            }) {
                return None;
            }
        }
    }
    for weights in joint
        .gaussian
        .values()
        .chain(joint.boxes.iter().map(|c| &c.weights))
    {
        if partitions
            .iter()
            .filter(|ids| {
                ids.iter()
                    .any(|&i| joint.groups[i].clone().any(|j| !weights[j].is_zero()))
            })
            .count()
            > 1
        {
            return None;
        }
    }
    let mut sum = Interval::from_int(0);
    let unconstrained = Budgets::default();
    for (i, groups) in partitions.iter().enumerate() {
        let bounds = if let Some((block, findings)) = blocks.get(i).zip(findings) {
            minimum(&findings.get(&block.name)?.measures)?
        } else {
            let block = Problem::new(joint, groups, &unconstrained, true, search);
            Interval::new(block.lower(&block.outer).0, block.objective_upper()?)
        };
        sum = sum.add(&bounds);
    }
    Some(total.sub(&sum))
}

fn solve_joint(
    kernel: &mut Kernel<'_>,
    joint: &Joint<'_>,
    budget: &Budgets,
    runs: &[ObsRun],
    model: &Model<'_>,
    search: &SearchBudget,
) -> Run<Outcome> {
    let conflict = |kernel: &mut Kernel<'_>, lower| {
        joint.certify_nonempty(search)?;
        Ok(conflict_core(kernel, joint, budget, lower, search))
    };
    let undecided = |kernel: &mut Kernel<'_>, cause| {
        if let Err(err @ Halt::Blocked(..)) = joint.certify_nonempty(search) {
            return Err(err);
        }
        Ok(unresolved(kernel, cause))
    };
    if let Some(unbounded) = joint.boxes.iter().find(|col| col.bound.is_none()) {
        joint.certify_nonempty(search)?;
        let rows: Vec<_> = (0..joint.rows.len()).collect();
        let mut ctx = Ctx::new(joint.program);
        ctx.graph_integrals = joint.integrals.clone();
        joint.parameters.check_validity_domain(
            &ctx,
            joint.theory,
            &joint.parameters.outer,
            search,
            "prediction definedness",
            |at| {
                joint
                    .predict(&rows, at)
                    .map(|_| ())
                    .map_err(|err| match err {
                        EvalError::Unresolved(detail) => Halt::Unresolved(detail),
                        err => blocked(
                            RefusalReason::DomainViolation,
                            format!("the model is undefined on its parameter box: {err}"),
                        ),
                    })
            },
        )?;
        let groups: Vec<_> = (0..joint.groups.len()).collect();
        match Problem::new(joint, &groups, budget, true, search).solve() {
            Decision::Infeasible(lower) => {
                return Ok(conflict_core(kernel, joint, budget, lower, search));
            }
            Decision::Inconclusive(Some(exhausted)) => {
                exhausted.record(&mut kernel.measures, "search");
            }
            _ => {}
        }
        return Ok(Outcome::NonIdentifiable {
            method: EvidenceMethod::StatisticalComparison,
            degeneracy_witness: format!(
                "`{}` is unbounded along a nonzero response",
                unbounded.label
            ),
        });
    }
    let groups: Vec<_> = (0..joint.groups.len()).collect();
    let nominal = Problem::new(joint, &groups, budget, false, search);
    let full =
        (!joint.boxes.is_empty()).then(|| Problem::new(joint, &groups, budget, true, search));
    let compared =
        |kernel: &mut Kernel<'_>, problem: &Problem<'_>, fit: Fit, frontier: Frontier| {
            add_witness(kernel, problem, &fit);
            if problem.offsets.is_empty()
                && let Some(full) = &full
            {
                // Nominal feasibility is sufficient, but the receipt covers all allowed shifts.
                full.certificate(kernel, &fit, Frontier::root(&full.outer));
            } else {
                problem.certificate(kernel, &fit, frontier);
            }
            let (key, value) = match &fit.scores[0] {
                Real::Exact(q) => ("chi2", q_canonical(q)),
                other => ("chi2.hi", q_canonical(&other.hi())),
            };
            kernel.measures.insert(key.into(), value.clone());
            let cov: Vec<_> = runs
                .iter()
                .filter_map(|r| match &r.noise {
                    Noise::Cov(_, sha) => Some(sha.as_str()),
                    _ => None,
                })
                .collect();
            Outcome::Compared {
                record: kernel.record(
                    runs,
                    model,
                    key,
                    value,
                    "dimensionless",
                    (!cov.is_empty()).then(|| cov.join(";")),
                ),
            }
        };

    if let (Some(full), Some(witness)) = (&full, &joint.parameters.witness) {
        if let Some(fit) = nominal.declared_witness(witness) {
            return Ok(compared(
                kernel,
                &nominal,
                fit,
                Frontier::root(&nominal.outer),
            ));
        }
        if let Some(fit) = full.declared_witness(witness) {
            let (lo, excluded) = nominal.lower(&nominal.outer);
            return Ok(if excluded {
                systematics_limited(kernel, full, &fit, &nominal.global_lower(lo))
            } else {
                compared(kernel, full, fit, Frontier::root(&full.outer))
            });
        }
    }

    let (no_sys_lower, nominal_exhaustion) = match nominal.solve() {
        Decision::Feasible(fit, frontier) => return Ok(compared(kernel, &nominal, fit, frontier)),
        Decision::Infeasible(lo) => (Some(lo), None),
        Decision::Inconclusive(cause) => (None, cause),
    };
    let Some(full) = &full else {
        return match no_sys_lower {
            Some(lo) => conflict(kernel, lo),
            None => undecided(kernel, nominal_exhaustion),
        };
    };
    Ok(match full.solve() {
        Decision::Feasible(fit, frontier) => match (no_sys_lower, nominal_exhaustion) {
            (Some(lo), _) => systematics_limited(kernel, full, &fit, &lo),
            (None, Some(exhausted)) => {
                exhausted.record(&mut kernel.measures, "search.no_sys");
                exhausted.record(&mut kernel.measures, "search");
                return Err(Halt::Unresolved(format!(
                    "the nominal no-systematics check hit a search cap, so SystematicsLimited versus NotContradicted cannot be certified: {}",
                    exhausted.detail()
                )));
            }
            (None, None) => compared(kernel, full, fit, frontier),
        },
        Decision::Infeasible(lo) => return conflict(kernel, lo),
        Decision::Inconclusive(cause) => return undecided(kernel, cause.or(nominal_exhaustion)),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::{MemoryStore, check, check_with_modules};
    use crate::domain::Disposition;
    use crate::evaluate::num::q_rat;
    use crate::syntax::diag::Severity;
    use crate::syntax::span::SourceFile;
    use sha2::{Digest, Sha256};

    #[test]
    fn shared_singleton_survives_the_hitting_set_search_cap() {
        let cores = ['a', 'b'].map(|group| {
            (0..4095)
                .map(|i| format!("obs.{group}{i:04}"))
                .chain([String::from("obs.z")])
                .collect()
        });
        let hits = assumption_hitting_sets(&cores);
        assert!(!hits.complete);
        assert_eq!(hits.sets.first().unwrap(), &["obs.z"]);
        assert!(
            hits.sets[1..]
                .iter()
                .all(|set| !set.iter().any(|id| id == "obs.z"))
        );
    }

    const AFFINE: &str = r#"
assumption a.x : CalibrationAndInstrument
assumption a.y : CalibrationAndInstrument
assumption a.sum : StatisticalModel
assumption a.unrelated : CalibrationAndInstrument
assumption t.linearity : MathematicalPremise
assumption stat.judgment : StatisticalModel

role x : Dimensionless
measurement obs_x : x as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming a.x
}
role y : Dimensionless
measurement obs_y : y as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming a.y
}
role sum_role : Dimensionless
measurement obs_sum : sum_role as Dimensionless {
  value 6
  noise gaussian(sigma = 1) assuming a.sum
}
role anchor : Dimensionless
measurement obs_anchor : anchor as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming a.unrelated
}

theory network {
  x : Dimensionless
  y : Dimensionless
  scale : Dimensionless
  def linear_sum = scale * (x + y)
  assume t.linearity
  predict x = x
  predict y = y
  predict sum_role = linear_sum
  predict anchor = 0
}

compare agreement : obs_x, obs_y, obs_sum, obs_anchor ~ network
  at x in [-2, 6], y in [-2, 6], scale = 1
  accept chi2 <= 1
  assuming stat.judgment
  by consistency_graph
"#;

    const SINGLE: &str = r#"
role demo : Dimensionless
measurement obs : demo as Dimensionless {
  value 3
  noise gaussian(sigma = 1)
}
theory model {
  theta : Dimensionless
  predict demo = theta
}
compare agreement : obs ~ model.demo
  at theta = 0
  accept chi2 <= 1
  by consistency_graph
"#;

    const NONLINEAR: &str = r#"
role h : km/s/Mpc
measurement obs_h : h as km/s/Mpc {
  value 1 km/s/Mpc
  noise gaussian(sigma = 0.1 km/s/Mpc)
}
role rd : Mpc
measurement obs_rd : rd as Mpc {
  value 1 Mpc
  noise gaussian(sigma = 0.1 Mpc)
}
role product : km/s
measurement obs_product : product as km/s {
  value 3 km/s
  noise gaussian(sigma = 0.1 km/s)
}
role anchor : Dimensionless
measurement obs_anchor : anchor as Dimensionless {
  value 0
  noise gaussian(sigma = 1)
}

def times(x : km/s/Mpc, y : Mpc) : km/s = x * y
theory network {
  H0 : km/s/Mpc
  r_d : Mpc
  def model_product = times(H0, r_d)
  predict h = H0
  predict rd = r_d
  predict product = model_product
  predict anchor = 0
}

compare agreement : obs_h, obs_rd, obs_product, obs_anchor ~ network
  at H0 in [0 km/s/Mpc, 4 km/s/Mpc], r_d in [0 Mpc, 4 Mpc]
  accept chi2 <= 1
  by consistency_graph
"#;

    fn checked_finding(report: crate::check::Report) -> Finding {
        let errors: Vec<_> = report
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        assert!(errors.is_empty(), "{errors:#?}");
        report.findings.get("agreement").unwrap().clone()
    }

    fn run(src: &str) -> Finding {
        checked_finding(check(
            &[SourceFile::new("network.plumb", src)],
            &MemoryStore::default(),
        ))
    }

    fn run_with_budget(src: &str, search: &SearchBudget) -> Finding {
        run_with_budget_and_store(src, search, &MemoryStore::default())
    }

    fn run_with_budget_and_store(src: &str, search: &SearchBudget, store: &MemoryStore) -> Finding {
        let prepared = crate::check::prepare(
            &[SourceFile::new("network.plumb", src)],
            &BTreeMap::new(),
            store,
            None,
        )
        .unwrap();
        evaluate_consistency_graph_with_budget(
            &prepared.program,
            &prepared.program.resolved.compares["agreement"],
            search,
        )
    }

    const DENSE_ARTIFACTS: &str = r#"
role demo : Dimensionless
artifact axis : Axes from "axes.json" rows 2
artifact cov : CSV layout count_prefixed delimiter " " from "cov.csv" axes axis, axis
"#;

    fn dense_store(cross_covariance: &str) -> MemoryStore {
        let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"axes","items":[{"id":"a","role":"demo","unit":"1","coordinate":""},{"id":"b","role":"demo","unit":"1","coordinate":""}]}"#;
        let cov = format!("2\n1\n{cross_covariance}\n{cross_covariance}\n1\n").into_bytes();
        let mut store = MemoryStore::default();
        for (path, bytes) in [("axes.json", axes.to_vec()), ("cov.csv", cov)] {
            store.insert_path(path, format!("{:x}", Sha256::digest(&bytes)), bytes);
        }
        store
    }

    fn dense_shared_rate_source(second_loading: i32) -> String {
        format!(
            "{DENSE_ARTIFACTS}
            bounded nuclear_rate : abs(delta) <= 1
            theory model {{
                theta : Dimensionless
                predict demo = theta
            }}
            measurement helium : Vector[axis, Dimensionless] {{
                value 1
                shared nuclear_rate along 1
                noise gaussian(cov = cov)
            }}
            measurement deuterium : Vector[axis, Dimensionless] {{
                value 1
                shared nuclear_rate along {second_loading}
                noise gaussian(cov = cov)
            }}
            compare agreement : helium, deuterium ~ model
                at theta = 0
                accept helium.chi2 <= 1/4
                accept deuterium.chi2 <= 1/4
                by consistency_graph"
        )
    }

    #[test]
    fn dense_shared_rate_shift_certifies_a_witness_inside_the_box() {
        let source = dense_shared_rate_source(1);
        let search = SearchBudget::default();
        let store = dense_store("0.2");
        let nominal = run_with_budget_and_store(
            &source.replace("shared nuclear_rate along 1", ""),
            &search,
            &store,
        );
        assert_eq!(nominal.disposition.class_key(), "conflict", "{nominal:?}");
        let finding = run_with_budget_and_store(&source, &search, &store);
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        let shift = finding
            .measures
            .keys()
            .find(|key| key.starts_with("witness.systematic_fraction."))
            .unwrap();
        let shift = number(&finding, shift);
        assert!(shift > q_zero() && shift <= q_one());
        assert_eq!(finding.measures["witness.theta"], "0");
        for group in ["helium", "deuterium"] {
            assert!(number(&finding, &format!("{group}.chi2.hi")) <= q_rat(1, 4));
        }
        assert!(number(&finding, "chi2.hi") <= q_rat(1, 2));
    }

    #[test]
    fn dense_blocks_with_opposite_loadings_exclude_every_shared_offset() {
        let source = dense_shared_rate_source(-1);
        let search = SearchBudget::default();
        let store = dense_store("0.2");
        for group in ["helium", "deuterium"] {
            let single_cuts = source.replace(
                "accept helium.chi2 <= 1/4\n                accept deuterium.chi2 <= 1/4",
                &format!("accept {group}.chi2 <= 1/4"),
            );
            let single = run_with_budget_and_store(&single_cuts, &search, &store);
            assert_eq!(single.disposition.class_key(), "compared", "{single:?}");
        }
        let finding = run_with_budget_and_store(&source, &search, &store);
        assert!(
            matches!(
                &finding.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Conflict { kind: ConflictKind::CertifiedEnclosure, witness, .. }
                } if witness.contains("no shared bounded offsets")
            ),
            "{finding:?}"
        );
        assert!(number(&finding, "chi2.lo") > q_rat(1, 2));
        assert!(number(&finding, "chi2.hi") >= q_rat(10, 3));
        assert!(!finding.measures.contains_key("search.exhausted_cap"));
    }

    #[test]
    fn dense_scoped_witness_cannot_marginalize_a_shared_gaussian_separately() {
        let source = dense_shared_rate_source(-1)
            .replace(
                "bounded nuclear_rate",
                "nuisance calibration : Dimensionless ~ gaussian(sigma = 10)\n            bounded nuclear_rate",
            )
            .replace("shared nuclear_rate along 1", "shared calibration along 1\n                shared nuclear_rate along 1")
            .replace("shared nuclear_rate along -1", "shared calibration along -1\n                shared nuclear_rate along -1");
        let search = SearchBudget::default();
        let store = dense_store("0.2");
        let finding = run_with_budget_and_store(&source, &search, &store);
        assert_eq!(finding.disposition.class_key(), "unresolved", "{finding:?}");
        let one_cut = source.replace("accept deuterium.chi2 <= 1/4", "");
        let finding = run_with_budget_and_store(&one_cut, &search, &store);
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    }

    #[test]
    fn dense_shared_rate_keeps_straddle_bounds_and_covariance_refusals() {
        let source = dense_shared_rate_source(1)
            .replace("value 1", "value 2")
            .replace("at theta = 0", "at theta in [-0.01,0]")
            .replace("<= 1/4", "<= 5/3");
        let cap = SearchCap::ValidatedBoxes;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let finding = run_with_budget_and_store(&source, &search, &dense_store("0.2"));
        assert_exhaustion(&finding, "search", cap, 1, 1);
        assert_eq!(
            finding.measures["search.shared_box.exhausted_cap"],
            "max_shared_box_nodes"
        );
        assert_eq!(finding.measures["search.shared_box.exhausted_limit"], "128");
        assert_eq!(
            finding.measures["search.shared_box.exhausted_progress"],
            "128"
        );
        assert!(number(&finding, "chi2.lo") <= q_rat(10, 3));
        assert!(number(&finding, "chi2.hi") >= q_rat(10, 3));
        assert!(!finding.measures.contains_key("witness.theta"));

        let non_pd = run_with_budget_and_store(&source, &search, &dense_store("2.2"));
        assert!(
            matches!(
                non_pd.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::NonPositiveDefiniteCovariance,
                    ..
                }
            ),
            "{non_pd:?}"
        );
        assert!(!non_pd.measures.contains_key("search.exhausted_cap"));
    }

    fn assert_exhaustion(
        finding: &Finding,
        prefix: &str,
        cap: SearchCap,
        limit: usize,
        progress: usize,
    ) {
        assert_eq!(
            finding
                .measures
                .get(&format!("{prefix}.exhausted_cap"))
                .map(String::as_str),
            Some(cap.name()),
            "{finding:?}"
        );
        assert_eq!(
            finding.measures[&format!("{prefix}.exhausted_limit")],
            limit.to_string()
        );
        assert_eq!(
            finding.measures[&format!("{prefix}.exhausted_progress")],
            progress.to_string()
        );
        if prefix == "search" {
            assert!(
                matches!(
                    &finding.disposition,
                    Disposition::Evaluated { outcome: Outcome::Unresolved { detail, .. } }
                        if detail.contains(cap.name())
                            && detail.contains(&format!("progress {progress}, limit {limit}"))
                ),
                "{finding:?}"
            );
        }
    }

    fn dense_source() -> String {
        let mut src = String::from(
            "role square: Dimensionless\nrole fixed: Dimensionless\n\
             theory m { x in [0,4]\n predict square = x^2\n predict fixed = 0 }\n\
             measurement target: square = 1 +- 1\ncorrelated pair: target, pad0 cov 0.5\n",
        );
        let mut observations = vec!["target".to_owned()];
        for i in 0..64 {
            src.push_str(&format!("measurement pad{i}: fixed = 0 +- 1\n"));
            observations.push(format!("pad{i}"));
        }
        src.push_str(&format!(
            "compare agreement: {} ~ m\n accept chi2 <= 0.25\n by consistency_graph\n",
            observations.join(", ")
        ));
        src
    }

    #[test]
    fn validated_box_cap_stops_refinement_but_certifies_queued_boxes() {
        // The dependency problem in x^2 - 2*x needs 19 validated boxes, of which
        // only the first 11 are refined.
        let src = dense_source()
            .replace("predict square = x^2", "predict square = x^2 - 2*x")
            .replace("target: square = 1 +- 1", "target: square = -3 +- 1");
        let cap = SearchCap::ValidatedBoxes;
        let reference = run(&src);
        assert_eq!(
            reference.disposition.class_key(),
            "conflict",
            "{reference:?}"
        );
        let search = SearchBudget::default().with_limit(cap, 12).unwrap();
        let conflict = run_with_budget(&src, &search);
        assert!(
            matches!(
                &conflict.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Conflict {
                        kind: ConflictKind::CertifiedEnclosure,
                        ..
                    }
                }
            ),
            "{conflict:?}"
        );
        assert!(!conflict.measures.contains_key("search.exhausted_cap"));
        assert_eq!(conflict.measures["chi2.lo"], reference.measures["chi2.lo"]);
        assert!(number(&conflict, "chi2.lo") > q_rat(1, 4));
        for (limit, progress) in [(11, 11), (8, 10)] {
            let search = SearchBudget::default().with_limit(cap, limit).unwrap();
            assert_exhaustion(
                &run_with_budget(&src, &search),
                "search",
                cap,
                limit,
                progress,
            );
        }
    }

    #[test]
    fn validated_box_and_exact_branch_caps_resolve_with_audited_overrides() {
        let exact = SINGLE
            .replace("predict demo = theta", "predict demo = theta^2")
            .replace("at theta = 0", "at theta in [0,4]")
            .replace("value 3", "value 1")
            .replace("chi2 <= 1", "chi2 <= 0.25");
        for (cap, src) in [
            (SearchCap::ValidatedBoxes, dense_source()),
            (SearchCap::BbNodes, exact),
        ] {
            let search = SearchBudget::default().with_limit(cap, 1).unwrap();
            let tight = run_with_budget(&src, &search);
            assert_exhaustion(&tight, "search", cap, 1, 1);
            assert_eq!(
                tight.measures[&format!("search.budget.{}", cap.name())],
                "1"
            );
            let search = search.with_limit(cap, 2).unwrap();
            let pass = run_with_budget(&src, &search);
            assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
            assert_eq!(pass.measures[&format!("search.budget.{}", cap.name())], "2");
            assert!(!pass.measures.contains_key("search.exhausted_cap"));
            assert!(
                !run(&src)
                    .measures
                    .contains_key(&format!("search.budget.{}", cap.name()))
            );
        }
    }

    #[test]
    fn affine_sweep_cap_is_distinct_from_branch_exhaustion() {
        let source = AFFINE.replace("value 6", "value 1");
        let tight = SearchBudget::default()
            .with_limit(SearchCap::Sweeps, 1)
            .unwrap();
        let finding = run_with_budget(&source, &tight);
        assert_exhaustion(&finding, "search", SearchCap::Sweeps, 1, 1);
        assert_eq!(run(&source).disposition.class_key(), "compared");
    }

    #[test]
    fn unbounded_offset_records_exhaustion_before_reporting_non_identifiability() {
        let source = SINGLE
            .replace(
                "theory model",
                "role anchor : Dimensionless\nmeasurement free_obs : anchor {\n value 0\n bounded free : abs(delta) <= inf along ones\n noise gaussian(sigma = 1)\n}\ntheory model",
            )
            .replace(
                "predict demo = theta",
                "predict demo = theta^2 + (1 - theta)^2\n  predict anchor = 0",
            )
            .replace("obs ~ model.demo", "obs, free_obs ~ model")
            .replace("at theta = 0", "at theta in [0,1]")
            .replace("value 3", "value 0")
            .replace("chi2 <= 1", "chi2 <= 1/32");
        let cap = SearchCap::BbNodes;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let limited = run_with_budget(&source, &search);
        assert_eq!(limited.disposition.class_key(), "non_identifiable");
        assert_eq!(limited.measures["search.exhausted_cap"], cap.name());
        assert_eq!(limited.measures["search.exhausted_limit"], "1");
        assert_eq!(limited.measures["search.exhausted_progress"], "1");
        assert_core(&run(&source), "obs", 1);
    }

    #[test]
    fn a_capped_nominal_search_cannot_classify_a_feasible_systematic_shift() {
        let source = SINGLE
            .replace(
                "predict demo = theta",
                "predict demo = theta^2 + (1 - theta)^2",
            )
            .replace("at theta = 0", "at theta in [0,1]")
            .replace("value 3", "value 0")
            .replace("chi2 <= 1", "chi2 <= 1/32")
            .replace(
                "  noise",
                "  bounded offset : abs(delta) <= 1 along ones\n  noise",
            );
        let cap = SearchCap::BbNodes;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let limited = run_with_budget(&source, &search);
        assert_exhaustion(&limited, "search", cap, 1, 1);
        assert_exhaustion(&limited, "search.no_sys", cap, 1, 1);
        assert!(matches!(
            limited.disposition,
            Disposition::Evaluated { outcome: Outcome::Unresolved { detail, .. } }
                if detail.contains("nominal no-systematics check")
        ));
        assert_eq!(run(&source).disposition.class_key(), "systematics_limited");
    }

    #[test]
    fn dense_split_breaks_equal_width_ties_using_an_undecided_named_budget() {
        let src = dense_source()
            .replace("x in [0,4]", "x in [0,4]\n z in [-0.1,0.1]")
            .replace("predict fixed = 0", "predict fixed = z")
            .replace(
                "accept chi2 <= 0.25",
                "at x in [0,4], z in [-0.1,0.1]\n accept target.chi2 <= 0.25",
            );
        let search = SearchBudget::default()
            .with_limit(SearchCap::ValidatedBoxes, 2)
            .unwrap();
        let pass = run_with_budget(&src, &search);
        assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
        assert_eq!(pass.measures["witness.x"], "1");
        assert_eq!(pass.measures["witness.z"], "0");
    }

    #[test]
    fn screening_exhaustion_keeps_the_indivisible_straddle_diagnostic() {
        let source = format!(
            "{DENSE_ARTIFACTS}
            theory m {{ predict demo = 0 }}
            measurement dense : Vector[axis, Dimensionless] {{
                value 1
                noise gaussian(cov = cov)
            }}
            measurement a : demo = 0 +- 1
            measurement b : demo = 0 +- 1
            measurement c : demo = 0 +- 1
            compare agreement : dense, a, b, c ~ m
                accept dense.chi2 <= 5/3
                accept a.chi2 <= 1
                accept b.chi2 <= 1
                accept c.chi2 <= 1
                by consistency_graph"
        );
        let cap = SearchCap::ExactPairs;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let finding = run_with_budget_and_store(&source, &search, &dense_store("0.2"));
        assert_exhaustion(&finding, "search.screening", cap, 1, 1);
        assert!(!finding.measures.contains_key("search.exhausted_cap"));
        assert!(matches!(
            finding.disposition,
            Disposition::Evaluated { outcome: Outcome::Unresolved { detail, .. } }
                if detail == "validated enclosures straddle a block budget at an indivisible point"
        ));
    }

    #[test]
    fn validated_box_dimension_cap_counts_distinct_bounded_offsets() {
        let src = dense_source()
            .replace(
                "measurement target: square = 1 +- 1",
                "measurement target: square = 1 +- 1 {\n bounded a: abs(delta) <= 0.01 along 1\n bounded b: abs(delta) <= 0.01 along 1\n}",
            )
            .replace("accept chi2 <= 0.25", "witness x = 1\n accept chi2 <= 0.25");
        let cap = SearchCap::BoxDimensions;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        assert_exhaustion(&run_with_budget(&src, &search), "search", cap, 1, 2);
        let non_pd = run_with_budget(&src.replace("cov 0.5", "cov 2"), &search);
        assert!(
            matches!(
                non_pd.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::NonPositiveDefiniteCovariance,
                    ..
                }
            ),
            "{non_pd:?}"
        );
        assert!(!non_pd.measures.contains_key("search.exhausted_cap"));
        let pass = run_with_budget(&src, &search.with_limit(cap, 2).unwrap());
        assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
        assert_eq!(pass.measures["search.budget.max_box_dimensions"], "2");
    }

    #[test]
    fn marco_limits_report_why_a_conflict_core_is_incomplete() {
        for cap in [
            SearchCap::MarcoSolves,
            SearchCap::MarcoBbNodes,
            SearchCap::MarcoUnexploredSteps,
            SearchCap::MarcoSeeds,
        ] {
            let search = SearchBudget::default().with_limit(cap, 1).unwrap();
            let finding = run_with_budget(AFFINE, &search);
            assert_eq!(finding.disposition.class_key(), "conflict", "{finding:?}");
            assert_eq!(finding.measures["conflict_cores.complete"], "false");
            assert_exhaustion(&finding, "conflict_core", cap, 1, 1);
        }
    }

    #[test]
    fn projected_core_enumeration_respects_the_configured_solve_cap() {
        let source = dense_source()
            .replace("predict square = x^2", "predict square = x")
            .replace("pad0: fixed = 0", "pad0: square = 4")
            .replace(
                "accept chi2 <= 0.25",
                "accept target.chi2 <= 1/4\n accept pad0.chi2 <= 1/4",
            );
        let cap = SearchCap::MarcoSolves;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let limited = run_with_budget(&source, &search);
        assert_eq!(limited.disposition.class_key(), "conflict", "{limited:?}");
        assert_eq!(limited.measures["conflict_core"], "pad0,target");
        assert_eq!(limited.measures["conflict_core.minimal"], "unproved");
        assert_eq!(limited.measures["conflict_cores.complete"], "false");
        assert_exhaustion(&limited, "conflict_core", cap, 1, 1);

        let default = run(&source);
        assert_core(&default, "pad0,target", 2);
        assert_eq!(default.measures["conflict_cores.complete"], "true");
        assert!(!default.measures.contains_key("conflict_core.exhausted_cap"));
    }

    #[test]
    fn marco_seed_cap_stops_shrinking_before_storing_extra_omissions() {
        let projected = dense_source()
            .replace("predict square = x^2", "predict square = x")
            .replace("pad0: fixed = 0", "pad0: square = 4")
            .replace(
                "accept chi2 <= 0.25",
                "accept target.chi2 <= 1/4\n accept pad0.chi2 <= 1/4",
            );
        for (source, core, omissions) in [
            (AFFINE, "obs_sum,obs_x,obs_y", 3),
            (projected.as_str(), "pad0,target", 2),
        ] {
            let short_cap = omissions - 1;
            let under_cap = SearchBudget::default()
                .with_limit(SearchCap::MarcoSeeds, short_cap)
                .unwrap();
            let limited = run_with_budget(source, &under_cap);
            assert_eq!(limited.disposition.class_key(), "conflict", "{limited:?}");
            assert_eq!(limited.measures["conflict_core.minimal"], "unproved");
            assert_eq!(limited.measures["conflict_cores.complete"], "false");
            assert_exhaustion(
                &limited,
                "conflict_core",
                SearchCap::MarcoSeeds,
                short_cap,
                short_cap,
            );

            let exact_cap = SearchBudget::default()
                .with_limit(SearchCap::MarcoSeeds, omissions)
                .unwrap();
            let proved = run_with_budget(source, &exact_cap);
            assert_core(&proved, core, omissions);
            assert_eq!(proved.measures["conflict_cores.complete"], "true");
            assert!(!proved.measures.contains_key("conflict_core.exhausted_cap"));
        }
    }

    #[test]
    fn marco_subset_exhaustion_keeps_a_proved_conflict_core() {
        let source = SINGLE
            .replace(
                "theory model",
                "role constant: Dimensionless\nmeasurement zz_bad: constant = 0 +- 1\ntheory model",
            )
            .replace(
                "predict demo = theta",
                "predict demo = theta^2\n  predict constant = 10",
            )
            .replace("obs ~ model.demo", "obs, zz_bad ~ model")
            .replace("at theta = 0", "at theta in [0,4]")
            .replace("value 3", "value 1")
            .replace("chi2 <= 1", "chi2 <= 0.25");
        let cap = SearchCap::MarcoSubsetNodes;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let conflict = run_with_budget(&source, &search);
        assert_core(&conflict, "zz_bad", 1);
        assert_eq!(conflict.measures["conflict_cores.complete"], "false");
        assert_exhaustion(&conflict, "conflict_core", cap, 1, 1);
    }

    #[test]
    fn invalid_caps_and_input_refusals_are_distinct_from_search_exhaustion() {
        for cap in SearchCap::ALL {
            let search = SearchBudget::default();
            assert_eq!(
                search.clone().with_limit(cap, 0),
                Err(InvalidSearchBudget(cap))
            );
            let mut invalid = search;
            invalid.limits[cap as usize] = 0;
            assert_eq!(invalid.validate(), Err(InvalidSearchBudget(cap)));
        }
        let search = SearchBudget::default()
            .with_limit(SearchCap::ValidatedBoxes, 1)
            .unwrap()
            .with_limit(SearchCap::BbNodes, 1)
            .unwrap();
        let non_pd = run_with_budget(&dense_source().replace("cov 0.5", "cov 2"), &search);
        let bad_domain = SINGLE
            .replace(
                "  noise",
                "  bounded free : abs(delta) <= inf along ones\n  noise",
            )
            .replace("predict demo = theta", "predict demo = 1 / theta");
        let undefined = run_with_budget(&bad_domain, &search);
        for (finding, expected) in [
            (non_pd, RefusalReason::NonPositiveDefiniteCovariance),
            (undefined, RefusalReason::DomainViolation),
        ] {
            assert!(
                matches!(
                    finding.disposition,
                    Disposition::Blocked { reason, .. } if reason == expected
                ),
                "{finding:?}"
            );
            assert_eq!(finding.measures["search.budget.max_validated_boxes"], "1");
            assert_eq!(finding.measures["search.budget.max_bb_nodes"], "1");
            assert!(!finding.measures.contains_key("search.exhausted_cap"));
        }
    }

    #[test]
    fn unbounded_systematic_with_an_uncertified_prediction_domain_is_unresolved() {
        let source = r#"
role demo : Dimensionless
measurement obs : demo = 0 +- 1 {
  bounded offset : abs(delta) <= inf along ones
}
theory model {
  t in [-1, 1]
  where t + t >= 1
  predict demo = 1 / t
}
compare agreement : obs ~ model witness t = 1/2 accept chi2 <= 1 by consistency_graph
"#;
        let search = SearchBudget::default()
            .with_limit(SearchCap::BbNodes, 1)
            .unwrap();
        let finding = run_with_budget(source, &search);
        assert!(
            matches!(
                &finding.disposition,
                Disposition::Evaluated { outcome: Outcome::Unresolved { detail, .. } }
                    if detail.contains("cannot certify prediction definedness")
            ),
            "{finding:?}"
        );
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
    fn conditioning_refusals_preserve_the_resolved_cross_field_chain() {
        let source = SINGLE.replace("role demo", "assumption regime.cal : RegimeApproximation\nrole local.x : Dimensionless\nrole demo")
            .replace("measurement obs", "inference obs")
            .replace("  value 3", "  value 3\n  conditioned on fid requires regime.cal")
            .replace("predict demo", "predict local.x")
            .replace("compare agreement : obs ~ model.demo", "rule relay : (local.x) -> demo\n  = x\ncompare agreement : obs ~ model");
        for method in ["gaussian_ldlt", "consistency_graph"] {
            let blocked = run(&source.replace("consistency_graph", method));
            assert!(matches!(blocked.disposition, Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(ref missing), ..
            } if missing == "regime.cal"));
            assert_eq!(blocked.bridge_id.as_deref(), Some("relay(model.local.x)"));
        }
    }

    #[test]
    fn a_reduction_cannot_grant_its_own_or_an_upstream_requirement() {
        let source = r#"
assumption regime.local : RegimeApproximation
assumption regime.other : RegimeApproximation
role x : Dimensionless
role y : Dimensionless
role z : Dimensionless
theory model {
  theta : Dimensionless
  predict x = theta
}
rule first : (x) -> y
  requires regime.local, regime.other
  grants regime.local
  = x
rule last : (y) -> z
  grants regime.local
  = y
measurement obs : z {
  value 0
  noise gaussian(sigma = 1)
}
compare agreement : obs ~ model
  at theta = 0
  accept chi2 <= 1
  assuming regime.other
  by gaussian_ldlt
"#;
        let finding = run(source);
        assert_eq!(finding.bridge_id.as_deref(), Some("last(first(model.x))"));
        assert!(matches!(finding.disposition, Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(ref missing), ..
        } if missing == "regime.local"));
        for granted in [
            source.replace(
                "assuming regime.other",
                "assuming regime.other, regime.local",
            ),
            source.replace(
                "predict x = theta",
                "predict x = theta assuming regime.local",
            ),
            source
                .replace("  requires regime.local, regime.other\n", "")
                .replace(
                    "rule last : (y) -> z",
                    "rule last : (y) -> z\n  requires regime.local",
                ),
        ] {
            assert_eq!(run(&granted).disposition.class_key(), "compared");
        }
        let unknown = source.replace("requires regime.local", "requires regime.unknown");
        let report = check(
            &[SourceFile::new("unknown", unknown)],
            &MemoryStore::default(),
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == crate::syntax::diag::Code::UnresolvedName)
        );
    }

    #[test]
    fn interval_coefficient_tightens_both_parameter_bounds() {
        let source = SINGLE
            .replace("theta", "zeta")
            .replace("  predict demo = zeta", "  predict demo = pi * zeta")
            .replace("at zeta = 0", "at zeta in [-1e-5, 1e-5]")
            .replace("value 3", "value 1e-8")
            .replace("sigma = 1", "sigma = 4e-8");
        let finding = run(&source);
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        let lo = number(&finding, "param.zeta.lo");
        let hi = number(&finding, "param.zeta.hi");
        let pi = Interval::pi();
        let scale = crate::evaluate::num::q_from_str("1e-8").unwrap();
        assert!(lo <= -q_int(3) * &scale / &pi.lo && hi >= q_int(5) * &scale / &pi.lo);
        assert!(lo > -&scale && hi < q_int(2) * scale);
    }

    #[test]
    fn varying_alpha_log_coefficient_retains_the_asymmetric_feasible_band() {
        use crate::evaluate::num::q_from_str;
        let source = SINGLE
            .replace("theta", "zeta")
            .replace("  predict demo = zeta", "  predict demo = ln(2.15) * zeta")
            .replace("at zeta = 0", "at zeta in [-1e-5, 1e-5]")
            .replace("value 3", "value -2.3e-9")
            .replace("sigma = 1", "sigma = 1e-8");
        let finding = run(&source);
        assert_eq!(finding.disposition.class_key(), "compared");
        let lo = number(&finding, "param.zeta.lo");
        let hi = number(&finding, "param.zeta.hi");
        assert!(q_from_str("-1.61e-8").unwrap() < lo && lo <= q_from_str("-1.606e-8").unwrap());
        assert!(q_from_str("1.005e-8").unwrap() <= hi && hi < q_from_str("1.01e-8").unwrap());
    }

    #[test]
    fn nonlinear_proposals_must_pass_the_original_score_and_domain() {
        let source = SINGLE
            .replace("predict demo = theta", "predict demo = theta^2")
            .replace("at theta = 0", "at theta in [1, 2]\n  witness theta = 1")
            .replace("sigma = 1", "sigma = 0.001");
        let fit = run(&source);
        assert_eq!(fit.disposition.class_key(), "compared");
        let x = number(&fit, "witness.theta");
        assert!((&x * &x - q_int(3)).abs() <= q_rat(1, 1000));
        assert_eq!(
            run(&source.replace("value 3", "value 5"))
                .disposition
                .class_key(),
            "conflict"
        );
        assert_eq!(
            run(&source.replace("witness theta = 1", "witness theta = 3"))
                .disposition
                .class_key(),
            "blocked"
        );
    }

    #[test]
    fn nonlinear_hull_encloses_all_extrema_of_a_two_parameter_shell() {
        let source = SINGLE
            .replace(
                "theta : Dimensionless",
                "y : Dimensionless\n  theta : Dimensionless",
            )
            .replace("  predict demo = theta", "  predict demo = theta^2 + y^2")
            .replace("value 3", "value 1")
            .replace(
                "at theta = 0",
                "at theta in [-10, 10], y in [-10, 10]\n  witness theta = 1, y = 0",
            )
            .replace("sigma = 1", "sigma = 0.01");
        let finding = run(&source);
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        for name in ["theta", "y"] {
            let lo = number(&finding, &format!("param.{name}.lo"));
            let hi = number(&finding, &format!("param.{name}.hi"));
            assert!(lo <= -q_one() && hi >= q_one());
            assert!(lo > -q_rat(11, 10) && hi < q_rat(11, 10));
        }
    }

    #[test]
    fn fixed_and_fitted_quantities_use_declared_units() {
        for unit in ["deg", "mag"] {
            let source = SINGLE
                .replace("Dimensionless", unit)
                .replace("value 3", &format!("value 1 {unit}"))
                .replace("sigma = 1", &format!("sigma = 1 {unit}"));
            let fixed = run(&source.replace("theta = 0", &format!("theta = 1 {unit}")));
            assert_eq!(fixed.measures["at.theta.fixed"], "1");
            assert_eq!(fixed.measures["at.theta.unit"], unit);
            let fit = run(&source.replace("theta = 0", &format!("theta in [0 {unit}, 2 {unit}]")));
            assert_eq!(fit.measures["witness.theta"], "1");
            assert_eq!(fit.measures["witness.theta.unit"], unit);
            assert_eq!(fit.measures["param.theta.unit"], unit);
        }
    }

    #[test]
    fn affine_witness_checks_fixed_and_box_bindings() {
        let finding = run(&AFFINE.replace("value 6", "value 1"));
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        assert!(!finding.assumptions.contains("agreement::fixed.scale"));
        let x = number(&finding, "witness.x");
        let y = number(&finding, "witness.y");
        assert_eq!(number(&finding, "witness.scale"), q_one());
        let r = q_one() - &x - &y;
        let chi2 = &x * &x + &y * &y + &r * &r;
        assert!(chi2 <= q_one());
        assert_eq!(number(&finding, "chi2"), chi2);
    }

    #[test]
    fn affine_indirect_conflict_core_is_canonical_and_carries_assumptions() {
        for (src, expected) in [
            (AFFINE.to_owned(), "obs_sum,obs_x,obs_y"),
            (
                AFFINE
                    .replace("obs_x", "zeta")
                    .replace("obs_y", "alpha")
                    .replace("obs_sum", "mu")
                    .replace("obs_anchor", "beta"),
                "alpha,mu,zeta",
            ),
        ] {
            let finding = run(&src);
            assert_core(&finding, expected, 3);
            assert!(finding.assumptions.contains("agreement::fixed.scale"));
            for key in ["chi2_min.lo", "core.chi2_min.lo"] {
                let lower = number(&finding, key);
                assert!(q_one() < lower && lower <= q_int(12));
            }
            assert_eq!(
                finding.measures["conflict_core.assumptions"],
                "a.sum,a.x,a.y,agreement::box.x,agreement::box.y,agreement::fixed.scale,stat.judgment,t.linearity"
            );
        }
    }

    #[test]
    fn disjoint_observable_cores_are_both_certified() {
        let source = AFFINE
            .replace("predict sum_role = linear_sum", "predict sum_role = x")
            .replace("predict anchor = 0", "predict anchor = y")
            .replace(
                "value 0\n  noise gaussian(sigma = 1) assuming a.unrelated",
                "value 6\n  noise gaussian(sigma = 1) assuming a.unrelated",
            )
            .replace("obs_x", "a1")
            .replace("obs_sum", "a2")
            .replace("obs_y", "b1")
            .replace("obs_anchor", "b2");
        let finding = run(&source);
        assert_core(&finding, "a1,a2", 2);
        assert_eq!(finding.measures["conflict_cores"], "a1,a2; b1,b2");
        assert_eq!(finding.measures["conflict_cores.complete"], "true");
        let pass = run(&source.replace("value 6", "value 0"));
        assert_eq!(pass.disposition.class_key(), "compared");
        assert!(!pass.measures.contains_key("conflict_cores"));
    }

    #[test]
    fn core_cap_reports_incomplete_only_when_another_core_exists() {
        let cap = SearchCap::ConflictCores;
        let limit = SearchBudget::default().limit(cap);
        for count in [limit, limit + 1] {
            let names: Vec<_> = (0..count).map(|i| format!("a{i:02}")).collect();
            let rows = names
                .iter()
                .map(|name| format!("measurement {name}: demo = 3 +- 1 {{}}"))
                .collect::<Vec<_>>()
                .join("\n");
            let finding = run(&format!(
                "role demo: Dimensionless\n{rows}\ntheory t {{\n predict demo = 0\n}}\ncompare agreement: {} ~ t\n accept chi2 <= 1\n by consistency_graph",
                names.join(", ")
            ));
            assert_eq!(
                finding.measures["conflict_cores"],
                names[..limit].join("; ")
            );
            assert_eq!(
                finding.measures["conflict_cores.complete"],
                (count == limit).to_string()
            );
            if count > limit {
                assert_exhaustion(&finding, "conflict_core", cap, limit, limit);
            } else {
                assert!(!finding.measures.contains_key("conflict_core.exhausted_cap"));
            }
        }
    }

    #[test]
    fn five_nonlinear_rows_refine_past_the_first_witness() {
        let rows = (0..5)
            .map(|i| format!("measurement a{i} : demo = 1 +- 1 {{}}"))
            .collect::<Vec<_>>()
            .join("\n");
        let finding = run(&format!(
            "role demo : Dimensionless\n{rows}\ntheory proposal {{\n x in [0, 4]\n predict demo = x^2\n}}\ncompare agreement: a0,a1,a2,a3,a4 ~ proposal\n accept chi2 <= 100\n by consistency_graph"
        ));
        assert_eq!(finding.disposition.class_key(), "compared");
        assert_eq!(number(&finding, "chi2_min.hi"), q_zero());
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
        assert_core(&finding, "obs_h,obs_product,obs_rd", 3);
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
            .replace("predict x = x", "predict x = x - y/2")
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
            SINGLE.replace("theta = 0", "theta in [1, 0]"),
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

role first_role : Dimensionless
measurement first : first_role as Dimensionless {
  value 1
  shared offset_a along ones
  noise gaussian(sigma = 1)
}
role second_role : Dimensionless
measurement second : second_role as Dimensionless {
  value -1
  shared offset_b along ones
  noise gaussian(sigma = 1)
}
theory model {
  x : Dimensionless
  predict first_role = x
  predict second_role = x
}
compare agreement : first, second ~ model
  at x = 0
  accept chi2 <= 3/5
  by consistency_graph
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
        let source = "nuisance offset : Dimensionless ~ gaussian(sigma = 1)\n";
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
    fn conjunctive_budgets_use_one_shared_shift_and_charge_each_gaussian_prior_once() {
        let budgets = ALIASES.replace(
            "chi2 <= 3/5",
            "first.chi2 <= 3/5, second.chi2 <= 3/5, chi2 <= 3",
        );
        for source in [
            "nuisance offset : Dimensionless ~ gaussian(sigma = 1)",
            "bounded offset : abs(delta) <= 1",
        ] {
            let conflict = aliases(&budgets, source);
            assert_core(&conflict, "first,second", 2);
            let pass = aliases(&budgets.replace("value -1", "value 1"), source);
            if source.starts_with("bounded") {
                assert_eq!(pass.disposition.class_key(), "systematics_limited");
            } else {
                assert_eq!(pass.disposition.class_key(), "compared");
                let pull = pass
                    .measures
                    .iter()
                    .find(|(k, _)| k.starts_with("witness.gaussian."))
                    .unwrap()
                    .1;
                let z = crate::evaluate::num::q_from_str(pull).unwrap();
                let residual2 = (q_one() - &z).pow(2);
                let prior = z.pow(2);
                assert_eq!(number(&pass, "first.chi2.hi"), &residual2 + &prior);
                assert_eq!(number(&pass, "second.chi2.hi"), &residual2 + &prior);
                assert_eq!(number(&pass, "chi2"), q_int(2) * residual2 + prior);
            }
        }
    }

    #[test]
    fn supplied_witness_is_checked_first_and_never_substitutes_for_a_global_certificate() {
        let src = SINGLE
            .replace("theta = 0", "theta in [0, 8]\n  witness theta = 2")
            .replace(
                "accept chi2 <= 1",
                "accept obs.chi2 <= 1\n  accept chi2 <= 2",
            );
        let pass = run(&src);
        assert_eq!(number(&pass, "witness.theta"), q_int(2));
        assert_eq!(number(&pass, "chi2"), q_one());
        assert_eq!(number(&pass, "chi2_min.lo"), q_zero());
        assert_eq!(number(&pass, "chi2_min.hi"), q_zero());
        let fallback = run(&src.replace("obs.chi2 <= 1", "obs.chi2 < 1"));
        assert_eq!(number(&fallback, "witness.theta"), q_int(3));
        let conflict = run(&src.replace("value 3", "value 10"));
        assert_core(&conflict, "obs", 1);
        for bad in ["theta = -1", "theta = 9", "other = 2"] {
            let f = run(&src.replace("witness theta = 2", &format!("witness {bad}")));
            assert!(
                matches!(
                    f.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::DomainViolation,
                        ..
                    }
                ),
                "{f:?}"
            );
        }
        let unknown = src.replace("obs.chi2", "another.chi2");
        let report = check(
            &[SourceFile::new("unknown.plumb", unknown)],
            &MemoryStore::default(),
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.message.contains("another.chi2"))
        );
    }

    #[test]
    fn boxes_shrink_with_information_and_new_free_directions_are_ledger_premises() {
        let base = AFFINE
            .replace("obs_x, obs_y, obs_sum, obs_anchor ~", "obs_x ~")
            .replace("y in [-2, 6]", "y = 0")
            .replace("x in [-2, 6]", "x in [-8, 8]")
            .replace("chi2 <= 1", "chi2 <= 4");
        let loose = run(&base);
        let tight = run(&base
            .replace("obs_x ~", "obs_x, obs_anchor ~")
            .replace("predict anchor = 0", "predict anchor = x")
            .replace(
                "sigma = 1) assuming a.unrelated",
                "sigma = 1/4) assuming a.unrelated",
            ));
        assert!(
            number(&loose, "param.x.lo") <= q_int(-2) && number(&loose, "param.x.hi") >= q_int(2)
        );
        assert!(number(&tight, "param.x.lo") > number(&loose, "param.x.lo"));
        assert!(number(&tight, "param.x.hi") < number(&loose, "param.x.hi"));
        // +/- 2/sqrt(17) remain possible. No fixed amount of subdivision can discard either.
        assert!(number(&tight, "param.x.lo").pow(2) * q_int(17) >= q_int(4));
        assert!(number(&tight, "param.x.hi").pow(2) * q_int(17) >= q_int(4));
        let extra = run(&base
            .replace(
                "scale : Dimensionless",
                "fudge : Dimensionless\n  scale : Dimensionless",
            )
            .replace("scale = 1", "scale = 1, fudge in [-99, 99]"));
        assert!(!loose.assumptions.contains("agreement::box.fudge"));
        assert_eq!(
            extra.assumptions.assumptions["agreement::box.fudge"].statement,
            "fudge in [-99, 99]"
        );
        assert_eq!(number(&extra, "param.fudge.lo"), q_int(-99));
        assert_eq!(number(&extra, "at.fudge.hi"), q_int(99));
        assert_eq!(number(&extra, "at.scale.fixed"), q_one());
        assert_eq!(extra.measures["param.fudge.unit"], "Dimensionless");
    }

    #[test]
    fn unselected_piecewise_arm_does_not_force_a_let_binding() {
        let fit = run(&SINGLE.replace(
            "  predict demo = theta",
            "  predict demo = let y = 1 / theta in if theta == 0 then 3 else y",
        ));
        assert_eq!(fit.disposition.class_key(), "compared", "{fit:?}");
    }

    #[test]
    fn derivative_model_retains_the_shared_parameter() {
        let src = SINGLE
            .replace(
                "  predict demo = theta",
                "  predict demo = deriv(theta, theta^2)",
            )
            .replace("theta = 0", "theta in [0, 3]\n  witness theta = 1.5")
            .replace("chi2 <= 1", "chi2 <= 0");
        let area = src.replace("theta^2", "integral(z in range(0, theta), 2 * z)");
        let integrated = run(&area);
        assert_eq!(
            integrated.disposition.class_key(),
            "compared",
            "{integrated:?}"
        );
        assert_eq!(number(&integrated, "witness.theta"), q_rat(3, 2));
        let fit = run(&src);
        assert_eq!(fit.disposition.class_key(), "compared", "{fit:?}");
        assert_eq!(number(&fit, "witness.theta"), q_rat(3, 2));
        assert_eq!(
            run(&src.replace("theta in [0, 3]\n  witness theta = 1.5", "theta = 1"))
                .disposition
                .class_key(),
            "conflict"
        );
    }

    #[test]
    fn piecewise_model_shares_a_parameter_between_blocks() {
        let src = AFFINE
            .replace("obs_x, obs_y, obs_sum, obs_anchor ~", "obs_x, obs_anchor ~")
            .replace(
                "predict anchor = 0",
                "predict anchor = if x < 0 then -x else x",
            )
            .replace(
                "value 0\n  noise gaussian(sigma = 1) assuming a.unrelated",
                "value 4\n  noise gaussian(sigma = 1) assuming a.unrelated",
            )
            .replace(
                "y in [-2, 6], scale = 1",
                "y = 0, scale = 1\n  witness x = 1",
            )
            .replace("chi2 <= 1", "obs_x.chi2 <= 2.25, obs_anchor.chi2 <= 9");
        let fit = run(&src);
        assert_eq!(fit.disposition.class_key(), "compared", "{fit:?}");
        assert_eq!(number(&fit, "witness.x"), q_one());
    }

    #[test]
    fn block_only_budgets_search_for_a_common_parameter_and_certify_disjoint_regions() {
        let src = AFFINE
            .replace("obs_x, obs_y, obs_sum, obs_anchor ~", "obs_x, obs_anchor ~")
            .replace("predict anchor = 0", "predict anchor = x")
            .replace(
                "value 0\n  noise gaussian(sigma = 1) assuming a.unrelated",
                "value 4\n  noise gaussian(sigma = 1) assuming a.unrelated",
            )
            .replace("y in [-2, 6]", "y = 0")
            .replace("chi2 <= 1", "obs_x.chi2 <= 2.25, obs_anchor.chi2 <= 9");
        let found = run(&src);
        let x = number(&found, "witness.x");
        assert!(q_one() <= x && x <= q_rat(3, 2));
        assert_core(
            &run(&src.replace("obs_anchor.chi2 <= 9", "obs_anchor.chi2 <= 4")),
            "obs_anchor,obs_x",
            2,
        );
    }

    #[test]
    fn supplied_parameter_can_pass_with_a_shift_before_blind_parameter_search() {
        let src = SINGLE
            .replace("theta = 0", "theta in [0, 8]\n  witness theta = 2")
            .replace(
                "  noise",
                "  bounded local : abs(delta) <= 1 along ones\n  noise",
            )
            .replace("chi2 <= 1", "obs.chi2 <= 0");
        let fit = run(&src);
        assert_eq!(fit.disposition.class_key(), "compared", "{fit:?}");
        assert_eq!(number(&fit, "witness.theta"), q_int(2));
        assert_eq!(number(&fit, "witness.systematic.obs.local"), q_one());
        let required = run(&src.replace("theta in [0, 8]", "theta in [0, 2]"));
        assert_eq!(required.disposition.class_key(), "systematics_limited");
    }

    #[test]
    fn objective_bounds_include_points_excluded_by_a_block_budget() {
        let src = AFFINE
            .replace("obs_x, obs_y, obs_sum, obs_anchor ~", "obs_x, obs_anchor ~")
            .replace("predict anchor = 0", "predict anchor = x")
            .replace(
                "value 0\n  noise gaussian(sigma = 1) assuming a.unrelated",
                "value 4\n  noise gaussian(sigma = 1) assuming a.unrelated",
            )
            .replace("y in [-2, 6]", "y = 0")
            .replace(
                "accept chi2 <= 1",
                "witness x = 1\n  accept obs_x.chi2 <= 1, chi2 <= 11",
            );
        let pass = run(&src);
        assert_eq!(number(&pass, "chi2"), q_int(10));
        for key in ["chi2_min.lo", "chi2_min.hi"] {
            assert_eq!(number(&pass, key), q_int(8));
        }
        assert!(number(&pass, "param.x.hi") < q_int(2));
    }

    #[test]
    fn backward_hull_keeps_disconnected_witnesses_and_admissible_systematics() {
        let islands = run(&SINGLE
            .replace("theta = 0", "theta in [-3, 3]\n  witness theta = 2")
            .replace("predict demo = theta", "predict demo = theta^2")
            .replace("value 3", "value 4")
            .replace("chi2 <= 1", "chi2 <= 0"));
        assert!(number(&islands, "param.theta.lo") <= q_int(-2));
        assert!(number(&islands, "param.theta.hi") >= q_int(2));
        let full = run(&SINGLE
            .replace("theta = 0", "theta in [-8, 8]")
            .replace("value 3", "value 0")
            .replace(
                "  noise",
                "  bounded offset : abs(delta) <= 3 along ones\n  noise",
            ));
        assert!(number(&full, "param.theta.lo") <= q_int(-4));
        assert!(number(&full, "param.theta.hi") >= q_int(4));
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
            "  noise gaussian(sigma = 1)",
            r#"  bounded local : abs(delta) <= 2 along ones
  noise gaussian(sigma = 1)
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
                AFFINE.replace("  predict y = y\n", ""),
                RefusalReason::MissingBridge,
            ),
            (
                SINGLE
                    .replace(
                        "compare agreement : obs ~ model.demo",
                        "compare agreement : obs ~ model",
                    )
                    .replace(
                        "predict demo = theta",
                        "predict demo = theta\n  predict duplicate {\n    demo = theta\n  }",
                    ),
                RefusalReason::AmbiguousBridge,
            ),
            (
                SINGLE.replace("sigma = 1", "sigma = 0"),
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
                        "  noise gaussian(sigma = 1)",
                        "  noise gaussian(sigma = 1)\n  conditioned on model requires o.model",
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
role a : Dimensionless
measurement obs_a : a as Dimensionless {
  value 0
  bounded free : abs(delta) <= inf along ones
  noise gaussian(sigma = 1)
}
role b : Dimensionless
measurement obs_b : b as Dimensionless {
  value 10
  noise gaussian(sigma = 1)
}
theory model {
  theta : Dimensionless
  predict a = theta
  predict b = theta
}
compare agreement : obs_a, obs_b ~ model
  at theta = 0
  accept chi2 <= 4
  by consistency_graph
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
role a : Dimensionless
measurement obs_a : a as Dimensionless {
  value 0
  bounded free : abs(delta) <= inf along ones
  noise gaussian(sigma = 1)
}
measurement obs_b : a as Dimensionless {
  value 10
  noise gaussian(sigma = 1)
}
theory model {
  theta : Dimensionless
  predict a = theta
}
compare agreement : obs_a, obs_b ~ model
  at theta = 0
  accept chi2 <= 1
  by bounded_gaussian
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
            .replace("predict demo = theta", "predict demo = 1 / theta");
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
        let defined = run(&src.replace("theta = 0", "theta = 1"));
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
        let finding = evaluate_consistency_graph(&elab, &elab.resolved.compares["agreement"]);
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
            .replace("sigma = 1", "cov = cov");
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
            br#"{"schema_version":"plumb.axis_manifest/v1","id":"axes","items":[{"id":"a","role":"demo","unit":"Dimensionless","coordinate":"z=0"},{"id":"b","role":"demo","unit":"Dimensionless","coordinate":"z=1"}]}"#;
        let axis_sha = format!("{:x}", Sha256::digest(axes));
        let cov = format!(
            r#"{{"schema_version":"plumb.matrix/v1","id":"cov","axis_manifest_sha256":"{axis_sha}","labels":["a","b"],"includes":[],"entries":[["1","0"],["0","1"]]}}"#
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
    fn adaptive_comoving_distance_meets_relative_tolerance_in_metres() {
        let program = super::super::tests::empty_program();
        let ctx = Ctx::new(&program);
        let unit = UnitScale::one();
        let ev = Ev::root(&ctx, None, &unit);
        let globals = Env::<V>::new();
        let graph = GraphEval::new(ev, ev.theory, &globals);
        let expr = super::super::tests::resolved_expr(
            "integral(z in range(0, 1), (299792458 m/s) / (2.2685e-18 Hz) / sqrt(0.3 * (1+z)^3 + 0.7))",
            "",
            "",
        );
        let distance = graph
            .eval(&expr, &globals)
            .unwrap()
            .into_real()
            .unwrap()
            .iv();
        let reference = ev.real(&expr, &globals).unwrap().iv();
        assert!(distance.lo <= reference.hi && reference.lo <= distance.hi);
        assert!(distance.width() <= &distance.hi * q_rat(1, 1 << 40));
    }

    #[test]
    fn wide_integral_stalls_within_one_round_and_retains_the_initial_enclosure() {
        let program = super::super::tests::empty_program();
        let unit = UnitScale::one();
        let expr = super::super::tests::resolved_expr(
            "exp(z) * amplitude",
            "z : Dimensionless, amplitude : Dimensionless",
            "",
        );
        let run = |start| {
            let ctx = Ctx::new(&program);
            ctx.steps.set(start);
            let globals = Env::<V>::new();
            let graph = GraphEval::new(Ev::root(&ctx, None, &unit), None, &globals);
            let locals = Env::from([(
                "amplitude".into(),
                V::new(Real::Approx(Interval::new(q_one(), q_int(2)))),
            )]);
            let integral = graph
                .quadrature(
                    "z",
                    &expr,
                    &Env::new(),
                    &locals,
                    (&Real::int(0), &Real::int(1)),
                    &QuadTolerance {
                        abs: q_zero(),
                        rel: q_rat(1, 1 << 40),
                    },
                )
                .unwrap()
                .0
                .iv();
            (integral, ctx.steps.get() - start)
        };
        let (eight, base_cost) = run(crate::evaluate::compare::MAX_EVAL_STEPS / 2);
        let (refined, cost) = run(0);
        assert!(eight.lo <= refined.lo && refined.hi <= eight.hi);
        assert!(
            cost > base_cost && cost <= 3 * base_cost,
            "{cost} vs {base_cost}"
        );
    }

    #[test]
    fn quadrature_memo_reuses_captured_boxes_across_evaluation_contexts() {
        let source = SourceFile::new(
            "memo.plumb",
            "theory model {\n  amplitude : Dimensionless\n  unused : Dimensionless\n  def rate(x : Dimensionless) = amplitude * exp(x)\n}",
        );
        let (program, diagnostics) =
            crate::syntax::resolve::resolve_modules(
                &[crate::syntax::parser::parse(&source).module],
            );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let (program, _) = crate::syntax::elab::elaborate(
            program,
            &[source],
            &crate::check::MemoryStore::default(),
        );
        let unit = UnitScale::one();
        for evaluator in [IntegralEvaluator::Graph, IntegralEvaluator::Comparison] {
            let memo = IntegralMemo::default();
            let evaluate = |text: &str, amplitude, unused| {
                let mut ctx = Ctx::new(&program);
                let parameters = BTreeMap::from([
                    ("amplitude".into(), Real::from_interval(amplitude)),
                    ("unused".into(), Real::int(unused)),
                ]);
                match evaluator {
                    IntegralEvaluator::Graph => ctx.graph_integrals = memo.clone(),
                    IntegralEvaluator::Comparison => {
                        ctx.use_graph_quadrature(&memo);
                        ctx.globals = parameters.clone();
                    }
                }
                let globals = parameters
                    .into_iter()
                    .map(|(name, value)| (name, V::new(value)))
                    .collect();
                let ev = Ev {
                    theory: Some(&program.resolved.theories["model"]),
                    parameter_theory: Some(&program.resolved.theories["model"]),
                    ..Ev::root(&ctx, None, &unit)
                };
                let expr =
                    super::super::tests::resolved_expr(text, "", "def rate(t : Dimensionless) = t");
                let env = Env::new();
                let value = match evaluator {
                    IntegralEvaluator::Graph => GraphEval::new(ev, ev.theory, &globals)
                        .eval(&expr, &env)
                        .and_then(V::into_real),
                    IntegralEvaluator::Comparison => ev.real(&expr, &env),
                };
                (value.map(|v| v.iv()), ctx.steps.get())
            };
            let source = "let bias = 1 in integral(t in range(0, 1), rate(t) + bias)";
            let small = Interval::new(q_one(), q_int(2));
            let large = Interval::new(q_int(10), q_int(20));
            let (first, work) = evaluate(source, small.clone(), 7);
            let (repeat, cached_work) = evaluate(source, small.clone(), 8);
            let (different, _) = evaluate(source, large, 8);
            let (different_end, _) = evaluate(
                &source.replace("range(0, 1)", "range(0, 2)"),
                small.clone(),
                8,
            );
            let first = first.unwrap();
            assert_eq!(first, repeat.unwrap());
            assert!(cached_work * 10 < work, "{cached_work} vs {work}");
            assert!(first.hi < different.unwrap().lo);
            assert!(first.hi < different_end.unwrap().lo);
            let singular = source.replace("rate(t) + bias", "rate(t) / (t - 1/2)");
            assert!(evaluate(&singular, small, 8).0.is_err());
        }
    }

    #[test]
    fn ordinary_quadrature_encloses_interval_limits_and_orientation() {
        let program = super::super::tests::empty_program();
        let ctx = Ctx::new(&program);
        let unit = UnitScale::one();
        let ev = Ev::root(&ctx, None, &unit);
        let env = Env::from([
            (
                "a".into(),
                V::new(Real::from_interval(Interval::new(q_one(), q_int(2)))),
            ),
            (
                "b".into(),
                V::new(Real::from_interval(Interval::new(q_int(3), q_int(4)))),
            ),
        ]);
        let eval = |text| {
            let expr = super::super::tests::resolved_expr(
                text,
                "a : Dimensionless, b : Dimensionless",
                "",
            );
            ev.real(&expr, &env).map(|v| v.iv())
        };
        let forward = eval("integral(x in range(a, b), 1 / x)").unwrap();
        let reverse = eval("integral(x in range(b, a), 1 / x)").unwrap();
        let range = Interval::new(q_rat(3, 2), q_int(4)).ln().unwrap();
        assert!(forward.lo.is_positive());
        assert!(forward.lo <= range.lo && range.hi <= forward.hi);
        assert!(reverse.lo <= -range.hi && -range.lo <= reverse.hi);
        assert!(eval("integral(x in range(-a, b), 1 / x)").is_err());
        let nested = eval("integral(x in range(0, 1), integral(y in range(0, x), y))").unwrap();
        assert_eq!(nested, Interval::point(q_rat(1, 6)));
    }

    #[test]
    fn root_prediction_checks_shared_theory_boxes_and_refuses_unbracketed_roots() {
        let source = SINGLE
            .replace(
                "predict demo = theta",
                "def geometry = certified_root(x in range(1, 2), x^6 + theta*x^3 - 18)\n  predict demo = geometry",
            )
            .replace("value 3", "value 1.53")
            .replace("sigma = 1", "sigma = 0.05");
        let boxed = source.replace("theta = 0", "theta in [1, 2]\n  witness theta = 1.5");
        let pass = run(&boxed);
        assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
        let conflict = run(&boxed.replace("value 1.53", "value 3"));
        assert_eq!(conflict.disposition.class_key(), "conflict", "{conflict:?}");

        let point = source.replace("theta = 0", "theta = 1.5");
        for method in ["consistency_graph", "gaussian_ldlt"] {
            let source = point.replace("consistency_graph", method);
            let pass = run(&source);
            assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
            let invalid = run(&source.replace(" - 18", " - 180"));
            assert!(
                matches!(
                    invalid.disposition,
                    crate::domain::Disposition::Blocked {
                        reason: RefusalReason::DomainViolation,
                        ref detail,
                        ..
                    } if detail.contains("could not certify opposite endpoint signs")
                ),
                "{invalid:?}"
            );
        }
    }

    #[test]
    fn point_quadrature_resolves_a_tight_margin_and_rejects_a_singular_integrand() {
        let source = SINGLE
            .replace(
                "predict demo = theta",
                "predict demo = integral(z in range(0, 1), exp(z)) + theta",
            )
            .replace("value 3", "value 0");
        let threshold = "2.95249244201";
        let conflict = run(&source.replace("chi2 <= 1", &format!("chi2 <= {threshold}")));
        assert_eq!(conflict.disposition.class_key(), "conflict", "{conflict:?}");
        let pass = run(&source.replace("chi2 <= 1", "chi2 <= 3"));
        assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
        let refused = run(&source.replace("exp(z)", "1 / sqrt(z - 1/2)"));
        assert!(
            matches!(
                refused.disposition,
                crate::domain::Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ..
                }
            ),
            "{refused:?}"
        );
    }

    #[test]
    fn interval_expression_evaluation_handles_functions_and_variable_integral_limits() {
        let src = SINGLE
            .replace(
                "  predict demo = theta",
                "  predict demo = integral(z in range(0, theta), exp(z))",
            )
            .replace("value 3", "value 1.7")
            .replace("theta = 0", "theta in [0, 2]")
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
                "  predict demo = theta",
                "  predict demo = sqrt(4) + ln(exp(0)) + log10(100) - abs(-1) + 10^theta - 1",
            )
            .replace("theta = 0", "theta in [-1, 1]")
            .replace("chi2 <= 1", "chi2 <= 1/100"));
        assert_eq!(powered.disposition.class_key(), "compared", "{powered:?}");

        let flrw = run(&format!(
            "import std.cosmology.flrw\n{}",
            SINGLE
                .replace(
                    "  predict demo = theta",
                    "  predict demo = I_flat(theta, 0.3)"
                )
                .replace("value 3", "value 0.77")
                .replace("theta = 0", "theta in [0, 2]")
                .replace("chi2 <= 1", "chi2 <= 1/10000")
        ));
        assert_eq!(flrw.disposition.class_key(), "compared", "{flrw:?}");
    }

    #[test]
    fn circularity_follows_the_selected_arms_and_their_sibling_reads() {
        let source = r#"
role probe.a
role probe.b
measurement anchor: probe.a = 5 +- 1
theory m {
  predict pair {
    probe.a = 5
    probe.b = anchor
  }
}
compare agreement: anchor ~ m accept chi2 <= 1 by consistency_graph
"#;
        assert_eq!(run(source).disposition.class_key(), "compared");
        let conflict = run(&source.replace("probe.a = 5\n", "probe.a = 7\n"));
        assert_core(&conflict, "anchor", 1);
        let circular = run(&source.replace("probe.a = 5\n", "probe.a = probe.b\n"));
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
    }

    #[test]
    fn refuses_circular_calibration_and_aliased_derived_leaves() {
        let circular = run(r#"
theory M {
  theta : Dimensionless
  predict a = theta + anchor - anchor
}
role a : Dimensionless
measurement anchor : a as Dimensionless {
  value 10
  noise gaussian(sigma = 1)
}
compare agreement : anchor ~ M
  at theta in [0, 20]
  accept chi2 <= 4
  by consistency_graph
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
theory M {
  theta : Dimensionless
  predict a = theta
  predict b = theta + 1
}
role a : Dimensionless
measurement base : a as Dimensionless {
  value 10
  noise gaussian(sigma = 1)
}
role b : Dimensionless
measurement shifted : b as Dimensionless {
  value base + 1
}
compare agreement : base, shifted ~ M
  at theta in [0, 20]
  accept chi2 <= 4
  by consistency_graph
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
theory M {{
  d : m
  predict dist = d
}}
role dist : m
measurement obs : dist as m {{
  value 2 pc
  noise gaussian(sigma = 1e16 m)
}}
compare agreement : obs ~ M
  at d = 1 pc
  accept chi2 <= {budget_str}
  by consistency_graph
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
theory M {
  d : Mpc
  predict dist = d
}
role dist : Mpc
measurement obs : dist as Mpc {
  value   2 Mpc
  noise   gaussian(sigma = 0.1 Mpc)
  bounded local : abs(delta) <= 3 Mpc along 1
}
compare agreement : obs ~ M
  at d = 0 Mpc
  accept chi2 <= 1
  by consistency_graph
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

    #[test]
    fn marginal_budget_projection_respects_joint_covariance() {
        let mut source = String::from(
            "role linear: Dimensionless\nrole square: Dimensionless\nrole fixed: Dimensionless\n\
             theory m { x in [0,4]\n predict linear = x\n predict square = x^2\n predict fixed = 0 }\n\
             measurement a: linear = 0 +- 1\nmeasurement b: square = 9 +- 1\n\
             correlated pair: a, b cov 0.5\n",
        );
        let mut observations = vec![String::from("a"), String::from("b")];
        for i in 0..63 {
            source.push_str(&format!("measurement pad{i}: fixed = 0 +- 1\n"));
            observations.push(format!("pad{i}"));
        }
        source.push_str(&format!(
            "compare agreement: {} ~ m\n accept a.chi2 <= 1\n accept b.chi2 <= 1\n by consistency_graph\n",
            observations.join(", ")
        ));
        let conflict = run(&source);
        assert_eq!(conflict.disposition.class_key(), "conflict");
        assert_eq!(conflict.measures["conditional.observed"], "b");
        assert!(number(&conflict, "conditional.chi2.lo") > q_one());
        let pass = run(&source.replace("square = 9 +- 1", "square = 1 +- 1"));
        assert_eq!(pass.disposition.class_key(), "compared");
        let invalid = run(&source.replace("cov 0.5", "cov 2"));
        assert!(matches!(
            invalid.disposition,
            Disposition::Blocked {
                reason: RefusalReason::NonPositiveDefiniteCovariance,
                ..
            }
        ));
    }

    #[test]
    fn marco_budget_caps_independent_pair_conflicts_cleanly() {
        // 12 independent conflicting pairs generate 2^12 = 4096 maximal feasible seeds.
        // The deterministic solve/seed/step budgets must bound runtime and mark complete=false.
        let k = 12usize;
        let mut roles = String::new();
        let mut meas = String::new();
        let mut params = String::new();
        let mut predicts = String::new();
        let mut obs = Vec::new();
        for i in 0..k {
            roles.push_str(&format!("role r{i:02} : Dimensionless\n"));
            meas.push_str(&format!(
                "measurement a{i:02} : r{i:02} = 0 +- 1 {{}}\nmeasurement b{i:02} : r{i:02} = 3 +- 1 {{}}\n"
            ));
            params.push_str(&format!("  x{i:02} in [-5, 5]\n"));
            predicts.push_str(&format!("  predict r{i:02} = x{i:02}\n"));
            obs.push(format!("a{i:02}"));
            obs.push(format!("b{i:02}"));
        }
        let src = format!(
            "{roles}{meas}theory t {{\n{params}{predicts}}}\ncompare agreement : {} ~ t\n  accept chi2 <= 1\n  by consistency_graph\n",
            obs.join(", ")
        );
        let finding = run(&src);
        assert_eq!(finding.disposition.class_key(), "conflict");
        assert_eq!(finding.measures["conflict_cores.complete"], "false");
        assert!(
            !finding.measures["conflict_cores"].is_empty(),
            "at least one certified minimal core must be reported before hitting the budget"
        );
        assert_eq!(finding.measures["conflict_core.minimal"], "proved");
    }

    #[test]
    fn marco_shared_bb_budget_bounds_nonlinear_pair_conflicts() {
        // 6 conflicting pairs with a nonlinear model (`x*y + exp(y) - exp(y)`) must hit the
        // shared B&B node budget quickly instead of running 512 independent 4096-node solves.
        let mut meas = String::new();
        let mut obs = Vec::new();
        for i in 0..6 {
            meas.push_str(&format!(
                "measurement a{i} : r = 0 +- 1 {{}}\nmeasurement b{i} : r = 3 +- 1 {{}}\n"
            ));
            obs.push(format!("a{i}"));
            obs.push(format!("b{i}"));
        }
        let src = format!(
            "role r : Dimensionless\n{meas}theory t {{\n  x in [-5, 5]\n  y in [-1, 1]\n  predict r = x * y + exp(y) - exp(y)\n}}\ncompare agreement : {} ~ t\n  accept chi2 <= 1\n  by consistency_graph\n",
            obs.join(", ")
        );
        let finding = run(&src);
        assert_eq!(finding.disposition.class_key(), "conflict");
        assert_eq!(finding.measures["conflict_cores.complete"], "false");
        assert!(!finding.measures["conflict_core"].is_empty());
    }
}
