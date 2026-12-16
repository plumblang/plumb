#[doc(hidden)]
pub mod ellipsoid;
mod proposal;
#[doc(hidden)]
pub mod readers;
mod taylor;
use super::validated::{Blocks, BoxConstraint, BoxFeasibility};
use super::{
    BJet, ComparisonMemo, Ctx, Env, Ev, EvalError, EvalResult, Field, Halt, Kernel, Ldlt,
    MAX_EVAL_NESTING, MPoly, Model, ObsRun, Planned, Real, Run, StableCalls, V, bounded_limit,
    check_primitive_blocks, congruence, covariance_block, dot, evaluate_with_kernel,
    left_null_basis, power, require_uncertainty, visit_names,
};
use super::{CovSandwich, GuardScan, Matrix, ParameterSource};
use crate::ledger::{collect_compare_ledger, default_boxes};
use crate::num::{
    Interval, Jet6, Q, QuadTolerance, TaylorModel, UnitScale, Units, exact_sqrt, ldlt_factor,
    q_canonical, q_cmp, q_dyadic, q_eq, q_int, q_one, q_zero,
};
use crate::roles::{Owner, Plan, PlanError, domain_parameters_read};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use plumb_domain::{
    AssumptionHittingSets, ConflictKind, EvidenceMethod, Finding, IntervalBound, Measure, Measures,
    Outcome, RefusalReason, UnresolvedReason,
};
use plumb_syntax::ast::{
    Arg, Arm, BinOp, BindingValue, CmpOp, Def, Expr, ExprKind, Judge, NameUse, Path, Stage, Type,
    UnOp, expression_names,
};
use plumb_syntax::ir::{
    AuditMode, DimRatVec, ElaboratedProgram, ResolvedCompare, ResolvedProgram, ResolvedTheory,
};
use std::cell::{Cell, OnceCell, RefCell};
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
    #[doc(hidden)]
    pub const ALL: [Self; 11] = [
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
    #[doc(hidden)]
    pub limits: [usize; SearchCap::ALL.len()],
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

    fn record(&self, measures: &mut Measures) {
        for cap in SearchCap::ALL {
            let value = self.limit(cap);
            if value != cap.spec().1 {
                measures.insert(
                    format!("search.budget.{}", cap.name()),
                    value.to_string().into(),
                );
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
    fn record(self, measures: &mut Measures, prefix: &str) {
        measures.extend([
            (format!("{prefix}.exhausted_cap"), self.cap.name().into()),
            (
                format!("{prefix}.exhausted_limit"),
                self.limit.to_string().into(),
            ),
            (
                format!("{prefix}.exhausted_progress"),
                self.progress.to_string().into(),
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

pub fn evaluate_joint_blocks(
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

pub fn evaluate_joint_likelihood(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    blocks: &[&ResolvedCompare],
    findings: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo<'_>,
    factors: &super::Factors,
    proved_premises: &[plumb_domain::AssumptionId],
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

pub fn check_witness_values(
    program: &ElaboratedProgram,
    witness: &BTreeMap<String, Expr>,
) -> Result<(), Box<plumb_syntax::diag::Diagnostic>> {
    use plumb_syntax::diag::{Code, Diagnostic};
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

/// A repeated restriction must agree in physical dimension and certified value.
pub fn same_parameter_value(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
    name: &str,
    restricted: &Expr,
    repeated: Expr,
) -> bool {
    let witness = BTreeMap::from([(name.to_owned(), repeated)]);
    if !plumb_syntax::elab::check_audit_dimensions(program, theory, &BTreeMap::new(), &witness)
        .is_empty()
    {
        return false;
    }
    let ctx = Ctx::new(program);
    let one = UnitScale::one();
    let ev = Ev::root(&ctx, None, &one);
    matches!(
        (ev.real(restricted, &Env::new()), ev.real(&witness[name], &Env::new())),
        (Ok(a), Ok(b)) if a.sub(&b).iv().is_zero()
    )
}

pub fn free_parameters<'a>(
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

pub fn theory_parameter_ranges(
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

fn box_coordinates(lo: &Real, hi: &Real) -> (Interval, Interval, i32) {
    match (lo.parts(), hi.parts()) {
        (Some((a, p)), Some((b, r))) if p == r || a.is_zero() || b.is_zero() => {
            let p = if a.is_zero() { r } else { p };
            (Interval::point(a.clone()), Interval::point(b.clone()), p)
        }
        _ => (lo.iv(), hi.iv(), 0),
    }
}

/// An explicit comparison restriction can only speak for the same audit domain.
pub fn matches_domain(
    program: &ElaboratedProgram,
    binding: &BindingValue,
    lo: &Expr,
    hi: &Expr,
) -> bool {
    let context = Ctx::new(program);
    let unit = UnitScale::one();
    let ev = Ev::root(&context, None, &unit);
    let equal = |a: &Expr, b: &Expr| {
        a == b
            || matches!((ev.real(a, &Env::new()), ev.real(b, &Env::new())),
            (Ok(x), Ok(y)) if x.sub(&y).iv().is_zero())
    };
    match binding {
        BindingValue::Exact(v) => equal(v, lo) && equal(v, hi),
        BindingValue::Interval { lo: a, hi: b } => equal(a, lo) && equal(b, hi),
    }
}

/// Check the declared domain before any observation plan projects out unread coordinates.
pub fn check_parameter_bounds(
    program: &ElaboratedProgram,
    theory_name: &str,
    fixed: &BTreeMap<String, Expr>,
) -> Result<(), Box<plumb_syntax::diag::Diagnostic>> {
    use plumb_syntax::diag::{Code, Diagnostic};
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
        let (a, b, pi_pow) = box_coordinates(&lo_val, &hi_val);
        if a.hi > b.lo {
            return Err(Box::new(Diagnostic::syntax_error(
                Code::UnexpectedToken,
                param.name.span,
                format!("cannot certify ordered bounds for `{name}`"),
                "ensure the declared lower bound does not exceed the upper bound",
            )));
        }
        let Some(expr) = fixed.get(name) else {
            continue;
        };
        let inner = Interval::new(a.hi, b.lo);
        let coordinate = UnitScale {
            exact: q_one(),
            pi_pow,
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
    let scan = Ctx::new(ctx.program);
    let mut scan = scan;
    scan.set_globals(ctx.globals().clone());
    scan.set_guard_scan(true);
    let one = UnitScale::one();
    let globals = ctx
        .globals()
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
        Err(error @ (EvalError::AxisMismatch(_) | EvalError::DefGuard(_))) => Err(error.into()),
        _ => Ok(()),
    }
}

fn certify_def_domains(
    program: &ElaboratedProgram,
    params: &Parameters,
    rows: &[Prediction<'_>],
    search: &SearchBudget,
) -> Run<()> {
    let scan = |values: &[Interval], refined: bool| {
        let mut cx = Ctx::new(program).with_rows(rows.len());
        cx.set_guard_scan(true);
        cx.guard_refinement = refined;
        let globals = params
            .values(values)
            .map(|(name, value)| (name, V::new(value)))
            .collect();
        let mut errors = GuardScan::new(true);
        for row in rows {
            errors.visit(row.evaluate::<V>(&cx, &globals))?;
        }
        match errors.finish(Ok(())) {
            Err(error @ (EvalError::AxisMismatch(_) | EvalError::DefGuard(_))) => Err(error),
            _ => Ok(()),
        }
    };
    // Integrals and roots a rectangle leaves too loose to decide a guard get certified evaluation.
    let refined_scan = |values: &[Interval]| match scan(values, false) {
        Err(EvalError::DefGuard(failure)) if failure.exhausted && !failure.violated => {
            Err(Halt::WorkLimit(failure.detail))
        }
        Err(EvalError::DefGuard(failure)) if !failure.violated => match scan(values, true) {
            Err(EvalError::DefGuard(failure)) if failure.exhausted && !failure.violated => {
                Err(Halt::WorkLimit(failure.detail))
            }
            result => Ok(result),
        },
        result => Ok(result),
    };
    if let Some(witness) = &params.witness {
        match refined_scan(witness)? {
            Ok(()) => {}
            Err(EvalError::DefGuard(failure)) if !failure.violated => {}
            Err(error) => return Err(error.into()),
        }
    }
    let cap = SearchCap::ValidatedBoxes;
    let mut pending = VecDeque::from([params.outer.clone()]);
    let mut inconclusive = None;
    let mut exhausted = false;
    let mut splits = 0;
    while let Some(panel) = pending.pop_front() {
        match refined_scan(&panel)? {
            Ok(()) => {}
            Err(EvalError::DefGuard(failure)) if !failure.violated => {
                match split_box(&panel, &params.outer) {
                    Some(children) if splits < search.limit(cap) => {
                        pending.extend(children);
                        splits += 1;
                    }
                    children => {
                        exhausted |= children.is_some();
                        inconclusive.get_or_insert(failure);
                    }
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
        Some(failure) if exhausted => Err(Halt::WorkLimit(format!(
            "{}: {}",
            search.exhausted(cap, splits).detail(),
            failure.detail
        ))),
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

    /// Whether `lower` clears some cut by at most the larger of 1 and a twentieth of the cut.
    fn barely_rejects(&self, lower: &Q) -> bool {
        self.0.iter().any(|c| {
            let cut = &c.value.hi;
            lower >= cut && lower - cut <= (cut / q_int(20)).max(q_one())
        })
    }
}

impl Budgets {
    fn read(
        kernel: &Kernel<'_>,
        ev: &Ev<'_>,
        compare: &ResolvedCompare,
        blocks: &[&ResolvedCompare],
    ) -> Run<Self> {
        let mut budgets = Self::default();
        let mut calibrated = false;
        for block in Self::blocks(compare, blocks) {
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
            if has_dimensional_literal(&kernel.p.units, rhs) {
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

fn has_dimensional_literal(units: &Units, e: &Expr) -> bool {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Quantity { unit, .. } => {
                if DimRatVec::from_unit_expr(units, unit) != Some(DimRatVec::ZERO) {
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

            ExprKind::Number(_)
            | ExprKind::Str(_)
            | ExprKind::Name(_)
            | ExprKind::Hole(_)
            | ExprKind::Error => {}
        }
    }
    false
}

/// Free parameters live in the coordinates of their power of pi: a box `[60, 80] km/s/Mpc` is the exact
/// box of coefficients of `pi^1` (coherent units otherwise), since the megaparsec is a rational over pi.
#[derive(Clone)]
struct Parameters {
    units: BTreeMap<String, (String, UnitScale)>,
    fixed: BTreeMap<String, Real>,
    names: Vec<String>,
    pi_pow: Vec<i32>,
    outer: Vec<Interval>,
    inner: Vec<Interval>,
    witness: Option<Vec<Interval>>,
}

pub(super) fn declared_unit(units: &Units, ty: &Type) -> Option<(String, UnitScale)> {
    let scale = match ty {
        Type::Unit(unit) => super::unit_scale(units, unit)?,
        Type::Named { name, .. } if name.text == "Dimensionless" => UnitScale::one(),
        _ => return None,
    };
    Some((plumb_syntax::parser::type_text(ty), scale))
}

impl Parameters {
    fn polynomial_variables<'a>(&self, ctx: &Ctx<'_>) -> Option<Env<'a, MPoly>> {
        let mut globals = Env::new();
        for (name, value) in &self.fixed {
            if let Some(value) = MPoly::lift(value) {
                globals.insert(name.clone(), value);
            }
        }
        let dims = self.names.len();
        for (id, (name, &pi_pow)) in self.names.iter().zip(&self.pi_pow).enumerate() {
            let id = u64::try_from(id).ok()?;
            globals.insert(name.clone(), MPoly::var_pi(id, pi_pow));
        }
        ctx.fresh.set(dims as u64);
        Some(globals)
    }

    fn values<'a>(&'a self, domain: &'a [Interval]) -> impl Iterator<Item = (String, Real)> + 'a {
        self.fixed
            .clone()
            .into_iter()
            .chain(
                self.names
                    .iter()
                    .cloned()
                    .zip(domain.iter().zip(&self.pi_pow).map(|(iv, &pi_pow)| {
                        Real::from_interval(iv.clone()).mul(&Real::tracked(q_one(), pi_pow))
                    })),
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
        Self::domain_bounds(theory, |left, right, op, reverse| {
            self.enclose_bound(&mut domain, left, right, op, &graph, &env);
            self.enclose_bound(&mut domain, right, left, reverse, &graph, &env);
        });
        if domain.iter().any(|iv| iv.lo > iv.hi) {
            return Err(domain_violation(
                Some(theory),
                "the feasible domain is empty",
            ));
        }
        Ok(domain)
    }

    fn domain_bounds(theory: &ResolvedTheory, mut visit: impl FnMut(&Expr, &Expr, CmpOp, CmpOp)) {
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
                            visit(left, right, *op, reverse);
                            left = right;
                        }
                    }
                    _ => {}
                }
            }
        }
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
            pi_pow: self.pi_pow[index],
        };
        let Some(bound) = graph
            .eval(limit, env)
            .and_then(V::into_real)
            .ok()
            .and_then(|x| x.unscale_unit(&scale))
        else {
            return;
        };
        Self::narrow_bound(&mut domain[index], op, bound.iv());
    }

    fn narrow_bound(iv: &mut Interval, op: CmpOp, bound: Interval) {
        if matches!(op, CmpOp::Ge | CmpOp::Gt | CmpOp::Eq) {
            iv.lo = iv.lo.clone().max(bound.lo);
        }
        if matches!(op, CmpOp::Le | CmpOp::Lt | CmpOp::Eq) {
            iv.hi = iv.hi.clone().min(bound.hi);
        }
    }

    // Keep a closed superset even for a strict cut. The original predicate
    // still has to hold at every proposed point, including a singleton.
    fn intersect_scalar_domain(
        &self,
        program: &ElaboratedProgram,
        theory: Option<&ResolvedTheory>,
        domain: &mut [Interval],
    ) -> bool {
        let [span] = domain else {
            return true;
        };
        let Some(theory) = theory.filter(|t| self.names.len() == 1 && !t.constraints.is_empty())
        else {
            return true;
        };
        let ctx = Ctx::new(program);
        let Some(globals) = self.polynomial_variables(&ctx) else {
            return true;
        };
        let unit = UnitScale::one();
        let ev = Ev {
            theory: Some(theory),
            ..Ev::root(&ctx, None, &unit)
        };
        let graph = GraphEval::new(ev, Some(theory), &globals);
        let env = Env::new();
        Self::domain_bounds(theory, |left, right, op, reverse| {
            // The common power of pi is positive. Solve in the parameter's exact coordinate.
            if op != CmpOp::Ne
                && let Ok(a) = graph.eval(left, &env)
                && let Ok(b) = graph.eval(right, &env)
                && let Some(diff) = a.sub(&b)
                && let Some((constant, linear)) = diff.affine_terms(&[0])
                && !linear[0].is_zero()
            {
                let op = if linear[0].is_negative() { reverse } else { op };
                Self::narrow_bound(span, op, Interval::point(-constant / &linear[0]));
            }
        });
        span.lo <= span.hi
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
        let mut visited = 0;
        for _ in 0..search.limit(SearchCap::BbNodes) {
            let Some(at) = pending.pop_front() else { break };
            visited += 1;
            let truth = self.domain_truth(ctx, theory, &at);
            if truth == Some(false) {
                continue;
            }
            match check(&at) {
                Ok(()) => continue,
                Err(
                    Halt::Blocked(RefusalReason::DomainViolation, ..)
                    | Halt::Unresolved(_)
                    | Halt::WorkLimit(_),
                ) => {
                    if let Some(inner) = self.inner_box(&at) {
                        // A pole can lie on a closed boundary that midpoint sampling never reaches.
                        for sample in [
                            Interval::midpoint,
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
        } else if !pending.is_empty() {
            let exhausted = search.exhausted(SearchCap::BbNodes, visited);
            Err(Halt::WorkLimit(format!(
                "cannot certify {validity} over the feasible theory domain: {}",
                exhausted.detail()
            )))
        } else {
            Err(Halt::Unresolved(format!(
                "cannot certify {validity} over the feasible theory domain at an indivisible point"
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
        let mut domain = self.domain_enclosure(ctx, theory)?;
        if !self.intersect_scalar_domain(ctx.program, theory, &mut domain) {
            return Err(domain_violation(theory, "the feasible domain is empty"));
        }
        let mut pending = VecDeque::from([domain]);
        let mut indeterminate = false;
        let mut visited = 0;
        for _ in 0..search.limit(SearchCap::BbNodes) {
            let Some(at) = pending.pop_front() else { break };
            visited += 1;
            if self.domain_truth(ctx, theory, &at) == Some(false) {
                continue;
            }
            if self.inner_box(&at).is_some_and(|inner| {
                [
                    Interval::midpoint,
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
        } else if !pending.is_empty() {
            let exhausted = search.exhausted(SearchCap::BbNodes, visited);
            Err(Halt::WorkLimit(format!(
                "cannot certify a point satisfying the theory's `where` clauses: {}",
                exhausted.detail()
            )))
        } else {
            Err(Halt::Unresolved(
                "cannot certify a point satisfying the theory's `where` clauses at an indivisible point"
                    .into(),
            ))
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
        let inherited = defaults.iter().map(|(name, lo, hi)| {
            let value = BindingValue::Interval {
                lo: (*lo).clone(),
                hi: (*hi).clone(),
            };
            (*name, value)
        });
        let mut params = Self::read_bindings(ev, plan.theory, declared.chain(inherited))?;
        let mut coordinates = BTreeSet::new();
        for (binder, role) in plan.fallback_binders() {
            let Some(role) = role else { continue };
            coordinates.insert(binder.text.as_str());
            if let Some(unit) = declared_unit(&ev.cx.program.resolved.units, &role.ty) {
                params.units.insert(binder.text.clone(), unit);
            }
        }
        let mut proposed = BTreeMap::new();
        let mut audit_seed = false;
        for judge in &compare.judges {
            if let Judge::Witness(bindings) = &judge.node {
                let p = &ev.cx.program.resolved;
                audit_seed |= p
                    .audit_scope
                    .as_ref()
                    .is_some_and(|id| p.scopes[id].span == judge.span);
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
            for ((name, &pi_pow), domain) in
                params.names.iter().zip(&params.pi_pow).zip(&params.inner)
            {
                // A model seed proposes no scalar coordinate. Complete its trial
                // point inside the independent box, leaving the full search free.
                if audit_seed && coordinates.contains(name.as_str()) && !proposed.contains_key(name)
                {
                    point.push(Interval::point(domain.midpoint()));
                    continue;
                }
                let coordinate = UnitScale {
                    exact: q_one(),
                    pi_pow,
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
                    let unit = declared_unit(&ev.cx.program.resolved.units, &p.ty)?;
                    Some((p.name.text.clone(), unit))
                })
                .collect(),
            fixed: BTreeMap::new(),
            names: Vec::new(),
            pi_pow: Vec::new(),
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
                    let (a, b, pi_pow) = box_coordinates(&lo, &hi);
                    if a.hi > b.lo {
                        return Err(incompatible(format!(
                            "cannot certify ordered bounds for `{name}`"
                        )));
                    }
                    if a.lo == b.hi {
                        params
                            .fixed
                            .insert(name.clone(), Real::tracked(a.lo, pi_pow));
                    } else {
                        params.names.push(name.clone());
                        params.pi_pow.push(pi_pow);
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

pub fn lean_domain_witnessed(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
) -> Result<bool, (RefusalReason, String)> {
    domain_witnessed(program, theory, &BTreeMap::new())
}

/// Check only the coordinates needed to establish feasibility of the `where` predicates.
pub fn domain_witnessed(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
    fixed: &BTreeMap<String, Expr>,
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
            if let Some(value) = fixed.get(&param.name.text) {
                return Some((param.name.text.as_str(), BindingValue::Exact(value.clone())));
            }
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
        Some(Err(PlanError::Missing { detail, .. })) => Err(missing(detail.clone())),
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
        self.evaluate_with_memo(ctx, globals, None)
    }

    fn evaluate_with_memo<T: Field>(
        &self,
        ctx: &Ctx<'_>,
        globals: &Env<T>,
        memo: Option<&DefinitionMemo<T>>,
    ) -> EvalResult<T> {
        let row = &self.run.rows[self.row];
        let mut binders = Env::new();
        let mut errors = GuardScan::new(ctx.guard_scan());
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
        let mut graph = GraphEval::new(ev, self.plan.theory.or(ev.theory), globals);
        graph.definitions = memo;
        let result = graph.eval(&self.arm.body, &binders).and_then(|value| {
            let scale =
                T::lift(&Real::unit(self.run.row_unit(self.row))).ok_or("inexact row scale")?;
            value
                .div(&scale)
                .ok_or_else(|| "cannot scale prediction".into())
        });
        errors.finish(result)
    }
}

pub(super) struct AffineContour {
    parameters: Parameters,
    constant: Q,
    weights: Vec<Q>,
}

impl AffineContour {
    pub(super) fn read(
        ctx: &Ctx<'_>,
        compare: &ResolvedCompare,
        run: &ObsRun,
        row: usize,
        plan: &Plan<'_>,
    ) -> Option<Self> {
        let fresh = Ctx::new(ctx.program);
        let one = UnitScale::one();
        let ev = Ev::root(&fresh, None, &one);
        let parameters = Parameters::read(compare, &ev, plan).ok()?;
        if parameters.names.is_empty()
            || parameters.values(&parameters.outer).any(|(name, value)| {
                ctx.globals()
                    .get(&name)
                    .is_none_or(|v| v.iv() != value.iv())
            })
        {
            return None;
        }
        let globals = parameters.polynomial_variables(&fresh)?;
        let poly = Prediction::for_row(run, row, plan)
            .ok()?
            .evaluate(&fresh, &globals)
            .ok()?;
        if poly.1 != 0 && !poly.0.is_empty() {
            return None;
        }
        let ids: Vec<_> = (0..parameters.names.len() as u64).collect();
        let (constant, weights) = poly.affine_terms(&ids)?;
        Some(Self {
            parameters,
            constant,
            weights,
        })
    }

    pub(super) fn range(&self) -> Interval {
        self.weights.iter().zip(&self.parameters.outer).fold(
            Interval::point(self.constant.clone()),
            |sum, (w, domain)| sum.add(&domain.mul(&Interval::point(w.clone()))),
        )
    }

    /// Necessary projections only. The other coordinates and all finite
    /// shifts may take their most favourable values independently.
    pub(super) fn record_support(&self, kernel: &mut Kernel<'_>, limits: &Interval) {
        let range = self.range();
        for (i, weight) in self.weights.iter().enumerate() {
            if weight.is_zero() {
                continue;
            }
            let domain = &self.parameters.outer[i];
            let a = weight * &domain.lo;
            let b = weight * &domain.hi;
            let (low, high) = if weight.is_positive() { (a, b) } else { (b, a) };
            let other = Interval::new(&range.lo - low, &range.hi - high);
            if let Some(bound) = limits
                .sub(&other)
                .div(&Interval::point(weight.clone()))
                .and_then(|iv| iv.intersection(domain))
                && &bound != domain
            {
                let name = &self.parameters.names[i];
                record_interval(
                    kernel,
                    &format!("param.{name}"),
                    &bound,
                    self.parameters.pi_pow[i],
                    self.parameters.units.get(name),
                );
            }
        }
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
    pi_pow: i32,
}

struct OffsetSupport {
    span: Interval,
    open_lo: bool,
    open_hi: bool,
}

impl OffsetSupport {
    fn intersect(&mut self, other: Interval, open: bool) -> bool {
        if other.lo > self.span.lo {
            self.span.lo = other.lo;
            self.open_lo = open;
        } else if other.lo == self.span.lo {
            self.open_lo |= open;
        }
        if other.hi < self.span.hi {
            self.span.hi = other.hi;
            self.open_hi = open;
        } else if other.hi == self.span.hi {
            self.open_hi |= open;
        }
        self.span.lo < self.span.hi || (self.span.is_point() && !self.open_lo && !self.open_hi)
    }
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
        let factor = Rc::new(Ldlt::new(l, d));
        if self.0.len() == 24 {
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
            Real::PiPower(q, p) => Self::Exact(q.clone(), *p),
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
    parameter_theory: Option<String>,
    owner: Option<String>,
    roles: BTreeSet<(
        plumb_syntax::span::Span,
        plumb_syntax::span::Span,
        Option<String>,
    )>,
    lo: IntegralValue,
    hi: IntegralValue,
    tolerance: QuadTolerance,
    precision: u32,
    bindings: Vec<(String, IntegralValue)>,
    parameters: Vec<(String, IntegralValue)>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[doc(hidden)]
pub enum IntegralEvaluator {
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
        if !ev.reads_root()
            || locals.has_unkeyed_bindings()
            || !crate::num::unrestricted_quadrature()
        {
            return None;
        }
        let (dependencies, cacheable) = evaluation_dependencies(ev, body, vec![var], locals, false);
        if !cacheable {
            return None;
        }
        let reads = ev.cx.row_reads.get();
        let interpolations = ev.cx.uncertain_interpolations.get();
        let values = |names: BTreeSet<String>, env: &Env<V>| {
            names
                .into_iter()
                .map(|name| {
                    let value = IntegralValue::from(env.lookup(&name).ok()??);
                    Some((name, value))
                })
                .collect::<Option<Vec<_>>>()
        };
        let bindings = values(dependencies.bindings, locals)?;
        let parameters = values(dependencies.parameters, globals)?;
        if ev.cx.row_reads.get() != reads || ev.cx.uncertain_interpolations.get() != interpolations
        {
            return None;
        }
        Some(Self {
            evaluator,
            integrand: plumb_syntax::parser::dump_expr(body),
            variable: var.to_owned(),
            theory: ev.theory.map(|t| t.name.clone()),
            parameter_theory: ev.parameter_theory().map(|t| t.name.clone()),
            owner: ev.owner.map(|owner| owner.name().to_owned()),
            roles: dependencies.roles,
            lo: a.into(),
            hi: b.into(),
            tolerance: tolerance.clone(),
            precision: crate::num::interval_bits(),
            bindings,
            parameters,
        })
    }
}

#[derive(Default)]
struct IntegralCache {
    entries: BTreeMap<IntegralInput, (u64, Real)>,
    access: u64,
}

#[derive(Clone)]
#[doc(hidden)]
pub struct IntegralMemo(Option<Rc<RefCell<IntegralCache>>>);

impl Default for IntegralMemo {
    fn default() -> Self {
        Self(Some(Default::default()))
    }
}

impl IntegralMemo {
    pub(super) fn disabled() -> Self {
        Self(None)
    }

    pub(super) fn empty_like(&self) -> Self {
        if self.0.is_some() {
            Self::default()
        } else {
            Self::disabled()
        }
    }

    pub(super) fn enclosure(
        &self,
        cx: &Ctx<'_>,
        input: Option<IntegralInput>,
        compute: impl FnOnce() -> EvalResult<(Real, bool)>,
    ) -> EvalResult<Real> {
        cx.read_history()?;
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
        let mut memo = self.0.as_ref()?.borrow_mut();
        memo.access += 1;
        let access = memo.access;
        let (last, value) = memo.entries.get_mut(input)?;
        *last = access;
        Some(value.clone())
    }

    fn insert(&self, input: IntegralInput, value: Real) {
        let Some(memo) = &self.0 else { return };
        let mut memo = memo.borrow_mut();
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
        plumb_syntax::span::Span,
        plumb_syntax::span::Span,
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
            let definition = |def: &'a Def, theory| {
                (
                    ev.in_scope(theory),
                    &def.body,
                    def.guard.as_ref(),
                    def.params.iter().map(|p| p.name.text.as_str()).collect(),
                )
            };
            let role = path.role_ref();
            let member = if role.is_none() {
                ev.member(path)
            } else {
                None
            };
            let target = if let Some(role) = role {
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
                            ..ev.in_scope(theory)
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
            } else if let Some((owner, member)) = member
                && program.reads_parameter(owner, member, call)
            {
                match ev.parameter_source(owner, member) {
                    Some(ParameterSource::Binding) => {
                        dependencies.parameters.insert(member.to_owned());
                        return;
                    }
                    Some(ParameterSource::Definition(theory, def)) => {
                        Some(definition(def, Some(theory)))
                    }
                    None => {
                        cacheable = false;
                        return;
                    }
                }
            } else if let Some((theory, member)) = member
                && let Some(def) = theory.defs.get(member)
            {
                Some(definition(def, Some(theory)))
            } else if path.segments.len() == 1 {
                program
                    .defs
                    .get(&name)
                    .map(|def| definition(&def.def, None))
                    .or_else(|| {
                        program
                            .conventions
                            .get(&name)
                            .map(|c| (ev.in_scope(None), &c.value, None, Vec::new()))
                    })
            } else {
                None
            };
            if target.is_none()
                && !call
                && let Some(table) = program.tables.get(&name)
            {
                for cell in table.cells(column) {
                    if seen.insert((
                        std::ptr::from_ref(cell),
                        None,
                        ev.instance.map(|t| &t.name),
                        Vec::new(),
                    )) {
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
            if target.is_none() && !call && ev.plan.is_none() && ev.cx.globals().contains_key(&name)
            {
                cacheable = false;
            }
            if let Some((callee, body, guard, params)) = target
                && seen.insert((
                    std::ptr::from_ref(body),
                    callee.theory.map(|t| &t.name),
                    callee.instance.map(|t| &t.name),
                    params.clone(),
                ))
            {
                if let Some(guard) = guard {
                    pending.push((callee, guard, params.clone(), false));
                }
                pending.push((callee, body, params, false));
            }
        };
        let is_table = |path: &Path| program.is_table_name(path, ev.theory);
        plumb_syntax::ast::walk_expression_names(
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

type PredictionCache = VecDeque<(Vec<Interval>, BTreeMap<usize, Option<Real>>)>;
type AffineRow = (Real, Vec<Q>);

struct PredictionContext<'a> {
    ctx: Ctx<'a>,
    bindings: Env<'a, V>,
    definitions: DefinitionMemo<V>,
}

struct Joint<'a> {
    program: &'a ElaboratedProgram,
    theory: Option<&'a ResolvedTheory>,
    parameters: Parameters,
    groups: Vec<Range<usize>>,
    rows: Vec<Prediction<'a>>,
    covariance: CovSandwich,
    factors: RefCell<FactorCache>,
    predictions: RefCell<PredictionCache>,
    prediction_calls: StableCalls,
    prediction_axes: Vec<Vec<usize>>,
    affine_rows: Vec<OnceCell<Option<AffineRow>>>,
    integrals: IntegralMemo,
    noise: CovSandwich,
    gaussian: BTreeMap<String, Vec<Q>>,
    boxes: Vec<BoxColumn>,
    /// Evaluation steps the search's predictions have spent, across every cell.
    prediction_steps: Cell<u64>,
    /// Why the first candidate point the search proposed could not be scored.
    rejection: RefCell<Option<EvalError>>,
}

/// Evaluation steps all predictions of one search may spend.
const SEARCH_PREDICTION_STEPS: u64 = 4096 * super::MAX_EVAL_STEPS;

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
        let mut prediction_axes = Vec::new();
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
            let roles = rows[start..]
                .iter()
                .map(|row| row.arm.label.dotted())
                .collect();
            let mut fallback = BTreeSet::new();
            for row in &rows[start..] {
                if let Ok(coordinates) = run.rows[row.row].coordinate_binders(row.arm) {
                    fallback.extend(row.arm.binders.iter().zip(coordinates).filter_map(
                        |(binder, coordinate)| coordinate.is_none().then_some(binder.span),
                    ));
                } else {
                    fallback.extend(row.arm.binders.iter().map(|binder| binder.span));
                }
            }
            // Prioritize model axes for splitting. The cache encloses omitted
            // scalar coordinates over their full box before reusing a result.
            let reads = plan.parameters_read_for_selection(roles, fallback);
            prediction_axes.push(
                parameters
                    .names
                    .iter()
                    .enumerate()
                    .filter(|(_, name)| reads.contains(name.as_str()))
                    .map(|(i, _)| i)
                    .collect(),
            );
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
                            pi_pow: run.scale.pi_pow,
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
                            pi_pow: run.scale.pi_pow,
                        });
                        *entry.insert(at)
                    }
                };
                // A shared coordinate is in coherent units, powers of pi exact, even when the receiving rows use
                // different units.
                if box_columns[at].pi_pow != run.scale.pi_pow {
                    return Err(incompatible(format!(
                        "`{}` pools rows whose units differ by a transcendental factor of pi",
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
        let affine_rows = (0..rows.len()).map(|_| OnceCell::new()).collect();
        Ok(Self {
            program,
            theory: plan.theory,
            parameters,
            groups,
            rows,
            covariance,
            factors: RefCell::new(factors),
            predictions: Default::default(),
            prediction_calls: Default::default(),
            prediction_axes,
            affine_rows,
            integrals: integrals.clone(),
            noise,
            gaussian: shared,
            boxes: box_columns,
            prediction_steps: Cell::new(0),
            rejection: RefCell::new(None),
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

    fn prediction_context(&self, values: &[Interval]) -> PredictionContext<'a> {
        let mut ctx = Ctx::new(self.program).with_rows(self.rows.len());
        ctx.graph_integrals = self.integrals.clone();
        ctx.share_stable_calls(&self.prediction_calls);
        let bindings = self
            .parameters
            .values(values)
            .map(|(name, value)| (name, V::new(value)))
            .collect();
        PredictionContext {
            ctx,
            bindings,
            definitions: DefinitionMemo::default(),
        }
    }

    fn predict(&self, rows: &[usize], values: &[Interval]) -> EvalResult<Vec<Real>> {
        if self.prediction_steps.get() >= SEARCH_PREDICTION_STEPS {
            return Err(EvalError::WorkLimit(format!(
                "the search's predictions spent their {SEARCH_PREDICTION_STEPS} evaluation steps; narrow the parameter box or supply a witness"
            )));
        }
        let mut cache = self.predictions.borrow_mut();
        let mut group_domains = vec![None; self.groups.len()];
        let mut group_contexts = (0..self.groups.len()).map(|_| None).collect::<Vec<_>>();
        let mut requested_context = None;
        let predictions = rows
            .iter()
            .map(|&i| {
                let group = self.groups.partition_point(|rows| rows.end <= i);
                let domain = group_domains[group].get_or_insert_with(|| {
                    // The cached result encloses the omitted coordinates over their full domain.
                    let mut domain: Vec<_> = self
                        .parameters
                        .outer
                        .iter()
                        .zip(values)
                        .map(|(outer, value)| outer.hull(value))
                        .collect();
                    for &axis in &self.prediction_axes[group] {
                        domain[axis] = values[axis].clone();
                    }
                    domain
                });
                let distinct = domain != values;
                let mut wide_failed = false;
                for (key, wide) in [(domain.as_slice(), true), (values, false)] {
                    if let Some(hit) = cache
                        .iter()
                        .find(|(at, _)| at == key)
                        .and_then(|(_, predictions)| predictions.get(&i))
                    {
                        if let Some(value) = hit {
                            return Ok(value.clone());
                        }
                        wide_failed |= wide;
                    }
                }
                let mut record = |key: &[Interval], value: Option<Real>| {
                    let index = cache
                        .iter()
                        .position(|(at, _)| at == key)
                        .unwrap_or_else(|| {
                            if cache.len() == 64 {
                                cache.pop_front();
                            }
                            cache.push_back((key.to_vec(), BTreeMap::new()));
                            cache.len() - 1
                        });
                    cache[index].1.insert(i, value);
                };
                let evaluate = |context: &PredictionContext<'_>| {
                    self.rows[i]
                        .evaluate_with_memo::<V>(
                            &context.ctx,
                            &context.bindings,
                            Some(&context.definitions),
                        )?
                        .into_real()
                };
                if distinct && !wide_failed {
                    let context = group_contexts[group]
                        .get_or_insert_with(|| self.prediction_context(domain));
                    let wide = evaluate(context).ok();
                    record(domain, wide.clone());
                    if let Some(value) = wide {
                        return Ok(value);
                    }
                }
                let context =
                    requested_context.get_or_insert_with(|| self.prediction_context(values));
                let value = evaluate(context)?;
                record(values, Some(value.clone()));
                Ok(value)
            })
            .collect();
        let spent = group_contexts
            .iter()
            .flatten()
            .chain(&requested_context)
            .map(|context: &PredictionContext<'_>| context.ctx.steps.get())
            .sum::<u64>();
        self.prediction_steps
            .set(self.prediction_steps.get().saturating_add(spent));
        predictions
    }

    fn affine(&self, rows: &[usize]) -> Option<(Vec<Real>, Vec<Vec<Q>>)> {
        let ctx = Ctx::new(self.program).with_rows(self.rows.len());
        let globals = self.parameters.polynomial_variables(&ctx)?;
        let dims = self.parameters.names.len();
        let mut residual = Vec::new();
        let mut columns = vec![Vec::new(); dims];
        for &i in rows {
            let (base, coeffs) = self.affine_rows[i]
                .get_or_init(|| {
                    let row = &self.rows[i];
                    let mut base = row.run.vals[row.row].clone();
                    let MPoly(poly, pi_pow) = row.evaluate(&ctx, &globals).ok()?;
                    if pi_pow != 0 && !poly.is_empty() {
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
                    Some((base, coeffs))
                })
                .as_ref()?;
            residual.push(base.clone());
            for (col, coeff) in columns.iter_mut().zip(coeffs.iter().cloned()) {
                col.push(coeff);
            }
        }
        Some((residual, columns))
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct DefinitionKey {
    // All rows sharing a memo use the same root theory from their comparison plan.
    name: String,
    body: plumb_syntax::span::Span,
    lexical: Option<String>,
    instance: Option<String>,
    plan: bool,
    scale: (Q, i32),
    modes: (bool, bool, bool),
    precision: u32,
}

// One prediction environment and plan. Refined environments don't share it.
struct DefinitionMemo<T> {
    values: RefCell<BTreeMap<DefinitionKey, T>>,
    shape: OnceCell<String>,
}

impl<T> Default for DefinitionMemo<T> {
    fn default() -> Self {
        Self {
            values: RefCell::default(),
            shape: OnceCell::new(),
        }
    }
}

fn remember_stable<T: Field>(
    cx: &Ctx<'_>,
    stable: Option<(&RefCell<BTreeMap<String, T>>, String)>,
    eval: impl FnOnce() -> EvalResult<T>,
) -> EvalResult<T> {
    let Some((memo, key)) = stable else {
        return eval();
    };
    let (value, reads) = cx.tracked(eval);
    let value = value?;
    if reads.stable() {
        super::bounded_insert(memo, key, value.clone());
    }
    Ok(value)
}

// Bridges need typed free parameters inside definitions as well as lexical arguments.
#[doc(hidden)]
pub struct GraphEval<'a, T> {
    ev: Ev<'a>,
    globals: &'a Env<'a, T>,
    definitions: Option<&'a DefinitionMemo<T>>,
    // Preliminary reader queries can defer certification until all selected rows are known.
    defer_numerics: bool,
}

impl<'a, T: Field> GraphEval<'a, T> {
    #[doc(hidden)]
    pub fn new(mut ev: Ev<'a>, root: Option<&'a ResolvedTheory>, globals: &'a Env<'a, T>) -> Self {
        ev.parameter_theory = root;
        ev.instance = ev.enter(ev.theory);
        Self {
            ev,
            globals,
            definitions: None,
            defer_numerics: false,
        }
    }

    fn with<'b, U>(&self, globals: &'b Env<'b, U>) -> GraphEval<'b, U>
    where
        'a: 'b,
    {
        GraphEval {
            ev: self.ev,
            globals,
            definitions: None,
            defer_numerics: self.defer_numerics,
        }
    }

    fn globals(&self) -> &'a Env<'a, T> {
        self.ev.cx.read_globals();
        self.globals
    }

    fn parameter(&self, owner: &'a ResolvedTheory, name: &str) -> EvalResult<T> {
        let unbound = || EvalError::Unbound(format!("parameter `{name}` has no value"));
        match self.ev.parameter_source(owner, name).ok_or_else(unbound)? {
            ParameterSource::Binding => self.globals().get(name).cloned().ok_or_else(unbound),
            ParameterSource::Definition(theory, def) => {
                self.definition(def, Some(theory), &Env::new())
            }
        }
    }

    fn at<'b>(&self, ev: Ev<'b>) -> GraphEval<'b, T>
    where
        'a: 'b,
    {
        GraphEval {
            ev,
            globals: self.globals,
            definitions: self.definitions,
            defer_numerics: self.defer_numerics,
        }
    }

    #[doc(hidden)]
    pub fn eval(&self, expr: &Expr, env: &Env<T>) -> EvalResult<T> {
        let ctx = self.ev.cx;
        let steps = ctx.steps.get() + 1;
        let nesting = ctx.nesting.get();
        if steps > ctx.step_limit {
            return Err(ctx.work_limit(ctx.steps_exhausted()));
        }
        if nesting >= MAX_EVAL_NESTING {
            return Err(ctx.work_limit(super::nesting_exceeded()));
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
                if let Some((theory, name)) = self.ev.member(path)
                    && self
                        .ev
                        .cx
                        .program
                        .resolved
                        .reads_parameter(theory, name, false)
                {
                    return self.parameter(theory, name);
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
                    GuardScan::operands(self.ev.cx.guard_scan(), self.eval(lhs, env), || {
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
            ExprKind::Deriv { body, .. } if self.ev.cx.guard_scan() => {
                let mut errors = GuardScan::new(true);
                errors.visit(self.eval(body, env))?;
                errors.finish(super::eval_calculus(
                    &self.ev,
                    expr,
                    env,
                    Some(self.globals()),
                ))
            }
            ExprKind::Deriv { .. } => {
                super::eval_calculus(&self.ev, expr, env, Some(self.globals()))
            }
            ExprKind::If { guard, yes, no } => super::piecewise(
                self.ev.cx,
                guard,
                yes,
                no,
                env,
                self.ev.cx.guard_scan(),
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
                let result = super::eval_calculus(&self.ev, expr, env, Some(self.globals()));
                if !self.ev.cx.guard_scan() {
                    return result;
                }
                match result {
                    Err(error @ (EvalError::Failed(_) | EvalError::WorkLimit(_))) => {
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
            } if self.ev.cx.guard_scan()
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
                owner,
                depth: self.ev.deeper()?,
                ..self.ev.in_scope(theory)
            },
            globals: self.globals,
            definitions: self.definitions,
            defer_numerics: self.defer_numerics,
        })
    }

    fn eval_refined(&self, expr: &Expr, env: &Env<T>) -> EvalResult<T> {
        let mut parameters = env.refined_parameters(self.ev.theory).peekable();
        if parameters.peek().is_none() {
            return self.eval(expr, env);
        }
        let mut globals = self.globals().clone();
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
        let cx = self.ev.cx;
        let eval = || {
            super::check_def_guard(def, cx.guard_scan(), |expr| inner.eval(expr, args))?;
            inner.eval(&def.body, args)
        };
        let stable = T::stable_definitions(cx)
            .and_then(|memo| Some((memo, inner.stable_key(def, theory, args)?)));
        if let Some((memo, key)) = &stable
            && let Some(hit) = memo.borrow().get(key)
        {
            return Ok(hit.clone());
        }
        let Some(memo) = inner.definitions.filter(|_| def.params.is_empty()) else {
            return remember_stable(cx, stable, eval);
        };
        let key = DefinitionKey {
            name: def.name.text.clone(),
            body: def.body.span,
            lexical: theory.map(|t| t.name.clone()),
            instance: inner.ev.instance.map(|t| t.name.clone()),
            plan: inner.ev.plan.is_some(),
            scale: (
                inner.ev.cell_scale.exact.clone(),
                inner.ev.cell_scale.pi_pow,
            ),
            modes: cx.modes(),
            precision: crate::num::interval_bits(),
        };
        if let Some(hit) = memo.values.borrow().get(&key) {
            cx.read_globals();
            return Ok(hit.clone());
        }
        let (value, reads) = cx.tracked(eval);
        let value = value?;
        if reads.per_context() {
            match stable {
                Some((stable, key)) if reads.stable() => {
                    super::bounded_insert(stable, key, value.clone());
                }
                _ => {
                    memo.values.borrow_mut().insert(key, value.clone());
                }
            }
        }
        Ok(value)
    }

    /// Calls that read no parameter values can reuse their enclosures across contexts. Root
    /// finding also inspects the shape of the parameter values, which is part of the key.
    fn stable_key(
        &self,
        def: &Def,
        theory: Option<&'a ResolvedTheory>,
        args: &Env<T>,
    ) -> Option<String> {
        if !args.certain() {
            return None;
        }
        let arguments = def
            .params
            .iter()
            .map(|param| args.get(&param.name.text)?.stable_argument())
            .collect::<Option<Vec<_>>>()?;
        let shape = || {
            let shape: Vec<_> = self
                .globals
                .values
                .iter()
                .map(|(name, value)| {
                    (
                        name,
                        value.taylor().is_some_and(|m| !m.is_constant()),
                        value.has_interval(),
                        value.center().is_some_and(|c| c.has_interval()),
                    )
                })
                .collect();
            format!("{shape:?}")
        };
        let shape = match self.definitions {
            Some(memo) => std::borrow::Cow::Borrowed(memo.shape.get_or_init(shape).as_str()),
            None => std::borrow::Cow::Owned(shape()),
        };
        Some(format!(
            "{}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{}|{}|{:?}|{}|{shape}|{arguments:?}",
            def.name.text,
            def.body.span,
            theory.map(|t| &t.name),
            self.ev.instance.map(|t| &t.name),
            self.ev.parameter_theory().map(|t| &t.name),
            self.ev.plan.map(Plan::id),
            self.ev.plan.and_then(|plan| plan.theory).map(|t| &t.name),
            q_canonical(&self.ev.cell_scale.exact),
            self.ev.cell_scale.pi_pow,
            self.ev.cx.modes(),
            crate::num::interval_bits(),
        ))
    }

    fn call(&self, path: &Path, args: &[Arg], env: &Env<T>, explicit: bool) -> EvalResult<T> {
        let ev = &self.ev;
        let p = &ev.cx.program.resolved;
        let mut errors = GuardScan::new(ev.cx.guard_scan());
        if let Some(role) = path.role_ref() {
            let (owner, arm) = ev.role_arm(role)?;
            let bound = if explicit {
                self.arguments(
                    p.arm_arguments(role, arm).into_iter(),
                    args,
                    env,
                    &mut errors,
                )?
            } else {
                Env::new()
            };
            let bound = if arm.binders.is_empty() {
                Env::new()
            } else {
                bound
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
                && p.parameter_replaces_def(theory, name)
                && args.is_empty()
            {
                return self.parameter(theory, name);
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
                if let Some(call) = plumb_syntax::ast::InterpolationCall::parse(name, args) {
                    return ev.interpolation(
                        &call,
                        |e| self.eval(e, env),
                        |ev, cell| self.at(*ev).eval(cell, &Env::new()),
                    );
                }
                if let Some(value) =
                    super::radian_literal(&self.ev.cx.program.resolved.units, name, args, |e| {
                        self.eval(e, env)
                    })
                {
                    return value;
                }
                let values = GuardScan::values(
                    ev.cx.guard_scan(),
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
            && let Some(theory) = ev.qualifier(&theory.text)
        {
            if (explicit && args.is_empty() && p.parameter_replaces_def(theory, &name.text))
                || (!explicit && p.reads_parameter(theory, &name.text, false))
            {
                return self.parameter(theory, &name.text);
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
        let values = if self.ev.cx.guard_scan() {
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
        let coarse = errors.finish(result.ok_or_else(super::domain))?;
        if !self.ev.cx.guard_refinement {
            return Ok(coarse);
        }
        // The body was scanned over the whole range above; certified evaluation only narrows the value.
        let refined = self.ev.cx.without_guard_scan(|| {
            if integral {
                self.integral(var, over, body, env)
            } else {
                self.root(var, over, body, env)
            }
        });
        match refined {
            Err(EvalError::WorkLimit(detail)) => Err(self.ev.cx.work_limit(detail)),
            Ok(value) => match (value.constant(), coarse.constant()) {
                (Some(refined), Some(rectangle)) => {
                    let narrowed = refined.iv().intersection(&rectangle.iv()).ok_or_else(|| {
                        EvalError::Domain(crate::num::QuadratureFailure::INCONSISTENT_DETAIL.into())
                    })?;
                    T::lift(&Real::from_interval(narrowed)).ok_or_else(super::domain)
                }
                _ => Ok(coarse),
            },
            Err(_) => Ok(coarse),
        }
    }

    fn root(&self, var: &str, over: &Expr, body: &Expr, env: &Env<T>) -> EvalResult<T> {
        if self.defer_numerics {
            return Err(EvalError::Unsupported("deferred root".into()));
        }
        let enclosure = self.interval_root(var, over, body, env)?;
        Ok(self
            .taylor_root(var, over, body, env, &enclosure)
            .unwrap_or(enclosure))
    }

    /// Over a parameter box the interval root q* in Q loses its dependence on the parameters p(u).
    /// For any guess g(u) in X, a hull of Q and the guesses, F(q*, p) = 0 gives the mean-value form
    /// q*(u) in g(u) - F(g(u), p(u)) / D with D enclosing dF/dq over X and the whole box. Each step
    /// takes the polynomial part of the previous model as its guess, starting from the centre root.
    fn taylor_root(
        &self,
        var: &str,
        over: &Expr,
        body: &Expr,
        env: &Env<T>,
        enclosure: &T,
    ) -> Option<T> {
        const STEPS: usize = 3;
        let moving = |v: &T| v.taylor().is_some_and(|m| !m.is_constant());
        if !self.globals.values.values().any(moving) && !env.values.values().any(moving) {
            return None;
        }
        let q = enclosure.constant()?.iv();
        let globals = self.globals.map(T::center)?;
        let local = env.map(T::center)?;
        let center = self
            .with(&globals)
            .interval_root(var, over, body, &local)
            .ok()?
            .constant()?
            .iv();
        let jet_globals = self
            .globals
            .map(|v| v.items().is_none().then(|| v.rebind::<BJet>()).flatten())?;
        let jet_env = env.map(Field::rebind::<BJet>)?;
        let jet = self.with(&jet_globals);
        let mut guess = TaylorModel::constant(&Interval::point(center.midpoint()));
        let mut best: Option<TaylorModel> = None;
        for _ in 0..STEPS {
            let hull = q.hull(&guess.range());
            let mut at_guess = env.clone();
            at_guess.insert(var.to_owned(), T::from_taylor(guess.clone())?);
            let residual = self.eval(body, &at_guess).ok()?;
            let residual = residual.taylor()?;
            let mut jets = jet_env.clone();
            jets.insert(var.to_owned(), BJet::new(Jet6::var(hull)));
            let slope = jet.eval(body, &jets).ok()?.into_scalar()?.c[1].clone();
            let inverse = slope.recip()?;
            let mid = inverse.midpoint();
            let spread = Interval::new(&inverse.lo - &mid, &inverse.hi - &mid);
            let model = guess
                .sub(&residual.scale(&mid))
                .widen(&residual.range().mul(&spread).neg());
            if best
                .as_ref()
                .is_some_and(|b| model.remainder().width() >= b.remainder().width())
            {
                break;
            }
            guess = model.polynomial();
            best = Some(model);
        }
        let model = best?;
        (model.range().width() < q.width()).then(|| T::from_taylor(model))?
    }

    fn interval_root(&self, var: &str, over: &Expr, body: &Expr, env: &Env<T>) -> EvalResult<T> {
        let (lo, hi) = super::range_bounds(over)
            .ok_or_else(|| EvalError::Domain("certified_root needs range(lo, hi)".into()))?;
        let unsupported = || EvalError::Domain("certified_root needs scalar parameters".into());
        let scalar_globals = self
            .globals
            .map(|v| v.items().is_none().then(|| v.rebind::<V>()).flatten())
            .ok_or_else(unsupported)?;
        let jet_globals = self
            .globals
            .map(|v| v.items().is_none().then(|| v.rebind::<BJet>()).flatten())
            .ok_or_else(unsupported)?;
        let scalar = self.with(&scalar_globals);
        let jet = self.with(&jet_globals);
        let (lo, hi) = super::strict_operands(self.eval(lo, env), || self.eval(hi, env))?;
        super::root_value(
            self.ev.cx,
            var,
            (&lo, &hi),
            env,
            || self.globals.has_interval(),
            |inner| scalar.eval(body, inner),
            |inner| self.ev.cx.differentiate_root(|| jet.eval(body, inner)),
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
        if self.defer_numerics {
            return Err(EvalError::Unsupported("deferred quadrature".into()));
        }
        let limits = (a.constant(), b.constant());
        if let Some(slope) =
            super::root_slope_integral(self.ev.cx, var, limits.clone(), env, |local| {
                self.eval(body, local)
            })
        {
            return slope;
        }
        let (Some(a), Some(b)) = limits else {
            return Err(super::domain());
        };
        if span.constant().is_some_and(|s| s.iv().is_zero()) {
            return T::lift(&Real::int(0)).ok_or_else(super::domain);
        }
        let globals = self
            .globals()
            .map(Field::rebind)
            .ok_or_else(super::domain)?;
        let locals = env.map(Field::rebind).ok_or_else(super::domain)?;
        let tolerance = super::graph_quad_tolerance();
        let input = IntegralInput::new(
            IntegralEvaluator::Graph,
            self.ev,
            (var, body),
            (&a, &b),
            (&globals, &locals),
            &tolerance,
        );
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
        let globals = map_env(self.globals(), T::as_mpoly)?;
        let mut locals = map_env(env, T::as_mpoly)?;
        locals.insert(var.to_owned(), a.add(&span.mul(&MPoly::var(id))?)?);
        let eval = self.with(&globals);
        let integrand = eval.eval(body, &locals).ok()?;
        T::from_mpoly(integrand.mul(&span)?.integrate(id, &q_zero(), &q_one())?)
    }

    #[doc(hidden)]
    pub fn quadrature(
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
            self.ev
                .cx
                .quadrature_integrand(|| scalar.eval(body, &env))?
                .into_real()
                .map(|v| v.iv())
        };
        let globals = globals.map(Field::rebind).ok_or_else(super::domain)?;
        let locals = locals.map(Field::rebind).ok_or_else(super::domain)?;
        let jets = self.with(&globals);
        let jet = |x| {
            let mut env = locals.clone();
            env.insert(var.to_owned(), BJet::new(x));
            self.ev
                .cx
                .quadrature_integrand(|| jets.eval(body, &env))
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
    split_box_on(at, outer, |_| true)
}

fn split_box_on(
    at: &[Interval],
    outer: &[Interval],
    active: impl Fn(usize) -> bool,
) -> Option<[Vec<Interval>; 2]> {
    let (i, _) = at
        .iter()
        .zip(outer)
        .enumerate()
        .filter(|(i, (a, _))| active(*i) && !a.is_point())
        .map(|(i, (a, b))| (i, a.width() / b.width()))
        .max_by(|(i, a), (j, b)| a.cmp(b).then_with(|| j.cmp(i)))?;
    let mut left = at.to_vec();
    let mut right = left.clone();
    let mid = at[i].midpoint();
    left[i].hi = mid.clone();
    right[i].lo = mid;
    Some([left, right])
}

fn residual_centers(residual: &[Real]) -> Vec<Q> {
    residual
        .iter()
        .map(|r| match r {
            Real::Exact(q) => q.clone(),
            other => other.iv().midpoint(),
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

#[doc(hidden)]
pub fn minimize_affine_box(
    covariance: &[Vec<Q>],
    base: &[Q],
    columns: &[Vec<Q>],
    bounds: &[Interval],
    sweep_limit: usize,
) -> Option<(Vec<Q>, Q, bool)> {
    let (l, d) = ldlt_factor(covariance)?;
    let sweeps = Sweeps {
        limit: sweep_limit,
        exhausted: Cell::new(false),
    };
    let result = minimize(&Ldlt::new(l, d), base, columns, bounds, bounds, &sweeps);
    Some((result.point, result.lo, sweeps.exhaustion().is_some()))
}

fn minimize(
    factor: &Ldlt,
    base: &[Q],
    columns: &[Vec<Q>],
    outer: &[Interval],
    inner: &[Interval],
    sweeps: &Sweeps,
) -> Minimum {
    let (mut residual, cols, dual_cols) = whiten_quadratic(factor, base, columns);
    if cols.len() > 1 && cols.len() * 2 <= base.len() {
        return Quadratic::from_whitened(&residual, &cols, &dual_cols, &factor.d)
            .minimize(outer, inner, sweeps);
    }
    let curvature: Vec<_> = cols
        .iter()
        .zip(&dual_cols)
        .map(|(c, d)| dot(c, d))
        .collect();
    let mut point: Vec<_> = inner.iter().map(Interval::midpoint).collect();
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

type WhitenedQuadratic = (Vec<Q>, Vec<Vec<Q>>, Vec<Vec<Q>>);

fn whiten_quadratic(factor: &Ldlt, base: &[Q], columns: &[Vec<Q>]) -> WhitenedQuadratic {
    let forward = |r: &[Q]| {
        let mut y: Vec<Q> = Vec::with_capacity(r.len());
        for (row, rhs) in factor.l.iter().zip(r) {
            let value = row
                .iter()
                .zip(&y)
                .filter(|(l, v)| !l.is_zero() && !v.is_zero())
                .fold(rhs.clone(), |sum, (l, v)| sum - l * v);
            y.push(value);
        }
        y
    };
    let residual = forward(base);
    let columns: Vec<_> = columns.iter().map(|column| forward(column)).collect();
    let dual = columns
        .iter()
        .map(|column| column.iter().zip(&factor.d).map(|(v, d)| v / d).collect())
        .collect();
    (residual, columns, dual)
}

// Exact coefficients of c + 2g'z + z'Gz. Affine boxes share these coefficients.
struct Quadratic {
    constant: Q,
    linear: Vec<Q>,
    gram: Vec<Vec<Q>>,
}

impl Quadratic {
    fn new(factor: &Ldlt, base: &[Q], columns: &[Vec<Q>]) -> Self {
        let (residual, columns, dual) = whiten_quadratic(factor, base, columns);
        Self::from_whitened(&residual, &columns, &dual, &factor.d)
    }

    fn from_whitened(residual: &[Q], columns: &[Vec<Q>], dual: &[Vec<Q>], diagonal: &[Q]) -> Self {
        let constant = residual
            .iter()
            .zip(diagonal)
            .filter(|(v, _)| !v.is_zero())
            .map(|(v, d)| v * v / d)
            .sum();
        let linear = dual.iter().map(|col| dot(col, residual)).collect();
        let mut gram = vec![vec![q_zero(); columns.len()]; columns.len()];
        for (i, col) in dual.iter().enumerate() {
            for (j, other) in columns[..=i].iter().enumerate() {
                let entry = dot(col, other);
                gram[i][j] = entry.clone();
                gram[j][i] = entry;
            }
        }
        Self {
            constant,
            linear,
            gram,
        }
    }

    // The squared residual Q(x + t e_i) is nonnegative for every real t.
    // Its discriminant gives (g_i + G_i x)^2 <= G_ii Q(x) <= G_ii cut.
    fn coordinate_support(&self, axis: usize, domain: &[Interval], cut: &Q) -> Option<Interval> {
        let row = &self.gram[axis];
        let diagonal = &row[axis];
        if diagonal.is_zero() {
            return None;
        }
        let square = diagonal * cut;
        let radius =
            exact_sqrt(&square).or_else(|| Interval::point(square).sqrt().map(|r| r.hi))?;
        let mut rest = Interval::point(self.linear[axis].clone());
        for (i, (weight, span)) in row.iter().zip(domain).enumerate() {
            if axis != i && !weight.is_zero() {
                rest = rest.add(&span.mul(&Interval::point(weight.clone())));
            }
        }
        Some(Interval::new(
            (-&radius - rest.hi) / diagonal,
            (radius - rest.lo) / diagonal,
        ))
    }

    fn minimize(&self, outer: &[Interval], inner: &[Interval], sweeps: &Sweeps) -> Minimum {
        let mut gradient = self.linear.clone();
        let mut point: Vec<_> = inner.iter().map(Interval::midpoint).collect();
        let update = |gradient: &mut [Q], row: &[Q], step: &Q| {
            if !step.is_zero() {
                for (g, w) in gradient.iter_mut().zip(row).filter(|(_, w)| !w.is_zero()) {
                    *g += step * w;
                }
            }
        };
        for (z, row) in point.iter().zip(&self.gram) {
            update(&mut gradient, row, z);
        }
        let mut changed = true;
        for sweep in 0..=sweeps.limit {
            let optimal = gradient
                .iter()
                .zip(&point)
                .zip(outer)
                .all(|((g, z), bound)| g.is_zero() || z == descent_end(g, bound));
            if optimal || !changed || sweep == sweeps.limit {
                if !optimal && changed {
                    sweeps.exhausted.set(true);
                }
                let score = &self.constant + dot(&self.linear, &point) + dot(&gradient, &point);
                // The minimum of the supporting tangent over the box is separable.
                let tangent: Q = gradient
                    .iter()
                    .zip(&point)
                    .zip(outer)
                    .filter(|((g, _), _)| !g.is_zero())
                    .map(|((g, z), bound)| g * (descent_end(g, bound) - z))
                    .sum();
                return Minimum {
                    point,
                    lo: (score + q_int(2) * tangent).max(q_zero()),
                };
            }
            changed = false;
            for (j, bounds) in inner.iter().enumerate() {
                let curvature = &self.gram[j][j];
                if curvature.is_zero() || bounds.is_point() {
                    continue;
                }
                let next = projected_step(&point[j] - &gradient[j] / curvature, bounds);
                let step = &next - &point[j];
                changed |= !step.is_zero();
                update(&mut gradient, &self.gram[j], &step);
                point[j] = next;
            }
        }
        unreachable!()
    }
}

fn descent_end<'a>(slope: &Q, bound: &'a Interval) -> &'a Q {
    if slope.is_negative() {
        &bound.hi
    } else {
        &bound.lo
    }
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

    // Budget failures still count toward the unconstrained minimum, as do
    // pending leaves whose only bound was inherited from their parent.
    fn lower(&self) -> Option<Q> {
        self.pending
            .iter()
            .map(|(_, lo)| lo)
            .chain(self.excluded_min.iter())
            .min()
            .cloned()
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
            let predictions = match self.joint.predict(&missing, self.at) {
                Ok(predictions) => predictions,
                Err(error) => {
                    if self.at.iter().all(Interval::is_point) {
                        let mut slot = self.joint.rejection.borrow_mut();
                        if slot.is_none()
                            || (matches!(error, EvalError::WorkLimit(_))
                                && !matches!(slot.as_ref(), Some(EvalError::WorkLimit(_))))
                        {
                            *slot = Some(error);
                        }
                    }
                    return None;
                }
            };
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
    affine_lower: OnceCell<(Quadratic, Vec<Interval>)>,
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
            let (quadratic, slack) = self.affine_lower.get_or_init(|| {
                let centers = residual_centers(base);
                let mut cols = cols.clone();
                let mut slack = Vec::new();
                // Relax inexact constant residuals to independent row intervals.
                for (i, (r, c)) in base.iter().zip(&centers).enumerate() {
                    let v = r.iv();
                    if !v.is_point() {
                        let mut col = vec![q_zero(); base.len()];
                        col[i] = q_one();
                        cols.push(col);
                        slack.push(Interval::new(v.lo - c, v.hi - c));
                    }
                }
                (Quadratic::new(&self.factor_lower, &centers, &cols), slack)
            });
            let mut bounds = at.to_vec();
            bounds.extend_from_slice(slack);
            return quadratic.minimize(&bounds, &bounds, sweeps).lo;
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
        let mut point: Vec<_> = inner[..n].iter().map(Interval::midpoint).collect();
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
    active_axes: Vec<bool>,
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
                        Rc::new(Ldlt::new(vec![], vec![]))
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
                affine_lower: OnceCell::new(),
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
        let n = joint.parameters.names.len();
        let mut active_axes = vec![true; outer.len()];
        if !restricted(joint.theory) {
            active_axes[..n].fill(false);
            for &axis in groups.iter().flat_map(|&i| &joint.prediction_axes[i]) {
                active_axes[axis] = true;
            }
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
            active_axes,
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
        let (joint, blocks) = self.metrics.split_first().expect("joint metric");
        let mut scores = Vec::with_capacity(self.metrics.len());
        for metric in blocks.iter().chain([joint]) {
            let score = metric.point_score(&mut eval, &point)?;
            if metric
                .budget
                .is_some_and(|budget| !budget.accepts(&score.hi()))
            {
                return None;
            }
            scores.push(score);
        }
        scores.rotate_right(1);
        let offsets = point.split_off(self.joint.parameters.names.len());
        Some(Fit {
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
            .map(|w| w.iter().map(Interval::midpoint).collect())
            .unwrap_or_else(|| self.inner.iter().map(Interval::midpoint).collect());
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
        let midpoint = restricted(self.joint.theory)
            .then(|| inner.iter().map(Interval::midpoint).collect::<Vec<_>>());
        self.metrics
            .iter()
            .filter_map(|m| m.candidate(self.joint, &inner, &self.sweeps))
            .chain(midpoint.clone())
            .filter(|p| seen.insert(p.clone()))
            .find_map(|p| self.scores(p))
            .or_else(|| {
                // Score the midpoint's parameters as a supplied witness, with optimized offsets.
                let dims = self.joint.parameters.names.len();
                let point = midpoint.filter(|p| p.len() > dims)?;
                let parameters: Vec<_> =
                    point[..dims].iter().cloned().map(Interval::point).collect();
                self.declared_witness(&parameters)
            })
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

    // For a block satisfying r'C^-1 r <= k, every row satisfies |r_i| <= sqrt(k C_ii).
    // Marginalize Gaussian priors and enlarge by all finite shifts. An empty intersection
    // for the remaining shared shift excludes the joint fit, even with no prior on it.
    fn incompatible_free_offsets(&self) -> bool {
        let mut supports = BTreeMap::<usize, OffsetSupport>::new();
        let covariance = self.joint.covariance.upper();
        let mut eval = Residuals::new(self.joint, &self.joint.parameters.outer);
        for metric in &self.metrics {
            let Some(budget) = metric.budget.filter(|_| metric.projection.is_some()) else {
                continue;
            };
            let Some(residuals) = eval.rows(&metric.rows) else {
                continue;
            };
            for (&row, residual) in metric.rows.iter().zip(residuals) {
                let mut free = self
                    .joint
                    .boxes
                    .iter()
                    .enumerate()
                    .filter(|(_, c)| c.bound.is_none() && !c.weights[row].is_zero());
                let Some((id, offset)) = free.next() else {
                    continue;
                };
                if free.next().is_some() {
                    continue;
                }
                let extra: Q = self
                    .offsets
                    .iter()
                    .filter_map(|c| c.bound.as_ref().map(|limit| limit * c.weights[row].abs()))
                    .sum();
                for cut in &budget.0 {
                    let square = &cut.value.hi * &covariance[row][row];
                    let Some(radius) = exact_sqrt(&square)
                        .or_else(|| Interval::point(square).sqrt().map(|r| r.hi))
                    else {
                        continue;
                    };
                    let width = radius + &extra;
                    let base = residual.iv();
                    let weight = &offset.weights[row];
                    let a = (&base.lo - &width) / weight;
                    let b = (&base.hi + width) / weight;
                    let span = if weight.is_positive() {
                        Interval::new(a, b)
                    } else {
                        Interval::new(b, a)
                    };
                    let support = supports.entry(id).or_insert_with(|| OffsetSupport {
                        span: span.clone(),
                        open_lo: false,
                        open_hi: false,
                    });
                    if !support.intersect(span, cut.strict) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Intersect necessary cuts on a single shared coordinate. A rational point of
    /// contact can be invisible to bisection. The original scores check all witnesses.
    fn scalar_support(&self, outer: &Interval) -> Option<Interval> {
        let mut span = outer.clone();
        for metric in &self.metrics {
            let (Some(budget), Some((form, slack))) = (metric.budget, metric.affine_lower.get())
            else {
                continue;
            };
            if !slack.is_empty() || form.gram[0][0].is_zero() {
                continue;
            }
            let curvature = &form.gram[0][0];
            let center = -&form.linear[0] / curvature;
            let minimum = &form.constant + &form.linear[0] * &center;
            for cut in &budget.0 {
                let square = (&cut.value.hi - &minimum) / curvature;
                let radius =
                    exact_sqrt(&square).or_else(|| Interval::point(square).sqrt().map(|r| r.hi))?;
                span = span.intersection(&Interval::new(&center - &radius, &center + radius))?;
            }
        }
        if (span.is_point() || span != *outer) && self.rejects(std::slice::from_ref(&span)) {
            return None;
        }
        Some(span)
    }

    fn split(&self, at: &[Interval]) -> Option<[Vec<Interval>; 2]> {
        // Retain the whole inactive coordinate in every enclosure. Only the
        // scheduling of splits changes, so a missed dependency cannot exclude it.
        split_box_on(at, &self.outer, |i| self.active_axes[i])
            .or_else(|| split_box(at, &self.outer))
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
        if max_nodes > 0
            && self.metrics.len() > 1
            && self.metrics.iter().any(|m| m.projection.is_some())
            && self.incompatible_free_offsets()
        {
            return (
                Decision::Infeasible(self.global_lower(self.lower(&self.outer).0)),
                1,
            );
        }
        if let Some(witness) = &self.joint.parameters.witness
            && let Some(fit) = self.declared_witness(witness)
        {
            return (self.feasible(fit, frontier), 0);
        }
        let mut nodes_used = 0usize;
        let mut scalar_excluded = false;
        for visited in 0..max_nodes {
            let Some((mut at, parent_lower)) = frontier.pending.pop_front() else {
                break;
            };
            nodes_used += 1;
            // Only theory constraints can narrow the domain of the objective.
            if visited == 0
                && !self.joint.parameters.intersect_scalar_domain(
                    self.joint.program,
                    self.joint.theory,
                    &mut at,
                )
            {
                continue;
            }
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
            // After a scalar exclusion, a leaf above an already retained lower
            // bound cannot improve the certificate by splitting further.
            if excluded
                || (scalar_excluded && frontier.excluded_min.as_ref().is_some_and(|v| v <= &lo))
            {
                frontier.exclude(lo);
                continue;
            }
            if visited == 0
                && at.len() == 1
                && (self.metrics.len() > 1 || restricted(self.joint.theory))
            {
                if let Some(span) = self.scalar_support(&at[0]) {
                    if span != at[0]
                        && let Some(inner) = span.intersection(&self.inner[0])
                        && let Some(fit) = self.scores(vec![inner.midpoint()])
                    {
                        frontier.pending.push_back((at, lo));
                        return (self.feasible(fit, frontier), nodes_used);
                    }
                } else if cap == SearchCap::BbNodes
                    && self.metrics[0].affine.is_none()
                    && !at[0].is_point()
                {
                    // The cuts prove exclusion, but the joint interval can still be loose.
                    // Keep bisecting the full box for evidence within the remaining budget.
                    scalar_excluded = true;
                } else {
                    frontier.exclude(lo);
                    continue;
                }
            }
            if visited != 0
                && !scalar_excluded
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
        let decision = if scalar_excluded || frontier.pending.is_empty() {
            frontier
                .lower()
                .map_or(Decision::Inconclusive(self.sweeps.exhaustion()), |lo| {
                    Decision::Infeasible(self.global_lower(lo))
                })
        } else {
            Decision::Inconclusive(Some(Exhaustion {
                cap,
                limit: max_nodes,
                progress: nodes_used,
            }))
        };
        (decision, nodes_used)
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

    fn refine_affine_hull(&self, hull: &mut [Interval]) {
        // All cuts read the same enclosing box, including bounded shifts, priors and row slack.
        let mut domain = self.outer.clone();
        domain[..hull.len()].clone_from_slice(hull);
        for metric in &self.metrics {
            let (Some(budget), Some((form, slack))) = (metric.budget, metric.affine_lower.get())
            else {
                continue;
            };
            let Some(limit) = budget.0.iter().map(|cut| &cut.value.hi).min() else {
                continue;
            };
            domain.truncate(self.outer.len());
            domain.extend_from_slice(slack);
            for (axis, span) in hull.iter_mut().enumerate() {
                if let Some(tighter) = form
                    .coordinate_support(axis, &domain, limit)
                    .and_then(|support| span.intersection(&support))
                {
                    *span = tighter;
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
                let point: Vec<_> = at.iter().map(Interval::midpoint).collect();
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
        let lower = frontier.lower().unwrap();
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
        if n > 0 {
            self.refine_affine_hull(&mut hull);
        }
        kernel.measures.insert(
            "chi2_min".into(),
            IntervalBound::exact(&self.global_lower(lower), &upper).into(),
        );
        for ((name, &pi_pow), iv) in self
            .joint
            .parameters
            .names
            .iter()
            .zip(&self.joint.parameters.pi_pow)
            .zip(hull)
        {
            record_interval(
                kernel,
                &format!("param.{name}"),
                &iv,
                pi_pow,
                self.joint.parameters.units.get(name),
            );
        }
    }
}
#[doc(hidden)]
pub fn assumption_hitting_sets(cores: &[BTreeSet<String>]) -> AssumptionHittingSets {
    let (sets, complete) = minimal_hitting_sets(cores);
    AssumptionHittingSets { sets, complete }
}

/// Branch on an uncovered core. A set is minimal exactly when every member is the
/// sole hit of at least one core.
pub(super) fn minimal_hitting_sets(cores: &[BTreeSet<String>]) -> (Vec<Vec<String>>, bool) {
    if cores.iter().any(BTreeSet::is_empty) {
        return (Vec::new(), true);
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
        return (
            singletons
                .into_iter()
                .take(MAX_HITTING_SETS)
                .map(|id| vec![id.clone()])
                .collect(),
            false,
        );
    }
    let mut sets: Vec<_> = singletons
        .iter()
        .map(|&id| BTreeSet::from([id.clone()]))
        .collect();
    let mut seen = BTreeSet::from([BTreeSet::new()]);
    let mut todo = VecDeque::from([BTreeSet::new()]);
    let mut complete = true;
    // Each branch adds one member, so the queue visits smaller sets first.
    while let Some(set) = todo.pop_front() {
        if sets.iter().any(|old: &BTreeSet<_>| old.is_subset(&set)) {
            continue;
        }
        if let Some(core) = cores
            .iter()
            .filter(|core| core.is_disjoint(&set))
            .min_by_key(|core| core.len())
        {
            for member in core {
                if singletons.binary_search(&member).is_ok() {
                    continue;
                }
                let mut next = set.clone();
                next.insert(member.clone());
                if !seen.contains(&next) {
                    if seen.len() == MAX_HITTING_SET_STEPS {
                        complete = false;
                        break;
                    }
                    seen.insert(next.clone());
                    todo.push_back(next);
                }
            }
        } else if set.iter().all(|member| {
            cores.iter().any(|core| {
                let mut shared = core.intersection(&set);
                shared.next() == Some(member) && shared.next().is_none()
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
    (sets, complete)
}

fn core_assumptions(kernel: &Kernel<'_>, core: &[usize]) -> BTreeSet<String> {
    let program = kernel.prog;
    let mut reduced = kernel.cmp.clone();
    reduced.observed = core
        .iter()
        .map(|&i| kernel.cmp.observed[i].clone())
        .collect();
    let mut local = BTreeSet::new();
    if let Some(Ok(plan)) = super::compare_plan(kernel.p, Some(program), &reduced) {
        local = plan.scalar_coordinates();
        let mut read = plan.parameters_read();
        read.extend(&local);
        for judge in &mut reduced.judges {
            if let Judge::At(bindings) = &mut judge.node {
                bindings.retain(|binding| read.contains(binding.name.text.as_str()));
            }
        }
    }
    let mut ledger = collect_compare_ledger(program, &reduced);
    crate::ledger::record_bindings(&reduced.name, &reduced.judges, &local, true, &mut ledger);
    let mut assumptions: BTreeSet<_> = ledger.assumptions.into_keys().collect();
    if let Some(findings) = kernel.evidence.findings {
        let mut deps = crate::graph::compare_upstreams(program, &reduced);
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
        deps.extend(
            assumptions
                .iter()
                .filter_map(|id| Some(kernel.p.assumptions.get(id)?.discharging_claim()?.dotted())),
        );
        let inherited = crate::ledger::inherited_ledger(
            program,
            &reduced.name,
            Some(&reduced),
            kernel.factors,
            deps.iter().filter_map(|dep| findings.get(dep)),
        );
        assumptions.extend(inherited.assumptions.into_keys());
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
    kernel
        .measures
        .insert("core.chi2_min.lo".into(), q_canonical(&core_lower).into());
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
        cores.keys().cloned().collect::<Vec<_>>().join("; ").into(),
    );
    kernel.measures.insert(
        "conflict_cores.complete".into(),
        complete.to_string().into(),
    );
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
        ("conflict_core".to_owned(), names.clone().into()),
        ("conflict_core.size".to_owned(), size.to_string().into()),
        (
            "conflict_core.minimal".to_owned(),
            if minimal { "proved" } else { "unproved" }.into(),
        ),
        (
            "conflict_core.assumptions".to_owned(),
            assumptions.into_iter().collect::<Vec<_>>().join(",").into(),
        ),
    ]);
    proof
}

fn exact_value(value: &Real) -> Measure {
    match value {
        Real::Exact(q) => q_canonical(q).into(),
        other => {
            let iv = other.iv();
            IntervalBound::exact(&iv.lo, &iv.hi).into()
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
    pi_pow: i32,
    unit: Option<&(String, UnitScale)>,
) {
    let lo = in_unit(Real::tracked(interval.lo.clone(), pi_pow), unit).lo();
    let hi = in_unit(Real::tracked(interval.hi.clone(), pi_pow), unit).hi();
    kernel.measures.extend([
        (prefix.into(), IntervalBound::exact(&lo, &hi).into()),
        (format!("{prefix}.unit"), unit_name(unit).into()),
    ]);
}

fn add_witness(kernel: &mut Kernel<'_>, problem: &Problem<'_>, fit: &Fit) {
    let params = &problem.joint.parameters;
    let free = params
        .names
        .iter()
        .zip(&fit.parameters)
        .zip(&params.pi_pow)
        .map(|((name, q), &pi_pow)| {
            (
                name,
                Real::from_interval(q.clone()).scale_unit(&UnitScale {
                    exact: q_one(),
                    pi_pow,
                }),
            )
        });
    for (name, value) in free.chain(params.fixed.iter().map(|(name, v)| (name, v.clone()))) {
        let unit = params.units.get(name);
        kernel.measures.insert(
            format!("witness.{name}"),
            exact_value(&in_unit(value, unit)),
        );
        kernel
            .measures
            .insert(format!("witness.{name}.unit"), unit_name(unit).into());
    }
    let offsets = &fit.offsets;
    for (col, q) in problem.offsets.iter().zip(offsets) {
        kernel.measures.insert(
            format!("witness.systematic.{}", col.label),
            exact_value(&Real::tracked(q.clone(), col.pi_pow)),
        );
    }
    for ((name, _), q) in problem
        .normals
        .iter()
        .zip(&offsets[problem.offsets.len()..])
    {
        kernel
            .measures
            .insert(format!("witness.gaussian.{name}"), q_canonical(q).into());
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
                .insert(format!("{name}.chi2.hi"), q_canonical(&score.hi()).into());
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
    kernel
        .measures
        .insert("chi2_no_sys.lo".into(), lo.clone().into());
    kernel
        .measures
        .insert("chi2_with_sys.hi".into(), hi.clone().into());
    Outcome::SystematicsLimited {
        evidence: plumb_domain::SystematicsEvidence::FeasibleWitness,
        limited_by: full
            .offsets
            .iter()
            .zip(&fit.offsets)
            .filter(|(_, q)| !q.is_zero())
            .map(|(col, _)| col.label.clone())
            .collect(),
        enclosure: None,
        detail: format!("chi2 without systematics >= {lo}, feasible chi2 with systematics <= {hi}"),
    }
}

fn unresolved(
    kernel: &mut Kernel<'_>,
    exhausted: Option<Exhaustion>,
    rejection: Option<EvalError>,
) -> Outcome {
    const UNDECIDED: &str =
        "certified bounds and feasible witnesses did not decide the fixed chi2 budget";
    match (exhausted, rejection) {
        (Some(exhausted), _) => {
            exhausted.record(&mut kernel.measures, "search");
            Outcome::Unresolved {
                reason: UnresolvedReason::WorkLimit,
                detail: exhausted.detail(),
            }
        }
        (None, Some(EvalError::WorkLimit(detail))) => Outcome::Unresolved {
            reason: UnresolvedReason::WorkLimit,
            detail,
        },
        (None, Some(error)) => Outcome::Unresolved {
            reason: UnresolvedReason::OptimizerInconclusive,
            detail: format!("{UNDECIDED}; the first proposed point could not be scored: {error}"),
        },
        (None, None) => Outcome::Unresolved {
            reason: UnresolvedReason::OptimizerInconclusive,
            detail: UNDECIDED.into(),
        },
    }
}

/// A full-domain exclusion for two marginal budgets is also an exclusion for the conjunction.
/// Use the full role plan and parameter box. Skip correlated noise and nontrivial response
/// columns here: their shared coordinates must be carried through a projected solve.
fn exact_pair_conflict<'a>(
    kernel: &mut Kernel<'a>,
    projection: &ellipsoid::Projection<'_>,
    plan: &'a Plan<'a>,
    params: &Parameters,
    integrals: &IntegralMemo,
    search: &SearchBudget,
) -> Result<Option<Outcome>, Exhaustion> {
    let (runs, budgets) = (projection.runs, projection.budgets);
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
                    pi_pow: coordinates.pi_pow.remove(i),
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
                projection,
                plan,
                params,
                ellipsoid::Seed::ExactPair(ids, lower.clone()),
                integrals,
                search,
            ) {
                return Ok(Some(outcome));
            }
            let mut projected = Kernel {
                inputs: kernel.inputs.clone(),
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
    recent: VecDeque<(Vec<Interval>, Option<Vec<Real>>)>,
}

impl RowPredictionCache {
    fn new(kernel: &Kernel<'_>, run: &ObsRun, index: usize, params: &Parameters) -> Self {
        let mut single = kernel.cmp.clone();
        single.observed = vec![single.observed[index].clone()];
        let plan = super::compare_plan(kernel.p, Some(kernel.prog), &single).and_then(Result::ok);
        let axes = match plan {
            Some(p) if run.selected.len() <= 64 => {
                let mut read = p.parameters_read();
                read.extend(p.scalar_coordinates());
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
        if let Some((_, v)) = self.recent.iter().find(|(k, _)| *k == key) {
            return v
                .clone()
                .map_or_else(|| kernel.plan_predictions(ctx, run, plan), Ok);
        }
        // Enclose omitted coordinates over their full domain. Even a missed dependency in
        // the proposed cache key cannot turn a point evaluation into a universal bound.
        let mut domain = params.outer.clone();
        for (&i, v) in self.axes.iter().zip(&key) {
            domain[i] = v.clone();
        }
        let saved = ctx.set_globals(params.values(&domain).collect());
        ctx.forget_parameter_calls();
        let result = kernel.plan_predictions(ctx, run, plan).ok();
        ctx.set_globals(saved);
        ctx.forget_parameter_calls();
        if self.recent.len() == 16 {
            self.recent.pop_front();
        }
        self.recent.push_back((key, result.clone()));
        result.map_or_else(|| kernel.plan_predictions(ctx, run, plan), Ok)
    }
}

impl RowPredictionCache {
    fn reads_every_axis(&self, values: &[Interval]) -> bool {
        self.axes.len() == values.len()
    }
}

type ReuseKey = (usize, u32, (bool, bool, bool), Vec<(Q, Q)>);

/// The successful predictions of each run at an exact parameter box, shared by the contexts of
/// one conflict-core pass. An evaluation is kept only when it read no quadrature, root, shared
/// integral or memoized call, so its value, step cost and memoized calls depend on nothing but
/// the box.
#[derive(Default)]
struct PredictionReuse {
    entries: BTreeMap<ReuseKey, Reusable>,
    order: VecDeque<ReuseKey>,
}

struct Reusable {
    predictions: Vec<Real>,
    steps: u64,
    calls: usize,
}

/// A reused prediction stood in for an evaluation its context could no longer skip; the caller
/// repeats the context without reuse.
struct Diverged;

const PREDICTION_REUSE_ENTRIES: usize = 512;

thread_local! {
    static PREDICTION_REUSE: Cell<(bool, u64)> = const { Cell::new((true, 0)) };
}

/// Runs `f` with conflict-core prediction reuse on or off; also returns the predictions reused.
#[doc(hidden)]
pub fn with_prediction_reuse<T>(on: bool, f: impl FnOnce() -> T) -> (T, u64) {
    struct Restore(Option<(bool, u64)>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(outer) = self.0.take() {
                PREDICTION_REUSE.set(outer);
            }
        }
    }
    let mut guard = Restore(Some(PREDICTION_REUSE.replace((on, 0))));
    let out = f();
    let (_, reused) = PREDICTION_REUSE.replace(guard.0.take().unwrap());
    (out, reused)
}

fn prediction_reuse_enabled() -> bool {
    PREDICTION_REUSE.get().0
}

impl PredictionReuse {
    /// The predictions of `run` (its index in the pass) at `values`, reused while every earlier
    /// evaluation of `ctx` read every axis and no history. Reuse charges the recorded steps, which
    /// bound what the evaluation would have spent while no memo of `ctx` can drop a call. A later
    /// evaluation that needs the exact step count or a cache shared outside `ctx`, a failure, or
    /// a memo that could fill diverges.
    fn predictions(
        &mut self,
        ctx: &mut Ctx<'_>,
        run: usize,
        values: &[Interval],
        every_axis: bool,
        evaluate: impl FnOnce(&mut Ctx<'_>) -> Run<Vec<Real>>,
    ) -> Result<Run<Vec<Real>>, Diverged> {
        let key = every_axis.then(|| {
            (
                run,
                crate::num::interval_bits(),
                ctx.modes(),
                values
                    .iter()
                    .map(|v| (v.lo.clone(), v.hi.clone()))
                    .collect::<Vec<_>>(),
            )
        });
        let skipped = ctx.skipped_calls.get();
        if ctx.history_reads.get() == 0
            && let Some(reused) = key.as_ref().and_then(|k| self.entries.get(k))
        {
            let steps = ctx.steps.get().saturating_add(reused.steps);
            let calls = skipped.unwrap_or(0).saturating_add(reused.calls);
            if steps <= ctx.step_limit && calls < ctx.memo_room() {
                ctx.steps.set(steps);
                ctx.skipped_calls.set(Some(calls));
                let (on, count) = PREDICTION_REUSE.get();
                PREDICTION_REUSE.set((on, count + 1));
                return Ok(Ok(reused.predictions.clone()));
            }
        }
        if skipped.is_some() && !every_axis {
            return Err(Diverged);
        }
        if !every_axis {
            // The run's own cache outlives the context, so a later reuse could not be repeated.
            ctx.history_reads.set(ctx.history_reads.get() + 1);
        }
        let (steps, reads, hits, calls) = (
            ctx.steps.get(),
            ctx.history_reads.get(),
            ctx.memo_hits.get(),
            ctx.memoized_calls(),
        );
        let result = evaluate(ctx);
        if ctx.diverged.get()
            || skipped.is_some_and(|skipped| result.is_err() || skipped >= ctx.memo_room())
        {
            return Err(Diverged);
        }
        if let (Some(key), Ok(predictions)) = (key, &result)
            && ctx.history_reads.get() == reads
            && ctx.memo_hits.get() == hits
            && ctx.memo_room() > 0
        {
            if self.order.len() == PREDICTION_REUSE_ENTRIES
                && let Some(oldest) = self.order.pop_front()
            {
                self.entries.remove(&oldest);
            }
            let reusable = Reusable {
                predictions: predictions.clone(),
                steps: ctx.steps.get().saturating_sub(steps),
                calls: ctx.memoized_calls().saturating_sub(calls),
            };
            if self.entries.insert(key.clone(), reusable).is_none() {
                self.order.push_back(key);
            }
        }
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

enum BoxEscalation {
    /// Taylor-model enclosures exclude the whole root, or every undecided leaf.
    Excluded {
        scores: Vec<Interval>,
        whole: bool,
    },
    /// The minimizer of an undecided enclosure, for one ordinary witness check.
    Propose(Vec<Interval>),
    Undecided,
}

enum WitnessCheck {
    Passed(Outcome),
    Rejected { node_limit: Option<usize> },
}

type BoxBudget<'b> = (Option<&'b [usize]>, &'b Q, Interval, bool);

/// Shared-box budgets with their witness and domain constraints.
type BoxCuts<'b> = (
    &'b Vec<BoxBudget<'b>>,
    Vec<BoxConstraint<'b>>,
    Vec<BoxConstraint<'b>>,
);

/// Excluded leaves a Taylor-model enclosure may still tighten.
const MARGIN_LEAVES: usize = 4;

/// The excluded leaves whose joint lower bounds barely clear the joint budget, lowest first, and
/// the lowest joint lower bound of every other excluded leaf.
struct MarginLeaves<'b> {
    budget: &'b Budget,
    leaves: Vec<(Q, Vec<Interval>)>,
    rest: Option<Q>,
}

impl<'b> MarginLeaves<'b> {
    fn new(budget: &'b Budget) -> Self {
        Self {
            budget,
            leaves: Vec::new(),
            rest: None,
        }
    }

    fn push(&mut self, lower: &Q, leaf: &[Interval]) {
        let at = self.leaves.partition_point(|(lo, _)| lo <= lower);
        let evicted = if at < MARGIN_LEAVES && self.budget.barely_rejects(lower) {
            self.leaves.insert(at, (lower.clone(), leaf.to_vec()));
            (self.leaves.len() > MARGIN_LEAVES)
                .then(|| self.leaves.pop().map(|(lo, _)| lo))
                .flatten()
        } else {
            Some(lower.clone())
        };
        if let Some(lo) = evicted {
            self.rest = Some(self.rest.take().map_or(lo.clone(), |rest| rest.min(lo)));
        }
    }
}

/// The fixed inputs of one validated box search.
struct BoxSearch<'s, 'a> {
    runs: &'s [ObsRun],
    plan: &'a Plan<'a>,
    params: &'s Parameters,
    budgets: &'s Budgets,
    nominal_noise: &'s Option<CovSandwich>,
    integrals: &'s IntegralMemo,
    discrete_access: bool,
    search: &'s SearchBudget,
    blocks: &'s Blocks,
    cuts: &'s BTreeMap<Option<&'s [usize]>, (&'s Budget, Q)>,
    box_cuts: Option<&'s BoxCuts<'s>>,
    all: &'s [usize],
    scoped: bool,
    fixed: bool,
    joint_defect: &'s Q,
    root: &'s [Interval],
    /// Coordinates some row reads.
    read: &'s BTreeSet<usize>,
}

impl<'s, 'a> BoxSearch<'s, 'a> {
    fn residuals(
        &self,
        kernel: &Kernel<'a>,
        cx: &mut Ctx<'_>,
        predictions: &mut [RowPredictionCache],
        values: &[Interval],
    ) -> Run<Vec<Vec<Real>>> {
        cx.forget_parameter_calls();
        cx.set_globals(self.params.values(values).collect());
        predictions
            .iter_mut()
            .zip(self.runs)
            .map(|(cache, run)| {
                let predicted =
                    cache.predictions(kernel, cx, self.plan, run, self.params, values)?;
                Ok(predicted
                    .iter()
                    .zip(&run.selected)
                    .map(|(p, &i)| run.vals[i].sub(p))
                    .collect())
            })
            .collect()
    }

    /// The ordinary point check: the witness passes when every budget admits it. A domain error at
    /// a supplied witness is a refusal; any other failure only rejects the point.
    #[allow(clippy::too_many_arguments)]
    fn witness(
        &self,
        kernel: &mut Kernel<'a>,
        cx: &mut Ctx<'_>,
        predictions: &mut [RowPredictionCache],
        point: &[Interval],
        supplied: bool,
        splittable: bool,
        escalated: bool,
    ) -> Run<WitnessCheck> {
        let (runs, plan, params) = (self.runs, self.plan, self.params);
        let rejected = Ok(WitnessCheck::Rejected { node_limit: None });
        if point
            .iter()
            .zip(&params.inner)
            .any(|(x, bound)| x.lo < bound.lo || x.hi > bound.hi)
            || params.domain_truth(cx, plan.theory, point) != Some(true)
        {
            return rejected;
        }
        let residuals = match self.residuals(kernel, cx, predictions, point) {
            Ok(residuals) => residuals,
            Err(err) if restricted(plan.theory) && prediction_domain_error(&err) => {
                if supplied {
                    return Err(match err {
                        Halt::Failed(detail) => blocked(RefusalReason::DomainViolation, detail),
                        other => other,
                    });
                }
                return rejected;
            }
            Err(Halt::Failed(_) | Halt::WorkLimit(_)) if splittable => return rejected,
            Err(Halt::Unresolved(_)) => return rejected,
            Err(Halt::Blocked(RefusalReason::DomainViolation, _, _)) if !self.fixed => {
                return rejected;
            }
            Err(err) => return Err(err),
        };
        let grams = self.blocks.grams(residuals)?;
        let mut group_scores = Vec::new();
        let mut shifted = BTreeSet::new();
        let joint = if let Some((budgets, cuts, _)) = self.box_cuts {
            let (offsets, scores, joint) = match self
                .blocks
                .check_shared_box_feasibility(&grams, cuts, self.all, true)?
            {
                BoxFeasibility::Feasible {
                    offsets,
                    scores,
                    joint,
                } => (offsets, scores, joint),
                BoxFeasibility::Inconclusive { node_limit } => {
                    return Ok(WitnessCheck::Rejected { node_limit });
                }
                BoxFeasibility::Infeasible => return rejected,
            };
            group_scores.extend(budgets.iter().zip(scores).filter_map(
                |((group, defect, _, _), score)| group.map(|ids| (ids, score.hi + *defect)),
            ));
            shifted = offsets
                .iter()
                .filter(|(_, q)| !q.is_zero())
                .filter_map(|(key, _)| {
                    runs.iter()
                        .flat_map(|r| &r.boxes)
                        .find(|b| &b.key == key)
                        .map(|b| b.label.clone())
                })
                .collect::<BTreeSet<_>>();
            // The solver adds its coordinates to the residual. A forward shift subtracts them.
            for (key, offset) in offsets {
                kernel.measures.insert(
                    format!("witness.systematic_fraction.{key}"),
                    q_canonical(&-offset).into(),
                );
            }
            joint
        } else {
            // A rejected named cut discards the witness before computing the joint score.
            for (group, (budget, defect)) in self
                .cuts
                .iter()
                .filter(|(group, _)| group.is_some())
                .chain(self.cuts.get_key_value(&None))
            {
                let ids = group.unwrap_or(self.all);
                // Scoped budgets must admit one common Gaussian pull. Zero is a shared feasible proposal.
                let iv = super::factors::with_defect(
                    self.blocks
                        .range(&grams, ids.iter().copied(), !self.scoped)?,
                    defect,
                );
                if !budget.accepts(&iv.hi) {
                    return rejected;
                }
                if group.is_some() {
                    group_scores.push((ids, iv.hi));
                }
            }
            self.blocks.range(&grams, 0..runs.len(), true)?
        };
        let joint = super::factors::with_defect(joint, self.joint_defect);
        if escalated {
            kernel
                .measures
                .insert("search.escalation".into(), "taylor_model".into());
        }
        for (ids, score) in group_scores {
            let name = ids
                .iter()
                .map(|&i| kernel.cmp.observed[i].dotted())
                .collect::<Vec<_>>()
                .join(",");
            kernel
                .measures
                .insert(format!("{name}.chi2.hi"), q_canonical(&score).into());
        }
        kernel.put_interval("chi2", &joint.lo, &joint.hi);
        for (name, x) in cx.globals() {
            let unit = params.units.get(name);
            kernel.measures.insert(
                format!("witness.{name}"),
                exact_value(&in_unit(x.clone(), unit)),
            );
            kernel
                .measures
                .insert(format!("witness.{name}.unit"), unit_name(unit).into());
        }
        let record = kernel.record(
            runs,
            &Model::Plan(plan),
            "chi2",
            super::real_value(&Real::from_interval(joint.clone())),
            "1",
        );
        if shifted.is_empty() {
            return Ok(WitnessCheck::Passed(Outcome::Compared { record }));
        }
        // As in the exact solver, a pass that uses a bounded shift is SystematicsLimited
        // when the budgets fail at zero shift throughout the domain.
        let nominal: Vec<_> = runs
            .iter()
            .map(|run| ObsRun {
                boxes: Vec::new(),
                ..run.clone()
            })
            .collect();
        let mut probe = Kernel {
            inputs: kernel.inputs.clone(),
            measures: BTreeMap::new(),
            assumption_hitting_sets: None,
            bridge_id: kernel.bridge_id.clone(),
            ..*kernel
        };
        let nominal_outcome = validated_consistency(
            &mut probe,
            &nominal,
            plan,
            params,
            self.budgets,
            self.nominal_noise.clone(),
            (self.integrals, self.discrete_access),
            self.search,
        );
        let capped = probe
            .measures
            .keys()
            .any(|key| key.starts_with("search.") && key.ends_with("exhausted_cap"));
        match nominal_outcome {
            Ok(Outcome::Conflict { .. }) => {
                let hi = q_canonical(&joint.hi);
                kernel
                    .measures
                    .insert("chi2_with_sys.hi".into(), hi.clone().into());
                let lo = probe
                    .measures
                    .get("chi2")
                    .and_then(Measure::as_interval)
                    .map(|bound| &bound.lo);
                if let Some(lo) = lo {
                    kernel
                        .measures
                        .insert("chi2_no_sys.lo".into(), lo.clone().into());
                }
                Ok(WitnessCheck::Passed(Outcome::SystematicsLimited {
                    evidence: plumb_domain::SystematicsEvidence::FeasibleWitness,
                    limited_by: shifted.into_iter().collect(),
                    enclosure: None,
                    detail: match lo {
                        Some(lo) => format!(
                            "chi2 without systematics >= {lo}, feasible chi2 with systematics <= {hi}"
                        ),
                        None => format!(
                            "the budgets fail without systematics, feasible chi2 with systematics <= {hi}"
                        ),
                    },
                }))
            }
            Err(Halt::WorkLimit(detail) | Halt::Unresolved(detail)) if capped => {
                for (key, value) in probe.measures {
                    if let Some(rest) = key.strip_prefix("search.") {
                        kernel
                            .measures
                            .insert(format!("search.no_sys.{rest}"), value.clone());
                        kernel.measures.insert(key, value);
                    }
                }
                Err(Halt::WorkLimit(format!(
                    "the nominal no-systematics check hit a search cap, so SystematicsLimited versus Consistent cannot be certified: {detail}"
                )))
            }
            Ok(_) | Err(Halt::Unresolved(_)) => {
                Ok(WitnessCheck::Passed(Outcome::Compared { record }))
            }
            Err(halt) => Err(halt),
        }
    }

    /// Taylor-model enclosures of the whole root, else of every undecided leaf. Leaves that differ
    /// only in coordinates no row reads share one enclosure over the root extent of those
    /// coordinates, which covers them whatever the rows actually read. No box is split.
    fn escalate(
        &self,
        kernel: &mut Kernel<'a>,
        cx: &Ctx<'_>,
        leaves: &VecDeque<Vec<Interval>>,
    ) -> BoxEscalation {
        let exclusion = self.exclusion();
        // The enclosures get one comparison context of their own, beside the spent search context.
        let mut context = kernel.comparison_context();
        context.use_graph_quadrature(self.integrals);
        let mut enclosed: Vec<(Vec<Interval>, Option<Interval>)> = Vec::new();
        let mut proposal = None;
        let mut excludes = |at: &[Interval]| {
            let widened: Vec<_> = at
                .iter()
                .zip(self.root)
                .enumerate()
                .map(|(axis, (leaf, whole))| {
                    if self.read.contains(&axis) {
                        leaf
                    } else {
                        whole
                    }
                    .clone()
                })
                .collect();
            if let Some((_, joint)) = enclosed.iter().find(|(key, _)| *key == widened) {
                return joint.clone();
            }
            let joint = match taylor::escalate(
                self.runs,
                self.plan,
                self.params,
                self.blocks,
                &mut context,
                &widened,
                &exclusion,
            ) {
                taylor::Escalation::Excluded(joint) => Some(joint),
                taylor::Escalation::Undecided(point) => {
                    proposal = point.or(proposal.take());
                    None
                }
            };
            enclosed.push((widened, joint.clone()));
            joint
        };
        let mut scores = Vec::new();
        let whole = excludes(self.root)
            .map(|joint| scores.push(joint))
            .is_some();
        // The first leaf that stays undecided, else the root, proposes its minimizer.
        let covered = whole
            || leaves.iter().all(|leaf| {
                self.params.domain_truth(cx, self.plan.theory, leaf) == Some(false)
                    || excludes(leaf).map(|joint| scores.push(joint)).is_some()
            });
        if covered {
            kernel.measures.extend([
                ("search.escalation".into(), "taylor_model".into()),
                (
                    "search.escalation.enclosures".into(),
                    enclosed.len().to_string().into(),
                ),
            ]);
            return BoxEscalation::Excluded { scores, whole };
        }
        proposal.map_or(BoxEscalation::Undecided, BoxEscalation::Propose)
    }

    fn exclusion(&self) -> taylor::Exclusion<'s, 's> {
        taylor::Exclusion {
            cuts: self.cuts,
            shared: self.box_cuts.map(|(_, _, domain)| domain.as_slice()),
            joint_defect: self.joint_defect,
        }
    }

    /// Tightens the joint score bounds of an interval exclusion that barely clears the joint
    /// budget with a Taylor-model enclosure of the whole root and, while the margin stays thin, of
    /// the lowest excluded leaves. Each enclosure only intersects bounds already proved. No box is
    /// split.
    fn recover_margin(
        &self,
        kernel: &mut Kernel<'a>,
        margin: &MarginLeaves<'_>,
        lower: &mut Q,
        upper: &mut Q,
    ) {
        let exclusion = self.exclusion();
        let mut context = kernel.comparison_context();
        context.use_graph_quadrature(self.integrals);
        let mut enclose = |domain: &[Interval]| match taylor::escalate(
            self.runs,
            self.plan,
            self.params,
            self.blocks,
            &mut context,
            domain,
            &exclusion,
        ) {
            taylor::Escalation::Excluded(joint) => Some(joint),
            taylor::Escalation::Undecided(_) => None,
        };
        let mut tightened = false;
        if let Some(joint) = enclose(self.root) {
            if joint.lo > *lower {
                *lower = joint.lo;
                tightened = true;
            }
            if joint.hi < *upper {
                *upper = joint.hi;
                tightened = true;
            }
        }
        if margin.budget.barely_rejects(lower)
            && let Some(leaves) = margin
                .leaves
                .iter()
                .map(|(lo, leaf)| match enclose(leaf) {
                    Some(joint) if joint.lo > *lo => joint.lo,
                    _ => lo.clone(),
                })
                .chain(margin.rest.clone())
                .min()
            && leaves > *lower
        {
            *lower = leaves;
            tightened = true;
        }
        if tightened {
            kernel
                .measures
                .insert("search.margin_recovery".into(), "taylor_model".into());
        }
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
    let nominal_noise = joint.clone();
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
        Halt::WorkLimit(detail) if detail.contains(dimension_cap.name()) => {
            let dimensions = runs
                .iter()
                .flat_map(|r| r.boxes.iter().map(|b| &b.key))
                .collect::<BTreeSet<_>>()
                .len();
            let exhausted = search.exhausted(dimension_cap, dimensions);
            exhausted.record(&mut kernel.measures, "search");
            Halt::WorkLimit(exhausted.detail())
        }
        other => other,
    })?;
    let mut predictions: Vec<_> = runs
        .iter()
        .enumerate()
        .map(|(i, r)| RowPredictionCache::new(kernel, r, i, params))
        .collect();
    let scoped = budgets.0.len() > 1;
    // Outside the singleton budget projections every bounded offset fails some budget.
    let projection = (joint_defect.is_zero() && !restricted(plan.theory))
        .then(|| ellipsoid::Projection::new(kernel, runs, plan, params, budgets, integrals));
    let projected = projection
        .as_ref()
        .and_then(|projection| projection.domain(params));
    let root = projected.clone().unwrap_or_else(|| params.outer.clone());
    let duals = ellipsoid::DualBlocks::new(runs, budgets);
    let mut boxes = VecDeque::from([root.clone()]);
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
    let mut margin = cuts.get(&None).map(|(budget, _)| MarginLeaves::new(budget));
    let mut shared_exclusion = false;
    let fixed = params.outer.iter().all(Interval::is_point);
    if discrete_access && !params.outer.iter().all(Interval::is_point) {
        cx.set_globals(params.values(&params.outer).collect());
        for run in runs {
            if let Err(error) = kernel.plan_predictions(&cx, run, plan) {
                return Err(discrete_preflight_error(error));
            }
        }
    }
    let read: BTreeSet<usize> = predictions.iter().flat_map(|p| p.axes.clone()).collect();
    let check = BoxSearch {
        runs,
        plan,
        params,
        budgets,
        nominal_noise: &nominal_noise,
        integrals,
        discrete_access,
        search,
        blocks: &blocks,
        cuts: &cuts,
        box_cuts: box_cuts.as_ref(),
        all: &all,
        scoped,
        fixed,
        joint_defect: &joint_defect,
        root: &root,
        read: &read,
    };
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
                .map(|v| Interval::point(v.midpoint()))
                .collect()
        });
        let splittable = domain.iter().any(|v| !v.is_point());
        let supplied = checked == 1 && params.witness.is_some();
        let mut domain_node_limit = match check.witness(
            kernel,
            &mut cx,
            &mut predictions,
            &point,
            supplied,
            splittable,
            false,
        )? {
            WitnessCheck::Passed(outcome) => return Ok(outcome),
            WitnessCheck::Rejected { node_limit } => node_limit,
        };
        let mut excluded = false;
        let mut split_axes = vec![false; params.names.len()];
        'domain: {
            let residuals = match check.residuals(kernel, &mut cx, &mut predictions, &domain) {
                Ok(residuals) => residuals,
                Err(err) if restricted(plan.theory) && prediction_domain_error(&err) => {
                    if domain.iter().all(Interval::is_point) {
                        return Err(match err {
                            Halt::Failed(detail) => blocked(RefusalReason::DomainViolation, detail),
                            other => other,
                        });
                    }
                    // The enclosure may cross a pole excluded by the feasible theory domain.
                    break 'domain;
                }
                Err(Halt::Failed(_) | Halt::WorkLimit(_)) if splittable => break 'domain,
                Err(Halt::Unresolved(_)) => break 'domain,
                Err(Halt::Blocked(RefusalReason::DomainViolation, _, _)) if !fixed => {
                    break 'domain;
                }
                Err(err) => return Err(err),
            };
            // The exact box dual bound is tighter than the Gram enclosure of a residual box.
            if residuals.iter().enumerate().any(|(i, r)| {
                cuts.get(&Some(&[i][..])).is_some_and(|(budget, defect)| {
                    defect.is_zero()
                        && duals
                            .lower(i, &r.iter().map(Real::iv).collect::<Vec<_>>())
                            .is_some_and(|lower| budget.rejects(&lower))
                })
            }) {
                excluded = true;
            }
            let grams = blocks.grams(residuals)?;
            for (group, (budget, defect)) in cuts
                .iter()
                .filter(|(group, _)| group.is_some())
                .chain(cuts.get_key_value(&None))
            {
                let ids = group.unwrap_or(&all);
                let iv = super::factors::with_defect(
                    blocks.range(&grams, ids.iter().copied(), true)?,
                    defect,
                );
                if budget.rejects(&iv.lo) {
                    excluded = true;
                } else if group.is_some() && !budget.accepts(&iv.hi) {
                    for &axis in ids.iter().flat_map(|&i| &predictions[i].axes) {
                        split_axes[axis] = true;
                    }
                }
            }
            if !excluded && let Some((_, _, cuts)) = &box_cuts {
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
            let joint = super::factors::with_defect(
                blocks.range(&grams, 0..runs.len(), true)?,
                &joint_defect,
            );
            // A projected root omits points, so its scores bound only the projection.
            if checked == 1 && projected.is_none() {
                root_score = Some(joint.clone());
            }
            if excluded && projected.is_none() {
                if let Some(margin) = &mut margin {
                    margin.push(&joint.lo, &domain);
                }
                lower = Some(lower.map_or(joint.lo.clone(), |v| v.min(joint.lo)));
                upper = Some(upper.map_or(joint.hi.clone(), |v| v.max(joint.hi)));
            }
        }
        // A projected root can be excluded whole. Its core comes from the projection.
        if checked == 1
            && let Some(projection) = &projection
        {
            if let Some(conflict) = ellipsoid::conflict(
                kernel,
                projection,
                plan,
                params,
                ellipsoid::Seed::Projected(None),
                integrals,
                search,
            ) {
                return Ok(conflict);
            }
            if independent_noise {
                match exact_pair_conflict(kernel, projection, plan, params, integrals, search) {
                    Ok(Some(conflict)) => return Ok(conflict),
                    Ok(None) => {}
                    Err(cause) => screening_exhaustion = Some(cause),
                }
            }
        }
        if excluded {
            continue;
        }
        shared_box_node_limit = shared_box_node_limit.or(domain_node_limit);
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
            .max_by_key(|(i, v)| (v.width() / root[*i].width(), split_axes[*i]))
        else {
            indivisible = true;
            continue;
        };
        // The cap stops refinement, not validation: boxes already queued are still
        // certified, so a partition reached within the budget can exclude the domain.
        if checked >= box_limit {
            let cap = search.exhausted(SearchCap::ValidatedBoxes, checked);
            boxes.push_front(domain);
            // Only an exclusion of every remaining point, or a witness that passes the ordinary
            // point check, changes the outcome.
            match check.escalate(kernel, &cx, &boxes) {
                BoxEscalation::Excluded { mut scores, whole } => {
                    margin = None;
                    // Boxes the interval search excluded keep their own bounds.
                    if !whole && let (Some(lo), Some(hi)) = (lower.take(), upper.take()) {
                        scores.push(Interval::new(lo, hi));
                    }
                    if projected.is_none() {
                        lower = scores.iter().map(|s| s.lo.clone()).min();
                        upper = scores.iter().map(|s| s.hi.clone()).max();
                    }
                    break;
                }
                // One ordinary witness check at the proposed point, without a new box.
                BoxEscalation::Propose(point) => {
                    if let WitnessCheck::Passed(outcome) = check.witness(
                        kernel,
                        &mut cx,
                        &mut predictions,
                        &point,
                        false,
                        true,
                        true,
                    )? {
                        return Ok(outcome);
                    }
                }
                BoxEscalation::Undecided => {}
            }
            exhaustion = Some(cap);
            break;
        }
        let mid = v.midpoint();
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
            kernel.put_interval("chi2", &root.lo, &root.hi);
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
                    limit.to_string().into(),
                ),
                (
                    "search.shared_box.exhausted_progress".into(),
                    limit.to_string().into(),
                ),
            ]);
        }
        return Err(if let Some(exhausted) = exhaustion {
            exhausted.record(&mut kernel.measures, "search");
            Halt::WorkLimit(exhausted.detail())
        } else if let Some(limit) = shared_box_node_limit {
            Halt::WorkLimit(format!(
                "shared bounded-offset search reached max_shared_box_nodes (progress {limit}, limit {limit}) at an indivisible parameter point"
            ))
        } else {
            Halt::Unresolved(
                "validated enclosures straddle a block budget at an indivisible point".into(),
            )
        });
    }
    params.certify_nonempty(&cx, plan.theory, search)?;
    if !check.fixed
        && let (Some(margin), Some(lo), Some(hi)) = (&margin, &mut lower, &mut upper)
        && margin.budget.barely_rejects(lo)
    {
        check.recover_margin(kernel, margin, lo, hi);
    }
    if let (Some(lo), Some(hi)) = (lower, upper) {
        kernel.put_interval("chi2", &lo, &hi);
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
        let planned = crate::roles::compare_plan(kernel.p, Some(kernel.prog), cmp);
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
            scoped.judges.push(plumb_syntax::span::Spanned {
                node: Judge::Assuming(proved),
                span: cmp.span,
            });
        }
        let mut scoped_kernel = Kernel {
            inputs: kernel.inputs.clone(),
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
    let point = kernel.p.is_point_comparison(&kernel.cmp.name);
    let backend = point && kernel.p.audit_mode == AuditMode::BackendPoint;
    // The backend checks marginal cuts separately. Validate the unsplit graph first.
    let declared = if backend {
        &kernel.p.compares[&kernel.cmp.name]
    } else {
        kernel.cmp
    };
    let mut budget = Budgets::read(kernel, &ev, declared, blocks)?;
    let check_conditioning = |kernel: &mut Kernel<'k>| match findings.filter(|_| !blocks.is_empty())
    {
        Some(findings) => check_scoped_conditioning(kernel, blocks, findings),
        None => kernel.gate_conditioning(&observed, planned),
    };
    if matches!(planned, Some(Err(_))) {
        check_conditioning(kernel)?;
    }
    let plan = match planned {
        Some(Ok(plan)) if point => plan,
        _ => resolve_plan(kernel.cmp, planned)?,
    };
    let parameters = Parameters::read(kernel.cmp, &ev, plan)?;
    for ((name, iv), &pi_pow) in parameters
        .names
        .iter()
        .zip(&parameters.outer)
        .zip(&parameters.pi_pow)
    {
        record_interval(
            kernel,
            &format!("at.{name}"),
            iv,
            pi_pow,
            parameters.units.get(name),
        );
    }
    for (name, value) in &parameters.fixed {
        kernel.measures.insert(
            format!("at.{name}.fixed"),
            exact_value(&in_unit(value.clone(), parameters.units.get(name))),
        );
        kernel.measures.insert(
            format!("at.{name}.unit"),
            unit_name(parameters.units.get(name)).into(),
        );
    }
    // Keep graph validation, then score the fixed prediction even when the cut fails.
    // Backend error intervals must be enclosed, never optimised as free parameters.
    if backend || (point && budget.0.keys().all(Option::is_none)) {
        return kernel.run(planned, memo, Kernel::gate_conditioning);
    }
    let guarded = crate::graph::prediction_guard(kernel.p, plan).is_some();
    let discrete_access = plan_has_discrete_access(ev, plan);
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
    super::gate_empirical_inputs(kernel.prog, kernel.cmp)?;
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
                domain.set_globals(parameters.values(at).collect());
                domain.forget_parameter_calls();
                super::rule_validity::check_model_coordinate(&domain, compare, plan, role)
            },
        )?;
        domain.set_globals(parameters.values(&domain_outer).collect());
        domain.forget_parameter_calls();
        super::rule_validity::model_coordinate(&domain, plan, role)
    })?;
    ctx.model_coordinates = coordinates;
    let mut runs = kernel.forward_observations(&ctx, &observed, &model, memo)?;
    memo.stop_after_routing(&kernel.cmp.name)?;
    kernel.inputs.scalar_coordinates(
        kernel.p,
        &parameters.values(&parameters.outer).collect(),
        &runs,
        plan,
    );
    budget.add_calibrated(kernel, blocks, &runs)?;
    for run in &mut runs {
        let shifts = kernel.theory_boxes(&ctx, run, plan)?;
        run.subtract_prediction_shifts(shifts);
    }
    super::systematics::gate(&runs)?;
    kernel.gate_forward_models(&observed, &runs, planned)?;
    let structured_predictions = super::super::graph::has_structured_predictions(kernel.p, plan);
    let joint = super::correlated::assemble(kernel.prog, &ctx, &runs)?;
    kernel.inputs.joint(joint.as_ref());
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
        certify_def_domains(kernel.prog, &parameters, &rows, search)?;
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
                    domain.set_globals(parameters.values(at).collect());
                    domain.forget_parameter_calls();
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
                        domain.set_globals(parameters.values(at).collect());
                        domain.forget_parameter_calls();
                        let preds =
                            kernel.plan_predictions(&domain, run, plan).map_err(
                                |err| match err {
                                    Halt::Failed(detail) => observation_domain_error(run, &detail),
                                    other => other,
                                },
                            )?;
                        if fixed {
                            kernel.inputs.prediction(&run.name, &preds);
                        }
                        kernel.check_factor_predictions(run, &preds)?;
                        kernel.gate_validity(&ctx, run, Some(&preds))
                    },
                )?;
            } else if fixed || structured_predictions {
                domain.set_globals(parameters.values(&parameters.outer).collect());
                domain.forget_parameter_calls();
                match kernel.plan_predictions(&domain, run, plan) {
                    Ok(values) if fixed => kernel.inputs.prediction(&run.name, &values),
                    Ok(_) | Err(Halt::Failed(_) | Halt::WorkLimit(_)) => {}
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
        let prediction = joint.predict(&rows, &joint.parameters.outer);
        if fixed && let Ok(values) = &prediction {
            kernel.inputs.prediction("joint", values);
        }
        if let Err(error) = prediction {
            if matches!(error, EvalError::AxisMismatch(_) | EvalError::DefGuard(_)) {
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
                    Halt::Failed(_) | Halt::WorkLimit(_) => {}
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
                        err @ (EvalError::AxisMismatch(_)
                        | EvalError::WorkLimit(_)
                        | EvalError::Unsupported(_)) => err.into(),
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
    if !blocks.is_empty() && !restricted(plan.theory) && joint.rows.len() > 16 {
        let projection =
            ellipsoid::Projection::new(kernel, &runs, plan, &joint.parameters, &budget, integrals);
        if let Some(conflict) = ellipsoid::conflict(
            kernel,
            &projection,
            plan,
            &joint.parameters,
            ellipsoid::Seed::Projected(Some(&joint)),
            integrals,
            search,
        ) {
            return Ok(conflict);
        }
    }
    if independent_noise && joint.parameters.witness.is_none() && joint.rows.len() >= 12 {
        joint.parameters.witness =
            proposal::point(kernel, &runs, plan, &joint.parameters, &budget, integrals);
    }
    let outcome = solve_joint(kernel, &joint, &budget, &runs, &model, search)?;
    if let Some(tension) = partition_tension(kernel, &joint, blocks, findings, search) {
        kernel.measures.insert(
            "q_dmap".into(),
            IntervalBound::exact(&tension.lo, &tension.hi).into(),
        );
    }
    Ok(outcome)
}

fn minimum(measures: &Measures) -> Option<Interval> {
    super::factors::interval(measures.get("chi2_min")?.as_interval()?).ok()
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
    let groups: Vec<_> = (0..joint.groups.len()).collect();
    let record_conflict = |kernel: &mut Kernel<'_>, lower: Q| {
        let outcome = conflict_core(kernel, joint, budget, lower.clone(), search);
        if let Some(upper) =
            Problem::new(joint, &groups, &Budgets::default(), true, search).objective_upper()
        {
            kernel.measures.insert(
                "chi2_min".into(),
                IntervalBound::exact(&lower, &upper).into(),
            );
        } else {
            kernel
                .measures
                .insert("chi2_min.lo".into(), q_canonical(&lower).into());
        }
        Ok(outcome)
    };
    let undecided = |kernel: &mut Kernel<'_>, cause| {
        if let Err(err @ Halt::Blocked(..)) = joint.certify_nonempty(search) {
            return Err(err);
        }
        Ok(unresolved(kernel, cause, joint.rejection.take()))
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
                        err @ (EvalError::AxisMismatch(_)
                        | EvalError::WorkLimit(_)
                        | EvalError::Unsupported(_)) => err.into(),
                        err => blocked(
                            RefusalReason::DomainViolation,
                            format!("the model is undefined on its parameter box: {err}"),
                        ),
                    })
            },
        )?;
        match Problem::new(joint, &groups, budget, true, search).solve() {
            Decision::Infeasible(lower) => {
                return record_conflict(kernel, lower);
            }
            Decision::Inconclusive(Some(exhausted)) => {
                exhausted.record(&mut kernel.measures, "search");
            }
            _ => {}
        }
        return Ok(Outcome::NonIdentifiable {
            method: EvidenceMethod::StatisticalComparison,
            direction: plumb_domain::Degeneracy::UnboundedSystematics(
                joint
                    .boxes
                    .iter()
                    .filter(|col| col.bound.is_none())
                    .map(|col| col.label.clone())
                    .collect(),
            ),
            degeneracy_witness: format!(
                "`{}` is unbounded along a nonzero response",
                unbounded.label
            ),
        });
    }
    let conflict = |kernel: &mut Kernel<'_>, lower| {
        joint.certify_nonempty(search)?;
        record_conflict(kernel, lower)
    };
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
            kernel.measures.insert(key.into(), value.clone().into());
            Outcome::Compared {
                record: kernel.record(runs, model, key, value.into(), "dimensionless"),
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
                return Err(Halt::WorkLimit(format!(
                    "the nominal no-systematics check hit a search cap, so SystematicsLimited versus Consistent cannot be certified: {}",
                    exhausted.detail()
                )));
            }
            (None, None) => compared(kernel, full, fit, frontier),
        },
        Decision::Infeasible(lo) => return conflict(kernel, lo),
        Decision::Inconclusive(cause) => return undecided(kernel, cause.or(nominal_exhaustion)),
    })
}
